"""Ordered binary Goldbach residuals, with the real cutoff reevaluated at every N."""
import argparse
import csv
from contextlib import nullcontext
import json
import math
from pathlib import Path

import numpy as np


def prime_table(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p, prime in enumerate(sieve) if prime]


def twin_prime_constant():
    """Remove the Euler factors of zeta(2), zeta(3)^2, zeta(4)^3 first."""
    zeta3 = 2.5 * math.fsum(
        (-1)**(k-1) / (k**3 * math.comb(2*k, k)) for k in range(1, 40)
    )
    zetas = ((2, 1, math.pi**2 / 6), (3, 2, zeta3), (4, 3, math.pi**4 / 90))
    baseline = -math.fsum(a * math.log(z * (1 - 2**-s)) for s, a, z in zetas)

    def log_remainder(p):
        return math.log1p(-1 / (p-1)**2) - math.fsum(
            a * math.log1p(-float(p)**-s) for s, a, _ in zetas
        )

    upper = 100_000
    correction = math.fsum(log_remainder(p) for p in prime_table(upper) if p > 2)
    return math.exp(baseline + correction)


def arithmetic(limit):
    mu = np.ones(limit + 1, dtype=np.int8)
    mu[0] = 0
    mangoldt = np.zeros(limit + 1)
    theta = np.zeros(limit + 1)
    singular = np.full(limit + 1, 2 * twin_prime_constant())
    for p in prime_table(limit):
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
        log_p = math.log(p)
        theta[p] = log_p
        power = p
        while power <= limit:
            mangoldt[power] = log_p
            power *= p
        if p > 2:
            singular[p::p] *= (p-1) / (p-2)
    return mu, mangoldt, theta, singular


class DivisorSums:
    """Maintain sum mu(d) and sum mu(d) log d over the active divisors."""
    def __init__(self, mu):
        self.mu = mu
        self.cut = 0
        self.slope = np.zeros(len(mu), dtype=np.int32)
        self.intercept = np.zeros(len(mu))

    def values(self, n, log_r):
        # The logarithm uses the real R. Only the divisor index is rounded.
        cut = n-1 if log_r >= math.log(n-1) else int(math.exp(log_r))
        sign = 1 if cut >= self.cut else -1
        for d in range(min(self.cut, cut) + 1, max(self.cut, cut) + 1):
            coeff = sign * int(self.mu[d])
            if coeff:
                self.slope[d::d] += coeff
                self.intercept[d::d] += coeff * math.log(d)
        self.cut = cut
        return log_r * self.slope[1:n] - self.intercept[1:n]


def convolution(left, right):
    return float(np.sum(left * right[::-1], dtype=np.float64))


def direct_checks(n, log_r, mu, lam, truncated):
    # Re-enumerate divisors by trial division, on both sides of sqrt(m).
    def at(m):
        terms = []
        for d in range(1, math.isqrt(m) + 1):
            if m % d == 0:
                e = m // d
                for v in ((d, e) if d != e else (d,)):
                    if math.log(v) <= log_r:
                        terms.append(int(mu[v]) * (log_r - math.log(v)))
        return math.fsum(terms)

    reference = np.fromiter((at(m) for m in range(1, n)), float, count=n-1)
    discrepancy = float(np.max(np.abs(reference - truncated)))
    if discrepancy > 2e-12:
        raise ArithmeticError(f"divisor check failed at N={n}: {discrepancy}")

    if n <= 128:
        ds = [(d, int(mu[d]) * (log_r - math.log(d)))
              for d in range(1, n) if math.log(d) <= log_r and mu[d]]
        # Congruence zero is allowed. The endpoints 0 and N are excluded.
        mixed_ap = math.fsum(b * math.fsum(lam[m] for m in range(n % d or d, n, d))
                             for d, b in ds)
        double_crt = 0.0
        for d, a in ds:
            for e, b in ds:
                g = math.gcd(d, e)
                if n % g:
                    continue
                h = e // g
                first = d * ((n // g * pow(d // g, -1, h)) % h)
                period = d * h
                first = first or period
                count = (n-1 + period - first) // period
                double_crt += a * b * count
        if (abs(mixed_ap - convolution(lam[1:n], truncated)) > 2e-9 or
                abs(double_crt - convolution(truncated, truncated)) > 2e-9):
            raise ArithmeticError(f"progression or CRT check failed at N={n}")
    return discrepancy


def statistics(targets, values):
    lo, hi = int(values.argmin()), int(values.argmax())
    return {"count": len(targets), "min": float(values[lo]), "min_N": int(targets[lo]),
            "max": float(values[hi]), "max_N": int(targets[hi]),
            "mean": float(np.mean(values)), "rms": float(np.sqrt(np.mean(values**2)))}


def summarize(targets, values, upper):
    windows = []
    right = float(upper)
    while right >= 2:
        left = right / 2
        selected = (left < targets) & (targets <= right)
        if np.any(selected):
            windows.append({"X": left, "2X": right,
                            **statistics(targets[selected], values[selected])})
        right = left
    if sum(row["count"] for row in windows) != len(targets):
        raise ArithmeticError("incomplete dyadic coverage")
    return {"all": statistics(targets, values), "dyadic": windows}


def run(limit, b, csv_path=None):
    mu, lam, theta, singular = arithmetic(limit)
    strict_powers = np.flatnonzero((lam > 0) & (theta == 0))
    targets = np.arange(2, limit + 1, 2)
    formulas = {"sqrt_log": lambda l: l/2 - b * math.log(l),
                "power_045": lambda l: 0.45 * l}
    sieves = {name: DivisorSums(mu) for name in formulas}
    ratios = {name: np.empty(len(targets)) for name in formulas}
    double_error = 0.0
    divisor_error = 0.0
    strip_error = 0.0
    no_true_prime_pair = []
    stream = csv_path.open("w", newline="") if csv_path else nullcontext()
    with stream as out:
        writer = csv.writer(out) if out is not None else None
        if writer is not None:
            writer.writerow(["N", "singular_series", "lambda_lambda", "prime_prime",
                             *[f"{name}_{field}" for name in formulas
                               for field in ("log_R", "residual", "ratio")]])
        for i, target in enumerate(targets):
            n = int(target)
            original = lam[1:n]
            ll = convolution(original, original)
            pp = convolution(theta[1:n], theta[1:n])
            if pp == 0:
                no_true_prime_pair.append(n)
            # Charge a bad left endpoint first, then only prime left endpoints.
            a = strict_powers[strict_powers < n]
            pollution = float(np.sum(lam[a] * (lam[n-a] + theta[n-a])))
            strip_error = max(strip_error, abs(ll - pp - pollution))
            row = [n, singular[n], ll, pp]
            for name, formula in formulas.items():
                log_r = formula(math.log(n))
                g = sieves[name].values(n, log_r)
                diff = original - g
                residual = convolution(diff, diff)
                mix, square = convolution(original, g), convolution(g, g)
                double_error = max(double_error, abs(ll - (2*mix - square + residual)))
                ratio = residual / (singular[n] * n)
                ratios[name][i] = ratio
                if n <= 128 or n in (limit - limit % 2, 15000):
                    divisor_error = max(divisor_error, direct_checks(n, log_r, mu, lam, g))
                row.extend((log_r, residual, ratio))
            if writer is not None:
                writer.writerow(row)
    if max(double_error, strip_error) > 5e-11 * limit:
        raise ArithmeticError("convolution identity or higher-power stripping failed")
    return {"limit": limit, "B": b, "first_even": 2, "count": len(targets),
            "twin_prime_constant": float(singular[2] / 2),
            "no_true_prime_pair": no_true_prime_pair,
            "max_abs_error": {"decomposition": double_error, "power_stripping": strip_error,
                              "direct_divisor_sum": divisor_error},
            "ratios": {k: summarize(targets, v, limit) for k, v in ratios.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=30000)
    parser.add_argument("--B", type=float, default=1.0, help="fixed logarithmic cutoff exponent")
    parser.add_argument("--csv", type=Path, help="also export all per-N coefficients to this file")
    parser.add_argument("--summary", type=Path, default=Path("results.json"))
    args = parser.parse_args()
    if args.limit < 2 or not math.isfinite(args.B) or args.B <= 0:
        parser.error("expected limit >= 2 and a positive finite B")
    report = run(args.limit, args.B, args.csv)
    args.summary.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    for key, result in report["ratios"].items():
        print(key, result["all"])
    print("max_abs_error", report["max_abs_error"])


if __name__ == "__main__":
    main()
