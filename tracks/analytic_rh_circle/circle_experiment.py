#!/usr/bin/env python3
"""Binary Goldbach arc integrals from a band-limited DFT and analytic arc moments."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
import json
import math
from pathlib import Path
import random
import re
import tempfile

import numpy as np


LIMIT = 20_000
SEED = 20261129
C2 = 0.6601618158468695739278121100145557784
REGIMES = ("siegel_walfisz", "grh")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_flags(limit):
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, math.isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = False
    return prime


def mangoldt_table(limit):
    base = np.zeros(limit + 1, dtype=np.int64)
    for p in map(int, np.flatnonzero(prime_flags(limit))):
        power = p
        while power <= limit:
            base[power] = p
            power *= p
    weights = np.zeros(limit + 1)
    nonzero = base != 0
    weights[nonzero] = np.log(base[nonzero])
    return base, weights


@cache
def prime_base(n):
    """Trial division, independent of the transform's sieve. Return 0 off prime powers."""
    if n < 2:
        return 0
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            rest = n
            while rest % p == 0:
                rest //= p
            return p if rest == 1 else 0
    return n


def exact_representation(n):
    left = [k for k in range(2, n // 2 + 1) if prime_base(k) and prime_base(n - k)]
    total = math.fsum(
        (1 if 2 * k == n else 2) * math.log(prime_base(k)) * math.log(prime_base(n - k))
        for k in left
    )
    prime_pairs = sum(
        (1 if 2 * k == n else 2)
        for k in left
        if prime_base(k) == k and prime_base(n - k) == n - k
    )
    return left, total, prime_pairs


def singular_multiplier(n):
    """Exact rational multiplying C2 in the main term n*S(n), for even n."""
    coefficient = Fraction(2 * n)
    rest = n
    for p in range(2, math.isqrt(n) + 1):
        if rest % p:
            continue
        while rest % p == 0:
            rest //= p
        if p > 2:
            coefficient *= Fraction(p - 1, p - 2)
    if rest > 2:
        coefficient *= Fraction(rest - 1, rest - 2)
    return coefficient


def arc_union(n, cutoff):
    intervals = []
    for q in range(1, cutoff + 1):
        radius = Fraction(cutoff, q * n)
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            center = Fraction(a, q)
            lo, hi = center - radius, center + radius
            if lo < 0:
                intervals.append((1 + lo, Fraction(1)))
            if hi > 1:
                intervals.append((Fraction(0), hi - 1))
            intervals.append((max(lo, Fraction(0)), min(hi, Fraction(1))))
    merged = []
    for lo, hi in sorted(intervals):
        if merged and lo <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    return merged


@cache
def mobius(n):
    if n == 1:
        return 1
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return 0 if n % (p * p) == 0 else -mobius(n // p)
    return -1


def endpoint_moments(h, arcs):
    """Nonconstant cosine moments from merged rational endpoints, including overlaps."""
    total = np.zeros(h.size)
    for lo, hi in arcs:
        for endpoint, sign in ((lo, -1), (hi, 1)):
            if endpoint.denominator == 1:
                continue
            frac = (h * endpoint.numerator % endpoint.denominator) / endpoint.denominator
            total += sign * np.sin(2 * np.pi * frac)
    return total / (2 * np.pi * h)


def ramanujan_moments(h, n, cutoff):
    """Nonconstant moments on disjoint arcs, summing equal widths by denominator."""
    total = np.zeros(h.size)
    for q in range(1, cutoff + 1):
        sums = np.zeros(h.size, dtype=np.int64)
        for d in range(1, q + 1):
            if q % d == 0:
                sums[d - 1 :: d] += d * mobius(q // d)
        denom = q * n
        frac = (h * cutoff % denom) / denom
        total += sums * np.sin(2 * np.pi * frac)
    return total / (np.pi * h)


def grid_mask(size, arcs):
    mask = np.zeros(size, dtype=bool)
    for lo, hi in arcs:
        start = math.ceil(size * lo)
        end = math.floor(size * hi)
        mask[start : end + 1] = True
    require(np.array_equal(mask[1:], mask[:0:-1]), "asymmetric cyclic mask")
    return mask


def fourier_data(n, weights, size):
    require(size >= 2 * n + 2, "aliasing risk")
    s = np.fft.fft(weights[: n + 1], n=size).conj()
    phase = np.exp((-2j * np.pi / size) * ((np.arange(size, dtype=np.int64) * n) % size))
    samples = np.array([s * s * phase, s.real**2 + s.imag**2])
    coef = np.fft.fft(samples, axis=1) / size
    # The two real-coefficient polynomials have frequencies in [-n,n].
    outside = np.max(np.abs(coef[:, n + 1 : size - n]))
    paired = coef[:, 1 : n + 1] + coef[:, -1 : -n - 1 : -1]
    return samples, coef[:, 0], paired, outside


def integrate_analytic(constant, paired, length, moments):
    oscillatory = np.sum(paired * moments, axis=1)
    major = float(length) * constant + oscillatory
    minor = float(1 - length) * constant - oscillatory
    return major, minor


def finite_values(major, minor):
    return {
        "I_major": float(major[0].real),
        "I_minor": float(minor[0].real),
        "abs_I_minor": float(abs(minor[0].real)),
        "major_energy": float(major[1].real),
        "minor_energy": float(minor[1].real),
    }


def sample_targets():
    # One uniformly chosen even integer per log-spaced stratum; anchors are recorded separately.
    edges = np.rint(np.geomspace(256, LIMIT // 2 + 1, 49)).astype(int)
    rng = random.Random(SEED)
    stratified = {2 * rng.randrange(int(lo), int(hi)) for lo, hi in zip(edges, edges[1:])}
    anchors = {512, 1018, 2048, 2310, 4096, 6006, 8192, 10010, 12012, 16384, 19994, LIMIT}
    return sorted(stratified | anchors), stratified, anchors


def run_sample(n, weights, validation):
    left, direct, prime_pairs = exact_representation(n)
    energy = math.fsum(float(v) ** 2 for v in weights[: n + 1])
    size = 1 << (2 * n + 1).bit_length()
    samples, constant, paired, outside = fourier_data(n, weights, size)
    reference = np.array([direct, energy])
    scale = max(1.0, energy)
    tolerance = 2e-11 * scale
    errors = validation["max_absolute_errors"]

    def check(label, error, bound=tolerance):
        error = float(error)
        errors[label] = max(errors[label], error)
        require(error <= bound, f"N={n}: {label}: {error} > {bound}")

    check("DFT_vs_direct_R", abs(constant[0] - direct))
    check("DFT_vs_Parseval", abs(constant[1] - energy))
    check("out_of_band_coefficient", outside)
    check("Fourier_coefficient_imaginary_part", np.max(np.abs(paired.imag)))
    lam = singular_multiplier(n)
    row = {
        "N": n, "M": size, "R": direct, "R_exact": {"left_prime_powers": left},
        "ordered_prime_prime_count": prime_pairs, "singular_series_times_N": float(lam) * C2,
        "singular_series_times_N_exact_C2_multiplier": str(lam), "total_energy": energy,
        "arcs": {},
    }
    h = np.arange(1, n + 1, dtype=np.int64)
    cutoffs = (max(2, math.floor(math.log(n) ** 2 / 2)),
               max(2, math.floor(math.sqrt(n) / math.log(n))))
    # A different, non-power-of-two grid tests continuous integrals at both bandwidth limits.
    repeat = n in (64, 512, 2048, 8192, LIMIT)
    if repeat:
        _, other_c, other_p, other_out = fourier_data(n, weights, 2 * n + 2)
        check("out_of_band_coefficient", other_out)
        validation["alternate_M_targets"].append(n)
    for regime, cutoff in zip(REGIMES, cutoffs):
        arcs = arc_union(n, cutoff)
        length = sum((hi - lo for lo, hi in arcs), Fraction(0))
        require([(1 - hi, 1 - lo) for lo, hi in reversed(arcs)] == arcs, "asymmetric arcs")
        if 2 * cutoff**2 <= n:
            moments = ramanujan_moments(h, n, cutoff)
            if repeat:
                comparison = endpoint_moments(h, arcs)
                check("analytic_kernel_crosscheck", np.max(np.abs(moments - comparison)), 2e-12)
        else:
            moments = endpoint_moments(h, arcs)
        major, minor = integrate_analytic(constant, paired, length, moments)
        if n in (64, 512, 2048):
            # Direct polynomial multiplication and a second integration from endpoints.
            # This check does not use FFT coefficients or complement subtraction.
            a = weights[: n + 1]
            direct_coefficients = np.array([np.convolve(a, a), np.correlate(a, a, mode="full")])
            endpoint = endpoint_moments(h, arcs)
            full_kernel = np.r_[endpoint[::-1], float(length), endpoint]
            direct_major = np.sum(direct_coefficients * full_kernel, axis=1)
            check("continuous_vs_direct_polynomial", max(abs(major - direct_major)))
        if repeat:
            other = integrate_analytic(other_c, other_p, length, moments)
            check("continuous_arc_change_of_M", np.max(np.abs(np.array(other) - [major, minor])))
        mask = grid_mask(size, arcs)
        grid_major = np.sum(samples[:, mask], axis=1) / size
        grid_minor = np.sum(samples[:, ~mask], axis=1) / size
        for kind, (u, v) in {"continuous": (major, minor), "cyclic": (grid_major, grid_minor)}.items():
            check(f"{kind}_recomposition", max(abs(u + v - reference)))
            check(f"{kind}_imaginary_part", max(np.max(abs(u.imag)), np.max(abs(v.imag))))
            for value in (u, v):
                require(value[1].real >= -tolerance, f"negative {kind} energy at {n}")
                require(abs(value[0]) <= value[1].real + tolerance, f"{kind} triangle bound at {n}")
        row["arcs"][regime] = {
            "Q": cutoff, "measure_exact": str(length), "major_grid_points": int(np.count_nonzero(mask)),
            "continuous": finite_values(major, minor), "cyclic": finite_values(grid_major, grid_minor),
        }
    return row


def power_fit(rows, regime, kind):
    values = [(r["N"], r["arcs"][regime][kind]["abs_I_minor"]) for r in rows]
    positive = [(n, y) for n, y in values if y > 0]
    x, y = np.log(np.array(positive, dtype=float)).T
    require(len(x) >= 2 and np.ptp(x) > 0, "unidentified power fit")
    dx, dy = x - x.mean(), y - y.mean()
    gamma = float(np.sum(dx * dy) / np.sum(dx**2))
    log_c = float(y.mean() - gamma * x.mean())
    residual = y - (log_c + gamma * x)
    return {
        "n_used": len(x), "n_zero_excluded": len(values) - len(x), "gamma": gamma,
        "c": math.exp(log_c), "R_squared_log_scale": float(1 - np.sum(residual**2) / np.sum(dy**2)),
    }


def main():
    targets, stratified, anchors = sample_targets()
    base, weights = mangoldt_table(LIMIT)
    require(all(prime_base(n) == base[n] for n in range(LIMIT + 1)), "prime-power tables disagree")
    prime_cut = 100_000
    primes = np.flatnonzero(prime_flags(prime_cut))[1:].astype(float)
    partial = math.exp(math.fsum(np.log1p(-1 / (primes - 1) ** 2)))
    require(partial - 1 / (prime_cut - 1) < C2 < partial, "C2 outside Euler-product bracket")
    validation = {"alternate_M_targets": [], "max_absolute_errors": defaultdict(float)}
    # An order-8 Dirichlet cover of the whole circle, including overlapping arcs.
    full = run_sample(64, weights, validation)["arcs"]["siegel_walfisz"]
    require(full["measure_exact"] == "1" and full["continuous"]["minor_energy"] == 0, "full-circle case")
    require(arc_union(4, 2) == [(0, 1)], "small-N endpoint convention")
    rows = [run_sample(n, weights, validation) for n in targets]
    fits = {}
    for regime in REGIMES:
        fits[regime] = {}
        for kind in ("continuous", "cyclic"):
            fits[regime][kind] = {
                "all": power_fit(rows, regime, kind),
                "stratified_only": power_fit([r for r in rows if r["N"] in stratified], regime, kind),
            }
    validation.update({
        "passed": True, "prime_base_trial_division_through": LIMIT,
        "full_cover_test_N": 64, "C2_partial_product_cut": prime_cut,
        "C2_partial_product": partial, "C2_product_tail_abs_bound": 1 / (prime_cut - 1),
        "absolute_tolerance_per_sample": "2e-11 * max(1,total_energy); moment crosscheck: 2e-12",
    })
    result = {
        "definitions": {
            "log": "natural", "weights": "Lambda(p^j)=log(p), j>=1; ordered sums",
            "R_exact": "For each listed k use (2-[2*k=N])*log(base(k))*log(base(N-k)); sum. base(p^j)=p.",
            "main_term": "C2 times the exact rational in each row; C2=product over odd primes of 1-1/(p-1)^2",
            "C2_binary64": C2,
            "Q_siegel_walfisz": "max(2,floor(log(N)^2/2))",
            "Q_grh": "max(2,floor(sqrt(N)/log(N)))",
            "arc": "Union of closed torus intervals about reduced a/q, q<=Q; radius Q/(q*N)",
            "continuous": "Analytic Fourier moments of union times DFT coefficients; zero quadrature error in exact arithmetic.",
            "cyclic": "Uniform counting measure on Z/MZ, endpoints included; complementary finite masks.",
            "arithmetic": "R_exact and rational arc endpoints are symbolic; FFT, sin, logs and display values use binary64.",
            "fit": "Unweighted OLS of log(abs_I_minor) on 1 and log(N); positive observations only; descriptive.",
        },
        "sampling": {"seed": SEED, "stratified_targets": sorted(stratified), "anchors": sorted(anchors)},
        "validation": validation, "fits": fits, "samples": rows,
    }
    output = Path(__file__).resolve().with_name("results.json")
    # Keep large arrays of exact summation indices compact in an otherwise indented JSON document.
    formatted = json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2)
    formatted = re.sub(r'("left_prime_powers": )\[([\s\d,]+)\]',
                       lambda m: m[1] + "[" + " ".join(m[2].split()) + "]",
                       formatted)
    with tempfile.TemporaryDirectory(dir=output.parent) as temporary:
        staged = Path(temporary) / output.name
        staged.write_text(formatted + "\n", encoding="utf-8")
        staged.replace(output)
    print(f"Verified {len(rows)} targets and two arc choices; wrote {output.name}")
    for regime in REGIMES:
        print(regime, fits[regime]["continuous"]["all"])


if __name__ == "__main__":
    main()
