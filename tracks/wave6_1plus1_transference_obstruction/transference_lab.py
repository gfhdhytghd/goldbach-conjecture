"""Wave 6 Z2. Run with Python 3 and NumPy. Integer certificates are exact."""
from __future__ import annotations

import argparse
import json
import math
import random
from fractions import Fraction
from functools import cache
from pathlib import Path

import numpy as np


SIZES = (500, 1000, 2000, 4000)
SEED = 61023
MODULUS_LIMIT = 12
POWERS = (2.5, 3.0, 4.0)


def selector(n: int, method: str) -> tuple[np.ndarray, np.ndarray]:
    """M=2N. The window excludes the fixed point."""
    g = np.zeros(2 * n, dtype=np.int64)
    window = np.zeros_like(g)
    window[1:n] = 1
    window[n // 2] = 0
    rng = random.Random(SEED + n)
    for i in range(1, n // 2):
        j = i - 1
        if method == "rudin_shapiro":
            left = (j & (j >> 1)).bit_count() % 2 == 0
        elif method == "seeded_pairs":
            left = bool(rng.getrandbits(1))
        else:
            raise ValueError(method)
        g[i if left else n - i] = 1
    assert np.array_equal(g[1:n] + g[n-1:0:-1], window[1:n])
    return g, window


@cache
def divisors(n: int) -> tuple[int, ...]:
    small = [d for d in range(1, math.isqrt(n) + 1) if n % d == 0]
    return tuple(sorted(set(small) | {n // d for d in small}))


@cache
def mobius(n: int) -> int:
    if n == 1:
        return 1
    return -sum(mobius(d) for d in divisors(n) if d < n)


@cache
def phi(n: int) -> int:
    return sum((n // d) * mobius(d) for d in divisors(n))


def monic_divmod(poly: list[int], monic: tuple[int, ...]) -> tuple[list[int], list[int]]:
    degree = len(monic) - 1
    work = poly.copy()
    quotient = [0] * max(0, len(poly) - degree)
    terms = [(j, c) for j, c in enumerate(monic) if c]
    assert monic[-1] == 1
    for i in reversed(range(len(quotient))):
        lead = work[i + degree]
        if lead:
            quotient[i] = lead
            for j, c in terms:
                work[i + j] -= lead * c
    return quotient, work[:degree]


@cache
def cyclotomic(n: int) -> tuple[int, ...]:
    poly = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        poly, remainder = monic_divmod(poly, cyclotomic(d))
        assert not any(remainder)
    assert len(poly) == 1 + phi(n)
    return tuple(poly)


def exact_product(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    # This l1 bound also bounds all intermediate sums of signed products.
    assert sum(abs(int(x)) for x in a) * sum(abs(int(x)) for x in b) < 2**63
    return np.convolve(a, b)


@cache
def ramanujan_row(d: int) -> tuple[int, ...]:
    def entry(j: int) -> int:
        k = d // math.gcd(d, j)
        return mobius(k) * (phi(d) // phi(k))
    return tuple(entry(j) for j in range(d))


def orbit_trace(d: int, coeff: np.ndarray, target: int) -> int:
    row = ramanujan_row(d)
    return sum(int(c) * row[(j - target) % d] for j, c in enumerate(coeff))


def exact_dft(g: np.ndarray, n: int, approx: np.ndarray) -> tuple[dict, int, int, float]:
    """All frequencies via Galois orbits. Reconstruct two inverse coefficients by traces."""
    m = len(g)
    occupied = np.flatnonzero(g)
    orbits = {}
    traces = [0, 0]
    max_error = 0.0
    covered = 0
    for d in divisors(m):
        folded = np.bincount(occupied % d, minlength=d).tolist()
        _, reduced = monic_divmod(folded, cyclotomic(d))
        poly = np.asarray(reduced, dtype=np.int64)
        orbits[str(d)] = " ".join(map(str, reduced))
        square = exact_product(poly, poly)
        traces[0] += orbit_trace(d, square, n)
        traces[1] += orbit_trace(d, exact_product(square, poly), 3*n//2)
        units = np.array([a for a in range(d) if math.gcd(a, d) == 1])
        embeddings = np.fft.ifft(poly, n=d) * d
        error = max(abs(embeddings[units] - approx[(m//d)*units]))
        max_error = max(float(error), max_error)
        covered += len(units)
    assert covered == m and all(z % m == 0 for z in traces)
    return orbits, traces[0]//m, traces[1]//m, max_error


def progression_statistics(centered_twice: np.ndarray, n: int) -> dict:
    """All intervals inside every residue class mod 1..W, including singletons."""
    log_n = math.log(n)
    best = {"interval": 0.0, "full_class": 0.0, "subprogression": 0.0}
    for q in range(1, MODULUS_LIMIT + 1):
        for first in range(1, q + 1):
            terms = centered_twice[first:n:q]
            prefix = np.concatenate(([0], terms.cumsum()))
            full = abs(int(prefix[-1])) / (2 * math.sqrt(len(terms) * log_n))
            best["full_class"] = max(best["full_class"], full)
            for length in range(1, len(terms) + 1):
                dev2 = int(np.abs(prefix[length:] - prefix[:-length]).max())
                ratio = dev2 / (2 * math.sqrt(length * log_n))
                best["subprogression"] = max(best["subprogression"], ratio)
                if q == 1:
                    best["interval"] = max(best["interval"], ratio)
    return best


def prime_weights(n: int) -> np.ndarray:
    is_prime = np.ones(n, dtype=bool)
    is_prime[:2] = False
    for p in range(2, math.isqrt(n - 1) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = False
    theta = np.zeros(n)
    primes = np.flatnonzero(is_prime)
    theta[primes] = np.log(primes)
    return theta


def bilinear_probe(g: np.ndarray, n: int) -> dict:
    """True prime log weight versus the selector in the identical bilinear block."""
    theta = prime_weights(n)
    lower = max(2, math.isqrt(n) // 2)
    pairs = [(d, m) for d in range(lower, 2*lower) for m in range(lower, 2*lower)
             if d*m < n]
    products = np.array([d*m for d, m in pairs])
    signs = np.array([mobius(d) * mobius(m) for d, m in pairs])
    report = {"factor_interval": [lower, 2*lower - 1], "ordered_factor_pairs": len(pairs)}
    for name, weight in (("selector", g[:n]), ("true_prime_log", theta)):
        centered = weight / (weight[1:n].sum() / (n - 1)) - 1
        report[name] = {
            "unshifted_positive_products": int(np.count_nonzero(weight[products])),
            "unshifted_signed_centered_mean": float(np.mean(signs * centered[products])),
            "reflected_signed_centered_mean": float(np.mean(signs * centered[n-products])),
        }
    assert report["true_prime_log"]["unshifted_positive_products"] == 0
    return report


def moment(spectrum: np.ndarray, n: int) -> dict:
    return {str(p): float(np.sum((np.abs(spectrum) / n) ** p)) for p in POWERS}


def row(n: int, method: str) -> dict:
    m = 2*n
    k = n//2 - 1
    g, window = selector(n, method)
    h2 = 2*g - window
    hat = np.fft.ifft(g) * m
    model_hat = np.fft.ifft(window) * (m/2)
    residual_hat = hat - model_hat
    square = exact_product(g[:n], g[:n])
    t = 3*n//2
    triple = sum(int(square[t - i]) for i in np.flatnonzero(g))
    binary = int(g[1:n] @ g[n-1:0:-1])
    orbits, binary_inverse, triple_inverse, error = exact_dft(g, n, hat)
    assert int(g.sum()) == k and binary == binary_inverse == 0
    assert triple == triple_inverse and triple > n*n//16
    assert int(h2[1:n] @ h2[n-1:0:-1]) == -2*k
    assert int(window[1:n] @ h2[n-1:0:-1]) == 0
    assert error < 1e-8
    scale = math.sqrt(n * math.log(n))
    centered_sup = float(np.abs(residual_hat).max())
    assert centered_sup < 4*scale
    delta = 0.05
    large = np.abs(hat) >= delta*n
    assert np.array_equal(large[1:], large[:0:-1])
    target_phase = np.where(np.arange(m) % 2 == 0, 1, -1)
    summands = (hat**2 * target_phase).real / m
    major = float(summands[large].sum())
    minor = float(summands[~large].sum())
    assert abs(major + minor - binary) < 1e-8
    return {
        "N": n, "M": m, "method": method, "seed": SEED + n if method == "seeded_pairs" else None,
        "mass": k, "interval_size": n - 1, "punctured_interval_size": 2*k,
        "binary": binary, "ternary": triple, "ternary_over_N_squared": triple / n**2,
        "binary_from_exact_dft": binary_inverse, "ternary_from_exact_dft": triple_inverse,
        "model_binary": k/2, "mixed_model_residual_binary": 0, "residual_binary": -k/2,
        "centered_spectral_max": centered_sup, "centered_max_over_sqrt_N_log_N": centered_sup/scale,
        "raw_nonzero_spectral_max_over_N": float(np.abs(hat[1:]).max() / n),
        "lp_power_sums": moment(hat, n), "model_lp_power_sums": moment(model_hat, n),
        "centered_lp_power_sums": moment(residual_hat, n),
        "centered_l2_energy_over_N_squared": m*k / (2*n*n),
        "large_spectrum": {"delta": delta, "size": int(large.sum()), "major_div_M": major,
                           "signed_tail_div_M": minor},
        "local_discrepancy_over_sqrt_H_log_N": progression_statistics(h2, n),
        "type_II_probe": bilinear_probe(g, n),
        "max_complex_embedding_error": error, "exact_dft_orbits": orbits,
    }


def exact_modulus_examples(w: int = 7) -> dict:
    """Every small residue class has its exact expected count in both examples."""
    lcm = math.lcm(*range(1, w+1))
    k = 4*lcm
    n = 2*k+2
    lower = set(range(1, k+1))
    balanced = set()
    rng = random.Random(SEED)
    for base in range(1, k+1, 2*lcm):
        for offset in range(lcm):
            a, b = base+offset, base+offset+lcm
            balanced.update((a, n-b) if rng.getrandbits(1) else (n-a, b))
    for support in (lower, balanced):
        assert len(support) == k and all(n-i not in support for i in support)
        for q in range(1, w+1):
            counts = np.bincount([i % q for i in support], minlength=q)
            assert np.all(counts == k//q)
    # The Fourier support of the Fejer kernel consists of differences of two
    # indices in [0,bandwidth). Every nontrivial small-denominator test misses it.
    bandwidth = lcm // w
    for q in range(2, w+1):
        for a in range(1, q):
            r = a*(lcm//q)
            assert min(r, lcm-r) >= bandwidth
    kernel = np.zeros(lcm)
    kernel[:bandwidth] = 1
    probability = np.abs(np.fft.ifft(kernel)*lcm)**2 / (lcm*bandwidth)
    midpoint = n//2
    probability = np.roll(probability, midpoint % lcm)
    weight = np.zeros(n)
    weight[list(balanced)] = 1
    for a in range(lcm):
        if a == midpoint % lcm:
            weight[midpoint] += probability[a]/2
        else:
            indices = np.arange(a or lcm, n, lcm)
            vacant = indices[weight[indices] == 0]
            assert len(vacant) == k//lcm
            weight[vacant] += probability[a] / (2*len(vacant))
    target_mass = Fraction(n-1, 2)
    min_binary = (1 - Fraction(1, 2*w))**2
    assert abs(weight.sum() - float(target_mass)) < 1e-9
    assert float(weight.min()) >= 0 and float(weight.max()) <= 1
    max_error = 0.0
    for q in range(1, w+1):
        masses = np.bincount(np.arange(n) % q, weights=weight, minlength=q)
        max_error = max(max_error, float(np.abs(masses-float(target_mass/q)).max()))
    measured = float(weight[1:n] @ weight[n-1:0:-1])
    assert max_error < 1e-9 and abs(measured - float(min_binary)) < 1e-12
    return {
        "W": w, "lcm": lcm, "N": n, "mass_each": k, "binary_each": 0,
        "exact_counts_in_each_class": {q: k//q for q in range(1, w+1)},
        "exact_raw_modular_half_density": {
            "fejer_bandwidth": bandwidth, "full_interval_mass": str(target_mass),
            "exact_minimum_binary": str(min_binary), "floating_binary": measured,
            "max_floating_residue_mass_error": max_error,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    rows = [row(n, method) for n in SIZES for method in ("rudin_shapiro", "seeded_pairs")]
    result = {
        "convention": "hat(+), unnormalised; inverse divides by M; e(t)=exp(2*pi*i*t)",
        "dense_model": "1/2 on [1,N-1] except N/2, zero elsewhere",
        "exact_dft_format": "key d=order, ascending signed integer coefficients of P mod Phi_d, "
                            "space-separated; r=(M/d)*a maps to P(exp(2*pi*i*a/d)); DC at d=1",
        "tested_residue_moduli": [1, MODULUS_LIMIT], "exact_modulus_examples": exact_modulus_examples(),
        "rows": rows,
    }
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False) + "\n")
    for x in rows:
        print(x["N"], x["method"], x["binary"], x["ternary"],
              round(x["centered_max_over_sqrt_N_log_N"], 4), x["lp_power_sums"])


if __name__ == "__main__":
    main()
