#!/usr/bin/env python3
"""Rebuild or independently verify the AC4 integer-convolution certificates."""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path


RESULT = Path(__file__).with_name("results.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes_through(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = bytes((limit - start) // p + 1)
    return prime


def buchstab_lower(lo, hi, z, prime):
    """First negative truncation: keep S1 minus S2 from two Buchstab steps."""
    w = isqrt(hi)
    require(2 <= z <= w < lo, "the small primes must lie below the support")
    rough = bytearray([1]) * (hi + 1)
    for p in range(2, z):
        if prime[p]:
            rough[p::p] = bytes(hi // p)
    weight = list(rough[lo:hi + 1])
    for p in range(z, w + 1):
        if prime[p]:
            for n in range(((lo + p - 1) // p) * p, hi + 1, p):
                weight[n - lo] -= rough[n // p]
    return weight


def factor(n):
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def prefix(values):
    sums = [0]
    for v in values:
        sums.append(sums[-1] + v)
    return sums


def convolve(a, b):
    """Exact signed polynomial product by a carry-free unsigned product and two offsets."""
    off_a = max(0, -min(a))
    off_b = max(0, -min(b))
    sa, sb = prefix(a), prefix(b)
    bound = min(len(a), len(b)) * (max(a) + off_a) * (max(b) + off_b)
    width = max(1, (bound.bit_length() + 7) // 8)

    def pack(values, off):
        digits = b"".join((v + off).to_bytes(width, "little") for v in values)
        return int.from_bytes(digits, "little")

    count = len(a) + len(b) - 1
    raw = (pack(a, off_a) * pack(b, off_b)).to_bytes(count * width, "little")
    coefficients = []
    for s in range(count):
        left, right = max(0, s + 1 - len(b)), min(s + 1, len(a))
        asum = sa[right] - sa[left]
        bsum = sb[s - left + 1] - sb[s - right + 1]
        digit = int.from_bytes(raw[s * width:(s + 1) * width], "little")
        coefficients.append(digit - off_b * asum - off_a * bsum - (right - left) * off_a * off_b)
    return coefficients


def direct(a, b, s):
    return sum(a[i] * b[s - i] for i in range(max(0, s + 1 - len(b)), min(len(a), s + 1)))


def census(lo, hi, z, prime):
    f = list(prime[lo:hi + 1])
    rho = buchstab_lower(lo, hi, z, prime)
    require(all(r <= p for r, p in zip(rho, f)), "pointwise lower bound")
    ff, fr, rr = convolve(f, f), convolve(f, rho), convolve(rho, rho)
    require(all(a <= b for a, b in zip(fr, ff)), "asymmetric convolution inequality")
    failures = [s for s, r in enumerate(rr) if r > ff[s]]
    witnesses = []
    for s in failures:
        n = 2 * lo + s
        if n % 2 == 0 and ff[s] == 0:
            witnesses.append({"N": n, "prime_prime": ff[s], "prime_lower": fr[s], "lower_lower": rr[s]})
            if len(witnesses) == 3:
                break
    checks = set(range(len(ff))) if hi - lo < 100 else {
        0, 1, len(ff) // 5, len(ff) // 2, len(ff) - 2, len(ff) - 1,
        *(row["N"] - 2 * lo for row in witnesses)
    }
    for s in checks:
        for a, b, actual in ((f, f, ff), (f, rho, fr), (rho, rho, rr)):
            require(direct(a, b, s) == actual[s], "independent reflected-summand count")
    triples = {}
    for i, value in enumerate(rho):
        if value not in (-1, -2) or str(value) in triples:
            continue
        factors = factor(lo + i)
        if len(factors) == 3:
            triples[str(value)] = {"n": lo + i, "prime_factors_with_multiplicity": factors}
    return {
        "support_inclusive": [lo, hi], "rough_cutoff": z, "last_sieving_candidate": isqrt(hi),
        "prime_count": sum(f), "lower_mass": sum(rho), "negative_positions": sum(v < 0 for v in rho),
        "three_factor_examples": triples, "all_targets_inclusive": [2 * lo, 2 * hi],
        "targets_checked": len(ff), "asymmetric_violations": 0,
        "strict_asymmetric_gaps": sum(a < b for a, b in zip(fr, ff)),
        "symmetric_violations": len(failures), "even_zero_prime_witnesses": witnesses,
        "independently_recounted_targets": len(checks),
    }


def fraction_checks():
    F = Fraction

    def chain(values):
        cross = [b.numerator * a.denominator - a.numerator * b.denominator
                 for a, b in zip(values, values[1:])]
        require(all(d > 0 for d in cross), "strict rational order")
        return {"values": list(map(str, values)), "positive_cross_differences": cross}

    products = [(F(21, 40), F(8, 33), F(7, 55)), (F(17, 30), F(8, 33), F(68, 495)),
                (F(17, 30), F(1, 3), F(17, 90)), (F(7, 12), F(1, 3), F(7, 36)),
                (F(21, 40), F(1, 9), F(7, 120))]
    require(all(a * b == c for a, b, c in products), "threshold product")
    triple = (F(43, 100), F(3, 10), F(27, 100))
    subsets = sorted(sum(group) for size in (1, 2) for group in combinations(triple, size))
    theta = F(71, 125)
    require(sum(triple) == 1 and F(17, 30) < theta < F(4, 7), "test exponent")
    require(F(3, 7) < triple[0] and F(2, 7) < triple[1] and
            4 * triple[0] + triple[1] < F(16, 7), "BH Lemma 3.3")
    require(triple[1] + 2 * triple[2] > F(4, 7), "BH condition (3.20)")
    require(not any(1 - theta <= t <= theta for t in subsets), "new Type II gap")
    witness = {"theta": str(theta), "factor_exponents": list(map(str, triple)),
               "nontrivial_subproduct_exponents": list(map(str, subsets)),
               "old_balanced_interval": ["3/7", "4/7"],
               "new_balanced_interval": [str(1 - theta), str(theta)]}
    return {"centered_type_II_obstruction": witness, "products": [[str(a), str(b), str(c)] for a, b, c in products],
            "localized": chain([F(7, 55), F(68, 495), F(17, 90), F(7, 36)]),
            "centered": chain([F(11, 20), F(17, 30), F(7, 12), F(3, 5)]),
            "baker_harman": chain([F(17, 30), F(4, 7), F(7, 12)]),
            "unrestricted_existence": chain([F(7, 120), F(11, 180), F(7, 108), F(11, 160),
                                             F(11, 90), F(7, 55)])}


def generate():
    cases = [(380, 388, 5), (225, 499, 5), (24001, 25019, 7), (225, 50000, 5)]
    prime = primes_through(max(hi for _, hi, _ in cases))
    rows = [census(lo, hi, z, prime) for lo, hi, z in cases]
    require(any(w == {"N": 770, "prime_prime": 0, "prime_lower": 0, "lower_lower": 4}
                for w in rows[0]["even_zero_prime_witnesses"]), "770 counterexample")
    require(set(rows[-1]["three_factor_examples"]) == {"-1", "-2"}, "both P3 defects")
    return {"weight": "S1(n)=1_(n z-rough); S2 sums 1_(n/p z-rough) once per prime divisor z<=p<=sqrt(hi); rho=S1-S2 on the support, zero elsewhere",
            "certificates": fraction_checks(), "intervals": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and compare with results.json")
    args = parser.parse_args()
    report = generate()
    if args.verify:
        require(json.loads(RESULT.read_text()) == report, "stored results differ")
        print(f"Verified {sum(row['targets_checked'] for row in report['intervals'])} interval/target cases.")
    else:
        RESULT.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
