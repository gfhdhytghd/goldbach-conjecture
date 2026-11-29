#!/usr/bin/env python3
"""Recompute AA4's exhaustive finite checks and compact coefficient tables."""

import argparse
import hashlib
import json
import math
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

FIRST, LAST = 64, 20_000
PRODUCT_LIMIT = 1_000_000
NAMES = ("aa", "ar", "rb", "bb", "rr")
SAMPLE = {64, 256, 1000, 5000, 10000, 19998, 20000}
RESULT = Path(__file__).with_name("results.json")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes((limit - start) // p + 1)
    return flags


def integer_root(n, exponent):
    """Largest m such that m**exponent <= n, including exact powers."""
    low, high = 0, 1 << ((n.bit_length() + exponent - 1) // exponent)
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**exponent <= n:
            low = middle
        else:
            high = middle
    require(low**exponent <= n < (low + 1)**exponent, "integer root")
    return low


def pack(flags):
    octets = bytearray((LAST + 8) // 8)
    for n, hit in enumerate(flags):
        if hit:
            octets[n // 8] |= 1 << (n % 8)
    return int.from_bytes(octets, "little")


@dataclass(frozen=True)
class Mask:
    forward: int
    reflected: int  # bit j represents the original integer LAST-j

    @classmethod
    def from_flags(cls, flags):
        return cls(pack(flags), pack(reversed(flags)))


def threshold_masks(z, primes):
    # Independent constructions: erase multiples, and enumerate sorted prime pairs.
    rough = bytearray(b"\x01") * (LAST + 1)
    rough[:2] = b"\x00\x00"
    for p in primes[:bisect_left(primes, z)]:
        rough[p::p] = bytes(LAST // p)
    products = bytearray(LAST + 1)
    for j in range(bisect_left(primes, z), bisect_right(primes, math.isqrt(LAST))):
        p = primes[j]
        for q in primes[j:bisect_right(primes, LAST // p)]:
            require(not products[p * q], f"nonunique sorted factors of {p*q}")
            products[p * q] = 1
    return Mask.from_flags(rough), Mask.from_flags(products)


def interval_mask(low, high):
    if high < low:
        return 0
    return ((1 << (high - low + 1)) - 1) << low


def counts_at(n, z, a, r, b):
    window = interval_mask(z, n - z)
    pairings = ((a, a), (a, r), (r, b), (b, b), (r, r))

    def ordered(f, g):
        return (window & f.forward & (g.reflected >> (LAST - n))).bit_count()

    counts = tuple(ordered(f, g) for f, g in pairings)
    aa, ar, rb, bb, rr = counts
    context = f"N={n}, z={z}"
    require(z**3 > n and 2*z < n, "cutoff " + context)
    require(not (window & a.forward & b.forward), "disjointness " + context)
    require(not (window & (r.forward ^ (a.forward | b.forward))), "partition " + context)
    require(not (interval_mask(z, n//z) & (a.forward ^ r.forward)), "factor window " + context)
    require(aa == ar - rb + bb == rr - 2*rb + bb, "switching " + context)
    require(aa >= rr - 2*rb, "rough-pair inequality " + context)
    if n <= 256 or n in SAMPLE:
        direct = tuple(sum(((f.forward >> i) & 1) * ((g.forward >> (n - i)) & 1)
                           for i in range(z, n - z + 1)) for f, g in pairings)
        require(counts == direct, "direct convolution " + context)
    return counts


def series_certificate():
    # log 2 = 2*atanh(1/3). Bound every omitted denominator below by the first.
    x, terms = Fraction(1, 3), 12
    lower = 2 * sum(x**(2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * x**(2*terms + 1) / ((2*terms + 1) * (1 - x*x))
    upper = lower + tail
    margin_low, margin_high = (1-upper)**2, (1-lower)**2
    require(Fraction("0.693147180") < lower < upper < Fraction("0.693147181"), "log enclosure")
    require(Fraction("0.09415865") < margin_low < margin_high < Fraction("0.09415866"),
            "squared margin enclosure")
    return {
        "atanh_argument": "1/3", "terms": terms, "tail_upper": str(tail),
        "log2_interval": [str(lower), str(upper)],
        "square_interval": [str(margin_low), str(margin_high)],
        "square_decimal_outer_interval": ["0.09415865", "0.09415866"],
    }


def verify_by_polynomials(tables):
    """Independently recover each integer row from additive polynomial products."""
    least = list(range(LAST + 1))
    omega = [0] * (LAST + 1)
    for m in range(2, LAST + 1):
        for d in range(2, math.isqrt(m) + 1):
            if m % d == 0:
                least[m] = d
                break
        omega[m] = 1 + omega[m // least[m]]

    # Each raw coefficient is at most LAST+1; the power-of-two base prevents carries.
    width = ((LAST + 1).bit_length() + 7) // 8

    @lru_cache(maxsize=1)
    def products(z):
        def encode(factor_count):
            digits = bytearray(width * (LAST + 1))
            for m in range(z, LAST + 1):
                if least[m] >= z and (factor_count is None or omega[m] == factor_count):
                    digits[width * m] = 1
            return int.from_bytes(digits, "little")

        a, r, b = encode(1), encode(None), encode(2)
        return tuple(p.to_bytes(width * (2*LAST + 1), "little")
                     for p in (a*a, a*r, r*b, b*b, r*r))

    for t in tables:
        u, v = map(int, t["gamma"].split("/"))
        z, digest = 1, hashlib.sha256()
        for n in range(FIRST, LAST + 1, 2):
            while z**v <= n**u:
                z += 1
            start = width * n
            values = (int.from_bytes(p[start:start + width], "little") for p in products(z))
            digest.update((",".join(map(str, (n, z, *values))) + "\n").encode("ascii"))
        require(digest.hexdigest() == t["exact_row_sha256"],
                f'independent polynomial convolution at gamma={t["gamma"]}')


def get_normalizers(primes):
    log_product = math.fsum(math.log1p(-1/(p-1)**2) for p in primes if p > 2)
    c2_truncated = math.exp(log_product)
    local_factors = [1.0] * (LAST + 1)
    for p in primes[1:bisect_right(primes, LAST)]:
        factor = (p-1)/(p-2)
        for n in range(p, LAST + 1, p):
            local_factors[n] *= factor
    scale = {n: 2*c2_truncated*local_factors[n]*n/math.log(n)**2
             for n in range(FIRST, LAST + 1, 2)}
    return c2_truncated, scale


def antipodal_example(n, z, r):
    pool = {i for i in range(z, n-z+1)
            if (r.forward >> i) & 1 and (r.forward >> (n-i)) & 1}
    left = {i for i in pool if i < n-i}
    right = {n-i for i in left}
    active = left | right
    pairs = ((left, left), (left, active), (active, right), (right, right), (active, active))
    counts = tuple(sum(n-i in second for i in first) for first, second in pairs)
    k = len(left)
    require(counts == (0, k, k, 0, 2*k), "antipodal example")
    return {"N": n, "z": z, "arithmetic_intersection": sorted(pool), "left": sorted(left),
            "right": sorted(right), "removed_fixed_points": sorted(pool-active),
            "artificial_counts": dict(zip(NAMES, counts))}


def table(numerator, denominator, a, masks, scale):
    gamma = numerator/denominator
    integral = math.log((1-gamma)/gamma)
    heuristic = (1, 1+integral, integral+integral**2, integral**2, (1+integral)**2)
    digest = hashlib.sha256()
    rows, samples = [], []
    for n in range(FIRST, LAST + 1, 2):
        z = integer_root(n**numerator, denominator) + 1
        r, b = masks(z)
        values = counts_at(n, z, a, r, b)
        digest.update((",".join(map(str, (n, z, *values))) + "\n").encode("ascii"))
        rows.append((n, values))
        if n in SAMPLE:
            samples.append({"N": n, "z": z, "counts": dict(zip(NAMES, values)),
                            "normalized": {k: round(v/scale[n], 8) for k, v in zip(NAMES, values)}})

    def summarize(start):
        sub = [(n, v) for n, v in rows if n >= start]
        weight = math.fsum(scale[n] for n, _ in sub)
        totals = [sum(v[j] for _, v in sub) for j in range(len(NAMES))]
        return {
            "N_interval": [start, LAST], "number_of_even_N": len(sub),
            "exact_count_sums": dict(zip(NAMES, totals)),
            "mean_of_normalized_counts": {
                k: round(math.fsum(v[j]/scale[n] for n, v in sub)/len(sub), 8)
                for j, k in enumerate(NAMES)},
            "ratio_of_sums": {k: round(v/weight, 8) for k, v in zip(NAMES, totals)},
            "min_aa": min(v[0] for _, v in sub), "N_with_zero_bb": sum(v[3] == 0 for _, v in sub),
        }

    return {"gamma": f"{numerator}/{denominator}", "I": round(integral, 12),
            "heuristic_coefficients": {k: round(v, 8) for k, v in zip(NAMES, heuristic)},
            "endpoint_sieve_coefficients": {"ar_lower": round(2*integral, 8),
                                           "rb_upper": round(2*integral, 8)},
            "case_count": len(rows), "exact_row_sha256": digest.hexdigest(),
            "summaries": [summarize(FIRST), summarize(10_000)], "samples": samples}


def compute():
    flags = prime_flags(PRODUCT_LIMIT)
    all_primes = [i for i, prime in enumerate(flags) if prime]
    primes = all_primes[:bisect_right(all_primes, LAST)]
    prime_mask = Mask.from_flags(flags[:LAST+1])
    masks = lru_cache(maxsize=None)(lambda z: threshold_masks(z, primes))
    c2, scale = get_normalizers(all_primes)
    return {
        "scope": {"first_even": FIRST, "last_even": LAST, "step": 2,
                  "cutoffs": "integer_root(N**numerator, denominator) + 1",
                  "ordered_count_columns": list(NAMES),
                  "digest_encoding": "ASCII N,z,aa,ar,rb,bb,rr followed by LF, increasing even N"},
        "empirical_normalizer": {"scale": "2*C2*product_{p|N,p>2}((p-1)/(p-2))*N/log(N)^2",
                                 "C2_partial_product": round(c2, 12), "prime_cutoff": PRODUCT_LIMIT,
                                 "one_minus_C2_over_partial_upper": f"1/{PRODUCT_LIMIT-1}",
                                 "precision": "binary64 for descriptive ratios only"},
        "margin_certificate": series_certificate(),
        "thresholds": [table(1, 3, prime_mask, masks, scale), table(2, 5, prime_mask, masks, scale)],
        "antipodal_examples": [antipodal_example(n, 3, masks(3)[0]) for n in (8, 10)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="recompute and compare with results.json")
    mode.add_argument("--write", action="store_true", help="regenerate results.json")
    args = parser.parse_args()
    results = compute()
    if args.write:
        RESULT.write_text(json.dumps(results, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    else:
        require(results == json.loads(RESULT.read_text(encoding="utf-8")), "results.json differs")
        verify_by_polynomials(results["thresholds"])
        print("independent polynomial convolution reproduced both complete row digests")
    for t in results["thresholds"]:
        print(f'gamma={t["gamma"]} cases={t["case_count"]} sha256={t["exact_row_sha256"]}')
    print(f"rational certificate and antipodal examples verified; {RESULT.stat().st_size} bytes")


if __name__ == "__main__":
    main()
