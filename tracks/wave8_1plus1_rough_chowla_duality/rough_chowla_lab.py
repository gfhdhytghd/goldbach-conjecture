#!/usr/bin/env python3
"""Finite ordered Goldbach convolutions and rational certificates. Standard library only."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

FIRST, LAST = 64, 20_000
GAMMAS = (Q(7, 20), Q(2, 5), Q(9, 20))
NAMES = ("aa", "ab", "bb", "ar", "rb", "rr", "ss")
OUTPUT = Path(__file__).with_name("results.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cutoff(n, gamma):
    """Smallest z satisfying z**den >= n**num. Equality is admissible."""
    target = n**gamma.numerator
    lo, hi = 1, isqrt(n) + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**gamma.denominator < target:
            lo = mid + 1
        else:
            hi = mid
    return lo


def sieve_tables():
    prime = bytearray([1]) * (LAST + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(LAST) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((LAST - p*p) // p + 1)
    primes = [p for p in range(2, LAST + 1) if prime[p]]
    small = [0] * (LAST + 1)
    omega = [0] * (LAST + 1)
    for i, p in enumerate(primes):
        power = p
        while power <= LAST:
            for m in range(power, LAST + 1, power):
                omega[m] += 1
            power *= p
        if p*p <= LAST:
            stop = bisect_left(primes, LAST // p + 1)
            for q in primes[i:stop]:
                small[p*q] = p
    return prime, primes, small, omega


def trial_tables():
    """Independent primality, least factor and multiplicity from trial division."""
    least, omega = [0] * (LAST + 1), [0] * (LAST + 1)
    for m in range(2, LAST + 1):
        rem, d = m, 2
        while d*d <= rem:
            while rem % d == 0:
                least[m] = least[m] or d
                omega[m] += 1
                rem //= d
            d += 1
        if rem > 1:
            least[m] = least[m] or rem
            omega[m] += 1
    return least, omega


def encode_mask(indices, limit):
    forward = reverse = 0
    for m in indices:
        forward |= 1 << m
        reverse |= 1 << (limit - m)
    return forward, reverse


def count_group(z, targets, tables):
    prime, primes, small, omega = tables
    limit = targets[-1]
    rough = bytearray([1]) * (limit + 1)
    for p in primes:
        if p >= z:
            break
        rough[p::p] = bytes(limit // p)
    span = range(z, limit + 1)
    a = encode_mask((m for m in span if prime[m]), limit)
    b = encode_mask((m for m in span if small[m] >= z), limit)
    r = encode_mask((m for m in span if rough[m]), limit)
    neg = encode_mask((m for m in span if rough[m] and omega[m] % 2), limit)
    pos = encode_mask((m for m in span if rough[m] and omega[m] % 2 == 0), limit)
    mismatch = (r[0] ^ (a[0] | b[0])) | (a[0] & b[0]) | (neg[0] ^ a[0]) | (pos[0] ^ b[0])
    rows = []
    for n in targets:
        require(z**3 > n and 2*z < n and mismatch % (1 << (n-z+1)) == 0,
                f"window partition at {n=}, {z=}")
        shift = limit - n

        def conv(f, g):
            return (f[0] & (g[1] >> shift)).bit_count()

        aa, ab, bb = conv(a, a), conv(a, b), conv(b, b)
        ar, rb, rr = conv(a, r), conv(r, b), conv(r, r)
        ss = conv(pos, pos) + conv(neg, neg) - conv(pos, neg) - conv(neg, pos)
        require(2*(aa+bb) == rr+ss and aa-bb == ar-rb and 4*aa == 2*(ar-rb)+rr+ss
                and rr-ss == 4*ab and -rr <= ss <= rr, f"finite convolution at {n=}, {z=}")
        rows.append((n, z, aa, ab, bb, ar, rb, rr, ss))
    return rows


def polynomial_rows(z, targets, trial):
    """Signed integer polynomials in base 65536, with a unique balanced digit expansion."""
    limit = targets[-1]
    least, omega = trial
    buffers = [bytearray(2*(limit + 1)) for _ in range(5)]
    a, b, r, plus, minus = buffers
    for m in range(z, limit + 1):
        if least[m] < z:
            continue
        r[2*m] = 1
        if omega[m] == 1:
            a[2*m] = 1
        if omega[m] == 2:
            b[2*m] = 1
        (minus if omega[m] % 2 else plus)[2*m] = 1
    a, b, r, plus, minus = (int.from_bytes(buf, "little") for buf in buffers)
    s = plus - minus
    polys = (a*a, a*b, b*b, a*r, r*b, r*r, s*s)
    require(2*(limit+1) < 65535, "insufficient coefficient separation")
    for n in targets:
        # Round P / base**n to the nearest integer before reducing modulo the base.
        digits = [(((p >> (16*n-1)) + 1) >> 1) & 65535 for p in polys]
        yield (n, z, *(d if d < 32768 else d-65536 for d in digits))


def log_interval(gamma, terms=16):
    """I=2 atanh(1-2 gamma). Strict lower and geometric upper bounds."""
    x = 1 - 2*gamma
    require(0 < x < 1, "log series requires 0 < 1-2 gamma < 1")
    lo = 2*sum(x**(2*j+1)/(2*j+1) for j in range(terms))
    tail = 2*x**(2*terms+1)/((2*terms+1)*(1-x*x))
    return lo, lo + tail


def bv_poly(i):
    return i*i - 4*i + 1


def certificates():
    low, high = Q(267949, 10**6), Q(267950, 10**6)
    require(0 < 2-high and (2-high)**2 < 3 < (2-low)**2, "lower quadratic root")
    require((2-low)**2-3 == bv_poly(low) and (2-high)**2-3 == bv_poly(high),
            "quadratic factorization")
    # Polynomial coefficients in ascending powers of I for model total minus BV loss.
    coefficients = (1+1, 2-2-8, 1+1)
    require(coefficients == (2, -8, 2), "polynomial identity")
    g0, g1 = Q(4334106, 10**7), Q(4334107, 10**7)
    l0, h0 = log_interval(g0)
    l1, h1 = log_interval(g1)
    require(0 < l1 < h1 < l0 < h0 < 1 and bv_poly(l0) < 0 < bv_poly(h1),
            "strict gamma bracket")
    return {
        "I_root": "2-sqrt(3)", "I_bracket": [str(low), str(high)],
        "squared_complements_minus_three": [str(bv_poly(low)), str(bv_poly(high))],
        "model_total_minus_BV_coefficients_constant_linear_quadratic": coefficients,
        "gamma_root": "1/(1+exp(2-sqrt(3)))", "gamma_bracket": [str(g0), str(g1)],
        "log_at_gamma_bracket_endpoints": [[str(l0), str(h0)], [str(l1), str(h1)]],
        "log_series_terms": 16,
    }


def decimal(q, places=9):
    """Round exact values to decimal strings, using ties to even."""
    scale = 10**places
    k = round(q * scale)
    return f"{'-' if k < 0 else ''}{abs(k)//scale}.{abs(k)%scale:0{places}d}"


def summarize(rows):
    sums = dict(zip(NAMES, map(sum, zip(*(row[2:] for row in rows)))))
    ratios = [(Q(row[-1], row[-2]), row[0]) for row in rows if row[-2]]
    result = {
        "targets": len(rows), "range_even_inclusive": [rows[0][0], rows[-1][0]],
        "ordered_count_sums": sums, "zero_denominators": len(rows) - len(ratios),
        "zero_window_prime_pair_counts": sum(row[2] == 0 for row in rows),
    }
    if ratios:
        mean = sum(r for r, _ in ratios) / len(ratios)
        low, high = min(ratios), max(ratios, key=lambda pair: pair[0])
        result.update({
            "mean_per_target_rho_exact": str(mean), "mean_per_target_rho_decimal": decimal(mean),
            "pooled_rho_exact": str(Q(sums["ss"], sums["rr"])),
            "minimum_rho_first_target": [str(low[0]), low[1]],
            "maximum_rho_first_target": [str(high[0]), high[1]],
        })
    return result


def compute():
    tables, trial = sieve_tables(), trial_tables()
    report = {
        "fields_in_hashed_rows": ["N", "ceil(N^gamma)", *NAMES],
        "hash_encoding": "ASCII comma-separated integers, LF, ascending even N in each gamma",
        "convention": "ordered pairs, both endpoints included, repeated prime factors counted",
        "certificates": certificates(), "experiments": [],
    }
    for gamma in GAMMAS:
        groups = defaultdict(list)
        moving_z = 1
        for n in range(FIRST, LAST + 1, 2):
            z = cutoff(n, gamma)
            while moving_z**gamma.denominator < n**gamma.numerator:
                moving_z += 1
            require(z == moving_z, f"independent cutoff at {n=}, {gamma=}")
            groups[z].append(n)
        rows = []
        for z, targets in groups.items():
            batch = count_group(z, targets, tables)
            for left, right in zip(batch, polynomial_rows(z, targets, trial), strict=True):
                require(left == right, f"mask/polynomial mismatch: {left}, {right}")
            rows.extend(batch)
        digest = sha256()
        for row in rows:
            digest.update((",".join(map(str, row)) + "\n").encode("ascii"))
        lo, hi = log_interval(gamma)
        curve = lambda i: ((1-i)/(1+i))**2
        rho_lo, rho_hi = curve(hi), curve(lo)
        require(0 < lo < hi < 1 and decimal(rho_lo) == decimal(rho_hi), "rho model rounding")
        report["experiments"].append({
            "gamma": str(gamma), "independently_recomputed_rows": len(rows),
            "sha256": digest.hexdigest(), "model_I_interval": [str(lo), str(hi)],
            "model_rho_interval": [str(rho_lo), str(rho_hi)], "model_rho_decimal": decimal(rho_lo),
            "full": summarize(rows), "upper_half": summarize([row for row in rows if row[0] >= 10_000]),
            "sample_rows": [row for row in rows if row[0] in (64, 512, 1024, 4096, 10000, 20000)],
        })
    return json.dumps(report, ensure_ascii=False, indent=2) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="recompute and write results.json")
    mode.add_argument("--verify", action="store_true", help="recompute and compare results.json")
    args = parser.parse_args()
    result = compute()
    require(len(result.encode("utf-8")) < 300_000, "JSON size limit")
    if args.write:
        OUTPUT.write_text(result, encoding="utf-8")
    else:
        require(OUTPUT.read_text(encoding="utf-8") == result, "results.json does not match")
    action = "matched" if args.verify else "wrote"
    print(f"{len(GAMMAS) * len(range(FIRST, LAST+1, 2))} rows verified by both algorithms; "
          f"{action} {OUTPUT.name} ({len(result.encode('utf-8'))} bytes)")


if __name__ == "__main__":
    main()
