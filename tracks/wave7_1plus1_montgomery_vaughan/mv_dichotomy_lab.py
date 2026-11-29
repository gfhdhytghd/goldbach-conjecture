#!/usr/bin/env python3
"""Rebuild or verify the exact AA2 certificates. Only Python's standard library is used."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import gcd, prod
from pathlib import Path
import json


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def primes(n):
    return tuple(p for p in divisors(n) if p > 1 and len(divisors(p)) == 2)


def mobius(n):
    return 0 if any(n % (p*p) == 0 for p in primes(n)) else (-1)**len(primes(n))


def fundamental(d):
    if d in (-1, 0, 1):
        return False
    if d % 4 == 1:
        return mobius(abs(d)) != 0
    return d % 4 == 0 and (d//4) % 4 in (2, 3) and mobius(abs(d//4)) != 0


def character(d, n):
    """Kronecker (d/n) for n>0, including the factor at 2."""
    result = 1
    for p in primes(n):
        if d % p == 0:
            return 0
        sign = (1 if d % 8 in (1, 7) else -1) if p == 2 else (
            1 if pow(d, (p-1)//2, p) == 1 else -1)
        while n % p == 0:
            result *= sign
            n //= p
    return result


def check(condition, message):
    if not condition:
        raise ValueError(message)


FACTORS = {
    -3: [(1, -1)], -4: [(2, -1)],
    8: [(2, -1), (4, -1)], -8: [(2, 1), (4, -1)],
    12: [(4, -1), (6, -1)],
    24: [(4, 1), (6, -1), (12, -1)],
    -24: [(4, 1), (6, 1), (12, -1)],
}


def positivity():
    ds = sorted(d for r in divisors(24) for d in (-r, r) if fundamental(d))
    check(ds == sorted(FACTORS), "incomplete signed discriminant list")
    rows = []
    for d in ds:
        coefficients = [1]
        for step, sign in FACTORS[d]:
            shifted = [0]*step + [sign*v for v in coefficients]
            coefficients += [0]*step
            coefficients = [a+b for a, b in zip(coefficients, shifted)]
        residues = [character(d, a) for a in range(1, abs(d)+1)]
        check(coefficients + [0] == residues, f"character polynomial {d}")
        # For u in [1,2], 1/9 <= exp(-u) <= 1/2. Each negative
        # binomial is >=1/2, each positive binomial >=1.
        floor = F(1, 9*2*3) * F(1, 2)**sum(s < 0 for _, s in FACTORS[d])
        check(floor >= F(1, 216), "Mellin lower bound")
        rows.append(dict(D=d, period=residues, binomials=FACTORS[d],
                         uniform_L_lower=str(floor)))
    return rows


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def div_monic(dividend, divisor):
    check(divisor and divisor[-1] == 1, "expected monic divisor")
    rem = trim(list(dividend))
    quotient = [0]*max(0, len(rem)-len(divisor)+1)
    while len(rem) >= len(divisor):
        shift, lead = len(rem)-len(divisor), rem[-1]
        quotient[shift] = lead
        for j, c in enumerate(divisor):
            rem[j+shift] -= lead*c
        trim(rem)
    return quotient, rem


@cache
def cyclotomic(q):
    poly = [-1]+[0]*(q-1)+[1]
    for d in divisors(q)[:-1]:
        poly, rem = div_monic(poly, cyclotomic(d))
        check(not rem, "cyclotomic exact division")
    return tuple(poly)


def integer_value(poly, q):
    rem = div_monic(poly, cyclotomic(q))[1]
    check(len(rem) <= 1, f"nonintegral cyclotomic result at {q}")
    return rem[0] if rem else 0


@cache
def units(q):
    return tuple(a for a in range(1, q+1) if gcd(a, q) == 1)


@cache
def ramanujan(q, g):
    # The star sum at -n is unchanged upon multiplying n by a unit.
    poly = [0]*q
    for a in units(q):
        poly[(-g*a) % q] += 1
    return integer_value(poly, q)


@cache
def gauss_squared(d, q):
    # Literal Gauss sum, squared in Z[z]/(z^q-1) before Phi_q reduction.
    summands = [(a, character(d, 1+(a-1) % abs(d))) for a in units(q)]
    poly = [0]*q
    for a, ca in summands:
        for b, cb in summands:
            poly[(a+b) % q] += ca*cb
    return integer_value(poly, q)


def two_sign(r, n):
    if r % 8 == 0:
        return {0: 1, 2: 0, 4: -1, 6: 0}[n % 8]
    if r % 4 == 0:
        return 1 if n % 4 == 0 else -1
    return 1


def signed_ratio(d, n):
    r = abs(d)
    missed = [p for p in primes(r) if p != 2 and n % p]
    return (1 if d > 0 else -1)*two_sign(r, n)*prod(F(-1, p-2) for p in missed)


def mixed_ratio(d, n):
    r = abs(d)
    if r % 4 == 0 or gcd(r, n) != 1:
        return F(0)
    return F(mobius(r)*character(d, 1+(n-1) % r), prod(p-2 for p in primes(r)))


def direct_ratios():
    rows = []
    for box in (72, 120, 168, 280, 300, 420):
        ds = sorted(d for r in divisors(box) for d in (-r, r) if fundamental(d))
        qs = divisors(box)
        ordinary = {q: F(mobius(q)**2, len(units(q))**2) for q in qs}
        residues = range(4, box+4, 2)
        base = {n: sum(c*ramanujan(q, gcd(q, n)) for q, c in ordinary.items()) for n in residues}
        for d in ds:
            r = abs(d)
            coefficients = {}
            for q in qs:
                if q % r:
                    continue
                tau2 = gauss_squared(d, q)
                expected = d*mobius(q//r)**2*(gcd(q//r, r) == 1)
                check(tau2 == expected, f"induction at D={d}, q={q}")
                coefficients[q] = F(tau2*mobius(q//r)**2, len(units(q))**2)
            hist = Counter()
            for n in residues:
                val = sum(c*ramanujan(q, gcd(n, q)) for q, c in coefficients.items())/base[n]
                check(val == signed_ratio(d, n), f"D={d}, n={n}, Q0={box}")
                # Independent CRT residue model for the single-character term.
                pairs = [a for a in units(r) if gcd(n-a, r) == 1]
                mixed = F(sum(character(d, a) for a in pairs), len(pairs))
                check(mixed == mixed_ratio(d, n), f"mixed D={d}, n={n}")
                star = prod(p for p in primes(r) if p >= 5)
                if n % star or two_sign(r, n) == 0:
                    check(abs(val) <= F(1, 3), "one-third bound")
                hist[str(val)] += 1
            rows.append(dict(Q0=box, D=d, even_classes=len(residues), signed_counts=dict(sorted(hist.items()))))
    return rows


def optimization():
    # T=P^2. TZ Propositions 6.2--6.4. Use exp(1)>2 and
    # B/(B-198)<=2. This chooses the smallest integer B certified
    # by this particular rational sufficient test, not the optimal analytic scale.
    lf, pref, gap_den = 198, 10**103, 20
    bits = (2*pref*2**24-1).bit_length()
    b = max(2*lf, lf+gap_den*bits)
    def safe(k):
        return k >= 2*lf and 2*pref*2**24 <= 2**((k-lf)//gap_den)
    check(safe(b) and not safe(b-1), "minimal safe B")
    w = F(1, 2*b)
    eta = w/2
    delta = w/3
    # min(eta,w-eta) <= w/2 everywhere by the sum of the two terms.
    check(eta == w-eta and 0 < delta < eta < w < F(1, 4), "branch optimization")
    check(16*(4*F(1, 2**16)+F(1, 2**16)**2) < F(1, 256), "absorb W at all gaps")
    return dict(density_prefactor=str(pref), density_exponent=lf, zero_free_gap="1/20",
                max_zero_mass="1/16777216", certified_B=b, rounded_exp2_bits=bits,
                T="P^2", varpi=str(w), eta=str(eta), saving_supremum_before_logs=str(eta),
                unconditional_delta=str(delta), exponent=str(1-delta))


def build():
    checks = direct_ratios()
    return dict(L_positivity=positivity(), arithmetic=checks,
                total_modulus_discriminant_blocks=len(checks),
                total_even_comparisons=sum(row['even_classes'] for row in checks),
                exponent=optimization())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='recompute and compare the checked-in JSON')
    args = parser.parse_args()
    result = build()
    path = Path(__file__).with_name('results.json')
    data = (json.dumps(result, sort_keys=True, indent=2)+'\n').encode()
    check(len(data) < 300_000, "certificate size limit")
    if args.verify:
        check(path.read_bytes() == data, "results.json differs from recomputation")
    else:
        path.write_bytes(data)
    print(f"{len(result['L_positivity'])} characters, {result['total_even_comparisons']} even comparisons, "
          f"delta={result['exponent']['unconditional_delta']}, {len(data)} bytes")


if __name__ == '__main__':
    main()
