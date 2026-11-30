#!/usr/bin/env python3
"""Exact finite checks for AQ5. Running without arguments prints the reference JSON."""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path


@cache
def factors(n):
    parts = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            exponent = 0
            while n % d == 0:
                exponent += 1
                n //= d
            parts.append((d, exponent))
        d += 1
    if n > 1:
        parts.append((n, 1))
    return tuple(parts)


def divisors(n):
    ds = [1]
    for p, exponent in factors(n):
        ds = [d * p**e for d in ds for e in range(exponent+1)]
    return sorted(ds)


def prime(n):
    return n >= 2 and factors(n) == ((n, 1),)


def mu(n):
    return 0 if any(e > 1 for _, e in factors(n)) else (-1)**len(factors(n))


def ceil_root(n):
    return 1 + isqrt(n-1)


def large_primorial():
    z = 1 << 20
    sieve = bytearray([1]) * (z+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(z)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((z-p*p)//p+1)
    primes = [p for p in range(2, z+1) if sieve[p]]

    def balanced_product(start, end):
        if end-start <= 32:
            return prod(primes[start:end])
        middle = (start+end)//2
        return balanced_product(start, middle) * balanced_product(middle, end)

    log_target = (2*balanced_product(0, len(primes))).bit_length()-1
    k = ceil_root(z)
    subset = len(primes)//k
    exponent = max(0, isqrt(log_target)//(16*(log_target.bit_length()+5))-1)
    assert subset >= exponent >= 1 and (k+1)**k >= 2*k**k
    return {"z": z, "primes": len(primes), "target_log2_floor": log_target,
            "subset_exponent": subset, "uniform_exponent": exponent}


def primorials():
    rows = []
    difference_count = 0
    for z in (2, 3, 5, 11, 19, 31, 53, 127, 521, 1009, 4093):
        ps = [p for p in range(2, z+1) if prime(p)]
        target = 2 * prod(ps)
        count = len(ps)
        log_target = target.bit_length()-1
        weight_product = prod(1+Q(1, ceil_root(p)) for p in ps)
        j = count // ceil_root(z)
        exponent = max(0, isqrt(log_target) // (16*(log_target.bit_length()+5))-1)
        assert weight_product >= 2**j >= 2**exponent
        assert z <= 4*count*z.bit_length()
        item = {"z": z, "primes": count, "target_log2_floor": log_target,
                "subset_exponent": j, "uniform_exponent": exponent}
        if z <= 19:
            # Direct enumeration, independent of the squarefree subset expansion.
            ds = [d for d in range(1, target+1) if target % d == 0]
            assert ds == divisors(target)
            mass = sum(Q(1, ceil_root(d)) for d in ds)
            assert mass >= weight_product and len(ds) == 3*2**(count-1)
            item["ceiling_divisor_mass"] = str(mass)
        rows.append(item)
    for n in range(32):
        m = lcm(*range(1, 2*n+2))
        values = [m//s for s in range(n+1, 2*n+2)]
        for r in range(n+1):
            for offset, val in enumerate(values):
                s = n+1+offset
                assert val > 0 and val*prod(range(s, s+r+1)) == m*factorial(r)
                difference_count += 1
            values = [a-b for a, b in zip(values, values[1:])]
        assert 2**n <= m
    threshold_checks = 0
    for degree, constant in product((0, 1, 3), (1, 2, 5)):
        height = 8*224*(8*degree+constant+1)
        for x in (1 << height, (1 << (height+1))-1):
            index = isqrt(x)//(16*(height+6))-1
            assert (constant*x**degree).bit_length() <= index
            threshold_checks += 1
    return {"rows": rows, "integer_difference_identities": difference_count,
            "log_power_threshold_checks": threshold_checks}


def exact_gauss():
    # Enumerate the normalized character sum by CRT: the p-component has
    # constant additive phase. Verify the q-component norm in Q[z]/Phi_q.
    rows = []
    for d, q in product((1, 2, 6, 10, 15, 30), (7, 11, 13)):
        m = d*q
        n = 2*2*3*5
        coeff = [0]*q
        phi = sum(gcd(a, d) == 1 for a in range(d))
        for a in range(m):
            if gcd(a, m) == 1:
                sign = 1 if pow(a, (q-1)//2, q) == 1 else -1
                coeff[(n//d*a) % q] += sign
        gram = [sum(coeff[i]*coeff[(i-j) % q] for i in range(q)) for j in range(q)]
        assert len(set(gram[1:])) == 1
        assert gram[0]-gram[1] == q*phi**2
        assert gcd(m, n) == d
        rows.append([m, gram[0]-gram[1]])
    return rows


def projection():
    # Entries are signed Fourier coefficients of the normalized real model.
    modes = {(1, -1): 1, (9, -6): -1, (-1, 1): 1, (-9, 6): -1}
    collapsed = Counter()
    # At gamma*u=pi/8 each dilation contributes a formal 16th root.
    shifted = {}
    for (a, b), c in modes.items():
        f = 5*a+8*b
        collapsed[f] += c
        k = a % 16
        k, sign = (k-8, -1) if k >= 8 else (k, 1)
        shifted[f, k] = shifted.get((f, k), 0) + sign*c
    assert all(v == 0 for v in collapsed.values())
    assert sorted(abs(v) for v in shifted.values()) == [2, 2]
    v, beta = Q(15, 64), Q(3, 8)
    target = 4-v-beta
    assert target == Q(217, 64) and (target-1)/2 == Q(153, 128)
    assert Q(3, 2)-v-beta*(1-Q(13, 16)) == (target-1)/2
    assert max(Q(3, 2)-2*v, 1+beta-v) < (target-1)/2
    return {"projected_frequencies": sorted(collapsed), "literal_mean_square": 0,
            "transverse_mean_square": sum(t*t for t in shifted.values()),
            "hard_energy_exponent": str(target), "cofactor_base_saving": str((Q(1, 2)-beta)/8)}


def local_prime(u, x, y, case, forced, flat):
    """Sum over the actual binary multiplier/level valuations and cofactor tail."""
    total = Q(0)
    for g, d in ((0, 0), (1, 0), (1, 1)):
        if case == "odd_t" and g != d or case == "restricted" and g == d:
            continue
        exterior = (-1)**(g+d) * (x*u)**g
        for b, ell, positive in product(range(2), repeat=3):
            if g*b or forced and not (positive or d*ell):
                continue
            density = 1-u if flat and ell+positive else 1
            if not flat and (d+b)*(ell+positive):
                continue
            mass = u if positive else 1-u  # (1-u) times the geometric series
            total += exterior * (-x)**b * (-y)**ell * mass * density
    return -total if case == "restricted" else total


def local_identities():
    count = 0
    for p, x, y in product((2, 3, 5, 11, 19), (Q(-1, 3), Q(2, 7), Q(1, 2)),
                            (Q(-3, 8), Q(1, 5), Q(4, 9))):
        u = Q(1, p)
        ind = 1-x-y+x*u*(1+y-u)
        flat = (1-x)*(1-u)*(1+u-y)
        forced_i, forced_f = u*(1-y), u*(1-u)*(1-(1-u)*x-y)
        cases = [
            ("all", False, False, ind), ("all", False, True, flat),
            ("odd_t", True, False, forced_i), ("odd_t", True, True, forced_f),
            ("restricted", False, False, x*u*(1-y)),
            ("restricted", False, True, x*u*(1-u)*(1+u-y)),
        ]
        if p == 2:
            cases += [("odd_t", False, False, 1-x/4-y),
                      ("odd_t", False, True, (1-x/2)*(Q(3, 4)-y/2))]
        for case, forced, is_flat, expected in cases:
            assert local_prime(u, x, y, case, forced, is_flat) == expected
            count += 1
        assert x*u*((1-y)*(1-x)-ind) == x*x*u*(1-u)*(y-u)
        assert 1-y-(1+x)*ind == x*y+x*x-x*u*(1+x)*(1+y-u)
        assert 1-(1-u)*x-y-(1-x)*(1+u-y) == 2*u*x-u-x*y
    return count


def ramanujan(m, n):
    return sum(d*mu(m//d) for d in divisors(gcd(m, n)))


def jump_checks():
    means = 0
    for p, m in product((3, 5, 7, 11), range(1, 65)):
        if not mu(m):
            continue
        period = lcm(2, p, m)
        val = sum(ramanujan(p, n)*ramanujan(m, n) for n in range(2, period+1, 2))
        assert val == (period//2)*(p-1 if m in (p, 2*p) else 0)
        means += 1

    # Remove the common zeta(2)^(-1) in the flat prefix. Compare multiplying
    # the local transfer R_p against directly recomputing the changed gcd factor.
    limit = 160
    base = [Q(0)] * (limit+1)
    for n in range(1, limit+1):
        base[n] = Q(mu(n), n)*prod(Q(p, p+1) for p, _ in factors(n))
    prefixes = 0
    for m in (3, 5, 6, 7, 10, 14, 22):
        transformed = base[:]
        for p, _ in factors(m):
            c = Q(p, p+1)
            out = [c * value for value in transformed]
            power, coefficient = p, c*(c-1)
            while power <= limit:
                for k in range(1, limit//power+1):
                    out[k*power] += coefficient * transformed[k] / power
                power *= p
                coefficient *= c
            transformed = out
        actual = predicted = Q(0)
        for n in range(1, limit+1):
            actual += Q(mu(n), n) * prod(Q(p, p+1) for p, _ in factors(m*n))
            predicted += transformed[n]
            assert actual == predicted
            prefixes += 1
    return {"even_period_means": means, "flat_prefix_comparisons": prefixes}


def budgets():
    annuli = 0
    for count, v, c in product(range(1, 16), (2, 8, 32), (1, 3, 5)):
        # Saturated cumulative bound, with the entire base charge occupied.
        values = [v+c*2**k for k in range(count)]
        assert sum(values) == count*v+c*(2**count-1)
        annuli += 1
    margins = []
    for eta in (Q(1, 100), Q(1, 4), Q(1, 2)):
        alpha = Q(3, 2)+eta
        assert 3-2*alpha < 0
        margins.append({"b": str(alpha+1), "coefficient": str(3-2*alpha)})
    boxes = 0
    for b, alpha in product((Q(i, 64) for i in range(33)), (Q(i, 64) for i in range(12, 53))):
        assert 1+2*(1-b) <= 3 and 1+2*(1-b-alpha/2) <= Q(45, 16)
        if b >= Q(5, 16):
            assert 1+2*(Q(3, 2)-2*b-alpha/2) <= Q(41, 16) and 1-b <= Q(11, 16)
        for rms, keep in ((1-b, b<Q(1, 4)), (1-b-alpha/2, b<Q(1, 4)-alpha/2),
                          (Q(3, 2)-2*b-alpha/2, b<Q(3, 8)-alpha/4)):
            assert (rms > Q(3, 4)) == keep
            if b >= Q(21, 64):
                assert not keep
            boxes += 1
    return {"cumulative_ledgers": annuli, "hybrid_margins": margins,
            "successive_singleton_energy_bounds": ["3", "45/16", "41/16", "5/2"],
            "singleton_row_threshold_tests": boxes, "standalone_singleton_bound": "open"}


def main():
    if not __debug__:
        raise SystemExit("Verification requires enabled assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = {"primorial": primorials(), "large_primorial": large_primorial(),
              "absolute_gauss_norms_squared": exact_gauss(),
              "projection": projection(), "local_valuation_checks": local_identities(),
              "single_shift_jump": jump_checks(), "budgets": budgets()}
    encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.verify:
        if Path(__file__).with_name("results.json").read_text(encoding="utf-8") != encoded:
            raise SystemExit("Recorded results differ from independently recomputed certificates.")
        print("AQ5 finite certificates verified.")
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
