#!/usr/bin/env python3
"""Exact integer and rational checks for AF1. No third-party packages."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path

RESULT = Path(__file__).with_name("results.json")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def prime_table(limit):
    table = bytearray([1]) * (limit + 1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = bytes((limit - p*p) // p + 1)
    return table


def sieve_rows(lo, width, z, prime):
    """Return (prime, rough, removed) on the closed support; the lower is rough-removed."""
    hi = lo + width - 1
    small = [p for p in range(2, z) if prime[p]]
    divisors = [p for p in range(z, isqrt(hi) + 1) if prime[p]]
    rows = []
    for n in range(lo, hi + 1):
        rough = int(all(n % p for p in small))
        removed = rough * sum(n % p == 0 for p in divisors)
        rows.append((prime[n], rough, removed))
        check(rough - removed <= prime[n] <= rough, "Buchstab sandwich")
    return rows


def interval_sweep():
    prime = prime_table(25000)
    configs = [(380, 9, 5, 380, 9, 5)]
    for i in range(3200):
        configs.append((10001 + 3*i, 23 + i % 11, [5, 7, 11][i % 3],
                        225 + i, 32 + i % 13, [5, 7][i % 2]))
    check(len(configs) == len(set(configs)), "distinct interval pairs")
    count = strict = bad_signed = even_count = 0
    witness = None
    largest_gap = 0
    for m0, mlen, mz, p0, plen, pz in configs:
        big = sieve_rows(m0, mlen, mz, prime)
        small = sieve_rows(p0, plen, pz, prime)
        for offset in range(mlen + plen - 1):
            n = m0 + p0 + offset
            truth = mixed = signed = lower_pos = upper_neg = slack = 0
            for i in range(max(0, offset-plen+1), min(mlen, offset+1)):
                f, u, v = big[i]
                g, s, t = small[offset-i]
                lower = u-v
                truth += f*g
                mixed += f*(s-t)
                signed += lower*(s-t)
                lower_pos += lower*s
                upper_neg += u*t
                slack += f*(g-s+t) + (f-lower)*s + (u-f)*t
            vector = lower_pos - upper_neg
            check(truth >= mixed >= vector and truth-vector == slack, "coefficient identity")
            count += 1
            even_count += int(n % 2 == 0)
            strict += int(truth > vector)
            largest_gap = max(largest_gap, truth-vector)
            bad_signed += int(signed > truth)
            if (m0, p0, n) == (380, 380, 770):
                witness = dict(N=n, support=[380, 388], primes=[383], composite=385,
                               composite_factors=[5, 7, 11], lower_385=big[5][1]-big[5][2],
                               prime_prime=truth, prime_lower=mixed, lower_lower=signed,
                               lower_positive=lower_pos, upper_negative=upper_neg, vector=vector)
    check(witness and (witness["prime_prime"], witness["lower_lower"], witness["vector"]) ==
          (0, 4, -5), "AC4 target")
    check(even_count > 100000, "even-target census size")
    return dict(distinct_support_pairs=len(configs), targets_checked=count, even_targets=even_count,
                four_weight_violations=0, strict_four_weight_inequalities=strict,
                signed_product_overestimates=bad_signed, maximum_four_weight_slack=largest_gap,
                witness=witness)


def arithmetic():
    a, end = F(99999, 200000), F(1, 2)
    cuts = [a+(end-a)*i/8 for i in range(9)]
    upper = sum((r-l)/(l*(1-l)) for l, r in zip(cuts, cuts[1:]))
    lower = sum((r-l)/(r*(1-r)) for l, r in zip(cuts, cuts[1:]))
    coarse = (end-a)/(a*(1-a))
    cap = F(1, 49000)
    check(0 < lower <= upper <= coarse < cap, "rational Buchstab enclosure")
    margins = {}
    for name, density in [("progression", F(1, 1000)), ("grimmelt", F(9, 100))]:
        margins[name] = str(density-10*2*cap)
        check(density-20*cap > 0, "four-weight density margin")
    latest, original, raw = F(13, 225), F(7, 120), F(7, 55)
    check(F(13, 25)/9 == latest < F(21, 40)/9 == original < F(21, 40)*F(8, 33) == raw,
          "scale comparisons")
    check(original-latest == F(1, 1800), "audit difference")
    cap_li = [210, 0, 15, 50, 1, 1, 1, 220, 0, 0, 0, 15, 1]
    check(sum(cap_li) == 514 and 1000-2*241-sum(cap_li) == 4, "Li v8 Table 1 arithmetic")
    bhp = F(99, 100)*F(22, 10)+F(101, 100)*F(5, 100)-F(101, 100)*F(22, 10)
    check(bhp == F(13, 2000), "Cardiff four-weight coefficient")
    coupled = F(1, 1000)*F(1, 25)-2*145*F(1, 20000000)
    check(coupled == F(51, 2000000) > 0, "coupled positive density")
    bhp_losses = [F(3,10), F(6,100), F(21,100), F(34,100)]
    check(1-sum(bhp_losses) == F(9,100), "BHP 2001 endpoint density")
    ratios = {str(y): {"to_beat_7_120": str(original/y), "to_beat_13_225": str(latest/y)}
              for y in [F(13, 25), F(21, 40), F(53, 100), F(17, 30)]}
    return dict(edge=str(a), cells=8, semiprime_integral_lower=str(lower),
                semiprime_integral_upper=str(upper), one_cell_upper=str(coarse),
                simple_upper=str(cap), long_upper=10, four_weight_margins=margins,
                fourier_controlled_four_weight_margin=str(coupled),
                independent_short_weights="rough indicator minus twice the rough semiprime indicator; density only",
                grimmelt_lower_product=str(F(9, 100)*F(1, 20)), cardiff_margin=str(bhp),
                bhp_2001_page_562={"reported_losses": list(map(str, bhp_losses)), "residual": "9/100"},
                li_v8_table1={"input": "reported cell bounds, not a recomputation of Li's cubature",
                              "UC01_to_UC13_per_thousand": cap_li, "loss_A_per_thousand": 241,
                              "lower_density": "1/250"},
                input_thresholds={"raw": str(raw), "published_model": str(original),
                                 "arxiv_progression_input": str(latest), "difference": str(original-latest)},
                strict_sigma_thresholds=ratios)


def coupled_sieve_check():
    """Exact tests of the paired convolution (11) and the expansion used in (12)."""
    primes = prime_table(1000)
    R, Y = 12, 140

    def factors(d):
        return [p for p in range(2, d+1) if primes[p] and d % p == 0]

    def mu(d):
        fs = factors(d)
        return 0 if any(d % (p*p) == 0 for p in fs) else (-1)**len(fs)

    def phi(d):
        return sum(gcd(i, d) == 1 for i in range(d))

    G = sum(F(mu(j)**2, phi(j)) for j in range(1, R+1))
    lam = {j: j*sum(F(mu(k//j)*mu(k), phi(k))/G for k in range(j, R+1, j))
           for j in range(1, R+1)}
    check(lam[1] == 1, "upper sieve on primes")
    A = {}
    for i in lam:
        for j in lam:
            d = lcm(i, j)
            A[d] = A.get(d, 0) + lam[i]*lam[j]
    b = {q: sum(value/d for d, value in A.items() if d % q == 0)
         for q in range(1, max(A)+1)}
    check(b[1] == 1/G, "Selberg diagonalization")

    def ramanujan(q, n):
        common = gcd(q, n)
        return sum(d*mu(q//d) for d in range(1, common+1) if common % d == 0)

    short = []
    for k, (prime, rough, removed) in enumerate(sieve_rows(Y+1, Y, 5, primes), Y+1):
        s = sum(v for j, v in lam.items() if k % j == 0)**2
        check(s == sum(v*ramanujan(q, k) for q, v in b.items() if v), "sieve Fourier coefficients")
        nu = rough-removed
        t = s-nu
        check(0 <= s and 0 <= t and nu <= prime, "coupled short split")
        short.append((s, t, nu))

    long = []
    for k in range(301, 601):
        rough = int(all(k % p for p in [2, 3, 5, 7]))
        ordered = sum(1 for p in range(10, isqrt(k)+1)
                      if primes[p] and k % p == 0 and primes[k//p] and p <= k//p)
        e = int(isqrt(k)**2 == k and primes[isqrt(k)] and isqrt(k) > 9)
        a = rough-ordered
        check(a == primes[k], "complete long Buchstab subtraction")
        long.append((a-e, a+e, e, a))
    count = 0
    nonzero_cost = 0
    for index in range(len(long)+len(short)-1):
        vector = correction = mixed = 0
        for i in range(max(0, index-len(short)+1), min(len(long), index+1)):
            lower, upper, e, a = long[i]
            s, t, nu = short[index-i]
            vector += lower*s-upper*t
            correction += e*(s+t)
            mixed += a*nu
        check(vector == mixed-correction and correction >= 0, "coupled square cost")
        count += 1
        nonzero_cost += int(correction > 0)
    return dict(short_support=[Y+1, 2*Y], long_support=[301, 600], selberg_level=R,
                selberg_mean=str(1/G), rational_center_identities=Y, convolution_identities=count,
                nonzero_square_cost=nonzero_cost, finite_short_minorant="AC4 test truncation")


def wheel_check():
    """Test the conditional Ramanujan expansion on a correlated law on reduced residues."""
    W, Q, modulus = 6, 35, 210
    primes = (2, 3, 5, 7)
    divisors = [prod(group) for length in range(5) for group in combinations(primes, length)]
    phi = {d: prod(p-1 for p in primes if d % p == 0) for d in divisors}
    residues = [r for r in range(modulus) if gcd(r, modulus) == 1]
    weights = {r: F(1 + (r % 23) % 5, phi[modulus]) for r in residues}
    mass = {d: [sum(w for r, w in weights.items() if r % d == u) for u in range(d)]
            for d in divisors}
    check(all(F(1, phi[d]) <= v <= F(5, phi[d]) for d in divisors
              for u, v in enumerate(mass[d]) if gcd(u, d) == 1), "one-sided progression bounds")

    def kernel(d, n):
        return prod(F(-1) if n % p == 0 else F(1, p-1) for p in primes if d % p == 0)

    U = {d: [sum(v*kernel(d, n-u) for u, v in enumerate(mass[d])) for n in range(d)]
         for d in divisors}
    rough = [d for d in divisors if gcd(d, W) == 1 and d <= Q]
    checks = singleton_checks = 0
    for t in range(0, W, 2):
        good = [u for u in range(W) if gcd(u, W) == gcd(t-u, W) == 1]
        D = F(W*len(good), phi[W]**2)
        check(D >= 1, "even local factor")
        conditional = {}
        for s in rough:
            local = [F(phi[W], len(good))*sum(
                v for r, v in weights.items() if r % W in good and r % s == u)
                for u in range(s)]
            check(all(v <= F(5, phi[s]) for v in local), "upper bound after conditioning")
            vals = [sum(v*kernel(s, n-u) for u, v in enumerate(local)) for n in range(s)]
            conditional[s] = vals
            degree = sum(s % p == 0 for p in primes)
            check(max(map(abs, vals)) <= 5*F(2**degree, phi[s]), "Ramanujan sup norm")
            for p in primes:
                if s % p == 0:
                    for n in range(s//p):
                        check(sum(vals[n+j*(s//p)] for j in range(p)) == 0, "coordinate centering")
        check(conditional[1][0] >= 1, "conditional core floor")
        for n in range(t, modulus, W):
            raw = sum(U[d][n % d] for d in divisors if d <= Q)
            extra = sum(U[d][n % d] for d in divisors if d > Q and d//gcd(d,W) <= Q)
            rectangular = D*sum(conditional[s][n % s] for s in rough)
            direct = F(modulus, phi[modulus])*sum(w for r, w in weights.items() if gcd(n-r,modulus)==1)
            check(raw+extra == rectangular == direct, "rectangular expansion")
            checks += 1
        for tup in [(5,), (7,), (35,), (5, 7), (5, 35), (7, 35), (5, 5, 35)]:
            period = lcm(*tup)
            check(sum(prod(conditional[s][n % s] for s in tup) for n in range(period)) == 0,
                  "singleton-prime moment")
            singleton_checks += 1
    z = 2**18
    eta = F(1, 1000*z*z)
    check(4*z*eta < 1 and 64*z*z*eta < 1 and F(2*3*10, z)*1000 < F(1, 4),
          "moment tilt with exp(1)<3")
    return dict(period=modulus, small_wheel=W, truncation=Q, targets=checks,
                singleton_moments=singleton_checks, law="correlated reduced residues, density between 1 and 5",
                proof_parameters={"delta": "1/1000", "C": 10, "z": z, "eta": str(eta)})


def build():
    return {"sweep": interval_sweep(), "density_and_exponents": arithmetic(),
            "coupled_sieve": coupled_sieve_check(), "wheel": wheel_check()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="write deterministic results.json")
    mode.add_argument("--check", action="store_true", help="compare with results.json (default)")
    args = parser.parse_args()
    data = build()
    if args.write:
        RESULT.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    else:
        check(json.loads(RESULT.read_text()) == data, "results.json differs")
    print(f'{data["sweep"]["targets_checked"]} coefficients; N=770 vector=-5; dyadic thresholds 7/120 and 13/225')


if __name__ == "__main__":
    main()
