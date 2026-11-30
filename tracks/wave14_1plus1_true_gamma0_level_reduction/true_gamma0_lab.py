#!/usr/bin/env python3
"""Exact finite certificates for AH4. No numerical exponential or external package."""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import gcd, lcm
from pathlib import Path


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in divisors(n) if d < n)


def ram(n, k):
    return sum(d * mu(n // d) for d in divisors(gcd(n, k)))


@cache
def units(n):
    return tuple(i for i in range(n) if gcd(i, n) == 1)


def inv(a, n):
    return pow(a, -1, n)


@cache
def cyclotomic(n):
    p = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        f = cyclotomic(d)
        q = [0] * (len(p) - len(f) + 1)
        for i in reversed(range(len(q))):
            q[i] = p[i + len(f) - 1]
            for k, value in enumerate(f):
                p[i + k] -= q[i] * value
        assert not any(p)
        p = q
    return tuple(p)


def reduce_poly(n, p):
    f = cyclotomic(n)
    deg = len(f) - 1
    p = list(p) + [0] * max(0, deg - len(p))
    for i in reversed(range(deg, len(p))):
        if p[i]:
            for k, coeff in enumerate(f[:-1]):
                p[i - deg + k] -= coeff * p[i]
    return tuple(p[:deg])


def roots(n, terms):
    """Reduce a sum of integer multiples of e_n(exponent)."""
    p = [0] * n
    for coeff, exponent in terms:
        p[exponent % n] += coeff
    return reduce_poly(n, p)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def abs_square(n, v):
    return roots(n, ((a * b, i - j) for i, a in enumerate(v) if a
                     for j, b in enumerate(v) if b))


def shared_part(l, m):
    away = l
    while (common := gcd(away, m)) > 1:
        away //= common
    return l // away, away


def fiber_checks():
    counts = Counter()
    for r in range(1, 65):
        for l in divisors(r):
            m = r // l
            shared, away = shared_part(l, m)
            for u in range(m):
                lifts = [v for v in units(r) if v % m == u]
                samples = []
                for s in range(-1, r + 1):
                    direct = roots(r, ((1, s*v) for v in lifts))
                    terms = []
                    crt = []
                    if gcd(u, m) == 1:
                        for j in divisors(l):
                            t = l // j
                            if gcd(j, m) == 1 and s % t == 0:
                                terms.append((mu(j)*t, l*(s//t)*inv(j, m)*u))
                        if s % shared == 0:
                            amplitude = shared * ram(away, s)
                            assert ram(away, s) == ram(away, s // shared)
                            assert abs(amplitude) <= gcd(l, s)
                            crt = [(amplitude, l*(s//shared)*inv(away, m)*u)]
                    assert direct == roots(r, terms) == roots(r, crt)
                    for v in lifts:
                        assert l * (inv(v, r) - inv(u, m)) % r == 0
                    if 0 <= s < r:
                        samples.append(direct)
                    counts["fiber_evaluations"] += 1
                    if any(direct) and s % l:
                        counts["nonzero_without_full_divisibility"] += 1
                    if shared > 1 and away > 1:
                        counts["mixed_prime_evaluations"] += 1
                assert add(*(abs_square(r, v) for v in samples)) == roots(r, [(r*len(lifts), 0)])
                counts["fiber_parseval"] += 1

                if gcd(u, m) == 1:
                    for db in range(r):
                        centered = r * (db in lifts) - len(lifts)
                        reindexed = sum(mu(j) * (r*(db % j == 0 and db % m == u)-l//j)
                                        for j in divisors(l) if gcd(j, m) == 1)
                        assert centered == reindexed
                        counts["full_minus_flat_selectors"] += 1
    # (l,m,u,s)=(2,3,1,1): the only unit lift is v=1 modulo 6.
    assert roots(6, [(1, 1)]) == roots(6, [(-1, 4)])
    return dict(counts)


def arith_checks():
    counts = Counter()
    for r in range(2, 81):
        for l in divisors(r):
            m = r // l
            for d in range(1, 8):
                for h1 in (1, -1, m+1):
                    h = l*h1
                    for ell in divisors(gcd(h*d, r)):
                        e = gcd(ell, d)
                        f = ell // e
                        assert h % f == r % f == l % f == 0
                        assert ell <= abs(h)*d
                        counts["support"] += 1
                direct = {}
                for ell in divisors(l*gcd(d, m)):
                    if mu(ell) == 0:
                        continue
                    for j in divisors(l):
                        if mu(j) == 0 or gcd(j, m) != 1:
                            continue
                        direct[ell, j] = mu(ell)*mu(j)
                reverse = {}
                for e in divisors(d):
                    if not mu(e):
                        continue
                    for f in divisors(l):
                        n = l // f
                        if gcd(f, d) != 1 or (n*m) % e:
                            continue
                        for a in divisors(f):
                            i = f // a
                            if not mu(i) or not mu(a) or gcd(i, a) != 1:
                                continue
                            for b in divisors(n):
                                if not mu(b) or gcd(b, f) != 1 or gcd(a*b, m) != 1:
                                    continue
                                key = (e*f, a*b)
                                assert key not in reverse
                                reverse[key] = mu(e)*mu(i)*mu(a)**2*mu(b)
                assert reverse == direct
                counts["signed_reindexings"] += len(direct)
    for r in range(2, 26):
        for k in divisors(r)[1:]:
            for b in range(k, 2*r+1, k):
                for d in (1, 2):
                    x = b*d
                    for t in {0, 1, -3}:
                        row = [roots(r, ((1, s*(v-x)+t*inv(v, r)) for v in units(r)))
                               for s in range(r)]
                        assert not any(add(*row))
                        counts["complete_outer_rows"] += 1
                        if any(add(*row[:max(1, r//3)])):
                            counts["nonzero_outer_prefixes"] += 1
    return dict(counts)


def region_checks():
    half, quarter = Q(1, 2), Q(1, 4)
    v, cut = Q(15, 64), Q(3, 8)
    def bounds(x, a, z):
        p = 1 + max(x/2-z, x-a/2-3*z/2, 2*x-half-(a+z)/2)
        r = 1 + max(x-half-z/2, 2*x-half-(a+z)/2, x/2-quarter-3*z/2)
        return p, r
    counts = Counter()
    best = [Q(0), Q(0)]
    for ix in range(33):
        x = Q(ix, 64)
        for ia in range(15, 33+ix-15):
            a = Q(ia, 64)
            for iz in range(ix+1):
                z = Q(iz, 64)
                p, r = bounds(x, a, z)
                assert (p < 1) == (z > max(x/2, (2*x-a)/3, 4*x-1-a))
                assert (r < 3*quarter) == (z > max(2*x-half, 4*x-half-a, x/3))
                assert (p-z/2 < 1) == (x < 3*z and 2*x-a < 4*z and 4*x-1-a < 2*z)
                assert (r-z/2 < 3*quarter) == (z > max(x-quarter, 2*x-quarter-a/2, x/4))
                counts["boxes"] += 1
                if z >= cut:
                    assert max(1+quarter+x/2-5*z/2, 1+x-a/2-3*z/2) <= Q(105, 128)
                    assert max(3*quarter+x/2-3*z/2, half+x-(a+z)/2) <= Q(89, 128)
                    best = [max(best[0], p), max(best[1], r)]
                    counts["high_boxes"] += 1
                    counts["high_point_priced"] += p < 1
                    counts["high_moment_priced"] += r < 3*quarter
    assert best == [Q(153, 128)]*2
    witness = bounds(cut, Q(81, 128), cut)
    assert witness == (Q(13, 16), Q(191, 256))
    for den in (256, 1024, 16384, 2**24):
        t = Q(1, den)
        vv = quarter-t
        rho = (vv-2*Q(1, 256))/3
        p = rho+Q(1, 256)+t
        kappa = rho/2-t
        assert rho+Q(1, 256) < p < vv/2
        assert kappa == min(rho/2, vv/4, (vv-rho)/2, (half-vv)/4, vv/2-p)
        assert kappa == Q(31, 768)-7*t/6
    return {**counts, "closed_high_maxima": list(map(str, best)), "priced_example": list(map(str, witness)),
            "outer_point_exponent": str(1-v/2+Q(7, 64)), "outer_rms_exponent": str(half+Q(7, 64)),
            "old_lp_supremum": "29/1280", "revised_power_ledger_supremum": "31/768"}


def target_checks():
    # One fixed multiplier prime and one endpoint prime, with log(5)log(37) divided out.
    period, endpoint = 120, 37
    moduli = (6, 8, 10, 12)
    multipliers = (2, 3, 5, 6, 7)
    scale = lcm(*(5*a*q*q for a in multipliers for q in moduli))
    channels = ("outer_zero", "outer_slow", "outer_fast", "one", "low", "high",
                "all_fast", "high_full", "high_zero", "high_slow")
    direct = {ch: defaultdict(Counter) for ch in channels}
    coeff = {ch: defaultdict(Counter) for ch in channels}
    mixed = 0
    for q in moduli:
        for g in (g for g in divisors(q) if g <= 3):
            r = q // g
            for d in divisors(g):
                t = g // d
                for a in multipliers:
                    u = 5*a
                    if u % g:
                        continue
                    b = u // g
                    for h in (*range(-r, 0), *range(1, r+1)):
                        l = gcd(h, r)
                        m, h1 = r//l, h//l
                        lo = sum(mu(ell) for ell in divisors(gcd(h*d, r)) if ell < 3)
                        hi = sum(mu(ell) for ell in divisors(gcd(h*d, r)) if ell >= 3)
                        unit = int(gcd(h*d, r) == 1)
                        assert lo+hi == unit
                        outer = unit*sum(mu(k) for k in divisors(gcd(r, b)) if k >= 2)
                        if hi and unit == 0:
                            mixed += 1
                        for s in range(1-r, r):
                            speed = "zero" if s == 0 else "slow" if abs(s)*d*u <= 56 else "fast"
                            weights = {"outer_"+speed: outer, "high_full": hi}
                            if speed == "fast":
                                weights.update(one=unit, low=lo, high=hi, all_fast=outer+unit)
                            else:
                                weights["high_"+speed] = hi
                            weights = {ch: w for ch, w in weights.items() if w}
                            exterior = (scale//(u*r*r))*mu(a)*mu(d)*(r-abs(s))*(1+abs(h)%3)

                            # Directly impose the physical progression detector at evaluation.
                            for y in range(r):
                                exponents = Counter((s*(v-d*b)+h*y*inv(v, r)) % r for v in units(r))
                                for ch, w in weights.items():
                                    bucket = direct[ch][t, r, y]
                                    for k, count in exponents.items():
                                        bucket[k] += t*exterior*w*count

                            # Descend first, then synthesize target and endpoint on the same fraction.
                            for j in divisors(l):
                                step = l//j
                                if not mu(j) or gcd(j, m) != 1 or s % step:
                                    continue
                                for v in units(m):
                                    carrier = h1*inv(v, m) % m
                                    cp = ((s//step)*inv(j, m)*v*(period//m)
                                          -s*d*b*(period//r))
                                    for lift in range(t):
                                        freq = (carrier+lift*m)*(period//(t*m))
                                        ph = (cp-endpoint*freq) % period
                                        for ch, w in weights.items():
                                            coeff[ch][freq][ph] += exterior*w*mu(j)*step
    zero = roots(period, [])
    values, norms = {}, {}
    for ch in channels:
        direct_rows = direct[ch]
        spec = coeff[ch]
        out = []
        for target in range(120, 241, 2):
            physical = roots(period, ((w, k*(period//r)) for (t, r, y), p in direct_rows.items()
                                       if (target-endpoint) % t == 0 and (target-endpoint)//t % r == y
                                       for k, w in p.items()))
            fourier = roots(period, ((w, ph+f*target) for f, row in spec.items() for ph, w in row.items()))
            assert physical == fourier
            out.append(physical)
        values[ch] = out
        energy = add(*(abs_square(period, y) for y in out))
        # The Gram matrix of the 61 even targets has a +1 boundary column interaction.
        cols = {f: roots(period, ((w, ph) for ph, w in row.items())) for f, row in spec.items()}
        aligned = add(zero, *cols.values())
        gram = add(abs_square(period, aligned), *(tuple(60*x for x in abs_square(period,
                    add(cols.get(f, zero), cols.get(f+60, zero)))) for f in range(60)))
        assert energy == gram
        norms[ch] = energy
    for i in range(61):
        at = lambda ch: values[ch][i]
        assert add(at("outer_fast"), at("outer_slow"), at("outer_zero")) == zero
        assert add(at("low"), at("high")) == at("one")
        assert add(at("one"), at("outer_fast")) == at("all_fast")
        assert add(at("high"), at("high_zero"), at("high_slow")) == at("high_full")
    traces = {ch: Q(sum(c*ram(period, i) for i, c in enumerate(n)), scale**2)
              for ch, n in norms.items()}
    for ch in channels:
        assert traces[ch] > 0, ch
    cross = (traces["one"]-traces["low"]-traces["high"])/2
    assert cross != 0
    return {"even_targets": 61, "period": period, "integer_scale": scale,
            "nonunit_rows_with_high_inner_mass": mixed, "channels": len(channels),
            "field_traces_of_exact_energies": {ch: str(x) for ch, x in traces.items()},
            "low_high_cross_trace": str(cross), "low_energy_in_power_basis": list(norms["low"]),
            "low_energy_denominator": scale**2}


def principal_checks():
    """Test the two arithmetic projections before and after sorting lifted denominators."""
    counts = Counter()
    for m in range(1, 11):
        phi = len(units(m))
        for t in range(1, 7):
            q = t*m
            den = lcm(*(len(units(k)) for k in divisors(q)))
            endpoints = (5, 7, 11)
            rows = [(a+c*m, a, q//gcd(a+c*m, q))
                    for a in units(m) for c in range(t)]
            assert all(b % m == 0 and q % b == 0 for _, _, b in rows)
            for j in (1, 2, 3):
                if gcd(j, m) != 1:
                    continue
                # One complete-minus-flat scalar, normalized by j*m and with log(5) removed.
                left = {a: sum(mu(v)*(j*m*int(5*v % j == 0 and 5*v % m == inv(a, m))-1)
                               for v in range(2, 18)) for a in units(m)}
                mean_num = sum(left.values())
                assert sum(phi*c-mean_num for c in left.values()) == 0
                for N in range(q):
                    S = roots(q, ((phi*den*left[a], k*(N-n))
                                  for k, a, _ in rows for n in endpoints))
                    detected = roots(q, ((phi*den*left[a]*t, a*(N-n))
                                         for a in units(m) for n in endpoints if (N-n) % t == 0))
                    assert S == detected
                    # The continuous right mass in this finite example is fixed at three.
                    P = roots(q, ((phi*left[a]*3*mu(b)*(den//len(units(b))), k*N)
                                  for k, a, b in rows))
                    D = roots(q, ((mean_num*3*mu(b)*(den//len(units(b))), k*N)
                                  for k, _, b in rows))
                    rational = sum(mean_num*3*mu(q//w)*(den//len(units(q//w)))*ram(q//w, N)
                                   for w in divisors(t) if gcd(w, m) == 1)
                    assert D == roots(q, [(rational, 0)])
                    CperpS = roots(q, (((phi*left[a]-mean_num)*den, k*(N-n))
                                       for k, a, _ in rows for n in endpoints))
                    meanS = roots(q, ((mean_num*den, k*(N-n)) for k, _, _ in rows for n in endpoints))
                    CperpD = roots(q, (((phi*left[a]-mean_num)*3*mu(b)*(den//len(units(b))), k*N)
                                       for k, a, b in rows))
                    assert add(meanS, CperpS) == S
                    assert add(D, CperpD) == P
                    counts["projection_targets"] += 1
                    counts["nonzero_double_principal"] += bool(rational)
                    counts["distinct_right_and_double_principal"] += P != D
    assert counts["distinct_right_and_double_principal"] and counts["nonzero_double_principal"]
    return dict(counts)


@cache
def characters(m):
    """Logarithms of all characters in units of 1/phi(m) of one turn."""
    residues = units(m)
    order = len(residues)
    chars = [{1 % m: 0}]
    for g in residues:
        if g in chars[0]:
            continue
        powers = [1 % m]
        v = g
        while v not in chars[0]:
            powers.append(v)
            v = v*g % m
        chars = [{a*p % m: (phase+k*z) % order for a, phase in chi.items()
                  for k, p in enumerate(powers)}
                 for chi in chars for z in range(order) if len(powers)*z % order == chi[v]]
    assert len(chars) == order and all(len(chi) == order for chi in chars)
    return chars


def multiplier_checks():
    counts = Counter()
    primes = (5, 7, 11)
    for m in range(1, 18):
        group = units(m)
        order = len(group)
        for scale in range(1, 17):
            direct = Counter()
            for a in range(2, 24):
                for p in primes:
                    if a*p % scale == 0 and gcd(a*p//scale, m) == 1:
                        direct[a*p//scale % m] += mu(a)*p
            fourier = []
            for chi in characters(m):
                actual = roots(order, ((value, chi[w]) for w, value in direct.items()))
                factors = []
                for c in divisors(scale):
                    rem = scale//c
                    left = [(mu(c)*mu(a), chi[a % m]) for a in range(1, 24)
                            if 2 <= c*a < 24 and gcd(a, scale*m) == 1]
                    right = [(p, chi[(p//rem) % m]) for p in primes
                             if p % rem == 0 and gcd(p//rem, m) == 1]
                    if right and rem > 1:
                        assert len(right) == 1 and right[0][0] == rem
                        counts["fixed_prime_strata"] += 1
                    factors.extend((b*d, x+y) for b, x in left for d, y in right)
                assert actual == roots(order, factors)
                if any(chi.values()):
                    fourier.append(abs_square(order, actual))
                counts["multiplicative_character_factorizations"] += 1
            total = sum(direct.values())
            expected = order*sum(direct[a]**2 for a in group)-total**2
            assert add(roots(order, []), *fourier) == roots(order, [(expected, 0)])
            counts["mean_free_parseval"] += 1
        for d in range(1, 8):
            bb = [mu(b)*((3*b) % 8) for b in range(1, 29)]
            grouped = Counter()
            for b, value in enumerate(bb, 1):
                grouped[d*b % m] += value
            squared = [abs_square(m, roots(m, ((w, -s*d*b) for b, w in enumerate(bb, 1))))
                       for s in range(m)]
            assert add(*squared) == roots(m, [(m*sum(x*x for x in grouped.values()), 0)])
            counts["additive_multiplier_parseval"] += 1
    return dict(counts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="recompute and compare the complete JSON record")
    mode.add_argument("--write", action="store_true", help="write the complete JSON record beside the lab")
    args = ap.parse_args()
    if not __debug__:
        raise SystemExit("Run without optimization so that all exact checks execute.")
    record = {"fiber": fiber_checks(), "arithmetic": arith_checks(), "regions": region_checks(),
              "target": target_checks(), "principal": principal_checks(), "multiplier": multiplier_checks()}
    path = Path(__file__).with_name("results.json")
    if args.verify:
        if json.loads(path.read_text()) != record:
            raise SystemExit("exact result differs from results.json")
        print("All exact checks match results.json.")
    elif args.write:
        path.write_text(json.dumps(record, indent=2, sort_keys=True)+"\n")
        print("Wrote results.json.")
    else:
        print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
