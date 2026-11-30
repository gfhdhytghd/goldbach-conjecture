#!/usr/bin/env python3
"""Exact AM5 certificates. A finite comb is never identified with an infinite trace."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path


V = F(15, 64)
RHO = F(1, 256)
SIGMA = RHO
P0 = F(1, 64)
CAP = F(49, 256)


def check(test, context):
    if not test:
        raise ValueError(context)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def intersection(rows):
    matrix = [list(map(F, a)) + [F(c)] for a, c in rows]
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        v = matrix[i][i]
        matrix[i] = [x/v for x in matrix[i]]
        for j in range(len(matrix)):
            if j != i and (v := matrix[j][i]):
                matrix[j] = [x-v*y for x, y in zip(matrix[j], matrix[i])]
    return tuple(row[-1] for row in matrix)


def vertices(faces):
    dim = len(faces[0][0])
    result = set()
    for basis in combinations(faces, dim):
        point = intersection(basis)
        if point is not None and all(dot(a, point) <= c for a, c in faces):
            result.add(point)
    check(result, "empty polytope")
    return sorted(result)


def parameters(overlap, full):
    # beta, p, mu, kappa. The enumerated polytopes are closures.
    faces = [((-1, 0, 0, 0), 0), ((1, 0, 0, 0), F(3, 8)),
             ((0, -1, 0, 0), -RHO-SIGMA), ((0, 1, 0, 0), V/2),
             ((0, 0, -1, 0), 0), ((1, 0, 1, 0), F(1, 2)),
             ((0, 0, 0, -1), 0), ((-1, 0, 0, 2), 0)]
    if overlap:
        faces += [((1, -1, 0, 0), 0), ((0, 1, 0, 1), V/2)]
    else:
        faces += [((-1, 1, 0, 0), 0)]
    if full:
        faces += [((-1, 0, -1, 0), F(-1, 2))]
    else:
        faces += [((-1, 0, -4, 2), V-1)]
    return faces


def allowed(beta, p, mu, gain):
    return (0 < beta <= F(3, 8) and RHO+SIGMA < p < V/2
            and 0 <= mu <= F(1, 2)-beta and 0 < gain <= beta/2
            and (mu == F(1, 2)-beta or gain <= 2*mu-(1-V-beta)/2)
            and (p < beta or gain <= V/2-p))


def cells(beta, bmin, mode):
    # x=log_N H0, a=log_N A, z=log_N L, b=log_N M0
    faces = [((1, 0, 0, 0), F(1, 2)), ((-1, 0, 1, 0), 0),
             ((0, 0, -1, 0), -beta), ((0, -1, 0, 0), -V),
             ((-1, 1, 0, 0), F(1, 2)-V), ((-1, 0, 0, -1), F(-1, 2)),
             ((0, 0, 1, 1), F(1, 2)), ((0, 0, 0, -1), -bmin)]
    faces.append(((1, 0, -1, 0), RHO) if mode == "length" else ((-1, 0, 1, 0), -RHO))
    # A branch can degenerate or be empty at the absolute geometric cap.
    return vertices(faces)


def row_values(x, a, z, b):
    return (1-z/2, 1-b-z/2, F(5, 4)-2*z, F(3, 4)-z,
            1+min(RHO, x-z)/2-(a+z)/2, 1-b-(a+z)/2,
            F(3, 2)-2*b-(a+z)/2)


def lp_checks():
    pieces = {}
    for overlap in (False, True):
        for full in (False, True):
            name = ('overlap' if overlap else 'clean') + ('_full' if full else '_proper')
            vs = vertices(parameters(overlap, full))
            pieces[name] = dict(vertices=vs, min_beta=min(v[0] for v in vs),
                                max_gain=max(v[3] for v in vs))
    check(min(p['min_beta'] for p in pieces.values()) == 0, "open infimum")
    check(pieces['clean_proper']['min_beta'] == F(1, 128), "clean infimum")
    check(pieces['clean_proper']['max_gain'] == F(79, 512), "proper supremum")
    check(pieces['clean_full']['max_gain'] == F(3, 16), "full maximum")
    bench = {}
    settings = [(F(3, 16), CAP), (F(7, 32), CAP), (F(1, 4), CAP),
                (F(31, 128), CAP), (F(3, 16), F(19, 128)),
                (F(3, 8), F(25, 256)+F(1, 256)), (F(1, 256), CAP)]
    for beta, cap in settings:
        priced = set(cells(beta, 0, 'length') + cells(beta, 0, 'rho'))
        omitted = set(cells(beta, cap, 'length') + cells(beta, cap, 'rho'))
        maxima = tuple(max(row_values(*v)[i] for v in priced) for i in range(7))
        far = max(row_values(*v)[-1] for v in omitted)
        bound = max(maxima[0], maxima[4], far)
        if beta <= P0:
            bound = max(bound, 1+P0-V/2)
        check(allowed(beta, P0, cap, 1-bound), ('benchmark', beta, cap))
        check(far == F(3, 2)-2*cap-(V+beta)/2, "discarded corner")
        check(maxima[-1] == F(3, 2)-(V+beta)/2, "uncut D")
        if beta == F(3, 8):
            check((max(maxima[2], maxima[4]), max(maxima[3], maxima[5]),
                   max(maxima[0], maxima[4])) == (F(357, 512), F(89, 128), F(13, 16)),
                  "canonical R-P and R-D")
        bench[f'{beta}:{cap}'] = dict(p=P0, high_gain=1-bound, lifted_cap=min(RHO+cap, F(1, 2)-beta),
                                      row_maxima=maxima, omitted_mean_max=far,
                                      closed_omitted_witness=(F(1, 2), V, beta, cap))
    infimum = min(piece['min_beta'] for piece in pieces.values())
    return dict(coordinates=['beta', 'p', 'mu', 'gain'], closed_pieces=pieces, benchmarks=bench,
                beta_infimum=infimum, beta_infimum_attained=False,
                no_slow_overlap_infimum=pieces['clean_proper']['min_beta'],
                row_order=['perp_S_point', 'perp_Dx_rms', 'perp_Ex_point', 'perp_Ex_rms',
                           'mean_Ex_point', 'mean_Ex_rms', 'double_mean_point_and_rms'],
                fixed_reduced_eighth_inf=1-V-4*F(1, 8),
                sufficient_lifted_eighth_inf=1-V-4*(F(1, 8)-RHO),
                joint_power_gain=min(RHO/2, V/4, (V-RHO)/2, (F(1, 2)-V)/4,
                                     V/2-P0, F(3, 32)))


@cache
def divisors(n):
    small = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return tuple(small + [n//d for d in reversed(small) if d*d != n])


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d != n)


def prime(p):
    return p >= 2 and len(divisors(p)) == 2


@cache
def units(n):
    return tuple(v for v in range(n) if gcd(v, n) == 1)


def phi(n):
    return len(units(n))


@cache
def ram(n, k):
    return sum(d*mu(n//d) for d in divisors(gcd(n, k)))


@cache
def principal(q):
    return F(mu(q), phi(q))


def right_mean(t, m, n):
    return sum(principal(t*m//w)*ram(t*m//w, n) for w in divisors(t) if gcd(w, m) == 1)


@cache
def cyclotomic(n):
    current = [-1] + [0]*(n-1) + [1]
    for d in divisors(n)[:-1]:
        divisor = cyclotomic(d)
        quo = [0]*(len(current)-len(divisor)+1)
        for j in reversed(range(len(quo))):
            quo[j] = current[j+len(divisor)-1]
            for k, c in enumerate(divisor):
                current[j+k] -= quo[j]*c
        check(not any(current), "non-exact cyclotomic division")
        current = quo
    return tuple(current)


def field_reduce(mod, terms):
    poly = [0]*mod
    for freq, weight in terms.items():
        poly[freq % mod] += weight
    divisor = cyclotomic(mod)
    deg = len(divisor)-1
    for k in reversed(range(deg, mod)):
        if poly[k]:
            for j in range(deg):
                poly[k-deg+j] -= poly[k]*divisor[j]
    return tuple(poly[:deg])


def rational_value(mod, terms):
    coeff = field_reduce(mod, terms)
    check(not any(coeff[1:]), "unaccounted non-rational coefficient")
    return coeff[0]


def fiber_checks():
    tested = 0
    for r in range(1, 33):
        for m in divisors(r):
            l = r//m
            for a in range(m):
                for s in range(-1, r+1):
                    direct, lifted = defaultdict(int), defaultdict(int)
                    for v in units(r):
                        if v % m == a:
                            direct[s*v] += 1
                    if gcd(a, m) == 1:
                        for j in divisors(l):
                            stride = l//j
                            if gcd(j, m) == 1 and s % stride == 0:
                                freq = l*(s//stride)*pow(j, -1, m)*a
                                lifted[freq] += mu(j)*stride
                    check(field_reduce(r, direct) == field_reduce(r, lifted), (r, m, a, s))
                    tested += 1
    return tested


# Quartic compact test on (3/8,5/8), with integral 2/15 exactly.
def weight(x):
    return ((8*x-3)*(5-8*x))**2 if 3 < 8*x < 5 else F(0)


ZERO = F(2, 15)


def mass(lo, hi):
    lo, hi = max(F(3, 8), lo), min(F(5, 8), hi)
    def anti(x):
        t = 8*x-4
        return (t-F(2, 3)*t**3+t**5/5)/8
    return anti(hi)-anti(lo) if lo < hi else F(0)


@cache
def harmon(n):
    return sum((F(1, k) for k in range(1, n+1)), F(0))


def primitive(m, k):
    return sum(mu(m//d)*harmon(k//d) for d in divisors(m))


def valuation(n, p):
    count = 0
    while n % p == 0:
        count += 1
        n //= p
    return count


def harmonic_checks():
    steps = log_coeffs = intervals = 0
    for m in range(1, 65):
        partial = F(0)
        for k in range(96):
            if k:
                partial += F(ram(m, k), k)
            check(partial == primitive(m, k), ("primitive", m, k))
            steps += 1
        # Independent prime-log coordinates for -sum mu(m/d) log d.
        primes = [p for p in divisors(m) if prime(p)]
        for p in primes:
            coefficient = -sum(mu(m//d)*valuation(d, p) for d in divisors(m))
            check(coefficient == -int(len(primes) == 1), ("volume", m, p))
            log_coeffs += 1
        check(sum(mu(d) for d in divisors(m)) == int(m == 1), ("constant", m))
    for m in range(1, 16):
        for low, high in [(F(1, 100), F(3, 4)), (F(3, 20), F(4, 7)),
                          (F(1, 6), F(1, 3)), (F(2, 5), F(11, 20))]:
            bound = int(F(5, 8)/low)
            direct = sum(F(ram(m, k), k)*mass(k*low, k*high) for k in range(1, bound+1))
            cuts = {F(3, 8), F(5, 8)}
            for k in range(1, bound+1):
                cuts.update(y for y in (k*low, k*high) if F(3, 8) < y < F(5, 8))
            ordered = sorted(cuts)
            grouped = F(0)
            for a, b in zip(ordered, ordered[1:]):
                mid = (a+b)/2
                grouped += mass(a, b)*(primitive(m, int(mid/low))-primitive(m, int(mid/high)))
            check(direct == grouped, ("integrated comb", m, low, high))
            # Both evaluations subtract the identical formal log(high/low) * ZERO at m=1.
            intervals += 1
    return dict(finite_primitives=steps, independent_prime_log_coefficients=log_coeffs,
                quartic_integrals=intervals, zero_mode=ZERO)


@cache
def samples(n, u):
    return tuple((k, F(u, n)*weight(F(u*k, n))) for k in range(1, 5*n//(8*u)+1)
                 if 3*n < 8*u*k < 5*n)


def bins(n, level, m):
    if level**16 < n**3:
        return 0
    return 1 if m**256 <= n**49 else 2


def field_packets(n, row, nprime):
    """Direct nonzero-speed completion, h in every class, subtract h=0 once.
    Output three channels, each split as low, high kept m, high omitted m."""
    a0, p0, g, d, r = row
    u, t, db = a0*p0, g//d, d*(a0*p0//g)
    order = r*t
    polys = [[defaultdict(F) for _ in range(3)] for _ in range(3)]
    for h in range(r):
        l = gcd(h, r)
        m = r//l
        masks = [0, 0, 0]
        for ell in divisors(gcd(h*d, r)):
            masks[bins(n, ell, m)] += mu(ell)
        vector = dict.fromkeys(units(m), F(0))
        for v in units(r):
            vout = (h//l)*pow(v, -1, r) % m
            vector[vout] += int(v == db % r)-F(1, r)
        avg = sum(vector.values()) / phi(m)
        band = samples(n, u) + (((0, -ZERO),) if h == 0 else ())
        for j, mask in enumerate(masks):
            if not mask:
                continue
            for v, left in vector.items():
                for c in range(t):
                    raw = (v+c*m)*l
                    coeff = principal(order//gcd(order, raw))
                    for k, w in band:
                        phase = t*h*k
                        phys = raw*(n-nprime)-phase
                        pole = raw*n-phase
                        polys[0][j][phys % order] += mask*w*left
                        polys[1][j][pole % order] += mask*w*left*coeff
                        polys[2][j][pole % order] += mask*w*avg*coeff
    return [[rational_value(order, poly) for poly in ch] for ch in polys]


def divisor_packets(n, row, nprime):
    a0, p0, g, d, r = row
    u, t, db = a0*p0, g//d, d*(a0*p0//g)
    out = [[F(0) for _ in range(3)] for _ in range(3)]
    unit = int(gcd(db, r) == 1)
    low_small = all_mean = F(0)
    for m in divisors(r):
        l = r//m
        band = samples(n, u)
        puncture = ZERO if m == 1 else 0
        right = right_mean(t, m, n)
        double = (unit-F(phi(r), r))/phi(m)*right*(
            sum(w*ram(m, k) for k, w in band)-puncture)
        if m == r and gcd(d, r) == 1:
            all_mean += double
        delta = unit*sum(w*(right_mean(t, m, n-u*k)-right*F(ram(m, k), phi(m)))
                         for k, w in band)
        geo = F(0)
        if (n-nprime) % t == 0:
            for v in units(r):
                shifted = ((n-nprime)//t)*pow(v, -1, r)
                geo += t*(int(v == db % r)-F(1, r))*(
                    sum(w*ram(m, shifted-k) for k, w in band)-puncture)
        for ell in divisors(l*gcd(d, m)):
            j = bins(n, ell, m)
            for dest, value in zip(out, (geo, double+delta, double)):
                dest[j] += mu(ell)*value
            if j == 0 and m**256 <= n**49:
                low_small += mu(ell)*double
    check(sum(out[2]) == all_mean, ("all-mean survivor", n, row))
    if r**256 > n**49:
        check(low_small == -out[2][1], ("opposite small moduli", n, row))
    return out


def lattice_checks():
    # Freeze these tuples to test the lifted fiber incl. nonunits and t>1.
    # Small-block g is a model parameter, independent of the asymptotic G.
    rows = [(5, 7, 1, 1, 14), (13, 7, 1, 1, 15), (14, 7, 2, 2, 8),
            (15, 7, 3, 1, 6), (19, 7, 1, 1, 12), (21, 7, 3, 3, 6),
            (22, 7, 2, 1, 8), (26, 7, 2, 2, 10), (29, 7, 1, 1, 15)]
    vectors = []
    tested = complements = 0
    for n in range(256, 513, 2):
        nprime = next(q for q in range(n//2, (5*n+7)//8) if prime(q) and 3*n < 8*q < 5*n)
        v = [F(0)]*6
        for row in rows:
            a, p, g, d, _ = row
            check(prime(p) and a*p % g == 0 and g % d == 0, row)
            direct = field_packets(n, row, nprime)
            resolved = divisor_packets(n, row, nprime)
            complements += row[-1]**256 > n**49
            check(direct == resolved, ("fiber/comb/lift", n, row))
            geo, pole, mean = direct
            scalar = F(mu(a)*mu(d), a*p)
            values = (geo[0], geo[1]+geo[2], mean[1], mean[2],
                      pole[1]+pole[2]-mean[1]-mean[2], geo[1]+geo[2]-pole[1]-pole[2])
            v = [old+scalar*mass for old, mass in zip(v, values)]
            tested += 1
        check(v[1] == sum(v[2:]), ("signed high", n))
        vectors.append(v)
    gram = [[sum(v[i]*v[j] for v in vectors) for j in range(6)] for i in range(6)]
    check(all(gram[i][i] > 0 for i in range(6)), "missing model channel")
    check(gram[1][1] == sum(gram[i][j] for i in range(2, 6) for j in range(2, 6)),
          "Gram cross terms")
    low_corrected = sum((v[0]+v[2])**2 for v in vectors)
    check(low_corrected == gram[0][0]+2*gram[0][2]+gram[2][2], "truncated low correction")
    return dict(even_targets=len(vectors), tuple_comparisons=tested,
                channel_band_comparisons=9*tested, all_mean_survivors=tested,
                exact_small_complements=complements, labels=['geometric_low', 'geometric_high',
                'D_high_kept', 'D_high_omitted', 'P_high_minus_D_high', 'geometric_high_minus_P_high'],
                gram=gram, corrected_low_energy=low_corrected)


def sign_checks():
    cases = 0
    for h in (5, 7, 11, 13, 17, 19):
        for s in (3, 5, 7, 11, 13, 23, 31, 43):
            if h == s:
                continue
            for cut in range(h+1, 2*h+1):
                if 2*s < cut or cut <= s:
                    check(sum(mu(j) for j in divisors(2*h*s) if j >= cut) == 1, (h, s, cut))
                    cases += 1
    # Actual prime multiplier, both signs, complete signed high selector,
    # normalized by c_* W_D log(p0) and a common positive kernel scalar.
    examples = []
    for a in (17, 3*7):
        p0 = 523
        n = 2*a*p0
        prm = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
        for h in prm:
            for s in prm:
                r = 2*h*s
                if (h == s or gcd(a*p0, r) != 1 or not n < 4*r*r or r*r >= n
                        or not h**16 < n**3 <= (2*h)**16 or not
                        ((2*s)**16 < n**3 or n**3 <= s**16)):
                    continue
                sign = sum(mu(j) for j in divisors(r) if n**3 <= j**16)
                scalar = F(mu(a)*n, a*p0)*sign*(1-F(phi(r), r))*(F(1, 2)-ZERO)
                check(sign == 1 and scalar*mu(a) > 0 and prime(p0), "signed row")
                examples.append(dict(n=n, a=a, p0=p0, h=h, s=s, signed=scalar))
                break
            else:
                continue
            break
    check(len(examples) == 2, "both signs")
    return dict(divisor_tails=cases, normalized_central_rows=examples)


def even_columns():
    periods = interval_tests = 0
    for t in range(1, 32):
        for p in (1, 2, 3, 5, 7, 11, 13):
            if gcd(p, t) != 1:
                continue
            mean = int(t % 2 == 1 and p in (1, 2))
            pref = [F(0)]
            for i in range(1, 2*t*p+1):
                scalar = F(t, phi(t)) if gcd(2*i, t) == 1 else F(0)
                pref.append(pref[-1]+scalar*ram(p, 2*i)-mean)
            check(pref[t*p] == pref[-1] == 0, ("even period", t, p))
            bound = 2*p*len(divisors(t))*F(t, phi(t))
            for i in range(t*p):
                for length in (1, p, t, t*p):
                    check(abs(pref[i+length]-pref[i]) <= bound, ("discrepancy", t, p))
                    interval_tests += 1
            periods += 1
    # Only row majorants and the signed partition are modelled here.
    scales = []
    for s in (6, 12, 18):
        y = s**16
        nonzero = (y//2+1)-(y//6+1)
        energy = nonzero*s**26
        check(3*energy == s**42 and (s**42)**8 == y**21, "D=0 countermodel")
        scales.append(dict(Y=y, nonzero_even=nonzero, ternary_energy=energy))
    return dict(periods=periods, prefix_differences=interval_tests, envelope_examples=scales)


def verify_pairs(limit):
    for n in range(4, limit+1, 2):
        check(any(prime(p) and prime(n-p) for p in range(2, n//2+1)), ("prime pair", n))
    return (limit-2)//2


def energy_exponents():
    beta = F(3, 8)
    volume_error = 1+(V-beta)/2
    raw_mean = row_values(F(1, 2), V, beta, F(0))[-1]
    benchmark, cutoff = F(3, 16), F(1, 32)
    composite_tail = max(1-cutoff-benchmark/2, 1+(V-benchmark)/2-3*cutoff/2)
    result = dict(canonical_D_envelope=1+2*raw_mean, canonical_low_plus_D=3-beta,
                  canonical_composite_D=1+2*volume_error,
                  all_level_D_point_absolute=F(1, 2)+RHO,
                  all_level_D_point_zeta_RH=F(1, 2)+3*RHO/2-V/2,
                  subquarter_composite_D_point=1+(V-F(31, 128))/2,
                  benchmark_composite_threshold=(V-benchmark)/3,
                  benchmark_composite_above_one_32_point=composite_tail,
                  benchmark_composite_above_one_32_energy=1+2*composite_tail)
    check(tuple(result.values()) == (F(217, 64), F(21, 8), F(183, 64),
                                     F(129, 256), F(199, 512), F(255, 256),
                                     F(1, 64), F(125, 128), F(189, 64)), "moment exponents")
    return result


def serialize(value):
    if isinstance(value, F):
        return str(value)
    raise TypeError(type(value).__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--verify', action='store_true')
    action.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = dict(lp=lp_checks(), fibers=fiber_checks(), harmonic=harmonic_checks(),
                lattice=lattice_checks(), signs=sign_checks(), even_columns=even_columns(),
                energy_exponents=energy_exponents(),
                genuine_pairs_to_1024=verify_pairs(1024),
                signed_D_subcubic_established=False, signed_D_cubic_lower_bound_established=False,
                sharp_standalone_spectral_moment_established=False)
    target = Path(__file__).with_name('results.json')
    report = json.dumps(data, indent=2, sort_keys=True, default=serialize)+'\n'
    if args.write:
        target.write_text(report, encoding='utf-8')
    else:
        check(target.read_text(encoding='utf-8') == report, "certificate differs")
    print(f"AM5: {data['fibers']} fibers; {data['lattice']['channel_band_comparisons']} "
          f"channel/band identities; {len(data['lp']['closed_pieces'])} closed polytopes.")


if __name__ == '__main__':
    main()
