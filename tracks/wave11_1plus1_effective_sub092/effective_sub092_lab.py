#!/usr/bin/env python3
"""Exact conductor factors and continuous rational strip certificates for AE1."""
import argparse
import json
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path

RESULTS = Path(__file__).with_name('results.json')
LIMIT = 40
TARGETS = range(2, 121, 2)


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


@cache
def factors(n):
    result = []
    for p in range(2, n + 1):
        if p * p > n:
            break
        if n % p == 0:
            q = 1
            while n % p == 0:
                q *= p
                n //= p
            result.append((p, q))
    if n > 1:
        result.append((n, n))
    return tuple(result)


@cache
def phi(n):
    return prod(q - q//p for p, q in factors(n))


def squarefree(n):
    return all(q == p for p, q in factors(abs(n)))


def fundamental(d):
    return (d != 0 and ((d % 4 == 1 and squarefree(d)) or
            (d % 4 == 0 and (d//4) % 4 in (2, 3) and squarefree(d//4))))


def kronecker_unit(d, a):
    """(d/a) for a positive denominator coprime to d, including its 2-part."""
    check(a > 0 and gcd(d, a) == 1, ('Kronecker arguments', d, a))
    sign = 1
    while a % 2 == 0:
        a //= 2
        if d % 8 in (3, 5):
            sign = -sign
    d %= a
    while d:
        while d % 2 == 0:
            d //= 2
            if a % 8 in (3, 5):
                sign = -sign
        if a % 4 == d % 4 == 3:
            sign = -sign
        d, a = a % d, d
    check(a == 1, 'Jacobi termination')
    return sign


@cache
def units(q):
    return tuple(x for x in range(q) if gcd(x, q) == 1)


@cache
def characters(q):
    """Enumerate homomorphisms, storing the phase numerator modulo φ(q)."""
    m = phi(q)
    rows = [{1 % q: 0}]
    while len(rows[0]) < m:
        base = next(x for x in units(q) if x not in rows[0])
        powers = [1 % q]
        end = base
        while end not in rows[0]:
            powers.append(end)
            end = end * base % q
        rows = [{a*b % q: (v+i*t) % m for a, v in row.items() for i, b in enumerate(powers)}
                for row in rows for t in range(m) if (len(powers)*t-row[end]) % m == 0]
    result = tuple(tuple(row[x] for x in units(q)) for row in rows)
    check(len(set(result)) == len(result) == m, ('dual size', q))
    return result


@cache
def conductor(q, row):
    for d in range(1, q + 1):
        if q % d:
            continue
        fiber = {}
        if all(fiber.setdefault(x % d, t) == t for x, t in zip(units(q), row)):
            return d
    raise ArithmeticError(('conductor', q, row))


@cache
def primitive_rows(q):
    return tuple(row for row in characters(q) if conductor(q, row) == q)


@cache
def lift(d, row, q):
    phases = dict(zip(units(d), row))
    return tuple(phases[x % d] * (phi(q)//phi(d)) for x in units(q))


def quadratic_parts(D):
    r = abs(D)
    parts = {}
    for p, q in factors(r):
        rest = r//q
        # CRT lift, with every other component equal to 1.
        row = tuple(0 if kronecker_unit(D, 1 + rest*((x-1)*pow(rest, -1, q) % q)) == 1
                    else phi(q)//2 for x in units(q))
        check(row in primitive_rows(q), ('quadratic primitive component', D, q))
        parts[p] = (q, row)
    return parts


def divide_monic(pol, divisor):
    rem = list(pol)
    out = [0] * max(0, len(rem)-len(divisor)+1)
    for k in reversed(range(len(out))):
        out[k] = rem[k+len(divisor)-1]
        for i, v in enumerate(divisor):
            rem[k+i] -= out[k]*v
    return out, rem[:len(divisor)-1]


@cache
def cyclotomic(m):
    pol = [-1] + [0]*(m-1) + [1]
    for d in range(1, m):
        if m % d == 0:
            pol, rem = divide_monic(pol, cyclotomic(d))
            check(not any(rem), ('cyclotomic division', m, d))
    return tuple(pol)


def ramanujan(p, q, k):
    if k % q == 0:
        return phi(q)
    return -q//p if k % (q//p) == 0 else 0


@cache
def gauss_norms(p, q, row):
    """Direct |G(k)|² = sum_h χ(h)c_q(k(h−1)), reduced in Z[X]/Φ_φ(q)."""
    m = phi(q)
    c = conductor(q, row)
    norms = []
    for k in range(q):
        pol = [0]*m
        for x, t in zip(units(q), row):
            pol[t] += ramanujan(p, q, k*(x-1))
        _, rem = divide_monic(pol, cyclotomic(m))
        check(not any(rem[1:]), ('nonrational norm', q, c, k))
        direct = rem[0]
        expected = (ramanujan(p, q, k)**2 if c == 1 else
                    (q//c)**2*c if gcd(k, q) == q//c else 0)
        check(direct == expected, ('induced Gauss norm', q, c, k, direct, expected))
        norms.append(direct)
    return tuple(norms)


@cache
def local_pair(p, q1, row1, q2, row2):
    q = max(q1, q2)
    m = phi(q)
    x, y = lift(q1, row1, q), lift(q2, row2, q)
    z = tuple((u+v) % m for u, v in zip(x, y))
    c = conductor(q, z)
    if q1 != q2:
        check(c == q, ('unequal conductors', p, q1, q2, c))
    tau2 = gauss_norms(p, q, x)[1 % q] * gauss_norms(p, q, y)[1 % q]
    # The two unit-frequency transforms conjugate their characters. Conjugation
    # preserves these norms, directly from the real Ramanujan autocorrelation.
    norms = gauss_norms(p, q, z)
    return c, tuple(F(tau2*v, m**4) for v in norms)


@cache
def signed_factor(p, n):
    if n % p == 0:
        return F(p, p-1)
    return F(p*(p-2), (p-1)**2)


@cache
def free_ratio(p):
    # K is the product of these over odd primes. The target n is even.
    return 1 + F(2, p*(p-2)) if p > 2 else F(1)


def verify_free_primes():
    """Direct principal additive sums cover every prime of every finite correction."""
    ceiling = max(TARGETS)
    prime_count = residue_tests = 0
    for p in range(2, ceiling+1):
        if factors(p) != ((p,p),):
            continue
        prime_count += 1
        q = p
        while q <= ceiling:
            direct = {}
            for k in {1} | {n % q for n in TARGETS}:
                poly = [0]*q
                for x in units(q):
                    poly[k*x % q] += 1
                _, rem = divide_monic(poly, cyclotomic(q))
                check(rem[0] == ramanujan(p,q,k) and not any(rem[1:]),
                      ('direct principal additive sum',p,q,k))
                direct[k] = rem[0]
                residue_tests += 1
            if q == p:
                for n in TARGETS:
                    raw = 1 + F(direct[1]**2*abs(direct[n % p]), (p-1)**2)
                    expected = 1 if n % p == 0 else free_ratio(p)
                    check(raw/signed_factor(p,n) == expected, ('free Euler ratio',p,n))
            else:
                check(direct[1] == 0, ('higher free power vanishes',p,q))
            q *= p
    return dict(primes=prime_count, prime_power_frequencies=residue_tests,
                prime_upper_bound=ceiling)


@cache
def corrections(ell, n):
    # Exact finite correction in (sum |C_q|)/(S(n) K).
    fixed_signed = prod(signed_factor(p, n) for p, _ in factors(ell))
    removed = prod(free_ratio(p) for p, _ in factors(lcm(ell, n)))
    return (fixed_signed*removed)**2


@cache
def verify_profile(r, d, c, direct_factors):
    """CRT combines exact local norms even when the lcm exceeds 40."""
    g, ell = gcd(r, d), lcm(r, d)
    mismatch = r*d//g**2
    check(c % mismatch == 0 and ell % c == 0, ('product conductor', r, d, c))
    support = all(squarefree(ell//v) and gcd(ell//v, v) == 1 for v in (r, d))
    unmatched = tuple(p for p, _ in factors(mismatch))
    exact_weight = (F(1, prod(p-2 for p in unmatched)) if
                    squarefree(mismatch) and mismatch % 2 else F(0))
    vanish = shared_ramified = unmatched_unit = 0
    max_ratio = F(0)
    for n in TARGETS:
        fixed = F(1)
        formula = r*d if support else 0
        for p, q, pc, values in direct_factors:
            observed = values[(-n) % q]
            fixed *= observed
            if pc == 1:
                formula *= ramanujan(p, q, n)**2
            elif gcd(q, n) == q//pc:
                formula *= (q//pc)**2*pc
            else:
                formula = 0
            relative = observed / signed_factor(p, n)**2
            if p in unmatched:
                if observed:
                    check(p != 2 and n % p and q == p and relative == F(1, (p-2)**2),
                          ('unmatched Euler factor', p, r, d, n))
                    unmatched_unit += 1
            elif n % p == 0:
                check(relative <= 1, ('shared ramified factor', p, r, d, c, n))
                shared_ramified += 1
            else:
                check(relative <= (3 if p == 3 else 1), ('shared unit', p, r, d, c, n))
        check(fixed == F(formula, phi(ell)**4), ('AC3 product (13)', r, d, c, n))
        ratio = fixed/corrections(ell, n)
        max_ratio = max(ratio, max_ratio)
        # K <= 4 by the telescoping product in the paper. All tests are squared.
        check(ratio <= 3*exact_weight**2 and ratio*mismatch <= 3, ('global decay', r,d,c,n))
        check(16*ratio <= 16**2, ('uniform absolute series', r,d,c,n))
        check(r*d*c*gcd(ell//c,n)**2*mismatch**2 <= ell**4, ('cleared totient',r,d,c,n))
        if r == 1:
            if not squarefree(d) or gcd(d, n) != 1:
                check(fixed == 0, ('pole support', d, n))
            else:
                check(fixed == F(d**2, phi(d)**4), ('pole numerator', d,n))
                removed = prod(free_ratio(p)**2 for p,_ in factors(lcm(d,n)))
                check(ratio == exact_weight**2/removed, ('exact normalized pole product',d,n))
            check(ratio <= exact_weight**2, ('sharp pole upper bound',d,n))
        vanish += fixed == 0
    return vanish, shared_ramified, unmatched_unit, max_ratio


def finite_coverage():
    discriminants = [D for D in range(-LIMIT, LIMIT+1) if fundamental(D)]
    regular = {d: list(product(*(primitive_rows(q) for _, q in factors(d))))
               for d in range(1, LIMIT+1)}
    # Independent dimension check by inversion of φ(q)=sum_{d|q} primitive_count(d).
    for q in regular:
        check(sum(len(regular[d]) for d in regular if q % d == 0) == phi(q), ('dimension',q))
    rows = []
    for D in discriminants:
        r = abs(D)
        exc = quadratic_parts(D)
        pairs = zero = shared = split = self_pairs = 0
        maximum = F(0)
        for d, characters_at_d in regular.items():
            for components in characters_at_d:
                reg = {p:(q, row) for (p,q),row in zip(factors(d), components)}
                work = []
                for p in sorted(exc.keys() | reg.keys()):
                    q1, x = exc.get(p, (1,(0,)))
                    q2, y = reg.get(p, (1,(0,)))
                    c, values = local_pair(p, q1, x, q2, y)
                    work.append((p, max(q1,q2), c, values))
                c = prod(item[2] for item in work)
                z, sh, un, mx = verify_profile(r, d, c, tuple(work))
                pairs += 1
                zero += z
                shared += sh
                split += un
                maximum = max(mx, maximum)
                self_pairs += (d == r and c == 1)
        check(self_pairs == 1, ('inverse including exceptional character', D))
        rows.append(dict(D=D, pairs=pairs, targets=pairs*len(TARGETS), zero=zero,
                         shared_at_divisors_of_target=shared, nonzero_unmatched_slots=split,
                         max_squared_ratio_after_removing_K=str(maximum)))
    return dict(fundamental_discriminants=discriminants, pole_discriminant=1,
                direct_free_factor_checks=verify_free_primes(),
                primitive_characters_by_conductor={str(d):len(v) for d,v in regular.items()},
                target_interval=[2,120,2], by_discriminant=rows,
                pairs=sum(x['pairs'] for x in rows), pair_targets=sum(x['targets'] for x in rows),
                distinct_local_gauss_tables=gauss_norms.cache_info().currsize,
                distinct_global_profiles=verify_profile.cache_info().currsize,
                pole_example_m_three_halves_fails=dict(r=1, d=5, c=5, n=2,
                    gcd_envelope_squared='1/25', proposed_squared='1/125'))


def positive(name, values):
    value = min(values)
    check(value > 0, (name, value))
    return str(value)


def schedule():
    B, f, pad = F(131,20), F(1,2), F(1,10000)
    A = 2+pad
    c_p, c_e, c_q = F(201,100), F(301,100), F(401,100)
    lin, quad, absolute = F(1001,1000), F(501,1000), F(1,4)
    strips = [('pole', c_p, 1+f+pad, F(1,18), F(451,100), lin, f/2),
              ('exceptional', c_e, 1+pad, F(1,14), F(351,100), lin, f/2),
              ('quadratic', c_q, 1+f+pad, F(1,18), F(451,100), quad, f/4),
              ('large_r', c_q, 2+pad, F(1,18), F(601,100), absolute, F(0))]
    margins = {}
    for name, c, z, u, k, power, page in strips:
        margins[name] = {'cut':str(u), 'k':str(k), 'power_of_Delta':str(power),
                         'k_padding':positive(name,[k*(1-6*u)-A*z]),
                         'small_strip':positive(name,[B-c-power*k]),
                         'intermediate_strip':positive(name,[(B-c)*u-page])}
    # The exponent inequalities are multi-affine in (α_lower,θ,v) on each
    # α_lower <= θ or >= θ polygon. Interpolate over the polygon vertices
    # at each endpoint of v. The proof applies to all 10,000 boxes at once.
    zero, one = F(0), F(1)
    polygons = [[(zero,zero),(zero,f),(f,f)], [(zero,zero),(one,zero),(one,f),(f,f)]]
    endpts = [F(0), F(1,5)]
    vals = {'pole_density':[], 'exc_density':[], 'reg_density':[]}
    for polygon in polygons:
        for alpha, theta in polygon:
            for v in endpts:
                # Remove the zero common intercept by certifying a stronger
                # coefficient inequality: 1/2 >= A v, then compare slopes.
                vals['pole_density'].append(c_p-A*(1+3*pad))
                vals['exc_density'].append(c_e-A*(1+theta+3*pad))
                vals['reg_density'].append(c_q-A*(1+alpha+3*pad))
                exponent = A*(1+alpha+3*pad)*v
                check(exponent-alpha/2 <= c_p*v, ('pole box',alpha,v))
                check(exponent-max(zero, alpha-theta)/2 <= c_e*v, ('exceptional box',alpha,theta,v))
                check(exponent <= c_q*v, ('regular box',alpha,v))
    for key, values in vals.items():
        margins[key] = positive(key,values)
    large_vertices = [(zero,f),(one,f),(one,one),(zero,one)]
    margins['large_conductor_density'] = positive('large conductor density', [
        c_q-A*(1+alpha+3*pad) for alpha, _ in large_vertices])
    margins['large_conductor_repulsion'] = positive('large conductor repulsion', [
        F(601,100)*(1-6*u)-A*(1+theta+pad)
        for _, theta in large_vertices for u in (zero,F(1,18))])
    for polygon in polygons:
        for _, theta in polygon:
            # x = log(r/g)/log P. The product is affine in x for each u.
            for x in (zero,theta):
                for u in (zero,F(1,14)):
                    check(x*(lin*F(351,100)*u-F(1,2)) <= 0,
                          ('uniform exceptional cofactor',theta,x,u))
    margins.update(cofactor_capacity=positive('cofactor',[F(1,2)-lin*F(351,100)/14]),
                   linear_relative_power=positive('linear relative power',[lin-1]),
                   quadratic_relative_power=positive('quadratic relative power',[2*quad-1]),
                   mismatch_capacity=positive('dyadic weight',[F(1,2)-A/5]),
                   montgomery_padding=positive('Montgomery',[F(501,100)-3*(2+3*pad)/(1+F(1,5))]),
                   bulk=positive('bulk',[(B-F(501,100))/5-f/2]),
                   left_of_half=positive('left',[B/2-(2+3*pad)-f/2]),
                   nonstationary_tail=positive('tail',[pad*(40001-1)-F(5,2)-f/2]),
                   moderate=positive('moderate',[B/f-8]),
                   completion=positive('completion',[F(1,2)-f/2]),
                   concrete_slack=positive('concrete',[F(924,1000)-(1-f/B)]))
    # Counterexample to the unweighted θ-only linear-strip inference.
    weak_B = F(27,4)
    lower = f/(2*(weak_B-3))
    upper = (1-2*(1+f)/(weak_B-3))/6
    check(lower > upper, 'should reject incompatible unweighted cut')
    # Conditional schedules: only their rational implications are certified.
    def conditional(B, v0):
        # At v0 the mismatch costs at most A v0 or 3 v0/(1+v0).
        # Use t=3/4 from the exact local product, and bounded slopes above v0.
        total = {'pole':B*v0-3*v0/(1+v0)-f/2,
                 'exc':B*v0-3*(1+f)*v0/(1+v0)-f/2,
                 'square_root':B*v0-6*v0/(1+v0)-f/4,
                 'bulk_integral_slope':B-6/(1+v0)**2,
                 'weight':F(3,4)-3*v0/(1+v0),
                 'extended_density_weight':F(3,4)-2*v0,
                 'pole_low':B-2-2*(1+f),'exc_low':B-2*(1+f)-2,
                 'square_root_low':B-4-(1+f),
                 'pole_middle':(B-2)/5-f/2,'exc_middle':(B-2*(1+f))/5-f/2,
                 'square_root_middle':(B-4)/5-f/4,
                 'deep':B/2-2-f/2}
        assumptions = ['effective common-modulus slope 2+e through v=1/5 with polynomial heights']
        if v0 > F(1,5):
            assumptions.append('effective log-free density with coefficient 2+e through v=11/50')
        return dict(B=str(B), Jutila_density_right_endpoint=str(v0), assumptions=assumptions,
                    pre_slack=str(1-f/B), margins={k:positive(k,[v]) for k,v in total.items()})
    return dict(B=str(B), f=str(f), width=str(1/B), power_boxes=10000, s=str(pad), e=str(pad),
                derivative_order=40001, target_powers=['12/13 + epsilon','231/250','25/27 + epsilon','463/500'],
                pre_slack=str(1-f/B), continuous_regions={'small_conductor_polygons':[[[str(x),str(y)] for x,y in poly] for poly in polygons],
                'v_endpoints':[str(v) for v in endpts],
                'large_conductor_vertices':[[str(x),str(y)] for x,y in large_vertices]},
                strict_margins=margins, incorrect_theta_only_cut=[str(lower),str(upper)],
                hypothetical_hybrid_repulsion=[conditional(F(6),F(1,5)),conditional(F(277,50),F(11,50))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='recompute and compare byte for byte')
    args = parser.parse_args()
    result = {'finite_euler_products':finite_coverage(), 'rational_schedule':schedule()}
    data = (json.dumps(result, indent=2, sort_keys=True)+'\n').encode()
    if args.verify:
        check(RESULTS.read_bytes() == data, 'stored certificate differs')
    else:
        RESULTS.write_bytes(data)
    finite = result['finite_euler_products']
    print(f"{finite['pairs']} character pairs, {finite['pair_targets']} pair-targets, "
          f"{finite['distinct_local_gauss_tables']} exact local Gauss tables; continuous budgets passed")


if __name__ == '__main__':
    main()
