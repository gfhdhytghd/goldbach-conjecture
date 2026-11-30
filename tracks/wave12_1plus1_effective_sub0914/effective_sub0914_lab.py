#!/usr/bin/env python3
"""Finite character tests, exact schedule certificates, and a Fourier quadrature."""
import argparse
import cmath
import itertools
import json
import math
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
Z, SWITCH, TINY, X = Q(4, 45), Q(47, 480), Q(1, 100), Q(1, 12)
B = Q(107, 25)


def full(v):
    return 3 * (3 - 4*v) / (4*(1 - 2*v)*(1 - 4*v))


def mean(v):
    return 1 + full(v)/2


CRITICAL = mean(Z) + 1/(8*Z)


def divisors(n):
    return [i for i in range(1, n+1) if n % i == 0]


def units(q):
    return [i for i in range(q) if math.gcd(i, q) == 1]


def characters(q):
    """Extend homomorphisms of the generated subgroup to each next generator."""
    result = [{1 % q: Q(0)}]
    for g in units(q):
        prev = result[0]
        if g in prev:
            continue
        powers = [1 % q]
        h = g
        while h not in prev:
            powers.append(h)
            h = h*g % q
        result = [{a*p % q: (val + j*(c[h]+n)/len(powers)) % 1
                   for a, val in c.items() for j, p in enumerate(powers)}
                  for c in result for n in range(len(powers))]
    assert len(result) == len(units(q))
    for c in result:
        for a,b in itertools.product(units(q),repeat=2):
            assert c[a*b % q] == (c[a]+c[b]) % 1
    return result


def conductor(chi, q):
    for d in divisors(q):
        projected = {a % d: v for a, v in chi.items()}
        if all(projected[a % d] == v for a, v in chi.items()):
            return d
    raise AssertionError("unreachable conductor")


def mobius(n):
    p, sign = 2, 1
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return sign if n == 1 else -sign


def exact_ldl_positive(matrix):
    """Sylvester pivots of a rational symmetric matrix (strict positivity)."""
    a = [row[:] for row in matrix]
    pivots = []
    for k, row in enumerate(a):
        pivot = row[k]
        assert pivot > 0
        pivots.append(pivot)
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j] -= a[i][k]*row[j]/pivot
    return min(pivots)


def character_tests():
    limit, length = 18, 11
    primitive = {q: [c for c in characters(q) if conductor(c, q) == q]
                 for q in range(1, limit+1)}
    phi = {q: len(units(q)) for q in range(1, limit+1)}
    tables = []
    product_cache = {}
    for k in (1, 2, 3, 4, 6, 9):
        moduli = list(range(k, limit+1, k))
        fractions = sorted(Q(a, q) for q in moduli for a in units(q))
        gaps = [b-a for a,b in zip(fractions, fractions[1:])]
        gaps.append(1 + fractions[0] - fractions[-1])
        assert min(gaps) >= Q(k, limit**2)
        products, max_lcm = 0, 0
        for q, r in itertools.product(moduli, repeat=2):
            ell = math.lcm(q, r)
            assert ell*k <= q*r
            max_lcm = max(max_lcm, ell)
            if (q, r) not in product_cache:
                count = 0
                for c, e in itertools.product(primitive[q], primitive[r]):
                    chi = {a: (c[a % q] - e[a % r]) % 1 for a in units(ell)}
                    cond = conductor(chi, ell)
                    assert ell % cond == 0 and cond % (q*r//math.gcd(q,r)**2) == 0
                    count += 1
                product_cache[q, r] = count
            products += product_cache[q, r]
        gram = []
        for n in range(1, length+1):
            row = []
            for m in range(1, length+1):
                entry = Q(0)
                for q in moduli:
                    if math.gcd(n*m, q) != 1:
                        continue
                    orth = sum(mobius(q//d)*phi[d] for d in divisors(q) if (n-m) % d == 0)
                    observed = sum(cmath.exp(2j*math.pi*float(c[n%q]-c[m%q]))
                                   for c in primitive[q])
                    assert abs(observed-orth) < 1e-10
                    entry += Q(q, phi[q])*orth
                row.append(entry)
            gram.append(row)
        ceiling = Q(limit**2, k) + 13*length  # 4*pi < 13
        piv = exact_ldl_positive([[(ceiling if i == j else 0)-gram[i][j]
                                  for j in range(length)] for i in range(length)])
        tables.append(dict(k=k, characters=sum(len(primitive[q]) for q in moduli),
                           product_pairs=products, max_lcm=max_lcm, spacing=str(min(gaps)),
                           min_sylvester_pivot=str(piv)))
    return dict(Q=limit, polynomial_length=length, restricted_families=tables)


def vertices(halfspaces):
    """Exact intersections of triples n.x=c, retained when all n.x<=c."""
    found = set()
    for tri in itertools.combinations(halfspaces, 3):
        a = [list(map(Q, row)) for row in tri]
        for j in range(3):
            pivot = next((i for i in range(j,3) if a[i][j]), None)
            if pivot is None:
                break
            a[pivot], a[j] = a[j], a[pivot]
            a[j] = [v/a[j][j] for v in a[j]]
            for i in range(3):
                if i != j:
                    a[i] = [v-a[i][j]*w for v,w in zip(a[i],a[j])]
        else:
            pt = tuple(row[-1] for row in a)
            if all(sum(p*x for p,x in zip(row,pt)) <= row[-1] for row in halfspaces):
                found.add(pt)
    assert found
    return sorted(found)


def polygons():
    # Variables are the conductor exponent, reference exponent and gcd exponent.
    base = [(-1,0,0,0),(1,0,0,1),(0,-1,0,0),(0,1,0,Q(1,2)),
            (0,0,-1,0),(-1,0,1,0),(0,-1,1,0)]
    cuts = [[(1,-1,0,0)], [(-1,1,0,0),(17,-21,0,0)], [(-17,21,0,0)]]
    report = []
    for extra in cuts:
        pts = vertices(base+extra)
        entries = []
        for a, t, k in pts:
            m = t+a-2*k
            for v in (Q(0),TINY):
                assert 4*a*v-Q(7,8)*m <= 4*t*v
            c = min(2*a,4*a-12*Q(7,8)*m)
            assert c <= 42*t/17
            for v in (X,Q(1,5)):
                loss = min(2*a*v,4*a*v-Q(7,8)*m)-B*v
                assert loss < -Q(1,4)
            entries.append(dict(point=list(map(str,(a,t,k))), slope_at_linear_split=str(c)))
        report.append(entries)
    # Full regular count is affine in a for each v and maximized at a=1.
    for a,t,k in vertices(base):
        for v in (Q(0), TINY, X, Z, SWITCH, Q(1,5)):
            h = Q(3,4)*(a/(1-2*v) + 2*a/((1-2*v)*(1-4*v)) + 2*(1-a)/(1-4*v))
            assert h <= full(v)
            assert Q(3,8)*(2*t+a+(t+a-k)+2*(1-a)) <= Q(21,16)
    # Coarse proposed row 2, including the b-weight only in the middle.
    regions = [[],[(1,-1,0,0)],[(-1,1,0,0),(3,-5,0,0)],[(-3,5,0,0)]]
    for i,extra in enumerate(regions[1:]):
        for a,t,k in vertices(base+extra):
            eta = max(Q(0),a-t)
            A = max(Q(0),t/2-3*eta/4)
            if i < 2:
                assert 4*a+2+6*A <= 2+7*t
            # Derivative of the bulk phase is at most 25/6.
            assert 6*a/(1+Q(1,5))**2 <= Q(25,6)
            assert 5*(6*a*Q(1,5)/(1+Q(1,5))-3*eta/4+t/2) <= Q(35,8)
    return report


def detector_corners():
    rows = []
    for a, y in itertools.product((Q(4,5), Q(1)), (Q(2), Q(3))):
        condition = (4*a-3)*(16+2-Q(8,3))
        terms = [4*(1-a), 8*(1-2*a)+2*y, 14-18*a+y/2, 6*(13-18*a)+3*y]
        ceiling = 2*(1-a)*y
        assert condition > y*(1+Q(1,200))
        assert all(v <= ceiling for v in terms)
        rows.append(dict(size_exponent=str(a), length_ratio=str(y), ceiling=str(ceiling),
                         hypothesis_surplus=str(condition-y*(1+Q(1,200))),
                         four_surpluses=[str(ceiling-t) for t in terms]))
    return rows


def restricted_row():
    # x is the nonnegative excess of the conductor exponent above the k exponent.
    corners = []
    for x,v in itertools.product((Q(0),Q(1)),(Q(0),Q(1,5))):
        power = 2*(1+x)*v-x/2
        assert power <= 2*v
        corners.append(dict(excess=str(x),depth=str(v),row_power=str(power)))
    for v in (Q(1,5),Q(1,3),Q(1,2)):
        assert 8*(1+v)*(Q(35,8)*v-6*v/(1+v)+Q(1,8)) == (5*v-1)*(7*v-1)
    return dict(shallow_corners=corners, shallow_slope=3, middle_B="21/4",
                bulk_B="35/8", deep_B="15/4", tiny_limit_B="11/2")


def schedules():
    K = Q(21,16)
    assert K/(2*(1-6*Z)) == 1/(8*Z) == Q(45,32)
    assert CRITICAL == Q(146881,34336)
    rq = lambda v: Q(45,4)-Q(289035,2146)*v+Q(225090,1073)*v*v
    def identity(v):
        return ((CRITICAL-mean(v))*v-Q(1,8))*(1-2*v)*(1-4*v) - (v-Z)*rq(v)/8
    # Both cleared sides have degree at most three.
    assert all(identity(v) == 0 for v in (Q(0),Z,SWITCH,Q(1,5)))
    assert rq(SWITCH)>0 and -Q(289035,2146)+2*Q(225090,1073)*SWITCH < 0
    costs = dict(regular_tiny=full(TINY)+K/(2*(1-6*TINY)), regular_low=CRITICAL,
                 regular_transition_end=mean(SWITCH)+1/(8*SWITCH),
                 regular_jutila=3+1/(8*SWITCH), regular_bulk=Q(18,5)+Q(5,8),
                 regular_deep=2*(Q(3,2)+Q(1,8)),
                 linear_tiny=2+K/(1-6*TINY),linear_repelled=Q(21,17)+K/(1-6*X),
                 linear_middle=Q(21,17)+1/(4*X),linear_bulk=Q(12,5)+Q(5,4),
                 linear_deep=2*(1+Q(1,4)), large_conductor=Q(4))
    assert all(v <= CRITICAL for v in costs.values()) and CRITICAL < B
    assert Q(1,2)/CRITICAL == Q(17168,146881)
    assert Q(221,250) - (1-Q(1,2)/B) == Q(11,13375)
    assert 1-Q(1,2)/Q(21,4) == Q(19,21) < Q(10,11)
    # In the Jutila-only schedule, the higher-depth means are <= 15/4
    # even with just the Montgomery 3/(1+v) estimate.
    assert 3+Q(3,2)/(1-6*Q(1,18)) == 3+Q(1,8)/Q(1,18) == Q(21,4)
    assert Q(15,4)+Q(5,8) < Q(21,4)
    small = Q(1,10**8)
    nu = Q(1,10**10)
    mu_extra = Q(1,10**7)
    padded = Q(1,10000)
    # The estimates in section 5 bound every perturbation in slope by this sum.
    error = 100*small + 10*nu/TINY + 10*mu_extra
    assert error < padded < B-CRITICAL
    assert Q(4)+(Q(15,8)/(32*(1-6*TINY)))+padded < B
    assert small*(1000000002-1)>10
    assert Q(1,100000)*B < Q(1,100)
    return dict(costs={k:str(v) for k,v in costs.items()},concrete_B=str(B),
                concrete_minimum_slope_clearance=str(B-max(costs.values())),
                transition_quadratic_at_switch=str(rq(SWITCH)), limiting_exponent="129713/146881",
                fixed_exponent="221/250", block_slack="11/13375", jutila_only_limit="19/21",
                vertices=polygons(), restricted_detector=detector_corners(), restricted_row=restricted_row(),
                padded_schedule=dict(density_e=str(small), frequency_s=str(small), boxes=10**8,
                    row_summation_nu=str(nu), t=str(1-nu/4), mu_increment=str(mu_extra),
                    total_slope_error_bound=str(error), reserved_slope=str(padded), j=1000000002,
                    completion_delta="1/100", completion_Y_loss="1/100000"))


def gcd_checks():
    ds=[1,4,6,8,9,12,12,15,18]
    values=[Q(2+i%3,3+i) for i in range(len(ds))]
    phi=lambda k: len(units(k))
    left=sum(math.gcd(a,b)*x*y for a,x in zip(ds,values) for b,y in zip(ds,values))
    right=sum(phi(k)*sum(x for a,x in zip(ds,values) if a % k == 0)**2
              for k in range(1, max(ds)+1))
    assert left == right
    # t=1 here gives exact rational Gram coefficients. Jordan(2) is integral.
    def block(i,j):
        return values[i]*values[j]*Q(math.gcd(ds[i],ds[j])**2,ds[i]*ds[j])
    groups=[list(range(4)),list(range(4,len(ds)))]
    lo,mix,hi=[sum(block(i,j) for i in groups[a] for j in groups[b])
               for a,b in ((0,0),(0,1),(1,1))]
    assert mix**2 <= lo*hi and lo+2*mix+hi <= 2*(lo+hi)
    # For conductors d=x^8 the t=7/8 kernel is rational; grouping the
    # original Jordan divisors gives the integer Jordan function of order 14.
    roots = [1,2,3,4,6,6]
    def jordan14(k):
        return sum(mobius(k//j)*j**14 for j in divisors(k))
    direct = sum(Q(math.gcd(x,y)**14,(x*y)**7) for x,y in itertools.product(roots,repeat=2))
    via_features = sum(jordan14(k)*sum(Q(1,x**7) for x in roots if x % k == 0)**2
                       for k in range(1,max(roots)+1))
    assert direct == via_features
    return dict(totient_double_sum=str(left), low=str(lo), mixed_one_order=str(mix),
                high=str(hi), seven_eighths_on_eighth_powers=str(direct))


def decay():
    def rise(t):
        return sum(math.comb(15,k)*t**k*(1-t)**(15-k) for k in range(8,16))
    def bump(x):
        if x < 3/16:
            return rise((x-1/8)*16)
        if x > 3/4:
            return rise(4*(1-x))
        return 1.
    rows={}
    for beta in (.5,.75,1.):
        def sample(n, freq):
            step = (7/8)/n
            values=[]
            for j in range(n):
                x = 1/8+(j+.5)*step
                values.append(step*bump(x)*x**(beta-1)*cmath.exp(2j*math.pi*freq*x))
            return abs(complex(math.fsum(w.real for w in values),math.fsum(w.imag for w in values)))
        row={}
        for freq in (0,8,16,32,64,128,256):
            a,b = sample(2048,freq),sample(4096,freq)
            assert abs(a-b)<1e-12
            row[str(freq)] = format(b,'.11f')
        assert float(row['0'])>.5 and float(row['128'])<1e-5 and float(row['256'])<1e-8
        rows[str(beta)] = row
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify',action='store_true')
    opts=parser.parse_args()
    data=dict(character_gram=character_tests(),quadratic=gcd_checks(),schedule=schedules(),
              normalized_fourier_magnitudes=decay(),
              fourier_sample_scale=dict(P=2**32, s="1/8", cutoff_Y_abs_xi=16))
    blob=(json.dumps(data,indent=2,sort_keys=True)+'\n').encode()
    target=HERE/'results.json'
    if opts.verify:
        if not target.exists() or target.read_bytes()!=blob:
            raise SystemExit('Certificate differs from results.json')
        print(f'Verified {len(blob)} bytes.')
    else:
        target.write_bytes(blob)
        print(f'Wrote {len(blob)} bytes.')


if __name__=='__main__':
    main()
