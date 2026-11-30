"""Exact rational certificates for AL2: effective two-prime exceptions, 51/70."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, gcd, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(92, 25)
R = Q(19, 70)
GAP = Q(1, 20)
CORE = Q(7, 25)
WIDE = Q(41, 100)
A = Q(12, 5)
TINY = Q(1, 1000)
SWITCH = Q(19, 125)
EPS = Q(1, 10**6)
NU, U = 1+2*EPS, 1-EPS
WINDOW_CAP = Q(1, 20)
RESERVE = Q(1, 10**6)


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    @staticmethod
    def of(x):
        return x if isinstance(x, Box) else Box(Q(x), Q(x))

    @classmethod
    def outward(cls, a, b):
        assert a <= b
        return cls(Q(floor(a * GRID), GRID), Q(ceil(b * GRID), GRID))

    def __add__(self, other):
        t = self.of(other)
        return self.outward(self.lo + t.lo, self.hi + t.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) - self

    def __mul__(self, other):
        t = self.of(other)
        ends = [a * b for a in (self.lo, self.hi) for b in (t.lo, t.hi)]
        return self.outward(min(ends), max(ends))

    __rmul__ = __mul__

    def inverse(self):
        assert self.lo > 0
        return self.outward(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * self.of(other).inverse()

    def root_ceiling(self):
        assert self.lo >= 0
        n = isqrt(ceil(self.hi * GRID**2))
        return Q(n + (Q(n, GRID)**2 < self.hi), GRID)


@cache
def decay(x):
    x = Q(x)
    assert 0 <= x <= 16
    y = x / 16
    s = term = Q(1)
    for j in range(1, 15):
        term *= -y / j
        s += term
    interval = Box.outward(s - term, s)
    for _ in range(4):
        interval *= interval
    return interval


@cache
def transform(z):
    """Integrate the degree-24 Taylor polynomial against Pintz's nonnegative g."""
    assert abs(z) <= 2
    s = Q(0)
    for j in range(25):
        moment = Q(2**(j+6), (j+1)*(j+3)*(j+4)*(j+6))
        s += moment * (-z)**j / factorial(j)
    error = Q(8, 9) * 81 * (2*abs(z))**25 / factorial(25)
    return Box.outward(s-error, s+error)


def positive(checks):
    for name, value in checks.items():
        if value <= 0:
            raise ValueError(f'{name}: expected a positive margin, got {value}')
    return {k: str(v) for k, v in checks.items()}


def bernstein(f, lo, hi):
    samples = [f(lo+(hi-lo)*i/3) for i in range(4)]
    a, b, c, d = samples
    m, n = 27*b-8*a-d, 27*c-a-8*d
    coeffs = [a, (2*m-n)/18, (2*n-m)/18, d]
    assert lo < hi and min(coeffs) > 0, (lo, hi, coeffs)
    for i in range(4):
        t = Q(i, 3)
        basis = ((1-t)**3, 3*t*(1-t)**2, 3*t**2*(1-t), t**3)
        assert sum(k*l for k, l in zip(coeffs, basis)) == samples[i]
    return dict(interval=[str(lo), str(hi)], coefficients=list(map(str, coeffs)))


def repulsion(c, width):
    return 3*(3*c+2*width)/8


def linear_strips(c, g, w, eps, mid):
    """The squared mixed column has geometric conductor c but absolute gap price g."""
    nu, u = 1+2*eps, 1-eps
    cross = g/(9*c/8+6*g)
    assert 0 < TINY < cross < Q(1, 7) and cross < SWITCH < mid <= 1/A
    den = lambda v: (1-2*v)*(1-4*v)
    strips = [
        ('intercept', TINY, cross, lambda v: (1-2*v)*(u*(1-6*v)-nu*9*c/8)-3*c*(1-6*v)/4),
        ('ratio', TINY, cross, lambda v: (1-6*v)*(4*den(v)-3*v*(3-4*v))-3*nu*v*den(v)),
        ('absolute', cross, SWITCH, lambda v: (1-2*v)*(u*v-nu*g)-3*c*v/4),
        ('ratio_absolute', cross, SWITCH, lambda v: 4*den(v)-3*v*(3-4*v)),
        ('blended', SWITCH, mid, lambda v: (2-A*v)*(u*v-nu*g)-A*w*v),
        ('fixed', mid, Q(1, 2), lambda v: (u-A*w)*v-nu*g),
    ]
    return {name: bernstein(fn, a, b) for name, a, b, fn in strips}


def unit_examples():
    """Enumerate finite residue classes, using character exponents for the complex example."""
    units = [a for a in range(27) if gcd(a, 27) == 1]
    logs = {pow(2, j, 27): j for j in range(18)}
    assert sorted(logs) == units and logs[1] != logs[10] and 1 % 9 == 10 % 9
    differences = [(logs[a]-logs[(-a) % 27]) % 18 for a in units]
    assert differences == [9]*18
    phi = len(units)
    relative = Q(27*phi, phi**2)/Q(3, 2)
    assert relative == 1 and relative > Q(1, phi)
    # Check both primitive characters at 8 and the primitive character at 4,
    # and all products with the quadratic characters at the indicated odd primes.
    count = 0
    for two, neg in [(1, ()), (4, (3,)), (8, (3, 5)), (8, (5, 7))]:
        for odd in [(), (3,), (5,), (7,), (3, 5)]:
            r = two
            for p in odd:
                r *= p
            def char(m):
                if gcd(m, r) != 1:
                    return 0
                sign = -1 if m % two in neg else 1
                for p in odd:
                    sign *= 1 if pow(m, (p-1)//2, p) == 1 else -1
                return sign
            for n in range(2*r):
                if n % 2:
                    continue
                pairs = [(char(x), char(n-x)) for x in range(r) if char(x)*char(n-x)]
                assert pairs
                corr = Q(sum(i*j for i, j in pairs), len(pairs))
                expected = Q(1)
                for p in odd:
                    parity = (-1)**((p-1)//2)
                    expected *= parity if n % p == 0 else Q(-parity, p-2)
                if two > 1:
                    parity = -1 if (two-1) in neg else 1
                    expected *= parity*(1 if n % two == 0 else -1 if n % (two//2) == 0 else 0)
                assert corr == expected
                if any(p >= 5 and n % p == 0 for p in odd):
                    assert sum(i for i, _ in pairs) == sum(j for _, j in pairs) == 0
                    a, b = Q(7, 8), Q(5, 6)
                    for sign in (-1, 1):
                        weighted = sum((1-a*i)*(1-b*j) for i, j in pairs if i == sign)
                        assert 2*weighted/len(pairs) == (1-sign*a)*(1-sign*corr*b)
                count += 1
    return dict(modulus=27, generator=2, distinct_phases=18, primitive_witness=[1, 10],
                phase_differences=sorted(set(differences)), unit_count=phi, relative=str(relative),
                proposed_upper=str(Q(1, phi)), arithmetic_parameter=1,
                crt_even_residue_checks=count)


def projection_examples():
    """Check the progression sieve's angular coefficient by exact Gaussian integers.

    Expanding both unit Gauss sums first leaves a Ramanujan sum c_q(x+y-n).
    This computes the coefficient independently of its proposed factorization.
    """
    roots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    logs5 = {pow(2, j, 5): j for j in range(4)}
    rows = []
    for r, real, m in [(7, False, 3), (7, True, 3), (28, True, 3)]:
        h = r if real else 1
        q = h*5*m
        units = [x for x in range(q) if gcd(x, q) == 1]

        def real_phase(x):
            if not real:
                return 0
            parity = (pow(x, 3, 7) != 1) ^ (r == 28 and x % 4 == 3)
            return 2*int(parity)

        # Build c_q from its local prime-power factors.
        prime_powers = [(p, max(p**j for j in range(1, 5) if q % p**j == 0))
                        for p in [2, 3, 5, 7] if q % p == 0]
        def ramanujan(n):
            value = 1
            for p, pe in prime_powers:
                if n % pe == 0:
                    value *= pe-pe//p
                elif n % (pe//p) == 0:
                    value *= -(pe//p)
                else:
                    return 0
            return value

        ram = [ramanujan(n) for n in range(q)]
        convolution = [[0, 0] for _ in range(q)]
        for x in units:
            for y in units:
                re, im = roots[(-real_phase(x)-real_phase(y)-logs5[y % 5]) % 4]
                target = convolution[(x+y) % q]
                target[0] += re
                target[1] += im
        columns = [
            tuple(sum(pair[j]*ram[(t-n) % q] for t, pair in enumerate(convolution))
                  for j in [0, 1])
            for n in range(q)
        ]
        period = q if real else r*q
        checks = 0
        for n0 in range(0, r, 7):
            base = next(i for i in range(period) if i % r == n0 and i % 5 == i % m == 1)
            x, y = columns[base % q]
            if n0 == 0:
                assert (x, y) != (0, 0)
            for n in range(n0, period, r):
                # c_m(base)=-1. The nontrivial angular slot contributes conjugate chi_5(n).
                re, im = roots[-logs5[n % 5] % 4] if n % 5 else (0, 0)
                factor = -(m-1) if n % m == 0 else 1
                assert columns[n % q] == (factor*(x*re-y*im), factor*(x*im+y*re))
                checks += 1
        rows.append(dict(r=r, real_slot=h, b=5, cofactor=m, q=q, checked_targets=checks))
    return rows



def clipped(a, cut, params, *, group=False, bare=False):
    x, y, z = map(Q, params)
    phi = Q(1, 3)
    k = 2*((1 if group else 2)*phi+3*x+y+z)
    assert k < M and min(x, y, z, cut) > 0

    def weight(t):
        u, v = decay(2*(cut+a)*t), decay(cut*t)
        return ((1-u)*phi/(2*(cut+a)) + (1-v)/(cut*(cut+a))
                + (u-v)/((cut+a)*(cut+2*a)))

    factor = (1+EPS)*(Q(1, 2)+(phi+x)/y)/(x*z)
    sq = weight(phi+x+y)*weight(z)*factor**2
    if not bare:
        sq *= decay((M-k)*cut)*decay((M-k)*cut)
    return sq.root_ceiling()


def folded_examples():
    """Count preimages in Q/Z and verify spacing after multiplication by r*."""
    out = []
    for r, bound in [(35, 18), (70, 23)]:
        buckets = {}
        for q in range(1, bound+1):
            k = gcd(r, q)
            for a in range(q):
                if gcd(a, q) == 1:
                    y = Q((r*a) % q, q)
                    assert y.denominator == q//k
                    buckets[k, y] = buckets.get((k, y), 0)+1
        assert all(n <= k for (k, _), n in buckets.items())
        scale = 2*r*bound**2+1
        comparisons = 0
        for k in sorted({k for k, _ in buckets}):
            centers = sorted(y for j, y in buckets if j == k)
            for u, v in zip(centers, centers[1:]+[centers[0]+1]):
                q1, q2 = k*u.denominator, k*v.denominator
                assert v-u >= Q(k*k, q1*q2)
                assert v-u > Q(r*bound*(q1+q2), scale*q1*q2)
                comparisons += 1
        out.append(dict(r=r, q_max=bound, fibers=len(buckets), circular_spacings=comparisons))
    return out


def grouped_rectangle():
    phi = Q(1, 3)
    tiny_params = ('.035', '.085', '.05')
    k = 2*(2*phi+3*Q(tiny_params[0])+Q(tiny_params[1])+Q(tiny_params[2]))
    small = clipped(Q(0), Q('3.9'), tiny_params, bare=True)
    tiny = positive(dict(detector=110-small, power=(M-k)*Q(27, 25)-2,
        cut=decay(Q('3.9')*25/27).lo-Q(1, 40),
        chord=1-Q(1, 80)-decay(M/40).hi-Q(110, 40**2)))
    group_params = ('.039', '.108', '.072')
    layers = [ ('1.52','1.46'), ('1.93','1.52'), ('2.64','1.56'), ('3.84','1.70') ]
    rows = []
    for lo, hi, cut, scale, threshold in [
        ('.025','.10','3.08','0','3.08'), ('.10','.20','1.58','0','1.58'),
        ('.20','.30','1.58','0','1.58'), ('.30','.40','1.29','0','1.29'),
        ('.40','.44','1.18','0','1.18'), ('.44','.60','1.28','.76','.92'),
        ('.60',None,'1.33','.85','.702')]:
        a, l, x, s = map(Q, (lo, cut, scale, threshold))

        def data(v, scale):
            assert 4*a/5 <= scale and abs((v-a)/scale) <= 2
            norm = transform(-a/scale)
            return transform((v-a)/scale)/norm, Box.of(16*scale*phi/30)/norm

        h = decay(M*a)
        if x:
            psi, xi = data(l, x)
            d = psi-xi
            assert 2/x < M and a <= s < l and d.lo > EPS
            assert (d.lo-EPS)**2 > xi.hi and d.lo**2 > xi.hi+EPS
            slope = (decay(M*s)-decay(M*l))/(data(s,x)[0]-psi)
            fee = decay(M*a)-decay(M*l)-slope*(data(a,x)[0]-psi)
            h = slope*(1-xi)/(2*d) + 2*max(0,fee.hi)
        whole = clipped(a,l,('.1','.24','.18'))
        prev, group, counts = l, Q(0), []
        for level, proposed in layers if l < 3 else []:
            level = Q(level)
            if level <= prev:
                continue
            sc = max(Q(proposed), Q(ceil(50*(level-a)),100))
            psi, xi = data(level,sc)
            diff = psi-xi
            assert diff.lo > 0 and diff.lo**2 > EPS
            cap = floor(1/(diff.lo**2-EPS))
            group += cap*(decay(M*prev)-decay(M*level)).hi
            counts.append([str(level),str(sc),cap])
            prev = level
        group += clipped(a,prev,group_params,group=True)
        total = h.hi**2+group*(2*h.hi+whole)
        assert total < Q(199,200), (a,total)
        rows.append(dict(first=str(a), last=str(Q(hi)) if hi else None, cut=str(l),
            head_scale=str(x), threshold=str(s), layers=counts, ppm=[
                ceil(10**6*v) for v in (h.hi,whole,group,total)],
            bounds=list(map(str,(h.hi,whole,group,total)))))
    return dict(M=str(M),phi=str(phi),small_coefficient=str(small),small_margins=tiny,
                group_detector=list(group_params),uniform_gap='min(first_floor/2,1/200)',rows=rows)


def ordinary():
    c, g, w, e, out = R,GAP,CORE,Q('.325'),Q('.375')
    v, k = TINY, repulsion(c,w)
    den = lambda u: (1-2*u)*(1-4*u)
    strips = linear_strips(c,g,e,EPS,Q(1,3))
    strips['pair'] = bernstein(lambda u: 4*den(u)*(U*(1-6*u)-NU*k/2)
                               -3*w*(3-4*u)*(1-6*u),Q(0),v)
    t = Q('.01')
    margins = positive(dict(gram=2*U-4*w-NU*(k+6*g), bulk=2*U-2*A*w-5*NU*g,
        total=1-2*w-NU*g, linear_total=Q('.5')-e-NU*g,
        shallow_linear=U-3*((c+t)/(1-2*v)+2*t/den(v))/4-NU*(9*c/8+3*t/4)/(1-6*v),
        marked_linear=t-4*e*v-NU*repulsion(c,e)*v/(1-6*v), induction=1-3*e/2-NU*g,
        exceptional_fourth=2*e-c-2*g-R, completion=e-c-g, outer=out-2*g-R))
    rings = []
    a = w
    for b, ell in [('.29','.47'),('.30','.44'),('.32','.37'),('.34','.28'),
                   ('.36','.21'),('.375','.12')]:
        b, ell = Q(b),Q(ell)
        checks = positive(dict(shallow=U-2*b-ell*(repulsion(R,b)+6*g),
            bulk=U-A*b-5*ell*g, total=Q('.5')-b-ell*g, regular=a-(2-4*ell)*g-R,
            pole=2*a-(2-2*ell)*g-R, induction=1-(a+b)/2-ell*g, gram_error=2-3*b-2*ell*g))
        rings.append([str(a),str(b),str(ell),checks])
        a = b
    assert a == out
    return dict(core=str(w),exceptional_cut=str(e),outer=str(out),margins=margins,
                strips=strips,annuli=rings)


def deep():
    # g >= G makes the subpower terms in BGTZ (5.2)-(5.3) harmless.
    # Use the explicit convexity input theta=1/4 and the actual inverse gap.
    step, transition = Q('.002'), Q('.36')
    start = lambda c: Q('.29')+c/5
    folded = lambda c,g: ((start(c)-R-g)*2*(start(c)+step+g)
                           +2*(1-2*(start(c)+step))*g)
    upper = lambda g: (transition-R-g)*(repulsion(R,WIDE)+6*g)+2*(1-2*(transition+step))*g
    deep_core = {}
    for c in (2*GAP,R):
        B = start(c)
        deep_core[str(c)] = positive(dict(gram=2-A*(2*B-c)-2*B-c,
            total=1-(2*B-c)-c/2, inner_width=B-c, end=transition-B,
            induction=2-3*B-c/2))
    foldstrips = {n: bernstein(lambda c: folded(c,fn(c)),2*GAP,R) for n,fn in
                  [('floor',lambda c:GAP),('cap',lambda c:c/2)]}
    # The ring tests hold for every subinterval of length <= step. A final
    # shorter interval at either endpoint is allowed.
    deep_rings = positive(dict(
        fold_x_derivative=4*Q('.29')-4*R, fold_geometry=1-R-2*transition,
        folded_bulk=Q('.4')+Q('.04')*Q('.29')-Q('.96')*step-3*R/2,
        folded_total=Q('.29')+1-2*transition-3*R/2,
        unfolded_floor=upper(GAP),unfolded_cap=upper(R/2),
        unfolded_bulk=Q('.4')+Q('.04')*transition-Q('.96')*step-3*R/2,
        unfolded_total=transition+1-2*WIDE-3*R/2, shallow_slope=1-2*WIDE,
        bulk_slope=1-A*WIDE, induction=1-WIDE/2-3*R/4,
        global_outer=WIDE-3*R/2, exponential_sum=Q(5,12)-WIDE))
    cut, alpha, beta = Q('.025'), Q('1.04'), Q('5.6')
    Bmax, emax = Q('.205'), Q('.345')
    v = lambda c,g: g+(R-c)/2+RESERVE
    price = lambda c,g,t: 2*(c+t)+2*g
    p = lambda c,g: g-price(c,g,cut)*v(c,g)
    B = lambda c,g,t: (2*t-2*v(c,g))*price(c,g,t)+(2-alpha*c-beta*t)*g
    knots = [2*GAP,Q('.14'),Q('.15'),Q('.17'),R]
    strips = {name: [bernstein(lambda c: f(c,h(c)),l,r) for l,r in zip(knots,knots[1:])]
              for tag,f in [('small',p),('large',lambda c,g:B(c,g,cut)-Q('.001'))]
              for label,h in [('floor',lambda c:GAP),('cap',lambda c:c/2)]
              for name in [tag+'_'+label]}
    vmax = R/2+RESERVE
    lins = positive(dict(intercept=alpha-3/(4*(1-2*vmax)),
        slope=beta-3*(3-4*vmax)/(4*(1-2*vmax)*(1-4*vmax)), depth=Q(1,5)-vmax,
        damping=2-alpha*R-beta*Bmax,
        derivative=4*(2*GAP)+(4-beta)*GAP-4*vmax+8*cut+Q(1,40),
        c_derivative=4+(4-beta)/2, quadratic_loss=Q('.001')-Q(1,25600),
        pole=2*Bmax-3*R/2, exceptional=2*emax-5*R/2,
        truncated_exceptional=2*Bmax-R, real_completion=emax-R, test=Q('.5')-R-Bmax,
        dual_sieve=1-R-2*Bmax, induction=1-3*emax/2-R/2, sparse=1-2*R,
        powers=Q('.5')-R/2))
    return dict(core='29/100+c/5-(c-j)',core_endpoints=deep_core,mesh=str(step),
        folding_ends=str(transition),outer=str(WIDE),folded_strips=foldstrips,
        annulus_margins=deep_rings,linear_split=str(cut),linear_cap=str(Bmax),
        exceptional_cap=str(emax),linear_strips=strips,linear_margins=lins)


def windows():
    # The ordinary charge uses the actual g <= C/4. The deep core is narrower.
    v, cmax = TINY, WINDOW_CAP
    w = lambda c: Q(5,12)-c/2
    wi = lambda c: w(c)-c/3
    e = lambda c: EPS*c
    strips = linear_strips(cmax,cmax/4,w(cmax),e(cmax),Q(1,3))
    # Middle density strip can use the full width 5/12 with the top gap.
    strips['uniform_blended'] = bernstein(
        lambda u: (2-A*u)*((1-e(cmax))*u-(1+2*e(cmax))*cmax/4)-u,
        SWITCH,Q(1,3))
    other = {}
    for c in [Q(0),cmax]:
        # Fixed worst-case charge factor. First Gram test at either endpoint.
        nu = 1+2*e(cmax)
        other[str(c)] = positive(dict(
            ordinary_shallow=2*(1-e(cmax))-4*w(c)-nu*(repulsion(c,w(c))+3*c/2),
            deep_shallow=2-4*wi(c)-repulsion(c,wi(c))-3*c,
            sup_gain=2*(1-2*w(c))-Q(2,3)*(repulsion(c,w(c))+3*c),
            deep_total=1-2*wi(c)-c/2, gram_total=1-2*w(c)-nu*c/4,
            high_depth=Q('.5')-w(c)-nu*c/4, outer_total=1-2*w(c)-c/3,
            core_dominates=wi(c)-(w(c)+c)/2-Q('.001')))
    nu = 1+2*e(cmax)
    a, fullw = Q(1,8),w(0)
    den = (1-2*v)*(1-4*v)
    k = repulsion(cmax,fullw)
    checks = positive(dict(
        bulk_coefficient=A-5*nu/4-2*EPS, fixed_coefficient=A/2-3*nu/4-EPS,
        deep_bulk=2*A*Q(5,6)-Q(5,2), outer_bulk=A/5-Q(1,3),
        low_pair=1-e(cmax)-3*(3*a/den+2*(fullw-a)/(1-4*v))/4-nu*k/(2*(1-6*v)),
        low_linear=1-e(cmax)-9*a/(4*den)-nu*k/(1-6*v),
        high_pair=Q(1,32)-Q(2,500)-nu*cmax/4, list_size=Q(1,500)-4*fullw*v,
        spacing=Q(1,16)-Q(1,500)-cmax, endpoints=Q(7,12)-Q(1,500)-cmax,
        local_cut=Q('.21')-fullw/2-Q('.001'), sieve_length=Q(7,12)-cmax-2*Q('.21'),
        support=Q('.25')-(Q(33,8)*cmax+3*Q('.21')/4)*Q('.501'),
        induction=1-3*fullw/2-nu*cmax/2, completion=w(cmax)-3*cmax/2,
        explicit_formula=Q(4,9)-fullw))
    samples = []
    for theta, saving, cut, exponent in [
        (Q(3,5), Q(1,125), Q(33,4000), Q(74,125)),
        (Q(13,20), Q(4,125), Q(33,1000), Q(309,500))]:
        assert 0 < saving < cut < cmax and Q(7,12)+cut < theta-saving
        assert theta-saving == exponent
        samples.append(list(map(str,(theta,saving,cut,exponent))))
    return dict(cap=str(cmax),range='0 < d < min(1/20,(theta-7/12)/2)',
        samples=samples,endpoints=other,margin=checks,strips=strips)


def cubefull_part(n):
    value, p = 1, 2
    while p*p <= n:
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        if power >= p**3:
            value *= power
        p += 1
    return value


def squarefree(n):
    return all(n % (p*p) for p in range(2,isqrt(n)+1))


def conductor_checks():
    pairs = divisors = largest = 0
    for e2 in (0,2,3):
        for odd in range(1,80,2):
            if not squarefree(odd):
                continue
            r = 2**e2 * odd
            for b in range(1,33):
                if not squarefree(b) or gcd(r,b) != 1:
                    continue
                pairs += 1
                for i in range(1,isqrt(r*b)+1):
                    if r*b % i:
                        continue
                    for d in {i,r*b//i}:
                        part = cubefull_part(d)
                        assert 8 % part == 0 and part <= 72
                        largest = max(largest,part)
                        divisors += 1
    assert largest == 8 and cubefull_part(3**5) == 3**5
    return dict(pairs=pairs,divisors=divisors,maximum=largest,unrestricted_witness=3**5)


def result():
    assert M*R < 1 and 1-R < Q(11,15) < Q(29,39) < Q(3,4)
    saturated_depth = (R/2)/(2*R+2*(R/2))
    assert saturated_depth == Q(1,6) and saturated_depth > R/2+RESERVE
    return dict(exponent=str(1-R),saving=str(R),damping_times_saving=str(M*R),
        saturated_depth=str(saturated_depth),
        saturated_depth_margin=str(saturated_depth-R/2-RESERVE),
        original_quarter_margin=str(1-Q(33,8)/4),weyl_quarter_margin=str(1-Q(4)/4),
        rectangle=grouped_rectangle(),ordinary=ordinary(),deep=deep(),windows=windows(),
        conductors=conductor_checks(),local_factors=unit_examples(),crt=projection_examples(),
        folded=folded_examples())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('verification requires enabled assertions')
    record = result()
    if args.verify:
        if json.loads(FILE.read_text()) != record:
            raise SystemExit('results.json differs from the regenerated certificate')
        print('Verified 51/70, seven unrestricted rows, cubic strips, folded and ordinary annuli, window, conductors and CRT.')
    else:
        FILE.write_text(json.dumps(record,indent=2)+'\n')
