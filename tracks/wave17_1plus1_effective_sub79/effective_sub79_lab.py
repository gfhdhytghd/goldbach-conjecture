"""Exact rational certificates for the AK2 effective binary Goldbach argument."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, gcd, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(33, 8)
R = Q(16, 67)
GAP = Q(1, 20)
CORE = Q(13, 50)
WIDE = Q(2, 5)
A = Q(12, 5)
TINY = Q(1, 1000)
SWITCH = Q(19, 125)
EPS = Q(1, 10**6)
NU, U = 1+2*EPS, 1-EPS
LOCAL_CAP = Q(4, 165)            # open endpoint
LOCAL_EPS = Q(1, 4000)           # upper bound for the variable local loss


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


def localized():
    c, w, e = LOCAL_CAP, WIDE, LOCAL_EPS
    g = c/2
    nu, u = 1+2*e, 1-e
    v, a = TINY, Q(1, 8)
    den = (1-2*v)*(1-4*v)
    k = repulsion(c, w)
    low = Q(3, 4)*(3*a/den+2*(w-a)/(1-4*v))
    # Exactly one test meets equality at the unattained endpoint c.
    assert 4*w+k+3*c == 2
    eps_slope = Q(1, 100)
    margins = positive(dict(
        eps_upper=e-c*eps_slope,
        open_gram_shallow=Q(33, 8)-2*eps_slope*(1+k+3*c),
        gram_bulk=2*u-2*A*w-5*nu*g, gram_total=1-2*w-nu*g,
        linear_total=Q(1, 2)-w-nu*g, low_pair=u-low-(nu/2)*k/(1-6*v),
        low_linear=u-9*a/(4*den)-nu*k/(1-6*v), shallow_list=Q(1, 500)-4*w*v,
        high_pair=Q(1, 32)-Q(2, 500)-nu*g, marked_spacing=Q(1, 16)-Q(1, 500)-c,
        marked_endpoints=Q(3, 5)-Q(1, 500)-c, completion=w-c-g,
        replacement=1-3*w/2-nu*g, no_close_cap=1/M-c))
    return dict(theta_floor='3/5', open_saving_cap=str(c),
                ordinary_charge='Delta to the power nu', margins=margins,
                strips=linear_strips(c, g, w, e, Q(1, 3)))


def adaptive_window():
    endpoints = []
    v, den = TINY, (1-2*TINY)*(1-4*TINY)
    for c in [LOCAL_CAP, Q(3, 20)]:
        w = Q(8, 19)-Q(33, 38)*c
        k = repulsion(c, w)
        g, mark, cutoff = c/2, c+Q(3, 1000), 2*c+Q(15, 1000)
        assert 4*w+k+3*c == 2
        low = Q(3, 4)*(3*cutoff/den+2*(w-cutoff)/(1-4*v))
        small = Q(1, 100)
        linear = Q(3, 4)*((c+small)/(1-2*v)+2*small/den)
        endpoints.append(dict(conductor=str(c), width=str(w),
            margins=positive(dict(
                gram_bulk=2*U-2*A*w-5*NU*g, gram_total=1-2*w-NU*g,
                linear_total=Q(1, 2)-w-NU*g, low_pair=U-low-NU*k/(2*(1-6*v)),
                shallow_linear_low=U-linear-NU*(9*c/8+3*small/4)/(1-6*v),
                shallow_linear_high=small-4*w*v-NU*k*v/(1-6*v),
                list=Q(1, 500)-4*w*v, marked_spacing=mark-Q(1, 500)-c,
                marked_endpoints=Q(3, 5)-Q(1, 500)-c,
                high_pair=(cutoff-mark)/2-Q(2, 500)-NU*g,
                completion=w-c-g, replacement=1-3*w/2-NU*g)),
            strips=linear_strips(c, g, w, EPS, Q(1, 3))))
    return endpoints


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


def grouped_rectangle():
    small = clipped(Q(0), Q(1), ('.06', '.14', '.13'), bare=True)
    k = 2*(Q(2, 3)+3*Q('.06')+Q('.14')+Q('.13'))
    assert small < 52 and (M-k)*Q(27, 25) > 2
    assert decay(M/40).hi+Q(52, 40**2) < 1-Q(1, 80)
    rows = []
    phi = Q(1, 3)
    for lo, hi, cut, x, s, n in [
        ('.025', '.1', '3.08', '0', '3.08', 1),
        ('.1', '.3', '1.58', '0', '1.58', 1),
        ('.3', '.4', '1.29', '0', '1.29', 1),
        ('.4', '.6', '1.25', '.75', '.92', 2),
        ('.6', None, '1.30', '.8', '.702', 2),
    ]:
        a, l, x, s = map(Q, (lo, cut, x, s))

        def data(v, scale):
            assert scale >= 4*a/5
            norm = transform(-a/scale)
            xi = Box.of(16*scale*phi/30)/norm
            return transform((v-a)/scale)/norm, xi

        h = decay(M*a)
        if x:
            assert 2/x < M and a <= s < l
            psi_l, xi = data(l, x)
            diff = psi_l-xi
            assert diff.lo > EPS and (diff.lo-EPS)**2 > xi.hi and diff.lo**2 > xi.hi+EPS
            slope = (decay(M*s)-decay(M*l))/(data(s, x)[0]-psi_l)
            assert slope.lo > 0
            fee = decay(M*a)-decay(M*l)-slope*(data(a, x)[0]-psi_l)
            h = slope*(1-xi)/(2*diff)+n*max(0, fee.hi)
        whole = clipped(a, l, ('.1', '.24', '.18'))
        group = clipped(a, max(l, Q('2.5')), ('.07', '.16', '.13'), group=True)
        counts = []
        if l < Q('2.5'):
            prev = l
            for level, scale in [(Q('1.75'), Q(1)), (Q('2.5'), Q('1.5'))]:
                psi, xi = data(level, scale)
                d = psi-xi
                assert d.lo > 0 and d.lo**2 > EPS
                bound = 1/(d.lo**2-EPS)
                group += bound*(decay(M*prev)-decay(M*level)).hi
                counts.append(dict(cut=str(level), scale=str(scale), upper=str(bound)))
                prev = level
        total = h.hi**2+group*(2*h.hi+whole)
        assert total < Q('.86'), (a, total)
        rows.append(dict(lo=str(a), hi=str(Q(hi)) if hi else None, cut=str(l), scale=str(x),
                         threshold=str(s), slots=n, local_counts=counts,
                         upper=dict(head=str(h.hi), full_clip=str(whole), group_clip=str(group),
                                    squares=str(total), reserve=str(Q(43, 50)-total)),
                         upper_ppm=[ceil(v*10**6) for v in (h.hi, whole, group, total)]))
    return dict(phi=str(phi), damping=str(M), small_k=str(k), small_coefficient=str(small),
                small_detector=['3/50', '7/50', '13/100'], full_detector=['1/10', '6/25', '9/50'],
                group_detector=['7/100', '4/25', '13/100'], rows=rows)


def ordinary():
    c, g, w, ex, out = R, GAP, CORE, Q('.30'), Q('.35')
    k, v = repulsion(c, w), TINY
    den = lambda u: (1-2*u)*(1-4*u)
    strips = linear_strips(c, g, ex, EPS, Q(1, 3))
    strips['pair'] = bernstein(lambda u: 4*den(u)*(U*(1-6*u)-NU*k/2)
                               -3*w*(3-4*u)*(1-6*u), Q(0), TINY)
    small = Q('.01')
    lin = Q(3, 4)*((c+small)/(1-2*v)+2*small/den(v))
    checks = positive(dict(
        core_shallow=2*U-4*w-NU*(k+6*g), core_bulk=2*U-2*A*w-5*NU*g,
        core_total=1-2*w-NU*g, linear_total=Q('.5')-ex-NU*g,
        shallow_linear_low=U-lin-NU*(9*c/8+3*small/4)/(1-6*v),
        shallow_linear_high=small-4*ex*v-NU*repulsion(c, ex)*v/(1-6*v),
        induction=1-3*ex/2-NU*g, exceptional_fourth=2*ex-c-2*g-R,
        completion=ex-c-g, outer=out-2*g-R))
    rows = []
    a = w
    for b, ell in [('.28', '.45'), ('.30', '.40'), ('.32', '.30'), ('.35', '.25')]:
        b, ell = Q(b), Q(ell)
        margins = positive(dict(fixed_shallow=U-2*b-ell*(repulsion(c, b)+6*g),
            fixed_bulk=U-A*b-5*ell*g, fixed_total=Q('.5')-b-ell*g,
            gram_shallow=2*U-4*b-2*ell*(repulsion(c, b)+6*g),
            gram_bulk=2*U-2*A*b-10*ell*g, gram_total=1-2*b-2*ell*g,
            regular=a-(2-4*ell)*g-R, pole=2*a-(2-2*ell)*g-R,
            pointwise_error=1-(a+b)/2-ell*g, integrated_error=2-3*b-2*ell*g))
        rows.append(dict(a=str(a), b=str(b), ell=str(ell), margins=margins))
        a = b
    assert a == out
    return dict(core=str(w), exceptional_cut=str(ex), outer=str(out), margins=checks,
                annuli=rows, strips=strips)


def deep():
    """The projection saves r*/k on the small-overlap arcs. The other core uses weighted density."""
    w, large, gap_cut, zeta = Q('.20'), Q('.27'), Q('.05'), Q(1, 10**7)
    # c ranges from 2*GAP through R, and g ranges from GAP through c/2.
    # Each core test is affine in c at its worst g=c/2.
    common = {}
    for c in [2*GAP, R]:
        kh = 3*(2*c+2*large+gap_cut)/8
        family = 2*large-c+gap_cut
        common[str(c)] = positive(dict(
            small_shallow=2-4*w-repulsion(c, w)-3*c,
            small_bulk=(2-2*A*w)/5-c/2, small_total=1-2*w-c/2,
            large_shallow=2-A*family-kh-3*c,
            large_bulk=(2-A*family)/5-c/2, large_total=1-family-c/2,
            induction=2-3*large-c/2))
    bands = []
    for levels, fold in [
        (['.20', '.21', '.23', '.25', '.27'], gap_cut),
        (['.27', '.274', '.282', '.295', '.31', '.33', '.35', '.38', '.40'], Q(0))]:
        for a, b in zip(levels, levels[1:]):
            a, b = Q(a), Q(b)
            k = repulsion(R, b)
            # Multiplication by k+6g makes the shallow margin concave quadratic in g.
            surplus = lambda g: (a+fold-R-g)*(k+6*g)+2*(1-2*b)*g
            ends = [surplus(g) for g in [GAP, R/2]]
            margins = positive(dict(shallow_at_floor=ends[0], shallow_at_cap=ends[1],
                bulk=a+fold+2*(1-A*b)/5-3*R/2, total=a+fold+1-2*b-3*R/2,
                induction=1-b/2-(3*R/2-fold)/2))
            bands.append(dict(a=str(a), b=str(b), fold=str(fold), margins=margins))
    sigma, alpha, beta = Q('.083'), Q('.987'), Q('4.77')
    vmax = R/2+zeta
    def v(c, g):
        return g+(R-c)/2+zeta
    def small(c, g):
        return g-(9*c/8+3*sigma*c/4+6*g)*v(c, g)
    strips = {name: bernstein(lambda c: small(c, fn(c)), 2*GAP, R)
              for name, fn in [('fixed_gap', lambda c: GAP), ('page', lambda c: c/2)]}
    # At t=sigma*c the two saved conductor weights already pay the shallow list.
    # The derivative in t of the cleared large-bin surplus is positive thereafter.
    max_b = Q('.19')
    checks = positive(dict(
        coefficient_intercept=alpha-3/(4*(1-2*vmax)),
        coefficient_slope=beta-3*(3-4*vmax)/(4*(1-2*vmax)*(1-4*vmax)),
        weight_at_split=2*sigma-(alpha+beta*sigma)*vmax,
        increasing=2*(9*(2*GAP)/8+6*GAP)-3*vmax/2-beta*GAP,
        remaining_damping=2-alpha*R-beta*max_b, repulsion_domain=Q(1, 7)-vmax,
        pole_tail=2*max_b-3*R/2, exceptional_tail=2*Q('.31')-5*R/2,
        exceptional_completion=Q('.31')-R, test_conductor=Q('.5')-R-max_b,
        sieve_length=1-R-2*max_b, folded_separation=1-R-2*large,
        outer=WIDE-3*R/2, sparse_hyperbola=1-2*R, powers=Q('.5')-R/2,
        induction=1-Q('.31')*3/2-R/2))
    # For P_e=r Y^.19 the extra c-g in the tail margin is nonnegative.
    checks.update(positive(dict(truncated_exceptional=2*max_b-R)))
    return dict(small_core=str(w), overlap_core=str(large), overlap_gap=str(gap_cut),
                core_endpoints=common, annuli=bands, linear_split=str(sigma), reserve=str(zeta),
                alpha=str(alpha), beta=str(beta), linear_strips=strips, margins=checks)


def windows():
    cap, max_t = Q(3, 20), Q('.201')
    # Normalized z=c/C, h=g/C. Worst C=3/20 and t=.201.
    def surplus(z, h):
        return h-(cap*(9*z/8+6*h)+3*max_t/4)*(h+(1-z)/2+Q('.001'))
    strips = {name: bernstein(lambda z: surplus(z, fn(z)), Q('.5'), Q(1))
              for name, fn in [('fixed', lambda z: Q('.25')), ('page', lambda z: z/2)]}
    theta, d, c = Q(13, 20), Q(29, 1000), Q(3, 100)
    width = Q(8, 19)-Q(33, 38)*c-Q('.0001')
    return dict(fixed=localized(), adaptive=adaptive_window(), linear_strips=strips,
        formula='0 < d < min(3/20, 2*(theta-3/5)/3, (19*theta-11)/45)',
        sample=[str(theta), str(d), str(theta-d)], margins=positive(dict(
            frequency_range=Q('.5')-cap-max_t,
            length=Q('.6')-cap-2*max_t, support_domain=Q(1, 7)-cap*(Q('.5')+Q('.001')),
            width_above_conductor=Q(8, 19)-Q(33, 38)*cap-cap,
            real_tail_padding=2*Q('.001'),
            example_spacing=c-d, example_energy=theta-d-(1-width+c/2),
            example_gram=2-4*width-repulsion(c, width)-3*c)))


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


def result():
    assert M*R < 1 and 1-R < Q(13, 17) < Q(7, 9)
    uniform = 1-33*R/8-3*Q('.19')/4
    endpoint = 1-Q(33, 8)*Q(1, 4)
    assert uniform < 0 and endpoint == -Q(1, 32)
    return dict(exponent=str(1-R), saving=str(R), rectangle=grouped_rectangle(),
                ordinary=ordinary(), deep=deep(), windows=windows(),
                obstruction=dict(uniform_maximum_frequency_margin=str(uniform),
                                 quarter_saving_single_character_margin=str(endpoint)),
                local_factors=unit_examples(), projection=projection_examples(), folded=folded_examples())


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
        print('Verified 51/67, five grouped rows, ordinary/deep annuli, density strips, windows and CRT.')
    else:
        FILE.write_text(json.dumps(record, indent=2)+'\n')
