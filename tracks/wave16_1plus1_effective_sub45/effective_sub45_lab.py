"""Exact AJ2 rectangle, arc, localization and obstruction certificates."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, gcd, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(9, 2)                     # rectangle damping when phi = 1/4 is available
R = Q(4, 19)                    # requested global saving
GAP = Q(9, 100)                 # bound on -log_Y Delta
CORE = Q(257, 1000)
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


def rectangle_tail(a, cut, small=False, *, phi=Q(1, 4), damping=M, group=False):
    """Enclose the clipped tail at the supplied Burgess exponent and damping."""
    x, y, z = ((Q(1, 12), Q(1, 4), Q(1, 6)) if small else
               (Q(9, 100), Q(43, 200), Q(157, 1000)))
    if not small and phi == Q(1, 3):
        x, y, z = Q(1, 10), Q(6, 25), Q(9, 50)
    k = 2*((1 if group else 2)*phi+3*x+y+z)
    assert k < damping

    def weight(t):
        u = decay(2*(cut+a)*t)
        v = decay(cut*t)
        return ((1-u)*phi/(2*(cut+a)) + (1-v)/(cut*(cut+a))
                + (u-v)/((cut+a)*(cut+2*a)))

    coeff = (1+EPS)*(Q(1, 2)+(phi+x)/y)/(x*z)
    tail_squared = weight(phi+x+y)*weight(z)*coeff**2
    if not small:
        damp = decay((damping-k)*cut)
        tail_squared *= damp*damp
    return tail_squared.root_ceiling()


def rectangle():
    small = rectangle_tail(Q(0), Q(1), small=True)
    assert small < 18
    assert Q(27, 25)*(M-Q(7, 3)) > 2 and decay(M/10).hi+Q(18, 100) < Q(19, 20)
    assert decay(Q(85, 54)).lo > Q(1, 5)  # (27/25) log 5 > 1.70
    rows = []
    for lo, hi, cut, x, s, slots in [
        ('0.1', '0.2', '1.70', '0', '1.70', 1),
        ('0.2', '0.3', '1.58', '0', '1.58', 1),
        ('0.3', '0.4', '1.54', '.90', '1.29', 1),
        ('0.4', '0.6', '1.55', '.92', '.92', 2),
        ('0.6', None, '1.56', '.96', '.702', 2),
    ]:
        a, cut, x, s = map(Q, (lo, cut, x, s))
        head = decay(M*a)
        if x:
            assert 2/x < M and a/x <= Q(5, 4) and (cut-a)/x <= 2 and a <= s < cut
            norm = transform(-a/x)
            psi = lambda v: transform((v-a)/x)/norm
            excess = lambda v: decay(M*v)-decay(M*cut)
            xi = Box.of(Q(16, 120)*x)/norm
            diff = psi(cut)-xi
            assert diff.lo > EPS and (diff.lo-EPS)**2 > xi.hi and diff.lo**2 > xi.hi+EPS
            slope = excess(s)/(psi(s)-psi(cut))
            assert slope.lo >= 0
            fee = excess(a)-slope*(psi(a)-psi(cut))
            head = slope*(1-xi)/(2*diff)+slots*max(0, fee.hi)
        tail = rectangle_tail(a, cut)
        assert head.hi+tail < Q(97, 100)
        rows.append(dict(lower=str(a), upper=str(Q(hi)) if hi else None, cut=str(cut),
                         scale=str(x), threshold=str(s), slots=slots,
                         head_upper_ppm=ceil(10**6*head.hi),
                         tail_upper_ppm=ceil(10**6*tail),
                         total_upper_ppm=ceil(10**6*(head.hi+tail))))
    return dict(phi='1/4', damping=str(M), requires='quarter-exponent analytic inputs',
                small_first_clip_upper=str(small), small_first_gap='lambda1/2', rows=rows)


def unrestricted_groups():
    m, phi = Q(19, 4), Q(1, 3)
    small = rectangle_tail(Q(0), Q(1), small=True, phi=phi, damping=m)
    assert small < 25 and Q(27, 25)*(m-Q(8, 3)) > 2 and decay(m/10).hi+Q(25, 100) < Q(19, 20)
    rows = []
    for a, cut, x, next_slot, slots in [(Q(1, 10), Q(79, 50), 0, Q(79, 50), 1),
                                         (Q(3, 10), Q(119, 100), Q(7, 10), Q(351, 500), 2)]:
        head = decay(m*a)
        if x:
            norm = transform(-a/x)
            psi = lambda v: transform((v-a)/x)/norm
            excess = lambda v: decay(m*v)-decay(m*cut)
            xi = Box.of(Q(16, 90)*x)/norm
            diff = psi(cut)-xi
            assert x >= 4*a/5 and 2/x < m and diff.lo > EPS and (diff.lo-EPS)**2 > xi.hi
            assert diff.lo**2 > xi.hi+EPS
            slope = excess(next_slot)/(psi(next_slot)-psi(cut))
            assert slope.lo >= 0
            fee = excess(a)-slope*(psi(a)-psi(cut))
            head = slope*(1-xi)/(2*diff)+slots*max(0, fee.hi)
        tail = rectangle_tail(a, cut, phi=phi, damping=m)
        end, scale = Q(5, 2), Q(3, 2)
        norm = transform(-a/scale)
        diff = (transform((end-a)/scale)-Q(16, 90)*scale)/norm
        assert diff.lo > 0 and diff.lo**2 > EPS and scale >= 4*a/5
        inside = 1/(diff.lo**2-EPS)
        cluster_tail = inside*decay(m*cut).hi+rectangle_tail(a, end, phi=phi, damping=m, group=True)
        assert head.hi < Q(5, 8) and tail < Q(9, 5) and cluster_tail < Q(1, 10)
        rows.append(dict(lower=str(a), cut=str(cut), group_count_upper=str(inside),
                         global_head_ppm=ceil(head.hi*10**6), global_clip_ppm=ceil(tail*10**6),
                         single_group_clip_ppm=ceil(cluster_tail*10**6),
                         square_sum_ppm=ceil(10**6*(head.hi**2+(2*head.hi+tail)*cluster_tail))))
    assert Q(5, 8)**2+(Q(10, 8)+Q(9, 5))/10 < Q(7, 10)
    return dict(phi=str(phi), damping=str(m), small_first_clip_upper=str(small), rows=rows)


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


def moderate(*, small_conductor=False):
    """Certify both the small-conductor and the moderate-gap cap."""
    c, g, w = (Q(37, 200), Q(37, 400), CORE) if small_conductor else (R, GAP, CORE)
    outer = Q(397, 1000) if small_conductor else Q(79, 200)
    k = repulsion(c, w)
    den = lambda v: (1-2*v)*(1-4*v)
    strips = linear_strips(c, g, w, EPS, Q(1, 4))
    strips['shallow_pair'] = bernstein(
        lambda v: 4*den(v)*(U*(1-6*v)-NU*k/2)-3*w*(3-4*v)*(1-6*v), Q(0), TINY)
    small_part = Q(1, 100)
    v = TINY
    small_density = Q(3, 4)*((c+small_part)/(1-2*v)+2*small_part/den(v))
    rows = []
    for a, b, l in [(w, '.260', '.49'), ('.260', '.270', '.46'),
                    ('.270', '.290', '.39'), ('.290', '.320', '.32'),
                    ('.320', '.360', '.24'), ('.360', outer, '.10')]:
        a, b, l = map(Q, (a, b, l))
        assert a < b <= WIDE and 0 < l < Q(1, 2)
        price = repulsion(c, b)+6*g
        margins = positive(dict(
            fixed_shallow=U-2*b-l*price, fixed_bulk=U-A*b-5*l*g,
            fixed_total=Q(1, 2)-b-l*g,
            gram_shallow=2*U-4*b-2*l*price, gram_bulk=2*U-2*A*b-10*l*g,
            gram_total=1-2*b-2*l*g, regular_saving=a-(2-4*l)*g-R,
            mixed_saving=2*a-c-(2-2*l)*g-R, pointwise_error=1-(a+b)/2-l*g,
            integrated_error=2-3*b-2*l*g))
        rows.append(dict(lower=str(a), upper=str(b), power=str(l), margins=margins))
    assert rows[0]['lower'] == str(w) and rows[-1]['upper'] == str(outer)
    assert all(x['upper'] == y['lower'] for x, y in zip(rows, rows[1:]))
    return dict(geometric_cap=str(c), gap_price=str(g), core=str(w), annuli=rows, strips=strips,
                margins=positive(dict(
                    core_gram_shallow=2*U-4*w-NU*(k+6*g),
                    core_gram_bulk=2*U-2*A*w-5*NU*g, core_gram_total=1-2*w-NU*g,
                    linear_total=Q(1, 2)-w-NU*g, replacement=1-3*w/2-NU*g,
                    shallow_linear_low=U-small_density-NU*(9*c/8+3*small_part/4)/(1-6*v),
                    shallow_linear_high=small_part-4*w*v-NU*k*v/(1-6*v),
                    outer=outer-2*g-R, completion=outer-c-g,
                    proper_power=Q(1, 2)-g)))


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
        replacement=1-3*w/2-nu*g, ai3_no_close_cap=Q(5, 26)-c))
    return dict(theta_floor='3/5', open_saving_cap=str(c),
                gap_rule='2*d < theta-3/5', margins=margins,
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
    theta, saving, cut = Q(9, 10), Q(11, 80), Q(139, 1000)
    rows = moderate(small_conductor=True)['annuli']
    costs = []
    for row in rows:
        lo, power = Q(row['lower']), Q(row['power'])
        costs.append(positive(dict(
            fourth=theta-saving-(1-lo+(1-2*power)*cut),
            mixed=theta-saving-(1-2*lo+(2-power)*cut))))
    assert Q(16, 109) < Q(3, 20) and cut < Q(37, 200) and cut > saving
    return dict(adaptive_single_core_endpoints=endpoints,
                adaptive_rate='d < min((theta-3/5)/2,(38*theta-22)/109)',
                two_tier_upper_cut='37/200', sample_theta=str(theta),
                sample_saving=str(saving), sample_exponent=str(theta-saving),
                sample_cut=str(cut), sample_annulus_margins=costs,
                sample_outer_margin=positive(dict(outer=theta-saving-(Q(603, 1000)+cut)))['outer'])


def deep_projection():
    first, w0, cmin = Q(9, 40), Q(9, 25), Q(37, 200)
    depth_reserve = Q(1, 100000)
    padding = Q(1, 2000)
    pole_cut = lambda g: (R+g)/2+padding
    def margin(c, g):
        v = g+(R-c)/2+depth_reserve
        return g*(1-6*v)-(9*c/8+3*pole_cut(g)/4)*v
    boundaries = {name: bernstein(lambda c: margin(c, fn(c)), cmin, R)
                  for name, fn in [('fixed_gap', lambda c: GAP), ('page_gap', lambda c: c/2)]}
    bands = []
    for lo, hi in [(first, Q(1, 4)), (Q(1, 4), Q(7, 25)),
                   (Q(7, 25), Q(8, 25)), (Q(8, 25), w0)]:
        v = GAP/(repulsion(R, hi)+6*GAP)
        need = 3*R/4
        bands.append(dict(lower=str(lo), upper=str(hi), supported_depth=str(v),
                          margins=positive(dict(shallow=lo/2+(1-2*hi)*v-need,
                                                bulk=lo/2+(1-A*hi)/5-need,
                                                total=lo/2+Q(1, 2)-hi-need))))
    ex = Q(27, 100)
    return dict(first_core=str(first), outer=str(w0), exceptional_cutoff=str(ex),
                pole_padding=str(padding), linear_depth_reserve=str(depth_reserve),
                linear_boundaries=boundaries, regular_annuli=bands,
                margins=positive(dict(
                    core_gram_shallow=2-4*first-repulsion(R, first)-3*R,
                    core_gram_bulk=2-2*A*first-5*R/2, core_bulk_count=1-2*first-R/2,
                    outer=w0-3*R/2, exceptional_annulus=2*ex-2*R-R/2,
                    pole_annulus=2*padding, progression_frequency_range=pole_cut(GAP)-(ex-cmin),
                    dual_sieve_length=1-R-2*pole_cut(R/2),
                    repulsion_domain=Q(1, 7)-R/2-depth_reserve,
                    candidate_cap=WIDE-(R+pole_cut(R/2)),
                    real_completion=min(ex-R,pole_cut(GAP)),
                    induction_error=1-R/2-3*ex/2)))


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


def result():
    sigma, w, s, v = GAP, Q(9, 25), Q(1, 1000), Q(11, 100)
    k = 9*R/8+3*s/4
    exponent = 1-R
    wall = Q(1, 5)
    assert 1-wall == 1-WIDE+wall == Q(4, 5)
    padding_primes = [3, 5]
    assert all(225 % (p*p) == 0 and (225*p) % (p**3) == 0 for p in padding_primes)
    return dict(global_target=str(exponent), global_status="analytic deduction in the manuscript, conditional transfer in Lean",
                rectangle=rectangle(), unrestricted_groups=unrestricted_groups(),
                moderate=moderate(), small_conductor=moderate(small_conductor=True), localized=localized(),
                wider_windows=adaptive_window(),
                local_counterexample=unit_examples(), progression_character_checks=projection_examples(),
                collision=dict(D=225, interval=[3, 6], primes=padding_primes),
                deep=dict(sparse_sign='+', abundant_sign='-', progression_projection=deep_projection(),
                          margins=positive(dict(single_character_repulsion=sigma-(1+s)*k*v/(1-6*v),
                                                cutoff_tail=v-s-R/2, sparse_outer=w-R/2-R,
                                                supplied_minus_budget_deficit=1-w+R-exponent,
                                                fourth_fifths_budget_deficit=Q(4, 5)-exponent))),
                exponent_at_the_untwisted_worst_balance=str(1-wall))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='regenerate and compare the complete record')
    args = parser.parse_args()
    if not __debug__:
        parser.error('verification requires enabled assertions')
    record = result()
    if args.verify:
        if json.loads(FILE.read_text()) != record:
            raise SystemExit('results.json differs from the regenerated certificate')
        print('Verified both rectangles, both six-annulus schedules, the deep progression projection, the window rates and the counterexamples.')
    else:
        FILE.write_text(json.dumps(record, indent=2)+'\n')


if __name__ == '__main__':
    main()
