"""AM2 certificates. All verification uses integer or rational arithmetic."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(87, 25)
R = Q(5, 18)
GAP = Q(1, 20)
CORE = Q(57, 200)
WIDE = Q(5, 12)
A = Q(12, 5)
TINY = Q(1, 1000)
SWITCH = Q(19, 125)
EPS = Q(1, 10**6)
NU, U = 1+2*EPS, 1-EPS
WINDOW_CAP = Q(2, 25)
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



FIXED_A = Q(7, 3)
MESH = Q(1, 1000)
LINEAR_CAP = Q(21, 100)
CUT = Q(3, 200)
ALPHA, BETA = Q(25, 24), Q(23, 4)
RINGS = [('.29','.48'),('.30','.46'),('.315','.41'),('.33','.35'),
         ('.345','.30'),('.36','.24'),('.375','.15'),('.38','.08')]


def ordinary():
    c, g, w, e = R, GAP, CORE, Q('.33')
    v, t = TINY, Q('.01')
    k = repulsion(c,w)
    den = lambda u: (1-2*u)*(1-4*u)
    strips = linear_strips(c,g,e,EPS,Q(1,3))
    strips['pair'] = bernstein(lambda u: 4*den(u)*(U*(1-6*u)-NU*k/2)
                               -3*w*(3-4*u)*(1-6*u),Q(0),v)
    margins = positive(dict(gram=2*U-4*w-NU*(k+6*g), bulk=2*U-2*A*w-5*NU*g,
        total=1-2*w-NU*g, linear_total=Q('.5')-e-NU*g,
        shallow_linear=U-3*((c+t)/(1-2*v)+2*t/den(v))/4-NU*(9*c/8+3*t/4)/(1-6*v),
        marked_linear=t-4*e*v-NU*repulsion(c,e)*v/(1-6*v), induction=1-3*e/2-NU*g,
        exceptional_fourth=2*e-c-2*g-R, completion=e-c-g, mpr_bridge=Q('.38')-2*g-R))
    a, bins = w, []
    for width, gain in RINGS:
        b, ell = Q(width), Q(gain)
        checks = positive(dict(length=b-a,shallow=U-2*b-ell*(repulsion(R,b)+6*g),
            bulk=U-A*b-5*ell*g,total=Q('.5')-b-ell*g,regular=a-(2-4*ell)*g-R,
            pole=2*a-(2-2*ell)*g-R,induction=1-(a+b)/2-ell*g,gram_error=2-3*b-2*ell*g))
        bins.append([str(a),str(b),str(ell),checks])
        a = b
    assert a == Q('.38') < WIDE
    return dict(core=str(w),exceptional_cut=str(e),mpr_from=str(a),mpr_to=str(WIDE),
                margins=margins,strips=strips,annuli=bins)


def deep():
    start = lambda c: Q('.29')+c/5
    bill = lambda x,g: (x-R-g)*2*(x+MESH+g)+2*(1-2*(x+MESH))*g
    floor_c, cap_g = 2*GAP, R/2
    strips = {label:bernstein(lambda c: bill(start(c),sg(c)),floor_c,R)
              for label,sg in [('floor',lambda c:GAP),('cap',lambda c:c/2)]}
    endpoints = {}
    for c in [floor_c,R]:
        b = start(c)
        endpoints[str(c)] = positive(dict(gram=2-A*(2*b-c)-2*b-c,total=1-(2*b-c)-c/2,
            inner_width=b-c,upper_room=WIDE-b,induction=2-3*b-c/2))
    checks = positive(dict(fold_increase=4*Q('.29')+2*MESH-4*R,
        bulk=Q(2,5)+(1-2*FIXED_A/5)*Q('.29')-2*FIXED_A*MESH/5-3*R/2,
        total=1-WIDE-MESH-3*R/2, crowded=1-WIDE-MESH-3*R/2,
        shallow=1-2*WIDE, fixed_density=1-FIXED_A*WIDE,
        induction=1-WIDE/2-3*R/4))
    v = lambda c,g:g+(R-c)/2+RESERVE
    price = lambda c,g,t:2*(c+t+g)
    p = lambda c,g:g-v(c,g)*price(c,g,CUT)
    qt = lambda c,g,t:(2*t-2*v(c,g))*price(c,g,t)+(2-ALPHA*c-BETA*t)*g
    knots = [floor_c, Q('.13'), Q('.15'), Q('.17'), Q('.20'), R]
    for tag,fn in [('small',p),('large',lambda c,g:qt(c,g,CUT)-Q('.001'))]:
        for label,sg in [('floor',lambda c:GAP),('cap',lambda c:c/2)]:
            strips[tag+'_'+label] = [bernstein(lambda c:fn(c,sg(c)),lo,hi)
                                     for lo,hi in zip(knots,knots[1:])]
    vmax = cap_g+RESERVE
    return dict(core_intercept='29/100',core_slope='1/5',outer=str(WIDE),mesh=str(MESH),
        core_endpoints=endpoints,annulus_margins=checks,linear_cut=str(CUT),linear_cap=str(LINEAR_CAP),
        strips=strips,linear_margins=positive(dict(alpha=ALPHA-3/(4*(1-2*vmax)),
        beta=BETA-3*(3-4*vmax)/(4*(1-2*vmax)*(1-4*vmax)),depth=Q(1,5)-vmax,
        damping=2-ALPHA*R-BETA*LINEAR_CAP,derivative=(4+(4-BETA)/2)*floor_c-4*vmax+8*CUT+Q(1,8),
        quadratic=Q('.001')-Q(1,1024),pole=2*LINEAR_CAP-3*R/2,exceptional=Q('.70')-5*R/2,
        truncated_exceptional=2*LINEAR_CAP-R,completion=Q('.35')-R,test=Q('.5')-R-LINEAR_CAP,
        sieve=1-R-2*LINEAR_CAP,induction=1-3*Q('.35')/2-cap_g,sparse=1-2*R)))


def windows():
    C, W, t = WINDOW_CAP, WIDE, TINY
    loss, nu = EPS*C, 1+2*EPS*C
    w = lambda c:W-c/4
    # Huxley in the integrated family; CGL only at a fixed modulus.
    jnum = lambda u:3*(3-4*u)
    jden = lambda u:4*(1-2*u)*(1-4*u)
    a, b = Q('.06'), Q('.0975')
    k = repulsion(C,W)
    strips = linear_strips(C,C/8,w(C),loss,Q(1,3))
    strips['uniform_blended'] = bernstein(lambda u:(2-A*u)*((1-loss)*u-nu*C/8)-u,SWITCH,Q(1,3))
    strips['gram_low'] = bernstein(lambda u:(1-6*u)*(2*(1-loss)*jden(u)-W*jnum(u))
                                    -nu*k*jden(u),Q(0),a)
    strips['gram_middle'] = bernstein(lambda u:jden(u)*(2*(1-loss)*u-nu*C/2)-w(C)*jnum(u)*u,a,b)
    vmax = Q('.501')
    den = (1-2*t)*(1-4*t)
    small, mark, coef = Q('.15'),Q('.09'),Q('.21')
    endpoints = {}
    for c in [Q(0),C]:
        endpoints[str(c)] = positive(dict(
            gram_after= (2*(1-loss)-4*w(c))*b-nu*c/2,
            total=1-2*w(c)-nu*c/2, above_half=Q('.5')-w(c)-nu*c/8))
    checks = positive(dict(ordinary_bulk=A/2-5*nu/8-2*EPS,fixed=A/4-3*nu/8-EPS,
        folded_bulk=A/2-(Q(5,2)-A), gram_middle_monotone=nu/2-b*(jnum(b)/jden(b))/4,
        head_pair=1-loss-3*(3*small/den+2*(W-small)/(1-4*t))/4-nu*k/(2*(1-6*t)),
        head_linear=1-loss-9*small/(4*den)-nu*k/(1-6*t),
        marked=(small-mark)/2-2*Q('.002')-nu*C/8, list_size=Q('.002')-4*W*t,
        spacing=mark-Q('.002')-C,window_error=Q(7,12)-C-Q('.002'),
        fold_separation=1-C-2*W,fold_core=W-5*C/4,
        core_above_divisor=W-5*C/4,shallow_gain=2*(1-2*W)-(k+3*C)/2,
        ring_bulk=Q(2,5)+(1-2*FIXED_A/5)*(W-C/4)-2*FIXED_A*C/500-W,
        ring_total=1-2*W-C/4, linear_derivative=3*coef/8-9*C*vmax/8,
        linear_support=(1-Q(33,4)*C*vmax)/8-3*coef*vmax/4,
        linear_depth=Q(1,7)-C*vmax, dual=Q(7,12)-C-2*coef,
        linear_cap=coef-W/2-Q('.001'), linear_test=Q('.5')-C-coef,
        induction=1-3*W/2-nu*C/2,completion=w(C)-3*C/2,explicit_formula=Q(4,9)-W))
    samples = []
    for theta,d,c in [(Q(3,5),Q(1,100),Q(11,1000)),(Q(13,20),Q(1,24),Q(9,200)),
                       (Q(3,4),Q(3,40),Q(31,400))]:
        assert 0<d<c<C and Q(7,12)+c/2<theta-d
        samples.append(list(map(str,(theta,d,c,theta-d))))
    return dict(cap=str(C),slope='2/3',outer=str(W),shallow_split=list(map(str,(a,b))),
                margins=checks,endpoints=endpoints,strips=strips,samples=samples)
# All detector coordinates are exact integer thousandths.
# A profile gives the physical floor, absolute floor, cut, slot threshold,
# slot cap, paid first-defect upper bound, coset data and global data.
PROFILES = [
    (10, 10, 3070, 3080, 1, 0,
     ((0, 1),
      ((3250, 1620), (3430, 1710), (3640, 1820), (3850, 1920), (4030, 2010), (4150, 2070), (4270, 2130),
       (4330, 2160)),
      (35, 98, 63)),
     ((0, 1), ((3071, 0), (3072, 0), (3073, 0), (3074, 0), (3075, 0), (3076, 0), (3077, 0), (3078, 0)),
      (47, 128, 84), (47, 128, 85))),
    (25, 25, 3070, 3080, 1, 0,
     ((0, 1),
      ((3250, 1620), (3460, 1720), (3670, 1830), (3880, 1930), (4060, 2020), (4210, 2100), (4300, 2140),
       (4360, 2170)),
      (35, 97, 63)),
     ((0, 1), ((3071, 0), (3072, 0), (3073, 0), (3074, 0), (3075, 0), (3076, 0), (3077, 0), (3078, 0)),
      (47, 128, 84), (47, 129, 85))),
    (50, 50, 3070, 3080, 1, 0,
     ((0, 1),
      ((3280, 1620), (3490, 1720), (3700, 1830), (3910, 1930), (4090, 2020), (4240, 2100), (4330, 2140),
       (4390, 2170)),
      (34, 97, 62)),
     ((0, 1), ((3071, 0), (3072, 0), (3073, 0), (3074, 0), (3075, 0), (3076, 0), (3077, 0), (3078, 0)),
      (47, 128, 85), (47, 129, 85))),
    (100, 100, 1570, 1580, 1, 0,
     ((0, 1),
      ((1750, 1390), (1900, 1410), (2110, 1420), (2410, 1440), (2770, 1430), (3310, 1610), (3880, 1890),
       (4300, 2100)),
      (35, 98, 64)),
     ((0, 1), ((1571, 0), (1572, 0), (1573, 0), (1574, 0), (1575, 0), (1576, 0), (1577, 0), (1578, 0)),
      (83, 209, 146), (83, 210, 147))),
    (150, 150, 1570, 1580, 1, 0,
     ((0, 1),
      ((1750, 1400), (1990, 1430), (2230, 1450), (2500, 1450), (2860, 1450), (3370, 1610), (3910, 1880),
       (4330, 2090)),
      (35, 98, 63)),
     ((0, 1), ((1571, 0), (1572, 0), (1573, 0), (1574, 0), (1575, 0), (1576, 0), (1577, 0), (1578, 0)),
      (83, 209, 147), (83, 210, 147))),
    (200, 200, 1570, 1580, 1, 0,
     ((0, 1),
      ((1780, 1430), (1930, 1440), (2140, 1460), (2440, 1470), (2800, 1470), (3280, 1540), (3880, 1840),
       (4360, 2080)),
      (35, 97, 63)),
     ((0, 1), ((1571, 0), (1572, 0), (1573, 0), (1574, 0), (1575, 0), (1576, 0), (1577, 0), (1578, 0)),
      (83, 210, 148), (83, 210, 148))),
    (250, 250, 1570, 1580, 1, 0,
     ((0, 1),
      ((1690, 1430), (1870, 1450), (2080, 1470), (2320, 1490), (2680, 1490), (3190, 1470), (3850, 1800),
       (4390, 2070)),
      (34, 97, 63)),
     ((0, 1), ((1571, 0), (1572, 0), (1573, 0), (1574, 0), (1575, 0), (1576, 0), (1577, 0), (1578, 0)),
      (83, 210, 149), (83, 211, 149))),
    (1290, 300, 1290, 1290, 0, 350,
     ((0, 0),
      ((1390, 1680), (1540, 1710), (1690, 1750), (1930, 1780), (2230, 1820), (2680, 1840), (3280, 1830),
       (4420, 1710)),
      (34, 97, 66)),
     ((0, 0),
      ((1291, (99, 250, 198)), (1292, (99, 250, 197)), (1293, (99, 250, 197)), (1294, (99, 250, 197)),
       (1295, (99, 249, 197)), (1296, (99, 249, 197))),
      (99, 249, 197), (99, 250, 198))),
    (300, 300, 2530, 1290, 1, 0,
     ((1280, 1),
      ((2680, 1510), (2860, 1500), (3070, 1490), (3310, 1510), (3580, 1640), (3880, 1790), (4180, 1940),
       (4420, 2060)),
      (34, 96, 63)),
     ()),
    (350, 350, 1280, 1290, 1, 0,
     ((0, 1),
      ((1360, 1400), (1480, 1420), (1720, 1470), (2050, 1500), (2350, 1520), (2890, 1520), (3610, 1630),
       (4360, 2010)),
      (35, 97, 64)),
     ((0, 1), ((1281, 0), (1282, 0), (1283, 0), (1284, 0), (1285, 0), (1286, 0), (1287, 0), (1288, 0)),
      (98, 242, 177), (99, 244, 177))),
    (1180, 400, 1210, 1180, 0, 440,
     ((1590, 5),
      ((1360, 1640), (1540, 1680), (1810, 1730), (2020, 1760), (2290, 1790), (2710, 1810), (3340, 1790),
       (4420, 1660)),
      (34, 97, 65)),
     ((810, 1),
      ((1211, 700), (1212, 700), (1213, 700), (1214, 700), (1215, 700), (1216, 700), (1217, 700), (1218, 700)),
      (104, 260, 205), (105, 261, 206))),
    (400, 400, 2530, 1180, 1, 0,
     ((1310, 1),
      ((2650, 1540), (2800, 1540), (2980, 1530), (3220, 1520), (3490, 1550), (3790, 1700), (4120, 1860),
       (4420, 2010)),
      (34, 96, 63)),
     ()),
    (920, 440, 1270, 920, 0, 460,
     ((1020, 5),
      ((1480, 1590), (1600, 1620), (1750, 1650), (1960, 1680), (2290, 1710), (2710, 1720), (3370, 1700),
       (4420, 1750)),
      (34, 96, 65)),
     ((810, 8), ((1271, 690), (1272, 690), (1273, 690), (1274, 690), (1275, 690), (1276, 690)), (100, 249, 191),
      (100, 250, 192))),
    (440, 440, 2290, 920, 1, 0,
     ((1250, 1),
      ((2380, 1550), (2560, 1560), (2710, 1560), (2920, 1550), (3220, 1530), (3580, 1570), (4000, 1780),
       (4420, 1990)),
      (34, 96, 63)),
     ()),
    (440, 440, 2170, 920, 2, 0,
     ((1190, 1),
      ((2320, 1550), (2470, 1560), (2710, 1560), (2920, 1550), (3220, 1530), (3580, 1570), (4000, 1780),
       (4420, 1990)),
      (34, 96, 63)),
     ()),
    (920, 460, 1240, 920, 0, 500,
     ((1010, 5),
      ((1300, 1550), (1480, 1590), (1750, 1650), (1960, 1680), (2290, 1710), (2710, 1720), (3370, 1700),
       (4420, 1750)),
      (34, 96, 65)),
     ((810, 1),
      ((1241, 720), (1242, 710), (1243, 710), (1244, 710), (1245, 710), (1246, 710), (1247, 710), (1248, 710)),
      (102, 253, 195), (102, 254, 196))),
    (460, 460, 2320, 920, 1, 0,
     ((1270, 1),
      ((2470, 1560), (2650, 1570), (2830, 1560), (3070, 1550), (3340, 1530), (3670, 1610), (4060, 1800),
       (4420, 1980)),
      (34, 96, 63)),
     ()),
    (460, 460, 2200, 920, 2, 0,
     ((1200, 1),
      ((2320, 1560), (2470, 1560), (2650, 1570), (2890, 1560), (3190, 1540), (3580, 1560), (4000, 1770),
       (4420, 1980)),
      (34, 96, 63)),
     ()),
    (920, 500, 1240, 920, 0, 540,
     ((1010, 5),
      ((1300, 1550), (1480, 1590), (1750, 1650), (1960, 1680), (2290, 1710), (2710, 1720), (3370, 1700),
       (4420, 1750)),
      (34, 96, 65)),
     ((840, 1),
      ((1243, 730), (1246, 730), (1249, 730), (1252, 730), (1255, 730), (1258, 720), (1261, 720), (1264, 720)),
      (101, 251, 193), (102, 254, 196))),
    (500, 500, 2320, 920, 1, 0,
     ((1280, 1),
      ((2440, 1580), (2620, 1580), (2800, 1580), (3040, 1570), (3310, 1550), (3640, 1570), (4060, 1780),
       (4420, 1960)),
      (34, 96, 63)),
     ()),
    (500, 500, 2200, 920, 2, 0,
     ((1220, 1),
      ((2290, 1570), (2440, 1580), (2620, 1580), (2860, 1580), (3130, 1560), (3490, 1530), (3940, 1720),
       (4420, 1960)),
      (34, 96, 63)),
     ()),
    (920, 540, 1270, 920, 0, 600,
     ((1020, 5),
      ((1480, 1590), (1600, 1620), (1750, 1650), (1960, 1680), (2290, 1710), (2710, 1720), (3370, 1700),
       (4420, 1750)),
      (34, 96, 65)),
     ((840, 1),
      ((1271, 740), (1272, 740), (1273, 730), (1274, 730), (1275, 730), (1276, 730), (1277, 730), (1278, 730)),
      (100, 249, 191), (100, 250, 192))),
    (540, 540, 2320, 920, 1, 0,
     ((1300, 1),
      ((2410, 1590), (2590, 1590), (2770, 1590), (3010, 1580), (3310, 1560), (3640, 1550), (4030, 1750),
       (4420, 1940)),
      (34, 96, 63)),
     ()),
    (540, 540, 2260, 920, 2, 0,
     ((1260, 1),
      ((2410, 1590), (2590, 1590), (2770, 1590), (3010, 1580), (3310, 1560), (3640, 1550), (4030, 1750),
       (4420, 1940)),
      (34, 96, 63)),
     ()),
    (850, 600, 1300, 850, 0, 620,
     ((1400, 4),
      ((1450, 1570), (1600, 1600), (1840, 1640), (2110, 1670), (2440, 1690), (2920, 1700), (3550, 1660),
       (4420, 1790)),
      (34, 96, 64)),
     ((830, 1),
      ((1301, 750), (1302, 750), (1303, 750), (1304, 750), (1305, 740), (1306, 740), (1307, 740), (1308, 740)),
      (98, 245, 186), (98, 246, 187))),
    (600, 600, 2290, 850, 1, 0,
     ((1300, 1),
      ((2380, 1610), (2530, 1610), (2680, 1610), (2890, 1610), (3160, 1600), (3520, 1570), (3970, 1690),
       (4420, 1910)),
      (34, 96, 64)),
     ()),
    (600, 600, 2230, 850, 2, 0,
     ((1270, 1),
      ((2380, 1610), (2530, 1610), (2680, 1610), (2890, 1610), (3160, 1600), (3520, 1570), (3970, 1690),
       (4420, 1910)),
      (34, 96, 64)),
     ()),
    (850, 620, 1300, 850, 0, 640,
     ((1400, 4),
      ((1450, 1570), (1600, 1600), (1840, 1640), (2110, 1670), (2440, 1690), (2920, 1700), (3550, 1660),
       (4420, 1790)),
      (34, 96, 64)),
     ((850, 1), ((1303, 760), (1306, 750), (1309, 750), (1312, 750), (1315, 750), (1318, 750)), (97, 243, 184),
      (98, 246, 187))),
    (620, 620, 2290, 850, 1, 0,
     ((1310, 1),
      ((2380, 1620), (2530, 1620), (2740, 1620), (2980, 1610), (3250, 1600), (3610, 1560), (4000, 1690),
       (4420, 1900)),
      (34, 96, 64)),
     ()),
    (620, 620, 2230, 850, 2, 0,
     ((1280, 1),
      ((2380, 1620), (2530, 1620), (2740, 1620), (2980, 1610), (3250, 1600), (3610, 1560), (4000, 1690),
       (4420, 1900)),
      (34, 96, 64)),
     ()),
    (640, 640, 1300, 740, 2, 0,
     ((1190, 4),
      ((1420, 1500), (1540, 1520), (1780, 1570), (2050, 1600), (2380, 1620), (2830, 1630), (3550, 1580),
       (4420, 1890)),
      (34, 96, 64)),
     ((850, 1),
      ((1303, 760), (1306, 760), (1309, 760), (1312, 760), (1315, 760), (1318, 760), (1321, 750), (1324, 750)),
      (97, 241, 179), (98, 244, 182))),
    (680, 680, 1330, 702, 2, 0,
     ((1340, 4),
      ((1420, 1510), (1570, 1540), (1780, 1580), (1990, 1610), (2320, 1630), (2830, 1640), (3550, 1590),
       (4420, 1870)),
      (34, 96, 64)),
     ((860, 1),
      ((1331, 770), (1332, 770), (1333, 770), (1334, 770), (1335, 760), (1336, 760), (1337, 760), (1338, 760)),
      (96, 239, 178), (96, 240, 179))),
]

ROWS = [(10, 25, (0,)), (25, 50, (1,)), (50, 100, (2,)), (100, 150, (3,)), (150, 200, (4,)),
 (200, 250, (5,)), (250, 300, (6,)), (300, 350, (7, 8, 8)), (350, 400, (9,)),
 (400, 440, (10, 11, 11)), (440, 460, (12, 13, 14)), (460, 500, (15, 16, 17)),
 (500, 540, (18, 19, 20)), (540, 600, (21, 22, 23)), (600, 620, (24, 25, 26)),
 (620, 640, (27, 28, 29)), (640, 680, (30,)), (680, 0, (31,))]

def detector(a, l, params, group, bare=False):
    phi = Q(1,3)
    x,y,z = (Q(i,1000) for i in params)
    k = 2*((1 if group else 2)*phi+3*x+y+z)
    assert min(x,y,z,l)>0 and 0<=a and k<M

    def weight(t):
        u,v = decay(2*(l+a)*t),decay(l*t)
        return (phi*(1-u)/(2*(l+a))+(1-v)/(l*(l+a))+(u-v)/((l+a)*(l+2*a)))

    coeff = (1+EPS)*(Q(1,2)+(phi+x)/y)/(x*z)
    sq = weight(phi+x+y)*weight(z)*coeff**2
    if not bare:
        sq *= decay((M-k)*l)*decay((M-k)*l)
    return sq.root_ceiling()


def kernel(a, l, x):
    assert x>0 and 4*a/5<=x and abs((l-a)/x)<=2
    norm = transform(-a/x)
    psi = lambda v: transform((v-a)/x)/norm
    xi = Box.of(16*x/90)/norm
    return psi,xi,psi(l)-xi


def head(physical, base, l, s, slots, fee_first, data, group):
    x_i, n = data
    if l == physical:
        return Q(0)
    U = lambda v:decay(M*v)-decay(M*l)
    if x_i == 0:
        assert l<=s and n==slots
        return n*U(physical).hi
    x = Q(x_i,1000)
    assert 2/x<M and physical<=s<l and n>=1
    psi,xi,D = kernel(base,l,x)
    w = Box.of(0) if group else xi
    assert D.lo>EPS and (D.lo-EPS)**2>w.hi and D.lo**2>w.hi+EPS
    slope = U(s)/(psi(s)-psi(l))
    assert slope.lo>=0
    fee = max(0,(U(physical)-slope*(psi(physical)-psi(l))).hi)
    paid = psi(fee_first)-psi(l) if fee_first and not group else Box.of(0)
    linear = (1-w-n*(D*D-w-EPS))/(2*D)-paid
    # Keep the positive D'^2 term of Pintz (8.2). A rational lower
    # bound on the radical gives a rational upper bound on the excess.
    radicand = D.lo**2-w.hi-EPS
    root = Q(isqrt(floor(radicand*10**6)),1000)
    assert 0<=root and root**2<=radicand
    square = (1-w)/(2*(D+root))-paid
    excess = min(linear.hi,square.hi)
    few = min(n-1,slots)*U(physical).hi+max(0,n-1-slots)*U(s).hi
    return max(few,(slope*excess).hi+slots*fee)


def staircase(physical, base, l, s, slots, layer_data, params, group):
    previous, amount, layers = l,Q(0),[]
    for b_i, witness in layer_data:
        b = Q(b_i,1000)
        assert previous<b
        if isinstance(witness,tuple):
            assert not group
            cap = floor(detector(physical,b,witness,False)/decay(M*b).lo)
            method = 'global exponential detector'
        elif witness==0:
            assert b<=s
            cap,method = slots,'slot threshold'
        else:
            _,xi,D = kernel(base,b,Q(witness,1000))
            w = Box.of(0) if group else xi
            assert D.lo>EPS and (D.lo-EPS)**2>w.hi and D.lo**2>w.hi+EPS
            cap = floor((1-w.lo)/(D.lo**2-w.hi-EPS))
            method = 'coset (3.25)' if group else 'global (3.24)'
        assert cap>=0
        amount += cap*(decay(M*previous)-decay(M*b)).hi
        layers.append([str(b),witness,cap,method])
        previous=b
    rest = detector(physical,previous,params,group)
    return amount+rest,dict(layers=layers,detector=params,terminal_upper=str(rest))


def profile(p):
    floor_i,base_i,cut_i,s_i,n,first_i,local,whole = p
    a,base,l,s,first = (Q(i,1000) for i in (floor_i,base_i,cut_i,s_i,first_i))
    assert 0<=base<=a<=l and a<=s
    if first:
        assert base<=first<a
    local_head = head(a,a,l,s,n,0,local[0],True)
    local_tail,loc = staircase(a,a,l,s,n,local[1],local[2],True)
    result = dict(floor=str(a),global_floor=str(base),cut=str(l),slot_threshold=str(s),
        slots=n,paid_first=str(first),coset_head=str(local_head),coset_head_witness=local[0],
        coset_tail=str(local_tail),coset=loc)
    if not whole:
        return local_head+local_tail,result
    global_head = head(a,base,l,s,n,first,whole[0],False)
    step,glob = staircase(a,base,l,s,n,whole[1],whole[2],False)
    direct = detector(a,l,whole[3],False)
    tail = min(step,direct)
    bound = global_head*min(local_head,global_head)+(2*global_head+tail)*local_tail
    result.update(global_head=str(global_head),global_head_witness=whole[0],
        global_staircase=str(step),global_uncut=str(direct),direct_parameters=whole[3],
        global_tail=str(tail),global_layers=glob,energy=str(bound))
    return bound,result


def slot_bound(a, upper, s):
    if s<=a:
        return 0
    if upper and any(upper<=limit and s<=cut for limit,cut in
            [(100,3080),(300,1580),(400,1290),(440,1180)]):
        return 1
    if s<=702 or upper and any(upper<=limit and s<=cut for limit,cut in
            [(600,920),(640,850),(680,740)]):
        return 2
    raise ValueError('no zero-count theorem at stated cut')


def rectangle():
    vals,profiles = zip(*(profile(p) for p in PROFILES))
    result=[]
    previous=10
    for i,(lo,hi,ids) in enumerate(ROWS):
        assert lo==previous and (hi>lo or hi==0 and i==len(ROWS)-1)
        previous=hi
        p=PROFILES[ids[0]]
        if len(ids)==1:
            assert p[0]==p[1]==lo and p[5]==0 and slot_bound(lo,hi,p[3])<=p[4]
            bound=vals[ids[0]]
        else:
            top,one,many=(PROFILES[k] for k in ids)
            cut=top[0]
            assert lo<hi<cut and top[0]==top[3] and top[1]==lo and top[4]==0 and top[5]==hi
            assert all(row[0]==row[1]==lo and row[3]==cut and row[5]==0 for row in (one,many))
            n=many[4]
            assert one[4]==1 and n in (1,2) and slot_bound(lo,hi,cut)<=n
            high,pone,pmany=(vals[k] for k in ids)
            bound=high+max(n*pone**2,pmany**2)
        assert bound<Q(199,200), (lo,bound)
        result.append(dict(first=str(Q(lo,1000)),last=str(Q(hi,1000)) if hi else None,
            profiles=ids,upper=str(bound),ppm=ceil(10**6*bound)))
    p=(35,85,50)
    coeff=detector(Q(0),Q('3.9'),p,False,True)
    k=2*(Q(2,3)+3*Q(35,1000)+Q(85,1000)+Q(50,1000))
    m=Q(27,25)
    tiny=positive(dict(coefficient=110-coeff,global_power=m*(M-k)-1,
        coset_power=m*(M-k+Q(2,3))-2,cut=decay(Q('3.9')/m).lo-Q('.01'),
        chord=1-Q('.01')-decay(2*M/100).hi-Q(220,100**2)-Q(12100,100**3)))
    global_profiles=[p for p in profiles if 'global_layers' in p]
    wins=sum(Q(p['global_staircase'])<Q(p['global_uncut']) for p in global_profiles)
    assert len(global_profiles)==18 and wins==16
    assert all(len(p['coset']['layers'])==8 for p in profiles)
    assert all(6<=len(p['global_layers']['layers'])<=8 for p in global_profiles)
    maximum=max(r['ppm'] for r in result)
    assert maximum==987025
    return dict(M=str(M),phi='1/3',gap='min(first_floor,1/200)',tiny=tiny,
                rows=result,detectors=profiles,global_staircase_improves=wins,maximum_ppm=maximum)


def result():
    example=Q(4999,18000)
    assert WIDE==3*R/2 and M*R<1 and Q(1)-example<Q(723,1000)
    assert 1-example==Q(13001,18000) and WIDE-3*example/2==Q(1,12000)
    assert WIDE-3*Q(7,25)/2==-Q(1,300)
    # At q=Y^(1/2), T=O(1), sigma=5/7 the two fixed-modulus
    # density bounds allow q^(2/3); the Deuring-Heilbronn floor is below 2/7.
    u=Q(2,7)
    assert Q(7,3)*u==3*u/(1+u)==Q(2,3)
    density_power=1-u-Q(1,4)+Q(1,3)
    assert density_power==Q(67,84)>Q(19,24)
    eta=1/M
    gap=Q(3,1000)
    assert eta<WIDE and 1-eta==Q(62,87)<Q(18,25)
    assert gap/Q(1,2)==Q(3,500)>Q(1,1000)
    uniform=dict(source='Banks, arXiv:2610.15483v1, Theorem 1.1',large_conductor=10**10,
        scaled_conductor_gap=str(gap),scaled_block_gap=str(2*gap),saving=str(eta),
        global_exponent=str(1-eta),local_absolute_exponent=str(1-WIDE))
    return dict(uniform_real_gap=uniform,surviving_exception_saving_supremum=str(R),
        surviving_exception_exponent_infimum=str(1-R),example=str(1-example),
        outer_reserve=str(WIDE-3*example/2),at_18_25=str(WIDE-3*Q(7,25)/2),
        saturated_density_power=str(density_power),rectangle=rectangle(),
        ordinary=ordinary(),deep=deep(),window=windows())


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        parser.error('verification requires enabled assertions')
    encoded=json.dumps(result(),indent=2)+'\n'
    if args.verify:
        if FILE.read_text()!=encoded:
            raise SystemExit('results.json differs from the recomputed certificate')
        print('Verified the 18 rows, both staircases, the 5/12 arc schedule, the limiting exponent and the localized bounds.')
    else:
        FILE.write_text(encoded)
