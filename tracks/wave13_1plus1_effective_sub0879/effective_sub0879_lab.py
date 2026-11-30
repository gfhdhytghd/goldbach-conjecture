"""Exact finite certificates for the AG4 two-prime estimates."""
from __future__ import annotations

import argparse
import itertools
import json
import math
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
B = F(387, 100)
WIDTH = 1 / B
TARGET = F(4, 31)
TINY, CROSS, SWITCH, BULK = F(1, 100), F(4, 45), F(23, 200), F(5, 26)
A = F(12, 5)
M = F(31, 4)
GRID = 10**15

# Maynard, published manuscript, Table 1. Row j represents (74+j)/100.
# Columns have lower bounds .35, .40, .44, .52, .60, .66 and 6/7.
# Zero denotes an unavailable entry, including the infinity entries.
RECTANGLE_COUNTS = [
    [30, 29, 28, 27, 26, 26, 0],
    [31, 30, 29, 28, 27, 26, 0],
    [32, 31, 30, 29, 28, 27, 0],
    [33, 32, 31, 30, 29, 28, 0],
    [34, 33, 32, 31, 29, 29, 0],
    [35, 34, 33, 32, 30, 29, 0],
    [36, 35, 34, 32, 31, 30, 0],
    [37, 36, 35, 33, 32, 31, 0],
    [38, 37, 36, 34, 33, 32, 0],
    [40, 38, 37, 35, 34, 33, 0],
    [41, 39, 38, 37, 35, 34, 0],
    [42, 41, 40, 38, 36, 35, 0],
    [44, 42, 41, 39, 37, 36, 0],
    [45, 44, 42, 40, 38, 37, 34],
    [47, 45, 44, 41, 39, 38, 35],
    [49, 47, 45, 43, 41, 39, 36],
    [51, 49, 47, 44, 42, 40, 37],
    [53, 50, 49, 46, 43, 42, 38],
    [55, 52, 51, 47, 45, 43, 39],
    [57, 54, 52, 49, 46, 44, 40],
    [59, 57, 55, 51, 48, 46, 41],
    [62, 59, 57, 53, 49, 47, 43],
    [65, 61, 59, 55, 51, 49, 44],
    [68, 64, 61, 57, 53, 51, 45],
    [71, 67, 64, 59, 55, 52, 47],
    [74, 70, 67, 61, 57, 54, 48],
    [78, 73, 70, 64, 59, 56, 50],
    [82, 77, 73, 67, 62, 58, 51],
    [86, 80, 76, 70, 64, 61, 53],
    [91, 84, 80, 73, 67, 63, 55],
    [96, 89, 84, 76, 70, 66, 57],
    [101, 94, 88, 80, 73, 68, 59],
    [108, 99, 93, 83, 76, 71, 61],
    [114, 105, 98, 88, 79, 74, 63],
    [122, 111, 104, 92, 83, 78, 65],
    [131, 118, 110, 97, 87, 81, 68],
    [141, 127, 117, 103, 91, 85, 71],
    [152, 136, 125, 109, 96, 89, 73],
    [164, 146, 134, 115, 101, 94, 76],
    [179, 157, 143, 122, 107, 98, 80],
    [197, 171, 155, 130, 113, 104, 83],
    [218, 186, 167, 139, 120, 110, 87],
    [243, 205, 182, 150, 128, 116, 91],
    [274, 226, 199, 161, 136, 123, 95],
    [313, 253, 220, 175, 146, 131, 100],
    [365, 286, 244, 190, 156, 140, 105],
    [435, 328, 274, 208, 169, 149, 110],
    [536, 383, 312, 229, 183, 160, 116],
    [695, 458, 361, 255, 199, 173, 123],
    [981, 568, 426, 286, 218, 187, 130],
    [1642, 742, 518, 326, 241, 203, 138],
    [4835, 1063, 658, 377, 268, 222, 146],
    [0, 1844, 895, 446, 301, 245, 156],
    [0, 6602, 1382, 543, 343, 272, 167],
    [0, 0, 2967, 690, 397, 305, 179],
    [0, 0, 0, 940, 470, 347, 193],
    [0, 0, 0, 1457, 573, 400, 208],
    [0, 0, 0, 3156, 729, 471, 226],
    [0, 0, 0, 0, 995, 569, 247],
    [0, 0, 0, 0, 1549, 716, 272],
    [0, 0, 0, 0, 3398, 958, 302],
    [0, 0, 0, 0, 0, 1433, 338],
    [0, 0, 0, 0, 0, 2782, 382],
    [0, 0, 0, 0, 0, 35205, 438],
    [0, 0, 0, 0, 0, 0, 513],
    [0, 0, 0, 0, 0, 0, 614],
    [0, 0, 0, 0, 0, 0, 763],
    [0, 0, 0, 0, 0, 0, 998],
    [0, 0, 0, 0, 0, 0, 1430],
    [0, 0, 0, 0, 0, 0, 2480],
    [0, 0, 0, 0, 0, 0, 8791]
]

# Table 2 supplies the first-zero ranges, lower bounds for the other zeros,
# and integration cutoffs. Entries are thousandths. Zero denotes +infinity.
FIRST_ZERO_ROWS = [
    [350, 400, 1290, 2100, 1290],
    [400, 440, 1180, 2030, 1270],
    [440, 460, 1080, 1660, 1280],
    [460, 480, 1080, 1530, 1280],
    [480, 500, 1080, 1470, 1280],
    [500, 520, 1000, 1400, 1280],
    [520, 540, 1000, 1340, 1310],
    [540, 560, 920, 1280, 1310],
    [560, 580, 920, 1230, 1310],
    [580, 600, 920, 1180, 1310],
    [600, 620, 850, 1130, 1340],
    [620, 640, 850, 1090, 1340],
    [640, 660, 790, 1040, 1340],
    [660, 680, 790, 1000, 1360],
    [680, 700, 790, 960, 1360],
    [700, 720, 745, 930, 1360],
    [720, 740, 745, 910, 1360],
    [740, 760, 745, 890, 1360],
    [760, 780, 760, 860, 1360],
    [780, 800, 780, 840, 1360],
    [800, 820, 800, 830, 1360],
    [820, 860, 820, 827, 1360],
    [860, 0, 860, 860, 1440]
]


def floor_grid(x):
    return F(math.floor(x * GRID), GRID)


def ceil_grid(x):
    return F(math.ceil(x * GRID), GRID)


@dataclass(frozen=True)
class Interval:
    low: F
    high: F

    @classmethod
    def point(cls, value):
        return value if isinstance(value, cls) else cls(F(value), F(value))

    def __add__(self, other):
        b = self.point(other)
        return Interval(floor_grid(self.low+b.low), ceil_grid(self.high+b.high))

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + -self.point(other)

    def __rsub__(self, other):
        return self.point(other) - self

    def __mul__(self, other):
        b = self.point(other)
        corners = [x*y for x in (self.low, self.high) for y in (b.low, b.high)]
        return Interval(floor_grid(min(corners)), ceil_grid(max(corners)))

    __rmul__ = __mul__

    def inverse(self):
        assert self.low > 0
        return Interval(floor_grid(1/self.high), ceil_grid(1/self.low))

    def __truediv__(self, other):
        return self * self.point(other).inverse()


@cache
def decay(arg):
    """Outward Taylor enclosure of exp(-arg), after division by 32."""
    x = F(arg, 32)
    assert 0 <= x <= 1
    term = even = F(1)
    for j in range(1, 15):
        term *= -x/j
        even += term
    out = Interval(floor_grid(even-term), ceil_grid(even))
    for _ in range(5):
        out = out * out
    return out


K = F(33, 50)


@cache
def b1(v):
    t = 1-decay(K*v)
    return t*t/(v*v+F(1, 4))


@cache
def c1(v):
    t = decay(2*K*v)
    return (1-t)/(6*v)+(2*K*v-1+t)/(2*v*v)+F(1, 10**6)


@cache
def b2(v):
    def exp_pos(t):
        return decay(t*v).inverse()
    return ((exp_pos(F(1623, 500))+exp_pos(F(1413, 500)))/F(21, 100)
            + (exp_pos(F(31, 25))+exp_pos(F(141, 125)))/F(7, 125)).inverse()


def maynard_budget(row, damping):
    low_i, high_i, other_i, repeat_i, cut_i = row
    low, high, other, repeat, cut = (F(n, 1000) for n in row)
    first = min(other, repeat)
    assert first <= cut
    column = sum(t <= low for t in
                 (F(35, 100), F(40, 100), F(44, 100), F(52, 100),
                  F(60, 100), F(66, 100), F(6, 7))) - 1
    assert column >= 0
    ratio = decay(damping*cut)*c1(cut)/(b1(cut)*b2(cut))

    def surplus(v):
        if v == cut:
            return Interval.point(0)
        return decay(damping*v)*c1(v)/b1(v) - ratio*b2(v)

    # Abel summation of N*(u) against a decreasing function. In particular
    # the fractional last step (.745) uses the upper count at .75.
    bins = Interval.point(0)
    pos = first
    for i in range(math.floor(100*first)+1, int(100*cut)+1):
        count = RECTANGLE_COUNTS[i-74][column]
        assert count > 0
        edge = F(i, 100)
        bins += count*(surplus(pos)-surplus(edge))
        pos = edge
    assert pos == cut
    mult = 1 if high and high <= F(44, 100) else 2
    corr = decay(damping*repeat)*c1(low)/b1(repeat) - surplus(first)
    if high:
        corr -= ratio*b2(high)
    correction = max(corr.high, mult*corr.high)
    # Drop the negative part of the first main-zero term in (7.43).
    total = F(1193, 100)*ratio + mult*decay(damping*low) + correction + bins
    return math.ceil(total.high * 10**6)


def no_close():
    small_total = F(1196, 100)
    far = (small_total*decay((M-1)*F(142, 100))*c1(F(142, 100))
           / (b1(F(142, 100))*b2(F(142, 100))))
    own = (small_total*decay((M-1)*F(219, 100))*(K/4+K*K+F(1, 10**6))
           / (b1(F(219, 100))*b2(F(219, 100))))
    assert F(1193, 100)+b2(0).high < small_total
    assert max(far.high, own.high) < 2
    assert M-1 > 2*F(1623, 1000)+K and F(12, 11)-F(1, 100) > 1
    assert decay(M*F(7, 20)).high + 2*F(7, 20) < 1-F(7, 20)/2
    rows = []
    for i, row in enumerate(FIRST_ZERO_ROWS):
        assert i == 0 or FIRST_ZERO_ROWS[i-1][1] == row[0]
        upper = maynard_budget(row, M)
        assert upper < 998000
        rows.append(dict(lower_milli=row[0], upper_milli=row[1] or None,
                         upper_millionths=upper))
    assert FIRST_ZERO_ROWS[0][0] == 350 and FIRST_ZERO_ROWS[-1][1] == 0
    return dict(damping=str(M), small_first_upper_factors=[
        math.ceil(y.high*10**6) for y in (far, own)], large_first_rows=rows,
        large_first_margin_at_least="1/500", small_first_margin_at_least="lambda1/2")


def bernstein(coeffs, left, right):
    """Exact Bernstein coefficients on a closed interval, in increasing order."""
    n = len(coeffs)-1
    power = [sum(coeffs[j]*math.comb(j, i)*left**(j-i)*(right-left)**i
                 for j in range(i, n+1)) for i in range(n+1)]
    return [sum(power[i]*F(math.comb(k, i), math.comb(n, i)) for i in range(k+1))
            for k in range(n+1)]


def schedule():
    cert = F(3867, 1000)
    z, b, v0, c, x = CROSS, SWITCH, TINY, BULK, F(1, 10)
    k = F(21, 16)
    def pintz(v):
        return F(3, 2)/(1-4*v)
    def full(v):
        return 3*(3-4*v)/(4*(1-2*v)*(1-4*v))
    def page(v, slope):
        return slope+1/(8*v)
    bounds = {
        "tiny_regular": full(v0)+k/(2*(1-6*v0)),
        "tiny_linear": full(v0)+k/(1-6*v0),
        "regular_repulsion": pintz(z)+k/(2*(1-6*z)),
        "regular_transition_left": page(z, pintz(z)),
        "regular_transition_right": page(b, pintz(b)),
        "regular_jutila": page(b, 3-2*b),
        "regular_huxley": page(c, A*(3-A*c)/2),
        "regular_deep": F(9, 4),
        "linear_repulsion": A/2+F(15, 16)/(1-6*x),
        "linear_page": A/2+F(1, 4)/x,
        "linear_bulk": A+F(5, 4),
        "linear_deep": F(5, 2),
        "large_tiny": full(v0)+F(15, 8)/(10*(1-6*v0)),
    }
    assert max(bounds.values()) < cert < B
    assert k/(2*(1-6*z)) == 1/(8*z)
    # (Bv-1/8)(1-4v)-3v/2. Positive Bernstein coefficients cover the continuum.
    poly = bernstein([-F(1, 8), cert-1, -4*cert], z, b)
    assert min(poly) > 0
    # Monotone shallow budget after clearing the two positive denominators.
    tiny_poly = bernstein([4*full(v0)-9, -24*full(v0)+12, 32*full(v0)], F(0), v0)
    assert min(tiny_poly) == 0 and full(v0) == F(925, 392)
    # Polynomial identities on each face of the height polygon. Three nodes
    # in each variable determine a polynomial of degree at most two in each.
    nodes = (F(0), F(1, 2), F(1))
    for alpha, t in itertools.product(nodes, repeat=2):
        count = (1+alpha)*t
        assert t*(3-t)-count-t == t*(1-alpha-t)
        assert t*(3-t)-count-(1-alpha) == (1-t)*(alpha+t-1)
        assert 2*t-count-(1-alpha) == (1-alpha)*(t-1)
    # The affine repulsion numerators attain their maxima at these vertices.
    for th, kap in ((F(0), F(0)), (F(1, 2), F(0)), (F(1, 2), F(1, 2))):
        assert 3*(2+3*th)/8 <= k and 3*(3*th+2*kap)/8 <= F(15, 16)
    # Pintz's full and individual slopes: their half-sum is independent of
    # alpha. Check the cleared polynomial coefficient-by-coefficient.
    for alpha in (0, 1):
        full_num = [alpha+2*alpha+2*(1-alpha), -4*alpha-4*(1-alpha)]
        indiv_num = [alpha+2*(1-alpha), -4*alpha-4*(1-alpha)]
        assert [j+k for j, k in zip(full_num, indiv_num)] == [4, -8]
    # A1 for k=2. Denominators increase on the full interval.
    for sigma in (1-c, F(1)):
        assert F(3)/(13*sigma-9) <= 2 and F(6)/(5*sigma-1) <= 2
    assert F(3)/(2*(1-z)) < 2
    # Linear polygon after a=h/g is fixed. Its powers in b and a
    # are nonpositive across both closed strips.
    absorb = [2*A*x+F(3, 4)*x/(1-6*x), 2*A/5]
    assert max(absorb) < 1
    pad = F(1, 10**12)
    assert 2000*pad/TINY + F(1, 10**5) < (B-cert)/2
    assert F(5, 2)-B < -F(1, 2) and F(9, 2)-3*B/2 < -F(1, 2)
    assert B > 3 and B > F(5, 2) and WIDTH < F(4, 9)
    assert WIDTH/2 > TARGET and M*TARGET == 1 and 1-TARGET < F(879, 1000)
    assert F(1, 100000) < WIDTH/2-TARGET and 1-WIDTH < F(78, 100)
    f_min = TARGET/WIDTH
    assert f_min == F(387, 775) < F(1, 2)
    theta, local_d = F(3, 4), F(1, 250)
    g = (theta-1+WIDTH)/2
    assert 0 < local_d < min(g, TARGET) and g <= WIDTH/2
    assert WIDTH-g-(1-theta) == g and theta-local_d == F(373, 500)
    return dict(width=str(WIDTH), B_small=str(B), B_large=str(B), f="1/2",
                regular_cross=str(z), regular_switch=str(b), linear_cross=str(x),
                analytic_budget=str(cert), budgets={s:str(v) for s,v in bounds.items()},
                transition_bernstein=[str(t) for t in poly], tiny_bernstein=[str(t) for t in tiny_poly],
                polygon_b_costs=[str(t) for t in absorb], global_split_lower_exclusive=str(f_min),
                minimum_slope_clearance=str(B-max(bounds.values())),
                close_saving=str(WIDTH/2), global_exponent=str(1-TARGET),
                saving_slack=str(WIDTH/2-TARGET), local_threshold=str(1-WIDTH),
                local_example={"theta":str(theta), "d":str(local_d), "g":str(g), "exponent":str(theta-local_d)},
                density_slack=str(pad), height_slack=str(pad), conductor_boxes=10**12,
                smoothing_order=16*10**12+1, relative_power_increment="1/1000000")


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def characters(q, units):
    chars = [{1 % q:F(0)}]
    for g in units:
        if g in chars[0]:
            continue
        powers, h = [1 % q], g
        while h not in chars[0]:
            powers.append(h)
            h = h*g % q
        chars = [{a*p % q: (v+j*(chi[h]+i)/len(powers)) % 1
                  for a, v in chi.items() for j, p in enumerate(powers)}
                 for chi in chars for i in range(len(powers))]
    assert len(chars) == len(units)
    return chars


def conductor(chi, q):
    for d in divisors(q):
        projected = {a % d:v for a, v in chi.items()}
        if all(projected[a % d] == v for a, v in chi.items()):
            return d
    raise AssertionError("no conductor")


def mobius(n):
    if any(n % (p*p) == 0 for p in range(2, math.isqrt(n)+1)):
        return 0
    return (-1)**sum(d > 1 and len(divisors(d)) == 2 for d in divisors(n))


def remainder(p, monic):
    a = p[:]
    while len(a) >= len(monic):
        k = len(a)-len(monic)
        top = a[-1]
        for i, x in enumerate(monic):
            a[k+i] -= top*x
        a.pop()
    return a


@cache
def cyclotomic(n):
    poly = [-1]+[0]*(n-1)+[1]
    for d in divisors(n)[:-1]:
        den = cyclotomic(d)
        quotient = [0]*(len(poly)-len(den)+1)
        for k in reversed(range(len(quotient))):
            quotient[k] = poly[k+len(den)-1]
            for j, a in enumerate(den):
                poly[k+j] -= quotient[k]*a
        assert not any(poly)
        poly = quotient
    return poly


def finite_checks():
    columns = gram_cells = models = 0
    for q in range(1, 45):
        units = [i for i in range(q) if math.gcd(i, q) == 1]
        chars = characters(q, units)
        for i, chi in enumerate(chars):
            d = conductor(chi, q)
            for j, psi in enumerate(chars):
                phases = [(chi[a]-psi[a]) % 1 for a in units]
                order = math.lcm(*(v.denominator for v in phases))
                counts = [0]*order
                for v in phases:
                    counts[int(order*v)] += 1
                counts[0] -= len(units) if i == j else 0
                assert not any(remainder(counts, cyclotomic(order)))
                gram_cells += 1
            order = math.lcm(*(v.denominator for v in chi.values()))
            coeffs = [0]*order
            for a in units:
                ramanujan = sum(k*mobius(q//k) for k in divisors(math.gcd(q, a-1)))
                coeffs[int(order*chi[a])] += ramanujan
            norm = d if math.gcd(d, q//d) == 1 and mobius(q//d) else 0
            coeffs[0] -= norm
            assert not any(remainder(coeffs, cyclotomic(order)))
            columns += 1
    for x, h, q in itertools.product(range(25), range(18), range(1, 19)):
        actual = sum(n % q == 0 for n in range(x+1, x+h+1))
        assert actual == (x+h)//q - x//q <= h//q+1
        models += 1
    return dict(maximum_modulus=44, unit_character_gram_entries=gram_cells,
                induced_gauss_norms=columns, exact_progression_counts=models)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare against the stored certificate")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    result = {"schedule":schedule(), "fixed_modulus":no_close(), "finite_checks":finite_checks()}
    serialized = json.dumps(result, indent=2, sort_keys=True)+"\n"
    path = HERE/"results.json"
    if args.verify:
        if not path.is_file() or path.read_text() != serialized:
            raise SystemExit("certificate mismatch")
        print("Verified exact AG4 certificate.")
    else:
        path.write_text(serialized)


if __name__ == "__main__":
    main()
