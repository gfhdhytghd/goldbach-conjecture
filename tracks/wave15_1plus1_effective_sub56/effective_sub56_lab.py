"""Regenerate the two-tier Goldbach certificates using exact rational arithmetic."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(26, 5)
R = 1/M
CORE = Q(1, 4)
A = Q(12, 5)
TINY, CROSS, SWITCH = Q(1, 1000), Q(4, 33), Q(19, 125)
EPS = Q(1, 10**6)
MU, NU = Q(1, 2) + EPS, 1 + 2*EPS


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


def tail(a, end, small=False):
    x, y, z = ((Q(1, 12), Q(1, 4), Q(1, 6)) if small else
               (Q(1, 10), Q(6, 25), Q(9, 50)))
    phi = Q(1, 3)
    k = 2*(2*phi+3*x+y+z)
    assert k < M

    def weight(t):
        f, g = decay(2*(end+a)*t), decay(end*t)
        return ((1-f)/(6*(end+a)) + (1-g)/(end*(end+a))
                + (f-g)/((end+a)*(end+2*a)))

    coef = (1+EPS) * (Q(1, 2)+(phi+x)/y) / (x*z)
    sq = weight(phi+x+y) * weight(z) * coef**2
    if not small:
        e = decay((M-k)*end)
        sq *= e*e
    return sq.root_ceiling()


def rectangle():
    first_constant = tail(Q(0), Q(1), True)
    assert first_constant < 25
    assert Q(27, 25) < Q(12, 11) - Q(1, 100)
    assert Q(27, 25)*(M-Q(8, 3)) > 2
    assert decay(M/10).hi + Q(25, 100) <= 1-Q(1, 20)
    rows = []
    for lo, hi, cut in [(Q(1, 10), Q(3, 10), Q(79, 50)),
                        (Q(3, 10), Q(2, 5), Q(129, 100))]:
        head = decay(M*lo).hi
        clip = tail(lo, cut)
        rows.append((lo, hi, cut, 1, head, clip, dict(next_minimum=str(cut))))
    for lo, hi, cut, x, threshold, n in [
        (Q(2, 5), Q(11, 25), Q(1273, 1000), Q(69, 100), Q(59, 50), 1),
        (Q(11, 25), Q(1, 2), Q(161, 125), Q(7, 10), Q(27, 25), 2),
        (Q(1, 2), Q(3, 5), Q(131, 100), Q(18, 25), Q(97, 100), 2),
        (Q(3, 5), None, Q(673, 500), Q(19, 25), Q(351, 500), 2)
    ]:
        assert 2/x < M and lo/x <= Q(5, 4) and (cut-lo)/x < 13
        norm = transform(-lo/x)

        def psi(v):
            return transform((v-lo)/x)/norm

        def rem(v):
            return decay(M*v)-decay(M*cut)

        xi = Box.of(Q(16, 15)*x/6)/norm
        diff = psi(cut)-xi
        assert diff.lo > EPS and (diff.lo-EPS)**2 > xi.hi
        assert diff.lo**2 > xi.hi+EPS
        slope = rem(threshold)/(psi(threshold)-psi(cut))
        fee = rem(lo)-slope*(psi(lo)-psi(cut))
        head = (slope*(1-xi)/(2*diff)).hi + n*max(0, fee.hi)
        checks = dict(next_minimum=str(threshold), shape_scale=str(x),
                      transform_gap_lower=str(diff.lo), xi_upper=str(xi.hi),
                      chord_slope_lower=str(slope.lo), chord_slope_upper=str(slope.hi),
                      first_slot_excess_upper=str(fee.hi))
        rows.append((lo, hi, cut, n, head, tail(lo, cut), checks))
    assert all(left[1] == right[0] for left, right in zip(rows, rows[1:]))
    assert all(h+t < Q(999, 1000) for _, _, _, _, h, t, _ in rows)
    return {
        "M": str(M), "small_first_coefficient_up": str(first_constant),
        "small_first_margin": "lambda1/2", "log_repulsion_multiplier": "27/25",
        "rows": [dict(lower=str(l), upper=str(u) if u else None, cutoff=str(v),
                      isolated_slots=n, head_up_ppm=ceil(10**6*h),
                      tail_up_ppm=ceil(10**6*t), total_up_ppm=ceil(10**6*(h+t)), **checks)
                 for l, u, v, n, h, t, checks in rows]
    }


U = 1 - EPS
SMALL = Q(1, 100)
LOCAL = Q(2, 5)
RINGS = [
    (CORE, Q(7, 25), Q(21, 50)),
    (Q(7, 25), Q(8, 25), Q(1, 3)),
    (Q(8, 25), Q(9, 25), Q(1, 4)),
    (Q(9, 25), Q(39, 100), Q(1, 8)),
]


def ordinary(r, w):
    return 3*(3*r+2*w)/8


def bernstein(fn, left, right):
    """Change from four point values to the cubic Bernstein basis."""
    values = [fn(left+(right-left)*i/3) for i in range(4)]
    a, b, c, d = values
    m, n = 27*b-8*a-d, 27*c-a-8*d
    coeff = [a, (2*m-n)/18, (2*n-m)/18, d]
    assert min(coeff) > 0
    # The expressions below are polynomials of degree at most three.
    # Four distinct zeroes of the difference verify the identity exactly.
    for i in range(4):
        t = Q(i, 3)
        actual = sum(k*l for k, l in zip(coeff, [
            (1-t)**3, 3*t*(1-t)**2, 3*t*t*(1-t), t**3]))
        assert actual == values[i]
    return {"depth": [str(left), str(right)], "coefficients": list(map(str, coeff))}


def linear_strips():
    def den(v):
        return (1-2*v)*(1-4*v)

    rows = [
        ("core_shallow", Q(0), TINY,
         lambda v: 4*den(v)*(U*(1-6*v)-NU*ordinary(R, CORE))
                   -3*CORE*(3-4*v)*(1-6*v)),
        ("matched_intercept", TINY, CROSS,
         lambda v: (1-2*v)*(U*(1-6*v)-NU*9*R/8) - 3*R*(1-6*v)/4),
        ("matched_ratio", TINY, CROSS,
         lambda v: (1-6*v)*(4*den(v)-3*v*(3-4*v))-3*NU*v*den(v)),
        ("matched_absolute", CROSS, SWITCH,
         lambda v: (1-2*v)*(U*v-NU*R/2)-3*R*v/4),
        ("matched_ratio_absolute", CROSS, SWITCH,
         lambda v: 4*den(v)-3*v*(3-4*v)),
        ("matched_count_interpolation", SWITCH, Q(1, 4),
         lambda v: (2-A*v)*(U*v-NU*R/2)-A*CORE*v),
        ("fixed_modulus", Q(1, 4), Q(1, 2),
         lambda v: (U-A*CORE)*v-NU*R/2),
        ("local_fixed_modulus", SWITCH, Q(1, 2),
         lambda v: (U-A*LOCAL)*v-NU*SMALL/2),
    ]
    return {name: bernstein(fn, lo, hi) for name, lo, hi, fn in rows}


def verify_positive(conditions):
    assert all(value > 0 for value in conditions.values()), conditions
    return {name: str(value) for name, value in conditions.items()}


def core_checks(r, w):
    k = ordinary(r, w)
    z = r/(2*(k+3*r))
    assert 0 < z < Q(1, 7) and k/(1-6*z) == r/(2*z) == k+3*r
    return verify_positive({
        "gram_jutila": 2*U-4*w-NU*(k+3*r),
        "gram_huxley": 2*U-2*A*w-5*NU*r/2,
        "gram_total": 1-2*w-NU*r/2,
        "linear_total": Q(1, 2)-w-NU*r/2,
        "proper_powers": Q(1, 2)-r/2,
        "core_replacement": 1-3*w/2-NU*r/2,
    })


def shell_checks():
    rows = []
    assert RINGS[0][0] == CORE
    assert all(x[1] == y[0] for x, y in zip(RINGS, RINGS[1:]))
    for a, b, lam in RINGS:
        assert a < b <= LOCAL and 0 < lam < Q(1, 2)
        k = ordinary(R, b)
        margins = verify_positive({
            "fixed_shallow": U-2*b-lam*(k+3*R),
            "fixed_bulk": U-A*b-5*lam*R/2,
            "fixed_total": Q(1, 2)-b-lam*R/2,
            "gram_shallow": 2*U-4*b-2*lam*(k+3*R),
            "gram_bulk": 2*U-2*A*b-5*lam*R,
            "gram_total": 1-2*b-lam*R,
            "regular_fourth_saving_surplus": a-(1-2*lam)*R-R,
            "mixed_saving_surplus": 2*a-(2-lam)*R-R,
            "pointwise_replacement": 1-(a+b)/2-lam*R/2,
            "integrated_replacement": 2-3*b-lam*R,
        })
        rows.append(dict(lower=str(a), upper=str(b), gap_power=str(lam), margins=margins))
    return rows


def result():
    w2 = RINGS[-1][1]
    k = ordinary(SMALL, LOCAL)
    a = Q(1, 8)
    v = TINY
    low_density = Q(3, 4)*(3*a/((1-2*v)*(1-4*v)) + 2*(LOCAL-a)/(1-4*v))
    low_linear = 9*a/(4*(1-2*v)*(1-4*v))
    wsmall = Q(8, 25)
    small_slack = verify_positive({
        "unweighted_shallow": U-9*wsmall/(4*(1-2*v)*(1-4*v))-NU*ordinary(SMALL, wsmall)/(1-6*v),
        "linear_above_switch": U-A*wsmall-NU*SMALL/(2*SWITCH),
        "completion": wsmall-3*SMALL/2,
        "minor_arc_saving_surplus": wsmall-SMALL-R,
    })
    count = Q(1, 500)  # bound for the small-depth list including a divisor loss
    return dict(global_exponent=str(1-R), global_saving=str(R),
                rectangle=rectangle(), inner_core=core_checks(R, CORE),
                annuli=shell_checks(), linear_strips=linear_strips(),
                small_conductor=core_checks(SMALL, LOCAL),
                small_global_core=core_checks(SMALL, wsmall), small_global_checks=small_slack,
                checks=verify_positive({
                    "old_rectangle_improvement": Q(21, 4)-M,
                    "sub_five_sixths": Q(5, 6)-(1-R),
                    "stronger_than_17_21": Q(17, 21)-(1-R),
                    "outer": w2-2*R,
                    "real_completion": w2-3*R/2,
                    "local_completion": LOCAL-3*SMALL/2,
                    "small_low_pair": U-low_density-MU*k/(1-6*v),
                    "small_low_linear": U-low_linear-NU*k/(1-6*v),
                    "shallow_list": count-4*LOCAL*TINY,
                    "localized_progression": Q(1, 16)-count-SMALL,
                    "localized_endpoint": Q(3, 5)-count-SMALL,
                    "shallow_high_pair": Q(1, 32)-2*count-NU*SMALL/2,
                    "disjoint_arcs": 1-2*LOCAL,
                    "pintz_width": Q(4, 9)-LOCAL,
                    "local_example": min(SMALL, (Q(13, 20)-Q(3, 5))/2)-Q(1, 125),
                }), bins=dict(small_max=str(SMALL), medium_max=str(R),
                              outer_scale=str(w2), small_local_core=str(LOCAL), small_global_core=str(wsmall),
                              medium_core=str(CORE)),
                short_interval=dict(theta_lower="3/5", saving_cap=str(SMALL),
                                    example_theta="13/20", example_d="1/125",
                                    example_exponent=str(Q(13, 20)-Q(1, 125))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare all stored rational results")
    args = parser.parse_args()
    proof = result()
    if args.verify:
        if json.loads(FILE.read_text()) != proof:
            raise SystemExit("results.json differs from the regenerated certificate")
        print("Verified 7 rectangle cases, 8 Bernstein strips, 4 annuli and the global and local conductor schedules.")
    else:
        FILE.write_text(json.dumps(proof, indent=2)+"\n")


if __name__ == "__main__":
    main()
