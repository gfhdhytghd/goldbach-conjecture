"""Recompute the AI1 certificates using rational arithmetic only."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, floor, isqrt
from pathlib import Path

FILE = Path(__file__).with_name("results.json")
GRID = 10**15
M = Q(21, 4)
B = Q(327777, 100000)
U = B - Q(1, 200000)
A = Q(12, 5)
TINY, Z, SWITCH, LINE = Q(1, 1000), Q(4, 45), Q(49, 500), Q(4, 33)
EPS = Q(1, 10**6)
MU, NU = Q(1, 2) + EPS, 1 + EPS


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
               (Q(9, 100), Q(11, 50), Q(4, 25)))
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
        (Q(2, 5), Q(11, 25), Q(253, 200), Q(18, 25), Q(59, 50), 1),
        (Q(11, 25), Q(3, 5), Q(641, 500), Q(73, 100), Q(23, 25), 2),
        (Q(3, 5), None, Q(67, 50), Q(19, 25), Q(351, 500), 2)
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
    assert all(h+t < Q(99, 100) for _, _, _, _, h, t, _ in rows)
    return {
        "M": str(M), "small_first_coefficient_up": str(first_constant),
        "small_first_margin": "lambda1/2", "log_repulsion_multiplier": "27/25",
        "rows": [dict(lower=str(l), upper=str(u) if u else None, cutoff=str(v),
                      isolated_slots=n, head_up_ppm=ceil(10**6*h),
                      tail_up_ppm=ceil(10**6*t), total_up_ppm=ceil(10**6*(h+t)), **checks)
                 for l, u, v, n, h, t, checks in rows]
    }


def maynard_check():
    """The non-integral row L=s for a .002 subdivision at M=7."""
    def b1(v):
        t = 1-decay(Q(33, 50)*v)
        return t*t/(v*v+Q(1, 4))

    def c1(v):
        t = decay(Q(33, 25)*v)
        return (1-t)/(6*v)+(Q(33, 25)*v-1+t)/(2*v*v)+EPS

    def b2(v):
        terms = [decay(v*c).inverse() for c in map(Q, ["3.246", "2.826", "1.240", "1.128"])]
        return ((terms[0]+terms[1])/Q(".210")+(terms[2]+terms[3])/Q(".056")).inverse()

    lo, hi, cut, rep = map(Q, [".398", ".400", "1.29", "2.10"])
    ratio = decay(7*cut)*c1(cut)/(b1(cut)*b2(cut))
    vp = decay(7*rep)/b1(rep)
    value = (Q("11.93")-b2(hi))*ratio + decay(7*lo) + vp*(c1(lo)-b1(lo))
    assert value.lo > Q("2.10") and (vp*b1(lo)).hi < Q(1, 10**6)
    return dict(M=7, bin=["199/500", "2/5"], corrected_rhs_lower_ppm=floor(10**6*value.lo),
                removed_mass_upper=str((vp*b1(lo)).hi))


def bernstein(fn, left, right):
    """Coefficients of the actual cubic on the full closed interval."""
    f0, f1, f2, f3 = [fn(left+(right-left)*i/3) for i in range(4)]
    u, v = 27*f1-8*f0-f3, 27*f2-f0-8*f3
    coeff = [f0, (2*u-v)/18, (2*v-u)/18, f3]
    assert min(coeff) > 0
    for t in (Q(1, 7), Q(3, 8), Q(9, 11)):
        assert fn(left+(right-left)*t) == (
            coeff[0]*(1-t)**3 + 3*coeff[1]*t*(1-t)**2
            + 3*coeff[2]*t*t*(1-t) + coeff[3]*t**3)
    return dict(lo=str(left), hi=str(right), bernstein=list(map(str, coeff)))


def schedule():
    def den(v):
        return (1-2*v)*(1-4*v)

    def relative(budget, count_scale, charge):
        return lambda v: (4*den(v)*(budget*(1-6*v)-charge)
                          -3*count_scale*(3-4*v)*(1-6*v))

    rows = {
        "shallow_regular": (0, TINY, relative(U, 1, MU*Q(21, 16))),
        "shallow_soft": (0, TINY, relative(U, 1, Q(3, 16))),
        "shallow_linear_small_ratio": (0, TINY, relative(U, Q(11, 20), NU*Q(39, 40))),
        "shallow_linear_large_ratio": (0, TINY, relative(U+1, 1, NU*Q(21, 16))),
        "regular_repulsion": (TINY, Z, relative(U, Q(1, 2), MU*Q(21, 16))),
        "regular_page": (Z, SWITCH, lambda v: 4*den(v)*(U*v-MU/4)-3*v*(3-4*v)/2),
        "regular_jutila": (SWITCH, Q(1, 5), lambda v: (U-2)*v-MU/4),
        "regular_huxley": (Q(1, 5), Q(1, 2), lambda v: (U-A)*v-MU/4),
        "linear_repulsion": (TINY, LINE, lambda v: (U-A/2)*(1-6*v)-NU*Q(9, 16)),
        "linear_ratio": (TINY, LINE, lambda v: (1-6*v)*(1-2*A*v)-NU*3*v/4),
        "linear_page": (LINE, Q(5, 24), lambda v: (U-A/2)*v-NU/4),
        "linear_common_divisor": (Q(5, 24), Q(1, 3), lambda v: (U-3*A/2)*v+Q(1, 2)-NU/4),
        "linear_fixed_modulus": (Q(1, 3), Q(1, 2), lambda v: (U-A)*v-NU/4)
    }
    assert U/2 > 1+NU/4 and A < U
    assert max(Q(5, 2)-B, Q(9, 2)-3*B/2) < -Q(1, 4)
    assert Q(5, 2)+Q(1, 4) < B and 1-Q(3, 4) > 0
    eta, w = Q(9, 59), 1/B
    assert eta < w/2 and M*eta < 1 and w < Q(2, 5)
    assert M*w/2 < 1 and 1-w/2 == Q(277777, 327777) and 1-w == Q(227777, 327777)
    assert 1-eta == Q(50, 59) < Q(17, 20) < Q(6, 7)
    assert 1-2*eta == Q(41, 59) > 1-w
    assert Q(1, 400) < (Q(7, 10)-Q(41, 59))/2
    same_price = Q(21, 16)/(1-6*Z)
    assert same_price == 1/(4*Z)
    full_half = 3*(3-4*Z)/(8*den(Z))
    assert full_half + MU*same_price < U
    assert Z < SWITCH < Q(1, 5) and LINE < Q(1, 7)
    small_theta = Q(1, 2)
    ordinary_k = lambda theta: Q(3, 8)*(2+3*theta)
    assert ordinary_k(small_theta) == Q(21, 16) and ordinary_k(1) == Q(15, 8)
    assert 3*(3*small_theta+2*(small_theta+Q(1, 20)))/8 == Q(39, 40)
    assert 3*(2*small_theta+small_theta)/8 == Q(9, 16)
    assert 2*A*Q(5, 24) == 1 and A*Q(1, 3) < 1
    assert max(Q(5, 2)-B, Q(9, 2)-3*B/2) < -NU/4
    return dict(B=str(B), certified_budget=str(U), global_exponent=str(1-eta),
                localized_threshold=str(1-2*eta), energy_slack=str(w/2-eta),
                rate_parameters=dict(width=str(w), saving=str(eta), M_eta=str(M*eta),
                                     open_global_exponent=str(1-w/2), open_local_threshold=str(1-w),
                                     local_example_theta="7/10", local_example_saving="1/400"),
                repulsion_parameters=dict(full_small_K="21/16", full_large_K="15/8",
                                          shallow_small_ratio_K="39/40", matched_K_intercept="9/16",
                                          matched_K_ratio_slope="3/4", meeting_depth=str(Z),
                                          meeting_price_per_gap_power=str(same_price),
                                          meeting_budget_including_tau=str(full_half+MU*same_price)),
                strip_polynomials={key: bernstein(f, Q(l), Q(r)) for key, (l, r, f) in rows.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare every regenerated certificate field")
    args = parser.parse_args()
    result = {"rectangle": rectangle(), "maynard_diagnostic": maynard_check(), "schedule": schedule()}
    if args.verify:
        if json.loads(FILE.read_text()) != result:
            raise SystemExit("results.json differs from the exact computation")
        print("Verified 6 rectangle cases, the Maynard diagnostic, 13 continuous strips and both transfers' rates.")
    else:
        FILE.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
