#!/usr/bin/env python3
"""Track H. Run with python3 -B explicit_bounds.py [--check].

Decimal intervals certify the reported inequalities. NumPy selects candidates
only. All output paths are relative to this file.
"""
import argparse
import json
import math
from decimal import Decimal as Dec, getcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np


getcontext().prec = 42
TARGET = Path(__file__).with_name("results.json")


class I:
    """Closed decimal interval. Operations expand round-to-nearest by one ulp."""

    __slots__ = ("lo", "hi")

    def __init__(self, x, hi=None):
        if isinstance(x, I):
            self.lo, self.hi = x.lo, x.hi
        elif isinstance(x, Fraction):
            v = Dec(x.numerator) / Dec(x.denominator)
            self.lo, self.hi = v.next_minus(), v.next_plus()
        else:
            if isinstance(x, float) or isinstance(hi, float):
                raise TypeError("use exact inputs for certificates")
            self.lo, self.hi = Dec(x), Dec(x if hi is None else hi)
        if self.lo > self.hi:
            raise ValueError("empty interval")

    @staticmethod
    def out(lo, hi):
        return I(lo.next_minus(), hi.next_plus())

    def __add__(self, other):
        other = I(other)
        return I.out(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return I(other) - self

    def __mul__(self, other):
        other = I(other)
        ends = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I.out(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = I(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError
        return self * I.out(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return I(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("nonnegative integer powers only")
        if n == 0:
            return I(1)
        # Multiplications only; no assumptions on the rounding of pow().
        half = self ** (n // 2)
        square = half * half
        return square if n % 2 == 0 else square * self

    def log(self):
        return I.out(self.lo.ln(), self.hi.ln())

    def exp(self):
        return I.out(self.lo.exp(), self.hi.exp())

    def sqrt(self):
        return I.out(self.lo.sqrt(), self.hi.sqrt())

    def bounds(self, places=12):
        from decimal import ROUND_CEILING, ROUND_FLOOR
        unit = Dec(1).scaleb(-places)
        return [str(self.lo.quantize(unit, rounding=ROUND_FLOOR)),
                str(self.hi.quantize(unit, rounding=ROUND_CEILING))]


def imin(a, b):
    a, b = I(a), I(b)
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def imax(a, b):
    a, b = I(a), I(b)
    return I(max(a.lo, b.lo), max(a.hi, b.hi))


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


@lru_cache(maxsize=None)
def log_derivative_bound(sigma):
    """Euler product through 32, followed by an integral over all integers."""
    sig = I(sigma)
    total = I(0)
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        n = p
        while n <= 32:
            total += I(p).log() * (-sig * I(n).log()).exp()
            n *= p
    return total + ((1-sig)*I(32).log()).exp() * (I(64).log()/(sig-1) + 1/(sig-1)**2)


def h1_parameters(den, ratio, sigma):
    r, h, sig = 1/I(den), I(ratio), I(sigma)
    L = I(4*10**18).log()
    pi_lo, pi_hi = I("3.14"), I(Fraction(22, 7))
    x0, x1 = 1/I(8)-4*r, 3/I(4)+4*r
    span = x1-x0
    vmax = (x1/x0).log()/2
    b = I("0.5") + x1/(2*r)
    hmin = h - 1/I(2*10**9)
    Q = b*h + 2*pi_hi*x1/hmin
    scale = sig-I("0.5")
    D = scale + 1/(4*scale)
    local = D*(1/sig + 1/(sig-1) + 1 + log_derivative_bound(sigma) - pi_lo.log()/2)
    base = D/4 + (local+D*(Q+5*h).log()/2)/L
    step = D*I(2).log()/(2*L)
    bins = 3*base**2 + 6*(base**2+4*base*step+6*step**2)
    sampling = 4*pi_hi*span*(1+1/b)**2*(2+vmax**2+(vmax+1/b)**2)
    zero = (sampling*bins).sqrt()
    sup = zero*Q.sqrt() + I("0.0001")
    tail = 20*(-L/8).exp()/hmin.sqrt()
    gap = (1-tail)/4 - 12*h**2/pi_lo**2 - 4*L**2*(-L/2).exp()
    norm = (I("1.0001").sqrt()+(I("1.5")*span).sqrt())**2
    require(gap.lo > 0 and b.lo > 2, "rational arc gap")
    block = norm*sup**2/gap**2
    return {"Euler_log_derivative_upper":log_derivative_bound(sigma),
            "zero_count_intercept":local, "zero_count_log_slope":D/2,
            "zero_bin_base":base, "zero_bin_step":step,
            "Mellin_sampling":sampling, "zero_density_weighted":bins,
            "Mellin_zero_coefficient":zero, "qB_coefficient":Q,
            "arc_sup_coefficient":sup, "singular_tail_fraction":tail,
            "exception_gap":gap, "L2_sum_coefficient":norm, "block":block,
            "global":block*(2+I(2).sqrt())}


def h1():
    pi_upper = Fraction(22, 7)
    Y = 4 * 10**18
    L = I(Y).log()
    block = 256 * 8 * 340**2
    dyadic = 2 + I(2).sqrt()
    tau_constant = I(1)
    for p in (2,3,5,7,11,13):
        tau_constant /= (1-(-I(p).log()/4).exp())**2
    tests = {
        "smooth_weight": 1 / (2 * Fraction(1, 64)) == 32 and 2 / Fraction(1, 64) == 128,
        "log_support": I(4).log().hi < Dec("1.4"),
        "Plancherel": 2 * pi_upper * Fraction(25, 4) < 40,
        "Sobolev": (Fraction(34, 33) ** 2) < Fraction(9, 8),
        "zero_count_log": (8 + I(68).log()).hi < L.lo / 2,
        "weighted_zero_bins": 3 + 6 * (1 + Fraction(4, 40) + Fraction(6, 40**2)) < 17,
        "zero_sum": 90 * 17 < 40**2,
        "qB_and_zero_count": Fraction(37, 8) + 7 * 9 < 68,
        "floor_T": Y >= 72**2,
        "supremum": (40 * I(68).sqrt() + 2).hi < 340,
        "singular_local": Fraction(5, 4) ** 8 < 7 and Fraction(5, 4) ** 3 < 2,
        "singular_product": (2 * (5 / (2 * I(3).sqrt())).exp()).hi < 10,
        "singular_tail": 120**8 < Y,
        "absolute_divisor_tail": (5*(1+I(2).sqrt())).hi < 13,
        "divisor_bound": tau_constant.hi < 10**6,
        "prime_power_count": (I(40) / 6).exp().lo > (40 / I(2).log()).hi,
        "prime_power_weight": 128 * 40**2 < I(20).exp().lo,
        "imprimitive": 32 + 4 * 40**2 < (40 * I(20).exp()).lo,
        "dyadic_total": (block * dyadic).hi < 810000000,
        "optimized_arc_residual": ((32+4*L**2)/L*(-L/2).exp()+2*(-L/4).exp()).hi < Dec("0.0001"),
        "optimized_psi_norm": (L**2*(-L/2).exp()/24).hi < Dec("0.0001"),
    }
    for label, passed in tests.items():
        require(passed, label)
    widths = (64,96,128,160,180,192,224)
    ratios = (Fraction(1,8),Fraction(3,20),Fraction(1,6),Fraction(9,50),Fraction(1,5))
    lines = (Fraction(3,2),Fraction(8,5),Fraction(13,8),Fraction(7,4),Fraction(2))
    trials = [(h1_parameters(w,h,s),w,h,s) for w in widths for h in ratios for s in lines]
    trials.sort(key=lambda row: row[0]["global"].hi)
    best, den, ratio, sigma = trials[0]
    require(best["global"].hi < 2183995, "optimized H1")
    require(all(best["global"].hi < row[0]["global"].lo for row in trials[1:]), "grid minimum")
    return {"C0": 2183995, "C0_rounded":2200000, "X_min": 4, "analytic_block_min": Y,
            "weight_norms": {"L1_w_prime":2, "max_w_prime_upper":str(Fraction(den,2)),
                             "L1_w_double_prime_upper":2*den},
            "dyadic_factor":dyadic.bounds(), "elementary_baseline_block":block,
            "absolute_divisor_tail_coefficient":13, "tau_quarter_power_constant_upper":tau_constant.bounds(6)[1],
            "elementary_baseline_global":(block*dyadic).bounds(),
            "parameter_search":{"trials":len(trials), "width_denominators":list(widths),
                                "T_over_sqrt_Y":[str(x) for x in ratios], "sigma":[str(x) for x in lines]},
            "best":{"r":str(Fraction(1,den)), "T_over_sqrt_Y":str(ratio), "sigma":str(sigma),
                    **{k:v.bounds(12) for k,v in best.items()}},
            "checks": tests}


@lru_cache(maxsize=1)
def gamma_exp():
    n = 4096
    partial = sum((1 / I(k) for k in range(1, n + 1)), I(0))
    lower = partial - I(n).log() - 1 / I(2 * n)
    # First two Euler--Maclaurin corrections to the harmonic sum.
    return I(lower.lo, (lower + 1 / I(12 * n * n)).hi).exp()


def journal_audit():
    g, loss, eps = gamma_exp(), I("0.001"), 1 / I(5235)
    c1, c2, cbar = 113, 114, I("0.363084")
    s, level = 4 - 8 * loss, I("0.5") - loss
    main = 16 * g * (s - 1).log() / s
    lower_loss = -24 * eps * c2 * (8 * loss - 2).exp() / s
    pair_main = -I("1.00005") * g / level * (I(6).log() + ((3 - 8 * loss) / (3 - 18 * loss)).log())
    pair_loss = -4 * I("1.00005") * (8 / I(3)).log() * eps * c1
    switch_main = -g / level * cbar
    switch_loss = -I("1.5") * eps * c1 * cbar
    terms = dict(T5_main=main, T5_sieve=lower_loss, T6_main=pair_main,
                 T6_sieve=pair_loss, T7_main=switch_main, T7_sieve=switch_loss)
    L = I(14).exp()
    lo, hi = Dec("13.8"), Dec(14)
    # The initial endpoints and every updated endpoint have proved signs.
    def slack(t):
        return loss * t.exp() - 11 * t - 1000
    require(slack(I(lo)).hi < 0 < slack(I(hi)).lo, "root bracket")
    for _ in range(64):
        mid = (lo + hi) / 2
        sign = slack(I(mid))
        if sign.hi < 0:
            lo = mid
        elif sign.lo > 0:
            hi = mid
        else:
            break
    combined = sum(terms.values(), I(0))
    return {"publication_loglog_threshold": 14,
            "parameters": {"u": 1000, "level_loss": "0.001", "A": 10,
                           "epsilon_majorant": "1/5235", "C1": c1, "C2": c2,
                           "partition_step": "1e-20", "switch_integral_majorant": "0.363084"},
            "log_N_at_14": L.bounds(), "log10_N_at_14": (L / I(10).log()).bounds(),
            "normalized_signed_terms_using_majorants": {k: v.bounds(8) for k, v in terms.items()},
            "six_term_sum": combined.bounds(8),
            "range_condition_slack_at_14": slack(I(14)).bounds(),
            "range_condition_root_loglog": I(lo, hi).bounds(),
            "normalization": "common U_N * N/(log N)^2; signed costs already include Chen weights"}


# Fixed choices of the elementary pre-sieve and distribution exponent.
# B (the exponent in the actual sieve level), a, b and rho can be continuous.
ELLS = tuple(range(19, 31))
KAPPAS = (Fraction(7, 2), Fraction(15, 4), Fraction(4), Fraction(17, 4), Fraction(9, 2))
KS = (9, 10, 11)
BETA = Fraction(1, 3)
A_MIN, A_MAX = Fraction(9, 100), Fraction(1, 8)
COST = I("1.0012")
SMALL = I("1e-8")


def epsilon(ell):
    v = I(ell)
    return ((4 * v + 6) / (24 * (v / 2).exp()) + 3 / (v.exp() - 2)).exp() - 1


@lru_cache(maxsize=None)
def penalty(ell):
    ep = epsilon(ell)
    require(ep.hi < Dec("0.0005"), "linear sieve table range")
    # BJS v6, Table 1, 1/2000 row. 2 exp(gamma)>3.5.
    return 110 * ep / I("3.5")


def pre_sieve_power(lam, ell, kappa):
    mass = I(ell).log() + I("0.27") + 1 / I(2 * ell**2)
    return I(kappa) * (I(kappa) * lam / (I(1).exp() * mass)).log()


def level(lam, ell, kappa, K):
    B = K + I(kappa) * ell + 2 * ell / lam
    return B, I("0.5") - B * lam / lam.exp()


def f_lower(s):
    s = imin(s, I("4.5"))
    return (s - 1).log() / s


def F_upper(s):
    s = imin(s, I("3.6"))
    return (1 + imax(0, s - 3)**2 / 4) / s


def F_integral(a, b, theta, left=None):
    """Exact integral of U((theta-t)/a) dt/t, with U capped at 3.6."""
    left = a if left is None else left
    start = imin(b, imax(left, theta - I("3.6") * a))
    stop = imin(b, imax(start, theta - 3 * a))
    cap = F_upper(I("3.6")) * (start / left).log()
    base = a / theta * ((b / start).log() + ((theta - start) / (theta - b)).log())
    c = theta - 3 * a
    extra = (c**2 / theta * (stop / start).log()
             + 9 * a**2 / theta * ((theta - start) / (theta - stop)).log()
             - (stop - start)) / (4 * a)
    return cap + base + extra


def switch_density(t, b):
    return imax(0, ((1 - t - b) / b).log()) / (t * (1 - t))


@lru_cache(maxsize=None)
def c_integral(a, b, cells=384):
    """Composite midpoint with a uniform, proved second-derivative bound."""
    start, stop = I(a), I(1 - 2 * b)
    if a >= 1 - 2 * b:
        return I(0)
    width = (stop - start) / cells
    terms = (switch_density(start + (I(i) + I("0.5")) * width, I(b)) for i in range(cells))
    estimate = width * sum(terms, I(0))
    err = 5000 * (stop - start)**3 / (24 * cells**2)
    return I((estimate - err).lo, (estimate + err).hi)


def finite_errors(lam, a, K):
    L = lam.exp()
    return 200 / L**2 + 10**9 * ((6 * lam - a * L / 8).exp()
                                  + ((6 - K) * lam).exp()) + I("1e-24")


def bracket(lam, a, b, ell, kappa, K, slope=0):
    """Certified flat or affine-weight witness. a,b and slope are rational."""
    thB, theta = level(lam, ell, kappa, K)
    power = pre_sieve_power(lam, ell, kappa)
    if (ell, kappa) == (24, Fraction(7, 2)) and lam is root():
        require(power.lo <= 5 <= power.hi, "exact gate agrees with its numerical enclosure")
        power = I(5)  # Direct substitution of (6) in (12).
    require(power.lo >= 5, "Bonferroni truncation power")
    require(theta.lo >= Dec("0.46") and (theta - I(b) - I(a)).lo > 0, "sieve ranges")
    require(A_MIN <= a <= A_MAX and BETA <= b <= Fraction(9, 25), "cutoff ranges")
    require(0 <= slope and slope * (3 * b - 1) <= 1, "three medium factors")
    rho_max = I("0.5") + I(slope) * (I((1-b)/2) - I(a))
    rho_min = I("0.5") + I(slope) * (I((1-b)/2) - I(b))
    require(rho_min.lo >= 0 and rho_max.hi <= 1, "weight range")
    d = penalty(ell)
    lower = f_lower(theta / I(a)) - d
    mass = F_integral(I(a), I(b), theta) + d * I(b / a).log()
    # For an affine weight we can integrate t*U((theta-t)/a) dt/t
    # using elementary antiderivatives, as below.
    medium = rho_max * mass
    if slope:
        start = imin(I(b), imax(I(a), theta - I("3.6") * I(a)))
        stop = imin(I(b), imax(start, theta - 3 * I(a)))
        s_hi, s_lo = (theta - start) / I(a), (theta - stop) / I(a)
        int_U_dt = (F_upper(I("3.6")) * (start - I(a))
                    + I(a) * ((theta - start) / (theta - I(b))).log()
                    + I(a) / 4 * ((s_hi**2-s_lo**2) / 2 - 6*(s_hi-s_lo)
                                  + 9*(s_hi/s_lo).log()))
        medium -= I(slope) * (int_U_dt + d*I(b-a) - I(a)*mass)
        medium += I("1e-27") * I(slope) * I(b-a)
    switching = COST / 2 * I(a) * (1 / theta + d / I(b)) * (c_integral(a, b) + SMALL)
    remainder = finite_errors(lam, I(a), K)
    return dict(B=thB, theta=theta, truncation_power=power, lower_sieve=lower,
                medium_prime_cost=medium, switching_cost=switching,
                total_error=remainder, margin=lower - medium - switching - remainder)


# Floating-point screening. The interval witness and exclusion use no NumPy.
def quick_scan(lam):
    L = math.exp(lam)
    a = np.linspace(float(A_MIN), float(A_MAX), 141)
    betas = (1/3, 0.34, 0.35, 0.36)
    u = (np.arange(256) + 0.5) / 256
    measures = {}
    for b in betas:
        t = a[:, None] + (b-a[:, None])*u
        end = 1-2*b
        v = a[:, None] + (end-a[:, None])*u
        c = (end-a) * np.mean(np.log((1-v-b)/b)/(v*(1-v)), axis=1)
        measures[b] = t, c
    best = (-float("inf"),)
    for ell in ELLS:
        d = float(penalty(ell).hi)
        # Larger kappa can always reproduce a smaller admissible level.
        kappas = [k for k in KAPPAS if pre_sieve_power(I(str(lam)), ell, k).lo >= 5]
        if not kappas:
            continue
        kap = min(kappas)
        for K in KS:
            B = K + float(kap)*ell + 2*ell/lam
            theta = 0.5-B*lam/L
            if theta < 0.46:
                continue
            s = np.minimum(theta/a, 4.5)
            lower = np.log(s-1)/s-d
            err = 200/L**2 + 1e9*(L**(6-K) + L**6*np.exp(-a*L/8)) + 1e-24
            for b in betas:
                t, c = measures[b]
                sq = np.minimum((theta-t)/a[:, None], 3.6)
                density = ((1 + np.maximum(0, sq-3)**2/4)/sq + d)/t
                # Includes nonconstant continuous pointwise-admissible weights.
                for slope in (0., 0.125, 0.5):
                    rho = 0.5 + slope * ((1-b)/2-t)
                    med = (b-a)*np.mean(rho*density, axis=1)
                    sw = 0.5006*a*(1/theta+d/b)*(c+1e-8)
                    margins = np.where(theta-b >= a, lower-med-sw-err, -np.inf)
                    ix = int(np.argmax(margins))
                    row = (float(margins[ix]), float(a[ix]), b, ell, kap, K, slope)
                    if row[0] > best[0]:
                        best = row
    return best


@lru_cache(maxsize=1)
def root():
    kappa = I(Fraction(7, 2))
    S = I(24).log() + I("0.27") + 1 / I(2*24**2)
    return I(1).exp() * S / kappa * (5 / kappa).exp()


def exclusion(lam):
    """Prove a uniform upper bound for the certificate at the left limit."""
    cells = 4096
    mesh = (A_MAX - A_MIN) / cells
    b = I(BETA)
    # Each value below is the midpoint approximation to a suffix integral
    # plus the verified enclosure for the remaining integral from A_MAX.
    suffix = [None] * (cells + 1)
    suffix[-1] = c_integral(A_MAX, BETA)
    for i in range(cells - 1, -1, -1):
        mid = A_MIN + (i + Fraction(1, 2))*mesh
        suffix[i] = suffix[i+1] + I(mesh)*switch_density(I(mid), b)
    midpoint_error = 5000 * I(A_MAX-A_MIN) * I(mesh)**2 / 24
    proof = []
    for ell in ELLS:
        feasible = []
        for k in KAPPAS:
            if (ell, k) == (24, Fraction(7, 2)):
                continue  # exact equality at lam and strict failure on its left
            power = pre_sieve_power(lam, ell, k)
            require(not (power.lo <= 5 <= power.hi), "separate the other parameter gates")
            if power.lo > 5:
                feasible.append(k)
        if not feasible:
            continue
        k = min(feasible)
        _, theta = level(lam, ell, k, min(KS))
        d = penalty(ell)
        stack = [(0, cells)]
        upper = Dec("-Infinity")
        accepted = 0
        while stack:
            l, r = stack.pop()
            al, ar = I(A_MIN + l*mesh), I(A_MIN + r*mesh)
            lower_sieve = f_lower(theta/al) - d
            medium_floor = (F_integral(al, b, theta, left=ar) + d*(b/ar).log())/2
            sw_floor = COST/2 * al*(1/theta+d/b)*(suffix[r]-midpoint_error+SMALL)
            margin = lower_sieve-medium_floor-sw_floor  # even grant zero total error
            if margin.hi < 0:
                upper = max(upper, margin.hi)
                accepted += 1
                continue
            if r-l == 1:
                raise ValueError(f"unresolved interval {ell=} {l=} {r=} {margin.hi=}")
            m = (l+r)//2
            stack.extend(((l, m), (m, r)))
        proof.append({"log_u":ell, "optimistic_kappa":str(k), "optimistic_K":min(KS),
                      "cover_intervals":accepted, "margin_upper":I(upper).bounds(12)[1]})
    return proof


def primes_below(n):
    mask = bytearray(b"\x01") * n
    mask[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n - 1) + 1):
        if mask[p]:
            mask[p*p::p] = bytes((n-1-p*p)//p + 1)
    return np.flatnonzero(np.frombuffer(mask, dtype=np.uint8))


def journal_qG(v):
    """Bordignon--Starichkova Lemma 3, evaluated at log X = v."""
    return (I("0.165") + I("12.683")/v + I("254.980")/v**2
            + I("2607.854")/v**3 + I("11605.056")/v**4
            + (-v/4).exp()*(I("1.314")*v + I("0.092")*v.log()
              + I("60.883") + (I("8.250")*v.log()+I("939.260"))/v)
            - I("237.934")*(-v/2).exp()/v)


def journal_finite():
    """Numerical enclosures of the 2024 assembly, with explicit majorants."""
    ceiling, scale = 20_000_000, 10**23
    primes = primes_below(ceiling)
    head = primes[primes >= 1000]
    head_lo = sum(scale // int(p)**2 for p in head)
    sum_squares = I(head_lo) / scale + I(0, len(head)) / scale
    sum_squares += I(0, (I("2.51012") / (ceiling*I(ceiling).log())).hi)
    epsilon1000 = (I("1.131e-7") + (1000/I(998)+I("0.501"))*sum_squares).exp()-1
    require(epsilon1000.hi < (1/I(5235)).lo, "journal epsilon(1000)")
    mers = (sum((1/I(int(p)) for p in primes[primes <= 10000]), I(0))
            - I(10000).log().log() + 1/(2*I(10000).log()**2))
    require(mers.hi < Dec("0.27"), "Mertens constant")

    g, L, eps = gamma_exp(), I(14).exp(), 1/I(5235)
    delta, c1, c2 = I("0.001"), 113, 114
    s, level, k = 4-8*delta, I("0.5")-delta, 8*(1/I(6)-delta)
    h, v = I("1e-20"), L/3
    lminus = 1-I("0.62")*L*(-L/16).exp()
    lplus = 1+I("0.62")*L*(-L/16).exp()
    invtw, cG = I(0, 4), I(0, 1)
    logw = L/8
    qN, qw, q2w = [journal_qG(v) for v in (L,logw,logw+I(2).log())]
    require(all(v.lo > Dec("0.15") and v.hi < 1 for v in (qN,qw,q2w)), "qG at all three arguments")
    cg_exact = I("0.608")*(I("0.02")+qN) + I("0.85")*(-L/2).exp()/L.log()
    require(cg_exact.lo > 0 and cg_exact.hi < 1 and 2*g.hi < 4, "journal normalizations")
    log_Dstar = L/2 - 11*L.log()
    log_Dsmall = (logw/2-(2*I(2).log()*qw*logw).log())/3
    for v in (log_Dstar, log_Dsmall):
        require(v.lo > 100 and (1+I("1.333")/v+I("2.44")*(-v/2).exp()/v).hi < 2, "Mphi")
    lower0 = (2*g*(s-1).log()-3*eps*c2*(8*delta-2).exp())/s
    pair0 = g/4*(I(6).log()+((3-8*delta)/(3-18*delta)).log())/level
    ln83 = (8/I(3)).log()
    T5 = 8*lminus*lower0 - invtw*cG/(lminus*L**8)
    l1 = (I("1.00005")*lplus/(1-(-L/8).exp())
          *(pair0 + g/4*512/(k*L**2) + (ln83+64/L**2)*eps*c1))
    l2 = cG/8*(I("0.50007")+1/L)*invtw
    l3 = lplus*(2*g/k+eps*c1)*cG
    T6 = -4*(l1+l2/L**7+l3/L**9)
    # log(y)*(li(y)+sqrt(y)*log(y)/(8*pi))/y for log(y)=v.
    li_factor = I((1+1/v-1/v**2).lo, (1+1/v+18/v**2).hi)
    logstep = (1+h).log()
    triple_volume = (I("0.363084")+36/L**2
                     +(ln83+64/L**2)*(logstep/2/(v**2-(logstep/2)**2)+27/L**2))
    T7main = (-(1+I("0.06")*L*(-L/6).exp())*(2*g/level+3*eps*c1)
              *(1+h)*li_factor*triple_volume/2)
    mbar_upper = 4*(2/I(2).log()+100*L**12*(-L/48).exp())
    require(mbar_upper.hi < 40, "switched bilinear prefactor")
    T7rem = (-invtw*(1+h)/(2*logstep*L**6)
             *(I("0.053")*I(0,40)/(1+h).sqrt()+I("0.08")*(-L/8).exp()*L**11))
    combinatorial = I(0, (20*L**2*(-L/8).exp()).hi)
    require(combinatorial.hi < Dec("1e-100"), "unit and repeated-factor errors")
    c_original = c_integral(Fraction(1,8), BETA, cells=8192)
    require(c_original.hi < Dec("0.363084"), "published switching integral")
    total = T5+T6+T7main+T7rem-combinatorial
    require(total.lo > Dec("0.004"), "published coefficient")
    return {"epsilon1000":epsilon1000.bounds(12), "prime_tail_cutoff":ceiling,
            "integer_scale":str(scale), "Mertens_constant_upper":mers.bounds(6)[1],
            "switch_integral":c_original.bounds(10), "bilinear_prefactor_upper":mbar_upper.bounds(8)[1],
            "qG_at_N_w_2w":[v.bounds(8) for v in (qN,qw,q2w)],
            "cG_at_N":cg_exact.bounds(8),
            "T5":T5.bounds(9), "minus_half_T6":T6.bounds(9),
            "minus_half_T7_main":T7main.bounds(9),
            "half_bilinear_remainder_upper":I(-T7rem.lo).bounds(20)[1],
            "li_factor":li_factor.bounds(12),
            "unit_squares_and_Lemma9_cost_upper":"1e-100",
            "normalized_lower_bound_expression_at_majorants":total.bounds(9)}


def certified_parameters():
    lam = root()
    maximum_penalty = max(penalty(ell).hi for ell in ELLS)
    a, b = I(A_MIN), I(Fraction(9, 25))
    sup_Ib = ((1-I(BETA)-a)/a).log()/(1-b)
    d = I(maximum_penalty)
    # Uniform estimates for the b derivative, the continuous weight
    # dominance, the quadratures and the prime-measure errors in the proof.
    check = {
        "gamma_normalization": gamma_exp().lo > Dec("1.75") and gamma_exp().hi < 2,
        "penalty_less_than_one_percent": d.hi < Dec("0.01"),
        "beta_derivative": (COST*((1+I("1.5")*d)*sup_Ib+I("1.5")*d*(1+SMALL))).hi < 3,
        "weight_transport": (((1-2*b)/I(A_MAX)).log()/5
                             - I("1.1")*(2*b/(1-b)).log()).lo > 0,
        "switch_integral_less_than_one": c_integral(A_MIN,BETA).hi < 1,
        "switch_second_derivative": (2/a**3 + 2/(1-b)**3
             + 6*(1/a**2 + 1/(1-b)**2) + 9*(1/a + 1/(1-b))).hi < 5000,
        "uniform_prime_measure": ((4*4500+6)/(24*I(2250).exp())).hi < Dec("1e-30"),
        "rectangle_count": (I("0.27")/I("1.00001").log()+1/I(50000)).hi < 200000,
        "upper_prime_count": (1+I("1.5")/(I(50000)/3)).hi < Dec("1.001"),
        "enlarged_volume_factor": (I("1.001")*I("1.00001")*(1+I("1e-28"))).hi < COST.lo,
        "endpoint_volume_error": (14*I("1.00001").log()/50000).hi < Dec("3e-9"),
        "truncation_and_modulus_costs": 120 < 200 and 8*10**8 + 240 + 16 < 10**9,
        "flat_beta_upper": (I("1.1")*I(4).log()).hi < 2,
        "base_domain": lam.exp().lo > 50000,
    }
    for label, passed in check.items():
        require(passed, label)
    flat = bracket(lam, Fraction(401,4000), BETA, 24, Fraction(7,2), 9)
    variable = bracket(lam, Fraction(1,10), Fraction(167,500), 24, Fraction(7,2), 9,
                       slope=Fraction(1,1000))
    require(flat["margin"].lo > 0 and variable["margin"].lo > 0, "uniform Chen witnesses")
    return {"hypothesis":"Dirichlet GRH including RH",
            "minimum_scope":"certificate (20), a in [0.09,0.125], b in [1/3,0.36], continuous rho with fixed half switch, explicit auxiliary lists",
            "global_minimum_over_other_switching_identities":None,
            "loglog_threshold":lam.bounds(), "log_threshold":lam.exp().bounds(6),
            "log10_threshold":(lam.exp()/I(10).log()).bounds(6),
            "safe_rounded_loglog_threshold":"11.177135",
            "small_prime_parameters":{"log_u":24,"kappa":"7/2","K":9,
                "S_ell":(I(24).log()+I("0.27")+1/I(2*24**2)).bounds(),
                "epsilon_ell":epsilon(24).bounds(), "linear_sieve_penalty":penalty(24).bounds()},
            "range_checks":check,
            "flat_witness":{"a":"401/4000","b":"1/3","slope":0,
                            **{k:v.bounds(12) for k,v in flat.items()}},
            "nonconstant_witness":{"a":"1/10","b":"167/500","slope":"1/1000",
                                   **{k:v.bounds(12) for k,v in variable.items()}},
            "optimistic_exclusion_cover_at_left_limit":exclusion(lam)}


def discovery_result(row):
    if len(row) == 1:
        return {"candidate":None}
    margin, a, b, ell, kappa, K, slope = row
    return {"margin_approx":margin, "a":a, "b":b, "log_u":ell,
            "kappa":str(kappa), "K":K, "slope":slope}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="recompute and compare, without writing")
    mode.add_argument("--scan", metavar="LOGLOG", type=float, help="numerical candidate search at one starting value")
    mode.add_argument("--optimize", action="store_true", help="bisect the starting value using the exploratory search")
    args = parser.parse_args()
    if args.scan is not None:
        if not math.log(50000) <= args.scan <= 16:
            parser.error("the exploratory scan accepts log(50000) <= LOGLOG <= 16")
        print(json.dumps(discovery_result(quick_scan(args.scan)), indent=2))
        return
    if args.optimize:
        left, right = math.log(50000), 12.5
        for _ in range(26):
            mid = (left+right)/2
            if quick_scan(mid)[0] > 0:
                right = mid
            else:
                left = mid
        print(json.dumps({"exploratory_bracket":[left,right],
                          **discovery_result(quick_scan(right))}, indent=2))
        return
    journal = journal_audit()
    journal["finite_budget"] = journal_finite()
    result = {"arithmetic":"42-digit Decimal closed intervals; NumPy float search excluded from certificates",
              "H1":h1(), "H2_published_audit":journal, "H2":certified_parameters()}
    payload = json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False) + "\n"
    if args.check:
        require(TARGET.read_bytes() == payload.encode("utf-8"), "stored certificate differs")
        print("All certificates verified; results.json is reproducible.")
    else:
        TARGET.write_bytes(payload.encode("utf-8"))
        print("Certified H1, the journal audit, and both H2 witnesses.")


if __name__ == "__main__":
    main()
