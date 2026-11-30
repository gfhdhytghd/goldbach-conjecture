"""AO5. Exact ledger, two endpoint projections, and a certified low-zero count.

No tables are trusted as zero data. Decimal strings below are disc centres.
All transcendental evaluations use outward-rounded rational interval bounds.
"""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, gcd, isqrt
from pathlib import Path


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def ceil(x):
    return -((-x.numerator) // x.denominator)


SCALE = 2**96


@dataclass(frozen=True)
class I:
    """Closed interval [lo,hi]/2^96, rounded out after every operation."""
    lo: int
    hi: int

    def __post_init__(self):
        require(self.lo <= self.hi, "reversed interval")

    def __add__(a, b):
        b = iv(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-iv(b))

    def __rsub__(a, b):
        return iv(b) + (-a)

    def __mul__(a, b):
        b = iv(b)
        ends = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return I(min(ends)//SCALE, -((-max(ends))//SCALE))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = iv(b)
        require(b.lo*b.hi > 0, "division interval contains zero")
        return a * I(SCALE**2//b.hi, -((-SCALE**2)//b.lo))

    def abs_up(a):
        return Q(max(abs(a.lo), abs(a.hi)), SCALE)

    def abs_low(a):
        return Q(max(0, a.lo, -a.hi), SCALE)

    def inside(a, lo, hi):
        return lo*SCALE <= a.lo <= a.hi <= hi*SCALE


def iv(lo, hi=None):
    if isinstance(lo, I):
        return lo
    lo = Q(lo)
    hi = lo if hi is None else Q(hi)
    return I((lo*SCALE).__floor__(), ceil(hi*SCALE))


def widen(a, err):
    return a + iv(-err, err)


def atanh_log(x):
    """log(x), 1 <= x <= 2. Bound the positive omitted geometric tail."""
    require(1 <= x <= 2, "log reduction")
    r = (x-1)/(x+1)
    return iv(2*sum(r**(2*j+1)/(2*j+1) for j in range(40))) + iv(0, 3*r**81/81)


LOG2 = atanh_log(Q(2))


@cache
def log_rat(x):
    x = Q(x)
    require(x > 0, "log domain")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    return k*LOG2 + atanh_log(x/Q(2)**k)


def atan_inverse(d):
    x = Q(1, d)
    s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(28))
    return iv(s, s+x**57/57)


PI = 16*atan_inverse(5) - 4*atan_inverse(239)


def exp_small(x):
    scale = 0
    while x.abs_up() > Q(1, 2):
        x = x/2
        scale += 1
    # Taylor remainder <= exp(1/2)*(1/2)^29/29!.
    a = iv(1)
    for j in range(28, 0, -1):
        a = 1+x*a/j
    a = widen(a, Q(2, 2**29 * factorial(29)))
    for _ in range(scale):
        a = a*a
    return a


@cache
def cis(x):
    quadrant = round(Q(x.lo+x.hi, PI.lo))  # nearest multiple of pi/2
    y = x-quadrant*(PI/2)
    require(y.abs_up() < 1, "trigonometric range reduction")
    sq = y*y
    co = si = iv(1)
    for j in range(13, 0, -1):
        co = 1 - sq*co/((2*j-1)*(2*j))
        si = 1 - sq*si/((2*j)*(2*j+1))
    co, si = widen(co, Q(1, factorial(27))), widen(y*si, Q(1, factorial(28)))
    return ((co, si), (-si, co), (-co, -si), (si, -co))[quadrant % 4]


@dataclass(frozen=True)
class C:
    x: I
    y: I

    def __add__(a, b):
        return C(a.x+b.x, a.y+b.y)

    def __sub__(a, b):
        return C(a.x-b.x, a.y-b.y)

    def __mul__(a, b):
        return C(a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x)

    def scale(a, b):
        return C(a.x*b, a.y*b)

    def inv(a):
        den = a.x*a.x + a.y*a.y
        return C(a.x/den, -a.y/den)


def real(x):
    return C(iv(x), iv(0))


def dir_term(n, sigma, t):
    z = log_rat(Q(n))
    co, si = cis((-t)*z)
    return C(co, si).scale(exp_small((-sigma)*z))


K = 64
ORDER = 12
BERN = [Q(1)]
for n in range(1, 2*ORDER+1):
    BERN.append(-sum(comb(n+1, j)*BERN[j] for j in range(n))/(n+1))
EM_ERR = Q(4*K, 23)*(Q(84, 6*K)**(2*ORDER))


def zeta(sigma, t):
    """Euler--Maclaurin in a box. |s| <= 60, Re(s) >= 1/4."""
    require(sigma.lo >= SCALE//4 and sigma.abs_up()+t.abs_up() <= 60, "EM domain")
    s = C(sigma, t)
    partial = sum((dir_term(n, sigma, t) for n in range(1, K)), real(0))
    tail = (s-real(1)).inv().scale(K) + real(Q(1, 2))
    rising = real(1)
    for j in range(1, 2*ORDER):
        rising = rising*(s+real(j-1)).scale(Q(1, K))
        if j % 2:
            tail = tail + rising.scale(iv(BERN[j+1]/factorial(j+1)))
    result = partial + dir_term(K, sigma, t)*tail
    return C(widen(result.x, EM_ERR), widen(result.y, EM_ERR))


CENTRES = tuple(Q(t) for t in (
    "14.1347251417", "21.0220396388", "25.0108575801", "30.4248761259",
    "32.9350615877", "37.5861781588", "40.9187190121", "43.3270732809",
    "48.0051508812", "49.7738324777"))
RADIUS = Q(1, 10**7)


def zero_discs():
    """Rouche against the linear Taylor term, using a certified secant."""
    outer = Q(1, 4)
    h = Q(1, 10**6)
    bound = 1000  # proven below on |s-(1/2+it)| <= 1/4
    # Bound the sum, integral, half term, 12 corrections and remainder.
    # All disks have |Im(s)|>10. For k<=12 use |(s)_(2k-1)| <=84^(2k-1).
    majorant = K + Q(K, 10) + 1 + EM_ERR + sum(
        Q(4, 6**(2*j))*Q(84, K)**(2*j-1) for j in range(1, ORDER+1))
    require(majorant < bound, "Cauchy majorant")
    out = []
    for t in CENTRES:
        require(10+outer < t < 59-outer, "disc domain")
        s0 = zeta(iv(Q(1, 2)), iv(t))
        forward = zeta(iv(Q(1, 2)+h), iv(t))
        diff = forward-s0
        deriv = max(diff.x.abs_low(), diff.y.abs_low())/h-bound*h/(outer*(outer-h))
        err = s0.x.abs_up()+s0.y.abs_up()+bound*RADIUS**2/(outer*(outer-RADIUS))
        require(deriv > Q(1, 2) and err < RADIUS/2, ("Rouche", t, deriv, err))
        out.append((t-RADIUS, t+RADIUS))
    return out


def total_zero_count():
    height = 51
    # The unwrapped argument along 2 -> 2+iT -> 1/2+iT lies in (-pi/2,pi/2).
    def positive(a, b):
        box = zeta(iv(a, b), iv(height))
        if box.x.lo > 0:
            return 1, Q(box.x.lo, SCALE)
        require(b-a > Q(1, 8192), ("horizontal box", a, b))
        m = (a+b)/2
        (c, r), (d, s) = positive(a, m), positive(m, b)
        return c+d, min(r, s)
    boxes, lower = positive(Q(1, 2), Q(2))
    half = Q(height, 2)
    ratio = iv(half)/PI
    log_ratio = I(log_rat(Q(ratio.lo, SCALE)).lo, log_rat(Q(ratio.hi, SCALE)).hi)
    theta = widen(half*log_ratio-half-PI/8, Q(1, 16))
    count = 1+theta/PI+iv(Q(-1, 2), Q(1, 2))
    lo, hi = ceil(Q(count.lo, SCALE)), count.hi//SCALE
    require(lo == hi == len(CENTRES), ("zero count", lo, hi))
    return dict(height=height, count=lo, positive_real_boxes=boxes,
                horizontal_real_part_lower=Q((1000*lower).__floor__(), 1000))


def collision_checks(intervals):
    signed = [(k, a, b) for k, (a, b) in enumerate(intervals, 1)]
    signed += [(-k, -b, -a) for k, a, b in signed]
    a1, b1 = intervals[0]
    margins = []
    for i, a, b in signed:
        for j, c, d in signed:
            if (i, j) == (1, -1):
                continue
            lo, hi = 5*a+8*c+3*a1, 5*b+8*d+3*b1
            require(lo > 0 or hi < 0, ("finite collision", i, j))
            margins.append((max(lo, -hi), i, j))
    return dict(excluded=len(margins), minimum=min(margins), survivor=[1, -1])


def phase_certificate(a, b):
    co, si = cis((-iv(a, b))*LOG2)
    q = isqrt(SCALE**2//2)
    amplitude = I(q, q+1)
    re, im = amplitude*co, amplitude*si
    require(re.inside(Q(-67, 100), Q(-64, 100)) and im.inside(Q(1, 4), Q(27, 100)),
            ("phase", re, im))
    return dict(real=[Q(-67, 100), Q(-64, 100)], imag=[Q(1, 4), Q(27, 100)])


def ledger():
    v, rho, sigma, p, cap = Q(3,16), Q(1,16), Q(1,128), Q(5,64), Q(5,16)
    centered = [rho/2, v/4, (v-rho)/2, (Q(1,2)-v)/4]
    slow = v/2-p
    rows = dict(local=[Q(1,2), "sharp collar O(N/log^2 N)"],
                whole_mixed="o(main)", small_mixed="O(N/log^3 N)",
                small_double="O(N/log^2 N)", type_I_gap=Q(1,2)-2*v,
                centered=centered, proper_powers=v/4, short="fixed short-product gap",
                zero=(v-rho)/2, slow=slow, off_gap=p-rho-sigma,
                outer=[(v-rho)/2, slow])
    mean = 1+(rho-v)/2
    omitted = Q(3,2)-2*cap-v/2
    require(centered == [Q(1,32), Q(3,64), Q(1,16), Q(5,64)], rows)
    require(min(*centered, slow, 1-omitted, 1-mean) == Q(1,64), rows)
    require(rows["off_gap"] == Q(1,128) and omitted == Q(25,32)
            and cap < Q(1,2)-rho, "tuple")
    return dict(tuple=[v,rho,sigma,p,cap], rows=rows, mean_exponent_max=mean,
                omitted_exponent_max=omitted, polynomial_floor=slow,
                cap_at_or_below_geometric_if_beta_le=Q(1,2)-cap,
                complement_gap=Q(1,2)-rho-cap, critical_row="N/sqrt(L)",
                strict_log_loss_threshold="A0 > 2*Cstar")


@cache
def divs(n):
    return tuple(j for j in range(1, n+1) if n % j == 0)


@cache
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divs(n)[:-1])


@cache
def units(n):
    return tuple(j for j in range(n) if gcd(j, n) == 1)


def ram(n, h):
    return sum(d*mu(n//d) for d in divs(gcd(n,h)))


def fibers():
    left = right = partitions = 0
    for l in range(1, 11):
        for m in range(1, 11):
            r = l*m
            bm = Q(len(units(r)), r)
            phi = len(units(m))
            for d in (1, 2, 3, 6):
                div = l*gcd(d, m)
                for db in (d, 2*d, 5*d):
                    target = (int(gcd(db,r) == 1)-bm)/phi
                    for h in units(m):
                        def coefficient(a):
                            return sum(mu(j)*(int(db%j == 0 and (db*a-h)%m == 0)
                                              - Q(1,j*m))
                                       for j in divs(l) if gcd(j,m) == 1)
                        avg = sum(coefficient(a) for a in units(m))/phi
                        require(avg == target, "opened left projection")
                        left += 1
                        require(div == gcd(l*(h or m)*d, r), "true divisor")
                    for cut in (2, 4, 9):
                        masks = [(Q(int(ell < cut)), Q(int(ell >= cut))) for ell in divs(div)]
                        soft = [(Q(cut,cut+ell), Q(ell,cut+ell)) for ell in divs(div)]
                        for weights in (masks, soft):
                            parts = [sum(mu(ell)*w[k] for ell,w in zip(divs(div),weights))
                                     for k in range(2)]
                            at_one = weights[0][0]
                            rest = sum(mu(ell)*w[0] for ell,w in zip(divs(div)[1:], weights[1:]))
                            require(parts[0] == at_one+rest and sum(parts) == int(div==1),
                                    "level partition")
                            if l > 1:
                                require((parts[0]+parts[1])*target == 0, "complement")
                            partitions += 1
    for t in range(1, 10):
        for m in range(1, 12):
            for n in (18, 30, 64):
                # Enumerate the lifted units, bucket by reduced denominator.
                den_counts = {}
                for a in units(m):
                    for j in range(t):
                        k = t*m//gcd(a+j*m, t*m)
                        den_counts[k] = den_counts.get(k, 0)+1
                direct = sum(Q(count*mu(k)*ram(k,n), len(units(k))**2)
                             for k,count in den_counts.items())
                opened = sum(Q(mu(t*m//j)*ram(t*m//j,n),len(units(t*m//j)))
                             for j in divs(t) if gcd(j,m)==1)
                require(direct == opened, "right projection")
                right += 1
    return dict(left_unit_means=left, right_lifts=right, level_partitions=partitions)


def data():
    zeros = zero_discs()
    return dict(ledger=ledger(), zero_count=total_zero_count(), zero_discs=zeros,
                first_phase=phase_certificate(*zeros[0]), rational_cut=collision_checks(zeros),
                projections=fibers(), benchmark=dict(v=Q(15,64), beta=Q(3,8),
                signal=Q(3,2)-(Q(15,64)+Q(3,8))/2, energy=4-Q(15,64)-Q(3,8)),
                smooth_kernel="Gaussian convolved with positive deflated-xi density",
                plain_gaussian_infinite_collision_or_tail_certificate=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = data()
    serialized = json.dumps(result, default=str, indent=2, sort_keys=True)+"\n"
    path = Path(__file__).with_name("results.json")
    if args.record:
        path.write_text(serialized)
    else:
        require(path.read_text() == serialized, "results.json differs from recomputation")
    print(f"10 simple zeros below 51; {result['rational_cut']['excluded']} other signed pairs excluded.")
    print("Checked the fixed ledger and", result["projections"])
