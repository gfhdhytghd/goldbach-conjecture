"""Dyadic outward enclosures for a specified physical step function.

All elementary interval operations use binary64 and round to the adjacent
representable number on each side. No BLAS, floating log/pow, eigensolver,
transcendental library or unbounded quadrature enters these certificates.
"""

import math
from fractions import Fraction
import numpy as np

from prime_arithmetic import factors, mangoldt, prime_mask


def down(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class Interval:
    __array_priority__ = 1000

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    def __add__(self, y):
        y = box(y)
        return Interval(down(self.lo + y.lo), up(self.hi + y.hi))

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return box(y) + (-self)

    def __mul__(self, y):
        y = box(y)
        a, b, c, d = self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi
        return Interval(
            down(np.minimum(np.minimum(a, b), np.minimum(c, d))),
            up(np.maximum(np.maximum(a, b), np.maximum(c, d))),
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        if np.any((y.lo <= 0) & (y.hi >= 0)):
            raise ZeroDivisionError
        return self * Interval(down(1 / y.hi), up(1 / y.lo))

    def __getitem__(self, sub):
        return Interval(self.lo[sub], self.hi[sub])

    def inflate(self, radius):
        return self + Interval(-radius, radius)

    def magnitude(self):
        return np.maximum(abs(self.lo), abs(self.hi))

    def sq(self):
        far = self.magnitude()
        near = np.maximum(np.maximum(0, self.lo), -self.hi)
        return Interval(np.maximum(0, down(near * near)), up(far * far))

    def sqrt(self):
        # Check the directed square-root brackets against the original endpoints.
        if np.any(self.lo < 0):
            raise ValueError("negative radicand")
        lower = np.maximum(0, down(down(np.sqrt(self.lo))))
        upper = up(up(np.sqrt(self.hi)))
        if np.any((lower > 0) & (up(lower * lower) > self.lo)) or np.any(
            (self.hi > 0) & (down(upper * upper) < self.hi)
        ):
            raise ArithmeticError("invalid square-root enclosure")
        return Interval(lower, upper)


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


def reduce_bounds(x, product=False):
    """Pairwise interval reduction, including the odd last element."""
    while len(x.lo) > 1:
        n = len(x.lo) // 2
        y = (x[:n] * x[n : 2 * n]) if product else (x[:n] + x[n : 2 * n])
        if len(x.lo) % 2:
            x = Interval(np.r_[y.lo, x.lo[-1]], np.r_[y.hi, x.hi[-1]])
        else:
            x = y
    return x[0] if len(x.lo) else Interval(int(product))


def exact_fraction(q):
    x = float(q)
    return Interval(down(x), up(x))


def atan_reciprocal(n):
    vals = [Fraction((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(29)]
    return exact_fraction(sum(vals[:-1])) + Interval(0, exact_fraction(vals[-1]).hi)


PI = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)


def log_unit(m):
    # m in [1,2]. 2*sum z^(2j+1)/(2j+1), z=(m-1)/(m+1) <= 1/3.
    z = (m - 1) / (m + 1)
    zz = z.sq()
    v = Interval(0)
    for j in reversed(range(17)):
        v = Interval(1) / (2 * j + 1) + zz * v
    return (2 * z * v) + Interval(0, 2**-53)


LOG2 = log_unit(Interval(2))


def log_exact(x):
    m, e = np.frexp(np.asarray(x, dtype=np.float64))
    if np.any(m <= 0):
        raise ValueError("positive exact arguments required")
    return LOG2 * (e - 1) + log_unit(Interval(2 * m))


def exp_small(x):
    # On |x| <= 1/2 the Taylor remainder is <= 2*(1/2)^17/17! < 2^-62.
    if np.any(x.magnitude() > 0.5):
        raise ValueError("exponential range")
    v = Interval(1)
    for j in reversed(range(1, 17)):
        v = 1 + (x * v) / j
    return v.inflate(2**-62)


def power(x, t):
    v = exp_small((log_exact(x) * t) / 32)
    for _ in range(5):
        v = v.sq()
    return v


def twin_interval(cut=10000):
    p = np.flatnonzero(prime_mask(cut))[1:]
    finite = reduce_bounds(1 - Interval(1) / Interval(p - 1).sq(), True)
    # Sum over *all integers* above cut. The integral test gives 1/(cut-1).
    return finite * Interval((1 - Interval(1) / (cut - 1)).lo, 1)


def density_finite(n):
    q = math.prod(
        (Fraction(p - 1, p - 2) for p in factors(n) if p > 2), start=Fraction(1)
    )
    return exact_fraction(q)


def mesh(knots, divisions):
    # Integer ticks with an exactly representable power-of-two denominator.
    ticks = [1]
    stop = int(knots[-1]) * 2**18
    while ticks[-1] < stop:
        x = ticks[-1]
        ticks.append(min(stop, x + max(1, x // divisions)))
    return np.unique(np.r_[0.0, np.asarray(ticks) / 2**18, knots])


class Transform:
    """Linear interpolation of F(x)=sqrt(x) int_x^B psi(y) W(y)dy/y²,
    with a separate rigorous remainder on every mesh segment."""

    def __init__(self, n, knots, coeff, divisions):
        self.alpha2 = Interval(2) / log_exact(n)
        self.grid = mesh(knots, divisions)
        knots = np.asarray(knots, dtype=float)
        coeff = np.asarray(coeff, dtype=float)
        all_coeff = np.r_[0, coeff, 0]

        def primitive(x, e):
            return power(x, -self.alpha2) / (Interval(x) if e else Interval(1)) / (
                self.alpha2 + e
            ) + power(x, -0.25) / (Interval(x) if e else Interval(1)) / (0.25 + e)

        at = primitive(knots, 1)
        mass = primitive(knots, 0)
        self.norm = reduce_bounds(Interval(coeff).sq() * (mass[:-1] - mass[1:]))
        tails = [Interval(0)]
        for i in reversed(range(len(coeff))):
            tails.append(tails[-1] + coeff[i] * (at[i] - at[i + 1]))
        tails = list(reversed(tails))
        tl = Interval([v.lo for v in tails], [v.hi for v in tails])
        x = self.grid[1:]
        j = np.searchsorted(knots, x, side="right")
        next_idx = np.minimum(j, len(knots) - 1)
        c = all_coeff[j]
        p1 = power(x, -self.alpha2) / x
        p2 = power(x, -0.25) / x
        hx = tl[next_idx] + Interval(c) * (
            p1 / (self.alpha2 + 1) + p2 / 1.25 - at[next_idx]
        )
        H = Interval(np.r_[tl.lo[0], hx.lo], np.r_[tl.hi[0], hx.hi])
        self.value = Interval(self.grid).sqrt() * H
        # On a cell with step height c,
        # F'' = -H/(4*x^(3/2)) + c*sum_t (1+t)*x^(-5/2-t).
        left = self.grid[1:-1]
        max_monotone = np.maximum(H[1:-1].magnitude(), H[2:].magnitude())
        bound = (
            Interval(max_monotone) / 4
            + abs(c[:-1]) * (p1[:-1] * (1 + self.alpha2) + 1.25 * p2[:-1])
        ) / (Interval(left) * Interval(left).sqrt())
        error = (Interval(np.diff(self.grid)[1:]).sq() * bound / 8).hi
        self.err = np.r_[(Interval(self.grid[1]).sqrt() * H[0].magnitude()).hi, error]

    def interpolate(self, z, idx):
        a, b = self.grid[idx], self.grid[idx + 1]
        # All query points and mesh spacings are exact dyadics.
        t = Interval(z - a) / (b - a)
        return ((1 - t) * self.value[idx] + t * self.value[idx + 1]).inflate(
            self.err[idx]
        )

    def evaluate(self, z):
        idx = np.clip(np.searchsorted(self.grid, z, "right") - 1, 0, len(self.grid) - 2)
        return self.interpolate(z, idx)


def integral_pair(F, h, sign):
    """Product of affine interval enclosures, integrated in the Bernstein basis."""
    b = F.grid[-1]
    left, right = (0, b - h) if sign == 1 else (max(0, h - b), min(b, h))
    if left >= right:
        return Interval(0)
    edges = np.unique(
        np.clip(np.r_[F.grid, (F.grid - h) * sign, left, right], left, right)
    )
    a, d = edges[:-1], edges[1:]
    mid = (a + d) / 2
    idx = np.searchsorted(F.grid, mid, "right") - 1
    j = np.searchsorted(F.grid, h + sign * mid, "right") - 1
    u, v = F.interpolate(a, idx), F.interpolate(d, idx)
    s, t = F.interpolate(h + sign * a, j), F.interpolate(h + sign * d, j)
    return reduce_bounds((2 * u * s + u * t + v * s + 2 * v * t) * Interval(d - a) / 6)


def verify_step(n, knots, coeff, divisions=200):
    b = int(knots[-1])
    if (
        knots[0] < 1
        or len(coeff) + 1 != len(knots)
        or max(knots) * 2**20 >= 2**52
        or min(np.diff(knots)) <= 0
    ):
        raise ValueError("invalid step data")
    F = Transform(n, knots, coeff, divisions)
    base = mangoldt(b, n)
    active = np.flatnonzero(base)
    sums = np.zeros((2, n), dtype=np.int64)
    diag = Interval(0)
    scale = 2**29
    for start in range(0, len(active), 30000):
        a = active[start : start + 30000]
        ar = F.evaluate(a) * log_exact(base[a])
        diag = diag + reduce_bounds(ar.sq())
        if (np.max(ar.magnitude()) * scale + 1) * (1 + b // n) >= 2**51:
            raise OverflowError("residue accumulator bound")
        for row, z in enumerate([np.floor(ar.lo * scale), np.ceil(ar.hi * scale)]):
            np.add.at(sums[row], a % n, z.astype(np.int64))
    folded = Interval(sums[0] / scale, sums[1] / scale)
    odd = folded - folded[(-np.arange(n)) % n]
    proj = reduce_bounds(odd.sq()) / 2
    model = Interval(0)
    for k in range(1, 2 * b // n + 1):
        model = model + density_finite(k * n) * (
            2 * integral_pair(F, k * n, 1) - integral_pair(F, k * n, -1)
        )
    singular2 = 2 * twin_interval()
    model = model * singular2
    form = 2 * PI * (proj - diag - model)
    log = log_exact(n)
    delta = (density_finite(n) * singular2 * log.sq() * log / n).sqrt()
    ratio = form / F.norm / delta

    def endpoints(v):
        # Decimal display endpoints are rounded out again to rationals of denominator 10^9.
        def scaled(x):
            return Fraction(float(x)) * 10**9

        return [math.floor(scaled(v.lo)), math.ceil(scaled(v.hi))]

    return {
        k: endpoints(v)
        for k, v in dict(
            norm_squared=F.norm,
            projection=2 * PI * proj,
            diagonal=2 * PI * diag,
            model=2 * PI * model,
            form=form,
            delta=delta,
            rayleigh_over_delta=ratio,
        ).items()
    }
