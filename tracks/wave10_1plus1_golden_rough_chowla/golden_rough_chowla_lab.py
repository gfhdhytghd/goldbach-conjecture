# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.8.0"]
# ///
"""Exact Goldbach pair counts, rational LP witnesses and validated Arb phase boundaries."""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from bisect import bisect_left
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from typing import NamedTuple

from flint import acb, arb, ctx

RESULT = Path(__file__).with_name("results.json")
LIMIT = 200_000
PRECISION = 160
REVERSE_BYTE = bytes(int(f"{x:08b}"[::-1], 2) for x in range(256))


def ball(x):
    x = Q(x)
    return arb(x.numerator) / x.denominator


def enclosure(x, places=16):
    """Outward decimal rounding, including Arb's error radius."""
    scale = 10**places
    lo = int((x * scale).lower().floor().unique_fmpz())
    hi = int((x * scale).upper().ceil().unique_fmpz())

    def decimal(i):
        sign = "-" if i < 0 else ""
        n = abs(i)
        return f"{sign}{n // scale}.{n % scale:0{places}d}"

    return [decimal(lo), decimal(hi)]


def locate(fn, a, b, steps=60):
    """Bisection with proved strict endpoint signs. Returns an interval, never a midpoint."""
    a, b = Q(a), Q(b)
    left, right = fn(a), fn(b)
    assert (left < 0 and right > 0) or (left > 0 and right < 0), (a, b, left, right)
    increasing_sign = left < 0
    for _ in range(steps):
        m = (a+b)/2
        v = fn(m)
        if v == 0:
            return m, m
        if not (v < 0 or v > 0):
            raise ArithmeticError(f"Indeterminate sign at {m}: {v}")
        if (v < 0) == increasing_sign:
            a = m
        else:
            b = m
    return a, b


def hull(a, b):
    return a.union(b)


def boxed_root(fn, a, b):
    lo, hi = locate(fn, a, b)
    return hull(ball(lo), ball(hi))


def triple(u):
    """I3(1/u) for u >= 3, using a real dilogarithm on the negative axis."""
    h = u-2
    return h.log() * (1+h).log() + (-h).polylog(2) + arb.pi()**2/12


@lru_cache(maxsize=2048)
def masses(u):
    """(C,E) = (all odd orders including primes, all even orders); here 1 <= u <= 5."""
    assert 1 <= u <= 5
    x = ball(u)
    even = (x-1).log() if u > 2 else arb(0)
    odd = 1 + triple(x) if u > 3 else arb(1)
    if u > 4:
        # Swapping the two integrals in I4 gives a single analytic integrand.
        def integrand(t, analytic):
            return (1+t).log(analytic=analytic) / (2+t) * (
                acb(x-1).log(analytic=analytic) - (3+t).log(analytic=analytic)
            )

        integral = acb.integral(integrand, 0, x-4, abs_tol=arb("1e-28"), rel_tol=arb("1e-28"))
        assert integral.imag.contains(0) and integral.real.rad() < arb("1e-24")
        even += integral.real
    return odd, even


def mass_boxes(lo, hi):
    """Each mass increases with u. Evaluate only at the exact endpoints."""
    c0, e0 = masses(lo)
    c1, e1 = masses(hi)
    return hull(c0, c1), hull(e0, e1)


def lp_rows(c, e, theta, small_c, small_e):
    k = c+e
    upper, lower = 2*small_c/theta, 2*small_e/theta
    return (c*c+c*e+e*e-upper*(e+2*(c-1)),
            lower-c*e-upper*(c-1), 2*lower-k*k)


def rows(u, theta):
    return lp_rows(*masses(u), ball(theta), *masses(u*theta))


def strip_data(g0, g1):
    g = hull(ball(g0), ball(g1))
    c, i = mass_boxes(1/g1, 1/g0)
    j = c-1
    h = c*i
    den = c*c+h+i*i
    b = 2*(i+2*j)/den
    # At theta=b, d is theta/2 times the active lower-branch score.
    d = (b/g-1).log()-b*h/2-j
    ip = -1/(g*(1-g))
    jp = ((1-2*g)/g).log()*ip
    hp = ip*c+i*jp
    denp = 2*c*jp+hp+2*i*ip
    bp = (2*(ip+2*jp)-b*denp)/den
    dp = (g*bp-b)/(g*(b-g))-(bp*h+b*hp)/2-jp
    return i, j, b, d, dp


def strip_certificate():
    # Cover the entire closed fourth-root strip. Show the simple upper branch is
    # valid at the crossing and isolate the one change of active LP constraint.
    cuts = [Q(1,4), Q(27,100), Q(29,100), Q(1,3)]
    boxes = 0
    for part, (lo, hi) in enumerate(zip(cuts, cuts[1:])):
        for j in range(256):
            a = lo+(hi-lo)*j/256
            b = lo+(hi-lo)*(j+1)/256
            _, _, raw, d, dp = strip_data(a, b)
            assert 2*raw > 1 and raw < 3*ball(a)
            assert (d > 0, dp < 0, d < 0)[part], (part, a, b, d, dp)
            boxes += 1

    gswitch = boxed_root(lambda g: strip_data(g, g)[3], cuts[1], cuts[2])
    values = {}
    for g in (Q(1,4), Q(13,50), Q(27,100), Q(7,25), Q(29,100), Q(3,10), Q(8,25), Q(1,3)):
        i, j, raw, d, _ = strip_data(g, g)
        if d > 0:
            def lower(t):
                t = ball(t)
                return (t/ball(g)-1).log()-j-t*i*(1+j)/2
            threshold = boxed_root(lower, 2*g, 3*g)
        else:
            assert d < 0
            threshold = raw
        values[str(g)] = {"I2": enclosure(i), "I3": enclosure(j),
                          "theta_upper_only": enclosure(raw), "theta_LP": enclosure(threshold),
                          "first_positive_row": "prime_lower" if d > 0 else "product_upper"}
    return {"cover_boxes": boxes, "gamma_switch": enclosure(gswitch), "samples": values}


def below_fourth_active_row():
    """Cover 4 <= u <= 19/4: whenever X can turn positive, Y turns positive first."""
    leaves = Counter()

    def cover(lo, hi, depth=0):
        c, e = mass_boxes(lo, hi)

        def bounds(t):
            return lp_rows(c, e, ball(t), *mass_boxes(t*lo, t*hi))

        if bounds(Q(1))[0] < 0:
            leaves["X_negative_even_at_level_one"] += 1
            return
        mid = (lo+hi)/2
        # Choose a candidate rational separator. Only the subsequent two strict
        # ball inequalities at that one level certify the entire parameter cell.
        def joint(t):
            x, y, _ = rows(mid, t)
            return x+y
        t = Q(1)
        if joint(t) > 0:
            a, b = locate(joint, Q(1,2), t, steps=14)
            t = (a+b)/2
        x, y, _ = bounds(t)
        if x < 0 and y > 0:
            leaves["X_negative_Y_positive_at_one_rational_level"] += 1
            return
        assert depth < 18, (lo, hi, x, y)
        cover(lo, mid, depth+1)
        cover(mid, hi, depth+1)

    cover(Q(4), Q(19,4))
    return dict(leaves)


def lower_gamma_certificate():
    # For 4 <= u <= 19/4, the two unconditional scores are both negative,
    # using monotonicity of the masses and explicit bounds on their ranges.
    four, end = Q(4), Q(19,4)
    c0, e0 = masses(four)
    c1, e1 = masses(end)
    upper_row = c1*c1+c1*e1+e1*e1-4*(e0+2*(c0-1))
    lower_row = 4*ball(end/2-1).log()-c0*e0-4*(c0-1)
    assert upper_row < 0 and lower_row < 0

    # Level-one Y is strictly decreasing for u>=4 (analytic proof in the text).
    cutoff = boxed_root(lambda u: rows(u, Q(1))[1], four, end)
    values = {}
    for g in (Q(6,25), Q(23,100), Q(11,50), Q(17,80), Q(21,100), Q(1,5)):
        u = 1/g
        if rows(u, Q(1))[1] <= 0:
            values[str(g)] = {"any_level_through_one": False}
            continue
        opts = []
        for j in (0, 1):
            if rows(u, Q(1))[j] > 0:
                opts.append((boxed_root(lambda t: rows(u, t)[j], Q(1,2), Q(1)), j))
        optimum = min(opts, key=lambda pair: float(pair[0].mid()))
        assert all(optimum[0] < val for val, j in opts if j != optimum[1])
        values[str(g)] = {"theta_LP": enclosure(optimum[0]), "first_positive_row":
                          ["product_upper", "prime_lower"][optimum[1]]}

    return {"level_one_last_u": enclosure(cutoff),
            "level_one_first_gamma": enclosure(1/cutoff),
            "BV_upper_row_cap_on_u_4_to_4.75": enclosure(upper_row),
            "BV_lower_row_cap_on_u_4_to_4.75": enclosure(lower_row),
            "active_row_cover": below_fourth_active_row(), "samples": values}


def analytic_certificates():
    ctx.prec = PRECISION
    root = (3-arb(5).sqrt())/2
    alpha = 1/(1+root.exp())
    old = 2-arb(3).sqrt()
    t0 = 2*arb(2).log()/(1+arb(2).log()+arb(2).log()**2)
    active_onset = boxed_root(lambda t: 2*(3*ball(t)-1).log()-ball(t)*arb(2).log(), Q(2,3), 1)
    active_examples = {}
    for t in (Q(4,5), Q(9,10)):
        fn = lambda g: 2*(ball(t/g)-1).log()-ball(t)*ball((1-g)/g).log()
        active_examples[str(t)] = enclosure(boxed_root(fn, Q(1,3), t/2))
    return {"precision_bits": PRECISION, "interval_endpoints": "outward rounded decimal strings",
            "golden_I": enclosure(root), "golden_gamma": enclosure(alpha),
            "AB4_sum_only_gamma": enclosure(1/(1+old.exp())),
            "cube_4_over_7_gamma": enclosure(1/(1+arb("0.5").exp())),
            "cube_level_covering_open_strip": enclosure(t0),
            "cube_level_where_lower_row_first_reaches_zero_at_one_third": enclosure(active_onset),
            "cube_active_lower_roots": active_examples,
            "fourth_root": strip_certificate(), "below_fourth_root": lower_gamma_certificate()}


class Masks(NamedTuple):
    prime: int
    even: int
    odd: int
    rough: int
    negative: int
    b2: int
    b3: int


class PairCounts(NamedTuple):
    aa: int
    rr: int
    ss: int
    re: int
    ro: int
    eo: int
    oo: int
    rb2: int
    rb3: int


def factor_tables(limit):
    least = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for m in range(p*p, limit+1, p):
                if least[m] == m:
                    least[m] = p
    omega = bytearray(limit+1)
    for m in range(2, limit+1):
        omega[m] = omega[m//least[m]]+1
    return least, omega


class MaskLab:
    """Bit j stores the indicator at j, with reflection about an exact integer M."""
    def __init__(self, limit):
        self.limit = limit
        self.least, self.omega = factor_tables(limit)
        self.nbytes = (limit+8)//8
        self.mirror = 8*self.nbytes-1

    @lru_cache(maxsize=72)
    def masks(self, z):
        values = [bytearray(self.nbytes) for _ in Masks._fields]
        for m in range(z, self.limit+1):
            if self.least[m] < z:
                continue
            k = self.omega[m]
            byte, bit = divmod(m, 8)
            flag = 1 << bit
            values[3][byte] |= flag
            if k % 2:
                values[4][byte] |= flag
            values[0 if k == 1 else 1 if k%2 == 0 else 2][byte] |= flag
            if k in (2, 3):
                values[3+k][byte] |= flag
        direct = Masks(*(int.from_bytes(v, "little") for v in values))
        reflected = Masks(*(int.from_bytes(v.translate(REVERSE_BYTE), "big") for v in values))
        assert not (direct.prime & direct.even or direct.prime & direct.odd or direct.even & direct.odd)
        assert direct.rough == direct.prime | direct.even | direct.odd
        assert direct.negative == direct.prime | direct.odd
        return direct, reflected

    def counts(self, n, z):
        a, b = self.masks(z)
        shift = self.mirror-n
        def pair(left, right):
            return (left & (right >> shift)).bit_count()
        aa = pair(a.prime, b.prime)
        rr = pair(a.rough, b.rough)
        ss = pair(a.even, b.even)+pair(a.negative, b.negative)-2*pair(a.even, b.negative)
        return PairCounts(aa, rr, ss, pair(a.rough, b.even), pair(a.rough, b.odd),
                          pair(a.even, b.odd), pair(a.odd, b.odd), pair(a.rough, b.b2),
                          pair(a.rough, b.b3))


def verify_identity(n, z, c):
    base = 3*c.rr+c.ss-4*c.re-8*c.ro
    assert base <= 4*c.aa == base+8*c.eo+4*c.oo
    if z**3 >= n:
        assert c.ro == c.eo == c.oo == 0 and c.re == c.rb2
    if z**4 >= n:
        assert c.re == c.rb2 and c.ro == c.rb3


def regime(n, z):
    if z**5 < n:
        return "z < N^(1/5)"
    if z**4 <= n:
        return "N^(1/5) <= z <= N^(1/4)"
    if z**3 <= n:
        return "N^(1/4) < z <= N^(1/3)"
    return "N^(1/3) < z"


def exact_tests():
    lab = MaskLab(4096)
    digest = hashlib.sha256()
    coverage = Counter()
    positive_slack = Counter()
    for n in range(8, lab.limit+1):
        # Every admissible integer cutoff for n<=160, then ten small cutoffs
        # and the exact integer neighbors of each power boundary.
        if n <= 160:
            cutoffs = range(2, (n+1)//2)
        else:
            cutoffs = set(range(2, 12))
            for power in (3, 4, 5):
                z = 2
                while z**power < n:
                    z += 1
                cutoffs.update((z-1, z, z+1))
            cutoffs = sorted(cutoffs)
        for z in cutoffs:
            if not 2 <= z < (n+1)//2:
                continue
            counts = lab.counts(n, z)
            verify_identity(n, z, counts)
            key = regime(n, z)
            coverage[key] += 1
            positive_slack[key] += int(2*counts.eo+counts.oo > 0)
            digest.update(f"{n} {z} {' '.join(map(str, counts))}\n".encode())
    max_order = max(lab.omega[2:lab.limit-1])
    assert min(coverage.values()) > 1000 and max_order > 5
    return {"N_inclusive": [8, lab.limit], "pairs": sum(coverage.values()), "coverage": dict(coverage),
            "strict_lower_bound": dict(positive_slack), "largest_order_at_z_2": max_order,
            "ordered_count_rows_sha256": digest.hexdigest()}


def independent_counts(n, z):
    """Independent counts via Eratosthenes, divisibility by prime powers and a direct sum."""
    prime = bytearray([1])*(n+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-p*p)//p+1)
    rough = bytearray([1])*(n+1)
    rough[:z] = bytes(z)
    omega = bytearray(n+1)
    for p in range(2, n+1):
        if not prime[p]:
            continue
        if p < z:
            rough[p::p] = bytes(n//p)
        power = p
        while power <= n:
            for m in range(power, n+1, power):
                omega[m] += 1
            power *= p
    sums = [0]*9
    for m in range(z, n-z+1):
        q = n-m
        if not (rough[m] and rough[q]):
            continue
        k, h = omega[m], omega[q]
        sums[0] += prime[m]*prime[q]
        sums[1] += 1
        sums[2] += (-1)**((k+h)%2)
        sums[3] += h%2 == 0
        sums[4] += h >= 3 and h%2 == 1
        sums[5] += k%2 == 0 and h >= 3 and h%2 == 1
        sums[6] += k >= 3 and k%2 == 1 and h >= 3 and h%2 == 1
        sums[7] += h == 2
        sums[8] += h == 3
    return PairCounts(*sums)


def empirical():
    # For fixed gamma, the masks can change only when the cutoff crosses a prime.
    # n < least prime >= z never occurs on the support, so both window endpoints
    # are enforced automatically by the reflected product.
    lab = MaskLab(LIMIT)
    primes = [n for n in range(2, LIMIT+1) if lab.least[n] == n]
    scale = 10**12
    results = {}
    for g in (Q(1,5), Q(1,4), Q(3,10), Q(1,3), Q(2,5)):
        z = 2
        defined = zero = sum_num = sum_den = floor_sum = ceil_sum = 0
        smallest = largest = None
        min_n = max_n = None
        samples = []
        digest = hashlib.sha256()
        for n in range(8, LIMIT+1, 2):
            while z**g.denominator < n**g.numerator:
                z += 1
            cutoff = primes[bisect_left(primes, z)]
            c = lab.counts(n, cutoff)
            verify_identity(n, z, c)
            num, den = 3*c.rr+c.ss, 4*c.aa+4*c.rb2+8*c.rb3
            if z**4 >= n:
                assert num <= den
            if z**3 >= n:
                assert num == den
            digest.update(f"{n} {z} {num} {den}\n".encode())
            if n in (64, 512, 3124, 65536, LIMIT):
                assert c == independent_counts(n, z)
                samples.append({"N": n, "ceil_z": z, **c._asdict(), "numerator": num, "denominator": den})
            if den == 0:
                zero += 1
                continue
            defined += 1
            ratio = Q(num, den)
            if smallest is None or ratio < smallest:
                smallest, min_n = ratio, n
            if largest is None or ratio > largest:
                largest, max_n = ratio, n
            sum_num += num
            sum_den += den
            floor_sum += num*scale//den
            ceil_sum += -(-num*scale//den)
        results[str(g)] = {"defined": defined, "zero_denominators": zero,
                           "minimum": [str(smallest), min_n], "maximum": [str(largest), max_n],
                           "pooled_ratio": str(Q(sum_num, sum_den)),
                           "mean_of_ratios_interval": [
                               str(Q(floor_sum, scale*defined)), str(Q(ceil_sum, scale*defined))],
                           "rows_sha256": digest.hexdigest(), "directly_recounted": samples}
    return {"even_N_inclusive": [8, LIMIT], "each_profile_targets": (LIMIT-8)//2+1,
            "ratio": "(3 rr+ss)/(4 aa+4 rb2+8 rb3)", "profiles": results}


def integer_cone():
    # On each correlation fiber regenerate all x=0,...,K for an independent minimum.
    tested = 0
    nonintegral = 0
    for h in range(9):
        for k in range(17):
            for l in range(0, h+k+2):
                for u in range(h, h+k+2):
                    lower, upper = Q(2*l+1, 2), Q(3*u+2, 3)
                    valid = [x for x in range(k+1) if lower <= x+h and h+k-x <= upper]
                    if not valid:
                        continue
                    t = max(0, lower-h, k+h-upper)
                    witness = -(-t//1)
                    assert min(valid) == witness and 0 <= k-witness
                    tested += 1
                    nonintegral += (t != witness)
    return {"feasible_instances": tested, "instances_requiring_rounding": nonintegral}


def main():
    if not __debug__:
        raise RuntimeError("Run the verification with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument("--write", action="store_true", help="regenerate results.json")
    actions.add_argument("--verify", action="store_true", help="recompute every result and compare")
    args = parser.parse_args()
    data = {"analytic": analytic_certificates(), "identity": exact_tests(), "cone": integer_cone(),
            "empirical": empirical()}
    if args.write:
        RESULT.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    else:
        assert json.loads(RESULT.read_text()) == data, "certificate mismatch"
    print(f"{data['identity']['pairs']} finite identity checks; "
          f"{len(data['empirical']['profiles'])} profiles through {LIMIT}; all certificates passed.")


if __name__ == "__main__":
    main()
