#!/usr/bin/env python3
"""Finite certificates for AH1. All equality tests use integers or Fractions."""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import gcd, lcm
from pathlib import Path


@cache
def divisors(n):
    return tuple(k for k in range(1, n + 1) if n % k == 0)


@cache
def units(r):
    return tuple(a for a in range(r) if gcd(a, r) == 1)


@cache
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in divisors(n) if d < n)


@cache
def ram(r, j):
    return sum(d * mu(r // d) for d in divisors(gcd(r, j)))


def monic_div(poly, factor):
    work = list(poly)
    quotient = [0] * (len(poly) - len(factor) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = work[i + len(factor) - 1]
        for j, val in enumerate(factor):
            work[i + j] -= val * quotient[i]
    assert not any(work)
    return quotient


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        poly = monic_div(poly, cyclotomic(d))
    return tuple(poly)


class Roots:
    """Power basis in Z[X]/Phi_n. Sparse phase counters precede reduction."""

    def __init__(self, n):
        self.n = n
        self.mod = cyclotomic(n)
        self.deg = len(self.mod) - 1
        row = [1] + [0] * (self.deg - 1)
        self.basis = []
        for _ in range(n):
            self.basis.append(tuple(row))
            c = row[-1]
            row = [0] + row[:-1]
            for i, v in enumerate(self.mod[:-1]):
                row[i] -= v * c
        assert tuple(row) == self.basis[0]
        self.zero = (0,) * self.deg

    def phases(self, terms):
        result = [0] * self.deg
        for e, c in terms.items():
            if c:
                for j, v in enumerate(self.basis[e % self.n]):
                    result[j] += c * v
        return tuple(result)

    def shift(self, a, t):
        return self.phases({i + t: v for i, v in enumerate(a) if v})

    def prod(self, a, b, conjugate=False):
        terms = Counter()
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    if v:
                        terms[i - j if conjugate else i + j] += u * v
        return self.phases(terms)

    def constant(self, a):
        assert not any(a[1:]), a
        return a[0]


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scaled(row, c):
    return tuple(c * x for x in row)


def sums(ring, rows):
    acc = [0] * ring.deg
    for row in rows:
        for i, val in enumerate(row):
            acc[i] += val
    return tuple(acc)


def encoded(row, den):
    return {str(i): str(F(v, den)) for i, v in enumerate(row) if v}


def mask_tests():
    masks = 0
    unequal = 0
    for r in range(2, 31):
        for h in range(-7, 8):
            for d in range(1, 6):
                for b in range(1, 26):
                    expanded = {k: mu(k) for k in divisors(gcd(r, h*d*b)) if mu(k)}
                    retained = {k: mu(k) for k in divisors(gcd(r, b))
                                if mu(k) and gcd(h*d, r) == 1}
                    assert sum(retained.values()) == sum(expanded.values()) == int(gcd(h*d*b, r) == 1)
                    masks += 1
                    unequal += retained != expanded
    long_count = 0
    for q in range(2, 38):
        for p in [x for x in range(q + 1, 60) if len(divisors(x)) == 2]:
            for a in range(1, 38):
                for g in divisors(gcd(q, a*p)):  # candidate, not necessarily the full gcd
                    for k in divisors(gcd(q//g, a*p//g)):
                        assert a % (g*k) == 0
                        long_count += 1
    field = Roots(7)
    S = field.constant(field.phases(Counter(
        3*v + 7*(64-31)*pow(v, -1, 7) for v in units(7))))
    assert S == -1 and gcd(7, 3*5) == 1
    return {"complete_masks": masks, "unequal_level_vectors": unequal,
            "long_prime_divisibilities": long_count,
            "AF2_sample": {"N": 64, "q": 7, "h": 7, "s": 3, "S": S,
                           "expanded_k1_k7": [S, mu(7)*S], "retained_k1_k7": [0, 0]}}


def completion_tests():
    count = 0
    nonzero_prefix = 0
    for r in range(2, 27):
        ring = Roots(r)
        for d in [1, 2, 3]:
            if gcd(d, r) != 1:
                continue
            for b in range(1, 2*r + 1):
                for k in divisors(gcd(b, r)):
                    if k == 1 or not mu(k):
                        continue
                    for T in [-r, -1, 0, 2]:
                        # Integer numerator of the periodizer 1-|s|/r.
                        complete, small = Counter(), Counter()
                        for s in range(1-r, r):
                            for v in units(r):
                                j = (s*(v-d*b) + T*pow(v, -1, r)) % r
                                c = r - abs(s)
                                complete[j] += c
                                if abs(s) <= 1:
                                    small[j] += c
                        assert ring.phases(complete) == ring.zero
                        nonzero_prefix += ring.phases(small) != ring.zero
                        count += 1
    return {"completed_nontrivial_levels": count, "nonzero_short_prefixes": nonzero_prefix}


def weighted_regrouping():
    """Reconstruct both divisor groupings, before and after each speed filter."""
    records = []
    for r in (6, 7, 8, 10, 12):
        ring = Roots(r)
        traces = defaultdict(Counter)
        for h in (-r, -2, -1, 1, 2, r):
            for d in (1, 2, 3):
                for b in (2, 5, r, r+1):
                    masks = {
                        "expanded": divisors(gcd(r, h*d*b)),
                        "retained": divisors(gcd(r, b)) if gcd(h*d, r) == 1 else (),
                    }
                    for s in range(1-r, r):
                        speed = "zero" if s == 0 else ("slow" if abs(s)*d*b <= r else "fast")
                        for v in units(r):
                            phase = (s*(v-d*b) + h*11*pow(v, -1, r)) % r
                            weight = mu(d)*(r-abs(s))
                            if gcd(h*d*b, r) == 1:
                                traces["unit", speed, "all"][phase] += weight
                            for method, levels in masks.items():
                                for k in levels:
                                    band = "high" if k >= 3 else "low"
                                    traces[method, speed, band][phase] += mu(k)*weight
        unequal = []
        for speed in ("zero", "slow", "fast"):
            groups = {}
            for method in ("expanded", "retained"):
                low, high = (ring.phases(traces[method, speed, side]) for side in ("low", "high"))
                assert add(low, high) == ring.phases(traces["unit", speed, "all"])
                groups[method] = high
            if groups["expanded"] != groups["retained"]:
                unequal.append(speed)
        high_sum = sums(ring, (ring.phases(traces["retained", speed, "high"])
                               for speed in ("zero", "slow", "fast")))
        assert high_sum == ring.zero
        records.append({"r": r, "different_high_projections": unequal})
    assert any(x["different_high_projections"] for x in records)
    return records


def exponents(lam, a, p, z, expanded=False):
    j = max(0, z-lam) if expanded else z
    t = p + max(0, p-F(1, 2))
    un = 1 + min(2*lam-j, t-2*j)/2
    rh = min(un, 1 + (t+p-a-j)/2)
    return un, rh, min(rh, 1+max(lam-j, 2*lam-a)/2)


def rational_tests():
    v, cut, pstar = F(15, 64), F(3, 8), F(7, 64)
    maximum = F(21, 16)
    extrema = []
    for c in [F(17, 64), F(5, 16), cut, F(7, 16), F(31, 64), F(511, 1024)]:
        lam, a, z, p = F(1, 2), c, c, F(3, 4)+c/2
        assert lam <= p <= 1 and a >= v and z <= a and c < F(1, 2)
        e = exponents(lam, a, p, z)[2]
        assert e == 1+(1-c)/2
        extrema.append({"cut": str(c), "p": str(p), "sup": str(e)})
    old_z = (cut+F(1, 2))/2
    old = exponents(F(1, 2), v, F(3, 4), old_z, expanded=True)[2]
    assert old == F(177, 128) and 1-v > F(1, 2) and v < old_z
    boxes = corner = 0
    largest = F(0)
    for zi in range(6, 9):
        z = F(zi, 16)
        for li in range(9):
            lam = F(li, 16)
            for ai in range(4, 13):
                a = F(ai, 16)
                beta = F(1, 2)+lam-a
                if beta < v or (beta > F(1, 2) and z > a):
                    continue
                for pi in range(li, li+9):
                    p = F(pi, 16)
                    un, _, e = exponents(lam, a, p, z)
                    if p < z+F(1, 4):
                        assert un < 1
                    inside = z <= 2*lam and z+F(1, 4) <= p and (z <= lam or a <= 2*lam)
                    assert inside == (e >= 1)
                    # The nonnegative dual slack certifies the variable-cut bound.
                    assert 1-cut-(2*lam-z) == 2*(F(1, 2)-lam)+(z-cut) >= 0
                    assert e <= maximum
                    largest = max(largest, e)
                    boxes += 1
                    corner += inside
    assert largest == maximum
    return {"grid_boxes": boxes, "grid_corner": corner, "witnesses": extrema,
            "expanded_witness": str(old), "expanded_witness_retained_admissible": False,
            "canonical_sup": str(maximum), "improvement": str(old-maximum),
            "free_cut_infimum_not_attained": "5/4", "uniform_speed_frontier": "5/8",
            "pointwise_full_high": str(1+pstar/2-cut), "rms_full_high": str(F(1, 2)+pstar-cut),
            "sum_squares_full_high": str(2+2*pstar-2*cut),
            "linear_threshold_count_exponent": str(2*pstar-2*cut)}


def physical_energy():
    Y, Q = 144, 12
    right = [p for p in range(55, 90) if len(divisors(p)) == 2]
    records = []
    fiber_counterexample = None
    for ell in [1, 2, 3, 4, 5, 6, 10]:
        # Substitute an integer symbol for each prime log; retain the signed divisors.
        coeff = Counter()
        for p in [5, 7]:
            for a in range(4, 100):
                u = a*p
                if u % ell:
                    continue
                for z in range(1, 90//u+1):
                    if 54 < u*z < 90:
                        coeff[u*z//ell] += mu(a)
        left = gram = paired = right_bound = 0
        for r in range(1, Q//ell+1):
            q = ell*r
            ring = Roots(q)
            multiplicity = len(units(q))//len(units(r))
            old_lift_bound = F(len(units(ell)), len(units(gcd(ell, r))))
            if (ell, r) == (2, 2):
                assert multiplicity == 2 > old_lift_bound
                fiber_counterexample = {"ell": ell, "r1": r, "degree": multiplicity,
                                        "proposed_upper_bound": str(old_lift_bound)}
            by_class = defaultdict(list)
            left_values, right_values = {}, {}
            for a0 in units(q):
                b = a0 % r
                by_class[b].append(a0)
                phases = Counter()
                for j, c in coeff.items():
                    phases[(a0*ell*j) % q] += c
                f = ring.phases(phases)
                s = ring.phases(Counter((a0*p) % q for p in right))
                if b in left_values:
                    assert left_values[b] == ring.prod(f, f, conjugate=True)
                left_values[b] = ring.prod(f, f, conjugate=True)
                right_values[a0] = ring.prod(s, s, conjugate=True)
            assert set(by_class) == set(units(r))
            assert all(len(fib) == multiplicity <= ell for fib in by_class.values())
            reduced_energy = ring.constant(sums(ring, left_values.values()))
            left += multiplicity * reduced_energy
            gram += multiplicity * sum(c*d*ram(r, j-i) for j, c in coeff.items() for i, d in coeff.items())
            pairs = (ring.prod(left_values[b], sums(ring, (right_values[x] for x in fib)))
                     for b, fib in by_class.items())
            paired += ring.constant(sums(ring, pairs))
            right_bound += reduced_energy * ring.constant(sums(ring, right_values.values()))
        assert left == gram and paired <= right_bound
        records.append({"ell": ell, "lifted_left": left, "Ramanujan_Gram": gram,
                        "paired": paired, "per_modulus_right_bound": right_bound})
    return {"Y": Y, "Q": Q, "coefficients": "signed Mobius; prime log symbols set to one",
            "fiber_counterexample": fiber_counterexample, "energies": records}


def target_matrix(speed_numerator, speed_denominator, largest_g):
    """Direct geometric inverse vs numerator/target synthesis; common factor log(5)log(71)."""
    Y, D, p0, n = 144, 12, 5, 71
    qs = (8, 10, 12)
    period = lcm(*qs)
    ring = Roots(period)
    den = Y*period**2
    # Y^(3/8) lies strictly between 6 and 7.
    assert 6**8 < Y**3 < 7**8
    tags = [(side, speed) for side in ("low", "high") for speed in ("zero", "slow", "fast")]
    coeff = {tag: defaultdict(Counter) for tag in tags}
    direct = {tag: [Counter() for _ in range(period)] for tag in tags}
    for q in qs:
        for g in divisors(q):
            r = q//g
            if g > largest_g or r == 1:
                continue
            for d in divisors(g):
                if not mu(d) or gcd(d, r) != 1:
                    continue
                t = g//d
                for a in range(4, (3*Y//4)//p0+1):
                    u = a*p0
                    if not mu(a) or u % g or u//g <= 18:
                        continue
                    b = u//g
                    zs = [z for z in range(1, 90//u+1) if 54 < u*z < 90]
                    if not zs:
                        continue
                    for k in divisors(gcd(b, r)):
                        if not mu(k):
                            continue
                        side = "high" if k >= 7 else "low"
                        sign = mu(d)*mu(k)*mu(a)
                        for s in range(1-r, r):
                            slow = abs(s)*d*u*speed_denominator <= D*speed_numerator
                            tag = side, "zero" if s == 0 else ("slow" if slow else "fast")
                            scale = sign*(r-abs(s))*(period//r)**2
                            for v in units(r):
                                inv = pow(v, -1, r)
                                phase = (period//r)*s*(v-d*b)
                                # Direct contraction: h is summed by its Ramanujan sum.
                                for N in range(n % t, period, t):
                                    j = (N-n)//t
                                    mass = sum((u*z-54)*(90-u*z)*ram(r, (inv*j-z) % r) for z in zs)
                                    direct[tag][N][phase % period] += t*scale*mass
                                # Independent construction: detect t|N-n and retain every h and lift.
                                for h in units(r):
                                    for lift in range(t):
                                        x = (period//(t*r))*((h*inv) % r + lift*r)
                                        for z in zs:
                                            e = phase - (period//r)*h*z - x*n
                                            coeff[tag][x][e % period] += scale*(u*z-54)*(90-u*z)
    coeff = {tag: {x: ring.phases(c) for x, c in col.items()} for tag, col in coeff.items()}
    values = {tag: [] for tag in tags}
    for tag in tags:
        for N in range(period):
            direct_value = ring.phases(direct[tag][N])
            synthesis = sums(ring, (ring.shift(c, x*N) for x, c in coeff[tag].items()))
            assert direct_value == synthesis
            values[tag].append(direct_value)
    for N in range(period):
        assert sums(ring, (values["high", s][N] for s in ["zero", "slow", "fast"])) == ring.zero
    targets = range(Y, 2*Y+1, 2)

    @cache
    def gram_entry(diff):
        return ring.phases(Counter((diff*N) % period for N in targets))

    def gram(side1, side2):
        products = []
        for x, c in coeff[side1, "fast"].items():
            for z, b in coeff[side2, "fast"].items():
                products.append(ring.prod(ring.prod(c, b, conjugate=True), gram_entry(x-z)))
        bilinear = sums(ring, products)
        direct_product = sums(ring, (ring.prod(values[side1, "fast"][N % period],
                                               values[side2, "fast"][N % period], conjugate=True)
                                    for N in targets))
        assert direct_product == bilinear
        return bilinear

    hi = gram("high", "high")
    lo = gram("low", "low")
    cross = gram("high", "low")
    assert cross == gram("low", "high")  # real samples after conjugate pairing
    total = sums(ring, (ring.prod(z, z, conjugate=True) for N in targets
                        for z in [add(values["low", "fast"][N % period], values["high", "fast"][N % period])]))
    assert add(lo, hi, scaled(cross, 2)) == total and any(hi) and any(lo)
    return {"Y": Y, "even_targets": len(targets), "g_max": largest_g, "k_min_high": 7,
            "speed_cut": str(F(speed_numerator, speed_denominator)), "phase_period": period,
            "coordinate_system": "X^i at primitive exp(2pi*i/120); common log(5)^2 log(71)^2 omitted",
            "checked_target_residues_per_slice": period,
            "nonzero_high_slow_residues": sum(any(v) for v in values["high", "slow"]),
            "nonzero_fast_fraction_columns": {side: sum(any(c) for c in coeff[side, "fast"].values())
                                               for side in ["low", "high"]},
            "low_energy": encoded(lo, den**2), "high_energy": encoded(hi, den**2),
            "cross_energy": encoded(cross, den**2), "combined_energy": encoded(total, den**2)}


def results():
    return {"masks": mask_tests(), "completion": completion_tests(), "powers": rational_tests(),
            "weighted_regrouping": weighted_regrouping(),
            "pre_Poisson": physical_energy(),
            "retained_target_grams": [target_matrix(7, 4, 1), target_matrix(9, 1, 2)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--verify", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("results.json")
    out = results()
    if args.verify:
        if json.loads(path.read_text()) != out:
            raise SystemExit("stored certificates differ from exact recalculation")
        print("Verified masks, nonunit completions, lift energies, rational envelopes and two target Gram matrices.")
    elif args.write:
        path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    else:
        print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
