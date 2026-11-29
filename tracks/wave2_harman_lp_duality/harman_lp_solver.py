#!/usr/bin/env python3
"""Prime-factor moment LPs. All published finite optima have rational certificates."""
import argparse
from array import array
import itertools
import json
import math
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(left, right):
    return sum((a * b for a, b in zip(left, right, strict=True) if a and b), Q(0))


def linear_solve(matrix, rhs):
    """Solve a nonsingular square system over the rationals, including the empty one."""
    n = len(rhs)
    rows = [[Q(v) for v in row] + [Q(b)] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        i = next((i for i in range(j, n) if rows[i][j]), None)
        require(i is not None, "singular proposed basis")
        rows[j], rows[i] = rows[i], rows[j]
        pivot = rows[j]
        for i in range(j + 1, n):
            if rows[i][j]:
                ratio = rows[i][j] / pivot[j]
                for k in range(j + 1, n + 1):
                    rows[i][k] -= ratio * pivot[k]
    solution = [Q(0)] * n
    for j in reversed(range(n)):
        solution[j] = (rows[j][-1] - dot(rows[j][j+1:n], solution[j+1:])) / rows[j][j]
    return solution


def simplex_basis(matrix, rhs, cost, exact):
    """Bland simplex for max cost*v, matrix*v <= rhs, v>=0, rhs>=0."""
    m, n = len(rhs), len(cost)
    dtype = object if exact else float
    table = np.array(matrix, dtype=dtype).reshape(m, n)
    remaining = np.array(rhs, dtype=dtype)
    reduced = np.array(cost, dtype=dtype)
    if exact:
        table = np.vectorize(Q, otypes=[object])(table)
        remaining = np.array(list(map(Q, rhs)), dtype=object)
        reduced = np.array(list(map(Q, cost)), dtype=object)
    basic, nonbasic = list(range(n, n+m)), list(range(n))
    tol = 0 if exact else 1e-10
    steps = 0
    while True:
        entering = [j for j, v in enumerate(reduced) if v > tol]
        if not entering:
            return basic, nonbasic
        j = min(entering, key=nonbasic.__getitem__)
        candidates = [i for i in range(m) if table[i, j] > tol]
        require(candidates, "unbounded objective or inaccurate basis")
        ratios = {i: remaining[i] / table[i, j] for i in candidates}
        least = min(ratios.values())
        i = min((i for i in candidates if ratios[i] <= least + tol), key=basic.__getitem__)
        pivot = table[i, j]
        column = table[:, j].copy()
        row = table[i].copy() / pivot
        new_rhs = remaining[i] / pivot
        price = reduced[j]
        remaining -= column * new_rhs
        remaining[i] = new_rhs
        table -= np.outer(column, row)
        table[:, j] = -column / pivot
        table[i] = row
        table[i, j] = 1 / pivot
        reduced -= price * row
        reduced[j] = -price / pivot
        basic[i], nonbasic[j] = nonbasic[j], basic[i]
        steps += 1
        if not exact and steps > 2000:
            raise ValueError("inexact simplex pivot budget")


def packing_lp(matrix, rhs, cost):
    """Return rational optimal activities and prices; certify both original systems."""
    rows = [list(row) for row in matrix]
    m, n = len(rhs), len(cost)
    require(len(rows) == m and all(len(row) == n for row in rows), "matrix shape")
    require(all(b >= 0 for b in rhs), "origin must be feasible")
    for exact in (False, True):
        try:
            basic, nonbasic = simplex_basis(rows, rhs, cost, exact)
            live = [j for j in basic if j < n]
            tight = [j-n for j in nonbasic if j >= n]
            block = [[rows[i][j] for j in live] for i in tight]
            v, price = [Q(0)] * n, [Q(0)] * m
            for j, value in zip(live, linear_solve(block, [rhs[i] for i in tight]), strict=True):
                v[j] = value
            for i, value in zip(tight, linear_solve(list(zip(*block)), [cost[j] for j in live]), strict=True):
                price[i] = value
            require(all(x >= 0 for x in v+price), "negative activity or price")
            require(all(dot(row, v) <= b for row, b in zip(rows, rhs, strict=True)), "packing infeasible")
            require(all(dot(col, price) >= c for col, c in zip(zip(*rows), cost, strict=True)), "cover infeasible")
            require(dot(v, cost) == dot(price, rhs), "nonzero exact gap")
            return v, price
        except ValueError:
            if exact:
                raise


@cache
def partitions(n, smallest=1):
    if n == 0:
        return ((),)
    return tuple((j,) + rest for j in range(smallest, n+1) for rest in partitions(n-j, j))


def symmetry(parts):
    return math.prod(j**k * math.factorial(k) for j, k in Counter(parts).items())


def subpartitions(parts):
    """Selected labelled occurrences, collapsed to their sorted exponent patterns."""
    counts = list(Counter(parts).items())
    for ks in itertools.product(*(range(n+1) for _, n in counts)):
        pattern = tuple(j for (j, _), k in zip(counts, ks) for _ in range(k))
        multiplicity = math.prod(math.comb(n, k) for (_, n), k in zip(counts, ks))
        yield pattern, multiplicity


class FactorGrid:
    def __init__(self, length):
        require(isinstance(length, int) and length >= 2, "length must be an integer >= 2")
        self.length = length
        self.atoms = partitions(length)
        self.reference = [Q(length, symmetry(p)) for p in self.atoms]
        self.patterns = [p for s in range(length) for p in partitions(s)]
        columns = [dict(subpartitions(p)) for p in self.atoms]
        self.rows = [[column.get(p, 0) for column in columns] for p in self.patterns]
        self.support = [{sum(p) for p in column if 0 < sum(p) < length} for column in columns]
        self.moments = [Q(length, symmetry(p)) for p in self.patterns]
        for row, b in zip(self.rows, self.moments, strict=True):
            require(dot(row, self.reference) == b, "permutation factorial moment")

    def system(self, level, first, last):
        n = self.length
        require(0 <= level < n and 1 <= first <= n//2 + 1 and 0 <= last <= n//2, "grid parameters")
        window = set(range(first, last+1))
        blind = [j for j, sums in enumerate(self.support) if sums.isdisjoint(window)]
        patterns = [i for i, p in enumerate(self.patterns) if sum(p) <= level]
        return blind, patterns

    def solve(self, level, first, last):
        blind, patterns = self.system(level, first, last)
        ref = self.reference
        if not any(max(self.atoms[j]) < self.length-level for j in blind):
            prices = {}
            for j in sorted(blind, key=lambda j: len(self.atoms[j])):
                pattern = self.atoms[j][:-1]
                i = self.patterns.index(pattern)
                slack = int(len(self.atoms[j]) == 1) - sum(y*self.rows[k][j] for k, y in prices.items())
                if slack:
                    prices[i] = Q(slack, self.rows[i][j])
            cert = {"delta": {}, "y": {str(i): str(y) for i, y in prices.items()}, "value": "1"}
            self.verify(level, first, last, cert)
            return cert
        if len(blind) == len(self.atoms):
            adjustments = {str(j): str((-1)**len(p)*ref[j]) for j, p in enumerate(self.atoms)}
            cert = {"delta": adjustments, "y": {}, "value": "0"}
            self.verify(level, first, last, cert)
            return cert
        # Eliminate hit columns by substitution; retain original row indices for replay.
        unique, keep = set(), []
        for i in patterns:
            row = tuple(self.rows[i][j] for j in blind)
            if any(row) and row not in unique:
                keep.append(i)
                unique.add(row)
        cols = [[self.rows[i][j] for i in keep] for j in blind]
        b = [sum(ref[j] * self.rows[i][j] for j in blind) for i in keep]
        c = [int(len(self.atoms[j]) == 1) for j in blind]
        activity, x = packing_lp([col + [-v for v in col] for col in cols], c, b + [-v for v in b])
        dual = {i: activity[k]-activity[k+len(b)] for k, i in enumerate(keep)}
        delta = {j: v-ref[j] for j, v in zip(blind, x)}
        cert = {
            "delta": {str(j): str(v) for j, v in delta.items() if v},
            "y": {str(i): str(v) for i, v in dual.items() if v},
            "value": str(dot(c, x)),
        }
        self.verify(level, first, last, cert)
        return cert

    def verify(self, level, first, last, cert):
        blind, patterns = self.system(level, first, last)
        blind = set(blind)
        delta = {int(j): Q(v) for j, v in cert["delta"].items()}
        dual = {int(i): Q(v) for i, v in cert["y"].items()}
        require(delta.keys() <= blind and dual.keys() <= set(patterns), "unavailable column or row")
        x = [r + delta.get(j, 0) for j, r in enumerate(self.reference)]
        require(min(x) >= 0, "negative adversarial mass")
        for i in patterns:
            require(dot(self.rows[i], x) == self.moments[i], "Type I residual")
        dual_value = sum((v*self.moments[i] for i, v in dual.items()), Q(0))
        for j, p in enumerate(self.atoms):
            slack = int(len(p) == 1) - sum(v*self.rows[i][j] for i, v in dual.items())
            if j in blind:
                require(slack >= 0, "dual minorant exceeds prime indicator")
            else:
                dual_value += slack * self.reference[j]  # free price for hit equality
        primal = x[self.atoms.index((self.length,))]
        require(primal == dual_value == Q(cert["value"]), "objective or exact duality gap")
        # Independent combinatorial test for the entire C=1 phase.
        seed = any(max(self.atoms[j]) < self.length-level for j in blind)
        require((primal == 1) == (not seed), "coarsening criterion")
        return primal

    def verify_parity(self, level):
        signed = [(-1)**len(p) * r for p, r in zip(self.atoms, self.reference)]
        for row, p in zip(self.rows, self.patterns):
            if sum(p) <= level:
                require(dot(row, signed) == 0, "signed moment")
        x = [r+v for r, v in zip(self.reference, signed)]
        require(all(0 <= v <= 2*r for v, r in zip(x, self.reference)), "switch cap")
        require(x[self.atoms.index((self.length,))] == 0, "parity prime mass")
        # Conditional on any atom of the other side, only its sign matters.
        # Symmetry then checks the same moments with the two sides exchanged.
        for other_sign in (-1, 1):
            conditional = [r-other_sign*v for r, v in zip(self.reference, signed)]
            require(min(conditional) >= 0, "negative joint mass")
            for pattern, row, moment in zip(self.patterns, self.rows, self.moments):
                if sum(pattern) <= level:
                    require(dot(row, conditional) == moment, "switched conditional moment")
            if other_sign == -1:
                require(conditional[self.atoms.index((self.length,))] == 0, "joint prime mass")


def grid_cells(length):
    for level in range(length//2, length):
        yield level, 1, 0  # all bands missing this mesh share one case
        for last in range(1, length//2+1):
            for first in range(1, last+1):
                yield level, first, last


def finite_diagram(length):
    grid = FactorGrid(length)
    cases = {}
    for level, first, last in grid_cells(length):
        key = f"{level},{first},{last}"
        cases[key] = grid.solve(level, first, last)
    grid.verify_parity(length-2)
    return {"length": length, "atom_count": len(grid.atoms), "cases": cases}


def ceil_q(x):
    return -(-x.numerator // x.denominator)


def fm_asymptotic(gamma, a, b):
    """Ford--Maynard (4.4) and Thm 2.2; closed, positive-width band b <= 1/2."""
    require(Q(1, 2) <= gamma < 1 and 0 <= a < b <= Q(1, 2), "FM parameters")
    if 1-b < gamma < 1-a:
        gamma = 1-b
    delta = 1-gamma
    M = int(1/delta)
    missing = next((n for n in range(M+1, ceil_q(1/(b-a))) if ceil_q(n*a) > n*b or int(n*b) == 0), None)
    h = next((h for h in range(1, M+1) if a <= h*delta <= b or 1-b <= h*delta <= 1-a), None)
    return {"forced_one": missing is None and h is not None, "missing_n": missing, "h": h}


def half_edge(gamma):
    delta = 1-gamma
    M = int(1/delta)
    odd = M+1 if M % 2 == 0 else M+2
    A1 = Q(odd-1, 2*odd)
    A2 = max(min(h*delta, 1-h*delta) for h in range(1, M+1))
    return min(A1, A2)


# Darboux arithmetic. Only nonnegative logarithms are needed.
SCALE = 10**18


def floor_scaled(x):
    return x.numerator*SCALE // x.denominator


def ceil_scaled(x):
    return -((-x.numerator*SCALE) // x.denominator)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        return Interval(self.lo+other.lo, self.hi+other.hi)

    def times(self, c):
        a, b = self.lo*c, self.hi*c
        return Interval(min(a, b), max(a, b))

    def export(self):
        # Short, exact, outward-rounded decimal strings; no binary rounding.
        scale = 10**10
        def fmt(i):
            sign = "-" if i < 0 else ""
            h, t = divmod(abs(i), scale)
            return f"{sign}{h}.{t:010d}"
        return [fmt(math.floor(self.lo*scale)), fmt(math.ceil(self.hi*scale))]


def point(x):
    return Interval(Q(x), Q(x))


def short_log(x):
    """Enclose log(x) for 1<=x<=2 with scaled integer atanh-series arithmetic."""
    t = (x-1)/(x+1)
    p, q = t.numerator, t.denominator
    p2, q2 = p*p, q*q
    low, high = floor_scaled(t), ceil_scaled(t)
    value_lo = value_hi = 0
    for j in range(22):
        d = 2*j+1
        value_lo += 2*low // d
        value_hi += (2*high+d-1) // d
        low = low*p2 // q2
        high = (high*p2+q2-1) // q2
    # 2*(1/3)^45 / (45*(1-1/9)) < 1/SCALE.
    return Interval(Q(value_lo, SCALE), Q(value_hi+1, SCALE))


LOG_TWO = short_log(Q(2))


@cache
def log_bounds(x):
    require(x >= 1, "logarithm outside certified range")
    if x == 1:
        return point(0)
    k = 0
    while x > 2:
        k += 1
        x /= 2
    return short_log(x) + LOG_TWO.times(k)


class DarbouxSum:
    def __init__(self):
        self.lo = self.hi = 0

    def add(self, width, low, high):
        require(low <= high and width >= 0, "invalid integration cell")
        self.lo += floor_scaled(width*low)
        self.hi += ceil_scaled(width*high)

    def result(self):
        return Interval(Q(self.lo, SCALE), Q(self.hi, SCALE))


def darboux(left, right, n, enclosure):
    step = (right-left)/n
    total = DarbouxSum()
    for j in range(n):
        x = left+j*step
        low, high = enclosure(x, x+step)
        total.add(step, low, high)
    return total.result()


THIRD = Q(1, 3)
HALF = Q(1, 2)


def triple_volume(left, right, lower_second, n):
    """Sorted triple, t in [left,right], v from lower_second(t) to (1-t)/2."""
    def at(t):
        u = lower_second(t)
        return log_bounds((1-t-u)/u).times(1/(t*(1-t)))
    # The supplied second-factor bounds are constant or t. The integrand decreases.
    return darboux(left, right, n, lambda l, r: (at(r).lo, at(l).hi))


def chen_b2(n):
    H = [point(0)]
    hs, correction, marked = DarbouxSum(), DarbouxSum(), DarbouxSum()
    for j in range(n):
        l = 3+Q(j, n)
        r = l+Q(1, n)
        hs.add(r-l, log_bounds(l-2).lo/(r-1), log_bounds(r-2).hi/(l-1))
        H.append(hs.result())
        correction.add(r-l, H[j].lo/r, H[j+1].hi/l)
    for j in range(n):
        l = Q(1, 10)+Q(j, 10*n)
        r = l+Q(1, 10*n)
        marked.add(r-l, H[n-j-1].lo/(r*(HALF-r)), H[n-j].hi/(l*(HALF-l)))
    base = log_bounds(Q(4)).times(4) + correction.result().times(4)
    mark = log_bounds(Q(8)).times(2) + marked.result()
    triple = triple_volume(Q(1, 10), THIRD, lambda _: THIRD, n)
    result = base + mark.times(-1) + triple.times(-2)
    return {"panels_per_piece": n, "rough_lower_coefficient": base.export(),
            "half_marked_cost": mark.export(), "triple_reference": triple.export(),
            "optimal_mark": "1/2", "optimal_switch": "1/2",
            "optimal_certificate_coefficient": result.export(),
            "ratio_to_wave1": result.times(Q(6392, 111)).export()}


# Published one-sided inputs from Li, Eqs. (13),(14),(16),(19)-(25).
# These ten original-side rows use units K_N/2. No switched row is imported.
LI_VALUES = ("12.902021", "6.533916", "10.436523", "3.311305", "0.272301",
             "5.259433", "2.659313", "2.421452", "1.382532", "0.960457")
A0, B0 = 1/Q("11.49"), 1/Q("6.18")
C0 = HALF-3*A0
EDGES = (A0, B0, C0, THIRD, Q(1))
CONV_SCALE = 10**10


@cache
def eulerian(n, r):
    if n == 0:
        return int(r == 0)
    if r < 0 or r >= n:
        return 0
    return (r+1)*eulerian(n-1, r) + (n-r)*eulerian(n-1, r-1)


def bad_cells():
    ranges = [range(int(1/x)+1) for x in EDGES[:-1]]
    return [p for p in itertools.product(*ranges) if sum(p) >= 3
            and dot(p, EDGES[:-1]) < 1 < dot(p, EDGES[1:])]


def cell_features(counts):
    i, j, k, _ = counts
    return [1, int(i == 0), -(2*(i+j)+k), math.comb(i, 2)+i*j]


def cell_masses(mesh):
    """Rigorous Darboux sums on exact hyperplane slices of uniform cubes."""
    require(mesh >= 24, "mesh too small to bound 1/x")
    cells = bad_cells()
    endpoints = []
    for upper in (False, True):
        kernels = []
        for left, right in zip(EDGES, EDGES[1:]):
            begin = math.floor(mesh*left) if upper else math.ceil(mesh*left)
            end = math.ceil(mesh*right) if upper else math.floor(mesh*right)
            if upper:
                values = [(CONV_SCALE+j-1)//j for j in range(begin, end)]
            else:
                values = [CONV_SCALE//(j+1) for j in range(begin, end)]
            kernels.append((begin, np.array(values, dtype=np.int64)))

        @cache
        def product(counts):
            if not any(counts):
                return 0, np.array([CONV_SCALE], dtype=np.int64)
            axis = next(i for i, v in enumerate(counts) if v)
            previous = list(counts)
            previous[axis] -= 1
            offset, poly = product(tuple(previous))
            start, kernel = kernels[axis]
            offset += start
            width = mesh-offset+1
            if width <= 0 or not len(poly) or not len(kernel):
                return offset, np.array([], dtype=np.int64)
            # Every accumulated coefficient is nonnegative. Check in Python integers.
            limit = min(int(np.max(poly))*sum(map(int, kernel)),
                        int(np.max(kernel))*sum(map(int, poly))) + CONV_SCALE
            require(limit < 2**63, "convolution exceeds int64")
            raw = np.convolve(poly, kernel)[:width]
            return offset, (raw+(CONV_SCALE-1 if upper else 0))//CONV_SCALE

        mass = []
        for counts in cells:
            k = sum(counts)
            offset, poly = product(counts)
            total = sum(eulerian(k-1, r-1)*int(poly[mesh-r-offset])
                        for r in range(1, k) if 0 <= mesh-r-offset < len(poly))
            denom = math.factorial(k-1)*math.prod(math.factorial(v) for v in counts)
            mass.append(Q(mesh*total, CONV_SCALE*denom))
        product.cache_clear()
        endpoints.append(mass)
    intervals = [Interval(l, u) for l, u in zip(*endpoints)]
    require(all(0 <= x.lo <= x.hi for x in intervals), "invalid volume interval")
    return cells, intervals


def chen_cost():
    s = list(map(Q, LI_VALUES))
    return [s[0]/2, s[1]/2, -(2*s[2]+sum(s[3:7]))/2, sum(s[7:10])/2]


def weight_system(cells):
    # Each upper slack is the minimum nonnegative penalty on one bad cell.
    # Cells with identical features can share a variable.
    features = sorted({tuple(cell_features(p)) for p in cells})
    row_count = len(features)
    matrix = [[1, 1, 0, 0] + [0]*row_count]
    for i, feature in enumerate(features):
        matrix.append(list(feature)+[-int(i == j) for j in range(row_count)])
    return features, matrix, [1]+[0]*row_count


def weight_lp(cells, intervals, upper):
    features, matrix, rhs = weight_system(cells)
    caps = {f: Q(0) for f in features}
    for p, interval in zip(cells, intervals):
        caps[tuple(cell_features(p))] += 4*(interval.hi if upper else interval.lo)
    cost = chen_cost() + [-caps[f] for f in features]
    v, y = packing_lp(matrix, rhs, cost)
    return {"value": str(dot(cost, v)), "coefficients": list(map(str, v[:4])),
            "bad_cell_dual": {str(i): str(z) for i, z in enumerate(y[1:]) if z},
            "exact_gap": str(dot(cost, v)-dot(rhs, y))}


def replay_weight(cells, intervals, upper, cert):
    features, matrix, rhs = weight_system(cells)
    caps = {f: Q(0) for f in features}
    for p, v in zip(cells, intervals):
        caps[tuple(cell_features(p))] += 4*(v.hi if upper else v.lo)
    prices = list(map(Q, cert["coefficients"]))
    activities = prices + [max(Q(0), dot(f, prices)) for f in features]
    y = [Q(cert["value"])]+[Q(0)]*len(features)
    for i, v in cert["bad_cell_dual"].items():
        pos = int(i)
        require(0 <= pos < len(features), "bad cell index")
        y[1+pos] = Q(v)
    costs = chen_cost()+[-caps[f] for f in features]
    require(min(activities+y) >= 0, "negative variable in Chen LP")
    require(all(dot(row, activities) <= b for row, b in zip(matrix, rhs)), "Chen minorant infeasible")
    require(all(dot(col, y) >= c for col, c in zip(zip(*matrix), costs)), "Chen adversary infeasible")
    require(dot(costs, activities) == dot(rhs, y) == Q(cert["value"]), "Chen exact gap")
    require(cert["exact_gap"] == "0", "Chen reported gap")


def parity_input_check():
    """Independent one-sided enclosures for all ten imported original-side rows."""
    n, scale = 50000, 10**12
    last = int(n/A0)
    even = array("q", [0])*(last+1)
    odd = array("q", [2*scale])*(last+1)
    even_hi, odd_hi = array("q", even), array("q", odd)
    for j in range(2*n, last):
        d = j-n
        even[j+1] = even[j]+odd[d]//(d+1)
        odd[j+1] = odd[j]+even[d]//(d+1)
        even_hi[j+1] = even_hi[j]+(odd_hi[d+1]+d-1)//d
        odd_hi[j+1] = odd_hi[j]+(even_hi[d+1]+d-1)//d
    bounds = [Q(even[int(n/z)], scale) for z in (A0, B0)]
    d, qtr, end = Q(25,128), Q(1,4), Q(57,224)
    for left, right in ((A0,d),(d,qtr),(qtr,end),(end,THIRD),(d,C0)):
        step = (right-left)/2048
        total = 0
        for j in range(2048):
            t = left+j*step
            value = Q(odd_hi[ceil_q(n*(1-t)/A0)], scale)/(t*(1-t))
            total += ceil_scaled(step*value)
        bounds.append(Q(total, SCALE))
    for left, right, symmetry_factor in ((A0,B0,2),(B0,d,1),(d,C0,1)):
        dt, dv = (right-left)/128, (B0-A0)/128
        total = 0
        for i in range(128):
            t = left+i*dt
            for j in range(128):
                v = A0+j*dv
                u_min = (1-t-dt-v-dv)/A0
                density = Q(even[int(n*u_min)], scale)/((t+dt)*(v+dv)*(1-t-v))
                total += floor_scaled(dt*dv*density/symmetry_factor)
        bounds.append(Q(total, SCALE))
    for i, (v, stated) in enumerate(zip(bounds, LI_VALUES, strict=True)):
        target = Q(stated)/2
        require(v <= target if 2 <= i <= 6 else v >= target, "parity fails a published row")
    return {"oriented_bounds_K_units": list(map(str, bounds)), "delay_steps_per_unit": n,
            "marked_panels": 2048, "pair_panels_per_axis": 128}


def robust_prices(cells, intervals, weights, saved=None):
    """All eight corners fit inside the tied-cell zonotope, with rational witnesses."""
    features, _, _ = weight_system(cells)
    caps = {f: point(0) for f in features}
    for p, interval in zip(cells, intervals):
        f = tuple(cell_features(p))
        caps[f] = caps[f] + interval.times(4)
    payoff = chen_cost()
    residual = [point(t) for t in (payoff[0]-payoff[1], -payoff[2], payoff[3])]
    tied = []
    for f in features:
        d = (1-f[1], -f[2], f[3])
        h = dot(weights, f)
        if h > 0:
            residual = [x + caps[f].times(-k) for x, k in zip(residual, d)]
        elif h == 0:
            tied.append(f)
    directions = [[1-f[1], -f[2], f[3]] for f in tied]
    matrix = list(zip(*directions)) + [tuple(int(i == j) for j in range(len(tied))) for i in range(len(tied))]
    limits = [caps[f].lo for f in tied]
    witnesses = []
    if saved is not None:
        require(len(saved) == 8, "missing zonotope vertices")
    for j, target in enumerate(itertools.product(*[(r.lo, r.hi) for r in residual])):
        if saved is None:
            y, _ = packing_lp(matrix, list(target)+limits, [sum(d) for d in directions])
        else:
            y = list(map(Q, saved[j]))
        require(len(y) == len(tied) and all(0 <= z <= cap for z, cap in zip(y, limits)), "tied price cap")
        require(all(dot(row, y) == t for row, t in zip(matrix[:3], target)), "zonotope corner")
        witnesses.append(list(map(str, y)))
    return {"tied_feature_indices": [features.index(f) for f in tied],
            "target_box": [[str(x.lo), str(x.hi)] for x in residual],
            "corner_witnesses": witnesses}


def enhanced_chen(mesh, certificates=None, corners=None):
    cells, intervals = cell_masses(mesh)
    masses = dict(zip(cells, intervals))
    one_small = sum((masses[p] for p in ((1,0,0,2), (0,1,0,2), (0,0,1,2))), point(0))
    direct = triple_volume(A0, THIRD, lambda _: THIRD, 4096)
    require(max(one_small.lo, direct.lo) <= min(one_small.hi, direct.hi), "triple slice cross-check")
    simplex_volume = (1-4*C0)**3/144
    quad = masses[(0,0,4,0)]
    require(max(quad.lo, 256*simplex_volume) <= min(quad.hi, simplex_volume/(C0**3*(1-3*C0))),
            "four-factor slice cross-check")
    if certificates is None:
        certificates = [weight_lp(cells, intervals, upper) for upper in (True, False)]
    for upper, cert in zip((True, False), certificates, strict=True):
        replay_weight(cells, intervals, upper, cert)
    conservative, optimistic = certificates
    lower = Q(conservative["value"])
    upper = Q(optimistic["value"])
    require(35*Q(111,6392) < lower <= upper, "certified target or bracketing")
    v = list(map(Q, conservative["coefficients"]))
    robust = robust_prices(cells, intervals, v, corners)
    rho = [max(Q(0), dot(cell_features(p), v)) for p in [(1,0,0,2),(0,1,0,2),(0,0,1,2)]]
    return {"mesh": mesh, "fixed_point_scale": CONV_SCALE, "edges": list(map(str, EDGES)),
            "positive_volume_bad_cells": len(cells), "distinct_feature_rows": len(weight_system(cells)[0]),
            "original_rows_1_to_10_units_K_over_2": list(LI_VALUES),
            "signed_payoffs_A_B_M_P": list(map(str, chen_cost())),
            "switch_cap": 4, "certificates_conservative_optimistic": certificates,
            "class_optimum_enclosure": Interval(lower, upper).export(),
            "continuous_optimum_certificate": robust,
            "guaranteed_ratio_to_wave1_at_least": str(lower*Q(6392,111)),
            "rho_on_triples_with_second_at_least_one_third": list(map(str, rho))}


@cache
def small_triples(a, e, n):
    """Mass of ordered triples with smallest >=e and largest <a, a<=1/2."""
    if a <= THIRD or e >= THIRD:
        return point(0)
    left, mid = max(e, 1-2*a), (1-a)/2
    volume = point(0)
    if left < mid:
        def box(x, y):
            return (log_bounds(a/(1-x-a)).lo/(y*(1-y)),
                    log_bounds(a/(1-y-a)).hi/(x*(1-x)))
        volume = darboux(left, mid, n, box)
    return volume + triple_volume(max(left, mid), THIRD, lambda t: t, n)


def large_complement_triples(a, n):
    e = 1-2*a
    if 2*e >= a:
        return point(0)
    def at(t):
        return log_bounds((a-t)*(1-2*t)/((1-a)*t)).times(1/(t*(1-t)))
    return darboux(e, a/2, n, lambda l, r: (at(r).lo, at(l).hi))


def blind_upper(a, mesh, pair_credit=False):
    """Upper Darboux sum for dimensions >=4 in the small-singleton minorant."""
    e = 1-2*a
    edge = ceil_q(a*mesh)
    smallest = math.floor(e*mesh)
    require(smallest > 0, "mesh misses roughness cutoff")
    kmax = int(1/e)
    upper = [0]*(kmax+1)
    for r in range(1, kmax):
        total = mesh-r
        for atom in partitions(total, smallest):
            k = len(atom)
            if not (4 <= k <= kmax and r < k):
                continue
            charge = sum(j < edge for j in atom)-1
            if charge <= 0:
                continue
            # A split is certainly in [a,1-a] when both groups have enough
            # mass even at their lower endpoints. Uncertain boxes are retained.
            sizes = 1
            for j in atom:
                sizes |= sizes << j
            if total >= 2*edge and (sizes >> edge) & ((1 << (total-2*edge+1))-1):
                continue
            scaled_charge = charge*mesh
            if pair_credit and k == 4:
                # Exactly one member of each complementary pair of pairs is
                # below a on a blind box point, even if a singleton is huge.
                first = atom[0]
                scaled_charge -= sum(min(first+j, total-first-j) for j in atom[1:])
            numerator = scaled_charge*eulerian(k-1, r-1)*SCALE
            denominator = math.factorial(k-1)*symmetry(atom)
            upper[k] += (numerator+denominator-1)//denominator
    return [Q(x, SCALE) for x in upper[4:]]


def giant_pair_credit(a, n):
    e = 1-2*a
    if 2*e >= a:
        return point(0)
    def at(t):
        return log_bounds((a-t)/t).times(1/t)
    return darboux(e, a/2, n, lambda l, r: (at(r).lo, at(l).hi))


def five_prime_loss(a):
    """A five-factor transfer with at most unit density loss on the giant triples."""
    r = a/2
    return (5*r-1)**2/(40*r*r*(1-2*r)) if r > Q(1, 5) else Q(0)


def five_moment_check():
    atom, length = (18, 19, 20, 21, 22), 100
    changes = Counter({atom: 1, (length,): -6})
    for x, y in itertools.combinations(atom, 2):
        changes[tuple(sorted((x, y, length-x-y)))] -= 1
    for x in atom:
        changes[(x, length-x)] += 3
    moments = Counter()
    for p, v in changes.items():
        for q, mult in subpartitions(p):
            require(not 44 <= sum(q) <= 50, "five-factor transfer hits Type II")
            if sum(q) <= 50:
                moments[q] += mult*v
    require(not any(moments.values()), "five-factor transfer changed a Type I moment")
    return {"labelled_seed_out_of_100": list(atom), "theta": "1/2", "band": ["11/25", "1/2"],
            "removed_prime_mass_per_seed": "6", "tested_visible_patterns": len(moments)}


def half_transfer_grid(length, gamma, a):
    """Check the arithmetic half-band formula on a full finite moment LP."""
    e = 1-2*a
    atoms = partitions(length)
    ref = {p: Q(length, symmetry(p)) for p in atoms}
    columns, delta = {}, Counter()
    for p in atoms:
        sums = 1
        for j in p:
            sums |= sums << j
        if any((sums >> k) & 1 for k in range(ceil_q(a*length), length//2+1)):
            continue
        columns[p] = {q: m for q, m in subpartitions(p) if sum(q) <= gamma*length}
        if len(p) == 3 and max(p) < a*length:
            mass = ref[p]
            delta[p] -= mass
            delta[(length,)] -= 2*mass
            for j in p:
                delta[(j, length-j)] += mass
    require(delta.keys() <= columns.keys(), "moved a hit atom")
    require(all(ref[p]+v >= 0 for p, v in delta.items()), "negative transfer")
    patterns = sorted(set().union(*(col.keys() for col in columns.values())))
    dual = {}
    for q in patterns:
        if sum(q) < a*length:
            medium = sum(j >= e*length for j in q)
            if medium <= 1:
                dual[q] = (-1)**len(q)
    blind_reference_value = Q(0)
    for p, col in columns.items():
        price = sum(dual.get(q, 0)*m for q, m in col.items())
        require(price <= int(len(p) == 1), "small-divisor minorant")
        blind_reference_value += ref[p]*price
    rows = [[col.get(q, 0) for col in columns.values()] for q in patterns]
    moved = [delta[p] for p in columns]
    require(all(dot(row, moved) == 0 for row in rows), "transfer moment")
    # Solve independently as well. Look up columns only on the free atoms.
    original = [ref[p] for p in columns]
    b = [dot(row, original) for row in rows]
    c = [int(len(p) == 1) for p in columns]
    activity, x = packing_lp([list(col)+[-v for v in col] for col in zip(*rows)], c, b+[-v for v in b])
    best = 1+delta[(length,)]
    require(dot(activity, b+[-v for v in b]) == dot(c, x) == best == blind_reference_value,
            "independent LP and transfer differ")
    return {"length": length, "theta": str(gamma), "tau1": str(a), "tau2": "1/2",
            "atom_count": len(atoms), "blind_atoms": len(columns), "value": str(best), "exact_gap": "0",
            "primal_delta_by_partition": {",".join(map(str, p)): str(v) for p, v in delta.items() if v},
            "dual_price_by_pattern": {",".join(map(str, q)): str(v) for q, v in dual.items() if v}}


def rough_slice(n):
    """Extra rough-moment oracle: independently solve the three-factor transport problem."""
    e, theta = Q(13, 50), HALF
    rows = {}
    for a in (THIRD, Q(7, 20), Q(3, 8), Q(2, 5), HALF):
        volume = small_triples(a, e, n)
        value = point(1) + volume.times(-2)
        length = 100
        atoms = partitions(length, ceil_q(e*length))
        ref = [Q(length, symmetry(p)) for p in atoms]
        def hit(p):
            return any(a*length <= sum(q) <= HALF*length for q, _ in subpartitions(p))
        free = [j for j, p in enumerate(atoms) if not hit(p)]
        cols = [[1]+[atoms[j].count(i) for i in range(ceil_q(e*length), int(theta*length)+1)]
                for j in free]
        b = [dot(col, [ref[j] for j in free]) for col in zip(*cols)]
        obj = [int(len(atoms[j]) == 1) for j in free]
        y, x = packing_lp([col+[-v for v in col] for col in cols], obj, b+[-v for v in b])
        finite = dot(obj, x)
        require(finite == max(0, 1-2*sum(ref[j] for j in free if len(atoms[j]) == 3)), "rough transfer")
        rows[str(a)] = {"continuum": value.export(), "grid_100": str(finite),
                        "grid_gap": str(finite-dot(y, b+[-v for v in b]))}
    return {"extra_input": "exact Type I moments AFTER rough restriction",
            "epsilon": str(e), "theta": str(theta), "tau2": "1/2", "by_tau1": rows}


@cache
def fd_family(t, n):
    def enclosure(l, r):
        return (log_bounds(t/(1-t-l)).lo/(r*(1-r)),
                log_bounds(t/(1-t-r)).hi/(l*(1-l)))
    return point(1)+darboux(1-2*t, HALF, n, enclosure).times(-2)


def arithmetic_case(gamma, a, b, n):
    """Continuous arithmetic bounds. Nonmatching certificates stay visible."""
    test = fm_asymptotic(gamma, a, b)
    if test["forced_one"]:
        return {"status": "exact", "formula": "1", "enclosure": point(1).export(), "FM_test": test}
    if b == HALF and THIRD <= a <= Q(2, 5) and gamma <= 1-a:
        value = point(1)+small_triples(a, Q(0), n).times(-2)
        return {"status": "exact", "formula": "1-2*T(a)", "enclosure": value.export(), "FM_test": test}
    if Q(1,4) < a <= Q(2,7) and gamma == 1-a and b == 1-2*a:
        return {"status": "exact", "formula": "Ford--Maynard 2.6", "enclosure": fd_family(a,n).export(),
                "FM_test": test}
    s = min(a, 1-gamma)
    upper = max(Q(0), 1-2*small_triples(s, Q(0), n).lo-five_prime_loss(s))
    if upper == 0:
        return {"status": "exact", "formula": "0", "enclosure": point(0).export(), "FM_test": test}
    lower = Q(0)
    if b == HALF:
        # Monotonicity in the Type I level and band; these rounded-down costs
        # are checked against the full Darboux certificates in arithmetic_slices.
        if a <= Q(2,5):
            lower = max(lower, 1-2*small_triples(a, Q(0), n).hi)
        for endpoint, bound in HALF_POSITIVE_CERTIFICATES:
            if a <= endpoint:
                lower = max(lower, bound)
    t = max(a, (1-b)/2, 1-gamma, Q(1,4))
    if t <= Q(2,7):
        # [t,1-2t] fits inside the supplied band and needs level only 1-t.
        t = t if t > Q(1,4) else Q(2,7)
        lower = max(lower, fd_family(t, n).lo)
    require(lower <= upper, "inconsistent arithmetic bounds")
    return {"status": "bounds", "enclosure": Interval(lower, upper).export(), "FM_test": test}


HALF_POSITIVE_CERTIFICATES = ((Q(43,100), Q("0.2614")), (Q(87,200), Q("0.0425")),
                              (Q(11,25), Q("0.05")), (Q(441,1000), Q("0.023")))


def arithmetic_slices(n):
    gammas = [HALF, Q(3, 5), Q(2, 3), Q(7, 10), Q(3, 4), Q(4, 5), Q(9, 10)]
    edge = {str(g): str(half_edge(g)) for g in gammas}
    for g in gammas:
        for i in range(1, 500):
            a = Q(i, 1000)
            require(fm_asymptotic(g, a, HALF)["forced_one"] == (a <= half_edge(g)), "half-edge")
    family = {}
    for t in (Q(13, 50), Q(3, 11), Q(2, 7)):
        family[str(t)] = fd_family(t, n).export()
    exact = {str(a): (point(1)+small_triples(a, Q(0), n).times(-2)).export()
             for a in (THIRD, Q(7, 20), Q(3, 8), Q(2, 5))}
    upper_lower = {}
    for a in (Q(43, 100), Q(87, 200), Q(11, 25), Q(441, 1000),
              Q(4741, 10000), Q(19, 40), Q(119, 250)):
        transfer = point(1)+small_triples(a, Q(0), n).times(-2)
        loss = five_prime_loss(a)
        improved = transfer+point(-loss)
        row = {"one_minus_twice_triple_volume": transfer.export(),
               "five_factor_additional_prime_loss": str(loss), "joint_transfer_before_clipping": improved.export(),
               "prime_upper_bound": point(max(0, improved.hi)).export()[1]}
        if a <= Q(87, 200):
            giant = large_complement_triples(a, n)
            higher = blind_upper(a, 160)
            lower = max(0, transfer.lo-giant.hi-sum(higher))
            row.update({"four_or_more_upper_mesh": 160, "charge_upper_by_k_from_4": list(map(str, higher)),
                        "giant_triple_mass": giant.export(), "prime_lower_bound": point(lower).export()[0]})
        elif a <= Q(441, 1000):
            giant = giant_pair_credit(a, n)
            higher = blind_upper(a, 240, pair_credit=True)
            lower = max(0, transfer.lo-giant.hi-sum(higher))
            row.update({"four_or_more_upper_mesh": 240, "charge_upper_by_k_from_4": list(map(str, higher)),
                        "dual_pair_credit": "x+y for x+y<a", "giant_triple_net_charge": giant.export(),
                        "prime_lower_bound": point(lower).export()[0]})
        else:
            row["prime_lower_bound"] = "0"
        upper_lower[str(a)] = row
    for a, bound in HALF_POSITIVE_CERTIFICATES:
        require(Q(upper_lower[str(a)]["prime_lower_bound"]) > bound, "lower threshold certificate")
    require(Q(upper_lower["4741/10000"]["prime_upper_bound"]) == 0, "upper threshold certificate")
    finite_checks = [half_transfer_grid(L, g, a) for L, g, a in
                     ((16, HALF, Q(3, 8)), (20, Q(3, 5), Q(2, 5)), (24, Q(5, 8), Q(3, 8)))]
    return {"hypotheses": "Ford--Maynard (I), (II), (w), comparison axioms and exact endpoints",
            "arithmetic_cases_at_twelfths": {
                f"{g},{a},{b}": arithmetic_case(Q(g,12), Q(a,12), Q(b,12), n)
                for g in range(6,12) for b in range(1,7) for a in range(b)},
            "tau2_half_max_tau1_for_asymptotic": edge,
            "C_minus_on_(1-t,[t,1-2t])": family,
            "half_band_exact_region": {"conditions": "1/3 <= a <= 2/5; 1/2 <= theta <= 1-a",
                "formula": "1-2*nu_3{max(alpha)<a}", "by_tau1": exact,
                "unrestricted_grid_primal_dual_and_independent_simplex": finite_checks},
            "theta_half_tau2_half_bounds_by_tau1": upper_lower,
            "five_factor_moment_check": five_moment_check(),
            "theta_half_tau2_half_sup_positive_tau1_enclosure": ["441/1000", "4741/10000"],
            "general_strict_positivity_boundary": None,
            "strict_positivity_boundary_note": "No global continuous certificate in this work."}


NORMALIZATION = "K_N = 2 C(N) N/log(N)^2; nu_1=1; rough reference = u*omega(u)"
RAW_MODEL = {"all_bands_prime_minimum": "0",
             "witness": "nu minus its unit prime atom; arithmetic finite-error rows are lost"}


def switching_parity():
    return {"primal_multiplier_on_rough_strata": "1+(-1)^k", "joint_grid_multiplier": "1-(-1)^(k+l)",
            "dual_minorant": "0", "prime_optimum_in_cap_model": "0",
            "global_P1_or_P2_switching_optimum": None,
            "ten_original_rows_on_same_witness": parity_input_check()}


def results(length, n, mesh):
    return {
        "normalization": NORMALIZATION,
        "raw_simplex_nonnegative_extended_moments": RAW_MODEL,
        "finite_grid_model_1": finite_diagram(length),
        "arithmetic_model_1": arithmetic_slices(n),
        "rough_oracle_comparison": rough_slice(n),
        "model_2_parity": switching_parity(),
        "B2_variable_weight": chen_b2(n),
        "multistep_variable_weight_with_published_inputs": enhanced_chen(mesh),
    }


def replay(data):
    require(data["normalization"] == NORMALIZATION and
            data["raw_simplex_nonnegative_extended_moments"] == RAW_MODEL, "normalization or raw model")
    book = data["finite_grid_model_1"]
    length = book["length"]
    grid = FactorGrid(length)
    cases = book["cases"]
    expected = {f"{t},{a},{b}" for t, a, b in grid_cells(length)}
    require(set(cases) == expected and book["atom_count"] == len(grid.atoms), "incomplete phase diagram")
    for key, cert in cases.items():
        grid.verify(*map(int, key.split(",")), cert)
    grid.verify_parity(length-2)
    require(data["model_2_parity"] == switching_parity(), "switching parity certificate")
    n = data["B2_variable_weight"]["panels_per_piece"]
    require(data["B2_variable_weight"] == chen_b2(n), "B2 integration")
    multi = data["multistep_variable_weight_with_published_inputs"]
    require(multi == enhanced_chen(multi["mesh"], multi["certificates_conservative_optimistic"],
                                  multi["continuous_optimum_certificate"]["corner_witnesses"]), "multistep integration")
    require(data["arithmetic_model_1"] == arithmetic_slices(n), "arithmetic slices")
    require(data["rough_oracle_comparison"] == rough_slice(n), "rough oracle slice")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    op = parser.add_mutually_exclusive_group()
    op.add_argument("--verify", type=Path, metavar="JSON")
    op.add_argument("--case", nargs=3, metavar=("LEVEL", "TAU1", "TAU2"),
                    help="rational exponents, e.g. 1/2 1/3 1/2, on the specified grid")
    op.add_argument("--arithmetic-case", nargs=3, metavar=("LEVEL", "TAU1", "TAU2"),
                    help="continuous arithmetic certificates for a positive-width band")
    op.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    parser.add_argument("--length", type=int, default=12)
    parser.add_argument("--panels", type=int, default=4096)
    parser.add_argument("--mesh", type=int, default=16384)
    args = parser.parse_args()
    if args.verify:
        count = replay(json.loads(args.verify.read_text()))
        print(f"Verified {count} rational LP certificates, parity, arithmetic slices and both Chen enclosures.")
    elif args.case:
        theta, a, b = map(Q, args.case)
        require(HALF <= theta < 1 and 0 < a <= b <= HALF, "case outside domain")
        g = FactorGrid(args.length)
        indices = int(theta*g.length), ceil_q(a*g.length), int(b*g.length)
        print(json.dumps({"grid_indices": indices, "certificate": g.solve(*indices)}, indent=2))
    elif args.arithmetic_case:
        require(args.panels > 0, "panels must be positive")
        print(json.dumps(arithmetic_case(*map(Q, args.arithmetic_case), args.panels), indent=2))
    else:
        require(args.panels > 0, "panels must be positive")
        data = results(args.length, args.panels, args.mesh)
        args.output.write_text(json.dumps(data, indent=2, ensure_ascii=False)+"\n")
        print(f"Wrote {len(data['finite_grid_model_1']['cases'])} exact grid LPs to {args.output}")


if __name__ == "__main__":
    main()
