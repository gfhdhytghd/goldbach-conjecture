#!/usr/bin/env python3
"""Continuous half-window certificates for 119/262 <= a_* <= 58/127.

Replay the published witnesses with --verify results.json. Only --search uses SciPy.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations, groupby
import json
from math import ceil, comb, factorial, floor, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "wave2_harman_lp_duality"))
from harman_lp_solver import eulerian, log_bounds, small_triples

SCALE = 10**12


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sorted_slices(k, lo, total, hi):
    """Nondecreasing k-tuples in [lo,hi] with prescribed sum."""
    if k == 1:
        if lo <= total <= hi:
            yield (total,)
        return
    for v in range(max(lo, total - (k - 1) * hi), min(hi, total // k) + 1):
        for tail in sorted_slices(k - 1, v, total - v, hi):
            yield (v, *tail)


def duplicates(js):
    return prod(factorial(len(list(g))) for _, g in groupby(js))


def blind_slices(k, mesh, edge, lo, r):
    """Enumerate possible blind boxes; reject whole branches by subsums."""
    forbidden = [0]
    for h in range(1, k + 1):
        left = max(0, edge - max(0, r - k + h))
        right = mesh - edge - min(h, r)
        forbidden.append(((1 << (right - left + 1)) - 1) << left if right >= left else 0)

    def visit(js, lower, remaining, masks):
        n = k - len(js)
        options = (remaining,) if n == 1 else range(lower, remaining // n + 1)
        for j in options:
            if j < lower:
                continue
            nxt = (1,) + tuple(
                (masks[h] if h < len(masks) else 0) | (v << j) for h, v in enumerate(masks, 1)
            )
            if any(v & f for v, f in zip(nxt, forbidden)):
                continue
            if n == 1:
                yield (*js, j), nxt
            else:
                yield from visit((*js, j), j, remaining - j, nxt)

    yield from visit((), lo, mesh - r, (1,))


def merge_intervals(intervals):
    out = []
    for lo, hi in sorted(intervals):
        if out and lo <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


def can_fragment(js, mesh, a, r):
    """Necessary condition for a giant to be a coagulation of a fundamental seed."""
    small, giant = js[:-1], js[-1]
    # Integer units 1/(mesh*a.denominator). The giant is split into 2 or 3 pieces.
    d = a.denominator
    first = a.numerator * mesh
    last = d * mesh - first
    forbidden = []
    for h in range(1, len(small) + 1):
        for subset in combinations(small, h):
            j = sum(subset)
            lo = first - (j + max(0, r - len(js) + h)) * d
            hi = last - (j + min(h, r)) * d
            if lo <= hi:
                forbidden.append((lo, hi))
    # Endpoints of removed intervals are included in the outer cover. Merging
    # touching forbidden intervals is safe here since a closed window is hit.
    allowed = []
    start = 0
    for lo, hi in merge_intervals(forbidden):
        if lo >= start and start <= first:
            allowed.append((start, min(lo, first)))
        start = max(start, hi)
    if start <= first:
        allowed.append((start, first))
    targets = (giant * d, (giant + min(1, r)) * d)
    ranges = allowed
    for _ in (2, 3):
        ranges = merge_intervals((u + x, v + y) for u, v in ranges for x, y in allowed)
        if any(u <= targets[1] and targets[0] <= v for u, v in ranges):
            return True
    return False


def deficit_key(sub, step):
    return tuple(j // step for j in sub)


def template(js, bins_step, edge):
    """Constant and coefficients of the Möbius-extended price on a blind slice.

    q(empty)=1. Every nonempty visible bin pattern has its own deficit -q.
    A tuple with a giant has convolution q(the small remainder).
    """
    k = len(js)
    small = tuple(j for j in js if j < edge)
    if len(small) < k:
        return 0, ((deficit_key(small, bins_step), -1),)
    terms = Counter()
    constant = 0
    for h in range(k):
        for sub in combinations(js, h):
            if sum(sub) >= edge:
                continue
            sign = (-1) ** h
            constant += sign
            for i in sub:
                terms[(i // bins_step,)] += sign
            for i, j in combinations(sub, 2):
                terms[(i // bins_step, j // bins_step)] -= sign
            for m in range(3, h + 1):
                for ss in combinations(sub, m):
                    terms[deficit_key(ss, bins_step)] -= (-1) ** (h - m)
    return constant, tuple(sorted((p, c) for p, c in terms.items() if c))


@cache
def open_quadrature(n):
    """Integrate degree < n exactly on [0,1], with rational interior nodes."""
    nodes = [Q(i + 1, n + 1) for i in range(n)]
    out = []
    for i, x in enumerate(nodes):
        poly = [Q(1)]
        for j, y in enumerate(nodes):
            if i != j:
                poly = [(a - b * y) / (x - y) for a, b in zip([0] + poly, poly + [0])]
        weight = sum(b / Q(d + 1) for d, b in enumerate(poly))
        out.append((x, weight))
    return out


@cache
def clipped_section(k, r, h, cap):
    """Slice volume after imposing one small-subsum inequality."""
    value = Q(0)
    for j in range(max(0, r - k + h), min(h, r, ceil(cap))):
        width = min(Q(1), cap - j)
        for u, w in open_quadrature(k - 1):
            v = j + u * width
            value += width * w * spline(h, v) * spline(k - h, r - v)
    return value


@cache
def scaled_section(k, r, h, left, cutoff, mesh):
    return ceil(mesh * SCALE * clipped_section(k, r, h, cutoff - left))


def full_slice_mass(js, r, whole, multiplicity):
    """Upper integral of the convex reciprocal product by its mean over the vertices."""
    # The coefficient of x^r in the product of ((j+1) + j*x) supplies
    # all r-increment reciprocal products with a common denominator.
    coefficients = [1] + [0] * r
    for i, j in enumerate(js, 1):
        for h in range(min(i, r), 0, -1):
            coefficients[h] = (j + 1) * coefficients[h] + j * coefficients[h - 1]
        coefficients[0] *= j + 1
    denominator = multiplicity * comb(len(js), r) * prod(j * (j + 1) for j in js)
    return (whole * coefficients[r] + denominator - 1) // denominator


def dual_boxes(a, rough, mesh, bins, by_dim):
    """Upper mass and coefficient rows on every candidate interior slice."""
    require(mesh % bins == 0 and mesh * rough >= 1, "invalid dual mesh")
    edge, lo = ceil(a * mesh), floor(rough * mesh)
    mass = Counter()
    for k in by_dim:
        # Any subset whose left sum < a has at most this many indices.
        require(
            min(k, (edge - 1) // lo) <= (1 - 2 * a) * mesh, "ambiguous small-subset orientation"
        )
        for r in range(1, k):
            whole = ceil(Q(mesh * eulerian(k - 1, r - 1) * SCALE, factorial(k - 1)))
            cutoff = a * mesh
            below = (1 << edge) - 1
            for js, masks in blind_slices(k, mesh, edge, lo, r):
                if js[-1] >= edge and not can_fragment(js, mesh, a, r):
                    continue
                f = template(js, mesh // bins, edge)
                if f == (0, ()):
                    continue
                vol = whole
                for h in range(1, k):
                    left = (masks[h] & below).bit_length() - 1
                    if left >= 0 and left + min(r, h) > cutoff:
                        vol = min(vol, scaled_section(k, r, h, left, cutoff, mesh))
                # A concave log-product takes its minimum at a vertex. The r
                # unit increments cost least on the r largest left coordinates.
                multiplicity = duplicates(js)
                if k <= 4 and vol == whole:
                    mass[f] += full_slice_mass(js, r, whole, multiplicity)
                else:
                    den = multiplicity * prod(j + (i >= k - r) for i, j in enumerate(js))
                    mass[f] += (vol + den - 1) // den
    return mass


def dual_search(a, rough, meshes, bins):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    mass = Counter()
    for k, mesh in enumerate(meshes, 2):
        mass.update(dual_boxes(a, rough, mesh, bins, [k]))
    keys = sorted({p for _, terms in mass for p, _ in terms})
    ids = {key: i for i, key in enumerate(keys)}
    rows, cols, vals = [], [], []
    rhs = []
    for i, (b, terms) in enumerate(mass):
        rhs.append(-b)
        for key, n in terms:
            rows.append(i)
            cols.append(ids[key])
            vals.append(n)
    matrix = coo_matrix((vals, (rows, cols)), shape=(len(mass), len(keys))).tocsr()
    objective = np.array(list(mass.values()), dtype=float) / SCALE @ matrix
    sol = linprog(-objective, A_ub=matrix, b_ub=rhs, bounds=(0, 8), method="highs")
    require(sol.success, sol.message)
    prices = {key: Q(max(0, round(z * 10**8)), 10**8) for key, z in zip(keys, sol.x)}
    # G(empty)=1, G(single)=-2, all other G=0 has margin at least one.
    excess = max(Q(0), max(b + sum(n * prices[p] for p, n in terms) for b, terms in mass))
    if excess:
        prices = {
            key: (z + excess * (2 * len(key) - 1)) / (1 + excess) for key, z in prices.items()
        }
    print(
        "dual search",
        float(1 + sum(b * m for (b, _), m in mass.items()) / SCALE - sol.fun),
        len(mass),
        len(keys),
        flush=True,
    )
    return {
        "a": str(a),
        "rough": str(rough),
        "bins": bins,
        "prices": {" ".join(map(str, p)): str(z) for p, z in prices.items() if z},
    }


def dual_check(cert, meshes):
    a, rough, bins = Q(cert["a"]), Q(cert["rough"]), cert["bins"]
    require(Q(1, 2) - a <= rough <= 1 - 2 * a, "FM equivalent window")
    prices = {tuple(map(int, p.split())): Q(z) for p, z in cert["prices"].items()}
    require(all(z >= 0 for z in prices.values()), "negative deficit")
    require(len(meshes) == int(1 / rough) - 1, "missing dimensions")
    parts = []
    for k, mesh in enumerate(meshes, 2):
        mass = dual_boxes(a, rough, mesh, bins, [k])
        loss = Q(0)
        for (b, terms), m in mass.items():
            charge = -b - sum(n * prices.get(p, 0) for p, n in terms)
            require(charge >= 0, f"violated dimension {k}, pattern {b, terms}, charge {charge}")
            loss += Q(m, SCALE) * charge
        parts.append(loss)
    return {
        "meshes": meshes,
        "charge_upper_by_dimension": list(map(str, parts)),
        "C_lower": str(1 - sum(parts)),
    }


@cache
def spline(n, z):
    """Density of the sum of n independent U[0,1] variables."""
    if z <= 0 or z >= n:
        return Q(0)
    return sum(
        (-1) ** i * comb(n, i) * (z - i) ** (n - 1) for i in range(floor(z) + 1)
    ) / factorial(n - 1)


def spline_upper(n, l, h):
    # Symmetry and unimodality under convolution with U[0,1].
    return spline(n, max(l, min(h, Q(n, 2))))


def seed_columns(a, mesh, k):
    """Whole slices on which every d-subset is small (k=2d+1)."""
    d = (k - 1) // 2
    # Removing a singleton leaves two disjoint d-sets. Sum of largest d
    # is at least t_max + (d-1)*(1-t_max)/(k-1).
    lo = floor(mesh * (1 - 2 * a))
    hi = floor(mesh * ((k - 1) * a - d + 1) / (k - d))
    for r in range(1, k):
        for js in sorted_slices(k, lo, mesh - r, hi):
            if sum(js[-d:]) + min(d, r) <= a * mesh:
                yield js


@lru_cache(maxsize=65536)
def five_layout(js, mesh, a):
    """Identify every large pair in a whole blind five-slice."""
    r = mesh - sum(js)
    edge = floor(a * mesh)
    if js[-1] + 1 > edge:
        return None
    large = []
    for i, j in combinations(range(5), 2):
        v = js[i] + js[j]
        if v + min(2, r) <= edge:
            continue
        if mesh - r - v + min(3, r) > edge:
            return None
        large.append((i, j))
    return tuple(large)


def five_columns(a, mesh, asymmetric):
    if not asymmetric:
        yield from seed_columns(a, mesh, 5)
        return
    for r in range(1, 5):
        for js in sorted_slices(5, ceil((1 - 2 * a) * mesh), mesh - r, floor(a * mesh) - 1):
            if five_layout(js, mesh, a) is not None:
                yield js


@cache
def projected_changes(k, small_pairs, small_triples, sign):
    """Mobius inversion on the downward-closed family of visible labelled marks."""
    marks = [(), *((i,) for i in range(k)), *small_pairs, *small_triples]
    sets = {p: frozenset(p) for p in marks}
    changes = {
        p: -sign * sum((-1) ** (len(q) - len(p)) for q in marks if sets[p] <= sets[q])
        for p in marks
    }
    for p in marks:
        require(
            sign + sum(changes[q] for q in marks if sets[p] <= sets[q]) == 0,
            "nonzero marked transport moment",
        )
    return changes


@cache
def seed_changes(k, large):
    pairs = tuple(p for p in combinations(range(k), 2) if p not in large)
    if k == 7:
        triples = tuple(combinations(range(k), 3))
    else:
        triples = tuple(tuple(i for i in range(k) if i not in p) for p in large)
    sign = -1 if k == 7 or len(large) == 4 else 1
    changes = projected_changes(k, pairs, triples, sign)
    gain = -changes[()]
    require(gain == (20 if k == 7 else abs(6 - 2 * len(large))), "prime transfer coefficient")
    require(all(v >= 0 for p, v in changes.items() if len(p) == 1), "semiprime withdrawal")
    return gain, [(p, -v) for p, v in changes.items() if len(p) >= 2 and v and (k == 5 or v < 0)]


def debits(js, mesh, a):
    k = len(js)
    large = () if k == 7 else five_layout(js, mesh, a)
    require(large is not None, "five-slice crossed a chamber wall")
    gain, charges = seed_changes(k, large)
    terms = Counter()
    for positions, cost in charges:
        terms[tuple(js[i] for i in positions)] += cost
    return gain, terms


def coeffs(js, mesh, terms):
    k = len(js)
    r = mesh - sum(js)
    den = spline(k, Q(r))
    return {p: n * duplicates(p) * mesh ** len(p) / den for p, n in terms.items()}


def largest_product(js, spare):
    """Max product of j_i+u_i, 0<=u_i<=1, sum u_i=spare."""
    value = Q(1)
    for j, g in groupby(js):
        n = len(list(g))
        inc = min(n, spare)
        value *= (j + Q(inc, n)) ** n
        spare -= inc
    return value


def density_cap(js, mesh):
    k = len(js)
    r = mesh - sum(js)
    return spline(k, Q(r)) * mesh / (duplicates(js) * largest_product(js, r))


@cache
def fourth_donors(a, mesh, div):
    """Outer Darboux control of the semiprime withdrawals from all blind four-seeds."""
    single = defaultdict(Counter)
    count = 0
    edge = ceil(a * mesh)
    for r in (1, 2, 3):
        for js, _ in blind_slices(4, mesh, edge, floor((1 - 2 * a) * mesh), r):
            if js[-1] >= edge:
                continue
            edges = [(i, j) for i, j in combinations(range(4), 2) if js[i] + js[j] < edge]
            if len(edges) != 3:
                continue
            # The density is at most the reciprocal of the minimum product at a vertex.
            minprod = prod(j + (i >= 4 - r) for i, j in enumerate(js))
            w = Q(ceil(Q(mesh * mesh, duplicates(js) * minprod) * 10**15), 10**15)
            count += 1
            changes = projected_changes(4, tuple(edges), (), -1)
            require(
                changes[()] == 0 and all(changes[e] == 1 for e in edges), "four-factor transport"
            )
            for i, j in enumerate(js):
                single[j][r] += w * max(0, -changes[(i,)])
    semiratio = Q(0)
    for j, terms in single.items():
        for sub in range(div):
            v = Q(j, mesh) + Q(sub + 1, div * mesh)
            require(v <= Q(1, 2), "nonmonotone semiprime density")
            load = sum(
                coef * spline_upper(3, Q(r) - Q(sub + 1, div), Q(r) - Q(sub, div))
                for r, coef in terms.items()
            )
            semiratio = max(semiratio, load * v * (1 - v))
    scale = 1 / max(Q(1), semiratio)
    return {
        "outer_slices": count,
        "scale": str(scale),
        "semiprime_max_withdrawal_fraction": str(semiratio * scale),
    }


@lru_cache(maxsize=100000)
def pair_deposit(a, mesh, div, p, sub):
    """Interior intervals of legal splits of the giant, uniform across a projected pair cell."""
    if len(p) != 2:
        return Q(0)
    i, j = p
    e = 1 - 2 * a
    z0, z1 = Q(sub, div), Q(sub + 1, div)
    s0 = Q(i + j, mesh) + z0 / mesh
    if s0 >= a:
        return Q(0)
    # Only pairs with sum < a and individual coordinates >= e are billed.
    xl = max(e, Q(i + max(0, z0 - 1), mesh))
    yl = max(e, Q(j + max(0, z0 - 1), mesh))
    xh = (i + min(Q(1), z1)) / mesh
    yh = (j + min(Q(1), z1)) / mesh
    big_hi = 1 - s0
    big_lo = 1 - min(a, Q(i + j, mesh) + z1 / mesh)
    left = max(e, big_hi - a)
    right = big_lo / 2
    intervals = [(left, right)] if left < right else []
    for low, high in ((a - xh, 1 - a - xl), (a - yh, 1 - a - yl)):
        pieces = []
        for l, u in intervals:
            if l < min(u, low):
                pieces.append((l, min(u, low)))
            if max(l, high) < u:
                pieces.append((max(l, high), u))
        intervals = pieces
    xy = largest_product(p, z1) / mesh**2
    return sum(
        (log_bounds(u * (big_hi - l) / (l * (big_hi - u))).lo for l, u in intervals), Q(0)
    ) / (xy * big_hi)


def deposit(a, mesh, div, p, sub, scale):
    return scale * pair_deposit(a, mesh, div, p, sub) if scale else Q(0)


def needs_seed_cap(js, mesh, a):
    if len(js) == 7:
        return True
    large = five_layout(js, mesh, a)
    require(large is not None, "five-slice crossed a chamber wall")
    return len(large) == 4


@cache
def section_controls(k, h, r, sub, div):
    """Bernstein coefficients of the conditional section on one knot subinterval."""
    n = k - h
    x = Q(r) - Q(sub, div)
    y = x - Q(1, div)
    v0, v1 = spline(n, x), spline(n, y)
    if h == 3:
        require(n == 2, "linear controls require two free coordinates")
        return v0, v1
    # Common degree four for B3 and B5. Endpoint derivatives and midpoint
    # determine all five coefficients exactly, including degree elevation.
    b1 = v0 - (spline(n - 1, x) - spline(n - 1, x - 1)) / (4 * div)
    b3 = v1 + (spline(n - 1, y) - spline(n - 1, y - 1)) / (4 * div)
    b2 = (16 * spline(n, (x + y) / 2) - v0 - 4 * b1 - 4 * b3 - v1) / 6
    controls = (v0, b1, b2, b3, v1)
    require(min(controls) >= 0, "negative section control")
    return controls


@lru_cache(maxsize=100000)
def residual_cap(p, mesh, sub, div):
    upper_product = largest_product(p, Q(sub + 1, div)) / mesh ** len(p)
    end = (sum(p) + Q(sub + 1, div)) / mesh
    # Until the marked sum reaches 1/2, increasing an active coordinate at
    # the expense of the larger complement increases their combined product.
    # Beyond 1/2, bound the two factors separately at opposite strip ends.
    upper_complement = 1 - end if end <= Q(1, 2) else 1 - end + Q(1, mesh * div)
    return 1 / (upper_product * upper_complement)


@lru_cache(maxsize=100000)
def capacity_controls(p, mesh, sub, div):
    """Affine lower support of the reference density on an entire sum strip."""
    degree = 4 if len(p) == 2 else 1
    mid = Q(2 * sub + 1, 2 * div)
    spare = mid
    for j, g in groupby(p):
        n = len(list(g))
        if spare < n:
            moving = j + spare / n
            break
        spare -= n
    remaining = mesh - sum(p) - mid
    value = Q(mesh ** (len(p) + 1)) / (largest_product(p, mid) * remaining)
    slope = value * (1 / remaining - 1 / moving)
    controls = tuple(
        value + slope * (Q(sub, div) + Q(v, degree * div) - mid) for v in range(degree + 1)
    )
    require(min(controls) > 0, "invalid tangent lower bound")
    return controls


def seed_search(a, mesh, div, use_seven=True, use_four=True, asymmetric=True):
    import numpy as np
    from scipy.sparse import coo_matrix, bmat, eye
    from scipy.optimize import linprog

    keys = list(five_columns(a, mesh, asymmetric))
    if use_seven:
        keys.extend(seed_columns(a, mesh, 7))
    gains = []
    groups = {}
    rr, cc, vv = [], [], []
    for j, js in enumerate(keys):
        gain, terms = debits(js, mesh, a)
        gains.append(gain)
        for p, coef in coeffs(js, mesh, terms).items():
            g = (p, len(js), mesh - sum(js))
            rr.append(groups.setdefault(g, len(groups)))
            cc.append(j)
            vv.append(float(coef / mesh ** len(p)))
    A1 = coo_matrix((vv, (rr, cc)), shape=(len(groups), len(keys))).tocsr()
    rr, cc, vv = [], [], []
    cells = {}
    rhs = [0] * len(groups)
    scale = Q(fourth_donors(a, mesh, div)["scale"]) if use_four else Q(0)
    for (p, k, r), j in groups.items():
        for sub in range(len(p) * div):
            for v, z in enumerate(section_controls(k, len(p), r, sub, div)):
                if not z:
                    continue
                key = (p, sub, v)
                if key not in cells:
                    cells[key] = len(cells)
                    cap = capacity_controls(p, mesh, sub, div)[v] + deposit(
                        a, mesh, div, p, sub, scale
                    )
                    rhs.append(float(cap / mesh ** (len(p) - 2)))
                rr.append(cells[key])
                cc.append(j)
                vv.append(float(z))
    A2 = coo_matrix((vv, (rr, cc)), shape=(len(cells), len(groups))).tocsr()
    A = bmat([[A1, -eye(len(groups))], [None, A2]], format="csr")
    # The LP seed variables are mass times mesh^2; the rows are scaled by arity.
    bounds = [
        (0, float(mesh**2 * density_cap(js, mesh)) if needs_seed_cap(js, mesh, a) else None)
        for js in keys
    ]
    sol = linprog(
        -np.array(gains + [0] * len(groups)),
        A_ub=A,
        b_ub=rhs,
        bounds=bounds + [(None, None)] * len(groups),
        method="highs",
    )
    require(sol.success, sol.message)
    masses = {js: Q(floor(z * SCALE / mesh**2), SCALE) for js, z in zip(keys, sol.x) if z > 0}
    for js in masses:
        if needs_seed_cap(js, mesh, a):
            masses[js] = min(masses[js], density_cap(js, mesh))
    cert = {
        "a": str(a),
        "mesh": mesh,
        "div": div,
        "use_four": use_four,
        "masses": {" ".join(map(str, p)): str(z) for p, z in masses.items() if z},
    }
    # Scale all witnesses down to repair any LP tolerance in a row.
    over = seed_check(cert, constraints_only=True)
    if over > 1:
        cert["masses"] = {p: str(Q(z) / over) for p, z in cert["masses"].items()}
    print("seed search", len(keys), len(masses), -sol.fun / mesh**2, flush=True)
    return cert


def seed_check(cert, constraints_only=False, panels=8192):
    a, mesh, div = Q(cert["a"]), cert["mesh"], cert["div"]
    require(
        Q(3, 7) < a < Q(1, 2) and mesh > 0 and div > 0 and 2 <= (1 - 2 * a) * mesh,
        "seed parameters",
    )
    require(projected_changes(3, (), (), -1)[()] == -2, "three-factor transport")
    loads = defaultdict(lambda: defaultdict(Q))
    total = Counter()
    classes = Counter()
    for p, z in cert["masses"].items():
        js = tuple(map(int, p.split()))
        w = Q(z)
        k = len(js)
        r = mesh - sum(js)
        d = (k - 1) // 2
        require(
            k in (5, 7) and tuple(sorted(js)) == js and js[0] > 0 and 0 < r < k and w > 0,
            "seed slice",
        )
        if k == 7:
            require(sum(js[-d:]) + min(d, r) <= a * mesh, "seven-slice intersects the window")
        if needs_seed_cap(js, mesh, a):
            require(w <= density_cap(js, mesh), "negative seed overdraw")
        gain, terms = debits(js, mesh, a)
        if k == 7:
            require(gain == 20 and all(t >= 0 for t in terms.values()), "seven-factor debit sign")
        if k == 5 and five_layout(js, mesh, a):
            require(js[0] >= ceil((1 - 2 * a) * mesh), "uncovered donor cutoff")
        for p, coef in coeffs(js, mesh, terms).items():
            loads[p][(k, r)] += coef * w
        total[k] += w
        classes[k, gain] += w
    donors = fourth_donors(a, mesh, div) if cert.get("use_four", False) else {}
    scale = Q(donors.get("scale", 0))
    ratios = Counter()
    for p, terms in loads.items():
        h = len(p)
        for sub in range(h * div):
            controls = zip(
                *(
                    tuple(t * v for v in section_controls(k, h, r, sub, div))
                    for (k, r), t in terms.items()
                )
            )
            credit = deposit(a, mesh, div, p, sub, scale)
            # Each of these two lower functions is valid across the whole strip.
            # Keep the sharper complete set of bounds for this strip.
            billed = tuple(map(sum, controls))
            constant_ratio = max(billed) / (residual_cap(p, mesh, sub, div) + credit)
            tangent_ratio = max(
                z / (cap + credit)
                for z, cap in zip(billed, capacity_controls(p, mesh, sub, div), strict=True)
            )
            ratios[h] = max(ratios[h], min(constant_ratio, tangent_ratio))
    over = max(ratios.values(), default=Q(0))
    if constraints_only:
        return over
    require(over <= 1, "projected reference capacity exceeded")
    triple = small_triples(a, Q(0), panels)
    pre = 1 - 2 * triple.lo - sum(gain * w for (_, gain), w in classes.items())
    return {
        "panels_per_triple_piece": panels,
        "triple_mass_lower": str(triple.lo),
        "seed_mass_by_dimension": {str(k): str(total[k]) for k in (5, 7)},
        "neutral_four_donors": donors,
        "masses_by_seed_and_gain": {f"{k},{g}": str(w) for (k, g), w in sorted(classes.items())},
        "max_capacity_fractions_by_marked_arity": {
            str(h): str(z) for h, z in sorted(ratios.items())
        },
        "before_prime_clipping_upper": str(pre),
        "before_prime_clipping_without_seven_upper": str(pre + 20 * total[7]),
        "C_upper": str(max(0, pre)),
    }


def chen_table_check():
    """Rebuild the analytic upper capacities used by the separate Lean certificate."""
    import re
    from harman_lp_solver import cell_features, cell_masses, chen_cost

    path = HERE.parents[1] / "lean/HarmanSieveLP/HarmanSieveLP/ChenConstantCert.lean"
    lean = path.read_text().split("def rows : List Row := [", 1)[1].split("]", 1)[0]
    encoded = {}
    for values in re.findall(r"⟨([^⟩]+)⟩", lean):
        b, s, t, cap = map(Q, values.split(","))
        require((b, s, t) not in encoded, "duplicate Lean capacity row")
        encoded[b, s, t] = cap
    cells, intervals = cell_masses(16384)
    caps = Counter()
    for cell, interval in zip(cells, intervals, strict=True):
        _, b, s, t = cell_features(cell)
        caps[b, s, t] += 4 * interval.hi
    require(encoded == dict(caps) and len(caps) == 65 and len(cells) == 102, "Lean capacity table")
    A, B, M, P = chen_cost()
    value = (
        3 * A + B + M + P - sum(cap * max(0, 3 + b + s + t) for (b, s, t), cap in caps.items())
    ) / 4
    require(
        value == Q(116160309433467791, 157874062500000000) and value >= Q(7357783, 10**7),
        "Chen dual objective",
    )
    return {
        "mesh": 16384,
        "count_regions": len(cells),
        "grouped_capacity_rows": len(caps),
        "dual_value": str(value),
        "claimed_lower": "7357783/10000000",
    }


def assemble(positive, meshes, restricted, zero):
    pos_bound = dual_check(positive, meshes)
    base_bound = seed_check(restricted)
    zero_bound = seed_check(zero)
    l, r = Q(positive["a"]), Q(zero["a"])
    require(Q(441, 1000) < l < r <= Q(restricted["a"]) < Q(4741, 10000), "threshold ordering")
    require(
        Q(pos_bound["C_lower"]) > 0
        and Q(base_bound["C_upper"]) == 0
        and Q(zero_bound["C_upper"]) == 0,
        "missing strict endpoint certificate",
    )
    require(not restricted["use_four"], "restricted seed family")
    return {
        "model": "Ford--Maynard arithmetic comparison axioms; gamma=1/2, window [a,1/2]",
        "threshold_bracket": [str(l), str(r)],
        "bracket_width": str(r - l),
        "positive": {"witness": positive, "bound": pos_bound},
        "zero_3_5_7_only": {"witness": restricted, "bound": base_bound},
        "zero": {"witness": zero, "bound": zero_bound},
        "chen": chen_table_check(),
    }


def summary(data):
    left, right = map(Q, data["threshold_bracket"])
    return (
        f"a* in [{left}, {right}], width {right - left}. "
        f"C- at left >= {data['positive']['bound']['C_lower']}. C- at right = 0."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--verify", type=Path, metavar="JSON", help="replay all bounds (default: results.json)"
    )
    mode.add_argument(
        "--search", action="store_true", help="rerun HiGHS at the published rational mesh settings"
    )
    parser.add_argument(
        "--output", type=Path, help="write newly searched and verified certificates here"
    )
    args = parser.parse_args()
    if args.output and not args.search:
        parser.error("--output requires --search")
    src = args.verify or HERE / "results.json"
    saved = json.loads(src.read_text())
    positive = saved["positive"]["witness"]
    meshes = saved["positive"]["bound"]["meshes"]
    restricted = saved["zero_3_5_7_only"]["witness"]
    zero = saved["zero"]["witness"]
    if args.search:
        positive = dual_search(Q(positive["a"]), Q(positive["rough"]), meshes, positive["bins"])

        def search_seed(c):
            return seed_search(Q(c["a"]), c["mesh"], c["div"], use_four=c["use_four"])

        restricted, zero = search_seed(restricted), search_seed(zero)
    data = assemble(positive, meshes, restricted, zero)
    if args.search:
        if args.output:
            args.output.write_text(json.dumps(data, indent=2) + "\n")
    else:
        require(data == saved, "stored certificate or reported bound differs from exact replay")
    print(summary(data))


if __name__ == "__main__":
    main()
