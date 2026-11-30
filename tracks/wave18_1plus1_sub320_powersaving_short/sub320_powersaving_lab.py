"""Exact face enumeration for the AL4 short-interval exponent estimates."""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

C = F(37, 159)
BOUNDARY = F(3, 5) * C
RESULT = Path(__file__).with_name("results.json")


def check(ok, what, *data):
    if not ok:
        raise ArithmeticError(f"{what}: {data}")


def dot(row, point):
    return sum(a*x for a, x in zip(row, point))


def equation(n, rhs, terms):
    """Represent a closed half-space dot(row,x) <= rhs."""
    row = [F(0)] * n
    for i, coefficient in terms:
        row[i] += coefficient
    return tuple(row), F(rhs)


def solve(equations):
    matrix = [list(row) + [rhs] for row, rhs in equations]
    n = len(matrix)
    for col in range(n):
        pivot = next((r for r in range(col, n) if matrix[r][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        pivot_value = matrix[col][col]
        matrix[col] = [x / pivot_value for x in matrix[col]]
        for row in range(n):
            if row != col and (multiplier := matrix[row][col]):
                matrix[row] = [x - multiplier*y for x, y in zip(matrix[row], matrix[col])]
    return tuple(row[-1] for row in matrix)


def vertices(constraints):
    n = len(constraints[0][0])
    found = set()
    for active in combinations(constraints, n):
        candidate = solve(active)
        if candidate is not None and all(dot(a, candidate) <= b for a, b in constraints):
            found.add(candidate)
    return sorted(found)


def vertex_record(constraints, functions):
    points = vertices(constraints)
    maxima = {}
    for name, fun in (functions.items() if points else ()):
        value, point = max((fun(x), x) for x in points)
        check(value <= 0, name, value, point)
        maxima[name] = {"value": str(value), "at": list(map(str, point))}
    return {"vertices": [list(map(str, x)) for x in points], "maxima": maxima,
            "facets": [[*map(str, lhs), str(rhs)] for lhs, rhs in constraints],
            "active_facets": [[i for i, (lhs, rhs) in enumerate(constraints)
                               if dot(lhs, x) == rhs] for x in points]}


def smooth_cells(j):
    """Coordinates (m1,...,mj,tau). Include the remainder via sum(mi) <= 1.
    We enlarge the actual domain to m1 >= 1/5 and 2/3 <= tau <= 1.
    Enumerate every active tail in sum(max(0,j*mi-tau)), i >= 2.
    """
    dim = j+1

    def edge(rhs, *terms):
        return equation(dim, rhs, terms)

    base = [edge(-F(1, 5), (0, -1)), edge(-F(2, 3), (j, -1)),
            edge(1, (j, 1)), edge(1, *((i, 1) for i in range(j)))]
    base += [edge(0, (i, 1), (i+1, -1)) for i in range(j-1)]
    low = edge(0, (j, 1), (0, -F(49, 20)))
    mid_top = edge(11*C, (j, 1), (0, 5))
    quad_top = edge(15*C, (j, 1), (0, 10))

    def reverse(inequality):
        row, rhs = inequality
        return tuple(-a for a in row), -rhs

    cells = {}
    if j == 3:
        cells["low"] = vertex_record(base+[low], {
            "height above 49m_i/20": lambda x: max(x[-1]-F(49, 20)*m for m in x[:-1])})
        cells["middle"] = vertex_record(base+[reverse(low), mid_top], {
            "discrete first": lambda x: 4*x[0]-4*C-x[-1]/2,
            "discrete second": lambda x: x[-1]/2+5*x[0]/2-11*C/2})
        high = reverse(mid_top)
    else:
        cells["pointwise"] = vertex_record(base+[quad_top], {
            "exponent pair": lambda x: (x[-1]-C)/14+5*x[0]/7-C})
        high = reverse(quad_top)
    for count in range(j):
        bounds = base+[high]
        for i in range(1, j):
            inactive = edge(0, (i, j), (j, -1))
            bounds.append(inactive if i < j-count else reverse(inactive))

        def penalty(x):
            return sum(max(0, j*m-x[-1]) for m in x[1:-1])

        cells[f"continuous_{count}_excess_terms"] = vertex_record(bounds, {
            "continuous first": lambda x: 4*x[0]-x[-1]-3*C+penalty(x),
            "continuous second": lambda x: 5*x[0]/2-9*C/2+penalty(x)})
    return cells


def level_cells():
    # Coordinates (m,tau,s), where M=Y^m and the raw value is Y^s.
    # In the large branches the pointwise saving excludes s=m.
    e = lambda rhs, *t: equation(3, rhs, t)
    common = [e(-F(1, 5), (0, -1)), e(1, (0, 1)), e(1, (1, 1)),
              e(-F(2, 3), (1, -1)), e(0, (1, 1), (0, -F(49, 20))),
              e(0, (2, -1)), e(-F(1, 2000), (2, 1), (0, -1))]
    cells = {}
    for method, slope in [("GM", F(7, 10)), ("classical", F(3, 4))]:
        small = common + [e(0, (2, 1), (0, -slope))]
        large = common + [e(0, (0, slope), (2, -1))]
        cells[method+"_small"] = vertex_record(small, {
            "fourth moment relative to M^3": lambda x: x[1]+2*x[2]-4*x[0]})
        budgets = {"diagonal relative to M^3": lambda x: 2*x[2]-2*x[0]}
        if method == "GM":
            budgets.update({"length term": lambda x: F(6, 5)*x[0]-2*x[2],
                            "height term": lambda x: x[1]-F(6, 5)*x[0]-2*x[2]})
        else:
            budgets["reflection term"] = lambda x: x[1]+2*x[0]-6*x[2]
        cells[method+"_large"] = vertex_record(large, budgets)
        for branch in ("small", "large"):
            maxima = cells[method+"_"+branch]["maxima"]
            check(maxima and all(F(v["value"]) <= -F(1, 2000) for v in maxima.values()),
                  "uniform sixth moment margin", method, branch)
    return cells


def shift_cells():
    # Coordinates (m, ell, tau). Split both S=min(...) and the two output terms.
    e = lambda rhs, *t: equation(3, rhs, t)
    base = [e(-F(1, 5), (0, -1)), e(F(1, 3), (0, 1)), e(0, (1, -1)),
            e(0, (1, 1), (0, -1)), e(0, (0, 2), (2, -1)), e(1, (2, 1))]
    cells = {}
    for small_s, first in product((False, True), repeat=2):
        # 2m-ell/2 <= tau+ell-m; tau+(5/2)ell <= ell+3m.
        z = 1 if small_s else -1
        u = 1 if first else -1
        bounds = base+[e(0, (0, 3*z), (1, -F(3, 2)*z), (2, -z)),
                       e(0, (0, -3*u), (1, F(3, 2)*u), (2, u))]

        def errors(x):
            m, l, t = x
            s = min(2*m-l/2, t+l-m)
            budget = max(l+3*m, t+5*l/2)
            return (t+2*l+2*m-s-budget, t+3*l+s-2*m-budget, m-s)
        cells[f"length_{int(small_s)}_term_{int(first)}"] = vertex_record(bounds, {
            name: (lambda x, i=i: errors(x)[i])
            for i, name in enumerate(("primal", "dual", "admissible length"))})
    return cells


def energy_corners():
    count = 0
    # Complete triangle in h,p. All other intervals have affine endpoints.
    for h, p in [(C, F(0)), (F(1, 4), F(0)), (F(1, 4), (F(1, 4)-C)/10**6)]:
        for q in (0, p):
            for d in (4*p-h-q, -p-q):
                for tau in (1+d-p/2, 1+d+p/3):
                    for n in (2*p, h-2*p):
                        vals = (q+tau-1, -n, n+tau-1-d-h, -q-d-h)
                        check(max(vals) <= -2*p/3, "Type II", h, p, vals)
                        count += 1
                    for n in (0, 2*p):
                        check(max(q+tau-1, n+tau-1-d-h)+p/12 <= -p/2, "d1/d2")
                        count += 1
                    check(max(tau-1-d-p, -p-q-d-(h-2*p)) <= -2*p/3, "diagonal")
                    count += 1
        check(F(1, 5) < h-2*p and 4*p <= h-2*p and 5*(h-3*p)>1 and
              4*(h-3*p)>F(2, 3) and 1-h>F(2, 3), "decomposition and Taylor ranges")
    return count


def halfspace(rhs, *lhs):
    return tuple(map(F, lhs)), F(rhs)


def flip(plane):
    lhs, rhs = plane
    return tuple(-x for x in lhs), -rhs


def grouping_cells():
    # x,z are the largest and next largest exponents. Zero pads a singleton.
    f = halfspace
    base = [f(0, 0, -1), f(0, -1, 1), f(1, 1, 1)]
    x_small, x_mid = f(F(2, 5), 1, 0), f(F(3, 5), 1, 0)
    pair_small, pair_mid = f(F(2, 5), 1, 1), f(F(3, 5), 1, 1)
    return {
        "single_smooth": vertex_record(base+[flip(x_mid)], {
            "order-six cutoff": lambda p: F(1, 6)-p[0],
            "length deficit at a=0": lambda p: F(1, 5)-(F(3, 5)-1+p[0])}),
        "single_bilinear": vertex_record(base+[flip(x_small), x_mid], {
            "largest grouped side": lambda p: max(p[0], 1-p[0])-F(3, 5)}),
        "pair_bilinear": vertex_record(base+[x_small, flip(pair_small), pair_mid], {
            "largest grouped side": lambda p: max(sum(p), 1-sum(p))-F(3, 5)}),
        "two_smooth": vertex_record(base+[x_small, flip(pair_mid)], {
            "smaller exponent at least 1/5": lambda p: F(1, 5)-p[1],
            "frozen complement at most 2/5": lambda p: 1-sum(p)-F(2, 5)}),
        "tiny_tail": vertex_record(base+[x_small, pair_small], {
            "every subsequent step at most 1/5": lambda p: p[1]-F(1, 5)}),
        "first_prefix_crossing": vertex_record(
            [f(0, -1, 0), f(F(2, 5), 1, 0), f(0, 0, -1), f(F(1, 5), 0, 1),
             f(-F(2, 5), -1, -1)], {
                "prefix and complement": lambda p: max(sum(p), 1-sum(p))-F(3, 5)})
    }


def physical_cells():
    f = halfspace
    base = [f(0, -1, 0, 0), f(F(1, 100), 1, 0, 0)]
    # (a,r,x). x is the smaller of the smooth pair. Other factor is 1-r-x.
    pair = base+[f(0, 0, -1, 0), f(F(2, 5), 0, 1, 0), f(1, 0, 1, 2),
                 f(-F(3, 5), 0, -1, -1), f(-F(1, 5), 0, 0, -1)]
    qsmall = f(F(8, 5), -1, 2, 4)
    length = lambda p: (3*(F(3, 5)+p[0])-1-2*p[1])/4
    qscale = lambda p: p[2]-(1+F(3, 5)+p[0]-2*p[1])/4
    y = lambda p: F(3, 5)+p[0]
    cases = {
        "tangent": vertex_record(pair+[flip(qsmall)], {
            "MSTT lower divisor range": lambda p: p[2]-(y(p)-p[1])-qscale(p),
            "length surplus": lambda p: 3*p[0]/4-length(p),
            "curvature at full denominator": lambda p:
                1-2*p[2]+2*qscale(p)+2*length(p)-y(p),
            "prime scale after freezing": lambda p: 1-p[1]-3*(y(p)-p[1])}),
        "coordinate_in_two_smooth": vertex_record(pair+[qsmall], {
            "coordinate versus tangent length": lambda p: length(p)-(y(p)-p[1]-p[2]),
            "coordinate length surplus": lambda p: 3*p[0]/4-(y(p)-p[1]-p[2])}),
        "physical_bilinear": vertex_record(
            [f(0, -1, 0), f(F(1, 100), 1, 0), f(-F(1, 2), 0, -1), f(F(3, 5), 0, 1)], {
                "shift exponent": lambda p: p[0]-(y(p)-p[1]),
                "summation exponent": lambda p: F(1, 10)+p[0]-(y(p)-1+p[1])})}
    # (a,m,k), with m the complement of a single large smooth variable.
    full = base+[f(0, 0, -1, 0), f(F(2, 5), 0, 1, 0), f(-F(1, 16), 0, 0, -1),
                 f(F(3, 5)-BOUNDARY, -F(8, 10**12), 0, 1)]
    triangle = f(F(12, 5), -3, 4, 2)
    cases["single_poisson"] = vertex_record(full+[triangle], {
        "isolated frequency": lambda p: p[0]/4-p[2]/2,
        "dual triangle": lambda p: p[0]/4+p[1]+p[2]/2-y(p)})
    cases["single_derivative"] = vertex_record(full+[flip(triangle)], {
        "direct length": lambda p: F(1, 5)+p[0]-(y(p)-p[1])})
    # (a,L,f,loss). jL ≥ 2 is checked by j*a ≥ 4 and 2L ≥ a.
    deriv = [f(0, -1, 0, 0, 0), f(F(1, 100), 1, 0, 0, 0), f(0, 1, -2, 0, 0),
             f(1, 0, 1, 0, 0), f(-F(1, 32), 0, 0, -1, 0), f(1, 0, 0, 1, 0),
             f(0, 0, 0, 0, -1), f(0, -1, 0, 0, 100)]
    cases["derivative_test"] = vertex_record(deriv, {
        "2^j/2 times length exponent": lambda p: 3*p[0]/10+p[3]-p[1],
        "2^j-2 times large derivative exponent": lambda p: F(9, 10)+p[2]+p[3]-2,
        "2^j/2 times small derivative exponent": lambda p: F(1, 40)+p[3]-p[2]})
    return cases


def arc_cells():
    # (a,lambda,k). The dilation schedule is contained in this affine envelope.
    f = halfspace
    base = [f(0, -1, 0, 0), f(F(1, 100), 1, 0, 0),
            f(0, 0, -1, 0), f(0, -F(1, 10**22), 1, 0),
            f(0, F(1, 10**12), -2, -1), f(F(3, 5)-BOUNDARY, 0, -8, 1)]
    sigma = f(F(1, 16), 0, 0, 1)
    s = lambda p: F(2, 5)-p[0]+p[2]+2*p[1]
    y = lambda p: F(3, 5)+p[0]
    checks = {
        "short near-one strip": lambda p: F(1, 25)+F("2.01")*(p[2]+2*p[1])-2*y(p),
        "short middle strip": lambda p: F(1, 25)+F("2.5")*(p[2]+2*p[1])-2*y(p),
        "short total count": lambda p: F(1, 25)+p[2]+2*p[1]-y(p),
        "sparse short count slope": lambda p: F("2.01")*(p[2]+2*p[1])-2}
    low = {
        "long normalized height": lambda p: s(p)-F(".47"),
        "near-one derivative in u": lambda p: F("2.01")*s(p)-1,
        "middle derivative sign factor at u=1/5": lambda p: 5*s(p)-2-2*F(1, 5),
        "middle maximum plus a/2-lambda": lambda p: s(p)/2-F(1, 5)-p[2]/2+p[0]/2-p[1],
        "critical-line or left half-plane": lambda p: s(p)-F(1, 2)-p[2]/2+F(1, 16)}
    return {"low": vertex_record(base+[sigma], checks | low),
            "high": vertex_record(base+[flip(sigma)], checks | {
                "bottom stationary exponent": lambda p: F(1, 16)-p[2],
                "top stationary exponent": lambda p: p[2]-F(1, 2)})}


def slope_cells():
    # b=log_X s for a dyadic bin of progression denominators, Q=log_X Q_*.
    # The common additive offset y-r cancels from the two normalized charges.
    # This projection enlarges the feasible interval for eta.
    f = halfspace
    base = [f(0, -1, 0, 0), f(1, 1, 0, 0), f(0, 0, -1, 0),
            f(0, -1, 1, 0), f(0, 0, 0, -1), f(F(1, 100000), 0, 0, 1)]
    small = f(0, -1, 1, 1)
    return {"small_denominator": vertex_record(base+[small], {
                "point charge plus eta": lambda p: p[1]-p[0]+p[2]}),
            "retained_denominator": vertex_record(base+[flip(small)], {
                "quadratic coefficient at most constant": lambda p: 2*(p[1]-p[0]),
                "quadratic coefficient lower deficit": lambda p: 2*(p[0]-p[1]-p[2])})}


def central_checks():
    hc, vc = F(1, 10**6), F(1, 10**9)
    w, U, Z = F(".001"), F(".015"), F(".035")
    margins = {
        "Ford growth": F(".002")-F("4.45")*F(".401")/1000-F(2, 10**12),
        "first shift beyond 0.01": -F(".01")-Z*(vc/hc-1)-U-2*w-F(".002"),
        "Gram shift beyond 0.01": -F(".01")-U*(2*vc/hc-1)-2*w-F(".002"),
        "Graham mean-square budget": 100-(1+2*(Z-U)/w),
        "log-free numerical slope": F(".10")-2*Z*10/9,
        "long repulsion exponent": F(".81")-F("2.01")*F(".401")/(1-6*vc),
        "repulsion prefactor": (1-6*vc)/(8*F(".401"))-F(1, 4),
        "normalized long decay": 1-F("1.05")*F(".81")-F(".10"),
        "normalized short decay": F(3, 5)-F("1.05")*F(".01")-F(".10")}
    check(min(margins.values()) > 0, "central constants", margins)
    # (a,s), s=log_X(Q^2(T+1)); this relaxed height covers both conductors.
    f = halfspace
    base = [f(0, -1, 0), f(F(1, 100), 1, 0), f(0, 0, -1), f(F(2, 5), F(1, 2), 1)]
    bulk = vertex_record(base, {
        "actual long height below envelope": lambda p: 1-(F(3, 5)+p[0])+4*p[0]/10**12
            -(F(2, 5)-p[0]/2),
        "Jutila plus one modulus count and required saving": lambda p:
            (F("2.01")*p[1]-1)*vc+2*p[0]/10**12,
        "Montgomery plus a/4": lambda p: (F("2.5")*p[1]-1)/5+p[0]/4,
        "total count plus omega": lambda p: p[1]-F(1, 2)+p[0]/10**12})
    return {k: str(v) for k, v in margins.items()}, bulk


def moment_witness():
    m, t, R, V = F(1, 3), F(142, 159), F(36, 53), F(17, 318)
    s = V+m/2
    check(t/2+5*m/2-11*C/2 == 0 == 5*m/2-9*C/2+2*(1-t), "active intersection")
    check(R+4*V == t and R+6*V == 3*m and R+8*V < 4*m, "ordinary moments")
    check(R+F(16, 3)*V == (t+6*m)/3, "complementary interpolation")
    check(R <= t+F(24, 5)*m-8*s and R <= t+8*m-12*s, "square large values")
    check(s < F(7, 10)*m and t > F(49, 20)*m and 1-C < t, "low-range checks")
    return {k: str(v) for k, v in dict(m=m, tau=t, measure=R, normalized_level=V,
            raw_level=s, eighth_exponent=R+8*V, critical_moment=R+F(16, 3)*V).items()}


def scheduled_sample(theta):
    a = min(theta-BOUNDARY, F(1, 100))
    if a <= 0:
        return {"strict": False, "reason": "no positive slack in this cover"}
    y, b = F(3, 5)+a, BOUNDARY+a
    j = 4*(a.denominator+1)
    eta = a/(1000*(j+1))
    omega = a/10**12
    s = omega/((j+1)*2**j)
    v = s/10**5
    lam = v/10**5
    g, rate = lam/8, lam/16
    check(b <= theta and C < b/y < F(1, 4) and b-C*y>10**6*lam, "target schedule")
    check(j*a >= 4 and 4*j*eta <= a/100, "derivative loss")
    # Each relative saving exceeds 100s, also for a square root in Type II.
    for gain in (eta, a/4, a/2, 2*3*a/(10*2**j), F(9, 10*(2**j-2)), F(2, 40*2**j)):
        check(gain > 100*s, "physical saving", j)
    check(v/50 > 4*lam+g and s > 2*v+4*lam+g and
          omega/4 > 2*v+6*lam+g and a/2 > 2*v+6*lam+g, "annular overhead")
    check(0 < rate < min(g, lam/2-g, omega/2, b) and F(1, 2)+g < y, "genuine primes")
    prefactor = omega/((j+1)*10**10*16)
    check(rate == prefactor/2**j, "rate encoding")
    return {"strict": True, "a": str(a), "y": str(y), "b": str(b), "short_h": str(b/y),
            "j": j, "eta": str(eta), "d_a": {"prefactor": str(prefactor), "power_of_two": -j}}


def run():
    constant_margins, central = central_checks()
    cells = {"short_triple": smooth_cells(3), "short_quad": smooth_cells(4),
             "short_level": level_cells(), "short_shift": shift_cells(),
             "factor_grouping": grouping_cells(), "physical": physical_cells(),
             "slope_denominators": slope_cells(), "arc_offsets": arc_cells(),
             "central_height": {"long": central}}
    all_cells = [cell for group in cells.values() for cell in group.values()]
    for cell in all_cells:
        for x, active in zip(cell["vertices"], cell["active_facets"], strict=True):
            check(len(active) >= len(x), "vertex incidence", x, active)
    check(all(max(F(n, 5), 1-F(n, 5)) >= F(3, 5) for n in range(6)), "quintuple")
    positive = 3*F(3, 5)*F(1, 3)/(1+F(1, 3))-F(1, 3)-F(1, 10)
    check(positive == F(1, 60), "long strip extrapolation")
    strict_y, low_k, u = F(61, 100), F(1, 5), F(1, 3)
    long_t = 1-strict_y+low_k
    strict_excess = 3*long_t*u/(1+u)-u-low_k/2
    check(long_t < strict_y and strict_excess == F(11, 1200), "strict long-strip counterexample")
    balanced_length = (3*F(3, 5)-1-2*F(1, 3))/4
    balanced_denominator = F(1, 3)-(1+F(3, 5)-2*F(1, 3))/4
    check((balanced_length, balanced_denominator) == (F(1, 30), F(1, 10)),
          "three equal smooth factors")
    check(BOUNDARY == F(37, 265) < F(1, 7) < F(3, 20) < F(74, 477), "boundaries")
    samples = (BOUNDARY, BOUNDARY+F(1, 1000), F(7, 50), F(1, 7), F(3, 20), F(74, 477), F(1))
    return {"threshold": str(BOUNDARY), "critical_y": "3/5", "critical_short_h": str(C),
            "cells": cells, "central_detector_margins": constant_margins,
            "energy_corner_checks": energy_corners(), "critical_short_witness": moment_witness(),
            "peripheral_obstructions": {"balanced_triple_dual_CS_squared_excess_at_y=3/5":
                str(F(2, 3)-F(3, 5)), "single_poisson_worst_case":
                "m < (y+b)/2 before slack and modulus perturbations",
                "long_middle_at_y=3/5,k=1/5,u=1/3": str(positive),
                "long_middle_at_y=61/100,k=1/5,u=1/3": str(strict_excess),
                "balanced_triple_tangent_length": str(balanced_length),
                "balanced_triple_Farey_denominator": str(balanced_denominator),
                "quintuple_larger_group_exponents":
                [str(max(F(n, 5), 1-F(n, 5))) for n in range(6)]},
            "sample_windows": {str(theta): scheduled_sample(theta) for theta in samples},
            "counts": {"cells": len(all_cells),
                       "vertex_occurrences": sum(len(v["vertices"]) for v in all_cells),
                       "active_facet_occurrences": sum(sum(map(len, v["active_facets"]))
                                                       for v in all_cells)},
            "encoding": "Facet rows are coefficients followed by the upper bound. Active facets use zero-based indices. A saving is prefactor * 2^power_of_two."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = run()
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        RESULT.write_text(data)
    elif args.verify:
        check(RESULT.read_text() == data, "stored certificate mismatch")
        counts = result["counts"]
        print(f"Verified {counts['cells']} cells, {counts['vertex_occurrences']} vertex occurrences, "
              f"{counts['active_facet_occurrences']} active facet incidences and "
              f"{result['energy_corner_checks']} energy corner checks.")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
