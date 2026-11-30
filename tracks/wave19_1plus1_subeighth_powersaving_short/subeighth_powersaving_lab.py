"""Exact face enumeration for the AM4 signed short-window and two-prime exponent estimates."""

import argparse
import json
from collections import namedtuple
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

C = F(1, 5)
BOUNDARY = F(3, 5) * C
RESULT = Path(__file__).with_name("results.json")


def check(ok, what, *data):
    if not ok:
        raise ArithmeticError(f"{what}: {data}")


def dot(row, point):
    return sum(a*x for a, x in zip(row, point))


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
        "short middle strip": lambda p: p[0]+F("2.5")*(p[2]+2*p[1])-2*y(p),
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



def linear_cell(names, inequalities, budgets):
    """An inequality is supplied as an affine residual required to be <= 0."""
    point = namedtuple("Point", names)
    zero = point(*(F(0) for _ in names))
    basis = [point(*(F(i == j) for i in range(len(names)))) for j in range(len(names))]
    facets = []
    for function in inequalities.values():
        constant = function(zero)
        facets.append((tuple(function(e) - constant for e in basis), -constant))
    record = vertex_record(facets, {label: lambda x, f=f: f(point(*x))
                                    for label, f in budgets.items()})
    record.update(coordinates=names, facet_labels=list(inequalities))
    return record


def short_geometry(count):
    names = ["p", "h", "t", "n"] + [f"m{i+1}" for i in range(count)]
    total = lambda x: sum(x[3:])
    bounds = {
        "nonnegative modulus exponent": lambda x: -x.p,
        "strict margin closure": lambda x: C + 10**6*x.p - x.h,
        "upper short scale": lambda x: x.h - F(1, 4),
        "stationary lower height": lambda x: 1-x.h-x.t,
        "stationary upper height": lambda x: x.t-1,
        "nonnegative tiny group": lambda x: -x.n,
        "tiny group cap": lambda x: x.n-2*x.p,
        "first large factor": lambda x: x.h-2*x.p-x.m1,
        "dyadic lower length": lambda x: 1-x.p/100-total(x),
        "dyadic upper length": lambda x: total(x)-1-x.p/100,
    }
    for i in range(count-1):
        bounds[f"ordered factors {i+1} and {i+2}"] = lambda x, i=i: x[4+i]-x[5+i]
    threshold = lambda x: x.h + x.t/2 - 20*x.p
    if count == 4:
        return {"two_pairs": linear_cell(names, bounds, {
            "pair with tiny group": lambda x: x.n+x.m1+x.m2-threshold(x),
            "other pair": lambda x: x.m3+x.m4-threshold(x),
        })}
    split = lambda x: 1+x.p-x.m3-threshold(x)
    high = linear_cell(names, bounds | {"high test": split}, {
        "single": lambda x: x.m3-threshold(x),
        "complement": lambda x: x.n+x.m1+x.m2-threshold(x),
    })
    low = linear_cell(names, bounds | {"low test": lambda x: -split(x)}, {
        "height": lambda x: x.t-F(4, 3)+2*x.h-45*x.p,
        "squared length": lambda x: 2*x.m3-x.t-42*x.p,
        "largest complementary mean": lambda x: x.n+x.m2+x.m3-F(81, 100),
        "small level height": lambda x: x.t-F(94, 100),
    })
    return {"two_group_covariance": high, "occupied_windows": low}


def window_cells():
    # Here d = log_Y |beta|; M*N has exponent z.
    names = ["p", "h", "u", "d", "t", "l"]
    base = {
        "p nonnegative": lambda x: -x.p,
        "scale slack": lambda x: C+10**6*x.p-x.h,
        "h cap": lambda x: x.h-F(1, 4),
        "q at least one": lambda x: -x.u,
        "q cap": lambda x: x.u-x.p,
        "wide-arc exclusion": lambda x: 4*x.p-x.u-x.d-x.h,
        "Dirichlet upper offset": lambda x: x.u+x.d+x.p,
        "stationary bottom": lambda x: 1+x.d-x.p/2-x.t,
        "stationary top": lambda x: x.t-1-x.d-x.p/3,
        "nonnegative length": lambda x: -x.l,
    }
    covariance = linear_cell(names, base | {
        "longer side": lambda x: x.l-x.h-x.t/2+20*x.p}, {
        "diagonal T": lambda x: x.u+x.t-1+x.p/30+3*x.p/5,
        "diagonal length": lambda x: x.u+x.l-1+x.p/30+3*x.p/5,
        "two height terms": lambda x: x.u+x.t-1-x.d-x.h+x.p/30+x.p,
        "two length terms": lambda x: x.u+x.p/100-x.d-x.h+x.p/30+x.p,
        "mixed terms": lambda x: x.u+x.l+x.t/2-1-x.d-x.h+x.p/30+x.p,
    })
    type_two = linear_cell(names, base | {
        "lower Type II size": lambda x: 2*x.p-x.l,
        "upper Type II size": lambda x: x.l-x.h+2*x.p}, {
        "hybrid times": lambda x: x.u+x.t-1+2*x.p/3,
        "inverse group": lambda x: -x.l+2*x.p/3,
        "cross length": lambda x: x.l+x.t-1-x.d-x.h+2*x.p/3,
        "off wide arc": lambda x: -x.u-x.d-x.h+2*x.p/3,
    })
    small_pair = linear_cell(names, base | {"tiny factor": lambda x: x.l-2*x.p}, {
        "joint fourth moments time": lambda x: x.u+x.t-1+2*x.p/3,
        "joint fourth moments length": lambda x: x.l+x.t-1-x.d-x.h+2*x.p/3,
    })
    return {"covariance": covariance, "Type_II": type_two, "one_or_two_smooth": small_pair}


def critical_polytope():
    """The positive linear combination below gives the affine hull exactly.

    Coordinates are h,t,m1,m2,f1,f2,f3,R. Eliminate m3=1-m1-m2
    and F=f1+f2+f3. Every residual is <=0. A strictly positive relation
    means every facet is tight. The common intersection has rank eight.
    """
    def residuals(x):
        h, t, a, b, f, g, k, r = x
        c = 1-a-b
        level = f+g+k
        return [C-h, a-b, b-c, c+t/2+h-1, 1-r-2*level,
                *[r+h-1+4*v for v in (f, g, k)],
                *[r-t-1+m+6*(level-v) for m, v in zip((a,b,c), (f,g,k))]]
    names = ["lower h", "m1 <= m2", "m2 <= m3", "low-height side",
             "failure mass", "variance 1", "variance 2", "variance 3",
             "reflection 23", "reflection 13", "reflection 12"]
    basis = [tuple(F(i == j) for i in range(8)) for j in range(8)]
    zero = (F(0),)*8
    offsets = residuals(zero)
    rows = [(tuple(residuals(e)[i]-offset for e in basis), -offset)
            for i, offset in enumerate(offsets)]
    # Three times the sum of the variance tests, plus the three reflection
    # tests, twelve mass tests, six split tests, and the two ordering steps.
    weights = [15, 2, 4, 6, 12, 3, 3, 3, 1, 1, 1]
    for j in range(9):
        check(sum(w * (a[j] if j < 8 else b) for w,(a,b) in zip(weights, rows)) == 0,
              "positive dependence", j)
    record = vertex_record(rows, {})
    witness = list(map(str, [C,F(14,15),F(1,3),F(1,3),F(1,10),F(1,10),F(1,10),F(2,5)]))
    check(record["vertices"] == [witness] and record["active_facets"] == [list(range(11))],
          "unique limiting failure face")
    record.update(coordinates=["h","tau","m1","m2","f1","f2","f3","R"],
                  facet_labels=names, positive_dependence=weights)
    return record


def full_perturbed_failure():
    """Enumerate the joint failure inequalities before projecting out the levels."""
    names = ["p", "h", "t", "m1", "m2", "m3", "f1", "f2", "f3", "R"]
    total_level = lambda x: x.f1+x.f2+x.f3
    bounds = {
        "p nonnegative": lambda x: -x.p,
        "scale margin": lambda x: C+10**6*x.p-x.h,
        "m1 <= m2": lambda x: x.m1-x.m2,
        "m2 <= m3": lambda x: x.m2-x.m3,
        "residual height": lambda x: x.m3+x.h+x.t/2-1-21*x.p,
        "failure mass": lambda x: 1-25*x.p-x.R-2*total_level(x),
        "dyadic lower length": lambda x: 1-4*x.p-x.m1-x.m2-x.m3,
    }
    for index in range(3):
        bounds[f"variance {index+1}"] = (
            lambda x, i=index: x.R+x.h-1+4*x[6+i]-130*x.p)
        bounds[f"reflection complementary to {index+1}"] = (
            lambda x, i=index: x.R-x.t-1+x[3+i]+6*(total_level(x)-x[6+i])-2*x.p)
    cell = linear_cell(names, bounds, {})
    weights = [14998386,15,2,4,6,12,3,3,1,3,1,3,1]
    rows = [list(map(F,row)) for row in cell["facets"]]
    for j in range(len(names)+1):
        check(sum(w*row[j] for w,row in zip(weights,rows,strict=True)) == 0,
              "full perturbed positive dependence", j)
    check(len(cell["vertices"]) == 1 and len(cell["active_facets"][0]) == len(bounds),
          "full perturbed singleton")
    cell["positive_dependence"] = weights
    return cell


def perturbed_failure():
    # Project to p,h,t,F after summing the three occupied-bin inequalities
    # and three complementary reflection inequalities; no independence assumed.
    names = ["p","h","t","Fsum"]
    return linear_cell(names, {
        "p nonnegative": lambda x: -x.p,
        "scale margin": lambda x: C+10**6*x.p-x.h,
        "h cap": lambda x: x.h-F(1,4),
        "low-cell height": lambda x: x.t-F(4,3)+2*x.h-45*x.p,
        "three window variances": lambda x: 3*x.h-465*x.p-2*x.Fsum,
        "three complementary reflections": lambda x: 6*x.Fsum-3*x.t+1-85*x.p,
    }, {"strictly positive p excluded": lambda x: x.p,
        "supercritical scale excluded": lambda x: x.h-C})


def schedule(theta):
    a = min(theta-BOUNDARY, F(1,100))
    if a <= 0:
        return {"strict": False, "reason": "No strict margin in this schedule."}
    y, b = F(3,5)+a, BOUNDARY+a
    order = 4*(a.denominator+1)
    omega = a/10**12
    # Keep very small savings symbolic; avoid materializing 2^j for a tiny input margin.
    prefactor = omega/(16*10**10*(order+1))
    check(order*a >= 4 and C < b/y < F(1,4) and b <= theta, "scale schedule", theta)
    check(b-C*y == 4*a/5 and (5*b-y)/2 == 2*a, "two linear margins")
    check(a/5 > omega and 4*F(1,10**5)+F(1,8*10**5)<F(1,50), "bulk overhead")
    check(100*omega/(order+1) < min(3*a/5,F(9,10),F(1,20)), "derivative overhead")
    return {"strict": True, "a": str(a), "y": str(y), "b": str(b), "h": str(b/y),
            "derivative_order": order,
            "d_a": {"prefactor": str(prefactor), "power_of_two": -order}}


def diagnostic_values():
    m, h, t = F(1,3), F(37,159), F(142,159)
    check(h+t/2-2*m == F(2,159), "old equality point")
    check(3*(t-m)-t == F(125,159), "ordinary reflected cube")
    h, t, f, measure = C, F(14,15), F(1,10), F(2,5)
    b = h+t-1
    check(b == F(2,15) and measure+6*f == 1, "occupied-window witness mass")
    check(measure+b+4*f == t and measure+b+8*f == 4*m, "two variance equalities")
    check(measure == t+2*m-12*f and 2*m == h+t/2, "reflection and grouping")
    check(2*(F(3,5))-F(5,2)*(F(3,5)-BOUNDARY)==0, "short peripheral middle strip")
    return {"old_point_two_group_margin": "2/159", "ordinary_dual_cube_excess": "125/159",
            "window_width_at_new_point": str(b), "critical_bulk_slope_deficit": "0",
            "central_character_middle_strip_threshold_only": "17/30",
            "long_equal_fifths_larger_group": [str(max(F(i,5),1-F(i,5))) for i in range(6)],
            "long_five_equal_chord_length_exponent": "(y-3/5)/2",
            "holder_reciprocals": ["1/4","1/4","1/2"],
            "actual_off_diagonal_powers_U1_F2_F3": [1,2,2]}


def run():
    constants, central = central_checks()
    cells = {"short_triple": short_geometry(3), "short_quadruple": short_geometry(4),
             "window": window_cells(), "failure": {"full_limiting": critical_polytope(),
                                                     "full_perturbed": full_perturbed_failure(),
                                                     "with_losses_projected": perturbed_failure()},
             "long_factor_grouping": grouping_cells(), "high_offset_physical": physical_cells(),
             "progression_denominators": slope_cells(), "peripheral_strips": arc_cells(),
             "central_height": {"middle_and_outer": central}}
    coordinates = {
        "long_factor_grouping": ["largest", "second_largest"],
        "progression_denominators": ["Q", "denominator", "eta"],
        "peripheral_strips": ["a", "lambda", "k"],
        "central_height": ["a", "joint_height"],
    }
    for group, names in coordinates.items():
        for cell in cells[group].values():
            cell["coordinates"] = names
    cells["long_factor_grouping"]["first_prefix_crossing"]["coordinates"] = ["prefix", "step"]
    for key, names in {
        "tangent": ["a", "frozen", "smaller_smooth"],
        "coordinate_in_two_smooth": ["a", "frozen", "smaller_smooth"],
        "physical_bilinear": ["a", "larger_group"],
        "single_poisson": ["a", "complement", "k"],
        "single_derivative": ["a", "complement", "k"],
        "derivative_test": ["a", "length", "phase_size", "loss"],
    }.items():
        cells["high_offset_physical"][key]["coordinates"] = names
    flat = [cell for group in cells.values() for cell in group.values()]
    for cell in flat:
        check(cell["vertices"], "nonempty cell", cell)
        for point, active in zip(cell["vertices"], cell["active_facets"], strict=True):
            check(len(active)>=len(point), "vertex rank", point, active)
    samples = [BOUNDARY, BOUNDARY+F(1,10**12), F(121,1000), F(1,8), F(3,23),
               F(2,15), F(37,265), F(1)]
    return {"threshold": str(BOUNDARY), "strict": True, "critical_short_h": str(C),
            "critical_long_y": "3/5", "cells": cells, "central_detector_margins": constants,
            "diagnostics": diagnostic_values(), "sample_windows": {str(t): schedule(t) for t in samples},
            "counts": {"cells": len(flat), "vertex_occurrences": sum(len(c["vertices"]) for c in flat),
                       "active_facet_occurrences": sum(sum(map(len,c["active_facets"])) for c in flat)},
            "encoding": "A facet is a coefficient row followed by an inclusive upper bound. Active indices are zero-based. d_a = prefactor * 2^power_of_two."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = run()
    serialized = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        RESULT.write_text(serialized)
    elif args.verify:
        check(RESULT.read_text() == serialized, "stored certificate differs")
        print("Verified", result["counts"], "strict threshold", result["threshold"])
    else:
        print(serialized, end="")


if __name__ == "__main__":
    main()
