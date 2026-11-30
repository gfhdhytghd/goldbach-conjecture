"""Exact face enumeration for the AK4 short-interval exponent estimates."""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

C = F(37, 159)
BOUNDARY = F(2, 3) * C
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


def vertex_record(points, functions):
    if not points:
        return {"vertices": [], "maxima": {}}
    maxima = {}
    for name, fun in functions.items():
        value, point = max((fun(x), x) for x in points)
        check(value <= 0, name, value, point)
        maxima[name] = {"value": str(value), "at": list(map(str, point))}
    return {"vertices": [list(map(str, x)) for x in points], "maxima": maxima}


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
        cells["low"] = vertex_record(vertices(base+[low]), {
            "height above 49m_i/20": lambda x: max(x[-1]-F(49, 20)*m for m in x[:-1])})
        cells["middle"] = vertex_record(vertices(base+[reverse(low), mid_top]), {
            "discrete first": lambda x: 4*x[0]-4*C-x[-1]/2,
            "discrete second": lambda x: x[-1]/2+5*x[0]/2-11*C/2})
        high = reverse(mid_top)
    else:
        cells["pointwise"] = vertex_record(vertices(base+[quad_top]), {
            "exponent pair": lambda x: (x[-1]-C)/14+5*x[0]/7-C})
        high = reverse(quad_top)
    for count in range(j):
        bounds = base+[high]
        for i in range(1, j):
            inactive = edge(0, (i, j), (j, -1))
            bounds.append(inactive if i < j-count else reverse(inactive))

        def penalty(x):
            return sum(max(0, j*m-x[-1]) for m in x[1:-1])

        cells[f"continuous_{count}_excess_terms"] = vertex_record(vertices(bounds), {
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
        small = vertices(common + [e(0, (2, 1), (0, -slope))])
        large = vertices(common + [e(0, (0, slope), (2, -1))])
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
        cells[f"length_{int(small_s)}_term_{int(first)}"] = vertex_record(vertices(bounds), {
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


def central_constants():
    shift, vc = F(1, 10000), F(1, 10**7)
    values = {"growth": F("4.45")*F(".341")/100+F(2, 10**9)-F(".016"),
              "detect": F(".08")*(vc/shift-1)+F(".045")+F(".016"),
              "Gram": F(".04")*(2*vc/shift-1)+F(".005")+F(".016"),
              "density": F(".16")*10/9-F(".18"),
              "repulsion": F("2.01")*F(".341")/(1-6*vc)-F(".70"),
              "long regular": F(".20")+F("1.05")*F(".70")-1,
              "short regular": F(".20")+F("1.05")*F(".01")-F(2, 3)}
    check(all(x<0 for x in values.values()), "central", values)
    return {k: str(v) for k, v in values.items()}


def peripheral_corners():
    cases = []
    for a in (F(0), F(1, 100)):
        y, b, w, l = F(2, 3)+a, BOUNDARY+a, a/10**8, a/10**20
        v, g = w/10**5, l/8
        check(b-C*y >= 10**6*l and b < y/4 and 1-y+2*w < F(".34"), "schedule")
        check(v/50 >= 4*l+g and w/2000 >= 2*v+4*l+g, "peripheral overhead")
        for k in (w-2*l, y-b+8*l):
            for conductor in (F(0), l):
                cgl_delta = F(7, 3)*conductor+2*k-F(30, 13)*(conductor+k)
                check(conductor <= k and cgl_delta == (conductor-12*k)/39 <= 0,
                      "character density in the stationary range")
            deficits = (2*y-F("2.01")*(k+2*l), 2*y-F("2.5")*(k+2*l), y-k-2*l)
            check(min(deficits) >= F(1, 25), "short density", deficits)
            for u in (v, F(1, 5), F(1, 2), F(1)):
                for slope in (F("2.01"), F("2.5")):
                    check((slope*(k+2*l)-2*y)*u <= -u/25, "Gram strip")
                if u >= F(1, 2):
                    check(k+2*l-2*y*u <= -F(1, 25), "total strip")
            cases.append({"a": str(a), "k": str(k), "short_deficits": list(map(str, deficits))})
        for m in (F(1, 2), F(2, 3)):
            check(y-m >= a and y-1+m >= F(1, 6), "physical bilinear lengths")
        for f in (w/2, F(1)):
            j = F(1, 7)
            check(max(-j/128, (f-8*j)/254, -f/128) <= -w/300, "derivative")
    return cases


def run():
    triple, quad = smooth_cells(3), smooth_cells(4)
    t, m = F(142, 159), F(1, 3)
    check(t/2+5*m/2-11*C/2 == 0 == 5*m/2-9*C/2+2*(3*m-t), "active intersection")
    check(t>F(49, 20)*m and 1-C<t<1, "active height")
    cap = F(1, 100)
    samples = {}
    for theta in (BOUNDARY, BOUNDARY+F(1, 10**36), F(17, 107), F(7, 43), F(1, 6),
                  F(17, 100), F(2, 11), F(3, 16), F(8, 41), F(1, 5), F(1, 4), F(1)):
        a = min(theta-BOUNDARY, cap)
        y, b = F(2, 3)+a, BOUNDARY+a
        samples[str(theta)] = {"a": str(a), "b": str(b), "y": str(y), "h": str(b/y),
                               "positive_rate": str(a/(16*10**20)) if a>0 else None}
        if a:
            check(0<a and b<=theta and b/y>C and y>F(2, 3), "tiled target", theta)
    return {"critical_short": str(C), "critical_output": str(BOUNDARY),
            "active_triple": {"m": str(m), "tau": str(t), "old_budget": "0", "continuous_budget": "0"},
            "d3_cells": triple, "d4_cells": quad, "level_cells": level_cells(),
            "shift_cells": shift_cells(), "d1_d2_typeII_diagonal_corner_checks": energy_corners(),
            "central_exponents": central_constants(), "peripheral_extrema": peripheral_corners(),
            "old_density_critical_line_excess_over_total": {
                str(A): str(A/2-1) for A in (F(5, 2), F(12, 5), F(7, 3), F(30, 13))},
            "old_two_zero_output_with_new_minor": str(C/(1+C)),
            "old_short_slope_y_over_b": {str(A): str(A/(A-2))
                for A in (F(5, 2), F(12, 5), F(7, 3), F(30, 13))},
            "sample_windows": samples,
            "scope": "Exact vertices of the indicated closed exponent cells; amplitude and product integral estimates are proved in the manuscript."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true")
    group.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = run()
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        RESULT.write_text(data)
    elif args.verify:
        check(RESULT.read_text() == data, "stored certificate mismatch")
        names = ("d3_cells", "d4_cells", "level_cells", "shift_cells")
        cells = [cell for name in names for cell in result[name].values()]
        print(f"Verified {len(cells)} closed cells, {sum(len(c['vertices']) for c in cells)} vertex incidences and all schedule checks.")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
