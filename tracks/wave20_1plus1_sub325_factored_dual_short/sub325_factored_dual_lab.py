"""Exact AN4 exponent certificates and obstructions for binary Goldbach.

The elimination routines and the h=1/5 short-window cells are adapted from
AM4. This file runs by itself. All arithmetic used as evidence is rational.
"""
import argparse
import json
from collections import Counter, namedtuple
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

C = F(1, 5)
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


LONG = F(17, 30)
TARGET = LONG / 5
PREVIOUS = F(3, 25)
CAP = F(1, 100)
OMEGA = F(1, 10**12)
MODULUS = F(1, 10**22)
CGL = F(30, 13)
JUTILA = F(201, 100)


def central_strip():
    # c=log_X(q), t=log_X(T), with fixed cutoff factors included.
    names = ["a", "c", "t"]
    constraints = {
        "positive margin closure": lambda x: -x.a,
        "margin cap": lambda x: x.a-CAP,
        "q at least one": lambda x: -x.c,
        "q at most Pc": lambda x: x.c-OMEGA*x.a,
        "long height lower": lambda x: 1-LONG-x.a-x.t,
        "long height upper": lambda x: x.t-(1-LONG-x.a+2*OMEGA*x.a),
    }
    budgets = {
        "first density base minus second": lambda x: (x.c-12*x.t)/39,
        "common modulus repulsion height": lambda x: x.t+2*OMEGA*x.a-F(217,500),
        "total count on or left of critical line": lambda x:
            2*OMEGA*x.a+x.t-F(1,2)+4*OMEGA*x.a+F(1,16),
        "regular near-one strip beyond detector": lambda x:
            (JUTILA*(x.t+2*OMEGA*x.a)-1)*F(1,10**9)+4*OMEGA*x.a,
    }
    for u in [F(1,5), F(1,2)]:
        budgets[f"first base u={u} with overhead and a/3 margin"] = lambda x, u=u: (
            (F(7,3)*x.c+2*x.t-1)*u+3*OMEGA*x.a+x.a/3)
        budgets[f"second base u={u} with overhead and a/3 margin"] = lambda x, u=u: (
            (CGL*(x.c+x.t)-1)*u+3*OMEGA*x.a+x.a/3)
    return linear_cell(names, constraints, budgets)


def peripheral_strips():
    names = ["a", "l", "k"]
    base = {
        "positive margin closure": lambda x: -x.a,
        "margin cap": lambda x: x.a-CAP,
        "nonnegative modulus exponent": lambda x: -x.l,
        "small modulus exponent": lambda x: x.l-MODULUS*x.a,
        "inner peripheral edge": lambda x: OMEGA*x.a-2*x.l-x.k,
        "outer peripheral edge": lambda x: x.k-(LONG-TARGET+8*x.l),
    }
    bulk = {
        "short near-one strip": lambda x: JUTILA*(x.k+2*x.l)-2*(LONG+x.a)+F(1,25),
        "short middle strip": lambda x: F(5,2)*(x.k+2*x.l)-2*(LONG+x.a)+x.a,
        "short total count": lambda x: x.k+2*x.l-(LONG+x.a)+F(1,25),
    }
    low_tests = {
        "long near-one slope": lambda x: JUTILA*(1-LONG-x.a+x.k+2*x.l)-1,
        "near-one offset pays center and sparse costs": lambda x:
            -x.k/2 + (2*OMEGA/10**5)*x.a + (4+F(1,8))*x.l + OMEGA*x.a/4,
        "long total count u>=1/2": lambda x:
            1-LONG-x.a+x.k+2*x.l-F(1,2)-x.k/2+F(1,15),
        "first base dominance at maximum conductor and minimum height": lambda x:
            x.l-12*(1-LONG-x.a+x.k),
    }
    t = lambda x: 1-LONG-x.a+x.k+x.l
    for u in [F(1,5), F(1,2)]:
        low_tests[f"first base u={u}, overhead and a/3 margin"] = lambda x, u=u: (
            (F(7,3)*x.l+2*t(x)-1)*u-x.k/2+3*x.l+x.a/3)
        low_tests[f"second base u={u}, overhead and a/3 margin"] = lambda x, u=u: (
            (CGL*(x.l+t(x))-1)*u-x.k/2+3*x.l+x.a/3)
        low_tests[f"sharp ideal low envelope at u={u}"] = lambda x, u=u: (
            (CGL*(t(x)-x.l)-1)*u-x.k/2+F(6,13)*x.a+x.k/26)
    return {
        "low": linear_cell(names, base | {"low offsets": lambda x: x.k-x.a/2}, bulk | low_tests),
        "high": linear_cell(names, base | {"high offsets": lambda x: x.a/2-x.k}, bulk | {
            "bilinear lower phase after discarding small differences": lambda x: x.a/4-x.k+x.a/4,
            "upper reciprocal phase exponent with room for constants": lambda x:
                1-LONG-x.a+x.k-1+F(1,10),
        }),
    }


def derivative_cell():
    return linear_cell(["a", "length", "phase", "loss"], {
        "margin closure": lambda x: -x.a,
        "margin cap": lambda x: x.a-CAP,
        "long coordinate": lambda x: x.a/2-x.length,
        "length cap": lambda x: x.length-1,
        "phase lower": lambda x: x.a/8-x.phase,
        "phase upper": lambda x: x.phase-1,
        "loss lower": lambda x: -x.loss,
        "loss upper": lambda x: x.loss-x.a/100,
    }, {
        "length term with a/3 margin": lambda x: x.loss-x.length+x.a/3,
        "upper derivative term with 9/10 margin using j*length>=2":
            lambda x: x.phase+x.loss-2+F(9,10),
        "lower derivative term with a/10 margin": lambda x: -x.phase+x.loss+x.a/10,
    })


def size_cells():
    # Projections used in the proof on ordered lists. beta is a working
    # bilinear upper endpoint; the actual physical y can be strictly larger.
    b = {
        "order-seven threshold": lambda x: F(4,7)-x.beta,
        "upper endpoint": lambda x: x.beta-F(3,5),
    }
    small = b | {
        "nonnegative third": lambda x: -x.third,
        "third <= second": lambda x: x.third-x.second,
        "second <= first": lambda x: x.second-x.first,
        "small largest": lambda x: x.first-F(1,6),
    }
    triple = lambda x: x.first+x.second+x.third
    return {
        "greedy_first_crossing": linear_cell(["beta","prefix","step"], b | {
            "nonnegative prefix": lambda x: -x.prefix,
            "prefix below lower endpoint": lambda x: x.prefix-(1-x.beta),
            "step nonnegative": lambda x: -x.step,
            "step limited by strip width": lambda x: x.step-(2*x.beta-1),
            "cross lower endpoint": lambda x: 1-x.beta-x.prefix-x.step,
        }, {"upper endpoint": lambda x: x.prefix+x.step-x.beta}),
        "small_largest_first_three": linear_cell(["beta","first","second","third"], small, {
            "triple below upper endpoint": lambda x: triple(x)-x.beta}),
        "small_largest_tail": linear_cell(["beta","first","second","third"], small | {
            "triple below lower endpoint": lambda x: triple(x)-(1-x.beta),
        }, {"remaining steps fit": lambda x: x.third-(2*x.beta-1)}),
        "two_labelled_smooth": linear_cell(["beta","first","second"], b | {
            "second at least strip width on closure": lambda x: 2*x.beta-1-x.second,
            "order": lambda x: x.second-x.first,
            "first below balanced range": lambda x: x.first-(1-x.beta),
            "outer smooth large enough": lambda x: F(1,6)-x.first,
        }, {
            "order-seven cutoff on closure": lambda x: F(1,7)-x.second,
            "remaining product exponent nonnegative": lambda x: x.first+x.second-1,
            "outer group fits strictly even with 1/7 allowance": lambda x: x.first+F(1,7)-x.beta,
        }),
    }


def quintuple_cells():
    # R is the lower bound on delta for the raw pair charge. L is its
    # upper bound for the reciprocal phase to have positive X-exponent.
    m = F(4,5)
    R = lambda x: 2*m+x.k-2*x.y
    L = lambda x: 1-x.y+x.k
    box = {
        "central lower endpoint": lambda x: LONG-x.y,
        "AM4 upper endpoint": lambda x: x.y-F(3,5),
        "nonnegative offset": lambda x: -x.k,
        "offset upper envelope": lambda x: x.k-F(1,2),
    }
    base = linear_cell(["y","k"], box, {
        "opposite of coherent excess": lambda x: L(x)-R(x),
        "coherent identity first direction": lambda x: R(x)-L(x)-(F(3,5)-x.y),
        "coherent identity reverse direction": lambda x: F(3,5)-x.y-R(x)+L(x),
        "direct coordinate length": lambda x: x.y-m,
        "negative Poisson triangle excess": lambda x: x.y-m-x.k/2,
        "two-smooth available frozen length minus requirement": lambda x: (3*x.y-1)/2-F(3,5),
    })
    contact = linear_cell(["y","k","delta"], box | {
        "near charge break-even": lambda x: R(x)-x.delta,
        "off-diagonal phase break-even": lambda x: x.delta-L(x),
    }, {"only y=3/5 remains": lambda x: F(3,5)-x.y})
    check(contact["vertices"] == [["3/5","0","2/5"],["3/5","1/2","9/10"]],
          "complete break-even segment", contact["vertices"])
    return {"all_offsets": base, "simultaneous_closed_tests": contact}


def exact_witnesses():
    records = {}
    for factors, expected in [(5,F(3,5)), (7,F(4,7))]:
        vector = (F(1,factors),)*factors
        partitions = [sum(sub, F(0)) for i in range(factors+1) for sub in combinations(vector,i)]
        larger = [max(s,1-s) for s in partitions]
        check(min(larger) == expected, "best complementary group", factors)
        records[f"equal_{factors}"] = {
            "positive_exponents": list(map(str, vector)), "partitions_checked": len(partitions),
            "subset_sums": list(map(str, sorted(set(partitions)))),
            "minimum_larger_side": str(min(larger)),
            "positive_smooth_count": 5 if factors == 5 else 1,
        }
    # The literal scales here have no hidden constants. This calculation
    # tests the normalization; the manuscript proves the asymptotic count.
    X, Y, G = 2**600, 2**342, 2**75
    U = V = 2**240
    M = U*V
    H = F(G*M,Y)
    A2 = F(Y**2,M**2*G)
    bins = F(X*G,Y)
    entries = U*H
    raw = A2*V**2*entries**2
    charge = raw/bins
    check(H.denominator == bins.denominator == 1, "integer exponent witness")
    check(A2*V**2*entries == Y*V and raw == M**2*G, "Cauchy normalization")
    check(charge == F(Y*M**2,X) and charge/Y**2 == 2**18, "coherent bin charge")
    records["integer_scales"] = {
        "symbol": "2^e", "exponents": {"X":600,"Y":342,"G":75,"U":240,"V":240,
            "M":480,"H":213,"entries":453,"bins":333}, "y":"57/100", "a":"1/300",
        "k":"1/8","b":"7/60", "coherent_charge_divided_by_Y_squared":str(charge / Y**2),
    }
    for key, value in {"H":H,"entries":entries,"bins":bins}.items():
        check(value == 2**records["integer_scales"]["exponents"][key], key)
    return records


def integer_ratio_bins():
    """Enumerate labelled (n1,n2,h) in a stationary subbox at q=1."""
    X, V, Y, G = 2**35, 2**14, 2**20, 16
    width = F(V, 64*X)
    occupancy, exact = Counter(), Counter()
    first = {}
    witness = None
    for n1 in range(128, 144):
        for n2 in range(128, 144):
            for h in range(1392, 1440):
                item = (n1, n2, h)
                r = F(h, n1*n2)
                index = r // width
                occupancy[index] += 1
                exact[r] += 1
                other, previous = first.setdefault(index, (r, item))
                if witness is None and other != r:
                    witness = [previous, item]
    entries = sum(occupancy.values())
    pairs = sum(count**2 for count in occupancy.values())
    equal = sum(count**2 for count in exact.values())
    check(entries**2 <= len(occupancy)*pairs, "finite bin inequality")
    check(witness and pairs > equal, "coherent distinct ratios")
    (n1,n2,h), (m1,m2,g) = witness
    phase = F(X,V)*abs(F(h,n1*n2)-F(g,m1*m2))
    check(0 < phase < F(1,64), "reciprocal phase in cycles")
    # V <= n3*n4 <= 131^2. 31/10 < pi < 22/7 certifies the common
    # stationary point x0 lies inside [3/8,5/8] for all these choices.
    check(F(G*128**2*V,2*Y*1439)/F(22,7) > F(3,8), "plateau bottom")
    check(F(G*143**2*131**2,2*Y*1392)/F(31,10) < F(5,8), "plateau top")
    return {"X":X, "Y":Y, "G":G, "V":V, "width":str(width), "entries":entries,
            "occupied_bins":len(occupancy), "ordered_pairs_in_bins":pairs,
            "ordered_exact_ratio_pairs":equal, "ordered_unequal_ratio_pairs":pairs-equal,
            "two_labelled_entries":witness, "max_phase_difference_cycles":str(phase)}


def detector_checks():
    hc, vc = F(1,10**6), F(1,10**9)
    s = F(217,500)
    margins = {
        "Hurwitz growth allowance": F(1,500) - F(445,100)*s/1000-2*OMEGA,
        "first Mellin shift": -F(".01")-(F(".035")*(vc/hc-1)+F(".017")+F(".002")),
        "Gram Mellin shift": -F(".01")-(F(".015")*(2*vc/hc-1)+F(".002")+F(".002")),
        "repulsion exponent": F(7,8)-JUTILA*s/(1-6*vc),
        "repulsion prefactor": (1-6*vc)/(8*s)-F(1,4),
        "normalized long decay": 1-F(101,100)*F(7,8)-F(1,10),
        "normalized short decay": LONG-F(101,100)*F(1,100)-F(1,10),
    }
    check(min(margins.values())>0, "detector numerical budgets")
    check(margins["normalized long decay"] == F(13,800), "long detector comparison")
    return {key:str(value) for key,value in margins.items()}


def samples():
    result = {}
    for theta in [TARGET,TARGET+F(1,10**12),F(23,200),F(7,60),F(2,17),PREVIOUS,F(1)]:
        a = min(theta-TARGET, CAP)
        y, b = LONG+a, TARGET+a
        k = F(1,8)
        m = F(4,5)
        near_floor, phase_ceiling = 2*m+k-2*y, 1-y+k
        subset_sums = [F(i,5) for i in range(6)]
        direct = y <= 1-m or m < y or m+k/2 < y
        bilinear = any(1-y < s < y for s in subset_sums)
        two_smooth = F(3,5) <= (3*y-1)/2
        four_way = direct or bilinear or two_smooth or near_floor < phase_ceiling
        check(not four_way, "equal fifths pass a necessary long test", theta)
        J = 4*(a.denominator+1)
        if a:
            check(b <= theta and C < b/y < F(1,4) and b-C*y==4*a/5, "short schedule")
            check(a/2 < k < y-b and J*a >= 4, "high-offset and expansion order")
            check(1+(F(1,2)-J)*a/2 < -F(1,4), "summed stationary remainder")
            check((CGL*(1-y+a/2)-1)/5-a/4 == -F(6,13)*a-a/52, "low corner")
        result[str(theta)] = {
            "a":str(a), "long_y":str(y), "block_b":str(b), "short_h":str(b/y),
            "positive_margin":a>0, "expansion_order":J if a else None,
            "high_k":str(k), "near_split_lower":str(near_floor),
            "phase_split_upper":str(phase_ceiling), "coherent_excess":str(near_floor-phase_ceiling),
            "candidate_schedule_four_way_cover":four_way, "seven_factor_size_obstruction":y<F(4,7),
        }
    return result


def run():
    groups = {
        "central":{"fixed_modulus_middle":central_strip()},
        "peripheral":peripheral_strips() | {"derivative_if_applicable":derivative_cell()},
        "pure_size_cover":size_cells(), "quintuple":quintuple_cells(),
        "short_triple":short_geometry(3), "short_quadruple":short_geometry(4),
        "short_window":window_cells(),
        "occupied_failure":{"endpoint":critical_polytope(), "with_losses":full_perturbed_failure(),
                            "projected":perturbed_failure()},
    }
    flat = [cell for group in groups.values() for cell in group.values()]
    for cell in flat:
        check(cell["vertices"], "empty certificate cell", cell["coordinates"])
    return {
        "track":"AN4", "unconditional_goldbach_threshold":None,
        "requested_four_way_cover":False, "candidate_theta":str(TARGET),
        "central_middle_strip_infimum":str(LONG), "short_test_infimum":str(C),
        "order_seven_size_eligibility_infimum":"4/7", "factored_split_necessary_y":"3/5",
        "joint_necessary_theta":str(PREVIOUS), "strict_margins_required":True,
        "interpretation":"The sharp split obstruction concerns the absolute pair majorant. "
                         "The signed prime sum has no lower bound in this certificate.",
        "facet_convention":"Rows are [coefficients..., upper_bound]. Endpoints of u are tested "
                            "on a product interval by affine interpolation.",
        "cells":groups, "witnesses":exact_witnesses(), "finite_ratio_bins":integer_ratio_bins(),
        "samples":samples(),
        "central_detector_margins":detector_checks(),
        "counts":{"cells":len(flat), "vertex_occurrences":sum(len(c["vertices"]) for c in flat),
                  "active_facet_incidences":sum(sum(map(len,c["active_facets"])) for c in flat)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    options = parser.parse_args()
    result = run()
    data = (json.dumps(result, indent=2, sort_keys=True)+"\n").encode()
    if options.write:
        RESULT.write_bytes(data)
    elif options.verify:
        check(RESULT.read_bytes()==data, "stored certificate differs")
        print("Verified", result["counts"], "four-way cover refuted; no new Goldbach threshold.")
    else:
        print(data.decode(), end="")


if __name__ == "__main__":
    main()
