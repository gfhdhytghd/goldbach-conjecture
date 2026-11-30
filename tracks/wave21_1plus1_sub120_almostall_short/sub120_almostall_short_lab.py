"""Exact cell enclosures and finite counterchecks for AO6. Standard library only."""

import argparse
import ast
import json
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, floor, gcd, prod
from pathlib import Path


OUTPUT = Path(__file__).with_name("results.json")
SIGMA = F(1, 5)
MESH = 6
TICKS = 10**10
HALVES = (F(1, 18), F(3, 56), F(1, 20), F(1, 21), F(1, 22),
          F(1, 24), F(1, 25), F(1, 26), F(1, 30))


def check(condition, what):
    if not condition:
        raise ValueError(what)


def interval(lo, hi, i, mesh):
    return (lo + (hi-lo)*F(i, mesh), lo + (hi-lo)*F(i+1, mesh))


def hull(corners):
    return tuple((min(xs), max(xs)) for xs in zip(*corners))


def charge(bounds, volume):
    check(volume >= 0 and all(0 < lo <= hi for lo, hi in bounds), "positive hull")
    return (floor(TICKS * volume / prod(hi for _, hi in bounds)),
            ceil(TICKS * volume / prod(lo for lo, _ in bounds)))


def leaf_cells(arity):
    """u=outer prime, v=least prime. For arity four, sort the two residual primes."""
    d = arity-1
    split = F(1, arity)
    right = min(F(1, 2), 1-d*SIGMA)
    for part, (left, end) in enumerate(((SIGMA, split), (split, right))):
        def top(u):
            return u if part == 0 else (1-u)/d

        for indices in product(range(MESH), repeat=arity-1):
            uu = interval(left, end, indices[0], MESH)
            xx = interval(F(0), F(1), indices[1], MESH)
            yy = interval(F(0), F(1), indices[-1], MESH)
            def factors(u, x, y=0):
                v = SIGMA + x*(top(u)-SIGMA)
                if arity == 3:
                    return u, v, 1-u-v
                t = v + y*((1-u-v)/2-v)
                return u, v, t, 1-u-v-t

            def jacobian(u, x):
                width = top(u)-SIGMA
                if arity == 3:
                    return width
                return width*(1-u-3*(SIGMA+x*width))/2

            corners = [factors(*v) for v in product(uu, xx, *((yy,) if arity == 4 else ()))]
            check(all(sum(c) == 1 and min(c) >= SIGMA and c[1] <= c[0] and
                      tuple(sorted(c[1:])) == c[1:] for c in corners), "leaf domain")
            bounds = hull(corners)
            # J is affine in x and at most quadratic in u. Midpoint and Simpson are exact.
            mid_u, mid_x = sum(uu)/2, sum(xx)/2
            volume = ((uu[1]-uu[0]) / (6*MESH**(arity-2))
                      * (jacobian(uu[0], mid_x) + 4*jacobian(mid_u, mid_x)
                         + jacobian(uu[1], mid_x)))
            yield dict(part=part, index=indices, hull=bounds, volume=volume,
                       ticks=charge(bounds, volume))


def totals(rows):
    return tuple(sum(row["ticks"][i] for row in rows) for i in (0, 1))


def recovered(a, rough=SIGMA):
    """Find all sorted reciprocal-moment profiles with a positive open triangle."""
    feasible = []
    for powers in combinations_with_replacement(range(2, 6), 3):
        recip = sum(F(1, k) for k in powers)
        minima = [max(rough, (1-a)/k) for k in powers]
        if recip > 1 and sum(minima) < 1 and minima[0] < F(1, 2):
            feasible.append(powers)
    threshold = F(1, 25) if rough == SIGMA else F(1, 31)
    check(rough in (SIGMA, a), "supported sifting cutoff")
    check(feasible == ([(2, 3, 5)] if a > threshold else []), "Egyptian range")
    if not feasible:
        return dict(profiles=[], margin=0, cells=[], ticks=(0, 0))
    margin = min((a-threshold)/10, F(1, 10000))
    small = max(rough, (1-a+margin)/5)
    mid = (1-a+margin)/3
    big = (1-a+margin)/2
    span = 1-small-mid-big
    cells = []
    for i, j in product(range(4), repeat=2):
        ss = interval(small, small+span, i, 4)
        yy = interval(F(0), F(1), j, 4)
        def vertex(s, y):
            t = mid + y*(1-s-big-mid)
            return s, t, 1-s-t
        corners = [vertex(s, y) for s, y in product(ss, yy)]
        bounds = hull(corners)
        slacks = [tuple(k*x-(1-a) for k, x in zip((5, 3, 2), v)) for v in corners]
        check(all(min(row) >= margin for row in slacks) and
              all(v[0] < v[1] < v[2] < F(1, 2) for v in corners), "moment vertices")
        volume = (ss[1]-ss[0])*(1-sum(ss)/2-big-mid)/4
        cells.append(dict(index=(i, j), hull=bounds, volume=volume, slacks=slacks,
                          ticks=charge(bounds, volume)))
    check(sum(r["volume"] for r in cells) == span**2/2, "triangle tiling")
    return dict(profiles=feasible, margin=margin, cells=cells, ticks=totals(cells))


def parity_box():
    coords = [(F(47, 100), F(49, 100)), (F(8, 100), F(14, 100)),
              (F(16, 100), F(18, 100))]
    vertices = [(*v, 1-sum(v)) for v in product(*coords)]
    bounds = hull(vertices)
    gamma = (1+F(1, 18))/2
    for p, s, t, u in vertices:
        check(gamma-p < s < t < u < p < F(1, 2) and s < SIGMA, "invisible divisors")
    volume = prod(hi-lo for lo, hi in coords)
    low = volume/prod(hi for _, hi in bounds)
    a = F(1, 18)
    mid, big = (1-a)/3, (1-a)/2
    triple_cap = (1-SIGMA-mid-big)**2/(SIGMA*mid*big)  # both leaves
    check(triple_cap < 2*low and 2*low-triple_cap > F(1, 200), "strict parity obstruction")
    return dict(hull=bounds, vertices=vertices, volume=volume, lower=low,
                recovered_upper=triple_cap, signed_ceiling=triple_cap-2*low)


def invisible_rough_rows():
    # Count occurrences, including every invisible outer prime at a given site.
    # The continuous lower function comes from 13/24 <= omega(w) for w>=3
    # and omega(w) <= 3/5 for w>=2. Its first cells may have a negative floor.
    gamma = F(19, 36)+F(1, 1000)
    cells = []
    for i in range(128):
        lo, hi = interval(F(1, 3), F(1, 2), i, 128)
        for u in (lo, hi):
            d = gamma-u
            check(0 < d < SIGMA and 3*d <= 1-u and 2*SIGMA <= 1-u, "Buchstab ranges")
        positive_lo = F(13, 24)/(hi*(gamma-lo))
        positive_hi = F(13, 24)/(lo*(gamma-hi))
        ticks = (floor(TICKS*(hi-lo)*(positive_lo-3/lo)),
                 ceil(TICKS*(hi-lo)*(positive_hi-3/hi)))
        cells.append(dict(index=i, interval=(lo, hi), ticks=ticks))
    bounds = totals(cells)
    ceiling = 1-F(bounds[0], TICKS)
    check(ceiling < -F(13, 100), "negative density with every positive leaf retained")
    return dict(gamma_buffered=gamma, lower_omega_from_three=F(13, 24),
                upper_omega_from_two=F(3, 5), cells=cells, bound_ticks=bounds,
                normalized_mass_upper=ceiling)


def variable_cutoff(a):
    gamma = (1+a)/2
    outer = (F(1, 2)-F(6, 25)*a, F(1, 2))
    least = (F(3, 4)*a, a)
    middle = (F(3, 50), F(11, 50))
    vertices = [(*v, 1-sum(v)) for v in product(outer, least, middle)]
    for p, s, t, u in vertices:
        check(gamma-p < s < t < u < p and s <= a and u <= F(11, 25),
              "parametric nonrough four-prime box")
    even_lower = F(24, 121)*a
    odd_upper = max(31*a-1, F(0))**2/(30*(1-a)**3)
    check(odd_upper <= F(3, 8)*a and odd_upper-2*even_lower <= -F(21, 968)*a,
          "parity obstruction across all sifting cutoffs")
    return dict(a=a, least_cutoff_recovery=recovered(a, a), forced_even_vertices=vertices,
                forced_even_lower=even_lower, odd_upper=odd_upper,
                normalized_ceiling=odd_upper-2*even_lower)


def prime_factors(n):
    factors = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def finite_sieve():
    checks = composites = primes = repeated = 0
    for y in (24, 64, 129, 350, 5000):
        for n in range(y+1, 2*y+1):
            fs = prime_factors(n)
            is_prime = len(fs) == 1
            small = sorted({p for p in fs if p*p <= 2*y})
            rough = fs[0]**5 >= y
            for mask in ([], small[1::2], small[1:]):
                val = int(rough)*(1-len(small)+len(mask))
                check(val <= is_prime, "ordinary primes, all finite cuts")
            check(not rough or 1-len(small)+len(small[1:]) == is_prime, "full recovery")
            primes += is_prime
            composites += not is_prime
            repeated += len(set(fs)) != len(fs)
            checks += 1
    return dict(arguments=checks, prime=primes, composite=composites, repeated=repeated)


def determinant_checks():
    rows = []
    for q, m, kmax, h in ((1, 12, 9, 2), (2, 16, 7, 3), (8, 23, 9, 4),
                          (12, 18, 8, 3), (15, 22, 13, 2), (30, 31, 21, 5)):
        pts = [(n, k) for n in range(m, 2*m) if gcd(n, q) == 1
               for k in range(-kmax, kmax+1) if k]
        diagonal = off = 0
        for n, k in pts:
            d = gcd(n, abs(k))
            per_j = {}
            for nn, kk in pts:
                det = k*nn-kk*n
                eq_res = (k*pow(n, -1, q)-kk*pow(nn, -1, q)) % q == 0
                check(eq_res == (det % q == 0), "residue determinant")
                if eq_res and abs(det) <= q*h:
                    j = det//q
                    check(j % d == 0, "gcd divides determinant quotient")
                    per_j[j] = per_j.get(j, 0)+1
                    diagonal += j == 0
                    off += j != 0
            check(all(mult <= d for mult in per_j.values()), "spacing in half-open m box")
            check(len(per_j) <= 1+2*(h//d), "quotient range")
        rows.append(dict(q=q, M=m, K=kmax, H=h, diagonal=diagonal, off_diagonal=off))
    return rows


def main_terms():
    # Finite full periods for a_m=1, supported on m=1. The q=1 and 2 models differ.
    data = []
    for q in (1, 2, 3, 4, 6, 12, 30):
        phi = sum(gcd(b, q) == 1 for b in range(q))
        data.append(dict(q=q, units=phi, coefficient=F(phi, q)))
    m, ell = 60, 7
    errors = [m*int(j < ell)-ell for j in range(m)]
    energy = sum(e*e for e in errors)
    check(energy == m*ell*(m-ell), "l1 spike variance")
    return dict(zero_modes=data, spike=dict(period=m, ell=ell, energy=energy))


def exponents(a):
    vertices = []
    for r, m in product((F(0), a), (F(19, 100), F(21, 100))):
        budgets = (-a, (1-a)/2 + 2*m+r/2-1, r*F(3, 5)-(1-a-r))
        check(max(budgets) < 0, "fixed modulus Watt vertices")
        vertices.append(dict(r=r, m=m, slacks=tuple(-x for x in budgets)))
    return vertices


def balanced_witness(a):
    # At both factors take gap 1/8. The required sample-count exponent is <1/2.
    # Every monomial of degree at least two has diagonal exponent at least 1/2.
    g = F(1, 8)
    threshold = 4*g
    rows = []
    for m in (F(47, 100), F(53, 100)):
        tests = dict(mean=1-a+2*g-m, huxley=1-a+6*g-2*m,
                     guth_maynard=1-a+4*g-F(8, 5)*m,
                     jutila_k1=1-a+8*g-2*m, jutila_k2_or_more=2*(1-a+4*g-2*m))
        check(all(v > threshold for v in tests.values()) and 3*m < 2*(1-a),
              "balanced degree-one obstruction")
        rows.append(dict(m=m, count_lower_bounds=tests,
                         cgl_missing_length=2*(1-a)-3*m))
    return dict(required_strict=threshold, degree_two_diagonal=4*g, vertices=rows,
                cgl_density_diagonal=F(30, 13)*(1-a)-2)


def binary_certificate(lo, hi, small_gap, large_gap):
    # Work at r=a. The bounds below hold simultaneously for 0<a<=1/18
    # and all CGL divisor choices. Every nonconstant term decreases in m.
    x = 1-F(1, 18)
    target = 2*(small_gap+large_gap)
    rows = []
    for i, j in ((1, 0), (0, 1), (2, 0), (0, 2)):
        m = max(i*lo+j*(1-lo), i*hi+j*(1-hi))
        gap = i*small_gap+j*large_gap
        if 2*gap >= target:
            rows.append(dict(powers=(i, j), m=m, diagonal=2*gap))
            continue
        slope = 8*gap-2*m
        base = x+4*gap-2*m
        tests = dict(mean=x+2*gap-m, huxley=x+6*gap-2*m,
                     guth_maynard=max(4*gap-F(2, 5)*m, x+4*gap-F(8, 5)*m),
                     jutila_one=max(base, x+slope),
                     jutila_rest=max(2*base, x+slope if slope >= 0 else F(0)))
        applicable = 3*m >= 2*x
        if applicable:
            tests["cgl"] = max(x/2-m+4*gap, x-2*m+4*gap, x-F(8, 5)*m+4*gap)
        if min(tests.values()) < target:
            return None
        rows.append(dict(powers=(i, j), m=m, lower=tests, cgl_may_apply=applicable))
    return dict(length=(lo, hi), gaps=(small_gap, large_gap), required_strict=target,
                degree_three_diagonal=6*min(small_gap, large_gap), monomials=rows)


def binary_cover(lo=F(1, 3), hi=F(1, 2)):
    for i in range(8, 24):
        for j in range(i, min(2*i, 25)+1):
            witness = binary_certificate(lo, hi, F(i, 120), F(j, 120))
            if witness:
                return [witness]
    check(hi-lo > F(1, 1000), "uncovered binary length")
    pivot = (lo+hi)/2
    return binary_cover(lo, pivot)+binary_cover(pivot, hi)


def result():
    triples, quads = list(leaf_cells(3)), list(leaf_cells(4))
    lost3, lost4 = totals(triples), totals(quads)
    failed = parity_box()
    searches = []
    for a in HALVES:
        rec = recovered(a)
        small = F(1) - F(lost3[1]+lost4[1]-2*rec["ticks"][0], TICKS)
        large = F(1) - F(lost3[0]+lost4[0]-2*rec["ticks"][1], TICKS)
        check(F(0) < small <= large <= 1, "positive raw density")
        searches.append(dict(a=a, beta=2*a, type_i_boundary=(1+a)/2,
                             watt=exponents(a), balanced=balanced_witness(a),
                             recovery=rec, raw_density=[small, large],
                             published_product_if_uniform=F(21, 40)*2*a,
                             preprint_product_if_uniform=F(13, 25)*2*a,
                             new_full_family_certified=False))
    return dict(mesh=MESH, ticks_per_unit=TICKS, sifting_exponent=SIGMA,
                inputs=dict(published_strict_infimum=F(7, 120),
                            with_preprints_strict_infimum=F(13, 225)),
                triple_leaves=triples, quadruple_leaves=quads,
                triple_ticks=lost3, quadruple_ticks=lost4, searches=searches,
                sharp_positive_area_half_exponent=F(1, 25), parity_box=failed,
                complete_binary_obstruction=binary_cover(),
                full_recovery_obstruction=invisible_rough_rows(),
                variable_cutoff_search=[variable_cutoff(a) for a in (*HALVES, F(1, 31), F(1, 32))],
                residue_checks=determinant_checks(), principal=main_terms(), sieve=finite_sieve())


def encode(obj):
    if isinstance(obj, F):
        return str(obj)
    raise TypeError(type(obj).__name__)


def verify_kernel_tables(data):
    package = OUTPUT.parents[2]/"lean"/"Sub120AlmostAllShort1Plus1"/"Sub120AlmostAllShort1Plus1"
    tables = (
        ("CellData", "tripleTable", [r["ticks"] for r in data["triple_leaves"]]),
        ("CellData", "quadTable", [r["ticks"] for r in data["quadruple_leaves"]]),
        ("CellData", "recoveryTable", [[r["ticks"] for r in s["recovery"]["cells"]]
                                        for s in data["searches"]]),
        ("Invisible", "invisibleTable", [r["ticks"] for r in data["full_recovery_obstruction"]["cells"]]),
        ("Cutoff", "lowCutTable", [[r["ticks"] for r in s["least_cutoff_recovery"]["cells"]]
                                    for s in data["variable_cutoff_search"]]),
    )
    for module, name, expected in tables:
        source = (package/(module+".lean")).read_text()
        definition = source.split("def "+name+" : ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        check(ast.literal_eval(definition.strip()) == expected, "Lean cell table "+name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    data = result()
    serialized = json.dumps(data, default=encode, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(serialized)
    else:
        check(serialized == OUTPUT.read_text(), "results.json differs")
        verify_kernel_tables(data)
    print("Leaf ticks:", data["triple_ticks"], data["quadruple_ticks"])
    for row in data["searches"]:
        print(row["beta"], row["recovery"]["ticks"], *row["raw_density"])
    print("Parity ceiling:", data["parity_box"]["signed_ceiling"])
    print("Full-recovery ceiling:", data["full_recovery_obstruction"]["normalized_mass_upper"])


if __name__ == "__main__":
    main()
