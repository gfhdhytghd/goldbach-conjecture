"""Exact AO4 exponent, subset and common-frequency certificates (stdlib only)."""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


BOUNDARY = Q(17, 150)
LONG_EDGE = Q(17, 30)
GEOMETRY_EDGE = Q(7, 12)
OLD_LONG = Q(3, 5)
OUTPUT = Path(__file__).with_name("results.json")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rational_json(obj):
    if isinstance(obj, Q):
        return str(obj)
    raise TypeError(type(obj))


def reject_inexact(value):
    if isinstance(value, dict):
        for child in value.values():
            reject_inexact(child)
    elif isinstance(value, (list, tuple)):
        for child in value:
            reject_inexact(child)
    elif isinstance(value, float):
        raise TypeError(f"inexact certificate entry {value!r}")


def subset_sums(entries):
    sums = [Q(0)]
    for value in entries:
        sums += [value + old for old in sums]
    return sums


def partitions(n, top, slots):
    if not n:
        yield ()
    elif slots:
        for part in range(min(n, top), (n + slots - 1) // slots - 1, -1):
            for tail in partitions(n - part, part, slots - 1):
                yield (part,) + tail


def simplex_grids():
    """Compare direct subset enumeration with the proved residual-cell criterion.

    All integer partitions are sorted; unit factors pad any feasible box to the
    i=6 term. Relabelling an exponent at or below 1/6 does not change this test.
    """
    result = []
    for den, beta in product((24, 30, 36, 40), (GEOMETRY_EDGE, Q(59, 100), Q(599, 1000))):
        p, q = beta.numerator, beta.denominator
        lower, upper = den * (q - p), den * p
        width = den * (2 * p - q)
        first = (lower + q - 1) // q
        mask = ((1 << (upper // q - first + 1)) - 1) << first
        count = Counter()
        for parts in partitions(den, den, 12):
            if sum(6 * v > den for v in parts) > 6:
                continue
            scaled = [q * v for v in parts]
            if scaled[0] > upper:
                count["direct"] += 1
                continue
            bits = 1
            for value in parts:
                bits |= bits << value
            big = [v for v in scaled if v > width]
            s = den*q - sum(big)
            r = len(big)
            residual = False
            if r == 3:
                residual = big[0]+s < lower
            elif r == 4:
                residual = big[0]+s < lower and big[0]+big[3] > upper
            elif r == 5:
                residual = big[0]+big[1]+s < lower
            check(residual == (bits & mask == 0), f"size projection: {parts}, {beta}")
            if residual:
                if r == 3:
                    check(2*s < den*(2*q-3*p), "triple remainder")
                else:
                    check(3*s < den*(3*q-5*p), "large-factor remainder")
                count[f"residual_{r}"] += 1
            else:
                count["bilinear"] += 1
        result.append(dict(denominator=den, beta=beta, counts=dict(sorted(count.items())),
                           total=sum(count.values())))
    return result


def mixed_examples():
    rows = []
    for y in (GEOMETRY_EDGE, Q(59, 100), Q(599, 1000)):
        defect = OLD_LONG-y
        for weights, small in (([Q(3, 10)]*3, Q(1, 10)),
                               ([Q(2, 5)] + [Q(1, 5)]*3, defect),
                               ([Q(1, 5)]*5, defect)):
            large = weights if len(weights) == 3 else [v*(1-small) for v in weights]
            sums = sorted(set(subset_sums(large+[small])))
            complement = 1-large[0]-large[1]
            hyper = (3*y-1)/2
            check(sum(large)+small == 1 and 0 < small <= Q(1, 6), "labelled box")
            check(max(large) < 1-y and all(v > 2*y-1 for v in large), "smooth labels")
            check(all(v < 1-y or v > y for v in sums), "unexpected split")
            check(complement >= hyper, "hyperbola covered")
            rows.append(dict(y=y, smooth=large, mobius=small, distinct_subset_sums=sums,
                             two_smooth_frozen=complement, two_smooth_limit=hyper))
    return rows


def moment_exponents(y, k):
    t = 1-y+k
    curvature = max(Q(0), k+y-1)
    flat = (1+k)/2-y
    fixed = flat+t/8
    check(fixed == (5+5*k-9*y)/8, "fixed mode")
    width = max(1-y, k)
    amp = y-Q(1, 2)-curvature/2
    check(amp+width == (1+curvature)/2, "transverse mass")
    return dict(height=t, width=width, curvature=curvature, flat=flat, fixed_five=fixed,
                sweep_long_L1=flat+curvature/2+t/8,
                sweep_long_L4_3=flat+curvature/2+t/4,
                sweep_long_L2=flat+curvature/2+3*t/8,
                b_one_floor=OLD_LONG-y+t-Q(2, 5),
                b_two_floor=OLD_LONG-y+2*(t-Q(2, 5)))


def transform_cells():
    # Exact vertices of the rectangle clipped at k=1-y, and of its k=1/4 slice.
    top = Q(34, 75)
    cells = {}
    for band in ("flat_window", "curved_window", "witness"):
        vertices = []
        for y in (GEOMETRY_EDGE, OLD_LONG):
            bounds = {"flat_window": (Q(0), 1-y), "curved_window": (1-y, top),
                      "witness": (Q(1, 4),)}[band]
            for k in bounds:
                exponents = moment_exponents(y, k)
                vertices.append(dict(y=y, k=k, **exponents))
        fields = moment_exponents(GEOMETRY_EDGE, Q(1, 4))
        extrema = {key: dict(minimum=min(row[key] for row in vertices),
                             maximum=max(row[key] for row in vertices)) for key in fields}
        cells[band] = dict(vertices=vertices, extrema=extrema)
    w = cells["witness"]["extrema"]
    check(w["flat"]["minimum"] == Q(1, 40), "positive Fourier triangle")
    check(w["fixed_five"]["minimum"] == Q(17, 160), "fifth-moment failure")
    check(w["b_one_floor"]["minimum"] == Q(1, 4), "one-dimensional reflection")
    check(w["b_two_floor"]["minimum"] == Q(1, 2), "two-dimensional reflection")
    return cells


def reflected_pair():
    # At gamma=-2*pi*G the logarithmic phase has coefficient -G in cycles.
    b = 2**12
    x, y, g = 2**60, 2**35, 2**15
    v = b*b
    u = (b*b, (b-1)*(b+1))
    r0 = Q(2*g*v, y)
    check(r0.denominator == 1, "integral slope center")
    h = [int(r0)*n+1 for n in u]
    r = [Q(num, den) for num, den in zip(h, u)]
    delta = abs(r[1]-r[0])
    check(abs(h[0]*u[1]-h[1]*u[0]) == 1, "Farey neighbours")
    physical_x = [Q(g*v, y)/slope for slope in r]
    check(all(Q(3, 8) < z < Q(5, 8) for z in physical_x), "station outside plateau")
    bin_id = [int(slope*128*x/v) for slope in r]
    check(bin_id[0] == bin_id[1], "different coherence bins")
    d = Q(x)*r[0]/b**3-Q(g, b)
    check(d.denominator == 1, "non-integral common Fourier frequency")
    signs = {}
    for dim in (1, 2):
        # At the symmetric critical point, the unreflected coordinate is B.
        def derivative(slope, n):
            return x*slope/(b**(2-dim)*n**(dim+1))-Q(g, n)
        bracket = [(derivative(slope, b)-d, derivative(slope, b+1)-d) for slope in r]
        check(all(lo >= 0 > hi for lo, hi in bracket), "bad stationary bracket")
        signs[str(dim)] = bracket
    bound = (Q(x, v)+g/min(r))*delta
    check(8*bound < Q(1, 100), "stationary phases not close")
    return dict(X=x, Y=y, G_cycles=g, factors=[[b, b], [b-1, b+1]],
                h=h, slope=r, determinant=1, common_bin=bin_id[0], x_station=physical_x,
                dual_frequency=d, stationary_bracket=[b, b+1], derivative_residuals=signs,
                dual_phase_difference_upper_cycles=bound)


def density_cells():
    rows = []
    for a, u in product((Q(0), Q(1, 100)), (Q(1, 8), Q(1, 2))):
        y = LONG_EDGE+a
        w, l = a/100000, a/10**12
        central_t = 1-y+2*w
        short_t = Q(34, 75)+9*l
        central = (Q(30, 13)*(central_t+w)-1)*u+4*w
        annulus = (Q(30, 13)*(short_t+l)-2*y)*u+Q(1, 1000)
        central_total = 1-y+4*w-Q(1, 2)
        central_short = 4*w-y/8
        annulus_total = l+short_t-y+Q(1, 1000)
        check(w <= 12*central_t and l <= 12*short_t, "wrong density base")
        check(max(central, central_total, central_short) <= -a/4, "central deficit")
        check(max(annulus, annulus_total) <= -Q(1, 125), "annular deficit")
        rows.append(dict(a=a, u=u, central=central, central_total=central_total,
                         central_short=central_short, annulus=annulus, annulus_total=annulus_total))
    return rows


def schedules():
    rows = []
    for theta in map(Q, ("17/150", "23/200", "11/95", "7/60", "2/17", "59/500",
                         "29/250", "3/25", "1")):
        a = min(Q(1, 100), theta-BOUNDARY)
        y, b = LONG_EDGE+a, BOUNDARY+a
        w, l = a/100000, a/10**12
        rate = l/16
        check(b <= theta and y-b == Q(34, 75), "tiling schedule")
        if a:
            check(y/5+10**6*l < b < y/4 and 0 < rate < w/2, "short scale")
        else:
            check(b == y/5 and Q(30, 13)*(1-y) == 1 and rate == 0, "contact")
        rows.append(dict(theta=theta, a=a, long=y, block=b, short_relative=b/y,
                         omega=w, modulus=l, saving=rate, strict=bool(a)))
    return rows


def certificate():
    return dict(schema=1, arithmetic="exact fractions and integers",
                goldbach_target="even n>=4 in (X,X+floor(X^theta)] with no pair of primes",
                analytic_schedule_infimum=BOUNDARY, endpoint_included=False,
                analytic_inputs=["uniform 7/8 zero-free half-plane (external preprint, Thm 1.1)",
                                 "Chen-Gupta-Li v2, Thm 1.2", "AM4 short-window estimate"],
                absolute_gram_and_mellin_scalar_schedule_infimum=Q(3, 25),
                signed_B_process_saving_for_arbitrary_modes=None,
                new_threshold_from_the_two_proposed_transforms_alone=None,
                locally_kernel_checked_unconditional_analytic_theorem=False,
                schedules=schedules(), density_vertices=density_cells(),
                transform_cells=transform_cells(), mixed_witnesses=mixed_examples(),
                common_dual_sample=reflected_pair(), simplex_grids=simplex_grids())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="write the reference certificate")
    group.add_argument("--verify", action="store_true", help="recompute and compare without writing")
    args = parser.parse_args()
    result = certificate()
    reject_inexact(result)
    encoded = json.dumps(result, indent=2, default=rational_json, ensure_ascii=True) + "\n"
    if args.write:
        OUTPUT.write_text(encoded)
    elif OUTPUT.read_text() != encoded:
        raise SystemExit("results.json differs from the exact recomputation")
    total = sum(row["total"] for row in result["simplex_grids"])
    print(f"AO4 exact certificate: {total} grid boxes, 9 mixed witnesses, "
          "2 common-frequency stationary brackets, 4 density vertices, 9 schedules.")


if __name__ == "__main__":
    main()
