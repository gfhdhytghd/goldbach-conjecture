"""Rebuild the nine centered, distinct-prime certificates and exact analytic budgets."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "wave21_1plus1_subsqrt_centered_grh"))
import subsqrt_centered_grh_lab as ao

PACKAGE = "SubThirdTowerFreeCenteredGRH1Plus1"
DATA = HERE.parents[1] / "lean" / PACKAGE / PACKAGE / "Data.lean"
TARGETS = (*ao.TARGETS, 210000, 262144)


def ceiling(x):
    return -(-x.numerator // x.denominator)


def schedule(theta, lo, hi, rounds, eta, cutoff):
    """Test every scale in the closed multiplier interval, including each endpoint."""
    v = 2
    common = product_loss = 0
    for i, r in enumerate(rounds):
        for u in (lo, hi):
            length = theta+(i-1)*u
            assert u > 8*r*v*eta
            assert length > (8*r+5)*v*eta
            slack = r*length-u-(4*r*r+17*r-12)*v*eta
            assert slack > 0 or (eta == 0 and slack == 0)
        common += 2*v
        product_loss += 4*r*v
        v *= 4*r+2
    assert len(rounds)*lo-(1-theta) > product_loss*eta
    assert cutoff > (common+product_loss)*eta
    assert theta > cutoff+(3*common+4*product_loss+1)*eta
    return {"multiplier_range": [str(lo), str(hi)], "refinements": rounds,
            "last_density_exponent": v, "common_denominator_exponent": common,
            "product_loss_exponent": product_loss}


def general(theta):
    g = theta-Fraction(1, 3)
    a, b = 4*g/3, theta-g/4
    m = ceiling((1-theta)/a)+2
    r = ceiling(4*(theta+a)/g)
    v = 2*(4*r+2)*6**(m-1)
    eta = a/(10*v)
    assert 2*a < b and 3*b > 1 and b > Fraction(1, 4)
    assert min(b-(1+theta)/4, (3*theta-1-2*a)/4) > 200*eta
    cutoff = theta/8
    test = schedule(theta, a, b, [r]+[1]*(m-1), eta, cutoff)
    assert max(a, cutoff)+44*eta < theta and 60*eta < cutoff
    assert cutoff+242*eta < theta and 4*cutoff < theta-eta
    return {"theta": str(theta), "saving": str(eta), "cutoff_exponent": str(cutoff), **test}


def near(theta):
    t0, half = Fraction(243, 500), Fraction(1, 2)
    eta = (theta-t0)/((half-t0)*8100)
    cutoff = Fraction(107, 1000)
    branches = [(19, 24, [1, 1, 1]), (24, 28, [2, 1, 1]), (28, Fraction(81, 2), [5, 1])]
    assert min(Fraction(81, 200)-(1+theta)/4, (3*theta-1-Fraction(38, 100))/4) > 200*eta
    assert Fraction(19, 100)+44*eta < theta and 60*eta < cutoff
    assert cutoff+242*eta < theta and 4*cutoff < theta-eta
    return {"theta": str(theta), "saving": str(eta), "cutoff_exponent": str(cutoff),
            "branches": [schedule(theta, Fraction(lo, 100), Fraction(hi, 100), rs, eta, cutoff)
                         for lo, hi, rs in branches]}


def collision_test(denominators):
    """Ordered moment tuples. Compare exact closeness with same-cell Cauchy."""
    scale, width = 216, 6
    denominator = lcm(*denominators)
    slopes = [k*(denominator//m) for m in denominators for k in range(m)
              if gcd(k, m) == 1 and 2*m <= width*k < 3*m]
    assert len(slopes) == len(set(slopes))
    counts = Counter({0: 1})
    rows = []
    for order in range(1, 5):
        expanded = Counter()
        for total, multiplicity in counts.items():
            for slope in slopes:
                expanded[total+slope] += multiplicity
        counts = expanded
        if order == 1:
            continue
        cells = Counter()
        for total, multiplicity in counts.items():
            cells[total*scale//denominator] += multiplicity
        hits = sum(v*v for v in cells.values())
        # Sorted sliding window counts both orientations, with ties counted once.
        values = sorted(counts)
        left = mass = near_pairs = 0
        for value in values:
            while scale*(value-values[left]) > denominator:
                mass -= counts[values[left]]
                left += 1
            mult = counts[value]
            near_pairs += mult*(2*mass+mult)
            mass += mult
        tuples = len(slopes)**order
        assert sum(counts.values()) == tuples
        assert hits <= near_pairs and hits*len(cells) >= tuples**2
        rows.append({"moment": 2*order, "occupied_cells": len(cells),
                     "ordered_same_cell": hits, "ordered_within_inverse_scale": near_pairs})
    return {"scale": scale, "window": width, "bin": "[2/6,3/6)",
            "denominators": denominators, "primitive_slopes": len(slopes), "moments": rows}


def strip_test():
    slope = Fraction(2, 17)+Fraction(1, 10**8)
    intercept = Fraction(6, 17)+Fraction(700, 10**8)
    error = Fraction(1, 10000)
    hits = []
    for n in range(700, 1701):
        y = n*slope-intercept
        k = round(y)
        if abs(y-k) <= error:
            hits.append((n, k))
    x0, y0 = hits[0]
    dx, dy = hits[-1][0]-x0, hits[-1][1]-y0
    steps = gcd(dx, dy)
    u, v = dx//steps, dy//steps
    assert len(hits) > 24*dx*error and steps >= len(hits)-1
    assert all(u*(y-y0) == v*(x-x0) for x, y in hits)
    assert u <= Fraction(dx, len(hits)-1) and abs(u*slope-v) <= 2*error/(len(hits)-1)
    return {"slope": str(slope), "intercept": str(intercept), "tolerance": str(error),
            "hits": len(hits), "primitive_direction": [u, v]}


def analytic_checks():
    entries = [general(Fraction(t)) for t in ("7/20", "3/8", "2/5", "9/20", "49/100")]
    near_rows = [near(Fraction(t)) for t in ("243/500", "49/100", "1/2")]
    assert Fraction(entries[0]["saving"])*480*10**152 > 1  # more than 10^9000 vs AO1
    assert Fraction(near_rows[-1]["saving"])*51516000000000000096 > 10**14
    selected = {row["theta"]: Fraction(row["saving"]) for row in entries}
    for row in near_rows[1:]:
        theta = row["theta"]
        selected[theta] = max(selected.get(theta, 0), Fraction(row["saving"]))
    return {"selected_savings": {theta: str(c) for theta, c in selected.items()},
            "general_schedules": entries, "near_half_schedules": near_rows,
            "thin_strip_test": strip_test(),
            "finite_poisson_counts": [collision_test([13, 17, 19]), collision_test([35, 55, 77])],
            "binary_strip_width_in_exponent": "1/10000000",
            "binary_full_small_factor_range_saving": "1/80000000",
            "intermediate_conductor_range": "W^(3d) <= q <= sqrt(H) W^(-8d), 0 < d < 1/1000",
            "positive_counting_tests_at_one_third": [
                {"moment": 2*p,
                 "one_poisson_binary_excess": str(Fraction(p-1, 3)),
                 "one_poisson_ternary_excess": str(Fraction(2*p-1, 3)),
                 "two_poisson_congruence_excess": str(Fraction(2*p-3, 6))}
                for p in (2, 3, 4)]}


def build():
    rows, stencils = zip(*(ao.certificate(n) for n in TARGETS))
    parts = ["-- Generated by subthird_towerfree_lab.py. Little-endian 64-bit stencils.\nnamespace SubThird.Data\n", *stencils]
    for row in rows:
        n = row["N"]
        parts.append(ao.tuple_def(f"info{n}", [n, *row["pair"], row["continuum_ground"][0],
                                  row["positive_top"][1], row["negative_magnitude"][1],
                                  row["closed_positive_radius_milli"], row["closed_complex_radius_milli"]]))
        parts.append(ao.tuple_def(f"schur{n}", [row["schur_dimension"], row["schur_test"], *row["schur_order_interval"]]))
        budget = [int(Fraction(row[key])*10**9) for key in ("proper_power_mass_upper", "ground_mass_lower_from_drop")]
        parts.append(ao.tuple_def(f"safety{n}", [row["closed_negative_radius_milli"], *budget]))
    parts.append("end SubThird.Data\n")
    return {"analysis": analytic_checks(), "cells_before_atoms": ao.an.CELLS, "spectral_ticks_per_S": ao.am.TICKS,
            "profile_radius_over_N": "1/6", "radii_variable": "w = a_N z",
            "benchmarks": rows}, "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare both products byte for byte")
    verify = parser.parse_args().verify
    results, source = build()
    for path, content in ((HERE / "results.json", json.dumps(results, indent=2, allow_nan=False)+"\n"), (DATA, source)):
        expected = content.encode()
        if path.is_file() and path.read_bytes() == expected:
            continue
        if verify:
            raise SystemExit(f"certificate mismatch: {path}")
        path.write_bytes(expected)
    print(f"{len(TARGETS)} totals, exact stencils and JSON {'verified' if verify else 'generated'}")


if __name__ == "__main__":
    main()
