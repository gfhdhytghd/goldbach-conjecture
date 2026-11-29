#!/usr/bin/env python3
"""Reproduce the rational certificates in THEOREMS.md. Uses only the standard library."""

import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


MESH = 128
SCALE = 10_000
X0 = 2**60
VERIFY_TO = 4 * 10**18


def decimal_interval(lo, hi, digits=12):
    scale = 10**digits
    lower = lo * scale // 1
    upper = -(-hi * scale // 1)

    def fixed(n):
        return f"{n // scale}.{n % scale:0{digits}d}"

    return [fixed(lower), fixed(upper)]


def log_unit(v, terms=24):
    """Enclose log(v), 1 <= v <= 2, using the positive atanh series."""
    v = F(v)
    assert 1 <= v <= 2
    z = (v - 1) / (v + 1)
    lo = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))
    return lo, lo + tail


def log_nat(n):
    k = n.bit_length() - 1
    lo, hi = log_unit(F(2))
    rem_lo, rem_hi = log_unit(F(n, 2**k))
    return k * lo + rem_lo, k * hi + rem_hi


def atan_interval(z, terms=12):
    partial = sum((-1)**j * z**(2*j+1) / (2*j+1) for j in range(terms))
    adjacent = partial + (-1)**terms * z**(2*terms+1) / (2*terms+1)
    return min(partial, adjacent), max(partial, adjacent)


def pi_bounds():
    a, b = atan_interval(F(1, 5))
    c, d = atan_interval(F(1, 239))
    return 16*a - 4*d, 16*b - 4*c


def sqrt_up(value, scale=10**9):
    scaled = value * scale**2
    root = isqrt(scaled.numerator // scaled.denominator)
    return F(root + (F(root**2) < scaled), scale)


def cover(b):
    """Left rectangles for the folded Poisson weight, rounded down again."""
    d = b * (1-b)
    def weight(i):
        t = F(i, MESH)
        return int(SCALE * min(t*t/d, d/(1-t)**2))
    rows = [weight(i) for i in range(MESH//16, MESH//2)]
    assert rows == sorted(rows)
    assert 0 <= rows[0] <= rows[-1] <= SCALE
    return rows, F(2*sum(rows), MESH*SCALE)


def fejer_retention(bandwidth, radius):
    # W(v-u) >= exp(-2|u|) W(v). Integrate the Fejer density over [-r,r].
    tail = 4/(F(314, 100)*bandwidth*radius)
    return (1-2*radius)*max(0, 1-tail)


def certificates():
    log2lo, log2hi = log_nat(2)
    pilo, pihi = pi_bounds()
    assert F(69, 100) < log2lo < log2hi < F(694, 1000)
    assert pilo > F(314, 100)
    assert log_nat(6)[0] > F(5, 3)
    assert F(3, 4) + (F(9, 2)**2/4 + F(3, 2))/14**2 < F(5, 6)
    assert 4*(61*log2hi)**2 < 2*60**2
    assert 2 < 5*log2lo**2
    assert (60*log2hi)**2 / 2**30 < F(2, 10**6)
    assert 5*(60*log2hi)**2 / X0 < F(1, 10**13)
    assert 5*F(2, 10**6) < F(1, 2)  # H/sqrt(x) < 2 sqrt(1/16)
    assert 4*(60*log2lo)**2 > 3
    assert X0//16 >= 599
    assert (1+F(1, 10**13))*F(15, 16) < 1
    assert 2*(1+F(1, 10**13)) < F(2000001, 1000000)
    assert F(1, 10**13) + F(2, 10**6)/(4*pilo) < F(1, 10**6)
    assert X0 < VERIFY_TO-2

    centers = []
    for j in range(1, 6):
        b = F(j, 10)
        rows, mass = cover(b)
        centers.append((mass, b))
    mass, b = max(centers)
    rows, _ = cover(b)
    d = b*(1-b)

    # Within each dyadic frequency cutoff, maximize the certified retained
    # fraction over the grid of tube radii. A compact Fourier support and a
    # compact prime detector are imposed on different functions.
    bandwidths = []
    for exponent in range(16, 25):
        B = 2**exponent
        retention, radius = max((fejer_retention(B, F(1, 2**j)), F(1, 2**j))
                                for j in range(6, 17))
        bandwidths.append((B, radius, retention))

    trials = []
    for denominator in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
        eta = F(1, denominator)
        ell = F(2000001, 1000000)/(1-eta)
        power_sq = F(2, 10**6)/(4*d*(1-eta)**2)
        residual = F(12, 5)*16**3/(eta*(1-eta)*X0)
        # Keep the least bandwidth meeting all component caps. If none passes,
        # report the bound with the largest available bandwidth.
        for B, radius, retention in bandwidths:
            spectral = F(2028, 1000)*ell/(F(314, 100)*retention)
            norm = sqrt_up(spectral/4) + sqrt_up(power_sq) + residual
            passes = (spectral/4 < F(571, 1000)**2 and power_sq < F(15, 10000)**2
                      and residual < F(1, 10**6) and norm*norm < mass-F(2, 10**6))
            if passes:
                break
        trials.append({
            "eta": str(eta), "bandwidth": B, "tube_radius": str(radius),
            "retention_lower": str(retention), "spectral_upper": str(spectral),
            "power_norm_sq_upper": str(power_sq), "remainder_norm_upper": str(residual),
            "variance_upper": str(norm*norm), "passes": passes,
        })
    best = next(row for row in trials if row["passes"])
    assert b == F(2, 5) and sum(rows) == 211017 and best["eta"] == "1/128"
    assert best["bandwidth"] == 2**22 and best["tube_radius"] == "1/2048"
    assert F(best["spectral_upper"])/4 < F(571, 1000)**2
    assert F(best["power_norm_sq_upper"]) < F(15, 10000)**2
    assert F(best["remainder_norm_upper"]) < F(1, 10**6)
    norm_cap = F(573, 1000)
    assert F(571, 1000) + F(15, 10000) + F(1, 10**6) < norm_cap
    assert norm_cap**2 < F(329, 1000) < mass - F(2, 10**5)
    # The unrounded uniform target is forced by x = 2.
    c_lo, c_hi = 2/log2hi**2, 2/log2lo**2
    assert 4 < c_lo < c_hi < F(417, 100)
    return {
        "target": "even sums of two primes; all real x >= 2; (x, x + C log(x)^2]",
        "paper_assumptions": ["Riemann hypothesis", "Oliveira e Silva-Herzog-Pardi finite verification"],
        "formal_status": "Deduction from finite prime moment inequalities; RH-to-moments is a paper proof",
        "sharp_global_C": {"exact": "2 / log(2)^2", "outward": decimal_interval(c_lo, c_hi)},
        "large_x_C": 4, "large_x_from": X0, "finite_verified_to": VERIFY_TO,
        "log_finite_cutoff_minus_two": decimal_interval(*log_nat(VERIFY_TO-2)),
        "log_two": decimal_interval(log2lo, log2hi), "pi": decimal_interval(pilo, pihi),
        "cover": {"mesh": MESH, "scale": SCALE, "cutoff": "1/16",
                  "continuous_uncut_optimal_b": "(5 - sqrt(7)) / 6",
                  "grid_b_and_mass": [[str(t), str(q)] for q, t in centers],
                  "selected_b": str(b), "center_squared": str(d), "weights": rows,
                  "mass": str(mass), "weight_sum_left": sum(rows)},
        "bandwidth_candidates": [{"B": B, "radius": str(r), "retention_lower": str(c)}
                                 for B, r, c in bandwidths],
        "trapezoids": trials, "selected_eta": best["eta"], "selected_bandwidth": best["bandwidth"],
        "first_moment_loss_upper": "1/1000000", "norm_upper": str(norm_cap),
        "certified_variance_upper": str(norm_cap**2),
        "empty_interval_variance_lower": str(mass-F(2, 10**6)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the existing results.json")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so all certificate assertions execute")
    data = certificates()
    output = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    path = Path(__file__).resolve().with_name("results.json")
    if args.check:
        if path.read_text() != output:
            raise SystemExit("results.json differs from the rational computation")
    else:
        path.write_text(output)
    print(f"C* in {data['sharp_global_C']['outward']}, Q = {data['cover']['mass']}, eta = {data['selected_eta']}")


if __name__ == "__main__":
    main()
