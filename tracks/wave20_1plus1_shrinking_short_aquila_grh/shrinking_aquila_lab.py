"""Rebuild AN1's two signed continuum pencils and finite Fourier certificates.

Use --verify to compare both the JSON and the Lean matrix data byte for byte.
The read-only AM1/AL1/AK1 imports supply interval elementary functions, the
sieve, positive-sign pencil and integer tridiagonal inertia routines.
"""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "wave19_1plus1_aquila_energy_liliu"))
import aquila_liliu_lab as am

CELLS = 512
NEGATIVE_MATRIX_SCALE = 10**9
TARGETS = (22028, 30030, 32768, 33646, 65536)
PACKAGE = HERE.parents[1] / "lean" / "ShrinkingShortAquilaGRH1Plus1"
STENCILS = PACKAGE / "ShrinkingShortAquilaGRH1Plus1" / "Data.lean"


def minus_matrix(mesh, tick, lower):
    """Pencil for zI+T. The continuum mass has positive sign."""
    h, p, potential, atoms = mesh
    eta = am.box(tick) / (2 * am.PI * am.TICKS)
    stiffness = eta * am.box(p.lo if lower else p.hi) / h
    c = 1 + eta * am.box(potential.lo if lower else potential.hi)
    if lower:
        c = c / (1 + c * h.sq() / (am.PI.sq() * eta * am.box(p.lo)))
    k = am.integer_cut(stiffness * NEGATIVE_MATRIX_SCALE, lower)
    mass = am.integer_cut(c * h * (am.box(NEGATIVE_MATRIX_SCALE) / 6), lower)
    atom = am.integer_cut(atoms * NEGATIVE_MATRIX_SCALE, not lower)
    local = k + 2 * mass
    diag = local + am.np.r_[local[1:], am.np.int64(0)] - atom[1:]
    return diag.tolist(), (-k[1:] + mass[1:]).tolist()


def minus_cut(mesh, lower):
    lo, hi = 0, 160_000_000
    assert am.negative_pivots(*minus_matrix(mesh, hi, True)) == 0
    while hi - lo > 1:
        tick = (lo + hi) // 2
        if am.negative_pivots(*minus_matrix(mesh, tick, not lower)):
            lo = tick
        else:
            hi = tick
    cut = lo if lower else hi
    assert cut > 0
    count = am.negative_pivots(*minus_matrix(mesh, cut, not lower))
    assert (count > 0) == lower
    return cut


def packed_matrix(name, matrix):
    diag, off = matrix
    assert min(diag) > 0 and max(off) < 0
    return am.packed_definition(name, list(zip(diag, [-c for c in off] + [0])))


def primes(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


def certificate(n):
    q, weights, genuine = am.half_atoms(n)
    density = am.density(n)
    signed = am.half_mesh(n, q, weights/density, CELLS)
    empty = am.np.array([], dtype=am.np.int64)
    pure = am.half_mesh(n, empty, am.box(empty), CELLS)
    ground = list(am.mode(pure, 1))
    top = list(am.mode(signed, 1))
    bottom = [minus_cut(signed, True), minus_cut(signed, False)]
    absolute = max(top[1], bottom[1])
    assert absolute < ground[0] and 100 * top[1] < 9 * ground[0]
    # A strictly interior reciprocal, in the dimensionless variable w=a_N*z.
    pos_radius = (1000 * ground[0] - 1) // top[1]
    disc_radius = (1000 * ground[0] - 1) // absolute
    assert pos_radius > 11_111 and disc_radius > 1000
    # At either side of the bracket compute K independently in both
    # directions of the pure comparison. Both signs refer to the full space.
    cut = top[1] + 1000
    k = am.negative_pivots(*am.matrix_at(pure, cut, False))
    assert k == am.negative_pivots(*am.matrix_at(pure, cut, True)) and k > 0
    assert am.mode_cut(pure, k + 1, False) < top[0]
    assert am.negative_pivots(*am.matrix_at(signed, top[0], False)) == 1
    assert am.negative_pivots(*am.matrix_at(signed, top[0], True)) == 1
    assert am.negative_pivots(*am.matrix_at(signed, top[1], True)) == 0
    # An explicit interval matrix in an orthonormal continuum head basis:
    # l I <= Schur <= u I gives off-diagonals bounded by (u-l)/2.
    schur = [cut - top[1], cut + bottom[1]]
    def absolute_milli(eigen_tick):
        endpoint = Fraction(1000 * am.TICKS, eigen_tick) / Fraction.from_float(float(density.hi))
        return (endpoint.numerator - 1) // endpoint.denominator
    p = n - int(q[genuine][-1])
    other = n - p
    assert primes(p) and primes(other) and 3*p > n and p < other
    bad_mass = 2 * am.reduce_bounds(weights[~genuine])
    budget = density * (1 - am.from_ticks(top)/am.from_ticks(ground)) / 20
    assert bad_mass.hi < budget.lo
    pos_matrix = am.matrix_at(signed, top[1], True)
    neg_matrix = minus_matrix(signed, bottom[1], True)
    pure_matrix = am.matrix_at(pure, ground[0], False)
    vec, value = am.upper_spline_witness(*pure_matrix)
    diag, off = pure_matrix
    source = packed_matrix(f"upper{n}", pos_matrix)
    source += packed_matrix(f"lower{n}", neg_matrix)
    source += am.packed_definition(f"ground{n}", list(zip(diag, [-v for v in off]+[0], vec)))
    row = dict(N=n, pair=[p, other], distance_from_midpoint=n//2-p,
               continuum_ground=ground, positive_top=top, negative_magnitude=bottom,
               closed_positive_radius_milli=pos_radius, closed_complex_radius_milli=disc_radius,
               raw_z_positive_milli=absolute_milli(top[1]), raw_z_disc_milli=absolute_milli(absolute),
               signed_dimension=len(pos_matrix[0]), pure_dimension=len(diag),
               ground_trial_integer_form=str(value), schur_dimension=k,
               schur_test=cut, schur_order_interval=schur,
               fredholm_head_order_interval=[str(Fraction(v, cut)) for v in schur],
               schur_offdiagonal_abs_upper_twice=schur[1]-schur[0],
               schur_determinant_interval_in_tick_powers=[x**k for x in schur],
               ordered_genuine_pairs=2*int(am.np.count_nonzero(genuine)),
               ordered_pairs_with_proper_power=2*int(am.np.count_nonzero(~genuine)),
               proper_power_mass_upper=am.rounded(bad_mass)[1],
               ground_mass_lower_from_drop=am.rounded(budget)[0])
    return row, source


def cyclic_convolution(a, b):
    p = len(a)
    return [sum(a[i] * b[(j-i) % p] for i in range(p)) for j in range(p)]


def reflect(a):
    return [a[-j % len(a)] for j in range(len(a))]


def phase_check(p, f, q, length, twist):
    """Exact comparison in Z[X]/Phi_p(X). No complex floating operations."""
    spatial = [0]*p
    for x in range(p):
        v = [0]*p
        for i in range(1, length+1):
            v[(twist*i) % p] += f[(x + q*i) % p]
        a = cyclic_convolution(v, reflect(v))
        spatial = [x+y for x, y in zip(spatial, a)]
    spectral = [0]*p
    kernel = [0]*p
    for r in range(p):
        transform = [0]*p
        phase = [0]*p
        for n, value in enumerate(f):
            transform[(-r*n) % p] += value
        for i in range(1, length+1):
            phase[((r*q+twist)*i) % p] += 1
        fj = cyclic_convolution(phase, reflect(phase))
        kernel = [x+y for x, y in zip(kernel, fj)]
        a = cyclic_convolution(cyclic_convolution(transform, reflect(transform)), fj)
        spectral = [x+y for x, y in zip(spectral, a)]
    difference = [y-p*x for x, y in zip(spatial, spectral)]
    assert len(set(difference)) == 1
    kernel[0] -= p*length
    assert len(set(kernel)) == 1
    return dict(modulus=p, stride=q, length=length, twist=twist, signal=f,
                lhs_reduced=[x-spatial[-1] for x in spatial[:-1]],
                rhs_minus_modulus_lhs_constant=difference[0],
                normalized_kernel_average=str(Fraction(1, length)))


def build():
    rows, parts = zip(*(certificate(n) for n in TARGETS))
    source = "-- Generated by shrinking_aquila_lab.py. Integer stencils and spline witnesses.\nnamespace Shrinking.Data\n"
    source += "\n".join(parts)
    source += "\n-- n, p, q, lower ground, upper signed top, upper magnitude of negative end,\n"
    source += "-- certified closed positive segment and disc endpoints in thousandths of 1/a.\n"
    for row in rows:
        n = row["N"]
        fields = [n, *row["pair"], row["continuum_ground"][0],
                  row["positive_top"][1], row["negative_magnitude"][1],
                  row["closed_positive_radius_milli"], row["closed_complex_radius_milli"]]
        source += f"def info{n} : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := (" + ", ".join(map(str,fields)) + ")\n"
        schur_fields = [row["schur_dimension"], row["schur_test"], *row["schur_order_interval"]]
        source += f"def schur{n} : Nat × Nat × Nat × Nat := (" + ", ".join(map(str, schur_fields)) + ")\n"
    source += "\nend Shrinking.Data\n"
    checks = [phase_check(7, [2, -1, 0, 3, 0, -2, 1], *args)
              for args in [(1, 4, 0), (3, 5, 2), (6, 7, 4)]]
    checks += [phase_check(11, [0, 0, 3, 1, -2, 0, 0, 0, 0, 0, 0], 2, 3, 1)]
    return {"cells_before_atoms": CELLS, "spectral_ticks_per_S": am.TICKS,
            "radii_variable": "w = a_N z", "fejer_parseval": checks,
            "benchmarks": rows}, source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    results, lean = build()
    for path, content in [(HERE/"results.json", json.dumps(results, indent=2, allow_nan=False)+"\n"),
                          (STENCILS, lean)]:
        expected = content.encode("utf-8")
        if path.is_file() and path.read_bytes() == expected:
            continue
        if args.verify:
            raise SystemExit(f"certificate mismatch: {path.name}")
        path.write_bytes(expected)
    for row in results["benchmarks"]:
        print(row["N"], row["pair"], row["closed_positive_radius_milli"],
              row["closed_complex_radius_milli"], row["schur_dimension"])
