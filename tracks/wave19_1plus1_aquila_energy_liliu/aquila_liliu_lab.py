"""AM1 certificates. Run with --verify to recompute the saved rational cuts.

Physical elementary intervals and the integer prime sieve come from AL1/AK1.
Every spectral count uses integer tridiagonals and outward rational pivots.
Floating shooting paths are proposals checked by an a posteriori ODE residual.
"""
import argparse
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "wave18_1plus1_liliu_even_trace_class"))
from even_trace_operator_lab import (Interval, PI, bounds, box, density, exponential,
                                     half_atoms, half_mesh, join, mid, neumann_solution,
                                     np, prefix, reduce_bounds, rounded)

CELLS = 8192
MATRIX_SCALE = 10**12
TICKS = 10**9
ORDER = 5
TARGETS = (22028, 30030, 32768, 33646)
LEAN_DATA = (HERE.parents[1] / "lean" / "AquilaAdditiveEnergyLiLiu1Plus1" /
             "AquilaAdditiveEnergyLiLiu1Plus1" / "FineData.lean")


def integer_cut(x, lower):
    values = np.floor(x.lo) if lower else np.ceil(x.hi)
    # Exact signed int64 sums below involve fewer than 12 such summands.
    if np.max(np.abs(values)) >= 2**58:
        raise ArithmeticError("matrix integer scale")
    return values.astype(np.int64)


def matrix_at(mesh, tick, lower):
    """Loewner lower (bubble-eliminated) or upper (on splines) matrix."""
    h, p, pot, atoms = mesh
    eta = box(tick)/(2*PI*TICKS)
    stiffness = eta*box(p.lo if lower else p.hi)/h
    c = 1-eta*box(pot.lo if lower else pot.hi)
    assert np.min(c.lo) > 0
    if lower:
        loss = c*h.sq()/(PI.sq()*eta*box(p.lo))
        if np.max(loss.hi) >= 1:
            raise ArithmeticError("cell bubble is not coercive")
        c = c/(1-loss)
    stiff = integer_cut(stiffness*MATRIX_SCALE, lower)
    mass = integer_cut(c*h*(box(MATRIX_SCALE)/6), not lower)
    atom = integer_cut(atoms*MATRIX_SCALE, lower)
    local = stiff-2*mass
    diag = local + np.r_[local[1:], np.int64(0)] + atom[1:]
    off = -stiff[1:]-mass[1:]
    return diag.tolist(), off.tolist()


def negative_pivots(diag, off):
    """Inertia by congruence with rational diagonal pivots; no float decisions."""
    for power in (40, 85, 180):
        unit = 1 << power
        lo = hi = diag[0]*unit
        negatives = int(hi < 0)
        for d, c in zip(diag[1:], off):
            if lo <= 0 <= hi:
                break
            numer = (c*unit)**2
            # d*unit - numer/x increases on either open half-line.
            lo, hi = d*unit + (-numer)//lo, d*unit - numer//hi
            negatives += int(hi < 0)
        else:
            if hi < 0 or lo > 0:
                return negatives
    raise ArithmeticError("pivot overlaps zero")


def mode_cut(mesh, j, lower):
    # A positive count in the spline upper pencil gives a lower eigenvalue cut.
    lo, hi = 0, 80000000
    while hi-lo > 1:
        tick = (lo+hi)//2
        count = negative_pivots(*matrix_at(mesh, tick, lower=not lower))
        if count >= j:
            lo = tick
        else:
            hi = tick
    result = lo if lower else hi
    n = negative_pivots(*matrix_at(mesh, result, lower=not lower))
    assert (n >= j) if lower else (n < j)
    return result


def mode(mesh, j):
    return mode_cut(mesh, j, True), mode_cut(mesh, j, False)


def from_ticks(pair):
    return Interval(*pair)/TICKS


def upper_spline_witness(diag, off):
    """Find an integer nodal vector strictly negative on the upper pencil."""
    unit = 1 << 50
    pivot = diag[0]*unit
    pivots = [pivot]
    for d, c in zip(diag[1:], off):
        if pivot <= 0:
            break
        pivot = d*unit - ((c*unit)**2 + pivot-1)//pivot
        pivots.append(pivot)
    assert pivots[-1] < 0
    vector = [0]*len(diag)
    vector[len(pivots)-1] = 10**15
    for i in reversed(range(len(pivots)-1)):
        vector[i] = (-off[i]*unit*vector[i+1]+pivots[i]//2)//pivots[i]
    value = sum(d*x*x for d, x in zip(diag, vector))
    value += 2*sum(c*x*y for c, x, y in zip(off, vector, vector[1:]))
    assert value < 0
    return vector, value


def packed_definition(name, rows):
    """Each row has two or three 64-bit nonnegative entries, little endian."""
    groups = []
    for start in range(0, len(rows), 32):
        chunk = rows[start:start+32]
        word = 0
        for row in reversed(chunk):
            for value in reversed(row):
                if not 0 <= value < 2**64:
                    raise ArithmeticError("packed integer exceeds its declared width")
                word = (word << 64) | value
        groups.append(f"  ({len(chunk)}, 0x{word:x})")
    return f"def {name} : List (Nat × Nat) := [\n" + ",\n".join(groups) + "]\n"


def packed_pencils(n, signed_matrix, upper_matrix):
    d, c = signed_matrix
    signed_rows = list(zip(d, [-w for w in c]+[0]))
    d, c = upper_matrix
    vector, value = upper_spline_witness(d, c)
    pure_rows = list(zip(d, [-w for w in c]+[0], vector))
    metadata = {"signed_rows": len(signed_rows), "upper_spline_rows": len(pure_rows),
                "upper_spline_integer_form": str(value)}
    source = packed_definition(f"signed{n}", signed_rows)
    source += "\n"+packed_definition(f"ground{n}", pure_rows)
    return metadata, source


def positive_green_traces(mesh):
    """Pointwise Green diagonal bounds, integrated and summed independently."""
    h, p, pot, atoms = mesh
    r, _ = neumann_solution(h, p, pot)
    cell_r = bounds(r[1:], r[:-1])
    accum = prefix(h/(p*cell_r.sq()))
    nodes = join(box(0), accum)
    cont = reduce_bounds(h*cell_r.sq()*bounds(nodes[:-1], nodes[1:]))
    disc = reduce_bounds(atoms*r.sq()*nodes)
    return 2*PI*cont, 2*PI*disc


def profile(mesh, mode_interval):
    """Normwise residual of an exact polygonal path for the normalized IVP."""
    # March from the Neumann end. The boundary data are exactly (1,0).
    h, p, pot = (v[::-1] for v in mesh[:3])
    kappa = 2*PI/from_ticks(mode_interval)
    k0 = float(mid(kappa))
    omega = float(np.sqrt(np.mean(mid(p))*(k0-np.mean(mid(pot)))))
    upper = box(omega)/p
    lower = (pot-kappa)/omega
    a, b = mid(upper), mid(lower)
    theta = mid(h)*np.sqrt(-a*b)
    sine, cosine = np.sin(theta)/np.sqrt(-a*b), np.cos(theta)
    y = np.empty(len(a)+1)
    flux = np.empty_like(y)
    y[0], flux[0] = 1, 0
    for i in range(len(a)):
        y[i+1] = cosine[i]*y[i] + a[i]*sine[i]*flux[i]
        flux[i+1] = b[i]*sine[i]*y[i] + cosine[i]*flux[i]

    def cell_values(values):
        return Interval(np.minimum(values[:-1], values[1:]),
                        np.maximum(values[:-1], values[1:]))

    y_cell, flux_cell = cell_values(y), cell_values(flux)
    dy = (box(y[1:])-box(y[:-1]))/h
    df = (box(flux[1:])-box(flux[:-1]))/h
    error_y = upper*flux_cell - dy
    error_f = lower*y_cell - df
    squared = error_y.sq()+error_f.sq()
    residual = Interval(np.maximum(0, squared.lo), squared.hi).sqrt()
    growth = reduce_bounds(h*box((upper+lower).magnitude())/2)
    radius = (exponential(growth)*reduce_bounds(h*residual)).hi
    assert 0 < radius < 0.12
    nodes = box(y[::-1]).inflate(radius)
    cells = y_cell[::-1].inflate(radius)
    norm = reduce_bounds(h[::-1]*cells.sq()).sqrt()
    assert norm.lo > 0
    return nodes/norm, rounded(box(radius), 8)[1]


def gram_certificate(mesh, modes, tail_trace):
    # First three true invariant modes. Signs fixed by the Neumann data.
    profiles = [profile(mesh, pair) for pair in modes[:3]]
    mu = [from_ticks(pair) for pair in modes]
    atoms = mesh[-1]
    matrix = [[(mu[i]*mu[j]).sqrt()*reduce_bounds(atoms*profiles[i][0]*profiles[j][0])
               for j in range(3)] for i in range(3)]
    tests = []
    for k in (1, 2, 3):
        bmax = tail_trace - sum((matrix[i][i] for i in range(k)), box(0))
        def sufficient(tick):
            z = box(tick)/TICKS
            delta = z-mu[k]
            if delta.lo <= 0:
                return False
            sigma = delta/(delta+box(bmax.hi))
            # All denominators are positive. Gershgorin suffices for this small test.
            for i in range(k):
                diag = z-mu[i]+sigma*matrix[i][i]
                radius = sum((box((sigma*matrix[i][j]).magnitude())
                              for j in range(k) if j != i), box(0))
                if (diag-radius).lo <= 0:
                    return False
            return True
        lo, hi = 0, modes[0][1]
        assert sufficient(hi)
        while hi-lo > 1:
            m = (hi+lo)//2
            if sufficient(m):
                hi = m
            else:
                lo = m
        assert sufficient(hi)
        tests.append({"K": k, "tail_arithmetic_norm_over_S_upper": rounded(bmax)[1],
                      "top_over_S_upper_ticks": hi,
                      "top_over_ground_upper": rounded((box(hi)/TICKS)/mu[0])[1]})
    return ([[rounded(matrix[i][j]) for j in range(3)] for i in range(3)],
            [r for _, r in profiles], tests)


def compute(n):
    q, weights, genuine = half_atoms(n)
    s = density(n)
    mesh = half_mesh(n, q, weights/s, CELLS)
    # The continuum eigenvalue solver uses no arithmetic nodes or penalties.
    empty = np.array([], dtype=np.int64)
    pure = half_mesh(n, empty, box(empty), CELLS)
    modes = [mode(pure, j) for j in range(1, ORDER+1)]
    signed = mode(mesh, 1)
    top = from_ticks(signed)
    rel = top/from_ticks(modes[0])
    tr_a, tr_b = positive_green_traces(mesh)
    head = sum((from_ticks(m) for m in modes), box(0))
    tail = tr_a-head
    assert tail.lo > 0
    gram, err, tests = gram_certificate(mesh, modes, tr_b)
    # Count negative continuum directions at the actual signed upper cut.
    pure_counts = [negative_pivots(*matrix_at(pure, signed[1], side)) for side in (False, True)]
    assert pure_counts[0] == pure_counts[1] and 1 < pure_counts[0] <= ORDER
    k = pure_counts[0]
    assert k < len(modes) and modes[k][1] < signed[1] < modes[k-1][0]
    assert negative_pivots(*matrix_at(mesh, signed[1], True)) == 0
    assert negative_pivots(*matrix_at(mesh, signed[0], False)) >= 1
    bad = 2*reduce_bounds(weights[~genuine])
    budget = s*(1-rel)/20
    assert bad.hi < budget.lo
    prime = int(q[genuine][-1])
    ground_matrix = Interval(*[float(v) for v in gram[0][0]])
    # Interpret the printed decimal box outward before reusing it for a new quantity.
    ground_matrix = Interval(np.nextafter(ground_matrix.lo, -np.inf),
                             np.nextafter(ground_matrix.hi, np.inf))
    ground_relative = 1-ground_matrix/from_ticks(modes[0])
    pencil_meta, lean_source = packed_pencils(n, matrix_at(mesh, signed[1], True),
                                               matrix_at(pure, modes[0][0], False))
    return {"N": n, "eigenvalue_ticks_per_unit_S": TICKS, "continuum_modes_ticks": modes,
            "kernel_pencil_replay": pencil_meta,
            "trace_A_over_S": rounded(tr_a), "trace_B_over_S": rounded(tr_b),
            "ground_rayleigh_over_ground": rounded(ground_relative),
            "ground_rayleigh_raw": rounded(s*(from_ticks(modes[0])-ground_matrix)),
            "continuum_tail_after_five_over_S": rounded(tail),
            "lambda6_over_S_upper": rounded(box(2)*PI*(box(277)/1000)/
                                 (box((11*3)**2)*PI.sq()/4+box(3)/4))[1],
            "ground_shooting_uniform_errors_modes_1_to_3": err, "M3_over_S": gram,
            "tail_norm_schur_tests": tests, "exact_schur_dimension_at_upper": pure_counts[0],
            "signed_top_ticks": signed, "signed_top_over_ground": rounded(rel),
            "proper_power_mass": rounded(bad), "arithmetic_mass_lower_from_drop": rounded(budget)[0],
            "ordered_genuine_pairs": 2*int(np.count_nonzero(genuine)),
            "ordered_pairs_with_proper_power": 2*int(np.count_nonzero(~genuine)),
            "centered_genuine_pair": [n-prime, prime]}, lean_source


def chang_example(histogram, size):
    """Prove a finite large-spectrum cut with directed cosine polynomials."""
    p = len(histogram)
    error = 2.0**-35
    assert 4**26 * 2**35 < math.factorial(26)
    residues = np.arange(p)
    phases = 2*PI*box(np.minimum(residues, p-residues))/p
    polynomial = box(1)
    for j in reversed(range(1, 13)):
        polynomial = 1-phases.sq()*polynomial/((2*j-1)*(2*j))
    cosines = polynomial.inflate(error)
    spectrum, generators, span = [], [], {0}
    for r in range(p):
        squared = reduce_bounds(box(histogram)*cosines[(r*residues) % p])
        if squared.hi < size**2/4:
            continue
        assert squared.lo >= size**2/4
        spectrum.append(r)
        if r not in span:
            generators.append(r)
            span = span | {(x+r) % p for x in span} | {(x-r) % p for x in span}
    assert set(spectrum) <= span
    return {"normalized_threshold": "1/2", "spectrum": spectrum,
            "maximal_dissociated_generators": generators, "signed_span": sorted(span)}


def run():
    rows, lean_sources = zip(*(compute(n) for n in TARGETS))
    lean_data = ("import Init\n\n/-! Packed exact integer pencils generated by "
                 "aquila_liliu_lab.py.\nEach chunk has a row count and a natural "
                 "number in little-endian 64-bit limbs. -/\nnamespace Aquila.FineData\n\n" +
                 "\n".join(lean_sources)+"\nend Aquila.FineData\n")
    # Closed mixed spectrum on length 1/6 with p=1, V=0 and no atoms.
    cells = 256
    ones = box(np.ones(cells))
    model_mesh = (ones/(6*cells), ones, box(np.zeros(cells)), box(np.zeros(cells+1)))
    control = [mode(model_mesh, j) for j in range(1, 4)]
    for j, cut in enumerate(control, 1):
        exact = box(2)/(9*PI*(2*j-1)**2)
        assert cut[0] < (exact*TICKS).lo and (exact*TICKS).hi < cut[1]
    # Exact finite integer energy and cyclic fourth moment expansion at p=17.
    # In the power basis of Z[x]/Phi_17, summing characters is 17 at residue 0.
    p = 17
    example = [0, 1, 3, 7, 8]
    diffs = [sum((i-j) % p == d for i in example for j in example) for d in range(p)]
    energy = sum(v*v for v in diffs)
    spectrum = [0]*p
    for r in range(p):
        for d, v in enumerate(diffs):
            for e, w in enumerate(diffs):
                spectrum[r*(d-e) % p] += v*w
    constant = spectrum[0] - spectrum[-1]
    assert len(set(spectrum[1:])) == 1 and constant == p*energy
    return {"cells_before_atom_insertion": CELLS, "uniform_drop_fraction": "1/17203200",
            "constant_coefficient_control_256_cells_ticks": control,
            "energy_example": {"modulus": p, "residues": example, "difference_counts": diffs,
                               "energy": energy, "fourth_moment_unnormalized": constant,
                               "chang": chang_example(diffs, len(example))},
            "moduli": rows}, lean_data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result, lean_data = run()
    data = json.dumps(result, indent=2, allow_nan=False)+"\n"
    destination = HERE/"results.json"
    if args.verify:
        if destination.read_text() != data or LEAN_DATA.read_text() != lean_data:
            raise SystemExit("certificate mismatch")
        print("Verified physical cuts, integer pencils, invariant Gram tests and prime budgets.")
    else:
        destination.write_text(data)
        LEAN_DATA.write_text(lean_data)
    for row in result["moduli"]:
        print(row["N"], row["signed_top_over_ground"], row["exact_schur_dimension_at_upper"])
