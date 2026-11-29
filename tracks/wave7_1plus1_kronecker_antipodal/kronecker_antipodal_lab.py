#!/usr/bin/env python3
"""Track AA3. Exact Jacobi certificates and smooth, all-zero spectral reconstructions."""
import argparse
import hashlib
import importlib.util
import itertools
import json
import math
import sys
from fractions import Fraction
from functools import cache
from pathlib import Path

# Reuse the fixed Track F window, Ramanujan sums, and Fourier integration grid.
# Importing a shared helper must not write into its track.
HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
source = HERE.parent / "wave2_spectral_large_sieve" / "spectral_sieve_lab.py"
spec = importlib.util.spec_from_file_location("track_f", source)
f = importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
import numpy as np

# N=30 exercises cancellation of the local mod-3 character on powers of 3.
SPECTRAL_D = (15, 103, 411, 1019, 4999, 9967)
EXACT_D = (3, 7, 15, 35, 39, 87, 455, *SPECTRAL_D)


def jacobi(n, d):
    """Jacobi reciprocity, including negative n, powers of two, and nonunits."""
    assert d > 0 and d % 2 == 1
    n %= d
    sign = 1
    while n:
        while n % 2 == 0:
            n //= 2
            if d % 8 in (3, 5):
                sign = -sign
        if n % 4 == d % 4 == 3:
            sign = -sign
        n, d = d % n, n
    return sign if d == 1 else 0


def euler_product(n, d):
    value = 1
    for p, power in f.prime_factors(d):
        assert power == p
        residue = pow(n % p, (p-1)//2, p)
        value *= residue if residue in (0, 1) else -1
    return value


def exact_diagonal(d, bases):
    """Integer coefficients in front of each common log/window monomial on an orbit."""
    assert d % 4 == 3 and f.mu(d) != 0
    n = 2*d
    chi = [jacobi(i, d) for i in range(d)]
    assert all(s == euler_product(i, d) for i, s in enumerate(chi))
    counts = dict(prime_pairs=0, power_only_pairs=0, nonunit_power_pairs=0,
                  unit_pairs=0, positive_split_pairs=0, ordered_positions=n-1)
    restricted = twisted = mixed = 0
    for m in range(1, n):
        k = n-m
        left, right = chi[m % d], chi[k % d]
        unit = int(math.gcd(m, d) == 1)
        # Independent evaluations of both endpoints. These are coefficientwise
        # identities for arbitrary identical endpoint weights.
        assert left*left == unit and right == -left
        assert (unit+left)*(unit+right) == 0
        assert left+right == 0 and left*right == -unit
        if bases[m] and bases[k]:
            restricted += unit
            twisted += left*right
            mixed += right
            counts["unit_pairs"] += unit
            counts["positive_split_pairs"] += int(left == right == 1)
            if bases[m] == m and bases[k] == k:
                counts["prime_pairs"] += 1
            else:
                counts["power_only_pairs"] += 1
            counts["nonunit_power_pairs"] += 1-unit
    assert mixed == 0 and restricted+twisted == 0
    assert chi[0] == 0 and counts["positive_split_pairs"] == 0
    return dict(D=d, N=n, midpoint_base=int(bases[d]), **counts)


def exact_certificates():
    _, bases = f.prime_power_data(2*max(EXACT_D))
    ds = sorted(set(d for d in range(3, 752, 4) if f.mu(d)) | set(EXACT_D))
    records = [exact_diagonal(d, bases) for d in ds]
    return dict(D_through=751, extra_D=[d for d in ds if d > 751],
                number_of_targets=len(ds),
                ordered_positions=sum(row["ordered_positions"] for row in records),
                all_rows_sha256=hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest(),
                examples=[row for row in records if row["D"] in EXACT_D])


def exact_opposite_signs():
    """In the narrow N=46 window the only possible atom is the ramified midpoint."""
    n, d = 46, 23
    assert jacobi(d, d) == 0
    witness = {}
    for q, j, expected in [(1, 4, 1), (5, 1, -1)]:
        assert (q*j)**2 < n < 4*(q*j)**2  # omega(qj/Q) > 0
        ram = f.ramanujan(q)
        coeff = [int(ram[(2-n) % q]), -2*int(ram[(-n) % q]), int(ram[(-2-n) % q])]
        assert coeff == [expected, -2*expected, expected]
        witness[str(q)] = dict(kernel_positive_at_j=j, quadratic_coefficients=coeff)
    return dict(N=n, window_radius="1/(4N)", only_lattice_node=d, by_q=witness)


def local_moment_checks():
    """Count local factors in both prime-parameter families for moments through order two."""
    checks = {}
    for coefficient, residue in [(2, 3), (6, 1)]:
        tested = 0
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            for order in range(3):
                good = 0
                for k, *ends in itertools.product(range(p), repeat=order+1):
                    r = 4*k+residue
                    good += int(r % p != 0 and all(m % p and (coefficient*r-m) % p for m in ends))
                beta = Fraction(good, p**(1+order))*Fraction(p, p-1)**(1+2*order)
                if p == 2:
                    expected = 2**(1+order)
                elif coefficient % p == 0:
                    expected = Fraction(p, p-1)**order
                else:
                    expected = (1-Fraction(1, (p-1)**2))**order
                assert beta == expected
                tested += 1
        checks[f"N={coefficient}r"] = tested
    return checks


@cache
def truncated_twin_constant(limit):
    primes = np.ones(limit+1, dtype=bool)
    primes[:2] = False
    for p in range(2, math.isqrt(limit)+1):
        if primes[p]:
            primes[p*p::p] = False
    odd = np.flatnonzero(primes)[1:].astype(float)
    return float(np.exp(np.log1p(-1/(odd-1)**2).sum()))


@cache
def character_turns(q):
    """Every character on the units, stored in exact rational turns modulo one."""
    local = []
    for p, pk in f.prime_factors(q):
        order = f.phi(pk)
        tables = []
        if p == 2 and pk >= 8:
            length = order//2
            for sign, freq in itertools.product(range(2), range(length)):
                tables.append({(-1)**s * pow(5, j, pk) % pk:
                               (Fraction(sign*s, 2)+Fraction(freq*j, length)) % 1
                               for s in range(2) for j in range(length)})
        else:
            gen = next(g for g in range(1, pk) if math.gcd(g, pk) == 1 and
                       all(pow(g, order//r, pk) != 1 for r, _ in f.prime_factors(order)))
            tables = [{pow(gen, j, pk): Fraction(k*j, order) % 1 for j in range(order)}
                      for k in range(order)]
        local.append((pk, tables))
    tables = []
    for factors in itertools.product(*(tables for _, tables in local)):
        table = {a: sum((tab[a % pk] for (pk, _), tab in zip(local, factors)), Fraction()) % 1
                 for a in range(q) if math.gcd(a, q) == 1}
        tables.append(table)
    assert len(tables) == f.phi(q)
    return tables


def primitive_table(modulus, turns):
    """Smallest divisor through which the restriction to units factors."""
    for d in f.divisors(modulus):
        values = {}
        for a, phase in turns.items():
            if a % d in values and values[a % d] != phase:
                break
            values[a % d] = phase
        else:
            return d, values
    raise AssertionError("no inducing divisor")


def phase(t):
    return np.exp(2j*math.pi*float(t))


def projection_test(d, q, chars, primitives):
    """Independent character-by-character test of discrete AND parity projections."""
    worst = 0.
    mod = math.lcm(d, q)
    units = list(chars[0])
    n = 2*d
    lam, base = f.prime_power_data(n)
    points = np.flatnonzero((lam > 0) & (np.arange(n+1) > n/4) & (np.arange(n+1) < 3*n/4))
    mass = np.ones(len(points))
    shifted = projected_atoms(d, q, points, base[points], mass)[1]
    for a in units:
        coeffs = np.array([sum(phase(Fraction(b, q)-turn[b]) for b in units)
                           * phase(turn[a])/len(units) for turn in chars])
        for i, m in enumerate(points):
            terms = [phase(vals[int(m) % cond]) if math.gcd(int(m), cond) == 1 else 0.
                     for cond, vals in primitives]
            expected = sum(vec[i]*phase(Fraction(a*(int(m)+shift), q)) for shift, vec in shifted.items())
            worst = max(worst, abs(coeffs @ terms-expected))
        z = n*0.55
        direct = 0j
        for weight, (cond, vals) in zip(coeffs, primitives):
            assert cond > 1 and mod % cond == 0
            even = vals[(-1) % cond] == 0
            direct += weight * (1 if even else 1/z) / (0.55*(1-z**-2))
        parity = (phase(Fraction(a, q))/(0.55-1/n)-phase(Fraction(-a, q))/(0.55+1/n))/2
        worst = max(worst, abs(direct-parity))
    return worst


def conductor_certificates():
    tested = 0
    max_projection_error = 0.
    examples = []
    for d, qs in [(7, range(1, 7)), (19, range(1, 19)), (15, [1, 2, 3, 4, 5])]:
        for q in qs:
            chars = character_turns(q)
            primitives = []
            mod = math.lcm(q, d)
            for chi in chars:
                conductor, _ = primitive_table(q, chi)
                product = {a: (chi[a % q]+(Fraction(1, 2) if jacobi(a, d) == -1 else 0)) % 1
                           for a in range(mod) if math.gcd(a, mod) == 1}
                cond, vals = primitive_table(mod, product)
                assert cond > 1
                if math.gcd(q, d) == 1:
                    assert cond == conductor*d
                if (q, d, conductor) == (3, 15, 3):
                    examples.append(dict(D=d, q=q, original=conductor, twisted=cond))
                    assert cond == 5
                primitives.append((cond, vals))
                tested += 1
            # The spectral expansion here uses q <= sqrt(N) and N > 16.
            if d > 8 and q*q <= 2*d:
                err = projection_test(d, q, chars, primitives)
                max_projection_error = max(max_projection_error, err)
    assert max_projection_error < 1e-12 and examples
    return dict(exact_product_conductors=tested, shared_factor=examples,
                maximum_complex_projection_error=max_projection_error)


def projected_atoms(d, q, points, bases, mass):
    """Map additive phase shift -> atom weights. Physical node always stays at m."""
    base = mass.copy()
    for p, pk in f.prime_factors(q):
        base[bases == p] *= -1/(p-1) if pk == p else 0
    signs = np.fromiter((jacobi(int(m), d) for m in points), dtype=float, count=len(points))
    twisted = {0: base*signs}
    # A primitive twist can REMOVE ramification at a shared prime p.
    # Only the quadratic local character in the Gauss projection survives there.
    for p, pk in f.prime_factors(q):
        if d % p or p != pk:
            continue
        s = q//p
        mask = bases == p
        if not mask.any():
            continue
        local = np.zeros_like(mass)
        local[mask] = mass[mask]*[jacobi(int(m), d//p) for m in points[mask]]
        for b in range(1, p):
            shift = (s*pow(s, -1, p)*b) % q
            twisted[shift] = twisted.get(shift, 0.) + local*(jacobi(b, p)/(p-1))
    return {0: base}, twisted


def discrete_pair(n, radius, m, left, right, h, ram, q):
    """FFT in the physical sum, with the exact shifted Ramanujan phase on each channel."""
    k = np.arange(-2*radius, 2*radius+1)
    size = f.next_power_two(len(k))
    def transform(atoms):
        values = np.zeros(2*radius+1)
        values[m-(n//2-radius)] = atoms
        return np.fft.rfft(values, n=size)
    a = {s: transform(t) for s, t in left.items()}
    b = a if right is left else {s: transform(t) for s, t in right.items()}
    return math.fsum(float(np.fft.irfft(u*v, n=size)[:len(k)] @
                           (h[np.abs(k)]*ram[(k+i+j) % q]))
                     for i, u in a.items() for j, v in b.items())


def continuous_pairs(grid, q, constant, phase_sites, atoms, points, scale):
    """Pair densities at phase sites 0,0,+1,-1 with each other and with each atom."""
    n = grid.n
    h = -grid.coeff[q::q].sum(axis=0)
    h[0] += constant
    ram = f.ramanujan(q)
    gram = (grid.fourier_products @ h)*ram[(phase_sites[:, None]+phase_sites-n) % q]*scale
    fields = np.fft.irfft(grid.integrals*h, n=grid.eval_size)*grid.eval_size
    at_m = fields[:, ((points-n//2)*grid.grid_multiple) % grid.eval_size]
    cd = np.column_stack([
        sum((at_m*ram[(phase_sites[:, None]+points+shift-n) % q]) @ vec
            for shift, vec in measure.items())*scale for measure in atoms
    ])
    return gram, cd


def direct_twist_square(n, q, m, atoms, norm):
    """Independent physical-space quadrature and direct atom pairs for selected small cases."""
    Q = math.sqrt(n)
    sites = np.array([0, 0, 1, -1])
    tr = np.array([0., 0., 1., -1.])
    u, du = f.panel_rule(0.25, 0.75)
    t, dt = f.panel_rule(0.5, 1.)
    nodes = np.r_[u, m/n]
    fields = f.density_samples(u, n)
    k = m[:, None]+m-n
    const = math.fsum(float(f.omega(j/Q))*Q/j for j in range(q, math.isqrt(n)+1, q))
    hh = np.full_like(k, const, dtype=float)
    at_nodes = np.tile((const*(fields @ du))[:, None], (1, len(nodes)))
    for j in range(q, math.isqrt(n)+1, q):
        x = j/Q
        hh -= f.omega(abs(k)/(n*x))/x
        for sign in (-1, 1):
            at_nodes -= f.density_samples(1-nodes[:, None]+sign*x*t, n) @ (dt*f.omega(t))
    ram = f.ramanujan(q)
    gram = (at_nodes[:, :len(u)]*du) @ fields.T * ram[(sites[:, None]+sites-n) % q]
    cd = sum((at_nodes[:, len(u):]*ram[(sites[:, None]+m+i-n) % q]) @ vec for i, vec in atoms.items())
    dd = sum(left @ (hh*ram[(k+i+j) % q]) @ right
             for i, left in atoms.items() for j, right in atoms.items())
    return float((tr @ gram @ tr+2*tr @ cd+dd)*norm/n)


def one_target(d):
    n = 2*d
    Q, top, radius = math.sqrt(n), math.isqrt(n), n//4
    lam, bases = f.prime_power_data(n)
    m = np.flatnonzero((lam > 0) & (np.abs(np.arange(n+1)-d) <= radius))
    window = f.bump(4*(m/n-0.5))
    base = lam[m]*window
    signs = np.array([jacobi(int(i), d) for i in m])
    raw = [{0: base}, {0: base*signs}, {0: base*(signs*signs+signs)}]
    centered = np.zeros((3, 2*radius+1))
    for i, a in enumerate(raw):
        centered[i, m-(d-radius)] = a[0]
    direct = centered @ centered[:, ::-1].T
    restricted = float((centered[0]*(centered[1] != 0)) @ centered[0, ::-1])
    assert abs(direct[0, 1])+abs(direct[1, 1]+restricted)+abs(direct[2, 2]) < 1e-9
    r = np.arange(1, top+1)
    norm = float(Q/f.omega(r/Q).sum())
    constants = np.r_[0., f.omega(r/Q)*Q/r]
    grids = [f.ContinuousPairing(n, bw, sp) for bw, sp in [(640, 512), (1280, 1024)]]
    bumps = f.normal_bumps(n, Q)
    offsets = np.arange(n//2+1)
    delta = np.zeros(len(offsets))
    sites = np.array([0, 0, 1, -1])
    rows = []
    max_refinement = max_closure = 0.
    physical_space_checks = {}
    ledgers = np.zeros((4, 3))  # aggregate arithmetic, local, trivial for Lambda, cross, twist, F
    for q in range(1, top+1):
        scale = norm/n
        const = float(constants[q::q].sum())
        h = np.full(len(offsets), const)
        for j in range(q, top+1, q):
            region, vals = bumps[j]
            h[region] -= vals
        h *= scale
        ram = f.ramanujan(q)
        delta += h*ram[offsets % q]
        def pair(a, b):
            return discrete_pair(n, radius, m, a, b, h, ram, q)
        atoms = projected_atoms(d, q, m, bases[m], base)
        cross = pair(atoms[0], atoms[1])
        dd = np.array([[pair(atoms[0], atoms[0]), cross], [cross, pair(atoms[1], atoms[1])]])
        raw_pairs = np.array([pair(raw[0], raw[0]), pair(raw[0], raw[1]),
                              pair(raw[1], raw[1]), pair(raw[2], raw[2])])
        local = raw_pairs - np.array([dd[0, 0], dd[0, 1], dd[1, 1], dd.sum()])
        lead = f.mu(q)/f.phi(q)
        p = np.array([n*lead, 0., 0., 0.])
        trivial = np.array([[0., -lead, 1., 1.], [0., 0., 1., -1.]])
        regular = np.vstack([p, np.zeros(4)])-trivial
        outputs = []
        for grid in grids:
            gram, cd = continuous_pairs(grid, q, const, sites, atoms, m, scale)
            pp = float(p @ gram @ p)
            pz = p @ (gram @ regular.T-cd)
            regular_discrete = regular @ cd
            zz = regular @ gram @ regular.T-regular_discrete-regular_discrete.T+dd
            td = trivial @ cd
            tt_correction = -td-td.T-trivial @ gram @ trivial.T
            outputs.append(np.array([pp, *pz, zz[0, 0], zz[0, 1], zz[1, 1],
                                     tt_correction[0, 0], tt_correction[0, 1], tt_correction[1, 1]]))
        max_refinement = max(max_refinement, float(np.max(abs(outputs[0]-outputs[1]))))
        pp, pzu, pzt, zzu, zzm, zzt, tru, trm, trt = outputs[-1]
        if (d, q) in {(15, 3), (103, 1), (103, 4)}:
            value = direct_twist_square(n, q, m, atoms[1], norm)
            physical_space_checks[str(q)] = dict(Z2_twist=value, difference=value-zzt)
            assert abs(value-zzt) < 2e-7
        zf = zzu+2*zzm+zzt
        spectral = np.array([pp-2*pzu+zzu, -pzt+zzm, zzt, pp-2*(pzu+pzt)+zf])
        trivial_row = np.array([tru, trm, trt, tru+2*trm+trt])
        closure = spectral+trivial_row+local-raw_pairs
        max_closure = max(max_closure, float(np.max(abs(closure))))
        ledgers += np.column_stack((raw_pairs, local, trivial_row))
        rows.append([q, pp, pzu, pzt, zzu, zzm, zzt, zf])
    refs = np.array([direct[0, 0], direct[0, 1], direct[1, 1], direct[2, 2]])
    delta_error = float(np.max(abs(delta-(offsets == 0))))
    diagonal_error = float(np.max(abs(ledgers[:, 0]-refs)))
    assert max_refinement < 2e-7 and max_closure < 1e-8, (d, max_refinement, max_closure)
    assert delta_error < 2e-12 and diagonal_error < 2e-7, (d, delta_error, diagonal_error)
    columns = np.asarray(rows)
    totals = [math.fsum(col) for col in columns.T[1:]]
    def sign_summary(values):
        tol = 1e-7
        return dict(positive=int((values > tol).sum()), negative=int((values < -tol).sum()),
                    near_zero=int((abs(values) <= tol).sum()), sum_abs=float(abs(values).sum()),
                    max_abs_over_Q=float(np.max(abs(values))/Q))
    # Independent trapezoidal integral of the fixed window product.
    u = np.arange(32768)/32768
    iw = float(f.bump(4*(u-0.5)) @ f.bump(4*(0.5-u))/len(u))
    cutoff = 1_000_000
    main_upper = n*iw*2*truncated_twin_constant(cutoff)
    for p, _ in f.prime_factors(d):
        main_upper *= (p-1)/(p-2)
    pmask = prime_mask(n, radius, bases)
    prime_weights = centered[0]*pmask
    return dict(D=d, N=n, normalizer=norm, I_w=iw, pole_sum=totals[0],
                singular_main_Euler_tail_bracket=[main_upper*(1-1/(cutoff-1)), main_upper],
                R_w=float(refs[0]), R_w_unit=restricted, R_w_prime=float(prime_weights @ prime_weights[::-1]),
                Z1_base=totals[1], P_Ztwist=totals[2], Z2_base=totals[3],
                Zbase_Ztwist=totals[4], Z2_twist=totals[5], Z2_F=totals[6],
                Z2_F_minus_2Z1_F=totals[6]-2*(totals[1]+totals[2]),
                signs_base=sign_summary(columns[:, 4]), signs_twist=sign_summary(columns[:, 6]),
                sign_examples=dict(positive_q=columns[columns[:, 6] > 1e-7, 0][:3].astype(int).tolist(),
                                   negative_q=columns[columns[:, 6] < -1e-7, 0][:3].astype(int).tolist()),
                endpoints=[[float(x) for x in row] for row in ledgers], by_q=rows,
                physical_space_checks=physical_space_checks,
                max_bandwidth_change=max_refinement, max_row_closure=max_closure,
                delta_uniform_error=delta_error, max_diagonal_error=diagonal_error)


def prime_mask(n, radius, bases):
    labels = np.arange(n//2-radius, n//2+radius+1)
    return bases[labels] == labels


def compute():
    return dict(schema=1, exact=exact_certificates(), conductors=conductor_certificates(),
                narrow_window_sign_proof=exact_opposite_signs(), moment_local_checks=local_moment_checks(),
                singular_series_prime_cutoff=1_000_000,
                by_q_columns=["q", "PP", "PZ_base", "PZ_twist", "Z2_base", "Zbase_Ztwist",
                              "Z2_twist", "Z2_F"],
                endpoints_rows=["Lambda^2", "Lambda x twist", "twist^2", "F^2"],
                endpoints_columns=["arithmetic", "local", "trivial"],
                bandwidths=[640, 1280], samples_per_width=[512, 1024],
                spectra=[one_target(d) for d in SPECTRAL_D])


def compare(expected, actual, path="results"):
    if isinstance(actual, dict):
        assert expected.keys() == actual.keys(), path
        for k in actual:
            compare(expected[k], actual[k], f"{path}.{k}")
    elif isinstance(actual, list):
        assert len(expected) == len(actual), path
        for i, (a, b) in enumerate(zip(expected, actual)):
            compare(a, b, f"{path}[{i}]")
    elif isinstance(actual, float):
        assert math.isclose(expected, actual, rel_tol=2e-11, abs_tol=2e-8), (path, expected, actual)
    else:
        assert expected == actual, path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and compare with the saved certificate")
    args = parser.parse_args()
    result = compute()
    file = HERE / "results.json"
    if args.verify:
        compare(json.loads(file.read_text()), result)
    else:
        payload = json.dumps(result, indent=1, allow_nan=False)+"\n"
        assert len(payload.encode()) < 300_000
        file.write_text(payload)
    assert file.stat().st_size < 300_000
    print(f"Verified {result['exact']['number_of_targets']} exact targets, "
          f"{len(result['spectra'])} spectra and {file.stat().st_size} certificate bytes.")


if __name__ == "__main__":
    main()
