# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy==2.5.5", "python-flint==0.8.0"]
# ///
"""AC1: finite Kloosterman fibres, certified saddle integrals and fixed-scale even-target RMS."""
import argparse
import json
import math
import os
from fractions import Fraction as F
from pathlib import Path
import shutil
import sys

try:
    import numpy as np
    from flint import acb, arb, ctx, fmpz_poly
except ModuleNotFoundError:
    if shutil.which("uv"):
        os.execvp("uv", ["uv", "run", "--no-project", "--script", __file__, *sys.argv[1:]])
    raise SystemExit("Run with uv or install the dependencies in the script header.")

RESULTS = Path(__file__).with_name("results.json")
GRID = 10**18


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def iroot(number, degree):
    lo, hi = 0, 1 << ((number.bit_length()+degree-1)//degree)
    while hi-lo > 1:
        middle = (hi+lo)//2
        if middle**degree <= number:
            lo = middle
        else:
            hi = middle
    return hi if hi**degree <= number else lo


def arithmetic(n):
    prime = np.ones(n+1, dtype=bool)
    prime[:2] = False
    mu = np.ones(n+1, dtype=int)
    mu[0] = 0
    lam = np.zeros(n+1)
    for p in range(2, n+1):
        if not prime[p]:
            continue
        prime[p*p::p] = False
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
        a = p
        while a <= n:
            lam[a] = math.log(p)
            a *= p
    return mu, lam


def exact_fibres():
    # Compare integer polynomials in a primitive r-th root, before any floating-point use.
    mu, _ = arithmetic(32)
    count = nonunit = 0
    for r in range(2, 26):
        modulus = fmpz_poly.cyclotomic(r)
        units = [v for v in range(r) if math.gcd(r, v) == 1]
        for h in range(1, r+2):
            l = math.gcd(h, r)
            r1, h1 = r//l, h//l
            for s in range(1, r+1):
                for endpoint in (1, r, r+3):
                    diff = [0]*r
                    for v in units:
                        diff[(s*v+h*endpoint*pow(v, -1, r)) % r] += 1
                    for j in range(1, l+1):
                        if l % j or math.gcd(j, r1) != 1 or s % (l//j):
                            continue
                        for a in range(r1):
                            if math.gcd(a, r1) == 1:
                                phase = a*endpoint + (s//(l//j))*h1*pow(a*j, -1, r1)
                                diff[l*(phase % r1)] -= int(mu[j])*(l//j)
                    require(not fmpz_poly(diff) % modulus, "nonunit Kloosterman fibre")
                    count += 1
                    nonunit += l > 1
    return {"identities": count, "nonunit_h": nonunit, "max_modulus": 25}


def loss(p, family):
    return 3*p/2 if family == "zeta" else p


def exponent(v, p, ell, family, band):
    spectral = (F(1, 2)-v/2-ell/2+loss(p, family)
                + max(2*p, 1-ell)/2)
    return min(1-ell/2, spectral+ell) if band else min(1-ell, spectral)


def optimize(v, p, family, band):
    # On each length/height interval both branches are affine. Include their intersection.
    knots = sorted({F(0), F(1, 2), max(F(0), min(F(1, 2), 1-2*p))})
    candidates = set(knots)

    def difference(ell):
        spectral = F(1, 2)-v/2-ell/2+loss(p, family)+max(2*p, 1-ell)/2
        return spectral+ell-(1-ell/2) if band else spectral-(1-ell)

    for a, b in zip(knots, knots[1:]):
        da, db = difference(a), difference(b)
        if da*db < 0:
            candidates.add(a-da*(b-a)/(db-da))
    values = {ell: exponent(v, p, ell, family, band) for ell in sorted(candidates)}
    peak = max(values.values())
    require(values[F(0)] == peak == min(1, 1-v/2+loss(p, family)), "level minimax")
    return {"maximum": str(peak), "vertices": [[str(x), str(y)] for x, y in values.items()]}


def recombination_certificates(v):
    cases = []
    for p in (F(1, 256), v/2, v, F(1, 2), F(5, 8), F(1)):
        for z in (F(0), F(1, 8), F(3, 8), F(1, 2)):
            general = 1-z+p/2+min(0, (p-v)/2)+max(0, (p-F(1, 2))/2)
            require(general <= 1-z+p-v/2, "general cyclic alias bound")
            unit = None if p > F(1, 2) else str(1-z/2+min(0, p-v/2))
            cases.append({"p": str(p), "z": str(z), "general_fixed_level": str(general),
                          "unit_recombined_level_block": unit})
    return cases


def rational_certificates():
    v = F(15, 64)
    surfaces = []
    for family, divisor in (("zeta", 3), ("grand", 2)):
        for p in (F(1, 256), F(9, 128), v/divisor, F(7, 64), F(1, 8), F(1, 3), F(1, 2)):
            surfaces.append({"family": family, "p": str(p),
                             "individual": optimize(v, p, family, False),
                             "dyadic_level_sum": optimize(v, p, family, True)})
    require(1-v/2+3*F(9, 128)/2 == F(253, 256), "RH example")
    require(1-v/2+F(7, 64) == F(127, 128), "recombined or GRH example")
    return {"v": str(v), "zeta_spectral_supremum": str(v/3),
            "grand_spectral_supremum": str(v/2), "zeta_recombined_supremum": str(v/2),
            "energy_to_count": {"mean_square": "3/2", "total_square": "5/2", "count": "1/2"},
            "unit_edge_surfaces": surfaces, "geometric_recombination": recombination_certificates(v)}


def box(x):
    require(x.is_finite(), "Arb returned an indeterminate value")
    low = (x*GRID).lower().floor().unique_fmpz()
    high = (x*GRID).upper().ceil().unique_fmpz()
    require(low is not None and high is not None and int(high-low) <= 2, f"wide enclosure {x}")
    return [int(low), int(high)]


def saddle_case(u, s, n, family, verify):
    # Physical beta and Z at the unit edge. One height is shared by the complete grid.
    N, Q, tau = 16384, 128, arb(175)
    L = N-n
    P = arb(s*u)/Q
    beta = 2*arb.pi()*P
    Z = 4*arb.pi()*(arb(s*L)/N).sqrt()
    ratio = (Z/beta)**2
    sign = -1 if family == "J" else 1
    slope = beta*(1+sign*ratio).sqrt()
    correction = -2*tau*(((1+sign*ratio).sqrt()+1)/2).log()
    angle = (beta/Z).acosh() if family == "J" else (beta/Z).asinh()
    unit = lambda x: acb(0, x).exp()
    direct_phase = unit(-2*tau*angle)
    product = unit(-2*tau*arb(u).log())*unit(-tau*arb(s).log())*unit(tau*arb(L).log())
    product *= unit(correction)
    require((product-direct_phase).contains(0), "saddle identity")
    require(abs(correction) <= tau*ratio, "residual phase bound")
    # The derivative here is in log u with tau,s,L held fixed.
    derivative = 2*tau*sign*ratio/((1+sign*ratio).sqrt()*(1+(1+sign*ratio).sqrt()))
    require(abs(derivative) <= 2*tau*ratio, "residual derivative bound")

    order = acb(0, 2*tau)
    j_factor = arb.pi()/acb(0, 2*(arb.pi()*tau).sinh())
    k_factor = 4*(arb.pi()*tau).cosh()/arb.pi()

    def bump(y):
        return (3-3/(1-4*(y-1)**2)).exp()

    def integrand(y, analytic):
        if analytic and not y.real > 0:
            return acb("nan")
        x = Z*y
        kernel = ((x.bessel_j(order)-x.bessel_j(-order))*j_factor if family == "J"
                  else x.bessel_k(order)*k_factor)
        return bump(y)*(acb(0, -beta)*y).exp()*kernel

    cut = arb(255)/256
    tolerance = arb(2)**(-102 if verify else -88)
    integral = acb.integral(integrand, 1-cut/2, 1+cut/2, abs_tol=tolerance, rel_tol=tolerance)
    tail = (3-3/(1-cut**2)).exp()*4*(3*Z/2).exp()
    error = arb(0, tail.upper())
    integral += acb(error, error)
    leading = (-arb.pi() if family == "J" else arb(2))*bump(2*tau/slope)*product/slope
    relative = abs(integral-leading)/abs(leading)
    require(relative < arb(1)/3, "complex leading term outside test tolerance")
    return {"u": u, "s": s, "n": n, "kernel": family, "integral_re": box(integral.real),
            "integral_im": box(integral.imag), "leading_re": box(leading.real),
            "leading_im": box(leading.imag), "relative_error": box(relative),
            "residual_angle": box(correction), "log_u_derivative": box(derivative),
            "Z_squared_over_P": box(Z**2/P)}


def bump(x):
    x = np.asarray(x, dtype=float)
    y = np.zeros_like(x)
    active = abs(x) < 1
    y[active] = np.exp(1-1/(1-x[active]**2))
    return y


def window(x):
    return bump(16*(x-0.5))


def xi(x):
    # Smooth even partition with translates summing to 1 and support [-3/4,3/4].
    v = np.abs(np.asarray(x, dtype=float))
    result = np.zeros_like(v)
    result[v <= 0.25] = 1
    mid = (v > 0.25) & (v < 0.75)
    t = 2*(v[mid]-0.25)
    left, right = np.exp(-1/t), np.exp(-1/(1-t))
    result[mid] = right/(left+right)
    return result


def vaughan_rows(Y, mu, lam):
    U = iroot(Y**15, 64)
    alpha = np.zeros(Y+1)
    mangoldt = np.flatnonzero(lam)
    for a in range(U+1, Y//(U+1)+1):
        if mu[a]:
            v = mangoldt[(mangoldt > U) & (mangoldt <= Y//a)]
            alpha[a*v] += mu[a]*lam[v]
    active = np.flatnonzero(np.abs(alpha) > 0)
    rows = []
    for z in range(1, 9*Y//(16*int(active.min()))+1):
        u = active[(16*z*active > 7*Y) & (16*z*active < 9*Y)]
        if u.size:
            rows.append((z, u, alpha[u]*window(z*u/Y)))
    return rows


def forward_positive(array):
    return np.fft.ifft(array)*len(array)


def projection(q, rows, min_s, speed_floor, upper_u=None):
    # Reverse Poisson on the complete unit h class. Restore every trace level.
    # This is a finite geometric projection, so no numerical h-tail is required.
    indices = np.arange(q)
    units = np.gcd(indices, q) == 1
    pos, neg = xi(indices/q), xi(indices/q-1)
    require(np.max(abs(pos+neg-1)) < 2e-14, "partition of unity")
    masks = {}
    coefficient = np.zeros(q, dtype=complex)
    direct = np.zeros(q)
    for z, all_u, all_weight in rows:
        keep = units[all_u % q]
        if upper_u is not None:
            keep &= (upper_u <= all_u) & (all_u < 2*upper_u)
        u, weight = all_u[keep], all_weight[keep]
        direct += np.bincount((z*u) % q, weights=weight, minlength=q)
        cutoff = np.maximum(min_s-1, speed_floor//u) if speed_floor >= 0 else np.full(len(u), min_s-1)
        projected = np.zeros(q, dtype=complex)
        for boundary in np.unique(cutoff):
            if boundary >= q:
                continue
            if boundary not in masks:
                masks[boundary] = pos*(indices > boundary)+neg*(q-indices > boundary)
            group = cutoff == boundary
            by_residue = np.bincount(u[group] % q, weights=weight[group], minlength=q)
            projected += np.fft.ifft(np.fft.fft(by_residue)*masks[boundary])
        projected[~units] = 0
        coefficient += forward_positive(projected)[(indices*z) % q]
    if min_s == 0 and speed_floor < 0:
        np.testing.assert_allclose(coefficient, forward_positive(direct), rtol=2e-11, atol=2e-9)
    return coefficient


def direct_projection_check(q, rows, Y):
    # Small-modulus independent sum over both unit v and the signed integer s.
    speed_floor = iroot(Y**39, 64)
    got = projection(q, rows, 1, speed_floor)
    units = [a for a in range(q) if math.gcd(a, q) == 1]
    phases = np.exp(2j*math.pi*np.arange(q)/q)
    predicted = np.zeros(q, dtype=complex)
    signed = np.arange(1-q, q)
    factors = xi(signed/q)/q
    for z, us, weights in rows:
        for u, weight in zip(us, weights):
            if math.gcd(int(u), q) != 1:
                continue
            allowed = abs(signed)*u > speed_floor
            for v in units:
                kernel = np.dot(factors[allowed], phases[(signed[allowed]*(v-u)) % q])
                predicted += weight*kernel*phases[(np.arange(q)*v*z) % q]
    np.testing.assert_allclose(got, predicted, rtol=2e-11, atol=2e-9)


def kloosterman_projection_check(q, rows, Y, lam):
    # Evaluate M19 at the arithmetic entry point. Periodized h-weights use
    # Poisson in their residue class, independently of the v-shift projection.
    target = Y+2
    speed_floor = iroot(Y**39, 64)
    roots = np.exp(2j*math.pi*np.arange(q)/q)
    units = np.array([v for v in range(q) if math.gcd(v, q) == 1])
    inverses = np.array([pow(int(v), -1, q) for v in units])
    m = np.arange(len(lam))
    prime_by_n = np.bincount(m % q, weights=lam*window(m/Y), minlength=q)
    signed = np.arange(1-q, q)
    # kl[s,t] = sum_v e_q(s*v+t/v), including the t=0 cases.
    kl = np.zeros((len(signed), q), dtype=complex)
    for v, inverse in zip(units, inverses):
        kl += roots[(signed[:, None]*v+inverse*np.arange(q)) % q]
    endpoint = np.array([kl[:, h*(target-np.arange(q)) % q] @ prime_by_n for h in units])
    direct = 0j
    for z, us, weights in rows:
        for u, weight in zip(us, weights):
            if math.gcd(int(u), q) != 1:
                continue
            allowed = abs(signed)*u > speed_floor
            factors = xi(signed[allowed]/q)*roots[-signed[allowed]*u % q]/q
            direct += weight*(roots[-units*z % q] @ endpoint[:, allowed] @ factors)/Y
    projected = projection(q, rows, 1, speed_floor)
    polynomial = forward_positive(prime_by_n)
    restored = np.dot(roots[-target*units % q], (polynomial*projected)[units])/Y
    np.testing.assert_allclose(direct, restored, rtol=2e-11, atol=2e-9)


def centered_ramanujan(Y, targets, qgrid, om, cstar, pole_mass, mu, prime_weights):
    # Physical m+n-N convolution and integer Ramanujan sums, without a Farey DFT.
    pair_weight = np.convolve(prime_weights, prime_weights)
    support = np.flatnonzero(pair_weight)
    result = np.zeros(len(targets))
    for q, omega in zip(qgrid, om):
        if not omega:
            continue
        residues = np.arange(q)
        ramanujan = np.zeros(q, dtype=int)
        for d in range(1, q+1):
            if q % d == 0:
                ramanujan[::d] += d*mu[q//d]
        phi = np.count_nonzero(np.gcd(residues, q) == 1)
        pole = (mu[q]*Y*pole_mass/phi)**2
        pair = ramanujan[(support[:, None]-targets) % q]
        result += cstar*omega/(q/math.isqrt(Y))/Y*(
            pair_weight[support] @ pair-pole*ramanujan[-targets % q])
    return result


def summary(values, Y):
    require(np.max(np.abs(values.imag)) < 1e-7, "unsigned or asymmetric Fourier synthesis")
    real = values.real
    rms = float(np.sqrt(np.mean(real**2)))
    return {"rms": rms, "rms_over_Y": rms/Y, "rms_over_Y_three_quarters": rms/Y**0.75,
            "max_abs": float(np.max(np.abs(real))), "first": float(real[0]), "last": float(real[-1])}


def rms_case(Y):
    Q = math.isqrt(Y)
    require(Q**2 == Y and iroot(Y, 256) == 1, "small-scale g=1 specialization")
    targets = np.arange(7*Y//8, 9*Y//8+1, 2)
    mu, lam = arithmetic(Y)
    rows = vaughan_rows(Y, mu, lam)
    if Y == 1024:
        direct_projection_check(19, rows, Y)
        kloosterman_projection_check(19, rows, Y, lam)
    m = np.arange(Y+1)
    prime_weights = lam*window(m/Y)
    qgrid = np.arange(Q//2, Q+1)
    om = bump((qgrid/Q-0.75)/(3/16))
    cstar = Q/om.sum()
    nodes, weights = np.polynomial.legendre.leggauss(144)
    integral = np.dot(weights, bump(nodes))/16
    simple = ["centered_full", "high_s", "high_speed", "unit_edge_high_s"]
    totals = {key: np.zeros(len(targets), dtype=complex) for key in simple}
    energy = dict.fromkeys(simple, 0.)
    speed = iroot(Y**39, 64)
    old_speed = iroot(Y**129, 256)
    floor_s = iroot(Y**7, 64)
    min_s = floor_s if floor_s**64 == Y**7 else floor_s+1
    for q, omega in zip(qgrid, om):
        q = int(q)
        if not omega:
            continue
        residues = np.arange(q)
        units = np.gcd(residues, q) == 1
        S = forward_positive(np.bincount(m % q, weights=prime_weights, minlength=q))
        weight = cstar*omega/(q/Q)/Y
        pole = (mu[q]*Y*integral/units.sum())**2
        arrays = {"centered_full": S*S-pole,
                  "high_s": S*projection(q, rows, min_s, old_speed),
                  "high_speed": S*projection(q, rows, 1, speed),
                  "unit_edge_high_s": S*projection(q, rows, min_s, old_speed, upper_u=Q)}
        # One all-frequency recovery for each scale, using all physical u,z.
        if q == 3*Q//4:
            projection(q, rows, 0, -1)
        for name, array in arrays.items():
            coeff = weight*units*array
            energy[name] += float(np.vdot(coeff, coeff).real)
            totals[name] += np.fft.fft(coeff)[targets % q]
    if Y == 1024:
        reference = centered_ramanujan(Y, targets, qgrid, om, cstar, integral, mu, prime_weights)
        np.testing.assert_allclose(totals["centered_full"], reference, rtol=2e-11, atol=2e-9)
    return {"scale": Y, "U_equals_V": iroot(Y**15, 64), "targets": len(targets),
            "g_max": iroot(Y, 256), "first_target": int(targets[0]), "last_target": int(targets[-1]),
            "high_s_minimum": min_s, "rows": {name: dict(summary(totals[name], Y),
                coefficient_norm_squared=energy[name]) for name in simple}}


def compare(saved, new):
    if isinstance(saved, dict):
        require(saved.keys() == new.keys(), "certificate keys changed")
        for k in saved:
            compare(saved[k], new[k])
    elif isinstance(saved, list):
        require(len(saved) == len(new), "certificate length changed")
        for x, y in zip(saved, new):
            compare(x, y)
    elif isinstance(saved, float):
        require(math.isclose(saved, new, rel_tol=1e-10, abs_tol=1e-8), "RMS diagnostic changed")
    else:
        require(saved == new, f"certificate mismatch: {saved} vs {new}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    verifying = parser.parse_args().verify
    ctx.prec = 232 if verifying else 200
    output = {"exact_fibres": exact_fibres(), "exponents": rational_certificates(),
              "quadrature_grid_unit": "1e-18", "saddle_height": 175,
              "quadrature": [saddle_case(u, s, n, fam, verifying) for u in (160, 176)
                             for s in (40, 48) for n in (7500, 8400) for fam in ("J", "K")],
              "rms_fixed_scale": [rms_case(Y) for Y in (1024, 4096, 16384)]}
    if verifying:
        compare(json.loads(RESULTS.read_text()), output)
    else:
        RESULTS.write_text(json.dumps(output, indent=2, allow_nan=False)+"\n")
    require(RESULTS.stat().st_size < 300_000, "certificate too large")
    print(f"{output['exact_fibres']['identities']} cyclotomic identities; 16 rigorous complex balls; "
          f"3 complete even-target intervals; {RESULTS.stat().st_size} bytes")


if __name__ == "__main__":
    main()
