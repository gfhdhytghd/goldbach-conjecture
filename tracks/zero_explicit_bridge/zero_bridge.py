"""Track D experiments. Run with python3 zero_bridge.py (NumPy is the only dependency)."""

import cmath
import hashlib
import json
import math
from pathlib import Path

import numpy as np


PI = math.pi
# B_2 through B_16, used in Stirling and Euler--Maclaurin.
BERNOULLI = (1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510)
EM_COEFF = tuple(b / math.factorial(2*k) for k, b in enumerate(BERNOULLI, 1))
# Primitive quadratic characters of conductors dividing 12. At q=1 every value is 1.
CHARS = {1: (1,), 3: (0, 1, -1), 4: (0, 1, 0, -1),
         12: (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)}
C2 = 0.66016181584686957393
X = 65536
OUT = Path(__file__).resolve().with_name("results.json")


def theta(t, q):
    parity = int(CHARS[q][-1] == -1)
    z = (0.5 + parity + 1j*t) / 2
    w = z + 12
    # Real constants in log Gamma do not contribute to the phase.
    value = (w - 0.5)*cmath.log(w) - w
    for k, b in enumerate(BERNOULLI, 1):
        value += b / ((2*k)*(2*k-1)*w**(2*k-1))
    value -= sum(cmath.log(z+j) for j in range(12))
    return value.imag + (t/2)*math.log(q/PI)


def rs_z(t):
    a = math.sqrt(t/(2*PI))
    m = math.floor(a)
    p = a - m
    phase = theta(t, 1)
    main = 2*sum(math.cos(phase-t*math.log(j))/math.sqrt(j) for j in range(1, m+1))
    den = math.cos(2*PI*p)
    c0 = 0.5 if abs(den) < 1e-9 else math.cos(2*PI*(p*p-p-1/16))/den
    return main + (-1)**(m-1)*c0/math.sqrt(a)


def hardy_function(q, terms=256):
    grids = []
    for a, sign in enumerate(CHARS[q], start=0):
        if sign:
            frac = 1.0 if q == 1 else a/q
            u = terms + frac
            grids.append((sign, np.log(np.arange(terms) + frac), u, math.log(u)))

    def evaluate(t):
        s = 0.5 + 1j*t
        coeffs = []
        rising = s
        for k, coeff in enumerate(EM_COEFF, 1):
            coeffs.append(coeff*rising)
            rising *= (s+2*k-1)*(s+2*k)
        total = 0j
        for sign, logs, u, log_u in grids:
            tail = u/(s-1) + 0.5 + sum(c/u**(2*k-1) for k, c in enumerate(coeffs, 1))
            total += sign*(np.exp(-s*logs).sum() + cmath.exp(-s*log_u)*tail)
        return total*cmath.exp(1j*theta(t, q)-s*math.log(q))
    return evaluate


def root(f, left, right):
    sign = f(left)
    if sign*f(right) > 0:
        raise ArithmeticError("Root is not bracketed")
    for _ in range(55):
        mid = (left+right)/2
        if mid == left or mid == right:
            break
        if sign*f(mid) > 0:
            left = mid
        else:
            right = mid
    return (left+right)/2


def compute_zeros(q, count):
    accurate = hardy_function(q)
    real_z = lambda t: accurate(t).real
    scout = rs_z if q == 1 else real_z
    left = 10.0 if q == 1 else 0.0
    step = 0.125
    roots = []
    rs_shifts = []
    value = scout(left)
    while len(roots) < count:
        right = left + step
        next_value = scout(right)
        if value*next_value < 0:
            if q == 1:
                estimate = root(rs_z, left, right)
                low, high = estimate-0.15, estimate+0.15
                refined = root(real_z, low, high)
                rs_shifts.append(abs(refined-estimate))
            else:
                refined = root(real_z, left, right)
            roots.append(refined)
        left, value = right, next_value
        if left > 230:
            raise ArithmeticError("Scan did not reach requested zero count")
    check_z = hardy_function(q, terms=512)
    residual = max(abs(check_z(t)) for t in roots)
    assert residual < 2e-11 and np.all(np.diff(roots) > 0)
    diagnostics = {"positive_ordinates": roots, "count": len(roots),
                   "max_abs_L_with_doubled_EM_terms": float(residual)}
    if rs_shifts:
        # Published indexed checkpoints are used only AFTER root finding.
        ref = {1: 14.134725142, 10: 49.773832478, 32: 105.446623052,
               50: 143.111845808, 64: 169.911976479}
        err = max(abs(roots[j-1] - ordinate) for j, ordinate in ref.items())
        table_hash = "3302f9ceebe9de5e1accaa98450909acbf73d6286fde9861fadc290fe0c74732"
        rounded = " ".join(f"{v:.6f}" for v in roots).encode("ascii")
        assert err < 8e-10 and hashlib.sha256(rounded).hexdigest() == table_hash
        diagnostics.update(all_64_reference_sha256_at_6_decimals=table_hash, index_checks=list(ref), max_index_check_error=err,
                           max_leading_RS_root_shift=max(rs_shifts),
                           reference="https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1")
    return np.array(roots), diagnostics


def primes_up_to(n):
    prime = np.ones(n+1, dtype=bool)
    prime[:2] = False
    for p in range(2, math.isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = False
    return prime


def mangoldt(prime):
    lam = np.zeros(prime.size)
    for prime_index in np.flatnonzero(prime):
        p = int(prime_index)
        power = p
        while power < prime.size:
            lam[power] = math.log(p)
            power *= p
    return lam


def fit(y, estimate):
    """Population moments on the stated finite sample, with no fitted multiplier."""
    vy = float(np.var(y))
    corr = float(np.corrcoef(y, estimate)[0, 1])
    return {"observed_sd": float(np.std(y)), "predictor_sd": float(np.std(estimate)),
            "covariance": float(np.mean((y-y.mean())*(estimate-estimate.mean()))),
            "correlation": corr, "squared_correlation": corr*corr,
            "rmse": float(np.sqrt(np.mean((y-estimate)**2))),
            "one_minus_centered_residual_variance_ratio": float(1-np.var(y-estimate)/vy)}


def psi_zero_prediction(x, gammas):
    rho = 0.5 + 1j*gammas
    log_x = np.log(x)
    terms = sum((np.exp(r*log_x)/r).real for r in rho)
    return -2*terms - math.log(2*PI) - 0.5*np.log1p(-x**-2)


def one_pole_zero_term(x, gammas):
    log_x = np.log(x)
    return -2*sum((np.exp((r+1)*log_x)/(r*(r+1))).real for r in 0.5+1j*gammas)


def character_bin_terms(q, ordinates, n, W, lam):
    """Exact symmetric zero sum in a half-integer bin, and its finite height version."""
    lo = n - (W+1)//2
    hi = lo + W
    a, b = lo + 0.5, hi + 0.5
    table = np.array(CHARS[q])
    chi = table[np.arange(lam.size) % q]
    psi = np.cumsum(lam*chi)
    if q == 1:
        trivial = lambda x: -0.5*np.log1p(-x**-2)
    elif table[-1] == 1:
        trivial = lambda x: -np.log(x) - 0.5*np.log1p(-x**-2)
    else:
        trivial = lambda x: np.arctanh(1/x)
    delta_t = trivial(b) - trivial(a)
    pole = W if q == 1 else 0
    full = psi[hi] - psi[lo] - pole - delta_t
    log_a = np.log(a)
    ratio = np.log1p(W/a)
    low = -2*sum((np.exp(r*log_a)*np.expm1(r*ratio)/r).real for r in 0.5+1j*ordinates)
    # Omitted Euler factors for the lift to modulus W.
    omitted = np.zeros(lam.size)
    for p in (2, 3):
        if W % p == 0:
            v = p
            while v < lam.size:
                omitted[v] = math.log(p)*chi[v]
                v *= p
    omitted = np.cumsum(omitted)
    elementary = pole + delta_t - (omitted[hi]-omitted[lo])
    return full, low, elementary


def variance_ledger(W, used, zeros, lam, sample, main, target, fft_size):
    n = np.arange(X+1)
    good = (n >= W+2) & (np.gcd(n, W) == 1)
    # Small coordinates and primes dividing W are exactly known elementary terms.
    base = np.where(good, 0.0, lam[:X+1])
    phi = sum(math.gcd(a, W) == 1 for a in range(1, W+1))
    modes = {"full_symmetric_sums_from_prime_bins": {}, "direct_low_zeros": {}}
    for q in used:
        full, low, elementary = character_bin_terms(q, zeros[q], n[good], W, lam)
        coeff = np.array(CHARS[q])[n[good] % q] / phi
        base[good] += coeff*elementary
        for label, value in zip(modes, (full, low)):
            signal = np.zeros(X+1)
            signal[good] = coeff*value
            modes[label][q] = signal
    fb = np.fft.rfft(base, fft_size)

    def at_sample(freq):
        return np.fft.irfft(freq, fft_size)[sample]

    ledgers = {}
    for label, waves in modes.items():
        waves_sum = sum(waves.values())
        tail = lam[:X+1] - (base + waves_sum)
        max_error = float(np.max(np.abs(tail)))
        z = np.fft.rfft(waves[1], fft_size)
        other = [np.fft.rfft(waves[q], fft_size) for q in used if q != 1]
        d = sum(other, start=np.zeros_like(z))
        same = sum((f*f for f in other), start=np.zeros_like(z))
        parts = {"elementary_squared_minus_HL": at_sample(fb*fb)-main,
                 "one_zeta": at_sample(2*fb*z), "one_nonprincipal": at_sample(2*fb*d),
                 "two_zeta": at_sample(z*z), "zeta_nonprincipal": at_sample(2*z*d),
                 "two_same_nonprincipal": at_sample(same),
                 "two_distinct_nonprincipal": at_sample(d*d-same)}
        if label == "direct_low_zeros":
            ft = np.fft.rfft(tail, fft_size)
            parts["at_least_one_unretained_mode"] = at_sample(ft*(2*(fb+z+d)+ft))
        else:
            assert max_error < 3e-8
        matrix = np.array(list(parts.values()))
        difference = float(np.max(np.abs(matrix.sum(axis=0)-target)))
        assert difference < 5e-6
        covariance = np.cov(matrix, bias=True)
        vy = float(np.var(target))
        signed_shares = covariance.sum(axis=1)/vy
        assert abs(float(signed_shares.sum())-1) < 1e-8
        ledgers[label] = {
            "components": list(parts), "component_sd": np.std(matrix, axis=1).tolist(),
            "covariance_matrix": covariance.tolist(), "variance_of_target": vy,
            "cov_component_target_over_var_target": signed_shares.tolist(),
            "max_abs_one_body_remainder": max_error, "max_abs_ledger_closure_error": difference,
            "joint_zero_modes_fit": fit(target, sum(list(parts.values())[1:7])),
        }
    return ledgers


def arithmetic_experiment(zeros):
    prime = primes_up_to(X+12)
    lam = mangoldt(prime)
    bins = np.arange(X//2, X+1, 2)
    x = bins + 0.5
    fft_size = 1 << (2*X).bit_length()
    f = np.fft.rfft(lam[:X+1], fft_size)
    counts = np.fft.irfft(f*f, fft_size)[:X+1]
    check_at = (4, 127, 256, 1022, X//2, X-2, X)
    direct_error = max(abs(counts[n]-np.dot(lam[:n+1], lam[n::-1])) for n in check_at)
    assert direct_error < 5e-8
    singular = np.full(X+1, 2*C2)
    odd_primes = np.flatnonzero(prime[:X+1])[1:]
    for p in odd_primes:
        singular[::p] *= (p-1)/(p-2)
    finite_c2 = np.prod(1-1/(odd_primes.astype(float)-1)**2)
    assert finite_c2*(1-1/X) <= C2 <= finite_c2
    main = bins*singular[bins]
    y = counts[bins] - main
    y_psi = np.cumsum(lam)[bins] - x
    y_cum = np.cumsum(counts)[bins] - bins.astype(float)**2/2
    truncations = {}
    for k in (8, 32, 64):
        gammas = zeros[1][:k]
        h = one_pole_zero_term(bins, gammas)
        doubled = 2*h
        point = doubled - 2*one_pole_zero_term(bins-1, gammas)
        psi_k = psi_zero_prediction(x, gammas)
        truncations[k] = {
            "psi_half_integer": fit(y_psi, psi_k),
            "summatory_R_vs_two_pole_zero_terms": fit(y_cum, doubled),
            "point_HL_residual_vs_discrete_difference_diagnostic": fit(y, point),
            "point_HL_residual_vs_requested_one_pole_term_wrong_scale": fit(y, h),
            "example_last_even": {"N": X, "psi_minus_x_at_N_plus_half": float(y_psi[-1]),
                "psi_prediction": float(psi_k[-1]), "R": float(counts[-1]),
                "R_minus_HL": float(y[-1]), "single_orientation_H": float(h[-1]),
                "summatory_R_minus_half_N_squared": float(y_cum[-1]),
                "discrete_difference_of_two_H": float(point[-1])}}
    return {
        "N_min": int(bins[0]), "N_max": X, "step": 2, "sample_size": len(bins),
        "goldbach_weight": "ordered von Mangoldt sum including prime powers; w=1",
        "psi_sample": "x=N+1/2; cumulative Goldbach sums over every integer n<=N",
        "HL_twin_prime_constant": C2, "finite_Euler_product_upper_bound": float(finite_c2),
        "direct_convolution_checks": check_at, "max_direct_convolution_error": float(direct_error),
        "truncations": truncations,
        "W1": variance_ledger(1, (1,), zeros, lam, bins, main, y, fft_size),
        "W12": variance_ledger(12, (1, 3, 4, 12), zeros, lam, bins, main, y, fft_size),
        "ledger_definition": "Cov(component,target)/Var(target) on this sample; signed, representation-dependent. Full zero sums inferred from exact primitive-character prime bins. Low sums computed from individual ordinates."}


def deletion_experiment():
    max_exp = 21
    prime = primes_up_to(2**max_exp)
    theta_p = np.zeros(prime.size)
    indices = np.flatnonzero(prime)
    theta_p[indices] = np.log(indices)
    rows = []
    for j in range(11, max_exp+1):
        n = 2**j
        old = theta_p[:n]
        deleted = np.zeros(n)
        deleted[1:] = np.where(prime[n-1:0:-1], old[1:], 0.0)
        kept = old-deleted
        g0 = float(np.dot(old[1:], old[:0:-1])/n)
        after = float(np.dot(kept[1:], kept[:0:-1])/n)
        freq = np.fft.rfft(deleted)/n
        power = np.abs(freq)**2
        u2 = float((power[0]**2+power[-1]**2+2*np.sum(power[1:-1]**2))**0.25)
        mass = float(deleted.mean())
        sup = float(np.max(np.abs(freq)))
        assert after == 0 and abs(mass-sup) < 1e-12 and u2 >= mass-1e-12
        if j == 11:
            autocorr = np.array([np.mean(deleted*np.roll(deleted, h)) for h in range(n)])
            assert abs(u2-np.mean(autocorr**2)**0.25) < 1e-12
        rows.append({"N": n, "removed_prime_endpoints": int(np.count_nonzero(deleted)),
                     "removed_fraction_of_primes": float(np.count_nonzero(deleted)/np.count_nonzero(old)),
                     "weighted_goldbach_over_N_before": g0, "weighted_goldbach_over_N_after": after,
                     "normalized_L1": mass, "fourier_linf": sup,
                     "fourier_linf_nonzero": float(np.max(np.abs(freq[1:]))),
                     "gowers_U2": u2, "U2_times_log_N": u2*math.log(n),
                     "L1_times_log_N": mass*math.log(n),
                     "deleted_mass_by_residue_mod3": [float(deleted[a::3].sum()) for a in range(3)]})
    return rows




def tent_arc_probe(prime, prime_weight, compensated):
    """Integrate the trigonometric polynomial on the arcs at 0 and 1/2 analytically."""
    n = len(prime_weight)
    qmax, h = 2, 2/n
    lags = np.arange(-n, n+1)
    # c_1(l)+c_2(l) is 2 at even lags and 0 at odd lags.
    major = 2*h*np.sinc(2*h*lags)*(2*(lags % 2 == 0))
    minor = (lags == 0).astype(float)-major
    t = np.arange(n+1)/n
    u = np.sqrt(np.minimum(t, 1-t))
    fft_size = 1 << (2*n).bit_length()
    report = {"Q": qmax, "half_width": h, "N": n, "I_w": 0.25}
    for label, weight in (("Mangoldt", mangoldt(prime)), ("primes", np.append(prime_weight, 0)),
                          ("compensated_primes", np.append(compensated, 0))):
        seq = weight*u
        spectrum = np.fft.rfft(seq, fft_size)
        conv = np.fft.irfft(spectrum**2, fft_size)[:2*n+1]
        autocorr = np.fft.irfft(abs(spectrum)**2, fft_size)[lags]
        direct = float(np.dot(seq, seq[::-1]))
        a, c = float(np.dot(major, conv)), float(np.dot(minor, conv))
        total = float(np.dot(seq, seq))
        major_energy = float(np.dot(major, autocorr))
        minor_energy = float(np.dot(minor, autocorr))
        assert abs(direct-a-c) < 1e-7 and abs(total-major_energy-minor_energy) < 1e-7
        assert 0 < major_energy < total and abs(c) <= minor_energy + 1e-7
        report[label] = {"R_w": direct, "signed_major": a, "signed_minor": c,
                         "full_energy": total, "absolute_major": major_energy,
                         "absolute_minor": minor_energy, "minor_energy_fraction": minor_energy/total}
    report["prime_power_weight_B_w"] = report["Mangoldt"]["R_w"]-report["primes"]["R_w"]
    return report

def compensated_experiment(n, seed):
    """Keep one endpoint of each reflected prime pair, with twice its prime weight."""
    prime = primes_up_to(n)
    old = np.zeros(n)
    primes = np.flatnonzero(prime[:n])
    old[primes] = np.log(primes)
    lower = np.arange(2, n//2)
    lower = lower[prime[lower] & prime[n-lower]]
    upper = n-lower
    sign = np.random.default_rng(seed).choice((-1, 1), size=len(lower))
    change = np.zeros_like(old)
    change[lower] = sign*old[lower]
    change[upper] = -sign*old[upper]
    change[n//2] = -old[n//2]
    kept = old+change
    deleted = np.where(prime[n:0:-1], old, 0.0)
    assert np.array_equal(np.abs(change), deleted) and np.all(kept >= 0)
    after = float(np.dot(kept[1:], kept[:0:-1])/n)
    assert after == 0
    perturbations = {}
    for key, diff in (("delete_all_endpoints", -deleted), ("compensate_retained_endpoint", change)):
        peaks = []
        for q in range(1, math.isqrt(n)+1):
            peak = max(np.max(np.abs(np.cumsum(diff[a::q])))
                       for a in range(q) if math.gcd(a, q) == 1)
            peaks.append(float(peak))
        freq = np.fft.fft(diff)/n
        perturbations[key] = {
            "L1": float(np.mean(np.abs(diff))),
            "U2": float(np.sum(np.abs(freq)**4)**0.25),
            "absolute_total_change": float(abs(diff.sum())),
            "signed_change_by_class_mod3": [float(diff[a::3].sum()) for a in range(3)],
            "BV_sum_of_max_abs_prefix_changes_through_floor_sqrt_N": sum(peaks),
            "mod3_max_abs_prefix_change": peaks[2]}
    assert perturbations["compensate_retained_endpoint"]["U2"] <= perturbations["delete_all_endpoints"]["U2"] + 1e-12
    result = {"N": n, "seed": seed, "distinct_pairs": len(lower),
            "prime_fixed_point_deleted": bool(prime[n//2]),
            "prime_convolution_over_N_after_compensation": after,
            "perturbations": perturbations}
    if n == X:
        result["tent_arcs"] = tent_arc_probe(prime, old, kept)
    return result

def main():
    zeros, diagnostics = {}, {}
    for q, count in ((1, 64), (3, 24), (4, 24), (12, 24)):
        zeros[q], diagnostics[q] = compute_zeros(q, count)
    results = {
        "method": "Riemann-Siegel with C0 brackets for zeta; Hardy Z via Hurwitz Euler-Maclaurin and bisection; float64, no external table inputs to root search",
        "zeros": diagnostics, "arithmetic": arithmetic_experiment(zeros),
        "deletion": deletion_experiment(),
        "compensation": [compensated_experiment(n, 20261129) for n in (514, 65536)],
        "deletion_convention": "M=N, theta(n)=log(n) on primes, zero elsewhere. Normalized DFT and convolution. All reflected prime endpoints removed, 0 mapped to 0.",
    }
    encoded = json.dumps(results, indent=2, allow_nan=False) + "\n"
    OUT.write_text(encoded, encoding="utf-8")
    print(f"{OUT.name}: 64 zeta zeros, 72 nonprincipal zeros, "
          f"{results['arithmetic']['sample_size']} even targets, {len(results['deletion'])} deletions")


if __name__ == "__main__":
    main()
