"""Exact finite checks for Wave 11 AE2. All nonintegral exponents are rational."""

import argparse
import json
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path


def require(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def candidate():
    theta, y, t = Q(19, 100), Q(341, 600), Q(173, 400)
    u0 = Q(1, 20)
    peak = Q(30, 13)
    # Each rational function is monotone on its closed strip.
    strips = [
        (0, u0, lambda u: Q(2), "constant, touching one"),
        (u0, Q(1, 6), lambda u: Q(2), "constant"),
        (Q(1, 6), Q(1, 5), lambda u: 3 / (2 - 3*u), "increasing"),
        (Q(1, 5), Q(3, 10), lambda u: 15 / (8 - 5*u), "increasing"),
        (Q(3, 10), Q(1, 2), lambda u: 3 / (1 + u), "decreasing"),
    ]
    table = []
    for lo, hi, coefficient, direction in strips:
        cap = max(coefficient(Q(lo)), coefficient(hi))
        slope = 1 - t*cap
        require(slope > 0 and cap <= peak, "density envelope exceeds compact budget")
        table.append({"u_from": str(lo), "u_to": str(hi), "coefficient_max": str(cap),
                      "monotonicity": direction, "lower_power_margin": str(lo*slope)})
    require(theta - y/3 == Q(1, 1800) and y - Q(17, 30) == Q(1, 600), "scales")
    require(t - (1-y) == Q(1, 1200) and 1 - t*peak == Q(1, 520), "height")
    # CGL v2 Theorem 1.2 already counts every character modulo d <= T.
    lam, mesh, eps = Q(1,10**6), Q(1,10**6), Q(1,10**6)
    require(theta/y == Q(114,341) < Q(1,2) and lam/y == Q(3,1705000) < Q(1,1000),
            "the candidate local norm implies the detector hypothesis")
    compact = u0*(1-peak*(t+lam))-lam-peak*(t+lam)*mesh-eps
    low_beta = Q(1,2)-mesh-t-2*lam
    require(lam < t and min(compact,low_beta) > Q(1,12000), "family density budget")
    f = Q(1, 2)
    ratio = (1-2*t)/(2*t)
    require(ratio == Q(27, 173) < 1, "relative repulsion budget")
    return {
        "theta": str(theta), "short_prime_exponent": str(y), "height_exponent": str(t),
        "H_as_power_of_Y": str(theta/y), "P_as_power_of_Y": str(lam/y),
        "product_only": "17/90", "margin_over_17_30": str(y-Q(17, 30)),
        "margin_over_y_thirds": str(theta-y/3), "height_margin": str(t-(1-y)),
        "fixed_character_strips": table,
        "u_above_half": {"total_count_margin": str(Q(1, 2)-t)},
        "compact_uniform_margin_before_conductor_losses": str(u0*(1-t*peak)),
        "compact_family_bound": {"lambda": str(lam), "mesh_width": str(mesh), "X_epsilon": str(eps),
                                 "compact_margin": str(compact), "u_at_or_above_half_margin": str(low_beta),
                                 "deduced_zero_weight_saving": "1/12000",
                                 "large_conductor_discard_delta_only": str(f*lam/2)},
        "near_one": {"infimum_of_density_power_margin": "0",
                     "optimistic_relative_repulsion_exponent": str(ratio)},
        "unconditional_goldbach_delta": None, "effective_goldbach_delta": None,
    }


def full_scale(theta):
    f = theta-Q(5, 6)
    B = 6+6*f
    w = 1/B
    lo = f/(2*(B-4))
    hi = (1-2*(1+f)/(B-4))/6
    u0 = (lo+hi)/2
    require(0 < lo < u0 < hi < Q(1, 6), "cutoff")
    # Realize strict inequalities with one rational padding for e, s, 1/J0.
    J0 = 1000
    while True:
        pad = Q(1, J0)
        c = (2+pad)*(2+3*pad)+pad
        zsmall, zlarge = 1+f+2*pad, 2+2*pad
        ks = (2+pad)*zsmall/(1-6*u0)+pad
        kl = (2+pad)*zlarge/(1-6*u0)+pad
        if (B-c > ks and (B-c)*u0 > f/2 and B > c
                and (2+3*pad)*Q(5, 2) < Q(501, 100)
                and B/2-(2+3*pad) > f/2):
            break
        J0 *= 2
    j = 4*J0+2
    margins = {
        "small_conductor_repulsion": (B-c)/ks-1,
        "large_conductor_repulsion": (B-c)/kl,
        "u0_to_one_fifth": (B-c)*u0-f/2,
        "one_fifth_to_half": (B-Q(501,100))/5-f/2,
        "above_half": B/2-(2+3*pad)-f/2,
        "high_zero_tail": pad*(j-1)-Q(5, 2)-f/2,
        "shifted_line_residue": B-Q(5, 2)-f/2,
        "shifted_line_integral": Q(3, 2)*B-Q(9, 2)-f/2,
        "primitive_induction": B-Q(5, 2)-f/2,
        "prime_power_removal": (B-f)/2,
        "completion": 1-Q(3,2)*f,
        "no_close_zero_common_modulus": 1/(w*f)-8,
        "discard_after_slack": w*f-f/100-f/16,
        "retained_energy_after_slack": theta-(1-w*(1-f))-f/100-f/16,
        "endpoint_after_slack": theta-f/100-f/16,
    }
    require(all(m > 0 for m in margins.values()), "full-scale margin exhausted")
    return {"theta": str(theta), "f": str(f), "B": str(B), "w": str(w),
            "u0": str(u0), "J0": J0, "e_and_s": str(pad), "integrations_by_parts": j,
            "positive_margins": {k: str(m) for k, m in margins.items()},
            "effective_delta_on_X": str(f/16), "exception_count_exponent": str(theta-f/16)}


def detector():
    lower = Q(4,3)*Q(693,100)*Q(390,100)/(1+Q(1,10**7))
    upper = Q(4,3)*Q(694,100)*Q(391,100)
    require(36 < lower < upper < 37, "TZ detector scale")
    require(Q(879,10000)*36 > 3 and Q(1107,100)*37 < 410, "prime support")
    require(Q(267232,100000)*37 < 100 and Q(410,1000) < 1, "detector loss")
    # A geometric instance of the uncut-window counterexample; test every
    # reduced rational implicitly via its distance of at least 1/q from zero.
    Y, P, H = 2**40, 2**4, 2**20
    center, radius, end = Q(2*P,Y), Q(1,2*H), Q(1,16*Y)
    require(center > Q(P,Y) and all(Q(1,q)-center > Q(P,q*Y)
            for q in range(2,P+1)), "minor center")
    require(center-radius <= 0 <= end <= center+radius, "zero peak inclusion")
    return {"raw_clipped_implication": "fixed zero-free strip for zeta, conditional on the uniform local power bound",
            "maximum_polynomial_arc_exponent_in_implication": "1/1000",
            "M_over_eta_log_T_limiting_bounds": [str(lower), str(upper)],
            "prime_support_powers_of_T": [3,410], "prefactor_exponent_at_most": "100 eta",
            "uncut_peak_geometry": {"Y": Y, "P": P, "H": H, "minor_center": str(center),
                                    "zero_peak_endpoint": str(end)}}


def progression_windows():
    cases = boundary = power_cases = 0
    for x in range(96):
        for d in range(1,65):
            count = 0
            for h in range(49):
                if h and (x+h) % d == 0:
                    count += 1
                require(count == (x+h)//d-x//d and count <= h//d+1, "half-open window")
                cases += 1
                boundary += int(h < d and count == 1)
                if h and h <= d**3:
                    require(count**3 <= 8*h**2, "rational power, spacing at least H^(1/3)")
                    power_cases += 1
    require((101//101)-(100//101) == 1, "singleton")
    return {"windows_times_moduli": cases, "nonempty_hits_with_spacing_over_length": boundary,
            "rational_power_cases": power_cases, "singleton": {"x": 100, "h": 1, "d": 101, "count": 1}}


def primes_through(limit):
    flags = [True]*(limit+1)
    flags[:2] = [False, False]
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            for k in range(p*p,limit+1,p):
                flags[k] = False
    return flags


def exceptional_windows():
    flags = primes_through(1300)
    require(flags[2] and not flags[0] and not flags[1], "prime conventions")
    cases = restricted_misses = actual_misses = retained_charges = 0
    for x in range(32,301,7):
        for h in (5,17,40):
            for y in (1,3,7,11):
                discard = energy = misses = 0
                for n in range(x+1,x+h+1):
                    if n%2:
                        continue
                    full = any(flags[p] and flags[n-p] for p in range(2,n))
                    pairs = [p for p in range(y+1,2*y+1) if flags[p] and flags[n-p]]
                    require(all(x-2*y <= n-p <= x+h-y for p in pairs), "reflected support")
                    require(not pairs or full, "restricted pair must be a real representation")
                    drop = n%5 == 0 or n%7 == 0
                    # Unit weights; a synthetic major and its exact signed residual.
                    major = int(not drop)
                    energy += (len(pairs)-major)**2
                    discard += int(drop)
                    misses += int(not pairs)
                    retained_charges += int(not pairs and not drop)
                    actual_misses += int(not full)
                require(misses <= discard+energy and discard <= h//5+h//7+2, "energy charge")
                cases += 1
                restricted_misses += misses
    require(restricted_misses and retained_charges, "requires nonvacuous charges")
    conductors = set()
    for disc in range(-1200,1201):
        if abs(disc) <= 1:
            continue
        if disc % 4 == 1:
            core = disc
        elif disc % 4 == 0 and (disc//4) % 4 in (2,3):
            core = disc//4
        else:
            continue
        if any(core%(p*p) == 0 for p in range(2,isqrt(abs(core))+1) if flags[p]):
            continue
        r = abs(disc)
        rstar = prod(p for p in range(5,r+1) if flags[p] and r%p == 0)
        require(r <= 24*rstar, "quadratic conductor")
        conductors.add(r)
    return {"restricted_prime_windows": cases, "dyadic_prime_misses_with_multiplicity": restricted_misses,
            "retained_misses_charged_to_energy": retained_charges, "actual_two_prime_misses": actual_misses,
            "primitive_quadratic_conductors_tested": len(conductors), "allows_2_plus_2": flags[2]}


def finite_fourier():
    # The four characters take Gaussian integer values. Unnormalized DFT,
    # normalized inverse; integer numerators keep every comparison exact.
    roots = [(1,0),(0,1),(-1,0),(0,-1)]
    grid = range(4)
    rows = [2,1,0,1]
    mask = lambda i,j: (i-j)%4 != 2
    for i in grid:
        for j in grid:
            k = sum(rows[n]*roots[(n*(i-j))%4][0] for n in grid)
            require(abs(k) <= 4*mask(i,j), "Gram majorant")
    profiles = [(1,-2,3,0),(0,1,0,1),(3,0,0,0),(2,1,-1,1)]
    def transform(w, k):
        return tuple(sum(w[n]*roots[k*n%4][a] for n in grid) for a in (0,1))
    def norm(z):
        return z[0]**2+z[1]**2
    cases = 0
    for a in profiles:
        F = [transform(a,k) for k in grid]
        for b in profiles:
            G = [transform(b,k) for k in grid]
            require(sum(map(norm,G)) == 4*sum(x*x for x in b), "Parseval")
            for bits in range(1,16):
                minor = [i for i in grid if bits & (1<<i)]
                local = max(sum(norm(F[j]) for j in minor if mask(i,j)) for i in minor)
                values = []
                for n in grid:
                    real = imag = 0
                    for i in minor:
                        u,v = F[i]
                        w,s = G[i]
                        c,d = roots[-i*n%4]
                        real += (u*w-v*s)*c-(u*s+v*w)*d
                        imag += (u*w-v*s)*d+(u*s+v*w)*c
                    values.append(real*real+imag*imag)
                require(sum(rows[n]*values[n] for n in grid) <= 4*local*sum(map(norm,G)),
                        "symmetric localized energy")
                require(values[0]+values[1] <= sum(rows[n]*values[n] for n in grid), "window")
                cases += 1
    return {"cyclic_group_order": 4, "nonempty_minor_masks": 15, "exact_complex_examples": cases}


def certificate():
    return {"candidate": candidate(), "detector": detector(), "progressions": progression_windows(),
            "finite_goldbach": exceptional_windows(), "finite_fourier": finite_fourier(),
            "full_scale_effective_examples": [full_scale(theta) for theta in (Q(5,6)+Q(1,600), Q(9,10), Q(1))],
            "large_exceptional_conductor_example": {"theta": "19/100", "conductor_min_power": "1/1000",
                "conductor_max_power": "1/20", "conditional_exception_exponent": "189/1000",
                "requires": "Matomaki-Merikoski Theorem 1.4 with sufficiently large eta on this block"}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare the recomputed certificate byte for byte")
    args = parser.parse_args()
    result = (json.dumps(certificate(), indent=2, sort_keys=True) + "\n").encode()
    path = Path(__file__).with_name("results.json")
    if args.verify:
        if path.read_bytes() != result:
            raise SystemExit("results.json differs from the recomputed certificate")
        print("Verified results.json")
    else:
        path.write_bytes(result)
        print("Wrote results.json")
