#!/usr/bin/env python3
"""Exact certificates for AB2. Default output is JSON; --verify never rewrites the reference."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

REFERENCE = Path(__file__).with_name("results.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Ratio:
    """(a*x+b)/(c*x+d). The derivative has constant sign on a positive denominator."""
    a: int
    b: int
    c: int
    d: int

    def value(self, x):
        return (self.a*x+self.b)/(self.c*x+self.d)

    def extrema(self, lo, hi):
        require(lo <= hi and min(self.c*lo+self.d, self.c*hi+self.d) > 0, "pole in segment")
        determinant = self.a*self.d-self.b*self.c
        top, bottom = (hi, lo) if determinant >= 0 else (lo, hi)
        return {"sup": self.value(top), "inf": self.value(bottom), "maximizer": top,
                "derivative_numerator": determinant}

    def weighted(self):
        require(self.a == 0, "weighted product would not be a linear fractional function")
        return Ratio(-self.b, self.b, self.c, self.d)


def piece(label, curve, lo, hi):
    return {"piece": label, "interval": [lo, hi], "A": curve.extrema(lo, hi),
            "(1-sigma)*A": curve.weighted().extrema(lo, hi)}


def curves():
    left, right, jutila = Ratio(0, 3, -1, 2), Ratio(0, 3, 3, -1), Ratio(0, 2, 0, 1)
    half, cross, switch, meet, edge, one = F(1, 2), F(3, 4), F(4, 5), F(5, 6), F(9, 10), F(1)
    pieces = [piece("left", left, half, cross), piece("right", right, cross, one)]
    require(left.value(cross) == right.value(cross) == F(12, 5), "wrong crossing")
    require(max(p["A"]["sup"] for p in pieces) == F(12, 5), "wrong density supremum")
    require(max(p["(1-sigma)*A"]["sup"] for p in pieces) == 1, "wrong weighted supremum")
    require(left.value(switch) == F(5, 2) and right.value(switch) == F(15, 7), "4/5 witness")
    require(12*(2-switch) == F(72, 5) < 15, "failed false-inequality regression")
    require(jutila.value(meet) == right.value(meet), "wrong Jutila curve crossover")
    # Write q = T^v. Both terms carry the same 1-sigma power.
    for v in (F(0), F(1, 3), F(1), F(11), F(12), F(13), F(25)):
        require((F(7, 3)*v+2 <= F(30, 13)*(v+1)) == (v <= 12), "fixed-modulus height range")
    summation_loss = 1-F(30, 13)*(1-cross)
    require(summation_loss == F(11, 26), "cost of summing fixed moduli")
    zones = [piece("I-a: corrected classical curve", left, half, cross),
             piece("I-b: corrected classical curve, left-hand limit at 4/5", right, cross, switch),
             piece("II-a: min(right,2), limiting arithmetic", jutila, switch, meet),
             piece("II-b: min(right,2), limiting arithmetic", right, meet, edge),
             piece("III: Jutila limiting coefficient only", jutila, edge, one)]
    return {"corrected_classical_pieces": pieces, "proposed_split_left": piece("left", left, half, switch),
            "four_fifths": {"left": left.value(switch), "right": right.value(switch),
                            "requested_lhs": 15, "requested_rhs": 12*(2-switch)},
            "zone_arithmetic": zones, "zone_II_Jutila_alone": piece("2 before epsilon", jutila, switch, edge),
            "Chen_Gupta_Li_fixed_modulus": {"range_from_two_terms": "q <= T^12",
                    "direct_family_sum_extra_D_exponent_at_three_quarters": summation_loss},
            "zone_III_lower_endpoint": "open; weighted supremum here is a limit from the right",
            "family_input": "Huxley (1.1) uses uniform 12/5 plus an additive epsilon. Jutila (1.8) uses 2+epsilon."}


def exp_interval(z, degree=10):
    """The next Taylor term and a geometric majorant enclose the positive tail."""
    part = sum((z**k / factorial(k) for k in range(degree+1)), F(0))
    first = z**(degree+1) / factorial(degree+1)
    ratio = z/(degree+2)
    require(0 < z <= 1 and ratio < 1, "invalid exponential enclosure")
    return part, part+first/(1-ratio)


def joint_box():
    e_low, e_high = F(271828, 100000), F(271829, 100000)
    lo, hi = exp_interval(F(1))
    require(e_low < lo < hi < e_high, "e enclosure")
    tail_low, tail_high = F(2339, 1000), F(2226, 1000)
    require(tail_low < exp_interval(F(17, 20))[0], "e^(17/20) lower")
    require(exp_interval(F(4, 5))[1] < tail_high, "e^(4/5) upper")
    threshold = 10**103 * 2**24

    def test(B):
        whole, rem = divmod(B-198, 20)
        lo, hi = exp_interval(F(rem, 20)) if rem else (F(1), F(1))
        target = F(threshold * B, B-198)
        if target < e_low**whole * lo:
            return True
        if e_high**whole * hi < target:
            return False
        raise ValueError(f"exp enclosure needs refinement at {B}")

    # Both sides are monotone in opposite directions for B>198.
    start, stop = 199, 8000
    while start < stop:
        mid = (start+stop)//2
        if test(mid):
            stop = mid
        else:
            start = mid+1
    require(start == 5275 and not test(start-1), "least integer B")
    require(threshold * F(5275, 5077) < e_low**253*tail_low, "lower integer certificate")
    require(e_high**253*tail_high < threshold*F(5274, 5076), "upper integer certificate")
    # W <= 8*(low+middle+near)+tail and W <= 2^-16*g for g<=1.
    normalized_W = 8*(F(1, 2**25)+F(1, 2**24))+F(1, 2**17)
    require(normalized_W < F(1, 2**16), "Mellin margin")
    regular = 256*(4*normalized_W + normalized_W**2)
    require(regular < F(1, 32), "regular signed coefficient error")
    return {"a": F(1, 20), "prefactor": 10**103, "density_exponent_in_joint_box": 198,
            "least_integer_B_for_this_test": start, "predecessor_fails": True,
            "e_enclosure": [e_low, e_high], "e_17_20_lower": tail_low, "e_4_5_upper": tail_high,
            "Taylor_degree": 10, "P": "X^(1/5275)/16", "joint_Q": "X^(1/5275)",
            "residual_over_g_max": normalized_W, "regular_over_pole_g_max": regular}


def minor(w, v):
    return min(w, v, F(2, 5))


def geometry():
    physical = 0
    for P in (3, 16, 32, 63):
        for P2 in (1, 7, 32, 64):
            for q in range(1, P+1):
                for d in range(1, q+1):
                    if q % d:
                        continue
                    for f in (F(0), F(P2, 2*q), F(P2, q)):
                        require(d*f <= P2 and d*d*f <= P*P2, "stationary-frequency scale")
                        physical += 1
    boxes = denominators = splits = strip_samples = 0
    widths = [F(1, 5275), F(121, 1000), F(1, 5), F(41, 200), F(5, 24), F(1, 3), F(2, 5)]
    for w in widths:
        for v in widths:
            require(w+v < 1, "arcs overlap by the separation criterion")
            m = minor(w, v)
            for s in (F(0), F(1, 1000), w/2):
                heights = []
                for j in range(17):
                    d = w*F(j, 16)
                    cutoff = max(v-d, s)
                    heights.append(2*d+cutoff)
                    boxes += 1
                require(max(heights) == max(w+v, 2*w+s), "padded family envelope")
            q_savings = []
            for j in range(33):
                q = w+(1-v-w)*F(j, 32)
                q_savings.append(2*min(q/2, F(1, 5), (1-q)/2))
                denominators += 1
            require(min(q_savings) == m, "Vaughan Bessel saving")
            for j in range(33):
                eta = m*F(j, 32)
                require(min(eta, m-eta) <= m/2, "Page optimum")
                splits += 1
            for i in range(51):
                sigma = F(1, 2)+F(i, 100)
                u = 1-sigma
                A = 3/(2-sigma) if sigma <= F(3, 4) else 3/(3*sigma-1)
                excess = u*(2*w*A-1)
                require(excess <= u*(2*w*F(12, 5)-1), "weighted classical bulk")
                if F(4, 5) <= sigma <= F(9, 10):
                    require(u >= F(1, 10) and 2*u <= F(2, 5), "middle zone")
                strip_samples += 1
    w = F(1, 5)
    bulk_decay = (1-F(12, 5)*2*w)/4
    require(bulk_decay == F(1, 100) < w/4, "absolute versus Page-relative bulk")
    require(1/F(41, 200) < 5 and F(1, 3**5) > F(1, 2**8), "boundary mass obstruction")
    return {"physical_frequency_cases": physical, "padded_conductor_cases": boxes,
            "Vaughan_denominators": denominators, "Page_splits": splits, "sigma_grid": strip_samples,
            "raw_frequency": "d*F <= P2, F=X*abs(alpha-a/q)", "padded_box_log_X": "max(w+v,2*w+s)",
            "sharp_cutoff_MV_effective": "T=P^6 (Lemma 4.3)",
            "interior_bulk_decay_example": {"w": w, "sigma": F(3, 4),
                    "decay": bulk_decay, "Page_gap_loss_at_eta_w_over_2": w/4},
            "single_mass_test": {"u_log_P": 1, "weight_lower": F(1, 3**5), "target": F(1, 2**24)},
            "dyadic_loss_at_edge": "O(log P) is not absorbed for (1-sigma)*log P bounded"}


def schedule(a, b, page):
    require(2 <= a < b, "invalid schedule")
    width, period = 4*a, 4*b
    split, loss = (2*a, a+1) if page else (4*a-2, 1)
    energy = width-1
    saving = min(split-1, energy-2*loss)
    require(split+loss < width and saving > 0 and energy < width, "no slack")
    require(split+2 <= 2*loss if page else 1 <= loss, "gap loss")
    return {"w": F(a, b), "period": period, "width": width, "split": split, "loss": loss,
            "minor_energy_saving": energy, "count_saving": saving, "exponent": 1-F(saving, period)}


def outcomes():
    B = 5275
    w = F(5, 24)
    require(2*w*F(12, 5) == 1 and minor(w, w) == w, "projected endpoint")
    page, siegel = schedule(82, 400, True), schedule(82, 400, False)
    require(page["exponent"] == F(1439, 1600) < F(9, 10), "conditional effective plan")
    require(siegel["exponent"] == F(51, 64) < F(879, 1000), "conditional Siegel plan")
    eff = schedule(15827, B*15827, True)
    ine = schedule(3957, B*3957, False)
    require(eff["exponent"] <= F(10550, 10551), "certified effective exponent")
    require(ine["exponent"] == F(5275, 5276), "certified ineffective exponent")
    for j in range(1, 129):
        a, b = 5*j-1, 24*j
        require(schedule(a, b, True)["exponent"] == F(86*j+5, 96*j), "wide Page limit")
        require(schedule(a, b, False)["exponent"] == F(76*j+7, 96*j), "wide Siegel limit")
    chen_pan = F(2261, 100000)
    require(chen_pan-2*(chen_pan/4) == chen_pan/2, "Chen-Pan Lemma 8 saving")
    require(chen_pan/2-F(113, 10000) == F(1, 200000), "Chen-Pan printed saving slack")
    li_difference = F(6601, 10000)-F(20797, 10000)*F(311, 1000)-F(1, 10**9)
    require(li_difference > F(1, 100), "Li's ordinary major-arc margin")
    return {"explicit_joint_box_proof": {"effective_concrete": F(10550, 10551),
                "effective_before_epsilon": 1-F(1, 2*B), "effective_schedule": eff,
                "Siegel_concrete": F(5275, 5276), "Siegel_before_epsilon": 1-F(1, B),
                "Siegel_schedule": ine},
            "wide_from_three_zone_inputs": {"analytic_inputs_established": False,
                "unconditional_effective_wide_bound_from_this_method": None,
                "unconditional_Siegel_wide_bound_from_this_method": None,
                "relaxed_width_sup": w, "Page_endpoint_before_epsilon": 1-w/2,
                "Siegel_endpoint_before_epsilon": 1-w, "concrete_Page": page, "concrete_Siegel": siegel},
            "external_unconditional_ineffective": {"Lu_JNT_2010": F(879, 1000), "Pintz_Theorem_1": F(18, 25),
                "Pintz_implies_without_epsilon": F(19, 24)},
            "primary_source_parameters": {
                "Chen_Pan_1979": {"width": chen_pan, "saving": F(113, 10000),
                    "primary_zero_height": "x^(lambda+epsilon)/d",
                    "secondary_zero_height_power": 4*chen_pan},
                "Li_2000": {"width": F(862, 10000), "ordinary_margin_lower": li_difference}}}


def coefficients():
    # Divide the absolute p^b coefficient by the ordinary singular factor.
    # For p not dividing n the worst local ratio squared is p^(2-b)/(p-2)^2.
    tested = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        for b in range(1, 13):
            ratio_squared = F(p)**(2-b)/(p-2)**2
            require(ratio_squared <= (3 if p == 3 else 1), "fixed conductor Euler factor")
            tested += 1
    # Sum 2/[p(p-2)] over all integers >=3 by telescoping; e<3 gives 2 e^(3/2)<16.
    require(4*3**3 < 16**2, "absolute coefficient constant")
    return {"local_prime_power_tests": tested, "free_factor_log_sum_upper": F(3, 2),
            "sum_abs_over_singular_upper": 16}


def stripping():
    nmax = 128
    primes = {p for p in range(2, nmax+1) if all(p % d for d in range(2, isqrt(p)+1))}
    weights = [0]*(nmax+1)
    powers = set()
    for p in primes:
        weights[p] = p
        n = p*p
        while n <= nmax:
            weights[n] = p
            powers.add(n)
            n *= p
    require(not powers & primes, "prime/power overlap")
    for n in range(4, nmax+1, 2):
        all_mass = sum(weights[k]*weights[n-k] for k in range(n+1))
        prime_mass = sum(weights[k]*weights[n-k] for k in range(n+1) if k in primes and n-k in primes)
        removed = sum(weights[k]*weights[n-k] for k in range(n+1) if k in powers or n-k in powers)
        require(all_mass-prime_mass == removed, "double-counted a proper power")
    require(4 in powers and 8-4 in powers, "missing double-power fixture")
    return {"even_test_range": [4, nmax], "double_power_witness": [4, 4],
            "equal_prime_witness": [2, 2], "status": "finite algebra only"}


def encode(value):
    if isinstance(value, F):
        return str(value)
    raise TypeError(type(value).__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--verify", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = {"definition": "even n >= 4 with no sum of two genuine primes",
            "curves": curves(), "geometry": geometry(), "joint_box": joint_box(),
            "Gauss_coefficients": coefficients(), "outcomes": outcomes(), "stripping": stripping()}
    blob = (json.dumps(data, indent=2, sort_keys=True, default=encode)+"\n").encode()
    require(len(blob) < 300000, "certificate exceeds 300 KB")
    if args.verify:
        require(REFERENCE.read_bytes() == blob, "results.json differs from regenerated certificates")
        print(f"verified exact certificates ({len(blob)} bytes); B=5275; wide analytic inputs open")
    elif args.write:
        REFERENCE.write_bytes(blob)
    else:
        print(blob.decode(), end="")


if __name__ == "__main__":
    main()
