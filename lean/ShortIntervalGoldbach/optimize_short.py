#!/usr/bin/env python3
"""Recompute the Track R witness using integer and rational arithmetic."""
import argparse
import json
from fractions import Fraction as F
from math import comb, isqrt, prod
from pathlib import Path

RESULTS = Path(__file__).with_name("results.json")
PI_LO, PI_HI = F(157, 50), F(22, 7)
L0, ROOT0 = 42, 2_000_000_000
B1, B2, Q = F(1737, 1000), F(2671, 1000), F(2315, 1000)
C, U, DELTA = F(27, 100), F(17, 100), F(17, 100)
QC, UO, UC = F(653, 1000), F(1985, 1000), F(1049, 1000)
RES, MASS, DIV, D = F(1, 10**6), F(151, 100), F(21, 20), F(3, 50)
GAP = F(199, 200)


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def half_moment(j):
    """Integral of u**j w(u)**2 on [0,1]."""
    def ramp(k):
        return (1 - F(1, 2**(k+1))) / (k+1)
    return F(1, 2**(j+1)*(j+1)) + 4*(ramp(j)-2*ramp(j+1)+ramp(j+2))


def envelope(j):
    return 2*half_moment(j) + F(23, 18)*half_moment(j+1) + half_moment(j+2)/16


I0, I2 = envelope(0), envelope(2)
I1 = F(9, 256)*I0 + 2 + sum(
    4*comb(4, i)*(1-F(1, 2**(i+1)))/(8**i*(i+1)) for i in range(5))
PZ = PI_HI/4 + F(2, 84) + F(4, 84**2)
K = 4*I0*PZ/PI_LO


def log_bounds(t):
    """Integrated geometric polynomial for log((1+t)/(1-t))."""
    lo = 2*(t+t**3/3)
    return lo, lo + 2*t**5/(5*(1-t*t))


def atan_sum(x, terms):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(terms))


def sqrt_up(x, scale):
    n = isqrt(x.numerator*scale**2 // x.denominator)
    return F(n + (n*n*x.denominator < x.numerator*scale**2), scale)


def outer_residual(c, u):
    return RES + F(3, L0**2)*max(1/(8*PI_LO*u), F(3, 2)/c)


def energy(wo, wc):
    return wo*MASS + wo*wc/(wo-wc)*F(4, 3)


def score(c, u, delta):
    """Upper objective for a grid cell, with all radicals rounded upwards."""
    qc = sqrt_up((B1*c)**2 + (B2*u)**2, 10**8)
    eo = outer_residual(c, u)
    wo = (sqrt_up(K*Q, 10**8)+eo)**2
    wc = (sqrt_up(K*qc, 10**8)+RES)**2
    gap = F(653, 500)-delta-c/(2*PI_LO**2*u)-D
    if gap <= 0 or wc >= wo or 2*c*u > 1:
        raise ValueError("inadmissible cell")
    tail = 5*DIV/(L0*(c-F(2, L0**3))*delta)
    return F(9, 4)*(energy(wo, wc)/gap**2 + tail)


def certificate():
    ln2, ln54 = log_bounds(F(1, 3)), log_bounds(F(1, 9))
    log_base = [56*a+18*b for a, b in zip(ln2, ln54)]
    pi_bounds = [16*atan_sum(F(1, 5), 4)-4*atan_sum(F(1, 239), 1),
                 16*atan_sum(F(1, 5), 3)-4*atan_sum(F(1, 239), 2)]
    check(PI_LO <= pi_bounds[0] <= pi_bounds[1] <= PI_HI, "Machin")
    check(F(69, 100) <= ln2[0] <= ln2[1] <= F(1387, 2000) and 62*F(1387,2000) <= 43, "log 2")
    check(L0 <= log_base[0] <= log_base[1] <= 43, "log cutoff")
    check(2**61 <= ROOT0**2 <= 2**62 and 14*ln2[1] < 10, "log bridges")
    check(2 <= F(2049387, 2048000)**1024 and 1 <= 2*F(12731, 12800)**128,
          "ordered-field log(2) brackets")
    ell = 1+F(1, 8*L0)
    j_upper = (F(7, 10)/(2*F(7, 5)) + (2*F(7, 10)+4)/F(7, 5))/(1+F(7, 5))
    check(F(7, 5)**2 < 2 and j_upper <= F(7, 4), "logarithmic derivative")
    check(Q <= 2*B1 and 2*U*C <= 1 and Q < B2*F(L0**3, 2), "lattice range")
    check(I1 <= I0*B1**2 and (2*PI_HI)**2*I2 <= I0*B2**2, "Plancherel")
    check(3*Q**4 >= 4*B1**2*B2**2 and (B1*C)**2+(B2*U)**2 <= QC**2 <= Q**2, "hexagon")
    height = (Q+F(5, 8))/ROOT0 + 4*PI_HI*Q/(B2*L0**3)
    check(height <= F(1, 4096) and F(8, 3)+F(7, 4) <= 7*ln2[0], "Poisson height")
    check(ell/(2*ln2[0]) <= 1 and 5*F(43, ROOT0) <= RES, "Euler corrections")
    eo = outer_residual(C, U)
    check(0 <= eo < UO and K*Q <= (UO-eo)**2, "outside amplitude")
    check(RES < UC and K*QC <= (UC-RES)**2, "core amplitude")
    check(K*B1 <= 9 and ell*(F(3, 2)+F(8, L0**2)) <= MASS, "prime mass")

    primes = [p for p in range(2, 32) if all(p % d for d in range(2, isqrt(p)+1))]
    singular = 2*prod(1-F(1, (p-1)**2) for p in primes if p>2)*(1-F(1, 60))
    mean = prod(1+F(1, p*(p-1)) for p in primes)/(1-F(1, 60))
    check(singular >= F(653, 500) and mean <= 2, "Euler products")
    check(3 <= 5*ln2[0] and 8 <= 5*(1+ln2[0]), "totient induction")
    check(2*ln2[0] >= F(7, 10), "log T budget")
    check(1+F(2, L0)+F(8, L0**4) <= DIV, "block divisor mass")
    cmin = C-F(2, L0**3)
    check(cmin > 0 and C*L0**3/2-1 >= 10000, "floor")
    arc = C/(2*PI_LO**2*U)
    check(1250**3 <= ROOT0 and F(17, 16)**2 >= F(9, 8)
          and F(21, 20)**3 >= F(9, 8), "root brackets")
    powers = F(17, 16) + F(21, 20)*ell*43/(ln2[0]*1250)
    check(powers <= F(6, 5) and 2*F(6, 5)*ell**2/L0 <= D, "proper powers")
    check(singular-DELTA-arc-D >= GAP, "Fourier gap")
    en = energy(UO**2, UC**2)
    good, bad = en/GAP**2, 5*DIV/(L0*cmin*DELTA)
    check(good <= F(807, 100) and bad <= F(273, 100), "block constants")
    check(F(9, 4)*(F(807, 100)+F(273, 100)) == F(243, 10), "global constant")
    check(F(9, 4)*F(807, 100) <= 19 and F(9, 8)*DIV*F(107, 100)/DELTA <= 8, "two terms")
    check(4*43**3 <= ROOT0 and 4*43**6 <= 13*ROOT0, "capped windows")
    check(13*F(243, 10)/L0**2 <= F(9, 50), "sixth-log constant")

    return {
        "assumption": "Dirichlet GRH including the Riemann zeta function",
        "X_min": ROOT0**2, "log": "natural", "H_min": "sqrt(X)*log(X)^3", "H_max": "X/4",
        "h_over_H": F(1, 2), "T": "floor(27*H/(200*sqrt(X)))", "T_min": 10000,
        "quadratures": {"I0": I0, "I1": I1, "I2": I2, "int_w2": 2*half_moment(0)},
        "analytic": {"b1": B1, "b2": B2, "Q": Q, "Qc": QC, "Pz": PZ, "K": K,
                     "height_ratio_upper": height, "core_radius_u": U, "cutoff_c": C,
                     "floor_adjusted_c": cmin, "outer_residual": eo, "core_residual": RES,
                     "outer_amplitude": UO, "core_amplitude": UC, "prime_mass": MASS,
                     "model_mass": F(4, 3), "energy": en},
        "arithmetic": {"primes_through_31": primes, "singular_lower": singular,
                       "mean_totient_upper": mean, "divisor_mass": DIV,
                       "tail_per_divisor": "(7+10*log(T))/T", "tail_threshold": DELTA,
                       "arc_loss": arc, "power_count_over_sqrt_X": powers,
                       "power_loss": D, "gap": GAP, "good_block": good, "bad_block": bad},
        "enclosures": {"pi": pi_bounds, "log_2": ln2, "log_5_over_4": ln54,
                       "log_X_min": log_base, "euler_derivative_upper": j_upper},
        "grid_search": {"scaled_c": [22, 32], "scaled_u": [12, 22], "scaled_delta": [12, 22],
                        "scale": 100, "cells": 1331, "sqrt_grid": 10**8,
                        "selected_objective_upper": score(C, U, DELTA)},
        "conclusions": {"C_short_two_terms": 19, "C_tail_two_terms": 8,
                        "C_absorbed": F(243, 10), "C_log6_over_L3_on_full_domain": F(3159, 10),
                        "C_log6_over_L_on_full_domain": F(9, 50),
                        "C_polynomial_full_domain": F(486, 5)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify results.json without writing it")
    parser.add_argument("--search", action="store_true", help="report the best local grid cell")
    args = parser.parse_args()
    if args.search:
        cells = ((score(F(c,100), F(u,100), F(d,100)), c, u, d)
                 for c in range(22, 33) for u in range(12, 23) for d in range(12, 23))
        val, c, u, d = min(cells)
        check((F(c, 100), F(u, 100), F(d, 100)) == (C, U, DELTA), "grid witness")
        milli = -(-1000*val.numerator // val.denominator)
        print(f"Grid minimum over 1331 cells: c={c}/100, u={u}/100, delta={d}/100. "
              f"Objective at most {milli // 1000}.{milli % 1000:03d}.")
    result = json.dumps(certificate(), default=str, indent=2, sort_keys=True) + "\n"
    if args.check:
        check(RESULTS.read_text() == result, "results.json differs from the exact witness")
        print("Exact witness and results.json agree.")
    else:
        RESULTS.write_text(result)
        print("Wrote results.json.")


if __name__ == "__main__":
    main()
