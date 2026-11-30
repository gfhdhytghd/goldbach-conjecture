#!/usr/bin/env python3
"""Rebuild the exact certificates in THEOREMS.md. --verify is read-only."""

import argparse
import json
from fractions import Fraction as F
from math import ceil, comb, floor, isqrt
from pathlib import Path


RESULTS = Path(__file__).with_name("results.json")
CUT = 4 * 10**18
RHO = F(33, 40)
SEGMENT = F(8502741, 10**7)
GLOBAL_CUBIC = F(4859, 1000)


def require(test, reason):
    if not test:
        raise ValueError(reason)


def outward(lo, hi, digits=15):
    require(lo <= hi, "reversed endpoints")
    scale = 10**digits
    return F(floor(lo * scale), scale), F(ceil(hi * scale), scale)


def log_unit(x, terms=27):
    require(1 <= x <= 2, "log series domain")
    u = (x - 1) / (x + 1)
    lower = 2 * sum(u**(2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * u**(2*terms + 1) / ((2*terms + 1) * (1-u*u))
    return outward(lower, lower + tail, 18)


def log_box(x):
    x = F(x)
    require(x > 0, "positive logarithm argument")
    if x < 1:
        lo, hi = log_box(1/x)
        return -hi, -lo
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    lo, hi = log_unit(x / 2**k)
    two_lo, two_hi = log_unit(F(2))
    return outward(lo + k * two_lo, hi + k * two_hi)


def exp_box(x, terms=28):
    require(0 <= x < terms+2, "exponential series domain")
    term = F(1)
    lower = term
    for j in range(1, terms+1):
        term *= x/j
        lower += term
    tail = term*x/(terms+1)/(1-x/(terms+2))
    return outward(lower, lower + tail)


def atan_box(x, terms):
    require(0 < x < 1, "arctangent series domain")
    partial = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms))
    adjacent = partial + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(partial, adjacent), max(partial, adjacent)


def kernel_budgets():
    a, b = atan_box(F(1, 5), 12), atan_box(F(1, 239), 4)
    pi = outward(16*a[0]-4*b[1], 16*a[1]-4*b[0])
    require(3 < pi[0] <= pi[1] < F(22, 7), "Machin bounds")
    ln2 = log_box(2)
    require(F(2, 3) < ln2[0] <= ln2[1] < F(7, 10), "log 2")
    euler = (4 + F(5, 2)*F(7, 10)) / (2 + F(7, 5))
    require(F(7, 5)**2 < 2 and euler < F(7, 4), "Euler product bound")
    require(8*pi[1]**2 < 81, "Laplace upper prefactor")
    require(F(8, 3)-ln2[0] <= 2, "conductor-one constant")

    zero_slope = F(3, 2)/pi[1] - F(247, 1000)
    zero_offset = F(1, 2)*(1+2) + F(247, 1000)*F(1, 2) + F(6894, 1000)
    require(zero_slope >= F(9, 40) and zero_offset < 9, "BMOR lower count")
    require(log_box(4*pi[1]/3)[1] < 2, "BMOR ordinate 3/2")
    require(F(5, 3)**2 < pi[0] and 3*pi[1]/4 < F(12, 5), "Gamma lower factor")
    require(exp_box(F(12, 5))[1] < 12 and F(5, 36)*F(9, 40) == F(1, 32),
            "absolute zero-sum lower bound")

    L = log_box(CUT)
    require(42 < L[0] <= L[1] < 43 and isqrt(CUT)**2 == CUT, "energy endpoint")
    require(F(1, 2) - L[1]**2 / (4*pi[0]*isqrt(CUT)) > F(2, 5),
            "Schoenfeld mass on (X/2,X]")
    require(exp_box(F(2))[1] < 8, "Parseval lower bound")
    require(1000**6 <= CUT and L[1]/ln2[0] < 1000, "proper-power count")
    require(1+2*pi[1] < 8 and 3*ln2[1] < F(21, 10), "Farey scale")
    require(F(1, 4) + (2+F(21, 20))/42 < F(1, 3), "zero-sum amplitude")
    require(log_box(11)[1] < 3 and F(1, 2)*42 >= 16, "contour log factors")
    require(8 < F(17, 6)**2 and 4*L[1]/isqrt(CUT) < F(1, 6), "Farey residual")

    def integral(power):
        return sum(F((-1)**j * comb(power, j), 2*(2*j+1)) for j in range(power+1))

    overlap = F(1, 8) * F(3, 4)**6
    require(overlap == F(729, 32768) and F(1, 4)+2*24+480 < 529,
            "compact weight budgets")
    return {
        "pi": pi, "log_2": ln2, "zeta_log_derivative_upper_at_3_over_2": euler,
        "absolute_zero_sum_upper": "3*sqrt(X*U)*(2+log(d*U)/2), U=1+2*pi*X*abs(xi)",
        "absolute_zero_sum_lower_at_xi_zero": "sqrt(X)*max(0,log(d)-40)/32 for d>1",
        "primitive_remainder_upper": (
            "8+(3/2)*log(d)+abs(Log(z))+sqrt(abs(z))"
            "*(13+log(d*(3+U)))*(3+log(U))"
        ),
        "farey_prime_sum_error": "3*X^(3/4)*log(X), q<=sqrt(X), abs(q*xi)<=1/sqrt(X), X>=cut",
        "prime_parseval_lower_for_X_ge_cut": "X*log(X)/40",
        "compact_weight": {"support": ["1/4", "3/4"], "integral": integral(3),
                           "square_integral": integral(6), "overlap_lower": overlap},
    }


def odd_prime_sieve(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            start = p*p
            flags[start::p] = bytes((limit-start)//p + 1)
    return (p for p in range(3, limit+1, 2) if flags[p])


def singular_product():
    """Minimize the cutoff over powers of two using the stated odd-integer tail."""
    scale = 10**18
    threshold = F(132032, 100000)
    lower = upper = 2*scale
    primes = iter(odd_prime_sieve(2**20))
    p = next(primes, None)
    count, grid = 0, []
    for k in range(10, 21):
        B = 2**k
        while p is not None and p <= B:
            den = (p-1)**2
            lower = lower*(den-1)//den
            upper = (upper*(den-1) + den-1)//den
            count += 1
            p = next(primes, None)
        infinite_lo = F(lower, scale)*(1-F(1, 2*B-4))
        grid.append({"cutoff": B, "certified_lower": infinite_lo})
        if infinite_lo > threshold:
            return {"first_passing_cutoff": B, "odd_prime_count": count,
                    "fixed_point_denominator": scale, "lower": infinite_lo,
                    "upper": F(upper, scale), "grid": grid}
    raise ValueError("no certified singular product on search grid")


def endpoint_budget(m, L, delta):
    """Enclose the exact finite m-block coefficient at its right endpoint."""
    def numerator(i):
        return SEGMENT * sum(RHO**j * (L[i]+(m-j)*delta[i])**3 for j in range(m))
    return outward(numerator(0)/(L[1]+m*delta[1])**2,
                   numerator(1)/(L[0]+m*delta[0])**2, 9)


def finite_global():
    L = log_box(CUT)
    delta = log_box(1/RHO**2)
    require(F(42832826, 10**6) <= L[0] <= L[1] <= F(42832827, 10**6),
            "Lean logarithm bracket for cutoff")
    require(F(38474378, 10**8) <= delta[0] <= delta[1] <= F(38474379, 10**8),
            "Lean logarithm bracket for block ratio")
    require(L[1]+delta[1] < F(432176, 10000), "first endpoint cap")
    caps = (20, 50, 208)
    optima = {}
    grid = [{"blocks": 0, "coefficient": (F(0), F(0))}]
    m = 0
    while len(optima) < len(caps):
        m += 1
        lo, hi = endpoint_budget(m, L, delta)
        require(lo > grid[-1]["coefficient"][1], "disjoint block enclosures")
        grid.append({"blocks": m, "coefficient": (lo, hi)})
        for cap in caps:
            if cap not in optima:
                if lo > cap:
                    optima[cap] = {"blocks": m-1, "X_max": CUT/RHO**(2*(m-1)),
                                   "coefficient_upper": grid[-2]["coefficient"][1]}
                else:
                    require(hi < cap, "ambiguous cap comparison")
    require(tuple(optima[c]["blocks"] for c in caps) == (0, 1, 16), "finite horizon optima")
    require(grid[1]["coefficient"][1] < F(36747, 1000), "one-block budget")
    log_max = F(48988727, 10**6)
    log_drop = F(38474378, 10**8)
    require(L[1]+16*delta[1] <= log_max and log_drop <= delta[0], "16-block log caps")
    slope = log_drop/log_max
    sixteen_budget = SEGMENT*log_max*sum(
        RHO**j*(1-j*slope)**3 for j in range(16))
    require(16*slope < 1 and sixteen_budget < F(207182, 1000), "Lean 16-block budget")
    return {"log_cutoff": L, "segment_cubic": SEGMENT, "rho": RHO,
            "log_block_ratio": delta, "grid": grid, "strict_cap_optima": optima,
            "formal_16_block_budget": {"log_max": log_max, "log_drop_lower": log_drop,
                                       "coefficient": outward(sixteen_budget, sixteen_budget, 9)},
            "cubic_comparison_at_cutoff": outward(GLOBAL_CUBIC*L[0], GLOBAL_CUBIC*L[1], 9)}


def short_ranges():
    loghalf = log_box(F(CUT, 2))
    require(loghalf[0] > 42 and log_box(4)[0] > 1, "short-total threshold")
    require(RHO**2*F(43, 42) < 1 and F(43, 42) < F(85, 84)**2, "block and root")
    coeff = SEGMENT * F(85, 84) * F(1765, 1764)**3
    require(coeff < F(431, 500), "short-total coefficient")
    require(exp_box(F(9, 100)*42)[0] > 42, "H <= X^(91/100) corollary")
    return {"short_totals": {"X_min": 4, "width": "0 < H <= X/log(X)",
                             "coefficient": F(431, 500), "unrounded_upper": coeff,
                             "log_half_cutoff": loghalf},
            "centered": {"X_min": 4, "width": "0 < H <= sqrt(X)*log(X)^2",
                         "coefficient": F(3, 5), "method": "cardinality"}}


def certificate():
    return {"all_range_global_C1": None, "all_width_centered_C2": None,
            "all_width_short_totals_C2": None,
            "missing_input": "log-squared Goldbach coefficient mean square on the full range",
            "finite_verification": {"X_max": CUT, "applies_to": "unrestricted prime addends"},
            "zero_and_window_budgets": kernel_budgets(), "singular_factor": singular_product(),
            "finite_global": finite_global(), "restricted_theorems": short_ranges()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="check the saved JSON without writing")
    args = parser.parse_args()
    payload = json.dumps(certificate(), default=str, sort_keys=True, indent=2) + "\n"
    if args.verify:
        require(RESULTS.read_text(encoding="utf-8") == payload, "results.json differs")
        print("Exact restricted bounds, zero budgets, singular factor and finite horizons verified.")
    else:
        RESULTS.write_text(payload, encoding="utf-8")
        print("Wrote results.json. The full-range log-squared constants are unresolved.")


if __name__ == "__main__":
    main()
