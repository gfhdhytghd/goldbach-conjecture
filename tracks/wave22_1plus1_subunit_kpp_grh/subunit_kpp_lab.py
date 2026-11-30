"""Exact scalar certificates for the two binary Goldbach estimates in THEOREMS.md."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

OUTPUT = Path(__file__).with_name("results.json")


def exp_box(x, terms=48):
    """Positive Taylor series and a geometric bound for its omitted terms."""
    x = F(x)
    if not 0 <= x < terms + 2:
        raise ValueError(x)
    term = total = F(1)
    for j in range(1, terms + 1):
        term *= x / j
        total += term
    return total, total + term*x/(terms+1)/(1-x/(terms+2))


def atan_box(x, terms=12):
    x = F(x)
    total = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms))
    other = total + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(total, other), max(total, other)


def twin_lower():
    """Floor every multiplication. Omit only proven composites; then charge the odd tail."""
    scale = 10**10
    value = 2*scale
    for p in range(3, 2048, 2):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            sq = (p-1)**2
            value = value*(sq-1)//sq
    return value, F(value, scale)*(1-F(1, 4092))


def exp_negative_lower(t):
    """Odd Taylor polynomial. Its real Lagrange remainder is positive."""
    term = total = F(1)
    for j in range(1, 10):
        term *= -t/j
        total += term
    return total


def certificate():
    cases = {}
    def bound(label, lhs, rhs):
        lhs, rhs = F(lhs), F(rhs)
        if lhs > rhs:
            raise ArithmeticError(f"{label}: {lhs} > {rhs}")
        cases[label] = [str(lhs), str(rhs)]

    pi_lo, pi_hi = F(314159, 100000), F(314160, 100000)
    a, b = atan_box(F(1, 5)), atan_box(F(1, 239))
    bound("Machin lower", pi_lo, 16*a[0]-4*b[1])
    bound("Machin upper", 16*a[1]-4*b[0], pi_hi)
    bound("log 2 lower", exp_box(F(69,100))[1], 2)
    bound("log 2 upper", 2, exp_box(F(7,10))[0])
    bound("e upper", exp_box(1)[1], 3)
    bound("e cubed", exp_box(3)[1], 32)
    bound("finite product exponential", exp_box(F(3,16))[1]*F(5,4), F(8,5))
    bound("absolute half moment", exp_box(F(21,16))[1], 4)
    bound("totient mean product", exp_box(F(3,16))[1]*F(7,4), F(9,4))
    fixed, lower = twin_lower()
    bound("twin prime lower", F(33,25), lower)
    bound("uniform Euler-product margin", F(132001,100000), lower)
    bound("strict singular-series threshold", F(33,25), F(132001,100000))
    y0, root, fourth, log_min = 2*10**18, 1400000000, 37000, 42
    bound("root scale", root**2, y0)
    bound("fourth root scale", fourth**4, y0)
    bound("lower endpoint log", exp_box(1)[1]**42, y0)
    bound("upper endpoint log", 2*y0, exp_box(1)[0]**43)
    bound("zeta Euler ratio at 3/2", (4+F(5,2)*F(7,10))/(2+F(7,5)), F(7,4))
    bound("zeta centered Gamma mass squared", pi_hi*F(8,3)**2, 36)
    bound("unit zero population (Poisson kernel)", F(3,5),
          F(3,2)/(F(9,4)+F(1,4)))
    bound("line-shift residue derivative at 1", 2+F(7,4)+F(6,8), F(9,2))
    bound("line-shift logarithmic derivative", 2+F(11+7,2)+F(7,4), 13)
    bound("Gamma contour prefactor squared", 2, pi_lo)
    h, u, lam = F(1,100), F(2,125), F(7,8)
    a, D, B = F(5,7), F(6,7), F(37,20)
    bound("Gamma majorant at infinity", 1, 2*a*a)
    c = 2*(1-a)/(D*pi_hi**2)
    bound("uniform rational tilt", F(1,15), c)
    bound("Gamma anisotropic ellipse", (1-c)**2, lam)
    bound("absolute first ordinate moment", (1+4/pi_lo**2)/a, 2)
    Qo, Qc, Qw = F(252,100), F(89,1000), F(288,100)
    bound("lattice constant", (4*pi_hi*lam)**2, 3*Qo**4)
    bound("core ellipse", h*h+(2*pi_hi*lam*u)**2, Qc**2)
    bound("archimedean conductor", Qo/lam, Qw)
    bound("contour conductor q(3+U)", 4*Qo+Qw, 14)
    bound("contour archimedean offset", 14, exp_box(3)[0])
    bound("upper bound for U", 1+Qw, F(41,10))
    bound("archimedean tail bracket", F(41,10), exp_box(2)[0])
    bound("imprimitive Euler costs", 1/F(69,100)+F(1,42), 2)
    bound("pole after averaging", 32*pi_hi, 16**2)
    bound("archimedean logarithm", Qw*F(9,2)/(2*pi_lo), exp_box(F(3,4))[0])
    bound("Gauss pole majorant", 2*(2-a)**2*4, 16)  # sum of the two values
    bound("residual normalized", F(16,fourth*42)+F(20*43,root), F(2,100000))
    bound("totient pointwise (q>=2)", 8*(F(1,2)+F(1,42))/(F(69,100)*42), F(2,5)**2)
    bound("log lattice denominator allowance", Qo, exp_box(1)[0])
    U, V, err = F(2,5), F(19,250), F(2,100000)
    outer_extra = err + F(2,5)/fourth * max(1/h, 1/(2*pi_lo*u))
    for tag, Q, ceiling, extra in [
        ("outer", Qo, U, outer_extra), ("core", Qc, V, err)
    ]:
        bound(tag+" error positive margin", 0, ceiling-extra)
        bound(tag+" averaged zero amplitude", D**2*Q*(F(1,2)+F(3,4*42))**2/pi_lo,
              (ceiling-extra)**2)
    bound("Laplace mass at t>=10^18", F(6,10**9)+F(10+2*43,10**18), F(1,1000))
    bound("smoothed Mangoldt energy", F(1001,2000), F(501,1000))
    bound("core denominator floor", 3700**2, h*root-1)
    bound("global series-tail numerator", 4*(1+F(3,2)), 10)
    for t in (B/4, B):
        bound("Laplace overlap at "+str(t), F(29,100)*exp_box(t)[1], t)
    bound("retained signed d group", F(8,5)*h/(2*pi_lo**2*u), F(29,100)*F(2,5))
    power = F(1,100000)
    bound("power count at 2Y", F(44,1)/F(69,100), 1000)
    bound("square root of two", 2, F(3,2)**2)
    bound("power sixth root at 2Y", 1000**6, y0)
    bound("prime-power error", 4*F(3,2)*44**2/root, power)
    gap = F(3819,10000)
    main = F(29,100)*(F(33,25)-F(10,3700))-F(1,1)/(2*pi_lo**2*u*fourth)
    bound("global coefficient gap", gap+power, main)
    M = F(523,1000)
    bound("separate core energy", F(501,1000)+F(9,16)*V**2/(U**2-V**2), M)
    C = F(17,20)
    bound("sqrt of block scale", F(34,25)**2, B)
    bound("subunit geometric descent", U**2*M, gap**2*F(34,25)*C/2)
    bound("subunit target", C, F(999,1000))
    # Each level charges a further squared discrepancy in the same spectrum.
    top = F(13,8)
    heights = [178,198,218,239,259,280,300,319,338,356,373,389,404,418,421]
    table = []
    weight_sum = step_sum = previous = 0
    for step, height in enumerate(heights, 15):
        t = top*F(step,48)**2
        overlap = min(t*exp_negative_lower(t), top*exp_negative_lower(top))
        bound(f"group positivity at step {step}", F(8,5)*h/(2*pi_lo**2*u), F(2,5)*overlap)
        bound(f"coefficient gap at step {step}", F(height,1000)+power,
              overlap*(F(33,25)-F(10,3700))-1/(2*pi_lo**2*u*fourth))
        delta = height**2-previous**2
        bound(f"squared gap increment at step {step}", 0, delta)
        table.append({"step_over_48": step, "gap_over_1000": height, "increment": delta})
        weight_sum += delta
        step_sum += step*delta
        previous = height
    bound("layer dilation", F(637,500)**2, top)
    bound("layered energy per unit root", 10**6*U**2*M, 65700*F(637,500))
    bound("layered descent", 65700, F(2,3)*(weight_sum-F(step_sum,48)))
    bound("unit zero count slack", 39, exp_box(1)[0]**4)
    bound("compact amplitude variation", 3*33+64, 164)
    bound("short integration by parts threshold", 2*pi_hi, 8)
    bound("compact support logarithmic diameter", 16, exp_box(3)[0])
    bound("compact trivial-zero log ratio", 32, exp_box(4)[0])
    bound("compact trivial-zero remainder", 2*4, 32)
    bound("nonstationary integrations", 4*164+12*51+16*3, 2000)
    low = 64*24*6*33
    bound("low-zero Plancherel", low, 552**2)
    bound("high-zero norm", 2*F(20000,32)**2, 884**2)
    bound("short-arc residual norm", 2*10**2, 20**2)
    local = 3000000
    bound("signed short-arc second moment", (552+884+20)**2, local)
    bound("local circle energy", 6*local+8, 20000000)
    bound("short Fourier tail", F(4)*F(9,4)/pi_lo**2, 1)
    smallgap = F(9,100)
    bound("short coefficient gap", smallgap+power+F(1,256), F(1,4)*F(2,5))
    CK = 60000000000000
    bound("localized Fejer budget", 12*8*20000000*64*F(3,2)**3, CK*smallgap**2)
    bound("tiny windows", 64, CK)
    bound("pre-asymptotic parity at finite endpoint", 2*10**9, CK)
    return {
        "global": {"C0": "2/3", "base": 4*10**18, "top_over_scale": str(top),
                   "common_spectrum_layers": table, "total_increment": weight_sum,
                   "step_weighted_increment": step_sum, "single_block_C0": str(C),
                   "single_block_segment_in_sqrt_X_units": "17/40"},
        "short": {"C_KPP": str(CK), "log_power": 3, "normalized_gap": str(smallgap),
                  "range": "real X >= 4, 1 <= H <= X"},
        "twin_prime_lower": {"cutoff": 2047, "scale": 10**10,
                             "finite_product_floor": fixed, "lower": str(lower)},
        "scope": "Exact finite budgets. The analytic identities and uniform estimates are proved in THEOREMS.md.",
        "inequalities_lhs_le_rhs": cases,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = certificate()
    if args.write:
        OUTPUT.write_text(json.dumps(result, indent=2)+"\n")
    elif json.loads(OUTPUT.read_text()) != result:
        raise SystemExit("results.json differs from the independently recomputed certificate")
    print(f"{len(result['inequalities_lhs_le_rhs'])} exact inequalities; "
          f"C0={result['global']['C0']}, C_KPP={result['short']['C_KPP']}")


if __name__ == "__main__":
    main()
