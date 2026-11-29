#!/usr/bin/env python3
"""Track J. Rebuild with python3 -B push_chen.py. --check compares the JSON.
--search screens the cutoffs at the inherited minimum log N of 50000.
"""
import argparse
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "wave2_explicit_grh_bounds"))
from explicit_bounds import (I, Dec, COST, SMALL, F_integral, c_integral, epsilon,
                             f_lower, finite_errors, gamma_exp, level, penalty,
                             pre_sieve_power, require)

OUTPUT = Path(__file__).with_name("results.json")
# BJS, arXiv:2207.09452v6, Table 1. Rows used in the scan.
ROWS = ((100000, 106, 107), (10000, 106, 108), (2000, 109, 110),
        (1000, 113, 114), (900, 114, 115), (800, 115, 116),
        (700, 116, 117), (600, 118, 119), (500, 121, 122),
        (400, 125, 126), (300, 133, 134), (200, 153, 154),
        (180, 161, 162), (160, 172, 173), (140, 189, 190),
        (120, 218, 219), (100, 276, 277), (95, 302, 302),
        (90, 336, 337), (85, 386, 386), (80, 461, 461),
        (78, 504, 504), (76, 559, 559), (74, 631, 630))
L0, ELL, K, ORDER = 50000, 22, 9, 36
A, B, THETA, D = Q(93,1000), Q(1,3), Q(2411,5000), Q(101,50000)


def table_row(ell):
    e = epsilon(ell)
    row = next(row for row in ROWS if (row[0] * e).hi < 1)
    return e, row


def medium_logs(a, b, theta, d):
    a, b, t, d = map(I, (a, b, theta, d))
    v = t-3*a
    require((v-a).lo > 0 and (b-v).lo > 0, "interior split at s=3")
    p, q = 7*a/(2*t), 2*a/(t-a)
    return ((I("0.5")-p+q+3*d/8)*(v/a).log()
            - p*((t-a)/(t-v)).log() + q*((t-2*a)/(t-a-v)).log()
            + (a/t+d)*(b/v).log() + a/t*((t-v)/(t-b)).log())/2


def rational_volume(a, b, n=64, r=8):
    """Outer midpoint in t, upper composite trapezoid for the logarithm in y."""
    h = 1-2*b-a
    mass = Q(0)
    for i in range(n):
        t = a+(2*i+1)*h/(2*n)
        q = 1-2*b-t
        trap = sum((1 if j in (0,r) else 2)*q/(b+Q(j,r)*q) for j in range(r+1))/(2*r)
        mass += trap / (t*(1-t))
    return h*mass/n + 5000*h**3/(24*n*n)


def original_family():
    """Relax only the truncation gate in H2. Keep its linear sieve envelopes."""
    lam, ell, kappa, a, b = I("11.1"), 25, Q(13,4), Q(1,10), Q(1,3)
    power = pre_sieve_power(lam, ell, kappa)
    _, th = level(lam, ell, kappa, 9)
    d = penalty(ell)
    require(3 < power.lo <= power.hi < 5 and th.lo > Dec(".46")
            and (th-I(b)-I(a)).lo > 0, "original-domain gates")
    lower = f_lower(th/I(a)) - d
    medium = (F_integral(I(a),I(b),th)+d*I(b/a).log())/2
    switch = COST/2*I(a)*(1/th+d/I(b))*(c_integral(a,b)+SMALL)
    loss = finite_errors(lam,I(a),9)+120*((3-power)*lam).exp()
    j = lower-medium-switch-loss
    require(j.lo > Dec(".00019"), "unmodified sieve functions at 11.1")
    return {"loglog":"11.1","ell":ell,"kappa":str(kappa),"K":9,"a":str(a),"b":str(b),
            "P":power.bounds(),"theta":th.bounds(),"R":loss.bounds(),"margin":j.bounds()}


def certify():
    L = I(L0)
    lam = L.log()
    e, (den,c1,c2) = table_row(ELL)
    S = I(ELL).log()+I(".27")+1/I(2*ELL**2)
    sm = Q(3363,1000)
    eps_bar = I("0.00006545")
    require(S.hi < I(sm).lo and e.hi < eps_bar.lo and (eps_bar*den).hi < 1
            and (c2*eps_bar/I("3.5")).hi < I(D).lo, "mass and strict BJS table penalty")
    # Rosser--Schoenfeld (3.17) gives a finite upper certificate for the Mertens constant.
    primes = [n for n in range(2,10001) if all(n%p for p in range(2,math.isqrt(n)+1))]
    log_x = I(10000).log()
    mertens = sum((1/I(p) for p in primes), I(0))-log_x.log()+1/(2*log_x**2)
    require(mertens.hi < Dec(".27"), "Mertens constant")
    eta = I(".00001")
    require((1+I("1.5")/(L/3)).hi < Dec("1.001"), "upper prime count")
    require((I("1.001")*(1+eta)*(1+I("1e-28"))).hi < Dec("1.0012"),
            "enlarged switching volume")
    require((14*(1+eta).log()/L).hi < Dec("3e-9"), "rectangle endpoint")
    require((I(B-A)/(1+eta).log() + 1/L).hi < 200000, "number of rectangles")
    require(((4*I(A)*L+6)/(24*(I(A)*L/2).exp())).hi < Dec("1e-30"),
            "partial summation at the lower endpoint")
    require(8*10**8+240 < 10**9, "raw distribution constants")
    require(gamma_exp().lo > Dec("1.75") and gamma_exp().hi < 2, "Euler normalization")
    gate = Q((2*L0)**9) * sm**(2*ORDER) / math.factorial(ORDER)**2
    ratio = Q(2**9)*sm**4 / ((ORDER+1)*(ORDER+2))**2
    require(gate < 1 and ratio < 1, "uniform dyadic exponent 9/2")
    level0 = I("0.5")-(ORDER*ELL+K*lam)/L
    require(level0.lo > I(THETA).hi and (2*ELL+K*I(2).log()).hi < ((I("0.5")-I(THETA))*L).lo,
            "initial level and dyadic level growth")
    # At the left edge of a block the log(L) term also varies inside the block:
    # the continuous slack (1/2-theta)*L - K log L is increasing throughout.
    require((I("0.5")-I(THETA)-K/L).lo > 0, "within-block level")
    require(THETA >= Q(9,2)*A and THETA-B >= A and (THETA-A)/A < 5
            and 1 <= THETA/B <= 2, "sieve domains")
    require((I(2)/3*I("-2.5").exp()).hi < Dec("0.0625") and I(-1).exp().hi < Dec(".375"),
            "BJS h(s) on lower and medium ranges")
    # The unshifted Wave-2 ceiling rule also attains the floor, at kappa=16/5.
    kap, split = I(Q(16,5)), I(55000)
    require((kap*lam).lo > 34 and (kap*split.log()).hi < 36
            and (kap*I(2).log()).lo > 2, "unshifted order dominates dyadic order")
    require(((I("0.5")-I(THETA))*split-(K+kap*ELL)*split.log()-2*ELL).lo > 0
            and (I("0.5")-I(THETA)-(K+kap*ELL)/split).lo > 0,
            "unshifted ceiling modulus budget past 55000")
    lower = I("3.5").log()/I("4.5")-I(D)/16
    medium = medium_logs(A, B, THETA, D)
    cu = rational_volume(A,B)
    c = c_integral(A,B,1024)
    require(c.hi < I(cu).lo, "independent log-midpoint check")
    switch = I("0.5006")*I(A)*(1/I(THETA)+I(D)/I(B))*(I(cu)+I("1e-8"))
    trunc = 120/(L*L.sqrt())  # 120 L^(3-P) with P=9/2
    ordinary = 200/L**2
    exp_error = 10**9*(6*lam-I(A)*L/8).exp()
    large_moduli = 10**9/L**(K-6)
    remainder = trunc+ordinary+exp_error+large_moduli+I("1e-24")
    require(exp_error.hi < Dec("1e-200") and (I(A)*L/8).lo > 6, "exponential tail")
    require((16*L**4*(-I(A)*L).exp()).hi < 200, "unit, squares and small complementary primes")
    net = lower-medium-switch-remainder
    require(remainder.hi < Dec(".000019") and net.lo > Dec(".00014"), "strict Chen margin")
    rows = {}
    for ell in range(14,25):
        eps, row = table_row(ell)
        rows[str(ell)] = {"epsilon":eps.bounds(12), "inverse_epsilon_row":row[0],
                          "C1":row[1], "C2":row[2]}
    return {"hypothesis":"Dirichlet GRH including RH; Track H explicit distribution estimates",
            "log_N_min":L0, "loglog_N_min":lam.bounds(15), "rounded_loglog":"10.82",
            "scope":"attains the inherited domain floor L>=50000; no global optimality claim",
            "parameters":{"P":"9/2", "m":"36 + 2 floor(log_2(L/50000))",
                          "kappa_effective":"2/log(2)",
                          "unshifted_alternative":{"kappa":"16/5","m":"2 ceil(kappa log(L)/2)",
                                                  "crude_power":pre_sieve_power(lam,ELL,Q(16,5)).bounds()}, "K":K,"ell":ELL,"a":str(A),"b":str(B),
                          "theta":str(THETA),"rho":"1/2","penalty_upper":str(D)},
            "table_1":rows, "strict_epsilon_input":"0.00006545",
            "mertens_constant_upper":mertens.bounds()[1], "small_mass":S.bounds(), "dyadic_gate_squared":I(gate).bounds(),
            "dyadic_step_squared":I(ratio).bounds(), "available_theta":level0.bounds(),
            "switch_integral_independent":c.bounds(), "switch_rational_upper":I(cu).bounds(),
            "lower_sieve":lower.bounds(), "medium_cost_upper_expression":medium.bounds(),
            "switch_cost_upper_expression":switch.bounds(), "errors":{
                "truncation":trunc.bounds(14), "reserve":ordinary.bounds(14),
                "large_moduli":large_moduli.bounds(14), "exponential_upper":"1e-200",
                "total":remainder.bounds(14)}, "margin":net.bounds(12),
            "original_envelopes_witness":original_family(),
            "old_threshold_covered":lam.hi < Dec("11.177135")}


def screen():
    """Floating-point discovery only. Scan several b as well as the truncation/level choices."""
    import numpy as np
    aa = np.linspace(.090, .105, 61)
    mid = (np.arange(160)+.5)/160
    best = (-math.inf,)
    for b in (1/3, .334, .34, .35, .36):
        ts = aa[:,None]+(b-aa[:,None])*mid
        tt = aa[:,None]+(1-2*b-aa[:,None])*mid
        c = (1-2*b-aa)*np.mean(np.log((1-tt-b)/b)/tt/(1-tt), axis=1)
        for ell in range(14,28):
            ep, row = table_row(ell)
            d = max(row[1:])*float(ep.hi)/3.5
            s0 = math.log(ell)+.27+1/(2*ell**2)
            for order in range(30,41,2):
                for period in (1.5, 2., 2.5):
                    # Dyadic-style geometric blocks with general growth period.
                    if period**3*s0**2 >= (order+1)*(order+2):
                        continue
                    p = min(-math.log(s0**order/math.factorial(order))/math.log(period*L0),
                            math.log((order+1)*(order+2)/s0**2)/math.log(period))
                    for k in (9., 9.25, 9.5, 10.):
                        th = .5-(order*ell+k*math.log(L0))/L0
                        s = (th-ts)/aa[:,None]
                        x = np.maximum(0,s-3)
                        f = (1+x*x/(2*(2+x)))/s
                        med = (b-aa)*np.mean((f+np.where(s>=3,3*d/8,d))/ts,axis=1)/2
                        sw = .5006*aa*(1/th+d/b)*(c+1e-8)
                        j = (math.log(3.5)/4.5-d/16-med-sw-120*L0**(3-p)-1e9*L0**(6-k))
                        j = np.where((th>=4.5*aa)&(th-b>=aa)&(th/aa-1<5), j, -np.inf)
                        i = int(np.argmax(j))
                        best = max(best,(float(j[i]),float(aa[i]),b,ell,order,period,k,p))
    print(json.dumps(dict(zip(("approx_margin","a","b","ell","m0","period","K","P"),best)),indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.search:
        screen()
    else:
        result = certify()
        require(result["old_threshold_covered"], "old threshold")
        data = json.dumps(result, indent=2, allow_nan=False)+"\n"
        if args.check:
            require(OUTPUT.read_bytes() == data.encode("utf-8"), "stored results differ")
        else:
            OUTPUT.write_bytes(data.encode("utf-8"))
        print("Verified log N >= 50000; margin in", result["margin"])
