#!/usr/bin/env python3
"""Exact certificates for the AP6 analytic manuscript. Standard library only."""

import argparse
import json
from fractions import Fraction as F
from math import comb, gcd, isqrt
from pathlib import Path

OUTPUT = Path(__file__).with_name("results.json")
TICKS = 10**10


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def drift_certificate(n):
    """Outward bounds for H(v)=v*omega(v), and the signed derivative integral."""
    require(n > 0 and n % 2 == 0, "the endpoints 5/2 and 4 must be grid points")
    # Only indices n..5n are used. H=1 throughout [1,2].
    low = [TICKS] * (2*n+1)
    high = low.copy()
    for j in range(2*n, 5*n):
        low.append(low[j] + low[j-n] // (j-n+1))
        high.append(high[j] + ceil_div(high[j-n+1], j-n))

    def cell(j):
        return n*low[j] // (j+1), ceil_div(n*high[j+1], j)

    def point(j):
        return n*low[j] // j, ceil_div(n*high[j], j)

    integral_low = integral_high = 0
    for j in range(5*n//2, 4*n):
        current_low, current_high = cell(j)
        previous_low, previous_high = cell(j-n)
        diff_low = previous_low-current_high
        diff_high = previous_high-current_low
        # v(5-v) decreases on [5/2,4]. Choose its endpoint AFTER
        # determining the sign of each numerator, even across a zero.
        left = j*(5*n-j)
        right = (j+1)*(5*n-j-1)
        integral_low += 25*n*diff_low // (right if diff_low < 0 else left)
        integral_high += ceil_div(25*n*diff_high, left if diff_high < 0 else right)

    w4, w5 = point(4*n), point(5*n)
    derivative = (5*(w4[0]-w5[1])-integral_high,
                  5*(w4[1]-w5[0])-integral_low)
    require(derivative[0] > TICKS//200, "failed to separate the derivative from zero")
    return dict(steps_per_unit=n, step_updates=3*n, integral_cells=3*n//2,
                scale=TICKS, omega4_ticks=w4, omega5_ticks=w5,
                integral_ticks=(integral_low, integral_high), derivative_ticks=derivative)


def binomial_coefficient(order, active_mu, active_smooth):
    """Collect identical slots of length one; the log slot has to be active."""
    return sum((-1)**(j-1)*comb(order, j)*comb(j, active_mu)
               *comb(j-1, active_smooth-1) for j in range(1, order+1))


def exponent_rows(slots, upper, unit_gap, x_low, regime):
    """Worst (largest) grouped length; x=log_Y(qT), r=1-x for these witnesses."""
    demand = 2*slots*unit_gap
    data = []
    for k in range(1, slots):
        m, g = k*upper, k*unit_gap
        # At r=1-x the average of GM's second and third exponents
        # is independent of x. Its maximum also dominates each below.
        gm = max(4*g-F(2,5)*m, x_low+4*g-F(8,5)*m,
                 (1+8*g-2*m)/2)
        terms = {
            "mean_value": x_low+2*g-m,
            "halasz_montgomery_huxley": x_low+6*g-2*m,
            "guth_maynard": gm,
            "jutila_all_positive_integer_parameters": x_low,
        }
        require(8*g >= 2*m, "Jutila slope sign")
        if regime == "including_CGL_v2":
            # Each of these individual terms is present for every allowed
            # divisor. Grant CGL its estimate even outside the length hypothesis.
            terms["chen_gupta_li"] = max(x_low/2-m+4*g, x_low-F(8,5)*m+4*g)
        for name, bound in terms.items():
            require(bound >= demand, f"{regime}, {slots} slots, degree {k}, {name}")
        data.append(dict(units=k, max_length=m, gap=g, count_lower_bounds=terms))
    # Longer monomials: common count term 2G >= demand. For an arbitrary
    # amplifier of length m and gap G we have 2G >= m/2. This gives 7x/8 below.
    lam = upper/2-unit_gap
    require(4*unit_gap >= upper and lam < x_low/6, "amplifier or Weyl inequality")
    smooth = dict(weyl_margin=x_low/6-lam, fourth=x_low-4*lam,
                  amplified_fourth=7*x_low/8-4*lam, demand=demand)
    require(min(smooth["fourth"], smooth["amplified_fourth"]) > demand, "smooth test")
    return dict(regime=regime, slots=slots, upper_length_per_unit=upper,
                lower_conductor_exponent=x_low, gap_per_unit=unit_gap,
                demand=demand, degree_below_diagonal=data, smooth=smooth)


def sharp_profile():
    u, m = F(1,8), F(7,8)
    rows = {}
    for kind, x, g in (("published", F(15,16), F(1,32)),
                       ("including_CGL_v2", F(49,52), F(7,208))):
        other = (x-2*m+42*g if kind == "published" else x/2-m+28*g)
        require(x-m+14*g == other == 16*g, "seven-unit switch")
        # The extra two CGL terms at q1=q are smaller than the first
        # nondiagonal term throughout 0 < a <= 1/10 (in fact x<=1 suffices).
        require(F(7,5)-x >= m-x/2 and F(7,4)-x-(1-x)/3 >= m-x/2,
                "CGL secondary terms")
        rows[kind] = dict(a_switch=1-x, twice_a_switch=2*(1-x),
                          equalities=(x-m+14*g, other),
                          witness=exponent_rows(8,u,g,x,kind))
    return rows


def jutila_parameter(x, m, gap, demand):
    """Solve two strict linear inequalities for a common positive integer h."""
    lower, upper = 1, None
    for coefficient, bound in ((x+4*gap-2*m, demand), (8*gap-2*m, demand-x)):
        if coefficient == 0:
            if bound <= 0:
                return None
        elif coefficient > 0:
            ratio = bound/coefficient
            limit = ceil_div(ratio.numerator, ratio.denominator)-1
            upper = limit if upper is None else min(upper,limit)
        else:
            ratio = bound/coefficient
            lower = max(lower, ratio.numerator//ratio.denominator+1)
    return lower if upper is None or lower <= upper else None


def classify_box(a, r, factors, cgl_divisors=()):
    """Exact pointwise decision for the separable full-height tests in §§4–6.

    Each active slot is (length exponent, gap, is_smooth). All scalars are
    Fractions. A returned method refers to its own centered row / count bound.
    """
    require(0<a<=F(1,10) and 0<=r<=a, "outside the track's height range")
    require(factors and sum(u for u,_,_ in factors)==1, "lengths must sum to one")
    require(all(u>0 and g>=0 for u,g,_ in factors), "omit unit slots")
    require(all(0<=d<=r for d in cgl_divisors), "invalid divisor exponent")
    x = 1-a
    demand = 2*sum(g for _,g,_ in factors)
    free = sorted((u for u,_,ok in factors if ok),reverse=True)
    if free and 1-free[0] < (1+a)/2:
        return "one smooth variable"
    if len(free)>=2 and 1-free[0]-free[1] < (1+a)/4-7*r/128:
        return "two smooth variables"
    lam = max((u/2-g for u,g,ok in factors if ok),default=F(0))
    if free and lam>x/6:
        return "Weyl supremum"
    if demand>x:
        return "sample space"
    if demand==0:
        return "all-zero gap: logarithmic boundary"
    if any(g==0 for _,g,_ in factors):
        return "power of a zero-gap slot"

    # Distinct slots with the same two exponent coordinates give the same
    # powers here. The smooth-slot list above still retains multiplicities.
    atoms = sorted({(u,g) for u,g,_ in factors})
    spectral = 7*r/64

    def test(m, gap):
        if free and x+2*gap-m+max(0,2*m-x/2+spectral)-4*lam < demand:
            return "amplified fourth moment"
        if 2*gap >= demand and (not free or x/2+m+2*gap-4*lam >= demand):
            return None
        if m and 2*gap < demand:
            if x+2*gap-m < demand:
                return "hybrid mean value"
            if x+6*gap-2*m < demand:
                return "Halasz-Montgomery-Huxley"
            if max(r+2*gap,r+4*gap-2*m/5,x+4*gap-8*m/5) < demand:
                return "Guth-Maynard"
            if jutila_parameter(x,m,gap,demand) is not None:
                return "Jutila"
            if 3*m>=2*x and any(max((x+r-d)/2-m+4*gap,
                    x+d/3-2*m+4*gap, x-8*m/5+4*gap)<demand for d in cgl_divisors):
                return "CGL v2"
        return False

    # Increasing atom indices enumerate every multiset once. An explicit
    # stack also handles profiles that need a high power of a short factor.
    pending = [(0,F(0),F(0))]
    while pending:
        start,m,gap = pending.pop()
        outcome = test(m,gap)
        if outcome is None:
            continue
        if outcome:
            return outcome
        for i in range(start,len(atoms)):
            u,g = atoms[i]
            pending.append((i,m+u,gap+g))
    return "no strict count saving"


def factorization_checks():
    half_left = [(F(499,2000),F(1,15),True)]*2
    half_right = [(F(501,2000),F(1,15),True)]*2
    eighth = F(1,8),F(27,800),True
    small = [eighth]*3
    large = [eighth]*3 + [(eighth[0],eighth[1],False)]*2
    trials = 0
    for a in (F(1,18),F(1,20),F(1,25),F(1,100)):
        for left,right in ((half_left,half_right),(small,large)):
            def opaque(side):
                return [(sum(u for u,_,_ in side),sum(g for _,g,_ in side),False)]
            for first in (left,opaque(left)):
                for second in (right,opaque(right)):
                    require(classify_box(a,a,first+second,(0,a))=="no strict count saving",
                            "general classifier contradicts a slab certificate")
                    trials += 1
    # Exhaust the two neighboring sides of the switch at adversarial heights.
    for regime,a,g in (("published",F(1,16),F(1,32)),
                       ("preprint",F(3,52),F(7,208))):
        slots = [(F(1,8),g,i<6) for i in range(8)]
        for shift in (F(-1,10000),F(0),F(1,10000)):
            aa = a+shift
            method = classify_box(aa,aa,slots,() if regime=="published" else (0,aa))
            require((method=="no strict count saving")==(shift<=0),"sharp switch")
            trials += 1
    base = [(F(1,8),F(27,800),i<6) for i in range(8)]
    for replacement, expected in ((F(0),"power of a zero-gap slot"),
                                  (F(1,100),"strict")):
        changed = [(F(1,8),replacement,True)]+base[1:]
        method = classify_box(F(1,20),F(1,20),changed,(0,F(1,20)))
        require(method==expected or (expected=="strict" and method!="no strict count saving"),
                "unequal-gap test")
        trials += 1
    return dict(pointwise_cross_checks=trials, collector="all integer monomials and all Jutila parameters")


def divisors_mobius(n):
    mu = [0]*(n+1)
    mu[1] = 1
    for d in range(1,n+1):
        for multiple in range(2*d,n+1,d):
            mu[multiple] -= mu[d]
    return mu


def convolution(f, g):
    n = len(f)-1
    product = [0]*(n+1)
    for d, coefficient in enumerate(f[1:],1):
        if coefficient:
            for m in range(1,n//d+1):
                product[d*m] += coefficient*g[m]
    return product


def finite_identity(n=256):
    """Evaluate every prime-log coordinate separately (no floating-point logs)."""
    primes = [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
    moduli = (1,2,3,6,12,30,35)
    mu = divisors_mobius(n)
    checked = 0
    for order in (3,4):
        z = next(i for i in range(1,n+1) if i**order >= n)
        for q in moduli:
            units = [int(i>0 and gcd(i,q)==1) for i in range(n+1)]
            short = [c*units[i] if i<=z else 0 for i,c in enumerate(mu)]
            pair = convolution(short,units)
            term = short.copy()
            coefficient = [0]*(n+1)
            for j in range(1,order+1):
                scale = (-1)**(j-1)*comb(order,j)
                coefficient = [a+scale*b for a,b in zip(coefficient,term)]
                if j<order:
                    term = convolution(term,pair)
            for p in primes:
                valuation = [0]*(n+1)
                power_coeff = [0]*(n+1)
                pk = p
                while pk<=n:
                    power_coeff[pk] = units[pk]
                    for t in range(pk,n+1,pk):
                        valuation[t] += units[t]
                    pk *= p
                require(convolution(coefficient,valuation)==power_coeff,
                        f"masked identity q={q}, k={order}, log coordinate p={p}")
                checked += n
    return dict(max_input=n, orders=[3,4], moduli=moduli,
                prime_coordinates=len(primes), coefficient_equalities=checked)


def build():
    x = F(17,18)
    four = exponent_rows(4,F(251,1000),F(1,15),x,"including_CGL_v2")
    eight = exponent_rows(8,F(1251,10000),F(27,800),x,"including_CGL_v2")
    profiles = {}
    for order in (3,4):
        coeff = {f"mu{b}_smooth{c}": binomial_coefficient(order,b,c)
                 for b,c in ((0,2),(0,3),(2,3),(2,2))}
        require(coeff["mu0_smooth2"]==-1 and coeff["mu0_smooth3"]==1
                and coeff["mu2_smooth3"]!=0, "nonvanishing HB box")
        profiles[str(order)] = coeff
    a=F(1,20)
    boundaries = {}
    for label, y in (("published",F(21,40)),("Li_v8",F(13,25))):
        boundaries[label]=dict(long_exponent=y, inherited_strict_infimum=y/9,
                               unproved_candidate=2*a*y)
    return dict(goldbach=boundaries, full_improvement_proved=False,
                raw_constant_center_impossible=True,
                drift=[drift_certificate(512),drift_certificate(1024)],
                masked_prime_log_identity=finite_identity(),
                collected_HB_coefficients=profiles,
                four_slot_slab=four, eight_slot_slab=eight, equal_eight=sharp_profile(), full_height_classifier=factorization_checks(),
                target_at_a_one_twentieth=dict(
                    type_I_cofactor=(1+a)/2,
                    HWW_leading_cofactor=F(1,4)-39*a/128,
                    HWW_power_saving_cofactor=F(1,4)+25*a/128,
                    PY_threshold_equal_gaps=(1-a)/2,
                    PY_count_minus_demand_at_5_over_12=F(1,6)-a,
                    PY_sixth=F(4,3)*(1-a), PY_eighth=F(5,3)*(1-a)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify",action="store_true",help="check every certificate and compare results.json")
    mode.add_argument("--write",action="store_true",help="recompute and write results.json")
    mode.add_argument("--box",type=Path,metavar="JSON",help="decide the pointwise family tests for a rational box")
    args = parser.parse_args()
    if args.box is not None:
        spec = json.loads(args.box.read_text(encoding="utf-8"),parse_float=F)
        factors = [(F(z["length"]), F(z["gap"]), z["kind"]=="smooth") for z in spec["factors"]]
        for z in spec["factors"]:
            require(z["kind"] in ("smooth","mobius","prime","opaque"), "unknown slot kind")
        print(classify_box(F(spec["a"]),F(spec["r"]),factors,tuple(map(F,spec.get("divisors",[])))))
        return

    encoded = json.dumps(build(),default=str,sort_keys=True,indent=2,ensure_ascii=False)+"\n"
    if args.write:
        OUTPUT.write_text(encoded,encoding="utf-8")
    else:
        require(OUTPUT.read_text(encoding="utf-8")==encoded, "results.json differs")
        print("Verified signed density enclosures, masked HB identities, both continuous length slabs,")
        print("all monomial degrees, and both sharp positive-gap eight-slot switches.")

if __name__=="__main__":
    main()
