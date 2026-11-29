# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.8.0"]
# ///
"""Finite identities, signed Vaughan packets and rigorous complex Bessel quadrature."""
import argparse
import hashlib
import json
import math
import os
import shutil
import sys
from fractions import Fraction
from pathlib import Path

try:
    from flint import acb, arb, ctx
except ModuleNotFoundError:
    if shutil.which("uv"):
        os.execvp("uv", ["uv", "run", "--no-project", "--script", __file__, *sys.argv[1:]])
    raise SystemExit("Install python-flint==0.8.0 or run this script with uv.")

HERE = Path(__file__).resolve().parent
GRID = 10**22


def arithmetic_sieve(limit):
    mu = [1] * (limit + 1)
    mu[0] = 0
    composite = bytearray(limit + 1)
    powers = []
    for p in range(2, limit + 1):
        if composite[p]:
            continue
        for a in range(p, limit + 1, p):
            composite[a] = 1
            mu[a] = -mu[a]
        for a in range(p*p, limit + 1, p*p):
            mu[a] = 0
        v = p
        while v <= limit:
            powers.append((v, p))
            v *= p
    return mu, sorted(powers)


def assert_equal(left, right):
    if left != right:
        raise ValueError(f"identity failed: {left} != {right}")


def exact_checks():
    mu, powers = arithmetic_sieve(256)
    counts = {"coprimality": 0, "multiplier": 0, "vaughan": 0, "completion": 0}
    digest = hashlib.sha256()
    for r in range(1, 49):
        divisors = [k for k in range(1, r+1) if r % k == 0]
        for h in range(-10, 11):
            for d in range(1, 9):
                for b in range(1, 18):
                    H = abs(h)*d*b
                    mask = sum(mu[k] for k in divisors if H % k == 0)
                    coprime = all(math.gcd(z, r) == 1 for z in (h, d, b))
                    assert_equal(mask, coprime)
                    assert_equal(mask, math.gcd(H, r) == 1)
                    digest.update(bytes([mask]))
                    counts["coprimality"] += 1
    for g in range(1, 14):
        for H in range(1, 28):
            for k in range(1, 32):
                m = g * (k // math.gcd(k, H))
                for u in range(1, 82):
                    assert_equal(u % g == 0 and (H*(u//g)) % k == 0, u % m == 0)
                    counts["multiplier"] += 1
    for m in range(1, 45):
        for a in range(1, 89):
            for v, p in powers:
                split = 0
                for c in range(1, math.gcd(m, a)+1):
                    if m % c or a % c or math.gcd(a//c, m) != 1:
                        continue
                    j = m//c
                    if v % j:
                        continue
                    while j % p == 0:
                        j //= p
                    assert_equal(j, 1)
                    split += mu[c]*mu[a//c]
                assert_equal(split, mu[a] if (a*v) % m == 0 else 0)
                digest.update(bytes([1+split]))
                counts["vaughan"] += 1

    # Reduce the literal completed sum in Z[x]/Phi_r(x). Only the partition
    # of unity for xi is used when taking one representative of each residue.
    cyclo = {}
    for r in range(1, 24):
        poly = [-1]+[0]*(r-1)+[1]
        for j in range(1, r):
            if r % j == 0:
                poly, rem = monic_div(poly, cyclo[j])
                if any(rem):
                    raise ValueError("inexact cyclotomic division")
        cyclo[r] = poly
        if r == 1:
            continue
        units = [(v,pow(v,-1,r)) for v in range(r) if math.gcd(v,r) == 1]
        for b, inv in units:
            for T in (-7, -1, 0, 1, 6, r):
                coeff = [0]*r
                for v, iv in units:
                    for s in range(r):
                        coeff[(s*(v-b)+T*iv) % r] += 1
                coeff[(T*inv) % r] -= r
                if any(monic_div(coeff,poly)[1]):
                    raise ValueError("Fourier completion failed")
                counts["completion"] += 1

    gamma = sigma = Fraction(1,256)
    delta0 = Fraction(1,32)
    v = Fraction(1,4)-delta0/2
    delta = v-gamma
    high = 1-delta/2+3*gamma/2+3*sigma
    low = 1-v/2+2*gamma+3*sigma
    assert_equal(high, low)
    assert_equal(1-high, Fraction(25,256))
    return {"counts": counts, "mask_and_allocation_sha256": digest.hexdigest(),
            "delta0": str(delta0), "delta": str(delta), "eta_g": str(gamma),
            "eta_s": str(sigma), "E": str(high), "kappa": str(1-high)}


def monic_div(poly, divisor):
    rem = poly.copy()
    n = len(divisor)-1
    quotient = [0]*max(0, len(rem)-n)
    for i in reversed(range(len(quotient))):
        q = rem[i+n]
        quotient[i] = q
        for j, d in enumerate(divisor):
            rem[i+j] -= q*d
    return quotient, rem[:n]


def int_root(value, power):
    lo, hi = 0, 1 << ((value.bit_length()+power-1)//power)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**power <= value:
            lo = mid
        else:
            hi = mid
    return hi if hi**power == value else lo


def vaughan_samples():
    samples = []
    for X in (512, 4096, 32768, 131072):
        N = X*X
        U = int_root(N**15, 64)
        mu, powers = arithmetic_sieve(2*X)
        coeff = [0.0]*(2*X+1)
        for v, p in powers:
            if not U < v <= 2*X//(U+1):
                continue
            lp = math.log(p)
            for a in range(max(U+1,(X+v-1)//v), 2*X//v+1):
                coeff[a*v] += mu[a]*lp
        for k in (1, 2, 6, 15):
            data = []
            for u in range(X+1, 2*X):
                if u % k == 0 and coeff[u]:
                    z = 2*u/X-3
                    weight = math.exp(1-1/(1-z*z))
                    data.append((math.log(u), weight*coeff[u]/u, abs(coeff[u])/u))
            envelope = math.fsum(abs(b) for _,b,_ in data)
            raw_envelope = math.fsum(b for _,_,b in data)
            for tau in (0, 3, 17):
                re = math.fsum(b*math.cos(tau*x) for x,b,_ in data)
                im = math.fsum(b*math.sin(tau*x) for x,b,_ in data)
                ratio = math.hypot(re,im)/envelope
                if not 0 <= ratio <= 1+1e-13:
                    raise ValueError("signed sum exceeds its weighted envelope")
                samples.append({"N":N, "X":X, "U_equals_V":U, "level":k, "tau":tau,
                                "nonzero":len(data), "real":re, "imag":im,
                                "weighted_L1":envelope, "unweighted_L1":raw_envelope,
                                "ratio_to_weighted_L1":ratio})
    return samples


def sample_cases():
    Z = 16
    cases = []
    for label, P in (("subcritical", arb(1)/2), ("angular_transition", Z/(2*arb.pi())),
                     ("unit_ratio", arb(Z)), ("large_ratio", arb(4*Z))):
        beta = 2*arb.pi()*P
        for fam in ("J", "K", "hol"):
            if fam == "hol":
                if label == "subcritical":
                    heights = [("near_saddle",15),("off",43)]
                elif label == "angular_transition":
                    heights = [("low",1),("transition_scale",5),("off",43)]
                else:
                    heights = [("low",1),("large_order",int(float(beta))//2*2+1)]
            else:
                rad = beta**2 + (Z**2 if fam == "K" else -Z**2)
                heights = [("bounded",arb(1))]
                if fam == "J" and label in ("subcritical","angular_transition"):
                    heights.extend([("transition_scale",arb(Z).sqrt()),("large",arb(20))])
                else:
                    center = rad.sqrt()/2
                    heights.extend([("center",center),("above",2*center)])
                    if label == "large_ratio":
                        heights.append(("sqrt_PZ",(P*Z).sqrt()))
            for where, height in heights:
                cases.append((label, P, Z, fam, where, height))
    return cases


def enclosure(ball):
    """Outward decimal endpoints, in units of 10^-22."""
    if not ball.is_finite():
        raise ArithmeticError("Arb did not return a finite enclosure")
    lo = (ball*GRID).lower().floor().unique_fmpz()
    hi = (ball*GRID).upper().ceil().unique_fmpz()
    if lo is None or hi is None or int(hi-lo) > 2:
        raise ArithmeticError(f"quadrature did not resolve decimal grid: {ball}")
    return [int(lo), int(hi)]


def bessel_sample(case, verify):
    label,P,Z,fam,where,height = case
    beta = 2*arb.pi()*P
    nu = acb(0,2*height)
    if fam != "hol":
        jfactor = arb.pi()/(acb(0,2)*(arb.pi()*height).sinh())
        kfactor = (4/arb.pi())*(arb.pi()*height).cosh()

    def integrand(y, analytic):
        if analytic and not y.real > 0:
            return acb("nan")
        x = Z*y
        z = 2*(y-1)
        weight = (3-3/(1-z*z)).exp()
        if fam == "J":
            value = (x.bessel_j(nu)-x.bessel_j(-nu))*jfactor
        elif fam == "K":
            value = x.bessel_k(nu)*kfactor
        else:
            value = x.bessel_j(height)
        return weight*(acb(0,-beta)*y).exp()*value

    # Drop two pieces where |z| >= 127/128. Their TOTAL length is <1.
    cut = arb(127)/128
    tol = arb(2)**(-108 if verify else -96)
    a, b = 1-cut/2, 1+cut/2
    integral = acb.integral(integrand, a, b, abs_tol=tol, rel_tol=tol)
    tail = (3-3/(1-cut**2)).exp()*4*arb(3*Z/2).exp()
    error = arb(0,tail.upper())
    integral += acb(error,error)
    re, im = enclosure(integral.real), enclosure(integral.imag)
    magnitude = abs(integral)
    abs_grid = enclosure(magnitude)
    abs_grid[0] = max(0, abs_grid[0])
    record = {"regime":label, "family":fam, "height_sample":where,
              "P":float(P), "Z":Z, "height":float(height),
              "real_grid":re, "imag_grid":im, "abs_grid":abs_grid,
              "abs":float(magnitude) if abs_grid[0] else None}
    if label in ("unit_ratio","large_ratio") and where == "center":
        slope = ((beta**2-Z**2) if fam == "J" else (beta**2+Z**2)).sqrt()
        v0 = (beta/Z).acosh() if fam == "J" else (beta/Z).asinh()
        lead = ((-arb.pi() if fam == "J" else arb(2))/slope
                *acb(0,-2*height*v0).exp())
        record["relative_error_of_leading_term"] = float(abs(integral-lead)/abs(lead))
        if label == "large_ratio" and not abs(integral-lead) < abs(lead)/8:
            raise ValueError("leading stationary-phase term disagrees with quadrature")
    return record


def compare(saved, computed):
    if isinstance(saved, dict):
        assert_equal(saved.keys(),computed.keys())
        for k in saved:
            compare(saved[k],computed[k])
    elif isinstance(saved, list):
        assert_equal(len(saved),len(computed))
        for a,b in zip(saved,computed):
            compare(a,b)
    elif isinstance(saved, float):
        if not math.isclose(saved,computed,rel_tol=4e-12,abs_tol=1e-14):
            raise ValueError(f"floating diagnostic differs: {saved}, {computed}")
    else:
        assert_equal(saved,computed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    verify = parser.parse_args().verify
    ctx.prec = 208 if verify else 176
    exact = exact_checks()
    samples = vaughan_samples()
    bessel = [bessel_sample(case,verify) for case in sample_cases()]
    large = [r for r in bessel if r["regime"] == "large_ratio"]
    for fam in ("J","K"):
        rows = {r["height_sample"]:r for r in large if r["family"] == fam}
        for name in ("bounded","sqrt_PZ","above"):
            if rows[name]["abs"] >= rows["center"]["abs"]/100:
                raise ValueError("large-ratio ridge comparison failed")
    output = {"exact":exact, "signed_vaughan":samples, "bessel_grid_unit":"1e-22",
              "bessel_weight":"exp(3-3/(1-4*(y-1)^2)), 1/2<y<3/2, dy",
              "bessel":bessel}
    path = HERE/"results.json"
    if verify:
        compare(json.loads(path.read_text()),output)
    else:
        path.write_text(json.dumps(output,indent=2,allow_nan=False)+"\n")
    if path.stat().st_size >= 300_000:
        raise ValueError("certificate size limit exceeded")
    print(f"{sum(exact['counts'].values())} exact tuples, {len(samples)} signed samples, "
          f"{len(bessel)} certified complex integrals, E={exact['E']}, {path.stat().st_size} bytes")


if __name__ == "__main__":
    main()
