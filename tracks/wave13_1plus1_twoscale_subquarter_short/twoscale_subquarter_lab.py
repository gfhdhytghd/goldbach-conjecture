#!/usr/bin/env python3
"""Exact exponent checks and floating-point zero-mode quadrature. Python standard library."""
import argparse
import cmath
from fractions import Fraction as Q
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
BENCHMARKS = (Q(13, 50), Q(7, 25), Q(7, 24), Q(3, 10))


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def schedule(theta):
    b = min(theta, Q(1, 2))
    a = min(theta - Q(1, 4), Q(1, 12))
    require(a > 0 and theta <= 1, "theta outside the theorem")
    y = Q(3, 4) + 3*a/2
    omega = a / 10**6
    lam = omega / 10000
    v = omega / 100
    g = lam / 8
    d = lam / 16
    eta = 4*lam
    kmin = omega - 2*lam
    tmax = 1-b+2*eta
    margins = {
        "central_height": y-Q(3, 4)-2*omega,
        "far_window": b-y/3-eta,
        "short_bulk_after_character_pairs": v/8-4*lam-g,
        "left_edge_after_both_zero_counts": kmin/2-2*v-4*lam-g,
        "montgomery_after_both_zero_counts": (y-Q(3, 4))/2-lam-2*v-4*lam-g,
        "deep_after_both_zero_counts": (y-tmax)/2-2*lam-2*v-4*lam-g,
        "small_conductor_count": lam/2-g-d,
        "large_conductor_count": g-d,
    }
    require(min(margins.values()) > 0, f"unpaid loss at theta={theta}")
    return dict(theta=theta, b=b, y=y, omega=omega, lam=lam, eta=eta, v=v,
                g=g, d=d, margins=margins)


def envelope(t, y, u):
    return 3*t*u/(1+u)-u-(t-1+y)/2


def exact_max_le(t, y, bound):
    """Compare the clamped maximum with a rational bound, even at an irrational optimizer."""
    if 3*t <= Q(6, 5)**2:
        return "left", envelope(t, y, Q(1, 5)) <= bound
    if 3*t >= Q(3, 2)**2:
        return "right", envelope(t, y, Q(1, 2)) <= bound
    lhs = 3*t+1-(t-1+y)/2-bound
    return "interior", lhs <= 0 or lhs**2 <= 12*t


def exponent_checks():
    counts = dict(left=0, interior=0, right=0)
    samples = 0
    for iy in range(33):
        y = Q(3, 4)+Q(iy, 128)
        for it in range(33):
            t = 1-y + Q(it, 32)*(2*y/3)
            margin = -(y-Q(3, 4))/2
            kind, ok = exact_max_le(t, y, margin)
            require(ok, "exact maximization failed")
            counts[kind] += 1
            for iu in range(17):
                u = Q(1, 5)+Q(iu, 16)*Q(3, 10)
                value = envelope(t, y, u)
                identity = -(u-Q(1, 2))**2-(Q(3, 4)-t)*(5*u-1)/2
                require((value-margin)*(1+u) == identity <= 0, "tangent identity")
                require(value <= margin, "negative uniform margin")
                samples += 1
    require(envelope(Q(3, 4), Q(3, 4), Q(1, 2)) == 0, "critical point")
    points = [*BENCHMARKS, Q(1, 4)+Q(1, 10**12), Q(1, 3), Q(1, 2), Q(1)]
    for theta in points:
        p = schedule(theta)
        t = 1-p["b"]+2*p["eta"]
        margin = -(p["y"]-Q(3, 4))/2
        require(exact_max_le(t+2*p["lam"], p["y"], margin)[1], "perturbed conductor bound")
        for end in (1-p["y"]+p["omega"]-2*p["lam"], t):
            k = end-1+p["y"]
            for u in (0, Q(1, 5)):
                e = (Q(201, 100)*(end+2*p["lam"])-1)*u-k/2
                require(e+2*p["v"]+4*p["lam"]+p["g"] < 0, "near-one endpoint")
    # A count X^(3/1000) taken outside the dyadic sum does not fit the left edge.
    example = schedule(BENCHMARKS[0])
    failed_budget = Q(3, 1000)-(example["omega"]-example["lam"])/2
    require(failed_budget > 0, "fixed-strip countercheck")
    return dict(samples=samples, exact_clamped_maxima=counts,
                checked_schedules=len(points), boundary_stress=schedule(points[4]),
                fixed_strip_unpaid_exponent=failed_budget)


def detector_checks():
    h, vc = Q(1, 400), Q(1, 100000)
    growth = Q(58, 1000)
    detect = Q(16, 100)*(vc/h-1)+Q(9, 100)+growth
    gram = Q(8, 100)*(2*vc/h-1)+Q(1, 100)+growth
    require(Q(445, 100)/20/4 + Q(2, 10**7) < growth, "hybrid growth")
    require(max(detect, gram) < Q(-1, 100), "Mellin contour")
    require(Q(32, 100)*10/9 < Q(36, 100), "row-count inflation")
    require(1-Q(41, 100)-Q(52, 100)*Q(21, 20) > Q(1, 25), "repelled long sum")
    require(3*365**2 < 400000 and 1-Q(3, 365) > Q(99, 100), "mixed coefficients")
    return dict(detector_shift_over_h=detect, gram_shift_over_h=gram,
                height_limit=Q(1, 4), central_strip=vc, density_slope=Q(41, 100),
                long_gap_slope=Q(52, 100))


# Bernoulli numbers B_2 through B_12. Euler--Maclaurin works here at the
# actual zero ordinates. No external zero table or stored quadrature input.
BERNOULLI = (1/6, -1/30, 1/42, -1/30, 5/66, -691/2730)


def zeta_critical(t):
    s = complex(0.5, t)
    n = max(100, math.ceil(2*t+20))
    val = sum(cmath.exp(-s*math.log(j)) for j in range(1, n))
    power = cmath.exp((1-s)*math.log(n))
    val += power/(s-1) + power/(2*n)
    rising = s
    for k, bernoulli in enumerate(BERNOULLI, 1):
        val += bernoulli/math.factorial(2*k)*rising*power/n**(2*k)
        rising *= (s+2*k-1)*(s+2*k)
    return val


def hardy(t):
    z = complex(0.25, t/2)
    w = z+8
    log_gamma = (w-0.5)*cmath.log(w)-w + math.log(2*math.pi)/2
    for k, bernoulli in enumerate(BERNOULLI, 1):
        log_gamma += bernoulli/(2*k*(2*k-1)*w**(2*k-1))
    log_gamma -= sum(cmath.log(z+j) for j in range(8))
    value = cmath.exp(1j*(log_gamma.imag-t*math.log(math.pi)/2))*zeta_critical(t)
    require(abs(value.imag) < 1e-8, "Hardy Z phase")
    return value.real


def zero_after(start):
    lo, vlo = start, hardy(start)
    for _ in range(120):
        hi = lo + 0.09
        vhi = hardy(hi)
        if vlo*vhi < 0 and min(abs(vlo), abs(vhi)) > 1e-6:
            break
        lo, vlo = hi, vhi
    else:
        raise ValueError("no sign bracket")
    bracket = [round(lo, 7), round(hi, 7)]
    for _ in range(33):
        mid = (lo+hi)/2
        if vlo*hardy(mid) < 0:
            hi = mid
        else:
            lo = mid
    zero = (lo+hi)/2
    require(abs(zeta_critical(zero)) < 1e-8, "zeta residual")
    return zero, bracket


def switch(z):
    if z <= 0:
        return 0.0
    if z >= 1:
        return 1.0
    a, b = math.exp(-1/z), math.exp(-1/(1-z))
    return a/(a+b)


def bump(s, wide=False):
    left, right = (1/8, 7/8) if wide else (1/4, 3/4)
    return switch(8*(s-left))*switch(8*(right-s))


def mode_integrals(f, g, m, nf):
    # s=x1/Y, r=(X-x2)/Y. Remove the unit-modulus global carrier.
    ratio, offset = 4, 2/4096
    sc = (ratio+offset)*f/(f+g)
    require(3/8 < sc < 5/8, "stationary point outside plateau")
    nu = -f/(2*math.pi*sc)
    left, right = 1.15*nu, 0.85*nu
    nodes = [(i+0.5)/m for i in range(m)]
    def short(s):
        return bump(s)*s**-0.5*cmath.exp(1j*f*math.log(s))
    def reflected(r):
        return bump(r, True)*(1-r/ratio)**-0.5*cmath.exp(1j*g*math.log1p(-r/ratio))
    F = [(s, short(s)/m) for s in nodes if bump(s)]
    G = [(r, reflected(r)/m) for r in nodes if bump(r, True)]
    path = [short(s)*reflected(s-offset)/m for s in nodes]
    physical = abs(sum(path))
    unsigned = sum(abs(a) for a in path)
    band = 0j
    for i in range(nf):
        v = left + (i+0.5)*(right-left)/nf
        z = 2j*math.pi*v
        a = sum(weight*cmath.exp(z*s) for s, weight in F)
        b = sum(weight*cmath.exp(-z*r) for r, weight in G)
        band += a*b*cmath.exp(-z*offset)
    band *= (right-left)/nf
    # The sharp-interval inverse transform provides an independent integration order.
    kernels = {}
    for j in range(-m, m+1):
        dist = j/m-offset
        sinc_arg = math.pi*(right-left)*dist
        sinc = math.sin(sinc_arg)/sinc_arg if sinc_arg else 1
        kernels[j] = (right-left)*sinc*cmath.exp(1j*math.pi*(right+left)*dist)
    inverse = sum(a*b*kernels[round((s-r)*m)] for s, a in F for r, b in G)
    return band, inverse, physical/unsigned, physical*math.sqrt(abs(nu)), nu


def oscillation_checks():
    rows = []
    for start in (14.0, 31.0, 63.0, 126.0):
        f, fb = zero_after(start)
        g, gb = zero_after(7*f-1)
        coarse = mode_integrals(f, g, 384, 192)
        fine = mode_integrals(f, g, 768, 384)
        band, inverse, fraction, scaled, nu = fine
        require(abs(band-inverse) < 5e-6, "frequency/kernel quadrature disagreement")
        require(abs(coarse[1]-inverse) < 1e-9, "inverse-kernel quadrature refinement")
        require(abs(coarse[2]-fraction) < 1e-9 and 0 < fraction < 1, "physical cancellation")
        rows.append(dict(short_zero=round(f, 8), long_zero=round(g, 8),
                         short_bracket=fb, long_bracket=gb, scaled_frequency=round(nu, 7),
                         stationary_convolution_over_unsigned=round(fraction, 7),
                         curvature_scaled_modulus=round(scaled, 7),
                         band_real=round(inverse.real, 7), band_imag=round(inverse.imag, 7)))
    return dict(X=16384, Y=4096, n=16386, real_parts="1/2", pairs=rows)


def encode(value):
    if isinstance(value, Q):
        return str(value)
    raise TypeError(type(value))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="recompute and compare the certificate")
    args = parser.parse_args()
    report = dict(benchmarks=[schedule(t) for t in BENCHMARKS], envelope=exponent_checks(),
                  central=detector_checks(), numerical_quadrature=oscillation_checks())
    content = json.dumps(report, indent=2, sort_keys=True, default=encode)+"\n"
    dest = HERE/"results.json"
    if args.verify:
        require(dest.read_text() == content, "results.json differs from recomputation")
        print("Verified rational envelope, schedules, detector checks and four zero-pair integrals.")
    else:
        dest.write_text(content)
        print("Wrote", dest)


if __name__ == "__main__":
    main()
