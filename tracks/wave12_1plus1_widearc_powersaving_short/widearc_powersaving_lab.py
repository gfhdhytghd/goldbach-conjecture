#!/usr/bin/env python3
"""Recompute the AF3 rational certificates and finite prime-frequency experiments."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import cos, fsum, gcd, isqrt, log, pi, sin
from pathlib import Path

RESULTS = Path(__file__).with_name("results.json")
ZERO, ONE = F(0), F(1)
THIRDS = F(1, 3)
CAP = F(1, 24000)
EXAMPLE_LAMBDA = F(1, 10**7)


def floor_power(x, a, b):
    target = x**a
    low, high = 0, 1
    while high**b <= target:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**b <= target:
            low = mid
        else:
            high = mid
    return low


def primes_to(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes(len(range(p*p, n+1, p)))
    return [p for p in range(2, n+1) if flags[p]]


def full_schedule(theta):
    # Maximize d under A*w+B*g+C*d <= k by exact vertex enumeration.
    faces = [(4, 5, 0, 1), (10, 5, 0, 2), (-1, 2, 0, 0),
             (0, -1, 1, 0), (-1, 1, 1, theta-1),
             (0, -1, 0, 0), (0, 0, -1, 0)]

    def det(m):
        a,b,c = m
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))

    vertices = []
    for rows in combinations(faces, 3):
        matrix = [row[:3] for row in rows]
        denom = det(matrix)
        if not denom:
            continue
        v = tuple(F(det([tuple(row[3] if i == j else row[i] for i in range(3))
                              for row in rows]), denom) for j in range(3))
        if all(a*v[0]+b*v[1]+c*v[2] <= k for a,b,c,k in faces):
            vertices.append(v)
    optimum = min(2*(5*theta-4)/25, (4*theta-3)/13)
    assert max((v[2] for v in vertices), default=ZERO) == max(ZERO, optimum)
    if optimum <= 0:
        return {"positive_feasible": False}
    g = F(199,200)*optimum
    w = 1-theta+2*g
    rate = F(99,100)*optimum
    assert 4*w+5*g < 1 and 5*w+F(5,2)*g < 1 and 2*g <= w
    assert rate < min(g, w-g-1+theta)
    return {"positive_feasible": True, "supremum": optimum, "rate": rate,
            "active_vertex": max(vertices, key=lambda v: v[2]), "B": 1/w, "f": g/w,
            "main_progression_exponent": g, "minor_count_exponent": 1-w+g,
            "gcd_progression_exponent": w/2}


def native_schedule(theta):
    if theta <= THIRDS:
        return {"positive_feasible": False}
    # Eliminate the three constraints d < g, d < lambda/2-g, d < s-g.
    # The remaining upper bounds are lambda <= CAP and s < theta-1/3.
    supremum = min((theta-THIRDS)/2, CAP/4)
    rate = F(99, 100)*supremum
    g = (rate+supremum)/2
    lam, slack = 4*g, 2*g
    sigma = THIRDS+slack
    qexp = F(13, 40)
    tau = 1-qexp
    w = F(1, 6)
    assert 0 < lam <= CAP and rate < min(g, lam/2-g, slack-g)
    assert 0 < slack == lam/2 and sigma < theta and sigma-qexp > lam
    assert w < qexp and w-lam-F(1, 300) > F(3, 20)
    assert tau+F(1, 50) < F(7, 10)
    assert 4*w+5*g < 1 and 5*w+F(5, 2)*g < 1
    assert F(1, 5000)-4*lam > F(1, 40000) > lam/8
    return {"positive_feasible": True, "y": ONE, "s": slack, "h_exponent": sigma,
            "Q0_exponent": qexp, "tau_s": tau, "T_exponent": F(7, 10),
            "lambda": lam, "central_B": 1/w, "central_f": g/w,
            "balanced_conductor_exponent": g, "supremum": supremum, "rate": rate}


def elementary_schedule(theta):
    if theta <= F(1, 2):
        return {"positive_feasible": False}
    supremum = min((theta-F(1, 2))/2, CAP/2)
    rate = F(99, 100)*supremum
    g = (rate+supremum)/2
    lam = 2*g
    sigma = F(1, 2)+lam
    assert sigma < theta and lam < CAP and F(13, 40) < sigma-lam
    assert min(g, lam-g) > rate and F(1, 40000) > lam/4
    return {"positive_feasible": True, "y": ONE, "lambda": lam, "central_f": 6*g,
            "tau_s": F(27, 40), "h_exponent": sigma, "balanced_conductor_exponent": g,
            "supremum": supremum, "rate": rate}


def width_sensitivity(theta):
    rows = []
    for b in (F(13, 40), F(1, 2), F(59, 100), F(3, 5)):
        for method in ("Mikawa", "Vaughan"):
            cubic = method == "Mikawa"
            base = THIRDS if cubic else F(1, 2)
            modulus_factor = 4 if cubic else 2
            supremum = min((theta-base)/2, (theta-b)/modulus_factor, CAP/modulus_factor)
            if supremum <= 0:
                rows.append({"Q0_exponent": b, "method": method, "positive_feasible": False})
                continue
            g = F(199, 200)*supremum
            lam = modulus_factor*g
            lower = max(base+2*g, b+modulus_factor*g)
            upper = min(theta, F(7, 10))
            assert lower < upper
            sigma = (lower+upper)/2
            energy = min(sigma-base, lam/(2 if cubic else 1),
                         (sigma-b)/(2 if cubic else 1))
            assert energy >= 2*g and lam < CAP
            rows.append({"Q0_exponent": b, "method": method, "positive_feasible": True,
                         "h_exponent": sigma, "supremum": supremum})
    return rows


def two_scale_geometry(theta):
    # Project y > 17/30, theta > y/3 to the theta axis.
    low, high = F(17, 30), min(ONE, 3*theta)
    assert (high > low) == (theta > F(17, 90))
    if low >= high:
        return {"interior": False}
    y = (low+high)/2
    t = (1-y+F(13, 30))/2
    assert 1-y < t < F(13, 30) and y/3 < theta
    return {"interior": True, "y_witness": y, "central_t_witness": t,
            "outer_long_height_lower": 1-theta, "scope": "scale inequalities only"}


def zero_certificates():
    u = F(1,1000)
    e = F(1,1000)
    q = (3+e)*(3-4*u)/(4*(1-4*u)*(1-2*u))
    t = (3+e)/(2*(1-4*u))
    kq = F(15,8)*(1+e)/(1-6*u)
    kt = F(3,4)*(1+e)/(1-6*u)
    assert q < F(230,100) and t < F(152,100)
    assert kq < F(190,100) and kt < F(77,100)
    slopes = []
    for z in (ZERO,F(3,11),F(1,2)):
        val = min(F(3,2)-3*z/4, F(3,4)+2*z)+F(3,4)+3*z/8
        slopes.append([z,val])
    assert max(v for _,v in slopes) == F(189,88)
    near = F(201,100)*(F(7,10)+2*CAP)
    bulk = F(5,2)*(F(7,10)+2*CAP)
    eta = F(1,1000000)
    assert near < F(141,100) and bulk < F(176,100)
    assert (2-near)*u/2-12*eta > F(1,5000)
    assert F(1,32)-2*near*u-12*eta > F(1,50)
    pencil = []
    for ht in (F(1,4), F(1,3), F(2,5), F(13,30)):
        a = F(21,5)*EXAMPLE_LAMBDA+F(229,100)*ht
        k = F(19,10)*EXAMPLE_LAMBDA+F(77,100)*ht
        assert a < 1
        pencil.append({"t": ht, "decoupled": (1-2*ht)/(2*ht),
                       "combined": 1+(1-a)/k})
    return {"near_density_Q_T": [q,t], "DH_Q_T": [kq,kt], "envelope": slopes,
            "linear_prefactor_examples": pencil, "native_count_slopes": [near,bulk],
            "Mellin_bulk_margin_before_moduli": (2-near)*u/2-12*eta}


def farey_geometry():
    pairs, test_points, boundaries, minor_witnesses = 0, 0, 0, 0
    for Q in range(3,36):
        farey = sorted({F(a,q) for q in range(1,Q+1) for a in range(q+1)})
        limit = (Q-1)//2
        centers = [r for r in farey[:-1] if r.denominator <= limit]
        for r,s in combinations(centers,2):
            dist = min(s-r,1-s+r)
            assert dist > F(1,Q*r.denominator)+F(1,Q*s.denominator)
            pairs += 1
        for l,r in zip(farey,farey[1:]):
            # Endpoints plus their q-weighted meeting point cover the whole gap.
            assert r-l == F(1,l.denominator*r.denominator)
            mid = F(l.numerator+r.numerator,l.denominator+r.denominator)
            assert l.denominator+r.denominator > Q
            assert mid-l <= F(1,l.denominator*Q) and r-mid <= F(1,r.denominator*Q)
            boundaries += 1
        arcs = intervals(limit, F(1, Q))
        for a in range(149):
            alpha = F(a, 149)
            hits = [r.denominator for r in farey
                    if abs(alpha-r) <= F(1, Q*r.denominator)]
            assert hits
            in_major = any(left <= alpha <= right for left, right in arcs)
            assert in_major == (min(hits) <= limit)
            if not in_major:
                assert all(limit < q <= Q for q in hits)
                minor_witnesses += 1
            test_points += 1
    return {"strict_circular_pairs":pairs,"neighbor_intervals":boundaries,
            "tested_rational_points":test_points,"minor_points_with_reduced_witness":minor_witnesses}


def intervals(P, width):
    arcs = []
    for q in range(1,P+1):
        for a in range(q):
            if gcd(a,q) == 1:
                c, rad = F(a,q), width/q
                for k in (-1,0,1):
                    left,right = max(ZERO,c+k-rad),min(ONE,c+k+rad)
                    if left < right:
                        arcs.append((left,right))
    arcs.sort()
    assert all(a[1] < b[0] for a,b in zip(arcs,arcs[1:]))
    return arcs


def subtract(bands, arcs):
    parts = list(bands)
    for left,right in arcs:
        pieces = []
        for a,b in parts:
            if right <= a or left >= b:
                pieces.append((a,b))
            else:
                if a < left:
                    pieces.append((a,left))
                if right < b:
                    pieces.append((right,b))
        parts = pieces
    return parts


def prime_integrals(Y,H,P,Q):
    primes = [p for p in primes_to(2*Y) if p > Y]
    weights = [log(p) for p in primes]
    corr = [0.]*(Y+1)
    for j,p in enumerate(primes):
        corr[0] += weights[j]**2
        for i in range(j):
            corr[p-primes[i]] += weights[j]*weights[i]
    nonzero = [(k,corr[k]/(pi*k)) for k in range(1,Y+1) if corr[k]]
    def integral(parts):
        return fsum(float(b-a)*corr[0]+fsum(c*(sin(2*pi*k*float(b))-sin(2*pi*k*float(a)))
                    for k,c in nonzero) for a,b in parts)
    def direct(t):
        return (fsum(v*cos(2*pi*p*t) for p,v in zip(primes,weights))**2+
                fsum(v*sin(2*pi*p*t) for p,v in zip(primes,weights))**2)
    narrow,wide = intervals(P,F(P,Y)),intervals(P,F(1,Q))
    assert F(P,Y) < F(1,Q) and 2*P < Q
    T0 = floor_power(Y,1,3)
    rows = []
    for label,frac in (("2P/Y",F(2*P,Y)),("T0/Y",F(T0,Y)),("2/Q0",F(2,Q))):
        rad = F(1,2*H)
        band = [(max(ZERO,frac+k-rad),min(ONE,frac+k+rad)) for k in (-1,0,1)
                if max(ZERO,frac+k-rad) < min(ONE,frac+k+rad)]
        nc,wc = subtract(band,narrow),subtract(band,wide)
        all_i,n_i,w_i = integral(band),integral(nc),integral(wc)
        assert -1e-7 <= w_i <= n_i+1e-7 and n_i <= all_i+1e-7
        if not rows:
            # Independent midpoint quadrature at an actual prime Fourier sum.
            samples=1200
            check=fsum(float(b-a)/samples*fsum(direct(float(a)+(j+.5)*float(b-a)/samples)
                        for j in range(samples)) for a,b in band)
            assert abs(check-all_i) < .0005*max(1.,all_i)
        rows.append({"center":label,"alpha":frac,
                     "in_narrow_major":any(a<=frac<=b for a,b in narrow),
                     "in_wide_major":any(a<=frac<=b for a,b in wide),
                     "uncut":round(all_i,7),"narrow_clipped":round(n_i,7),"wide_clipped":round(w_i,7)})
    return {"Y":Y,"H":H,"P":P,"Q0":Q,"T0":T0,"prime_count":len(primes),"windows":rows}


def finite_sliding():
    # The DFT of the physical moving sum has the exact box multiplier.
    checks = 0
    for size in (64, 96):
        primes = primes_to(size//2)
        for h in (4, 8, 12):
            for alpha in (F(1, 7), F(3, 11)):
                def phase(t):
                    return complex(cos(2*pi*t), sin(2*pi*t))
                weights = {p: log(p)*phase(float(alpha*p)) for p in primes}
                window = [sum(z for p,z in weights.items() if p <= t < p+h)
                          for t in range(size)]
                energy = fsum(abs(z)**2 for z in window)
                local_mass, spectral_energy = [], []
                for k in range(size):
                    transform = sum(z*phase(k*p/size) for p,z in weights.items())
                    box = sum(phase(k*j/size) for j in range(h))
                    slide = sum(z*phase(k*t/size) for t,z in enumerate(window))
                    assert abs(slide-transform*box) <= 1e-8*max(1, abs(slide))
                    spectral_energy.append(abs(transform*box)**2/size)
                    if 2*h*min(k,size-k) <= size:
                        local_mass.append(abs(transform)**2/size)
                assert abs(fsum(spectral_energy)-energy) < 1e-9*max(1,energy)
                assert (h/4)**2*fsum(local_mass) <= 2*energy
                checks += 1
    return {"complex_modulated_windows": checks, "grid_sizes": [64, 96]}


def covers():
    checks, proper, represented = 0, 0, 0
    ps=set(primes_to(2201))
    for x in (49,103,506,2017):
        for h in (1,11,37,103):
            rows=range(x+1,x+h+1)
            for r in (5,12,24,40,105,120,840):
                star=1
                for p in ps:
                    if p>=5 and r%p==0:
                        star*=p
                assert r<=24*star
                periods={star}|{d for d in range(1,r+1) if r%d==0 and d>isqrt(r)}
                counts={d: (x+h)//d-x//d for d in periods}
                assert sum(any(n%d==0 for d in periods) for n in rows)<=sum(counts.values())
                for d,count in counts.items():
                    assert count==sum(n%d==0 for n in rows)<=h//d+1
                    proper+=int(d>h and count==1)
                checks+=1
            for n in rows:
                if n>=4 and not n%2:
                    assert any(p<=n and n-p in ps for p in ps)
                    represented+=1
    return {"local_covers":checks,"period_above_H_with_one_hit":proper,"two_prime_target_checks":represented}


def certificate():
    benchmarks = [F(17,90),F(19,100),F(1,5),F(7,24),THIRDS,THIRDS+EXAMPLE_LAMBDA,F(17,50),
                  F(2,5),F(1,2),F(1,2)+EXAMPLE_LAMBDA,F(17,30),F(3,4),F(4,5),F(5,6),F(9,10),F(29,30),ONE]
    y,theta=F(341,600),F(19,100)
    assert F(17,30)<y<3*theta and 1-y<F(13,30)<1-theta
    return {"schema":2,"arcs":farey_geometry(),"sliding_Parseval":finite_sliding(),"progressions":covers(),"density":zero_certificates(),
            "parameters":[{"theta":t,"full":full_schedule(t),"native_wide":native_schedule(t),
                           "native_elementary":elementary_schedule(t), "widths":width_sensitivity(t),
                           "two_scale_geometry":two_scale_geometry(t)}
                          for t in benchmarks],
            "two_scale_test":{"theta":theta,"y":y,"central_height_lower":1-y,
                              "outer_long_height_lower":1-theta,"power_saving_established":False},
            "frequency_experiments":[prime_integrals(1024,32,3,37),prime_integrals(2048,24,4,83),
                                     prime_integrals(4096,64,5,67)],
            "integral_method":"Analytic integration of the finite autocorrelation; per-center values, seven decimal places."}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    serialized=json.dumps(certificate(),indent=2,sort_keys=True,default=str,ensure_ascii=True)+"\n"
    if args.verify:
        if RESULTS.read_bytes()!=serialized.encode():
            raise SystemExit("Certificate differs from results.json")
        print("AF3 rational schedules, circular arcs, prime integrals and local progressions verified.")
    else:
        RESULTS.write_text(serialized,encoding="utf-8")
        print(f"Wrote {RESULTS.name}")


if __name__=="__main__":
    main()
