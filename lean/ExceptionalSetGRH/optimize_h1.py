#!/usr/bin/env python3
"""Track K: floating-point parameter discovery and an independent Fraction certificate."""
import argparse
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

YSTAR = 4 * 10**18
RESULTS = Path(__file__).with_name("results.json")
PILO, PIHI = F(314159, 100000), F(314160, 100000)


def mass(a, b, r):
    return b - a + 2 * r / 3


def overlap(rho, a, b, r):
    distance = max(abs(rho**2 - a - b), abs(1 - a - b))
    length = b-a+r
    if distance > length:
        return 0
    return (length-distance-max(0,r-distance)**3/(3*r**2)
            +(max(0,r-length+distance)**3+max(0,r-length-distance)**3)/(6*r**2))


@lru_cache(maxsize=8000)
def quick_moments(rho, a, r, sigma, shift, cshift, pshift):
    """Screen Mellin moments by a mesh. Certification uses exact antiderivatives."""
    import numpy as np
    b = (1+rho*rho)/2-a+shift
    x0, x1 = a-r, b+r
    c, pivot = [(a+b)/2 + s*(x1-x0) for s in [cshift, pshift]]
    if not (1/128 <= x0 <= a <= b <= x1 <= 1 and x0 < c < x1 and 0 < pivot < 1):
        raise ValueError("parameters outside support")
    corners = np.asarray(sorted([x0, a, c, b, x1]))
    widths = np.diff(corners)[:, None] / CELLS
    z = corners[:-1, None] + widths * np.arange(CELLS + 1)
    w = np.clip(np.minimum((z-x0)/r, (x1-z)/r), 0, 1)
    v = np.maximum(z/c,c/z)
    k = math.floor(2*sigma-1)
    t = 2*sigma-1-k
    upper = v**k*(1+t*(v-1))
    lower = v**k/(1-t+t/v)
    u = np.maximum(upper[:, :-1],upper[:, 1:])
    low = np.minimum(lower[:, :-1],lower[:, 1:])
    z0,z1,w0,w1 = z[:, :-1],z[:, 1:],w[:, :-1],w[:, 1:]
    area = widths*(w0*w0+w0*w1+w1*w1)/3
    centre = (z[:, :1]+z[:, -1:])/2
    derivative = ((centre < a) | (centre > b))/r
    slope = np.where(centre < c, 1-sigma, sigma)
    i1 = np.sum(u*derivative**2*widths*(z0*z0+z0*z1+z1*z1)/3-low*area*slope**2)
    wc = min(1,(c-x0)/r,(x1-c)/r)
    return b, c, pivot, np.sum(u*area), i1-(2*sigma-1)*c*wc**2, np.sum(
        u*area*np.maximum((z0-pivot)**2,(z1-pivot)**2))


CELLS = 128


@lru_cache(None)
def quick_zeta(sigma):
    n, t = 16, sigma-1
    return (sum(math.log(j)*j**(-sigma) for j in range(2,n+1))
            + n**(-t)*(math.log(n)/t+1/t**2)) / (
                sum(j**(-sigma) for j in range(1,n+1))+(n+1)**(-t)/t)


def estimate(rho, a, r, h, sigma, shift, cshift, pshift, width):
    try:
        b, _, pivot, i0, i1, i2 = quick_moments(rho,a,r,sigma,shift,cshift,pshift)
    except ValueError:
        return math.inf
    hm = h-1/(2*10**9)
    deriv, phase = math.sqrt(i1/i0), 2*math.pi*math.sqrt(i2/i0)
    q_outer = math.sqrt(2/math.sqrt(3)*deriv*phase)
    q_core = math.hypot(deriv*h, phase*width)
    conductor = max(1, q_outer*(1+max(2*math.pi*pivot/phase,(sigma+1)/deriv)),
                    q_core+math.hypot(2*math.pi*pivot*width,(sigma+1)*h))
    base = .25+(quick_zeta(sigma)+.012-.918+math.log(conductor)/2)/42.83
    delta = 1/85.66
    pz = math.pi*base**2+4*base*delta+4*delta**2
    ps = 4*i0/math.pi
    rem = .38/44721*max(1/(math.pi*width), (b-a+r)/h)
    u = math.sqrt(ps*pz*q_outer)+rem+1e-6
    uc = math.sqrt(ps*pz*q_core)+1e-6
    if uc>=u or q_outer/deriv>1:
        return math.inf
    mw = mass(a,b,r)
    h2 = mw*(.5+max(0,(3+math.log(h))/42))
    norm = mw+1e-6+h2*uc**2/(u*u-uc**2)
    t = 60*YSTAR**(-5/16)
    g = 1.316*(overlap(rho,a,b,r)*(1-t/hm**.75)
              -2*h**.25*t/(width*math.pi**2))-4*43**2/(2e9)
    return norm*u*u/(g*g*(1-rho)) if g>0 else math.inf


def search():
    """Explore nine parameters on three increasingly fine coordinate grids."""
    best = (math.inf, ())
    starts = [[.8,.22,.13,.04,1.5,0,.02,0,.1], [.73,.24,.18,.06,1.35,0,0,0,.08],
              [.85,.29,.19,.05,1.65,0,0,0,.12]]
    bounds = [(0.55,.96),(.10,.49),(.03,.45),(.002,.095), (1.2,2),
              (-.08,.08),(-.25,.25),(-.2,.2),(.002,.25)]
    for point in starts:
        for steps in [[.02,.02,.02,.01,.05,.01,.02,.02,.02],
                      [.005,.005,.005,.0025,.025,.005,.005,.005,.005],
                      [.0025,.0025,.0025,.001,.01,.0025,.0025,.0025,.001]]:
            for _ in range(12):
                last = point[:]
                for i, (step, (lo,hi)) in enumerate(zip(steps,bounds)):
                    def score(t):
                        trial = point[:]
                        trial[i] = t
                        return estimate(*trial)
                    candidates = [point[i]]+[round(j*step,6) for j in range(
                        math.ceil(lo/step-1e-8),math.floor(hi/step+1e-8)+1)]
                    point[i] = min(candidates, key=score)
                if last == point:
                    break
        best = min(best,(estimate(*point), tuple(point)))
    print("Exploratory geometry, (bound, (rho, a, r, h, sigma, shift, cshift, pshift, width))")
    print(best)


# All arithmetic below is rational, including the enclosures for the elementary functions.
Y = F(YSTAR)
LLO = F(4283,100)
LHI = F(43)
ROOT_Y = 2*10**9
SCALE = 10**7
RHO, A, R, H, WIDTH = map(F, ["0.825", "0.3875", "0.3225", "0.01", "0.016"])
C_SHIFT, P_SHIFT = map(F, ["0.045", "-0.0775"])
SIGMA = F(3, 2)


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def ceil_to(x, scale=SCALE):
    return F(math.ceil(x*scale), scale)


def root_box(x, n, scale=SCALE):
    x = F(x)
    radicand = math.floor(x * scale**n)
    lo, hi = 0, 1 << ((radicand.bit_length()+n-1)//n)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n <= radicand:
            lo = mid
        else:
            hi = mid
    if hi**n <= radicand:
        lo = hi
    left, right = F(lo, scale), F(lo+1, scale)
    require(left**n <= x < right**n, "rational root enclosure")
    return left, right


def log_unit(x, terms=12):
    t = (x-1)/(x+1)
    require(0 <= t <= F(1,3), "log series range")
    partial = 2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    return partial, partial+2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


@lru_cache(None)
def log_box(x):
    x = F(x)
    require(x >= 1, "log argument")
    k = 0
    while x >= 2:
        k += 1
        x /= 2
    unit, two = log_unit(x), log_unit(F(2))
    endpoints = [k*two[i]+unit[i] for i in (0, 1)]
    return F(math.floor(endpoints[0]*10**10), 10**10), ceil_to(endpoints[1], 10**10)


def exp_upper(x, terms=16):
    return (sum(x**j/math.factorial(j) for j in range(terms))
            + x**terms/math.factorial(terms)/(1-x/(terms+1)))


def atan_sum(t, n):
    return sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(n))


def pi_certificate():
    x, y = F(1,5), F(1,239)
    return 16*atan_sum(x,8)-4*atan_sum(y,3), 16*atan_sum(x,9)-4*atan_sum(y,2)


def poly_mul(p, q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def upper_integral(lo, hi, polynomial, shift):
    out = F(0)
    for j, coeff in enumerate(polynomial):
        n = shift+j+1
        if n:
            value = (hi**n-lo**n)/n
        else:
            value = log_box(hi/lo)[coeff >= 0]
        out += coeff*value
    return out


def exact_moments(a, b, r, c, pivot):
    """Integrate three squared affine amplitudes on each side of the Mellin centre."""
    x0, x1 = a-r, b+r
    corners = sorted(set([x0, a, c, b, x1]))
    totals = [F(0)]*3
    for lo,hi in zip(corners, corners[1:]):
        pos = (lo+hi)/2
        intercept, slope = ((-x0/r, 1/r) if pos<a else
                            (x1/r, -1/r) if pos>b else (F(1),F(0)))
        left = hi <= c
        degree, factor = (-2,c*c) if left else (2,1/(c*c))
        v_slope = 1-SIGMA if left else SIGMA
        weight = [intercept,slope]
        derivative = [v_slope*intercept,(v_slope+1)*slope]
        for i,p in enumerate([weight, derivative, poly_mul(weight,[-pivot,1])]):
            totals[i] += factor*upper_integral(lo,hi,poly_mul(p,p),degree)
    return totals


def zeta_certificate():
    upper = sum(log_box(n)[1]/(n*root_box(n,2)[0]) for n in range(2,17))
    upper += F(1,4)*(2*log_box(16)[1]+4)
    lower = sum(1/(n*root_box(n,2)[1]) for n in range(1,17))+2/root_box(17,2)[1]
    return upper/lower


def singular_certificate():
    primes = [p for p in range(2,128) if all(p%d for d in range(2,math.isqrt(p)+1))]
    factors = []
    for p in primes:
        power = p/root_box(p,4)[0]
        divides = (1+(power-1)/p)/root_box(p,16)[0]
        coprime = 0 if p==2 else 1+(power+1)/(p*(p-2))
        factors.append(ceil_to(max(divides,coprime),100000))
    lower = 2*math.prod(1-F(1,(p-1)**2) for p in primes[1:])*(1-F(1,252))
    return lower, F(9,4)*math.prod(factors)


def ratio_derivative_witness(a, b, r, rho):
    """Lower bounds for the derivative test on [2/3,rho] at this fixed window."""
    knots = [(a-r, 1), (a, -1), (b, -1), (b+r, 1)]
    pairs = [(u+v, i*j) for u, i in knots for v, j in knots]

    def endpoint_sum(left, right, exponent, lower):
        total = F(0)
        for knot, sign in pairs:
            endpoint = left if (sign > 0) == lower else right
            total += sign * max(0, endpoint**2-knot)**exponent
        return total

    start, count = F(2, 3), 8
    step = (rho-start)/count
    margins = []
    for j in range(count):
        left, right = start+j*step, start+(j+1)*step
        derivative = endpoint_sum(left, right, 2, True)/(2*r**2)
        height = endpoint_sum(left, right, 3, False)/(6*r**2)
        require(derivative > 0, "fixed-window overlap derivative")
        margins.append(4*left*(1-right)*derivative-height)
    require(start**2 <= (a-r)+a and rho < F(12,13), "single-knot range")
    require(min(margins) > F(1,16), "continuous fixed-window ratio")
    return min(margins)


def certificate():
    b = (1+RHO**2)/2-A
    x0, x1 = A-R, b+R
    c, pivot = [(A+b)/2 + s*(x1-x0) for s in [C_SHIFT,P_SHIFT]]
    # The Lean file has these same four integration pieces.
    require(0 < x0 < A < c < b < x1 < 1 and x0 >= F(1,128), "weight geometry")
    m, ell = mass(A,b,R), overlap(RHO,A,b,R)
    raw_i0, raw_i1, raw_i2 = exact_moments(A, b, R, c, pivot)
    i0, i1, i2 = (ceil_to(value) for value in (raw_i0, raw_i1, raw_i2))
    deriv = root_box(i1/i0,2)[1]
    phase = root_box(4*PIHI**2*i2/i0,2)[1]
    q = root_box(F(2)*deriv*phase/root_box(3,2)[0],2)[1]
    qc = root_box((deriv*H)**2+(phase*WIDTH)**2,2)[1]
    conductor = max(1, q*(1+max((SIGMA+1)/deriv,2*PIHI*pivot/phase)),
                    qc+(SIGMA+1)*H+2*PIHI*pivot*WIDTH)
    raw_j = zeta_certificate()
    j = ceil_to(raw_j)
    base = F(1,4)+(j+F(3,256)-F(918,1000)+log_box(conductor)[1]/2)/LLO
    delta = 1/(2*LLO)
    ps, pz = 4*i0/PILO, PIHI*base**2+4*base*delta+4*delta**2
    e_core = F(1,10**6)
    e_outer = e_core+F(38,100*44721)*max(1/(PILO*WIDTH),(b-A+R)/H)
    u = ceil_to(root_box(ps*pz*q,2)[1]+e_outer)
    uc = ceil_to(root_box(ps*pz*qc,2)[1]+e_core)
    hmin = H-F(1,ROOT_Y)
    moment = 60*root_box(Y**(-5),16,10**13)[1]
    tail = ceil_to(moment/root_box(hmin,4)[0]**3)
    arc = ceil_to(2*moment*root_box(H,4)[1]/(PILO**2*WIDTH))
    sing = F(1316,1000)
    d = 4*LHI**2/ROOT_Y
    low = sing*(ell*(1-tail)-arc)
    gap = F(math.floor((low-d)*SCALE),SCALE)
    norm = ceil_to(m+e_core+m/2*uc**2/(u**2-uc**2))
    block = ceil_to(u**2*norm/gap**2)
    global_bound = ceil_to(block/(1-RHO),1000)
    singular_low, singular_moment = singular_certificate()
    ratio_margin = ratio_derivative_witness(A, b, R, RHO)
    pi_l,pi_u = pi_certificate()
    raw_sampling = 2/PILO*(raw_i0 + max(raw_i1/deriv**2, 4*PIHI**2*raw_i2/phase**2))
    raw_base = base - (j - raw_j)/LLO
    raw_density = PIHI*raw_base**2 + 4*raw_base*delta + 4*delta**2
    z = root_box(Y**(-5), 16, 10**13)[1]
    raw_tail = singular_moment*z/root_box(hmin, 4)[0]**3
    raw_arc = 2*singular_moment*z*root_box(H, 4)[1]/(PILO**2*WIDTH)
    computed = [
        (ratio_margin > F(1,16), "unique optimal continuous ratio for this fixed window"),
        (0 <= raw_sampling <= ps and 0 <= raw_density <= pz
         and 4*(raw_sampling*raw_density)**4*(deriv*phase)**2 <= 3*(ps*pz*q)**4
         and (raw_sampling*raw_density)**2*((deriv*H)**2+(phase*WIDTH)**2) <= (ps*pz*qc)**2,
         "unrounded Poisson and lattice expressions"),
        (raw_tail <= tail and raw_arc <= arc, "unrounded Rankin and Fourier extension expressions"),
        (PILO < pi_l < pi_u < PIHI, "Machin enclosure"),
        (LLO < 2*log_box(2)[0]+18*log_box(10)[0] and
         2*log_box(2)[1]+18*log_box(10)[1] < LHI, "cutoff logarithm"),
        (log_box(2*PILO)[0]/2 > F(918,1000), "log(2 pi)"),
        (exp_upper(F(11,15)) < F(9,4) and exp_upper(F(29,20)) < F(9,2)
         and exp_upper(F(3))*H < 1, "exponential majorants"),
        (singular_low > sing and singular_moment < 60, "singular Euler products"),
        (F(4,3)**16 < 128 and 3**4 < 127 and F(33,32)*F(128,126)<F(11,10)
         and 32**4 < 128**3, "large primes in Rankin moment"),
        (F(231,100)*F(152,100)*F(9,2)<16 and
         (F(6,5)**4>=2 and F(142,100)**2>=2 and F(132,100)**4>=3
          and F(174,100)**2>=3) and F(5,2)**2 < 3*F(29,20)**2,
         "squarefree convolution absolute moment"),
        (log_box(2)[1]/2+log_box(3)[1]/6+F(5,24)*(log_box(3)[1]+1) < 1,
         "squarefree logarithmic moment"),
        (32**4 <= H*ROOT_Y-1 and 2*H*WIDTH<1 and 0<hmin,
         "squarefree sum range, disjoint arcs and floor"),
        (q <= deriv and q < phase*ROOT_Y, "primitive ellipse vector has 1 <= q <= sqrt(Y)"),
        ((32+4*LHI**2)/(ROOT_Y*LLO) < e_core and
         LHI**2/(4*PILO*ROOT_Y)<e_core and 44721**2<=ROOT_Y
         and F(4,1)/(LLO*log_box(2)[0]) < F(38,100)**2, "finite residuals"),
        (SIGMA**(-1)+(SIGMA-1)**(-1)+log_box(19)[1]/2 < LLO/4
         and (2*SIGMA-1)/256<=F(3,256), "conductor one pole"),
        (LHI/log_box(2)[0]<1000 and 1000**6<=YSTAR, "proper prime powers"),
        (0 < gap and d+gap <= low and 0<uc<u and 0 < tail < 1 and 0<ell,
         "positive Fourier gap and two energy budgets"),
        (global_bound < 5, "sharpened constant"),
    ]
    for condition,label in computed:
        require(condition,label)
    def decimal_upper(x, places):
        scale = 10**places
        numerator = math.ceil(x*scale)
        return f"{numerator//scale}.{numerator%scale:0{places}d}"

    def record(**v):
        return {k:str(x) for k,x in v.items()}
    return {
        "hypotheses":["Dirichlet GRH including RH","published Goldbach verification through 4*10^18"],
        "X_min":4, "verified_through":YSTAR, "C0":str(global_bound),
        "C0_decimal":decimal_upper(global_bound, 3), "integer_C0":math.ceil(global_bound),
        "wave2_C0":2183995,
        "parameters":record(rho=RHO,alpha=1/RHO**2,a=A,b=b,r=R,h=H,width=WIDTH,
                            sigma=SIGMA,c=c,phase_pivot=pivot),
        "certified":record(mass=m,overlap=ell,I0=i0,I1=i1,I2=i2,derivative=deriv,
            phase=phase,J=j,conductor=conductor,Ps=ps,Pz=pz,Q=q,Qcore=qc,
            U=u,Ucore=uc,M=norm,singular_lower=sing,rankin_upper=60,
            relative_tail=tail,arc_loss=arc,D=d,main_lower=low,g=gap,Cseg=block),
        "elementary":record(pi_lower=PILO, pi_upper=PIHI, log_cutoff_lower=LLO,
            log_cutoff_upper=LHI, log_conductor_upper=log_box(conductor)[1],
            half_log_2pi_lower=F(918,1000), exp_11_over_15_upper=F(9,4),
            exp_29_over_20_upper=F(9,2), exp_3_upper=100,
            exp_neg_log_cutoff_over_2=F(1,ROOT_Y),
            exp_neg_5log_cutoff_over_16_upper=z),
        "checks":[label for _,label in computed],
        "arithmetic":"Exact fractions for the certificate and its decimal display. Only the optional search uses floating point.",
        "optimality":{
            "fixed_window":"The unique minimizer over continuous segment ratios for this window and the unrounded bound is alpha=1600/1089.",
            "derivative_cells":8, "minimum_cell_margin":str(ratio_margin),
            "joint_parameters":"Certified witness. Global minimality over windows and analytic estimates is not established."
        }
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--search", action="store_true",help="explore parameter grids using NumPy")
    mode.add_argument("--check",action="store_true",help="recompute without writing")
    args = parser.parse_args()
    if args.search:
        search()
        return
    result = certificate()
    payload = json.dumps(result,indent=2)+"\n"
    if args.check:
        require(RESULTS.read_text() == payload,"stored results.json differs")
    else:
        RESULTS.write_text(payload)
    print(f"Verified C0 = {result['C0']} ({result['C0_decimal']}).")


if __name__ == "__main__":
    main()
