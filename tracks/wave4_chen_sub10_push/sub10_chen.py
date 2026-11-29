#!/usr/bin/env python3
"""Rebuild the Track S witness. --check compares the stored JSON byte for byte.
--search is numerical discovery only and uses NumPy. Certification uses the
standard library, exact fractions and outward decimal intervals.
"""
import argparse
import json
import math
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction as Q
from pathlib import Path

getcontext().prec = 65
OUTPUT = Path(__file__).with_name("results.json")

# BJS Table 1 (denominator, C1, C2), strongest row first.
ROWS = ((100000,106,107),(10000,106,108),(2000,109,110),(1000,113,114),
        (900,114,115),(800,115,116),(700,116,117),(600,118,119),
        (500,121,122),(400,125,126),(300,133,134),(200,153,154))
# Integral of (8/25-16r/225)(28r^2/125-32r^3/375) on [0,1].
CORRECTION = (Q(8,25)*(Q(28,375)-Q(8,375))
              - Q(16,225)*(Q(7,125)-Q(32,1875)))


def require(test, name):
    if not test:
        raise ArithmeticError(name)


class I:
    """Closed intervals. Decimal arithmetic uses nearest rounding, then one ulp outwards."""
    __slots__ = ("lo", "hi")

    def __init__(self, x, hi=None):
        if isinstance(x, I):
            self.lo, self.hi = x.lo, x.hi
        elif isinstance(x, Q):
            v = Decimal(x.numerator)/Decimal(x.denominator)
            self.lo, self.hi = v.next_minus(), v.next_plus()
        else:
            if isinstance(x, float) or isinstance(hi, float):
                raise TypeError("certificates require exact input")
            self.lo, self.hi = Decimal(x), Decimal(x if hi is None else hi)
        require(self.lo <= self.hi, "nonempty interval")

    @classmethod
    def out(cls, a, b):
        return cls(a.next_minus(), b.next_plus())

    def __add__(self, x):
        x = I(x)
        return I.out(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, x):
        return self + (-I(x))

    def __rsub__(self, x):
        return I(x) + (-self)

    def __mul__(self, x):
        x = I(x)
        ends = [a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I.out(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = I(x)
        require(x.hi < 0 or x.lo > 0, "division through zero")
        return self * I.out(1/x.hi, 1/x.lo)

    def __rtruediv__(self, x):
        return I(x)/self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        if not n:
            return I(1)
        v = self**(n//2)
        return v*v if n%2 == 0 else v*v*self

    def log(self):
        require(self.lo > 0, "log domain")
        return I.out(self.lo.ln(), self.hi.ln())

    def exp(self):
        return I.out(self.lo.exp(), self.hi.exp())

    def bounds(self, digits=15):
        u = Decimal(1).scaleb(-digits)
        return [str(self.lo.quantize(u,rounding=ROUND_FLOOR)),
                str(self.hi.quantize(u,rounding=ROUND_CEILING))]


def primes_to(x):
    return [n for n in range(2,x+1) if all(n%p for p in range(2,math.isqrt(n)+1))]


def epsilon(ell, hybrid=True):
    e = I(Q(str(ell)))
    if hybrid:
        # The two endpoints and the Stieltjes integral have known signs up to e^40.
        surplus = I("1.95")/(e*(e/2).exp()) + 166/(24*I(20).exp())
    else:
        surplus = (4*e+6)/(24*(e/2).exp())
    return (surplus+3/(e.exp()-2)).exp()-1


def bjs_row(ep):
    return next((r for r in ROWS if ep.hi*r[0] < 1),None)


def mesh_volume(a, b, n=64, r=8):
    """Exact midpoint/trapezoid result including the t-curvature remainder."""
    h = 1-2*b-a
    mass = Q(0)
    for i in range(n):
        t = a+h*Q(2*i+1,2*n)
        gap = 1-2*b-t
        weights = (1 if j in (0,r) else 2 for j in range(r+1))
        trapezoid = sum(w*gap/(b+Q(j,r)*gap) for j,w in enumerate(weights))/(2*r)
        mass += trapezoid/(t*(1-t))
    return h*mass/n+5000*h**3/(24*n*n)


def medium(a, b, theta, d):
    a,b,t,d = map(I,(a,b,theta,d))
    v = t-3*a
    require((v-a).lo > 0 and (b-v).lo > 0, "medium split")
    p,q = 7*a/(2*t), 2*a/(t-a)
    return ((I(".5")-p+q+3*d/8)*(v/a).log()-p*((t-a)/(t-v)).log()
            +q*((t-2*a)/(t-a-v)).log()+(a/t+d)*(b/v).log()
            +(a/t)*((t-v)/(t-b)).log())/2


def ceil_rational(iv, denominator):
    return Q(math.ceil(iv.hi*denominator),denominator)


def independent_volume(a, b, cells=1024):
    """A second enclosure from the logarithmic one-dimensional integrand."""
    width = 1 - 2*b - a
    require(width >= 0 and a >= Q(1,11) and 2*b >= Q(1,2) and b >= Q(1,3),
            "single-log reciprocal and derivative ranges")
    require(I((1-a-b)/b).log().hi < 1 and 2678+750+117 < 5000,
            "single-log product curvature")
    samples = I(0)
    for i in range(cells):
        t = a + width*Q(2*i+1, 2*cells)
        samples += I((1-t-b)/b).log()/I(t*(1-t))
    center = width*samples/cells
    error = Q(5000)*width**3/(24*cells**2)
    return I((center-error).lo, (center+error).hi)


def verify_witness(start, ell, cutoff, m, a, eta, hybrid, fixed_theta=None):
    """Closed-form admissions at the first block plus uniform ratio/derivative checks."""
    b, K, L, e = Q(1,3), 6, I(start), I(ell)
    lam = L.log()
    require(start >= 4000 and a >= Q(2,25), "finite operating domain")
    p = primes_to(cutoff)
    P = math.prod(p[1:])
    S = e.log() + I(".27") + 1/(2*e**2) - sum(Q(1,q) for q in p) + Q(1,cutoff)
    mass = ceil_rational(S,10**8)
    inv = ceil_rational((I(mass)*Q(cutoff,cutoff-1)).exp(),10**6)
    ep = epsilon(ell,hybrid)
    epbar = ceil_rational(ep,10**9)
    row = bjs_row(I(epbar))
    require(row is not None and ep.hi < I(epbar).lo, "strict product constant")
    d = ceil_rational(I(epbar)*max(row[1:])/I("3.5"),10**8)
    require(d+Q(1,3)<Q(17,50), "upper multiplier for the base correction")
    logP = I(P).log()
    logPcap = ceil_rational(logP,10**6)
    lamcap = ceil_rational(lam,10**6)
    level = I(".5")-(logP+I(ell*m)+K*lam)/L
    # Rounding down includes the two rational logarithm caps used by the kernel.
    theta = Q(math.floor((I(".5")-(I(logPcap+ell*m+K*lamcap))/L).lo*10**7),10**7)
    if fixed_theta is not None:
        require(fixed_theta <= theta, "fixed theta fits rational logarithm caps")
        theta = fixed_theta
    require((I(".5")-I(theta)-K/L).lo>0, "within-block increasing level slack")
    require(((I(".5")-I(theta))*L-2*e-K*I(2).log()).lo>0, "dyadic endpoint advance")
    base_slack=(I(".5")-I(theta))*L-logP-ell*m-K*lam
    prev=I(start-1)
    prev_slack=(I(".5")-I(theta))*prev-logP-ell*m-K*prev.log()
    require(base_slack.lo>0 and prev_slack.hi<0, "fixed level, adjacent start")
    require((I(lamcap).exp()).lo>start and lamcap<10, "sufficient decimal threshold")
    require(2*ell < a*start and theta>=5*a and theta-b>=a and theta-a<=5*a
            and a<theta-3*a<b and b<=theta<=2*b, "BJS function domains")
    require(m>=2 and m%2==0, "even order")
    delta=mass**m/math.factorial(m)
    ratio=mass**2/((m+1)*(m+2))
    require(32*ratio<1, "all successive dyadic errors decrease")
    tau=inv*delta
    require(tau<Q(1,500), "relative truncation is small")

    v=I(a)*L
    ap=(4*v+6)/(24*(v/2).exp())
    az=(v).exp()
    require((I(4*10**18).log()).hi < v.lo and v.lo>=320 and I(599).log().hi<19,
            "RH, GRH and conductor endpoint range")
    require((I(1423).log()).hi<e.lo and I(40).exp().hi<10**19, "finite theta range")
    require((ap+1/(I(a)*az)).exp().hi<Decimal(1)+Decimal("1e-28"), "local product ratio")
    require(ap.hi < Decimal("1e-30") and (5*ap+3/(az-1)).hi < Decimal("1e-24"),
            "medium reciprocal-prime error")
    require((I(b/a).log()+ap).hi < 2 and ((1+1/(az-1))*(I(b/a).log()+ap)).hi<2,
            "medium and outer mass")
    require((L*(-v/8).exp()).hi<1 and (v/8).lo>6, "absorb extra logarithms")
    require(64*a*(1+Q(1,start))**2 < 7, "T > 8N/floor(log N)^2")
    require((16*L**4*(-v).exp()).hi<200 and a<=1-b, "unit, prime square and missed prime")
    require(I(-1).exp().hi<Decimal(".375") and
            (I(3)/5*I(-3).exp()).hi<Decimal(1)/32, "BJS penalty multipliers")
    sigma=(1+I(eta)).log()/L
    require((1-I(b)-sigma).lo > Decimal(".60") and
            (2/(1-I(b)-sigma)/(1-I(b))).hi<7 and
            (2/(1-I(b)-sigma)).hi<4, "switch inner weight and endpoint")
    require((16*ap+4*ap).hi<Decimal("1e-26"), "two switch prime-measure errors")
    count=math.ceil(((I(b-a))/(1+I(eta)).log()+1/L).hi)
    require((b-a)*(2+eta)/(2*eta)*(1+Q(1,start))+Q(1,start) < count,
            "rectangle count for floor(log N)")
    c=mesh_volume(a,b)
    independent=independent_volume(a,b)
    require(independent.hi<I(c).lo, "independent logarithmic volume check")
    # The divided differences for Section 5 use these bounds before integration in y.
    require(Q(1,11)<=a and b-a<=Q(1,4) and 2*(27*Q(1,4)+9)*13
            +2*(9*Q(1,4)+3)*125+2*(3*Q(1,4))*1339 <=5000, "uniform curvature")
    scale_switch=(1+Q(3,2*b*start))*(1+eta)*(1+Q(1,10**28))/2
    shift=14*eta/start+Q(1,10**26)
    lower=(I(4).log()+CORRECTION)/5-I(d)/32
    med=medium(a,b,theta,d)
    sw=I(scale_switch*a*(1/theta+d/b)*(c+shift))
    polynomial=I(14+30*count)/L**(K-4)
    # 10 L*(1/2)*(1/8)*66 < 42. One positive Taylor term suffices on every block.
    exp_true=42*count*L**5*(-v/8).exp()
    exp_cap=Q(42*count*start**5*math.factorial(48))/(a*start/8)**48
    require(exp_true.hi < I(exp_cap).lo and exp_cap<Q(1,10**12), "uniform exponential tail")
    reserve=200/L**2
    trunc=I(tau)*(I(".34")+med+sw)
    net=lower-med-sw-trunc-polynomial-exp_cap-reserve-I("1e-24")-I("6e-23")
    require(net.lo>0, "strict normalized lower bound")

    return {
        "log_N_min":start,"loglog_N_enclosure":lam.bounds(16),"sufficient_loglog":str(lamcap),
        "parameters":{"ell":str(ell),"tiny_prime_cutoff":cutoff,"tiny_odd_primorial":P,"m0":m,
          "order":"m0+2*j","K":K,"theta":str(theta),"a":str(a),"b":str(b),"eta":str(eta),
          "strict_epsilon":str(epbar),"penalty":str(d),"mass_upper":str(mass),
          "inverse_tail_product_upper":str(inv)},
        "row":{"inverse_epsilon":row[0],"C1":row[1],"C2":row[2]},
        "epsilon":ep.bounds(),"tail_mass":S.bounds(),"max_theta":level.bounds(),
        "log_tiny_primorial_upper":str(logPcap),"level_slack":base_slack.bounds(),
        "previous_integer_level_slack_same_theta":prev_slack.bounds(),
        "factorial_ratio_upper":I(ratio).bounds(),"tau_upper":I(tau).bounds(),
        "log_z_min":v.bounds(5),"log_progression_cutoff":I(4*10**18).log().bounds(8),
        "rectangles_per_L_upper":count,"volume_cap":I(c).bounds(),
        "independent_switch_integral":independent.bounds(),
        "switch_endpoint_allowance":I(shift).bounds(),"normalized_lower":lower.bounds(),
        "normalized_medium_upper":med.bounds(),"normalized_switch_upper":sw.bounds(),
        "normalized_errors":{"relative_presieve":trunc.bounds(),"distribution_polynomial":polynomial.bounds(),
          "distribution_exponential_kernel_cap":I(exp_cap).bounds(22),"elementary_reserve":reserve.bounds(),
          "prime_measure":"1e-24","rational_rounding":"6e-23"},
        "margin":net.bounds(15)}


def certify():
    primes=primes_to(10000)
    l=I(10000).log()
    mertens=sum((I(1)/p for p in primes),I(0))-l.log()+1/(2*l**2)
    require(mertens.hi<Decimal(".27"),"Rosser-Schoenfeld (3.17)")
    # Rosser--Schoenfeld (3.29), using exp(gamma)<2.
    require((2*(1+I(1)/(2*I(320)**2))).hi < 4, "Mertens product constant")
    primary=verify_witness(10777,Q(29,2),31,8,Q(4703,50000),Q(1,1000),True)
    secondary=verify_witness(15262,Q(21),23,10,Q(9387,100000),Q(3,4000),False)
    fixed=verify_witness(16119,Q(22),53,10,Q(467,5000),Q(1,1000),False,fixed_theta=Q(12,25))
    small_range=(4*I(320)+6)/(24*I(160).exp())
    require(small_range.hi<Decimal("1e-65") and I(-40).exp().hi<Decimal("5e-18"),
            "exploratory endpoint 4000")
    require(Decimal(primary["margin"][0])>Decimal("1e-6"),"primary certificate margin")
    rows={}
    for ell in range(18,23):
        ep=epsilon(ell,False)
        row=bjs_row(ep)
        rows[str(ell)]={"epsilon":ep.bounds(),"row":list(row)}
    return {"hypothesis":"Dirichlet GRH including RH. All other analytic inputs are cited theorems.",
        "kernel_scope":"Conditional on the componentwise finite analytic estimates in ChenCertificate.lean; the GRH-to-estimates implication is on paper.",
        "optimality":"Smallest start certified here. No global optimality claim.",
        "primary":primary,"schoenfeld_only_dimension_witness":secondary,
        "fixed_theta_048_schoenfeld_witness":fixed,"historical_table_rows":rows,
        "mertens_constant_upper":mertens.bounds()[1]}


def screen(schoenfeld_only=False):
    """Float search. Compare all listed choices at each visited L, then refine locally."""
    import numpy as np

    cutoffs = [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67]
    orders = [6,8,10,12,14,16]
    ks = [5.5,5.625,5.75,5.875,6,6.125,6.25,6.5,6.75,7,7.5,8,8.5,9]
    etas = [.00001,.0002,.0005,.00075,.001,.00125,.0015,.002,.004]
    aa = np.linspace(.091,.101,21)
    bs = [1/3,.334,.34,.35,.36]
    cuts,ms,exps = np.array([(w,m,k) for w in cutoffs for m in orders for k in ks]).T
    logP = np.array([sum(math.log(p) for p in primes_to(w) if p>2) for w in cutoffs])
    reciprocals = np.array([sum(1/p for p in primes_to(w)) for w in cutoffs])
    logP = np.repeat(logP,len(orders)*len(ks))
    reciprocals = np.repeat(reciprocals,len(orders)*len(ks))
    factorial = np.array([float(math.factorial(int(m))) for m in ms])
    volume = {}
    def volumes(aa,b):
        key = (tuple(aa),b)
        if key not in volume:
            h=1-2*b-aa
            t=aa[:,None]+h[:,None]*(np.arange(64)+.5)/64
            g=1-2*b-t
            y=np.arange(9)/8
            vals=g[:,:,None]/(b+g[:,:,None]*y)
            trap=(vals[:,:,0]+vals[:,:,-1]+2*vals[:,:,1:-1].sum(axis=2))/16
            volume[key]=h*np.mean(trap/(t*(1-t)),axis=1)+5000*h**3/(24*64**2)
        return volume[key]

    def costs(t,a,b,d):
        v=t-3*a
        p,q=7*a/(2*t),2*a/(t-a)
        return ((.5-p+q+3*d/8)*np.log(v/a)-p*np.log((t-a)/(t-v))
                +q*np.log((t-2*a)/(t-a-v))+(a/t+d)*np.log(b/v)
                +(a/t)*np.log((t-v)/(t-b)))/2

    def evaluate(L, ell_list, a_grid, b_grid, eta_grid, fine=False):
        best=None
        for ell in ell_list:
            ep=epsilon(ell,not schoenfeld_only)
            row=bjs_row(ep)
            if not row:
                continue
            d=max(row[1:])*float(ep.hi)/3.5
            s=math.log(ell)+.27+.5/ell**2-reciprocals+1/cuts
            tau=np.exp(s*cuts/(cuts-1))*s**ms/factorial
            t=.5-(logP+ell*ms+exps*math.log(L))/L
            if fine:
                idx=np.where((cuts==fine[0]) & (ms==fine[1]) & (exps==fine[2]))[0]
            else:
                idx=np.arange(len(t))
            th=t[idx,None]
            with np.errstate(invalid="ignore",divide="ignore"):
                for b in b_grid:
                    med=costs(th,a_grid,b,d)
                    c=volumes(a_grid,b)
                    # The half-weighted polynomial contribution is 30 per rectangle per L.
                    for eta in eta_grid:
                        count=np.ceil((b-a_grid)/math.log1p(eta)+1/L)
                        sw=(1+1.5/(b*L))*(1+eta)/2*a_grid*(1/th+d/b)*(c+14*eta/L+1e-26)
                        poly=(14+30*count)*L**(4-exps[idx,None])
                        lower=(math.log(4)+float(CORRECTION))/5-d/32
                        net=(lower-med-sw-(.34+med+sw)*tau[idx,None]
                             -poly-200/L**2)
                        allowed=(5*a_grid<=th)&(th-b>=a_grid)&(th-a_grid<=5*a_grid)&(th-3*a_grid<b)
                        net=np.where(allowed,net,-np.inf)
                        i,j=np.unravel_index(np.argmax(net),net.shape)
                        v=float(net[i,j])
                        if best is None or v>best[0]:
                            n=idx[i]
                            best=(v,ell,int(cuts[n]),int(ms[n]),float(exps[n]),eta,
                                  float(a_grid[j]),b,float(th[i,0]))
        return best
    # Report a full parameter comparison at a fixed point, then find the first
    # passing integer for the best discrete tuple on a finer a grid.
    ell_grid=list(range(18,23)) if schoenfeld_only else [i/4 for i in range(48,89)]
    comparison=15000 if schoenfeld_only else 10800
    best=evaluate(comparison,ell_grid,aa,bs,etas)
    fine_a=np.linspace(best[6]-.0006,best[6]+.0006,121)
    def refined(L):
        return evaluate(L,[best[1]],fine_a,[best[7]],etas,fine=best[2:5])
    lo,hi=8000,22000
    while hi-lo>1:
        mid=(lo+hi)//2
        if refined(mid)[0]>0:
            hi=mid
        else:
            lo=mid
    print(json.dumps({"method":"float discovery only","comparison_start":comparison,"full_comparison":best,
        "local_first_integer":hi,"local_candidate":refined(hi),
        "local_below":refined(lo),"ell_grid":ell_grid,"w_grid":cutoffs,
        "m_grid":orders,"K_grid":ks,"eta_grid":etas,"b_grid":bs},indent=2))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--check",action="store_true")
    modes.add_argument("--search",action="store_true")
    modes.add_argument("--search-schoenfeld", action="store_true")
    flags=parser.parse_args()
    if flags.search or flags.search_schoenfeld:
        screen(flags.search_schoenfeld)
    else:
        result=certify()
        data=json.dumps(result,indent=2,allow_nan=False)+chr(10)
        if flags.check:
            require(OUTPUT.read_bytes()==data.encode(), "stored JSON differs")
        else:
            OUTPUT.write_text(data)
        print("Primary margin",result["primary"]["margin"],"at log N >= 10777")
