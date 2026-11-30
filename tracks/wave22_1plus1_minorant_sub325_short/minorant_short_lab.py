"""Exact AP4 sieve, exponent and parity certificates. No analytic oracle."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path

UNIT = 10**9
A, B, W = F(13, 30), F(17, 30), F(2, 15)
HERE = Path(__file__).resolve().parent


def require(test, name):
    if not test:
        raise ValueError(name)


def mesh(n, k):
    """Integrate on the first k-1 coordinates in increasing order.
    Half-open boxes overlap only on null faces. Never exclude a missed face
    if the dependent last coordinate can range across a threshold.
    """
    total = visited = charged = 0
    lower, upper, base = (int(x*n) for x in (A, B, W))
    require(all((n*x).denominator == 1 for x in (A,B,W)), "integral mesh")

    def visit(xs, used, low):
        nonlocal total, visited, charged
        if len(xs) < k-1:
            for i in range(low, (n-used)//(k-len(xs))+1):
                visit(xs+(i,), used+i, i)
            return
        visited += 1
        last = max(low, n-used-len(xs))
        loss = max(0, sum(i < lower for i in (*xs,last))-1)
        if loss == 0:
            return
        sums = [(0,0)]
        for i in xs:
            additions = [(v+i, length+1) for v,length in sums]
            if any(lower <= v and v+length <= upper for v,length in additions):
                return
            sums.extend(additions)
        denominator = prod(xs)*last
        total += (UNIT*n*loss+denominator-1)//denominator
        charged += 1

    visit((),0,base)
    return {"mesh":n, "boxes":visited, "charged":charged, "upper":F(total,UNIT)}


def density():
    grids = {str(k):mesh(n,k) for k,n in ((3,600),(4,180),(5,90))}
    tails = {str(k):(k-1)*(1-k*W)**(k-1) /
             (factorial(k)*factorial(k-1)*W**k) for k in (6,7)}
    upper = sum(tails.values()) + sum(row["upper"] for row in grids.values())
    require(1-upper > F(1,20), "retained limiting density")
    require(8*W > 1 and 2*A < 1 and 3*A > 1, "factor count")
    return {"ordered_simplex":grids, "simplex_tails":tails, "loss_upper":upper,
            "retained_lower":1-upper, "finite_retained_floor":F(1,25)}


def subset_sums(values):
    sums = [0]
    for v in values:
        sums += [s+v for s in sums]
    return sums


def factor_certificate():
    # Each prime has one fixed mark, including on repeated occurrences.
    primes = (2,3,5,7)
    checked = 0
    literal_checked = 0
    negative = False
    for assignments in product((1,2,3,5,9), repeat=len(primes)):
        label = dict(zip(primes,assignments))
        for k in range(1,6):
            for factors in combinations_with_replacement(primes,k):
                sizes = [label[p] for p in factors]
                rough = min(sizes) >= 2
                mediums = sorted(p for p in set(factors) if 2 <= label[p] < 5)
                t = len(mediums)
                sums = [1]
                for value in sizes:
                    sums += [v*value for v in sums]
                recovered = any(5 <= n <= 8 for n in sums)
                initial = int(rough) - rough*t - int(rough and k >= 2 and not t)
                # For each nonleast medium divisor there is one positive leaf.
                positive = sum(any(p2 < p1 for p2 in mediums) for p1 in mediums)
                weight = initial + int(rough and recovered)*positive
                require(weight <= int(k == 1), "pointwise domination")
                if 8*prod(factors) < 5**3 and all(label[p] <= 2*p for p in factors):
                    literal = (int(rough)-rough*t-int(rough and k == 2 and not t)
                               + int(rough and recovered)*positive)
                    require(literal == weight, "literal semiprime row on the long support")
                    literal_checked += 1
                if k > 1:
                    require(weight == -int(rough and not recovered)*max(0,t-1),
                            "composite loss")
                negative |= weight < 0
                checked += 1
    require(negative, "signed example")
    # Strict interior in the four-factor lost region. The exceptional
    # twist on this component has the even sign.
    profile = tuple(F(v,500) for v in (96,97,99,208))
    require(sum(profile)==1 and min(profile)>W and max(profile)<A and
            all(x<A or x>B for x in subset_sums(profile)), "even-parity cell")
    return {"marked_factorizations":checked,"literal_support_checks":literal_checked,
            "strict_even_loss_profile":profile}


def greedy_certificate():
    """Compare literal inclusion-exclusion with the stopped prefix formula."""
    primes = (2,3,5,7)
    threshold = 16
    cases = crossings = 0
    for length in range(len(primes)+1):
        for small in combinations(primes,length):
            for d in (1,5,11):
                for n in range(1,361):
                    divisors = tuple(p for p in small if n%p == 0)
                    stopped = 0
                    for size in range(len(divisors)+1):
                        for subset in combinations(divisors,size):
                            e = prod(subset)
                            sign = (-1)**size
                            if d*e < threshold:
                                stopped += sign
                            elif d*(e//subset[-1]) < threshold:
                                p = subset[-1]
                                require(d*e <= threshold*max(small), "first crossing")
                                cofactor = n//e
                                last = max((z for z in small if cofactor%z == 0),
                                           default=1)
                                if last <= p:
                                    stopped += sign
                                    crossings += 1
                    require(stopped == int(not divisors), "exact collapsed suffix")
                    cases += 1
    require(crossings > 0,"nonempty separated terms")
    return {"identities":cases, "accepted_crossing_terms":crossings}


def model():
    # These margin expressions are multiaffine on (d,z,even share);
    # writing o=d*(1-e), e_mass=d*e parametrizes the full triangle.
    corners=[]
    for d in (F(0),F(24,25)):
        for z in (F(0),F(1)):
            for even_share in (F(0),F(1)):
                e = d*even_share
                o = d-e
                mass = (1-o-e + z*(1-o+e))/2
                require(mass >= (1+z)/50, "masked cell")
                corners.append(mass)
    return {"masked_vertex_min":min(corners),
            "unmasked_margin_at_d_1_5_z_9_10":1-F(1,5)-F(9,10)*(1+F(1,5)),
            "unit_pair_mean_lower":1-2*F(1,365)-F(1,3),
            "short_gap_coefficient":F(1,4)}


def published_detector():
    """Check the polynomial identities for the two length ranges in Section 4."""
    # Coefficients are in ascending order of sigma.  At the switching
    # exponent the mean-square margin has numerator 50*(sigma-3/4)^2+3/40.
    margin = (F(15)*F(13,5)-3*F(18,5),
              -F(15)*(F(13,5)+2)-(5*F(18,5)-12),
              F(15)*2+20)
    square = (50*F(3,4)**2+F(3,40), -100*F(3,4), F(50))
    require(margin == square, "published detector switch identity")
    require((3+5*F(7,10))*F(30,13) == 15, "published slope contact")
    require(F(18,5)-4*F(4,5) > 0 and F(12,5)-4*F(7,10) < 0,
            "published length monotonicity")
    return {"middle_sigma_interval":(F(7,10),F(4,5)),
            "switch_margin_numerator_floor":F(3,40)}


def schedule(a, w, cut, base=B, slope=F(30,13)):
    # w is omega, not the sifting width W. Analytic constants can shrink w.
    y, b = base+a, base/5+a
    j = 8*(1+(a.denominator+a.numerator-1)//a.numerator)
    # Keep huge derivative denominators in a factored form for the output.
    s = w/(10**5*j*j*2**j)
    v = s/1000
    l = v/10**6
    g = l/8
    rate = l/32
    t = 1-y+3*w
    h, p = b/y, l/y
    lowest_height = 1-h
    largest_triple_height = F(4,3)-2*h+45*p
    margins = {
        "bulk_central":(1-slope*(t+4*w))*cut-8*w,
        "total_central":F(1,2)-t-8*w,
        "unit_arcs":min(y-2*w,b-6*l,b-4*l-w,y-w-l),
        "short_variance":b-y/5-10**6*l,
        "short_upper":y/4-b,
        "theta_geometry":min(y-A,y-B)-2*w-a/2,
        "type_I_progression":y-B-2*w-a/2,
        "type_II_difference_length":y-B-a/2,
        "type_II_short_shift":w/2-2*l-w/8,
        "derivative_order":j*a/2-4,
        "differencing_step":w/(100*j*j)/2**j-10*s,
        "short_bulk":2*y-F(12,5)*(y-b+10*l)-F(1,25),
        "short_critical":y-(y-b+10*l)-F(1,10),
        "annulus_bulk_charge":v/100-4*l-g,
        "sparse_pairing":s-2*v-4*l-g,
        "far_after_gap":l/2-g-rate,
        "gcd_completion":w/2-g-rate,
        "large_conductor_hits":g-rate,
        "short_proper_powers":y/2-g,
        "squareful_loss":min(y-F(1,2),W/2)-8*w,
        "far_five_large_factors":5*(h-2*p)-(1+p/100),
        "far_pair_split":h+lowest_height/2-20*p-(1+p/100-2*(h-2*p)),
        "far_triple_height":F(94,100)-largest_triple_height,
        "far_complement_length":F(81,100)-(1+p/100-(h-2*p)),
        "far_smooth_derivative":F(1,10**18)-100*p,
        "far_occupied_bin_contradiction":15*h-3-1615*p,
        "far_character_and_tiny_group_cost":25*p-(2*p+p+p/2),
    }
    require(all(x>0 for x in margins.values()), "schedule")
    require(t>2*w and F(7,3)*(2*w)+2*t <= F(30,13)*(2*w+t), "CGL bases")
    return {"a":a,"y":y,"b":b,"j":j,"omega":w,
            "rate_factorization":"omega / (10^5 j^2 2^j * 1000 * 10^6 * 32)",
            "passed":list(margins),"central_bulk_margin":margins["bulk_central"]}


def certificate():
    cut = F(1,10**18)  # illustrative value within the algebraic range
    cases=[]
    for target in (F(23,200),F(7,60),F(2,17),F(59,500),F(3,25),F(1)):
        a=min(F(1,100),target-B/5)
        cases.append({"theta":target,**schedule(a,a*cut/10**8,cut)})
    basic=schedule(F(1,1000),cut/10**12,cut,F(7,12),F(12,5))
    rep = F(201,100)*F(434,1000)/(1-F(6,10**9))
    require(rep < F(7,8), "long repulsion")
    require((1-F(101,100)*F(7,8))/8 > F(1,100), "near product regular")
    require(1-F(13,30)*F(30,13)==0 and 1-F(5,12)*F(12,5)==0,"contacts")
    return {"loss":density(),"finite_sieve":factor_certificate(),
            "published_detector":published_detector(),
            "greedy_prefix":greedy_certificate(),"real_character":model(),
            "published_Huxley_boundary":F(7,60),"published_GM_boundary":B/5,
            "CGL_v2_boundary":B/5,"contact_deficits":[F(1,4),F(3,10)],
            "long_repulsion_coefficient_upper":rep,"schedules":cases,
            "Huxley_schedule":basic,
            "scope":"Exact certificates. Effective analytic cutoffs and zero estimates are in the manuscript."}


def main():
    parser=argparse.ArgumentParser(__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify",action="store_true")
    mode.add_argument("--write",action="store_true")
    args=parser.parse_args()
    data=json.dumps(certificate(),default=str,indent=2,sort_keys=True)+"\n"
    path=HERE/"results.json"
    if args.write:
        path.write_text(data)
    else:
        require(path.read_text()==data,"results.json differs from recomputed certificate")
    print("AP4 exact certificates passed")


if __name__=="__main__":
    main()
