"""Exact exponent and approximation checks for the two-prime short-window proof."""

import argparse
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
from random import Random

BOUNDARY = F(8, 41)
Y = F(33, 41)
ONE = F(1)
HALF = F(1, 2)
FIFTH = F(1, 5)
QUARTER = F(1, 4)
INNER = F(3, 4)
CUTOFF = F(8, 33)
JUTILA = F(201, 100)
RESULT = Path(__file__).with_name("results.json")


def require(ok, name, *witness):
    if not ok:
        raise ArithmeticError(f"{name}: {witness}")


def grid(lo, hi, steps):
    return [lo + (hi - lo) * F(j, steps) for j in range(steps + 1)]


@dataclass(frozen=True)
class Scale:
    b: F

    @property
    def a(self):
        return self.b - BOUNDARY

    @property
    def h(self):
        return self.b / Y

    @property
    def p(self):
        return self.lam / Y

    @property
    def lam(self):
        return self.a / 10**12

    @property
    def omega(self):
        return self.a / 10**6

    @property
    def v(self):
        return self.omega / 100

    @property
    def g(self):
        return self.lam / 8


def central(s):
    w, lam = s.omega, s.lam
    require(1 - Y + 2*w < QUARTER and 3*w < Y - w/2, "central height/cost", s)
    require(2*w < Y and 5*lam < s.b and w < s.b - 4*lam and w + lam < Y,
            "disjoint centers", s)
    require(Y - HALF > s.g and 0 < lam/16 < s.g < w/2, "proper powers/discards", s)
    h, vc = F(1, 400), F(1, 100000)
    growth = 2*w + F(445, 100) * QUARTER / 20
    require(growth < F(58, 1000), "Hurwitz bound", s)
    require(F(16, 100)*(vc/h - 1) + F(9, 100) + F(58, 1000) < -F(1, 100),
            "first Mellin line", s)
    require(F(8, 100)*(2*vc/h - 1) + F(1, 100) + F(58, 1000) < -F(1, 100),
            "second Mellin line", s)
    for weight, repulsion in [(Y, F(1, 100)), (ONE, F(52, 100))]:
        require(weight - F(21, 20)*repulsion - F(41, 100) > F(4, 100),
                "regular zero integral", s)
        require((weight-F(51, 100))*vc > w/2 and (weight-F(63, 100))/5 > w/2 and
                weight/2 - QUARTER - 2*w > w/2, "central bulk", s)
    require(s.v/25 > 4*lam+s.g and (w-2*lam)/2 > 2*s.v+4*lam+s.g,
            "short/inner edge overhead", s)


def peripheral(s, counts):
    v, lam, g = s.v, s.lam, s.g
    bottom = 1-Y+s.omega-2*lam
    top = 1-s.b+8*lam
    heights = set(grid(bottom, top, 20)) | {INNER - 2*lam, INNER - 3*lam, INNER}
    for t in sorted(z for z in heights if bottom <= z <= top):
        k, z = t-1+Y, t+2*lam
        require(JUTILA*(k+2*lam) < 2*Y-F(2, 25) and
                F(5, 2)*(k+2*lam) < 2*Y-F(2, 25) and k+2*lam < Y-F(2, 25),
                "three short deficits", s, t)
        for u in sorted(set(grid(F(0), ONE, 40)) | {v, 2*v}):
            if u <= FIFTH:
                short = JUTILA*(k+2*lam)*u
                long = JUTILA*z*u-u-k/2
                key = "long_first_strip"
            elif u <= HALF:
                short = F(5, 2)*(k+2*lam)*u
                f = 3*z*u/(1+u)-u
                bval = f-(z-1+Y)/2
                require((1+u)*(bval+(Y-INNER)/2) ==
                        -(u-HALF)**2-(INNER-z)*(5*u-1)/2, "inner identity", t, u)
                require((1+u)*(z-Y-2*bval) == (1-2*u)*(2*z-1-u),
                        "outer identity", t, u)
                if z <= INNER:
                    require(bval <= -(Y-INNER)/2, "inner envelope", s, t, u)
                    key = "long_middle_inner"
                else:
                    require(bval <= (z-Y)/2, "outer envelope", s, t, u)
                    key = "long_middle_outer"
                long = bval + lam
            else:
                short, long = k+2*lam, z-u-k/2
                key = "long_total_strip"
            require(long+2*v+4*lam+g < 0, "summed long modes", s, t, u)
            if u >= v:
                require((short-2*Y*u)/2 + 4*lam+g < 0, "short Gram", s, t, u)
            counts[key] += 1


def classify(sizes, h, p):
    arity = sum(mobius for _, mobius in sizes)
    require(1 <= arity <= 5 and len(sizes) == 2*arity, "identity arity", sizes)
    require(sum(length for length, _ in sizes) == 1 and
            all(length >= 0 and (not mobius or length <= FIFTH)
                for length, mobius in sizes), "identity lengths", sizes)
    lo, hi = 2*p, h-2*p
    for length, _ in sizes:
        if lo <= length <= hi:
            return "II_single"
    tiny = F(0)
    smooth = []
    for length, mobius in sizes:
        if length < lo:
            tiny += length
            if tiny >= lo:
                require(tiny < 4*p <= hi, "grouped Type II", sizes)
                return "II_group"
        else:
            require(not mobius and length > hi, "unrestricted long variable", sizes)
            smooth.append(length)
    require(0 <= tiny < lo and 1 <= len(smooth) <= 4, "smooth classification", sizes)
    require(sum(smooth) + tiny == 1, "exhaustive grouping", sizes)
    return f"d{len(smooth)}"


def heath_brown(s, counts, rng):
    h, p = s.h, s.p
    require(FIFTH < h-2*p and 4*p < h-2*p and 5*(h-2*p)>1, "HB cutoffs", s)
    # Realizable limiting boxes in the five-term identity. Flags identify
    # truncated Möbius variables. The two lists always have the same arity.
    for arity in range(1, 6):
        for _ in range(110):
            small = [F(rng.randrange(10), 500) for _ in range(arity)]
            left = ONE-sum(small)
            cuts = sorted([0, 200] + [rng.randrange(201) for _ in range(arity-1)])
            smooth = [left*F(b-a, 200) for a, b in zip(cuts, cuts[1:])]
            box = [(i, True) for i in small] + [(i, False) for i in smooth]
            counts["boxes_"+classify(box, h, p)] += 1
    # Singleton, grouped, balanced, tiny remainders and exact cutoff faces.
    for tiny in [F(0), p, 2*p, h-2*p]:
        for j in [1, 2, 3, 4, 5]:
            if tiny <= FIFTH:
                sizes = [(tiny, True)] + [(F(0), True)]*(j-1)
            elif j < 5:
                sizes = [(F(0), True)]*(j+1) + [(tiny, False)]
            else:
                continue
            sizes += [((1-tiny)/j, False)]*j
            counts["boxes_"+classify(sizes, h, p)] += 1
    sizes = [(3*p/2, True)]*2 + [(1-3*p, False), (F(0), False)]
    require(classify(sizes, h, p) == "II_group", "grouped tiny witness", s)
    counts["boxes_II_group"] += 1


def minor(s, counts):
    h, p, e = s.h, s.p, s.h-CUTOFF
    require(e/10**12 == p and 5*(h-3*p)>1 and 4*(h-3*p)>F(2, 3),
            "Taylor remainders", s)
    for rho in grid(F(0), p, 12):
        saving = min(2*rho, p-rho)
        require(saving <= 2*p/3 and (saving == 2*p/3) == (rho == p/3),
                "localization optimum", s, rho)
        counts["localization_balance"] += 1
    for c in grid(F(0), p, 4):
        for d in grid(4*p-h-c, -p-c, 6):
            require(h+d >= 3*p and c+d+h >= 4*p, "small-denominator band", s, c, d)
            for tight in (1+d-p/3, 1+d+p/3):
                for n in grid(2*p, h-2*p, 3):
                    bilinear = (c+tight-1, -n, n+tight-1-d-h, -c-d-h)
                    diagonal = (tight-1-d-p, -p-c-d-(h-2*p))
                    require(max(*bilinear, *diagonal) <= -2*p/3,
                            "sharp uniform energy", s, c, d, n, tight)
                    counts["sharp_minor_energy"] += 1
            for n in grid(F(0), 2*p, 2):
                for tight in (1+d-p/3, 1+d+p/3):
                    require(max(c+tight-1, n+tight-1-d-h)+p/12 < -p/2,
                            "full-height Jutila bound", s, c, d, n, tight)
                    counts["smooth_pair_jutila"] += 1
            for tau in grid(1+d-p/2, 1+d+p/2, 3):
                require(1-h+5*p/2 <= tau <= 1 and tau/6>2*p,
                        "Jutila height", s, c, d, tau)
                for n in grid(2*p, h-2*p, 3):
                    exps = (c+tau-1, -n, n+tau-1-d-h, -c-d-h)
                    require(max(exps) <= -p/2, "bilinear mean", s, c, d, tau, n)
                    counts["type_II_mean"] += 1
                for n in grid(F(0), 2*p, 2):
                    require(max(c+tau-1, n+tau-1-d-h) <= -p/2, "d1/d2", s, n)
                    counts["smooth_pair_mean"] += 1
                for j in (3, 4):
                    if h-2*p > F(1, j):
                        continue
                    for m in grid(h-2*p, F(1, j), 3):
                        require(max(tau-1-d-p, -p-c-d-m) <= -p/2,
                                "local diagonal", s, c, d, m)
                        require(2*m < tau, "point separation", s, tau, m)
                        if j == 4:
                            require(5*p+(tau-h+3*p)/14+5*m/7-h < -F(1, 200) < -2*p/3,
                                    "four smooth factors", s, tau, m)
                        else:
                            term1 = p + 4*m - 4*h - tau/2
                            term2 = p + tau/2 + 5*m/2 - 3*(h-3*p)/2 - 4*h
                            require(max(term1, term2) < -3*e and 11*p-3*e/4 < -2*p/3,
                                    "balanced triple", s, tau, m)
                            for ell in grid(F(0), m-h+3*p, 3):
                                shorten = min(2*m-ell/2, tau+ell-m)
                                require(m <= shorten <= 2*m and shorten <= tau+ell-m,
                                        "dual-length range", m, ell, tau)
                                rhs = max(ell+3*m, tau+5*ell/2)
                                require(tau+2*ell+2*m-shorten <= rhs and
                                        tau+3*ell+shorten-2*m <= rhs, "optimized moment", m, ell, tau)
                                counts["dual_length"] += 1
                        counts[f"d{j}_mean"] += 1


def circle_distance(x):
    z = x % 1
    return min(z, 1-z)


def approximants(alpha, order):
    result = set()
    for q in range(1, order+1):
        x = alpha*q
        for a in (x.numerator//x.denominator, x.numerator//x.denominator + 1):
            frac = F(a, q) % 1
            if circle_distance(alpha-frac) <= F(1, q*order):
                result.add(frac)
    return result


def dirichlet(counts):
    for p in (3, 5, 8, 13):
        q0 = 9*p
        h = q0*p**4
        centers = [F(j, 353) for j in range(353)] + [F(1, 2*p)]
        for alpha in centers:
            if any(circle_distance(q*alpha) <= F(1, q0) for q in range(1, p+1)):
                continue
            small = approximants(alpha, p)
            large = approximants(alpha, q0)
            require(small and large, "two approximants", alpha, p)
            require(all(p < f.denominator <= q0 for f in large), "far denominator", alpha, p)
            for f in small:
                q, w = f.denominator, circle_distance(alpha-f)
                require(F(1, q*q0) < w <= F(1, q*p) and q*w*h > p**4 and w*h > p**3,
                        "all small approximants", alpha, p, f)
            if alpha == F(1, 2*p):
                require(small == {F(0)} and alpha in large, "obstruction frequency", p)
                counts["balanced_frequency"] += 1
            counts["minor_centers"] += 1


def run():
    counts = Counter()
    rng = Random(1402)
    scales = set(grid(BOUNDARY, QUARTER, 20)[1:])
    scales |= {F(1, 5), F(49, 250), F(33, 164), BOUNDARY+F(1, 10**36)}
    for b in sorted(scales):
        s = Scale(b)
        central(s)
        counts["central_schedules"] += 1
        peripheral(s, counts)
        heath_brown(s, counts, rng)
        minor(s, counts)
    dirichlet(counts)
    for b in grid(F(1, 6), BOUNDARY, 16):
        h = b/(1-b)
        for p in [F(0), F(1, 10**20), F(1, 10**6)]:
            require(F(4, 3)-11*h/2+4*p >= 0, "closed barrier", b, p)
            counts["barrier"] += 1
    # Test the larger peripheral-only domain independently of the theorem schedule.
    for b in grid(F(1, 6), QUARTER, 24)[1:]:
        for y in grid(1-b, min(ONE, 5*b), 24)[1:-1]:
            for t in grid(1-y, 1-b, 10):
                k = t-1+y
                require(JUTILA*k < 2*y and F(5, 2)*k < 2*y and k<y and 1-y<QUARTER,
                        "general short geometry", b, y, t)
                for u in grid(FIFTH, HALF, 6):
                    val = 3*t*u/(1+u)-u-k/2
                    cap = (t-y)/2 if t >= INNER else -(y-INNER)/2
                    require(val <= cap < 0, "general long geometry", b, y, t, u)
                    counts["peripheral_only"] += 1
    probes = [F(1, 6), F(3, 16), F(7, 36), BOUNDARY, F(49, 250), F(1, 5), QUARTER, ONE]
    rates = {str(b): (str((min(b, QUARTER)-BOUNDARY)/(16*10**12)) if b > BOUNDARY else None)
             for b in probes}
    return {"boundary": str(BOUNDARY), "short_scale": str(Y), "short_window_boundary": str(CUTOFF),
            "counts": dict(sorted(counts.items())), "total_witness_checks": sum(counts.values()),
            "exception_rates_by_theta": rates, "localized_energy_saving_over_lambda": "2/3",
            "balanced_triple_terms": ["M^4", "T*M^(5/2)*K^(-3/2)"],
            "smallest_tested_slack": str(min(scales)-BOUNDARY),
            "scope": "Exact rational schedules, dyadic box types and inequalities. Analytic estimates are proved in THEOREMS.md."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare with the stored certificate")
    parser.add_argument("--write", action="store_true", help="write the regenerated certificate")
    args = parser.parse_args()
    if args.verify and args.write:
        parser.error("choose either --verify or --write")
    result = run()
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.verify:
        if json.loads(RESULT.read_text()) != result:
            raise SystemExit("certificate mismatch")
        print(f"Verified {result['total_witness_checks']:,} rational witness checks.")
    elif args.write:
        RESULT.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()

