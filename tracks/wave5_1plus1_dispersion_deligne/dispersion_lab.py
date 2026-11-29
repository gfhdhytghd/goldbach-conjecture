#!/usr/bin/env python3
"""Exact cyclotomic arithmetic for the paired completion. No external dependencies."""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import astuple, dataclass
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import random
import struct


@dataclass(frozen=True)
class Tuple:
    s1: int
    h1: int
    k1: int
    s2: int
    h2: int
    k2: int
    ell: int
    target: int

    def twist(self, t):
        return Tuple(self.s1*t, self.h1*t, self.k1, self.s2*t, self.h2*t,
                     self.k2, self.ell*t, self.target)


@cache
def units(q):
    return [(u, pow(u, -1, q)) for u in range(q) if math.gcd(u, q) == 1]


# Base 2^32 is strictly larger than the total number of triples at q <= 509.
# Reduction modulo B^q-1 implements cyclic convolution with exact integers.
def pack(poly):
    return int.from_bytes(struct.pack(f"<{len(poly)}I", *poly), "little")


def unpack(number, q):
    return list(struct.unpack(f"<{q}I", number.to_bytes(4*q, "little")))


def convolve(a, b):
    q = len(a)
    assert sum(a)*sum(b) < (1 << 32)-1 and len(b) == q
    return unpack(pack(a)*pack(b) % ((1 << (32*q))-1), q)


def kl_hist(q, s, t):
    coeff = [0]*q
    for x, u in units(q):
        coeff[(s*x+t*u) % q] += 1
    return coeff


def original(q, z):
    """Literal sum over m of two independently formed Kloosterman polynomials."""
    modulus = (1 << (32*q))-1
    acc = 0
    for m in range(q):
        a = kl_hist(q, z.s1, z.h1*(z.target-m*z.k1))
        b = kl_hist(q, -z.s2, -z.h2*(z.target-m*z.k2))
        acc += ((pack(a)*pack(b)) << (32*(z.ell*m % q))) % modulus
    assert q*len(units(q))**2 < (1 << 32)-1
    ans = unpack(acc % modulus, q)
    assert sum(ans) == q*len(units(q))**2
    return ans


def fibre(q, z):
    """Histogram of the surviving intercepts, before the orthogonality factor q."""
    A, B = z.h1*z.k1 % q, z.h2*z.k2 % q
    if A == B == 0:
        if z.ell % q:
            return [0]*q
        return convolve(kl_hist(q, z.s1, z.target*z.h1),
                        kl_hist(q, -z.s2, -z.target*z.h2))
    result = [0]*q
    g = math.gcd(B, q)
    mod = q//g
    bi = pow(B//g, -1, mod)
    inv = dict(units(q))
    for u, x in units(q):
        rhs = A*u-z.ell
        if rhs % g:
            continue
        v0 = (rhs//g)*bi % mod
        for v in range(v0, q, mod):
            if v in inv:
                phase = z.s1*x - z.s2*inv[v] + z.target*(z.h1*u-z.h2*v)
                result[phase % q] += 1
    return result


def remainder(poly, monic):
    poly = list(poly)
    while len(poly) >= len(monic):
        lead = poly[-1]
        if lead:
            off = len(poly)-len(monic)
            for j, a in enumerate(monic):
                poly[off+j] -= lead*a
        poly.pop()
    return poly


@cache
def cyclotomic(q):
    if q == 1:
        return (-1, 1)
    f = [-1]+[0]*(q-1)+[1]
    for d in range(1, q):
        if q % d == 0:
            g = cyclotomic(d)
            quot = [0]*(len(f)-len(g)+1)
            for j in reversed(range(len(quot))):
                quot[j] = f.pop()
                for i, b in enumerate(g[:-1]):
                    f[j+i] -= quot[j]*b
            assert not any(f)
            f = quot
    return tuple(f)


def prime_basis(hist):
    """q times the fibre in Z[zeta_q], q prime, power basis 0,...,q-2."""
    p = len(hist)
    return [p*(c-hist[-1]) for c in hist[:-1]]


@cache
def roots(p):
    return [(math.cos(math.tau*t/p), math.sin(math.tau*t/p)) for t in range(p)]


def magnitude(hist):
    p = len(hist)
    re = math.fsum(n*c for n, (c, _) in zip(hist, roots(p)))
    im = math.fsum(n*s for n, (_, s) in zip(hist, roots(p)))
    return p*math.hypot(re, im)


@dataclass(frozen=True)
class Geometry:
    name: str
    dimension: int
    points: int
    # (number of simple poles, number of excluded points on P^1) per free coordinate
    poles: tuple[tuple[int, int], ...]

    @property
    def constant(self):
        return self.points > 0 and all(r == 0 for r, _ in self.poles)

    def bound(self, p):
        if self.dimension < 0:
            return 0
        factors = [p+1-t if r == 0 else (2*r-2)*math.sqrt(p)+t-r for r, t in self.poles]
        return p*math.prod(factors)


def geometry(p, z):
    a, b, l = z.h1*z.k1 % p, z.h2*z.k2 % p, z.ell % p
    nonzero = lambda x: int(x % p != 0)
    if a and b:
        c = nonzero(z.target*(z.h1*b-z.h2*a))
        if not l:
            r = c+nonzero(a*z.s1-b*z.s2)
            return Geometry("unit_zero_constant" if r == 0 else "unit_zero_generic", 1, p-1, ((r,2),))
        r = c+nonzero(z.s1)+nonzero(z.s2)
        return Geometry("unit_shift_constant" if r == 0 else "unit_shift_generic", 1, p-2, ((r,3),))
    if a or b:
        if not l:
            return Geometry("empty", -1, 0, ())
        s, h = (z.s2, z.h2) if a else (z.s1, z.h1)
        r = nonzero(s)+nonzero(z.target*h)
        return Geometry("one_arm_constant" if not r else "one_arm_generic", 1, p-1, ((r,2),))
    if l:
        return Geometry("empty", -1, 0, ())
    r1 = nonzero(z.s1)+nonzero(z.target*z.h1)
    r2 = nonzero(z.s2)+nonzero(z.target*z.h2)
    flat = int(r1 == 0)+int(r2 == 0)
    return Geometry(f"plane_{flat}_constant_factors", 2, (p-1)**2, ((r1,2),(r2,2)))


def cases(p, rng):
    u = lambda: rng.randrange(1,p)
    for _ in range(28):
        yield "random_units", Tuple(u(),u(),u(),u(),u(),u(),u(),u())
    for _ in range(8):
        yield "random_zero_mode", Tuple(u(),u(),u(),u(),u(),u(),0,u())
    a, b, k, n = u(), u(), u(), u()
    yield "projective", Tuple(b,a,k,a,b,k,0,n)
    yield "projective_at_p_dividing_N", Tuple(2,3,1,1,1,6,0,0)
    yield "equal_A_B_only", Tuple(1,1,1,1,2,pow(2,-1,p),0,n)
    yield "ordinary_diagonal", Tuple(a,b,k,a,b,k,0,n)
    yield "shifted_ramanujan_pair", Tuple(0,a,k,0,b,k,u(),n)
    yield "shifted_at_p_dividing_N", Tuple(0,a,u(),0,b,u(),u(),0)
    yield "shifted_two_poles", Tuple(a,1,k,b,2,k,u(),n)
    yield "shifted_one_pole", Tuple(a,1,k,0,2,k,u(),n)
    for A, B in [(0,1),(1,0),(0,0)]:
        for s1,s2,h1,h2,l,N in product((0,1), repeat=6):
            yield "nonunit_mask", Tuple(s1,h1,A,s2,h2,B,l,N)


def summary(xs):
    xs = sorted(xs)
    return {"count":len(xs), "min":xs[0], "median":(xs[(len(xs)-1)//2]+xs[len(xs)//2])/2,
            "p90":xs[math.ceil(.9*len(xs))-1], "max":xs[-1],
            "rms":math.sqrt(math.fsum(x*x for x in xs)/len(xs))}


def composite_checks():
    rows = []
    for q, factors in [(1,[1]),(4,[4]),(8,[8]),(9,[9]),(12,[4,3]),(15,[3,5]),
                       (18,[2,9]),(25,[25]),(27,[27]),(45,[9,5]),(72,[8,9])]:
        for z in [Tuple(1,2,3,-3,4,5,2,14), Tuple(2,3,1,2,3,1,0,16),
                  Tuple(3,3,6,0,9,3,3,12), Tuple(0,0,0,0,0,0,0,0)]:
            f = fibre(q,z)
            exact = remainder([q*c for c in f], cyclotomic(q))
            assert exact == remainder(original(q,z), cyclotomic(q))
            # Multiply the locally twisted values embedded using zeta_d = zeta_q^(q/d).
            coeff = [1]+[0]*(q-1)
            for d in factors:
                comp = q//d
                local = fibre(d,z.twist(pow(comp,-1,d)))
                embed = [0]*q
                for r,c in enumerate(local):
                    embed[r*comp] = d*c
                coeff = convolve(coeff, embed)
            assert exact == remainder(coeff,cyclotomic(q))
            rows.append({"q":q,"prime_powers":factors if q>1 else [],"tuple":astuple(z),
                         "power_basis":exact})
    return rows


def exponents():
    ret = []
    for m in map(Fraction, ["1/4","3/8","1/2","5/8","3/4"]):
        excess = max(Fraction(0), Fraction(1,2)-m)
        diag = Fraction(3,4)+m/2+excess/2
        gen0 = Fraction(9,8)
        ret.append({"log_N_M":str(m), "zero_constant":str(diag),
                    "shift_constant_s0":str(diag+excess/2) if m <= Fraction(1,2) else "rapid tail",
                    "generic_zero_single_s":str(gen0),
                    "generic_shift_single_s":str(gen0+excess/2) if m <= Fraction(1,2) else "rapid tail",
                    "generic_shift_Fourier_l1_sqrt_Q":str(gen0+Fraction(1,4)+excess/2)
                    if m <= Fraction(1,2) else "rapid tail"})
    return ret


def experiment():
    seed = 5112026
    rng = random.Random(seed)
    primes = [p for p in range(53,510) if all(p%d for d in range(2,math.isqrt(p)+1))]
    sizes, geometric_sizes = defaultdict(list), defaultdict(list)
    digest = sha256()
    output, first = [], {}
    for p in primes:
        local = defaultdict(list)
        compared = 0
        for index,(case,z) in enumerate(cases(p,rng)):
            h = fibre(p,z)
            g = geometry(p,z)
            assert sum(h) == g.points
            assert g.constant == (sum(c != 0 for c in h) == 1)
            v = magnitude(h)
            assert v <= g.bound(p)+1e-6
            ratio = v/(p**1.5)
            sizes[g.name].append(ratio)
            local[g.name].append(ratio)
            if g.dimension >= 0:
                geometric_sizes[g.name].append(v/p**(1+g.dimension/2))
            coeff = prime_basis(h)
            record = [p,case,astuple(z),coeff]
            digest.update((json.dumps(record,separators=(",",":"))+"\n").encode())
            if g.name not in first:
                first[g.name] = {"p":p,"case":case,"tuple":astuple(z),"power_basis":coeff}
            if index == 0 or (p in (53,509) and case in
                              ("projective","shifted_ramanujan_pair","equal_A_B_only")):
                raw = original(p,z)
                # Each discarded pair runs once through all p residues as m varies.
                assert all(raw[t]-p*h[t] == (p-1)**2-g.points for t in range(p))
                compared += 1
        output.append({"p":p,"literal_triple_comparisons":compared,
                       "ratio_by_locus":{k:summary(v) for k,v in sorted(local.items())}})
    return {"schema":1, "seed":seed, "tuple_order":["s1","h1","k1","s2","h2","k2","ell","N"],
            "prime_count":len(primes), "prime_range_inclusive":[53,509], "tuples":sum(map(len,sizes.values())),
            "literal_prime_checks":sum(row["literal_triple_comparisons"] for row in output),
            "canonical_sha256":digest.hexdigest(), "exact_examples":first,
            "abs_over_p_to_3_over_2":{k:summary(v) for k,v in sorted(sizes.items())},
            "abs_over_orthogonality_factor_times_sqrt_fibre_scale":
                {k:summary(v) for k,v in sorted(geometric_sizes.items())},
            "per_prime":output, "composite_and_q1":composite_checks(),
            "model_exponents_up_to_N_epsilon":exponents()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true",help="recompute and compare results.json byte for byte")
    parser.add_argument("--exact",nargs=9,type=int,metavar=("q","s1","h1","k1","s2","h2","k2","ell","N"),
                        help="print integer power-basis coefficients in increasing degree")
    args = parser.parse_args()
    if args.exact:
        q,*values = args.exact
        if not 1 <= q <= 509:
            parser.error("the exact arithmetic backend supports 1 <= q <= 509")
        poly = [q*n for n in fibre(q,Tuple(*values))]
        print(json.dumps(remainder(poly,cyclotomic(q))))
        return
    data = experiment()
    payload = json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n"
    path = Path(__file__).with_name("results.json")
    if args.verify:
        if path.read_bytes() != payload.encode():
            raise SystemExit("results.json differs")
    else:
        path.write_text(payload,encoding="utf-8")
    print(f"{data['prime_count']} primes, {data['tuples']} tuples, "
          f"{data['literal_prime_checks']} literal prime checks, {len(data['composite_and_q1'])} other checks")
    print(f"exact coefficient stream SHA-256 {data['canonical_sha256']}")


if __name__ == "__main__":
    main()

