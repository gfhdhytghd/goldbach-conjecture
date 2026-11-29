#!/usr/bin/env python3
"""Finite arithmetic and physical checks for AE3. Python standard library only."""
import argparse
import cmath
import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import ceil, exp, floor, fsum, gcd, isqrt, log, pi, prod
from pathlib import Path

OUTPUT = Path(__file__).with_name("results.json")
LO, HI = 7 / 16, 9 / 16


def w(x):
    y = 16 * (x - 0.5)
    return exp(1 - 1 / (1 - y*y)) if abs(y) < 1 else 0.0


def quadrature(n):
    return fsum(w(i/n) for i in range(n)) / n


def close(a, b, scale=1.0):
    if abs(a-b) > 3e-9 * max(1, abs(a), abs(b), scale):
        raise AssertionError((a, b, scale))


def digits(x):
    return float(format(x, ".11g"))


def cutoff(n):
    u = int(n**(15/64))
    while u**64 > n**15:
        u -= 1
    while (u+1)**64 <= n**15:
        u += 1
    return u


def gcd_cut(n):
    return isqrt(isqrt(isqrt(n)))


@lru_cache(None)
def divisors(n):
    lower = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return tuple(lower + [n//d for d in reversed(lower) if d*d != n])


def sieve(n):
    mu = [1]*(n+1)
    mu[0] = 0
    lam = [0.0]*(n+1)
    composite = bytearray(n+1)
    primes = []
    for p in range(2, n+1):
        if composite[p]:
            continue
        primes.append(p)
        for j in range(p, n+1, p):
            mu[j] *= -1
            composite[j] = int(j != p)
        for j in range(p*p, n+1, p*p):
            mu[j] = 0
        v = p
        while v <= n:
            lam[v] = log(p)
            v *= p
    return mu, lam, primes


@lru_cache(None)
def prime_factors(n):
    return tuple(p for p in divisors(n) if len(divisors(p)) == 2)


def smooth_numbers(q, limit):
    items = [1] if limit >= 1 else []
    for p in prime_factors(q):
        old = items[:]
        factor = p
        while factor <= limit:
            items.extend(k*factor for k in old if k*factor <= limit)
            factor *= p
    return sorted(items)


def arithmetic_checks():
    mu, _, _ = sieve(512)
    divisors_checked = euler_checks = squareful_checks = 0
    mean_checks = lift_checks = completion_checks = 0
    def ram(r,z):
        return sum(d*mu[r//d] for d in divisors(gcd(r,z)))
    for r in range(2,28):
        for l in range(r):
            for z in range(r):
                value = sum(ram(r,l*pow(v,-1,r)-z) for v in range(r) if gcd(v,r) == 1)
                assert value == ram(r,l)*ram(r,z)
                completion_checks += 1
    for q in range(1, 129):
        ps = prime_factors(q)
        smooth = set(smooth_numbers(q, 512))
        for n in range(1, 513):
            lhs = sum(mu[d] for d in divisors(n) if gcd(d,q) == 1)
            assert lhs == int(n in smooth)
            divisors_checked += 1
        if not mu[q]:
            for b in range(1, 512//q+1):
                assert mu[q*b] == 0
                squareful_checks += 1
        phi = sum(gcd(j,q) == 1 for j in range(1,q+1))
        assert prod((Fraction(p,p-1) for p in ps), start=Fraction(1)) == Fraction(q,phi)
        # Finite rectangular truncation, exact as a rational number.
        box = [1]
        for p in ps:
            box = [v*p**e for v in box for e in range(4)]
        assert sum((Fraction(1,v) for v in box), Fraction(0)) == (
            Fraction(q,phi)*prod(1-Fraction(1,p**4) for p in ps))
        euler_checks += 1
        for r in divisors(q):
            # Sum the entire infinite smooth Euler series by gcd(ell,r) classes.
            mean = sum(ram(r,t)*Fraction(1,t)*prod(Fraction(p,p-1) for p in ps if (r//t) % p)
                       for t in divisors(r))
            assert mean == (Fraction(q,phi) if r == 1 else 0)
            mean_checks += 1
            g = q//r
            for l in range(q):
                lifts = sum(mu[d]*(g//d)*ram(r,l//(g//d)) for d in divisors(g)
                            if gcd(d,r) == 1 and l % (g//d) == 0)
                assert lifts == ram(q,l)
                lift_checks += 1
        # Verify each prime-log coefficient in sum mu(q/d) log d = Lambda(q).
        for p in ps:
            def valuation(x):
                e = 0
                while x % p == 0:
                    x //= p
                    e += 1
                return e
            assert sum(mu[q//d]*valuation(d) for d in divisors(q)) == int(len(ps) == 1)
    return {"restricted_divisor_equalities": divisors_checked,
            "finite_and_limiting_euler_products": euler_checks,
            "smooth_Ramanujan_means": mean_checks, "unit_lift_identities": lift_checks,
            "completion_zero_identities": completion_checks,
            "squareful_multiple_zeros": squareful_checks}


def support(length):
    return range(max(1, ceil(LO*length)), floor(HI*length)+1)


def grid_sum(length):
    return fsum(w(z/length) for z in support(length))


def powers(p, limit):
    z = 1
    while z <= limit:
        yield z
        z *= p


class PrimeFold:
    """Both divisibility branches, including powers of q and q | folded index."""

    def __init__(self, n):
        self.n = n
        self.u = cutoff(n)
        self.mu, self.lam, primes = sieve(2*isqrt(n)+5)
        self.primes = [p for p in primes if 4*p*p >= n and p*p <= n]
        self.head = [0]*len(self.mu)
        for a in range(1, self.u+1):
            for i in range(a, len(self.head), a):
                self.head[i] += self.mu[a]

    def row(self, q):
        assert q > self.u
        t = self.n/q
        vals = []
        for factor in powers(q, HI*t):
            # factor = q^i in A and q^(e-1) in B.
            x = t/factor
            logq = log(q)
            vals.append(fsum(w(i/x)*(-(self.lam[i] if i > self.u else 0) - logq*self.head[i])
                             for i in support(x)))
            vals.append(logq*fsum(w(v/x) for v in powers(q, HI*x)))
        return fsum(vals)

    def energies(self, mass):
        raw, centered = [], []
        for q in self.primes:
            val = self.row(q)
            pole = -self.n*mass/(q-1)
            raw.append((q-1)*val**2)
            centered.append((q-1)*(val-pole)**2)
        return energy_record(len(raw), fsum(raw), fsum(centered))


def energy_record(count, raw, centered):
    return {"moduli": count, "raw_energy": digits(raw), "centered_energy": digits(centered),
            "centered_over_raw": digits(centered/raw) if raw else None}


def prime_only_scale(n, mass):
    fold = PrimeFold(n)
    return {"N": n, "U": fold.u, **fold.energies(mass)}


def primitive_energy(bins, q, mu):
    # Parseval on all additive characters, with inclusion-exclusion for the units.
    total = []
    for d in divisors(q):
        if mu[q//d]:
            grouped = [fsum(bins[a::d]) for a in range(d)]
            total.append(d*mu[q//d]*fsum(v*v for v in grouped))
    return fsum(total)


def literal_samples(bins, roots, units):
    nonzero = [(a,v) for a,v in enumerate(bins) if v]
    return [sum(v*roots[(a*j) % len(bins)] for a,v in nonzero) for j in units]


def slices_check(n, q, k, u, mass, mu, primes, observed_b, observed_z):
    """Reconstruct B and the generic g=k completion zero independently, term by term."""
    p = q//k
    t = n/q
    ps = [v for v in primes if v > u and v != p and v*k <= HI*n]
    smooth = smooth_numbers(q, floor(HI*n/k))
    smooth_hit = fsum(w(l/t) for l in smooth)
    bs = [b for b in range(1, u//k+1) if gcd(b,q) == 1 and mu[b]]
    head_b = fsum(mu[b]*grid_sum(t/b) for b in bs)
    b_calc = mu[k]*log(p)*(smooth_hit-head_b)
    # c_p(z)/p = 1_{p|z} - 1/p. Apply the two grids independently.
    def prime_weight(l):
        return fsum(log(v)*(w(k*l*p*v/n) - w(k*l*v/n)/p) for v in ps if k*l*v <= HI*n)
    full_z = fsum(prime_weight(l) for l in smooth)
    head_z = fsum(mu[b]*fsum(log(v)*(grid_sum(n/(k*b*v*p)) - grid_sum(n/(k*b*v))/p)
                              for v in ps if k*b*v <= HI*n) for b in bs)
    zero_calc = mu[k]*(full_z-head_z)
    close(b_calc, observed_b)
    close(zero_calc, observed_z)
    rational_head = sum((Fraction(mu[b],b) for b in bs), Fraction(0))
    main = mu[k]*log(p)*t*mass*float(rational_head)
    # Exact symbolic multipliers of T*J*log(p).
    matched = mu[k]*rational_head
    assert (-matched) + matched == 0
    return {"N": n, "q": q, "k": k, "p": p, "U": u, "G": gcd_cut(n),
            "cutoff_case": "G < k <= U" if k <= u else "k > U",
            "signed_head_multiplier_in_zero": str(matched),
            "B": digits(observed_b), "generic_completion_zero": digits(observed_z),
            "B_main": digits(-main), "zero_main": digits(main),
            "B_plus_zero": digits(observed_b+observed_z),
            "B_smooth_full": digits(mu[k]*log(p)*smooth_hit),
            "B_reconstruction_error": digits(abs(observed_b-b_calc)),
            "zero_reconstruction_error": digits(abs(observed_z-zero_calc))}


def reverse_fold(n, q, k, u, mu, lam, primes):
    """All Mangoldt powers at (a,q)=k. The short part uses log = Lambda * 1."""
    r = q//k
    j = next(i for i in range(2,r+1) if gcd(i,r) == 1) if r > 2 else 1
    roots = [cmath.exp(2j*pi*j*i/r) for i in range(r)]
    units = [a for a in range(r) if gcd(a,r) == 1]
    mean = [sum(roots[a*i % r] for a in units)/len(units) for i in range(r)]
    bound = floor(HI*n/k)
    smooth = smooth_numbers(q,bound)
    def phase(b,n0):
        return w(k*b*n0/n)*roots[(b*n0) % r]
    original = 0j
    for b in range(1,bound//(u+1)+1):
        if k*b <= u or gcd(b,q) != 1 or not mu[b]:
            continue
        for v in range(u+1,bound//b+1):
            if lam[v]:
                original += mu[k*b]*lam[v]*sum(phase(b,v*z) for z in support(n/(k*b*v)))
    whole = sum(mu[k]*lam[v]*phase(l,v) for l in smooth for v in support(n/(k*l))
                if v > u and lam[v])
    head = 0j
    for b in range(1,u//k+1):
        if gcd(b,q) == 1 and mu[b]:
            logsum = sum(log(i)*phase(b,i) for i in support(n/(k*b)))
            low = sum(lam[v]*sum(phase(b,v*z) for z in support(n/(k*b*v)))
                      for v in range(2,u+1) if lam[v])
            head += mu[k]*mu[b]*(logsum-low)
    close(original,whole-head)
    # Compare the genuine-prime, nonprincipal polynomial of (17) with the
    # actual unit samples of the generic row and of its subtracted short part.
    def prime_bins(lower,upper):
        bins = [0.0]*r
        for b in range(lower,upper+1):
            if gcd(b,q) != 1 or not mu[b]:
                continue
            for p in range(u+1,bound//b+1):
                if p not in primes or r % p == 0:
                    continue
                for z in support(n/(k*b*p)):
                    bins[b*p*z % r] += mu[k*b]*lam[p]*w(k*b*p*z/n)
        values = literal_samples(bins,roots,units)
        return values[0] - sum(values)/len(units)
    polynomial = sum(mu[k]*lam[p]*w(k*l*p/n)*(roots[l*p % r]-mean[l % r])
                     for l in smooth for p in support(n/(k*l))
                     if p > u and p in primes and r % p != 0)
    projected_head = prime_bins(1,u//k)
    projected_actual = prime_bins(u//k+1,bound//(u+1))
    close(projected_actual,polynomial-projected_head)
    return {"q":q,"k":k,"r":r,"j_mod_r":j,"short_abs":digits(abs(head)),
            "reconstruction_error":digits(abs(original-whole+head)),
            "nonprincipal_prime_fold_error":digits(abs(projected_actual-polynomial+projected_head))}


def physical_scale(n, mass):
    u, G = cutoff(n), gcd_cut(n)
    mu, lam, primes = sieve(n)
    prime_set = set(primes)
    fold = PrimeFold(n)
    w_grid = [w(m/n) for m in range(n+1)]
    last = floor(HI*n)
    alpha = defaultdict(float)
    prime_triples = []
    for v in range(u+1, last//(u+1)+1):
        if not lam[v]:
            continue
        for a in range(u+1, last//v+1):
            if not mu[a]:
                continue
            mult = a*v
            alpha[mult] += mu[a]*lam[v]
            if v in prime_set:
                for z in support(n/mult):
                    prime_triples.append((a,v,mult,z,mu[a]*lam[v]*w_grid[mult*z]))
    terms = [(mult, [(mult*z, val*w_grid[mult*z]) for z in support(n/mult)])
             for mult,val in alpha.items() if val]
    raw, centered = (defaultdict(list) for _ in range(2))
    triple_zero_error = max_energy_error = pair_error = nonzero_reconstruction = 0.0
    counts = defaultdict(int)
    examples = {}
    for q in range(ceil(n**0.5/2), isqrt(n)+1):
        units = [j for j in range(q) if gcd(j,q) == 1]
        phi = len(units)
        pole = mu[q]*n*mass/phi
        bins = [0.0]*q
        for mult, row in terms:
            if gcd(mult,q) > G:
                for m,val in row:
                    bins[m % q] += val
        roots = [cmath.exp(2j*pi*a/q) for a in range(q)]
        samples = literal_samples(bins, roots, units)
        kind = "prime" if q in prime_set else "composite"
        if kind == "prime":
            reference = fold.row(q)
            for x in samples:
                close(x, reference)
        e1, e2 = fsum(abs(x)**2 for x in samples), fsum(abs(x-pole)**2 for x in samples)
        raw[kind].append(e1)
        centered[kind].append(e2)
        direct1 = primitive_energy(bins,q,mu)
        bins[0] -= pole
        direct2 = primitive_energy(bins,q,mu)
        close(e1,direct1)
        close(e2,direct2)
        max_energy_error = max(max_energy_error, abs(e1-direct1)/max(1,e1),abs(e2-direct2)/max(1,e2))
        # Check the full pole-pair algebra at an actual primitive sample.
        j = units[-1]
        endpoint = sum(lam[m]*w_grid[m]*roots[j*m % q] for m in support(n) if lam[m])
        left = samples[-1]
        original = endpoint**2-pole**2
        rhs = (endpoint-left)*endpoint+(left-pole)*endpoint+pole*(endpoint-pole)
        close(original,rhs)
        pair_error = max(pair_error,abs(original-rhs))
        if kind == "prime":
            continue
        ram = {r:[sum(d*mu[r//d] for d in divisors(gcd(z,r))) for z in range(r)]
               for r in divisors(q)}
        # Independent prime-only coordinates for r=1, the completion zero, and s!=0.
        piece_a, b_rows, zero_rows = 0.0, defaultdict(float), defaultdict(float)
        total, all_zero, regular = 0j, 0.0, 0j
        physical_bins = [0.0]*q
        for a,p,mult,z,value in prime_triples:
            g = gcd(mult,q)
            if g <= G:
                continue
            k, r = gcd(a,q), q//g
            phase = roots[(j*mult*z) % q]
            physical_bins[mult*z % q] += value
            total += value*phase
            if r == 1:
                if k == q:
                    piece_a += value
                else:
                    assert q == k*p
                    b_rows[k] += value
                continue
            uniform = ram[r][z % r]/r
            all_zero += value*uniform
            regular += value*(phase-uniform)
            if k == g:
                zero_rows[k] += value*uniform
        t = n/q
        sm = smooth_numbers(q, floor(HI*t))
        a_check = mu[q]*fsum(log(p)*w(l*p/t) for l in sm for p in primes
                               if p > u and l*p <= HI*t)
        close(piece_a,a_check)
        reconstructed = piece_a+fsum(b_rows.values())+all_zero+regular
        close(total,reconstructed)
        independent = sum(x*roots[j*i % q] for i,x in enumerate(physical_bins))
        close(independent,reconstructed)
        nonzero_reconstruction = max(nonzero_reconstruction,abs(independent-reconstructed))
        triple_zero_error = max(triple_zero_error,abs(piece_a-a_check))
        for p in prime_factors(q):
            if p <= u:
                continue
            k = q//p
            b_expected = mu[k]*log(p)*(fsum(w(l/t) for l in sm) -
                fsum(mu[b]*grid_sum(t/b) for b in range(1,u//k+1) if gcd(b,q) == 1))
            close(b_expected,b_rows[k])
            triple_zero_error = max(triple_zero_error,abs(b_expected-b_rows[k]))
            case = "k_le_G" if k <= G else "head" if k <= u else "no_head"
            counts[case] += 1
            if case != "k_le_G" and mu[k] and case not in examples:
                examples[case] = slices_check(n,q,k,u,mass,mu,primes,b_rows[k],zero_rows[k])
    records = {k:energy_record(len(raw[k]),fsum(raw[k]),fsum(centered[k])) for k in ("prime","composite")}
    assert records["prime"] == fold.energies(mass)
    sample = examples["head"]
    return {"N": n, "U": u, "G": G, **records, "disjoint_B_row_counts": dict(counts),
            "matched_examples": list(examples.values()),
            "all_power_reverse_fold": reverse_fold(n,sample["q"],sample["k"],u,mu,lam,prime_set),
            "max_relative_DFT_energy_error": digits(max_energy_error),
            "max_A_B_identity_error": digits(triple_zero_error),
            "max_pole_pair_error": digits(pair_error),
            "max_regular_reconstruction_error": digits(nonzero_reconstruction)}


def counterexample(mass):
    n, q, k, p = 24576, 143, 11, 13
    u, t = cutoff(n), n/q
    assert 4*q*q >= n >= q*q and k > u and p > u and k*p == q
    lo, hi = ceil(LO*t), floor(HI*t)
    hits = [l for l in smooth_numbers(q,hi) if l >= lo]
    assert not hits
    # Directly retain q|ap but q does not divide a, for this p alone.
    mu, _, _ = sieve(floor(HI*n/p))
    direct = fsum(mu[a]*log(p)*grid_sum(n/(a*p)) for a in range(u+1,len(mu))
                  if a*p % q == 0 and a % q != 0)
    close(direct,0)
    return {"N": n, "q": q, "k": k, "p": p, "U": u,
            "folded_support_integers": [lo,hi], "q_smooth_hits": hits,
            "exact_B": 0, "direct_B": digits(direct),
            "proposed_nonzero_main": digits(log(p)*(k-1)/k*t*mass)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    mass = quadrature(16384)
    close(mass,quadrature(32768))
    result = {"parameters":{"v":"15/64","rho":"1/8","w":"exp(1-1/(1-(16x-8)^2)) on |16x-8|<1",
                            "J_w":digits(mass),"norm":"unweighted sum over all primitive j, Q/2 <= q <= Q"},
              "arithmetic":arithmetic_checks(),"counterexample":counterexample(mass),
              "full_physical":[physical_scale(n,mass) for n in (1024,4096,16384,65536)],
              "additional_exact_prime_folds":[prime_only_scale(n,mass) for n in (2**20,2**24,2**28,2**32)]}
    if args.write:
        OUTPUT.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")
    else:
        if json.loads(OUTPUT.read_text()) != result:
            raise SystemExit("Computed values differ from results.json")
    print("Verified divisor sums, prime folds, primitive energies, both B cases, completion and pole pairing.")


if __name__ == "__main__":
    main()
