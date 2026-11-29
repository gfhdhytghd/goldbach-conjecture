#!/usr/bin/env python3
"""AF2 splice, exact envelope certificates and independent finite geometric reconstruction."""
import argparse
import json
import math
from fractions import Fraction as F
from functools import cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SIGMA = F(1, 256)
QUARTER = F(1, 4)
HALF = F(1, 2)


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


def exact_splice():
    """Nonconstant rational weights, including both endpoints of the mask."""
    records = []
    for Q in (8, 13, 24):
        for equal in (False, True):
            direct = expanded = mixed_before = mixed_after = F(0)
            full_right = small_left = F(0)
            count = transition = distinct = 0
            for q in range(1, Q + 1):
                psi = min(F(1), max(F(0), F(Q-2*q, max(Q//2, 1))))
                for j in range(q):
                    if math.gcd(j, q) != 1:
                        continue
                    weight = F((-1)**(q+j)*(j+3), q+1)
                    i, k, f = F(j-2, q), F(1-q, j+2), F(q+2*j, j+1)
                    left = i+k+f
                    pole = F(q-3, q+2)
                    right = left if equal else F(j*j-q, j+3)
                    other_pole = pole if equal else F(q+j+2, q+1)
                    zl, zr = other_pole*(left-pole), pole*(right-other_pole)
                    double = (left-pole)*(right-other_pole)
                    lhs = left*right-pole*other_pole
                    rhs = psi*(double+zl+zr)+(1-psi)*((i+k)*right+(f-pole)*right+zr)
                    assert lhs == rhs
                    assert psi*(zl+zr)+(1-psi)*zr == zr+psi*zl
                    if equal:
                        assert 2*psi*zr+(1-psi)*zr == zr+psi*zr
                    direct += weight*lhs
                    expanded += weight*rhs
                    mixed_before += weight*(psi*(zl+zr)+(1-psi)*zr)
                    mixed_after += weight*(zr+psi*zl)
                    full_right += weight*zr
                    small_left += weight*psi*zl
                    count += 1
                    transition += 0 < psi < 1
                    distinct += zl != zr
            assert direct == expanded and mixed_before == mixed_after == full_right+small_left
            assert transition and (equal or distinct)
            records.append(dict(Q=Q, identical_endpoints=equal, primitive_samples=count,
                                transition_samples=transition, distinct_mixed_pairs=distinct,
                                direct_minus_pole=str(direct), unweighted_right=str(full_right),
                                masked_left=str(small_left), combined_mixed=str(mixed_after)))
    return records


def prices(v, r, b, p):
    return dict(nonprincipal_large_g=r/2, proper_multiplier=v/4, head_and_zero=(v-r)/2,
                sparse_moduli=(HALF-v)/4, old_high=b/2-3*r/2-3*SIGMA,
                old_low=v/2-2*r-3*SIGMA, ac1_near=v/2-p)


def band(lam, a, p, z, retained=False):
    j = z if retained else max(F(0), z-lam)
    t = p+max(F(0), p-HALF)
    b0 = min(2*lam-j, t-2*j)
    bz = min(b0, t+p-a-j)
    return min(1+bz/2, 1+max(lam-j, 2*lam-a)/2)


def parameter_record(v, r, b, p, boundary=False):
    assert 0 < r < v and 0 < b < HALF and r+SIGMA < min(QUARTER, p) and p < v/2
    assert v < QUARTER or (boundary and v == QUARTER)
    s = prices(v, r, b, p)
    z = (b+HALF)/2
    assert b < z < HALF and p < F(3, 4)
    assert v <= 1-v and 1-v > HALF and z <= v+HALF
    # AD2 (18),(19), long prime allowed. Maximum over expanded high bands.
    worst = band(HALF, v, F(3, 4), z)
    assert worst == 1+(1-v)/2
    return dict(v=str(v), rho=str(r), beta=str(b), speed_cut=str(p),
                priced_savings={k: str(x) for k, x in s.items()},
                priced_minimum=str(min(s.values())), witness_level=str(z),
                high_band_exponent=str(worst), narrow_envelope_saving=str(1-worst))


def rational_lp():
    v = F(15, 64)
    canonical = parameter_record(v, SIGMA, F(59, 256), F(7, 64))
    assert canonical["priced_minimum"] == "1/512"
    # An affine identity in (constant, v, rho). The coefficients are nonnegative dual weights.
    large, old_low = (0, 0, HALF), (-3*SIGMA, HALF, -2)
    dual = tuple((4*x+y)/F(5) for x, y in zip(large, old_low))
    assert dual == (-3*SIGMA/5, F(1, 10), 0)
    def primal(x):
        s = x/10-3*SIGMA/5
        return parameter_record(x, 2*s, x-2*s, x/4, boundary=True)
    fixed, limit = primal(v), primal(QUARTER)
    fixed_speed = parameter_record(v, F(1, 64), F(7, 32), F(7, 64))
    assert fixed_speed["priced_minimum"] == fixed_speed["priced_savings"]["ac1_near"] == "1/128"
    assert fixed["priced_minimum"] == "27/1280" and limit["priced_minimum"] == "29/1280"
    # Every slack on the affine family is affine; endpoints certify the entire interval.
    for x, rec in ((v, fixed), (QUARTER, limit)):
        assert all(F(t) >= x/10-3*SIGMA/5 for t in rec["priced_savings"].values())
        assert 1-F(rec["high_band_exponent"]) == (x-1)/2
    # E_D <= 1+max(lambda-j,2*lambda-a)/2 <= 1+(1-v)/2 for all bands.
    # The two affine upper limits are verified at their corners, j>=0 only improves them.
    for x in (F(0), QUARTER):
        for lam in (F(0), HALF):
            for a in (x, 1-x):
                assert max(lam, 2*lam-a) <= 1-x
    assert limit["narrow_envelope_saving"] == "-3/8"
    return dict(sigma=str(SIGMA), canonical=canonical, fixed_vp_optimum=fixed_speed,
                fixed_v_optimum=fixed, open_v_boundary_only=limit,
                dual_weights=["4/5", "1/5"], dual_affine=list(map(str, dual)),
                narrow_positive_lp="infeasible for AD2 (19) on all expanded high bands",
                all_level_priced_supremum="29/1280 (not attained)",
                full_mixed_and_small_rows="logarithmic bounds, excluded from power-only objective")


def bump(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    inside = np.abs(x) < 1
    out[inside] = np.exp(1-1/(1-x[inside]**2))
    return out


def weight(x):
    return bump(16*(np.asarray(x)-0.5))


def omega(x):
    return bump(4*(np.asarray(x)-0.75))


def kernel(x, y):
    out = np.zeros_like(y, dtype=float)
    for j in range(1, math.floor(1/x)+1):
        z = x*j
        out += (omega(z)-omega(np.abs(y)/z))/z
    return out


def step(t):
    if t <= 0:
        return 1.0
    if t >= 1:
        return 0.0
    a, b = math.exp(-1/(1-t)), math.exp(-1/t)
    return a/(a+b)


def sieve(n):
    mu = np.ones(n+1, dtype=int)
    mu[0] = 0
    base = np.zeros(n+1, dtype=int)
    lam = np.zeros(n+1)
    composite = np.zeros(n+1, dtype=bool)
    for p in range(2, n+1):
        if composite[p]:
            continue
        composite[2*p::p] = True
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
        t = p
        while t <= n:
            base[t] = p
            lam[t] = math.log(p)
            t *= p
    return mu, base, lam


def rational_floor(n, num, den):
    low, high = 0, n+1
    power = n**num
    while high-low > 1:
        mid = (high+low)//2
        if mid**den <= power:
            low = mid
        else:
            high = mid
    return low


def vaughan(n, U, mu, base, lam):
    prime, power, direct = (np.zeros(n+1) for _ in range(3))
    direct[:U+1] = lam[:U+1]
    for a in range(1, n+1):
        if not mu[a]:
            continue
        if a <= U:
            direct[a::a] += mu[a]*np.log(np.arange(1, n//a+1))
        for p in range(2, n//a+1):
            if not base[p]:
                continue
            if a <= U and p <= U:
                direct[a*p::a*p] -= mu[a]*lam[p]
            elif a > U and p > U:
                (prime if base[p] == p else power)[a*p] += mu[a]*lam[p]
    full = direct.copy()
    for u in range(1, n+1):
        full[u::u] += prime[u]+power[u]
    np.testing.assert_allclose(full, lam, atol=2e-13)
    return prime, power, direct


@cache
def twin_product(limit):
    prime = np.ones(limit+1, dtype=bool)
    for p in range(2, math.isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = False
    p = np.flatnonzero(prime[3:])+3
    return float(np.exp(np.log1p(-1/(p.astype(float)-1)**2).sum()))


def ramanujan(q, mu):
    return np.array([sum(d*int(mu[q//d]) for d in divisors(math.gcd(q, j))) for j in range(q)])


def expanded_level_example():
    # Prime q=7; represent roots of unity by polynomials modulo 1+X+...+X^6.
    N, q, a, p, n, h, s = 64, 7, 3, 5, 31, 7, 3
    u = a*p
    U = rational_floor(N, 15, 64)
    assert min(a, p) > U and math.gcd(q, u) == 1 and u > 2*math.sqrt(N)*N**(-1/32)
    assert (s*u)**64 > 8**64*N**7 and (s*u)**256 > 8**256*N
    assert q**256 >= N**59 and math.gcd(q, h) > 1
    T = h*(N-n)
    coeffs = [0]*q
    for v in range(1, q):
        coeffs[(s*v+T*pow(v, -1, q)) % q] += 1
    reduced = [c-coeffs[-1] for c in coeffs[:-1]]
    assert reduced == [-1, 0, 0, 0, 0, 0]
    mu, base, _ = sieve(N)
    assert base[p] == p and base[n] == n and mu[a] != 0
    levels = divisors(math.gcd(q, h*u))
    masses = [int(mu[k])*reduced[0] for k in levels]
    assert levels == (1, 7) and masses == [-1, 1]
    return dict(N=N, q=q, a=a, prime=p, n=n, h=h, s=s, expanded_levels=list(levels),
                signed_kloosterman_coefficients=masses, restored=sum(masses))


def near(a, b):
    np.testing.assert_allclose(a, b, atol=2e-8, rtol=1e-10)


def regular(q, D, N, Uprime, cutoff, n, right, one_integral, x, mu, fast_level):
    """True-prime multiplier, G=1. M19 before the trace, with *expanded* levels.
    Sum all h in a residue via exact reverse Poisson, then subtract the literal h=0.
    The n-dependent kernel is present in each transform. No spectral eigenvalue data.
    """
    residues = np.arange(q)
    roots = np.exp(2j*np.pi*residues/q)
    units = [j for j in range(q) if math.gcd(j, q) == 1]
    inverses = np.array([pow(j, -1, q) for j in units])
    inv_phase = roots[(residues[:, None, None]*(N-n)[None, :, None]*inverses) % q]
    s = np.arange(1-q, q)
    xi = np.array([step(abs(j)/q) for j in s])
    traces = roots[(np.array(units)[:, None]*s) % q]*xi/q
    zero, slow, high, low = np.zeros(4, dtype=complex)
    for u in range(cutoff+1, 3*N//4+1):
        if not Uprime[u]:
            continue
        z = np.arange(1, N//u+1)
        z = z[weight(u*z/N) > 0]
        f = weight(u*z/N)[:, None]*kernel(x, (u*z[:, None]+n-N)/N)
        aliases = u/N*(roots[(-residues[:, None]*z) % q] @ f)
        aliases[0] -= one_integral
        # h=0 is removed even in a nonprimitive individual level.
        opened = np.einsum('hn,hnv,n->hv', aliases, inv_phase, right)
        amplitudes = (opened @ traces)*roots[(-s*u) % q]*Uprime[u]/u
        all_mask = np.gcd(residues*u, q) == 1
        high_mask = np.array([sum(int(mu[k]) for k in divisors(math.gcd(int(h)*u, q))
                                  if k >= fast_level) for h in residues])
        full = all_mask @ amplitudes
        old = np.abs(s)*u <= math.sqrt(N)*N**float(SIGMA)
        near_speed = np.abs(s)*u <= D*N**(7/64)
        lower = (old | near_speed) & (s != 0)
        fast = (s != 0) & ~lower
        zero += full[s == 0].sum()
        slow += full[lower].sum()
        high += (high_mask @ amplitudes)[fast].sum()
        low += ((all_mask.astype(int)-high_mask) @ amplitudes)[fast].sum()
    parts = np.array([zero, slow, high, low])
    near(parts.imag, 0)
    return parts.real


def finite_target(N, grid, collar):
    Q = math.sqrt(N)
    mu, base, lam = sieve(N)
    U = rational_floor(N, 15, 64)
    G = rational_floor(N, 1, 256)
    assert G == 1
    prime, power, direct = vaughan(N, U, mu, base, lam)
    high_cut = rational_floor(N, 59, 256)
    high_cut += high_cut**256 < N**59
    bcut = math.floor(2*Q*N**(-1/32))
    q1 = Q/math.log(2*N)**4 if collar == 'canonical' else Q/3
    ints = np.arange(N+1)
    w = weight(ints/N)
    m = ints[w > 0]
    n = ints[(w*lam) != 0]
    right = w[n]*lam[n]
    # Integrate the continuous pole and Track E's three trivial-zero densities in (11).
    y = (7+(np.arange(grid)+0.5)*2/grid)/16
    dy = 1/(8*grid)
    wy = weight(y)*dy
    Iw = float(wy @ weight(1-y))
    c = Q/float(omega(np.arange(1, math.isqrt(N)+1)/Q).sum())
    prime_factors = [p for p in divisors(N) if p > 2 and base[p] == p]
    euler_extra = math.prod((p-1)/(p-2) for p in prime_factors)
    euler_limit = 100000
    main = 2*twin_product(euler_limit)*euler_extra*Iw*N
    totals = dict.fromkeys(('local', 'full_minus_Z1', 'small_minus_Z1', 'small_Z2',
                            'direct_I', 'centered_large_g', 'proper_multiplier',
                            'short_multiplier', 'completion_zero', 'slow_union',
                            'fast_high_geometric', 'fast_low_geometric', 'finite_r1'), 0.0)
    pole_sum = physical_sum = local_corrections = 0.0
    rhs_pole = small_mixed = mixed_full_physical = mixed_small_physical = 0.0
    transition = 0
    collar_total = 0.0
    for q in range(1, math.isqrt(N)+1):
        x = q/Q
        eta = step(q/q1-1)
        psi = float(q <= q1) if collar == 'sharp_visible' else eta
        transition += 0 < eta < 1
        ram = ramanujan(q, mu)
        phi = int(ram[0])
        lead = int(mu[q])/phi
        norm = c/N
        km = kernel(x, (m[:, None]+n-N)/N)
        right_kernel = norm*((km*ram[(m[:, None]+n-N) % q]) @ right)*w[m]
        ss = float(lam[m] @ right_kernel)
        physical_sum += ss
        # The continuous grid is uniform; the kernel is constant on each antidiagonal.
        hdiag = kernel(x, -1/8+(np.arange(2*grid-1)+1)*dy)
        hyy = hdiag[np.arange(grid)[:, None]+np.arange(grid)]
        hyn = kernel(x, y[:, None]+n/N-1)
        int_n = wy @ hyn
        int_y = wy @ hyy
        pole = N*lead
        pp = norm*pole**2*ram[N % q]*(int_y @ wy)
        pole_sum += pp
        ps_weights = norm*pole*int_n*ram[(n-N) % q]
        ps = float(ps_weights @ right)
        proj = np.ones(len(n))
        for p in divisors(q):
            if base[p] == p and p > 1:
                proj[base[n] == p] = 0 if q % (p*p) == 0 else -1/(p-1)
        Dn = right*proj
        pd = float(ps_weights @ Dn)
        # Each column of T varies with y, the unit j appears only as e_q(j*shift).
        shifts = np.array([1, -1, 0])
        T = np.array([1/(2*y*(1-1/(N*y))), 1/(2*y*(1+1/(N*y))), -lead/y])*wy
        pt = norm*pole*(ram[(shifts-N) % q] @ (T @ int_y))
        tt = norm*((T @ hyy @ T.T)*ram[(shifts[:, None]+shifts-N) % q]).sum()
        dt = norm*((T @ hyn)*ram[(shifts[:, None]+n-N) % q]) @ Dn
        dt = float(dt.sum())
        dd = norm*Dn @ ((kernel(x, (n[:, None]+n-N)/N)*ram[(n[:, None]+n-N) % q]) @ Dn)
        z1 = pp-pt-pd
        z2 = pp-2*pt-2*pd+tt+2*dt+dd
        mixed, double = ps-pp, ss-2*ps+pp
        totals['full_minus_Z1'] -= z1
        totals['small_minus_Z1'] -= psi*z1
        totals['small_Z2'] += psi*z2
        loc = (1+psi)*(mixed+z1)+psi*(double-z2)
        # Independent expression using the original physical/local and trivial projections.
        near(loc, (1-psi)*(mixed+z1)+psi*(ss-dd-2*dt-tt))
        local_corrections += loc
        collar_total += (eta-psi)*(ss-ps)
        rhs_pole += (1-psi)*mixed
        small_mixed += 2*psi*mixed
        mixed_full_physical += mixed
        mixed_small_physical += psi*mixed
        totals['direct_I'] += (1-eta)*(direct[m] @ right_kernel)
        values = np.zeros((4, len(m)))
        for j, mj in enumerate(m):
            for u in divisors(int(mj)):
                if math.gcd(q, u) > G:
                    values[0, j] += prime[u]+power[u]
                else:
                    values[1, j] += power[u]
                    values[2 if u <= bcut else 3, j] += prime[u]
        tail, powers, short, active = values @ right_kernel
        totals['centered_large_g'] += (1-eta)*(tail-ps)
        totals['proper_multiplier'] += (1-eta)*powers
        totals['short_multiplier'] += (1-eta)*short
        near(ss, direct[m] @ right_kernel+tail+powers+short+active)
        if eta == 1:
            continue
        if q == 1:
            # The canonical asymptotic cut can be <1 at these finite N; here r=1 with small g.
            totals['finite_r1'] += (1-eta)*active
            continue
        D = Q
        while q < D/2:
            D /= 2
        parts = c*regular(q, D, N, prime, bcut, n, right, int_n, x, mu, high_cut)
        near(parts.sum(), active)
        for key, value in zip(('completion_zero', 'slow_union',
                               'fast_high_geometric', 'fast_low_geometric'), parts):
            totals[key] += (1-eta)*value
    totals['local'] = pole_sum-main+local_corrections+collar_total
    rep = float((w*lam) @ (w*lam)[::-1])
    prime_weight = np.where((base == ints) & (ints >= 2), w*lam, 0)
    pair_mass = float(prime_weight @ prime_weight[::-1])
    near(physical_sum, rep)
    near(small_mixed+rhs_pole, mixed_full_physical+mixed_small_physical)
    near(main+sum(totals.values()), rep)
    error = 2*euler_extra*Iw*N/(euler_limit-1)
    active_empty = 3*N//4 <= bcut
    if active_empty:
        assert all(totals[key] == 0 for key in ('completion_zero', 'slow_union',
                                                'fast_high_geometric', 'fast_low_geometric', 'finite_r1'))
    empty_value = 0.0 if active_empty else None
    return dict(N=N, U=U, V=U, G=G, level_cut=high_cut, short_b_cut=bcut, q1=q1,
                transition_moduli=transition, physical_collar=collar_total, cstar=c, singular_main_partial_product=main,
                main_euler_tail_allowance=error, main_pole_pair=pole_sum, physical_rep=rep,
                true_prime_mass=pair_mass, endpoint_proper_power=rep-pair_mass,
                full_physical_mixed=mixed_full_physical, small_physical_mixed=mixed_small_physical,
                critical_right_correction=rhs_pole, small_both_mixed=small_mixed,
                geometric_rows=totals, candidate_range_proves_empty=active_empty,
                spectral_off_and_truncation=empty_value, fast_high_spectral_mass=empty_value,
                isolated_low_level_spectral_mass=empty_value)


def rounded(x):
    if isinstance(x, dict):
        return {k: rounded(v) for k, v in x.items()}
    if isinstance(x, list):
        return [rounded(v) for v in x]
    if isinstance(x, float):
        return round(x, 8)+0.0
    return x


def generate(grid):
    return dict(exact=exact_splice(), expanded_level_example=expanded_level_example(), lp=rational_lp(),
                numerical={s: [rounded(finite_target(N, grid, s)) for N in (6, 144, 256, 400)]
                           for s in ('canonical', 'visible', 'sharp_visible')},
                conventions=dict(canonical='Q1=Q/log(2N)^4', visible='Q1=Q/3',
                                 sharp_visible='psi=1[q<=Q1], smooth eta on Q1<q<2Q1, collar grouped in local',
                                 critical='1-eta; eta=psi for a smooth split',
                                 trace='geometric inverse trace; fast rows include their spectral complements',
                                 main='prime Euler product through 100000, midpoint quadrature for w',
                                 null='individual spectral masses not evaluated by geometric inversion'))


def compare(expected, actual, path='root'):
    if isinstance(expected, dict):
        assert isinstance(actual, dict) and expected.keys() == actual.keys(), path
        for key in expected:
            compare(expected[key], actual[key], f'{path}.{key}')
    elif isinstance(expected, list):
        assert isinstance(actual, list) and len(expected) == len(actual), path
        for i, (x, y) in enumerate(zip(expected, actual)):
            compare(x, y, f'{path}[{i}]')
    elif isinstance(expected, float):
        assert isinstance(actual, float) and math.isclose(expected, actual, abs_tol=3e-7,
                                                        rel_tol=1e-10), (path, expected, actual)
    else:
        assert type(expected) is type(actual) and expected == actual, (path, expected, actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='recompute on a finer quadrature grid')
    args = parser.parse_args()
    output = HERE/'results.json'
    data = generate(2048 if args.verify else 1024)
    if args.verify:
        compare(json.loads(output.read_text()), data)
        print('Verified rational identities, primal/dual and obstruction certificates, and twelve finite ledgers.')
    else:
        output.write_text(json.dumps(data, allow_nan=False, indent=2)+'\n')


if __name__ == '__main__':
    main()
