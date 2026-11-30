"""Directed enclosures for the signed trace and the infinite-dimensional even compression.

Run with --verify to reconstruct the JSON from the target integers. NumPy binary64
interval primitives and the prime-power sieve are shared with AJ1/AK1 (read-only).
Floating tridiagonal solves propose witnesses. Interval tests certify each witness.
"""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "wave17_1plus1_liliu_subspace_projection"))
from window_operator_lab import (Interval, PI, box, density, enclosing_log, exponential,
                                 log_exact, mangoldt, norm_ratio, np, prefix, reduce_bounds)


def rounded(interval, places=9):
    scale = 10**places

    def endpoint(number, lower):
        value = Fraction.from_float(float(number)) * scale
        ticks = math.floor(value) if lower else math.ceil(value)
        whole, decimals = divmod(abs(ticks), scale)
        return f"{'-' if ticks < 0 else ''}{whole}.{decimals:0{places}d}"

    assert np.all(interval.lo <= interval.hi)
    return [endpoint(interval.lo, True), endpoint(interval.hi, False)]


def bounds(low, high):
    return Interval(low.lo, high.hi)


def mid(x):
    return (x.lo + x.hi) / 2


def half_atoms(n):
    bases = mangoldt(2*n//3, n)
    q = np.arange(n//2+1, 2*n//3+1, dtype=np.int64)
    q = q[(bases[q] != 0) & (bases[n-q] != 0)]
    # A possible endpoint n/3 is a nonunit. Order points from the Dirichlet end.
    assert np.all(3*q < 2*n)
    q = q[::-1]
    genuine = (bases[q] == q) & (bases[n-q] == n-q)
    return q, log_exact(bases[q])*log_exact(bases[n-q])/n, genuine


def weight(n, x):
    l = enclosing_log(n*x)
    return exponential(-2*l/log_exact(n)) + exponential(-l/4)


def overlap(n, u):
    """N <k_(Nu),k_(N(1-u))>, on the right half."""
    b = box(2)/3
    total = box(0)
    for gamma in (box(2)/log_exact(n), box(1)/4):
        def primitive(t):
            return exponential(-gamma*enclosing_log(n*t))/t.sq()
        total = total + (primitive(u)-primitive(b))/(2+gamma)
    return (u*(1-u)).sqrt()*total


def trace(n, s, q, atom):
    k = 32768
    u = box(3*k+np.arange(k+1))/(6*k)
    sample = overlap(n, u)
    coarse = bounds(reduce_bounds(sample[1:]), reduce_bounds(sample[:-1]))/(6*k)
    trapezoid = reduce_bounds(sample[1:] + sample[:-1])/(12*k)
    error = box(16)/(12*216*k*k)
    integral = trapezoid.inflate(error.hi)
    assert coarse.lo <= integral.lo <= integral.hi <= coarse.hi
    cont = 4*PI*s*integral
    disc = 4*PI*reduce_bounds(atom*overlap(n, box(q)/n))
    return cont, disc, cont-disc


def half_mesh(n, q, atom, cells):
    den = 6*cells*n
    assert den < 2**53
    locations = cells*(4*n-6*q)
    ticks = np.union1d(n*np.arange(cells+1, dtype=np.int64), locations)
    t = box(ticks)/den
    h = box(np.diff(ticks))/den
    u = box(2)/3-t
    v = 1-u

    def coefficients(x):
        l = enclosing_log(n*x)
        gamma = box(2)/log_exact(n)
        a, b = exponential(-gamma*l), exponential(-l/4)
        w = a+b
        elasticity = (gamma*a+b/4)/w
        return x.sq()/w, (box(3)/4+elasticity/2)/w

    pu, vu = coefficients(bounds(u[1:], u[:-1]))
    pv, vv = coefficients(bounds(v[:-1], v[1:]))
    idx = np.searchsorted(ticks, locations)
    assert np.array_equal(ticks[idx], locations) and np.all(idx > 0)
    lo = np.zeros(len(ticks))
    hi = np.zeros(len(ticks))
    lo[idx], hi[idx] = atom.lo, atom.hi
    return h, (pu+pv)/2, (vu+vv)/2, Interval(lo, hi)


def join(a, b):
    return Interval(np.r_[a.lo, b.lo], np.r_[a.hi, b.hi])


def neumann_solution(h, p, pot):
    """Positive ordered transfer from midpoint to Dirichlet end for (r,p r')."""
    # In the increasing physical coordinate the system has two positive
    # off-diagonals 1/p and pot. Its ordered exponential is entrywise monotone.
    step, invp, v = h[::-1], box(1)/p[::-1], pot[::-1]
    z = step.sq()*invp*v
    assert np.all(z.lo >= 0) and np.all(z.hi < 1)
    # cosh(sqrt(z)) and sinh(sqrt(z))/sqrt(z), with an outward positive tail.
    tail = Interval(np.zeros(len(z.lo)), z.sq().hi)
    a = d = 1+z/2+tail
    b = step*invp*(1+z/6+tail)
    c = step*v*(1+z/6+tail)
    offset = 1
    while offset < len(z.lo):
        i, j = slice(offset, None), slice(None, -offset)
        a, b, c, d = (join(old[:offset], new) for old, new in (
            (a, a[i]*a[j]+b[i]*c[j]), (b, a[i]*b[j]+b[i]*d[j]),
            (c, c[i]*a[j]+d[i]*c[j]), (d, c[i]*b[j]+d[i]*d[j])))
        offset *= 2
    # Apply each prefix to the exact midpoint data (1,0), then reverse.
    return join(box(1), a)[::-1], join(box(0), c)[::-1]


def even_hs(h, p, pot, atom, s):
    r, flux = neumann_solution(h, p, pot)
    gradient = bounds(flux[1:], flux[:-1])/p
    rise = h*gradient
    # r(t) is bounded by two affine functions starting from its right value.
    cont = s*h*(r[1:].sq()+r[1:]*rise+rise.sq()/3)
    cont0 = prefix(cont[::-1])[::-1]
    cont1 = join(cont0[1:], box(0))
    tail = prefix((atom[1:]*r[1:].sq())[::-1])[::-1]
    v0, v1 = cont0-tail, cont1-tail
    # Green's function after conjugation is R(min(t,u)), R'=1/(p*r^2).
    dr = h/(p*bounds(r[1:], r[:-1]).sq())
    cumulative = prefix(dr)
    r0 = join(box(0), cumulative[:-1])
    r1 = r0+dr
    # Lower and upper affine envelopes for R give cubic Simpson integrals
    # for the affine interpolant of the signed tail on each open cell.
    cubic = r0*v0.sq()+4*((r0+r1)/2)*((v0+v1)/2).sq()+r1*v1.sq()
    affine_norm = reduce_bounds(dr*cubic/3).sqrt()
    point_error = s*h.sq()*r[:-1]*gradient/4
    norm_error = box(point_error.hi.max())*cumulative[-1]
    return 2*PI*affine_norm.inflate(norm_error.hi)


def tridiagonal(x, stiffness, mass, atoms, right_fixed):
    """Untrusted floating diagonalization of x K - B, omitting the fixed first node."""
    cell_diag = x*stiffness-mass/3
    diagonal = cell_diag+np.r_[cell_diag[1:], 0]+atoms[1:]
    off = -x*stiffness[1:]-mass[1:]/6
    return (diagonal[:-1], off[:-1]) if right_fixed else (diagonal, off)


def factor(diag, off):
    d = diag.copy()
    for j, v in enumerate(off):
        if d[j] <= 0:
            return None
        d[j+1] -= (v/d[j])*v
    return d if d[-1] > 0 else None


def propose(stiffness, mass, potential_mass, atoms, right_fixed=False):
    # SPD tests locate the Ritz value. Only the subsequent interval proof is used.
    k, m, v, a = map(mid, (stiffness, mass, potential_mass, atoms))
    low, high = 0.0, 1.0
    assert factor(*tridiagonal(high, k, m-high*v, a, right_fixed)) is not None
    for _ in range(43):
        x = (low+high)/2
        if factor(*tridiagonal(x, k, m-x*v, a, right_fixed)) is None:
            low = x
        else:
            high = x
    return high


def witness(x, k, m, a, right_fixed):
    d, off = tridiagonal(x, mid(k), mid(m), mid(a), right_fixed)
    piv = factor(d, off)
    if piv is None:
        return None
    z = np.ones(len(d))
    for j, v in enumerate(off):
        z[j+1] -= (v/piv[j])*z[j]
    z[-1] /= piv[-1]
    for j in reversed(range(len(off))):
        z[j] = (z[j]-off[j]*z[j+1])/piv[j]
    if not np.all(np.isfinite(z)) or np.any(z <= 0):
        return None
    z = np.r_[0, z/np.max(z)]
    return box(np.r_[z, 0] if right_fixed else z)


def top(h, p, pot, atom, s, right_fixed=False):
    """Enclose the physical largest positive eigenvalue, including the bubble space."""
    k = box(p.lo)/h
    mass = s*h
    vl = box(pot.lo)*h
    candidate = propose(k, mass, vl, atom, right_fixed)
    for extra in (0.0001, 0.0005, 0.002, 0.01, 0.04):
        upper = candidate*(1+extra)
        effective = mass-upper*vl
        assert np.all(effective.lo > 0)
        z = witness(upper, k, effective, atom, right_fixed)
        if z is None:
            continue
        left, right = z[:-1], z[1:]
        flux = upper*k*(right-left)
        right_row = flux-effective*(left+2*right)/6
        left_row = -flux-effective*(2*left+right)/6
        neighbors = Interval(np.r_[left_row.lo[1:], 0], np.r_[left_row.hi[1:], 0])
        residual = right_row + neighbors + atom[1:]*right
        free = residual[:-1] if right_fixed else residual
        if np.all(free.lo > 0):
            break
    else:
        raise ArithmeticError("failed interval M-matrix test")
    # Off-diagonals are negative. diag(z) M diag(z) is strictly diagonally dominant.
    local_mass = h*(left.sq()+left*right+right.sq())/3
    num = reduce_bounds(s*local_mass-atom[1:]*right.sq())
    energy = reduce_bounds((p/h)*(right-left).sq()+pot*local_mass)
    ritz = num/energy
    assert ritz.lo > 0
    # The remainder of the nodal interpolant vanishes at every arithmetic atom.
    pmin = box(p.lo.min())
    hmax = box(h.hi.max())
    cross = s*hmax/(3*PI.sq()*pmin)
    small = s*hmax.sq()/(PI.sq()*pmin)
    assert upper > small.hi
    cap = box(upper)+cross.sq()/(upper-small)
    return 2*PI*bounds(ritz, cap)


def continuum(n, cells):
    """Uniform arithmetic-free grid. Impose one interior zero to enclose mode two."""
    empty = np.empty(0, dtype=np.int64)
    h, p, pot, zeros = half_mesh(n, empty, box(empty), cells)
    first = top(h, p, pot, zeros, box(1))
    # Left first eigenvalue increases and right first eigenvalue decreases as
    # the partition point moves to the right (compact-operator convention).
    def guess(i, left):
        seg = slice(None, i) if left else slice(i, None)
        nodes = slice(None, i+1) if left else slice(i, None)
        width = h[seg]
        return propose(box(p[seg].lo)/width, width, box(pot[seg].lo)*width,
                       zeros[nodes], right_fixed=left)

    lo, hi = 1, len(h.lo)-1
    while hi-lo > 1:
        i = (lo+hi)//2
        if guess(i, True) < guess(i, False):
            lo = i
        else:
            hi = i
    i = hi
    left = top(h[:i], p[:i], pot[:i], zeros[:i+1], box(1), right_fixed=True)
    right = top(h[i:], p[i:], pot[i:], zeros[i:], box(1))
    return first, Interval(min(left.lo, right.lo), max(left.hi, right.hi)), i


def calculate(n):
    s = density(n)
    q, weights, genuine = half_atoms(n)
    l = log_exact(n)
    delta = (s*l.sq()*l/n).sqrt()
    continuous_trace, discrete_trace, signed_trace = trace(n, s, q, weights)
    cells = 2048
    h, p, pot, atom = half_mesh(n, q, weights, cells)
    hs = even_hs(h, p, pot, atom, s)
    eigen = top(h, p, pot, atom, s)
    model, second, split = continuum(n, cells)
    relative = eigen/(s*model)
    assert 0 < relative.lo <= relative.hi < 1
    bad = reduce_bounds(2*weights[~genuine])
    ground_lower = s*(1-relative)/20
    assert bad.hi < ground_lower.lo
    prime = int(q[genuine][-1])
    assert 0 < hs.lo <= hs.hi < delta.lo and eigen.lo <= hs.hi
    _, window_hs, _, _, _ = norm_ratio(n, 32768 if n in (32768, 33646) else 2048)
    assert hs.hi < window_hs.lo and window_hs.hi < 1
    log_error = window_hs.sq()/(2*(1-window_hs))
    determinant = exponential(bounds(-signed_trace-log_error, -signed_trace))
    return {"N": n, "ordered_interior_atoms": 2*len(q), "half_mesh_cells": len(h.lo),
            "ordered_genuine_pairs": 2*int(np.count_nonzero(genuine)),
            "ordered_pairs_with_proper_power": 2*int(np.count_nonzero(~genuine)),
            "proper_power_mass_over_N": rounded(bad),
            "ground_mass_lower_from_contraction": rounded(ground_lower)[0],
            "genuine_witness": [n-prime, prime],
            "trace_win_cont": rounded(continuous_trace),
            "trace_win_disc_signed_subtrahend": rounded(discrete_trace),
            "trace_win": rounded(signed_trace), "even_HS_over_delta": rounded(hs/delta),
            "positive_top_over_S": rounded(eigen/s), "Lambda_star": rounded(model),
            "continuum_second_over_S": rounded(second), "continuum_split_index": split,
            "positive_top_over_ground": rounded(relative), "ordinary_det_win_at_1": rounded(determinant)}


def run():
    targets = sorted({2**j for j in range(15, 21)} |
                     {22028, 23100, 30030, 33646, 510510, 1021020, 100000, 300000,
                      1000000, 999998, 1999966})
    weight_max = exponential(-2+log_exact(3)/5)+exponential(-box(5)/2+log_exact(3)/4)
    assert weight_max.hi < (box(277)/1000).lo
    rows = [calculate(n) for n in targets]
    return {"method": "dyadic outward bounds; signed diagonal trace; positive Green transfers; certified Ritz witnesses with full-space remainder and two-domain enclosure of mode two",
            "W_uniform_upper_at_L_10": rounded(weight_max),
            "uniform_nuclear_majorant": rounded((7*PI/8)*weight_max*(215+box(1)/3)),
            "moduli": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    data = run()
    path = HERE/"results.json"
    if args.verify:
        if json.loads(path.read_text()) != data:
            raise SystemExit("recomputed enclosures differ from results.json")
        print("Verified trace, even HS, two continuum modes, signed top, ordinary determinant and prime budgets for all 17 moduli.")
    else:
        path.write_text(json.dumps(data, indent=2)+"\n")
    for row in data["moduli"]:
        if row["N"] in (32768, 33646):
            print(row["N"], row["trace_win"], row["even_HS_over_delta"], row["positive_top_over_ground"])
