"""Finite signed two-zero Farey sum. Use --find-zeros to regenerate the sign brackets."""
import argparse
import json
import math
from dataclasses import dataclass
from pathlib import Path

import flint
import numpy as np
from flint import arb, ctx, dirichlet_char
from numpy.polynomial.legendre import leggauss

HERE = Path(__file__).resolve().parent
Q = 60
BITS = 32
SCALE = 1 << BITS
ROOTS = 2
ETA = 1 / 8
TARGETS = [4096 + 502 * j for j in range(16)]


def primitive_family():
    return {(d, l): dirichlet_char(d, l)
            for d in range(1, Q + 1) for l in range(1, d + 1)
            if math.gcd(l, d) == 1 and dirichlet_char(d, l).is_primitive()}


def sign(chi, ticks):
    z = chi.hardy_z(arb(ticks) / SCALE)
    if not z.imag.contains(0):
        raise ArithmeticError("Hardy Z is not real")
    if z.real > 0:
        return 1
    if z.real < 0:
        return -1
    raise ArithmeticError("Indeterminate endpoint sign")


def find_brackets(chi):
    step = SCALE // 4
    left = 0
    before = sign(chi, left)
    brackets = []
    while len(brackets) < ROOTS and left < 48 * SCALE:
        right = left + step
        after = sign(chi, right)
        if before != after:
            lo, hi = left, right
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if sign(chi, mid) == before:
                    lo = mid
                else:
                    hi = mid
            brackets.append(lo)
        left, before = right, after
    if len(brackets) != ROOTS:
        raise ArithmeticError("Too few sign changes")
    return brackets


def read_zeros(family, regenerate):
    ctx.prec = 96
    path = HERE / "zero_brackets.json"
    if regenerate:
        records = [[d, l, *find_brackets(chi)] for (d, l), chi in family.items()]
        path.write_text(json.dumps({"denominator": SCALE, "records": records},
                                   separators=(",", ":")) + "\n")
    data = json.loads(path.read_text())
    assert data["denominator"] == SCALE
    table = {(d, l): ticks for d, l, *ticks in data["records"]}
    assert len(table) == len(data["records"]) and table.keys() == family.keys()
    ctx.prec = 128
    modes = {}
    ordinates = []
    for key, chi in family.items():
        ticks = table[key]
        assert len(ticks) == ROOTS and ticks[0] + 1 < ticks[1]
        labels = []
        for lo in ticks:
            assert lo > 0 and sign(chi, lo) != sign(chi, lo + 1)
            labels.append(len(ordinates) + 1)
            ordinates.append((lo + 0.5) / SCALE)
        modes[key] = labels
    return modes, np.array(ordinates)


def rule(order, lo, hi):
    x, weight = leggauss(order)
    return (lo + hi + (hi - lo) * x) / 2, weight * ((hi - lo) / 2)


def smoothstep(t):
    return t**3 * (10 + t * (-15 + 6 * t))


def mellin(gamma, xorder, lorder):
    lam, wl = rule(lorder, -ETA, ETA)
    values = np.zeros((len(gamma), len(lam)), dtype=complex)
    for lo, hi in [(1/8, 1/4), (1/4, 3/2), (3/2, 2)]:
        x, wx = rule(xorder, lo, hi)
        if lo == 1/8:
            wx *= smoothstep((x - lo) / (hi - lo))
        elif hi == 2:
            wx *= smoothstep((hi - x) / (hi - lo))
        transform = np.exp(1j * np.outer(gamma, np.log(x)))
        values += transform @ ((wx / np.sqrt(x))[:, None] * np.exp(2j*np.pi*np.outer(x, lam)))
    return values, wl * np.exp(-2j * np.pi * lam)


@dataclass
class Modulus:
    units: np.ndarray
    chars: np.ndarray
    gauss: np.ndarray
    ramanujan: np.ndarray
    labels: np.ndarray
    transform: np.ndarray
    kernel: np.ndarray
    codes: np.ndarray
    groups: np.ndarray
    cross: np.ndarray


def ramanujan_table(q):
    # c_q(v) = sum of d*mu(q/d) over divisors d of gcd(q,v).
    mu = [0, 1] + [0] * (q - 1)
    for n in range(2, q + 1):
        mu[n] = -sum(mu[d] for d in range(1, n) if n % d == 0)
    divisors = [d for d in range(1, q + 1) if q % d == 0]
    return np.array([sum(d * mu[q//d] for d in divisors if v % d == 0) for v in range(q)])


def modulus_data(q, family, modes, u, wl, size):
    units = np.array([a for a in range(q) if math.gcd(a, q) == 1])
    keys = [key for key in family if q % key[0] == 0]
    assert len(keys) == len(units)
    chars = np.array([[complex(family[key](int(a))) for a in units] for key in keys])
    phi = len(units)
    assert np.max(np.abs(chars @ chars.conj().T / phi - np.eye(phi))) < 1e-12
    additive = np.exp((2j*np.pi/q) * (np.outer(units, units) % q))
    coeff = additive @ chars.conj().T / phi
    assert np.max(np.abs(coeff @ chars - additive)) < 2e-13
    labels = []
    index = {key: j for j, key in enumerate(keys)}
    for d, l in keys:
        conjugate = (d, pow(l, -1, d) if d > 1 else 1)
        assert np.max(abs(chars[index[conjugate]] - chars[index[d, l]].conj())) < 1e-13
        labels.extend(modes[d, l])
        labels.extend(-j for j in modes[conjugate])
    labels = np.array(labels)
    # u[0] is unused; negative signed labels index conjugate-character negative ordinates.
    transform = u[labels]
    kernel = (transform * wl) @ transform.T
    i, j = np.meshgrid(labels, labels, indexing="ij")
    codes = (np.minimum(i,j) + size) * (2*size+1) + (np.maximum(i,j) + size) + 1
    codes[i == -j] = 0
    groups = np.repeat(np.arange(phi), 2 * ROOTS)
    cross = groups[:, None] != groups[None, :]
    return Modulus(units, chars, coeff, ramanujan_table(q), labels, transform, kernel, codes, groups, cross)


def squared_norm(values):
    return float(np.vdot(values, values).real)


def summarize(parts, masks, group_ids, phase_by_group):
    selected = parts[masks]
    grouped = (np.bincount(group_ids[masks], weights=selected.real, minlength=len(phase_by_group))
               + 1j*np.bincount(group_ids[masks], weights=selected.imag, minlength=len(phase_by_group)))
    signed = grouped @ phase_by_group
    centered = signed - grouped[0]
    assert abs(signed.imag) < 2e-10 and abs(grouped[0].imag) < 2e-10
    independent = math.sqrt(squared_norm(selected))
    group_rms = math.sqrt(squared_norm(grouped[1:]))
    # The fixed cutoff removes near-zero Gauss or kernel factors before taking arguments.
    amplitude = np.abs(selected)
    keep = amplitude >= 1e-9
    kept_ids = group_ids[masks][keep]
    unit_phases = selected[keep] / amplitude[keep] * phase_by_group[kept_ids]
    return {"signed": float(signed.real), "ordered_term_rms": independent,
            "unit_phase_count": int(keep.sum()),
            "unit_phase_ratio": float(abs(unit_phases.sum()) / math.sqrt(keep.sum())),
            "ordered_term_ratio": float(abs(signed) / independent),
            "phase_mean": float(grouped[0].real), "centered_rms": group_rms,
            "centered_ratio": float(centered.real / group_rms)}


def plot_results(rows, destination):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    targets = [row["N"] for row in rows]
    fig, ax = plt.subplots(figsize=(7.3, 3.5), layout="constrained")
    ax.axhspan(-1, 1, color="#e6ecf3")
    ax.axhline(0, linewidth=0.9, color="#59667a")
    for key, label, marker, color in [("all", "All character pairs", "o", "#173c70"),
                                     ("distinct_characters", "Distinct characters", "x", "#b44720")]:
        values = [row[key]["centered_ratio"] for row in rows]
        ax.scatter(targets, values, label=label, marker=marker, color=color, s=32, zorder=3)
    ax.set(xlabel="Even target N", ylabel="Signed sum in grouped RMS units",
           ylim=(-3, 3.7), xticks=[targets[j] for j in [0, 4, 8, 12, 15]])
    ax.grid(axis="y", linewidth=0.5, color="#aab3be", alpha=0.65)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(loc="upper left", ncols=2, frameon=False, fontsize=9)
    fig.savefig(destination, dpi=180)
    plt.close(fig)


def run(regenerate, output, plot):
    family = primitive_family()
    modes, ordinates = read_zeros(family, regenerate)
    size = len(ordinates)
    gammas = np.r_[0., ordinates, -ordinates[::-1]]
    u, wl = mellin(gammas, 64, 24)
    u2, wl2 = mellin(gammas, 96, 36)
    blocks = []
    kernel_delta = 0.
    for q in range(1, Q + 1):
        block = modulus_data(q, family, modes, u, wl, size)
        labels = block.labels
        finer = (u2[labels] * wl2) @ u2[labels].T
        kernel_delta = max(kernel_delta, float(np.max(abs(finer - block.kernel))))
        blocks.append(block)
    assert kernel_delta < 2e-12
    codes, inverse = np.unique(np.concatenate([b.codes.ravel() for b in blocks]), return_inverse=True)
    assert codes[0] == 0
    i = (codes[1:] - 1) // (2*size+1) - size
    j = (codes[1:] - 1) % (2*size+1) - size
    freq = np.r_[0., gammas[i] + gammas[j]]
    cross = np.concatenate([b.cross.ravel() for b in blocks])
    rows = []
    max_direct_delta = 0.
    max_ramanujan_delta = 0.
    for n in TARGETS:
        factors = np.exp(1j * gammas * math.log(n))
        observed = []
        centered_moduli = []
        direct = 0j
        for q, b in enumerate(blocks, 1):
            additive = np.exp((-2j*np.pi/q) * ((b.units*n) % q))
            char_pair = (b.gauss.T * additive) @ b.gauss
            residues = (b.units[:, None] + b.units[None, :] - n) % q
            ram_pair = (b.chars.conj() @ b.ramanujan[residues] @ b.chars.conj().T) / len(b.units)**2
            max_ramanujan_delta = max(max_ramanujan_delta, float(np.max(abs(char_pair - ram_pair))))
            weights = b.kernel * char_pair[b.groups[:, None], b.groups]
            observed.append(weights.ravel())
            modes_at_n = b.transform * factors[b.labels, None]
            signal = modes_at_n.reshape(len(b.units), 2*ROOTS, -1).sum(axis=1)
            arc_value = additive @ ((b.gauss @ signal)**2 @ wl)
            direct += arc_value
            centered_moduli.append(arc_value - weights[b.codes == 0].sum())
        parts = np.concatenate(observed)
        phase = np.exp(1j * freq * math.log(n))
        all_terms = summarize(parts, np.ones_like(cross), inverse, phase)
        different = summarize(parts, cross, inverse, phase)
        max_direct_delta = max(max_direct_delta, abs(direct - all_terms["signed"]))
        mod_rms = math.sqrt(squared_norm(np.asarray(centered_moduli)))
        rows.append({"N": n, "all": all_terms, "distinct_characters": different,
                     "centered_modulus_ratio": float(sum(centered_moduli).real / mod_rms)})
    assert max_direct_delta < 2e-9 and max_ramanujan_delta < 1e-12
    result = {"moduli": Q, "primitive_characters": len(family), "positive_brackets": size,
              "bracket_width": 1/SCALE, "flint": flint.__version__, "sign_precision_bits": ctx.prec,
              "induced_character_occurrences": sum(len(b.units) for b in blocks),
              "ordered_mode_pairs_including_zero_coefficients": int(len(inverse)),
              "distinct_character_mode_pairs_including_zero_coefficients": int(cross.sum()),
              "max_kernel_quadrature_change": kernel_delta,
              "max_direct_square_discrepancy": max_direct_delta,
              "max_ramanujan_coefficient_discrepancy": max_ramanujan_delta, "rows": rows}
    output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    if plot is not None:
        plot_results(rows, plot)
    print(f"{len(family)} primitive characters, {size} positive brackets, {len(rows)} targets")
    print(f"kernel change {kernel_delta:.2e}, direct square discrepancy {max_direct_delta:.2e}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--find-zeros", action="store_true")
    parser.add_argument("--output", type=Path, default=HERE / "results.json")
    parser.add_argument("--plot", type=Path, help="save the signed phase comparison as a PNG")
    options = parser.parse_args()
    run(options.find_zeros, options.output, options.plot)
