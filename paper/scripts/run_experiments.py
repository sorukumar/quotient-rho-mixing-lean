#!/usr/bin/env python3
"""Numerical validation for the quotient Pollard-rho paper.

Two experiments, both exact (no Monte Carlo):

  A. Stationary ramp law.  For a prime r, Lambda = {+1,-1} and the min-rep
     section, build the exact N x N quotient kernel P of a k-adding walk whose
     addends lie in range(rep) with probability p, compute its stationary
     distribution pi, and compare pi/mu_orb against the continuum prediction
     rho_p(x) = 1 + (2p-1)(2x-1).  Also compares the collision factor
     kappa = int rho_p^2 and the total-variation bias |2p-1|/4.

  B. Tightness of the contraction constant.  Compute the exact operator norm
     || Q_0 P Q_0 ||_{L^2(mu_orb)} as the top singular value of the similarity
     conjugate B(T)_{u,v} = sqrt(mu(u)/mu(v)) T(u,v), and compare it against
     lambda_Cay(R) and sqrt(m) lambda_Cay(R) over 54 configurations
     (m in {2,3,6}, two primes, three addend counts, three addend pools).

Outputs (written next to this script, under ../figures/):
    fig1_ramp.pdf, fig2_gap.pdf        vector figures used in the paper
    ramp_table.tex, gap_table.tex      LaTeX fragments with the same numbers

Usage:  python3 run_experiments.py [--quick]

Requires numpy, scipy, matplotlib.  Runtime is a few minutes on one core.
"""

from __future__ import annotations

import argparse
import logging
import os
import random

import numpy as np
import scipy.sparse as sp
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.normpath(os.path.join(HERE, os.pardir, "figures"))


# --------------------------------------------------------------------------
# Typography: Computer Modern, to match the pdfLaTeX document.
# --------------------------------------------------------------------------
def set_style() -> None:
    logging.getLogger("fontTools").setLevel(logging.ERROR)
    logging.getLogger("fontTools.subset").setLevel(logging.ERROR)
    logging.getLogger("fontTools.ttLib").setLevel(logging.ERROR)
    matplotlib.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["cmr10", "CMU Serif", "DejaVu Serif"],
            "mathtext.fontset": "cm",
            "mathtext.rm": "serif",
            "axes.unicode_minus": False,
            "axes.formatter.use_mathtext": True,
            "font.size": 9,
            "axes.labelsize": 9,
            "axes.titlesize": 9,
            "legend.fontsize": 8,
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
            "axes.linewidth": 0.6,
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.direction": "in",
            "ytick.direction": "in",
            "xtick.top": True,
            "ytick.right": True,
            "legend.frameon": False,
            "lines.linewidth": 1.0,
            "pdf.fonttype": 42,
            "pdf.compression": 9,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.02,
        }
    )


# --------------------------------------------------------------------------
# Orbit bookkeeping for a general automorphism subgroup Lambda of order m.
# --------------------------------------------------------------------------
def unit_subgroup(r: int, m: int) -> list[int]:
    """The unique order-m subgroup of (Z/rZ)^*, as a list of residues."""
    if m == 1:
        return [1]
    for g in range(2, r):
        if pow(g, m, r) == 1 and all(pow(g, d, r) != 1 for d in range(1, m)):
            return [pow(g, i, r) % r for i in range(m)]
    raise ValueError(f"no element of order {m} modulo {r}")


def orbit_data(r: int, m: int):
    """Min-rep section data: orbit index per residue, min-reps, orbit sizes."""
    lam = unit_subgroup(r, m)
    idx = {}
    reps: list[int] = []
    sizes: list[int] = []
    for x in range(r):
        if x in idx:
            continue
        orb = {(g * x) % r for g in lam}
        j = len(reps)
        for y in orb:
            idx[y] = j
        reps.append(min(orb))
        sizes.append(len(orb))
    mu = np.array(sizes, dtype=float) / r
    return lam, idx, np.array(reps), mu


def lambda_cay(r: int, R) -> float:
    """lambda_Cay(R) = max_{a != 0} |(1/k) sum_j chi_a(R_j)|, computed exactly."""
    Rv = np.asarray(R, dtype=np.int64) % r
    a = np.arange(1, r, dtype=np.int64)
    ang = (2.0 * np.pi / r) * ((a[:, None] * Rv[None, :]) % r)
    return float(np.abs(np.exp(1j * ang).mean(axis=1)).max())


# --------------------------------------------------------------------------
# Experiment A: the stationary ramp law.
# --------------------------------------------------------------------------
def ramp_case(r: int, k: int, p: float, seed: int = 0):
    """Exact stationary distribution of the min-rep quotient kernel at m = 2.

    `p` is the probability with which each addend is canonicalized; the law of
    Theorem 6.1 is driven by the *realized* fraction p_hat = #{j : R_j in
    range(rep)} / k, which is what the predictions below use.
    """
    rng = random.Random(seed)
    half = (r - 1) // 2
    N = half + 1  # orbits: [0], then min-reps 1..half
    cand = rng.sample(range(1, half + 1), k)
    R = [a if rng.random() < p else (r - a) for a in cand]
    p_hat = sum(1 for a in R if a <= half) / k

    rows = np.repeat(np.arange(N), k)
    y = (np.arange(N)[:, None] + np.array(R)[None, :]) % r
    cols = np.minimum(y, r - y).ravel()
    P = sp.coo_matrix(
        (np.full(N * k, 1.0 / k), (rows, cols)), shape=(N, N)
    ).tocsr()

    # Stationary distribution by power iteration (geometric, rate gamma << 1).
    Pt = P.T.tocsr()
    pi = np.full(N, 1.0 / N)
    for _ in range(200_000):
        nxt = Pt @ pi
        if np.abs(nxt - pi).sum() < 1e-15:
            pi = nxt
            break
        pi = nxt
    pi /= pi.sum()

    mu = np.full(N, 2.0 / r)
    mu[0] = 1.0 / r
    x = np.arange(N) / half
    ratio = pi / mu
    c = 2.0 * p_hat - 1.0

    # Least-squares fit of the density ratio against an affine ramp.
    A = np.vstack([np.ones(N - 1), x[1:]]).T
    coef = np.linalg.lstsq(A, ratio[1:], rcond=None)[0]

    return dict(
        r=r,
        k=k,
        p=p_hat,
        p_nom=p,
        x=x,
        ratio=ratio,
        pi0=float(pi[0]),
        fit=(float(coef[0]), float(coef[1])),
        pred=(1.0 - c, 2.0 * c),
        kappa_emp=float((mu * ratio**2).sum()),
        kappa_pred=1.0 + c * c / 3.0,
        tv_emp=float(0.5 * np.abs(pi - mu).sum()),
        tv_pred=abs(c) / 4.0,
        lam=lambda_cay(r, R),
    )


def run_ramp(quick: bool):
    grid = [
        (2003, 16, 1.00),
        (2003, 64, 1.00),
        (10007, 32, 1.00),
        (10007, 128, 1.00),
        (10007, 128, 0.75),
        (10007, 128, 0.50),
        (2003, 64, 0.75),
        (2003, 64, 0.50),
    ]
    if quick:
        grid = [(2003, 16, 1.00), (2003, 64, 0.75), (2003, 64, 0.50)]
    return [ramp_case(r, k, p) for (r, k, p) in grid]


def figure_ramp(cases, path: str) -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(6.6, 2.65))

    # Left: density ratio against the continuum ramp, at the largest prime.
    big = max(c["r"] for c in cases)
    kbig = max(c["k"] for c in cases if c["r"] == big)
    shown = [c for c in cases if c["r"] == big and c["k"] == kbig]
    shown.sort(key=lambda c: -c["p"])
    marks = ["o", "s", "^", "D"]
    greys = [0.0, 0.38, 0.62, 0.75]
    t = np.linspace(0.0, 1.0, 200)
    for i, c in enumerate(shown):
        col = str(greys[i % len(greys)])
        step = max(1, len(c["x"]) // 170)
        ax0.plot(
            c["x"][1::step],
            c["ratio"][1::step],
            marks[i % len(marks)],
            ms=2.1,
            mfc="none",
            mew=0.5,
            color=col,
            label=rf"empirical, $p={c['p']:.3f}$",
        )
        cc = 2.0 * c["p"] - 1.0
        ax0.plot(t, 1.0 + cc * (2.0 * t - 1.0), "-", lw=0.9, color=col, alpha=0.85)
    ax0.set_xlabel(r"normalized min-rep $u = 2\,\mathrm{rep}/(r-1)$")
    ax0.set_ylabel(r"$\pi(u)/\mu_{\mathrm{orb}}(u)$")
    ax0.set_title(
        rf"$r={big}$, $k={shown[0]['k']}$; lines $=\rho_p(u)$", pad=4
    )
    ax0.set_xlim(-0.02, 1.02)
    ax0.set_ylim(-0.08, 2.12)
    ax0.legend(loc="upper left", handlelength=1.4, borderpad=0.2, labelspacing=0.25)

    # Right: predicted against measured kappa and TV bias, all configurations.
    kp = [c["kappa_pred"] for c in cases]
    ke = [c["kappa_emp"] for c in cases]
    tp = [c["tv_pred"] for c in cases]
    te = [c["tv_emp"] for c in cases]
    lo, hi = -0.03, 1.52
    ax1.plot([lo, hi], [lo, hi], "-", lw=0.7, color="0.55")
    ax1.plot(kp, ke, "o", ms=3.4, mfc="none", mew=0.8, color="0.0", label=r"$\kappa$")
    ax1.plot(tp, te, "s", ms=3.4, mfc="none", mew=0.8, color="0.45", label=r"TV bias")
    ax1.set_xlabel("predicted (continuum law)")
    ax1.set_ylabel("measured (exact finite $r$)")
    ax1.set_title(r"$\kappa = \int\rho_p^2$ and $\frac{1}{2}\int|\rho_p-1|$", pad=4)
    ax1.set_xlim(lo, hi)
    ax1.set_ylim(lo, hi)
    ax1.set_aspect("equal")
    ax1.legend(loc="upper left", handlelength=1.4, borderpad=0.2, labelspacing=0.25)

    fig.tight_layout(pad=0.3, w_pad=1.6)
    fig.savefig(path)
    plt.close(fig)


def table_ramp(cases, path: str) -> None:
    lines = [
        r"\begin{tabular}{@{}rrrrrrrrrr@{}}",
        r"\toprule",
        r"$r$ & $k$ & $p$ & $\lCay(R)$ & $\pi([0])$ & fit of $\pi/\muorb$ & $\rho_p(u)$ "
        r"& $\kappa$ meas. & $\kappa$ pred. & TV meas./pred. \\",
        r"\midrule",
    ]
    for c in cases:
        a, b = c["fit"]
        pa, pb = c["pred"]
        pi0 = "$0$" if c["pi0"] < 1e-15 else f"${c['pi0']:.1e}$".replace("e-0", r"\mathrm{e}{-}")
        lines.append(
            f"${c['r']}$ & ${c['k']}$ & ${c['p']:.4f}$ & ${c['lam']:.3f}$ & {pi0} & "
            f"${a:+.3f}{b:+.3f}u$ & ${pa:.1f}{pb:+.1f}u$ & "
            f"${c['kappa_emp']:.4f}$ & ${c['kappa_pred']:.4f}$ & "
            f"${c['tv_emp']:.4f}/{c['tv_pred']:.4f}$ \\\\"
        )
    lines += [r"\bottomrule", r"\end{tabular}"]
    with open(path, "w") as fh:
        fh.write("\n".join(lines) + "\n")


# --------------------------------------------------------------------------
# Experiment B: exact || Q_0 P Q_0 || against lambda_Cay.
# --------------------------------------------------------------------------
def gap_case(r: int, m: int, k: int, pool: str, seed: int = 11):
    lam, idx, reps, mu = orbit_data(r, m)
    N = len(reps)
    rng = random.Random(seed)
    nonzero_reps = [c for c in reps.tolist() if c != 0]
    if pool == "canonicalized":
        R = rng.sample(nonzero_reps, k)
    elif pool == "full range":
        R = rng.sample(range(1, r), k)
    elif pool == "$\\Lambda$-invariant":
        base = rng.sample(nonzero_reps, max(1, k // m))
        R = [(g * a) % r for a in base for g in lam]
    else:
        raise ValueError(pool)

    kk = len(R)
    P = np.zeros((N, N))
    for u in range(N):
        base = int(reps[u])
        for a in R:
            P[u, idx[(base + a) % r]] += 1.0 / kk

    J = np.outer(np.ones(N), mu)
    Q0 = np.eye(N) - J
    T = Q0 @ P @ Q0
    s = np.sqrt(mu)
    B = (s[:, None] / s[None, :]) * T
    op = float(np.linalg.svd(B, compute_uv=False)[0])
    return dict(r=r, m=m, k=kk, pool=pool, op=op, lam=lambda_cay(r, R))


def run_gap(quick: bool):
    primes = [1009, 2017]
    ks = [12, 48, 144]
    if quick:
        primes, ks = [1009], [12]
    pools = ["$\\Lambda$-invariant", "canonicalized", "full range"]
    out = []
    for r in primes:
        for m in (2, 3, 6):
            for k in ks:
                for pool in pools:
                    out.append(gap_case(r, m, k, pool))
    return out


def figure_gap(rows, path: str) -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(6.6, 2.65))
    style = {
        "$\\Lambda$-invariant": ("o", "0.0"),
        "canonicalized": ("s", "0.40"),
        "full range": ("^", "0.65"),
    }
    sizes = {2: 3.0, 3: 4.2, 6: 5.6}

    for pool, (mk, col) in style.items():
        sub = [d for d in rows if d["pool"] == pool]
        ax0.scatter(
            [d["lam"] for d in sub],
            [d["op"] for d in sub],
            s=[sizes[d["m"]] ** 2 * 0.9 for d in sub],
            marker=mk,
            facecolors="none",
            edgecolors=col,
            linewidths=0.7,
            label=pool,
        )
    xmax = 1.08 * max(d["lam"] for d in rows)
    ymax = 1.10 * max(max(d["op"] for d in rows), np.sqrt(6) * xmax * 0.45)
    xs = np.linspace(0, xmax, 50)
    ax0.plot(xs, xs, "-", lw=0.7, color="0.3", label=r"$\lambda_{\mathrm{Cay}}$")
    for m, ls in ((2, "--"), (6, ":")):
        ax0.plot(
            xs,
            np.sqrt(m) * xs,
            ls,
            lw=0.7,
            color="0.3",
            label=rf"$\sqrt{{{m}}}\,\lambda_{{\mathrm{{Cay}}}}$",
        )
    ax0.set_xlabel(r"$\lambda_{\mathrm{Cay}}(R)$")
    ax0.set_ylabel(r"$\|Q_0PQ_0\|_{L^2(\mu_{\mathrm{orb}})}$")
    ax0.set_xlim(0, xmax)
    ax0.set_ylim(0, ymax)
    ax0.set_title(r"marker size $\propto m$", pad=4)
    ax0.legend(loc="upper left", handlelength=1.5, borderpad=0.2, labelspacing=0.22)

    # Right: the ratio, against the proved ceiling sqrt(m).
    for pool, (mk, col) in style.items():
        sub = [d for d in rows if d["pool"] == pool]
        jit = np.linspace(-0.11, 0.11, len(sub)) if len(sub) > 1 else [0.0]
        ax1.plot(
            [d["m"] + j for d, j in zip(sub, jit)],
            [d["op"] / d["lam"] for d in sub],
            mk,
            ms=3.2,
            mfc="none",
            mew=0.7,
            color=col,
            label=pool,
        )
    mm = np.array([2, 3, 6], dtype=float)
    ax1.plot(mm, np.sqrt(mm), "-", lw=0.8, color="0.25")
    ax1.plot(mm, np.sqrt(mm), "*", ms=6, color="0.25", label=r"proved ceiling $\sqrt{m}$")
    ax1.axhline(1.0, lw=0.6, color="0.6")
    ax1.set_xlabel(r"$m = |\Lambda|$")
    ax1.set_ylabel(r"$\|Q_0PQ_0\| / \lambda_{\mathrm{Cay}}(R)$")
    ax1.set_xticks([2, 3, 6])
    ax1.set_xlim(1.4, 6.9)
    ax1.set_ylim(0, 2.75)
    ax1.set_title("observed amplification", pad=4)
    ax1.legend(loc="upper left", handlelength=1.4, borderpad=0.2, labelspacing=0.22)

    fig.tight_layout(pad=0.3, w_pad=1.6)
    fig.savefig(path)
    plt.close(fig)


def table_gap(rows, path: str) -> None:
    lines = [
        r"\begin{tabular}{@{}lrrrr@{}}",
        r"\toprule",
        r"Addend pool & $m$ & \#cfg & $\|Q_0PQ_0\|/\lCay$ & "
        r"$\|Q_0PQ_0\|/(\sqrt{m}\,\lCay)$ \\",
        r"\midrule",
    ]
    for pool in ["$\\Lambda$-invariant", "canonicalized", "full range"]:
        for m in (2, 3, 6):
            sub = [d for d in rows if d["pool"] == pool and d["m"] == m]
            if not sub:
                continue
            ratio = [d["op"] / d["lam"] for d in sub]
            scaled = [x / np.sqrt(m) for x in ratio]
            lines.append(
                f"{pool} & ${m}$ & ${len(sub)}$ & "
                f"${min(ratio):.3f}$--${max(ratio):.3f}$ & "
                f"${min(scaled):.3f}$--${max(scaled):.3f}$ \\\\"
            )
        lines.append(r"\addlinespace[1pt]")
    lines += [r"\bottomrule", r"\end{tabular}"]
    with open(path, "w") as fh:
        fh.write("\n".join(lines) + "\n")


# --------------------------------------------------------------------------
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true", help="small grids, for smoke tests")
    args = ap.parse_args()

    set_style()
    os.makedirs(FIGDIR, exist_ok=True)

    print("== Experiment A: stationary ramp law ==")
    cases = run_ramp(args.quick)
    hdr = f"{'r':>7}{'k':>5}{'p_nom':>7}{'p_hat':>8}{'pi([0])':>11}{'fit a':>9}" \
          f"{'fit b':>9}{'kap emp':>9}{'kap pred':>10}{'TV emp':>9}{'TV pred':>9}" \
          f"{'lamCay':>9}"
    print(hdr)
    for c in cases:
        a, b = c["fit"]
        print(
            f"{c['r']:>7}{c['k']:>5}{c['p_nom']:>7.2f}{c['p']:>8.4f}"
            f"{c['pi0']:>11.2e}{a:>9.3f}{b:>9.3f}"
            f"{c['kappa_emp']:>9.4f}{c['kappa_pred']:>10.4f}"
            f"{c['tv_emp']:>9.4f}{c['tv_pred']:>9.4f}{c['lam']:>9.4f}"
        )
    figure_ramp(cases, os.path.join(FIGDIR, "fig1_ramp.pdf"))
    table_ramp(cases, os.path.join(FIGDIR, "ramp_table.tex"))

    print()
    print("== Experiment B: ||Q_0 P Q_0|| vs lambda_Cay ==")
    rows = run_gap(args.quick)
    print(f"{'r':>6}{'m':>3}{'k':>5}  {'pool':<18}{'||T||':>9}{'lamCay':>9}"
          f"{'ratio':>8}{'/sqrt(m)':>10}")
    for d in rows:
        print(
            f"{d['r']:>6}{d['m']:>3}{d['k']:>5}  {d['pool']:<18}{d['op']:>9.5f}"
            f"{d['lam']:>9.5f}{d['op']/d['lam']:>8.3f}"
            f"{d['op']/(np.sqrt(d['m'])*d['lam']):>10.3f}"
        )
    worst = max(d["op"] / d["lam"] for d in rows)
    lt1 = [d for d in rows if np.sqrt(d["m"]) * d["lam"] < 1.0]
    print(f"\nmax observed amplification over lambda_Cay: {worst:.3f} "
          f"across {len(rows)} configurations "
          f"({len(lt1)}/{len(rows)} with gamma = sqrt(m)*lambda_Cay < 1)")
    for m_val in (2, 3, 6):
        sub = [d for d in rows if d["m"] == m_val]
        sub_lt1 = [d for d in sub if np.sqrt(m_val) * d["lam"] < 1.0]
        print(f"  m={m_val}: {len(sub_lt1)}/{len(sub)} satisfy gamma < 1; "
              f"max ratio = {max(d['op']/d['lam'] for d in sub):.3f}")
    figure_gap(rows, os.path.join(FIGDIR, "fig2_gap.pdf"))
    table_gap(rows, os.path.join(FIGDIR, "gap_table.tex"))
    print(f"\nfigures and tables written to {FIGDIR}")


if __name__ == "__main__":
    main()
