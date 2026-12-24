#!/usr/bin/env python3
"""Evaluate the closed-form bounds of the paper at concrete parameters.

Every formula below is transcribed from Definition 3.4 and Theorems 10 and 11
of the paper; nothing here is fitted or tuned.  The script prints the two
parameter tables of Section 8 together with the full resource accounting
(addend table, stored distinguished points, group operations, random bits).

Usage:  python3 parameter_table.py
"""

from __future__ import annotations

import math
from dataclasses import dataclass

LN2 = math.log(2.0)


# --------------------------------------------------------------------------
# Closed-form bounds (Definition 3.4).
# --------------------------------------------------------------------------
def eta_ub(r, m, k, L, g, eps):
    a_r = 1.0 + (2 * m - 1) / r
    return (
        (L - 1) * (m - 1) / k
        + (L - 1) * (L - 2) / 2 * (m / r + eps * m / math.sqrt(k * r))
        + (L - 2) * m / k * (a_r / (1 - g) + eps * math.sqrt(a_r) / (1 - math.sqrt(g)))
    )


def B_of(L, eps, dh):
    if eps == 0.0:
        return 2.0
    u = L * eps * eps / dh
    return 1.0 + u + math.sqrt(u)


def eta_h(L, eps, B):
    return L * B * eps * eps / (B - 1.0) ** 2


def delta_same(r, m, k, L, j1, g, eps):
    A = math.sqrt(1 + eps * eps) + eps * g
    return (
        math.comb(j1, 2) * m / k
        + g ** (j1 + 1) * (j1 - (j1 - 1) * g) / (1 - g) ** 2
        + 2 * A * g / (1 - g) * L * math.sqrt(m / r)
        + A * A * m * L * L / (4 * r)
    )


def delta_rev(r, m, k, L, j2, g, eps):
    f = 1.0 + eps * math.sqrt(m / r)
    return (
        j2 * j2 * m / k
        + f * g ** (j2 + 1) * (2 * j2 + 1 - (2 * j2 - 1) * g) / (1 - g) ** 2
        + 2 * f * math.sqrt(1 + eps * eps) * g / (1 - g) * L * math.sqrt(m / r)
        + (1 + eps * eps) * m * L * L / (4 * r)
    )


def E_triple(r, m, Lt, M, B):
    return 2 * M * (M - 1) * (M - 2) * (B * m * Lt * Lt / r) ** 2


def E_coal(r, m, Lt, M, B):
    return 3 * M * (M - 1) * (M - 2) * (M - 3) * (B * m * Lt * Lt / r) ** 3


def pz_lb(mu, E_cov):
    return 1.0 / (1.0 + 1.0 / mu + E_cov / (mu * mu))


# --------------------------------------------------------------------------
@dataclass
class Row:
    label: str
    r: float
    m: int
    dp: bool
    mu0: float
    witness: bool = False  # True = non-vacuity witness, not a parameterization


def evaluate(row: Row, g0=1.0 / 6.0, dh=0.06):
    r, m = row.r, row.m
    N = 1.0 + (r - 1) / m
    L = math.ceil(math.log(r))
    Ltot = 2 * L if row.dp else L
    g = g0
    eps = math.sqrt(1 - 1 / m) * g / (1 - g)

    # Addend count from Theorem 10(2), rounded up to a power of two.
    tau = g0 / math.sqrt(m)
    k_min = 4 * math.log(2 * r * (r - 1)) / (tau - 1 / (r - 1)) ** 2
    b = math.ceil(math.log2(k_min))
    k = 2**b

    t = 4 * (Ltot - 1)
    B = B_of(Ltot, eps, dh)
    eta = eta_ub(r, m, k, Ltot, g, eps)
    etah = eta_h(Ltot, eps, B)

    ds = delta_same(r, m, k, Ltot, 2, g, eps)
    dr = delta_rev(r, m, k, Ltot, 2, g, eps)
    pref = (1 + (m - 1) / r) * (1 + eps * eps)
    mult = 4.0 if row.dp else 1.0
    rho = (1 - eta - etah) ** 2 - mult * pref * (ds + dr)

    # M from the calibration mu_0 = binom(M,2) L^2 / N.
    MM = row.mu0 * 2 * N / (L * L)  # = M(M-1)
    M = 0.5 * (1 + math.sqrt(1 + 4 * MM))
    mu = row.mu0 * rho

    Ecov = E_triple(r, m, Ltot, M, B) + E_coal(r, m, Ltot, M, B)
    pz = pz_lb(mu, Ecov)
    rec = pz * (1 - 1 / r) / ((2 - 1 / L) if row.dp else 1.0)

    # Resources.
    nbits = math.ceil(math.log2(r))  # bits per Z/rZ element
    s = math.ceil(math.log2(N))  # field degree, |S| <= 2^s
    seed_bits = t * s + (2 * s if row.dp else 0)  # hash seed + affine DP key
    addend_bits = k * 2 * nbits  # the k pairs (c_j, e_j)
    dps = 2 * M * (1 + Ltot / 2 ** s) if row.dp else 0.0
    start_bits = M * 2 * nbits
    # Group operations: walk additions, plus one width-2 Straus/Shamir
    # initialization per trail (nbits doublings + nbits/2 additions), plus the
    # one-off addend-table setup (k single-scalar multiplications).
    straus = 1.5 * nbits
    ops = M * (Ltot + straus)
    setup = k * straus
    sqrtrm = math.sqrt(r / m)

    return dict(
        row=row, N=N, L=L, Ltot=Ltot, k=k, b=b, t=t, eps=eps, B=B, eta=eta,
        etah=etah, rho=rho, M=M, mu=mu, Etr=E_triple(r, m, Ltot, M, B),
        Eco=E_coal(r, m, Ltot, M, B), Ecov=Ecov, pz=pz, rec=rec, s=s,
        seed_kb=seed_bits / 8 / 1024, addend_bits=addend_bits, dps=dps,
        start_bits=start_bits, ops=ops, setup=setup, sqrtrm=sqrtrm,
        ops_rel=ops / sqrtrm, setup_rel=setup / sqrtrm,
        k_over_mlnr=k / (m * math.log(r)),
    )


ROWS = [
    Row("$10^{9}$", 1e9, 2, False, 8.0, witness=True),
    Row("$10^{12}$", 1e12, 2, False, 8.0, witness=True),
    Row("$10^{12}$", 1e12, 6, False, 8.0, witness=True),
    Row("$2^{64}$", 2.0**64, 6, False, 8.0),
    Row("$2^{128}$", 2.0**128, 6, False, 8.0),
    Row("$2^{256}$", 2.0**256, 6, False, 8.0),
    Row("$2^{64}$", 2.0**64, 6, True, 12.5),
    Row("$2^{256}$", 2.0**256, 6, True, 12.5),
]


def sci(x, digits=2):
    """LaTeX scientific notation."""
    if x == 0:
        return "$0$"
    e = math.floor(math.log10(abs(x)))
    mant = x / 10**e
    if -1 <= e <= 3:
        return f"${x:.{max(0, 3 - e)}f}$"
    return f"${mant:.{digits}f}\\times 10^{{{e}}}$"


def bytes_fmt(bits):
    by = bits / 8
    for unit, div in (("MiB", 2**20), ("GiB", 2**30), ("KiB", 2**10)):
        if by >= div and by < div * 1024:
            return f"{by/div:.0f}\\,{unit}"
    if by < 1024:
        return f"{by:.0f}\\,B"
    return f"$2^{{{math.log2(by):.0f}}}$\\,B"


def main():
    res = [evaluate(r) for r in ROWS]

    print("=" * 118)
    print("TABLE: probability witnesses")
    print(f"{'r':>10}{'m':>3}{'mode':>6}{'k':>10}{'L':>5}{'t':>6}{'M':>11}"
          f"{'seedKB':>9}{'rho_low':>9}{'E_tri':>11}{'E_coal':>11}{'E_cov':>11}"
          f"{'PZ_lb':>8}{'RecLB':>8}")
    for d in res:
        print(
            f"{d['row'].label:>10}{d['row'].m:>3}"
            f"{('DP' if d['row'].dp else 'basic'):>6}{d['k']:>10}{d['L']:>5}"
            f"{d['t']:>6}{d['M']:>11.3e}{d['seed_kb']:>9.2f}{d['rho']:>9.4f}"
            f"{d['Etr']:>11.2e}{d['Eco']:>11.2e}{d['Ecov']:>11.2e}"
            f"{d['pz']:>8.4f}{d['rec']:>8.4f}"
        )

    print()
    print("TABLE: resource accounting")
    print(f"{'r':>10}{'m':>3}{'mode':>6}{'s':>5}{'addend tbl':>13}{'DP entries':>12}"
          f"{'ops/sqrt(r/m)':>15}{'setup/sqrt':>12}{'start bits':>13}"
          f"{'k/(m ln r)':>12}")
    for d in res:
        print(
            f"{d['row'].label:>10}{d['row'].m:>3}"
            f"{('DP' if d['row'].dp else 'basic'):>6}{d['s']:>5}"
            f"{d['addend_bits']/8/2**20:>10.1f}MiB{d['dps']:>12.2e}"
            f"{d['ops_rel']:>15.1f}{d['setup_rel']:>12.2e}"
            f"{math.log2(d['start_bits']):>10.1f} bits"
            f"{d['k_over_mlnr']:>12.0f}"
        )

    # Setup-cost crossover: k * 1.5 log2 r  vs  the search cost.
    print()
    print("Setup-vs-search crossover (m = 6):")
    prev = None
    for e in range(30, 90):
        r = 2.0**e
        row = Row("", r, 6, False, 8.0)
        d = evaluate(row)
        cheap = d["setup"] < d["ops"]
        if prev is not None and cheap != prev:
            print(f"  crossover between 2^{e-1} and 2^{e}: "
                  f"setup/search = {d['setup']/d['ops']:.2f}")
        prev = cheap
    for e in (40, 55, 64, 128, 256):
        d = evaluate(Row("", 2.0**e, 6, False, 8.0))
        print(f"  r = 2^{e:3d}: setup = {d['setup_rel']:9.3f} * sqrt(r/m), "
              f"search = {d['ops_rel']:6.1f} * sqrt(r/m), "
              f"ratio = {d['setup']/d['ops']:9.3e}")

    print()
    print("k / (m ln r) range:",
          f"{min(d['k_over_mlnr'] for d in res):.0f}"
          f"--{max(d['k_over_mlnr'] for d in res):.0f}")
    print("eps, B at 2^256/m=6 basic:",
          f"{res[5]['eps']:.5f}, {res[5]['B']:.5f}, eta={res[5]['eta']:.6f}, "
          f"eta_h={res[5]['etah']:.6f}")


if __name__ == "__main__":
    main()
