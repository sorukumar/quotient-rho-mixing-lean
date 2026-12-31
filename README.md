# Quotient-Native Non-Reversible Pollard-ρ Mixing and Standard-Model Optimal Collision Bounds

- **Archival records:** Zenodo DOI [`10.5281/zenodo.25845207`](https://doi.org/10.5281/zenodo.25845207) (concept [`10.5281/zenodo.25695784`](https://doi.org/10.5281/zenodo.25695784)) · Hexagon [`hexagon:2612.09562v2`](https://hexagonmath.org/2612.09562v2)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving nine original theorems across four milestones (`M1`–`M4`) that establish **quotient-native non-reversible Markov mixing, stationary bias and fruitless-cycle obstructions, and standard-model (zero Random Oracle Model) optimal $O(\sqrt{r/m})$ group-operation collision and discrete-logarithm recovery bounds** (moving beyond the ROM analyses of van Oorschot–Wiener 1999 and Kim–Montenegro–Peres–Tetali 2010) for automorphism-quotient Pollard-$\rho$ on $(\mathbb{Z}/r\mathbb{Z})/\Lambda$.

This repository strengthens the concrete classical security-margin foundations for deployed prime-order elliptic curves with order-$m$ automorphism subgroups ($m \in \{2, 4, 6\}$, including `secp256k1`, `BLS12-381`, `BN254`, `Pallas`, and `Vesta`) by moving beyond idealized i.i.d. birthday assumptions and random-oracle models directly to the **actual non-reversible, non-doubly-stochastic $k$-adding quotient walk** under **arbitrary** canonicalizer sections $\mathrm{rep}: (\mathbb{Z}/r\mathbb{Z})/\Lambda \to \mathbb{Z}/r\mathbb{Z}$. All nine frozen theorems in [`Challenge.lean`](Challenge.lean) are proved unconditionally from Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## Core Contribution & Positioning

Prior collision analyses of Pollard-$\rho$ leave a structural gap on automorphism quotients $S = (\mathbb{Z}/r\mathbb{Z})/\Lambda$ ($N = |S| = 1 + (r - 1)/m$):

- **Versus van Oorschot–Wiener (1999):** Parallel multi-trail distinguished-point analysis assumes i.i.d. uniform transitions in the Random Oracle Model (ROM), abstracting away the non-reversible quotient Markov kernel $P$, section-induced stationary bias $\pi \neq \mu_{\mathrm{orb}}$, and $\mu_m$-twist canonicalization. Here, Theorems 1–3 control $P$ directly in $L^2(\mu_{\mathrm{orb}})$ for **every** section `rep` (even when $\pi([0]) = 0$), and Theorems 6–9 eliminate the ROM using an explicit $O(\log^2 r)$-bit hash seed.
- **Versus Kim–Montenegro–Peres–Tetali (2010):** KMPT proves an $O(\sqrt{r})$ birthday collision bound on plain $\mathbb{Z}/r\mathbb{Z}$ for a **single** length-$\sqrt{r}$ walk in the ROM. On the quotient $S$ ($m \ge 2$ even), two barriers intervene: (a) a single memoryless quotient walk collapses into universal fruitless $2$-cycles in $O(mk \ln r)$ steps (Theorem 5), and (b) derandomizing a single length-$\sqrt{N}$ walk would require $\Theta(\sqrt{N})$-wise independence (exponential seed). By contrast, our length-$L = O(\log r)$ multi-trail Paley–Zygmund architecture touches at most $4(L - 1)$ states per second-moment term (Theorem 6), unlocking **exact $O(\log r)$-wise independent standard-model derandomization** via a degree-$(t - 1)$ polynomial hash over $\mathbb{F}_{2^s}$ ($t = 4(L - 1)$ basic, $t = 4(2L - 1)$ DP) plus a 2-wise independent affine DP predicate.

---

## Nine Machine-Checked Theorems (`M1`–`M4`)

All nine theorems live in namespace `QuotientRhoMixing`, frozen in [`Challenge.lean`](Challenge.lean) (286 lines, 27.45 KiB, Mathlib-only imports, zero custom `structure`/`inductive`/`class` types) and publicly exported with complete proofs by [`Solution.lean`](Solution.lean).

| # | Milestone | Declaration | Main Machine-Checked Statement |
|---:|:---:|---|---|
| 1 | `M1` | `quotient_operator_identities` | For prime $r$, $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$, arbitrary section `rep`, and $k \ge 1$ addends $R$: exact operator factorization $P = \mathrm{symProj} \circ (\mathrm{secWeight} \cdot \mathrm{cayleyOp}_R)$, exact column-sum defect formula, and stationary-free power identity $Q_0 P^t = (Q_0 P Q_0)^t$ for all $t \ge 1$. |
| 2 | `M1` | `universal_section_quotient_contraction` | **Universal arbitrary-section contraction:** $\|(Q_0 P Q_0) f\|_{L^2(\mu_{\mathrm{orb}})} \le \gamma \|f\|_{L^2(\mu_{\mathrm{orb}})}$ with $\gamma = \sqrt{m}\,\lambda_{\mathrm{Cay}}(R)$ independent of `rep`; for $\gamma < 1$, all non-constant eigenvalues satisfy $|\lambda| \le \gamma$ and $P$ has a unique stationary distribution $\pi$; extends to M2 doubling mixtures $P_{\mathrm{M2}} = (1 - p_d) P + p_d D$ with $\gamma_{\mathrm{M2}} = (1 - p_d)\gamma + p_d$. |
| 3 | `M1` | `quotient_mixing_and_stationary_chi2` | For $\gamma < 1$ and $\varepsilon = \sqrt{1 - 1/m}\,\gamma / (1 - \gamma)$: worst-case TV mixing $\mathrm{TV}(P^t(u, \cdot), \pi) \le \sqrt{r}\,\gamma^t$, entrywise mixing, stationary $\chi^2$ and TV control $\sqrt{\chi^2} \le \varepsilon$ and $\mathrm{TV}(\pi, \mu_{\mathrm{orb}}) \le \frac{1}{2}\sqrt{\chi^2}$, and **uniform-in-$t$ $L^2(\mu_{\mathrm{orb}})$ defect control** $\|\nu_t / \mu_{\mathrm{orb}} - 1\|_{L^2(\mu_{\mathrm{orb}})} \le \varepsilon$ for all $t \ge 0$ (eliminating burn-in $D$). |
| 4 | `M2` | `min_rep_continuum_ramp_and_zero_indegree` | **Continuum `min`-rep ramp law:** exact 2-step convergence & stationarity of $K_p$ on $[0, 1]$ to $1 + (2p - 1)(2v - 1)$ with exact $\mathrm{TV} = |2p - 1|/4$ ($1/4$ at $p = 1$) and collision factor $\kappa = 1 + (2p - 1)^2/3$ ($4/3$ at $p = 1$). **Finite-$r$ zero-in-degree law:** exact column sum at $[0]$ equals $\#\{j : -R_j \in \mathrm{range}(\mathrm{rep})\}/k$; canonicalized nonzero addends force $P(u, [0]) = 0$ and $\pi([0]) = 0$. |
| 5 | `M2` | `obstruction_fruitless_cycles_and_m3_trap` | For even $m \ge 2$: universal fruitless $2\ell$-cycles for every $\ell \ge 1$ returning $(x_{2\ell}, a_{2\ell}, b_{2\ell}) = (x_0, a_0, b_0)$; exact section-independence, $\mu_{\mathrm{orb}}$-reversibility, and orbit-averaged Fourier eigenvectors for $\Lambda$-invariant pools (M3) paired with exact $m$-fold 2-cycle and $m^2$-fold 4-cycle fruitless traps; and memoryless single-walk survival ceilings $(1 - \frac{1 - 1/k}{mk})^K$ (random section) vs. $(1 - \frac{1 - 1/k}{k})^K$ (M3 under **any** section). |
| 6 | `M3` | `gf2_poly_twise_indep_and_qtrail_equiv` | Explicit $\mathbb{F}_{2^s}$ embedding $\iota: S \hookrightarrow F$ and balanced $\mathbb{F}_2$-linear projection onto $\mathrm{Fin}(2^b)$ (fiber size $2^{s-b}$); exact $t$-wise independence of degree-$(t - 1)$ polynomial hash `polyHash`; and **exact $q$-trail law equivalence** to a full random oracle for every $q$-tuple of length-$L$ trajectories (including coalescing trails) whenever $q(L - 1) \le t$. |
| 7 | `M3` | `trail_survival_truncation_and_bonferroni` | For injective nonzero $R$ with $\gamma < 1$: Hilbert–Schmidt bound $\|T\|_{\mathrm{HS}}^2 \le \alpha_r r / k - 1$ and trace bounds $|\mathrm{tr}(T^s)| \le \gamma^{s-2} \alpha_r r / k$; explicit finite-$r$ self-collision bound $\eta(L) \le \eta_{\mathrm{ub}}(L)$ (scaling as $O(mL/k + L^2 m/r)$); $B$-truncation heavy-set bound $\eta_{\mathrm{H}} \le \delta_{\mathrm{h}}$; and Bonferroni double-intersection bound. |
| 8 | `M4` | `standard_model_multitrail_quotient_rho` | **Standard-model multi-trail collision theorem (zero ROM):** explicit finite-$r$ Paley–Zygmund lower bound $(1 + \mu_{\mathrm{low}}^{-1} + (\mathcal{E}_{\mathrm{triple}} + \mathcal{E}_{\mathrm{coal}})\mu_{\mathrm{low}}^{-2})^{-1}$ under `polyHash` at $t = 4(L - 1)$ ($O(\log^2 r)$-bit hash seed); Hoeffding-without-replacement concentration over injective nonzero addends giving $\Pr[\gamma < \gamma_0] \ge 1 - 1/r$ at sharp $k = \Theta(m \ln r)$; and **exact $1 - 1/r$ discrete-log recovery** for every fixed hash $h$. |
| 9 | `M4` | `standard_model_dp_quotient_rho` | **Standard-model distinguished-point corollary:** length-$2L$ trails under `polyHash` at $t = 4(2L - 1)$ with a 2-wise independent affine DP predicate `affineDP` of density $\ge 1/L$; proves detection probability $\ge \frac{1}{2 - 1/L} p_{\mathrm{good}}$, exact expected DP storage $2ML|A|/|F|$ ($\le 2M(1 + L/|F|)$ at $|A| = \lceil |F|/L \rceil$), and **exact $1 - 1/r$ recovery** from any detected distinct-trail DP collision. |

---

## Concrete Finite-$r$ Parameter Witnesses

The explicit finite-$r$ inequalities in Theorems 8 and 9 are non-vacuous across cryptographic scales. For illustration (evaluated outside Lean via `paper/scripts/parameter_table.py --markdown` with $L = \lceil \ln r \rceil$, $\gamma_0 = 1/6$, $\delta_{\mathrm{h}} = 0.06$, and $k = 2^b \in [296, 492]\, m \ln r$; DP rows include the 2-element affine DP key alongside the polynomial hash seed):

| Scale ($r$) | $m$ | Mode | $k = 2^b$ | $t$ | Seed + Key (KB) | $\rho_{\mathrm{low}}$ | $\mathcal{E}_{\mathrm{coal}}$ | $\mathrm{PZ}_{\mathrm{lb}}$ | Recovery LB |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| $10^{12}$ | 2 | Basic ($c = 4$) | 16,384 | 108 | 0.51 | 0.8492 | `2.89e-03` | 0.8569 | **0.8569** |
| $10^{12}$ | 6 | Basic ($c = 4$) | 65,536 | 108 | 0.50 | 0.8470 | `3.11e-02` | 0.8139 | **0.8139** |
| $2^{128}$ | 6 | Basic ($c = 4$) | 262,144 | 352 | 5.41 | 0.8433 | `2.04e-26` | 0.8709 | **0.8709** |
| $2^{256}$ | 6 | Basic ($c = 4$) | 524,288 | 708 | 21.95 | 0.8404 | `1.67e-63` | 0.8705 | **0.8705** |
| $2^{256}$ | 6 | DP ($c = 5, \theta = 1/L$) | 524,288 | 1,420 | 44.09 | 0.6980 | `1.90e-60` | 0.8972 | **0.4499** |

---

## Scope & Honest Modeling Boundaries

Five concrete scope boundaries should be read alongside the asymptotic statements:

1. **Large Concrete Constant in $k = \Theta(m \ln r)$:** Theorem 8 settles the addend-table scaling at the sharp asymptotic order $k = \Theta(m \ln r)$ (matching Alon–Roichman expansion up to a constant factor), but the explicit finite-$r$ constant is large ($k / (m \ln r) \approx 296\text{–}492$ at $\gamma_0 = 1/6$, e.g., $k = 2^{19}$ at $r \approx 2^{256}, m = 6$). Consequently, the explicit lower bound is weak at small $r$ and should be read as an asymptotic/cryptographic-scale theorem rather than a small-$r$ parameter prescription.
2. **Per-Step $O(\log r)$ Hash Arithmetic Overhead vs. Optimal $O(\sqrt{r/m})$ Group Operations:** With $L = \lceil \ln r \rceil$ and $M = \Theta(\sqrt{r/m}/\ln r)$, total **elliptic-curve group operations**—counting *both* walk additions and Shamir-trick trail initializations—are strictly $O(\sqrt{r/m})$ with zero extra logarithmic factor. However, evaluating the explicit degree-$(4L - 5)$ (or $(8L - 5)$ in DP mode) polynomial hash over $\mathbb{F}_{2^s}$ by Horner's rule requires $O(\log r)$ finite-field multiplications per step (polynomial time per step, completely in the standard model, with an $O(\log^2 r)$-bit seed of $21.95\text{ KB}$ basic and $44.09\text{ KB}$ DP including the 2-element affine DP key at 256-bit curves).
3. **Memory Tradeoff vs. Baby-Step Giant-Step ($\tilde{O}(\sqrt{r/m})$ Storage):** Short trails $L = \Theta(\ln r)$ force $M = \Theta(\sqrt{r/m}/\ln r)$ trails and $\Theta(\sqrt{r/m}/\ln r) = \tilde{O}(\sqrt{r/m})$ stored distinguished points (Theorem 9) rather than $O(1)$-memory Pollard-$\rho$ (comparable in memory order to deterministic BSGS, trading space for an explicit $O(\log^2 r)$-bit standard-model seed and short parallel trails).
4. **Open Problems Quarantined Outside the Formal Suite:** Two deep questions remain open and are deliberately excluded from `Challenge.lean`:
   - **Zero-seed fixed public hash:** Proving $O(\sqrt{r/m})$ collision for a single deterministic zero-seed hash such as $h(u) = \mathrm{rep}(u) \bmod k$ (randomness only in trail starts) remains open—as it is even on plain $\mathbb{Z}/r\mathbb{Z}$ without any quotient. Theorems 8–9 formalize a standard-model *randomized* algorithm whose $O(\log^2 r)$-bit hash seed is sampled once at startup and fixed deterministically across all $M$ trails.
   - **Constant-$k = O(1)$ quotient expansion:** Proving a uniform $\Theta(1)$ spectral gap at fixed $k = O(1)$ independent of $r$ is provably beyond $\lambda_{\mathrm{Cay}}(R)$ (by Dirichlet pigeonhole) and beyond Chung–Diaconis–Graham convolution (state-dependent $\mu_m$ twists break linear unrolling), and remains an open conjecture.
5. **Abstract Cyclic Group Model & Lookahead Rates:** All theorems operate on the prime-order cyclic group $(\mathbb{Z}/r\mathbb{Z}, +)$ (`[Fact (Nat.Prime r)]`) rather than Weierstrass curve coordinates, and non-asymptotic single-walk trapping bounds under $L_0 \ge 2$ lookahead are outside scope (bypassed by the memoryless multi-trail design).

---

## Repository Structure & Verification

```text
├── Challenge.lean                         # Frozen 9-theorem specification (286 lines, Mathlib-only)
├── Solution.lean                          # Public export of all 9 compared theorems
├── QuotientRhoMixing/
│   ├── Defs.lean                          # Exact definitional mirror + foundational orbit lemmas
│   ├── M1_QuotientSpectral.lean           # Theorems 1–3 entry point
│   ├── M1/{Fourier,OrbL2,Operators}.lean
│   ├── M2_BiasAndObstructions.lean        # Theorems 4–5 entry point
│   ├── M2/{ContinuumRamp,Obstructions,Survival}.lean
│   ├── M3_BoundedIndepAndTrails.lean      # Theorems 6–7 entry point
│   ├── M3/{PolyHash,MarkovTrails,TraceAndTruncation,Bonferroni}.lean
│   ├── M4_StandardModelCollision.lean     # Theorems 8–9 entry point
│   └── M4/{DlogRecovery,Hoeffding,TruncatedCoupling,PaleyZygmundEngine,DistinguishedPoints}.lean
├── comparator.json                        # Palomar Comparator configuration
├── formalization.yaml                     # Palomar Registry v0.4 metadata
├── PAPER.md                               # Technical paper & detailed proof exposition
├── CITATION.cff / .zenodo.json            # Software citation metadata
└── lakefile.toml / lean-toolchain         # Lean 4.35.0 + Mathlib
```

### Build & Mechanical Check

```bash
lake build --wfail
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Local verification confirms 0 errors and 0 warnings under `lake build --wfail` (with `warn.sorry = false` scoped solely to the statement-only specification `Challenge.lean`, which holds the 9 theorem signatures with `sorry`), zero `sorry`/`admit`/`native_decide` across all 21 proof and export modules, axiom footprint strictly `[propext, Classical.choice, Quot.sound]` on all nine compared declarations, and `Your solution is okay!` across all six paranoid Comparator kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) on all nine theorems via `comparator.json` (separate from any Palomar Registry sandboxed verification).

---

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All nine theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against frozen `Challenge.lean` via multi-kernel `lake comparator --paranoid` (separate from Palomar Registry's recorded sandboxed verification).

---

## References

1. J. M. Pollard, *Monte Carlo Methods for Index Computation (mod p)*, Mathematics of Computation **32**(143), 918–924 (1978). [`doi:10.1090/S0025-5718-1978-0491431-9`](https://doi.org/10.1090/S0025-5718-1978-0491431-9)
2. W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the American Statistical Association **58**(301), 13–30 (1963). [`doi:10.1080/01621459.1963.10500830`](https://doi.org/10.1080/01621459.1963.10500830)
3. M. N. Wegman and J. L. Carter, *New Hash Functions and Their Use in Authentication and Set Equality*, Journal of Computer and System Sciences **22**(3), 265–279 (1981). [`doi:10.1016/0022-0000(81)90033-7`](https://doi.org/10.1016/0022-0000(81)90033-7)
4. F. R. K. Chung, P. Diaconis, and R. L. Graham, *Random Walks Arising in Random Number Generation*, The Annals of Probability **15**(3), 1148–1165 (1987). [`doi:10.1214/aop/1176992088`](https://doi.org/10.1214/aop/1176992088)
5. N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms **5**(2), 271–284 (1994). [`doi:10.1002/rsa.3240050203`](https://doi.org/10.1002/rsa.3240050203)
6. M. J. Wiener and R. J. Zuccherato, *Faster Attacks on Elliptic Curve Cryptosystems*, SAC 1998, LNCS **1556**, pp. 190–200 (1999). [`doi:10.1007/3-540-48892-8_15`](https://doi.org/10.1007/3-540-48892-8_15)
7. P. C. van Oorschot and M. J. Wiener, *Parallel Collision Search with Cryptanalytic Applications*, Journal of Cryptology **12**(1), 1–28 (1999). [`doi:10.1007/PL00003816`](https://doi.org/10.1007/PL00003816)
8. R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Improving the Parallelized Pollard Lambda Search on Anomalous Binary Curves*, Mathematics of Computation **69**(232), 1699–1705 (2000). [`doi:10.1090/S0025-5718-99-01119-9`](https://doi.org/10.1090/S0025-5718-99-01119-9)
9. J. W. Bos, T. Kleinjung, and A. K. Lenstra, *On the Use of the Negation Map in the Pollard Rho Method*, ANTS-IX 2010, LNCS **6197**, pp. 66–82 (2010). [`doi:10.1007/978-3-642-14518-6_9`](https://doi.org/10.1007/978-3-642-14518-6_9)
10. J. H. Kim, R. Montenegro, Y. Peres, and P. Tetali, *A Birthday Paradox for Markov chains with an optimal bound for collision in the Pollard Rho algorithm for discrete logarithm*, The Annals of Applied Probability **20**(2), 495–521 (2010). [`doi:10.1214/09-AAP625`](https://doi.org/10.1214/09-AAP625)

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
