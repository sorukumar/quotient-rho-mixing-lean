# Quotient-Native Non-Reversible Pollard-ρ Mixing and Standard-Model Optimal Collision Bounds

**Author:** Saurabh Kumar ([ORCID 0009-0004-7944-3492](https://orcid.org/0009-0004-7944-3492))  
**Date:** December 2026  
**Repository:** [`sorukumar/quotient-rho-mixing-lean`](https://github.com/sorukumar/quotient-rho-mixing-lean)  
**Artifact:** Machine-checked Lean 4 (`v4.35.0` + Mathlib) formalization (9 original theorems across 4 milestones, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Abstract

Practical elliptic-curve discrete logarithm search on prime-order curves with efficiently computable automorphisms (`secp256k1`, `BLS12-381`, `BN254`, `Pallas`, `Vesta`) runs Pollard-$\rho$ on the orbit quotient $S = (\mathbb{Z}/r\mathbb{Z})/\Lambda$ ($|\Lambda| = m \in \{2, 4, 6\}$) via a canonical representative map (section) $\mathrm{rep}: S \to \mathbb{Z}/r\mathbb{Z}$ and a $k$-adding walk $u \mapsto [\mathrm{rep}(u) + R_{h(u)}]$. Unlike plain Pollard-$\rho$ on $\mathbb{Z}/r\mathbb{Z}$, the quotient Markov kernel $P$ is generally **non-reversible**, **non-doubly-stochastic**, and **non-Cayley**, with a section-dependent stationary distribution $\pi \neq \mu_{\mathrm{orb}}$ that can vanish at $[0]$, while the deterministic walk suffers universal fruitless short cycles.

We present a complete, sorry-free Lean 4 formalization of nine original theorems across four milestones (`M1`–`M4`) that bridge this gap directly on the quotient with **zero Random Oracle Model (ROM) assumptions**:
1. **Universal Arbitrary-Section Spectral Contraction & Mixing** (Theorems 1–3, `M1`): exact factorization of $P$ via orbit symmetrization, section weights, and the lifted Cayley operator; universal $L^2(\mu_{\mathrm{orb}})$ contraction $\|(Q_0 P Q_0) f\| \le \sqrt{m}\,\lambda_{\mathrm{Cay}}(R)\,\|f\|$ independent of `rep` (plus the M2 doubling-branch extension); worst-case total-variation and entrywise mixing, stationary $\chi^2$ control $\sqrt{\chi^2} \le \varepsilon$, and uniform-in-$t$ $L^2(\mu_{\mathrm{orb}})$ defect control eliminating burn-in.
2. **Stationary Bias & Obstruction Theory** (Theorems 4–5, `M2`): exact 2-step continuum `min`-rep ramp law ($\mathrm{TV} = |2p - 1|/4$, $\kappa = 1 + (2p - 1)^2/3$) and finite-$r$ zero-in-degree law at $[0]$; universal fruitless $2\ell$-cycle algebraic identities for even $m \ge 2$, exact M3 symmetrized-pool lumpability paired with $m$-fold 2-cycle and $m^2$-fold 4-cycle traps, and explicit memoryless single-walk survival ceilings.
3. **Explicit $\mathbb{F}_{2^s}$ $t$-Wise Independence & Trail Concentration** (Theorems 6–7, `M3`): explicit $\mathbb{F}_{2^s}$ polynomial hash construction proving exact $q$-trail trajectory law equivalence to a full random oracle whenever $q(L - 1) \le t$ (covering coalescing trails); Hilbert–Schmidt trace bound $\|T\|_{\mathrm{HS}}^2 \le \alpha_r r / k - 1$ tightening trail self-collision to $\eta(L) = O(mL/k + L^2 m/r)$, $B$-truncation heavy-set control, and Bonferroni double-intersection bounds.
4. **Standard-Model Multi-Trail & Distinguished-Point Quotient Pollard-$\rho$** (Theorems 8–9, `M4`): explicit finite-$r$ Paley–Zygmund collision lower bounds under degree-$(t - 1)$ $\mathbb{F}_{2^s}$ polynomial hashing ($O(\log^2 r)$-bit hash seed, zero ROM) and 2-wise independent affine distinguished-point predicates, Hoeffding-without-replacement concentration at sharp $k = \Theta(m \ln r)$, exact expected DP storage, and exact $1 - 1/r$ discrete-logarithm recovery.

Four scope caveats are stated explicitly: (i) the concrete constant in $k = \Theta(m \ln r)$ is large ($k/(m \ln r) \approx 296\text{–}492$ at $\gamma_0 = 1/6$), so the finite-$r$ bound targets asymptotic/cryptographic scales rather than small-$r$ parameter tuning; (ii) total group operations are strictly $O(\sqrt{r/m})$ with zero extra logarithmic factor, while per-step Horner evaluation of the degree-$O(\log r)$ $\mathbb{F}_{2^s}$ hash incurs an $O(\log r)$ finite-field arithmetic cost; (iii) using short trails $L = \Theta(\ln r)$ requires $M = \Theta(\sqrt{r/m}/\ln r)$ trails and expected stored distinguished points $\Theta(\sqrt{r/m}/\ln r)$—i.e., $\tilde{O}(\sqrt{r/m})$ memory rather than $O(1)$-space Pollard-$\rho$ (comparable in asymptotic space to deterministic Baby-Step Giant-Step while avoiding the ROM via an $O(\log^2 r)$-bit hash seed); and (iv) both the zero-seed fixed public hash case and constant-$k = O(1)$ quotient expansion remain open problems outside the formal suite.

---

## 1. Cryptographic Context and Positioning

On a prime-order elliptic-curve subgroup $G \cong (\mathbb{Z}/r\mathbb{Z}, +)$ endowed with an efficiently computable automorphism subgroup $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ of order $m$ ($m = 2$ from point negation on all curves; $m = 4$ on $j = 1728$ curves; $m = 6$ on $j = 0$ curves such as `secp256k1`, `BLS12-381`, `BN254`, `Pallas`, and `Vesta`), equivalence-class Pollard-$\rho$ search (Wiener–Zuccherato 1998; Gallant–Lambert–Vanstone 2000; Bos–Kleinjung–Lenstra 2010) operates on the $N = 1 + (r - 1)/m$ orbits $S = (\mathbb{Z}/r\mathbb{Z})/\Lambda$. Choosing a canonical representative $\mathrm{rep}(u) \in u$ for each orbit $u \in S$ and a table of $k$ nonzero addends $R_j = c_j + d e_j \in \mathbb{F}_r^*$ defines the deterministic map
$$T_h(u) := [\mathrm{rep}(u) + R_{h(u)}], \qquad h : S \to \mathrm{Fin}\,k.$$

Existing rigorous analyses leave two fundamental gaps:
- **Parallel Distinguished-Point Analysis (van Oorschot–Wiener 1999):** Analyzes multi-trail DP search in the Random Oracle Model assuming i.i.d. uniform next-state draws on $S$ (exponential randomness, no non-reversible quotient transition matrix $P$, no canonicalizer-induced stationary bias $\pi \neq \mu_{\mathrm{orb}}$).
- **Single-Walk Markov Birthday Analysis (Kim–Montenegro–Peres–Tetali 2010):** Proves optimal $O(\sqrt{r})$ collision for Pollard's *three-branch* walk (relying on the squaring step) on plain $\mathbb{Z}/r\mathbb{Z}$ in the ROM (for $k$-adding walks, Bos–Dudeanu–Jetchev 2014 give $O(\sqrt{r\log r})$ under an idealized i.i.d. step model). On the quotient $S$ ($m \ge 2$ even), a single memoryless walk cannot reach $\sqrt{N}$ steps without collapsing into universal fruitless 2-cycles in $O(mk \ln r)$ steps (Theorem 5), and derandomizing a single length-$\sqrt{N}$ walk would demand $\Theta(\sqrt{N})$-wise independence (an exponential seed).

**Key Architectural Insight:** Combining a **quotient-native $L^2(\mu_{\mathrm{orb}})$ spectral contraction** (which avoids any dependence on $\mathrm{rep}$ or $\pi_{\min}$) with a **short-trail multi-trail Paley–Zygmund engine** ($M = \Theta(\sqrt{r/m}/\ln r)$ independent starts of length $L = \lceil \ln r \rceil$) resolves both barriers simultaneously: (1) memoryless short trails never need lookahead, bypassing single-walk fruitless-cycle collapse; (2) every second-moment term queries $h$ on at most $4(L - 1) = O(\log r)$ distinct orbits (even under trail coalescence!), so an explicit degree-$(t - 1)$ polynomial hash over $\mathbb{F}_{2^s}$ with an $O(\log^2 r)$-bit hash seed reproduces the exact random-oracle second moment point-by-point; and (3) both walk additions and Shamir-trick trail initializations total $O(\sqrt{r/m})$ group operations with zero extra logarithmic factor.

---

## 2. Milestone M1: Quotient-Native Non-Reversible Spectral Theory (Theorems 1–3)

Throughout, let $r$ be prime (`Fact (Nat.Prime r)`), $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ a subgroup of order $m \ge 2$, `Orb r Λ` the orbit quotient $S = (\mathbb{Z}/r\mathbb{Z})/\Lambda$, $\mu_{\mathrm{orb}}(u) = |\{x \in \mathbb{Z}/r\mathbb{Z} : [x] = u\}|/r$ (so $\mu_{\mathrm{orb}}([0]) = 1/r$ and $\mu_{\mathrm{orb}}(u) = m/r$ for $u \neq [0]$), `rep` any section (`∀ u, orbMk Λ (rep u) = u`), $P = \mathrm{quotKernel}\;\Lambda\;\mathrm{rep}\;R$ the transition matrix $P(u, v) = \frac{1}{k}\#\{j : [\mathrm{rep}(u) + R_j] = v\}$, and $Q_0 = I - \mathbf{1}\mu_{\mathrm{orb}}^T$ the orthogonal projection onto $\mathbf{1}^\perp \subset L^2(S, \mu_{\mathrm{orb}})$.

### Theorem 1 (`QuotientRhoMixing.quotient_operator_identities`)
For every prime $r$, subgroup $\Lambda$, arbitrary section `rep`, $k \ge 1$, and addend tuple $R : \mathrm{Fin}\,k \to \mathbb{Z}/r\mathbb{Z}$:
1. **Exact Quotient Operator Factorization:** Lifting $f : S \to \mathbb{C}$ to the $\Lambda$-invariant function $\tilde{f}(z) = f([z])$ on $\mathbb{Z}/r\mathbb{Z}$,
   $$(P f)([x]) = \big(\mathrm{symProj}_\Lambda\big(\mathrm{secWeight}_{\mathrm{rep}} \cdot \mathrm{cayleyOp}_R(\tilde{f})\big)\big)(x),$$
   where $\mathrm{secWeight}_{\mathrm{rep}}(y) = |u|$ if $y = \mathrm{rep}(u)$ and $0$ otherwise.
2. **Exact Column-Sum Defect:** Measuring non-double-stochasticity relative to $\mu_{\mathrm{orb}}$,
   $$\mathrm{colDefect}(u) := \frac{(\mu_{\mathrm{orb}} P)(u)}{\mu_{\mathrm{orb}}(u)} - 1 = \big(\mathrm{symProj}_\Lambda(\mathrm{cayleyOp}_{-R}(\mathrm{secWeight}_{\mathrm{rep}} - 1))\big)(x) \quad ([x] = u).$$
3. **Stationary-Free Power Identity:** Because $P\mathbf{1} = \mathbf{1}$ implies $Q_0 P = Q_0 P Q_0$, induction yields $Q_0 P^t = (Q_0 P Q_0)^t$ for all $t \ge 1$, decoupling operator contraction entirely from the unknown stationary distribution $\pi$.

### Theorem 2 (`QuotientRhoMixing.universal_section_quotient_contraction`)
Define the lifted Cayley spectral parameter $\lambda_{\mathrm{Cay}}(R) := \max_{a \in \mathbb{F}_r^*} \big|\frac{1}{k}\sum_{j=0}^{k-1} e^{2\pi i a R_j / r}\big|$ and $\gamma := \sqrt{m}\,\lambda_{\mathrm{Cay}}(R)$. For **every** section `rep`:
1. **Universal $L^2(\mu_{\mathrm{orb}})$ Contraction:** For all $f : S \to \mathbb{C}$,
   $$\|(Q_0 P Q_0) f\|_{L^2(\mu_{\mathrm{orb}})} \le \gamma\,\|f\|_{L^2(\mu_{\mathrm{orb}})}.$$
   *Proof mechanism:* By Theorem 1, $P f$ lifts to $\Pi_\Lambda W_{\mathrm{rep}} C_R \tilde{f}$ on $L^2(\mathbb{Z}/r\mathbb{Z}, \mathrm{Unif})$. On $\mathbf{1}^\perp$, $C_R$ contracts by $\lambda_{\mathrm{Cay}}(R)$ (Plancherel on $\mathbb{Z}/r\mathbb{Z}$), while $\mu_{\mathrm{orb}}(u) \le m/r$ together with injectivity of `rep` yields $\|P Q_0 f\|_{L^2(\mu_{\mathrm{orb}})} \le \sqrt{m}\,\|C_R \tilde{g}\|_{L^2}$ with zero dependence on how `rep` chooses orbit representatives.
2. **Spectral Gap & Unique Stationarity:** Whenever $\gamma < 1$, every non-constant eigenvalue $\lambda \in \mathbb{C}$ of $P$ satisfies $|\lambda| \le \gamma$, and $P$ admits a unique stationary distribution $\pi$ (`∃! π, isStationary P π`), obtained via Neumann series on $T = Q_0 P Q_0$.
3. **M2 Doubling-Branch Extension:** For any doubling probability $p_d \in [0, 1]$, the mixture $P_{\mathrm{M2}} = (1 - p_d) P + p_d D$ (where $D$ is the deterministic orbit-doubling permutation $[x] \mapsto [2x]$, unitary on $L^2(\mu_{\mathrm{orb}})$) contracts by $\gamma_{\mathrm{M2}} = (1 - p_d)\gamma + p_d$, with matching eigenvalue bound and unique stationary distribution whenever $\gamma_{\mathrm{M2}} < 1$.

### Theorem 3 (`QuotientRhoMixing.quotient_mixing_and_stationary_chi2`)
Whenever $\gamma < 1$ and $\pi$ is stationary for $P$, let $\varepsilon := \sqrt{1 - 1/m}\,\gamma / (1 - \gamma)$ and $\chi^2 := \sum_u \mu_{\mathrm{orb}}(u)(\pi(u)/\mu_{\mathrm{orb}}(u) - 1)^2$. Then:
1. **Worst-Case TV & Entrywise Mixing:** For all $t \in \mathbb{N}$ and $u, v \in S$,
   $$\frac{1}{2}\sum_v |P^t(u, v) - \pi(v)| \le \sqrt{r}\,\gamma^t, \qquad |P^t(u, v) - \pi(v)| \le \left(\sqrt{\frac{\mu_{\mathrm{orb}}(v)}{\mu_{\mathrm{orb}}(u)}} + \sqrt{\mu_{\mathrm{orb}}(v)\,\chi^2}\right)\gamma^t.$$
2. **Stationary $\chi^2$ & TV Control:** Using $\|\mathrm{secWeight}_{\mathrm{rep}} - 1\|_{L^2}^2 \le m - 1$ inside Theorem 1's column-defect identity gives $\|\mathrm{colDefect}\|_{L^2(\mu_{\mathrm{orb}})} \le \sqrt{1 - 1/m}\,\gamma$, so Neumann inversion yields $\sqrt{\chi^2} \le \varepsilon$ and $\mathrm{TV}(\pi, \mu_{\mathrm{orb}}) \le \frac{1}{2}\sqrt{\chi^2}$.
3. **Uniform-in-$t$ $L^2(\mu_{\mathrm{orb}})$ Defect Control (Lemma 4.1):** For **every** $t \in \mathbb{N}$, $\nu_t := \mu_{\mathrm{orb}} P^t$ satisfies
   $$\left\|\frac{\nu_t}{\mu_{\mathrm{orb}}} - 1\right\|_{L^2(\mu_{\mathrm{orb}})} = \left\|\sum_{s=0}^{t-1} (T^*)^s\,\mathrm{colDefect}\right\|_{L^2(\mu_{\mathrm{orb}})} \le \varepsilon.$$
   Because this holds from $t = 0$ onward (not merely after mixing), it completely eliminates any burn-in phase $D$ in Milestone M4.

---

## 3. Milestone M2: Stationary Bias and Quotient Obstructions (Theorems 4–5)

### Theorem 4 (`QuotientRhoMixing.min_rep_continuum_ramp_and_zero_indegree`)
1. **Exact Continuum `min`-rep 2-Step Ramp Law:** For $m = 2$ with `min`-rep representatives in $[0, r/2)$ and a fraction $p \in [0, 1]$ of positive addends in $(0, r/2)$, the continuum transition density $K_p(u, v) = p K_+(u, v) + (1 - p)(2 - K_+(u, v))$ on $[0, 1]^2$ (where $K_+(u, v) = \mathbf{1}_{u \le v} + \mathbf{1}_{1 \le u + v}$) satisfies for all $p \in \mathbb{R}$ and $u, w \in [0, 1]$:
   $$\int_0^1 K_p(u, v)\,K_p(v, w)\,dv = \mathrm{contRamp}(p, w) := 1 + (2p - 1)(2w - 1),$$
   $$\int_0^1 \mathrm{contRamp}(p, v)\,K_p(v, w)\,dv = \mathrm{contRamp}(p, w),$$
   with exact total-variation bias $\frac{1}{2}\int_0^1 |\mathrm{contRamp}(p, v) - 1|\,dv = |2p - 1|/4$ (reaching $1/4$ for canonicalized addends $p = 1$) and exact collision speedup factor $\kappa = \int_0^1 \mathrm{contRamp}(p, v)^2\,dv = 1 + (2p - 1)^2/3$ (reaching $4/3$ at $p = 1$).
2. **Finite-$r$ Zero-In-Degree Law at $[0]$:** For any prime $r$, even $m \ge 2$, arbitrary section `rep`, and any addends $R$, $\sum_{u \in S} P(u, [0]) = \frac{1}{k}\#\{j : -R_j \in \mathrm{range}(\mathrm{rep})\}$. Whenever every addend is nonzero and canonicalized ($R_j \in \mathrm{range}(\mathrm{rep})$, so $-R_j \notin \mathrm{range}(\mathrm{rep})$ since $-1 \in \Lambda$), $P(u, [0]) = 0$ for all $u$ and every stationary vector satisfies $\pi([0]) = 0$—showing why $\pi_{\min}$-based reversible tools break on real quotient walks while $L^2(\mu_{\mathrm{orb}})$ contraction succeeds.

### Theorem 5 (`QuotientRhoMixing.obstruction_fruitless_cycles_and_m3_trap`)
For any prime $r$, even $m = |\Lambda| \ge 2$, and $k \ge 1$:
1. **Universal Fruitless $2\ell$-Cycles:** For every $\ell \ge 1$, any starting triple $(x_0, a_0, b_0)$, secret $d$, addends $c, e$, step-index pattern $j : \mathrm{Fin}\,\ell \to \mathrm{Fin}\,k$, and arbitrary $\ell - 1$ free twists $\lambda_0, \dots, \lambda_{\ell-2} \in \Lambda$, completing the $\ell$-th twist to achieve $\prod_{i=0}^{\ell-1} \mathrm{tw}_0(i) = -1$ produces a $2\ell$-step walk returning $(x_{2\ell}, a_{2\ell}, b_{2\ell}) = (x_0, a_0, b_0)$ identically—yielding a completely fruitless cycle with zero information on $d$.
2. **M3 Symmetrized-Pool Lumpability vs. $m\times / m^2\times$ Trap:** If $R$ is $\Lambda$-invariant (every $g \in \Lambda$ permutes $R$), then $P$ is completely section-independent, $\mu_{\mathrm{orb}}$-reversible, preserves $\mu_{\mathrm{orb}}$, and has real Cayley eigenvalues with explicit orbit-averaged Fourier eigenvectors $f_a(u) = \mathrm{symProj}_\Lambda(\chi_a)(\mathrm{rep}(u))$. However, if $(c, e)$ is jointly $\Lambda$-invariant, **every** single-step twist $g_1 \in \Lambda$ admits a paired index $j_1$ closing a fruitless 2-cycle (zero twist constraint, $m\times$ higher rate $1/k$), and **every** twist triple $(g_1, g_2, g_3) \in \Lambda^3$ admits $(j_2, j_3)$ closing a fruitless 4-cycle ($m^2\times$ higher rate $1/k^2$, bypassing 2/3-cycle lookahead).
3. **Memoryless Single-Walk Survival Ceilings:** For injective nonzero $R$, any $K \in \mathbb{N}$, and any start $x_0$:
   - Under uniform random $(\mathrm{rep}, h)$, avoiding repeats for $2K + 1$ states has probability $\le \big(1 - \frac{1 - 1/k}{mk}\big)^K$;
   - Under $\Lambda$-invariant $R$ (M3) and **every** deterministic section `rep`, under uniform $h$, survival has probability $\le \big(1 - \frac{1 - 1/k}{k}\big)^K$.

---

## 4. Milestone M3: $\mathbb{F}_{2^s}$ $t$-Wise Independence & Trail Concentration (Theorems 6–7)

### Theorem 6 (`QuotientRhoMixing.gf2_poly_twise_indep_and_qtrail_equiv`)
1. **Explicit $\mathbb{F}_{2^s}$ Embedding & Balanced Projection:** For all $1 \le s$, $b \le s$, and any finite state space $S$ with $|S| \le 2^s$, there exist a finite field $F$ of size $2^s$ as an $\mathbb{F}_2$-algebra, an injection $\iota : S \hookrightarrow F$, a surjective $\mathbb{F}_2$-linear map $L : F \to \mathbb{F}_2^b$, and an equivalence $e : \mathbb{F}_2^b \simeq \mathrm{Fin}(2^b)$ such that every fiber of $\phi = e \circ L$ has exact size $2^{s - b}$.
2. **Exact $t$-Wise Independence (Wegman–Carter Stepping-Stone):** Following the classical Wegman–Carter (1981) finite-field polynomial family composed with a balanced projection, for any finite field $F$, injective $\iota : S \hookrightarrow F$, and balanced $\phi : F \to \mathrm{Fin}\,k$, the degree-$(t - 1)$ polynomial hash `polyHash ι φ c u = φ(∑_{j < t} c_j ι(u)^j)` maps every $t$ distinct inputs uniformly onto $(\mathrm{Fin}\,k)^t$ (`#consistent * k^t = |F|^t`, proved via Vandermonde invertibility).
3. **Exact $q$-Trail Law Equivalence (Lemma 4.5):** Whenever $q(L - 1) \le t$, for **every** $q$-tuple of length-$L$ trajectories $\tau : \mathrm{Fin}\,q \to \mathrm{Fin}\,L \to S$—including coalescing trajectories—the joint probability under `polyHash` with uniform $(c, x_0)$ is **identically equal** to the joint probability under a full uniform random oracle $h \in (S \to \mathrm{Fin}\,k)$. Coalescence only reduces the number of distinct queried states $|U(\tau)| \le q(L - 1) \le t$, so $t = 4(L - 1)$ (basic) or $t = 4(2L - 1)$ (DP) reproduces the exact oracle second moment including every coalescence term.

### Theorem 7 (`QuotientRhoMixing.trail_survival_truncation_and_bonferroni`)
For injective nonzero $R$ with $\gamma < 1$, let $T = Q_0 P Q_0$ and $\alpha_r = 1 + (2m - 1)/r$. Theorem 7 proves four explicit finite-$r$ bounds directly for the Markov law `markovTrailProb`:
1. **Hilbert–Schmidt & Trace Bounds:** $\|T\|_{\mathrm{HS}, \mu_{\mathrm{orb}}}^2 = \sum_{u,v} \frac{\mu_{\mathrm{orb}}(u)}{\mu_{\mathrm{orb}}(v)} T(u, v)^2 \le \alpha_r r / k - 1$, implying for every $s \ge 2$ that $|\mathrm{tr}(T^s)| \le \gamma^{s - 2} \alpha_r r / k$ and $\mathrm{tr}(P^s) \le 1 + \gamma^{s - 2} \alpha_r r / k$. Crucially, the factor $1/k$ sits in front of $\gamma^{s - 2}$ for *all* $s \ge 2$, tightening self-collision to $O(mL/k)$ and enabling $k = \Theta(m \ln r)$.
2. **Trail Self-Collision Bound (Lemma 4.2):** For $L \ge 2$, the probability a length-$L$ Markov trail repeats a state is at most `etaUB r m k L γ ε` $= O(mL/k + L^2 m / r)$.
3. **$B$-Truncation Heavy-Set Bound (Lemma 4.3):** For $L \ge 1$, $\delta_{\mathrm{h}} \in (0, 1)$, and $B = \mathrm{truncB}(L, \varepsilon, \delta_{\mathrm{h}})$ ($1 + u + \sqrt{u}$ with $u = L\varepsilon^2 / \delta_{\mathrm{h}}$), the probability a trail visits any state where the time-averaged density $\bar{\nu}_L(u) > B\,\mu_{\mathrm{orb}}(u)$ is at most `etaH L ε B` $\le \delta_{\mathrm{h}}$. Truncation confines revealed states to a deterministically light set $\bar{\nu}_L(u) \le B m / r$ without any $\|\pi\|_\infty$ assumption or $\varepsilon \to 0$ hypothesis.
4. **Bonferroni Double-Intersection Bound (Lemma 4.4):** For $L \ge 2$, $j_1 \ge 2$, $j_2 \ge 1$, and any injective-trail predicate `Eok`, the expected number of unordered pairs of shared states between two independent trails on `Eok` is bounded by $(L^2 / |S|)(1 + (m - 1)/r)(1 + \varepsilon^2)(\mathrm{deltaSame} + \mathrm{deltaRev})$.

---

## 5. Milestone M4: Standard-Model Multi-Trail & Distinguished-Point Quotient Pollard-ρ (Theorems 8–9)

### Theorem 8 (`QuotientRhoMixing.standard_model_multitrail_quotient_rho`)
1. **Standard-Model Multi-Trail Paley–Zygmund Lower Bound (Zero ROM):** For prime $r$, $|\Lambda| = m \ge 2$, arbitrary section `rep`, $k \ge 1$, injective nonzero $R$ with $\gamma < 1$, $L \ge 2$, $M \ge 4$, $\delta_{\mathrm{h}} \in (0, 1)$, and any finite field $F$ with injective $\iota : S \hookrightarrow F$ and balanced $\phi : F \to \mathrm{Fin}\,k$, set $t = 4(L - 1)$, $B = \mathrm{truncB}(L, \varepsilon, \delta_{\mathrm{h}})$, $\eta = \mathrm{etaUB}$, $\eta_{\mathrm{h}} = \mathrm{etaH}$,
   $$\rho_{\mathrm{low}} := (1 - \eta - \eta_{\mathrm{h}})^2 - \left(1 + \frac{m - 1}{r}\right)(1 + \varepsilon^2)\big(\mathrm{deltaSame}(r, m, k, L, 2, \gamma, \varepsilon) + \mathrm{deltaRev}(r, m, k, L, 2, \gamma, \varepsilon)\big),$$
   $$\mu_{\mathrm{low}} := \binom{M}{2}\frac{L^2}{|S|}\,\rho_{\mathrm{low}}, \qquad \mathrm{pzLowerBound}(\mu, E_{\mathrm{cov}}) := \frac{1}{1 + \mu^{-1} + E_{\mathrm{cov}}\mu^{-2}}.$$
   Whenever $\eta + \eta_{\mathrm{h}} < 1$ and $\rho_{\mathrm{low}} > 0$, the multi-trail collision probability under `polyHash ι φ c` with uniform $(c, x_0) \in F^t \times (\mathbb{Z}/r\mathbb{Z})^M$ satisfies
   $$\Pr[\exists\,\alpha < \beta,\;\exists\,t_1, t_2 < L,\;\mathrm{rhoTrail}_\alpha(t_1) = \mathrm{rhoTrail}_\beta(t_2)] \ge \mathrm{pzLowerBound}\big(\mu_{\mathrm{low}},\,\mathcal{E}_{\mathrm{triple}} + \mathcal{E}_{\mathrm{coal}}\big),$$
   where $\mathcal{E}_{\mathrm{triple}} = 2M(M - 1)(M - 2)(BmL^2/r)^2$ controls shared-trail triples and $\mathcal{E}_{\mathrm{coal}} = 3M(M - 1)(M - 2)(M - 3)(BmL^2/r)^3$ bounds 4-trail crossing/coalescence via sequential first-hit conditioning on the $B$-truncated light set (while disjoint non-crossing trail pairs enjoy exact negative covariance $6\binom{M}{4} p_2^2 \le \mu^2$).
2. **Hoeffding Without Replacement at $k = \Theta(m \ln r)$:** Over the uniform space $\Omega_R$ of injective nonzero addend tuples $R : \mathrm{Fin}\,k \to \mathbb{Z}/r\mathbb{Z}$ ($1 \le k \le r - 1$), applying Hoeffding's (1963, Theorem 4) without-replacement convexity reduction as an internal proof lemma (`M4/Hoeffding.lean`) proves for $\tau > 1/(r - 1)$:
   $$\Pr_{R \sim \Omega_R}[\lambda_{\mathrm{Cay}}(R) \ge \tau] \le 2(r - 1)\exp\!\left(-\frac{k(\tau - 1/(r - 1))^2}{4}\right).$$
   Hence for any $\gamma_0$ with $\gamma_0 / \sqrt{m} > 1/(r - 1)$ and $k \ge 4\ln(2r(r - 1)) / (\gamma_0/\sqrt{m} - 1/(r - 1))^2 = \Theta(m \ln r)$, $\Pr_{R \sim \Omega_R}[\gamma < \gamma_0] \ge 1 - 1/r$.
3. **Exact $1 - 1/r$ Discrete-Log Recovery:** For **every** fixed hash $h$, section `rep`, coefficients $(c, e)$, secret $d$, and starting orbits $x_0$, any distinct-trail collision $\mathrm{rhoTrail}_\alpha(t_1) = \mathrm{rhoTrail}_\beta(t_2)$ ($\alpha \neq \beta$) recovers $d$ via $\mu_m$-twist tracking (`dlogRecovers`) with **exact** probability $1 - 1/r$ over uniform $b_0 : \mathrm{Fin}\,M \to \mathbb{Z}/r\mathbb{Z}$ (with $a_0 = x_0 - d b_0$ holding the walk trajectories completely invariant).

### Theorem 9 (`QuotientRhoMixing.standard_model_dp_quotient_rho`)
Extending trail length to $2L$ with $t = 4(2L - 1)$ and sampling an independent 2-wise independent affine distinguished-point predicate `affineDP ι A (a, b) u := (a * ι u + b ∈ A)` with density $\theta = |A|/|F| \ge 1/L$:
1. Whenever $\eta_2 + \eta_{\mathrm{h}, 2} < 1$ and $\rho_{\mathrm{dp}} > 0$, `pGood` (existence of an injective, $B_2$-light trail $\alpha$ of length $2L$ colliding in its first $L$ steps with a trail $\beta$ whose prefix up to collision is $B_2$-light) is bounded below by $\mathrm{pzLowerBound}(\mu_{\mathrm{dp}}, \mathcal{E}_{\mathrm{triple}}(2L) + \mathcal{E}_{\mathrm{coal}}(2L))$.
2. Conditional on `dpGoodEvent`, the merged length-$\ge L$ suffix along trail $\alpha$ contains at least $L$ distinct orbits, so 2-wise independent Paley–Zygmund on `affineDP` yields $\Pr[\mathrm{dpDetected}] \ge \frac{1}{2 - 1/L}\,p_{\mathrm{good}} > \frac{1}{2}\,p_{\mathrm{good}}$.
3. For every fixed $(c, x_0)$, expected total stored distinguished points over uniform $(a, b) \in F^2$ equals $2ML(|A|/|F|)$ exactly—and when $|A| = \lfloor (|F| + L - 1)/L \rfloor$, this is $\le 2M(1 + L/|F|) = O(\sqrt{r/m}/\ln r)$.
4. Every detected distinct-trail DP collision recovers $d$ with exact probability $1 - 1/r$ over uniform $b_0$.

---

## 6. Empirical Parameter Witnesses & Honest Scope Boundaries

Evaluating the explicit formulas of Theorems 8 and 9 outside Lean via `paper/scripts/parameter_table.py --markdown` at $L = \lceil \ln r \rceil$, $\gamma_0 = 1/6$, $\delta_{\mathrm{h}} = 0.06$, and $k = 2^{\lceil \log_2 k_{\min}\rceil} \in [296, 492]\,m \ln r$ confirms non-vacuous finite-$r$ bounds across scales (DP rows include the 2-element affine DP key alongside the polynomial hash seed):

| Scale ($r$) | $m$ | Mode | $k = 2^b$ | $t$ | Seed + Key (KB) | $\eta$ | $\eta_{\mathrm{h}}$ | $\rho_{\mathrm{low}}$ | $\mu_{\mathrm{low}}$ | $\mathcal{E}_{\mathrm{triple}}$ | $\mathcal{E}_{\mathrm{coal}}$ | $\mathrm{PZ}_{\mathrm{lb}}$ | Recovery LB |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^{9}$ | 2 | Basic ($c = 4$) | 16,384 | 80 | 0.28 | 0.0046 | 0.0481 | 0.8530 | 6.82 | `1.36e+01` | `8.16e-01` | 0.6866 | **0.6866** |
| $10^{12}$ | 2 | Basic ($c = 4$) | 16,384 | 108 | 0.51 | 0.0062 | 0.0489 | 0.8492 | 6.79 | `9.09e-01` | `2.89e-03` | 0.8569 | **0.8569** |
| $10^{12}$ | 6 | Basic ($c = 4$) | 65,536 | 108 | 0.50 | 0.0057 | 0.0503 | 0.8470 | 6.78 | `3.69e+00` | `3.11e-02` | 0.8139 | **0.8139** |
| $2^{64}$ | 6 | Basic ($c = 4$) | 131,072 | 176 | 1.33 | 0.0046 | 0.0517 | 0.8467 | 6.77 | `3.16e-03` | `1.51e-08` | 0.8713 | **0.8713** |
| $2^{128}$ | 6 | Basic ($c = 4$) | 262,144 | 352 | 5.41 | 0.0047 | 0.0535 | 0.8433 | 6.75 | `5.00e-12` | `2.04e-26` | 0.8709 | **0.8709** |
| $2^{256}$ | 6 | Basic ($c = 4$) | 524,288 | 708 | 21.95 | 0.0047 | 0.0550 | 0.8404 | 6.72 | `1.98e-30` | `1.67e-63` | 0.8705 | **0.8705** |
| $2^{64}$ | 6 | DP ($c = 5, \theta = 1/L$) | 131,072 | 356 | 2.71 | 0.0095 | 0.0535 | 0.7026 | 8.78 | `3.46e-01` | `1.55e-05` | 0.8942 | **0.4521** |
| $2^{256}$ | 6 | DP ($c = 5, \theta = 1/L$) | 524,288 | 1,420 | 44.09 | 0.0095 | 0.0563 | 0.6980 | 8.73 | `2.32e-28` | `1.90e-60` | 0.8972 | **0.4499** |

### Explicit Scope Notes & Open Problems

1. **Concrete Constant in $k = \Theta(m \ln r)$:** Although Theorem 8 attains the sharp asymptotic scaling $k = \Theta(m \ln r)$, the explicit finite-$r$ constant is large ($k / (m \ln r) \approx 296\text{–}492$ at $\gamma_0 = 1/6$). The explicit lower bound is weak at very small $r$ and should not be read as implying small-$r$ optimality of the theoretical $k$.
2. **Per-Step $O(\log r)$ Finite-Field Hash Cost Alongside Optimal $O(\sqrt{r/m})$ Group Operations:** With $L = \lceil \ln r \rceil$ and $M = \Theta(\sqrt{r/m}/\ln r)$, total **elliptic-curve group operations** (both walk steps and Shamir-trick multi-scalar trail starts) are strictly $O(\sqrt{r/m})$ with zero extra logarithmic factor. Evaluating the degree-$(4L - 5)$ (or $(8L - 5)$) polynomial hash over $\mathbb{F}_{2^s}$ by Horner's rule adds $O(\log r)$ $\mathbb{F}_{2^s}$-multiplications per step (polynomial time per step, completely standard model).
3. **Space Tradeoff vs. Baby-Step Giant-Step ($\tilde{O}(\sqrt{r/m})$ DP Memory):** Because polynomial-seed derandomization keeps trail lengths short ($L = \Theta(\ln r)$), launching $M = \Theta(\sqrt{r/m}/\ln r)$ trails yields expected distinguished-point storage $2M(1 + L/|F|) = \Theta(\sqrt{r/m}/\ln r) = \tilde{O}(\sqrt{r/m})$ (Theorem 9) rather than the heuristic $O(1)$ space of single-walk Pollard-$\rho$. At that $\tilde{O}(\sqrt{r/m})$ memory scale, deterministic Baby-Step Giant-Step (BSGS) already solves ECDLP in $O(\sqrt{r/m})$ operations without randomness or large $k$; the contribution here is a non-asymptotic standard-model analysis of multi-trail quotient Pollard-$\rho$ with an explicit $O(\log^2 r)$-bit hash seed and embarrassingly parallel short trails.
4. **Zero-Seed Fixed Public Hash (Open Problem):** Proving $O(\sqrt{r/m})$ collision for a single fixed zero-seed public hash (such as $h(u) = \mathrm{rep}(u) \bmod k$, with randomness solely in starting points) remains open even on plain $\mathbb{Z}/r\mathbb{Z}$ without any quotient, and is outside the formal suite.
5. **Constant-$k = O(1)$ Quotient Expansion (Open Conjecture):** Proving an $r$-independent spectral gap for $k = O(1)$ is provably beyond $\lambda_{\mathrm{Cay}}(R)$ (Dirichlet's pigeonhole theorem forces $\lambda_{\mathrm{Cay}}(R) \ge 1 - O(r^{-2/k})$) and beyond Chung–Diaconis–Graham convolution (state-dependent $\mu_m$ canonicalizer twists break linear unrolling); it likely requires Bourgain–Gamburd / sum-product techniques and is quarantined outside the Lean suite.
6. **Abstract Prime-Order Group & Lookahead Scope:** The formalization models the elliptic-curve subgroup as $(\mathbb{Z}/r\mathbb{Z}, +)$ (`[Fact (Nat.Prime r)]`) rather than Weierstrass coordinates, and non-asymptotic single-walk trapping bounds with $L_0 \ge 2$ lookahead remain outside scope.

---

## 7. Formalization Architecture & Verification

- **Specification Hygiene:** [`Challenge.lean`](Challenge.lean) is 286 lines (27.45 KiB, under the 300-line / 32 KiB specification budget), starts with `module`, uses Mathlib-only `public import`s, and introduces zero custom `structure`, `inductive`, or `class` types. All helper definitions are mirrored verbatim in [`QuotientRhoMixing/Defs.lean`](QuotientRhoMixing/Defs.lean) inside `@[expose] public section`, and [`Solution.lean`](Solution.lean) publicly re-exports all nine proved theorems from `M1_QuotientSpectral`, `M2_BiasAndObstructions`, `M3_BoundedIndepAndTrails`, and `M4_StandardModelCollision`.
- **Methodology & Verification:** Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All nine theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry` across all 21 proof and export modules (while the statement-only specification `Challenge.lean` holds the 9 signatures with `sorry` and `warn.sorry = false` scoped solely to `Challenge`), and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Local paranoid multi-kernel `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` passes across all six kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`: `Your solution is okay!`) for all nine theorems against `Challenge.lean` (separate from any Palomar Registry sandboxed verification).

---

## References

- J. M. Pollard, *Monte Carlo Methods for Index Computation (mod p)*, Mathematics of Computation **32**(143), 918–924 (1978). `doi:10.1090/S0025-5718-1978-0491431-9`
- W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the American Statistical Association **58**(301), 13–30 (1963). `doi:10.1080/01621459.1963.10500830`
- M. N. Wegman and J. L. Carter, *New Hash Functions and Their Use in Authentication and Set Equality*, Journal of Computer and System Sciences **22**(3), 265–279 (1981). `doi:10.1016/0022-0000(81)90033-7`
- F. R. K. Chung, P. Diaconis, and R. L. Graham, *Random Walks Arising in Random Number Generation*, The Annals of Probability **15**(3), 1148–1165 (1987). `doi:10.1214/aop/1176992088`
- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms **5**(2), 271–284 (1994). `doi:10.1002/rsa.3240050203`
- M. J. Wiener and R. J. Zuccherato, *Faster Attacks on Elliptic Curve Cryptosystems*, SAC 1998, LNCS **1556**, pp. 190–200 (1999). `doi:10.1007/3-540-48892-8_15`
- P. C. van Oorschot and M. J. Wiener, *Parallel Collision Search with Cryptanalytic Applications*, Journal of Cryptology **12**(1), 1–28 (1999). `doi:10.1007/PL00003816`
- R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Improving the Parallelized Pollard Lambda Search on Anomalous Binary Curves*, Mathematics of Computation **69**(232), 1699–1705 (2000). `doi:10.1090/S0025-5718-99-01119-9`
- J. W. Bos, T. Kleinjung, and A. K. Lenstra, *On the Use of the Negation Map in the Pollard Rho Method*, ANTS-IX 2010, LNCS **6197**, pp. 66–82 (2010). `doi:10.1007/978-3-642-14518-6_9`
- J. H. Kim, R. Montenegro, Y. Peres, and P. Tetali, *A Birthday Paradox for Markov chains with an optimal bound for collision in the Pollard Rho algorithm for discrete logarithm*, The Annals of Applied Probability **20**(2), 495–521 (2010). `doi:10.1214/09-AAP625`
