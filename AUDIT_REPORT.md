VERDICT: NEEDS_FIX

# Final Independent Cold Audit — `quotient-rho-mixing-lean`

- **Auditor posture:** Ruthless independent Palomar Registry reviewer. Adversarial, non-interactive.
- **Date:** 2026-12-17
- **Toolchain:** `leanprover/lean4:v4.35.0` + Mathlib `v4.35.0`
- **Resource pin:** all Lean/Lake invoked under `taskset -c 8-11` (no `-j`).
- **Repo HEAD:** `206ccca` ("Milestone M4 …").

**One-line verdict:** The mathematics is faithful, the kernel accepts every proof with clean
axioms, and the public documentation is honest — **but the mandatory `lake comparator` fails**
(both `--paranoid` and default) on a const mismatch. The deliverable does not pass its own
required verification gate and **cannot be submitted as-is**. One blocking fix is required; it is
a packaging/reproducibility defect, **not** a mathematical cheat.

---

## BLOCKER — B1: `lake comparator` fails (`markovTrailProb._proof_4` const mismatch)

**Mandatory criterion #2 is NOT satisfied.**

Reproduced authoritatively by this auditor (not merely read from the gate log):

```
$ taskset -c 8-11 lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
Building Challenge   → Build completed successfully (2694 jobs).
Building Solution    → Build completed successfully (3015 jobs).
error: Const does not match between challenge and target 'QuotientRhoMixing.markovTrailProb._proof_4'
EXIT=1
```

The failure is **not paranoid-only**. The default comparator fails identically:

```
$ taskset -c 8-11 lake comparator --config comparator.json --inadvisably-no-sandbox
error: Const does not match between challenge and target 'QuotientRhoMixing.markovTrailProb._proof_4'
EXIT=1
```

This matches the most recent pre-audit gate (`runs/2026-12-17-flagship2/logs/gate-final-pre.log`,
17:16): `FAIL: lake comparator failed` → `GATE RESULT: FAIL=1`.

### Root cause (diagnosed, not guessed)

`markovTrailProb` is a frozen `def` (Challenge.lean:89) that appears in the **type** of the frozen
Theorem 7 (`trail_survival_truncation_and_bonferroni`, Challenge.lean:227/229), so it is inside the
comparator's const closure. Its body contains two **inline `by omega` term-mode proofs** for the
`Fin` bounds:

```lean
def markovTrailProb … : ℝ :=
  if hL : 0 < L then muOrb Λ (y ⟨0, hL⟩) *
    ∏ t : Fin (L - 1), P (y ⟨t.val, by omega⟩) (y ⟨t.val + 1, by omega⟩) else 1
```

The Solution mirrors this `def` in `QuotientRhoMixing/Defs.lean:87`. I diffed both bodies: they are
**character-for-character identical**. The divergence is purely in the *auto-generated* proof term
`markovTrailProb._proof_4`, because the two modules elaborate it under **different import
environments**:

| Module | Imports |
|---|---|
| `Challenge.lean` (frozen) | the 7 Mathlib imports only |
| `QuotientRhoMixing/Defs.lean` | the same 7 **plus** `Mathlib.GroupTheory.Sylow`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring` |

The extra tactic/instance environment makes `omega` (or the surrounding `Fin`-coercion
elaboration) emit a structurally different `_proof_4` term. The comparator's const-by-const
structural check rejects it. By proof irrelevance the two terms prove the same `Prop`, so the
definitions are **definitionally equal** and Theorem 7's statement is defeq to the frozen one — but
the comparator (correctly, by design) demands structural reproduction of the frozen const, and that
is what fails.

### Why this is blocking but not a math cheat

- The theorem statements are semantically the frozen ones (identical `def` source; proof-irrelevant
  diff only). There is **no** lift-vs-quotient fallacy and **no** ROM cheat here.
- Nonetheless, criterion #2 — "`lake comparator --paranoid` passed" — is an explicit hard gate, and
  it fails. Palomar submission (`palomar-preflight.yml`, `mode: full`) would fail at the comparator
  step. The repo is not shippable until green.

### Required fix (author action; auditor did not modify sources)

Make the module that mirrors the frozen `def`s elaborate them under **exactly** the 7 frozen
imports, so every environment-sensitive `_proof_N` reproduces the Challenge term byte-for-byte. The
clean approach:

1. Split `QuotientRhoMixing/Defs.lean` into (a) a **pure-mirror** module importing *only* the 7
   frozen Challenge imports and containing the 44 `def`s verbatim, and (b) a lemmas module that
   `import`s (a) plus `Sylow`/`FieldSimp`/`Linarith`/`Positivity`/`Ring` for the downstream proofs.
2. Rebuild and re-run `taskset -c 8-11 lake comparator --config comparator.json --paranoid
   --inadvisably-no-sandbox` until it exits 0.

Because the comparator fails fast at the first mismatch, **re-run to completion after the fix** —
other frozen `def`s with inline tactic terms could surface next. The only `def`-body inline tactic
proof in the frozen spec is `markovTrailProb` (Challenge.lean:90); the remaining inline `by omega` /
`Nat.mod_lt … (by omega)` occurrences (Challenge.lean:179–180) live inside **theorem types**, which
the comparator compares up to defeq and should therefore tolerate — but confirm empirically.

---

## Criterion-by-criterion results

### 1. Frozen `Challenge.lean` integrity — PASS

| Check | Required | Observed | Result |
|---|---|---|---|
| SHA-256 | `eccc80555576ebcf50be7c97a9a3da848f7b5ea3e4a56fd4f1fd2b1c6dc47ca9` | identical | PASS |
| Lines | < 300 | 286 | PASS |
| Size | < 32 KiB (32768 B) | 27960 B | PASS |
| Imports | Mathlib-only | 7 `public import Mathlib.*` | PASS |
| Custom types | 0 | 0 new `structure`/`inductive`/`class`; one `abbrev Orb` aliasing the Mathlib type `MulAction.orbitRel.Quotient` | PASS (see note) |

**Note on `abbrev Orb`:** `Orb r Λ := MulAction.orbitRel.Quotient Λ (ZMod r)` is a reducible alias
to an existing Mathlib quotient type, not a newly-defined type. It introduces no new type former and
passes the "0 custom types" gate. Acceptable and conventional.

### 2. Build, axioms, forbidden tokens — comparator FAILS; all else PASS

| Check | Result | Evidence |
|---|---|---|
| `taskset -c 8-11 lake build --wfail` | PASS | re-run by auditor: `Build completed successfully (3018 jobs)`, exit 0, 0 errors / 0 warnings |
| `lake comparator --paranoid` (6-kernel) | **FAIL** | see Blocker B1 (exit 1) |
| `sorry`/`admit`/`axiom`/`native_decide` outside `Challenge.lean` (incl. comments) | PASS | `grep -rnE '\b(sorry\|admit\|axiom\|native_decide)\b'` over `Solution.lean` + all `QuotientRhoMixing/*.lean` → 0 hits |
| Axioms strictly `[propext, Classical.choice, Quot.sound]` | PASS | `#print axioms` on all 9 theorems from `Solution` → each depends on exactly `[propext, Classical.choice, Quot.sound]` |

`sorry` appears only inside `Challenge.lean` (the 9 frozen spec placeholders) — permitted, and
`warn.sorry = false` is correctly scoped to the `Challenge` lib in `lakefile.toml`.

### 3. Mathematical honesty vs. `ITERATE2-REPORT.md` / `KILL_GATE_REVIEW_R2.md` — PASS

- **No lift-vs-quotient fallacy.** Every operative object is the quotient `Orb r Λ` with its own
  stationary measure `muOrb`, kernel `quotKernel`, and projector `Q0`. Theorem statements quantify
  over `Orb r Λ`, not a lift of `ZMod r`. The abstract `(ℤ/rℤ, +)` model (vs. Weierstrass
  coordinates) is **disclosed explicitly** in PAPER.md §148.
- **Zero ROM cheat.** Theorems 6/9 use an explicit `polyHash` over `𝔽_{2^s}` with a `t·s = O(log² r)`
  bit seed and a 2-wise-independent affine DP predicate. The `q`-trail law-equivalence lemma
  (Lemma 4.5) is what replaces the oracle; coalescence only shrinks the distinct-query set
  `|U(τ)| ≤ q(L−1) ≤ t`, so it is covered rather than hand-waved. This matches
  `KILL_GATE_REVIEW_R2.md §2` ("L2 genuinely closed … zero ROM, coalescence handled").
- **Explicit scope notes present.** PAPER.md §6 / §142 state, honestly: the large concrete constant
  in `k = Θ(m ln r)` (≈296–527); the per-step `O(log r)` field-arithmetic cost alongside optimal
  `O(√(r/m))` group operations; the zero-seed fixed-public-hash **open problem**; and the
  constant-`k = O(1)` quotient-expansion **conjecture quarantined outside the Lean suite**. These
  mirror the referee's "Freeze and formalize" verdict and its quarantine of the one deep phenomenon.

### 4. Palomar v0.4 & `PUBLISHING-AND-VOICE-GUIDE.md` compliance — PASS (one minor advisory)

| Check | Result |
|---|---|
| `formalization.yaml` `version: "v0.4"`, schema header present | PASS |
| `classification.arxiv[0] == cs.CR` | PASS |
| `automation.methods[0].method == manual` (human leadership first) | PASS |
| authors/maintainers are scalar strings, not dict entries | PASS |
| `lake-manifest` top-level name == lakefile `name` (`quotient_rho_mixing`) | PASS |
| `module` header on every `.lean` | PASS |
| No `tmux` / `unattended` / `datalabs` / local paths in public files | PASS |
| Model identifier `gemini-4-neon-xhigh` | PASS — this is the voice-guide's own sanctioned identifier (guide line 35), not a leak |

---

## Minor / advisory findings (non-blocking)

- **M1 (voice, cosmetic):** `formalization.yaml:394` reads "independent mathematical probing and
  **kill-gate** audit review". "kill-gate" is internal gating-process jargon and deviates from the
  canonical template ("mathematical probing review", guide line 30). It slips past the automated
  gate (which only screens `tmux|unattended|datalabs`) but contravenes the guide's broader intent
  (line 16, "keep internal ops jargon … batch run names out"). Recommend rewording to e.g.
  "independent adversarial audit review".
- **M2 (informational):** `palomar-preflight.yml` pins `PalomarSubmission@351a8fd`; upstream `main`
  was `371b102` on 2026-12-17 (adds a mandatory second "con-ron" kernel). The pin is **consistent
  across all 13 workspace repos** — intentional, not a per-repo regression. Advisory only: a future
  submission against newer pipeline may require the extra kernel; toolchain `v4.35.0` sits at the
  minimum of the accepted window.
- **M3 (hygiene):** The completed public artifacts (`Solution.lean`, `comparator.json`,
  `formalization.yaml`, `README.md`, `PAPER.md`, `CITATION.cff`, `.zenodo.json`) are **untracked** —
  the last commit (`206ccca`, M4) predates them. They should be committed cleanly on `main` **after
  B1 is fixed and the comparator is green** (do not commit a state whose mandatory gate fails).

---

## Bottom line

Nine original theorems, machine-checked, kernel-clean (`[propext, Classical.choice, Quot.sound]`),
`--wfail`-clean, no `sorry`/`native_decide` in the proofs, honest and well-scoped documentation, and
a faithful (defeq) rendering of the frozen spec. **However**, the mandatory `lake comparator` fails
on `markovTrailProb._proof_4` because the shared-definitions module elaborates a frozen `def`'s
inline `by omega` term under a richer import environment than `Challenge.lean`. This is a
one-module packaging fix (isolate the frozen-`def` mirror under the exact 7 frozen imports), after
which the comparator must be re-run to completion.

**VERDICT: NEEDS_FIX** — resolve B1, re-green `lake comparator --paranoid`, address M1, then commit
M3.
