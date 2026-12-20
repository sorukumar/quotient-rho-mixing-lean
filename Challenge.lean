/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quotient-Native Non-Reversible Pollard-ρ Mixing & Standard-Model Optimal Collision Bounds

Nine theorems across four milestones (M1–M4) on `(ℤ/rℤ)/Λ` (standard model, zero Random Oracle Model):
- **M1 (Thms 1–3):** Operator factorization & column defect, arbitrary-section `√m · λ_Cay(R)`
  contraction (+ M2 doubling), TV/entrywise mixing, stationary `χ²`, and uniform-in-`t` Lemma 4.1.
- **M2 (Thms 4–5):** Continuum `min`-rep 2-step ramp law & zero-in-degree law at `[0]`; universal
  fruitless `2ℓ`-cycles, M3 lumpability & `m×`/`m²×` traps, and memoryless survival ceilings.
- **M3 (Thms 6–7):** Explicit `𝔽_{2^s}` `t`-wise independent polynomial hash & `q`-trail equivalence
  (Lemma 4.5); Hilbert–Schmidt trace, self-collision, `B`-truncation & Bonferroni bounds (4.2–4.4).
- **M4 (Thms 8–9):** Standard-model multi-trail & 2-wise-independent DP Pollard-ρ Paley–Zygmund
  bounds, Hoeffding-without-replacement `k = Θ(m ln r)`, and exact `1 - 1/r` recovery.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

abbrev Orb (r : ℕ) (Λ : Subgroup (ZMod r)ˣ) := MulAction.orbitRel.Quotient Λ (ZMod r)
def orbMk {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (x : ZMod r) : Orb r Λ := Quotient.mk'' x
def mulUnit {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (x : ZMod r) : ZMod r := ((g : (ZMod r)ˣ) : ZMod r) * x
def isSection {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) : Prop := ∀ u, orbMk Λ (rep u) = u
def isStationary {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (π : ι → ℝ) : Prop := (∀ u, 0 ≤ π u) ∧ (∑ u, π u = 1) ∧ P.vecMul π = π
def isBalanced {F : Type*} [Fintype F] {k : ℕ} (φ : F → Fin k) : Prop := ∀ y : Fin k, (Finset.univ.filter (fun z : F => φ z = y)).card * k = Fintype.card F
def unifProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ := ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)
def muOrb {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) : ℝ := ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) / (r : ℝ)
def quotKernel {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) : Matrix (Orb r Λ) (Orb r Λ) ℝ :=
  fun u v => ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℝ) / (k : ℝ)
def doubleKernel {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) : Matrix (Orb r Λ) (Orb r Λ) ℝ :=
  fun u v => if ∃ x : ZMod r, orbMk Λ x = u ∧ orbMk Λ (2 * x) = v then 1 else 0
def Q0 {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) : Matrix (Orb r Λ) (Orb r Λ) ℝ := 1 - Matrix.of (fun _ v => muOrb Λ v)
def matC {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map Complex.ofReal
def orbNormSq {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) : ℝ := ∑ u, muOrb Λ u * ‖f u‖ ^ 2
def symProj {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (F : ZMod r → ℂ) (x : ZMod r) : ℂ := (∑ g : Λ, F (mulUnit g x)) / (Fintype.card Λ : ℂ)
def cayleyOp {r k : ℕ} (R : Fin k → ZMod r) (F : ZMod r → ℂ) (x : ZMod r) : ℂ := (∑ j : Fin k, F (x + R j)) / (k : ℂ)
def secWeight {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (x : ZMod r) : ℝ :=
  if x ∈ Set.range rep then ((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = orbMk Λ x)).card : ℝ) else 0
def colDefect {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (v : Orb r Λ) : ℝ :=
  ((quotKernel Λ rep R).vecMul (muOrb Λ) v) / muOrb Λ v - 1
def addChar {r : ℕ} (a x : ZMod r) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a * x).val : ℕ) : ℂ) / (r : ℂ))
def cayleyChar {r k : ℕ} (R : Fin k → ZMod r) (a : ZMod r) : ℂ := (∑ j : Fin k, addChar a (R j)) / (k : ℂ)
def lambdaCay {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) : ℝ :=
  if h : (Finset.univ.erase (0 : ZMod r)).Nonempty then (Finset.univ.erase (0 : ZMod r)).sup' h (fun a => ‖cayleyChar R a‖) else 0
def gammaBound {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (R : Fin k → ZMod r) : ℝ := Real.sqrt (Fintype.card Λ : ℝ) * lambdaCay R
def epsBound {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (R : Fin k → ZMod r) : ℝ :=
  let g := gammaBound Λ R; Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * g / (1 - g)
def contKPlus (u v : ℝ) : ℝ := (if u ≤ v then 1 else 0) + (if 1 ≤ u + v then 1 else 0)
def contKp (p u v : ℝ) : ℝ := p * contKPlus u v + (1 - p) * (2 - contKPlus u v)
def contRamp (p v : ℝ) : ℝ := 1 + (2 * p - 1) * (2 * v - 1)
def twistedWalk {r : ℕ} (step : ℕ → ZMod r) (tw : ℕ → (ZMod r)ˣ) (x₀ : ZMod r) : ℕ → ZMod r
  | 0 => x₀
  | t + 1 => (tw t : ZMod r) * (twistedWalk step tw x₀ t + step t)
def rhoStep {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (u : Orb r Λ) : Orb r Λ :=
  orbMk Λ (rep u + R (h u))
def rhoTrail {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (x₀ : Orb r Λ) (t : ℕ) : Orb r Λ :=
  (rhoStep Λ rep R h)^[t] x₀
def polyHash {S F : Type*} [CommRing F] {k t : ℕ} (ι : S → F) (φ : F → Fin k) (c : Fin t → F) (u : S) : Fin k :=
  φ (∑ j : Fin t, c j * (ι u) ^ j.val)
def affineDP {S F : Type*} [CommRing F] (ι : S → F) (A : Finset F) (ab : F × F) (u : S) : Prop := ab.1 * ι u + ab.2 ∈ A
def canTwist {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (y : ZMod r) : Λ :=
  if h : ∃ g : Λ, mulUnit g y = rep (orbMk Λ y) then Classical.choose h else 1
def trackedAB {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (c e : Fin k → ZMod r)
    (d : ZMod r) (h : Orb r Λ → Fin k) (a₀ b₀ : ZMod r) : ℕ → ZMod r × ZMod r
  | 0 => let g := canTwist Λ rep (a₀ + d * b₀); (mulUnit g a₀, mulUnit g b₀)
  | t + 1 =>
    let ab := trackedAB Λ rep c e d h a₀ b₀ t; let x := ab.1 + d * ab.2; let j := h (orbMk Λ x)
    let g := canTwist Λ rep (x + (c j + d * e j)); (mulUnit g (ab.1 + c j), mulUnit g (ab.2 + e j))
def dlogRecovers {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k) (x₁ b₁ x₂ b₂ : ZMod r) (t₁ t₂ : ℕ) : Prop :=
  let ab₁ := trackedAB Λ rep c e d h (x₁ - d * b₁) b₁ t₁; let ab₂ := trackedAB Λ rep c e d h (x₂ - d * b₂) b₂ t₂
  ab₂.2 ≠ ab₁.2 ∧ (ab₁.1 - ab₂.1) * (ab₂.2 - ab₁.2)⁻¹ = d
def markovTrailProb {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (P : Matrix (Orb r Λ) (Orb r Λ) ℝ) {L : ℕ} (y : Fin L → Orb r Λ) : ℝ :=
  if hL : 0 < L then muOrb Λ (y ⟨0, hL⟩) * ∏ t : Fin (L - 1), P (y ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le L 1)⟩) (y ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩) else 1
def nuBar {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (P : Matrix (Orb r Λ) (Orb r Λ) ℝ) (L : ℕ) (u : Orb r Λ) : ℝ :=
  (∑ t : Fin L, (P ^ t.val).vecMul (muOrb Λ) u) / (L : ℝ)
def etaUB (r m k L : ℕ) (γ ε : ℝ) : ℝ :=
  let α : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
  ((L : ℝ) - 1) * ((m : ℝ) - 1) / (k : ℝ) +
    ((L : ℝ) - 1) * ((L : ℝ) - 2) / 2 * ((m : ℝ) / (r : ℝ) + ε * (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ))) +
    ((L : ℝ) - 2) * ((m : ℝ) / (k : ℝ)) * (α / (1 - γ) + ε * Real.sqrt α / (1 - Real.sqrt γ))
def truncB (L : ℕ) (ε δh : ℝ) : ℝ := if ε = 0 then 2 else let u := (L : ℝ) * ε ^ 2 / δh; 1 + u + Real.sqrt u
def etaH (L : ℕ) (ε B : ℝ) : ℝ := (L : ℝ) * B * ε ^ 2 / (B - 1) ^ 2
def deltaSame (r m k L j₁ : ℕ) (γ ε : ℝ) : ℝ :=
  let Amax := Real.sqrt (1 + ε ^ 2) + ε * γ
  (j₁.choose 2 : ℝ) * ((m : ℝ) / (k : ℝ)) + γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
    2 * Amax * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) + Amax ^ 2 * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))
def deltaRev (r m k L j₂ : ℕ) (γ ε : ℝ) : ℝ :=
  let f := 1 + ε * Real.sqrt ((m : ℝ) / (r : ℝ))
  ((j₂ : ℝ) ^ 2) * ((m : ℝ) / (k : ℝ)) + f * γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
    2 * f * Real.sqrt (1 + ε ^ 2) * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) + (1 + ε ^ 2) * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))
def eTriple (r m L M : ℕ) (B : ℝ) : ℝ := 2 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 2
def eCoal (r m L M : ℕ) (B : ℝ) : ℝ := 3 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) * ((M : ℝ) - 3) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 3
def pzLowerBound (μ Ecov : ℝ) : ℝ := 1 / (1 + 1 / μ + Ecov / μ ^ 2)
def dpGoodEvent {r k M : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : Fin M → ZMod r) : Prop :=
  let P := quotKernel Λ rep R; let tr (α : Fin M) (s : ℕ) := rhoTrail Λ rep R h (orbMk Λ (x₀ α)) s
  ∃ α β : Fin M, α < β ∧ Function.Injective (fun s : Fin (2 * L) => tr α s.val) ∧
    (∀ s : Fin (2 * L), nuBar Λ P (2 * L) (tr α s.val) ≤ B * muOrb Λ (tr α s.val)) ∧
    ∃ t₁ t₂ : Fin L, tr α t₁.val = tr β t₂.val ∧ ∀ s : Fin L, s ≤ t₂ → nuBar Λ P (2 * L) (tr β s.val) ≤ B * muOrb Λ (tr β s.val)
def dpDetected {r k M : ℕ} {F : Type*} [CommRing F] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (ι : Orb r Λ → F) (A : Finset F) (h : Orb r Λ → Fin k) (x₀ : Fin M → ZMod r) (ab : F × F) : Prop :=
  ∃ α β : Fin M, α < β ∧ ∃ t₁ t₂ : Fin (2 * L),
    rhoTrail Λ rep R h (orbMk Λ (x₀ α)) t₁.val = rhoTrail Λ rep R h (orbMk Λ (x₀ β)) t₂.val ∧
    affineDP ι A ab (rhoTrail Λ rep R h (orbMk Λ (x₀ α)) t₁.val)

/-- **Theorem 1 (M1).** Quotient operator factorization, column-sum defect, and `π`-free power identity. -/
theorem quotient_operator_identities {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r) :
    let P := quotKernel Λ rep R; let Q := Q0 Λ
    (∀ (f : Orb r Λ → ℂ) (x : ZMod r), (matC P).mulVec f (orbMk Λ x) =
      symProj Λ (fun y => (secWeight Λ rep y : ℂ) * cayleyOp R (fun z => f (orbMk Λ z)) y) x) ∧
    (∀ x : ZMod r, (colDefect Λ rep R (orbMk Λ x) : ℂ) =
      symProj Λ (cayleyOp (fun j => -R j) (fun y => ((secWeight Λ rep y - 1 : ℝ) : ℂ))) x) ∧
    (∀ t : ℕ, 1 ≤ t → Q * P ^ t = (Q * P * Q) ^ t) := by sorry

/-- **Theorem 2 (M1).** Universal arbitrary-section `√m · λ_Cay(R)` contraction, spectral gap, unique `π`, and M2 extension. -/
theorem universal_section_quotient_contraction {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r) :
    let P := quotKernel Λ rep R; let Q := Q0 Λ; let γ := gammaBound Λ R
    γ = Real.sqrt (m : ℝ) * lambdaCay R ∧
    (∀ f : Orb r Λ → ℂ, Real.sqrt (orbNormSq Λ ((matC (Q * P * Q)).mulVec f)) ≤ γ * Real.sqrt (orbNormSq Λ f)) ∧
    (γ < 1 →
      (∀ (lam : ℂ) (v : Orb r Λ → ℂ), (matC P).mulVec v = lam • v → (¬ ∃ c : ℂ, v = fun _ => c) → ‖lam‖ ≤ γ) ∧
      (∃! π : Orb r Λ → ℝ, isStationary P π)) ∧
    (∀ pd : ℝ, 0 ≤ pd → pd ≤ 1 → let Pm2 := (1 - pd) • P + pd • doubleKernel Λ; let γm2 := (1 - pd) * γ + pd
      (∀ f : Orb r Λ → ℂ, Real.sqrt (orbNormSq Λ ((matC (Q * Pm2 * Q)).mulVec f)) ≤ γm2 * Real.sqrt (orbNormSq Λ f)) ∧
      (γm2 < 1 →
        (∀ (lam : ℂ) (v : Orb r Λ → ℂ), (matC Pm2).mulVec v = lam • v → (¬ ∃ c : ℂ, v = fun _ => c) → ‖lam‖ ≤ γm2) ∧
        (∃! π : Orb r Λ → ℝ, isStationary Pm2 π))) := by sorry

/-- **Theorem 3 (M1).** Worst-case TV/entrywise mixing, stationary `χ²` control, and uniform-in-`t` `L²(μ_orb)` bound (Lemma 4.1). -/
theorem quotient_mixing_and_stationary_chi2 {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k)
    (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1) (π : Orb r Λ → ℝ) (hπ : isStationary (quotKernel Λ rep R) π) :
    let P := quotKernel Λ rep R; let γ := gammaBound Λ R; let ε := epsBound Λ R
    let χ2 := ∑ u, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2
    ε = Real.sqrt (1 - 1 / (m : ℝ)) * γ / (1 - γ) ∧
    (∀ (t : ℕ) (u : Orb r Λ), (1 / 2 : ℝ) * ∑ v, |(P ^ t) u v - π v| ≤ Real.sqrt (r : ℝ) * γ ^ t) ∧
    (∀ (t : ℕ) (u v : Orb r Λ), |(P ^ t) u v - π v| ≤ (Real.sqrt (muOrb Λ v / muOrb Λ u) + Real.sqrt (muOrb Λ v * χ2)) * γ ^ t) ∧
    (Real.sqrt χ2 ≤ ε ∧ (1 / 2 : ℝ) * ∑ u, |π u - muOrb Λ u| ≤ (1 / 2) * Real.sqrt χ2) ∧
    (∀ t : ℕ, let νt := (P ^ t).vecMul (muOrb Λ); Real.sqrt (∑ u, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2) ≤ ε) := by sorry

/-- **Theorem 4 (M2).** Continuum `min`-rep 2-step ramp law (`TV`, `κ`) and finite-`r` zero-in-degree law at `[0]`. -/
theorem min_rep_continuum_ramp_and_zero_indegree :
    (∀ p : ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
        (∫ v in (0 : ℝ)..1, contKp p u v * contKp p v w) = contRamp p w ∧
        (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w) = contRamp p w) ∧
      (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..1, |contRamp p v - 1|) = |2 * p - 1| / 4 ∧
      (∫ v in (0 : ℝ)..1, (contRamp p v) ^ 2) = 1 + (2 * p - 1) ^ 2 / 3) ∧
    (∀ {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ), Fintype.card Λ = m → Even m → 2 ≤ m →
      ∀ (rep : Orb r Λ → ZMod r), isSection Λ rep → 1 ≤ k → ∀ (R : Fin k → ZMod r),
        (∑ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) = ((Finset.univ.filter (fun j : Fin k => -R j ∈ Set.range rep)).card : ℝ) / (k : ℝ)) ∧
        ((∀ j : Fin k, R j ≠ 0 ∧ R j ∈ Set.range rep) →
          (∀ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) = 0) ∧
          (∀ π : Orb r Λ → ℝ, (quotKernel Λ rep R).vecMul π = π → π (orbMk Λ 0) = 0))) := by sorry

/-- **Theorem 5 (M2).** Universal fruitless `2ℓ`-cycles, M3 lumpability & `m×`/`m²×` traps, and survival ceilings. -/
theorem obstruction_fruitless_cycles_and_m3_trap {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm_even : Even m) (hm2 : 2 ≤ m) (hk : 1 ≤ k) :
    (∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x₀ a₀ b₀ d : ZMod r) (c e : Fin k → ZMod r) (j : Fin ℓ → Fin k) (lam : Fin (ℓ - 1) → Λ),
      ∃ tw₀ : Fin ℓ → Λ, (∀ i : Fin (ℓ - 1), tw₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩ = lam i) ∧ (∏ i : Fin ℓ, ((tw₀ i : (ZMod r)ˣ) : ZMod r)) = -1 ∧
        let tw (t : ℕ) := (tw₀ ⟨t % ℓ, Nat.mod_lt t (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)⟩ : (ZMod r)ˣ); let idx (t : ℕ) := j ⟨t % ℓ, Nat.mod_lt t (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)⟩
        twistedWalk (fun t => c (idx t) + d * e (idx t)) tw x₀ (2 * ℓ) = x₀ ∧
        twistedWalk (fun t => c (idx t)) tw a₀ (2 * ℓ) = a₀ ∧ twistedWalk (fun t => e (idx t)) tw b₀ (2 * ℓ) = b₀) ∧
    (∀ (R : Fin k → ZMod r), (∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i)) →
      (∀ rep₁ rep₂, isSection Λ rep₁ → isSection Λ rep₂ → quotKernel Λ rep₁ R = quotKernel Λ rep₂ R) ∧
      (∀ rep, isSection Λ rep → (∀ u v, muOrb Λ u * quotKernel Λ rep R u v = muOrb Λ v * quotKernel Λ rep R v u) ∧
        (quotKernel Λ rep R).vecMul (muOrb Λ) = muOrb Λ ∧ ∀ a : ZMod r, let fa (u : Orb r Λ) := symProj Λ (addChar a) (rep u)
          (cayleyChar R a).im = 0 ∧ fa (orbMk Λ 0) = 1 ∧ (matC (quotKernel Λ rep R)).mulVec fa = cayleyChar R a • fa)) ∧
    (∀ (x₀ a₀ b₀ d : ZMod r) (c e : Fin k → ZMod r), (∀ g : Λ, ∀ i : Fin k, ∃ i' : Fin k, c i' = mulUnit g (c i) ∧ e i' = mulUnit g (e i)) →
      let R i := c i + d * e i
      (∀ (j₀ : Fin k) (g₁ : Λ), ∃ j₁ : Fin k,
        let tw (t : ℕ) := if t % 2 = 0 then (g₁ : (ZMod r)ˣ) else (g₁⁻¹ : (ZMod r)ˣ); let idx (t : ℕ) := if t % 2 = 0 then j₀ else j₁
        twistedWalk (fun t => R (idx t)) tw x₀ 2 = x₀ ∧ twistedWalk (fun t => c (idx t)) tw a₀ 2 = a₀ ∧ twistedWalk (fun t => e (idx t)) tw b₀ 2 = b₀) ∧
      (∀ (j₀ j₁ : Fin k) (g₁ g₂ g₃ : Λ), ∃ j₂ j₃ : Fin k,
        let tw (t : ℕ) := match t % 4 with | 0 => (g₁ : (ZMod r)ˣ) | 1 => (g₂ : (ZMod r)ˣ) | 2 => (g₃ : (ZMod r)ˣ) | _ => ((g₃ * g₂ * g₁)⁻¹ : (ZMod r)ˣ)
        let idx (t : ℕ) := match t % 4 with | 0 => j₀ | 1 => j₁ | 2 => j₂ | _ => j₃
        twistedWalk (fun t => R (idx t)) tw x₀ 4 = x₀ ∧ twistedWalk (fun t => c (idx t)) tw a₀ 4 = a₀ ∧ twistedWalk (fun t => e (idx t)) tw b₀ 4 = b₀)) ∧
    (∀ (R : Fin k → ZMod r), Function.Injective R → (∀ j, R j ≠ 0) → ∀ (K : ℕ) (x₀ : Orb r Λ),
      let Sec := ∀ u : Orb r Λ, {x : ZMod r // orbMk Λ x = u}; let H := Orb r Λ → Fin k
      unifProb (fun p : Sec × H => Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ (fun u => (p.1 u).1) R p.2 x₀ t.val)) ≤
        (1 - (1 - 1 / (k : ℝ)) / ((m : ℝ) * (k : ℝ))) ^ K ∧
      ((∀ g : Λ, ∀ j : Fin k, ∃ j' : Fin k, R j' = mulUnit g (R j)) → ∀ rep, isSection Λ rep →
        unifProb (fun h : H => Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ rep R h x₀ t.val)) ≤ (1 - (1 - 1 / (k : ℝ)) / (k : ℝ)) ^ K)) := by sorry

/-- **Theorem 6 (M3).** Explicit `𝔽_{2^s}` `t`-wise independent polynomial hash and exact `q`-trail law equivalence (Lemma 4.5). -/
theorem gf2_poly_twise_indep_and_qtrail_equiv :
    (∀ (s b : ℕ), 1 ≤ s → b ≤ s → ∀ {S : Type*} [Fintype S], Fintype.card S ≤ 2 ^ s →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
        (ι : S → F) (L : F →ₗ[ZMod 2] (Fin b → ZMod 2)) (e : (Fin b → ZMod 2) ≃ Fin (2 ^ b)),
        Fintype.card F = 2 ^ s ∧ Function.Injective ι ∧ Function.Surjective L ∧
        ∀ y : Fin (2 ^ b), (Finset.univ.filter (fun z : F => e (L z) = y)).card = 2 ^ (s - b)) ∧
    (∀ {S F : Type*} [Fintype S] [Field F] [Fintype F] {k t : ℕ}, 1 ≤ k → ∀ (ι : S → F) (φ : F → Fin k),
      Function.Injective ι → isBalanced φ → ∀ (u : Fin t → S), Function.Injective u → ∀ (y : Fin t → Fin k),
        (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin t, polyHash ι φ c (u i) = y i)).card * k ^ t = (Fintype.card F) ^ t) ∧
    (∀ {r k L q t : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
       {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k),
      1 ≤ k → q * (L - 1) ≤ t → Function.Injective ι → isBalanced φ → ∀ (τ : Fin q → Fin L → Orb r Λ),
        unifProb (fun p : (Fin t → F) × (Fin q → ZMod r) => ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val = τ i s) =
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) => ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val = τ i s)) := by sorry

/-- **Theorem 7 (M3).** Hilbert–Schmidt trace bound, self-collision (Lemma 4.2), `B`-truncation (4.3), and Bonferroni (4.4). -/
theorem trail_survival_truncation_and_bonferroni {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0) (hγ : gammaBound Λ R < 1) :
    let P := quotKernel Λ rep R; let T := Q0 Λ * P * Q0 Λ; let γ := gammaBound Λ R; let ε := epsBound Λ R; let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    ((∑ u, ∑ v, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2) ≤ αr * (r : ℝ) / (k : ℝ) - 1 ∧
      ∀ s : ℕ, 2 ≤ s → |Matrix.trace (T ^ s)| ≤ γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ)) ∧ Matrix.trace (P ^ s) ≤ 1 + γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ))) ∧
    (∀ L : ℕ, 2 ≤ L → (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y), markovTrailProb Λ P y) ≤ etaUB r m k L γ ε) ∧
    (∀ (L : ℕ) (δh : ℝ), 1 ≤ L → 0 < δh → δh < 1 → let B := truncB L ε δh
      (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)), markovTrailProb Λ P y) ≤ etaH L ε B ∧ etaH L ε B ≤ δh) ∧
    (∀ (L j₁ j₂ : ℕ), 2 ≤ L → 2 ≤ j₁ → 1 ≤ j₂ → ∀ (Eok : (Fin L → Orb r Λ) → Prop), (∀ y, Eok y → Function.Injective y) →
      (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, if Eok y₁ ∧ Eok y₂ then
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ * (((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 : ℝ) else 0) ≤
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k L j₁ γ ε + deltaRev r m k L j₂ γ ε)) := by sorry

/-- **Theorem 8 (M4).** Standard-model multi-trail quotient Pollard-ρ bound (zero ROM), Hoeffding `k = Θ(m ln r)`, and `1 - 1/r` recovery. -/
theorem standard_model_multitrail_quotient_rho :
    (∀ {r m k L M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ), Fintype.card Λ = m → 2 ≤ m →
      ∀ (rep : Orb r Λ → ZMod r), isSection Λ rep → 1 ≤ k → ∀ (R : Fin k → ZMod r), Function.Injective R → (∀ j, R j ≠ 0) →
      gammaBound Λ R < 1 → 2 ≤ L → 4 ≤ M → ∀ (δh : ℝ), 0 < δh → δh < 1 →
      ∀ {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k), Function.Injective ι → isBalanced φ →
        let γ := gammaBound Λ R; let ε := epsBound Λ R; let B := truncB L ε δh; let η := etaUB r m k L γ ε; let ηh := etaH L ε B
        let ρlow := (1 - η - ηh) ^ 2 - (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k L 2 γ ε + deltaRev r m k L 2 γ ε)
        let μlow := (M.choose 2 : ℝ) * ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow; let t := 4 * (L - 1)
        η + ηh < 1 → 0 < ρlow → pzLowerBound μlow (eTriple r m L M B + eCoal r m L M B) ≤
          unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) => ∃ α β : Fin M, α < β ∧ ∃ t₁ t₂ : Fin L,
            rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 α)) t₁.val = rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 β)) t₂.val)) ∧
    (∀ {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ), Fintype.card Λ = m → 2 ≤ m → 1 ≤ k → k ≤ r - 1 →
      let ΩR := Finset.univ.filter (fun R : Fin k → ZMod r => Function.Injective R ∧ ∀ j, R j ≠ 0)
      (∀ τ : ℝ, 1 / ((r : ℝ) - 1) < τ →
        ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) ≤ 2 * ((r : ℝ) - 1) * Real.exp (-((k : ℝ) * (τ - 1 / ((r : ℝ) - 1)) ^ 2) / 4)) ∧
      (∀ γ₀ : ℝ, 1 / ((r : ℝ) - 1) < γ₀ / Real.sqrt (m : ℝ) →
        4 * Real.log (2 * (r : ℝ) * ((r : ℝ) - 1)) / (γ₀ / Real.sqrt (m : ℝ) - 1 / ((r : ℝ) - 1)) ^ 2 ≤ (k : ℝ) →
        1 - 1 / (r : ℝ) ≤ ((ΩR.filter (fun R => gammaBound Λ R < γ₀)).card : ℝ) / (ΩR.card : ℝ))) ∧
    (∀ {r k M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r), isSection Λ rep →
      ∀ (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k) (x₀ : Fin M → ZMod r) (α β : Fin M), α ≠ β → ∀ (t₁ t₂ : ℕ),
        rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ α)) t₁ = rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ β)) t₂ →
        unifProb (fun b₀ : Fin M → ZMod r => dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂) = 1 - 1 / (r : ℝ)) := by sorry

/-- **Theorem 9 (M4).** Standard-model distinguished-point quotient Pollard-ρ with 2-wise independent affine DP predicate. -/
theorem standard_model_dp_quotient_rho {r m k L M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0) (hγ : gammaBound Λ R < 1)
    (hL : 2 ≤ L) (hM : 4 ≤ M) (δh : ℝ) (hδ0 : 0 < δh) (hδ1 : δh < 1)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k) (hι : Function.Injective ι) (hφ : isBalanced φ)
    (A : Finset F) (hθ : 1 / (L : ℝ) ≤ (A.card : ℝ) / (Fintype.card F : ℝ)) :
    let γ := gammaBound Λ R; let ε := epsBound Λ R; let B₂ := truncB (2 * L) ε δh; let η₂ := etaUB r m k (2 * L) γ ε; let ηh₂ := etaH (2 * L) ε B₂
    let ρdp := (1 - η₂ - ηh₂) ^ 2 - 4 * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k (2 * L) 2 γ ε + deltaRev r m k (2 * L) 2 γ ε)
    let μdp := (M.choose 2 : ℝ) * ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp; let t := 4 * (2 * L - 1)
    let pGood := unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) => dpGoodEvent Λ rep R L B₂ (polyHash ι φ p.1) p.2)
    (η₂ + ηh₂ < 1 → 0 < ρdp → pzLowerBound μdp (eTriple r m (2 * L) M B₂ + eCoal r m (2 * L) M B₂) ≤ pGood) ∧
    ((1 / (2 - 1 / (L : ℝ))) * pGood ≤
      unifProb (fun p : ((Fin t → F) × (Fin M → ZMod r)) × (F × F) => dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)) ∧
    (∀ (c : Fin t → F) (x₀ : Fin M → ZMod r),
      (∑ ab : F × F, ((Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
          affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card : ℝ)) / (Fintype.card F : ℝ) ^ 2 =
        2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ∧
      (A.card = (Fintype.card F + L - 1) / L →
        2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ≤ 2 * (M : ℝ) * (1 + (L : ℝ) / (Fintype.card F : ℝ)))) ∧
    (∀ (c_c e_c : Fin k → ZMod r) (d : ZMod r), (∀ j, R j = c_c j + d * e_c j) →
      ∀ (c : Fin t → F) (x₀ : Fin M → ZMod r) (ab : F × F) (α β : Fin M), α ≠ β → ∀ (t₁ t₂ : Fin (2 * L)),
        rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ α)) t₁.val = rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ β)) t₂.val →
        affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ α)) t₁.val) →
        unifProb (fun b₀ : Fin M → ZMod r => dlogRecovers Λ rep c_c e_c d (polyHash ι φ c) (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁.val t₂.val) = 1 - 1 / (r : ℝ)) := by sorry

end
end QuotientRhoMixing
