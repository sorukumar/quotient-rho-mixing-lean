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
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Basic Orbit Lemmas

Exact mirror of the definitions in `Challenge.lean`, followed by foundational lemmas on
`Orb r Λ`, `muOrb`, sections `rep`, `quotKernel`, `Q0`, and subgroup parity.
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

/-! ### Basic Orbit, Action, and Section Lemmas -/

lemma smul_eq_mulUnit {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (x : ZMod r) :
    g • x = mulUnit g x := rfl

lemma mulUnit_one {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (x : ZMod r) :
    mulUnit (1 : Λ) x = x := by
  simp [mulUnit]

lemma mulUnit_mul {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g h : Λ) (x : ZMod r) :
    mulUnit (g * h) x = mulUnit g (mulUnit h x) := by
  simp [mulUnit, mul_assoc]

lemma mulUnit_zero {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) :
    mulUnit g (0 : ZMod r) = 0 := by
  simp [mulUnit]

lemma mulUnit_eq_zero_iff {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (x : ZMod r) :
    mulUnit g x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' := congrArg (mulUnit g⁻¹) h
    simpa [← mulUnit_mul, mulUnit_one, mulUnit_zero] using h'
  · rintro rfl
    exact mulUnit_zero g

lemma orbMk_eq_iff {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (x y : ZMod r) :
    orbMk Λ x = orbMk Λ y ↔ ∃ g : Λ, mulUnit g y = x := by
  change Quotient.mk'' x = Quotient.mk'' y ↔ _
  rw [Quotient.eq'']
  exact MulAction.orbitRel_apply

lemma orbMk_eq_iff_symm {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (x y : ZMod r) :
    orbMk Λ x = orbMk Λ y ↔ ∃ g : Λ, mulUnit g x = y := by
  rw [eq_comm, orbMk_eq_iff]

lemma orbMk_mulUnit {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (g : Λ) (x : ZMod r) :
    orbMk Λ (mulUnit g x) = orbMk Λ x :=
  (orbMk_eq_iff Λ _ _).2 ⟨g, rfl⟩

lemma orbMk_surjective {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) :
    Function.Surjective (orbMk Λ) :=
  Quot.mk_surjective

lemma orbMk_eq_zero_iff {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (x : ZMod r) :
    orbMk Λ x = orbMk Λ 0 ↔ x = 0 := by
  rw [orbMk_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [mulUnit_zero] at hg
    exact hg.symm
  · rintro rfl
    exact ⟨1, mulUnit_zero 1⟩

lemma mulUnit_injective_of_ne_zero {r : ℕ} [Fact (Nat.Prime r)] {Λ : Subgroup (ZMod r)ˣ}
    {x : ZMod r} (hx : x ≠ 0) : Function.Injective (fun g : Λ => mulUnit g x) := by
  intro g₁ g₂ h
  have h1 : ((g₁ : (ZMod r)ˣ) : ZMod r) = ((g₂ : (ZMod r)ˣ) : ZMod r) :=
    mul_right_cancel₀ hx h
  exact Subtype.ext (Units.ext h1)

lemma filter_orbMk_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    Finset.univ.filter (fun x : ZMod r => orbMk Λ x = orbMk Λ 0) = {0} := by
  ext x
  simp [orbMk_eq_zero_iff]

lemma card_orbit_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = orbMk Λ 0)).card = 1 := by
  rw [filter_orbMk_zero, Finset.card_singleton]

lemma card_orbit_ne_zero {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    {u : Orb r Λ} (hu : u ≠ orbMk Λ 0) :
    (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card = Fintype.card Λ := by
  obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
  have hx : x ≠ 0 := fun h0 => hu (by rw [h0])
  have hmap : Finset.univ.filter (fun y : ZMod r => orbMk Λ y = orbMk Λ x) =
      Finset.univ.image (fun g : Λ => mulUnit g x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, orbMk_eq_iff]
  rw [hmap, Finset.card_image_of_injective _ (mulUnit_injective_of_ne_zero hx), Finset.card_univ]

lemma card_orbit_pos {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    0 < (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card := by
  obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
  exact Finset.card_pos.2 ⟨x, by simp⟩

lemma card_orbit_le {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card ≤ Fintype.card Λ := by
  by_cases hu : u = orbMk Λ 0
  · subst hu
    rw [card_orbit_zero]
    exact Fintype.card_pos
  · rw [card_orbit_ne_zero Λ hu]

lemma muOrb_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    muOrb Λ (orbMk Λ 0) = 1 / (r : ℝ) := by
  simp [muOrb, card_orbit_zero]

lemma muOrb_ne_zero {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    {u : Orb r Λ} (hu : u ≠ orbMk Λ 0) :
    muOrb Λ u = (Fintype.card Λ : ℝ) / (r : ℝ) := by
  simp [muOrb, card_orbit_ne_zero Λ hu]

lemma muOrb_pos {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    0 < muOrb Λ u := by
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hc : (0 : ℝ) < ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) :=
    Nat.cast_pos.2 (card_orbit_pos Λ u)
  exact div_pos hc hr

lemma muOrb_le {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    muOrb Λ u ≤ (Fintype.card Λ : ℝ) / (r : ℝ) := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_orbit_le Λ u)) hr

lemma muOrb_ge_inv_r {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    1 / (r : ℝ) ≤ muOrb Λ u := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hc : (1 : ℝ) ≤ ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) := by
    exact_mod_cast card_orbit_pos Λ u
  exact div_le_div_of_nonneg_right hc hr

lemma sum_card_orbit_eq {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    ∑ u : Orb r Λ, (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card = r := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod r)))
    (t := (Finset.univ : Finset (Orb r Λ))) (f := orbMk Λ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ZMod.card] at h
  exact h.symm

lemma sum_muOrb_eq_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    ∑ u : Orb r Λ, muOrb Λ u = 1 := by
  simp only [muOrb, ← Finset.sum_div]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hsum : (∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ)) = (r : ℝ) := by
    exact_mod_cast sum_card_orbit_eq Λ
  rw [hsum, div_self hr]

lemma muOrb_le_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    muOrb Λ u ≤ 1 := by
  calc
    muOrb Λ u ≤ ∑ v : Orb r Λ, muOrb Λ v :=
      Finset.single_le_sum (fun v _ => (muOrb_pos Λ v).le) (Finset.mem_univ u)
    _ = 1 := sum_muOrb_eq_one Λ

lemma card_orb_eq {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) :
    (Fintype.card (Orb r Λ) - 1) * Fintype.card Λ + 1 = r := by
  have hsum := sum_card_orbit_eq Λ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (orbMk Λ 0)), card_orbit_zero] at hsum
  have hrest : ∑ u ∈ Finset.univ.erase (orbMk Λ 0),
      (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card =
      (Fintype.card (Orb r Λ) - 1) * Fintype.card Λ := by
    have hcongr : ∑ u ∈ Finset.univ.erase (orbMk Λ 0),
        (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card =
        ∑ _u ∈ Finset.univ.erase (orbMk Λ 0), Fintype.card Λ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      exact card_orbit_ne_zero Λ (Finset.ne_of_mem_erase hu)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
  omega

lemma rep_zero_eq_zero {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) {rep : Orb r Λ → ZMod r}
    (hrep : isSection Λ rep) : rep (orbMk Λ 0) = 0 :=
  (orbMk_eq_zero_iff Λ _).1 (hrep (orbMk Λ 0))

lemma rep_injective {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) {rep : Orb r Λ → ZMod r}
    (hrep : isSection Λ rep) : Function.Injective rep :=
  Function.HasLeftInverse.injective ⟨orbMk Λ, hrep⟩

lemma orbMk_rep {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) {rep : Orb r Λ → ZMod r}
    (hrep : isSection Λ rep) (u : Orb r Λ) : orbMk Λ (rep u) = u :=
  hrep u

lemma rep_ne_zero_iff {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) {rep : Orb r Λ → ZMod r}
    (hrep : isSection Λ rep) (u : Orb r Λ) : rep u ≠ 0 ↔ u ≠ orbMk Λ 0 := by
  constructor
  · intro h hu
    apply h
    rw [hu, rep_zero_eq_zero Λ hrep]
  · intro hu h0
    apply hu
    rw [← hrep u, h0]

lemma sum_orb_eq_sum_zmod_of_orbMk {r : ℕ} [NeZero r] {M : Type*} [AddCommMonoid M]
    (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → M) :
    ∑ x : ZMod r, f (orbMk Λ x) =
      ∑ u : Orb r Λ, (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card • f u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := orbMk Λ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    ∑ x ∈ Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u), f (orbMk Λ x) =
        ∑ _x ∈ Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u), f u := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    _ = (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card • f u := Finset.sum_const _

/-! ### Basic Kernel and Projection Lemmas -/

lemma quotKernel_nonneg {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (u v : Orb r Λ) : 0 ≤ quotKernel Λ rep R u v := by
  unfold quotKernel
  positivity

lemma quotKernel_row_sum {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (u : Orb r Λ) :
    ∑ v : Orb r Λ, quotKernel Λ rep R u v = 1 := by
  simp only [quotKernel, ← Finset.sum_div]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : ∑ v : Orb r Λ, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card = k := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Orb r Λ))) (f := fun j => orbMk Λ (rep u + R j))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsumR : (∑ v : Orb r Λ, ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℝ)) = (k : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, div_self hk0]

lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ u v, 0 ≤ M u v) : ∀ (t : ℕ) (u v : ι), 0 ≤ (M ^ t) u v
  | 0, u, v => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | t + 1, u, v => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (matrix_pow_nonneg hM t u w) (hM w v)

lemma matrix_pow_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hrow : ∀ u, ∑ v, M u v = 1) : ∀ (t : ℕ) (u : ι), ∑ v, (M ^ t) u v = 1
  | 0, u => by
      simp [Matrix.one_apply]
  | t + 1, u => by
      rw [pow_succ]
      calc
        ∑ v, ((M ^ t) * M) u v = ∑ v, ∑ w, (M ^ t) u w * M w v := by
          refine Finset.sum_congr rfl fun v _ => Matrix.mul_apply
        _ = ∑ w, (M ^ t) u w * ∑ v, M w v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ w, (M ^ t) u w := by simp [hrow]
        _ = 1 := matrix_pow_row_sum hrow t u

lemma Q0_mul_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    (Q0 Λ).mulVec (fun _ => (1 : ℝ)) = 0 := by
  ext u
  simp [Q0, Matrix.mulVec, dotProduct, Matrix.one_apply, sum_muOrb_eq_one]

lemma J_mul_J {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) * Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) =
      Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) := by
  ext u w
  simp [Matrix.mul_apply, ← Finset.sum_mul, sum_muOrb_eq_one]

lemma stochastic_mul_J {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {M : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, M u v = 1) :
    M * Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) =
      Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) := by
  ext u w
  simp [Matrix.mul_apply, ← Finset.sum_mul, hrow u]

lemma Q0_idem {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    Q0 Λ * Q0 Λ = Q0 Λ := by
  simp only [Q0, mul_sub, sub_mul, one_mul, mul_one, J_mul_J]
  abel

lemma Q0_mul_J {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    Q0 Λ * Matrix.of (fun _ v : Orb r Λ => muOrb Λ v) = 0 := by
  simp only [Q0, sub_mul, one_mul, J_mul_J, sub_self]

lemma Q0_mul_stochastic_mul_Q0 {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {M : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, M u v = 1) :
    Q0 Λ * M * Q0 Λ = Q0 Λ * M := by
  nth_rw 2 [Q0]
  rw [mul_sub, mul_one, Matrix.mul_assoc, stochastic_mul_J Λ hrow, Q0_mul_J, sub_zero]

lemma Q0_mul_pow_eq_pow_Q0_mul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {M : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, M u v = 1) :
    ∀ t : ℕ, 1 ≤ t → Q0 Λ * M ^ t = (Q0 Λ * M * Q0 Λ) ^ t
  | 0, h => by omega
  | 1, _ => by simp [Q0_mul_stochastic_mul_Q0 Λ hrow]
  | t + 2, _ => by
      have ih := Q0_mul_pow_eq_pow_Q0_mul Λ hrow (t + 1) (by omega)
      calc
        Q0 Λ * M ^ (t + 2) = Q0 Λ * (M * M ^ (t + 1)) := by rw [pow_succ']
        _ = (Q0 Λ * M) * M ^ (t + 1) := by rw [Matrix.mul_assoc]
        _ = (Q0 Λ * M * Q0 Λ) * M ^ (t + 1) := by rw [Q0_mul_stochastic_mul_Q0 Λ hrow]
        _ = Q0 Λ * M * (Q0 Λ * Q0 Λ) * M ^ (t + 1) := by rw [Q0_idem]
        _ = (Q0 Λ * M * Q0 Λ) * (Q0 Λ * M ^ (t + 1)) := by simp only [Matrix.mul_assoc]
        _ = (Q0 Λ * M * Q0 Λ) * (Q0 Λ * M * Q0 Λ) ^ (t + 1) := by rw [ih]
        _ = (Q0 Λ * M * Q0 Λ) ^ (t + 2) := (pow_succ' _ (t + 1)).symm

lemma neg_one_mem_of_even_card {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (heven : Even (Fintype.card Λ)) : (-1 : (ZMod r)ˣ) ∈ Λ := by
  have h2dvd : 2 ∣ Fintype.card Λ := by
    obtain ⟨c, hc⟩ := heven
    exact ⟨c, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Λ) 2 h2dvd
  have hg2 : g ^ 2 = 1 := by
    rw [← hg]
    exact pow_orderOf_eq_one g
  have hgne : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  have hsq : (((g : (ZMod r)ˣ) : ZMod r)) ^ 2 = 1 := by
    have := congrArg (fun u : Λ => ((u : (ZMod r)ˣ) : ZMod r)) hg2
    simpa using this
  have hne : (((g : (ZMod r)ˣ) : ZMod r)) ≠ 1 := fun h1 =>
    hgne (Subtype.ext (Units.ext h1))
  have hval : (((g : (ZMod r)ˣ) : ZMod r)) = -1 := by
    have hfac := sq_eq_one_iff.1 hsq
    exact hfac.resolve_left hne
  have heq : (g : (ZMod r)ˣ) = -1 := Units.ext (by simpa using hval)
  rw [← heq]
  exact g.2

lemma two_ne_zero_zmod_of_two_le_card {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm2 : 2 ≤ Fintype.card Λ) : (2 : ZMod r) ≠ 0 := by
  have hdvd : Fintype.card Λ ∣ Fintype.card (ZMod r)ˣ := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card Λ
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime r)]
  rw [hcard] at hdvd
  have hrp : Nat.Prime r := Fact.out
  have hge : 2 ≤ r := hrp.two_le
  have hle_m : Fintype.card Λ ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
  intro h2z
  have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 h2z
  have hle2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
  omega

end
end QuotientRhoMixing
