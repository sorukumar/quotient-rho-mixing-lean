/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import QuotientRhoMixing.M1.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's Inequality Without Replacement & `k = Θ(m ln r)` Cayley Expansion

Proves:
1. Hoeffding's scalar MGF lemma (`exp (-p h) (1 - p + p exp h) ≤ exp (h^2 / 8)`) and
   bounded random variable MGF bound for `f : α → [-1, 1]`.
2. Hoeffding (1963, Theorem 4) convex-expectation dominance of sampling without replacement
   by sampling with replacement, via an exact `k`-subset algebraic coupling and `Equiv.Perm`
   symmetry.
3. Exponential tail bound on `lambdaCay R` over uniform distinct nonzero addends `R ∈ ΩR`
   and the `k = Θ(m ln r)` specialization ensuring `gammaBound Λ R < γ₀` with probability
   at least `1 - 1 / r`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Hoeffding's Lemma -/

private lemma one_sub_add_mul_exp_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    0 < 1 - p + p * Real.exp x := by
  by_cases hp : p = 0
  · subst hp; norm_num
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
    linarith

/-- Core scalar inequality for Hoeffding's lemma:
`exp (-p h) * (1 - p + p * exp h) ≤ exp (h^2 / 8)` for `p ∈ [0, 1]` and all `h ∈ ℝ`. -/
lemma hoeffding_scalar_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    Real.exp (-p * h) * (1 - p + p * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
  let D : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  let ψ : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log (D x)
  let ψ' : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / D x
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x => one_sub_add_mul_exp_pos hp0 hp1 x
  have hD_ne : ∀ x : ℝ, D x ≠ 0 := fun x => (hD_pos x).ne'
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (p * Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    exact h1.const_add (1 - p)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.div_const 8 using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun y : ℝ => Real.log (D y)) ((p * Real.exp x) / D x) x :=
      (hD_deriv x).log (hD_ne x)
    exact (h1.add h2).sub h3
  have hψ'_deriv : ∀ x : ℝ,
      HasDerivAt ψ' (1 / 4 - ((p * Real.exp x) / D x) * (1 - (p * Real.exp x) / D x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y / 4 + p) (1 / 4) x := by
      have ha : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := by
        simpa using (hasDerivAt_id x).div_const 4
      exact ha.add_const p
    have hnum : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hq : HasDerivAt (fun y : ℝ => (p * Real.exp y) / D y)
        (((p * Real.exp x) * D x - (p * Real.exp x) * (p * Real.exp x)) / (D x) ^ 2) x :=
      hnum.div (hD_deriv x) (hD_ne x)
    have hsub := h1.sub hq
    convert hsub using 1
    have hne := hD_ne x
    field_simp [hne]
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun x => (hψ'_deriv x).differentiableAt) ?_
    intro x
    rw [(hψ'_deriv x).deriv]
    set q : ℝ := (p * Real.exp x) / D x
    have : 1 / 4 - q * (1 - q) = (q - 1 / 2) ^ 2 := by ring
    rw [this]
    positivity
  have hψ'_zero : ψ' 0 = 0 := by
    simp [ψ', D]
  have hψ_zero : ψ 0 = 0 := by
    simp [ψ, D]
  have hψ_nonneg : 0 ≤ ψ h := by
    by_cases hh : 0 ≤ h
    · have hmono : MonotoneOn ψ (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [interior_Ici] at hx
        rw [(hψ_deriv x).deriv, ← hψ'_zero]
        exact hψ'_mono (le_of_lt hx)
      rw [← hψ_zero]
      exact hmono (Set.mem_Ici.2 le_rfl) hh hh
    · push Not at hh
      have hanti : AntitoneOn ψ (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [interior_Iic] at hx
        rw [(hψ_deriv x).deriv, ← hψ'_zero]
        exact hψ'_mono (le_of_lt hx)
      rw [← hψ_zero]
      exact hanti (le_of_lt hh) (Set.mem_Iic.2 le_rfl) (le_of_lt hh)
  have hlog : Real.log (D h) - p * h ≤ h ^ 2 / 8 := by
    dsimp only [ψ] at hψ_nonneg
    linarith
  have hexp_eq : Real.exp (-p * h) * D h = Real.exp (Real.log (D h) - p * h) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hD_pos h), mul_comm]
    congr 1
    rw [neg_mul]
  rw [hexp_eq]
  exact Real.exp_le_exp.2 hlog

/-- Hoeffding's lemma for a finite uniform distribution taking values in `[-1, 1]`. -/
lemma hoeffding_lemma_bounded {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) (s : ℝ) :
    (∑ x : α, Real.exp (s * (f x - (∑ y : α, f y) / (Fintype.card α : ℝ)))) /
      (Fintype.card α : ℝ) ≤ Real.exp (s ^ 2 / 2) := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  set μ : ℝ := (∑ y : α, f y) / N
  set g : α → ℝ := fun x => f x - μ
  have hμ_ge : -1 ≤ μ := by
    have hsum : ∑ _x : α, (-1 : ℝ) ≤ ∑ x : α, f x :=
      Finset.sum_le_sum fun x _ => (hf x).1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hN_pos]
    linarith
  have hμ_le : μ ≤ 1 := by
    have hsum : ∑ x : α, f x ≤ ∑ _x : α, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => (hf x).2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [div_le_iff₀ hN_pos]
    linarith
  have hg_sum : ∑ x : α, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    dsimp only [N]
    field_simp [hN_ne]
    ring
  set a : ℝ := -1 - μ
  set b : ℝ := 1 - μ
  have hpt : ∀ x : α, Real.exp (s * g x) ≤
      ((b - g x) / 2) * Real.exp (s * a) + ((g x - a) / 2) * Real.exp (s * b) := by
    intro x
    have hgx_lo : a ≤ g x := by dsimp only [a, g]; linarith [(hf x).1]
    have hgx_hi : g x ≤ b := by dsimp only [b, g]; linarith [(hf x).2]
    have hw1 : 0 ≤ (b - g x) / 2 := by linarith
    have hw2 : 0 ≤ (g x - a) / 2 := by linarith
    have hwsum : (b - g x) / 2 + (g x - a) / 2 = 1 := by dsimp only [a, b]; ring
    have hcomb : ((b - g x) / 2) * (s * a) + ((g x - a) / 2) * (s * b) = s * g x := by
      dsimp only [a, b]
      ring
    have hconv := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) hw1 hw2 hwsum
    simp only [smul_eq_mul] at hconv
    rwa [hcomb] at hconv
  have havg : (∑ x : α, Real.exp (s * g x)) / N ≤
      (b / 2) * Real.exp (s * a) + (-a / 2) * Real.exp (s * b) := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib] at hsum
    have hL1 : ∑ x : α, ((b - g x) / 2) * Real.exp (s * a) =
        N * ((b / 2) * Real.exp (s * a)) := by
      have hrew : ∀ x : α, ((b - g x) / 2) * Real.exp (s * a) =
          (b / 2) * Real.exp (s * a) - (Real.exp (s * a) / 2) * g x := fun x => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hg_sum, mul_zero, sub_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; ring
    have hL2 : ∑ x : α, ((g x - a) / 2) * Real.exp (s * b) =
        N * ((-a / 2) * Real.exp (s * b)) := by
      have hrew : ∀ x : α, ((g x - a) / 2) * Real.exp (s * b) =
          (-a / 2) * Real.exp (s * b) + (Real.exp (s * b) / 2) * g x := fun x => by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hg_sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; ring
    rw [hL1, hL2, ← mul_add] at hsum
    exact (div_le_iff₀ hN_pos).2 (by linarith)
  set p : ℝ := (1 + μ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have hrhs_eq : (b / 2) * Real.exp (s * a) + (-a / 2) * Real.exp (s * b) =
      Real.exp (-p * (2 * s)) * (1 - p + p * Real.exp (2 * s)) := by
    have ha_eq : s * a = -p * (2 * s) := by dsimp only [a, p]; ring
    have hb_eq : s * b = -p * (2 * s) + 2 * s := by dsimp only [b, p]; ring
    have hb2 : b / 2 = 1 - p := by dsimp only [b, p]; ring
    have ha2 : -a / 2 = p := by dsimp only [a, p]; ring
    rw [ha_eq, hb_eq, hb2, ha2, Real.exp_add]
    ring
  have hscal := hoeffding_scalar_mgf hp0 hp1 (2 * s)
  have hexp_eq : (2 * s) ^ 2 / 8 = s ^ 2 / 2 := by ring
  rw [hexp_eq] at hscal
  exact havg.trans (by rw [hrhs_eq]; exact hscal)

/-! ### Part 2: Hoeffding (1963) Theorem 4 — Sampling Without Replacement -/

/-- Number of `k`-subsets of `univ : Finset α` containing a given `D : Finset α` equals
`(card α - D.card).choose (k - D.card)`. -/
private lemma card_powersetCard_superset {α : Type*} [Fintype α] [DecidableEq α]
    (D : Finset α) {k : ℕ} (hD : D.card ≤ k) :
    ((Finset.univ : Finset α).powersetCard k |>.filter (fun A => D ⊆ A)).card =
      (Fintype.card α - D.card).choose (k - D.card) := by
  have hbij :
      ((Finset.univ : Finset α).powersetCard k |>.filter (fun A => D ⊆ A)).card =
        (Dᶜ.powersetCard (k - D.card)).card := by
    refine Finset.card_bij (fun A _ => A \ D) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_compl.2 hx.2
      · rw [Finset.card_sdiff_of_subset hA.2, hA.1]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hdisj : Disjoint B D := Finset.disjoint_left.2 fun x hx hxD =>
        (Finset.mem_compl.1 (hB.1 hx)) hxD
      refine ⟨B ∪ D, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hB.2, Nat.sub_add_cancel hD]
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_compl]

/-- Any two `Finset`s of the same cardinality in a `Fintype` are carried to each other by a
permutation of the ambient type. -/
private lemma exists_perm_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A₁ A₂ : Finset α) (hcard : A₁.card = A₂.card) :
    ∃ σ : Equiv.Perm α, ∀ x : α, σ x ∈ A₂ ↔ x ∈ A₁ := by
  have hcard_in : Fintype.card {x : α // x ∈ A₁} = Fintype.card {x : α // x ∈ A₂} := by
    simpa [Fintype.card_coe] using hcard
  have hcard_out : Fintype.card {x : α // x ∉ A₁} = Fintype.card {x : α // x ∉ A₂} := by
    have hc1 : Fintype.card {x : α // x ∉ A₁} = Fintype.card α - A₁.card := by
      simp [Fintype.card_coe]
    have hc2 : Fintype.card {x : α // x ∉ A₂} = Fintype.card α - A₂.card := by
      simp [Fintype.card_coe]
    rw [hc1, hc2, hcard]
  let eIn : {x : α // x ∈ A₁} ≃ {x : α // x ∈ A₂} := Fintype.equivOfCardEq hcard_in
  let eOut : {x : α // x ∉ A₁} ≃ {x : α // x ∉ A₂} := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm α :=
    { toFun := fun x => if hx : x ∈ A₁ then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ A₂ then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A₁
        · simp [hx, (eIn ⟨x, hx⟩).2]
        · simp [hx, (eOut ⟨x, hx⟩).2]
      right_inv := fun y => by
        by_cases hy : y ∈ A₂
        · simp [hy, (eIn.symm ⟨y, hy⟩).2]
        · simp [hy, (eOut.symm ⟨y, hy⟩).2] }
  refine ⟨σ, fun x => ?_⟩
  by_cases hx : x ∈ A₁
  · simp [σ, hx, (eIn ⟨x, hx⟩).2]
  · simp [σ, hx, (eOut ⟨x, hx⟩).2]

/-- Hoeffding (1963, Theorem 4) for `exp(s * ·)`: the MGF of the sum of `k` samples drawn
uniformly without replacement from `α` is at most the MGF of `k` i.i.d. samples drawn with
replacement. -/
lemma hoeffding_without_replacement_mgf {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card α) (g : α → ℝ) (s : ℝ) :
    (∑ A ∈ (Finset.univ : Finset α).powersetCard k, Real.exp (s * ∑ a ∈ A, g a)) /
      ((Fintype.card α).choose k : ℝ) ≤
      ((∑ x : α, Real.exp (s * g x)) / (Fintype.card α : ℝ)) ^ k := by
  set N : ℕ := Fintype.card α
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hkN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hNk_pos : 0 < N.choose k := Nat.choose_pos hkN
  have hNk_rpos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.2 hNk_pos
  set PK : Finset (Finset α) := (Finset.univ : Finset α).powersetCard k
  have hPK_card : PK.card = N.choose k := by
    simp [PK, Finset.card_powersetCard, N]
  let D : (Fin k → α) → Finset α := fun w => Finset.univ.image w
  have hD_le : ∀ w : Fin k → α, (D w).card ≤ k := fun w => by
    calc
      (D w).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hchoose_pos : ∀ w : Fin k → α, 0 < (N - (D w).card).choose (k - (D w).card) := by
    intro w
    have hd := hD_le w
    exact Nat.choose_pos (by omega)
  let q : Finset α → (Fin k → α) → ℝ := fun A w =>
    if D w ⊆ A then
      (N.choose k : ℝ) / ((N : ℝ) ^ k * ((N - (D w).card).choose (k - (D w).card) : ℝ))
    else 0
  have hq_nonneg : ∀ A w, 0 ≤ q A w := by
    intro A w
    dsimp only [q]
    split_ifs
    · positivity
    · exact le_rfl
  have hq_sum_A : ∀ w : Fin k → α, ∑ A ∈ PK, q A w = (N.choose k : ℝ) / (N : ℝ) ^ k := by
    intro w
    dsimp only [q]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_powersetCard_superset (D w) (hD_le w)]
    have hc_ne : (((N - (D w).card).choose (k - (D w).card) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (hchoose_pos w).ne'
    have hNk_ne : ((N : ℝ) ^ k) ≠ 0 := (pow_pos hN_rpos k).ne'
    change (((N - (D w).card).choose (k - (D w).card) : ℕ) : ℝ) *
        ((N.choose k : ℝ) / ((N : ℝ) ^ k * (((N - (D w).card).choose (k - (D w).card) : ℕ) : ℝ))) =
      (N.choose k : ℝ) / (N : ℝ) ^ k
    field_simp [hc_ne, hNk_ne]
  have hq_perm : ∀ (σ : Equiv.Perm α) (A₁ A₂ : Finset α),
      (∀ x, σ x ∈ A₂ ↔ x ∈ A₁) → ∀ w : Fin k → α, q A₂ (σ ∘ w) = q A₁ w := by
    intro σ A₁ A₂ hσ w
    have hD_eq : D (σ ∘ w) = (D w).image σ := by
      ext y; simp [D]
    have hD_card : (D (σ ∘ w)).card = (D w).card := by
      rw [hD_eq, Finset.card_image_of_injective _ σ.injective]
    have hsub_iff : D (σ ∘ w) ⊆ A₂ ↔ D w ⊆ A₁ := by
      rw [hD_eq]
      constructor
      · intro h x hx
        exact (hσ x).1 (h (Finset.mem_image_of_mem σ hx))
      · intro h y hy
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        exact (hσ x).2 (h hx)
    dsimp only [q]
    by_cases h : D w ⊆ A₁
    · rw [ite_eq_left (hsub_iff.2 h), ite_eq_left h, hD_card]
    · rw [ite_eq_right (mt hsub_iff.1 h), ite_eq_right h]
  have hq_sum_w_eq : ∀ A₁ ∈ PK, ∀ A₂ ∈ PK, ∑ w : Fin k → α, q A₁ w = ∑ w : Fin k → α, q A₂ w := by
    intro A₁ hA₁ A₂ hA₂
    have hc1 : A₁.card = k := (Finset.mem_powersetCard.1 hA₁).2
    have hc2 : A₂.card = k := (Finset.mem_powersetCard.1 hA₂).2
    rcases exists_perm_image_eq A₁ A₂ (hc1.trans hc2.symm) with ⟨σ, hσ⟩
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) σ) _ _ fun w => ?_
    exact (hq_perm σ A₁ A₂ hσ w).symm
  have hq_sum_w : ∀ A ∈ PK, ∑ w : Fin k → α, q A w = 1 := by
    intro A hA
    have htot : ∑ B ∈ PK, ∑ w : Fin k → α, q B w = (N.choose k : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [hq_sum_A]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      have hNk_ne : ((N : ℝ) ^ k) ≠ 0 := (pow_pos hN_rpos k).ne'
      change ((N ^ k : ℕ) : ℝ) * ((N.choose k : ℝ) / (N : ℝ) ^ k) = (N.choose k : ℝ)
      push_cast
      field_simp [hNk_ne]
    have hconst : ∑ B ∈ PK, ∑ w : Fin k → α, q B w =
        (N.choose k : ℝ) * ∑ w : Fin k → α, q A w := by
      have hcongr : ∑ B ∈ PK, ∑ w : Fin k → α, q B w =
          ∑ _B ∈ PK, ∑ w : Fin k → α, q A w :=
        Finset.sum_congr rfl fun B hB => hq_sum_w_eq B hB A hA
      rw [hcongr, Finset.sum_const, hPK_card, nsmul_eq_mul]
    nlinarith [hNk_rpos]
  have hcond_exp : ∀ A ∈ PK,
      ∑ w : Fin k → α, q A w * (∑ j : Fin k, g (w j)) = ∑ a ∈ A, g a := by
    intro A hA
    have hAcard : A.card = k := (Finset.mem_powersetCard.1 hA).2
    let cnt : α → ℝ := fun a =>
      ∑ w : Fin k → α, q A w * ((Finset.univ.filter (fun j : Fin k => w j = a)).card : ℝ)
    have hcnt_eq : ∀ a₁ ∈ A, ∀ a₂ ∈ A, cnt a₁ = cnt a₂ := by
      intro a₁ ha₁ a₂ ha₂
      let τ : Equiv.Perm α := Equiv.swap a₁ a₂
      have hτ_mem : ∀ x : α, τ x ∈ A ↔ x ∈ A := by
        intro x
        by_cases h1 : x = a₁
        · subst h1; simp [τ, ha₁, ha₂]
        · by_cases h2 : x = a₂
          · subst h2; simp [τ, ha₁, ha₂]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      dsimp only [cnt]
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) τ) _ _ fun w => ?_
      have hqeq : q A (τ ∘ w) = q A w := hq_perm τ A A hτ_mem w
      have hfilt : (Finset.univ.filter (fun j : Fin k => (τ ∘ w) j = a₂)) =
          (Finset.univ.filter (fun j : Fin k => w j = a₁)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · intro h
          have h' := congrArg τ h
          simpa [τ, Equiv.swap_apply_right] using h'
        · intro h
          rw [h]; exact Equiv.swap_apply_left a₁ a₂
      have hrew : ((Equiv.refl (Fin k)).arrowCongr τ) w = τ ∘ w := rfl
      rw [hrew, hqeq, hfilt]
    have hcnt_sum : ∑ a ∈ A, cnt a = (k : ℝ) := by
      dsimp only [cnt]
      rw [Finset.sum_comm]
      have hinner : ∀ w : Fin k → α,
          ∑ a ∈ A, q A w * ((Finset.univ.filter (fun j : Fin k => w j = a)).card : ℝ) =
            q A w * (k : ℝ) := by
        intro w
        rw [← Finset.mul_sum]
        by_cases hw : D w ⊆ A
        · congr 1
          have hcard_sum :
              ∑ a ∈ A, (Finset.univ.filter (fun j : Fin k => w j = a)).card = k := by
            have := Finset.card_eq_sum_card_fiberwise
              (f := w) (s := (Finset.univ : Finset (Fin k))) (t := A)
              (fun j _ => hw (Finset.mem_image_of_mem w (Finset.mem_univ j)))
            simpa using this.symm
          exact_mod_cast hcard_sum
        · have hq0 : q A w = 0 := ite_eq_right hw
          simp [hq0]
      simp_rw [hinner, ← Finset.sum_mul, hq_sum_w A hA, one_mul]
    have hcnt_one : ∀ a ∈ A, cnt a = 1 := by
      intro a ha
      have hconst : ∑ b ∈ A, cnt b = (k : ℝ) * cnt a := by
        have hcongr : ∑ b ∈ A, cnt b = ∑ _b ∈ A, cnt a :=
          Finset.sum_congr rfl fun b hb => hcnt_eq b hb a ha
        rw [hcongr, Finset.sum_const, hAcard, nsmul_eq_mul]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      nlinarith
    have hexpand : ∀ w : Fin k → α,
        q A w * (∑ j : Fin k, g (w j)) =
          ∑ a ∈ A, q A w * ((Finset.univ.filter (fun j : Fin k => w j = a)).card : ℝ) * g a := by
      intro w
      by_cases hw : D w ⊆ A
      · have hsplit : ∑ j : Fin k, g (w j) =
            ∑ a ∈ A, ((Finset.univ.filter (fun j : Fin k => w j = a)).card : ℝ) * g a := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (g := w) (s := (Finset.univ : Finset (Fin k))) (t := A)
            (fun j _ => hw (Finset.mem_image_of_mem w (Finset.mem_univ j)))
            (fun j => g (w j))
          rw [← hfib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin k => w j = a), g (w j) =
              ∑ _j ∈ Finset.univ.filter (fun j : Fin k => w j = a), g a :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hsplit, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      · have hq0 : q A w = 0 := ite_eq_right hw
        simp [hq0]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_mul]
    change cnt a * g a = g a
    rw [hcnt_one a ha, one_mul]
  have hjensen : ∀ A ∈ PK,
      Real.exp (s * ∑ a ∈ A, g a) ≤
        ∑ w : Fin k → α, q A w * Real.exp (s * ∑ j : Fin k, g (w j)) := by
    intro A hA
    have hmean : ∑ w : Fin k → α, q A w * (s * ∑ j : Fin k, g (w j)) = s * ∑ a ∈ A, g a := by
      have hrew : ∀ w : Fin k → α,
          q A w * (s * ∑ j : Fin k, g (w j)) = s * (q A w * ∑ j : Fin k, g (w j)) :=
        fun w => by ring
      simp_rw [hrew, ← Finset.mul_sum, hcond_exp A hA]
    have hmap := convexOn_exp.map_sum_le
      (t := (Finset.univ : Finset (Fin k → α)))
      (w := q A) (p := fun w => s * ∑ j : Fin k, g (w j))
      (fun w _ => hq_nonneg A w) (hq_sum_w A hA) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hmap
    rwa [hmean] at hmap
  have hsum_le :
      ∑ A ∈ PK, Real.exp (s * ∑ a ∈ A, g a) ≤
        ∑ A ∈ PK, ∑ w : Fin k → α, q A w * Real.exp (s * ∑ j : Fin k, g (w j)) :=
    Finset.sum_le_sum hjensen
  have hrhs_eval :
      ∑ A ∈ PK, ∑ w : Fin k → α, q A w * Real.exp (s * ∑ j : Fin k, g (w j)) =
        (N.choose k : ℝ) * ((∑ x : α, Real.exp (s * g x)) / (N : ℝ)) ^ k := by
    rw [Finset.sum_comm]
    have hswap : ∀ w : Fin k → α,
        ∑ A ∈ PK, q A w * Real.exp (s * ∑ j : Fin k, g (w j)) =
          ((N.choose k : ℝ) / (N : ℝ) ^ k) * Real.exp (s * ∑ j : Fin k, g (w j)) := by
      intro w
      rw [← Finset.sum_mul, hq_sum_A w]
    simp_rw [hswap, ← Finset.mul_sum]
    have hprod_sum :
        ∑ w : Fin k → α, Real.exp (s * ∑ j : Fin k, g (w j)) =
          (∑ x : α, Real.exp (s * g x)) ^ k := by
      have hrew : ∀ w : Fin k → α,
          Real.exp (s * ∑ j : Fin k, g (w j)) = ∏ j : Fin k, Real.exp (s * g (w j)) := by
        intro w
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (x : α) => Real.exp (s * g x))]
      simp [Finset.prod_const]
    rw [hprod_sum, div_pow]
    ring
  rw [hrhs_eval] at hsum_le
  exact (div_le_iff₀ hNk_rpos).2 (by linarith)

/-- Counting bijection: every `k`-subset `A` has exactly `k!` injective orderings `Fin k → α`. -/
private lemma card_inj_fiber_eq_factorial {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (A : Finset α) (hA : A.card = k) :
    (Finset.univ.filter (fun R : Fin k → α => Function.Injective R ∧ Finset.univ.image R = A)).card =
      Nat.factorial k := by
  let eA : Fin k ≃ {x : α // x ∈ A} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hA])
  have hbij :
      (Finset.univ.filter (fun R : Fin k → α => Function.Injective R ∧ Finset.univ.image R = A)).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
    refine (Finset.card_bij
      (fun (σ : Equiv.Perm (Fin k)) _ => fun j : Fin k => (eA (σ j)).1) ?_ ?_ ?_).symm
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact σ.injective (eA.injective (Subtype.ext hij))
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact (eA (σ j)).2
        · intro hx
          refine ⟨σ.symm (eA.symm ⟨x, hx⟩), ?_⟩
          simp
    · intro σ₁ _ σ₂ _ heq
      exact Equiv.ext fun j => eA.injective (Subtype.ext (congrFun heq j))
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      rcases hR with ⟨hR_inj, hR_im⟩
      have hmem : ∀ j : Fin k, R j ∈ A := fun j =>
        hR_im ▸ Finset.mem_image_of_mem R (Finset.mem_univ j)
      let f : Fin k → Fin k := fun j => eA.symm ⟨R j, hmem j⟩
      have hf_inj : Function.Injective f := fun i j hij =>
        hR_inj (congrArg Subtype.val (eA.symm.injective hij))
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
      refine ⟨σ, Finset.mem_univ σ, ?_⟩
      funext j
      simp [σ, f]
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- Hoeffding's upper tail bound for sampling `k` elements without replacement from `α`. -/
lemma hoeffding_without_replacement_tail {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card α)
    (f : α → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let Inj := Finset.univ.filter (fun R : Fin k → α => Function.Injective R)
    let μ := (∑ x : α, f x) / (Fintype.card α : ℝ)
    ((Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, (f (R j) - μ))).card : ℝ) /
      (Inj.card : ℝ) ≤ Real.exp (-((k : ℝ) * t ^ 2) / 2) := by
  intro Inj μ
  set N : ℕ := Fintype.card α
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  set g : α → ℝ := fun x => f x - μ
  set PK : Finset (Finset α) := (Finset.univ : Finset α).powersetCard k
  have hNk_pos : 0 < N.choose k := Nat.choose_pos hkN
  have hfact_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  have hmaps : ∀ R ∈ Inj, Finset.univ.image R ∈ PK := by
    intro R hR
    have hRinj : Function.Injective R := (Finset.mem_filter.1 hR).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
  have hInj_card : Inj.card = N.choose k * Nat.factorial k := by
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    have hcongr : ∑ A ∈ PK, (Inj.filter (fun R => Finset.univ.image R = A)).card =
        ∑ _A ∈ PK, Nat.factorial k := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAcard : A.card = k := (Finset.mem_powersetCard.1 hA).2
      have hfilt_eq : Inj.filter (fun R => Finset.univ.image R = A) =
          Finset.univ.filter (fun R => Function.Injective R ∧ Finset.univ.image R = A) := by
        ext R; simp [Inj]
      rw [hfilt_eq, card_inj_fiber_eq_factorial A hAcard]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  have hInj_rpos : (0 : ℝ) < (Inj.card : ℝ) := by
    rw [hInj_card]; positivity
  have hmgf_eq : ∀ s : ℝ,
      (∑ R ∈ Inj, Real.exp (s * ∑ j : Fin k, g (R j))) / (Inj.card : ℝ) =
        (∑ A ∈ PK, Real.exp (s * ∑ a ∈ A, g a)) / (N.choose k : ℝ) := by
    intro s
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps
      (fun R => Real.exp (s * ∑ j : Fin k, g (R j)))
    rw [← hfib]
    have hcongr : ∑ A ∈ PK, ∑ R ∈ Inj.filter (fun R => Finset.univ.image R = A),
        Real.exp (s * ∑ j : Fin k, g (R j)) =
      ∑ A ∈ PK, (Nat.factorial k : ℝ) * Real.exp (s * ∑ a ∈ A, g a) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAcard : A.card = k := (Finset.mem_powersetCard.1 hA).2
      have hconst : ∑ R ∈ Inj.filter (fun R => Finset.univ.image R = A),
          Real.exp (s * ∑ j : Fin k, g (R j)) =
        ∑ _R ∈ Inj.filter (fun R => Finset.univ.image R = A),
          Real.exp (s * ∑ a ∈ A, g a) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        have hR' := Finset.mem_filter.1 hR
        have hRinj : Function.Injective R := (Finset.mem_filter.1 hR'.1).2
        have hRim : Finset.univ.image R = A := hR'.2
        congr 2
        rw [← hRim, Finset.sum_image (fun i _ j _ hij => hRinj hij)]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hfilt_eq : Inj.filter (fun R => Finset.univ.image R = A) =
          Finset.univ.filter (fun R => Function.Injective R ∧ Finset.univ.image R = A) := by
        ext R; simp [Inj]
      rw [hfilt_eq, card_inj_fiber_eq_factorial A hAcard]
    rw [hcongr, ← Finset.mul_sum, hInj_card]
    push_cast
    have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hfact_pos.ne'
    have hNk_ne : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNk_pos.ne'
    field_simp [hfact_ne, hNk_ne]
  have hmarkov :
      ((Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j))).card : ℝ) ≤
        Real.exp (-(t * ((k : ℝ) * t))) * ∑ R ∈ Inj, Real.exp (t * ∑ j : Fin k, g (R j)) := by
    rw [Finset.mul_sum]
    have h1 : ((Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j))).card : ℝ) =
        ∑ _R ∈ Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j)), (1 : ℝ) := by
      simp
    rw [h1]
    calc
      ∑ _R ∈ Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j)), (1 : ℝ)
          ≤ ∑ R ∈ Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j)),
              Real.exp (-(t * ((k : ℝ) * t))) * Real.exp (t * ∑ j : Fin k, g (R j)) := by
            refine Finset.sum_le_sum fun R hR => ?_
            have hge : (k : ℝ) * t ≤ ∑ j : Fin k, g (R j) := (Finset.mem_filter.1 hR).2
            rw [← Real.exp_add]
            have harg : 0 ≤ -(t * ((k : ℝ) * t)) + t * ∑ j : Fin k, g (R j) := by
              nlinarith
            simpa using Real.exp_le_exp.2 harg
      _ ≤ ∑ R ∈ Inj, Real.exp (-(t * ((k : ℝ) * t))) * Real.exp (t * ∑ j : Fin k, g (R j)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
            positivity
  have hstep1 :
      ((Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j))).card : ℝ) / (Inj.card : ℝ) ≤
        Real.exp (-(t * ((k : ℝ) * t))) *
          ((∑ R ∈ Inj, Real.exp (t * ∑ j : Fin k, g (R j))) / (Inj.card : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmarkov hInj_rpos.le
  have hstep2 :
      (∑ R ∈ Inj, Real.exp (t * ∑ j : Fin k, g (R j))) / (Inj.card : ℝ) ≤
        Real.exp ((k : ℝ) * t ^ 2 / 2) := by
    rw [hmgf_eq t]
    calc
      (∑ A ∈ PK, Real.exp (t * ∑ a ∈ A, g a)) / (N.choose k : ℝ)
          ≤ ((∑ x : α, Real.exp (t * g x)) / (N : ℝ)) ^ k :=
            hoeffding_without_replacement_mgf hk hkN g t
      _ ≤ (Real.exp (t ^ 2 / 2)) ^ k := by
            refine pow_le_pow_left₀ ?_ (hoeffding_lemma_bounded f hf t) k
            positivity
      _ = Real.exp ((k : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
  calc
    ((Inj.filter (fun R => (k : ℝ) * t ≤ ∑ j : Fin k, g (R j))).card : ℝ) / (Inj.card : ℝ)
        ≤ Real.exp (-(t * ((k : ℝ) * t))) * Real.exp ((k : ℝ) * t ^ 2 / 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
    _ = Real.exp (-((k : ℝ) * t ^ 2) / 2) := by
          rw [← Real.exp_add]
          congr 1; ring

/-! ### Part 3: Application to `lambdaCay` and `gammaBound` -/

private lemma r_ge_three_of_two_le_card {r m : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) :
    3 ≤ r ∧ Odd r := by
  have hprime : Nat.Prime r := Fact.out
  have hle : m ≤ Fintype.card (ZMod r)ˣ := by
    rw [← hm]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcard_units : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hprime]
  have hr3 : 3 ≤ r := by omega
  have hodd : Odd r := hprime.odd_of_ne_two (by omega)
  exact ⟨hr3, hodd⟩

private lemma zmod_neg_val_eq_sub {r : ℕ} [NeZero r] {a : ZMod r} (ha : a ≠ 0) :
    (-a).val = r - a.val := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).1 h0)
  have hlt : a.val < r := a.val_lt
  rw [ZMod.neg_val' a, Nat.mod_eq_of_lt (by omega)]

private lemma cayleyChar_neg_arg {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) (a : ZMod r) :
    cayleyChar R (-a) = starRingEnd ℂ (cayleyChar R a) := by
  have harg : ∀ j : Fin k, addChar (-a) (R j) = starRingEnd ℂ (addChar a (R j)) := by
    intro j
    rw [addChar_comm, addChar_neg, addChar_comm]
    rfl
  unfold cayleyChar
  rw [map_div₀, map_sum, map_natCast]
  congr 1
  exact Finset.sum_congr rfl fun j _ => harg j

private lemma sum_addChar_nonzero {r : ℕ} [Fact (Nat.Prime r)] {a : ZMod r} (ha : a ≠ 0) :
    (∑ x : {x : ZMod r // x ≠ 0}, (addChar a x.1).re = -1) ∧
    (∑ x : {x : ZMod r // x ≠ 0}, (addChar a x.1).im = 0) := by
  have hsum_all : ∑ x : ZMod r, addChar a x = 0 := by
    simpa [ha] using sum_addChar_eq a
  have hsum_erase : ∑ x ∈ Finset.univ.erase (0 : ZMod r), addChar a x = -1 := by
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod r)))
      (f := fun x => addChar a x) (Finset.mem_univ 0)
    rw [addChar_zero_right, hsum_all] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hsum_sub : ∑ x : {x : ZMod r // x ≠ 0}, addChar a x.1 = -1 := by
    rw [← hsum_erase]
    refine Finset.sum_bij (fun (x : {x : ZMod r // x ≠ 0}) _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro y hy; exact ⟨⟨y, (Finset.mem_erase.1 hy).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  constructor
  · have hre := congrArg Complex.re hsum_sub
    simpa [Complex.re_sum] using hre
  · have him := congrArg Complex.im hsum_sub
    simpa [Complex.im_sum] using him

private lemma card_zmod_nonzero (r : ℕ) [NeZero r] :
    Fintype.card {x : ZMod r // x ≠ 0} = r - 1 := by
  have h1 : (Finset.univ.erase (0 : ZMod r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [← h1]
  refine Finset.card_bij (fun (x : {x : ZMod r // x ≠ 0}) _ => x.1) ?_ ?_ ?_
  · intro x _; exact Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro y hy; exact ⟨⟨y, (Finset.mem_erase.1 hy).1⟩, Finset.mem_univ _, rfl⟩

/-- Single-character tail bound: for any `a ≠ 0`, `Pr[τ ≤ ‖cayleyChar R a‖] ≤ 4 exp(-k δ^2 / 4)`. -/
private lemma lambdaCay_single_char_tail {r k : ℕ} [Fact (Nat.Prime r)]
    (hr3 : 3 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 1)
    {τ : ℝ} (hτ : 1 / ((r : ℝ) - 1) < τ) {a : ZMod r} (ha0 : a ≠ 0) :
    let ΩR := Finset.univ.filter (fun R : Fin k → ZMod r => Function.Injective R ∧ ∀ j, R j ≠ 0)
    ((ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card : ℝ) / (ΩR.card : ℝ) ≤
      4 * Real.exp (-((k : ℝ) * (τ - 1 / ((r : ℝ) - 1)) ^ 2) / 4) := by
  intro ΩR
  let NZ := {x : ZMod r // x ≠ 0}
  have hNZ_card : Fintype.card NZ = r - 1 := card_zmod_nonzero r
  have hkNZ : k ≤ Fintype.card NZ := by rw [hNZ_card]; exact hkr
  let InjNZ : Finset (Fin k → NZ) := Finset.univ.filter (fun R : Fin k → NZ => Function.Injective R)
  have hΩR_card : ΩR.card = InjNZ.card := by
    refine Finset.card_bij (fun (R : Fin k → ZMod r) hR =>
      fun j => ⟨R j, (Finset.mem_filter.1 hR).2.2 j⟩) ?_ ?_ ?_
    · intro R hR
      simp only [InjNZ, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      exact (Finset.mem_filter.1 hR).2.1 (congrArg Subtype.val hij)
    · intro R₁ _ R₂ _ heq
      funext j
      exact congrArg Subtype.val (congrFun heq j)
    · intro R' hR'
      refine ⟨fun j => (R' j).1, ?_, ?_⟩
      · simp only [ΩR, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => (Finset.mem_filter.1 hR').2 (Subtype.ext hij), fun j => (R' j).2⟩
      · funext j; rfl
  have hInjNZ_pos : 0 < InjNZ.card := by
    let e : Fin (Fintype.card NZ) ≃ NZ := (Fintype.equivFin NZ).symm
    refine Finset.card_pos.2 ⟨fun j => e ⟨j.val, lt_of_lt_of_le j.2 hkNZ⟩, ?_⟩
    simp only [InjNZ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j hij
    have h' := e.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h')
  set δ : ℝ := τ - 1 / ((r : ℝ) - 1)
  have hδ_pos : 0 < δ := sub_pos.2 hτ
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  rcases sum_addChar_nonzero ha0 with ⟨hsum_re, hsum_im⟩
  let f1 : NZ → ℝ := fun x => (addChar a x.1).re
  let f2 : NZ → ℝ := fun x => -(addChar a x.1).re
  let f3 : NZ → ℝ := fun x => (addChar a x.1).im
  let f4 : NZ → ℝ := fun x => -(addChar a x.1).im
  have hf1 : ∀ x : NZ, -1 ≤ f1 x ∧ f1 x ≤ 1 := fun x =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_addChar a x.1).le)
  have hf2 : ∀ x : NZ, -1 ≤ f2 x ∧ f2 x ≤ 1 := fun x => by
    have h := hf1 x; exact ⟨by linarith, by linarith⟩
  have hf3 : ∀ x : NZ, -1 ≤ f3 x ∧ f3 x ≤ 1 := fun x =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_addChar a x.1).le)
  have hf4 : ∀ x : NZ, -1 ≤ f4 x ∧ f4 x ≤ 1 := fun x => by
    have h := hf3 x; exact ⟨by linarith, by linarith⟩
  set t : ℝ := δ / Real.sqrt 2
  have ht_nonneg : 0 ≤ t := div_nonneg hδ_pos.le (Real.sqrt_nonneg 2)
  have ht_sq : t ^ 2 = δ ^ 2 / 2 := by
    dsimp only [t]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hNZ_cast : (Fintype.card NZ : ℝ) = (r : ℝ) - 1 := by
    rw [hNZ_card, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hμ1 : (∑ x : NZ, f1 x) / (Fintype.card NZ : ℝ) = -(1 / ((r : ℝ) - 1)) := by
    rw [hNZ_cast]; dsimp only [f1]; rw [hsum_re]; ring
  have hμ2 : (∑ x : NZ, f2 x) / (Fintype.card NZ : ℝ) = 1 / ((r : ℝ) - 1) := by
    rw [hNZ_cast]; dsimp only [f2]; rw [Finset.sum_neg_distrib, hsum_re]; ring
  have hμ3 : (∑ x : NZ, f3 x) / (Fintype.card NZ : ℝ) = 0 := by
    dsimp only [f3]; rw [hsum_im, zero_div]
  have hμ4 : (∑ x : NZ, f4 x) / (Fintype.card NZ : ℝ) = 0 := by
    dsimp only [f4]; rw [Finset.sum_neg_distrib, hsum_im, neg_zero, zero_div]
  have htail1 := hoeffding_without_replacement_tail hk hkNZ f1 hf1 ht_nonneg
  have htail2 := hoeffding_without_replacement_tail hk hkNZ f2 hf2 ht_nonneg
  have htail3 := hoeffding_without_replacement_tail hk hkNZ f3 hf3 ht_nonneg
  have htail4 := hoeffding_without_replacement_tail hk hkNZ f4 hf4 ht_nonneg
  have hexp_eq : -((k : ℝ) * t ^ 2) / 2 = -((k : ℝ) * δ ^ 2) / 4 := by
    rw [ht_sq]; ring
  rw [hexp_eq] at htail1 htail2 htail3 htail4
  let E1 := InjNZ.filter (fun R' => (k : ℝ) * t ≤ ∑ j : Fin k, (f1 (R' j) - (∑ x : NZ, f1 x) / (Fintype.card NZ : ℝ)))
  let E2 := InjNZ.filter (fun R' => (k : ℝ) * t ≤ ∑ j : Fin k, (f2 (R' j) - (∑ x : NZ, f2 x) / (Fintype.card NZ : ℝ)))
  let E3 := InjNZ.filter (fun R' => (k : ℝ) * t ≤ ∑ j : Fin k, (f3 (R' j) - (∑ x : NZ, f3 x) / (Fintype.card NZ : ℝ)))
  let E4 := InjNZ.filter (fun R' => (k : ℝ) * t ≤ ∑ j : Fin k, (f4 (R' j) - (∑ x : NZ, f4 x) / (Fintype.card NZ : ℝ)))
  have hcard_le : (ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := by
    let liftR : (Fin k → ZMod r) → (Fin k → NZ) := fun R j =>
      if h : R j ≠ 0 then ⟨R j, h⟩ else ⟨1, one_ne_zero⟩
    refine Finset.card_le_card_of_injOn liftR ?_ ?_
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_filter] at hR ⊢
      rcases hR with ⟨hR_Ω, hτ_le⟩
      have hR_spec := (Finset.mem_filter.1 hR_Ω).2
      let R' : Fin k → NZ := fun j => ⟨R j, hR_spec.2 j⟩
      have hlift_eq : liftR R = R' := by
        funext j; simp [liftR, R', hR_spec.2 j]
      rw [hlift_eq]
      have hR'_inj : R' ∈ InjNZ := by
        simp only [InjNZ, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij; exact hR_spec.1 (congrArg Subtype.val hij)
      set z : ℂ := cayleyChar R a
      have hz_re : z.re = (∑ j : Fin k, f1 (R' j)) / (k : ℝ) := by
        dsimp only [z, cayleyChar, f1, R']
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re, Complex.re_sum]
      have hz_im : z.im = (∑ j : Fin k, f3 (R' j)) / (k : ℝ) := by
        dsimp only [z, cayleyChar, f3, R']
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.im_sum]
      set u : ℂ := ((1 / ((r : ℝ) - 1) : ℝ) : ℂ)
      have hu_norm : ‖u‖ = 1 / ((r : ℝ) - 1) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : τ ≤ ‖z + u‖ + 1 / ((r : ℝ) - 1) := by
        calc
          τ ≤ ‖z‖ := hτ_le
          _ = ‖(z + u) - u‖ := by ring_nf
          _ ≤ ‖z + u‖ + ‖u‖ := norm_sub_le _ _
          _ = ‖z + u‖ + 1 / ((r : ℝ) - 1) := by rw [hu_norm]
      have hδ_le_norm : δ ≤ ‖z + u‖ := by linarith
      set xr : ℝ := z.re + 1 / ((r : ℝ) - 1)
      set yi : ℝ := z.im
      have hsq : δ ^ 2 ≤ xr ^ 2 + yi ^ 2 := by
        have h1 : δ ^ 2 ≤ ‖z + u‖ ^ 2 :=
          pow_le_pow_left₀ hδ_pos.le hδ_le_norm 2
        have h2 : ‖z + u‖ ^ 2 = (z + u).re ^ 2 + (z + u).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hre_u : (z + u).re = xr := by
          dsimp only [u, xr]; rw [Complex.add_re, Complex.ofReal_re]
        have him_u : (z + u).im = yi := by
          dsimp only [u, yi]; rw [Complex.add_im, Complex.ofReal_im, add_zero]
        rw [h2, hre_u, him_u] at h1
        exact h1
      have hor : t ≤ |xr| ∨ t ≤ |yi| := by
        by_contra hnot
        push Not at hnot
        have h1 : xr ^ 2 < t ^ 2 := by
          rw [← sq_abs xr]
          exact sq_lt_sq' (by linarith [abs_nonneg xr]) hnot.1
        have h2 : yi ^ 2 < t ^ 2 := by
          rw [← sq_abs yi]
          exact sq_lt_sq' (by linarith [abs_nonneg yi]) hnot.2
        linarith [ht_sq, hsq]
      have hsum_f1 : ∑ j : Fin k, (f1 (R' j) - (∑ x : NZ, f1 x) / (Fintype.card NZ : ℝ)) =
          (k : ℝ) * xr := by
        dsimp only [xr]
        rw [hμ1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hz_re]
        field_simp [hk_pos.ne']
        ring
      have hsum_f2 : ∑ j : Fin k, (f2 (R' j) - (∑ x : NZ, f2 x) / (Fintype.card NZ : ℝ)) =
          -((k : ℝ) * xr) := by
        dsimp only [xr]
        rw [hμ2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hneg : ∑ j : Fin k, f2 (R' j) = -(∑ j : Fin k, f1 (R' j)) := by
          simp [f1, f2, Finset.sum_neg_distrib]
        rw [hneg, hz_re]
        field_simp [hk_pos.ne']
        ring
      have hsum_f3 : ∑ j : Fin k, (f3 (R' j) - (∑ x : NZ, f3 x) / (Fintype.card NZ : ℝ)) =
          (k : ℝ) * yi := by
        rw [hμ3]; simp only [sub_zero]; rw [hz_im]; field_simp [hk_pos.ne']
      have hsum_f4 : ∑ j : Fin k, (f4 (R' j) - (∑ x : NZ, f4 x) / (Fintype.card NZ : ℝ)) =
          -((k : ℝ) * yi) := by
        rw [hμ4]; simp only [sub_zero]
        have hneg : ∑ j : Fin k, f4 (R' j) = -(∑ j : Fin k, f3 (R' j)) := by
          simp [f3, f4, Finset.sum_neg_distrib]
        rw [hneg, hz_im]; field_simp [hk_pos.ne']
      simp only [Finset.mem_union, E1, E2, E3, E4, Finset.mem_filter]
      rcases hor with hre_big | him_big
      · rcases le_abs.1 hre_big with hpos | hneg
        · left; left; left
          exact ⟨hR'_inj, by rw [hsum_f1]; exact mul_le_mul_of_nonneg_left hpos hk_pos.le⟩
        · left; left; right
          exact ⟨hR'_inj, by
            rw [hsum_f2, ← mul_neg]
            exact mul_le_mul_of_nonneg_left hneg hk_pos.le⟩
      · rcases le_abs.1 him_big with hpos | hneg
        · left; right
          exact ⟨hR'_inj, by rw [hsum_f3]; exact mul_le_mul_of_nonneg_left hpos hk_pos.le⟩
        · right
          exact ⟨hR'_inj, by
            rw [hsum_f4, ← mul_neg]
            exact mul_le_mul_of_nonneg_left hneg hk_pos.le⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hR₁ hR₂
      have h1 := (Finset.mem_filter.1 hR₁.1).2.2
      have h2 := (Finset.mem_filter.1 hR₂.1).2.2
      funext j
      have hj := congrArg Subtype.val (congrFun heq j)
      dsimp only [liftR] at hj
      rw [dite_eq_left (h1 j), dite_eq_left (h2 j)] at hj
      exact hj
  have hunion_card : (E1 ∪ E2 ∪ E3 ∪ E4).card ≤ E1.card + E2.card + E3.card + E4.card := by
    have h12 := Finset.card_union_le E1 E2
    have h123 := Finset.card_union_le (E1 ∪ E2) E3
    have h1234 := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
    omega
  have hle_real : ((ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    exact_mod_cast hcard_le.trans hunion_card
  calc
    ((ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card : ℝ) / (ΩR.card : ℝ)
        ≤ ((E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ)) / (InjNZ.card : ℝ) := by
          rw [hΩR_card]
          exact div_le_div_of_nonneg_right hle_real (Nat.cast_pos.2 hInjNZ_pos).le
    _ = (E1.card : ℝ) / (InjNZ.card : ℝ) + (E2.card : ℝ) / (InjNZ.card : ℝ) +
        (E3.card : ℝ) / (InjNZ.card : ℝ) + (E4.card : ℝ) / (InjNZ.card : ℝ) := by ring
    _ ≤ 4 * Real.exp (-((k : ℝ) * δ ^ 2) / 4) := by linarith

/-- Hoeffding-without-replacement tail bound on `lambdaCay R` over uniform distinct nonzero
addends `R ∈ ΩR`. -/
theorem lambdaCay_tail_without_replacement {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m)
    (hk : 1 ≤ k) (hkr : k ≤ r - 1) (τ : ℝ) (hτ : 1 / ((r : ℝ) - 1) < τ) :
    let ΩR := Finset.univ.filter (fun R : Fin k → ZMod r => Function.Injective R ∧ ∀ j, R j ≠ 0)
    ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) ≤
      2 * ((r : ℝ) - 1) * Real.exp (-((k : ℝ) * (τ - 1 / ((r : ℝ) - 1)) ^ 2) / 4) := by
  intro ΩR
  rcases r_ge_three_of_two_le_card Λ hm hm2 with ⟨hr3, hrodd⟩
  have hΩR_pos : 0 < ΩR.card := by
    let NZ := {x : ZMod r // x ≠ 0}
    have hNZ_card : Fintype.card NZ = r - 1 := card_zmod_nonzero r
    have hkNZ : k ≤ Fintype.card NZ := by rw [hNZ_card]; exact hkr
    let e : Fin (Fintype.card NZ) ≃ NZ := (Fintype.equivFin NZ).symm
    refine Finset.card_pos.2 ⟨fun j => (e ⟨j.val, lt_of_lt_of_le j.2 hkNZ⟩).1, ?_⟩
    simp only [ΩR, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun j => (e ⟨j.val, lt_of_lt_of_le j.2 hkNZ⟩).2⟩
    intro i j hij
    have h' := e.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val h')
  have hΩR_rpos : (0 : ℝ) < (ΩR.card : ℝ) := Nat.cast_pos.2 hΩR_pos
  let H : Finset (ZMod r) := (Finset.univ.erase (0 : ZMod r)).filter (fun a => 2 * a.val < r)
  have hH_card : 2 * H.card = r - 1 := by
    let H' : Finset (ZMod r) := (Finset.univ.erase (0 : ZMod r)).filter (fun a => ¬ 2 * a.val < r)
    have hdisj : Disjoint H H' := Finset.disjoint_left.2 fun a ha ha' =>
      (Finset.mem_filter.1 ha').2 (Finset.mem_filter.1 ha).2
    have hunion : H ∪ H' = Finset.univ.erase (0 : ZMod r) := by
      ext a
      simp only [H, H', Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard_eq : H.card = H'.card := by
      refine Finset.card_bij (fun a _ => -a) ?_ ?_ ?_
      · intro a ha
        simp only [H, H', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
        refine ⟨neg_ne_zero.2 ha.1, ?_⟩
        rw [zmod_neg_val_eq_sub ha.1]
        omega
      · intro a₁ _ a₂ _ h; exact neg_inj.1 h
      · intro b hb
        simp only [H, H', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
        refine ⟨-b, ⟨neg_ne_zero.2 hb.1, ?_⟩, neg_neg b⟩
        rw [zmod_neg_val_eq_sub hb.1]
        rcases hrodd with ⟨q, hq⟩
        have := b.val_lt
        omega
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, ← hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card] at htot
    omega
  have hcover : ΩR.filter (fun R => τ ≤ lambdaCay R) ⊆
      H.biUnion (fun a => ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)) := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hR ⊢
    have hne := univ_erase_zero_nonempty (r := r)
    have hlam : lambdaCay R = (Finset.univ.erase (0 : ZMod r)).sup' hne (fun a => ‖cayleyChar R a‖) := by
      simp [lambdaCay, hne]
    rw [hlam] at hR
    rcases Finset.exists_mem_eq_sup' hne (fun a => ‖cayleyChar R a‖) with ⟨a, ha_mem, ha_eq⟩
    rw [ha_eq] at hR
    by_cases hlt : 2 * a.val < r
    · exact ⟨a, Finset.mem_filter.2 ⟨ha_mem, hlt⟩, hR.1, hR.2⟩
    · have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha_mem).1
      refine ⟨-a, ?_, hR.1, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨neg_ne_zero.2 ha0, Finset.mem_univ _⟩, ?_⟩
        rw [zmod_neg_val_eq_sub ha0]
        rcases hrodd with ⟨q, hq⟩
        have := a.val_lt
        omega
      · rw [cayleyChar_neg_arg R a, Complex.norm_conj]
        exact hR.2
  have hcard_union :
      (ΩR.filter (fun R => τ ≤ lambdaCay R)).card ≤
        ∑ a ∈ H, (ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hreal_union :
      ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) ≤
        ∑ a ∈ H, ((ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card : ℝ) / (ΩR.card : ℝ) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hΩR_rpos.le
    exact_mod_cast hcard_union
  set δ : ℝ := τ - 1 / ((r : ℝ) - 1)
  calc
    ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ)
        ≤ ∑ a ∈ H, ((ΩR.filter (fun R => τ ≤ ‖cayleyChar R a‖)).card : ℝ) / (ΩR.card : ℝ) :=
          hreal_union
    _ ≤ ∑ _a ∈ H, 4 * Real.exp (-((k : ℝ) * δ ^ 2) / 4) := by
          refine Finset.sum_le_sum fun a haH => ?_
          have ha0 : a ≠ 0 := (Finset.mem_erase.1 (Finset.mem_filter.1 haH).1).1
          exact lambdaCay_single_char_tail hr3 hk hkr hτ ha0
    _ = (H.card : ℝ) * (4 * Real.exp (-((k : ℝ) * δ ^ 2) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * ((r : ℝ) - 1) * Real.exp (-((k : ℝ) * δ ^ 2) / 4) := by
          have hH_real : 2 * (H.card : ℝ) = (r : ℝ) - 1 := by
            have h1 : ((2 * H.card : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hH_card
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
            exact h1
          rw [← hH_real]
          ring

/-- Specialization to `k = Θ(m ln r)`: ensures `gammaBound Λ R < γ₀` with probability `≥ 1 - 1 / r`. -/
theorem gammaBound_high_prob_k_log_r {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m)
    (hk : 1 ≤ k) (hkr : k ≤ r - 1) (γ₀ : ℝ)
    (hγ₀ : 1 / ((r : ℝ) - 1) < γ₀ / Real.sqrt (m : ℝ))
    (hk_log : 4 * Real.log (2 * (r : ℝ) * ((r : ℝ) - 1)) /
      (γ₀ / Real.sqrt (m : ℝ) - 1 / ((r : ℝ) - 1)) ^ 2 ≤ (k : ℝ)) :
    let ΩR := Finset.univ.filter (fun R : Fin k → ZMod r => Function.Injective R ∧ ∀ j, R j ≠ 0)
    1 - 1 / (r : ℝ) ≤ ((ΩR.filter (fun R => gammaBound Λ R < γ₀)).card : ℝ) / (ΩR.card : ℝ) := by
  intro ΩR
  rcases r_ge_three_of_two_le_card Λ hm hm2 with ⟨hr3, _⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  set τ : ℝ := γ₀ / Real.sqrt (m : ℝ)
  set δ : ℝ := τ - 1 / ((r : ℝ) - 1)
  have hδ_pos : 0 < δ := sub_pos.2 hγ₀
  have htail := lambdaCay_tail_without_replacement Λ hm hm2 hk hkr τ hγ₀
  have hlog_le : Real.log (2 * (r : ℝ) * ((r : ℝ) - 1)) ≤ (k : ℝ) * δ ^ 2 / 4 := by
    have hmul := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).1 hk_log
    linarith
  have hexp_le : Real.exp (-((k : ℝ) * δ ^ 2) / 4) ≤ 1 / (2 * (r : ℝ) * ((r : ℝ) - 1)) := by
    have h1 : Real.exp (-((k : ℝ) * δ ^ 2) / 4) ≤ Real.exp (-Real.log (2 * (r : ℝ) * ((r : ℝ) - 1))) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
    simpa [one_div] using h1
  have hbad_le : ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) ≤ 1 / (r : ℝ) := by
    calc
      ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ)
          ≤ 2 * ((r : ℝ) - 1) * Real.exp (-((k : ℝ) * δ ^ 2) / 4) := htail
      _ ≤ 2 * ((r : ℝ) - 1) * (1 / (2 * (r : ℝ) * ((r : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / (r : ℝ) := by field_simp [hr_pos.ne', hr1_pos.ne']
  have hcompl_eq : ΩR.filter (fun R => gammaBound Λ R < γ₀) =
      ΩR.filter (fun R => ¬ (τ ≤ lambdaCay R)) := by
    ext R
    simp only [Finset.mem_filter, not_le]
    refine and_congr_right fun _ => ?_
    unfold gammaBound
    rw [hm]
    exact (lt_div_iff₀' hsqrtm_pos).symm
  have hsum_card : (ΩR.filter (fun R => gammaBound Λ R < γ₀)).card +
      (ΩR.filter (fun R => τ ≤ lambdaCay R)).card = ΩR.card := by
    rw [hcompl_eq]
    have hdisj : Disjoint (ΩR.filter (fun R => ¬ (τ ≤ lambdaCay R)))
        (ΩR.filter (fun R => τ ≤ lambdaCay R)) :=
      Finset.disjoint_left.2 fun R h1 h2 => (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have hunion : ΩR.filter (fun R => ¬ (τ ≤ lambdaCay R)) ∪
        ΩR.filter (fun R => τ ≤ lambdaCay R) = ΩR := by
      ext R
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hΩR_pos : 0 < ΩR.card := by
    let NZ := {x : ZMod r // x ≠ 0}
    have hNZ_card : Fintype.card NZ = r - 1 := card_zmod_nonzero r
    let e : Fin (Fintype.card NZ) ≃ NZ := (Fintype.equivFin NZ).symm
    have hkNZ : k ≤ Fintype.card NZ := by rw [hNZ_card]; exact hkr
    refine Finset.card_pos.2 ⟨fun j => (e ⟨j.val, lt_of_lt_of_le j.2 hkNZ⟩).1, ?_⟩
    simp only [ΩR, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun j => (e ⟨j.val, lt_of_lt_of_le j.2 hkNZ⟩).2⟩
    intro i j hij
    have h' := e.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val h')
  have hΩR_ne : (ΩR.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hΩR_pos.ne'
  have hsum_prob :
      ((ΩR.filter (fun R => gammaBound Λ R < γ₀)).card : ℝ) / (ΩR.card : ℝ) +
      ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) = 1 := by
    rw [← add_div]
    have hcast : ((ΩR.filter (fun R => gammaBound Λ R < γ₀)).card : ℝ) +
        ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) = (ΩR.card : ℝ) := by
      exact_mod_cast hsum_card
    rw [hcast, div_self hΩR_ne]
  linarith

end
end QuotientRhoMixing
