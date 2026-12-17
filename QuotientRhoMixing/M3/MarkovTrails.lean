/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Operators
public import QuotientRhoMixing.M1.OrbL2
public import QuotientRhoMixing.M1_QuotientSpectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct-Addend Kernel Bounds (Lemma 4.0), Uniform `L²(μ_orb)` Bilinear Bounds (Lemma 4.1), and Markov Trail Marginals

Provides the shared analytical and probabilistic backbone for Milestone M3 (Theorem 7) and M4:
1. Orbit-count identities and `epsBound ≥ 0`.
2. Lemma 4.0: deterministic distinct-addend upper bounds on `P(u, v)`, `P^ℓ(u, v)`, `P(u, [0])`,
   `∑_u P(u, [0])`, and `P(u, u)`.
3. Lemma 4.1: uniform-in-`t` `L²(μ_orb)` control for `ν_t`, `π`, and `νBar`, plus the `β ∈ {0, 1/2, 1}`
   bilinear inequalities and `‖ν‖_{L²(μ_orb)} ≤ (m/r)√(1 + ε²)`.
4. Exact 1-time and 2-time marginals for `markovTrailProb Λ P`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Orbit Cardinality Identities and Basic Nonnegativity -/

lemma card_orb_pos {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    0 < Fintype.card (Orb r Λ) :=
  Fintype.card_pos_iff.2 ⟨orbMk Λ 0⟩

lemma card_orb_mul_m {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) :
    (Fintype.card (Orb r Λ) : ℝ) * (m : ℝ) = (r : ℝ) + (m : ℝ) - 1 := by
  have h := card_orb_eq Λ
  have hpos : 1 ≤ Fintype.card (Orb r Λ) := card_orb_pos Λ
  rw [hm] at h
  have hcast : ((Fintype.card (Orb r Λ) - 1 : ℕ) : ℝ) * (m : ℝ) + 1 = (r : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hpos, Nat.cast_one] at hcast
  linarith

lemma card_orb_add_one_mul_m {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) :
    ((Fintype.card (Orb r Λ) : ℝ) + 1) * (m : ℝ) =
      (1 + (2 * (m : ℝ) - 1) / (r : ℝ)) * (r : ℝ) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out)
  have hmul := card_orb_mul_m Λ hm
  field_simp [hr]
  linarith

lemma inv_card_orb_mul_factor {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) :
    (1 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ)) = (m : ℝ) / (r : ℝ) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out)
  have hN : (Fintype.card (Orb r Λ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_orb_pos Λ).ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmul := card_orb_mul_m Λ hm
  field_simp [hr, hN, hm0]
  linarith

lemma epsBound_nonneg {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1) :
    0 ≤ epsBound Λ R := by
  unfold epsBound
  have hγ0 : 0 ≤ gammaBound Λ R := gammaBound_nonneg Λ R
  have hden : 0 < 1 - gammaBound Λ R := by linarith
  have hm_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) := by
    rw [hm]
    positivity
  have hsub : 0 ≤ 1 - 1 / (Fintype.card Λ : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos, hm]
    exact_mod_cast (by omega : 1 ≤ m)
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ0) hden.le

/-! ### Part 2: Lemma 4.0 — Deterministic Distinct-Addend Kernel Bounds -/

lemma quotKernel_le_m_div_k {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (hR_inj : Function.Injective R) (u v : Orb r Λ) :
    quotKernel Λ rep R u v ≤ (m : ℝ) / (k : ℝ) := by
  unfold quotKernel
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  refine div_le_div_of_nonneg_right ?_ hk_pos.le
  have hcard :
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card ≤ m := by
    calc
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card
        ≤ (Finset.univ.filter (fun y : ZMod r => orbMk Λ y = v)).card := by
            refine Finset.card_le_card_of_injOn (fun j => rep u + R j) ?_ ?_
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ heq
              exact hR_inj (add_left_cancel heq)
      _ ≤ Fintype.card Λ := card_orbit_le Λ v
      _ = m := hm
  exact_mod_cast hcard

lemma quotKernel_pow_le_m_div_k {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (hR_inj : Function.Injective R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u v : Orb r Λ) :
    (quotKernel Λ rep R ^ ℓ) u v ≤ (m : ℝ) / (k : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [pow_succ, Matrix.mul_apply]
  have hnonneg : ∀ w, 0 ≤ (quotKernel Λ rep R ^ d) u w := fun w =>
    matrix_pow_nonneg (quotKernel_nonneg Λ rep R) d u w
  have hrow : ∑ w : Orb r Λ, (quotKernel Λ rep R ^ d) u w = 1 :=
    matrix_pow_row_sum (quotKernel_row_sum Λ rep hk R) d u
  calc
    ∑ w : Orb r Λ, (quotKernel Λ rep R ^ d) u w * quotKernel Λ rep R w v
      ≤ ∑ w : Orb r Λ, (quotKernel Λ rep R ^ d) u w * ((m : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (quotKernel_le_m_div_k Λ hm rep hk R hR_inj w v) (hnonneg w)
    _ = (∑ w : Orb r Λ, (quotKernel Λ rep R ^ d) u w) * ((m : ℝ) / (k : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
    _ = (m : ℝ) / (k : ℝ) := by rw [hrow, one_mul]

lemma quotKernel_zero_col_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (hR_inj : Function.Injective R) (u : Orb r Λ) :
    quotKernel Λ rep R u (orbMk Λ 0) ≤ 1 / (k : ℝ) := by
  unfold quotKernel
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  refine div_le_div_of_nonneg_right ?_ hk_pos.le
  have hcard :
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card ≤ 1 := by
    calc
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card
        ≤ (Finset.univ.filter (fun y : ZMod r => orbMk Λ y = orbMk Λ 0)).card := by
            refine Finset.card_le_card_of_injOn (fun j => rep u + R j) ?_ ?_
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ heq
              exact hR_inj (add_left_cancel heq)
      _ = 1 := card_orbit_zero Λ
  exact_mod_cast hcard

lemma quotKernel_zero_col_sum_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r) :
    ∑ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) ≤ 1 := by
  unfold quotKernel
  rw [← Finset.sum_div]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  rw [div_le_one hk_pos]
  have hsum_nat :
      ∑ u : Orb r Λ, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card ≤ k := by
    calc
      ∑ u : Orb r Λ, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card
        = ∑ u : Orb r Λ, ∑ j : Fin k, if orbMk Λ (rep u + R j) = orbMk Λ 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ = ∑ j : Fin k, ∑ u : Orb r Λ, if orbMk Λ (rep u + R j) = orbMk Λ 0 then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin k, (Finset.univ.filter (fun u : Orb r Λ => rep u = -R j)).card := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : orbMk Λ (rep u + R j) = orbMk Λ 0 ↔ rep u = -R j := by
              rw [orbMk_eq_zero_iff, add_eq_zero_iff_eq_neg]
            simp [hiff]
      _ ≤ ∑ _j : Fin k, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            exact rep_injective Λ hrep (hu₁.trans hu₂.symm)
      _ = k := by simp
  exact_mod_cast hsum_nat

lemma quotKernel_diag_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0)
    (u : Orb r Λ) :
    quotKernel Λ rep R u u ≤ ((m : ℝ) - 1) / (k : ℝ) := by
  unfold quotKernel
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  refine div_le_div_of_nonneg_right ?_ hk_pos.le
  have hcard :
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = u)).card ≤ m - 1 := by
    by_cases hu : u = orbMk Λ 0
    · subst hu
      have hempty :
          Finset.univ.filter (fun j : Fin k => orbMk Λ (rep (orbMk Λ 0) + R j) = orbMk Λ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        rw [rep_zero_eq_zero Λ hrep, zero_add, orbMk_eq_zero_iff]
        exact hR_nz j
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub :
          (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = u)).card ≤
            ((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u)).erase (rep u)).card := by
        refine Finset.card_le_card_of_injOn (fun j => rep u + R j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase] at hj ⊢
          refine ⟨?_, hj⟩
          intro heq
          apply hR_nz j
          have h0 : rep u + R j = rep u + 0 := by simpa using heq
          exact add_left_cancel h0
        · intro j₁ _ j₂ _ heq
          exact hR_inj (add_left_cancel heq)
      have hmem : rep u ∈ Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u) := by
        simp [hrep u]
      rw [Finset.card_erase_of_mem hmem, card_orbit_ne_zero Λ hu, hm] at hsub
      exact hsub
  have hm1 : 1 ≤ m := by omega
  have hcast : ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = u)).card : ℝ) ≤
      ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rwa [Nat.cast_sub hm1, Nat.cast_one] at hcast

/-! ### Part 3: Lemma 4.1 — Uniform-in-`t` `L²(μ_orb)` Control and Bilinear Bounds -/

lemma vecMul_pow_add {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (μ : ι → ℝ) (t s : ℕ) (v : ι) :
    ∑ u : ι, (P ^ t).vecMul μ u * (P ^ s) u v = (P ^ (t + s)).vecMul μ v := by
  calc
    ∑ u : ι, (P ^ t).vecMul μ u * (P ^ s) u v
      = (P ^ s).vecMul ((P ^ t).vecMul μ) v := by
          simp [Matrix.vecMul, dotProduct]
    _ = ((P ^ t) * (P ^ s)).vecMul μ v := by
          rw [Matrix.vecMul_vecMul]
    _ = (P ^ (t + s)).vecMul μ v := by
          rw [pow_add]

lemma bilinear_div_muOrb_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {ν₁ ν₂ : Orb r Λ → ℝ} {ε : ℝ}
    (hsum₁ : ∑ u : Orb r Λ, ν₁ u = 1) (hsum₂ : ∑ u : Orb r Λ, ν₂ u = 1)
    (hdef₁ : ∑ u : Orb r Λ, muOrb Λ u * (ν₁ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2)
    (hdef₂ : ∑ u : Orb r Λ, muOrb Λ u * (ν₂ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2) :
    ∑ u : Orb r Λ, ν₁ u * ν₂ u / muOrb Λ u ≤ 1 + ε ^ 2 := by
  let h₁ : Orb r Λ → ℝ := fun u => ν₁ u / muOrb Λ u - 1
  let h₂ : Orb r Λ → ℝ := fun u => ν₂ u / muOrb Λ u - 1
  have hh₁_sum : ∑ u : Orb r Λ, muOrb Λ u * h₁ u = 0 := by
    have hc : ∑ u : Orb r Λ, muOrb Λ u * h₁ u = ∑ u : Orb r Λ, (ν₁ u - muOrb Λ u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
      simp only [h₁]
      field_simp [hmu]
    rw [hc, Finset.sum_sub_distrib, hsum₁, sum_muOrb_eq_one, sub_self]
  have hh₂_sum : ∑ u : Orb r Λ, muOrb Λ u * h₂ u = 0 := by
    have hc : ∑ u : Orb r Λ, muOrb Λ u * h₂ u = ∑ u : Orb r Λ, (ν₂ u - muOrb Λ u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
      simp only [h₂]
      field_simp [hmu]
    rw [hc, Finset.sum_sub_distrib, hsum₂, sum_muOrb_eq_one, sub_self]
  have hexpand :
      ∑ u : Orb r Λ, ν₁ u * ν₂ u / muOrb Λ u =
        1 + ∑ u : Orb r Λ, muOrb Λ u * h₁ u * h₂ u := by
    have hpt : ∀ u : Orb r Λ,
        ν₁ u * ν₂ u / muOrb Λ u =
          muOrb Λ u + muOrb Λ u * h₁ u + muOrb Λ u * h₂ u + muOrb Λ u * h₁ u * h₂ u := by
      intro u
      have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
      simp only [h₁, h₂]
      field_simp [hmu]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, sum_muOrb_eq_one, hh₁_sum, hh₂_sum, add_zero]
  rw [hexpand]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orb r Λ))
    (fun u => Real.sqrt (muOrb Λ u) * h₁ u) (fun u => Real.sqrt (muOrb Λ u) * h₂ u)
  have hlhs_cs :
      ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * h₁ u) * (Real.sqrt (muOrb Λ u) * h₂ u) =
        ∑ u : Orb r Λ, muOrb Λ u * h₁ u * h₂ u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      (Real.sqrt (muOrb Λ u) * h₁ u) * (Real.sqrt (muOrb Λ u) * h₂ u)
        = (Real.sqrt (muOrb Λ u) * Real.sqrt (muOrb Λ u)) * h₁ u * h₂ u := by ring
      _ = muOrb Λ u * h₁ u * h₂ u := by rw [Real.mul_self_sqrt (muOrb_pos Λ u).le]
  have hsq₁ : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * h₁ u) ^ 2 =
      ∑ u : Orb r Λ, muOrb Λ u * h₁ u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le]
  have hsq₂ : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * h₂ u) ^ 2 =
      ∑ u : Orb r Λ, muOrb Λ u * h₂ u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le]
  rw [hlhs_cs, hsq₁, hsq₂] at hcs
  have hnn₁ : 0 ≤ ∑ u : Orb r Λ, muOrb Λ u * h₁ u ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
  have hprod : (∑ u : Orb r Λ, muOrb Λ u * h₁ u * h₂ u) ^ 2 ≤ (ε ^ 2) ^ 2 := by
    calc
      (∑ u : Orb r Λ, muOrb Λ u * h₁ u * h₂ u) ^ 2
        ≤ (∑ u : Orb r Λ, muOrb Λ u * h₁ u ^ 2) * (∑ u : Orb r Λ, muOrb Λ u * h₂ u ^ 2) := hcs
      _ ≤ ε ^ 2 * ε ^ 2 := mul_le_mul hdef₁ hdef₂
            (Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _))
            (sq_nonneg ε)
      _ = (ε ^ 2) ^ 2 := (sq _).symm
  have hbound : ∑ u : Orb r Λ, muOrb Λ u * h₁ u * h₂ u ≤ ε ^ 2 := by
    nlinarith [sq_nonneg ε]
  linarith

lemma bilinear_div_sqrt_muOrb_le {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) {ν₁ ν₂ : Orb r Λ → ℝ} {ε : ℝ}
    (hnn₁ : ∀ u, 0 ≤ ν₁ u) (hnn₂ : ∀ u, 0 ≤ ν₂ u)
    (hsum₁ : ∑ u : Orb r Λ, ν₁ u = 1) (hsum₂ : ∑ u : Orb r Λ, ν₂ u = 1)
    (hdef₁ : ∑ u : Orb r Λ, muOrb Λ u * (ν₁ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2)
    (hdef₂ : ∑ u : Orb r Λ, muOrb Λ u * (ν₂ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2) :
    ∑ u : Orb r Λ, ν₁ u * ν₂ u / Real.sqrt (muOrb Λ u) ≤
      Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) := by
  have hbil := bilinear_div_muOrb_le Λ hsum₁ hsum₂ hdef₁ hdef₂
  calc
    ∑ u : Orb r Λ, ν₁ u * ν₂ u / Real.sqrt (muOrb Λ u)
      = ∑ u : Orb r Λ, Real.sqrt (muOrb Λ u) * (ν₁ u * ν₂ u / muOrb Λ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
          have hs : 0 < Real.sqrt (muOrb Λ u) := Real.sqrt_pos.2 hmu
          rw [← mul_div_assoc]
          field_simp [hs.ne', hmu.ne']
          rw [Real.sq_sqrt hmu.le]
    _ ≤ ∑ u : Orb r Λ, Real.sqrt ((m : ℝ) / (r : ℝ)) * (ν₁ u * ν₂ u / muOrb Λ u) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hle : Real.sqrt (muOrb Λ u) ≤ Real.sqrt ((m : ℝ) / (r : ℝ)) := by
            apply Real.sqrt_le_sqrt
            simpa [hm] using muOrb_le Λ u
          exact mul_le_mul_of_nonneg_right hle
            (div_nonneg (mul_nonneg (hnn₁ u) (hnn₂ u)) (muOrb_pos Λ u).le)
    _ = Real.sqrt ((m : ℝ) / (r : ℝ)) * ∑ u : Orb r Λ, ν₁ u * ν₂ u / muOrb Λ u :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) :=
          mul_le_mul_of_nonneg_left hbil (Real.sqrt_nonneg _)

lemma bilinear_le {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) {ν₁ ν₂ : Orb r Λ → ℝ} {ε : ℝ}
    (hnn₁ : ∀ u, 0 ≤ ν₁ u) (hnn₂ : ∀ u, 0 ≤ ν₂ u)
    (hsum₁ : ∑ u : Orb r Λ, ν₁ u = 1) (hsum₂ : ∑ u : Orb r Λ, ν₂ u = 1)
    (hdef₁ : ∑ u : Orb r Λ, muOrb Λ u * (ν₁ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2)
    (hdef₂ : ∑ u : Orb r Λ, muOrb Λ u * (ν₂ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2) :
    ∑ u : Orb r Λ, ν₁ u * ν₂ u ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) := by
  have hbil := bilinear_div_muOrb_le Λ hsum₁ hsum₂ hdef₁ hdef₂
  have hmr : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  calc
    ∑ u : Orb r Λ, ν₁ u * ν₂ u
      = ∑ u : Orb r Λ, muOrb Λ u * (ν₁ u * ν₂ u / muOrb Λ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_div_cancel₀ _ (muOrb_pos Λ u).ne']
    _ ≤ ∑ u : Orb r Λ, ((m : ℝ) / (r : ℝ)) * (ν₁ u * ν₂ u / muOrb Λ u) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hle : muOrb Λ u ≤ (m : ℝ) / (r : ℝ) := by simpa [hm] using muOrb_le Λ u
          exact mul_le_mul_of_nonneg_right hle
            (div_nonneg (mul_nonneg (hnn₁ u) (hnn₂ u)) (muOrb_pos Λ u).le)
    _ = ((m : ℝ) / (r : ℝ)) * ∑ u : Orb r Λ, ν₁ u * ν₂ u / muOrb Λ u :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) := mul_le_mul_of_nonneg_left hbil hmr

lemma orbNorm_dist_le {r m : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) {ν : Orb r Λ → ℝ} {ε : ℝ}
    (hnn : ∀ u, 0 ≤ ν u) (hsum : ∑ u : Orb r Λ, ν u = 1)
    (hdef : ∑ u : Orb r Λ, muOrb Λ u * (ν u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2) :
    orbNorm Λ (fun u => (ν u : ℂ)) ≤ ((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2) := by
  rw [orbNorm, orbNormSq_ofReal]
  have hmr : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  have hsq_le : ∑ u : Orb r Λ, muOrb Λ u * (ν u) ^ 2 ≤ ((m : ℝ) / (r : ℝ)) ^ 2 * (1 + ε ^ 2) := by
    have hbil := bilinear_le Λ hm hnn hnn hsum hsum hdef hdef
    calc
      ∑ u : Orb r Λ, muOrb Λ u * (ν u) ^ 2
        ≤ ∑ u : Orb r Λ, ((m : ℝ) / (r : ℝ)) * (ν u * ν u) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle : muOrb Λ u ≤ (m : ℝ) / (r : ℝ) := by simpa [hm] using muOrb_le Λ u
            rw [sq]
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg (hnn u) (hnn u))
      _ = ((m : ℝ) / (r : ℝ)) * ∑ u : Orb r Λ, ν u * ν u := (Finset.mul_sum _ _ _).symm
      _ ≤ ((m : ℝ) / (r : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hbil hmr
      _ = ((m : ℝ) / (r : ℝ)) ^ 2 * (1 + ε ^ 2) := by ring
  calc
    Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (ν u) ^ 2)
      ≤ Real.sqrt (((m : ℝ) / (r : ℝ)) ^ 2 * (1 + ε ^ 2)) := Real.sqrt_le_sqrt hsq_le
    _ = ((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmr]

lemma nu_t_defect_sq_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1) (t : ℕ) :
    let P := quotKernel Λ rep R
    let νt := (P ^ t).vecMul (muOrb Λ)
    ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2 ≤ (epsBound Λ R) ^ 2 := by
  intro P νt
  have huniq := (universal_section_quotient_contraction Λ hm hm2 rep hrep hk R).2.2.1 hγ
  obtain ⟨π, hπ, _⟩ := huniq.2
  have hmix := (quotient_mixing_and_stationary_chi2 Λ hm hm2 rep hrep hk R hγ π hπ).2.2.2.2 t
  have hnn : 0 ≤ ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
  have hε0 : 0 ≤ epsBound Λ R := epsBound_nonneg Λ hm hm2 R hγ
  calc
    ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2
      = (Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
    _ ≤ (epsBound Λ R) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2)]

lemma pi_defect_sq_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    {π : Orb r Λ → ℝ} (hπ : isStationary (quotKernel Λ rep R) π) :
    ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2 ≤ (epsBound Λ R) ^ 2 := by
  have hmix := (quotient_mixing_and_stationary_chi2 Λ hm hm2 rep hrep hk R hγ π hπ).2.2.2.1.1
  have hnn : 0 ≤ ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
  have hε0 : 0 ≤ epsBound Λ R := epsBound_nonneg Λ hm hm2 R hγ
  calc
    ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2
      = (Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
    _ ≤ (epsBound Λ R) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2)]

lemma nuBar_defect_sq_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1) {L : ℕ} (hL : 1 ≤ L) :
    let P := quotKernel Λ rep R
    ∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2 ≤ (epsBound Λ R) ^ 2 := by
  intro P
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  let h : Fin L → Orb r Λ → ℂ := fun t u =>
    (((P ^ t.val).vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)
  let hbar : Orb r Λ → ℂ := fun u => ((nuBar Λ P L u / muOrb Λ u - 1 : ℝ) : ℂ)
  have hbar_eq : hbar = (((1 / (L : ℝ) : ℝ) : ℂ)) • (fun u => ∑ t : Fin L, h t u) := by
    ext u
    simp only [hbar, h, nuBar, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul]
    congr 1
    have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hmu, hL_ne]
  have hnorm_hbar : orbNorm Λ hbar ≤ epsBound Λ R := by
    rw [hbar_eq, orbNorm_smul]
    have hnorm_c : ‖(((1 / (L : ℝ) : ℝ) : ℂ))‖ = 1 / (L : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)]
    rw [hnorm_c]
    have htri := orbNorm_sum_le Λ (Finset.univ : Finset (Fin L)) h
    have hterm : ∀ t : Fin L, orbNorm Λ (h t) ≤ epsBound Λ R := by
      intro t
      rw [orbNorm, orbNormSq_ofReal]
      have hsq := nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t.val
      calc
        Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * ((P ^ t.val).vecMul (muOrb Λ) u / muOrb Λ u - 1) ^ 2)
          ≤ Real.sqrt ((epsBound Λ R) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = epsBound Λ R := Real.sqrt_sq (epsBound_nonneg Λ hm hm2 R hγ)
    calc
      (1 / (L : ℝ)) * orbNorm Λ (fun u => ∑ t : Fin L, h t u)
        ≤ (1 / (L : ℝ)) * ∑ t : Fin L, orbNorm Λ (h t) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg zero_le_one hL_pos.le)
      _ ≤ (1 / (L : ℝ)) * ∑ _t : Fin L, epsBound Λ R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hterm t)
              (div_nonneg zero_le_one hL_pos.le)
      _ = epsBound Λ R := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hL_pos.ne']
  have hnn : 0 ≤ ∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
  have hε0 : 0 ≤ epsBound Λ R := epsBound_nonneg Λ hm hm2 R hγ
  rw [orbNorm, orbNormSq_ofReal] at hnorm_hbar
  calc
    ∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2
      = (Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
    _ ≤ (epsBound Λ R) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2)]

/-! ### Part 4: Exact Marginals of `markovTrailProb` -/

lemma markovTrailProb_nonneg {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {P : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hP : ∀ u v, 0 ≤ P u v)
    {L : ℕ} (y : Fin L → Orb r Λ) :
    0 ≤ markovTrailProb Λ P y := by
  unfold markovTrailProb
  split_ifs with hL
  · exact mul_nonneg (muOrb_pos Λ _).le (Finset.prod_nonneg fun _ _ => hP _ _)
  · exact zero_le_one

private def finSnocEquiv (α : Type*) (L : ℕ) : (Fin L → α) × α ≃ (Fin (L + 1) → α) where
  toFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  invFun y := (Fin.init y, y (Fin.last L))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv y := by
    ext ⟨i, hi⟩
    dsimp only
    by_cases h : i < L
    · have hcast : (⟨i, hi⟩ : Fin (L + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
      rfl
    · have hlast : (⟨i, hi⟩ : Fin (L + 1)) = Fin.last L := by
        ext
        dsimp only [Fin.last]
        omega
      rw [hlast, Fin.snoc_last]

lemma sum_fin_succ_eq_sum_snoc {α : Type*} [Fintype α] (L : ℕ) (f : (Fin (L + 1) → α) → ℝ) :
    ∑ y : Fin (L + 1) → α, f y = ∑ y' : Fin L → α, ∑ z : α, f (Fin.snoc (α := fun _ => α) y' z) := by
  rw [← Equiv.sum_comp (finSnocEquiv α L) f, Fintype.sum_prod_type]
  rfl

lemma markovTrailProb_snoc {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (P : Matrix (Orb r Λ) (Orb r Λ) ℝ) {L : ℕ}
    (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ) :
    markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) =
      markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) z := by
  unfold markovTrailProb
  have hL0 : 0 < L + 1 := Nat.succ_pos L
  have hL1 : 0 < L + 2 := Nat.succ_pos (L + 1)
  simp only [hL0, hL1, ↓reduceDIte]
  have h0 : Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨0, hL1⟩ = y' ⟨0, hL0⟩ := by
    have hcast : (⟨0, hL1⟩ : Fin (L + 2)) = Fin.castSucc ⟨0, hL0⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  rw [h0, mul_assoc]
  congr 1
  have hprod :
      (∏ t : Fin (L + 1),
          P (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨t.val, by omega⟩)
            (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨t.val + 1, by omega⟩)) =
        (∏ t : Fin L,
          P (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨(Fin.castSucc t).val, by omega⟩)
            (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨(Fin.castSucc t).val + 1, by omega⟩)) *
          P (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨(Fin.last L).val, by omega⟩)
            (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨(Fin.last L).val + 1, by omega⟩) :=
    Fin.prod_univ_castSucc (fun t : Fin (L + 1) =>
      P (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨t.val, by omega⟩)
        (Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨t.val + 1, by omega⟩))
  refine hprod.trans ?_
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hc1 : (⟨(Fin.castSucc t).val, by omega⟩ : Fin (L + 2)) =
        Fin.castSucc ⟨t.val, by omega⟩ := rfl
    have hc2 : (⟨(Fin.castSucc t).val + 1, by omega⟩ : Fin (L + 2)) =
        Fin.castSucc ⟨t.val + 1, by omega⟩ := rfl
    rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have hc1 : (⟨(Fin.last L).val, by omega⟩ : Fin (L + 2)) =
        Fin.castSucc ⟨L, by omega⟩ := rfl
    have hc2 : (⟨(Fin.last L).val + 1, by omega⟩ : Fin (L + 2)) =
        Fin.last (L + 1) := by
      ext
      simp [Fin.last]
    rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_last]

lemma sum_markovTrailProb_eq_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {P : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, P u v = 1) :
    ∀ L : ℕ, ∑ y : Fin L → Orb r Λ, markovTrailProb Λ P y = 1
  | 0 => by
      simp [markovTrailProb]
  | 1 => by
      let e : (Fin 1 → Orb r Λ) ≃ Orb r Λ := Equiv.funUnique (Fin 1) (Orb r Λ)
      rw [← Equiv.sum_comp e.symm]
      simp [markovTrailProb, e, sum_muOrb_eq_one]
  | L + 2 => by
      rw [sum_fin_succ_eq_sum_snoc]
      calc
        ∑ y' : Fin (L + 1) → Orb r Λ, ∑ z : Orb r Λ,
            markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z)
          = ∑ y' : Fin (L + 1) → Orb r Λ,
              markovTrailProb Λ P y' * ∑ z : Orb r Λ, P (y' ⟨L, by omega⟩) z := by
                refine Finset.sum_congr rfl fun y' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => markovTrailProb_snoc Λ P y' z
        _ = ∑ y' : Fin (L + 1) → Orb r Λ, markovTrailProb Λ P y' := by
              refine Finset.sum_congr rfl fun y' _ => by rw [hrow, mul_one]
        _ = 1 := sum_markovTrailProb_eq_one Λ hrow (L + 1)

lemma sum_markovTrailProb_one_time {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {P : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, P u v = 1) :
    ∀ {L : ℕ} (t : Fin L) (u : Orb r Λ),
      (∑ y : Fin L → Orb r Λ, if y t = u then markovTrailProb Λ P y else 0) =
        (P ^ t.val).vecMul (muOrb Λ) u
  | 0, t, _ => Fin.elim0 t
  | 1, t, u => by
      have ht : t = ⟨0, by omega⟩ := Subsingleton.elim _ _
      subst ht
      let e : (Fin 1 → Orb r Λ) ≃ Orb r Λ := Equiv.funUnique (Fin 1) (Orb r Λ)
      rw [← Equiv.sum_comp e.symm]
      simp [markovTrailProb, e]
  | L + 2, t, u => by
      rw [sum_fin_succ_eq_sum_snoc]
      by_cases ht : t.val < L + 1
      · let t' : Fin (L + 1) := ⟨t.val, ht⟩
        have hsnoc : ∀ (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ),
            Fin.snoc (α := fun _ => Orb r Λ) y' z t = y' t' := by
          intro y' z
          have hcast : t = Fin.castSucc t' := by ext; rfl
          rw [hcast, Fin.snoc_castSucc]
        calc
          ∑ y' : Fin (L + 1) → Orb r Λ, ∑ z : Orb r Λ,
              (if Fin.snoc (α := fun _ => Orb r Λ) y' z t = u then
                markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0)
            = ∑ y' : Fin (L + 1) → Orb r Λ,
                (if y' t' = u then markovTrailProb Λ P y' else 0) *
                  ∑ z : Orb r Λ, P (y' ⟨L, by omega⟩) z := by
                    refine Finset.sum_congr rfl fun y' _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [hsnoc y' z, markovTrailProb_snoc Λ P y' z]
                    split_ifs <;> ring
          _ = ∑ y' : Fin (L + 1) → Orb r Λ, if y' t' = u then markovTrailProb Λ P y' else 0 := by
                refine Finset.sum_congr rfl fun y' _ => by rw [hrow, mul_one]
          _ = (P ^ t'.val).vecMul (muOrb Λ) u := sum_markovTrailProb_one_time Λ hrow t' u
          _ = (P ^ t.val).vecMul (muOrb Λ) u := rfl
      · have ht_eq : t = Fin.last (L + 1) := by
          ext
          dsimp only [Fin.last]
          omega
        rw [ht_eq]
        have hstep :
            ∑ y' : Fin (L + 1) → Orb r Λ, ∑ z : Orb r Λ,
                (if Fin.snoc (α := fun _ => Orb r Λ) y' z (Fin.last (L + 1)) = u then
                  markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0) =
              ∑ y' : Fin (L + 1) → Orb r Λ, markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) u := by
          refine Finset.sum_congr rfl fun y' _ => ?_
          simp only [Fin.snoc_last]
          rw [Finset.sum_ite_eq' Finset.univ u]
          simp [markovTrailProb_snoc Λ P y' u]
        rw [hstep]
        have hpart :
            ∑ y' : Fin (L + 1) → Orb r Λ, markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) u =
              ∑ w : Orb r Λ,
                (∑ y' : Fin (L + 1) → Orb r Λ,
                  if y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) * P w u := by
          calc
            ∑ y' : Fin (L + 1) → Orb r Λ, markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) u
              = ∑ y' : Fin (L + 1) → Orb r Λ, ∑ w : Orb r Λ,
                  if y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' * P w u else 0 := by
                    refine Finset.sum_congr rfl fun y' _ => ?_
                    rw [Finset.sum_ite_eq]
                    simp
            _ = ∑ w : Orb r Λ, ∑ y' : Fin (L + 1) → Orb r Λ,
                  if y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' * P w u else 0 :=
                    Finset.sum_comm
            _ = ∑ w : Orb r Λ,
                  (∑ y' : Fin (L + 1) → Orb r Λ,
                    if y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) * P w u := by
                    refine Finset.sum_congr rfl fun w _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring
        rw [hpart]
        have hih : ∀ w : Orb r Λ,
            (∑ y' : Fin (L + 1) → Orb r Λ,
              if y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) =
              (P ^ L).vecMul (muOrb Λ) w :=
          sum_markovTrailProb_one_time Λ hrow ⟨L, by omega⟩
        simp_rw [hih]
        have hv := vecMul_pow_add P (muOrb Λ) L 1 u
        simpa [pow_one, Fin.last] using hv

lemma sum_markovTrailProb_two_time {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {P : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, P u v = 1) :
    ∀ {L : ℕ} (t₁ t₂ : Fin L), t₁ ≤ t₂ → ∀ (u v : Orb r Λ),
      (∑ y : Fin L → Orb r Λ, if y t₁ = u ∧ y t₂ = v then markovTrailProb Λ P y else 0) =
        (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (t₂.val - t₁.val)) u v
  | 0, t₁, _, _, _, _ => Fin.elim0 t₁
  | 1, t₁, t₂, _, u, v => by
      have h1 : t₁ = ⟨0, by omega⟩ := Subsingleton.elim _ _
      have h2 : t₂ = ⟨0, by omega⟩ := Subsingleton.elim _ _
      rw [h1, h2]
      let e : (Fin 1 → Orb r Λ) ≃ Orb r Λ := Equiv.funUnique (Fin 1) (Orb r Λ)
      rw [← Equiv.sum_comp e.symm]
      simp only [markovTrailProb, Nat.lt_add_one, ↓reduceDIte, Nat.sub_self, e,
        Equiv.funUnique_symm_apply, pow_zero, Matrix.vecMul_one, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv
        simp
      · have h0 : ∀ w : Orb r Λ, (if w = u ∧ w = v then muOrb Λ w else 0) = 0 := by
          intro w
          split_ifs with hw
          · exact False.elim (huv (hw.1.symm.trans hw.2))
          · rfl
        simp [h0, huv]
  | L + 2, t₁, t₂, hle, u, v => by
      rw [sum_fin_succ_eq_sum_snoc]
      by_cases ht₂ : t₂.val < L + 1
      · have ht₁ : t₁.val < L + 1 := Nat.lt_of_le_of_lt hle ht₂
        let t₁' : Fin (L + 1) := ⟨t₁.val, ht₁⟩
        let t₂' : Fin (L + 1) := ⟨t₂.val, ht₂⟩
        have hsnoc₁ : ∀ (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ),
            Fin.snoc (α := fun _ => Orb r Λ) y' z t₁ = y' t₁' := by
          intro y' z
          have hc : t₁ = Fin.castSucc t₁' := by ext; rfl
          rw [hc, Fin.snoc_castSucc]
        have hsnoc₂ : ∀ (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ),
            Fin.snoc (α := fun _ => Orb r Λ) y' z t₂ = y' t₂' := by
          intro y' z
          have hc : t₂ = Fin.castSucc t₂' := by ext; rfl
          rw [hc, Fin.snoc_castSucc]
        calc
          ∑ y' : Fin (L + 1) → Orb r Λ, ∑ z : Orb r Λ,
              (if Fin.snoc (α := fun _ => Orb r Λ) y' z t₁ = u ∧
                  Fin.snoc (α := fun _ => Orb r Λ) y' z t₂ = v then
                markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0)
            = ∑ y' : Fin (L + 1) → Orb r Λ,
                (if y' t₁' = u ∧ y' t₂' = v then markovTrailProb Λ P y' else 0) *
                  ∑ z : Orb r Λ, P (y' ⟨L, by omega⟩) z := by
                    refine Finset.sum_congr rfl fun y' _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [hsnoc₁ y' z, hsnoc₂ y' z, markovTrailProb_snoc Λ P y' z]
                    split_ifs <;> ring
          _ = ∑ y' : Fin (L + 1) → Orb r Λ,
                if y' t₁' = u ∧ y' t₂' = v then markovTrailProb Λ P y' else 0 := by
                  refine Finset.sum_congr rfl fun y' _ => by rw [hrow, mul_one]
          _ = (P ^ t₁'.val).vecMul (muOrb Λ) u * (P ^ (t₂'.val - t₁'.val)) u v :=
                sum_markovTrailProb_two_time Λ hrow t₁' t₂' hle u v
          _ = (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (t₂.val - t₁.val)) u v := rfl
      · have ht₂_eq : t₂ = Fin.last (L + 1) := by
          ext
          dsimp only [Fin.last]
          omega
        by_cases ht₁ : t₁.val < L + 1
        · let t₁' : Fin (L + 1) := ⟨t₁.val, ht₁⟩
          have hsnoc₁ : ∀ (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ),
              Fin.snoc (α := fun _ => Orb r Λ) y' z t₁ = y' t₁' := by
            intro y' z
            have hc : t₁ = Fin.castSucc t₁' := by ext; rfl
            rw [hc, Fin.snoc_castSucc]
          have hcollapse :
              ∑ y' : Fin (L + 1) → Orb r Λ, ∑ z : Orb r Λ,
                  (if Fin.snoc (α := fun _ => Orb r Λ) y' z t₁ = u ∧
                      Fin.snoc (α := fun _ => Orb r Λ) y' z t₂ = v then
                    markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0) =
                ∑ y' : Fin (L + 1) → Orb r Λ,
                  if y' t₁' = u then markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) v else 0 := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [ht₂_eq]
            have hite : ∀ z : Orb r Λ,
                (if Fin.snoc (α := fun _ => Orb r Λ) y' z t₁ = u ∧
                    Fin.snoc (α := fun _ => Orb r Λ) y' z (Fin.last (L + 1)) = v then
                  markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0) =
                (if z = v then
                  (if y' t₁' = u then markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) v else 0) else 0) := by
              intro z
              rw [hsnoc₁ y' z, Fin.snoc_last, markovTrailProb_snoc Λ P y' z]
              by_cases hzv : z = v
              · subst hzv; simp
              · simp [hzv]
            simp only [hite, Finset.sum_ite_eq' Finset.univ v, Finset.mem_univ, ↓reduceIte]
          rw [hcollapse]
          have hpart :
              ∑ y' : Fin (L + 1) → Orb r Λ,
                  (if y' t₁' = u then markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) v else 0) =
                ∑ w : Orb r Λ,
                  (∑ y' : Fin (L + 1) → Orb r Λ,
                    if y' t₁' = u ∧ y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) * P w v := by
            calc
              ∑ y' : Fin (L + 1) → Orb r Λ,
                  (if y' t₁' = u then markovTrailProb Λ P y' * P (y' ⟨L, by omega⟩) v else 0)
                = ∑ y' : Fin (L + 1) → Orb r Λ, ∑ w : Orb r Λ,
                    if y' ⟨L, by omega⟩ = w then
                      (if y' t₁' = u then markovTrailProb Λ P y' * P w v else 0) else 0 := by
                      refine Finset.sum_congr rfl fun y' _ => ?_
                      rw [Finset.sum_ite_eq]
                      simp
              _ = ∑ w : Orb r Λ, ∑ y' : Fin (L + 1) → Orb r Λ,
                    if y' t₁' = u ∧ y' ⟨L, by omega⟩ = w then
                      markovTrailProb Λ P y' * P w v else 0 := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y' _ => by
                        by_cases h1 : y' t₁' = u <;> by_cases h2 : y' ⟨L, by omega⟩ = w <;>
                          simp [h1, h2]
              _ = ∑ w : Orb r Λ,
                    (∑ y' : Fin (L + 1) → Orb r Λ,
                      if y' t₁' = u ∧ y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) * P w v := by
                      refine Finset.sum_congr rfl fun w _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring
          rw [hpart]
          have hle' : t₁' ≤ (⟨L, by omega⟩ : Fin (L + 1)) := by
            change t₁.val ≤ L
            omega
          have hih : ∀ w : Orb r Λ,
              (∑ y' : Fin (L + 1) → Orb r Λ,
                if y' t₁' = u ∧ y' ⟨L, by omega⟩ = w then markovTrailProb Λ P y' else 0) =
                (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (L - t₁.val)) u w := fun w =>
            sum_markovTrailProb_two_time Λ hrow t₁' ⟨L, by omega⟩ hle' u w
          simp_rw [hih]
          have hsub : t₂.val - t₁.val = (L - t₁.val) + 1 := by
            rw [ht₂_eq]
            dsimp only [Fin.last]
            omega
          rw [hsub, pow_succ, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        · have ht₁_eq : t₁ = Fin.last (L + 1) := by
            ext
            dsimp only [Fin.last]
            omega
          rw [ht₁_eq, ht₂_eq]
          simp only [Fin.last, Nat.sub_self, pow_zero, Matrix.one_apply]
          by_cases huv : u = v
          · subst huv
            have h1 := sum_markovTrailProb_one_time Λ hrow (Fin.last (L + 1)) u
            rw [sum_fin_succ_eq_sum_snoc] at h1
            simpa [Fin.last] using h1
          · have hzero : ∀ (y' : Fin (L + 1) → Orb r Λ) (z : Orb r Λ),
                (if Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨L + 1, by omega⟩ = u ∧
                    Fin.snoc (α := fun _ => Orb r Λ) y' z ⟨L + 1, by omega⟩ = v then
                  markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' z) else 0) = 0 := by
              intro y' z
              split_ifs with h
              · exact False.elim (huv (h.1.symm.trans h.2))
              · rfl
            simp [hzero, huv]

lemma sum_markovTrailProb_eq_diag {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {P : Matrix (Orb r Λ) (Orb r Λ) ℝ} (hrow : ∀ u, ∑ v, P u v = 1)
    {L : ℕ} {t₁ t₂ : Fin L} (ht : t₁ ≤ t₂) :
    (∑ y : Fin L → Orb r Λ, if y t₁ = y t₂ then markovTrailProb Λ P y else 0) =
      ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (t₂.val - t₁.val)) u u := by
  calc
    (∑ y : Fin L → Orb r Λ, if y t₁ = y t₂ then markovTrailProb Λ P y else 0)
      = ∑ y : Fin L → Orb r Λ, ∑ u : Orb r Λ,
          if y t₁ = u ∧ y t₂ = u then markovTrailProb Λ P y else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hite : ∀ u : Orb r Λ,
                (if y t₁ = u ∧ y t₂ = u then markovTrailProb Λ P y else 0) =
                (if y t₁ = u then (if y t₁ = y t₂ then markovTrailProb Λ P y else 0) else 0) := by
              intro u
              by_cases h1 : y t₁ = u
              · subst h1; simp [eq_comm]
              · simp [h1]
            simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ u : Orb r Λ, ∑ y : Fin L → Orb r Λ,
          if y t₁ = u ∧ y t₂ = u then markovTrailProb Λ P y else 0 := Finset.sum_comm
    _ = ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (t₂.val - t₁.val)) u u := by
          refine Finset.sum_congr rfl fun u _ =>
            sum_markovTrailProb_two_time Λ hrow t₁ t₂ ht u u

end
end QuotientRhoMixing
