/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Operators
public import QuotientRhoMixing.M1.OrbL2
public import QuotientRhoMixing.M3.MarkovTrails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Schmidt Trace Bounds, Self-Collision (`etaUB`), and `B`-Truncation (`etaH`)

Proves Parts 1, 2, and 3 of Theorem 7 (`trail_survival_truncation_and_bonferroni`):
1. Hilbert–Schmidt norm bound `‖T‖_HS² ≤ α_r r / k - 1`, `|tr(T^s)| ≤ γ^(s-2) α_r r / k`, and
   `tr(P^s) ≤ 1 + γ^(s-2) α_r r / k` for all `s ≥ 2` (Lemma 4.2(1)–(2)).
2. Trail self-collision bound `Pr[¬ Injective Y] ≤ etaUB r m k L γ ε` (Lemma 4.2(3)).
3. Heavy-set `B`-truncation bound `Pr[∃ t, B μ_orb(Y_t) < nuBar(Y_t)] ≤ etaH L ε B ≤ δ_h` (Lemma 4.3).
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Hilbert–Schmidt Norm and Trace Bounds (Lemma 4.2(1)–(2)) -/

private def simMat {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) : Matrix (Orb r Λ) (Orb r Λ) ℝ :=
  fun u v => Real.sqrt (muOrb Λ u / muOrb Λ v) * M u v

private lemma simMat_mul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (A B : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    simMat Λ (A * B) = simMat Λ A * simMat Λ B := by
  ext u v
  simp only [simMat, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmu_u : 0 < muOrb Λ u := muOrb_pos Λ u
  have hmu_w : 0 < muOrb Λ w := muOrb_pos Λ w
  have hmu_v : 0 < muOrb Λ v := muOrb_pos Λ v
  have hprod : Real.sqrt (muOrb Λ u / muOrb Λ w) * Real.sqrt (muOrb Λ w / muOrb Λ v) =
      Real.sqrt (muOrb Λ u / muOrb Λ v) := by
    rw [← Real.sqrt_mul (div_nonneg hmu_u.le hmu_w.le)]
    congr 1
    field_simp [hmu_w.ne', hmu_v.ne']
  calc
    Real.sqrt (muOrb Λ u / muOrb Λ v) * (A u w * B w v)
      = (Real.sqrt (muOrb Λ u / muOrb Λ w) * Real.sqrt (muOrb Λ w / muOrb Λ v)) *
          (A u w * B w v) := by rw [hprod]
    _ = Real.sqrt (muOrb Λ u / muOrb Λ w) * A u w *
          (Real.sqrt (muOrb Λ w / muOrb Λ v) * B w v) := by ring

private lemma simMat_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    simMat Λ (1 : Matrix (Orb r Λ) (Orb r Λ) ℝ) = 1 := by
  ext u v
  simp only [simMat, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp [(muOrb_pos Λ u).ne']
  · simp [huv]

private lemma simMat_pow {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    ∀ n : ℕ, simMat Λ (M ^ n) = (simMat Λ M) ^ n
  | 0 => by simp [simMat_one]
  | n + 1 => by rw [pow_succ, pow_succ, simMat_mul, simMat_pow Λ M n]

private lemma trace_simMat {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    Matrix.trace (simMat Λ M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, simMat]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [div_self (muOrb_pos Λ u).ne', Real.sqrt_one, one_mul]

private lemma frobSq_simMat {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    ∑ u : Orb r Λ, ∑ v : Orb r Λ, (simMat Λ M u v) ^ 2 =
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (M u v) ^ 2 := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [simMat, mul_pow]
  rw [Real.sq_sqrt (div_nonneg (muOrb_pos Λ u).le (muOrb_pos Λ v).le)]

lemma hs_norm_sq_P_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) :
    let P := quotKernel Λ rep R
    let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2 ≤
      αr * (r : ℝ) / (k : ℝ) := by
  intro P αr
  have hsplit :
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2 =
        (∑ u : Orb r Λ, ∑ v ∈ Finset.univ.erase (orbMk Λ 0),
          (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2) +
        ∑ u : Orb r Λ, (muOrb Λ u / muOrb Λ (orbMk Λ 0)) * (P u (orbMk Λ 0)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ
      (fun v => (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2) (Finset.mem_univ (orbMk Λ 0))).symm
  rw [hsplit]
  have hpart1 :
      ∑ u : Orb r Λ, ∑ v ∈ Finset.univ.erase (orbMk Λ 0),
        (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2 ≤
        (Fintype.card (Orb r Λ) : ℝ) * ((m : ℝ) / (k : ℝ)) := by
    have hrow_le : ∀ u : Orb r Λ,
        ∑ v ∈ Finset.univ.erase (orbMk Λ 0), (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2 ≤
          (m : ℝ) / (k : ℝ) := by
      intro u
      calc
        ∑ v ∈ Finset.univ.erase (orbMk Λ 0), (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2
          ≤ ∑ v ∈ Finset.univ.erase (orbMk Λ 0), ((m : ℝ) / (k : ℝ)) * P u v := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hv0 : v ≠ orbMk Λ 0 := Finset.ne_of_mem_erase hv
              have hratio : muOrb Λ u / muOrb Λ v ≤ 1 := by
                rw [div_le_one (muOrb_pos Λ v), muOrb_ne_zero Λ hv0]
                exact muOrb_le Λ u
              have hPnn : 0 ≤ P u v := quotKernel_nonneg Λ rep R u v
              have hPle : P u v ≤ (m : ℝ) / (k : ℝ) := quotKernel_le_m_div_k Λ hm rep hk R hR_inj u v
              calc
                (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2
                  ≤ 1 * (P u v) ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
                _ = P u v * P u v := by ring
                _ ≤ ((m : ℝ) / (k : ℝ)) * P u v := mul_le_mul_of_nonneg_right hPle hPnn
        _ ≤ ∑ v : Orb r Λ, ((m : ℝ) / (k : ℝ)) * P u v := by
              refine Finset.sum_le_univ_sum_of_nonneg fun v =>
                mul_nonneg (by positivity) (quotKernel_nonneg Λ rep R u v)
        _ = ((m : ℝ) / (k : ℝ)) * ∑ v : Orb r Λ, P u v := (Finset.mul_sum _ _ _).symm
        _ = (m : ℝ) / (k : ℝ) := by rw [quotKernel_row_sum Λ rep hk R u, mul_one]
    calc
      ∑ u : Orb r Λ, ∑ v ∈ Finset.univ.erase (orbMk Λ 0),
          (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2
        ≤ ∑ _u : Orb r Λ, ((m : ℝ) / (k : ℝ)) := Finset.sum_le_sum fun u _ => hrow_le u
      _ = (Fintype.card (Orb r Λ) : ℝ) * ((m : ℝ) / (k : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpart2 :
      ∑ u : Orb r Λ, (muOrb Λ u / muOrb Λ (orbMk Λ 0)) * (P u (orbMk Λ 0)) ^ 2 ≤
        (m : ℝ) / (k : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.Prime.pos Fact.out)
    calc
      ∑ u : Orb r Λ, (muOrb Λ u / muOrb Λ (orbMk Λ 0)) * (P u (orbMk Λ 0)) ^ 2
        ≤ ∑ u : Orb r Λ, ((m : ℝ) / (k : ℝ)) * P u (orbMk Λ 0) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hratio : muOrb Λ u / muOrb Λ (orbMk Λ 0) ≤ (m : ℝ) := by
              rw [muOrb_zero]
              have hle : muOrb Λ u ≤ (m : ℝ) / (r : ℝ) := by simpa [hm] using muOrb_le Λ u
              rw [div_div_eq_mul_div, div_one]
              have hmul := mul_le_mul_of_nonneg_right hle hr_pos.le
              rwa [div_mul_cancel₀ _ hr_pos.ne'] at hmul
            have hPnn : 0 ≤ P u (orbMk Λ 0) := quotKernel_nonneg Λ rep R u (orbMk Λ 0)
            have hP0 : P u (orbMk Λ 0) ≤ 1 / (k : ℝ) :=
              quotKernel_zero_col_le Λ rep hk R hR_inj u
            calc
              (muOrb Λ u / muOrb Λ (orbMk Λ 0)) * (P u (orbMk Λ 0)) ^ 2
                ≤ (m : ℝ) * (P u (orbMk Λ 0)) ^ 2 :=
                    mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
              _ = (m : ℝ) * (P u (orbMk Λ 0) * P u (orbMk Λ 0)) := by rw [sq]
              _ ≤ (m : ℝ) * ((1 / (k : ℝ)) * P u (orbMk Λ 0)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP0 hPnn)
                      (Nat.cast_nonneg m)
              _ = ((m : ℝ) / (k : ℝ)) * P u (orbMk Λ 0) := by ring
      _ = ((m : ℝ) / (k : ℝ)) * ∑ u : Orb r Λ, P u (orbMk Λ 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((m : ℝ) / (k : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (quotKernel_zero_col_sum_le Λ rep hrep hk R) (by positivity)
      _ = (m : ℝ) / (k : ℝ) := mul_one _
  have hsum_id :
      (Fintype.card (Orb r Λ) : ℝ) * ((m : ℝ) / (k : ℝ)) + (m : ℝ) / (k : ℝ) =
        αr * (r : ℝ) / (k : ℝ) := by
    have hmul := card_orb_add_one_mul_m Λ hm
    calc
      (Fintype.card (Orb r Λ) : ℝ) * ((m : ℝ) / (k : ℝ)) + (m : ℝ) / (k : ℝ)
        = (((Fintype.card (Orb r Λ) : ℝ) + 1) * (m : ℝ)) / (k : ℝ) := by ring
      _ = (αr * (r : ℝ)) / (k : ℝ) := by rw [hmul]
  linarith

lemma hs_norm_sq_T_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) :
    let P := quotKernel Λ rep R
    let T := Q0 Λ * P * Q0 Λ
    let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2 ≤
      αr * (r : ℝ) / (k : ℝ) - 1 := by
  intro P T αr
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hT_eq : T = Q0 Λ * P := Q0_mul_stochastic_mul_Q0 Λ hP_row
  let ν₁ : Orb r Λ → ℝ := P.vecMul (muOrb Λ)
  have hT_entry : ∀ u v : Orb r Λ, T u v = P u v - ν₁ v := by
    intro u v
    rw [hT_eq, Q0, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
  have hν₁_sum : ∑ v : Orb r Λ, ν₁ v = 1 := by
    have h := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) 1
    simpa [ν₁, pow_one] using h
  have hdiff_id :
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2 =
        (∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2) -
          ∑ v : Orb r Λ, (ν₁ v) ^ 2 / muOrb Λ v := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun u v => (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmu_v : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
    have hinner :
        ∑ u : Orb r Λ, muOrb Λ u * (P u v - ν₁ v) ^ 2 =
          (∑ u : Orb r Λ, muOrb Λ u * (P u v) ^ 2) - (ν₁ v) ^ 2 := by
      have hexp : ∀ u : Orb r Λ,
          muOrb Λ u * (P u v - ν₁ v) ^ 2 =
            muOrb Λ u * (P u v) ^ 2 - 2 * ν₁ v * (muOrb Λ u * P u v) +
              (ν₁ v) ^ 2 * muOrb Λ u := fun u => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_muOrb_eq_one]
      have hν₁_def : ∑ u : Orb r Λ, muOrb Λ u * P u v = ν₁ v := rfl
      rw [hν₁_def]
      ring
    calc
      ∑ u : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2
        = (∑ u : Orb r Λ, muOrb Λ u * (P u v - ν₁ v) ^ 2) / muOrb Λ v := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun u _ => by rw [hT_entry u v]; ring
      _ = ((∑ u : Orb r Λ, muOrb Λ u * (P u v) ^ 2) - (ν₁ v) ^ 2) / muOrb Λ v := by
            rw [hinner]
      _ = (∑ u : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (P u v) ^ 2) - (ν₁ v) ^ 2 / muOrb Λ v := by
            rw [sub_div, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun u _ => by ring
  have hge_one : 1 ≤ ∑ v : Orb r Λ, (ν₁ v) ^ 2 / muOrb Λ v := by
    have hnonneg : 0 ≤ ∑ v : Orb r Λ, muOrb Λ v * (ν₁ v / muOrb Λ v - 1) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (muOrb_pos Λ v).le (sq_nonneg _)
    have hexp :
        ∑ v : Orb r Λ, muOrb Λ v * (ν₁ v / muOrb Λ v - 1) ^ 2 =
          (∑ v : Orb r Λ, (ν₁ v) ^ 2 / muOrb Λ v) - 1 := by
      have hpt : ∀ v : Orb r Λ,
          muOrb Λ v * (ν₁ v / muOrb Λ v - 1) ^ 2 =
            (ν₁ v) ^ 2 / muOrb Λ v - 2 * ν₁ v + muOrb Λ v := by
        intro v
        have hmu_v : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
        field_simp [hmu_v]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hν₁_sum,
        sum_muOrb_eq_one]
      ring
    linarith
  have hP_hs := hs_norm_sq_P_le Λ hm rep hrep hk R hR_inj
  linarith

private lemma simMat_T_mulVec_sq_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r)
    (x : Orb r Λ → ℝ) :
    let T := Q0 Λ * quotKernel Λ rep R * Q0 Λ
    ∑ u : Orb r Λ, ((simMat Λ T).mulVec x u) ^ 2 ≤
      (gammaBound Λ R) ^ 2 * ∑ u : Orb r Λ, (x u) ^ 2 := by
  intro T
  let f : Orb r Λ → ℂ := fun u => ((x u / Real.sqrt (muOrb Λ u) : ℝ) : ℂ)
  have hf_normSq : orbNormSq Λ f = ∑ u : Orb r Λ, (x u) ^ 2 := by
    rw [orbNormSq_ofReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
    rw [div_pow, Real.sq_sqrt hmu.le, mul_div_cancel₀ _ hmu.ne']
  have hTf_eq : ∀ u : Orb r Λ,
      (matC T).mulVec f u = (((simMat Λ T).mulVec x u / Real.sqrt (muOrb Λ u) : ℝ) : ℂ) := by
    intro u
    have hmul : (matC T).mulVec f u =
        ((T.mulVec (fun v => x v / Real.sqrt (muOrb Λ v)) u : ℝ) : ℂ) := by
      exact congrFun (matC_mulVec_ofReal T (fun v => x v / Real.sqrt (muOrb Λ v))) u
    rw [hmul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, simMat, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmu_u : 0 < muOrb Λ u := muOrb_pos Λ u
    have hmu_v : 0 < muOrb Λ v := muOrb_pos Λ v
    have hsu : Real.sqrt (muOrb Λ u) ≠ 0 := (Real.sqrt_pos.2 hmu_u).ne'
    have hsv : Real.sqrt (muOrb Λ v) ≠ 0 := (Real.sqrt_pos.2 hmu_v).ne'
    rw [Real.sqrt_div hmu_u.le]
    field_simp [hsu, hsv]
  have hTf_normSq :
      orbNormSq Λ ((matC T).mulVec f) = ∑ u : Orb r Λ, ((simMat Λ T).mulVec x u) ^ 2 := by
    have hfun : (matC T).mulVec f =
        fun u => (((simMat Λ T).mulVec x u / Real.sqrt (muOrb Λ u) : ℝ) : ℂ) :=
      funext hTf_eq
    rw [hfun, orbNormSq_ofReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
    rw [div_pow, Real.sq_sqrt hmu.le, mul_div_cancel₀ _ hmu.ne']
  have hcontr := orbNorm_quotKernel_le Λ rep hrep R f
  have hsq : (orbNorm Λ ((matC T).mulVec f)) ^ 2 ≤ (gammaBound Λ R * orbNorm Λ f) ^ 2 := by
    have hnn1 : 0 ≤ orbNorm Λ ((matC T).mulVec f) := orbNorm_nonneg Λ _
    have hnn2 : 0 ≤ gammaBound Λ R * orbNorm Λ f :=
      mul_nonneg (gammaBound_nonneg Λ R) (orbNorm_nonneg Λ _)
    nlinarith
  rw [orbNorm_sq, mul_pow, orbNorm_sq, hTf_normSq, hf_normSq] at hsq
  exact hsq

private lemma frobSq_simMat_T_mul_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    let B := simMat Λ (Q0 Λ * quotKernel Λ rep R * Q0 Λ)
    ∑ u : Orb r Λ, ∑ w : Orb r Λ, ((B * M) u w) ^ 2 ≤
      (gammaBound Λ R) ^ 2 * ∑ v : Orb r Λ, ∑ w : Orb r Λ, (M v w) ^ 2 := by
  intro B
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v w => (M v w) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hcol := simMat_T_mulVec_sq_le Λ rep hrep R (fun v => M v w)
  have hmul_eq : ∀ u : Orb r Λ, (B * M) u w = B.mulVec (fun v => M v w) u := by
    intro u
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simpa only [hmul_eq] using hcol

private lemma frobSq_simMat_T_pow_succ_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r) :
    ∀ n : ℕ,
      let B := simMat Λ (Q0 Λ * quotKernel Λ rep R * Q0 Λ)
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, ((B ^ (n + 1)) u v) ^ 2 ≤
        (gammaBound Λ R) ^ (2 * n) * ∑ u : Orb r Λ, ∑ v : Orb r Λ, (B u v) ^ 2
  | 0 => by simp
  | n + 1 => by
      intro B
      have hih := frobSq_simMat_T_pow_succ_le Λ rep hrep R n
      have hstep := frobSq_simMat_T_mul_le Λ rep hrep R (B ^ (n + 1))
      calc
        ∑ u : Orb r Λ, ∑ v : Orb r Λ, ((B ^ (n + 2)) u v) ^ 2
          = ∑ u : Orb r Λ, ∑ v : Orb r Λ, ((B * B ^ (n + 1)) u v) ^ 2 := by rw [pow_succ']
        _ ≤ (gammaBound Λ R) ^ 2 * ∑ u : Orb r Λ, ∑ v : Orb r Λ, ((B ^ (n + 1)) u v) ^ 2 := hstep
        _ ≤ (gammaBound Λ R) ^ 2 *
              ((gammaBound Λ R) ^ (2 * n) * ∑ u : Orb r Λ, ∑ v : Orb r Λ, (B u v) ^ 2) :=
            mul_le_mul_of_nonneg_left hih (sq_nonneg _)
        _ = (gammaBound Λ R) ^ (2 * (n + 1)) * ∑ u : Orb r Λ, ∑ v : Orb r Λ, (B u v) ^ 2 := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            ring

lemma trace_pow_T_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R)
    {s : ℕ} (hs : 2 ≤ s) :
    let P := quotKernel Λ rep R
    let T := Q0 Λ * P * Q0 Λ
    let γ := gammaBound Λ R
    let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    |Matrix.trace (T ^ s)| ≤ γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ)) := by
  intro P T γ αr
  set B := simMat Λ T
  set Fsq := ∑ u : Orb r Λ, ∑ v : Orb r Λ, (B u v) ^ 2
  have hFsq_nn : 0 ≤ Fsq :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hFsq_le : Fsq ≤ αr * (r : ℝ) / (k : ℝ) := by
    have hhs := hs_norm_sq_T_le Λ hm rep hrep hk R hR_inj
    have heq : Fsq = ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2 :=
      frobSq_simMat Λ T
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have htr_eq : Matrix.trace (T ^ (d + 2)) =
      ∑ p : Orb r Λ × Orb r Λ, ((B ^ (d + 1)) p.1 p.2) * (B p.2 p.1) := by
    rw [← trace_simMat Λ (T ^ (d + 2)), simMat_pow, pow_succ, Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by simp [B, Matrix.diag_apply, Matrix.mul_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orb r Λ × Orb r Λ))
    (fun p => (B ^ (d + 1)) p.1 p.2) (fun p => B p.2 p.1)
  have hsum1 : ∑ p : Orb r Λ × Orb r Λ, ((B ^ (d + 1)) p.1 p.2) ^ 2 ≤ γ ^ (2 * d) * Fsq := by
    rw [Fintype.sum_prod_type]
    exact frobSq_simMat_T_pow_succ_le Λ rep hrep R d
  have hsum2 : ∑ p : Orb r Λ × Orb r Λ, (B p.2 p.1) ^ 2 = Fsq := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsq : (Matrix.trace (T ^ (d + 2))) ^ 2 ≤ (γ ^ d * Fsq) ^ 2 := by
    rw [htr_eq]
    calc
      (∑ p : Orb r Λ × Orb r Λ, (B ^ (d + 1)) p.1 p.2 * B p.2 p.1) ^ 2
        ≤ (∑ p : Orb r Λ × Orb r Λ, ((B ^ (d + 1)) p.1 p.2) ^ 2) *
            (∑ p : Orb r Λ × Orb r Λ, (B p.2 p.1) ^ 2) := hcs
      _ ≤ (γ ^ (2 * d) * Fsq) * Fsq := by
            rw [hsum2]
            exact mul_le_mul_of_nonneg_right hsum1 hFsq_nn
      _ = (γ ^ d * Fsq) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm d 2, sq]
            ring
  have habs : |Matrix.trace (T ^ (d + 2))| ≤ γ ^ d * Fsq := by
    have hnn : 0 ≤ γ ^ d * Fsq := mul_nonneg (pow_nonneg (gammaBound_nonneg Λ R) d) hFsq_nn
    rw [abs_le]
    constructor <;> nlinarith
  have hd_sub : d + 2 - 2 = d := by omega
  rw [hd_sub]
  exact le_trans habs (mul_le_mul_of_nonneg_left hFsq_le (pow_nonneg (gammaBound_nonneg Λ R) d))

lemma trace_pow_P_eq {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hk : 1 ≤ k) (R : Fin k → ZMod r) {s : ℕ} (hs : 1 ≤ s) :
    let P := quotKernel Λ rep R
    let T := Q0 Λ * P * Q0 Λ
    Matrix.trace (P ^ s) = 1 + Matrix.trace (T ^ s) := by
  intro P T
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hpow_row : ∀ u, ∑ v, (P ^ s) u v = 1 := matrix_pow_row_sum hP_row s
  have hTs : T ^ s = Q0 Λ * P ^ s := (Q0_mul_pow_eq_pow_Q0_mul Λ hP_row s hs).symm
  let J : Matrix (Orb r Λ) (Orb r Λ) ℝ := Matrix.of (fun _ v => muOrb Λ v)
  have hsub : T ^ s = P ^ s - J * P ^ s := by
    rw [hTs, Q0, sub_mul, one_mul]
  have htrJ : Matrix.trace (J * P ^ s) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, J, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc
      ∑ w : Orb r Λ, ∑ u : Orb r Λ, muOrb Λ w * (P ^ s) w u
        = ∑ w : Orb r Λ, muOrb Λ w * ∑ u : Orb r Λ, (P ^ s) w u :=
            Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ w : Orb r Λ, muOrb Λ w := by simp [hpow_row]
      _ = 1 := sum_muOrb_eq_one Λ
  have htr_sub : Matrix.trace (T ^ s) = Matrix.trace (P ^ s) - Matrix.trace (J * P ^ s) := by
    rw [hsub]
    simp [Matrix.trace, Finset.sum_sub_distrib]
  linarith

lemma trace_pow_P_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R)
    {s : ℕ} (hs : 2 ≤ s) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    Matrix.trace (P ^ s) ≤ 1 + γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ)) := by
  intro P γ αr
  have heq := trace_pow_P_eq Λ rep hk R (by omega : 1 ≤ s)
  have hT := trace_pow_T_le Λ hm rep hrep hk R hR_inj hs
  have hle : Matrix.trace ((Q0 Λ * P * Q0 Λ) ^ s) ≤ |Matrix.trace ((Q0 Λ * P * Q0 Λ) ^ s)| :=
    le_abs_self _
  linarith

/-! ### Part 2: Trail Self-Collision Bound (`etaUB`, Lemma 4.2(3)) -/

lemma sum_geom_fin_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j : Fin N, q ^ j.val ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  have hmul : (∑ j : Fin N, q ^ j.val) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Fin.sum_univ_castSucc, add_mul]
        simp only [Fin.val_castSucc]
        rw [ih]
        simp [Fin.last, pow_succ]
        ring
  rw [hmul]
  linarith [pow_nonneg hq0 N]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_eq hx n]

private lemma sum_fin_sub_eq_tri : ∀ n : ℕ,
    (∑ t : Fin n, ((n - t.val : ℕ) : ℝ)) = ((n : ℝ) + 1) * (n : ℝ) / 2
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [sum_fin_sub_eq_tri n]
      push_cast
      ring

private lemma r_ts_ge_two_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hγ : gammaBound Λ R < 1)
    (t : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    ∑ u : Orb r Λ, (P ^ t).vecMul (muOrb Λ) u * (P ^ s) u u ≤
      ((m : ℝ) / (r : ℝ) + ε * (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ))) +
        ((m : ℝ) / (k : ℝ)) * (αr * γ ^ (s - 2) + ε * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2)) := by
  intro P γ ε αr
  set νt : Orb r Λ → ℝ := (P ^ t).vecMul (muOrb Λ)
  set ds : ℝ := ∑ u : Orb r Λ, muOrb Λ u * (P ^ s) u u
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hPs_nn : ∀ u, 0 ≤ (P ^ s) u u := fun u => matrix_pow_nonneg hP_nn s u u
  have hPs_le : ∀ u, (P ^ s) u u ≤ (m : ℝ) / (k : ℝ) := fun u =>
    quotKernel_pow_le_m_div_k Λ hm rep hk R hR_inj (by omega : 1 ≤ s) u u
  have hds_nn : 0 ≤ ds := Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (hPs_nn u)
  have hds_le : ds ≤ (m : ℝ) / (r : ℝ) + αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2) := by
    have htr := trace_pow_P_le Λ hm rep hrep hk R hR_inj hs
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.Prime.pos Fact.out)
    have hmr_nn : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
    calc
      ds ≤ ∑ u : Orb r Λ, ((m : ℝ) / (r : ℝ)) * (P ^ s) u u := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle : muOrb Λ u ≤ (m : ℝ) / (r : ℝ) := by simpa [hm] using muOrb_le Λ u
            exact mul_le_mul_of_nonneg_right hle (hPs_nn u)
      _ = ((m : ℝ) / (r : ℝ)) * Matrix.trace (P ^ s) := by
            rw [← Finset.mul_sum]
            rfl
      _ ≤ ((m : ℝ) / (r : ℝ)) * (1 + γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left htr hmr_nn
      _ = (m : ℝ) / (r : ℝ) + αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2) := by
            field_simp [hr_pos.ne']
  have hdecomp :
      ∑ u : Orb r Λ, νt u * (P ^ s) u u =
        ds + ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
    field_simp [hmu]
    ring
  rw [hdecomp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orb r Λ))
    (fun u => Real.sqrt (muOrb Λ u) * (νt u / muOrb Λ u - 1))
    (fun u => Real.sqrt (muOrb Λ u) * (P ^ s) u u)
  have hlhs_cs :
      ∑ u : Orb r Λ,
          (Real.sqrt (muOrb Λ u) * (νt u / muOrb Λ u - 1)) *
            (Real.sqrt (muOrb Λ u) * (P ^ s) u u) =
        ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      (Real.sqrt (muOrb Λ u) * (νt u / muOrb Λ u - 1)) * (Real.sqrt (muOrb Λ u) * (P ^ s) u u)
        = (Real.sqrt (muOrb Λ u) * Real.sqrt (muOrb Λ u)) * (νt u / muOrb Λ u - 1) * (P ^ s) u u := by ring
      _ = muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u := by
            rw [Real.mul_self_sqrt (muOrb_pos Λ u).le]
  have hsq1 : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * (νt u / muOrb Λ u - 1)) ^ 2 ≤ ε ^ 2 := by
    have heq : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * (νt u / muOrb Λ u - 1)) ^ 2 =
        ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le]
    rw [heq]
    exact nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t
  have hsq2 : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * (P ^ s) u u) ^ 2 ≤ ((m : ℝ) / (k : ℝ)) * ds := by
    calc
      ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * (P ^ s) u u) ^ 2
        = ∑ u : Orb r Λ, muOrb Λ u * ((P ^ s) u u * (P ^ s) u u) := by
            refine Finset.sum_congr rfl fun u _ => by
              rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le, sq]
      _ ≤ ∑ u : Orb r Λ, muOrb Λ u * (((m : ℝ) / (k : ℝ)) * (P ^ s) u u) := by
            refine Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPs_le u) (hPs_nn u))
                (muOrb_pos Λ u).le
      _ = ((m : ℝ) / (k : ℝ)) * ds := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
  rw [hlhs_cs] at hcs
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  have hmk_nn : 0 ≤ (m : ℝ) / (k : ℝ) := by positivity
  have hcross :
      ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u ≤
        ε * Real.sqrt (((m : ℝ) / (k : ℝ)) * ds) := by
    have hsq_le :
        (∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u) ^ 2 ≤
          (ε * Real.sqrt (((m : ℝ) / (k : ℝ)) * ds)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hmk_nn hds_nn)]
      exact le_trans hcs (mul_le_mul hsq1 hsq2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg ε))
    nlinarith [mul_nonneg hε0 (Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * ds))]
  have hαr_nn : 0 ≤ αr := by
    have h2m : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    dsimp only [αr]
    exact add_nonneg zero_le_one (div_nonneg h2m hr0)
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hsqrt_le :
      Real.sqrt (((m : ℝ) / (k : ℝ)) * ds) ≤
        (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ)) +
          ((m : ℝ) / (k : ℝ)) * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2) := by
    have h1 : ((m : ℝ) / (k : ℝ)) * ds ≤
        ((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) +
          ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hds_le hmk_nn
    have ha_nn : 0 ≤ ((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) := by positivity
    have hb_nn : 0 ≤ ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)) :=
      mul_nonneg hmk_nn (mul_nonneg (mul_nonneg hαr_nn hmk_nn) (pow_nonneg hγ0 _))
    have hsubadd :
        Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) +
            ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2))) ≤
          Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ))) +
            Real.sqrt (((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2))) := by
      have hsq_sub :
          (Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) +
              ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)))) ^ 2 ≤
            (Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ))) +
              Real.sqrt (((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)))) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg ha_nn hb_nn), add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
        nlinarith [Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ))),
          Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)))]
      nlinarith [Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ))),
        Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2))),
        Real.sqrt_nonneg (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) +
          ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)))]
    have htermA :
        Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ))) =
          (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ)) := by
      have hrew : ((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) =
          (m : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ)) := by ring
      rw [hrew, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
    have htermB :
        Real.sqrt (((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2))) =
          ((m : ℝ) / (k : ℝ)) * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2) := by
      have hrew : ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)) =
          ((m : ℝ) / (k : ℝ)) ^ 2 * (αr * γ ^ (s - 2)) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmk_nn, Real.sqrt_mul hαr_nn,
        sqrt_pow_eq hγ0, mul_assoc]
    calc
      Real.sqrt (((m : ℝ) / (k : ℝ)) * ds)
        ≤ Real.sqrt (((m : ℝ) / (k : ℝ)) * ((m : ℝ) / (r : ℝ)) +
            ((m : ℝ) / (k : ℝ)) * (αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2))) :=
          Real.sqrt_le_sqrt h1
      _ ≤ (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ)) +
            ((m : ℝ) / (k : ℝ)) * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2) := by
          simpa only [htermA, htermB] using hsubadd
  have hcross2 :
      ∑ u : Orb r Λ, muOrb Λ u * (νt u / muOrb Λ u - 1) * (P ^ s) u u ≤
        ε * ((m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ)) +
          ((m : ℝ) / (k : ℝ)) * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2)) :=
    le_trans hcross (mul_le_mul_of_nonneg_left hsqrt_le hε0)
  have halg :
      ((m : ℝ) / (r : ℝ) + αr * ((m : ℝ) / (k : ℝ)) * γ ^ (s - 2)) +
          ε * ((m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ)) +
            ((m : ℝ) / (k : ℝ)) * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2)) =
        ((m : ℝ) / (r : ℝ) + ε * (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ))) +
          ((m : ℝ) / (k : ℝ)) * (αr * γ ^ (s - 2) + ε * Real.sqrt αr * (Real.sqrt γ) ^ (s - 2)) := by
    ring
  linarith

lemma self_collision_le_etaUB {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0)
    (hγ : gammaBound Λ R < 1) {L : ℕ} (hL : 2 ≤ L) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y),
      markovTrailProb Λ P y) ≤ etaUB r m k L γ ε := by
  intro P γ ε
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  let Pairs : Finset (Fin L × Fin L) := Finset.univ.filter (fun p => p.1 < p.2)
  have hunion :
      (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y),
          markovTrailProb Λ P y) ≤
        ∑ p ∈ Pairs, ∑ y : Fin L → Orb r Λ, if y p.1 = y p.2 then markovTrailProb Λ P y else 0 := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hinj : Function.Injective y
    · simp only [hinj, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact markovTrailProb_nonneg Λ hP_nn y
        · exact le_refl 0
    · simp only [hinj, not_false_eq_true, ↓reduceIte]
      have hex : ∃ t₁ t₂ : Fin L, t₁ < t₂ ∧ y t₁ = y t₂ := by
        unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨a, b, hlt, hab⟩
        · exact ⟨b, a, hgt, hab.symm⟩
      obtain ⟨t₁, t₂, hlt, heq⟩ := hex
      have hmem : (t₁, t₂) ∈ Pairs := by simp [Pairs, hlt]
      calc
        markovTrailProb Λ P y
          = if y t₁ = y t₂ then markovTrailProb Λ P y else 0 := by simp [heq]
        _ ≤ ∑ p ∈ Pairs, if y p.1 = y p.2 then markovTrailProb Λ P y else 0 :=
            Finset.single_le_sum (f := fun p : Fin L × Fin L =>
              if y p.1 = y p.2 then markovTrailProb Λ P y else 0)
              (fun p _ => by
                split_ifs
                · exact markovTrailProb_nonneg Λ hP_nn y
                · exact le_refl 0) hmem
  have hdiag :
      ∑ p ∈ Pairs, (∑ y : Fin L → Orb r Λ, if y p.1 = y p.2 then markovTrailProb Λ P y else 0) =
        ∑ p ∈ Pairs,
          ∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    exact sum_markovTrailProb_eq_diag Λ hP_row hlt.le
  let Pairs1 : Finset (Fin L × Fin L) := Pairs.filter (fun p => p.2.val = p.1.val + 1)
  let Pairs2 : Finset (Fin L × Fin L) := Pairs.filter (fun p => ¬ p.2.val = p.1.val + 1)
  have hsplit_pairs :
      ∑ p ∈ Pairs,
          (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) =
        (∑ p ∈ Pairs1,
          ∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) +
        ∑ p ∈ Pairs2,
          ∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u :=
    (Finset.sum_filter_add_sum_filter_not Pairs (fun p => p.2.val = p.1.val + 1) _).symm
  have hPairs1_le :
      ∑ p ∈ Pairs1,
          (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) ≤
        ((L : ℝ) - 1) * ((m : ℝ) - 1) / (k : ℝ) := by
    have hterm1 : ∀ p ∈ Pairs1,
        (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) ≤
          ((m : ℝ) - 1) / (k : ℝ) := by
      intro p hp
      have hdiff : p.2.val - p.1.val = 1 := by
        have h1 := (Finset.mem_filter.1 hp).2
        omega
      rw [hdiff, pow_one]
      have hν_nn : ∀ u, 0 ≤ (P ^ p.1.val).vecMul (muOrb Λ) u :=
        vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) p.1.val
      have hν_sum : ∑ u, (P ^ p.1.val).vecMul (muOrb Λ) u = 1 :=
        vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) p.1.val
      calc
        ∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * P u u
          ≤ ∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (((m : ℝ) - 1) / (k : ℝ)) := by
              refine Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left
                  (quotKernel_diag_le Λ hm hm2 rep hrep hk R hR_inj hR_nz u) (hν_nn u)
        _ = (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u) * (((m : ℝ) - 1) / (k : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
        _ = ((m : ℝ) - 1) / (k : ℝ) := by rw [hν_sum, one_mul]
    have hcard1 : Pairs1.card = L - 1 := by
      have hbij : Pairs1.card = (Finset.univ : Finset (Fin (L - 1))).card := by
        refine Finset.card_bij (fun p hp => ⟨p.1.val, ?_⟩) ?_ ?_ ?_
        · have hp1 := (Finset.mem_filter.1 hp).2
          have hlt := p.2.isLt
          omega
        · intro _ _
          exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.1 hp₁).2
          have h2 := (Finset.mem_filter.1 hp₂).2
          have hfst : p₁.1.val = p₂.1.val := congrArg (fun x : Fin (L - 1) => x.val) heq
          ext <;> omega
        · intro i _
          refine ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_, ?_⟩
          · simp only [Pairs1, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact ⟨by omega, trivial⟩
          · ext
            rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    calc
      ∑ p ∈ Pairs1,
          (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u)
        ≤ ∑ _p ∈ Pairs1, (((m : ℝ) - 1) / (k : ℝ)) := Finset.sum_le_sum hterm1
      _ = (Pairs1.card : ℝ) * (((m : ℝ) - 1) / (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((L : ℝ) - 1) * ((m : ℝ) - 1) / (k : ℝ) := by
            rw [hcard1, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
            ring
  let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
  have hPairs2_le :
      ∑ p ∈ Pairs2,
          (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) ≤
        ((L : ℝ) - 1) * ((L : ℝ) - 2) / 2 *
            ((m : ℝ) / (r : ℝ) + ε * (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ))) +
          ((L : ℝ) - 2) * ((m : ℝ) / (k : ℝ)) *
            (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ)) := by
    have hsum_reindex :
        ∑ p ∈ Pairs2,
            (∑ u : Orb r Λ, (P ^ p.1.val).vecMul (muOrb Λ) u * (P ^ (p.2.val - p.1.val)) u u) =
          ∑ t₁ : Fin (L - 2), ∑ j : Fin (L - 2 - t₁.val),
            ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (j.val + 2)) u u := by
      have hsig :
          (∑ t₁ : Fin (L - 2), ∑ j : Fin (L - 2 - t₁.val),
            ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (j.val + 2)) u u) =
          ∑ q ∈ (Finset.univ : Finset (Fin (L - 2))).sigma (fun t₁ => (Finset.univ : Finset (Fin (L - 2 - t₁.val)))),
            ∑ u : Orb r Λ, (P ^ q.1.val).vecMul (muOrb Λ) u * (P ^ (q.2.val + 2)) u u :=
        Finset.sum_sigma' _ _ _
      rw [hsig]
      refine (Finset.sum_bij
        (fun (q : Σ t₁ : Fin (L - 2), Fin (L - 2 - t₁.val)) _ =>
          ((⟨q.1.val, by omega⟩ : Fin L), (⟨q.1.val + q.2.val + 2, by omega⟩ : Fin L)))
        ?_ ?_ ?_ ?_).symm
      · intro q _
        simp only [Pairs2, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨by omega, by omega⟩
      · intro q₁ _ q₂ _ heq
        have h1 : q₁.1.val = q₂.1.val := by
          have := congrArg (fun p : Fin L × Fin L => p.1.val) heq
          simpa using this
        have h2 : q₁.1.val + q₁.2.val + 2 = q₂.1.val + q₂.2.val + 2 := by
          have := congrArg (fun p : Fin L × Fin L => p.2.val) heq
          simpa using this
        have hfst : q₁.1 = q₂.1 := Fin.ext h1
        cases q₁ with
        | mk a₁ b₁ =>
          cases q₂ with
          | mk a₂ b₂ =>
            dsimp only at hfst h1 h2
            subst hfst
            congr 1
            exact Fin.ext (by omega)
      · intro p hp
        simp only [Pairs2, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
        have ht₁_lt : p.1.val < L - 2 := by have := p.2.isLt; omega
        have hj_lt : p.2.val - p.1.val - 2 < L - 2 - p.1.val := by have := p.2.isLt; omega
        refine ⟨⟨⟨p.1.val, ht₁_lt⟩, ⟨p.2.val - p.1.val - 2, hj_lt⟩⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
        dsimp only
        omega
      · intro q _
        have hsub : q.1.val + q.2.val + 2 - q.1.val = q.2.val + 2 := by omega
        simp [hsub]
    rw [hsum_reindex]
    have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
    have hsqrtγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have hsqrtγ1 : Real.sqrt γ < 1 := by
      have hlt : Real.sqrt γ < Real.sqrt 1 := Real.sqrt_lt_sqrt hγ0 hγ
      simpa using hlt
    have hαr_nn : 0 ≤ αr := by
      have h2m : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      dsimp only [αr]
      exact add_nonneg zero_le_one (div_nonneg h2m (Nat.cast_nonneg r))
    have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
    have hmk_nn : 0 ≤ (m : ℝ) / (k : ℝ) := by positivity
    let C : ℝ := (m : ℝ) / (r : ℝ) + ε * (m : ℝ) / Real.sqrt ((k : ℝ) * (r : ℝ))
    have hinner_le : ∀ t₁ : Fin (L - 2),
        (∑ j : Fin (L - 2 - t₁.val),
          ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (j.val + 2)) u u) ≤
          ((L - 2 - t₁.val : ℕ) : ℝ) * C +
            ((m : ℝ) / (k : ℝ)) * (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ)) := by
      intro t₁
      calc
        ∑ j : Fin (L - 2 - t₁.val),
            ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (j.val + 2)) u u
          ≤ ∑ j : Fin (L - 2 - t₁.val),
              (C + ((m : ℝ) / (k : ℝ)) *
                (αr * γ ^ j.val + ε * Real.sqrt αr * (Real.sqrt γ) ^ j.val)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hr := r_ts_ge_two_le Λ hm hm2 rep hrep hk R hR_inj hγ t₁.val
                  (s := j.val + 2) (by omega)
                simpa only [Nat.add_sub_cancel] using hr
        _ = ((L - 2 - t₁.val : ℕ) : ℝ) * C +
              ((m : ℝ) / (k : ℝ)) *
                (αr * (∑ j : Fin (L - 2 - t₁.val), γ ^ j.val) +
                  ε * Real.sqrt αr * (∑ j : Fin (L - 2 - t₁.val), (Real.sqrt γ) ^ j.val)) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ ((L - 2 - t₁.val : ℕ) : ℝ) * C +
              ((m : ℝ) / (k : ℝ)) *
                (αr * (1 / (1 - γ)) + ε * Real.sqrt αr * (1 / (1 - Real.sqrt γ))) := by
                refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hmk_nn)
                · exact mul_le_mul_of_nonneg_left (sum_geom_fin_le hγ0 hγ _) hαr_nn
                · exact mul_le_mul_of_nonneg_left (sum_geom_fin_le hsqrtγ0 hsqrtγ1 _)
                    (mul_nonneg hε0 (Real.sqrt_nonneg _))
        _ = ((L - 2 - t₁.val : ℕ) : ℝ) * C +
              ((m : ℝ) / (k : ℝ)) * (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ)) := by
                ring
    calc
      ∑ t₁ : Fin (L - 2), ∑ j : Fin (L - 2 - t₁.val),
          ∑ u : Orb r Λ, (P ^ t₁.val).vecMul (muOrb Λ) u * (P ^ (j.val + 2)) u u
        ≤ ∑ t₁ : Fin (L - 2),
            (((L - 2 - t₁.val : ℕ) : ℝ) * C +
              ((m : ℝ) / (k : ℝ)) * (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ))) :=
            Finset.sum_le_sum fun t₁ _ => hinner_le t₁
      _ = (∑ t₁ : Fin (L - 2), ((L - 2 - t₁.val : ℕ) : ℝ)) * C +
            ((L - 2 : ℕ) : ℝ) * (((m : ℝ) / (k : ℝ)) *
              (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = ((L : ℝ) - 1) * ((L : ℝ) - 2) / 2 * C +
            ((L : ℝ) - 2) * ((m : ℝ) / (k : ℝ)) *
              (αr / (1 - γ) + ε * Real.sqrt αr / (1 - Real.sqrt γ)) := by
            rw [sum_fin_sub_eq_tri (L - 2), Nat.cast_sub hL]
            push_cast
            ring
  unfold etaUB
  linarith

/-! ### Part 3: Heavy-Set `B`-Truncation Bound (`etaH`, Lemma 4.3) -/

lemma truncB_gt_one {L : ℕ} {ε δh : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δh) :
    1 < truncB L ε δh := by
  unfold truncB
  split_ifs with hε
  · norm_num
  · have hu : 0 < (L : ℝ) * ε ^ 2 / δh := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
      have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
      exact div_pos (mul_pos hL_pos hεsq) hδ0
    have hs : 0 < Real.sqrt ((L : ℝ) * ε ^ 2 / δh) := Real.sqrt_pos.2 hu
    linarith

lemma etaH_truncB_le {L : ℕ} {ε δh : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δh) :
    etaH L ε (truncB L ε δh) ≤ δh := by
  unfold etaH truncB
  split_ifs with hε
  · subst hε
    simp [hδ0.le]
  · set u : ℝ := (L : ℝ) * ε ^ 2 / δh
    have hu_pos : 0 < u := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
      exact div_pos (mul_pos hL_pos (sq_pos_of_ne_zero hε)) hδ0
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu_pos
    have hden_pos : 0 < (1 + u + Real.sqrt u - 1) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hden_pos]
    have hLu : (L : ℝ) * ε ^ 2 = u * δh := by
      dsimp only [u]
      field_simp [hδ0.ne']
    have hdiff :
        (1 + u + Real.sqrt u - 1) ^ 2 - u * (1 + u + Real.sqrt u) = u * Real.sqrt u := by
      have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
      nlinarith [hsq]
    have hge : u * (1 + u + Real.sqrt u) ≤ (1 + u + Real.sqrt u - 1) ^ 2 := by
      linarith [mul_pos hu_pos hsu_pos]
    calc
      (L : ℝ) * (1 + u + Real.sqrt u) * ε ^ 2
        = ((L : ℝ) * ε ^ 2) * (1 + u + Real.sqrt u) := by ring
      _ = δh * (u * (1 + u + Real.sqrt u)) := by rw [hLu]; ring
      _ ≤ δh * (1 + u + Real.sqrt u - 1) ^ 2 := mul_le_mul_of_nonneg_left hge hδ0.le

lemma heavy_set_le_etaH {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    {L : ℕ} (hL : 1 ≤ L) {B : ℝ} (hB : 1 < B) :
    let P := quotKernel Λ rep R
    let ε := epsBound Λ R
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)),
      markovTrailProb Λ P y) ≤ etaH L ε B := by
  intro P ε
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  let Sheavy : Finset (Orb r Λ) :=
    Finset.univ.filter (fun u : Orb r Λ => B * muOrb Λ u < nuBar Λ P L u)
  have hunion :
      (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)),
          markovTrailProb Λ P y) ≤
        ∑ t : Fin L, ∑ u ∈ Sheavy,
          ∑ y : Fin L → Orb r Λ, if y t = u then markovTrailProb Λ P y else 0 := by
    have hrhs_swap :
        (∑ t : Fin L, ∑ u ∈ Sheavy,
          ∑ y : Fin L → Orb r Λ, if y t = u then markovTrailProb Λ P y else 0) =
        ∑ y : Fin L → Orb r Λ, ∑ t : Fin L, ∑ u ∈ Sheavy,
          if y t = u then markovTrailProb Λ P y else 0 := by
      calc
        ∑ t : Fin L, ∑ u ∈ Sheavy, ∑ y : Fin L → Orb r Λ,
            (if y t = u then markovTrailProb Λ P y else 0)
          = ∑ t : Fin L, ∑ y : Fin L → Orb r Λ, ∑ u ∈ Sheavy,
              (if y t = u then markovTrailProb Λ P y else 0) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ y : Fin L → Orb r Λ, ∑ t : Fin L, ∑ u ∈ Sheavy,
              (if y t = u then markovTrailProb Λ P y else 0) := Finset.sum_comm
    rw [hrhs_swap, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hex : ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)
    · simp only [hex, ↓reduceIte]
      obtain ⟨t₀, ht₀⟩ := hex
      have hmem : y t₀ ∈ Sheavy := by simp [Sheavy, ht₀]
      have hinner :
          markovTrailProb Λ P y ≤
            ∑ u ∈ Sheavy, if y t₀ = u then markovTrailProb Λ P y else 0 := by
        calc
          markovTrailProb Λ P y = if y t₀ = y t₀ then markovTrailProb Λ P y else 0 := by simp
          _ ≤ ∑ u ∈ Sheavy, if y t₀ = u then markovTrailProb Λ P y else 0 :=
              Finset.single_le_sum
                (f := fun u : Orb r Λ => if y t₀ = u then markovTrailProb Λ P y else 0)
                (fun u _ => by
                  split_ifs
                  · exact markovTrailProb_nonneg Λ hP_nn y
                  · exact le_refl 0) hmem
      exact le_trans hinner
        (Finset.single_le_sum
          (f := fun t : Fin L => ∑ u ∈ Sheavy, if y t = u then markovTrailProb Λ P y else 0)
          (fun t _ => Finset.sum_nonneg fun u _ => by
            split_ifs
            · exact markovTrailProb_nonneg Λ hP_nn y
            · exact le_refl 0)
          (Finset.mem_univ t₀))
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => by
        split_ifs
        · exact markovTrailProb_nonneg Λ hP_nn y
        · exact le_refl 0
  have hmarg :
      (∑ t : Fin L, ∑ u ∈ Sheavy,
          ∑ y : Fin L → Orb r Λ, if y t = u then markovTrailProb Λ P y else 0) =
        (L : ℝ) * ∑ u ∈ Sheavy, nuBar Λ P L u := by
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc
      ∑ t : Fin L, ∑ u ∈ Sheavy,
          ∑ y : Fin L → Orb r Λ, (if y t = u then markovTrailProb Λ P y else 0)
        = ∑ t : Fin L, ∑ u ∈ Sheavy, (P ^ t.val).vecMul (muOrb Λ) u :=
            Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun u _ => sum_markovTrailProb_one_time Λ hP_row t u
      _ = ∑ u ∈ Sheavy, ∑ t : Fin L, (P ^ t.val).vecMul (muOrb Λ) u := Finset.sum_comm
      _ = (L : ℝ) * ∑ u ∈ Sheavy, nuBar Λ P L u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold nuBar
            rw [mul_div_cancel₀ _ hL_ne]
  have hB1_pos : 0 < B - 1 := by linarith
  have hpt : ∀ u ∈ Sheavy,
      nuBar Λ P L u ≤ (B / (B - 1) ^ 2) * (muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2) := by
    intro u hu
    have hlt : B * muOrb Λ u < nuBar Λ P L u := (Finset.mem_filter.1 hu).2
    have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
    set x : ℝ := nuBar Λ P L u / muOrb Λ u - 1
    have hx : B - 1 < x := by
      have hdiv : B < nuBar Λ P L u / muOrb Λ u := (lt_div_iff₀ hmu).2 hlt
      dsimp only [x]
      linarith
    have hquad : (B - 1) ^ 2 * (1 + x) ≤ B * x ^ 2 := by
      have hfac : B * x ^ 2 - (B - 1) ^ 2 * (1 + x) = (x - (B - 1)) * (B * x + (B - 1)) := by ring
      have hpos1 : 0 < x - (B - 1) := by linarith
      have hpos2 : 0 < B * x + (B - 1) := by nlinarith
      nlinarith [mul_pos hpos1 hpos2]
    have h1x : 1 + x ≤ (B / (B - 1) ^ 2) * x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hB1_pos)]
      linarith
    have hnu_eq : nuBar Λ P L u = muOrb Λ u * (1 + x) := by
      dsimp only [x]
      field_simp [hmu.ne']
      ring
    rw [hnu_eq]
    calc
      muOrb Λ u * (1 + x)
        ≤ muOrb Λ u * ((B / (B - 1) ^ 2) * x ^ 2) := mul_le_mul_of_nonneg_left h1x hmu.le
      _ = (B / (B - 1) ^ 2) * (muOrb Λ u * x ^ 2) := by ring
  have hheavy_le :
      ∑ u ∈ Sheavy, nuBar Λ P L u ≤ (B / (B - 1) ^ 2) * ε ^ 2 := by
    calc
      ∑ u ∈ Sheavy, nuBar Λ P L u
        ≤ ∑ u ∈ Sheavy, (B / (B - 1) ^ 2) * (muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2) :=
            Finset.sum_le_sum hpt
      _ = (B / (B - 1) ^ 2) * ∑ u ∈ Sheavy, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (B / (B - 1) ^ 2) * ∑ u : Orb r Λ, muOrb Λ u * (nuBar Λ P L u / muOrb Λ u - 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (sq_nonneg _))
            exact Finset.sum_le_univ_sum_of_nonneg fun u =>
              mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
      _ ≤ (B / (B - 1) ^ 2) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left (nuBar_defect_sq_le Λ hm hm2 rep hrep hk R hγ hL)
              (div_nonneg (by linarith) (sq_nonneg _))
  calc
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)),
        markovTrailProb Λ P y)
      ≤ (L : ℝ) * ∑ u ∈ Sheavy, nuBar Λ P L u := by rw [← hmarg]; exact hunion
    _ ≤ (L : ℝ) * ((B / (B - 1) ^ 2) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hheavy_le (Nat.cast_nonneg L)
    _ = etaH L ε B := by unfold etaH; ring

end
end QuotientRhoMixing
