/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted `L²(Orb r Λ, μ_orb)` Hilbert-Space Machinery and Mixing Bounds

Develops the inner product, Cauchy–Schwarz, triangle inequality, `Q0` self-adjointness,
weighted matrix adjoint `orbAdj`, spectral-gap / unique-stationarity consequences,
uniform-in-`t` defect control, stationary `χ²`, entrywise mixing, and TV mixing.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Inner Product and Norm on `L²(Orb r Λ, μ_orb)` -/

def orbInner {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g : Orb r Λ → ℂ) : ℂ :=
  ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * star (f u) * g u

def orbNorm {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) : ℝ :=
  Real.sqrt (orbNormSq Λ f)

lemma orbNormSq_nonneg {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    0 ≤ orbNormSq Λ f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)

lemma orbNorm_nonneg {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    0 ≤ orbNorm Λ f :=
  Real.sqrt_nonneg _

lemma orbNorm_sq {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    (orbNorm Λ f) ^ 2 = orbNormSq Λ f :=
  Real.sq_sqrt (orbNormSq_nonneg Λ f)

lemma orbNormSq_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    orbNormSq Λ 0 = 0 := by
  simp [orbNormSq]

lemma orbNorm_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    orbNorm Λ 0 = 0 := by
  simp [orbNorm, orbNormSq_zero]

lemma orbNormSq_eq_zero_iff {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbNormSq Λ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext u
    have hu : muOrb Λ u * ‖f u‖ ^ 2 = 0 := by
      have hle := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun v : Orb r Λ => muOrb Λ v * ‖f v‖ ^ 2)
        (fun v _ => mul_nonneg (muOrb_pos Λ v).le (sq_nonneg _))
      exact hle.1 h u (Finset.mem_univ u)
    have hnorm : ‖f u‖ ^ 2 = 0 := (mul_eq_zero.1 hu).resolve_left (muOrb_pos Λ u).ne'
    have hnorm0 : ‖f u‖ = 0 := sq_eq_zero_iff.1 hnorm
    exact norm_eq_zero.1 hnorm0
  · rintro rfl
    exact orbNormSq_zero Λ

lemma orbNorm_eq_zero_iff {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbNorm Λ f = 0 ↔ f = 0 := by
  rw [orbNorm, Real.sqrt_eq_zero (orbNormSq_nonneg Λ f), orbNormSq_eq_zero_iff]

lemma orbNormSq_smul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (c : ℂ) (f : Orb r Λ → ℂ) :
    orbNormSq Λ (c • f) = ‖c‖ ^ 2 * orbNormSq Λ f := by
  simp only [orbNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma orbNorm_smul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (c : ℂ) (f : Orb r Λ → ℂ) :
    orbNorm Λ (c • f) = ‖c‖ * orbNorm Λ f := by
  rw [orbNorm, orbNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), orbNorm]

lemma orbNormSq_ofReal {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℝ) :
    orbNormSq Λ (fun u => (f u : ℂ)) = ∑ u : Orb r Λ, muOrb Λ u * (f u) ^ 2 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma orbNorm_pointwise_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) (u : Orb r Λ) :
    ‖f u‖ ≤ orbNorm Λ f / Real.sqrt (muOrb Λ u) := by
  have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
  have hsq : 0 < Real.sqrt (muOrb Λ u) := Real.sqrt_pos.2 hmu
  rw [le_div_iff₀ hsq]
  have h1 : muOrb Λ u * ‖f u‖ ^ 2 ≤ orbNormSq Λ f :=
    Finset.single_le_sum (f := fun v : Orb r Λ => muOrb Λ v * ‖f v‖ ^ 2)
      (fun v _ => mul_nonneg (muOrb_pos Λ v).le (sq_nonneg _)) (Finset.mem_univ u)
  have h2 : (‖f u‖ * Real.sqrt (muOrb Λ u)) ^ 2 ≤ (orbNorm Λ f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hmu.le, orbNorm_sq, mul_comm]
    exact h1
  nlinarith [norm_nonneg (f u), orbNorm_nonneg Λ f]

lemma orbInner_self {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbInner Λ f f = (orbNormSq Λ f : ℂ) := by
  simp only [orbInner, orbNormSq, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, mul_comm (star (f u)), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma orbInner_conj_symm {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g : Orb r Λ → ℂ) :
    star (orbInner Λ f g) = orbInner Λ g f := by
  simp only [orbInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal]
  ring

lemma orbInner_add_left {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f₁ f₂ g : Orb r Λ → ℂ) :
    orbInner Λ (f₁ + f₂) g = orbInner Λ f₁ g + orbInner Λ f₂ g := by
  simp only [orbInner, Pi.add_apply, star_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma orbInner_add_right {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g₁ g₂ : Orb r Λ → ℂ) :
    orbInner Λ f (g₁ + g₂) = orbInner Λ f g₁ + orbInner Λ f g₂ := by
  simp only [orbInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma orbInner_smul_right {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (c : ℂ) (f g : Orb r Λ → ℂ) :
    orbInner Λ f (c • g) = c * orbInner Λ f g := by
  simp only [orbInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma norm_orbInner_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g : Orb r Λ → ℂ) :
    ‖orbInner Λ f g‖ ≤ orbNorm Λ f * orbNorm Λ g := by
  have h1 : ‖orbInner Λ f g‖ ≤ ∑ u : Orb r Λ,
      (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖) := by
    calc
      ‖orbInner Λ f g‖ ≤ ∑ u : Orb r Λ, ‖(muOrb Λ u : ℂ) * star (f u) * g u‖ :=
        norm_sum_le _ _
      _ = ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (muOrb_pos Λ u), norm_star]
        have hsq : Real.sqrt (muOrb Λ u) * Real.sqrt (muOrb Λ u) = muOrb Λ u :=
          Real.mul_self_sqrt (muOrb_pos Λ u).le
        calc
          muOrb Λ u * ‖f u‖ * ‖g u‖ = (Real.sqrt (muOrb Λ u) * Real.sqrt (muOrb Λ u)) * ‖f u‖ * ‖g u‖ := by
            rw [hsq]
          _ = (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orb r Λ))
    (fun u => Real.sqrt (muOrb Λ u) * ‖f u‖) (fun u => Real.sqrt (muOrb Λ u) * ‖g u‖)
  have hf : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖f u‖) ^ 2 = orbNormSq Λ f := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le]
  have hg : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖g u‖) ^ 2 = orbNormSq Λ g := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le]
  rw [hf, hg] at hcs
  have hsq : (∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖)) ^ 2 ≤
      (orbNorm Λ f * orbNorm Λ g) ^ 2 := by
    rw [mul_pow, orbNorm_sq, orbNorm_sq]
    exact hcs
  have hsum_nonneg : 0 ≤ ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hrhs_nonneg : 0 ≤ orbNorm Λ f * orbNorm Λ g :=
    mul_nonneg (orbNorm_nonneg Λ f) (orbNorm_nonneg Λ g)
  have h2 : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * ‖f u‖) * (Real.sqrt (muOrb Λ u) * ‖g u‖) ≤
      orbNorm Λ f * orbNorm Λ g := by
    nlinarith
  exact le_trans h1 h2

lemma orbNorm_add_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g : Orb r Λ → ℂ) :
    orbNorm Λ (f + g) ≤ orbNorm Λ f + orbNorm Λ g := by
  have hexp : orbInner Λ (f + g) (f + g) =
      orbInner Λ f f + orbInner Λ f g + orbInner Λ g f + orbInner Λ g g := by
    rw [orbInner_add_left, orbInner_add_right, orbInner_add_right]
    ring
  have hre : orbNormSq Λ (f + g) = orbNormSq Λ f + 2 * (orbInner Λ f g).re + orbNormSq Λ g := by
    have h := congrArg Complex.re hexp
    rw [orbInner_self, orbInner_self, orbInner_self, ← orbInner_conj_symm Λ f g] at h
    simp only [Complex.ofReal_re, Complex.add_re, RCLike.star_def, Complex.conj_re] at h
    linarith
  have hle_re : (orbInner Λ f g).re ≤ orbNorm Λ f * orbNorm Λ g :=
    le_trans (Complex.re_le_norm _) (norm_orbInner_le Λ f g)
  have hsq : (orbNorm Λ (f + g)) ^ 2 ≤ (orbNorm Λ f + orbNorm Λ g) ^ 2 := by
    rw [orbNorm_sq, hre]
    nlinarith [orbNorm_sq Λ f, orbNorm_sq Λ g]
  nlinarith [orbNorm_nonneg Λ (f + g), orbNorm_nonneg Λ f, orbNorm_nonneg Λ g]

lemma orbNorm_neg {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbNorm Λ (-f) = orbNorm Λ f := by
  simp [orbNorm, orbNormSq]

lemma orbNorm_sub_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f g : Orb r Λ → ℂ) :
    orbNorm Λ (f - g) ≤ orbNorm Λ f + orbNorm Λ g := by
  rw [sub_eq_add_neg]
  exact le_trans (orbNorm_add_le Λ f (-g)) (by rw [orbNorm_neg])

lemma orbNorm_sum_le {r : ℕ} [NeZero r] {ι : Type*} (Λ : Subgroup (ZMod r)ˣ)
    (s : Finset ι) (F : ι → Orb r Λ → ℂ) :
    orbNorm Λ (fun u => ∑ i ∈ s, F i u) ≤ ∑ i ∈ s, orbNorm Λ (F i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (orbNorm_zero Λ).le
  | @insert a s ha ih =>
      have hfun : (fun u => ∑ i ∈ insert a s, F i u) = F a + (fun u => ∑ i ∈ s, F i u) := by
        ext u
        simp [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      have htri := orbNorm_add_le Λ (F a) (fun u => ∑ i ∈ s, F i u)
      linarith

/-! ### `matC`, `Q0`, and Weighted Matrix Adjoint `orbAdj` -/

lemma matC_one {ι : Type*} [DecidableEq ι] :
    matC (1 : Matrix ι ι ℝ) = (1 : Matrix ι ι ℂ) := by
  ext u v
  by_cases h : u = v <;> simp [matC, Matrix.one_apply, h]

lemma matC_add {ι : Type*} (A B : Matrix ι ι ℝ) :
    matC (A + B) = matC A + matC B := by
  ext u v
  simp [matC]

lemma matC_sub {ι : Type*} (A B : Matrix ι ι ℝ) :
    matC (A - B) = matC A - matC B := by
  ext u v
  simp [matC]

lemma matC_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    matC (c • A) = (c : ℂ) • matC A := by
  ext u v
  simp [matC]

lemma matC_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    matC (A * B) = matC A * matC B := by
  ext u v
  simp [matC, Matrix.mul_apply]

lemma matC_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∀ t : ℕ, matC (A ^ t) = (matC A) ^ t
  | 0 => by simp [matC_one]
  | t + 1 => by rw [pow_succ, pow_succ, matC_mul, matC_pow A t]

lemma matC_mulVec_ofReal {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (matC M).mulVec (fun u => (v u : ℂ)) = fun u => ((M.mulVec v u : ℝ) : ℂ) := by
  ext u
  simp [matC, Matrix.mulVec, dotProduct]

lemma matC_Q0_mulVec {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) (u : Orb r Λ) :
    (matC (Q0 Λ)).mulVec f u = f u - ∑ v : Orb r Λ, (muOrb Λ v : ℂ) * f v := by
  rw [Q0, matC_sub, matC_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [matC, Matrix.mulVec, dotProduct]

lemma sum_muOrb_Q0_mulVec {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * (matC (Q0 Λ)).mulVec f u = 0 := by
  simp_rw [matC_Q0_mulVec, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h1 : (∑ u : Orb r Λ, (muOrb Λ u : ℂ)) = 1 := by
    exact_mod_cast sum_muOrb_eq_one Λ
  rw [h1, one_mul, sub_self]

lemma orbNormSq_Q0_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbNormSq Λ ((matC (Q0 Λ)).mulVec f) ≤ orbNormSq Λ f := by
  set c : ℂ := ∑ v : Orb r Λ, (muOrb Λ v : ℂ) * f v
  set g : Orb r Λ → ℂ := (matC (Q0 Λ)).mulVec f
  have hdecomp : f = g + fun _ => c := by
    ext u
    simp [g, matC_Q0_mulVec, c]
  have horth : orbInner Λ g (fun _ => c) = 0 := by
    unfold orbInner
    have hconj : star (∑ u : Orb r Λ, (muOrb Λ u : ℂ) * g u) = 0 := by
      rw [sum_muOrb_Q0_mulVec, star_zero]
    have hsum : ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * star (g u) = 0 := by
      simpa only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] using hconj
    rw [← Finset.sum_mul, hsum, zero_mul]
  have hexp : orbInner Λ f f = orbInner Λ g g + orbInner Λ (fun _ => c) (fun _ => c) := by
    nth_rw 1 2 [hdecomp]
    rw [orbInner_add_left, orbInner_add_right, orbInner_add_right, horth]
    have horth' : orbInner Λ (fun _ => c) g = 0 := by
      rw [← orbInner_conj_symm, horth, star_zero]
    rw [horth']
    ring
  have hre := congrArg Complex.re hexp
  rw [orbInner_self, orbInner_self, orbInner_self] at hre
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  linarith [orbNormSq_nonneg Λ (fun _ => c)]

lemma orbNorm_Q0_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (f : Orb r Λ → ℂ) :
    orbNorm Λ ((matC (Q0 Λ)).mulVec f) ≤ orbNorm Λ f :=
  Real.sqrt_le_sqrt (orbNormSq_Q0_le Λ f)

def orbAdj {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    Matrix (Orb r Λ) (Orb r Λ) ℝ :=
  fun v u => muOrb Λ u * M u v / muOrb Λ v

lemma orbInner_mulVec_eq_orbAdj {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (f g : Orb r Λ → ℂ) :
    orbInner Λ ((matC M).mulVec f) g = orbInner Λ f ((matC (orbAdj Λ M)).mulVec g) := by
  unfold orbInner
  calc
    ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * star ((matC M).mulVec f u) * g u =
        ∑ u : Orb r Λ, ∑ v : Orb r Λ, (muOrb Λ u : ℂ) * (M u v : ℂ) * star (f v) * g u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [matC, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ v : Orb r Λ, ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * (M u v : ℂ) * star (f v) * g u :=
      Finset.sum_comm
    _ = ∑ v : Orb r Λ, (muOrb Λ v : ℂ) * star (f v) * (matC (orbAdj Λ M)).mulVec g v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmu : (muOrb Λ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (muOrb_pos Λ v).ne'
      simp only [matC, orbAdj, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_div,
        Complex.ofReal_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      field_simp [hmu]

lemma orbAdj_Q0 {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    orbAdj Λ (Q0 Λ) = Q0 Λ := by
  ext v u
  have hmu : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
  simp only [orbAdj, Q0, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    field_simp [hmu]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    field_simp [hmu]
    ring

lemma orbAdj_mul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (A B : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    orbAdj Λ (A * B) = orbAdj Λ B * orbAdj Λ A := by
  ext v u
  simp only [orbAdj, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmuw : muOrb Λ w ≠ 0 := (muOrb_pos Λ w).ne'
  have hmuv : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
  field_simp [hmuw, hmuv]

lemma orbAdj_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) :
    orbAdj Λ (1 : Matrix (Orb r Λ) (Orb r Λ) ℝ) = 1 := by
  ext v u
  simp only [orbAdj, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp [(muOrb_pos Λ u).ne']
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu]

lemma orbAdj_pow {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) :
    ∀ t : ℕ, orbAdj Λ (M ^ t) = (orbAdj Λ M) ^ t
  | 0 => by simp [orbAdj_one]
  | t + 1 => by rw [pow_succ, pow_succ', orbAdj_mul, orbAdj_pow Λ M t]

lemma orbAdj_mulVec_density {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (ν : Orb r Λ → ℝ) (v : Orb r Λ) :
    (orbAdj Λ M).mulVec (fun u => ν u / muOrb Λ u) v = M.vecMul ν v / muOrb Λ v := by
  simp only [orbAdj, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
  field_simp [hmu]

lemma orbAdj_mulVec_one {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (v : Orb r Λ) :
    (orbAdj Λ M).mulVec (fun _ => (1 : ℝ)) v = M.vecMul (muOrb Λ) v / muOrb Λ v := by
  have h := orbAdj_mulVec_density Λ M (muOrb Λ) v
  have hfun : (fun u => muOrb Λ u / muOrb Λ u) = fun _ => (1 : ℝ) := by
    ext u
    exact div_self (muOrb_pos Λ u).ne'
  rwa [hfun] at h

lemma orbAdj_op_norm_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) {c : ℝ}
    (hM : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC M).mulVec f) ≤ c * orbNorm Λ f)
    (g : Orb r Λ → ℂ) :
    orbNorm Λ ((matC (orbAdj Λ M)).mulVec g) ≤ c * orbNorm Λ g := by
  set w : Orb r Λ → ℂ := (matC (orbAdj Λ M)).mulVec g
  by_cases hw : orbNorm Λ w = 0
  · rw [hw]
    have hc0 : 0 ≤ c := by
      have h1 := hM (fun _ => 1)
      have hpos : 0 < orbNorm Λ (fun _ => 1) := by
        rw [orbNorm, Real.sqrt_pos]
        have hsq : orbNormSq Λ (fun _ => (1 : ℂ)) = 1 := by
          simp [orbNormSq, sum_muOrb_eq_one]
        linarith
      nlinarith [orbNorm_nonneg Λ ((matC M).mulVec (fun _ => 1))]
    exact mul_nonneg hc0 (orbNorm_nonneg Λ g)
  · have hwpos : 0 < orbNorm Λ w := lt_of_le_of_ne (orbNorm_nonneg Λ w) (Ne.symm hw)
    have hsq : (orbNorm Λ w) ^ 2 ≤ c * orbNorm Λ w * orbNorm Λ g := by
      have hinner : orbInner Λ w w = orbInner Λ ((matC M).mulVec w) g :=
        (orbInner_mulVec_eq_orbAdj Λ M w g).symm
      have hre : orbNormSq Λ w = (orbInner Λ ((matC M).mulVec w) g).re := by
        have h := congrArg Complex.re hinner
        rw [orbInner_self, Complex.ofReal_re] at h
        exact h
      calc
        (orbNorm Λ w) ^ 2 = (orbInner Λ ((matC M).mulVec w) g).re := by
          rw [orbNorm_sq, hre]
        _ ≤ ‖orbInner Λ ((matC M).mulVec w) g‖ := Complex.re_le_norm _
        _ ≤ orbNorm Λ ((matC M).mulVec w) * orbNorm Λ g := norm_orbInner_le Λ _ _
        _ ≤ (c * orbNorm Λ w) * orbNorm Λ g :=
          mul_le_mul_of_nonneg_right (hM w) (orbNorm_nonneg Λ g)
    nlinarith

lemma op_norm_pow_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (T : Matrix (Orb r Λ) (Orb r Λ) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC T).mulVec f) ≤ c * orbNorm Λ f) :
    ∀ (t : ℕ) (f : Orb r Λ → ℂ), orbNorm Λ ((matC (T ^ t)).mulVec f) ≤ c ^ t * orbNorm Λ f
  | 0, f => by simp [matC_one]
  | t + 1, f => by
      rw [pow_succ', matC_mul, ← Matrix.mulVec_mulVec]
      calc
        orbNorm Λ ((matC T).mulVec ((matC (T ^ t)).mulVec f)) ≤
            c * orbNorm Λ ((matC (T ^ t)).mulVec f) := hT _
        _ ≤ c * (c ^ t * orbNorm Λ f) :=
          mul_le_mul_of_nonneg_left (op_norm_pow_le Λ T hc hT t f) hc
        _ = c ^ (t + 1) * orbNorm Λ f := by rw [pow_succ']; ring

/-! ### Contraction Consequences: Spectral Gap, Stationary Distribution, Defect & Mixing -/

lemma eigval_bound_of_contraction {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    (lam : ℂ) (v : Orb r Λ → ℂ) (hv : (matC M).mulVec v = lam • v)
    (hnc : ¬ ∃ d : ℂ, v = fun _ => d) : ‖lam‖ ≤ c := by
  set w : Orb r Λ → ℂ := (matC (Q0 Λ)).mulVec v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hnc
    refine ⟨∑ y : Orb r Λ, (muOrb Λ y : ℂ) * v y, ?_⟩
    ext u
    have hu := congrFun hw0 u
    simp only [w, matC_Q0_mulVec, Pi.zero_apply, sub_eq_zero] at hu
    exact hu
  have hw_pos : 0 < orbNorm Λ w :=
    lt_of_le_of_ne (orbNorm_nonneg Λ w) (Ne.symm fun h => hw_ne ((orbNorm_eq_zero_iff Λ w).1 h))
  have hTw : (matC (Q0 Λ * M * Q0 Λ)).mulVec w = lam • w := by
    have hQ : Q0 Λ * M * Q0 Λ * Q0 Λ = Q0 Λ * M := by
      rw [Matrix.mul_assoc, Q0_idem, Q0_mul_stochastic_mul_Q0 Λ hrow]
    calc
      (matC (Q0 Λ * M * Q0 Λ)).mulVec w = (matC (Q0 Λ * M * Q0 Λ * Q0 Λ)).mulVec v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← matC_mul]
      _ = (matC (Q0 Λ * M)).mulVec v := by rw [hQ]
      _ = (matC (Q0 Λ)).mulVec ((matC M).mulVec v) := by rw [matC_mul, Matrix.mulVec_mulVec]
      _ = (matC (Q0 Λ)).mulVec (lam • v) := by rw [hv]
      _ = lam • w := Matrix.mulVec_smul _ _ _
  have hbound := hT w
  rw [hTw, orbNorm_smul] at hbound
  nlinarith

lemma vecMul_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {ν : ι → ℝ}
    (hM : ∀ u v, 0 ≤ M u v) (hν : ∀ u, 0 ≤ ν u) (t : ℕ) (v : ι) :
    0 ≤ (M ^ t).vecMul ν v := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun u _ => mul_nonneg (hν u) (matrix_pow_nonneg hM t u v)

lemma vecMul_pow_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {ν : ι → ℝ}
    (hrow : ∀ u, ∑ v, M u v = 1) (hsum : ∑ u, ν u = 1) (t : ℕ) :
    ∑ v, (M ^ t).vecMul ν v = 1 := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ u, ∑ v, ν u * (M ^ t) u v = ∑ u, ν u * ∑ v, (M ^ t) u v :=
      Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ u, ν u := by simp [matrix_pow_row_sum hrow t]
    _ = 1 := hsum

lemma vecMul_pow_stationary {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : M.vecMul π = π) : ∀ t : ℕ, (M ^ t).vecMul π = π
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ, ← Matrix.vecMul_vecMul, vecMul_pow_stationary hπ t, hπ]

lemma Q0_mulVec_of_sum_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    {g : Orb r Λ → ℝ} (hg : ∑ u : Orb r Λ, muOrb Λ u * g u = 0) :
    (Q0 Λ).mulVec g = g := by
  ext u
  simp [Q0, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, hg]

lemma orbAdj_mul_Q0_eq_Tstar {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1) :
    orbAdj Λ M * Q0 Λ = orbAdj Λ (Q0 Λ * M * Q0 Λ) := by
  rw [Q0_mul_stochastic_mul_Q0 Λ hrow, orbAdj_mul, orbAdj_Q0]

lemma nu_t_defect_formula {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1) :
    let δ : Orb r Λ → ℝ := fun u => M.vecMul (muOrb Λ) u / muOrb Λ u - 1
    let Ts := orbAdj Λ (Q0 Λ * M * Q0 Λ)
    ∀ (t : ℕ) (u : Orb r Λ),
      (M ^ t).vecMul (muOrb Λ) u / muOrb Λ u - 1 = ∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ u := by
  intro δ Ts t
  induction t with
  | zero =>
      intro u
      simp [(muOrb_pos Λ u).ne']
  | succ t ih =>
      set ht : Orb r Λ → ℝ := fun u => (M ^ t).vecMul (muOrb Λ) u / muOrb Λ u - 1
      have hht_sum : ∑ u : Orb r Λ, muOrb Λ u * ht u = 0 := by
        have h1 : ∑ u : Orb r Λ, muOrb Λ u * ((M ^ t).vecMul (muOrb Λ) u / muOrb Λ u) = 1 := by
          have hcongr : ∑ u : Orb r Λ, muOrb Λ u * ((M ^ t).vecMul (muOrb Λ) u / muOrb Λ u) =
              ∑ u : Orb r Λ, (M ^ t).vecMul (muOrb Λ) u :=
            Finset.sum_congr rfl fun u _ => mul_div_cancel₀ _ (muOrb_pos Λ u).ne'
          rw [hcongr]
          exact vecMul_pow_sum_eq_one hrow (sum_muOrb_eq_one Λ) t
        simp only [ht, mul_sub, mul_one, Finset.sum_sub_distrib, h1, sum_muOrb_eq_one, sub_self]
      have hQht : (Q0 Λ).mulVec ht = ht := Q0_mulVec_of_sum_zero Λ hht_sum
      have hstep : ∀ v : Orb r Λ,
          (M ^ (t + 1)).vecMul (muOrb Λ) v / muOrb Λ v - 1 = δ v + Ts.mulVec ht v := by
        intro v
        have hvec : (M ^ (t + 1)).vecMul (muOrb Λ) = M.vecMul ((M ^ t).vecMul (muOrb Λ)) := by
          rw [pow_succ, Matrix.vecMul_vecMul]
        rw [hvec, ← orbAdj_mulVec_density Λ M ((M ^ t).vecMul (muOrb Λ)) v]
        have hdecomp : (fun u => (M ^ t).vecMul (muOrb Λ) u / muOrb Λ u) =
            (fun _ => (1 : ℝ)) + ht := by
          ext u
          simp [ht]
        rw [hdecomp, Matrix.mulVec_add, Pi.add_apply, orbAdj_mulVec_one]
        have hTs : Ts.mulVec ht = (orbAdj Λ M).mulVec ht := by
          calc
            Ts.mulVec ht = (orbAdj Λ M * Q0 Λ).mulVec ht := by
              rw [orbAdj_mul_Q0_eq_Tstar Λ M hrow]
            _ = (orbAdj Λ M).mulVec ((Q0 Λ).mulVec ht) := by rw [Matrix.mulVec_mulVec]
            _ = (orbAdj Λ M).mulVec ht := by rw [hQht]
        rw [hTs]
        dsimp only [δ]
        ring
      intro v
      rw [hstep v]
      have hht_eq : ht = fun u => ∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ u := funext ih
      rw [hht_eq]
      have hlin : Ts.mulVec (fun u => ∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ u) v =
          ∑ j ∈ Finset.range t, (Ts ^ (j + 1)).mulVec δ v := by
        simp only [Matrix.mulVec, dotProduct]
        calc
          ∑ w : Orb r Λ, Ts v w * ∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ w =
              ∑ w : Orb r Λ, ∑ j ∈ Finset.range t, Ts v w * (Ts ^ j).mulVec δ w :=
            Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
          _ = ∑ j ∈ Finset.range t, ∑ w : Orb r Λ, Ts v w * (Ts ^ j).mulVec δ w :=
            Finset.sum_comm
          _ = ∑ j ∈ Finset.range t, (Ts ^ (j + 1)).mulVec δ v := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_succ', ← Matrix.mulVec_mulVec]
            rfl
      rw [hlin, Finset.sum_range_succ']
      simp [add_comm]

lemma nu_t_defect_norm_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    (t : ℕ) :
    orbNorm Λ (fun u => (((M ^ t).vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)) ≤
      orbNorm Λ (fun u => ((M.vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)) / (1 - c) := by
  set δ : Orb r Λ → ℝ := fun u => M.vecMul (muOrb Λ) u / muOrb Λ u - 1
  set Ts := orbAdj Λ (Q0 Λ * M * Q0 Λ)
  have hTs : ∀ g : Orb r Λ → ℂ, orbNorm Λ ((matC Ts).mulVec g) ≤ c * orbNorm Λ g :=
    orbAdj_op_norm_le Λ _ hT
  have hfun : (fun u => (((M ^ t).vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)) =
      fun u => ∑ j ∈ Finset.range t, (matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ)) u := by
    ext u
    have hf := nu_t_defect_formula Λ M hrow t u
    have hfC : (((M ^ t).vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ) =
        ((∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ u : ℝ) : ℂ) := congrArg Complex.ofReal hf
    simpa only [Complex.ofReal_sum, matC_mulVec_ofReal] using hfC
  rw [hfun]
  calc
    orbNorm Λ (fun u => ∑ j ∈ Finset.range t, (matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ)) u) ≤
        ∑ j ∈ Finset.range t, orbNorm Λ ((matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ))) :=
      orbNorm_sum_le Λ (Finset.range t) _
    _ ≤ ∑ j ∈ Finset.range t, c ^ j * orbNorm Λ (fun w => (δ w : ℂ)) :=
      Finset.sum_le_sum fun j _ => op_norm_pow_le Λ Ts hc0 hTs j _
    _ = (∑ j ∈ Finset.range t, c ^ j) * orbNorm Λ (fun w => (δ w : ℂ)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (1 - c)) * orbNorm Λ (fun w => (δ w : ℂ)) := by
      have hgeom : ∑ j ∈ Finset.range t, c ^ j ≤ 1 / (1 - c) := by
        have h1 : (∑ j ∈ Finset.range t, c ^ j) * (1 - c) = 1 - c ^ t := by
          have := geom_sum_mul c t
          linarith
        have hpos : 0 < 1 - c := by linarith
        rw [le_div_iff₀ hpos, h1]
        linarith [pow_nonneg hc0 t]
      exact mul_le_mul_of_nonneg_right hgeom (orbNorm_nonneg Λ _)
    _ = orbNorm Λ (fun w => (δ w : ℂ)) / (1 - c) := by ring

lemma existsUnique_stationary_of_contraction {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hM : ∀ u v, 0 ≤ M u v) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f) :
    ∃! π : Orb r Λ → ℝ, isStationary M π := by
  set δ : Orb r Λ → ℝ := fun u => M.vecMul (muOrb Λ) u / muOrb Λ u - 1
  set Ts := orbAdj Λ (Q0 Λ * M * Q0 Λ)
  have hTs : ∀ g : Orb r Λ → ℂ, orbNorm Λ ((matC Ts).mulVec g) ≤ c * orbNorm Λ g :=
    orbAdj_op_norm_le Λ _ hT
  have hsumm : ∀ u : Orb r Λ, Summable (fun j : ℕ => (Ts ^ j).mulVec δ u) := by
    intro u
    refine Summable.of_norm_bounded (g := fun j : ℕ => (orbNorm Λ (fun w => (δ w : ℂ)) / Real.sqrt (muOrb Λ u)) * c ^ j)
      ((summable_geometric_of_lt_one hc0 hc1).mul_left _) ?_
    intro j
    have hpt := orbNorm_pointwise_le Λ ((matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ))) u
    have hnorm_eq : ‖(matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ)) u‖ = ‖(Ts ^ j).mulVec δ u‖ := by
      rw [matC_mulVec_ofReal, Complex.norm_real]
    rw [hnorm_eq] at hpt
    have hpow := op_norm_pow_le Λ Ts hc0 hTs j (fun w => (δ w : ℂ))
    have hsqpos : 0 < Real.sqrt (muOrb Λ u) := Real.sqrt_pos.2 (muOrb_pos Λ u)
    calc
      ‖(Ts ^ j).mulVec δ u‖ ≤ orbNorm Λ ((matC (Ts ^ j)).mulVec (fun w => (δ w : ℂ))) / Real.sqrt (muOrb Λ u) := hpt
      _ ≤ (c ^ j * orbNorm Λ (fun w => (δ w : ℂ))) / Real.sqrt (muOrb Λ u) :=
        div_le_div_of_nonneg_right hpow hsqpos.le
      _ = (orbNorm Λ (fun w => (δ w : ℂ)) / Real.sqrt (muOrb Λ u)) * c ^ j := by ring
  let hinf : Orb r Λ → ℝ := fun u => ∑' j : ℕ, (Ts ^ j).mulVec δ u
  let π : Orb r Λ → ℝ := fun u => muOrb Λ u * (1 + hinf u)
  have htend : ∀ u : Orb r Λ,
      Filter.Tendsto (fun t : ℕ => (M ^ t).vecMul (muOrb Λ) u) Filter.atTop (nhds (π u)) := by
    intro u
    have hrew : (fun t : ℕ => (M ^ t).vecMul (muOrb Λ) u) =
        fun t : ℕ => muOrb Λ u * (1 + ∑ j ∈ Finset.range t, (Ts ^ j).mulVec δ u) := by
      ext t
      have h := nu_t_defect_formula Λ M hrow t u
      have hmu : muOrb Λ u ≠ 0 := (muOrb_pos Λ u).ne'
      field_simp [hmu] at h ⊢
      linarith
    rw [hrew]
    exact ((hsumm u).hasSum.tendsto_sum_nat.const_add 1).const_mul (muOrb Λ u)
  have hstat : isStationary M π := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact ge_of_tendsto (htend u) (Filter.Eventually.of_forall fun t =>
        vecMul_pow_nonneg hM (fun w => (muOrb_pos Λ w).le) t u)
    · have hsum_tend := tendsto_finsetSum (Finset.univ : Finset (Orb r Λ)) (fun u _ => htend u)
      have hconst : (fun t : ℕ => ∑ u : Orb r Λ, (M ^ t).vecMul (muOrb Λ) u) = fun _ => (1 : ℝ) := by
        ext t
        exact vecMul_pow_sum_eq_one hrow (sum_muOrb_eq_one Λ) t
      rw [hconst] at hsum_tend
      exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
    · ext v
      have hlhs : Filter.Tendsto (fun t : ℕ => M.vecMul ((M ^ t).vecMul (muOrb Λ)) v)
          Filter.atTop (nhds (M.vecMul π v)) := by
        simp only [Matrix.vecMul, dotProduct]
        exact tendsto_finsetSum Finset.univ fun u _ => (htend u).mul_const (M u v)
      have hrhs : Filter.Tendsto (fun t : ℕ => (M ^ (t + 1)).vecMul (muOrb Λ) v)
          Filter.atTop (nhds (π v)) :=
        (Filter.tendsto_add_atTop_iff_nat 1).2 (htend v)
      have heq : (fun t : ℕ => M.vecMul ((M ^ t).vecMul (muOrb Λ)) v) =
          fun t : ℕ => (M ^ (t + 1)).vecMul (muOrb Λ) v := by
        ext t
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      rw [heq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
  refine ⟨π, hstat, ?_⟩
  intro π' hπ'
  set d : Orb r Λ → ℝ := fun u => (π' u - π u) / muOrb Λ u
  have hd_sum : ∑ u : Orb r Λ, muOrb Λ u * d u = 0 := by
    have hcongr : ∑ u : Orb r Λ, muOrb Λ u * d u = ∑ u : Orb r Λ, (π' u - π u) :=
      Finset.sum_congr rfl fun u _ => mul_div_cancel₀ _ (muOrb_pos Λ u).ne'
    rw [hcongr, Finset.sum_sub_distrib, hπ'.2.1, hstat.2.1, sub_self]
  have hQd : (Q0 Λ).mulVec d = d := Q0_mulVec_of_sum_zero Λ hd_sum
  have hTsd : Ts.mulVec d = d := by
    have hadj : (orbAdj Λ M).mulVec d = d := by
      ext v
      have h1 := orbAdj_mulVec_density Λ M (fun u => π' u - π u) v
      have hvec : M.vecMul (fun u => π' u - π u) = fun u => π' u - π u := by
        ext u
        simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
        have h' := congrFun hπ'.2.2 u
        have h'' := congrFun hstat.2.2 u
        simp only [Matrix.vecMul, dotProduct] at h' h''
        rw [h', h'']
      simpa [d, hvec] using h1
    calc
      Ts.mulVec d = (orbAdj Λ M * Q0 Λ).mulVec d := by rw [orbAdj_mul_Q0_eq_Tstar Λ M hrow]
      _ = (orbAdj Λ M).mulVec ((Q0 Λ).mulVec d) := by rw [Matrix.mulVec_mulVec]
      _ = (orbAdj Λ M).mulVec d := by rw [hQd]
      _ = d := hadj
  have hnorm_le := hTs (fun u => (d u : ℂ))
  rw [matC_mulVec_ofReal, hTsd] at hnorm_le
  have hnorm0 : orbNorm Λ (fun u => (d u : ℂ)) = 0 := by
    nlinarith [orbNorm_nonneg Λ (fun u => (d u : ℂ))]
  have hd0 : (fun u => (d u : ℂ)) = 0 := (orbNorm_eq_zero_iff Λ _).1 hnorm0
  ext u
  have hdu : d u = 0 := Complex.ofReal_eq_zero.1 (congrFun hd0 u)
  have hsub : π' u - π u = 0 := (div_eq_zero_iff.1 hdu).resolve_right (muOrb_pos Λ u).ne'
  linarith

lemma stationary_chi2_le_of_contraction {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc1 : c < 1)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    {π : Orb r Λ → ℝ} (hπ : isStationary M π) :
    Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2) ≤
      orbNorm Λ (fun u => ((M.vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)) / (1 - c) := by
  set hpi : Orb r Λ → ℝ := fun u => π u / muOrb Λ u - 1
  set δ : Orb r Λ → ℝ := fun u => M.vecMul (muOrb Λ) u / muOrb Λ u - 1
  set Ts := orbAdj Λ (Q0 Λ * M * Q0 Λ)
  have hsum : ∑ u : Orb r Λ, muOrb Λ u * hpi u = 0 := by
    have h1 : ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u) = 1 := by
      have hcongr : ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u) = ∑ u : Orb r Λ, π u :=
        Finset.sum_congr rfl fun u _ => mul_div_cancel₀ _ (muOrb_pos Λ u).ne'
      rw [hcongr, hπ.2.1]
    simp only [hpi, mul_sub, mul_one, Finset.sum_sub_distrib, h1, sum_muOrb_eq_one, sub_self]
  have hQ : (Q0 Λ).mulVec hpi = hpi := Q0_mulVec_of_sum_zero Λ hsum
  have heq : hpi = δ + Ts.mulVec hpi := by
    ext v
    have h1 := orbAdj_mulVec_density Λ M π v
    rw [hπ.2.2] at h1
    have hdecomp : (fun u => π u / muOrb Λ u) = (fun _ => (1 : ℝ)) + hpi := by
      ext u
      simp [hpi]
    rw [hdecomp, Matrix.mulVec_add, Pi.add_apply, orbAdj_mulVec_one] at h1
    have hTs_eq : Ts.mulVec hpi = (orbAdj Λ M).mulVec hpi := by
      calc
        Ts.mulVec hpi = (orbAdj Λ M * Q0 Λ).mulVec hpi := by
          rw [orbAdj_mul_Q0_eq_Tstar Λ M hrow]
        _ = (orbAdj Λ M).mulVec ((Q0 Λ).mulVec hpi) := by rw [Matrix.mulVec_mulVec]
        _ = (orbAdj Λ M).mulVec hpi := by rw [hQ]
    rw [hTs_eq]
    simp only [Pi.add_apply, hpi, δ]
    linarith
  have hfunC : (fun u => (hpi u : ℂ)) =
      (fun u => (δ u : ℂ)) + (matC Ts).mulVec (fun u => (hpi u : ℂ)) := by
    ext u
    rw [Pi.add_apply, matC_mulVec_ofReal, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (congrFun heq u)
  have hTs_norm : orbNorm Λ ((matC Ts).mulVec (fun u => (hpi u : ℂ))) ≤
      c * orbNorm Λ (fun u => (hpi u : ℂ)) :=
    orbAdj_op_norm_le Λ _ hT _
  have htri : orbNorm Λ (fun u => (hpi u : ℂ)) ≤
      orbNorm Λ (fun u => (δ u : ℂ)) + c * orbNorm Λ (fun u => (hpi u : ℂ)) := by
    have h1 := orbNorm_add_le Λ (fun u => (δ u : ℂ)) ((matC Ts).mulVec (fun u => (hpi u : ℂ)))
    rw [← hfunC] at h1
    linarith
  have hpos : 0 < 1 - c := by linarith
  have hgoal : orbNorm Λ (fun u => (hpi u : ℂ)) ≤ orbNorm Λ (fun u => (δ u : ℂ)) / (1 - c) := by
    rw [le_div_iff₀ hpos]
    linarith
  simpa only [orbNorm, orbNormSq_ofReal] using hgoal

lemma stationary_tv_le_half_sqrt_chi2 {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (π : Orb r Λ → ℝ) :
    (1 / 2 : ℝ) * ∑ u : Orb r Λ, |π u - muOrb Λ u| ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Orb r Λ))
    (fun u => Real.sqrt (muOrb Λ u))
    (fun u => Real.sqrt (muOrb Λ u) * |π u / muOrb Λ u - 1|)
  have hterm : ∑ u : Orb r Λ, Real.sqrt (muOrb Λ u) * (Real.sqrt (muOrb Λ u) * |π u / muOrb Λ u - 1|) =
      ∑ u : Orb r Λ, |π u - muOrb Λ u| := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
    rw [← mul_assoc, Real.mul_self_sqrt hmu.le]
    have habs : muOrb Λ u * |π u / muOrb Λ u - 1| = |muOrb Λ u * (π u / muOrb Λ u - 1)| := by
      rw [abs_mul, abs_of_pos hmu]
    rw [habs, mul_sub, mul_div_cancel₀ _ hmu.ne', mul_one]
  have h1 : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u)) ^ 2 = 1 := by
    have hcongr : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u)) ^ 2 = ∑ u : Orb r Λ, muOrb Λ u :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (muOrb_pos Λ u).le
    rw [hcongr, sum_muOrb_eq_one]
  have h2 : ∑ u : Orb r Λ, (Real.sqrt (muOrb Λ u) * |π u / muOrb Λ u - 1|) ^ 2 =
      ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, Real.sq_sqrt (muOrb_pos Λ u).le, sq_abs]
  rw [hterm, h1, h2, one_mul] at hcs
  have hsum_nonneg : 0 ≤ ∑ u : Orb r Λ, |π u - muOrb Λ u| :=
    Finset.sum_nonneg fun u _ => abs_nonneg _
  have hchi_nonneg : 0 ≤ ∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (muOrb_pos Λ u).le (sq_nonneg _)
  have hle : ∑ u : Orb r Λ, |π u - muOrb Λ u| ≤
      Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2) := by
    have hsq : (∑ u : Orb r Λ, |π u - muOrb Λ u|) ^ 2 ≤
        (Real.sqrt (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hchi_nonneg]
      exact hcs
    nlinarith [Real.sqrt_nonneg (∑ u : Orb r Λ, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2)]
  linarith

lemma pairing_diff_pow_le {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    {π : Orb r Λ → ℝ} (hπ : isStationary M π)
    (t : ℕ) (u : Orb r Λ) (f : Orb r Λ → ℝ) :
    |∑ v : Orb r Λ, ((M ^ t) u v - π v) * f v| ≤
      orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
        c ^ t * orbNorm Λ (fun v => (f v : ℂ)) := by
  set d : Orb r Λ → ℝ := fun w => ((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w
  set dC : Orb r Λ → ℂ := fun w => (d w : ℂ)
  set fC : Orb r Λ → ℂ := fun v => (f v : ℂ)
  have hpair : ∑ v : Orb r Λ, ((M ^ t) u v - π v) * f v =
      (orbInner Λ dC ((matC (M ^ t)).mulVec fC)).re := by
    have hstat_t : (M ^ t).vecMul π = π := vecMul_pow_stationary hπ.2.2 t
    have hleft : ∑ v : Orb r Λ, ((M ^ t) u v - π v) * f v =
        ∑ w : Orb r Λ, ((if w = u then (1 : ℝ) else 0) - π w) * ((M ^ t).mulVec f w) := by
      have hterm1 : ∑ v : Orb r Λ, (M ^ t) u v * f v =
          ∑ w : Orb r Λ, (if w = u then (1 : ℝ) else 0) * ((M ^ t).mulVec f w) := by
        simp [Matrix.mulVec, dotProduct]
      have hterm2 : ∑ v : Orb r Λ, π v * f v = ∑ w : Orb r Λ, π w * (M ^ t).mulVec f w := by
        calc
          ∑ v : Orb r Λ, π v * f v = ∑ v : Orb r Λ, (M ^ t).vecMul π v * f v := by
            rw [hstat_t]
          _ = ∑ v : Orb r Λ, ∑ w : Orb r Λ, π w * (M ^ t) w v * f v := by
            refine Finset.sum_congr rfl fun v _ => by
              simp [Matrix.vecMul, dotProduct, Finset.sum_mul]
          _ = ∑ w : Orb r Λ, π w * (M ^ t).mulVec f w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      simp only [sub_mul, Finset.sum_sub_distrib, hterm1, hterm2]
    rw [hleft]
    unfold orbInner
    rw [matC_mulVec_ofReal]
    simp only [dC, Complex.star_def, Complex.conj_ofReal, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [d]
    rw [mul_div_cancel₀ _ (muOrb_pos Λ w).ne']
  rw [hpair]
  cases t with
  | zero =>
      simp only [pow_zero, matC_one, Matrix.one_mulVec, mul_one]
      exact le_trans (Complex.abs_re_le_norm _) (norm_orbInner_le Λ dC fC)
  | succ t =>
      have hd_sum : ∑ w : Orb r Λ, muOrb Λ w * d w = 0 := by
        have hcongr : ∑ w : Orb r Λ, muOrb Λ w * d w =
            ∑ w : Orb r Λ, ((if w = u then (1 : ℝ) else 0) - π w) :=
          Finset.sum_congr rfl fun w _ => mul_div_cancel₀ _ (muOrb_pos Λ w).ne'
        rw [hcongr, Finset.sum_sub_distrib, hπ.2.1]
        simp
      have hQd : (matC (Q0 Λ)).mulVec dC = dC := by
        rw [matC_mulVec_ofReal, Q0_mulVec_of_sum_zero Λ hd_sum]
      have hinner_eq : orbInner Λ dC ((matC (M ^ (t + 1))).mulVec fC) =
          orbInner Λ dC ((matC ((Q0 Λ * M * Q0 Λ) ^ (t + 1))).mulVec fC) := by
        calc
          orbInner Λ dC ((matC (M ^ (t + 1))).mulVec fC) =
              orbInner Λ ((matC (Q0 Λ)).mulVec dC) ((matC (M ^ (t + 1))).mulVec fC) := by
            rw [hQd]
          _ = orbInner Λ dC ((matC (Q0 Λ)).mulVec ((matC (M ^ (t + 1))).mulVec fC)) := by
            rw [orbInner_mulVec_eq_orbAdj, orbAdj_Q0]
          _ = orbInner Λ dC ((matC (Q0 Λ * M ^ (t + 1))).mulVec fC) := by
            rw [matC_mul, Matrix.mulVec_mulVec]
          _ = orbInner Λ dC ((matC ((Q0 Λ * M * Q0 Λ) ^ (t + 1))).mulVec fC) := by
            rw [Q0_mul_pow_eq_pow_Q0_mul Λ hrow (t + 1) (by omega)]
      rw [hinner_eq]
      calc
        |(orbInner Λ dC ((matC ((Q0 Λ * M * Q0 Λ) ^ (t + 1))).mulVec fC)).re| ≤
            ‖orbInner Λ dC ((matC ((Q0 Λ * M * Q0 Λ) ^ (t + 1))).mulVec fC)‖ :=
          Complex.abs_re_le_norm _
        _ ≤ orbNorm Λ dC * orbNorm Λ ((matC ((Q0 Λ * M * Q0 Λ) ^ (t + 1))).mulVec fC) :=
          norm_orbInner_le Λ _ _
        _ ≤ orbNorm Λ dC * (c ^ (t + 1) * orbNorm Λ fC) :=
          mul_le_mul_of_nonneg_left (op_norm_pow_le Λ _ hc0 hT (t + 1) fC) (orbNorm_nonneg Λ _)
        _ = orbNorm Λ dC * c ^ (t + 1) * orbNorm Λ fC := by ring

lemma entrywise_mixing_bound_of_contraction {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    {π : Orb r Λ → ℝ} (hπ : isStationary M π)
    (t : ℕ) (u v : Orb r Λ) :
    |(M ^ t) u v - π v| ≤
      (Real.sqrt (muOrb Λ v / muOrb Λ u) +
        Real.sqrt (muOrb Λ v * ∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)) * c ^ t := by
  let f : Orb r Λ → ℝ := fun w => if w = v then 1 else 0
  have hpair := pairing_diff_pow_le Λ M hrow hc0 hT hπ t u f
  have hlhs : ∑ w : Orb r Λ, ((M ^ t) u w - π w) * f w = (M ^ t) u v - π v := by
    simp [f]
  rw [hlhs] at hpair
  have hf_norm : orbNorm Λ (fun w => (f w : ℂ)) = Real.sqrt (muOrb Λ v) := by
    rw [orbNorm, orbNormSq_ofReal]
    have hsum : ∑ w : Orb r Λ, muOrb Λ w * (f w) ^ 2 = muOrb Λ v := by
      simp [f]
    rw [hsum]
  set d1 : Orb r Λ → ℂ := fun w => (((if w = u then (1 : ℝ) else 0) / muOrb Λ w - 1 : ℝ) : ℂ)
  set d2 : Orb r Λ → ℂ := fun w => ((π w / muOrb Λ w - 1 : ℝ) : ℂ)
  have hd_eq : (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) = d1 - d2 := by
    ext w
    simp only [Pi.sub_apply, d1, d2, ← Complex.ofReal_sub]
    congr 1
    ring
  have hd1_le : orbNorm Λ d1 ≤ Real.sqrt (1 / muOrb Λ u) := by
    rw [orbNorm, orbNormSq_ofReal]
    apply Real.sqrt_le_sqrt
    have hsum : ∑ w : Orb r Λ, muOrb Λ w * ((if w = u then (1 : ℝ) else 0) / muOrb Λ w - 1) ^ 2 =
        1 / muOrb Λ u - 1 := by
      have hexp : ∀ w : Orb r Λ,
          muOrb Λ w * ((if w = u then (1 : ℝ) else 0) / muOrb Λ w - 1) ^ 2 =
            (if w = u then 1 / muOrb Λ u else 0) - 2 * (if w = u then (1 : ℝ) else 0) + muOrb Λ w := by
        intro w
        have hmu : muOrb Λ w ≠ 0 := (muOrb_pos Λ w).ne'
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte]
          field_simp [hmu]
          ring
        · simp only [hwu, ↓reduceIte]
          ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [sum_muOrb_eq_one]
      ring
    linarith
  have hd2_eq : orbNorm Λ d2 = Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2) := by
    rw [orbNorm, orbNormSq_ofReal]
  have hd_le : orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) ≤
      Real.sqrt (1 / muOrb Λ u) + Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2) := by
    rw [hd_eq, ← hd2_eq]
    have hsub := orbNorm_sub_le Λ d1 d2
    linarith
  have hmul : (Real.sqrt (1 / muOrb Λ u) +
        Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)) * Real.sqrt (muOrb Λ v) =
      Real.sqrt (muOrb Λ v / muOrb Λ u) +
        Real.sqrt (muOrb Λ v * ∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2) := by
    rw [add_mul]
    congr 1
    · rw [← Real.sqrt_mul (div_nonneg zero_le_one (muOrb_pos Λ u).le), one_div_mul_eq_div]
    · rw [← Real.sqrt_mul (Finset.sum_nonneg fun w _ => mul_nonneg (muOrb_pos Λ w).le (sq_nonneg _)),
        mul_comm]
  rw [hf_norm] at hpair
  calc
    |(M ^ t) u v - π v| ≤
        orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
          c ^ t * Real.sqrt (muOrb Λ v) := hpair
    _ = orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
          Real.sqrt (muOrb Λ v) * c ^ t := by ring
    _ ≤ (Real.sqrt (1 / muOrb Λ u) +
          Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)) *
          Real.sqrt (muOrb Λ v) * c ^ t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le (Real.sqrt_nonneg _)) (pow_nonneg hc0 t)
    _ = (Real.sqrt (muOrb Λ v / muOrb Λ u) +
          Real.sqrt (muOrb Λ v * ∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)) * c ^ t := by
      rw [hmul]

lemma tv_mixing_le_sqrt_r_mul_pow_of_contraction {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (M : Matrix (Orb r Λ) (Orb r Λ) ℝ) (hrow : ∀ u, ∑ v, M u v = 1)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hT : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * M * Q0 Λ)).mulVec f) ≤ c * orbNorm Λ f)
    {π : Orb r Λ → ℝ} (hπ : isStationary M π)
    (t : ℕ) (u : Orb r Λ) :
    (1 / 2 : ℝ) * ∑ v : Orb r Λ, |(M ^ t) u v - π v| ≤ Real.sqrt (r : ℝ) * c ^ t := by
  let f : Orb r Λ → ℝ := fun v => if π v ≤ (M ^ t) u v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  have hpair := pairing_diff_pow_le Λ M hrow hc0 hT hπ t u f
  have hlhs : ∑ v : Orb r Λ, ((M ^ t) u v - π v) * f v =
      (1 / 2 : ℝ) * ∑ v : Orb r Λ, |(M ^ t) u v - π v| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_neg (by linarith)]
      ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ v : Orb r Λ, |(M ^ t) u v - π v| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => abs_nonneg _)
  rw [hlhs, abs_of_nonneg hnonneg] at hpair
  have hf_norm : orbNorm Λ (fun v => (f v : ℂ)) = 1 / 2 := by
    rw [orbNorm, orbNormSq_ofReal]
    have hsum : ∑ v : Orb r Λ, muOrb Λ v * (f v) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have hcongr : ∑ v : Orb r Λ, muOrb Λ v * (f v) ^ 2 = ∑ v : Orb r Λ, muOrb Λ v * (1 / 2 : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [f]
        split_ifs <;> ring
      rw [hcongr, ← Finset.sum_mul, sum_muOrb_eq_one, one_mul]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hd_le : orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) ≤
      2 * Real.sqrt (r : ℝ) := by
    rw [orbNorm, orbNormSq_ofReal]
    have hsq : ∑ w : Orb r Λ, muOrb Λ w * (((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w) ^ 2 ≤
        4 * (r : ℝ) := by
      have hterm : ∀ w : Orb r Λ,
          muOrb Λ w * (((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w) ^ 2 ≤
            (r : ℝ) * ((if w = u then (1 : ℝ) else 0) ^ 2 + (π w) ^ 2) := by
        intro w
        have hmu_pos : 0 < muOrb Λ w := muOrb_pos Λ w
        have hmu_ge : 1 / (r : ℝ) ≤ muOrb Λ w := muOrb_ge_inv_r Λ w
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
        have hinv : 1 / muOrb Λ w ≤ (r : ℝ) := by
          rw [div_le_iff₀ hmu_pos]
          have h' := (div_le_iff₀ hr_pos).1 hmu_ge
          linarith
        have hsq_eq : muOrb Λ w * (((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w) ^ 2 =
            ((if w = u then (1 : ℝ) else 0) - π w) ^ 2 * (1 / muOrb Λ w) := by
          field_simp [hmu_pos.ne']
        rw [hsq_eq]
        have hsub_le : ((if w = u then (1 : ℝ) else 0) - π w) ^ 2 ≤
            (if w = u then (1 : ℝ) else 0) ^ 2 + (π w) ^ 2 := by
          have h1 : 0 ≤ (if w = u then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          nlinarith [hπ.1 w]
        calc
          ((if w = u then (1 : ℝ) else 0) - π w) ^ 2 * (1 / muOrb Λ w) ≤
              ((if w = u then (1 : ℝ) else 0) ^ 2 + (π w) ^ 2) * (r : ℝ) :=
            mul_le_mul hsub_le hinv (by positivity) (by positivity)
          _ = (r : ℝ) * ((if w = u then (1 : ℝ) else 0) ^ 2 + (π w) ^ 2) := by ring
      have hpi_sq : ∑ w : Orb r Λ, (π w) ^ 2 ≤ 1 := by
        have hle1 : ∀ w : Orb r Λ, π w ≤ 1 := fun w => by
          calc
            π w ≤ ∑ y : Orb r Λ, π y := Finset.single_le_sum (fun y _ => hπ.1 y) (Finset.mem_univ w)
            _ = 1 := hπ.2.1
        calc
          ∑ w : Orb r Λ, (π w) ^ 2 ≤ ∑ w : Orb r Λ, π w :=
            Finset.sum_le_sum fun w _ => by nlinarith [hπ.1 w, hle1 w]
          _ = 1 := hπ.2.1
      have hdelta_sq : ∑ w : Orb r Λ, (if w = u then (1 : ℝ) else 0) ^ 2 = 1 := by
        simp
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      calc
        ∑ w : Orb r Λ, muOrb Λ w * (((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w) ^ 2 ≤
            ∑ w : Orb r Λ, (r : ℝ) * ((if w = u then (1 : ℝ) else 0) ^ 2 + (π w) ^ 2) :=
          Finset.sum_le_sum fun w _ => hterm w
        _ = (r : ℝ) * (∑ w : Orb r Λ, (if w = u then (1 : ℝ) else 0) ^ 2 + ∑ w : Orb r Λ, (π w) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (r : ℝ) * (1 + 1) := by nlinarith
        _ ≤ 4 * (r : ℝ) := by linarith
    calc
      Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w) ^ 2) ≤
          Real.sqrt (4 * (r : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (r : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hf_norm] at hpair
  calc
    (1 / 2 : ℝ) * ∑ v : Orb r Λ, |(M ^ t) u v - π v| ≤
        orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
          c ^ t * (1 / 2) := hpair
    _ ≤ (2 * Real.sqrt (r : ℝ)) * c ^ t * (1 / 2) := by
      have hc_nonneg : 0 ≤ c ^ t * (1 / 2) := mul_nonneg (pow_nonneg hc0 t) (by norm_num)
      nlinarith
    _ = Real.sqrt (r : ℝ) * c ^ t := by ring

end
end QuotientRhoMixing
