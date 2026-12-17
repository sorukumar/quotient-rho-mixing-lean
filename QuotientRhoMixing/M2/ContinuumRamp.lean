/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum `min`-Rep Ramp Law and Finite-`r` Zero-In-Degree Law

Proves the helper lemmas for Theorem 4 (`min_rep_continuum_ramp_and_zero_indegree`):
- 2-step nilpotency `∫_0^1 K_p(u, v) K_p(v, w) dv = ρ_p(w)` and stationarity `ρ_p K_p = ρ_p`;
- Exact total variation `TV(ρ_p, 1) = |2p - 1| / 4` and second moment `κ(ρ_p) = 1 + (2p - 1)^2 / 3`;
- Finite-`r` column sum at `[0]` and zero-in-degree / `π([0]) = 0` law for canonicalized addends.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Elementary Indicator and Ramp Integrals on `[0, 1]` -/

lemma monotone_ite_ge (a : ℝ) : Monotone (fun v : ℝ => if a ≤ v then (1 : ℝ) else 0) := by
  intro x y hxy
  dsimp only
  split_ifs with hx hy
  · exact le_rfl
  · exact False.elim (hy (le_trans hx hxy))
  · norm_num
  · exact le_rfl

lemma antitone_ite_le (a : ℝ) : Antitone (fun v : ℝ => if v ≤ a then (1 : ℝ) else 0) := by
  intro x y hxy
  dsimp only
  split_ifs with hx hy
  · exact le_rfl
  · exact False.elim (hy (le_trans hxy hx))
  · norm_num
  · exact le_rfl

lemma intervalIntegrable_ite_ge (a : ℝ) :
    IntervalIntegrable (fun v : ℝ => if a ≤ v then (1 : ℝ) else 0) MeasureTheory.volume 0 1 :=
  (monotone_ite_ge a).intervalIntegrable

lemma intervalIntegrable_ite_le (a : ℝ) :
    IntervalIntegrable (fun v : ℝ => if v ≤ a then (1 : ℝ) else 0) MeasureTheory.volume 0 1 :=
  (antitone_ite_le a).intervalIntegrable

lemma integral_ite_ge_zero_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ v in (0 : ℝ)..1, (if a ≤ v then (1 : ℝ) else 0)) = 1 - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (monotone_ite_ge a).intervalIntegrable (monotone_ite_ge a).intervalIntegrable]
  have hleft : (∫ v in (0 : ℝ)..a, (if a ≤ v then (1 : ℝ) else 0)) = 0 := by
    have hae : ∀ᵐ v ∂MeasureTheory.volume, v ∈ Set.uIoc (0 : ℝ) a →
        (if a ≤ v then (1 : ℝ) else 0) = (0 : ℝ) := by
      have hne : ∀ᵐ v ∂MeasureTheory.volume, v ≠ a := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with v hv hmem
      rw [Set.uIoc_of_le ha0] at hmem
      have hlt : v < a := lt_of_le_of_ne hmem.2 hv
      simp [not_le.2 hlt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hright : (∫ v in a..(1 : ℝ), (if a ≤ v then (1 : ℝ) else 0)) = 1 - a := by
    have hcongr : Set.EqOn (fun v : ℝ => if a ≤ v then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) (Set.uIcc a 1) := by
      intro v hv
      rw [Set.uIcc_of_le ha1] at hv
      simp [hv.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hleft, hright, zero_add]

lemma integral_ite_le_zero_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ v in (0 : ℝ)..1, (if v ≤ a then (1 : ℝ) else 0)) = a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (antitone_ite_le a).intervalIntegrable (antitone_ite_le a).intervalIntegrable]
  have hleft : (∫ v in (0 : ℝ)..a, (if v ≤ a then (1 : ℝ) else 0)) = a := by
    have hcongr : Set.EqOn (fun v : ℝ => if v ≤ a then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) (Set.uIcc 0 a) := by
      intro v hv
      rw [Set.uIcc_of_le ha0] at hv
      simp [hv.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hright : (∫ v in a..(1 : ℝ), (if v ≤ a then (1 : ℝ) else 0)) = 0 := by
    have hae : ∀ᵐ v ∂MeasureTheory.volume, v ∈ Set.uIoc a (1 : ℝ) →
        (if v ≤ a then (1 : ℝ) else 0) = (0 : ℝ) := by
      refine Filter.Eventually.of_forall fun v hv => ?_
      rw [Set.uIoc_of_le ha1] at hv
      simp [not_le.2 hv.1]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

lemma contKPlus_eq_ite_right (u v : ℝ) :
    contKPlus u v = (if u ≤ v then (1 : ℝ) else 0) + (if 1 - u ≤ v then (1 : ℝ) else 0) := by
  unfold contKPlus
  congr 1
  by_cases h : 1 ≤ u + v
  · have h' : 1 - u ≤ v := by linarith
    simp [h, h']
  · have h' : ¬ (1 - u ≤ v) := by linarith
    simp [h, h']

lemma contKPlus_eq_ite_left (v w : ℝ) :
    contKPlus v w = (if v ≤ w then (1 : ℝ) else 0) + (if 1 - w ≤ v then (1 : ℝ) else 0) := by
  unfold contKPlus
  congr 1
  by_cases h : 1 ≤ v + w
  · have h' : 1 - w ≤ v := by linarith
    simp [h, h']
  · have h' : ¬ (1 - w ≤ v) := by linarith
    simp [h, h']

lemma intervalIntegrable_contKPlus_right (u : ℝ) :
    IntervalIntegrable (fun v : ℝ => contKPlus u v) MeasureTheory.volume 0 1 := by
  simp_rw [contKPlus_eq_ite_right]
  exact (intervalIntegrable_ite_ge u).add (intervalIntegrable_ite_ge (1 - u))

lemma intervalIntegrable_contKPlus_left (w : ℝ) :
    IntervalIntegrable (fun v : ℝ => contKPlus v w) MeasureTheory.volume 0 1 := by
  simp_rw [contKPlus_eq_ite_left]
  exact (intervalIntegrable_ite_le w).add (intervalIntegrable_ite_ge (1 - w))

lemma intervalIntegrable_contKPlus_mul (u w : ℝ) :
    IntervalIntegrable (fun v : ℝ => contKPlus u v * contKPlus v w) MeasureTheory.volume 0 1 := by
  have hbdd : ∀ v : ℝ, ‖contKPlus u v‖ ≤ 2 := by
    intro v
    unfold contKPlus
    have hnn : 0 ≤ (if u ≤ v then (1 : ℝ) else 0) + (if 1 ≤ u + v then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hle : (if u ≤ v then (1 : ℝ) else 0) + (if 1 ≤ u + v then (1 : ℝ) else 0) ≤ 2 := by
      split_ifs <;> norm_num
    rw [Real.norm_of_nonneg hnn]
    exact hle
  refine ⟨?_, ?_⟩
  · exact (intervalIntegrable_contKPlus_left w).1.bdd_mul
      (intervalIntegrable_contKPlus_right u).1.aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)
  · simp [MeasureTheory.IntegrableOn]

lemma integral_contKPlus_right {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contKPlus u v) = 1 := by
  simp_rw [contKPlus_eq_ite_right]
  rw [intervalIntegral.integral_add (intervalIntegrable_ite_ge u) (intervalIntegrable_ite_ge (1 - u))]
  rw [integral_ite_ge_zero_one hu.1 hu.2,
    integral_ite_ge_zero_one (by linarith [hu.2]) (by linarith [hu.1])]
  ring

lemma integral_contKPlus_left {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contKPlus v w) = 2 * w := by
  simp_rw [contKPlus_eq_ite_left]
  rw [intervalIntegral.integral_add (intervalIntegrable_ite_le w) (intervalIntegrable_ite_ge (1 - w))]
  rw [integral_ite_le_zero_one hw.1 hw.2,
    integral_ite_ge_zero_one (by linarith [hw.2]) (by linarith [hw.1])]
  ring

lemma contKPlus_symm_left (v w : ℝ) :
    contKPlus (1 - v) w = contKPlus v w := by
  unfold contKPlus
  have h1 : (1 - v ≤ w) ↔ (1 ≤ v + w) := by constructor <;> intro h <;> linarith
  have h2 : (1 ≤ (1 - v) + w) ↔ (v ≤ w) := by constructor <;> intro h <;> linarith
  simp only [h1, h2]
  ring

lemma contKPlus_add_symm_right {u v : ℝ} (hv1 : v ≠ u) (hv2 : v ≠ 1 - u) :
    contKPlus u v + contKPlus u (1 - v) = 2 := by
  unfold contKPlus
  by_cases h1 : u ≤ v
  · have h1' : ¬ (1 ≤ u + (1 - v)) := fun hle => hv1 (by linarith)
    by_cases h2 : 1 ≤ u + v
    · have h2' : ¬ (u ≤ 1 - v) := fun hle => hv2 (by linarith)
      simp [h1, h1', h2, h2']
      norm_num
    · have h2' : u ≤ 1 - v := by linarith
      simp [h1, h1', h2, h2']
      norm_num
  · have h1' : 1 ≤ u + (1 - v) := by linarith
    by_cases h2 : 1 ≤ u + v
    · have h2' : ¬ (u ≤ 1 - v) := fun hle => hv2 (by linarith)
      simp [h1, h1', h2, h2']
      norm_num
    · have h2' : u ≤ 1 - v := by linarith
      simp [h1, h1', h2, h2']
      norm_num

lemma integral_contKPlus_mul {u w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w) = 2 * w := by
  have hsym : (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w) =
      (∫ v in (0 : ℝ)..1, contKPlus u (1 - v) * contKPlus v w) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ => contKPlus u v * contKPlus v w) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [sub_zero, sub_self] at hcomp
    calc
      (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w)
          = ∫ v in (0 : ℝ)..1, contKPlus u (1 - v) * contKPlus (1 - v) w := hcomp.symm
      _ = ∫ v in (0 : ℝ)..1, contKPlus u (1 - v) * contKPlus v w := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [contKPlus_symm_left]
  have hint1 : IntervalIntegrable (fun v : ℝ => contKPlus u v * contKPlus v w) MeasureTheory.volume 0 1 :=
    intervalIntegrable_contKPlus_mul u w
  have hint2 : IntervalIntegrable (fun v : ℝ => contKPlus u (1 - v) * contKPlus v w) MeasureTheory.volume 0 1 := by
    have hc := (hint1.comp_sub_left (1 : ℝ)).symm
    simp only [sub_zero, sub_self] at hc
    refine hc.congr fun v _ => ?_
    rw [contKPlus_symm_left]
  have htwo : 2 * (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w) = 4 * w := by
    calc
      2 * (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w)
          = (∫ v in (0 : ℝ)..1, contKPlus u v * contKPlus v w) +
            (∫ v in (0 : ℝ)..1, contKPlus u (1 - v) * contKPlus v w) := by
          rw [← hsym]; ring
      _ = ∫ v in (0 : ℝ)..1, (contKPlus u v * contKPlus v w + contKPlus u (1 - v) * contKPlus v w) :=
          (intervalIntegral.integral_add hint1 hint2).symm
      _ = ∫ v in (0 : ℝ)..1, (2 * contKPlus v w) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne1 : ∀ᵐ v ∂MeasureTheory.volume, v ≠ u := by
            rw [MeasureTheory.ae_iff]; simp
          have hne2 : ∀ᵐ v ∂MeasureTheory.volume, v ≠ 1 - u := by
            rw [MeasureTheory.ae_iff]; simp
          filter_upwards [hne1, hne2] with v hv1 hv2 _
          calc
            contKPlus u v * contKPlus v w + contKPlus u (1 - v) * contKPlus v w
                = (contKPlus u v + contKPlus u (1 - v)) * contKPlus v w := by ring
            _ = 2 * contKPlus v w := by rw [contKPlus_add_symm_right hv1 hv2]
      _ = 2 * (∫ v in (0 : ℝ)..1, contKPlus v w) := intervalIntegral.integral_const_mul _ _
      _ = 2 * (2 * w) := by rw [integral_contKPlus_left hw]
      _ = 4 * w := by ring
  linarith

lemma contKp_eq_linear (p u v : ℝ) :
    contKp p u v = 2 * (1 - p) + (2 * p - 1) * contKPlus u v := by
  unfold contKp
  ring

lemma contKp_symm_left (p v w : ℝ) :
    contKp p (1 - v) w = contKp p v w := by
  simp only [contKp_eq_linear, contKPlus_symm_left]

lemma intervalIntegrable_contKp_left (p w : ℝ) :
    IntervalIntegrable (fun v : ℝ => contKp p v w) MeasureTheory.volume 0 1 := by
  simp_rw [contKp_eq_linear]
  exact intervalIntegrable_const.add ((intervalIntegrable_contKPlus_left w).const_mul (2 * p - 1))

lemma integral_contKp_left (p : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contKp p v w) = contRamp p w := by
  simp_rw [contKp_eq_linear]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_contKPlus_left w).const_mul (2 * p - 1)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_contKPlus_left hw]
  unfold contRamp
  simp only [sub_zero, one_smul]
  ring

lemma contKp_sq_eq_contRamp (p : ℝ) {u w : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contKp p u v * contKp p v w) = contRamp p w := by
  have hexpand : ∀ v : ℝ, contKp p u v * contKp p v w =
      (2 * (1 - p)) ^ 2 + (2 * (1 - p) * (2 * p - 1)) * contKPlus u v +
      (2 * (1 - p) * (2 * p - 1)) * contKPlus v w +
      (2 * p - 1) ^ 2 * (contKPlus u v * contKPlus v w) := by
    intro v
    simp only [contKp_eq_linear]
    ring
  simp_rw [hexpand]
  have hA : IntervalIntegrable (fun _ : ℝ => (2 * (1 - p)) ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hB : IntervalIntegrable (fun v : ℝ => (2 * (1 - p) * (2 * p - 1)) * contKPlus u v) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_contKPlus_right u).const_mul _
  have hC : IntervalIntegrable (fun v : ℝ => (2 * (1 - p) * (2 * p - 1)) * contKPlus v w) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_contKPlus_left w).const_mul _
  have hD : IntervalIntegrable (fun v : ℝ => (2 * p - 1) ^ 2 * (contKPlus u v * contKPlus v w)) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_contKPlus_mul u w).const_mul _
  rw [intervalIntegral.integral_add ((hA.add hB).add hC) hD,
    intervalIntegral.integral_add (hA.add hB) hC,
    intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_contKPlus_right hu,
    integral_contKPlus_left hw,
    integral_contKPlus_mul hw]
  unfold contRamp
  simp only [sub_zero, one_smul]
  ring

lemma contRamp_stationary (p : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w) = contRamp p w := by
  have hint1 : IntervalIntegrable (fun v : ℝ => contRamp p v * contKp p v w) MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun v : ℝ => contRamp p v) := by
      unfold contRamp
      fun_prop
    exact (intervalIntegrable_contKp_left p w).continuousOn_mul hcont.continuousOn
  have hint2 : IntervalIntegrable (fun v : ℝ => contRamp p (1 - v) * contKp p v w) MeasureTheory.volume 0 1 := by
    have hc := (hint1.comp_sub_left (1 : ℝ)).symm
    simp only [sub_zero, sub_self] at hc
    refine hc.congr fun v _ => ?_
    rw [contKp_symm_left]
  have hsym : (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w) =
      (∫ v in (0 : ℝ)..1, contRamp p (1 - v) * contKp p v w) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ => contRamp p v * contKp p v w) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [sub_zero, sub_self] at hcomp
    calc
      (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w)
          = ∫ v in (0 : ℝ)..1, contRamp p (1 - v) * contKp p (1 - v) w := hcomp.symm
      _ = ∫ v in (0 : ℝ)..1, contRamp p (1 - v) * contKp p v w := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [contKp_symm_left]
  have hsum_ramp : ∀ v : ℝ, contRamp p v + contRamp p (1 - v) = 2 := by
    intro v; unfold contRamp; ring
  have htwo : 2 * (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w) = 2 * contRamp p w := by
    calc
      2 * (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w)
          = (∫ v in (0 : ℝ)..1, contRamp p v * contKp p v w) +
            (∫ v in (0 : ℝ)..1, contRamp p (1 - v) * contKp p v w) := by
          rw [← hsym]; ring
      _ = ∫ v in (0 : ℝ)..1, (contRamp p v * contKp p v w + contRamp p (1 - v) * contKp p v w) :=
          (intervalIntegral.integral_add hint1 hint2).symm
      _ = ∫ v in (0 : ℝ)..1, (2 * contKp p v w) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          calc
            contRamp p v * contKp p v w + contRamp p (1 - v) * contKp p v w
                = (contRamp p v + contRamp p (1 - v)) * contKp p v w := by ring
            _ = 2 * contKp p v w := by rw [hsum_ramp v]
      _ = 2 * (∫ v in (0 : ℝ)..1, contKp p v w) := intervalIntegral.integral_const_mul _ _
      _ = 2 * contRamp p w := by rw [integral_contKp_left p hw]
  linarith

lemma contRamp_tv (p : ℝ) :
    (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..1, |contRamp p v - 1|) = |2 * p - 1| / 4 := by
  have hrew : ∀ v : ℝ, |contRamp p v - 1| = |2 * p - 1| * |2 * v - 1| := by
    intro v
    have hsub : contRamp p v - 1 = (2 * p - 1) * (2 * v - 1) := by unfold contRamp; ring
    rw [hsub, abs_mul]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have habs_int : (∫ v in (0 : ℝ)..1, |2 * v - 1|) = 1 / 2 := by
    have hcont : Continuous (fun v : ℝ => |2 * v - 1|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hleft : (∫ v in (0 : ℝ)..(1 / 2 : ℝ), |2 * v - 1|) = 1 / 4 := by
      have hcongr : Set.EqOn (fun v : ℝ => |2 * v - 1|) (fun v : ℝ => 1 - 2 * v) (Set.uIcc 0 (1 / 2)) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le (by norm_num)] at hv
        rw [abs_of_nonpos (by linarith [hv.2])]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (1 / 2) :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun v : ℝ => 2 * v) MeasureTheory.volume 0 (1 / 2) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
    have hright : (∫ v in (1 / 2 : ℝ)..1, |2 * v - 1|) = 1 / 4 := by
      have hcongr : Set.EqOn (fun v : ℝ => |2 * v - 1|) (fun v : ℝ => 2 * v - 1) (Set.uIcc (1 / 2) 1) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le (by norm_num)] at hv
        exact abs_of_nonneg (by linarith [hv.1])
      rw [intervalIntegral.integral_congr hcongr]
      have h1 : IntervalIntegrable (fun v : ℝ => 2 * v) MeasureTheory.volume (1 / 2) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (1 / 2) 1 :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        integral_id, intervalIntegral.integral_const]
      norm_num
    rw [hleft, hright]
    norm_num
  rw [habs_int]
  ring

lemma contRamp_kappa (p : ℝ) :
    (∫ v in (0 : ℝ)..1, (contRamp p v) ^ 2) = 1 + (2 * p - 1) ^ 2 / 3 := by
  set c : ℝ := 2 * p - 1
  have hexp : ∀ v : ℝ, (contRamp p v) ^ 2 = (1 - c) ^ 2 + (4 * c * (1 - c)) * v + (4 * c ^ 2) * v ^ 2 := by
    intro v
    unfold contRamp
    change (1 + c * (2 * v - 1)) ^ 2 = _
    ring
  simp_rw [hexp]
  have hA : IntervalIntegrable (fun _ : ℝ => (1 - c) ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hB : IntervalIntegrable (fun v : ℝ => (4 * c * (1 - c)) * v) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun v : ℝ => (4 * c ^ 2) * v ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hA.add hB) hC,
    intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

/-! ### Part 2: Finite-`r` Column Sum at `[0]` and Zero-In-Degree Law -/

lemma colSum_zero_eq {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r) :
    ∑ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) =
      ((Finset.univ.filter (fun j : Fin k => -R j ∈ Set.range rep)).card : ℝ) / (k : ℝ) := by
  simp only [quotKernel, ← Finset.sum_div]
  congr 1
  have hnat : ∑ u : Orb r Λ, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card =
      (Finset.univ.filter (fun j : Fin k => -R j ∈ Set.range rep)).card := by
    calc
      ∑ u : Orb r Λ, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0)).card
          = ∑ u : Orb r Λ, ∑ j : Fin k, (if rep u = -R j then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : orbMk Λ (rep u + R j) = orbMk Λ 0 ↔ rep u = -R j := by
            rw [orbMk_eq_zero_iff, add_eq_zero_iff_eq_neg]
          simp [hiff]
      _ = ∑ j : Fin k, ∑ u : Orb r Λ, (if rep u = -R j then 1 else 0) := Finset.sum_comm
      _ = ∑ j : Fin k, (if -R j ∈ Set.range rep then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hmem : -R j ∈ Set.range rep
          · obtain ⟨u₀, hu₀⟩ := hmem
            have huniq : ∀ u : Orb r Λ, rep u = -R j ↔ u = u₀ := fun u => by
              rw [← hu₀]
              exact (rep_injective Λ hrep).eq_iff
            have hmem' : -R j ∈ Set.range rep := ⟨u₀, hu₀⟩
            simp [huniq, hmem']
          · have hnone : ∀ u : Orb r Λ, rep u ≠ -R j := fun u hu => hmem ⟨u, hu⟩
            simp [hnone, hmem]
      _ = (Finset.univ.filter (fun j : Fin k => -R j ∈ Set.range rep)).card := by
          rw [Finset.card_filter]
  exact_mod_cast hnat

lemma neg_not_mem_range_rep_of_mem_range_rep {r : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (heven : Even (Fintype.card Λ)) (hm2 : 2 ≤ Fintype.card Λ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) {x : ZMod r}
    (hx0 : x ≠ 0) (hxmem : x ∈ Set.range rep) :
    -x ∉ Set.range rep := by
  intro hneg
  obtain ⟨u₁, hu₁⟩ := hxmem
  obtain ⟨u₂, hu₂⟩ := hneg
  let g : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ heven⟩
  have hmul : mulUnit g x = -x := by
    simp [g, mulUnit]
  have horb : orbMk Λ (-x) = orbMk Λ x := by
    rw [← hmul, orbMk_mulUnit]
  have hu : u₂ = u₁ := by
    rw [← hrep u₂, ← hrep u₁, hu₂, hu₁, horb]
  have hxeq : -x = x := by
    rw [← hu₂, ← hu₁, hu]
  have htwox : (2 : ZMod r) * x = 0 := by
    have : x + x = 0 := by
      calc
        x + x = -x + x := by rw [hxeq]
        _ = 0 := neg_add_cancel x
    simpa [two_mul] using this
  have htwo0 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod_of_two_le_card Λ hm2
  exact hx0 ((mul_eq_zero.1 htwox).resolve_left htwo0)

lemma zero_indegree_of_canonical_addends {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (heven : Even m) (hm2 : 2 ≤ m)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r)
    (hR : ∀ j : Fin k, R j ≠ 0 ∧ R j ∈ Set.range rep) :
    (∀ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) = 0) ∧
    (∀ π : Orb r Λ → ℝ, (quotKernel Λ rep R).vecMul π = π → π (orbMk Λ 0) = 0) := by
  have heven' : Even (Fintype.card Λ) := hm.symm ▸ heven
  have hm2' : 2 ≤ Fintype.card Λ := hm.symm ▸ hm2
  have hzero : ∀ u : Orb r Λ, quotKernel Λ rep R u (orbMk Λ 0) = 0 := by
    intro u
    unfold quotKernel
    have hempty : Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = orbMk Λ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h0
      rw [orbMk_eq_zero_iff, add_eq_zero_iff_eq_neg] at h0
      have hnot := neg_not_mem_range_rep_of_mem_range_rep Λ heven' hm2' rep hrep (hR j).1 (hR j).2
      exact hnot ⟨u, h0⟩
    simp [hempty]
  refine ⟨hzero, ?_⟩
  intro π hπ
  have hval := congrFun hπ (orbMk Λ 0)
  rw [← hval]
  simp [Matrix.vecMul, dotProduct, hzero]

end
end QuotientRhoMixing
