/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Fourier
public import QuotientRhoMixing.M1.OrbL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quotient Operator Factorization, Contraction Bounds, and Column Defect

Proves the exact factorization `P = Π_sym M_{w_C} K_R |_{V_sym}`, the column defect identity
`δ_col = Π_sym K_{-R} η_C`, the universal arbitrary-section `√m · λ_Cay(R)` contraction bound,
the `doubleKernel` unitarity and M2 contraction bound, and the `L²(μ_orb)` bound on `colDefect`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### `symProj`, `secWeight`, and Quotient Operator Identities -/

lemma symProj_const {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (c : ℂ) (x : ZMod r) :
    symProj Λ (fun _ => c) x = c := by
  have hcard : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  simp [symProj, Finset.sum_const, nsmul_eq_mul, hcard]

lemma symProj_sub {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (F G : ZMod r → ℂ) (x : ZMod r) :
    symProj Λ (fun y => F y - G y) x = symProj Λ F x - symProj Λ G x := by
  simp [symProj, Finset.sum_sub_distrib, sub_div]

lemma cayleyOp_const {r k : ℕ} (hk : 1 ≤ k) (R : Fin k → ZMod r) (c : ℂ) (x : ZMod r) :
    cayleyOp R (fun _ => c) x = c := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [cayleyOp, Finset.sum_const, nsmul_eq_mul, hk0]

lemma cayleyOp_sub {r k : ℕ} (R : Fin k → ZMod r) (F G : ZMod r → ℂ) (x : ZMod r) :
    cayleyOp R (fun y => F y - G y) x = cayleyOp R F x - cayleyOp R G x := by
  simp [cayleyOp, Finset.sum_sub_distrib, sub_div]

lemma symProj_eq_orbit_avg {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (F : ZMod r → ℂ) (x : ZMod r) :
    symProj Λ F x =
      (∑ z ∈ Finset.univ.filter (fun z : ZMod r => orbMk Λ z = orbMk Λ x), F z) /
        ((Finset.univ.filter (fun z : ZMod r => orbMk Λ z = orbMk Λ x)).card : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    have hcard : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    rw [filter_orbMk_zero, Finset.sum_singleton, Finset.card_singleton]
    simp [symProj, mulUnit_zero, hcard]
  · have hu : orbMk Λ x ≠ orbMk Λ 0 := fun h => hx ((orbMk_eq_zero_iff Λ x).1 h)
    have hmap : Finset.univ.filter (fun z : ZMod r => orbMk Λ z = orbMk Λ x) =
        Finset.univ.image (fun g : Λ => mulUnit g x) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, orbMk_eq_iff]
    rw [card_orbit_ne_zero Λ hu, hmap,
      Finset.sum_image (fun g₁ _ g₂ _ h => mulUnit_injective_of_ne_zero hx h)]
    rfl

lemma symProj_secWeight_mul {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (F : ZMod r → ℂ) (x : ZMod r) :
    symProj Λ (fun y => (secWeight Λ rep y : ℂ) * F y) x = F (rep (orbMk Λ x)) := by
  have hcard : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  by_cases hx : x = 0
  · subst hx
    have h0rep : rep (orbMk Λ 0) = 0 := rep_zero_eq_zero Λ hrep
    have hmem : (0 : ZMod r) ∈ Set.range rep := ⟨orbMk Λ 0, h0rep⟩
    have hsw : secWeight Λ rep 0 = 1 := by
      simp [secWeight, hmem, card_orbit_zero]
    rw [h0rep]
    simp only [symProj, mulUnit_zero, hsw, Complex.ofReal_one, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  · have hu : orbMk Λ x ≠ orbMk Λ 0 := fun h => hx ((orbMk_eq_zero_iff Λ x).1 h)
    have hrep_eq : orbMk Λ x = orbMk Λ (rep (orbMk Λ x)) := (hrep (orbMk Λ x)).symm
    obtain ⟨g₀, hg₀⟩ := (orbMk_eq_iff_symm Λ x (rep (orbMk Λ x))).1 hrep_eq
    have hterm : ∀ g : Λ, (secWeight Λ rep (mulUnit g x) : ℂ) * F (mulUnit g x) =
        if g = g₀ then (Fintype.card Λ : ℂ) * F (rep (orbMk Λ x)) else 0 := by
      intro g
      by_cases hg : g = g₀
      · subst hg
        simp only [↓reduceIte, hg₀]
        have hmem : rep (orbMk Λ x) ∈ Set.range rep := ⟨orbMk Λ x, rfl⟩
        have hsw : secWeight Λ rep (rep (orbMk Λ x)) = (Fintype.card Λ : ℝ) := by
          simp only [secWeight, hmem, ↓reduceIte, hrep (orbMk Λ x), card_orbit_ne_zero Λ hu]
        rw [hsw]
        push_cast
        rfl
      · simp only [hg, ↓reduceIte]
        have hnotmem : mulUnit g x ∉ Set.range rep := by
          rintro ⟨w, hw⟩
          have hw_eq : w = orbMk Λ x := by
            rw [← hrep w, hw, orbMk_mulUnit]
          rw [hw_eq, ← hg₀] at hw
          exact hg (mulUnit_injective_of_ne_zero hx hw.symm)
        simp [secWeight, hnotmem]
    unfold symProj
    simp_rw [hterm]
    simp [mul_div_cancel_left₀ _ hcard]

lemma matC_quotKernel_mulVec_eq_cayleyOp {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (f : Orb r Λ → ℂ) (u : Orb r Λ) :
    (matC (quotKernel Λ rep R)).mulVec f u = cayleyOp R (fun z => f (orbMk Λ z)) (rep u) := by
  simp only [matC, quotKernel, cayleyOp, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.ofReal_div, Complex.ofReal_natCast]
  calc
    ∑ v : Orb r Λ, ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℂ) / (k : ℂ) * f v =
        (∑ v : Orb r Λ, ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℂ) * f v) / (k : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => div_mul_eq_mul_div _ _ _
    _ = (∑ v : Orb r Λ, ∑ j ∈ Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v),
          f (orbMk Λ (rep u + R j))) / (k : ℂ) := by
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v),
          f (orbMk Λ (rep u + R j)) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v), f v :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ j : Fin k, f (orbMk Λ (rep u + R j))) / (k : ℂ) := by
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun j : Fin k => orbMk Λ (rep u + R j)) (fun _ _ => Finset.mem_univ _) _

theorem quotKernel_factorization {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r)
    (f : Orb r Λ → ℂ) (x : ZMod r) :
    (matC (quotKernel Λ rep R)).mulVec f (orbMk Λ x) =
      symProj Λ (fun y => (secWeight Λ rep y : ℂ) * cayleyOp R (fun z => f (orbMk Λ z)) y) x := by
  rw [matC_quotKernel_mulVec_eq_cayleyOp, symProj_secWeight_mul Λ rep hrep]

lemma secWeight_rep {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (u : Orb r Λ) :
    secWeight Λ rep (rep u) = ((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u)).card : ℝ) := by
  have hmem : rep u ∈ Set.range rep := ⟨u, rfl⟩
  simp [secWeight, hmem, hrep u]

lemma sum_secWeight_mul {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (G : ZMod r → ℝ) :
    ∑ y : ZMod r, secWeight Λ rep y * G y =
      ∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) * G (rep u) := by
  have hsub : ∑ y : ZMod r, secWeight Λ rep y * G y =
      ∑ y ∈ Finset.univ.image rep, secWeight Λ rep y * G y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hnot : y ∉ Set.range rep := by
      rintro ⟨u, rfl⟩
      exact hy (Finset.mem_image_of_mem rep (Finset.mem_univ u))
    simp [secWeight, hnot]
  rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h => rep_injective Λ hrep h)]
  refine Finset.sum_congr rfl fun u _ => by rw [secWeight_rep Λ rep hrep u]

theorem colDefect_eq_symProj_cayleyOp {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (x : ZMod r) :
    (colDefect Λ rep R (orbMk Λ x) : ℂ) =
      symProj Λ (cayleyOp (fun j => -R j) (fun y => ((secWeight Λ rep y - 1 : ℝ) : ℂ))) x := by
  set v : Orb r Λ := orbMk Λ x
  set orbV := Finset.univ.filter (fun z : ZMod r => orbMk Λ z = v)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hcv : (orbV.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_orbit_pos Λ v).ne'
  have hreal : (quotKernel Λ rep R).vecMul (muOrb Λ) v / muOrb Λ v =
      (∑ z ∈ orbV, (∑ j : Fin k, secWeight Λ rep (z + (-R j))) / (k : ℝ)) / (orbV.card : ℝ) := by
    have hvec : (quotKernel Λ rep R).vecMul (muOrb Λ) v =
        (∑ z ∈ orbV, (∑ j : Fin k, secWeight Λ rep (z + (-R j))) / (k : ℝ)) / (r : ℝ) := by
      simp only [Matrix.vecMul, dotProduct, muOrb, quotKernel]
      calc
        ∑ u : Orb r Λ, (((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u)).card : ℝ) / (r : ℝ)) *
            (((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℝ) / (k : ℝ)) =
            (∑ u : Orb r Λ, ((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u)).card : ℝ) *
              (∑ j : Fin k, if orbMk Λ (rep u + R j) = v then (1 : ℝ) else 0) / (k : ℝ)) / (r : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hcard_eq : ((Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card : ℝ) =
              ∑ j : Fin k, if orbMk Λ (rep u + R j) = v then (1 : ℝ) else 0 := by
            simp [Finset.sum_boole]
          rw [hcard_eq]
          ring
        _ = (∑ j : Fin k, (∑ u : Orb r Λ, ((Finset.univ.filter (fun y : ZMod r => orbMk Λ y = u)).card : ℝ) *
              (if orbMk Λ (rep u + R j) = v then (1 : ℝ) else 0)) / (k : ℝ)) / (r : ℝ) := by
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
        _ = (∑ j : Fin k, (∑ z ∈ orbV, secWeight Λ rep (z + (-R j))) / (k : ℝ)) / (r : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [← sum_secWeight_mul Λ rep hrep (fun y => if orbMk Λ (y + R j) = v then (1 : ℝ) else 0)]
          have hshift := Equiv.sum_comp (Equiv.addRight (R j))
            (fun z : ZMod r => secWeight Λ rep (z + (-R j)) * if orbMk Λ z = v then (1 : ℝ) else 0)
          have hEq : ∑ y : ZMod r, secWeight Λ rep y * (if orbMk Λ (y + R j) = v then (1 : ℝ) else 0) =
              ∑ z : ZMod r, secWeight Λ rep (z + (-R j)) * (if orbMk Λ z = v then (1 : ℝ) else 0) := by
            simpa [Equiv.addRight, add_assoc] using hshift
          rw [hEq]
          simp [orbV, Finset.sum_filter]
        _ = (∑ z ∈ orbV, (∑ j : Fin k, secWeight Λ rep (z + (-R j))) / (k : ℝ)) / (r : ℝ) := by
          congr 1
          simp_rw [← Finset.sum_div]
          rw [Finset.sum_comm]
    rw [hvec, muOrb]
    change ((∑ z ∈ orbV, (∑ j : Fin k, secWeight Λ rep (z + (-R j))) / (k : ℝ)) / (r : ℝ)) /
        ((orbV.card : ℝ) / (r : ℝ)) = _
    field_simp [hr0, hcv]
  have hmain : (((quotKernel Λ rep R).vecMul (muOrb Λ) v / muOrb Λ v : ℝ) : ℂ) =
      symProj Λ (cayleyOp (fun j => -R j) (fun y => (secWeight Λ rep y : ℂ))) x := by
    rw [hreal, symProj_eq_orbit_avg]
    simp only [orbV, v, cayleyOp, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have hone : cayleyOp (fun j => -R j) (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) :=
    funext fun y => cayleyOp_const hk _ 1 y
  calc
    (colDefect Λ rep R v : ℂ) =
        (((quotKernel Λ rep R).vecMul (muOrb Λ) v / muOrb Λ v : ℝ) : ℂ) - 1 := by
      simp [colDefect]
    _ = symProj Λ (cayleyOp (fun j => -R j) (fun y => (secWeight Λ rep y : ℂ))) x -
          symProj Λ (cayleyOp (fun j => -R j) (fun _ => (1 : ℂ))) x := by
      rw [hmain, hone, symProj_const]
    _ = symProj Λ (cayleyOp (fun j => -R j) (fun y => ((secWeight Λ rep y - 1 : ℝ) : ℂ))) x := by
      rw [← symProj_sub]
      congr 1
      ext y
      rw [← cayleyOp_sub]
      simp

/-! ### Universal Arbitrary-Section `√m · λ_Cay(R)` Contraction -/

lemma gammaBound_nonneg {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (R : Fin k → ZMod r) :
    0 ≤ gammaBound Λ R :=
  mul_nonneg (Real.sqrt_nonneg _) (lambdaCay_nonneg R)

theorem orbNorm_quotKernel_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (R : Fin k → ZMod r)
    (f : Orb r Λ → ℂ) :
    orbNorm Λ ((matC (Q0 Λ * quotKernel Λ rep R * Q0 Λ)).mulVec f) ≤
      gammaBound Λ R * orbNorm Λ f := by
  set P := quotKernel Λ rep R
  set g : Orb r Λ → ℂ := (matC (Q0 Λ)).mulVec f
  set G : ZMod r → ℂ := fun x => g (orbMk Λ x)
  have hG_sum : ∑ x : ZMod r, G x = 0 := by
    rw [sum_orb_eq_sum_zmod_of_orbMk]
    have hmul : ∑ u : Orb r Λ, (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card • g u =
        (r : ℂ) * ∑ u : Orb r Λ, (muOrb Λ u : ℂ) * g u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
      simp only [muOrb, Complex.ofReal_div, Complex.ofReal_natCast, nsmul_eq_mul]
      field_simp [hr0]
    rw [hmul, sum_muOrb_Q0_mulVec, mul_zero]
  have hG_norm : (∑ x : ZMod r, ‖G x‖ ^ 2) / (r : ℝ) = orbNormSq Λ g := by
    rw [sum_orb_eq_sum_zmod_of_orbMk Λ (fun u => ‖g u‖ ^ 2)]
    simp only [nsmul_eq_mul, Finset.sum_div, orbNormSq, muOrb]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hrep_sum : ∑ u : Orb r Λ, ‖cayleyOp R G (rep u)‖ ^ 2 ≤ ∑ x : ZMod r, ‖cayleyOp R G x‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun x : ZMod r => ‖cayleyOp R G x‖ ^ 2)
      (fun u₁ _ u₂ _ h => rep_injective Λ hrep h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hsq : orbNormSq Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec f) ≤ (gammaBound Λ R) ^ 2 * orbNormSq Λ f := by
    have hstep0 : (matC (Q0 Λ * P * Q0 Λ)).mulVec f = (matC (Q0 Λ)).mulVec ((matC P).mulVec g) := by
      simp only [g, matC_mul, ← Matrix.mulVec_mulVec]
    rw [hstep0]
    calc
      orbNormSq Λ ((matC (Q0 Λ)).mulVec ((matC P).mulVec g)) ≤ orbNormSq Λ ((matC P).mulVec g) :=
        orbNormSq_Q0_le Λ _
      _ = ∑ u : Orb r Λ, muOrb Λ u * ‖cayleyOp R G (rep u)‖ ^ 2 := by
        unfold orbNormSq
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [matC_quotKernel_mulVec_eq_cayleyOp]
      _ ≤ ∑ u : Orb r Λ, ((Fintype.card Λ : ℝ) / (r : ℝ)) * ‖cayleyOp R G (rep u)‖ ^ 2 :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (muOrb_le Λ u) (sq_nonneg _)
      _ = ((Fintype.card Λ : ℝ) / (r : ℝ)) * ∑ u : Orb r Λ, ‖cayleyOp R G (rep u)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ((Fintype.card Λ : ℝ) / (r : ℝ)) * ∑ x : ZMod r, ‖cayleyOp R G x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hrep_sum (by positivity)
      _ = (Fintype.card Λ : ℝ) * ((∑ x : ZMod r, ‖cayleyOp R G x‖ ^ 2) / (r : ℝ)) := by ring
      _ ≤ (Fintype.card Λ : ℝ) * ((lambdaCay R) ^ 2 * ((∑ x : ZMod r, ‖G x‖ ^ 2) / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left (cayleyOp_l2_le_lambdaCay R G hG_sum) (Nat.cast_nonneg _)
      _ = (gammaBound Λ R) ^ 2 * orbNormSq Λ g := by
        rw [hG_norm, gammaBound, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      _ ≤ (gammaBound Λ R) ^ 2 * orbNormSq Λ f :=
        mul_le_mul_of_nonneg_left (orbNormSq_Q0_le Λ f) (sq_nonneg _)
  calc
    orbNorm Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec f) ≤ Real.sqrt ((gammaBound Λ R) ^ 2 * orbNormSq Λ f) :=
      Real.sqrt_le_sqrt hsq
    _ = gammaBound Λ R * orbNorm Λ f := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (gammaBound_nonneg Λ R), orbNorm]

/-! ### Doubling Kernel Unitarity and M2 Contraction -/

def doubleOrbFun {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) : Orb r Λ :=
  Quotient.liftOn' u (fun x : ZMod r => orbMk Λ (2 * x)) fun x y h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    apply (orbMk_eq_iff Λ _ _).2
    refine ⟨g, ?_⟩
    change ((g : (ZMod r)ˣ) : ZMod r) * (2 * y) = 2 * x
    have hg' : ((g : (ZMod r)ˣ) : ZMod r) * y = x := hg
    rw [← hg']
    ring

def invDoubleOrbFun {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) : Orb r Λ :=
  Quotient.liftOn' u (fun x : ZMod r => orbMk Λ ((2 : ZMod r)⁻¹ * x)) fun x y h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    apply (orbMk_eq_iff Λ _ _).2
    refine ⟨g, ?_⟩
    change ((g : (ZMod r)ˣ) : ZMod r) * ((2 : ZMod r)⁻¹ * y) = (2 : ZMod r)⁻¹ * x
    have hg' : ((g : (ZMod r)ˣ) : ZMod r) * y = x := hg
    rw [← hg']
    ring

lemma doubleOrbFun_mk {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (x : ZMod r) :
    doubleOrbFun Λ (orbMk Λ x) = orbMk Λ (2 * x) := rfl

def doubleOrbEquiv {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (h2 : (2 : ZMod r) ≠ 0) : Orb r Λ ≃ Orb r Λ where
  toFun := doubleOrbFun Λ
  invFun := invDoubleOrbFun Λ
  left_inv u := by
    obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
    change orbMk Λ ((2 : ZMod r)⁻¹ * (2 * x)) = orbMk Λ x
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  right_inv u := by
    obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
    change orbMk Λ (2 * ((2 : ZMod r)⁻¹ * x)) = orbMk Λ x
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]

lemma doubleKernel_eq_ite {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (u v : Orb r Λ) :
    doubleKernel Λ u v = if doubleOrbFun Λ u = v then 1 else 0 := by
  unfold doubleKernel
  have hiff : (∃ x : ZMod r, orbMk Λ x = u ∧ orbMk Λ (2 * x) = v) ↔ doubleOrbFun Λ u = v := by
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact hx
    · intro h
      obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
      exact ⟨x, rfl, h⟩
  simp [hiff]

lemma doubleKernel_nonneg {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (u v : Orb r Λ) :
    0 ≤ doubleKernel Λ u v := by
  rw [doubleKernel_eq_ite]
  split_ifs <;> norm_num

lemma doubleKernel_row_sum {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (u : Orb r Λ) :
    ∑ v : Orb r Λ, doubleKernel Λ u v = 1 := by
  simp [doubleKernel_eq_ite]

lemma muOrb_doubleOrbFun {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (h2 : (2 : ZMod r) ≠ 0) (u : Orb r Λ) :
    muOrb Λ (doubleOrbFun Λ u) = muOrb Λ u := by
  obtain ⟨x, rfl⟩ := orbMk_surjective Λ u
  rw [doubleOrbFun_mk]
  by_cases hx : x = 0
  · subst hx
    simp
  · have h2x : (2 : ZMod r) * x ≠ 0 := mul_ne_zero h2 hx
    have hu1 : orbMk Λ (2 * x) ≠ orbMk Λ 0 := fun h => h2x ((orbMk_eq_zero_iff Λ _).1 h)
    have hu2 : orbMk Λ x ≠ orbMk Λ 0 := fun h => hx ((orbMk_eq_zero_iff Λ _).1 h)
    rw [muOrb_ne_zero Λ hu1, muOrb_ne_zero Λ hu2]

lemma orbNormSq_doubleKernel {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (h2 : (2 : ZMod r) ≠ 0) (g : Orb r Λ → ℂ) :
    orbNormSq Λ ((matC (doubleKernel Λ)).mulVec g) = orbNormSq Λ g := by
  have hmv : ∀ u : Orb r Λ, (matC (doubleKernel Λ)).mulVec g u = g (doubleOrbFun Λ u) := by
    intro u
    simp only [matC, Matrix.mulVec, dotProduct, Matrix.map_apply, doubleKernel_eq_ite]
    calc
      ∑ v : Orb r Λ, Complex.ofReal (if doubleOrbFun Λ u = v then (1 : ℝ) else 0) * g v =
          ∑ v : Orb r Λ, if doubleOrbFun Λ u = v then g v else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : doubleOrbFun Λ u = v <;> simp [h]
      _ = g (doubleOrbFun Λ u) := by simp
  simp_rw [orbNormSq, hmv]
  calc
    ∑ u : Orb r Λ, muOrb Λ u * ‖g (doubleOrbFun Λ u)‖ ^ 2 =
        ∑ u : Orb r Λ, muOrb Λ (doubleOrbEquiv Λ h2 u) * ‖g (doubleOrbEquiv Λ h2 u)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      change muOrb Λ u * ‖g (doubleOrbFun Λ u)‖ ^ 2 =
        muOrb Λ (doubleOrbFun Λ u) * ‖g (doubleOrbFun Λ u)‖ ^ 2
      rw [muOrb_doubleOrbFun Λ h2 u]
    _ = ∑ v : Orb r Λ, muOrb Λ v * ‖g v‖ ^ 2 :=
      Equiv.sum_comp (doubleOrbEquiv Λ h2) (fun v => muOrb Λ v * ‖g v‖ ^ 2)

lemma orbNorm_Q0_doubleKernel_Q0_le {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (h2 : (2 : ZMod r) ≠ 0) (f : Orb r Λ → ℂ) :
    orbNorm Λ ((matC (Q0 Λ * doubleKernel Λ * Q0 Λ)).mulVec f) ≤ orbNorm Λ f := by
  have hstep : (matC (Q0 Λ * doubleKernel Λ * Q0 Λ)).mulVec f =
      (matC (Q0 Λ)).mulVec ((matC (doubleKernel Λ)).mulVec ((matC (Q0 Λ)).mulVec f)) := by
    simp only [matC_mul, ← Matrix.mulVec_mulVec]
  rw [hstep]
  apply Real.sqrt_le_sqrt
  calc
    orbNormSq Λ ((matC (Q0 Λ)).mulVec ((matC (doubleKernel Λ)).mulVec ((matC (Q0 Λ)).mulVec f))) ≤
        orbNormSq Λ ((matC (doubleKernel Λ)).mulVec ((matC (Q0 Λ)).mulVec f)) :=
      orbNormSq_Q0_le Λ _
    _ = orbNormSq Λ ((matC (Q0 Λ)).mulVec f) := orbNormSq_doubleKernel Λ h2 _
    _ ≤ orbNormSq Λ f := orbNormSq_Q0_le Λ f

theorem orbNorm_Pm2_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm2 : 2 ≤ Fintype.card Λ) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (R : Fin k → ZMod r) (pd : ℝ) (hpd0 : 0 ≤ pd) (hpd1 : pd ≤ 1) (f : Orb r Λ → ℂ) :
    let P := quotKernel Λ rep R
    let Pm2 := (1 - pd) • P + pd • doubleKernel Λ
    orbNorm Λ ((matC (Q0 Λ * Pm2 * Q0 Λ)).mulVec f) ≤
      ((1 - pd) * gammaBound Λ R + pd) * orbNorm Λ f := by
  intro P Pm2
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod_of_two_le_card Λ hm2
  have hsplit : (matC (Q0 Λ * Pm2 * Q0 Λ)).mulVec f =
      ((1 - pd : ℝ) : ℂ) • (matC (Q0 Λ * P * Q0 Λ)).mulVec f +
        (pd : ℂ) • (matC (Q0 Λ * doubleKernel Λ * Q0 Λ)).mulVec f := by
    have hmat : Q0 Λ * Pm2 * Q0 Λ =
        (1 - pd) • (Q0 Λ * P * Q0 Λ) + pd • (Q0 Λ * doubleKernel Λ * Q0 Λ) := by
      simp only [Pm2, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, matC_add, matC_smul, matC_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hsplit]
  have htri := orbNorm_add_le Λ (((1 - pd : ℝ) : ℂ) • (matC (Q0 Λ * P * Q0 Λ)).mulVec f)
    ((pd : ℂ) • (matC (Q0 Λ * doubleKernel Λ * Q0 Λ)).mulVec f)
  rw [orbNorm_smul, orbNorm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - pd), abs_of_nonneg hpd0] at htri
  have hP := orbNorm_quotKernel_le Λ rep hrep R f
  have hD := orbNorm_Q0_doubleKernel_Q0_le Λ h2 f
  nlinarith

/-! ### `L²(μ_orb)` Bound on `colDefect` -/

lemma symProj_l2_le {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (F : ZMod r → ℂ) :
    orbNormSq Λ (fun u => symProj Λ F (rep u)) ≤ (∑ x : ZMod r, ‖F x‖ ^ 2) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hterm : ∀ u : Orb r Λ,
      muOrb Λ u * ‖symProj Λ F (rep u)‖ ^ 2 ≤
        (∑ z ∈ Finset.univ.filter (fun z : ZMod r => orbMk Λ z = u), ‖F z‖ ^ 2) / (r : ℝ) := by
    intro u
    set orbU := Finset.univ.filter (fun z : ZMod r => orbMk Λ z = u)
    have hc_pos : (0 : ℝ) < (orbU.card : ℝ) := Nat.cast_pos.2 (card_orbit_pos Λ u)
    have havg := symProj_eq_orbit_avg Λ F (rep u)
    rw [hrep u] at havg
    rw [havg, norm_div, Complex.norm_natCast, div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq orbU (fun _ => (1 : ℝ)) (fun z => ‖F z‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hnorm_le : ‖∑ z ∈ orbU, F z‖ ^ 2 ≤ (orbU.card : ℝ) * ∑ z ∈ orbU, ‖F z‖ ^ 2 := by
      have h1 : ‖∑ z ∈ orbU, F z‖ ≤ ∑ z ∈ orbU, ‖F z‖ := norm_sum_le _ _
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hcs
    rw [muOrb]
    have hlhs : ((orbU.card : ℝ) / (r : ℝ)) * (‖∑ z ∈ orbU, F z‖ ^ 2 / (orbU.card : ℝ) ^ 2) =
        ‖∑ z ∈ orbU, F z‖ ^ 2 / ((orbU.card : ℝ) * (r : ℝ)) := by
      field_simp [hc_pos.ne', hrpos.ne']
    rw [hlhs, div_le_div_iff₀ (mul_pos hc_pos hrpos) hrpos]
    nlinarith
  calc
    orbNormSq Λ (fun u => symProj Λ F (rep u)) ≤
        ∑ u : Orb r Λ, (∑ z ∈ Finset.univ.filter (fun z : ZMod r => orbMk Λ z = u), ‖F z‖ ^ 2) / (r : ℝ) :=
      Finset.sum_le_sum fun u _ => hterm u
    _ = (∑ u : Orb r Λ, ∑ z ∈ Finset.univ.filter (fun z : ZMod r => orbMk Λ z = u), ‖F z‖ ^ 2) / (r : ℝ) :=
      (Finset.sum_div _ _ _).symm
    _ = (∑ x : ZMod r, ‖F x‖ ^ 2) / (r : ℝ) := by
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := orbMk Λ) (fun _ _ => Finset.mem_univ _) _

lemma sum_secWeight_eq {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) :
    ∑ y : ZMod r, secWeight Λ rep y = (r : ℝ) := by
  have h := sum_secWeight_mul Λ rep hrep (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  exact_mod_cast sum_card_orbit_eq Λ

lemma sum_secWeight_sub_one_eq_zero {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) :
    ∑ y : ZMod r, ((secWeight Λ rep y - 1 : ℝ) : ℂ) = 0 := by
  rw [← Complex.ofReal_sum]
  apply Complex.ofReal_eq_zero.2
  simp [Finset.sum_sub_distrib, sum_secWeight_eq Λ rep hrep, ZMod.card]

lemma sum_secWeight_sub_one_sq {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) :
    ∑ y : ZMod r, (secWeight Λ rep y - 1) ^ 2 = ((Fintype.card Λ : ℝ) - 1) * ((r : ℝ) - 1) := by
  have hsq_sum : ∑ y : ZMod r, (secWeight Λ rep y) ^ 2 = 1 + (Fintype.card Λ : ℝ) * ((r : ℝ) - 1) := by
    have hmul := sum_secWeight_mul Λ rep hrep (secWeight Λ rep)
    have hsq1 : ∑ y : ZMod r, (secWeight Λ rep y) ^ 2 =
        ∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) ^ 2 := by
      calc
        ∑ y : ZMod r, (secWeight Λ rep y) ^ 2 = ∑ y : ZMod r, secWeight Λ rep y * secWeight Λ rep y :=
          Finset.sum_congr rfl fun y _ => sq _
        _ = ∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) *
              secWeight Λ rep (rep u) := hmul
        _ = ∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [secWeight_rep Λ rep hrep u, sq]
    rw [hsq1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (orbMk Λ 0)), card_orbit_zero]
    have hrest : ∑ u ∈ Finset.univ.erase (orbMk Λ 0),
        ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) ^ 2 =
        (Fintype.card Λ : ℝ) *
          ∑ u ∈ Finset.univ.erase (orbMk Λ 0),
            ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [card_orbit_ne_zero Λ (Finset.ne_of_mem_erase hu), sq]
    have hrest_sum : ∑ u ∈ Finset.univ.erase (orbMk Λ 0),
        ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ) = (r : ℝ) - 1 := by
      have htot : (∑ u : Orb r Λ, ((Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card : ℝ)) = (r : ℝ) := by
        exact_mod_cast sum_card_orbit_eq Λ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (orbMk Λ 0)), card_orbit_zero] at htot
      push_cast at htot
      linarith
    rw [hrest, hrest_sum]
    push_cast
    ring
  have hexp : ∑ y : ZMod r, (secWeight Λ rep y - 1) ^ 2 =
      ∑ y : ZMod r, (secWeight Λ rep y) ^ 2 - 2 * ∑ y : ZMod r, secWeight Λ rep y + (r : ℝ) := by
    have h1 : ∀ y : ZMod r, (secWeight Λ rep y - 1) ^ 2 =
        (secWeight Λ rep y) ^ 2 - 2 * secWeight Λ rep y + 1 := fun y => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [ZMod.card]
  rw [hexp, hsq_sum, sum_secWeight_eq Λ rep hrep]
  ring

theorem colDefect_l2_le {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r) :
    orbNorm Λ (fun u => (colDefect Λ rep R u : ℂ)) ≤
      Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * gammaBound Λ R := by
  set η : ZMod r → ℂ := fun y => ((secWeight Λ rep y - 1 : ℝ) : ℂ)
  have hcol_fun : (fun u => (colDefect Λ rep R u : ℂ)) =
      fun u => symProj Λ (cayleyOp (fun j => -R j) η) (rep u) := by
    ext u
    have h := colDefect_eq_symProj_cayleyOp Λ rep hrep hk R (rep u)
    rwa [hrep u] at h
  have hη_sum : ∑ y : ZMod r, η y = 0 := sum_secWeight_sub_one_eq_zero Λ rep hrep
  have hη_norm : ∑ y : ZMod r, ‖η y‖ ^ 2 = ((Fintype.card Λ : ℝ) - 1) * ((r : ℝ) - 1) := by
    have hcongr : ∑ y : ZMod r, ‖η y‖ ^ 2 = ∑ y : ZMod r, (secWeight Λ rep y - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [η, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr, sum_secWeight_sub_one_sq Λ rep hrep]
  have hm_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hm_ge1 : (1 : ℝ) ≤ (Fintype.card Λ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hsub_nonneg : 0 ≤ 1 - 1 / (Fintype.card Λ : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hm_ge1
  have hsq : orbNormSq Λ (fun u => (colDefect Λ rep R u : ℂ)) ≤
      (Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * gammaBound Λ R) ^ 2 := by
    rw [hcol_fun]
    calc
      orbNormSq Λ (fun u => symProj Λ (cayleyOp (fun j => -R j) η) (rep u)) ≤
          (∑ x : ZMod r, ‖cayleyOp (fun j => -R j) η x‖ ^ 2) / (r : ℝ) :=
        symProj_l2_le Λ rep hrep _
      _ ≤ (lambdaCay (fun j => -R j)) ^ 2 * ((∑ y : ZMod r, ‖η y‖ ^ 2) / (r : ℝ)) :=
        cayleyOp_l2_le_lambdaCay (fun j => -R j) η hη_sum
      _ = (lambdaCay R) ^ 2 * ((((Fintype.card Λ : ℝ) - 1) * ((r : ℝ) - 1)) / (r : ℝ)) := by
        rw [lambdaCay_neg, hη_norm]
      _ ≤ (lambdaCay R) ^ 2 * ((Fintype.card Λ : ℝ) - 1) := by
        have hratio : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := by
          rw [div_le_one hr_pos]
          linarith
        have hfrac : (((Fintype.card Λ : ℝ) - 1) * ((r : ℝ) - 1)) / (r : ℝ) ≤ (Fintype.card Λ : ℝ) - 1 := by
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (by linarith) hratio
        exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = (Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * gammaBound Λ R) ^ 2 := by
        rw [gammaBound, mul_pow, mul_pow, Real.sq_sqrt hsub_nonneg, Real.sq_sqrt hm_pos.le]
        field_simp [hm_pos.ne']
  calc
    orbNorm Λ (fun u => (colDefect Λ rep R u : ℂ)) ≤
        Real.sqrt ((Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * gammaBound Λ R) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 - 1 / (Fintype.card Λ : ℝ)) * gammaBound Λ R :=
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (gammaBound_nonneg Λ R))

end
end QuotientRhoMixing
