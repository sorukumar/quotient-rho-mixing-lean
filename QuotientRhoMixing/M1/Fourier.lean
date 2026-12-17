/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Analysis on `ZMod r`

Proves additive character identities, orthogonality, Parseval's identity,
diagonalization of `cayleyOp R` by `cayleyChar R`, and mean-zero `L²` contraction by `lambdaCay R`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

private lemma exp_two_pi_I_mul_div_mod {r : ℕ} [NeZero r] (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (r : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n % r : ℕ) : ℂ) / (r : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hdiv : (n : ℂ) = ((n % r : ℕ) : ℂ) + ((n / r : ℕ) : ℂ) * (r : ℂ) := by
    have hnat : n = n % r + (n / r) * r := by
      rw [Nat.add_comm, Nat.mul_comm]
      exact (Nat.div_add_mod n r).symm
    exact_mod_cast hnat
  rw [hdiv]
  have harg : 2 * Real.pi * Complex.I * (((n % r : ℕ) : ℂ) + ((n / r : ℕ) : ℂ) * (r : ℂ)) / (r : ℂ) =
      2 * Real.pi * Complex.I * ((n % r : ℕ) : ℂ) / (r : ℂ) +
      ((n / r : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hr0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma addChar_zero_right {r : ℕ} (a : ZMod r) : addChar a 0 = 1 := by
  simp [addChar]

lemma addChar_zero_left {r : ℕ} (x : ZMod r) : addChar 0 x = 1 := by
  simp [addChar]

lemma addChar_comm {r : ℕ} (a x : ZMod r) : addChar a x = addChar x a := by
  simp [addChar, mul_comm]

lemma addChar_add {r : ℕ} [NeZero r] (a x y : ZMod r) :
    addChar a (x + y) = addChar a x * addChar a y := by
  unfold addChar
  rw [mul_add, ZMod.val_add]
  rw [← exp_two_pi_I_mul_div_mod ((a * x).val + (a * y).val)]
  rw [Nat.cast_add, mul_add, add_div, Complex.exp_add]

lemma norm_addChar {r : ℕ} (a x : ZMod r) : ‖addChar a x‖ = 1 := by
  unfold addChar
  have harg : 2 * Real.pi * Complex.I * (((a * x).val : ℕ) : ℂ) / (r : ℂ) =
      ((2 * Real.pi * (((a * x).val : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma addChar_neg {r : ℕ} [NeZero r] (a x : ZMod r) :
    addChar a (-x) = star (addChar a x) := by
  have hmul : addChar a x * addChar a (-x) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero_right]
  have hconj : addChar a x * star (addChar a x) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar]
    norm_num
  have hne : addChar a x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans hconj.symm)

lemma addChar_sub {r : ℕ} [NeZero r] (a x y : ZMod r) :
    addChar a (x - y) = addChar a x * star (addChar a y) := by
  rw [sub_eq_add_neg, addChar_add, addChar_neg]

lemma addChar_one_ne_one {r : ℕ} [NeZero r] {a : ZMod r} (ha : a ≠ 0) :
    addChar a 1 ≠ 1 := by
  intro h1
  unfold addChar at h1
  rw [mul_one, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have heqC : ((a.val : ℕ) : ℂ) = (n : ℂ) * (r : ℂ) := by
    have hmul : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((n : ℂ) * (r : ℂ)) := by
      have h' := congrArg (· * (r : ℂ)) hn
      rw [div_mul_cancel₀ _ hr0] at h'
      calc
        2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (r : ℂ) := h'
        _ = 2 * Real.pi * Complex.I * ((n : ℂ) * (r : ℂ)) := by ring
    exact mul_left_cancel₀ hpi hmul
  have heqZ : (a.val : ℤ) = n * (r : ℤ) := by
    have heqR : ((a.val : ℤ) : ℂ) = ((n * (r : ℤ) : ℤ) : ℂ) := by
      push_cast
      exact heqC
    exact Int.cast_injective heqR
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun hz => ha (by rw [← ZMod.natCast_zmod_val a, hz]; simp)
  have hlt : a.val < r := ZMod.val_lt a
  have hposZ : (0 : ℤ) < n * (r : ℤ) := by omega
  have hltZ : n * (r : ℤ) < (r : ℤ) := by omega
  have hrpos : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hn_pos : (0 : ℤ) < n := by nlinarith
  have hn_lt : n < 1 := by nlinarith
  omega

lemma sum_addChar_eq {r : ℕ} [NeZero r] (a : ZMod r) :
    ∑ x : ZMod r, addChar a x = if a = 0 then (r : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [addChar_zero_left, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift : addChar a 1 * ∑ x : ZMod r, addChar a x = ∑ x : ZMod r, addChar a x := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod r, addChar a 1 * addChar a x = ∑ x : ZMod r, addChar a (1 + x) := by
          refine Finset.sum_congr rfl fun x _ => (addChar_add a 1 x).symm
        _ = ∑ x : ZMod r, addChar a x := Equiv.sum_comp (Equiv.addLeft (1 : ZMod r)) (fun x => addChar a x)
    have hmul : (addChar a 1 - 1) * ∑ x : ZMod r, addChar a x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 (addChar_one_ne_one ha))

lemma sum_addChar_left_eq {r : ℕ} [NeZero r] (x : ZMod r) :
    ∑ a : ZMod r, addChar a x = if x = 0 then (r : ℂ) else 0 := by
  have hcongr : ∑ a : ZMod r, addChar a x = ∑ a : ZMod r, addChar x a :=
    Finset.sum_congr rfl fun a _ => addChar_comm a x
  rw [hcongr, sum_addChar_eq]

def fourierCoeff {r : ℕ} [NeZero r] (F : ZMod r → ℂ) (a : ZMod r) : ℂ :=
  (∑ x : ZMod r, F x * star (addChar a x)) / (r : ℂ)

lemma fourierCoeff_zero {r : ℕ} [NeZero r] (F : ZMod r → ℂ) :
    fourierCoeff F 0 = (∑ x : ZMod r, F x) / (r : ℂ) := by
  simp [fourierCoeff, addChar_zero_left]

lemma parseval_zmod {r : ℕ} [NeZero r] (F : ZMod r → ℂ) :
    (∑ x : ZMod r, ‖F x‖ ^ 2) / (r : ℝ) = ∑ a : ZMod r, ‖fourierCoeff F a‖ ^ 2 := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnormC]
  have hrhs : ∑ a : ZMod r, fourierCoeff F a * star (fourierCoeff F a) =
      (∑ x : ZMod r, ∑ y : ZMod r, F x * star (F y) * ∑ a : ZMod r, addChar a (y - x)) /
        ((r : ℂ) * (r : ℂ)) := by
    have hterm : ∀ a : ZMod r, fourierCoeff F a * star (fourierCoeff F a) =
        (∑ x : ZMod r, ∑ y : ZMod r, F x * star (F y) * addChar a (y - x)) / ((r : ℂ) * (r : ℂ)) := by
      intro a
      simp only [fourierCoeff, star_div₀, star_sum, star_mul', star_star, star_natCast]
      rw [div_mul_div_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [addChar_sub]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  have hinner : ∑ x : ZMod r, ∑ y : ZMod r, F x * star (F y) * ∑ a : ZMod r, addChar a (y - x) =
      (∑ x : ZMod r, F x * star (F x)) * (r : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      ∑ y : ZMod r, F x * star (F y) * ∑ a : ZMod r, addChar a (y - x) =
          ∑ y : ZMod r, if y = x then F x * star (F y) * (r : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_addChar_left_eq]
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hsub : y - x ≠ 0 := sub_ne_zero.2 hyx
          simp [hyx, hsub]
      _ = F x * star (F x) * (r : ℂ) := by simp
  rw [hinner, mul_div_mul_right _ _ hr0]

lemma fourierCoeff_cayleyOp {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) (F : ZMod r → ℂ) (a : ZMod r) :
    fourierCoeff (cayleyOp R F) a = cayleyChar R a * fourierCoeff F a := by
  unfold fourierCoeff cayleyOp cayleyChar
  have hnum : ∑ x : ZMod r, ((∑ j : Fin k, F (x + R j)) / (k : ℂ)) * star (addChar a x) =
      ((∑ j : Fin k, addChar a (R j)) / (k : ℂ)) * (∑ y : ZMod r, F y * star (addChar a y)) := by
    calc
      ∑ x : ZMod r, ((∑ j : Fin k, F (x + R j)) / (k : ℂ)) * star (addChar a x) =
          (∑ x : ZMod r, ∑ j : Fin k, F (x + R j) * star (addChar a x)) / (k : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ j : Fin k, ∑ x : ZMod r, F (x + R j) * star (addChar a x)) / (k : ℂ) := by
        rw [Finset.sum_comm]
      _ = (∑ j : Fin k, addChar a (R j) * ∑ y : ZMod r, F y * star (addChar a y)) / (k : ℂ) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hshift := Equiv.sum_comp (Equiv.addRight (R j))
          (fun y : ZMod r => F y * star (addChar a (y - R j)))
        have hEq : ∑ x : ZMod r, F (x + R j) * star (addChar a x) =
            ∑ y : ZMod r, F y * star (addChar a (y - R j)) := by
          simpa [Equiv.addRight] using hshift
        rw [hEq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [addChar_sub, star_mul', star_star]
        ring
      _ = ((∑ j : Fin k, addChar a (R j)) / (k : ℂ)) * (∑ y : ZMod r, F y * star (addChar a y)) := by
        rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [hnum, mul_div_assoc]

lemma univ_erase_zero_nonempty {r : ℕ} [Fact (Nat.Prime r)] :
    (Finset.univ.erase (0 : ZMod r)).Nonempty :=
  ⟨1, Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩⟩

lemma lambdaCay_nonneg {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) :
    0 ≤ lambdaCay R := by
  unfold lambdaCay
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (norm_nonneg (cayleyChar R a)) (Finset.le_sup' (fun b => ‖cayleyChar R b‖) ha)
  · exact le_rfl

lemma norm_cayleyChar_le_lambdaCay {r k : ℕ} [NeZero r] (R : Fin k → ZMod r)
    {a : ZMod r} (ha : a ≠ 0) : ‖cayleyChar R a‖ ≤ lambdaCay R := by
  have hmem : a ∈ Finset.univ.erase (0 : ZMod r) := Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩
  have hne : (Finset.univ.erase (0 : ZMod r)).Nonempty := ⟨a, hmem⟩
  unfold lambdaCay
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun b => ‖cayleyChar R b‖) hmem

lemma cayleyChar_neg {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) (a : ZMod r) :
    cayleyChar (fun j => -R j) a = star (cayleyChar R a) := by
  unfold cayleyChar
  simp only [star_div₀, map_sum, Complex.star_def, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [RCLike.star_def] using addChar_neg a (R j)

lemma lambdaCay_neg {r k : ℕ} [NeZero r] (R : Fin k → ZMod r) :
    lambdaCay (fun j => -R j) = lambdaCay R := by
  unfold lambdaCay
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun a _ => ?_
    rw [cayleyChar_neg, norm_star]
  · rfl

lemma cayleyOp_l2_le_lambdaCay {r k : ℕ} [NeZero r] (R : Fin k → ZMod r)
    (F : ZMod r → ℂ) (h0 : ∑ x : ZMod r, F x = 0) :
    (∑ x : ZMod r, ‖cayleyOp R F x‖ ^ 2) / (r : ℝ) ≤
      (lambdaCay R) ^ 2 * ((∑ x : ZMod r, ‖F x‖ ^ 2) / (r : ℝ)) := by
  rw [parseval_zmod (cayleyOp R F), parseval_zmod F]
  have hf0 : fourierCoeff F 0 = 0 := by
    rw [fourierCoeff_zero, h0, zero_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod r))]
  rw [← Finset.add_sum_erase _ (fun a => ‖fourierCoeff F a‖ ^ 2) (Finset.mem_univ (0 : ZMod r))]
  rw [fourierCoeff_cayleyOp, hf0, mul_zero, norm_zero, zero_pow two_ne_zero, zero_add, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [fourierCoeff_cayleyOp, norm_mul, mul_pow]
  have hle : ‖cayleyChar R a‖ ≤ lambdaCay R :=
    norm_cayleyChar_le_lambdaCay R (Finset.ne_of_mem_erase ha)
  have hsq : ‖cayleyChar R a‖ ^ 2 ≤ (lambdaCay R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end
end QuotientRhoMixing
