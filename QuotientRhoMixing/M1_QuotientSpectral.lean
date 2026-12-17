/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Fourier
public import QuotientRhoMixing.M1.OrbL2
public import QuotientRhoMixing.M1.Operators
import Mathlib.Tactic.Linarith

/-!
# Milestone M1: Arbitrary-Section Quotient Operator Identities, `√m`-Contraction, Mixing & Stationary `χ²`

Proves Theorems 1, 2, and 3 of `Challenge.lean` with exact verbatim signatures:
1. `quotient_operator_identities`
2. `universal_section_quotient_contraction`
3. `quotient_mixing_and_stationary_chi2`
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 1 (M1).** Quotient operator factorization, column-sum defect, and `π`-free power identity. -/
theorem quotient_operator_identities {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (hk : 1 ≤ k) (R : Fin k → ZMod r) :
    let P := quotKernel Λ rep R; let Q := Q0 Λ
    (∀ (f : Orb r Λ → ℂ) (x : ZMod r), (matC P).mulVec f (orbMk Λ x) =
      symProj Λ (fun y => (secWeight Λ rep y : ℂ) * cayleyOp R (fun z => f (orbMk Λ z)) y) x) ∧
    (∀ x : ZMod r, (colDefect Λ rep R (orbMk Λ x) : ℂ) =
      symProj Λ (cayleyOp (fun j => -R j) (fun y => ((secWeight Λ rep y - 1 : ℝ) : ℂ))) x) ∧
    (∀ t : ℕ, 1 ≤ t → Q * P ^ t = (Q * P * Q) ^ t) := by
  intro P Q
  refine ⟨?_, ?_, ?_⟩
  · intro f x
    exact quotKernel_factorization Λ rep hrep R f x
  · intro x
    exact colDefect_eq_symProj_cayleyOp Λ rep hrep hk R x
  · intro t ht
    exact Q0_mul_pow_eq_pow_Q0_mul Λ (quotKernel_row_sum Λ rep hk R) t ht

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
        (∃! π : Orb r Λ → ℝ, isStationary Pm2 π))) := by
  intro P Q γ
  have hP_nonneg : ∀ u v : Orb r Λ, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u : Orb r Λ, ∑ v : Orb r Λ, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hP_contr : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec f) ≤ γ * orbNorm Λ f :=
    orbNorm_quotKernel_le Λ rep hrep R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hcard2 : 2 ≤ Fintype.card Λ := hm.symm ▸ hm2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [γ, gammaBound, hm]
  · intro f
    exact hP_contr f
  · intro hγ1
    refine ⟨?_, ?_⟩
    · intro lam v hv hnc
      exact eigval_bound_of_contraction Λ P hP_row hP_contr lam v hv hnc
    · exact existsUnique_stationary_of_contraction Λ P hP_nonneg hP_row hγ0 hγ1 hP_contr
  · intro pd hpd0 hpd1 Pm2 γm2
    have hPm2_nonneg : ∀ u v : Orb r Λ, 0 ≤ Pm2 u v := by
      intro u v
      simp only [Pm2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hP_nonneg u v))
        (mul_nonneg hpd0 (doubleKernel_nonneg Λ u v))
    have hPm2_row : ∀ u : Orb r Λ, ∑ v : Orb r Λ, Pm2 u v = 1 := by
      intro u
      simp only [Pm2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP_row u, doubleKernel_row_sum Λ u]
      ring
    have hPm2_contr : ∀ f : Orb r Λ → ℂ,
        orbNorm Λ ((matC (Q0 Λ * Pm2 * Q0 Λ)).mulVec f) ≤ γm2 * orbNorm Λ f :=
      orbNorm_Pm2_le Λ hcard2 rep hrep R pd hpd0 hpd1
    have hγm2_0 : 0 ≤ γm2 := add_nonneg (mul_nonneg (by linarith) hγ0) hpd0
    refine ⟨?_, ?_⟩
    · intro f
      exact hPm2_contr f
    · intro hγm2_1
      refine ⟨?_, ?_⟩
      · intro lam v hv hnc
        exact eigval_bound_of_contraction Λ Pm2 hPm2_row hPm2_contr lam v hv hnc
      · exact existsUnique_stationary_of_contraction Λ Pm2 hPm2_nonneg hPm2_row hγm2_0 hγm2_1 hPm2_contr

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
    (∀ t : ℕ, let νt := (P ^ t).vecMul (muOrb Λ); Real.sqrt (∑ u, muOrb Λ u * (νt u / muOrb Λ u - 1) ^ 2) ≤ ε) := by
  have _ := hm2
  intro P γ ε χ2
  have hP_row : ∀ u : Orb r Λ, ∑ v : Orb r Λ, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hP_contr : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec f) ≤ γ * orbNorm Λ f :=
    orbNorm_quotKernel_le Λ rep hrep R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hcol_le : orbNorm Λ (fun u => ((P.vecMul (muOrb Λ) u / muOrb Λ u - 1 : ℝ) : ℂ)) / (1 - γ) ≤ ε := by
    have hpos : 0 < 1 - γ := by linarith
    have hcd := colDefect_l2_le Λ rep hrep hk R
    exact div_le_div_of_nonneg_right hcd hpos.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ε, epsBound, hm, γ]
  · intro t u
    exact tv_mixing_le_sqrt_r_mul_pow_of_contraction Λ P hP_row hγ0 hP_contr hπ t u
  · intro t u v
    exact entrywise_mixing_bound_of_contraction Λ P hP_row hγ0 hP_contr hπ t u v
  · refine ⟨?_, ?_⟩
    · exact le_trans (stationary_chi2_le_of_contraction Λ P hP_row hγ hP_contr hπ) hcol_le
    · exact stationary_tv_le_half_sqrt_chi2 Λ π
  · intro t νt
    have hnu := nu_t_defect_norm_le Λ P hP_row hγ0 hγ hP_contr t
    have hle := le_trans hnu hcol_le
    simpa only [orbNorm, orbNormSq_ofReal] using hle

end
end QuotientRhoMixing
