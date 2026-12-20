/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M2.ContinuumRamp
public import QuotientRhoMixing.M2.Obstructions
public import QuotientRhoMixing.M2.Survival

/-!
# Milestone M2: Exact `min`-rep Continuum Ramp, Zero-In-Degree Law, and Universal Fruitless-Cycle / M3 Trap Obstructions

Proves Theorems 4 and 5 of `Challenge.lean` with exact verbatim signatures:
4. `min_rep_continuum_ramp_and_zero_indegree`
5. `obstruction_fruitless_cycles_and_m3_trap`
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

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
          (∀ π : Orb r Λ → ℝ, (quotKernel Λ rep R).vecMul π = π → π (orbMk Λ 0) = 0))) := by
  refine ⟨?_, ?_⟩
  · intro p
    refine ⟨?_, contRamp_tv p, contRamp_kappa p⟩
    intro u hu w hw
    exact ⟨contKp_sq_eq_contRamp p hu hw, contRamp_stationary p hw⟩
  · intro r m k _ Λ hm heven hm2 rep hrep _ R
    refine ⟨colSum_zero_eq Λ rep hrep R, ?_⟩
    intro hR
    exact zero_indegree_of_canonical_addends Λ hm heven hm2 rep hrep R hR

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
        unifProb (fun h : H => Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ rep R h x₀ t.val)) ≤ (1 - (1 - 1 / (k : ℝ)) / (k : ℝ)) ^ K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ x₀ a₀ b₀ d c e j lam
    exact universal_fruitless_2l_cycles Λ hm hm_even ℓ hℓ x₀ a₀ b₀ d c e j lam
  · intro R hR_inv
    refine ⟨fun rep₁ rep₂ h1 h2 => m3_rep_independent Λ R hR_inv rep₁ rep₂ h1 h2, ?_⟩
    intro rep hrep
    refine ⟨fun u v => m3_reversible Λ hm hm_even R hR_inv rep hrep u v,
      m3_stationary_muOrb Λ hm hm_even hk R hR_inv rep hrep, ?_⟩
    intro a fa
    obtain ⟨hfa0, heig⟩ := m3_fourier_eigenvec Λ R hR_inv rep hrep a
    exact ⟨m3_cayleyChar_im_zero Λ hm hm_even R hR_inv a, hfa0, heig⟩
  · intro x₀ a₀ b₀ d c e hce R
    refine ⟨fun j₀ g₁ => m3_fruitless_2cycle Λ hm hm_even x₀ a₀ b₀ d c e hce j₀ g₁,
      fun j₀ j₁ g₁ g₂ g₃ => m3_fruitless_4cycle Λ hm hm_even x₀ a₀ b₀ d c e hce j₀ j₁ g₁ g₂ g₃⟩
  · intro R _ _ K x₀ Sec H
    refine ⟨survival_step_rand_rep Λ hm hm_even hm2 hk R K x₀, ?_⟩
    intro hR_sym rep hrep
    exact survival_step_m3 Λ hm hm_even hk R hR_sym rep hrep K x₀

end
end QuotientRhoMixing
