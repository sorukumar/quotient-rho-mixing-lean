/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import QuotientRhoMixing.M3.MarkovTrails
import QuotientRhoMixing.M3.TraceAndTruncation
import QuotientRhoMixing.M4.DlogRecovery
import QuotientRhoMixing.M4.Hoeffding
import QuotientRhoMixing.M4.TruncatedCoupling
import QuotientRhoMixing.M4.PaleyZygmundEngine
import QuotientRhoMixing.M4.DistinguishedPoints

/-!
# Milestone M4: Standard-Model Optimal `O(√(r/m))` Multi-Trail & DP Quotient Pollard-ρ Collision + Exact `1 - 1/r` Recovery

Proves Theorems 8 and 9 of `Challenge.lean` with exact verbatim signatures:
8. `standard_model_multitrail_quotient_rho`
9. `standard_model_dp_quotient_rho`
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 8 (M4).** Standard-model multi-trail quotient Pollard-ρ bound (zero ROM), Hoeffding `k = Θ(m ln r)`, and `1 - 1/r` recovery. -/
theorem standard_model_multitrail_quotient_rho :
    (∀ {r m k L M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ), Fintype.card Λ = m → 2 ≤ m →
      ∀ (rep : Orb r Λ → ZMod r), isSection Λ rep → 1 ≤ k → ∀ (R : Fin k → ZMod r), Function.Injective R → (∀ j, R j ≠ 0) →
      gammaBound Λ R < 1 → 2 ≤ L → 4 ≤ M → ∀ (δh : ℝ), 0 < δh → δh < 1 →
      ∀ {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k), Function.Injective ι → isBalanced φ →
        let γ := gammaBound Λ R; let ε := epsBound Λ R; let B := truncB L ε δh; let η := etaUB r m k L γ ε; let ηh := etaH L ε B
        let ρlow := (1 - η - ηh) ^ 2 - (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k L 2 γ ε + deltaRev r m k L 2 γ ε)
        let μlow := (M.choose 2 : ℝ) * ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow; let t := 4 * (L - 1)
        η + ηh < 1 → 0 < ρlow → pzLowerBound μlow (eTriple r m L M B + eCoal r m L M B) ≤
          unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) => ∃ α β : Fin M, α < β ∧ ∃ t₁ t₂ : Fin L,
            rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 α)) t₁.val = rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 β)) t₂.val)) ∧
    (∀ {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ), Fintype.card Λ = m → 2 ≤ m → 1 ≤ k → k ≤ r - 1 →
      let ΩR := Finset.univ.filter (fun R : Fin k → ZMod r => Function.Injective R ∧ ∀ j, R j ≠ 0)
      (∀ τ : ℝ, 1 / ((r : ℝ) - 1) < τ →
        ((ΩR.filter (fun R => τ ≤ lambdaCay R)).card : ℝ) / (ΩR.card : ℝ) ≤ 2 * ((r : ℝ) - 1) * Real.exp (-((k : ℝ) * (τ - 1 / ((r : ℝ) - 1)) ^ 2) / 4)) ∧
      (∀ γ₀ : ℝ, 1 / ((r : ℝ) - 1) < γ₀ / Real.sqrt (m : ℝ) →
        4 * Real.log (2 * (r : ℝ) * ((r : ℝ) - 1)) / (γ₀ / Real.sqrt (m : ℝ) - 1 / ((r : ℝ) - 1)) ^ 2 ≤ (k : ℝ) →
        1 - 1 / (r : ℝ) ≤ ((ΩR.filter (fun R => gammaBound Λ R < γ₀)).card : ℝ) / (ΩR.card : ℝ))) ∧
    (∀ {r k M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r), isSection Λ rep →
      ∀ (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k) (x₀ : Fin M → ZMod r) (α β : Fin M), α ≠ β → ∀ (t₁ t₂ : ℕ),
        rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ α)) t₁ = rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ β)) t₂ →
        unifProb (fun b₀ : Fin M → ZMod r => dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂) = 1 - 1 / (r : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r m k L M _ Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL hM δh hδ0 _ F _ _ ι φ hι hφ
      γ ε B η ηh ρlow μlow t hη_lt hρ_pos
    have hB_nn : 0 ≤ B := le_trans (by norm_num) (truncB_gt_one (by omega : 1 ≤ L) hδ0).le
    have hN_pos : (0 : ℝ) < (Fintype.card (Orb r Λ) : ℝ) := Nat.cast_pos.2 (card_orb_pos Λ)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have hp2_pos : 0 < ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow :=
      mul_pos (div_pos (pow_pos hL_pos 2) hN_pos) hρ_pos
    have hp2_le := p2_lower_bound_basic Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL hδ0 hη_lt
    have hpz := standard_model_truncated_pz Λ hm rep hk R hL hM B hB_nn ι φ hι hφ
      (fun τ₁ τ₂ => (truncVset Λ τ₁ ∩ truncVset Λ τ₂).Nonempty)
      (fun _ _ h => h) hp2_pos hp2_le
    have hμ_eq : (M.choose 2 : ℝ) * (((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow) = μlow := by
      dsimp only [μlow]; ring
    rw [hμ_eq] at hpz
    refine hpz.trans (unifProb_mono fun p ⟨α, β, hαβ, ⟨u, hu⟩⟩ => ?_)
    rcases Finset.mem_inter.1 hu with ⟨huα, huβ⟩
    rcases Finset.mem_image.1 huα with ⟨t₁, ht₁, htu₁⟩
    rcases Finset.mem_image.1 huβ with ⟨t₂, ht₂, htu₂⟩
    have ht₁_lt : t₁.val < (truncStop Λ rep R L B (polyHash ι φ p.1) (p.2 α)).val :=
      (Finset.mem_filter.1 ht₁).2
    have ht₂_lt : t₂.val < (truncStop Λ rep R L B (polyHash ι φ p.1) (p.2 β)).val :=
      (Finset.mem_filter.1 ht₂).2
    dsimp only [truncKey] at htu₁ htu₂
    rw [ite_eq_left ht₁_lt] at htu₁
    rw [ite_eq_left ht₂_lt] at htu₂
    exact ⟨α, β, hαβ, t₁, t₂, htu₁.trans htu₂.symm⟩
  · intro r m k _ Λ hm hm2 hk hkr ΩR
    refine ⟨?_, ?_⟩
    · intro τ hτ
      exact lambdaCay_tail_without_replacement Λ hm hm2 hk hkr τ hτ
    · intro γ₀ hγ₀ hk_log
      exact gammaBound_high_prob_k_log_r Λ hm hm2 hk hkr γ₀ hγ₀ hk_log
  · intro r k M _ Λ rep hrep c e d h x₀ α β hαβ t₁ t₂ hcoll
    exact dlog_exact_recovery_prob Λ rep hrep c e d h x₀ α β hαβ t₁ t₂ hcoll

/-- **Theorem 9 (M4).** Standard-model distinguished-point quotient Pollard-ρ with 2-wise independent affine DP predicate. -/
theorem standard_model_dp_quotient_rho {r m k L M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0) (hγ : gammaBound Λ R < 1)
    (hL : 2 ≤ L) (hM : 4 ≤ M) (δh : ℝ) (hδ0 : 0 < δh) (hδ1 : δh < 1)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k) (hι : Function.Injective ι) (hφ : isBalanced φ)
    (A : Finset F) (hθ : 1 / (L : ℝ) ≤ (A.card : ℝ) / (Fintype.card F : ℝ)) :
    let γ := gammaBound Λ R; let ε := epsBound Λ R; let B₂ := truncB (2 * L) ε δh; let η₂ := etaUB r m k (2 * L) γ ε; let ηh₂ := etaH (2 * L) ε B₂
    let ρdp := (1 - η₂ - ηh₂) ^ 2 - 4 * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k (2 * L) 2 γ ε + deltaRev r m k (2 * L) 2 γ ε)
    let μdp := (M.choose 2 : ℝ) * ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp; let t := 4 * (2 * L - 1)
    let pGood := unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) => dpGoodEvent Λ rep R L B₂ (polyHash ι φ p.1) p.2)
    (η₂ + ηh₂ < 1 → 0 < ρdp → pzLowerBound μdp (eTriple r m (2 * L) M B₂ + eCoal r m (2 * L) M B₂) ≤ pGood) ∧
    ((1 / (2 - 1 / (L : ℝ))) * pGood ≤
      unifProb (fun p : ((Fin t → F) × (Fin M → ZMod r)) × (F × F) => dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)) ∧
    (∀ (c : Fin t → F) (x₀ : Fin M → ZMod r),
      (∑ ab : F × F, ((Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
          affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card : ℝ)) / (Fintype.card F : ℝ) ^ 2 =
        2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ∧
      (A.card = (Fintype.card F + L - 1) / L →
        2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ≤ 2 * (M : ℝ) * (1 + (L : ℝ) / (Fintype.card F : ℝ)))) ∧
    (∀ (c_c e_c : Fin k → ZMod r) (d : ZMod r), (∀ j, R j = c_c j + d * e_c j) →
      ∀ (c : Fin t → F) (x₀ : Fin M → ZMod r) (ab : F × F) (α β : Fin M), α ≠ β → ∀ (t₁ t₂ : Fin (2 * L)),
        rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ α)) t₁.val = rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ β)) t₂.val →
        affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ α)) t₁.val) →
        unifProb (fun b₀ : Fin M → ZMod r => dlogRecovers Λ rep c_c e_c d (polyHash ι φ c) (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁.val t₂.val) = 1 - 1 / (r : ℝ)) := by
  intro γ ε B₂ η₂ ηh₂ ρdp μdp t pGood
  have _ := hδ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hη_lt hρ_pos
    have hB_nn : 0 ≤ B₂ := le_trans (by norm_num) (truncB_gt_one (by omega : 1 ≤ 2 * L) hδ0).le
    have hN_pos : (0 : ℝ) < (Fintype.card (Orb r Λ) : ℝ) := Nat.cast_pos.2 (card_orb_pos Λ)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have hp2_pos : 0 < ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp :=
      mul_pos (div_pos (pow_pos hL_pos 2) hN_pos) hρ_pos
    have hp2_le := p2_lower_bound_dp Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL hδ0 hη_lt
    have hpz := standard_model_truncated_pz Λ hm rep hk R (by omega : 2 ≤ 2 * L) hM B₂ hB_nn
      ι φ hι hφ dpTruncPair (dpTruncPair_hits Λ) hp2_pos hp2_le
    have hμ_eq : (M.choose 2 : ℝ) * (((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp) = μdp := by
      dsimp only [μdp]; ring
    rw [hμ_eq] at hpz
    refine hpz.trans_eq ?_
    exact unifProb_congr fun p =>
      (dpGoodEvent_iff_exists_dpTruncPair Λ rep R B₂ (polyHash ι φ p.1) p.2).symm
  · exact dp_detected_ge_of_good Λ rep R hL B₂ ι φ hι A hθ
  · intro c x₀
    exact dp_expected_storage Λ rep R ι φ A (by omega : 1 ≤ L) c x₀
  · intro c_c e_c d hR_eq c x₀ _ α β hαβ t₁ t₂ hcoll _
    have hR_fun : R = fun j => c_c j + d * e_c j := funext hR_eq
    rw [hR_fun] at hcoll
    exact dlog_exact_recovery_prob Λ rep hrep c_c e_c d (polyHash ι φ c) x₀ α β hαβ t₁.val t₂.val hcoll

end
end QuotientRhoMixing
