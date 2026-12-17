/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M3.PolyHash
public import QuotientRhoMixing.M3.MarkovTrails
public import QuotientRhoMixing.M3.TraceAndTruncation
public import QuotientRhoMixing.M3.Bonferroni

/-!
# Milestone M3: `𝔽_{2^s}` Polynomial `t`-Wise Independence, Exact `q`-Trail Equivalence, Hilbert–Schmidt Trace & `B`-Truncation

Proves Theorems 6 and 7 of `Challenge.lean` with exact verbatim signatures:
6. `gf2_poly_twise_indep_and_qtrail_equiv`
7. `trail_survival_truncation_and_bonferroni`
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 6 (M3).** Explicit `𝔽_{2^s}` `t`-wise independent polynomial hash and exact `q`-trail law equivalence (Lemma 4.5). -/
theorem gf2_poly_twise_indep_and_qtrail_equiv :
    (∀ (s b : ℕ), 1 ≤ s → b ≤ s → ∀ {S : Type*} [Fintype S], Fintype.card S ≤ 2 ^ s →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
        (ι : S → F) (L : F →ₗ[ZMod 2] (Fin b → ZMod 2)) (e : (Fin b → ZMod 2) ≃ Fin (2 ^ b)),
        Fintype.card F = 2 ^ s ∧ Function.Injective ι ∧ Function.Surjective L ∧
        ∀ y : Fin (2 ^ b), (Finset.univ.filter (fun z : F => e (L z) = y)).card = 2 ^ (s - b)) ∧
    (∀ {S F : Type*} [Fintype S] [Field F] [Fintype F] {k t : ℕ}, 1 ≤ k → ∀ (ι : S → F) (φ : F → Fin k),
      Function.Injective ι → isBalanced φ → ∀ (u : Fin t → S), Function.Injective u → ∀ (y : Fin t → Fin k),
        (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin t, polyHash ι φ c (u i) = y i)).card * k ^ t = (Fintype.card F) ^ t) ∧
    (∀ {r k L q t : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
       {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k),
      1 ≤ k → q * (L - 1) ≤ t → Function.Injective ι → isBalanced φ → ∀ (τ : Fin q → Fin L → Orb r Λ),
        unifProb (fun p : (Fin t → F) × (Fin q → ZMod r) => ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val = τ i s) =
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) => ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val = τ i s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s b hs hbs S _ hScard
    exact exists_gf2_field_embedding_and_proj s b hs hbs hScard
  · intro S F _ _ _ k t _ ι φ hι hφ u hu y
    exact polyHash_twise_indep ι φ hι hφ u hu y
  · intro r k L q t _ Λ rep R F _ _ ι φ hk hqt hι hφ τ
    exact qtrail_law_equiv Λ rep R ι φ hk hqt hι hφ τ

/-- **Theorem 7 (M3).** Hilbert–Schmidt trace bound, self-collision (Lemma 4.2), `B`-truncation (4.3), and Bonferroni (4.4). -/
theorem trail_survival_truncation_and_bonferroni {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0) (hγ : gammaBound Λ R < 1) :
    let P := quotKernel Λ rep R; let T := Q0 Λ * P * Q0 Λ; let γ := gammaBound Λ R; let ε := epsBound Λ R; let αr : ℝ := 1 + (2 * (m : ℝ) - 1) / (r : ℝ)
    ((∑ u, ∑ v, (muOrb Λ u / muOrb Λ v) * (T u v) ^ 2) ≤ αr * (r : ℝ) / (k : ℝ) - 1 ∧
      ∀ s : ℕ, 2 ≤ s → |Matrix.trace (T ^ s)| ≤ γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ)) ∧ Matrix.trace (P ^ s) ≤ 1 + γ ^ (s - 2) * (αr * (r : ℝ) / (k : ℝ))) ∧
    (∀ L : ℕ, 2 ≤ L → (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y), markovTrailProb Λ P y) ≤ etaUB r m k L γ ε) ∧
    (∀ (L : ℕ) (δh : ℝ), 1 ≤ L → 0 < δh → δh < 1 → let B := truncB L ε δh
      (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)), markovTrailProb Λ P y) ≤ etaH L ε B ∧ etaH L ε B ≤ δh) ∧
    (∀ (L j₁ j₂ : ℕ), 2 ≤ L → 2 ≤ j₁ → 1 ≤ j₂ → ∀ (Eok : (Fin L → Orb r Λ) → Prop), (∀ y, Eok y → Function.Injective y) →
      (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, if Eok y₁ ∧ Eok y₂ then
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ * (((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 : ℝ) else 0) ≤
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) * (deltaSame r m k L j₁ γ ε + deltaRev r m k L j₂ γ ε)) := by
  intro P T γ ε αr
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hs_norm_sq_T_le Λ hm rep hrep hk R hR_inj, ?_⟩
    intro s hs
    exact ⟨trace_pow_T_le Λ hm rep hrep hk R hR_inj hs,
      trace_pow_P_le Λ hm rep hrep hk R hR_inj hs⟩
  · intro L hL
    exact self_collision_le_etaUB Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL
  · intro L δh hL hδ0 _ B
    exact ⟨heavy_set_le_etaH Λ hm hm2 rep hrep hk R hγ hL (truncB_gt_one hL hδ0),
      etaH_truncB_le hL hδ0⟩
  · intro L j₁ j₂ hL hj₁ hj₂ Eok hEok
    exact bonferroni_double_intersection_le Λ hm hm2 rep hrep hk R hR_inj hγ hL hj₁ hj₂ Eok hEok

end
end QuotientRhoMixing
