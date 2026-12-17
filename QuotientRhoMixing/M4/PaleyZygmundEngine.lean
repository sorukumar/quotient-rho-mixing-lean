/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M4.TruncatedCoupling
import QuotientRhoMixing.M3.MarkovTrails
import QuotientRhoMixing.M3.TraceAndTruncation
import QuotientRhoMixing.M3.Bonferroni
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Standard-Model Paley–Zygmund Engine & Basic / DP `p_2` Lower Bounds

Proves:
1. Monotone Paley–Zygmund inequality (`paley_zygmund_monotone`) for nonnegative finite random
   variables.
2. Exact unordered-pair second-moment decomposition into diagonal (`C(M, 2)`), shared-trail
   triples (`≤ M(M-1)(M-2)`), and disjoint pairs (`C(M, 2) * C(M - 2, 2)`), without requiring
   symmetry of the pair indicator.
3. Unified standard-model truncated Paley–Zygmund theorem (`standard_model_truncated_pz`)
   under `polyHash` with `t = 4(L_tot - 1)`.
4. Explicit `p_2` lower bounds for both Basic multi-trail (Theorem 8.1) and Distinguished-Point
   multi-trail (Theorem 9.1, closing the post-`L` tail-hit edge case via
   `1{w₁ ≥ 1 ∧ w₂ = 0} ≥ w₁ - C(w₁ + w₂, 2)`).
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Monotone Paley–Zygmund & Pair Combinatorics -/

/-- Monotone Paley–Zygmund lower bound on finite uniform probability spaces. -/
lemma paley_zygmund_monotone {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (_hZ_nn : ∀ ω, 0 ≤ Z ω)
    (E : Ω → Prop) (hE_supp : ∀ ω, ¬ E ω → Z ω = 0)
    {μ_low Ecov : ℝ} (hμ_pos : 0 < μ_low) (hEcov_nn : 0 ≤ Ecov)
    (h1 : μ_low ≤ (∑ ω : Ω, Z ω) / (Fintype.card Ω : ℝ))
    (h2 : (∑ ω : Ω, (Z ω) ^ 2) / (Fintype.card Ω : ℝ) ≤
      (∑ ω : Ω, Z ω) / (Fintype.card Ω : ℝ) +
      ((∑ ω : Ω, Z ω) / (Fintype.card Ω : ℝ)) ^ 2 + Ecov) :
    pzLowerBound μ_low Ecov ≤ unifProb E := by
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  set μ : ℝ := (∑ ω : Ω, Z ω) / N
  set M₂ : ℝ := (∑ ω : Ω, (Z ω) ^ 2) / N
  have hμ_ge : μ_low ≤ μ := h1
  have hμ_gt : 0 < μ := lt_of_lt_of_le hμ_pos hμ_ge
  let S : Finset Ω := Finset.univ.filter E
  have hsum_eq : ∑ ω : Ω, Z ω = ∑ ω ∈ S, Z ω := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun ω _ hω =>
      hE_supp ω (fun hE => hω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩))
  have hcs : (∑ ω : Ω, Z ω) ^ 2 ≤ (S.card : ℝ) * ∑ ω : Ω, (Z ω) ^ 2 := by
    rw [hsum_eq]
    calc
      (∑ ω ∈ S, Z ω) ^ 2 ≤ (S.card : ℝ) * ∑ ω ∈ S, (Z ω) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (S.card : ℝ) * ∑ ω : Ω, (Z ω) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hcs_prob : μ ^ 2 ≤ unifProb E * M₂ := by
    have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
    have hdiv := div_le_div_of_nonneg_right hcs hN2_pos.le
    have hlhs : (∑ ω : Ω, Z ω) ^ 2 / N ^ 2 = μ ^ 2 := by
      dsimp only [μ]; rw [div_pow]
    have hrhs : (S.card : ℝ) * (∑ ω : Ω, (Z ω) ^ 2) / N ^ 2 = unifProb E * M₂ := by
      unfold unifProb
      dsimp only [S, M₂, N]
      field_simp [hN_ne]
    rwa [hlhs, hrhs] at hdiv
  have hcs_ub : μ ^ 2 ≤ unifProb E * (μ + μ ^ 2 + Ecov) :=
    hcs_prob.trans (mul_le_mul_of_nonneg_left h2 (unifProb_nonneg E))
  have hden_pos : 0 < μ + μ ^ 2 + Ecov := by positivity
  have hpz_μ : pzLowerBound μ Ecov ≤ unifProb E := by
    unfold pzLowerBound
    have hrew : 1 / (1 + 1 / μ + Ecov / μ ^ 2) = μ ^ 2 / (μ + μ ^ 2 + Ecov) := by
      field_simp [hμ_gt.ne', hden_pos.ne']
      ring
    rw [hrew]
    exact (div_le_iff₀ hden_pos).2 hcs_ub
  have hmono : pzLowerBound μ_low Ecov ≤ pzLowerBound μ Ecov := by
    unfold pzLowerBound
    have hden1 : 0 < 1 + 1 / μ + Ecov / μ ^ 2 := by positivity
    refine one_div_le_one_div_of_le hden1 ?_
    have hinv1 : 1 / μ ≤ 1 / μ_low := one_div_le_one_div_of_le hμ_pos hμ_ge
    have hinv2 : Ecov / μ ^ 2 ≤ Ecov / μ_low ^ 2 := by
      have hsq : μ_low ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_ge 2
      exact div_le_div_of_nonneg_left hEcov_nn (sq_pos_of_pos hμ_pos) hsq
    linarith
  exact hmono.trans hpz_μ

/-- Set of strictly ordered pairs `(α, β)` in `Fin M`. -/
private def ordPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)

private lemma card_ordPairs (M : ℕ) : (ordPairs M).card = M.choose 2 := by
  have hbij : (ordPairs M).card = ((Finset.univ : Finset (Fin M)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin M))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.1 hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.1 hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin M)) := hEq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin M)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exfalso; exact ne_of_lt h1 (h11.trans h21.symm)
      · exact Prod.ext h11 h22
      · exfalso; omega
      · exfalso; exact ne_of_lt h1 (h12.trans h22.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.1 hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · refine ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        exact Finset.pair_comm b a
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_shared_ordPairs_le (M : ℕ) :
    ((ordPairs M ×ˢ ordPairs M).filter (fun pq =>
      pq.1 ≠ pq.2 ∧
      (pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2))).card ≤
      M * (M - 1) * (M - 2) := by
  let Shared := (ordPairs M ×ˢ ordPairs M).filter (fun pq =>
    pq.1 ≠ pq.2 ∧
    (pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2))
  let Triples : Finset (Fin M × Fin M × Fin M) :=
    Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  let toTriple : (Fin M × Fin M) × (Fin M × Fin M) → Fin M × Fin M × Fin M := fun ⟨p, q⟩ =>
    if p.1 = q.1 then (p.1, p.2, q.2)
    else if p.1 = q.2 then (p.1, p.2, q.1)
    else if p.2 = q.1 then (p.2, p.1, q.2)
    else (p.2, p.1, q.1)
  have hle : Shared.card ≤ Triples.card := by
    refine Finset.card_le_card_of_injOn toTriple ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_coe, Shared, Finset.mem_filter, Finset.mem_product, ordPairs,
        Finset.mem_univ, true_and] at hpq
      rcases hpq with ⟨⟨hp_lt, hq_lt⟩, hne, hsh⟩
      simp only [Finset.mem_coe, Triples, Finset.mem_filter, Finset.mem_univ, true_and, toTriple]
      by_cases h11 : p.1 = q.1
      · rw [ite_eq_left h11]
        refine ⟨ne_of_lt hp_lt, h11 ▸ ne_of_lt hq_lt, fun h22 => hne (Prod.ext h11 h22)⟩
      · rw [ite_eq_right h11]
        by_cases h12 : p.1 = q.2
        · rw [ite_eq_left h12]
          refine ⟨ne_of_lt hp_lt, h12 ▸ (ne_of_lt hq_lt).symm, fun h => ?_⟩
          have h1 : p.1.val < p.2.val := hp_lt
          have h2 : q.1.val < q.2.val := hq_lt
          have h3 : p.1.val = q.2.val := congrArg Fin.val h12
          have h4 : p.2.val = q.1.val := congrArg Fin.val h
          omega
        · rw [ite_eq_right h12]
          by_cases h21 : p.2 = q.1
          · rw [ite_eq_left h21]
            refine ⟨(ne_of_lt hp_lt).symm, h21 ▸ ne_of_lt hq_lt, fun h => ?_⟩
            have h1 : p.1.val < p.2.val := hp_lt
            have h2 : q.1.val < q.2.val := hq_lt
            have h3 : p.2.val = q.1.val := congrArg Fin.val h21
            have h4 : p.1.val = q.2.val := congrArg Fin.val h
            omega
          · rw [ite_eq_right h21]
            have h22 : p.2 = q.2 := by tauto
            refine ⟨(ne_of_lt hp_lt).symm, h22 ▸ (ne_of_lt hq_lt).symm,
              fun h => hne (Prod.ext h h22)⟩
    · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ hEq
      have hpair_rec : ∀ (p q : Fin M × Fin M),
          (p, q) ∈ Shared →
          let t := toTriple (p, q)
          (p.1 = min t.1 t.2.1 ∧ p.2 = max t.1 t.2.1) ∧
          (q.1 = min t.1 t.2.2 ∧ q.2 = max t.1 t.2.2) := by
        intro p q hpq
        simp only [Shared, Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ,
          true_and] at hpq
        rcases hpq with ⟨⟨hp_lt, hq_lt⟩, _, hsh⟩
        dsimp only [toTriple]
        by_cases h11 : p.1 = q.1
        · rw [ite_eq_left h11]
          exact ⟨⟨(min_eq_left hp_lt.le).symm, (max_eq_right hp_lt.le).symm⟩,
            ⟨by rw [h11, min_eq_left hq_lt.le], by rw [h11, max_eq_right hq_lt.le]⟩⟩
        · rw [ite_eq_right h11]
          by_cases h12 : p.1 = q.2
          · rw [ite_eq_left h12]
            exact ⟨⟨(min_eq_left hp_lt.le).symm, (max_eq_right hp_lt.le).symm⟩,
              ⟨by rw [h12, min_eq_right hq_lt.le], by rw [h12, max_eq_left hq_lt.le]⟩⟩
          · rw [ite_eq_right h12]
            by_cases h21 : p.2 = q.1
            · rw [ite_eq_left h21]
              exact ⟨⟨(min_eq_right hp_lt.le).symm, (max_eq_left hp_lt.le).symm⟩,
                ⟨by rw [h21, min_eq_left hq_lt.le], by rw [h21, max_eq_right hq_lt.le]⟩⟩
            · rw [ite_eq_right h21]
              have h22 : p.2 = q.2 := by tauto
              exact ⟨⟨(min_eq_right hp_lt.le).symm, (max_eq_left hp_lt.le).symm⟩,
                ⟨by rw [h22, min_eq_right hq_lt.le], by rw [h22, max_eq_left hq_lt.le]⟩⟩
      have hr1 := hpair_rec p₁ q₁ h₁
      have hr2 := hpair_rec p₂ q₂ h₂
      rw [hEq] at hr1
      exact Prod.ext (Prod.ext (hr1.1.1.trans hr2.1.1.symm) (hr1.1.2.trans hr2.1.2.symm))
        (Prod.ext (hr1.2.1.trans hr2.2.1.symm) (hr1.2.2.trans hr2.2.2.symm))
  have hTriples_card : Triples.card = M * (M - 1) * (M - 2) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hinner1 : ∀ s : Fin M,
        (∑ uv : Fin M × Fin M, if s ≠ uv.1 ∧ s ≠ uv.2 ∧ uv.1 ≠ uv.2 then 1 else 0) =
          (M - 1) * (M - 2) := by
      intro s
      rw [Fintype.sum_prod_type]
      have hinner2 : ∀ u : Fin M,
          (∑ v : Fin M, if s ≠ u ∧ s ≠ v ∧ u ≠ v then 1 else 0) =
            if s ≠ u then M - 2 else 0 := by
        intro u
        by_cases hsu : s ≠ u
        · rw [ite_eq_left hsu]
          have hfilt : (∑ v : Fin M, if s ≠ u ∧ s ≠ v ∧ u ≠ v then 1 else 0) =
              ((Finset.univ.erase s).erase u).card := by
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
            tauto
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hsu.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · rw [ite_eq_right hsu]
          simp [hsu]
      simp_rw [hinner2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard_ne : (Finset.univ.filter (fun u : Fin M => s ≠ u)).card = M - 1 := by
        have hset : Finset.univ.filter (fun u : Fin M => s ≠ u) = Finset.univ.erase s := by
          ext u; simp [Finset.mem_erase, ne_comm]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard_ne]
    simp_rw [hinner1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  exact hle.trans_eq hTriples_card

private lemma card_disj_ordPairs (M : ℕ) :
    ((ordPairs M ×ˢ ordPairs M).filter (fun pq =>
      pq.1.1 ≠ pq.2.1 ∧ pq.1.1 ≠ pq.2.2 ∧ pq.1.2 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card =
      M.choose 2 * (M - 2).choose 2 := by
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ p ∈ ordPairs M,
      (∑ q ∈ ordPairs M,
        if p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 then 1 else 0) =
      (M - 2).choose 2 := by
    intro p hp
    have hplt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    rw [← Finset.card_filter]
    let S : Finset (Fin M) := (Finset.univ.erase p.1).erase p.2
    have hScard : S.card = M - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨(ne_of_lt hplt).symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hbij :
        ((ordPairs M).filter (fun q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)).card =
          (S.powersetCard 2).card := by
      refine Finset.card_bij (fun q _ => ({q.1, q.2} : Finset (Fin M))) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, ordPairs, Finset.mem_univ, true_and] at hq
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hq.1)⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
        rcases hx with rfl | rfl
        · exact ⟨hq.2.2.2.1.symm, hq.2.1.symm⟩
        · exact ⟨hq.2.2.2.2.symm, hq.2.2.1.symm⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        have h1 : q₁.1 < q₁.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hq₁).1).2
        have h2 : q₂.1 < q₂.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hq₂).1).2
        have hm1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin M)) := hEq ▸ Finset.mem_insert_self q₁.1 {q₁.2}
        have hm2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin M)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exfalso; exact ne_of_lt h1 (h11.trans h21.symm)
        · exact Prod.ext h11 h22
        · exfalso; omega
        · exfalso; exact ne_of_lt h1 (h12.trans h22.symm)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.1 hs.2 with ⟨a, b, hab, rfl⟩
        have haS : a ∈ S := hs.1 (Finset.mem_insert_self a {b})
        have hbS : b ∈ S := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at haS hbS
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨(a, b), ?_, rfl⟩
          simp only [Finset.mem_filter, ordPairs, Finset.mem_univ, true_and]
          exact ⟨hlt, haS.2.symm, hbS.2.symm, haS.1.symm, hbS.1.symm⟩
        · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
          simp only [Finset.mem_filter, ordPairs, Finset.mem_univ, true_and]
          exact ⟨hgt, hbS.2.symm, haS.2.symm, hbS.1.symm, haS.1.symm⟩
    rw [hbij, Finset.card_powersetCard, hScard]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_ordPairs, smul_eq_mul]

/-! ### Part 2: Unified Standard-Model Truncated Paley–Zygmund Engine -/

private lemma fin2_inj_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma fin3_inj_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma fin4_inj_of_ne {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Helper computing `truncKey` directly from a length-`L` trajectory `y : Fin L → Orb r Λ`. -/
private def truncKeyOfTrail {r k L : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (B : ℝ)
    (y : Fin L → Orb r Λ) : Fin (L + 1) × (Fin L → Orb r Λ) :=
  let P := quotKernel Λ rep R
  let bad := Finset.univ.filter (fun t : Fin L => B * muOrb Λ (y t) < nuBar Λ P L (y t))
  let ℓ : Fin (L + 1) := if hb : bad.Nonempty then ⟨(bad.min' hb).val, by omega⟩ else Fin.last L
  (ℓ, fun t => if t.val < ℓ.val then y t else orbMk Λ 0)

private lemma truncKeyOfTrail_eq {r k L : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (B : ℝ)
    (h : Orb r Λ → Fin k) (x₀ : ZMod r) :
    truncKeyOfTrail Λ rep R B (fun s : Fin L => rhoTrail Λ rep R h (orbMk Λ x₀) s.val) =
      truncKey Λ rep R L B h x₀ := rfl

/-- Unified standard-model Paley–Zygmund lower bound for any truncated-pair predicate
`I_trunc` that implies non-empty truncated intersection, evaluated under `polyHash` with
`t = 4 * (L_tot - 1)`. Works identically for both Theorem 8.1 (`L_tot = L`) and
Theorem 9.1 (`L_tot = 2 * L`). -/
theorem standard_model_truncated_pz {r m k L_tot M : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m)
    (rep : Orb r Λ → ZMod r) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (hL : 2 ≤ L_tot) (hM : 4 ≤ M) (B : ℝ) (hB : 0 ≤ B)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k)
    (hι : Function.Injective ι) (hφ : isBalanced φ)
    (I_trunc : (Fin (L_tot + 1) × (Fin L_tot → Orb r Λ)) →
      (Fin (L_tot + 1) × (Fin L_tot → Orb r Λ)) → Prop)
    (hI_hit : ∀ τ₁ τ₂, I_trunc τ₁ τ₂ → (truncVset Λ τ₁ ∩ truncVset Λ τ₂).Nonempty)
    {p2_low : ℝ} (hp2_pos : 0 < p2_low)
    (hp2_le : p2_low ≤ unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
      I_trunc (truncKey Λ rep R L_tot B p.1 (p.2 0)) (truncKey Λ rep R L_tot B p.1 (p.2 1)))) :
    let t := 4 * (L_tot - 1)
    pzLowerBound ((M.choose 2 : ℝ) * p2_low) (eTriple r m L_tot M B + eCoal r m L_tot M B) ≤
      unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) =>
        ∃ α β : Fin M, α < β ∧
          I_trunc (truncKey Λ rep R L_tot B (polyHash ι φ p.1) (p.2 α))
                  (truncKey Λ rep R L_tot B (polyHash ι φ p.1) (p.2 β))) := by
  intro t
  let Ω := (Fin t → F) × (Fin M → ZMod r)
  have : Nonempty Ω := ⟨(fun _ => 0, fun _ => 0)⟩
  let tk : (Orb r Λ → Fin k) → ZMod r → Fin (L_tot + 1) × (Fin L_tot → Orb r Λ) :=
    fun h x => truncKey Λ rep R L_tot B h x
  let Ind : Ω → Fin M × Fin M → ℝ := fun p q =>
    if I_trunc (tk (polyHash ι φ p.1) (p.2 q.1)) (tk (polyHash ι φ p.1) (p.2 q.2)) then 1 else 0
  let Z : Ω → ℝ := fun p => ∑ q ∈ ordPairs M, Ind p q
  let E : Ω → Prop := fun p =>
    ∃ α β : Fin M, α < β ∧ I_trunc (tk (polyHash ι φ p.1) (p.2 α)) (tk (polyHash ι φ p.1) (p.2 β))
  set p2 : ℝ := unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
    I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)))
  -- Pair expectation equals `p2` for every `q ∈ ordPairs M`.
  have hpair_exp : ∀ q ∈ ordPairs M,
      (∑ p : Ω, Ind p q) / (Fintype.card Ω : ℝ) = p2 := by
    intro q hq
    have hqlt : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    have hsum_unif : (∑ p : Ω, Ind p q) / (Fintype.card Ω : ℝ) =
        unifProb (fun p : Ω =>
          I_trunc (tk (polyHash ι φ p.1) (p.2 q.1)) (tk (polyHash ι φ p.1) (p.2 q.2))) := by
      unfold unifProb
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [Ind]; split_ifs <;> simp
    rw [hsum_unif]
    let idx : Fin 2 → Fin M := ![q.1, q.2]
    have hidx : Function.Injective idx := fin2_inj_of_ne (ne_of_lt hqlt)
    have hqt : 2 * (L_tot - 1) ≤ t := by dsimp only [t]; omega
    exact qtrail_event_equiv Λ rep R ι φ hk hqt hι hφ idx hidx
      (fun τ => I_trunc (truncKeyOfTrail Λ rep R B (τ 0)) (truncKeyOfTrail Λ rep R B (τ 1)))
  -- First moment `E[Z] = C(M, 2) * p2`.
  have h1st : (∑ p : Ω, Z p) / (Fintype.card Ω : ℝ) = (M.choose 2 : ℝ) * p2 := by
    dsimp only [Z]
    rw [Finset.sum_comm, Finset.sum_div]
    rw [Finset.sum_congr rfl hpair_exp, Finset.sum_const, card_ordPairs, nsmul_eq_mul]
  -- Second moment decomposition.
  have h2nd : (∑ p : Ω, (Z p) ^ 2) / (Fintype.card Ω : ℝ) ≤
      (M.choose 2 : ℝ) * p2 + ((M.choose 2 : ℝ) * p2) ^ 2 +
        (eTriple r m L_tot M B + eCoal r m L_tot M B) := by
    have hexpand : (∑ p : Ω, (Z p) ^ 2) / (Fintype.card Ω : ℝ) =
        ∑ pq ∈ ordPairs M ×ˢ ordPairs M,
          unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) := by
      have hsq : ∀ p : Ω, (Z p) ^ 2 = ∑ pq ∈ ordPairs M ×ˢ ordPairs M, Ind p pq.1 * Ind p pq.2 := by
        intro p
        dsimp only [Z]
        rw [sq, Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun pq _ => ?_
      unfold unifProb
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by
        dsimp only [Ind]; split_ifs <;> simp_all
    rw [hexpand]
    -- Partition `ordPairs M ×ˢ ordPairs M` into `Diag`, `Shared`, `Disj`.
    let Diag := (ordPairs M ×ˢ ordPairs M).filter (fun pq => pq.1 = pq.2)
    let Shared := (ordPairs M ×ˢ ordPairs M).filter (fun pq =>
      pq.1 ≠ pq.2 ∧
      (pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2))
    let Disj := (ordPairs M ×ˢ ordPairs M).filter (fun pq =>
      pq.1.1 ≠ pq.2.1 ∧ pq.1.1 ≠ pq.2.2 ∧ pq.1.2 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2)
    have hdisj_DS : Disjoint Diag Shared := Finset.disjoint_left.2 fun pq h1 h2 =>
      (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2
    have hdisj_DS_J : Disjoint (Diag ∪ Shared) Disj := by
      rw [Finset.disjoint_left]
      intro pq h1 h2
      have hJ := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with hD | hS
      · have heq := (Finset.mem_filter.1 hD).2
        exact hJ.1 (congrArg Prod.fst heq)
      · have hsh := (Finset.mem_filter.1 hS).2.2
        tauto
    have hunion : Diag ∪ Shared ∪ Disj = ordPairs M ×ˢ ordPairs M := by
      ext pq
      simp only [Diag, Shared, Disj, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases heq : pq.1 = pq.2
        · exact Or.inl (Or.inl ⟨h, heq⟩)
        · by_cases hsh : pq.1.1 = pq.2.1 ∨ pq.1.1 = pq.2.2 ∨ pq.1.2 = pq.2.1 ∨ pq.1.2 = pq.2.2
          · exact Or.inl (Or.inr ⟨h, heq, hsh⟩)
          · push Not at hsh
            exact Or.inr ⟨h, hsh⟩
    rw [← hunion, Finset.sum_union hdisj_DS_J, Finset.sum_union hdisj_DS]
    -- Term 1: Diagonal sum = `C(M, 2) * p2`.
    have hDiag_sum :
        ∑ pq ∈ Diag, unifProb (fun p : Ω =>
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) =
        (M.choose 2 : ℝ) * p2 := by
      have hterm : ∀ pq ∈ Diag,
          unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) = p2 := by
        rintro ⟨q₁, q₂⟩ hpq
        have h1 := Finset.mem_filter.1 hpq
        have hq₁ : q₁ ∈ ordPairs M := (Finset.mem_product.1 h1.1).1
        have heq : q₁ = q₂ := h1.2
        subst heq
        have hcongr : unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 q₁.1)) (tk (polyHash ι φ p.1) (p.2 q₁.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 q₁.1)) (tk (polyHash ι φ p.1) (p.2 q₁.2))) =
            unifProb (fun p : Ω =>
              I_trunc (tk (polyHash ι φ p.1) (p.2 q₁.1)) (tk (polyHash ι φ p.1) (p.2 q₁.2))) :=
          unifProb_congr fun _ => and_self_iff
        rw [hcongr]
        have h := hpair_exp q₁ hq₁
        rw [← h]
        unfold unifProb
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by dsimp only [Ind]; split_ifs <;> simp
      have hDiag_card : Diag.card = M.choose 2 := by
        rw [← card_ordPairs M]
        refine Finset.card_bij (fun q _ => (q, q)) ?_ ?_ ?_ |> Eq.symm
        · intro q hq; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hq⟩, rfl⟩
        · intro _ _ _ _ h; exact (Prod.mk.inj h).1
        · rintro ⟨q₁, q₂⟩ hq
          have h := Finset.mem_filter.1 hq
          exact ⟨q₁, (Finset.mem_product.1 h.1).1, Prod.ext rfl h.2⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hDiag_card, nsmul_eq_mul]
    -- Term 2: Shared-trail triple sum ≤ `eTriple r m L_tot M B`.
    have hShared_sum :
        ∑ pq ∈ Shared, unifProb (fun p : Ω =>
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) ≤
        eTriple r m L_tot M B := by
      have hterm : ∀ pq ∈ Shared,
          unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) ≤
          2 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 2 := by
        rintro ⟨q₁, q₂⟩ hpq
        have hmem := Finset.mem_filter.1 hpq
        have hq₁_lt : q₁.1 < q₁.2 := (Finset.mem_filter.1 (Finset.mem_product.1 hmem.1).1).2
        have hq₂_lt : q₂.1 < q₂.2 := (Finset.mem_filter.1 (Finset.mem_product.1 hmem.1).2).2
        have hne : q₁ ≠ q₂ := hmem.2.1
        have hsh := hmem.2.2
        -- Extract 3 distinct indices `s, u, v` such that `{q₁.1, q₁.2} = {s, u}` and `{q₂.1, q₂.2} = {s, v}`.
        have h3 : ∃ s u v : Fin M, s ≠ u ∧ s ≠ v ∧ u ≠ v ∧
            ((q₁.1 = s ∧ q₁.2 = u) ∨ (q₁.1 = u ∧ q₁.2 = s)) ∧
            ((q₂.1 = s ∧ q₂.2 = v) ∨ (q₂.1 = v ∧ q₂.2 = s)) := by
          rcases hsh with h11 | h12 | h21 | h22
          · exact ⟨q₁.1, q₁.2, q₂.2, ne_of_lt hq₁_lt, h11 ▸ ne_of_lt hq₂_lt,
              fun h => hne (Prod.ext h11 h), Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h11.symm, rfl⟩⟩
          · exact ⟨q₁.1, q₁.2, q₂.1, ne_of_lt hq₁_lt, h12 ▸ (ne_of_lt hq₂_lt).symm,
              fun h => by
                have h1 : q₁.1.val < q₁.2.val := hq₁_lt
                have h2 : q₂.1.val < q₂.2.val := hq₂_lt
                have h3 : q₁.1.val = q₂.2.val := congrArg Fin.val h12
                have h4 : q₁.2.val = q₂.1.val := congrArg Fin.val h
                omega, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, h12.symm⟩⟩
          · exact ⟨q₁.2, q₁.1, q₂.2, (ne_of_lt hq₁_lt).symm, h21 ▸ ne_of_lt hq₂_lt,
              fun h => by
                have h1 : q₁.1.val < q₁.2.val := hq₁_lt
                have h2 : q₂.1.val < q₂.2.val := hq₂_lt
                have h3 : q₁.2.val = q₂.1.val := congrArg Fin.val h21
                have h4 : q₁.1.val = q₂.2.val := congrArg Fin.val h
                omega, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h21.symm, rfl⟩⟩
          · exact ⟨q₁.2, q₁.1, q₂.1, (ne_of_lt hq₁_lt).symm, h22 ▸ (ne_of_lt hq₂_lt).symm,
              fun h => hne (Prod.ext h h22), Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, h22.symm⟩⟩
        rcases h3 with ⟨s, u, v, hsu, hsv, huv, hq1_eq, hq2_eq⟩
        have hmono :
            unifProb (fun p : Ω =>
              I_trunc (tk (polyHash ι φ p.1) (p.2 q₁.1)) (tk (polyHash ι φ p.1) (p.2 q₁.2)) ∧
              I_trunc (tk (polyHash ι φ p.1) (p.2 q₂.1)) (tk (polyHash ι φ p.1) (p.2 q₂.2))) ≤
            unifProb (fun p : Ω =>
              (truncVset Λ (tk (polyHash ι φ p.1) (p.2 s)) ∩
                truncVset Λ (tk (polyHash ι φ p.1) (p.2 u))).Nonempty ∧
              (truncVset Λ (tk (polyHash ι φ p.1) (p.2 s)) ∩
                truncVset Λ (tk (polyHash ι φ p.1) (p.2 v))).Nonempty) := by
          refine unifProb_mono fun p ⟨hI1, hI2⟩ => ?_
          have hh1 := hI_hit _ _ hI1
          have hh2 := hI_hit _ _ hI2
          constructor
          · rcases hq1_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hh1
            · rwa [Finset.inter_comm]
          · rcases hq2_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hh2
            · rwa [Finset.inter_comm]
        let idx : Fin 3 → Fin M := ![s, u, v]
        have hidx : Function.Injective idx := fin3_inj_of_ne hsu hsv huv
        have hqt : 3 * (L_tot - 1) ≤ t := by dsimp only [t]; omega
        have heq_ro := qtrail_event_equiv Λ rep R ι φ hk hqt hι hφ idx hidx
          (fun τ =>
            (truncVset Λ (truncKeyOfTrail Λ rep R B (τ 0)) ∩
              truncVset Λ (truncKeyOfTrail Λ rep R B (τ 1))).Nonempty ∧
            (truncVset Λ (truncKeyOfTrail Λ rep R B (τ 0)) ∩
              truncVset Λ (truncKeyOfTrail Λ rep R B (τ 2))).Nonempty)
        have hb3 := p3_triple_bound Λ hm rep R hk (by omega : 1 ≤ L_tot) B hB
        exact hmono.trans (heq_ro.le.trans hb3)
      calc
        ∑ pq ∈ Shared, unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2)))
            ≤ ∑ _pq ∈ Shared, 2 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 2 :=
              Finset.sum_le_sum hterm
        _ = (Shared.card : ℝ) * (2 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M * (M - 1) * (M - 2) : ℕ) : ℝ) * (2 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_shared_ordPairs_le M
        _ = eTriple r m L_tot M B := by
              unfold eTriple
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M),
                Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_one, Nat.cast_ofNat]
              ring
    -- Term 3: Disjoint-pair sum ≤ `(C(M, 2) * p2)^2 + eCoal r m L_tot M B`.
    have hDisj_sum :
        ∑ pq ∈ Disj, unifProb (fun p : Ω =>
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
          I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) ≤
        ((M.choose 2 : ℝ) * p2) ^ 2 + eCoal r m L_tot M B := by
      have hterm : ∀ pq ∈ Disj,
          unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2))) ≤
          p2 ^ 2 + 12 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by
        rintro ⟨q₁, q₂⟩ hpq
        have hmem := Finset.mem_filter.1 hpq
        have hq₁_lt : q₁.1 < q₁.2 := (Finset.mem_filter.1 (Finset.mem_product.1 hmem.1).1).2
        have hq₂_lt : q₂.1 < q₂.2 := (Finset.mem_filter.1 (Finset.mem_product.1 hmem.1).2).2
        rcases hmem.2 with ⟨h11, h12, h21, h22⟩
        let idx : Fin 4 → Fin M := ![q₁.1, q₁.2, q₂.1, q₂.2]
        have hidx : Function.Injective idx :=
          fin4_inj_of_ne (ne_of_lt hq₁_lt) h11 h12 h21 h22 (ne_of_lt hq₂_lt)
        have hqt : 4 * (L_tot - 1) ≤ t := le_rfl
        have heq_ro :
            unifProb (fun p : Ω =>
              I_trunc (tk (polyHash ι φ p.1) (p.2 q₁.1)) (tk (polyHash ι φ p.1) (p.2 q₁.2)) ∧
              I_trunc (tk (polyHash ι φ p.1) (p.2 q₂.1)) (tk (polyHash ι φ p.1) (p.2 q₂.2))) =
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
              I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
              I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3))) :=
          qtrail_event_equiv Λ rep R ι φ hk hqt hι hφ idx hidx
            (fun τ =>
              I_trunc (truncKeyOfTrail Λ rep R B (τ 0)) (truncKeyOfTrail Λ rep R B (τ 1)) ∧
              I_trunc (truncKeyOfTrail Λ rep R B (τ 2)) (truncKeyOfTrail Λ rep R B (τ 3)))
        rw [heq_ro]
        let V := fun (h : Orb r Λ → Fin k) (x : ZMod r) => truncVset Λ (tk h x)
        have hsplit :
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
              I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
              I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3))) ≤
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
              I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
              I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3)) ∧
              Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) +
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
              (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
              (V p.1 (p.2 2) ∩ V p.1 (p.2 3)).Nonempty ∧
              ¬ Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) := by
          have hcov : ∀ p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r),
              (I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
               I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3))) →
              (I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
               I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3)) ∧
               Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) ∨
              ((V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
               (V p.1 (p.2 2) ∩ V p.1 (p.2 3)).Nonempty ∧
               ¬ Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) := by
            intro p ⟨hI1, hI2⟩
            by_cases hd : Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))
            · exact Or.inl ⟨hI1, hI2, hd⟩
            · exact Or.inr ⟨hI_hit _ _ hI1, hI_hit _ _ hI2, hd⟩
          exact (unifProb_mono hcov).trans (unifProb_union_le _ _)
        have hd_le := p4_disj_bound Λ rep R hk B I_trunc
        have hc_le := p4_cross_bound Λ hm rep R hk (by omega : 1 ≤ L_tot) B hB
        exact hsplit.trans (add_le_add hd_le hc_le)
      have hDisj_card : Disj.card = M.choose 2 * (M - 2).choose 2 := card_disj_ordPairs M
      have hDisj_le_sq : (Disj.card : ℝ) ≤ (M.choose 2 : ℝ) ^ 2 := by
        rw [hDisj_card, Nat.cast_mul, sq]
        have hch : (M - 2).choose 2 ≤ M.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le M 2)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hch) (Nat.cast_nonneg _)
      have h12_eq : (Disj.card : ℝ) * (12 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3) =
          eCoal r m L_tot M B := by
        have hnat4 : 4 * Disj.card = M * (M - 1) * (M - 2) * (M - 3) := by
          rw [hDisj_card]
          have h1 : 2 * M.choose 2 = M * (M - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
          have h2 : 2 * (M - 2).choose 2 = (M - 2) * (M - 3) := by
            rw [Nat.choose_two_right]
            have : M - 2 - 1 = M - 3 := by omega
            rw [this]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (M - 2)).two_dvd
          calc
            4 * (M.choose 2 * (M - 2).choose 2) = (2 * M.choose 2) * (2 * (M - 2).choose 2) := by ring
            _ = (M * (M - 1)) * ((M - 2) * (M - 3)) := by rw [h1, h2]
            _ = M * (M - 1) * (M - 2) * (M - 3) := by ring
        have hreal4 : 4 * (Disj.card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) * ((M : ℝ) - 3) := by
          have hc : ((4 * Disj.card : ℕ) : ℝ) = ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) := by
            exact_mod_cast hnat4
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 2 ≤ M),
            Nat.cast_sub (by omega : 3 ≤ M), Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hc
          exact hc
        unfold eCoal
        calc
          (Disj.card : ℝ) * (12 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3)
              = 3 * (4 * (Disj.card : ℝ)) * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by ring
          _ = 3 * ((M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) * ((M : ℝ) - 3)) *
                (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by rw [hreal4]
          _ = 3 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) * ((M : ℝ) - 3) *
                (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by ring
      calc
        ∑ pq ∈ Disj, unifProb (fun p : Ω =>
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.1.1)) (tk (polyHash ι φ p.1) (p.2 pq.1.2)) ∧
            I_trunc (tk (polyHash ι φ p.1) (p.2 pq.2.1)) (tk (polyHash ι φ p.1) (p.2 pq.2.2)))
            ≤ ∑ _pq ∈ Disj, (p2 ^ 2 + 12 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3) :=
              Finset.sum_le_sum hterm
        _ = (Disj.card : ℝ) * p2 ^ 2 +
            (Disj.card : ℝ) * (12 * (B * (m : ℝ) * (L_tot : ℝ) ^ 2 / (r : ℝ)) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_add]
        _ ≤ (M.choose 2 : ℝ) ^ 2 * p2 ^ 2 + eCoal r m L_tot M B := by
              rw [h12_eq]
              exact add_le_add_left (mul_le_mul_of_nonneg_right hDisj_le_sq (sq_nonneg p2)) _
        _ = ((M.choose 2 : ℝ) * p2) ^ 2 + eCoal r m L_tot M B := by ring
    linarith
  -- Apply `paley_zygmund_monotone`.
  have hM2_pos : (0 : ℝ) < (M.choose 2 : ℝ) := by
    have : 0 < M.choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hEcov_nn : 0 ≤ eTriple r m L_tot M B + eCoal r m L_tot M B := by
    unfold eTriple eCoal
    have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by linarith
    have hM2 : (0 : ℝ) ≤ (M : ℝ) - 2 := by linarith
    have hM3 : (0 : ℝ) ≤ (M : ℝ) - 3 := by linarith
    positivity
  refine paley_zygmund_monotone Z ?_ E ?_ (mul_pos hM2_pos hp2_pos) hEcov_nn ?_ ?_
  · intro p
    exact Finset.sum_nonneg fun q _ => by dsimp only [Ind]; split_ifs <;> norm_num
  · intro p hnE
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqlt : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    dsimp only [Ind]
    exact ite_eq_right fun hI => hnE ⟨q.1, q.2, hqlt, hI⟩
  · rw [h1st]
    exact mul_le_mul_of_nonneg_left hp2_le hM2_pos.le
  · rw [h1st]
    exact h2nd

/-! ### Part 3: Explicit `p_2` Lower Bounds (Basic & DP) -/

/-- Pointwise integer Bonferroni inequality for basic multi-trail: `w - C(w, 2) ≤ 1{1 ≤ w}`. -/
private lemma basic_bonferroni_ineq (w : ℕ) :
    (w : ℝ) - (w.choose 2 : ℝ) ≤ if 1 ≤ w then (1 : ℝ) else 0 := by
  have hnat : w ≤ (if 1 ≤ w then 1 else 0) + w.choose 2 := by
    rw [Nat.choose_two_right]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · by_cases hw1 : w = 1
      · subst hw1; simp
      · have hw2 : 2 ≤ w := by omega
        rw [ite_eq_left (by omega : 1 ≤ w)]
        have hmul : (w - 1) * 2 ≤ w * (w - 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right (w - 1) hw2
        have hdiv : w - 1 ≤ w * (w - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 hmul
        omega
  have hreal : (w : ℝ) ≤ ((if 1 ≤ w then 1 else 0 : ℕ) : ℝ) + (w.choose 2 : ℝ) := by
    exact_mod_cast hnat
  split_ifs at hreal ⊢ <;> norm_num at hreal ⊢ <;> linarith

/-- Pointwise integer Bonferroni inequality for DP multi-trail (closing the post-`L` tail-hit
edge case): `w₁ - C(w₁ + w₂, 2) ≤ 1{1 ≤ w₁ ∧ w₂ = 0}`. -/
private lemma dp_bonferroni_ineq (w₁ w₂ : ℕ) :
    (w₁ : ℝ) - ((w₁ + w₂).choose 2 : ℝ) ≤ if 1 ≤ w₁ ∧ w₂ = 0 then (1 : ℝ) else 0 := by
  have hnat : w₁ ≤ (if 1 ≤ w₁ ∧ w₂ = 0 then 1 else 0) + (w₁ + w₂).choose 2 := by
    rw [Nat.choose_two_right]
    by_cases hw0 : w₁ = 0
    · subst hw0; simp
    · by_cases hw1 : w₁ = 1
      · subst hw1
        by_cases h20 : w₂ = 0
        · subst h20; simp
        · have hsub : 1 + w₂ - 1 = w₂ := by omega
          rw [hsub]
          have hw2_ge : 1 ≤ w₂ := by omega
          have hmul : 1 * 2 ≤ (1 + w₂) * w₂ := by nlinarith
          have hdiv : 1 ≤ (1 + w₂) * w₂ / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 hmul
          omega
      · by_cases hw2 : w₁ = 2
        · subst hw2
          by_cases h20 : w₂ = 0
          · subst h20; simp
          · have hsub : 2 + w₂ - 1 = 1 + w₂ := by omega
            rw [hsub]
            have hw2_ge : 1 ≤ w₂ := by omega
            have hmul : 2 * 2 ≤ (2 + w₂) * (1 + w₂) := by nlinarith
            have hdiv : 2 ≤ (2 + w₂) * (1 + w₂) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 hmul
            omega
        · have hsub : w₁ + w₂ - 1 = (w₁ - 1) + w₂ := by omega
          rw [hsub]
          have h1 : 2 ≤ w₁ - 1 := by omega
          have hmul : w₁ * 2 ≤ (w₁ + w₂) * ((w₁ - 1) + w₂) := by nlinarith
          have hdiv : w₁ ≤ (w₁ + w₂) * ((w₁ - 1) + w₂) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 hmul
          omega
  have hreal : (w₁ : ℝ) ≤ ((if 1 ≤ w₁ ∧ w₂ = 0 then 1 else 0 : ℕ) : ℝ) + ((w₁ + w₂).choose 2 : ℝ) := by
    exact_mod_cast hnat
  split_ifs at hreal ⊢ <;> norm_num at hreal ⊢ <;> linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma markov_good_prob_ge {r m k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0)
    (hγ : gammaBound Λ R < 1) (hL : 2 ≤ L) {δh : ℝ} (hδ0 : 0 < δh) :
    let P := quotKernel Λ rep R; let γ := gammaBound Λ R; let ε := epsBound Λ R
    let B := truncB L ε δh
    let Eok : (Fin L → Orb r Λ) → Prop := fun y =>
      Function.Injective y ∧ ∀ s : Fin L, nuBar Λ P L (y s) ≤ B * muOrb Λ (y s)
    1 - etaUB r m k L γ ε - etaH L ε B ≤
      ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y := by
  intro P γ ε B Eok
  have hB_gt : 1 < B := truncB_gt_one (by omega : 1 ≤ L) hδ0
  have hself := self_collision_le_etaUB Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL
  have hheavy := heavy_set_le_etaH Λ hm hm2 rep hrep hk R hγ (by omega : 1 ≤ L) hB_gt
  have htot := sum_markovTrailProb_eq_one Λ (fun u => quotKernel_row_sum Λ rep hk R u) L
  have hbad_le :
      ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Eok y), markovTrailProb Λ P y ≤
        etaUB r m k L γ ε + etaH L ε B := by
    have hsub : Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Eok y) ⊆
        Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y) ∪
        Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Eok, Finset.mem_union] at hy ⊢
      by_cases hi : Function.Injective y
      · right
        have hnot : ¬ ∀ s : Fin L, nuBar Λ P L (y s) ≤ B * muOrb Λ (y s) := fun hall => hy ⟨hi, hall⟩
        push Not at hnot
        exact hnot
      · exact Or.inl hi
    have h1 :
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Eok y), markovTrailProb Λ P y ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y) ∪
            Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)),
            markovTrailProb Λ P y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
        markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y
    have h2 := sum_union_le_of_nonneg
      (Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y))
      (Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)))
      (fun y => markovTrailProb Λ P y)
      (fun y => markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y)
    have hself' :
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ¬ Function.Injective y), markovTrailProb Λ P y ≤
          etaUB r m k L γ ε := by
      refine le_trans (le_of_eq ?_) hself
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp
    have hheavy' :
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, B * muOrb Λ (y t) < nuBar Λ P L (y t)),
            markovTrailProb Λ P y ≤ etaH L ε B := by
      refine le_trans (le_of_eq ?_) hheavy
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [P]
    exact (h1.trans h2).trans (add_le_add hself' hheavy')
  have hsum_split :
      (∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y) +
      (∑ y ∈ Finset.univ.filter (fun y => ¬ Eok y), markovTrailProb Λ P y) = 1 := by
    rw [← htot, Finset.sum_filter_add_sum_filter_not]
  linarith

/-- Helper: Cauchy–Schwarz lower bound on the expected first-`L₀` intersection count of two
independent length-`L_tot` Markov chains restricted to `Eok`. -/
private lemma markov_expected_hits_ge {r k L₀ L_tot : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (_hk : 1 ≤ k) (_hL₀ : 1 ≤ L₀) (hLle : L₀ ≤ L_tot)
    (Eok : (Fin L_tot → Orb r Λ) → Prop) [DecidablePred Eok]
    {p_ok : ℝ} (hp_nn : 0 ≤ p_ok)
    (hp_le : p_ok ≤ ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ (quotKernel Λ rep R) y) :
    let P := quotKernel Λ rep R
    ((L₀ : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * p_ok ^ 2 ≤
      ∑ y₁ : Fin L_tot → Orb r Λ, ∑ y₂ : Fin L_tot → Orb r Λ,
        if Eok y₁ ∧ Eok y₂ then
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
            ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
              y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ =
              y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩)).card : ℝ)
        else 0 := by
  intro P
  let wOk : Orb r Λ → ℝ := fun u =>
    ∑ t : Fin L₀, ∑ y ∈ Finset.univ.filter (fun y : Fin L_tot → Orb r Λ =>
      Eok y ∧ y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u), markovTrailProb Λ P y
  -- Sum of `wOk u` over `u : Orb r Λ` equals `L₀ * Pr[Eok]`.
  have hsum_wOk : ∑ u : Orb r Λ, wOk u =
      (L₀ : ℝ) * ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y := by
    dsimp only [wOk]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin L₀,
        (∑ u : Orb r Λ, ∑ y ∈ Finset.univ.filter (fun y : Fin L_tot → Orb r Λ =>
          Eok y ∧ y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u), markovTrailProb Λ P y) =
        ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y := by
      intro t
      have hfib := Finset.sum_fiberwise_of_maps_to
        (g := fun y : Fin L_tot → Orb r Λ => y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩)
        (s := Finset.univ.filter Eok) (t := (Finset.univ : Finset (Orb r Λ)))
        (fun _ _ => Finset.mem_univ _) (fun y => markovTrailProb Λ P y)
      rw [← hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      ext y; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Exact identity: RHS = `∑ u : Orb r Λ, (wOk u) ^ 2`.
  have hrhs_eq :
      (∑ y₁ : Fin L_tot → Orb r Λ, ∑ y₂ : Fin L_tot → Orb r Λ,
        if Eok y₁ ∧ Eok y₂ then
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
            ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
              y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ =
              y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩)).card : ℝ)
        else 0) =
      ∑ u : Orb r Λ, (wOk u) ^ 2 := by
    have hsq_u : ∀ u : Orb r Λ, (wOk u) ^ 2 =
        ∑ y₁ : Fin L_tot → Orb r Λ, ∑ y₂ : Fin L_tot → Orb r Λ,
          if Eok y₁ ∧ Eok y₂ then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
              ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
                y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
                y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u)).card : ℝ)
          else 0 := by
      intro u
      have hwOk_rew : wOk u = ∑ y : Fin L_tot → Orb r Λ,
          if Eok y then markovTrailProb Λ P y *
            ((Finset.univ.filter (fun t : Fin L₀ => y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u)).card : ℝ)
          else 0 := by
        dsimp only [wOk]
        have h1 : ∀ t : Fin L₀,
            ∑ y ∈ Finset.univ.filter (fun y : Fin L_tot → Orb r Λ =>
              Eok y ∧ y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u), markovTrailProb Λ P y =
            ∑ y : Fin L_tot → Orb r Λ,
              if Eok y then markovTrailProb Λ P y *
                (if y ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u then (1 : ℝ) else 0)
              else 0 := by
          intro t
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : Eok y
        · simp only [hy, ↓reduceIte, ← Finset.mul_sum]
          congr 1
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        · simp [hy]
      rw [hwOk_rew, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases h1 : Eok y₁ <;> by_cases h2 : Eok y₂
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hprod_card :
            ((Finset.univ.filter (fun t : Fin L₀ => y₁ ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u)).card : ℝ) *
            ((Finset.univ.filter (fun t : Fin L₀ => y₂ ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u)).card : ℝ) =
            ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
              y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
              y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u)).card : ℝ) := by
          have hset : Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
              y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
              y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u) =
            (Finset.univ.filter (fun t : Fin L₀ => y₁ ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u)) ×ˢ
            (Finset.univ.filter (fun t : Fin L₀ => y₂ ⟨t.val, lt_of_lt_of_le t.2 hLle⟩ = u)) := by
            ext ⟨t₁, t₂⟩; simp
          rw [hset, Finset.card_product, Nat.cast_mul]
        rw [← hprod_card]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hsq_u]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    symm
    by_cases h12 : Eok y₁ ∧ Eok y₂
    · rw [ite_eq_left h12]
      have hinner_u :
          ∑ u : Orb r Λ,
            (if Eok y₁ ∧ Eok y₂ then
              markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
                ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
                  y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
                  y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u)).card : ℝ)
            else 0) =
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
            ∑ u : Orb r Λ,
              ((Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
                y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
                y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u)).card : ℝ) := by
        simp_rw [ite_eq_left h12, ← Finset.mul_sum]
      rw [hinner_u]
      congr 1
      have hcard_sum :
          (Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
            y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ =
            y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩)).card =
          ∑ u : Orb r Λ,
            (Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
              y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ = u ∧
              y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩ = u)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun p : Fin L₀ × Fin L₀ => y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩)
          (s := Finset.univ.filter (fun p : Fin L₀ × Fin L₀ =>
            y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 hLle⟩ =
            y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 hLle⟩))
          (t := (Finset.univ : Finset (Orb r Λ))) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        ext ⟨t₁, t₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
      exact_mod_cast hcard_sum
    · simp [h12]
  rw [hrhs_eq]
  have hN_pos : (0 : ℝ) < (Fintype.card (Orb r Λ) : ℝ) := Nat.cast_pos.2 (card_orb_pos Λ)
  have hcs : (∑ u : Orb r Λ, wOk u) ^ 2 ≤ (Fintype.card (Orb r Λ) : ℝ) * ∑ u : Orb r Λ, (wOk u) ^ 2 := by
    simpa [Finset.card_univ] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Orb r Λ))) (f := wOk))
  have hsq_ge : ((L₀ : ℝ) * p_ok) ^ 2 ≤ (∑ u : Orb r Λ, wOk u) ^ 2 := by
    rw [hsum_wOk]
    refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg L₀) hp_nn) ?_ 2
    exact mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg L₀)
  have hmul_le : (L₀ : ℝ) ^ 2 * p_ok ^ 2 ≤ (∑ u : Orb r Λ, (wOk u) ^ 2) * (Fintype.card (Orb r Λ) : ℝ) := by
    calc
      (L₀ : ℝ) ^ 2 * p_ok ^ 2 = ((L₀ : ℝ) * p_ok) ^ 2 := by ring
      _ ≤ (∑ u : Orb r Λ, wOk u) ^ 2 := hsq_ge
      _ ≤ (Fintype.card (Orb r Λ) : ℝ) * ∑ u : Orb r Λ, (wOk u) ^ 2 := hcs
      _ = (∑ u : Orb r Λ, (wOk u) ^ 2) * (Fintype.card (Orb r Λ) : ℝ) := mul_comm _ _
  have hdiv := (div_le_iff₀ hN_pos).2 hmul_le
  have hrew : ((L₀ : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * p_ok ^ 2 =
      (L₀ : ℝ) ^ 2 * p_ok ^ 2 / (Fintype.card (Orb r Λ) : ℝ) := by ring
  rw [hrew]
  exact hdiv

/-- Explicit `p_2` lower bound for basic multi-trail (Theorem 8.1). -/
theorem p2_lower_bound_basic {r m k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0)
    (hγ : gammaBound Λ R < 1) (hL : 2 ≤ L) {δh : ℝ} (hδ0 : 0 < δh)
    (hη_lt : etaUB r m k L (gammaBound Λ R) (epsBound Λ R) +
      etaH L (epsBound Λ R) (truncB L (epsBound Λ R) δh) < 1) :
    let γ := gammaBound Λ R; let ε := epsBound Λ R; let B := truncB L ε δh
    let η := etaUB r m k L γ ε; let ηh := etaH L ε B
    let ρlow := (1 - η - ηh) ^ 2 -
      (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) *
        (deltaSame r m k L 2 γ ε + deltaRev r m k L 2 γ ε)
    ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow ≤
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 0)) ∩
         truncVset Λ (truncKey Λ rep R L B p.1 (p.2 1))).Nonempty) := by
  intro γ ε B η ηh ρlow
  set P := quotKernel Λ rep R
  let Eok : (Fin L → Orb r Λ) → Prop := fun y =>
    Function.Injective y ∧ ∀ s : Fin L, nuBar Λ P L (y s) ≤ B * muOrb Λ (y s)
  let GoodMarkov : (Fin L → Orb r Λ) → (Fin L → Orb r Λ) → Prop := fun y₁ y₂ =>
    Eok y₁ ∧ Eok y₂ ∧ ∃ t₁ t₂ : Fin L, y₁ t₁ = y₂ t₂
  -- Step 1: 2-trail lazy coupling lower bound.
  have hcouple := twoTrail_coupling_lower_bound Λ rep R hk (by omega : 1 ≤ L)
    (fun p => (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 0)) ∩
               truncVset Λ (truncKey Λ rep R L B p.1 (p.2 1))).Nonempty)
    GoodMarkov
    (fun y₁ y₂ ⟨h1, h2, t₁, t₂, hEq⟩ => ⟨h1.1, h2.1, t₂, t₁, hEq⟩)
    (fun y₁ y₂ ⟨h1, h2, _⟩ σ _ ⟨s, hs⟩ h x₀ hm1 hm2 => by
      have hstop0 : (truncStop Λ rep R L B h (x₀ 0)).val = L :=
        (truncStop_eq_last_iff Λ rep R L B h (x₀ 0)).2 fun t => by rw [hm1 t]; exact h1.2 t
      have hstop1 : σ.val < (truncStop Λ rep R L B h (x₀ 1)).val :=
        (truncStop_lt_iff Λ rep R L B h (x₀ 1) σ).2 fun t ht => by rw [hm2 t ht]; exact h2.2 t
      refine ⟨y₁ s, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only [truncKey]; rw [hstop0]; exact s.2⟩, ?_⟩
        dsimp only [truncKey]
        rw [ite_eq_left (by rw [hstop0]; exact s.2), hm1 s]
      · refine Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hstop1⟩, ?_⟩
        dsimp only [truncKey]
        rw [ite_eq_left hstop1, hm2 σ le_rfl, hs])
  -- Step 2: `Pr[Eok] ≥ 1 - η - ηh`.
  have hEok_ge : 1 - η - ηh ≤ ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y :=
    markov_good_prob_ge Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ hL hδ0
  -- Step 3: Pointwise Bonferroni + Cauchy–Schwarz + Theorem 7 Lemma 4.4.
  have h1st := markov_expected_hits_ge Λ rep R hk (by omega : 1 ≤ L) le_rfl Eok
    (p_ok := 1 - η - ηh) (by linarith) hEok_ge
  have hbonf := bonferroni_double_intersection_le Λ hm hm2 rep hrep hk R hR_inj hγ hL
    (j₁ := 2) (j₂ := 2) le_rfl (by omega) Eok (fun _ hy => hy.1)
  have hρ_split :
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρlow =
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 - η - ηh) ^ 2 -
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) *
        (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) *
        (deltaSame r m k L 2 γ ε + deltaRev r m k L 2 γ ε) := by
    dsimp only [ρlow]; ring
  rw [hρ_split]
  refine (sub_le_sub h1st hbonf).trans ?_
  refine LE.le.trans ?_ hcouple
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y₂ _ => ?_
  by_cases hok : Eok y₁ ∧ Eok y₂
  · rw [ite_eq_left hok, ite_eq_left hok]
    set w : ℕ := (Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card
    have hprob_nn : 0 ≤ markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ :=
      mul_nonneg (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y₁)
        (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y₂)
    have hgm_iff : GoodMarkov y₁ y₂ ↔ 1 ≤ w := by
      dsimp only [GoodMarkov, w]
      constructor
      · rintro ⟨_, _, t₁, t₂, h⟩
        exact Finset.card_pos.2 ⟨(t₁, t₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
      · intro hw
        rcases Finset.card_pos.1 (by omega : 0 < w) with ⟨⟨t₁, t₂⟩, ht⟩
        exact ⟨hok.1, hok.2, t₁, t₂, (Finset.mem_filter.1 ht).2⟩
    have hite : ∀ (inst : Decidable (GoodMarkov y₁ y₂)),
        (@ite ℝ (GoodMarkov y₁ y₂) inst
          (markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂) 0) =
        markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ * (if 1 ≤ w then (1 : ℝ) else 0) := by
      intro inst
      by_cases hw : 1 ≤ w
      · rw [ite_eq_left (hgm_iff.2 hw), ite_eq_left hw, mul_one]
      · rw [ite_eq_right (mt hgm_iff.1 hw), ite_eq_right hw, mul_zero]
    rw [hite _, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (basic_bonferroni_ineq w) hprob_nn
  · have hnot : ¬ GoodMarkov y₁ y₂ := fun h => hok ⟨h.1, h.2.1⟩
    rw [ite_eq_right hok, ite_eq_right hok, ite_eq_right hnot, sub_zero]

/-- Truncated-pair predicate corresponding to `dpGoodEvent` on length-`2L` trails. -/
def dpTruncPair {r L : ℕ} {Λ : Subgroup (ZMod r)ˣ} (τ₁ τ₂ : Fin (2 * L + 1) × (Fin (2 * L) → Orb r Λ)) : Prop :=
  τ₁.1.val = 2 * L ∧ Function.Injective τ₁.2 ∧
  ∃ t₁ t₂ : Fin L, t₂.val < τ₂.1.val ∧
    τ₁.2 ⟨t₁.val, by omega⟩ = τ₂.2 ⟨t₂.val, by omega⟩

lemma dpTruncPair_hits {r L : ℕ} (Λ : Subgroup (ZMod r)ˣ)
    (τ₁ τ₂ : Fin (2 * L + 1) × (Fin (2 * L) → Orb r Λ))
    (h : dpTruncPair (Λ := Λ) τ₁ τ₂) :
    (truncVset Λ τ₁ ∩ truncVset Λ τ₂).Nonempty := by
  rcases h with ⟨hfull, _, t₁, t₂, ht₂, hEq⟩
  refine ⟨τ₁.2 ⟨t₁.val, by omega⟩, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.2 ⟨⟨t₁.val, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  · exact Finset.mem_image.2 ⟨⟨t₂.val, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ht₂⟩, hEq.symm⟩

lemma dpGoodEvent_iff_exists_dpTruncPair {r k L M : ℕ} [NeZero r]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : Fin M → ZMod r) :
    dpGoodEvent Λ rep R L B h x₀ ↔
      ∃ α β : Fin M, α < β ∧
        dpTruncPair (truncKey Λ rep R (2 * L) B h (x₀ α))
                    (truncKey Λ rep R (2 * L) B h (x₀ β)) := by
  set P := quotKernel Λ rep R
  unfold dpGoodEvent dpTruncPair
  refine exists_congr fun α => exists_congr fun β => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hα_inj, hα_good, t₁, t₂, hcoll, hβ_good⟩
    have hstopα : (truncStop Λ rep R (2 * L) B h (x₀ α)).val = 2 * L :=
      (truncStop_eq_last_iff Λ rep R (2 * L) B h (x₀ α)).2 hα_good
    have hγα : (truncKey Λ rep R (2 * L) B h (x₀ α)).2 =
        fun s : Fin (2 * L) => rhoTrail Λ rep R h (orbMk Λ (x₀ α)) s.val := by
      funext s; dsimp only [truncKey]; rw [ite_eq_left (by rw [hstopα]; exact s.2)]
    have hstopβ : t₂.val < (truncStop Λ rep R (2 * L) B h (x₀ β)).val := by
      refine (truncStop_lt_iff Λ rep R (2 * L) B h (x₀ β) ⟨t₂.val, by omega⟩).2 ?_
      intro s hs
      have hsL : s.val < L := lt_of_le_of_lt (show s.val ≤ t₂.val from hs) t₂.2
      exact hβ_good ⟨s.val, hsL⟩ (show s.val ≤ t₂.val from hs)
    refine ⟨hstopα, by rw [hγα]; exact hα_inj, t₁, t₂, hstopβ, ?_⟩
    rw [hγα]
    dsimp only [truncKey]
    rw [ite_eq_left hstopβ]
    exact hcoll
  · rintro ⟨hstopα, hγ_inj, t₁, t₂, hstopβ, hEq⟩
    dsimp only [truncKey] at hstopα hstopβ
    have hα_good : ∀ s : Fin (2 * L),
        nuBar Λ P (2 * L) (rhoTrail Λ rep R h (orbMk Λ (x₀ α)) s.val) ≤
          B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ (x₀ α)) s.val) :=
      (truncStop_eq_last_iff Λ rep R (2 * L) B h (x₀ α)).1 hstopα
    have hγα : (truncKey Λ rep R (2 * L) B h (x₀ α)).2 =
        fun s : Fin (2 * L) => rhoTrail Λ rep R h (orbMk Λ (x₀ α)) s.val := by
      funext s; dsimp only [truncKey]; rw [ite_eq_left (by rw [hstopα]; exact s.2)]
    rw [hγα] at hγ_inj hEq
    dsimp only [truncKey] at hEq
    rw [ite_eq_left hstopβ] at hEq
    refine ⟨hγ_inj, hα_good, t₁, t₂, hEq, ?_⟩
    intro s hs
    have hall := (truncStop_lt_iff Λ rep R (2 * L) B h (x₀ β) ⟨t₂.val, by omega⟩).1 hstopβ
    exact hall ⟨s.val, by omega⟩ (show s.val ≤ t₂.val from hs)

/-- Explicit `p_2` lower bound for distinguished-point multi-trail (Theorem 9.1), using the
gap-free `1{w₁ ≥ 1 ∧ w₂ = 0} ≥ w₁ - C(w₁ + w₂, 2)` inequality and Lemma 4.4 at `2L`. -/
theorem p2_lower_bound_dp {r m k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hR_nz : ∀ j, R j ≠ 0)
    (hγ : gammaBound Λ R < 1) (hL : 2 ≤ L) {δh : ℝ} (hδ0 : 0 < δh)
    (hη_lt : etaUB r m k (2 * L) (gammaBound Λ R) (epsBound Λ R) +
      etaH (2 * L) (epsBound Λ R) (truncB (2 * L) (epsBound Λ R) δh) < 1) :
    let γ := gammaBound Λ R; let ε := epsBound Λ R; let B₂ := truncB (2 * L) ε δh
    let η₂ := etaUB r m k (2 * L) γ ε; let ηh₂ := etaH (2 * L) ε B₂
    let ρdp := (1 - η₂ - ηh₂) ^ 2 -
      4 * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) *
        (deltaSame r m k (2 * L) 2 γ ε + deltaRev r m k (2 * L) 2 γ ε)
    ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp ≤
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        dpTruncPair (truncKey Λ rep R (2 * L) B₂ p.1 (p.2 0))
                    (truncKey Λ rep R (2 * L) B₂ p.1 (p.2 1))) := by
  intro γ ε B₂ η₂ ηh₂ ρdp
  set P := quotKernel Λ rep R
  let Eok : (Fin (2 * L) → Orb r Λ) → Prop := fun y =>
    Function.Injective y ∧ ∀ s : Fin (2 * L), nuBar Λ P (2 * L) (y s) ≤ B₂ * muOrb Λ (y s)
  let W1 : (Fin (2 * L) → Orb r Λ) → (Fin (2 * L) → Orb r Λ) → Finset (Fin (2 * L) × Fin (2 * L)) :=
    fun y₁ y₂ => Finset.univ.filter (fun p : Fin (2 * L) × Fin (2 * L) =>
      p.1.val < L ∧ p.2.val < L ∧ y₁ p.1 = y₂ p.2)
  let W2 : (Fin (2 * L) → Orb r Λ) → (Fin (2 * L) → Orb r Λ) → Finset (Fin (2 * L) × Fin (2 * L)) :=
    fun y₁ y₂ => Finset.univ.filter (fun p : Fin (2 * L) × Fin (2 * L) =>
      ¬ (p.1.val < L ∧ p.2.val < L) ∧ y₁ p.1 = y₂ p.2)
  let GoodMarkov : (Fin (2 * L) → Orb r Λ) → (Fin (2 * L) → Orb r Λ) → Prop := fun y₁ y₂ =>
    Eok y₁ ∧ Eok y₂ ∧ 1 ≤ (W1 y₁ y₂).card ∧ (W2 y₁ y₂).card = 0
  -- Step 1: 2-trail lazy coupling at length `2L`.
  have hcouple := twoTrail_coupling_lower_bound Λ rep R hk (by omega : 1 ≤ 2 * L)
    (fun p => dpTruncPair (truncKey Λ rep R (2 * L) B₂ p.1 (p.2 0))
                          (truncKey Λ rep R (2 * L) B₂ p.1 (p.2 1)))
    GoodMarkov
    (fun y₁ y₂ ⟨h1, h2, hw1, _⟩ => by
      rcases Finset.card_pos.1 (by omega : 0 < (W1 y₁ y₂).card) with ⟨⟨s, t⟩, hst⟩
      exact ⟨h1.1, h2.1, t, s, (Finset.mem_filter.1 hst).2.2.2⟩)
    (fun y₁ y₂ ⟨h1, h2, _, hw2⟩ σ _ ⟨s, hs⟩ h x₀ hm1 hm2 => by
      -- Since `W2 = ∅` and `y₁ s = y₂ σ`, we must have `s.val < L` and `σ.val < L`!
      have hboth_lt : s.val < L ∧ σ.val < L := by
        by_contra hnot
        have hmem : (s, σ) ∈ W2 y₁ y₂ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot, hs⟩
        have hpos : 0 < (W2 y₁ y₂).card := Finset.card_pos.2 ⟨(s, σ), hmem⟩
        omega
      have hstop0 : (truncStop Λ rep R (2 * L) B₂ h (x₀ 0)).val = 2 * L :=
        (truncStop_eq_last_iff Λ rep R (2 * L) B₂ h (x₀ 0)).2 fun t => by rw [hm1 t]; exact h1.2 t
      have hγ0 : (truncKey Λ rep R (2 * L) B₂ h (x₀ 0)).2 = y₁ := by
        funext t; dsimp only [truncKey]; rw [ite_eq_left (by rw [hstop0]; exact t.2), hm1 t]
      have hstop1 : σ.val < (truncStop Λ rep R (2 * L) B₂ h (x₀ 1)).val :=
        (truncStop_lt_iff Λ rep R (2 * L) B₂ h (x₀ 1) σ).2 fun t ht => by rw [hm2 t ht]; exact h2.2 t
      refine ⟨hstop0, by rw [hγ0]; exact h1.1, ⟨s.val, hboth_lt.1⟩, ⟨σ.val, hboth_lt.2⟩, hstop1, ?_⟩
      rw [hγ0]
      dsimp only [truncKey]
      rw [ite_eq_left hstop1, hm2 σ le_rfl]
      exact hs)
  -- Step 2: `Pr[Eok] ≥ 1 - η₂ - ηh₂`.
  have hEok_ge : 1 - η₂ - ηh₂ ≤ ∑ y ∈ Finset.univ.filter Eok, markovTrailProb Λ P y :=
    markov_good_prob_ge Λ hm hm2 rep hrep hk R hR_inj hR_nz hγ (by omega : 2 ≤ 2 * L) hδ0
  -- Step 3: Expected first-`L` hits (`markov_expected_hits_ge`) and Bonferroni at `2L`.
  have h1st := markov_expected_hits_ge Λ rep R hk (by omega : 1 ≤ L) (by omega : L ≤ 2 * L)
    Eok (p_ok := 1 - η₂ - ηh₂) (by linarith) hEok_ge
  have hbonf := bonferroni_double_intersection_le Λ hm hm2 rep hrep hk R hR_inj hγ
    (L := 2 * L) (j₁ := 2) (j₂ := 2) (by omega) le_rfl (by omega) Eok (fun _ hy => hy.1)
  have hW1_card : ∀ y₁ y₂ : Fin (2 * L) → Orb r Λ,
      (Finset.univ.filter (fun p : Fin L × Fin L =>
        y₁ ⟨p.1.val, lt_of_lt_of_le p.1.2 (by omega)⟩ =
        y₂ ⟨p.2.val, lt_of_lt_of_le p.2.2 (by omega)⟩)).card = (W1 y₁ y₂).card := by
    intro y₁ y₂
    refine Finset.card_bij (fun p _ => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1.2, p.2.2, h⟩
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg (fun q : Fin (2 * L) × Fin (2 * L) => q.1.val) hEq
      have h2 := congrArg (fun q : Fin (2 * L) × Fin (2 * L) => q.2.val) hEq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · rintro ⟨a, b⟩ hab
      have h := (Finset.mem_filter.1 hab).2
      exact ⟨(⟨a.val, h.1⟩, ⟨b.val, h.2.1⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.2⟩,
        Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
  have hWall_card : ∀ (y₁ y₂ : Fin (2 * L) → Orb r Λ)
      (inst : DecidablePred (fun p : Fin (2 * L) × Fin (2 * L) => y₁ p.1 = y₂ p.2)),
      (@Finset.filter (Fin (2 * L) × Fin (2 * L)) (fun p => y₁ p.1 = y₂ p.2)
        inst Finset.univ).card =
        (W1 y₁ y₂).card + (W2 y₁ y₂).card := by
    intro y₁ y₂
    have hdisj : Disjoint (W1 y₁ y₂) (W2 y₁ y₂) := Finset.disjoint_left.2 fun p h1 h2 =>
      (Finset.mem_filter.1 h2).2.1 ⟨(Finset.mem_filter.1 h1).2.1, (Finset.mem_filter.1 h1).2.2.1⟩
    have hunion0 : W1 y₁ y₂ ∪ W2 y₁ y₂ =
        Finset.univ.filter (fun p : Fin (2 * L) × Fin (2 * L) => y₁ p.1 = y₂ p.2) := by
      ext p
      simp only [W1, W2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcard0 :
        (Finset.univ.filter (fun p : Fin (2 * L) × Fin (2 * L) => y₁ p.1 = y₂ p.2)).card =
          (W1 y₁ y₂).card + (W2 y₁ y₂).card := by
      rw [← hunion0, Finset.card_union_of_disjoint hdisj]
    intro inst
    rw [← hcard0]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h4_eq :
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * ρdp =
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 - η₂ - ηh₂) ^ 2 -
      (((2 * L : ℕ) : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) *
        (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) *
        (deltaSame r m k (2 * L) 2 γ ε + deltaRev r m k (2 * L) 2 γ ε) := by
    dsimp only [ρdp]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [h4_eq]
  refine (sub_le_sub h1st hbonf).trans ?_
  refine LE.le.trans ?_ hcouple
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y₂ _ => ?_
  by_cases hok : Eok y₁ ∧ Eok y₂
  · rw [ite_eq_left hok, ite_eq_left hok]
    rw [hW1_card y₁ y₂, hWall_card y₁ y₂ _]
    set w₁ := (W1 y₁ y₂).card
    set w₂ := (W2 y₁ y₂).card
    have hprob_nn : 0 ≤ markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ :=
      mul_nonneg (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y₁)
        (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y₂)
    have hgm_iff : GoodMarkov y₁ y₂ ↔ 1 ≤ w₁ ∧ w₂ = 0 := by
      dsimp only [GoodMarkov, w₁, w₂]; simp [hok]
    have hite : ∀ (inst : Decidable (GoodMarkov y₁ y₂)),
        (@ite ℝ (GoodMarkov y₁ y₂) inst
          (markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂) 0) =
        markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
          (if 1 ≤ w₁ ∧ w₂ = 0 then (1 : ℝ) else 0) := by
      intro inst
      by_cases hw : 1 ≤ w₁ ∧ w₂ = 0
      · rw [ite_eq_left (hgm_iff.2 hw), ite_eq_left hw, mul_one]
      · rw [ite_eq_right (mt hgm_iff.1 hw), ite_eq_right hw, mul_zero]
    rw [hite _, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (dp_bonferroni_ineq w₁ w₂) hprob_nn
  · have hnot : ¬ GoodMarkov y₁ y₂ := fun h => hok ⟨h.1, h.2.1⟩
    rw [ite_eq_right hok, ite_eq_right hok, ite_eq_right hnot, sub_zero]

end
end QuotientRhoMixing
