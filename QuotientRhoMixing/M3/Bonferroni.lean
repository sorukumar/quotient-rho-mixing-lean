/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Operators
public import QuotientRhoMixing.M1.OrbL2
public import QuotientRhoMixing.M1_QuotientSpectral
public import QuotientRhoMixing.M3.MarkovTrails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Bonferroni Double-Intersection Bound (Lemma 4.4)

Proves Part 4 of Theorem 7 (`trail_survival_truncation_and_bonferroni`):
for two independent length-`L` Markov chains `Y⁽¹⁾, Y⁽²⁾` starting from `μ_orb` and any
injective-enforcing event `Eok`, the expected double-intersection count `E[C(W_ok, 2)]` is bounded
by `(L² / N) * (1 + (m - 1) / r) * (1 + ε²) * (deltaSame j₁ + deltaRev j₂)`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Finite Telescoping Geometric Series Bounds -/

private lemma sum_geom_Icc_one_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ N : ℕ, ∑ s ∈ Finset.Icc 1 N, γ ^ s ≤ γ / (1 - γ) := by
  intro N
  have hpos : 0 < 1 - γ := by linarith
  rw [le_div_iff₀ hpos]
  have hid : ∀ n : ℕ, (∑ s ∈ Finset.Icc 1 n, γ ^ s) * (1 - γ) = γ - γ ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert hmem, add_mul, ih]
        rw [pow_succ]
        ring
  rw [hid N]
  linarith [pow_nonneg hγ0 (N + 1)]

private lemma sum_same_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {j₁ : ℕ} (hj₁ : 2 ≤ j₁)
    (M : ℕ) :
    ∑ j ∈ Finset.Icc (j₁ + 1) M, ((j : ℝ) - 1) * γ ^ j ≤
      γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2 := by
  let F : ℕ → ℝ := fun n => γ ^ (n + 1) * ((n : ℝ) - ((n : ℝ) - 1) * γ)
  have hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : 0 ≤ (n : ℝ) - ((n : ℝ) - 1) * γ := by nlinarith
    exact mul_nonneg (pow_nonneg hγ0 (n + 1)) hfac
  have hden : 0 < (1 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hden]
  by_cases hM : M < j₁ + 1
  · have hemp : Finset.Icc (j₁ + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, zero_mul]
    exact hF_nn j₁ (by omega)
  · have hge : j₁ ≤ M := by omega
    have htele : ∀ d : ℕ,
        (∑ j ∈ Finset.Icc (j₁ + 1) (j₁ + d), ((j : ℝ) - 1) * γ ^ j) * (1 - γ) ^ 2 =
          F j₁ - F (j₁ + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hIcc : Finset.Icc (j₁ + 1) (j₁ + (d + 1)) =
              insert (j₁ + d + 1) (Finset.Icc (j₁ + 1) (j₁ + d)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : j₁ + d + 1 ∉ Finset.Icc (j₁ + 1) (j₁ + d) := by simp
          rw [hIcc, Finset.sum_insert hnot, add_mul, ih]
          have hstep : F (j₁ + d) - F (j₁ + (d + 1)) =
              (((j₁ + d + 1 : ℕ) : ℝ) - 1) * γ ^ (j₁ + d + 1) * (1 - γ) ^ 2 := by
            dsimp only [F]
            have hp : j₁ + (d + 1) + 1 = (j₁ + d + 1) + 1 := by omega
            rw [hp, pow_succ]
            push_cast
            ring
          linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [htele d]
    linarith [hF_nn (j₁ + d) (by omega)]

private lemma sum_rev_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {j₂ : ℕ} (hj₂ : 1 ≤ j₂)
    (M : ℕ) :
    ∑ j ∈ Finset.Icc (j₂ + 1) M, (2 * (j : ℝ) - 1) * γ ^ j ≤
      γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2 := by
  let G : ℕ → ℝ := fun n => γ ^ (n + 1) * (2 * (n : ℝ) + 1 - (2 * (n : ℝ) - 1) * γ)
  have hG_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ G n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : 0 ≤ 2 * (n : ℝ) + 1 - (2 * (n : ℝ) - 1) * γ := by nlinarith
    exact mul_nonneg (pow_nonneg hγ0 (n + 1)) hfac
  have hden : 0 < (1 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hden]
  by_cases hM : M < j₂ + 1
  · have hemp : Finset.Icc (j₂ + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, zero_mul]
    exact hG_nn j₂ hj₂
  · have hge : j₂ ≤ M := by omega
    have htele : ∀ d : ℕ,
        (∑ j ∈ Finset.Icc (j₂ + 1) (j₂ + d), (2 * (j : ℝ) - 1) * γ ^ j) * (1 - γ) ^ 2 =
          G j₂ - G (j₂ + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hIcc : Finset.Icc (j₂ + 1) (j₂ + (d + 1)) =
              insert (j₂ + d + 1) (Finset.Icc (j₂ + 1) (j₂ + d)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : j₂ + d + 1 ∉ Finset.Icc (j₂ + 1) (j₂ + d) := by simp
          rw [hIcc, Finset.sum_insert hnot, add_mul, ih]
          have hstep : G (j₂ + d) - G (j₂ + (d + 1)) =
              (2 * ((j₂ + d + 1 : ℕ) : ℝ) - 1) * γ ^ (j₂ + d + 1) * (1 - γ) ^ 2 := by
            dsimp only [G]
            have hp : j₂ + (d + 1) + 1 = (j₂ + d + 1) + 1 := by omega
            rw [hp, pow_succ]
            push_cast
            ring
          linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [htele d]
    linarith [hG_nn (j₂ + d) (by omega)]

/-! ### Part 2: Ordered-Pair Index Sets and Combinatorial Counting -/

private def ordPairs (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private lemma card_ordPairs_le (L : ℕ) :
    ((ordPairs L).card : ℝ) ≤ (L : ℝ) ^ 2 / 2 := by
  have h2 : 2 * (ordPairs L).card ≤ L * L := by
    let revOrd : Finset (Fin L × Fin L) := Finset.univ.filter (fun p => p.2 < p.1)
    have hcard_rev : revOrd.card = (ordPairs L).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [revOrd, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [revOrd, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    have hdisj : Disjoint (ordPairs L) revOrd := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [ordPairs, revOrd, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hle : (ordPairs L ∪ revOrd).card ≤ (Finset.univ : Finset (Fin L × Fin L)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hcard_rev, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle
    omega
  have h2R : (2 : ℝ) * ((ordPairs L).card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : ((2 * (ordPairs L).card : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    nlinarith
  linarith

private lemma sum_ordPairs_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (L : ℕ) :
    ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) ≤ (L : ℝ) * (γ / (1 - γ)) := by
  have hle :
      ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) ≤
        ∑ _t₁ : Fin L, ∑ s ∈ Finset.Icc 1 L, γ ^ s := by
    have hfib :
        ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) =
          ∑ t₁ : Fin L, ∑ p ∈ (ordPairs L).filter (fun p => p.1 = t₁), γ ^ (p.2.val - p.1.val) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    refine Finset.sum_le_sum fun t₁ _ => ?_
    have himg :
        ∑ p ∈ (ordPairs L).filter (fun p => p.1 = t₁), γ ^ (p.2.val - p.1.val) =
          ∑ s ∈ ((ordPairs L).filter (fun p => p.1 = t₁)).image (fun p => p.2.val - p.1.val),
            γ ^ s := by
      symm
      refine Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq => ?_
      simp only [ordPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def] at hp₁ hp₂
      ext
      · rw [hp₁.2, hp₂.2]
      · omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hγ0 _)
    intro s hs
    simp only [Finset.mem_image, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hs
    obtain ⟨p, ⟨hlt, _⟩, rfl⟩ := hs
    simp only [Finset.mem_Icc]
    have hp2 := p.2.isLt
    omega
  calc
    ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val)
      ≤ ∑ _t₁ : Fin L, ∑ s ∈ Finset.Icc 1 L, γ ^ s := hle
    _ = (L : ℝ) * ∑ s ∈ Finset.Icc 1 L, γ ^ s := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (γ / (1 - γ)) :=
          mul_le_mul_of_nonneg_left (sum_geom_Icc_one_le hγ0 hγ1 L) (Nat.cast_nonneg L)

private lemma card_smallSumSet_eq : ∀ j : ℕ,
    ((Finset.Icc 1 j ×ˢ Finset.Icc 1 j).filter (fun s => s.1 + s.2 ≤ j)).card = j.choose 2
  | 0 => by simp
  | j + 1 => by
      let S := (Finset.Icc 1 (j + 1) ×ˢ Finset.Icc 1 (j + 1)).filter (fun s => s.1 + s.2 ≤ j + 1)
      have hsplit : S.card =
          (S.filter (fun s => s.1 + s.2 ≤ j)).card + (S.filter (fun s => ¬ s.1 + s.2 ≤ j)).card := by
        have h := Finset.sum_filter_add_sum_filter_not S (fun s => s.1 + s.2 ≤ j) (fun _ => (1 : ℕ))
        simpa using h.symm
      have h1 : S.filter (fun s => s.1 + s.2 ≤ j) =
          (Finset.Icc 1 j ×ˢ Finset.Icc 1 j).filter (fun s => s.1 + s.2 ≤ j) := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      have h2 : (S.filter (fun s => ¬ s.1 + s.2 ≤ j)).card = j := by
        have hbij : (S.filter (fun s => ¬ s.1 + s.2 ≤ j)).card = (Finset.Icc 1 j).card := by
          refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
          · intro ⟨a, b⟩ hs
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs ⊢
            omega
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
            dsimp only at heq
            ext <;> omega
          · intro a ha
            simp only [Finset.mem_Icc] at ha
            refine ⟨(a, j + 1 - a), ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            omega
        rw [hbij, Nat.card_Icc]
        omega
      rw [hsplit, h1, h2, card_smallSumSet_eq j, Nat.choose_succ_succ, Nat.choose_one_right,
        add_comm]

private lemma card_samePairs_small_le (L j₁ : ℕ) :
    (((ordPairs L ×ˢ ordPairs L).filter
      (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)).card : ℝ) ≤
      (L : ℝ) ^ 2 * (j₁.choose 2 : ℝ) := by
  have hnat :
      ((ordPairs L ×ˢ ordPairs L).filter
        (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)).card ≤
        L * L * j₁.choose 2 := by
    let T : Finset ((Fin L × Fin L) × (ℕ × ℕ)) :=
      (Finset.univ : Finset (Fin L × Fin L)) ×ˢ
        ((Finset.Icc 1 j₁ ×ˢ Finset.Icc 1 j₁).filter (fun s => s.1 + s.2 ≤ j₁))
    have hinj :
        ((ordPairs L ×ˢ ordPairs L).filter
          (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun q => ((q.1.1, q.2.1), (q.1.2.val - q.1.1.val, q.2.2.val - q.2.1.val))) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
          Finset.mem_univ, true_and, Fin.lt_def, T, Finset.mem_Icc] at hq ⊢
        omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
          Finset.mem_univ, true_and, Fin.lt_def] at hq₁ hq₂
        have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) heq
        have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun x => x.1.2) heq
        have hd1 : q₁.1.2.val - q₁.1.1.val = q₂.1.2.val - q₂.1.1.val := congrArg (fun x => x.2.1) heq
        have hd2 : q₁.2.2.val - q₁.2.1.val = q₂.2.2.val - q₂.2.1.val := congrArg (fun x => x.2.2) heq
        have hv11 : q₁.1.1.val = q₂.1.1.val := congrArg Fin.val h11
        have hv21 : q₁.2.1.val = q₂.2.1.val := congrArg Fin.val h21
        have h12 : q₁.1.2 = q₂.1.2 := Fin.ext (by omega)
        have h22 : q₁.2.2 = q₂.2.2 := Fin.ext (by omega)
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    have hT : T.card = L * L * j₁.choose 2 := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        card_smallSumSet_eq]
    omega
  have hcast :
      (((ordPairs L ×ˢ ordPairs L).filter
        (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)).card : ℝ) ≤
        ((L * L * j₁.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  nlinarith

private lemma sum_samePairs_large_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {j₁ : ℕ}
    (hj₁ : 2 ≤ j₁) (L : ℕ) :
    ∑ q ∈ (ordPairs L ×ˢ ordPairs L).filter
        (fun q => j₁ + 1 ≤ (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)),
      γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) ≤
      (L : ℝ) ^ 2 * (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2) := by
  let S := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => j₁ + 1 ≤ (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val))
  let R := (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun s => j₁ + 1 ≤ s.1 + s.2)
  let T : Finset ((Fin L × Fin L) × (ℕ × ℕ)) := (Finset.univ : Finset (Fin L × Fin L)) ×ˢ R
  let φ : ((Fin L × Fin L) × (Fin L × Fin L)) → ((Fin L × Fin L) × (ℕ × ℕ)) :=
    fun q => ((q.1.1, q.2.1), (q.1.2.val - q.1.1.val, q.2.2.val - q.2.1.val))
  have hS_le_T :
      ∑ q ∈ S, γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) ≤
        ∑ x ∈ T, γ ^ (x.2.1 + x.2.2) := by
    have himg :
        ∑ q ∈ S, γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) =
          ∑ x ∈ S.image φ, γ ^ (x.2.1 + x.2.2) := by
      symm
      refine Finset.sum_image fun q₁ hq₁ q₂ hq₂ heq => ?_
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
        Finset.mem_univ, true_and, Fin.lt_def] at hq₁ hq₂
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) heq
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun x => x.1.2) heq
      have hd1 : q₁.1.2.val - q₁.1.1.val = q₂.1.2.val - q₂.1.1.val := congrArg (fun x => x.2.1) heq
      have hd2 : q₁.2.2.val - q₁.2.1.val = q₂.2.2.val - q₂.2.1.val := congrArg (fun x => x.2.2) heq
      have hv11 : q₁.1.1.val = q₂.1.1.val := congrArg Fin.val h11
      have hv21 : q₁.2.1.val = q₂.2.1.val := congrArg Fin.val h21
      exact Prod.ext (Prod.ext h11 (Fin.ext (by omega))) (Prod.ext h21 (Fin.ext (by omega)))
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hγ0 _)
    intro x hx
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_product, ordPairs,
      Finset.mem_univ, true_and, Fin.lt_def] at hx
    obtain ⟨q, ⟨⟨h1, h2⟩, hge⟩, rfl⟩ := hx
    simp only [T, R, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_Icc, φ]
    have hq1 := q.1.2.isLt
    have hq2 := q.2.2.isLt
    omega
  have hT_eq : ∑ x ∈ T, γ ^ (x.2.1 + x.2.2) = (L : ℝ) ^ 2 * ∑ s ∈ R, γ ^ (s.1 + s.2) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, sq]
  have hR_le :
      ∑ s ∈ R, γ ^ (s.1 + s.2) ≤ ∑ j ∈ Finset.Icc (j₁ + 1) (2 * L), ((j : ℝ) - 1) * γ ^ j := by
    have hfib :
        ∑ s ∈ R, γ ^ (s.1 + s.2) =
          ∑ j ∈ Finset.Icc (j₁ + 1) (2 * L), ∑ s ∈ R.filter (fun s => s.1 + s.2 = j), γ ^ (s.1 + s.2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro s hs
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs ⊢
      omega
    rw [hfib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_ge : 1 ≤ j := by
      simp only [Finset.mem_Icc] at hj
      omega
    have hconst :
        ∑ s ∈ R.filter (fun s => s.1 + s.2 = j), γ ^ (s.1 + s.2) =
          ((R.filter (fun s => s.1 + s.2 = j)).card : ℝ) * γ ^ j := by
      have hc : ∑ s ∈ R.filter (fun s => s.1 + s.2 = j), γ ^ (s.1 + s.2) =
          ∑ _s ∈ R.filter (fun s => s.1 + s.2 = j), γ ^ j :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard : (R.filter (fun s => s.1 + s.2 = j)).card ≤ j - 1 := by
      have hinj : (R.filter (fun s => s.1 + s.2 = j)).card ≤ (Finset.Icc 1 (j - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun s => s.1) ?_ ?_
        · intro s hs
          simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs ⊢
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          dsimp only at heq
          ext <;> omega
      rw [Nat.card_Icc] at hinj
      omega
    have hcardR : ((R.filter (fun s => s.1 + s.2 = j)).card : ℝ) ≤ (j : ℝ) - 1 := by
      have hc : ((R.filter (fun s => s.1 + s.2 = j)).card : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rwa [Nat.cast_sub hj_ge, Nat.cast_one] at hc
    exact mul_le_mul_of_nonneg_right hcardR (pow_nonneg hγ0 j)
  calc
    ∑ q ∈ S, γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val))
      ≤ (L : ℝ) ^ 2 * ∑ s ∈ R, γ ^ (s.1 + s.2) := by rw [← hT_eq]; exact hS_le_T
    _ ≤ (L : ℝ) ^ 2 * ∑ j ∈ Finset.Icc (j₁ + 1) (2 * L), ((j : ℝ) - 1) * γ ^ j :=
          mul_le_mul_of_nonneg_left hR_le (sq_nonneg _)
    _ ≤ (L : ℝ) ^ 2 * (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_same_geom_le hγ0 hγ1 hj₁ (2 * L)) (sq_nonneg _)

private lemma card_revPairs_small_le (L j₂ : ℕ) :
    (((ordPairs L ×ˢ ordPairs L).filter
      (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)).card : ℝ) ≤
      (L : ℝ) ^ 2 * (j₂ : ℝ) ^ 2 := by
  have hnat :
      ((ordPairs L ×ˢ ordPairs L).filter
        (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)).card ≤
        L * L * (j₂ * j₂) := by
    let T : Finset ((Fin L × Fin L) × (ℕ × ℕ)) :=
      (Finset.univ : Finset (Fin L × Fin L)) ×ˢ (Finset.Icc 1 j₂ ×ˢ Finset.Icc 1 j₂)
    have hinj :
        ((ordPairs L ×ˢ ordPairs L).filter
          (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun q => ((q.1.1, q.2.1), (q.1.2.val - q.1.1.val, q.2.2.val - q.2.1.val))) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
          Finset.mem_univ, true_and, Fin.lt_def, T, Finset.mem_Icc, max_le_iff] at hq ⊢
        omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
          Finset.mem_univ, true_and, Fin.lt_def] at hq₁ hq₂
        have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) heq
        have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun x => x.1.2) heq
        have hd1 : q₁.1.2.val - q₁.1.1.val = q₂.1.2.val - q₂.1.1.val := congrArg (fun x => x.2.1) heq
        have hd2 : q₁.2.2.val - q₁.2.1.val = q₂.2.2.val - q₂.2.1.val := congrArg (fun x => x.2.2) heq
        have hv11 : q₁.1.1.val = q₂.1.1.val := congrArg Fin.val h11
        have hv21 : q₁.2.1.val = q₂.2.1.val := congrArg Fin.val h21
        exact Prod.ext (Prod.ext h11 (Fin.ext (by omega))) (Prod.ext h21 (Fin.ext (by omega)))
    have hT : T.card = L * L * (j₂ * j₂) := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.card_Icc]
      have hj : j₂ + 1 - 1 = j₂ := by omega
      rw [hj]
    omega
  have hcast :
      (((ordPairs L ×ˢ ordPairs L).filter
        (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)).card : ℝ) ≤
        ((L * L * (j₂ * j₂) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  nlinarith

private lemma sum_revPairs_large_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {j₂ : ℕ}
    (hj₂ : 1 ≤ j₂) (L : ℕ) :
    ∑ q ∈ (ordPairs L ×ˢ ordPairs L).filter
        (fun q => j₂ + 1 ≤ max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)),
      γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
      (L : ℝ) ^ 2 * (γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2) := by
  let S := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => j₂ + 1 ≤ max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val))
  let R := (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun s => j₂ + 1 ≤ max s.1 s.2)
  let T : Finset ((Fin L × Fin L) × (ℕ × ℕ)) := (Finset.univ : Finset (Fin L × Fin L)) ×ˢ R
  let φ : ((Fin L × Fin L) × (Fin L × Fin L)) → ((Fin L × Fin L) × (ℕ × ℕ)) :=
    fun q => ((q.1.1, q.2.1), (q.1.2.val - q.1.1.val, q.2.2.val - q.2.1.val))
  have hS_le_T :
      ∑ q ∈ S, γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
        ∑ x ∈ T, γ ^ (max x.2.1 x.2.2) := by
    have himg :
        ∑ q ∈ S, γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) =
          ∑ x ∈ S.image φ, γ ^ (max x.2.1 x.2.2) := by
      symm
      refine Finset.sum_image fun q₁ hq₁ q₂ hq₂ heq => ?_
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, ordPairs,
        Finset.mem_univ, true_and, Fin.lt_def] at hq₁ hq₂
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) heq
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun x => x.1.2) heq
      have hd1 : q₁.1.2.val - q₁.1.1.val = q₂.1.2.val - q₂.1.1.val := congrArg (fun x => x.2.1) heq
      have hd2 : q₁.2.2.val - q₁.2.1.val = q₂.2.2.val - q₂.2.1.val := congrArg (fun x => x.2.2) heq
      have hv11 : q₁.1.1.val = q₂.1.1.val := congrArg Fin.val h11
      have hv21 : q₁.2.1.val = q₂.2.1.val := congrArg Fin.val h21
      exact Prod.ext (Prod.ext h11 (Fin.ext (by omega))) (Prod.ext h21 (Fin.ext (by omega)))
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hγ0 _)
    intro x hx
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_product, ordPairs,
      Finset.mem_univ, true_and, Fin.lt_def] at hx
    obtain ⟨q, ⟨⟨h1, h2⟩, hge⟩, rfl⟩ := hx
    simp only [T, R, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_Icc, φ]
    have hq1 := q.1.2.isLt
    have hq2 := q.2.2.isLt
    omega
  have hT_eq : ∑ x ∈ T, γ ^ (max x.2.1 x.2.2) = (L : ℝ) ^ 2 * ∑ s ∈ R, γ ^ (max s.1 s.2) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, sq]
  have hR_le :
      ∑ s ∈ R, γ ^ (max s.1 s.2) ≤ ∑ j ∈ Finset.Icc (j₂ + 1) L, (2 * (j : ℝ) - 1) * γ ^ j := by
    have hfib :
        ∑ s ∈ R, γ ^ (max s.1 s.2) =
          ∑ j ∈ Finset.Icc (j₂ + 1) L, ∑ s ∈ R.filter (fun s => max s.1 s.2 = j), γ ^ (max s.1 s.2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro s hs
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs ⊢
      exact ⟨hs.2, max_le hs.1.1.2 hs.1.2.2⟩
    rw [hfib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_ge : 1 ≤ j := by
      simp only [Finset.mem_Icc] at hj
      omega
    have hconst :
        ∑ s ∈ R.filter (fun s => max s.1 s.2 = j), γ ^ (max s.1 s.2) =
          ((R.filter (fun s => max s.1 s.2 = j)).card : ℝ) * γ ^ j := by
      have hc : ∑ s ∈ R.filter (fun s => max s.1 s.2 = j), γ ^ (max s.1 s.2) =
          ∑ _s ∈ R.filter (fun s => max s.1 s.2 = j), γ ^ j :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard : (R.filter (fun s => max s.1 s.2 = j)).card ≤ 2 * j - 1 := by
      let A : Finset (ℕ × ℕ) := ({j} : Finset ℕ) ×ˢ Finset.Icc 1 j
      let B : Finset (ℕ × ℕ) := Finset.Icc 1 (j - 1) ×ˢ ({j} : Finset ℕ)
      have hsub : R.filter (fun s => max s.1 s.2 = j) ⊆ A ∪ B := by
        intro s hs
        simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_singleton, A, B] at hs ⊢
        rcases le_total s.1 s.2 with hle | hle
        · have hs2 : s.2 = j := by
            have := hs.2
            rwa [max_eq_right hle] at this
          by_cases hs1 : s.1 = j
          · exact Or.inl ⟨hs1, hs.1.1.2.1, by omega⟩
          · exact Or.inr ⟨⟨hs.1.1.1.1, by omega⟩, hs2⟩
        · have hs1 : s.1 = j := by
            have := hs.2
            rwa [max_eq_left hle] at this
          exact Or.inl ⟨hs1, hs.1.1.2.1, by omega⟩
      have hle_ab : (R.filter (fun s => max s.1 s.2 = j)).card ≤ A.card + B.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
      have hA : A.card = j := by simp [A, Nat.card_Icc]
      have hB : B.card = j - 1 := by
        simp only [B, Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc]
        omega
      omega
    have hcardR : ((R.filter (fun s => max s.1 s.2 = j)).card : ℝ) ≤ 2 * (j : ℝ) - 1 := by
      have hc : ((R.filter (fun s => max s.1 s.2 = j)).card : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      have h2j : 1 ≤ 2 * j := by omega
      rwa [Nat.cast_sub h2j, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
    exact mul_le_mul_of_nonneg_right hcardR (pow_nonneg hγ0 j)
  calc
    ∑ q ∈ S, γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val))
      ≤ (L : ℝ) ^ 2 * ∑ s ∈ R, γ ^ (max s.1 s.2) := by rw [← hT_eq]; exact hS_le_T
    _ ≤ (L : ℝ) ^ 2 * ∑ j ∈ Finset.Icc (j₂ + 1) L, (2 * (j : ℝ) - 1) * γ ^ j :=
          mul_le_mul_of_nonneg_left hR_le (sq_nonneg _)
    _ ≤ (L : ℝ) ^ 2 * (γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_rev_geom_le hγ0 hγ1 hj₂ L) (sq_nonneg _)

private lemma choose_two_le_same_add_rev {α : Type*} {L : ℕ} {y₁ y₂ : Fin L → α}
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) :
    ((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 ≤
      ((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card +
      ((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card := by
  by_cases hL : L = 0
  · subst hL
    simp
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  let z0 : Fin L := ⟨0, hLpos⟩
  let S : Finset (Fin L × Fin L) := Finset.univ.filter (fun p => y₁ p.1 = y₂ p.2)
  let Same : Finset ((Fin L × Fin L) × (Fin L × Fin L)) :=
    (ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)
  let Rev : Finset ((Fin L × Fin L) × (Fin L × Fin L)) :=
    (ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)
  rw [← Finset.card_powersetCard 2 S, ← Finset.card_disjSum]
  have hex : ∀ T ∈ S.powersetCard 2,
      ∃ a b : Fin L × Fin L, T = {a, b} ∧ a ∈ S ∧ b ∈ S ∧ a.1 < b.1 ∧ a.2 ≠ b.2 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hT.2
    have hpS : p ∈ S := hT.1 (by simp)
    have hqS : q ∈ S := hT.1 (by simp)
    have hp_eq : y₁ p.1 = y₂ p.2 := (Finset.mem_filter.1 hpS).2
    have hq_eq : y₁ q.1 = y₂ q.2 := (Finset.mem_filter.1 hqS).2
    have hne1 : p.1 ≠ q.1 := by
      intro h1
      apply hpq
      have h2 : p.2 = q.2 := hy₂ (by rw [← hp_eq, h1, hq_eq])
      exact Prod.ext h1 h2
    have hne2 : p.2 ≠ q.2 := by
      intro h2
      apply hpq
      have h1 : p.1 = q.1 := hy₁ (by rw [hp_eq, h2, ← hq_eq])
      exact Prod.ext h1 h2
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ⟨p, q, rfl, hpS, hqS, hlt, hne2⟩
    · refine ⟨q, p, ?_, hqS, hpS, hgt, hne2.symm⟩
      ext x; simp [or_comm]
  let φ : Finset (Fin L × Fin L) →
      ((Fin L × Fin L) × (Fin L × Fin L)) ⊕ ((Fin L × Fin L) × (Fin L × Fin L)) :=
    fun T =>
      if h : ∃ a b : Fin L × Fin L, T = {a, b} ∧ a ∈ S ∧ b ∈ S ∧ a.1 < b.1 ∧ a.2 ≠ b.2 then
        let a := Classical.choose h
        let b := Classical.choose (Classical.choose_spec h)
        if a.2 < b.2 then Sum.inl ((a.1, b.1), (a.2, b.2))
        else Sum.inr ((a.1, b.1), (b.2, a.2))
      else Sum.inl ((z0, z0), (z0, z0))
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro T hT
    have hT' : T ∈ S.powersetCard 2 := Finset.mem_coe.1 hT
    have h := hex T hT'
    dsimp only [φ]
    simp only [h, ↓reduceDIte]
    set a := Classical.choose h
    set b := Classical.choose (Classical.choose_spec h)
    have hspec : T = {a, b} ∧ a ∈ S ∧ b ∈ S ∧ a.1 < b.1 ∧ a.2 ≠ b.2 :=
      Classical.choose_spec (Classical.choose_spec h)
    have ha_eq : y₁ a.1 = y₂ a.2 := (Finset.mem_filter.1 hspec.2.1).2
    have hb_eq : y₁ b.1 = y₂ b.2 := (Finset.mem_filter.1 hspec.2.2.1).2
    split_ifs with hab
    · rw [Finset.mem_coe, Finset.inl_mem_disjSum]
      simp only [Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ, true_and]
      exact ⟨⟨hspec.2.2.2.1, hab⟩, ha_eq, hb_eq⟩
    · have hba : b.2 < a.2 := lt_of_le_of_ne (not_lt.1 hab) hspec.2.2.2.2.symm
      rw [Finset.mem_coe, Finset.inr_mem_disjSum]
      simp only [Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ, true_and]
      exact ⟨⟨hspec.2.2.2.1, hba⟩, ha_eq, hb_eq⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := hex T₁ (Finset.mem_coe.1 hT₁)
    have h2 := hex T₂ (Finset.mem_coe.1 hT₂)
    dsimp only [φ] at heq
    simp only [h1, h2, ↓reduceDIte] at heq
    set a₁ := Classical.choose h1
    set b₁ := Classical.choose (Classical.choose_spec h1)
    have hs₁ : T₁ = {a₁, b₁} ∧ a₁ ∈ S ∧ b₁ ∈ S ∧ a₁.1 < b₁.1 ∧ a₁.2 ≠ b₁.2 :=
      Classical.choose_spec (Classical.choose_spec h1)
    set a₂ := Classical.choose h2
    set b₂ := Classical.choose (Classical.choose_spec h2)
    have hs₂ : T₂ = {a₂, b₂} ∧ a₂ ∈ S ∧ b₂ ∈ S ∧ a₂.1 < b₂.1 ∧ a₂.2 ≠ b₂.2 :=
      Classical.choose_spec (Classical.choose_spec h2)
    change (if a₁.2 < b₁.2 then Sum.inl ((a₁.1, b₁.1), (a₁.2, b₁.2))
      else Sum.inr ((a₁.1, b₁.1), (b₁.2, a₁.2))) =
      (if a₂.2 < b₂.2 then Sum.inl ((a₂.1, b₂.1), (a₂.2, b₂.2))
      else Sum.inr ((a₂.1, b₂.1), (b₂.2, a₂.2))) at heq
    by_cases c1 : a₁.2 < b₁.2 <;> by_cases c2 : a₂.2 < b₂.2 <;>
      simp only [c1, c2, ↓reduceIte] at heq
    · injection heq with hpair
      have ha : a₁ = a₂ := Prod.ext (congrArg (fun x => x.1.1) hpair) (congrArg (fun x => x.2.1) hpair)
      have hb : b₁ = b₂ := Prod.ext (congrArg (fun x => x.1.2) hpair) (congrArg (fun x => x.2.2) hpair)
      rw [hs₁.1, hs₂.1, ha, hb]
    · cases heq
    · cases heq
    · injection heq with hpair
      have ha : a₁ = a₂ := Prod.ext (congrArg (fun x => x.1.1) hpair) (congrArg (fun x => x.2.2) hpair)
      have hb : b₁ = b₂ := Prod.ext (congrArg (fun x => x.1.2) hpair) (congrArg (fun x => x.2.1) hpair)
      rw [hs₁.1, hs₂.1, ha, hb]

/-! ### Part 3: Analytical Pointwise Bounds for `p_same` and `p_rev` -/

private lemma delta_minus_pi_norm_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    {π : Orb r Λ → ℝ} (hπ : isStationary (quotKernel Λ rep R) π) (u : Orb r Λ) :
    orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) ≤
      1 / Real.sqrt (muOrb Λ u) + epsBound Λ R := by
  let d1 : Orb r Λ → ℂ := fun w => (((if w = u then (1 : ℝ) else 0) / muOrb Λ w - 1 : ℝ) : ℂ)
  let d2 : Orb r Λ → ℂ := fun w => ((π w / muOrb Λ w - 1 : ℝ) : ℂ)
  have hd_eq :
      (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) = d1 - d2 := by
    ext w
    simp only [Pi.sub_apply, d1, d2, ← Complex.ofReal_sub]
    congr 1
    ring
  have hd1_le : orbNorm Λ d1 ≤ 1 / Real.sqrt (muOrb Λ u) := by
    rw [orbNorm, orbNormSq_ofReal]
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
    rw [hsum]
    calc
      Real.sqrt (1 / muOrb Λ u - 1) ≤ Real.sqrt (1 / muOrb Λ u) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / Real.sqrt (muOrb Λ u) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hd2_le : orbNorm Λ d2 ≤ epsBound Λ R := by
    rw [orbNorm, orbNormSq_ofReal]
    have hchi := pi_defect_sq_le Λ hm hm2 rep hrep hk R hγ hπ
    calc
      Real.sqrt (∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)
        ≤ Real.sqrt ((epsBound Λ R) ^ 2) := Real.sqrt_le_sqrt hchi
      _ = epsBound Λ R := Real.sqrt_sq (epsBound_nonneg Λ hm hm2 R hγ)
  rw [hd_eq]
  have htri := orbNorm_sub_le Λ d1 d2
  linarith

private lemma delta_u_pow_norm_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    {s : ℕ} (hs : 1 ≤ s) (u : Orb r Λ) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    let Amax := Real.sqrt (1 + ε ^ 2) + ε * γ
    orbNorm Λ (fun v => (((P ^ s) u v / muOrb Λ v : ℝ) : ℂ)) ≤
      Amax + γ ^ s / Real.sqrt (muOrb Λ u) := by
  intro P γ ε Amax
  have huniq := (universal_section_quotient_contraction Λ hm hm2 rep hrep hk R).2.2.1 hγ
  obtain ⟨π, hπ, _⟩ := huniq.2
  have hP_row : ∀ w, ∑ v, P w v = 1 := quotKernel_row_sum Λ rep hk R
  have hP_contr : ∀ f : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec f) ≤ γ * orbNorm Λ f :=
    orbNorm_quotKernel_le Λ rep hrep R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  let a : Orb r Λ → ℂ := fun v => ((π v / muOrb Λ v : ℝ) : ℂ)
  let bR : Orb r Λ → ℝ := fun v => ((P ^ s) u v - π v) / muOrb Λ v
  let b : Orb r Λ → ℂ := fun v => (bR v : ℂ)
  have hsplit : (fun v => (((P ^ s) u v / muOrb Λ v : ℝ) : ℂ)) = a + b := by
    ext v
    simp only [Pi.add_apply, a, b, bR, ← Complex.ofReal_add]
    congr 1
    ring
  have ha_le : orbNorm Λ a ≤ Real.sqrt (1 + ε ^ 2) := by
    rw [orbNorm, orbNormSq_ofReal]
    apply Real.sqrt_le_sqrt
    have hchi := pi_defect_sq_le Λ hm hm2 rep hrep hk R hγ hπ
    have hbil := bilinear_div_muOrb_le Λ hπ.2.1 hπ.2.1 hchi hchi
    have heq : ∑ v : Orb r Λ, muOrb Λ v * (π v / muOrb Λ v) ^ 2 =
        ∑ v : Orb r Λ, π v * π v / muOrb Λ v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmu : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
      field_simp [hmu]
    rwa [heq]
  have hb_le : orbNorm Λ b ≤ (1 / Real.sqrt (muOrb Λ u) + ε) * γ ^ s := by
    have hpair := pairing_diff_pow_le Λ P hP_row hγ0 hP_contr hπ s u bR
    have hinner : ∑ v : Orb r Λ, ((P ^ s) u v - π v) * bR v = orbNormSq Λ b := by
      rw [orbNormSq_ofReal]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmu : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
      simp only [bR]
      field_simp [hmu]
    have hsq_le : (orbNorm Λ b) ^ 2 ≤
        ((1 / Real.sqrt (muOrb Λ u) + ε) * γ ^ s) * orbNorm Λ b := by
      have hd := delta_minus_pi_norm_le Λ hm hm2 rep hrep hk R hγ hπ u
      have h1 : orbNormSq Λ b ≤ |∑ v : Orb r Λ, ((P ^ s) u v - π v) * bR v| := by
        rw [hinner]
        exact le_abs_self _
      rw [orbNorm_sq]
      calc
        orbNormSq Λ b ≤ |∑ v : Orb r Λ, ((P ^ s) u v - π v) * bR v| := h1
        _ ≤ orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
              γ ^ s * orbNorm Λ b := hpair
        _ ≤ (1 / Real.sqrt (muOrb Λ u) + ε) * γ ^ s * orbNorm Λ b :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hd (pow_nonneg hγ0 s)) (orbNorm_nonneg Λ b)
    by_cases hbn : orbNorm Λ b = 0
    · rw [hbn]
      exact mul_nonneg
        (add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (epsBound_nonneg Λ hm hm2 R hγ))
        (pow_nonneg hγ0 s)
    · have hb_pos : 0 < orbNorm Λ b := lt_of_le_of_ne (orbNorm_nonneg Λ b) (Ne.symm hbn)
      nlinarith
  have hγs_le : γ ^ s ≤ γ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [pow_succ']
    have hpow : γ ^ d ≤ 1 := pow_le_one₀ hγ0 hγ.le
    nlinarith
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  rw [hsplit]
  have htri := orbNorm_add_le Λ a b
  calc
    orbNorm Λ (a + b) ≤ orbNorm Λ a + orbNorm Λ b := htri
    _ ≤ Real.sqrt (1 + ε ^ 2) + (1 / Real.sqrt (muOrb Λ u) + ε) * γ ^ s := add_le_add ha_le hb_le
    _ = Real.sqrt (1 + ε ^ 2) + ε * γ ^ s + γ ^ s / Real.sqrt (muOrb Λ u) := by ring
    _ ≤ Real.sqrt (1 + ε ^ 2) + ε * γ + γ ^ s / Real.sqrt (muOrb Λ u) := by
          nlinarith

private lemma p_same_large_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    (t₁ t₁' : ℕ) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    let Amax := Real.sqrt (1 + ε ^ 2) + ε * γ
    ∑ u : Orb r Λ, ∑ v : Orb r Λ,
        (P ^ t₁).vecMul (muOrb Λ) u * (P ^ t₁').vecMul (muOrb Λ) u *
          (P ^ s₁) u v * (P ^ s₂) u v ≤
      ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
        (γ ^ (s₁ + s₂) + Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) * (γ ^ s₁ + γ ^ s₂) +
          Amax ^ 2 * ((m : ℝ) / (r : ℝ))) := by
  intro P γ ε Amax
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hmr_nn : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  have hAmax_nn : 0 ≤ Amax := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε0 hγ0)
  let ν₁ := (P ^ t₁).vecMul (muOrb Λ)
  let ν₂ := (P ^ t₁').vecMul (muOrb Λ)
  have hν₁_nn : ∀ u, 0 ≤ ν₁ u := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) t₁
  have hν₂_nn : ∀ u, 0 ≤ ν₂ u := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) t₁'
  have hν₁_sum : ∑ u, ν₁ u = 1 := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) t₁
  have hν₂_sum : ∑ u, ν₂ u = 1 := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) t₁'
  have hν₁_def : ∑ u, muOrb Λ u * (ν₁ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t₁
  have hν₂_def : ∑ u, muOrb Λ u * (ν₂ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t₁'
  have hinner : ∀ u : Orb r Λ,
      ∑ v : Orb r Λ, (P ^ s₁) u v * (P ^ s₂) u v ≤
        ((m : ℝ) / (r : ℝ)) *
          (γ ^ (s₁ + s₂) / muOrb Λ u +
            Amax * (γ ^ s₁ + γ ^ s₂) / Real.sqrt (muOrb Λ u) + Amax ^ 2) := by
    intro u
    let g₁ : Orb r Λ → ℂ := fun v => (((P ^ s₁) u v / muOrb Λ v : ℝ) : ℂ)
    let g₂ : Orb r Λ → ℂ := fun v => (((P ^ s₂) u v / muOrb Λ v : ℝ) : ℂ)
    have hcs :
        ∑ v : Orb r Λ, muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v)) ≤
          orbNorm Λ g₁ * orbNorm Λ g₂ := by
      have hre :
          ∑ v : Orb r Λ, muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v)) =
            (orbInner Λ g₁ g₂).re := by
        unfold orbInner
        simp only [g₁, g₂, Complex.star_def, Complex.conj_ofReal, Complex.re_sum,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hre]
      exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (norm_orbInner_le Λ g₁ g₂)
    have h1 := delta_u_pow_norm_le Λ hm hm2 rep hrep hk R hγ hs₁ u
    have h2 := delta_u_pow_norm_le Λ hm hm2 rep hrep hk R hγ hs₂ u
    have hprod :
        orbNorm Λ g₁ * orbNorm Λ g₂ ≤
          (Amax + γ ^ s₁ / Real.sqrt (muOrb Λ u)) * (Amax + γ ^ s₂ / Real.sqrt (muOrb Λ u)) :=
      mul_le_mul h1 h2 (orbNorm_nonneg Λ _)
        (add_nonneg hAmax_nn (div_nonneg (pow_nonneg hγ0 s₁) (Real.sqrt_nonneg _)))
    have hexp :
        (Amax + γ ^ s₁ / Real.sqrt (muOrb Λ u)) * (Amax + γ ^ s₂ / Real.sqrt (muOrb Λ u)) =
          γ ^ (s₁ + s₂) / muOrb Λ u + Amax * (γ ^ s₁ + γ ^ s₂) / Real.sqrt (muOrb Λ u) + Amax ^ 2 := by
      have hmu : 0 < muOrb Λ u := muOrb_pos Λ u
      have hsu : Real.sqrt (muOrb Λ u) ≠ 0 := (Real.sqrt_pos.2 hmu).ne'
      rw [pow_add]
      field_simp [hsu, hmu.ne']
      ring_nf
      rw [Real.sq_sqrt hmu.le]
      ring
    calc
      ∑ v : Orb r Λ, (P ^ s₁) u v * (P ^ s₂) u v
        = ∑ v : Orb r Λ, muOrb Λ v * (muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v))) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hmu : muOrb Λ v ≠ 0 := (muOrb_pos Λ v).ne'
            field_simp [hmu]
      _ ≤ ∑ v : Orb r Λ, ((m : ℝ) / (r : ℝ)) *
            (muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v))) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hle : muOrb Λ v ≤ (m : ℝ) / (r : ℝ) := by simpa [hm] using muOrb_le Λ v
            have hnn : 0 ≤ muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v)) :=
              mul_nonneg (muOrb_pos Λ v).le
                (mul_nonneg (div_nonneg (matrix_pow_nonneg hP_nn s₁ u v) (muOrb_pos Λ v).le)
                  (div_nonneg (matrix_pow_nonneg hP_nn s₂ u v) (muOrb_pos Λ v).le))
            exact mul_le_mul_of_nonneg_right hle hnn
      _ = ((m : ℝ) / (r : ℝ)) *
            ∑ v : Orb r Λ, muOrb Λ v * (((P ^ s₁) u v / muOrb Λ v) * ((P ^ s₂) u v / muOrb Λ v)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((m : ℝ) / (r : ℝ)) * (orbNorm Λ g₁ * orbNorm Λ g₂) :=
            mul_le_mul_of_nonneg_left hcs hmr_nn
      _ ≤ ((m : ℝ) / (r : ℝ)) *
            (γ ^ (s₁ + s₂) / muOrb Λ u + Amax * (γ ^ s₁ + γ ^ s₂) / Real.sqrt (muOrb Λ u) + Amax ^ 2) := by
            rw [← hexp]
            exact mul_le_mul_of_nonneg_left hprod hmr_nn
  have hb1 := bilinear_div_muOrb_le Λ hν₁_sum hν₂_sum hν₁_def hν₂_def
  have hbhalf := bilinear_div_sqrt_muOrb_le Λ hm hν₁_nn hν₂_nn hν₁_sum hν₂_sum hν₁_def hν₂_def
  have hb0 := bilinear_le Λ hm hν₁_nn hν₂_nn hν₁_sum hν₂_sum hν₁_def hν₂_def
  calc
    ∑ u : Orb r Λ, ∑ v : Orb r Λ, ν₁ u * ν₂ u * (P ^ s₁) u v * (P ^ s₂) u v
      = ∑ u : Orb r Λ, (ν₁ u * ν₂ u) * ∑ v : Orb r Λ, (P ^ s₁) u v * (P ^ s₂) u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u : Orb r Λ, (ν₁ u * ν₂ u) * (((m : ℝ) / (r : ℝ)) *
          (γ ^ (s₁ + s₂) / muOrb Λ u +
            Amax * (γ ^ s₁ + γ ^ s₂) / Real.sqrt (muOrb Λ u) + Amax ^ 2)) := by
          refine Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hinner u) (mul_nonneg (hν₁_nn u) (hν₂_nn u))
    _ = ((m : ℝ) / (r : ℝ)) *
          (γ ^ (s₁ + s₂) * (∑ u : Orb r Λ, ν₁ u * ν₂ u / muOrb Λ u) +
            Amax * (γ ^ s₁ + γ ^ s₂) * (∑ u : Orb r Λ, ν₁ u * ν₂ u / Real.sqrt (muOrb Λ u)) +
            Amax ^ 2 * (∑ u : Orb r Λ, ν₁ u * ν₂ u)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ((m : ℝ) / (r : ℝ)) *
          (γ ^ (s₁ + s₂) * (1 + ε ^ 2) +
            Amax * (γ ^ s₁ + γ ^ s₂) * (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) +
            Amax ^ 2 * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hmr_nn
          · exact mul_le_mul_of_nonneg_left hb1 (pow_nonneg hγ0 _)
          · exact mul_le_mul_of_nonneg_left hbhalf
              (mul_nonneg hAmax_nn (add_nonneg (pow_nonneg hγ0 _) (pow_nonneg hγ0 _)))
          · exact mul_le_mul_of_nonneg_left hb0 (sq_nonneg _)
    _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
          (γ ^ (s₁ + s₂) + Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) * (γ ^ s₁ + γ ^ s₂) +
            Amax ^ 2 * ((m : ℝ) / (r : ℝ))) := by ring

private lemma p_rev_large_le_of_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    (t₁ t₂' s₁ s₂ : ℕ) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    let f := 1 + ε * Real.sqrt ((m : ℝ) / (r : ℝ))
    ∑ u : Orb r Λ, ∑ v : Orb r Λ,
        (P ^ t₁).vecMul (muOrb Λ) u * (P ^ t₂').vecMul (muOrb Λ) v *
          (P ^ s₁) u v * (P ^ s₂) v u ≤
      ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
        (f * γ ^ s₂ + f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₁ +
          (1 + ε ^ 2) * ((m : ℝ) / (r : ℝ))) := by
  intro P γ ε f
  have huniq := (universal_section_quotient_contraction Λ hm hm2 rep hrep hk R).2.2.1 hγ
  obtain ⟨π, hπ, _⟩ := huniq.2
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hP_contr : ∀ g : Orb r Λ → ℂ, orbNorm Λ ((matC (Q0 Λ * P * Q0 Λ)).mulVec g) ≤ γ * orbNorm Λ g :=
    orbNorm_quotKernel_le Λ rep hrep R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  have hmr_nn : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  let ν₁ := (P ^ t₁).vecMul (muOrb Λ)
  let ν₂ := (P ^ t₂').vecMul (muOrb Λ)
  let ν₃ := (P ^ (t₁ + s₁)).vecMul (muOrb Λ)
  have hν₁_nn : ∀ u, 0 ≤ ν₁ u := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) t₁
  have hν₂_nn : ∀ u, 0 ≤ ν₂ u := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) t₂'
  have hν₃_nn : ∀ u, 0 ≤ ν₃ u := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) (t₁ + s₁)
  have hν₁_sum : ∑ u, ν₁ u = 1 := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) t₁
  have hν₂_sum : ∑ u, ν₂ u = 1 := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) t₂'
  have hν₃_sum : ∑ u, ν₃ u = 1 := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) (t₁ + s₁)
  have hν₁_def : ∑ u, muOrb Λ u * (ν₁ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t₁
  have hν₂_def : ∑ u, muOrb Λ u * (ν₂ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ t₂'
  have hν₃_def : ∑ u, muOrb Λ u * (ν₃ u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ (t₁ + s₁)
  have hπ_def : ∑ u, muOrb Λ u * (π u / muOrb Λ u - 1) ^ 2 ≤ ε ^ 2 :=
    pi_defect_sq_le Λ hm hm2 rep hrep hk R hγ hπ
  have hsplit :
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, ν₁ u * ν₂ v * (P ^ s₁) u v * (P ^ s₂) v u =
        (∑ u : Orb r Λ, ν₁ u * π u * ∑ v : Orb r Λ, (P ^ s₁) u v * ν₂ v) +
        (∑ u : Orb r Λ, ∑ v : Orb r Λ, ν₁ u * ν₂ v * (P ^ s₁) u v * ((P ^ s₂) v u - π u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  have hpart_pi :
      ∑ u : Orb r Λ, ν₁ u * π u * ∑ v : Orb r Λ, (P ^ s₁) u v * ν₂ v ≤
        ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
          ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)) +
            f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₁) := by
    have hinner_u : ∀ u : Orb r Λ,
        ∑ v : Orb r Λ, (P ^ s₁) u v * ν₂ v ≤
          ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) +
            (1 / Real.sqrt (muOrb Λ u) + ε) * (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2)) * γ ^ s₁ := by
      intro u
      have hrew : ∑ v : Orb r Λ, (P ^ s₁) u v * ν₂ v =
          (∑ v : Orb r Λ, π v * ν₂ v) + ∑ v : Orb r Λ, ((P ^ s₁) u v - π v) * ν₂ v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hrew]
      have hterm1 : ∑ v : Orb r Λ, π v * ν₂ v ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) :=
        bilinear_le Λ hm hπ.1 hν₂_nn hπ.2.1 hν₂_sum hπ_def hν₂_def
      have hterm2 :
          ∑ v : Orb r Λ, ((P ^ s₁) u v - π v) * ν₂ v ≤
            (1 / Real.sqrt (muOrb Λ u) + ε) * (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2)) * γ ^ s₁ := by
        have hpair := pairing_diff_pow_le Λ P hP_row hγ0 hP_contr hπ s₁ u ν₂
        have hd := delta_minus_pi_norm_le Λ hm hm2 rep hrep hk R hγ hπ u
        have hnorm := orbNorm_dist_le Λ hm hν₂_nn hν₂_sum hν₂_def
        calc
          ∑ v : Orb r Λ, ((P ^ s₁) u v - π v) * ν₂ v
            ≤ |∑ v : Orb r Λ, ((P ^ s₁) u v - π v) * ν₂ v| := le_abs_self _
          _ ≤ orbNorm Λ (fun w => ((((if w = u then (1 : ℝ) else 0) - π w) / muOrb Λ w : ℝ) : ℂ)) *
                γ ^ s₁ * orbNorm Λ (fun v => (ν₂ v : ℂ)) := hpair
          _ ≤ (1 / Real.sqrt (muOrb Λ u) + ε) * γ ^ s₁ * (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hd (pow_nonneg hγ0 s₁)) hnorm
                  (orbNorm_nonneg Λ _)
                  (mul_nonneg (add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hε0)
                    (pow_nonneg hγ0 s₁))
          _ = (1 / Real.sqrt (muOrb Λ u) + ε) * (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2)) * γ ^ s₁ := by
                ring
      linarith
    have hb0 := bilinear_le Λ hm hν₁_nn hπ.1 hν₁_sum hπ.2.1 hν₁_def hπ_def
    have hbhalf := bilinear_div_sqrt_muOrb_le Λ hm hν₁_nn hπ.1 hν₁_sum hπ.2.1 hν₁_def hπ_def
    calc
      ∑ u : Orb r Λ, ν₁ u * π u * ∑ v : Orb r Λ, (P ^ s₁) u v * ν₂ v
        ≤ ∑ u : Orb r Λ, ν₁ u * π u *
            (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) +
              (1 / Real.sqrt (muOrb Λ u) + ε) * (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2)) * γ ^ s₁) :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hinner_u u) (mul_nonneg (hν₁_nn u) (hπ.1 u))
      _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (∑ u : Orb r Λ, ν₁ u * π u) +
            (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2) * γ ^ s₁) *
              ((∑ u : Orb r Λ, ν₁ u * π u / Real.sqrt (muOrb Λ u)) + ε * ∑ u : Orb r Λ, ν₁ u * π u) := by
            simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) +
            (((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2) * γ ^ s₁) *
              (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) + ε * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left hb0 (mul_nonneg hmr_nn (by positivity)))
              (mul_le_mul_of_nonneg_left (add_le_add hbhalf (mul_le_mul_of_nonneg_left hb0 hε0))
                (mul_nonneg (mul_nonneg hmr_nn (Real.sqrt_nonneg _)) (pow_nonneg hγ0 s₁)))
      _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)) +
              f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₁) := by
            have hfac :
                f * Real.sqrt ((m : ℝ) / (r : ℝ)) =
                  Real.sqrt ((m : ℝ) / (r : ℝ)) + ε * ((m : ℝ) / (r : ℝ)) := by
              dsimp only [f]
              rw [add_mul, one_mul, mul_assoc, Real.mul_self_sqrt hmr_nn]
            calc
              ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) +
                  ((m : ℝ) / (r : ℝ)) * Real.sqrt (1 + ε ^ 2) * γ ^ s₁ *
                    (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) +
                      ε * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)))
                = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
                    ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)) +
                      (Real.sqrt ((m : ℝ) / (r : ℝ)) + ε * ((m : ℝ) / (r : ℝ))) *
                        Real.sqrt (1 + ε ^ 2) * γ ^ s₁) := by ring
              _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
                    ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)) +
                      f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₁) := by
                    rw [← hfac]
                    ring
  have hpart_E :
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, ν₁ u * ν₂ v * (P ^ s₁) u v * ((P ^ s₂) v u - π u) ≤
        ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (f * γ ^ s₂) := by
    have hentry : ∀ u v : Orb r Λ,
        (P ^ s₂) v u - π u ≤
          Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 / Real.sqrt (muOrb Λ v) + ε) * γ ^ s₂ := by
      intro u v
      have hmix := (quotient_mixing_and_stationary_chi2 Λ hm hm2 rep hrep hk R hγ π hπ).2.2.1 s₂ v u
      have hchi := (quotient_mixing_and_stationary_chi2 Λ hm hm2 rep hrep hk R hγ π hπ).2.2.2.1.1
      have hmu_le : Real.sqrt (muOrb Λ u) ≤ Real.sqrt ((m : ℝ) / (r : ℝ)) := by
        apply Real.sqrt_le_sqrt
        simpa [hm] using muOrb_le Λ u
      have hterm1 : Real.sqrt (muOrb Λ u / muOrb Λ v) ≤
          Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 / Real.sqrt (muOrb Λ v)) := by
        rw [Real.sqrt_div (muOrb_pos Λ u).le, mul_one_div]
        exact div_le_div_of_nonneg_right hmu_le (Real.sqrt_nonneg _)
      have hterm2 :
          Real.sqrt (muOrb Λ u * ∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2) ≤
            Real.sqrt ((m : ℝ) / (r : ℝ)) * ε := by
        rw [Real.sqrt_mul (muOrb_pos Λ u).le]
        exact mul_le_mul hmu_le hchi (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        (P ^ s₂) v u - π u ≤ |(P ^ s₂) v u - π u| := le_abs_self _
        _ ≤ (Real.sqrt (muOrb Λ u / muOrb Λ v) +
              Real.sqrt (muOrb Λ u * ∑ w : Orb r Λ, muOrb Λ w * (π w / muOrb Λ w - 1) ^ 2)) * γ ^ s₂ := hmix
        _ ≤ (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 / Real.sqrt (muOrb Λ v)) +
              Real.sqrt ((m : ℝ) / (r : ℝ)) * ε) * γ ^ s₂ :=
            mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (pow_nonneg hγ0 s₂)
        _ = Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 / Real.sqrt (muOrb Λ v) + ε) * γ ^ s₂ := by ring
    have hbhalf := bilinear_div_sqrt_muOrb_le Λ hm hν₃_nn hν₂_nn hν₃_sum hν₂_sum hν₃_def hν₂_def
    have hb0 := bilinear_le Λ hm hν₃_nn hν₂_nn hν₃_sum hν₂_sum hν₃_def hν₂_def
    calc
      ∑ u : Orb r Λ, ∑ v : Orb r Λ, ν₁ u * ν₂ v * (P ^ s₁) u v * ((P ^ s₂) v u - π u)
        ≤ ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            ν₁ u * ν₂ v * (P ^ s₁) u v *
              (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 / Real.sqrt (muOrb Λ v) + ε) * γ ^ s₂) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hentry u v)
              (mul_nonneg (mul_nonneg (hν₁_nn u) (hν₂_nn v)) (matrix_pow_nonneg hP_nn s₁ u v))
      _ = Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₂ *
            ∑ v : Orb r Λ, (∑ u : Orb r Λ, ν₁ u * (P ^ s₁) u v) * ν₂ v *
              (1 / Real.sqrt (muOrb Λ v) + ε) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₂ *
            ((∑ v : Orb r Λ, ν₃ v * ν₂ v / Real.sqrt (muOrb Λ v)) +
              ε * ∑ v : Orb r Λ, ν₃ v * ν₂ v) := by
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hcol : ∑ u : Orb r Λ, ν₁ u * (P ^ s₁) u v = ν₃ v :=
              vecMul_pow_add P (muOrb Λ) t₁ s₁ v
            rw [hcol]
            ring
      _ ≤ Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₂ *
            (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) +
              ε * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add hbhalf (mul_le_mul_of_nonneg_left hb0 hε0))
              (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hγ0 s₂))
      _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (f * γ ^ s₂) := by
            have hfac :
                Real.sqrt ((m : ℝ) / (r : ℝ)) *
                    (Real.sqrt ((m : ℝ) / (r : ℝ)) + ε * ((m : ℝ) / (r : ℝ))) =
                  ((m : ℝ) / (r : ℝ)) * f := by
              dsimp only [f]
              rw [mul_add, Real.mul_self_sqrt hmr_nn]
              ring
            calc
              Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ s₂ *
                  (Real.sqrt ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) +
                    ε * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)))
                = (Real.sqrt ((m : ℝ) / (r : ℝ)) *
                    (Real.sqrt ((m : ℝ) / (r : ℝ)) + ε * ((m : ℝ) / (r : ℝ)))) *
                    ((1 + ε ^ 2) * γ ^ s₂) := by ring
              _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) * (f * γ ^ s₂) := by
                    rw [hfac]
                    ring
  linarith

private lemma p_rev_large_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hγ : gammaBound Λ R < 1)
    (t₁ t₂' s₁ s₂ : ℕ) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    let f := 1 + ε * Real.sqrt ((m : ℝ) / (r : ℝ))
    ∑ u : Orb r Λ, ∑ v : Orb r Λ,
        (P ^ t₁).vecMul (muOrb Λ) u * (P ^ t₂').vecMul (muOrb Λ) v *
          (P ^ s₁) u v * (P ^ s₂) v u ≤
      ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
        (f * γ ^ (max s₁ s₂) + f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * γ ^ (min s₁ s₂) +
          (1 + ε ^ 2) * ((m : ℝ) / (r : ℝ))) := by
  intro P γ ε f
  rcases le_total s₁ s₂ with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    exact p_rev_large_le_of_le Λ hm hm2 rep hrep hk R hγ t₁ t₂' s₁ s₂
  · rw [max_eq_left hle, min_eq_right hle]
    have hswap :
        ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ t₁).vecMul (muOrb Λ) u * (P ^ t₂').vecMul (muOrb Λ) v *
              (P ^ s₁) u v * (P ^ s₂) v u =
          ∑ v : Orb r Λ, ∑ u : Orb r Λ,
            (P ^ t₂').vecMul (muOrb Λ) v * (P ^ t₁).vecMul (muOrb Λ) u *
              (P ^ s₂) v u * (P ^ s₁) u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap]
    exact p_rev_large_le_of_le Λ hm hm2 rep hrep hk R hγ t₂' t₁ s₂ s₁

/-! ### Part 4: Assembly of `bonferroni_same_order_le`, `bonferroni_rev_order_le`, and Lemma 4.4 -/

private lemma bonferroni_same_order_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hγ : gammaBound Λ R < 1)
    {L j₁ : ℕ} (hj₁ : 2 ≤ j₁) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    ∑ q ∈ ordPairs L ×ˢ ordPairs L,
        ∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v ≤
      ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) * deltaSame r m k L j₁ γ ε := by
  intro P γ ε
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  have hmr_nn : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  let Ssmall := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)
  let Slarge := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => ¬ (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁)
  have hsplit :
      ∑ q ∈ ordPairs L ×ˢ ordPairs L,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) =
        (∑ q ∈ Ssmall,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) +
        (∑ q ∈ Slarge,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) :=
    (Finset.sum_filter_add_sum_filter_not (ordPairs L ×ˢ ordPairs L)
      (fun q => (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val) ≤ j₁) _).symm
  rw [hsplit]
  have hsmall_le :
      ∑ q ∈ Ssmall,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) ≤
        ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) * ((j₁.choose 2 : ℝ) * ((m : ℝ) / (k : ℝ))) := by
    have hpt : ∀ q ∈ Ssmall,
        (∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) ≤
          ((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) := by
      intro q hq
      simp only [Ssmall, Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ,
        true_and, Fin.lt_def] at hq
      have hs₂ : 1 ≤ q.2.2.val - q.2.1.val := by omega
      have hν₁_nn := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) q.1.1.val
      have hν₂_nn := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) q.2.1.val
      have hν₁_sum := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) q.1.1.val
      have hν₂_sum := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) q.2.1.val
      have hν₁_def := nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ q.1.1.val
      have hν₂_def := nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ q.2.1.val
      calc
        ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v
          ≤ ∑ u : Orb r Λ, ∑ v : Orb r Λ,
              (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
                (P ^ (q.1.2.val - q.1.1.val)) u v * ((m : ℝ) / (k : ℝ)) := by
                refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left
                    (quotKernel_pow_le_m_div_k Λ hm rep hk R hR_inj hs₂ u v)
                    (mul_nonneg (mul_nonneg (hν₁_nn u) (hν₂_nn u))
                      (matrix_pow_nonneg hP_nn _ u v))
        _ = ((m : ℝ) / (k : ℝ)) *
              ∑ u : Orb r Λ, (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
                (∑ v : Orb r Λ, (P ^ (q.1.2.val - q.1.1.val)) u v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
        _ = ((m : ℝ) / (k : ℝ)) *
              ∑ u : Orb r Λ, (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u := by
                simp_rw [matrix_pow_row_sum hP_row, mul_one]
        _ ≤ ((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (bilinear_le Λ hm hν₁_nn hν₂_nn hν₁_sum hν₂_sum hν₁_def hν₂_def) (by positivity)
    calc
      ∑ q ∈ Ssmall,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v)
        ≤ (Ssmall.card : ℝ) * (((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ ((L : ℝ) ^ 2 * (j₁.choose 2 : ℝ)) *
            (((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) :=
            mul_le_mul_of_nonneg_right (card_samePairs_small_le L j₁) (by positivity)
      _ = ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
            ((j₁.choose 2 : ℝ) * ((m : ℝ) / (k : ℝ))) := by ring
  let Amax := Real.sqrt (1 + ε ^ 2) + ε * γ
  have hAmax_nn : 0 ≤ Amax := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε0 hγ0)
  have hlarge_le :
      ∑ q ∈ Slarge,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) ≤
        ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
          (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
            2 * Amax * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
            Amax ^ 2 * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))) := by
    have hSlarge_eq : Slarge = (ordPairs L ×ˢ ordPairs L).filter
        (fun q => j₁ + 1 ≤ (q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) := by
      ext q
      simp only [Slarge, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    have hpt : ∀ q ∈ Slarge,
        (∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v) ≤
          ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            (γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) +
              Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) +
              Amax ^ 2 * ((m : ℝ) / (r : ℝ))) := by
      intro q hq
      simp only [Slarge, Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ,
        true_and, Fin.lt_def] at hq
      exact p_same_large_le Λ hm hm2 rep hrep hk R hγ q.1.1.val q.2.1.val (by omega) (by omega)
    have hsum1 :
        ∑ q ∈ Slarge, γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) ≤
          (L : ℝ) ^ 2 * (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2) := by
      rw [hSlarge_eq]
      exact sum_samePairs_large_geom_le hγ0 hγ hj₁ L
    have hsum2 :
        ∑ q ∈ Slarge, (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) ≤
          2 * (L : ℝ) ^ 3 * (γ / (1 - γ)) := by
      have hsub : Slarge ⊆ ordPairs L ×ˢ ordPairs L := Finset.filter_subset _ _
      have h1 :
          ∑ q ∈ Slarge, (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) ≤
            ∑ q ∈ ordPairs L ×ˢ ordPairs L,
              (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => add_nonneg (pow_nonneg hγ0 _) (pow_nonneg hγ0 _))
      have h2 :
          ∑ q ∈ ordPairs L ×ˢ ordPairs L,
              (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) =
            2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hord_le := card_ordPairs_le L
      have hgeom_le := sum_ordPairs_geom_le hγ0 hγ L
      have hgeom_nn : 0 ≤ ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hγ0 _
      have hmul_le :
          2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) ≤
            (L : ℝ) ^ 2 * ((L : ℝ) * (γ / (1 - γ))) := by
        calc
          2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val)
            ≤ (L : ℝ) ^ 2 * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) :=
                mul_le_mul_of_nonneg_right (by linarith) hgeom_nn
          _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) * (γ / (1 - γ))) :=
                mul_le_mul_of_nonneg_left hgeom_le (sq_nonneg _)
      have hnonneg : 0 ≤ (L : ℝ) ^ 3 * (γ / (1 - γ)) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) (div_nonneg hγ0 (by linarith))
      nlinarith
    have hsum3 : (Slarge.card : ℝ) ≤ (L : ℝ) ^ 4 / 4 := by
      have hcard_le : Slarge.card ≤ (ordPairs L ×ˢ ordPairs L).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_R : (Slarge.card : ℝ) ≤ ((ordPairs L).card : ℝ) ^ 2 := by
        rw [Finset.card_product] at hcard_le
        have : (Slarge.card : ℝ) ≤ (((ordPairs L).card * (ordPairs L).card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        push_cast at this
        rwa [← sq] at this
      have hord_le := card_ordPairs_le L
      have hord_nn : (0 : ℝ) ≤ ((ordPairs L).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ q ∈ Slarge,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v)
        ≤ ∑ q ∈ Slarge,
            ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
              (γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val)) +
                Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                  (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) +
                Amax ^ 2 * ((m : ℝ) / (r : ℝ))) := Finset.sum_le_sum hpt
      _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            ((∑ q ∈ Slarge, γ ^ ((q.1.2.val - q.1.1.val) + (q.2.2.val - q.2.1.val))) +
              Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                (∑ q ∈ Slarge, (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val))) +
              (Slarge.card : ℝ) * (Amax ^ 2 * ((m : ℝ) / (r : ℝ)))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            ((L : ℝ) ^ 2 * (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2) +
              Amax * Real.sqrt ((m : ℝ) / (r : ℝ)) * (2 * (L : ℝ) ^ 3 * (γ / (1 - γ))) +
              ((L : ℝ) ^ 4 / 4) * (Amax ^ 2 * ((m : ℝ) / (r : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsum1 ?_) ?_)
              (mul_nonneg hmr_nn (by positivity))
            · exact mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hAmax_nn (Real.sqrt_nonneg _))
            · exact mul_le_mul_of_nonneg_right hsum3 (mul_nonneg (sq_nonneg _) hmr_nn)
      _ = ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
            (γ ^ (j₁ + 1) * ((j₁ : ℝ) - ((j₁ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
              2 * Amax * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
              Amax ^ 2 * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))) := by ring
  unfold deltaSame
  linarith

private lemma bonferroni_rev_order_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hγ : gammaBound Λ R < 1)
    {L j₂ : ℕ} (hj₂ : 1 ≤ j₂) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    ∑ q ∈ ordPairs L ×ˢ ordPairs L,
        ∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u ≤
      ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) * deltaRev r m k L j₂ γ ε := by
  intro P γ ε
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hγ0 : 0 ≤ γ := gammaBound_nonneg Λ R
  have hε0 : 0 ≤ ε := epsBound_nonneg Λ hm hm2 R hγ
  have hmr_nn : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  let Ssmall := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)
  let Slarge := (ordPairs L ×ˢ ordPairs L).filter
    (fun q => ¬ max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂)
  have hsplit :
      ∑ q ∈ ordPairs L ×ˢ ordPairs L,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) =
        (∑ q ∈ Ssmall,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) +
        (∑ q ∈ Slarge,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) :=
    (Finset.sum_filter_add_sum_filter_not (ordPairs L ×ˢ ordPairs L)
      (fun q => max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) ≤ j₂) _).symm
  rw [hsplit]
  have hsmall_le :
      ∑ q ∈ Ssmall,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) ≤
        ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) * (((j₂ : ℝ) ^ 2) * ((m : ℝ) / (k : ℝ))) := by
    have hpt : ∀ q ∈ Ssmall,
        (∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) ≤
          ((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) := by
      intro q hq
      simp only [Ssmall, Finset.mem_filter, Finset.mem_product, ordPairs, Finset.mem_univ,
        true_and, Fin.lt_def] at hq
      have hs₂ : 1 ≤ q.2.2.val - q.2.1.val := by omega
      have hν₁_nn := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) q.1.1.val
      have hν₂_nn := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le) q.2.1.val
      have hν₃_nn := vecMul_pow_nonneg hP_nn (fun u => (muOrb_pos Λ u).le)
        (q.1.1.val + (q.1.2.val - q.1.1.val))
      have hν₂_sum := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ) q.2.1.val
      have hν₃_sum := vecMul_pow_sum_eq_one hP_row (sum_muOrb_eq_one Λ)
        (q.1.1.val + (q.1.2.val - q.1.1.val))
      have hν₂_def := nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ q.2.1.val
      have hν₃_def := nu_t_defect_sq_le Λ hm hm2 rep hrep hk R hγ
        (q.1.1.val + (q.1.2.val - q.1.1.val))
      calc
        ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u
          ≤ ∑ u : Orb r Λ, ∑ v : Orb r Λ,
              (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
                (P ^ (q.1.2.val - q.1.1.val)) u v * ((m : ℝ) / (k : ℝ)) := by
                refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left
                    (quotKernel_pow_le_m_div_k Λ hm rep hk R hR_inj hs₂ v u)
                    (mul_nonneg (mul_nonneg (hν₁_nn u) (hν₂_nn v))
                      (matrix_pow_nonneg hP_nn _ u v))
        _ = ((m : ℝ) / (k : ℝ)) *
              ∑ v : Orb r Λ, (∑ u : Orb r Λ,
                (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ (q.1.2.val - q.1.1.val)) u v) *
                (P ^ q.2.1.val).vecMul (muOrb Λ) v := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => by ring
        _ = ((m : ℝ) / (k : ℝ)) *
              ∑ v : Orb r Λ, (P ^ (q.1.1.val + (q.1.2.val - q.1.1.val))).vecMul (muOrb Λ) v *
                (P ^ q.2.1.val).vecMul (muOrb Λ) v := by
                congr 1
                refine Finset.sum_congr rfl fun v _ => by rw [vecMul_pow_add]
        _ ≤ ((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (bilinear_le Λ hm hν₃_nn hν₂_nn hν₃_sum hν₂_sum hν₃_def hν₂_def) (by positivity)
    calc
      ∑ q ∈ Ssmall,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u)
        ≤ (Ssmall.card : ℝ) * (((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ ((L : ℝ) ^ 2 * (j₂ : ℝ) ^ 2) *
            (((m : ℝ) / (k : ℝ)) * (((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2))) :=
            mul_le_mul_of_nonneg_right (card_revPairs_small_le L j₂) (by positivity)
      _ = ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
            (((j₂ : ℝ) ^ 2) * ((m : ℝ) / (k : ℝ))) := by ring
  let f := 1 + ε * Real.sqrt ((m : ℝ) / (r : ℝ))
  have hf_nn : 0 ≤ f := add_nonneg zero_le_one (mul_nonneg hε0 (Real.sqrt_nonneg _))
  have hlarge_le :
      ∑ q ∈ Slarge,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) ≤
        ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
          (f * γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
            2 * f * Real.sqrt (1 + ε ^ 2) * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
            (1 + ε ^ 2) * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))) := by
    have hSlarge_eq : Slarge = (ordPairs L ×ˢ ordPairs L).filter
        (fun q => j₂ + 1 ≤ max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) := by
      ext q
      simp only [Slarge, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    have hpt : ∀ q ∈ Slarge,
        (∑ u : Orb r Λ, ∑ v : Orb r Λ,
          (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
            (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u) ≤
          ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            (f * γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) +
              f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) +
              (1 + ε ^ 2) * ((m : ℝ) / (r : ℝ))) := fun q _ =>
      p_rev_large_le Λ hm hm2 rep hrep hk R hγ q.1.1.val q.2.1.val
        (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)
    have hsum1 :
        ∑ q ∈ Slarge, γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
          (L : ℝ) ^ 2 * (γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2) := by
      rw [hSlarge_eq]
      exact sum_revPairs_large_geom_le hγ0 hγ hj₂ L
    have hsum2 :
        ∑ q ∈ Slarge, γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
          2 * (L : ℝ) ^ 3 * (γ / (1 - γ)) := by
      have hmin_le : ∀ q ∈ Slarge,
          γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
            γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val) := by
        intro q _
        rcases le_total (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val) with hle | hle
        · rw [min_eq_left hle]
          linarith [pow_nonneg hγ0 (q.2.2.val - q.2.1.val)]
        · rw [min_eq_right hle]
          linarith [pow_nonneg hγ0 (q.1.2.val - q.1.1.val)]
      have h1 :
          ∑ q ∈ Slarge, γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) ≤
            ∑ q ∈ ordPairs L ×ˢ ordPairs L,
              (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) :=
        le_trans (Finset.sum_le_sum hmin_le)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => add_nonneg (pow_nonneg hγ0 _) (pow_nonneg hγ0 _)))
      have h2 :
          ∑ q ∈ ordPairs L ×ˢ ordPairs L,
              (γ ^ (q.1.2.val - q.1.1.val) + γ ^ (q.2.2.val - q.2.1.val)) =
            2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hord_le := card_ordPairs_le L
      have hgeom_le := sum_ordPairs_geom_le hγ0 hγ L
      have hgeom_nn : 0 ≤ ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hγ0 _
      have hmul_le :
          2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) ≤
            (L : ℝ) ^ 2 * ((L : ℝ) * (γ / (1 - γ))) := by
        calc
          2 * ((ordPairs L).card : ℝ) * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val)
            ≤ (L : ℝ) ^ 2 * ∑ p ∈ ordPairs L, γ ^ (p.2.val - p.1.val) :=
                mul_le_mul_of_nonneg_right (by linarith) hgeom_nn
          _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) * (γ / (1 - γ))) :=
                mul_le_mul_of_nonneg_left hgeom_le (sq_nonneg _)
      have hnonneg : 0 ≤ (L : ℝ) ^ 3 * (γ / (1 - γ)) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) (div_nonneg hγ0 (by linarith))
      nlinarith
    have hsum3 : (Slarge.card : ℝ) ≤ (L : ℝ) ^ 4 / 4 := by
      have hcard_le : Slarge.card ≤ (ordPairs L ×ˢ ordPairs L).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_R : (Slarge.card : ℝ) ≤ ((ordPairs L).card : ℝ) ^ 2 := by
        rw [Finset.card_product] at hcard_le
        have : (Slarge.card : ℝ) ≤ (((ordPairs L).card * (ordPairs L).card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        push_cast at this
        rwa [← sq] at this
      have hord_le := card_ordPairs_le L
      have hord_nn : (0 : ℝ) ≤ ((ordPairs L).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ q ∈ Slarge,
          (∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u)
        ≤ ∑ q ∈ Slarge,
            ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
              (f * γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) +
                f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                  γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val)) +
                (1 + ε ^ 2) * ((m : ℝ) / (r : ℝ))) := Finset.sum_le_sum hpt
      _ = ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            (f * (∑ q ∈ Slarge, γ ^ (max (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val))) +
              f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) *
                (∑ q ∈ Slarge, γ ^ (min (q.1.2.val - q.1.1.val) (q.2.2.val - q.2.1.val))) +
              (Slarge.card : ℝ) * ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) / (r : ℝ)) * (1 + ε ^ 2) *
            (f * ((L : ℝ) ^ 2 * (γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2)) +
              f * Real.sqrt (1 + ε ^ 2) * Real.sqrt ((m : ℝ) / (r : ℝ)) * (2 * (L : ℝ) ^ 3 * (γ / (1 - γ))) +
              ((L : ℝ) ^ 4 / 4) * ((1 + ε ^ 2) * ((m : ℝ) / (r : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_)
              (mul_nonneg hmr_nn (by positivity))
            · exact mul_le_mul_of_nonneg_left hsum1 hf_nn
            · exact mul_le_mul_of_nonneg_left hsum2
                (mul_nonneg (mul_nonneg hf_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            · exact mul_le_mul_of_nonneg_right hsum3 (mul_nonneg (by positivity) hmr_nn)
      _ = ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 * (1 + ε ^ 2) *
            (f * γ ^ (j₂ + 1) * (2 * (j₂ : ℝ) + 1 - (2 * (j₂ : ℝ) - 1) * γ) / (1 - γ) ^ 2 +
              2 * f * Real.sqrt (1 + ε ^ 2) * (γ / (1 - γ)) * (L : ℝ) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
              (1 + ε ^ 2) * (m : ℝ) * (L : ℝ) ^ 2 / (4 * (r : ℝ))) := by ring
  unfold deltaRev
  linarith

lemma bonferroni_double_intersection_le {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm2 : 2 ≤ m) (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (hR_inj : Function.Injective R) (hγ : gammaBound Λ R < 1)
    {L j₁ j₂ : ℕ} (hL : 2 ≤ L) (hj₁ : 2 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (Eok : (Fin L → Orb r Λ) → Prop) (hEok : ∀ y, Eok y → Function.Injective y) :
    let P := quotKernel Λ rep R
    let γ := gammaBound Λ R
    let ε := epsBound Λ R
    (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, if Eok y₁ ∧ Eok y₂ then
        markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
          (((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 : ℝ) else 0) ≤
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ)) * (1 + ε ^ 2) *
        (deltaSame r m k L j₁ γ ε + deltaRev r m k L j₂ γ ε) := by
  have _ := hL
  intro P γ ε
  have hP_nn : ∀ u v, 0 ≤ P u v := quotKernel_nonneg Λ rep R
  have hP_row : ∀ u, ∑ v, P u v = 1 := quotKernel_row_sum Λ rep hk R
  have hcomb :
      (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, if Eok y₁ ∧ Eok y₂ then
          markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
            (((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 : ℝ) else 0) ≤
        (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) +
        (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) := by
    have hrhs_swap :
        (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
            if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
              markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) +
        (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
            if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
              markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
          ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
              ((((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card : ℝ) +
                (((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card : ℝ)) := by
      have hsw1 :
          ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
            ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
                (((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card : ℝ) := by
        calc
          ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0)
            = ∑ y₁ : Fin L → Orb r Λ, ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₂ : Fin L → Orb r Λ,
                (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) := Finset.sum_comm
          _ = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ q ∈ ordPairs L ×ˢ ordPairs L,
                (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) :=
                Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
          _ = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
                  (((ordPairs L ×ˢ ordPairs L).filter
                    (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card : ℝ) := by
                refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsw2 :
          ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
            ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
                (((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card : ℝ) := by
        calc
          ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
              (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0)
            = ∑ y₁ : Fin L → Orb r Λ, ∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₂ : Fin L → Orb r Λ,
                (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) := Finset.sum_comm
          _ = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ q ∈ ordPairs L ×ˢ ordPairs L,
                (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) :=
                Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
          _ = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ *
                  (((ordPairs L ×ˢ ordPairs L).filter
                    (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card : ℝ) := by
                refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsw1, hsw2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hrhs_swap]
    refine Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => ?_
    have hprob_nn : 0 ≤ markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ :=
      mul_nonneg (markovTrailProb_nonneg Λ hP_nn y₁) (markovTrailProb_nonneg Λ hP_nn y₂)
    by_cases hok : Eok y₁ ∧ Eok y₂
    · simp only [hok]
      have hcard_nat :
          (Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card.choose 2 ≤
            ((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card +
            ((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card := by
        convert choose_two_le_same_add_rev (hEok y₁ hok.1) (hEok y₂ hok.2) using 2 <;>
          (congr 1; ext; simp)
      have hcard : (((Finset.univ.filter (fun p : Fin L × Fin L => y₁ p.1 = y₂ p.2)).card).choose 2 : ℝ) ≤
          (((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2)).card : ℝ) +
          (((ordPairs L ×ˢ ordPairs L).filter (fun q => y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1)).card : ℝ) := by
        exact_mod_cast hcard_nat
      exact mul_le_mul_of_nonneg_left hcard hprob_nn
    · simp only [hok, ↓reduceIte]
      exact mul_nonneg hprob_nn (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsame_eq :
      (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
        ∑ q ∈ ordPairs L ×ˢ ordPairs L,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_product, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    calc
      ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0)
        = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
              (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            have hv : ∀ u : Orb r Λ,
                (∑ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0)) =
                if y₁ q.1.1 = u ∧ y₂ q.2.1 = u ∧ y₁ q.1.2 = y₂ q.2.2 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0 := by
              intro u
              have hpt : ∀ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) =
                  if y₁ q.1.2 = v then
                    (if y₁ q.1.1 = u ∧ y₂ q.2.1 = u ∧ y₁ q.1.2 = y₂ q.2.2 then
                      markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) else 0 := by
                intro v
                by_cases h1 : y₁ q.1.2 = v
                · subst h1
                  by_cases h2 : y₁ q.1.1 = u <;> by_cases h3 : y₂ q.2.1 = u <;>
                    by_cases h4 : y₁ q.1.2 = y₂ q.2.2 <;> simp [h2, h3, h4, eq_comm]
                · simp [h1]
              simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            simp_rw [hv]
            have hu : ∀ u : Orb r Λ,
                (if y₁ q.1.1 = u ∧ y₂ q.2.1 = u ∧ y₁ q.1.2 = y₂ q.2.2 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
                if y₁ q.1.1 = u then
                  (if y₁ q.1.1 = y₂ q.2.1 ∧ y₁ q.1.2 = y₂ q.2.2 then
                    markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) else 0 := by
              intro u
              by_cases h1 : y₁ q.1.1 = u
              · subst h1
                by_cases h2 : y₁ q.1.1 = y₂ q.2.1 <;> by_cases h3 : y₁ q.1.2 = y₂ q.2.2 <;>
                  simp [h2, h3, eq_comm]
              · simp [h1]
            simp only [hu, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (∑ y₁ : Fin L → Orb r Λ, if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
              (∑ y₂ : Fin L → Orb r Λ, if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) := by
            calc
              ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0)
                = ∑ y₁ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ v : Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ y₁ : Fin L → Orb r Λ, ∑ v : Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
                    (∑ y₁ : Fin L → Orb r Λ, if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (∑ y₂ : Fin L → Orb r Λ, if y₂ q.2.1 = u ∧ y₂ q.2.2 = v then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                      rw [Finset.sum_mul]
                      exact Finset.sum_congr rfl fun y₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) u *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) u v := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [sum_markovTrailProb_two_time Λ hP_row q.1.1 q.1.2 hq.1.le u v,
              sum_markovTrailProb_two_time Λ hP_row q.2.1 q.2.2 hq.2.le u v]
            ring
  have hrev_eq :
      (∑ q ∈ ordPairs L ×ˢ ordPairs L, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
        ∑ q ∈ ordPairs L ×ˢ ordPairs L,
          ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_product, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    calc
      ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
            markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0)
        = ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
              (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            have hv : ∀ u : Orb r Λ,
                (∑ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0)) =
                if y₁ q.1.1 = u ∧ y₂ q.2.2 = u ∧ y₁ q.1.2 = y₂ q.2.1 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0 := by
              intro u
              have hpt : ∀ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) =
                  if y₁ q.1.2 = v then
                    (if y₁ q.1.1 = u ∧ y₂ q.2.2 = u ∧ y₁ q.1.2 = y₂ q.2.1 then
                      markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) else 0 := by
                intro v
                by_cases h1 : y₁ q.1.2 = v
                · subst h1
                  by_cases h2 : y₁ q.1.1 = u <;> by_cases h3 : y₂ q.2.2 = u <;>
                    by_cases h4 : y₁ q.1.2 = y₂ q.2.1 <;> simp [h2, h3, h4, eq_comm]
                · simp [h1]
              simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            simp_rw [hv]
            have hu : ∀ u : Orb r Λ,
                (if y₁ q.1.1 = u ∧ y₂ q.2.2 = u ∧ y₁ q.1.2 = y₂ q.2.1 then
                  markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
                if y₁ q.1.1 = u then
                  (if y₁ q.1.1 = y₂ q.2.2 ∧ y₁ q.1.2 = y₂ q.2.1 then
                    markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) else 0 := by
              intro u
              by_cases h1 : y₁ q.1.1 = u
              · subst h1
                by_cases h2 : y₁ q.1.1 = y₂ q.2.2 <;> by_cases h3 : y₁ q.1.2 = y₂ q.2.1 <;>
                  simp [h2, h3, eq_comm]
              · simp [h1]
            simp only [hu, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (∑ y₁ : Fin L → Orb r Λ, if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
              (∑ y₂ : Fin L → Orb r Λ, if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) := by
            calc
              ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ v : Orb r Λ,
                  (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                    (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0)
                = ∑ y₁ : Fin L → Orb r Λ, ∑ u : Orb r Λ, ∑ y₂ : Fin L → Orb r Λ, ∑ v : Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ y₁ : Fin L → Orb r Λ, ∑ v : Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ, ∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
                    (if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
                    (∑ y₁ : Fin L → Orb r Λ, if y₁ q.1.1 = u ∧ y₁ q.1.2 = v then markovTrailProb Λ P y₁ else 0) *
                      (∑ y₂ : Fin L → Orb r Λ, if y₂ q.2.1 = v ∧ y₂ q.2.2 = u then markovTrailProb Λ P y₂ else 0) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                      rw [Finset.sum_mul]
                      exact Finset.sum_congr rfl fun y₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : Orb r Λ, ∑ v : Orb r Λ,
            (P ^ q.1.1.val).vecMul (muOrb Λ) u * (P ^ q.2.1.val).vecMul (muOrb Λ) v *
              (P ^ (q.1.2.val - q.1.1.val)) u v * (P ^ (q.2.2.val - q.2.1.val)) v u := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [sum_markovTrailProb_two_time Λ hP_row q.1.1 q.1.2 hq.1.le u v,
              sum_markovTrailProb_two_time Λ hP_row q.2.1 q.2.2 hq.2.le v u]
            ring
  have hsame := bonferroni_same_order_le Λ hm hm2 rep hrep hk R hR_inj hγ (L := L) hj₁
  have hrev := bonferroni_rev_order_le Λ hm hm2 rep hrep hk R hR_inj hγ (L := L) hj₂
  have hfactor :
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ)) =
        ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 := by
    have hinv := inv_card_orb_mul_factor Λ hm hm2
    calc
      ((L : ℝ) ^ 2 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ))
        = (L : ℝ) ^ 2 * ((1 / (Fintype.card (Orb r Λ) : ℝ)) * (1 + ((m : ℝ) - 1) / (r : ℝ))) := by ring
      _ = (L : ℝ) ^ 2 * ((m : ℝ) / (r : ℝ)) := by rw [hinv]
      _ = ((m : ℝ) / (r : ℝ)) * (L : ℝ) ^ 2 := by ring
  rw [hfactor]
  have htot := add_le_add hsame hrev
  rw [hsame_eq, hrev_eq] at hcomb
  linarith

end
end QuotientRhoMixing
