/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Wise Independent Affine Distinguished-Point Predicate, Suffix Detection & Storage

Proves:
1. Exact 1-wise marginal (`|F| * |A|`) and exact 2-wise pairwise (`|A|^2`) fiber counts for
   `affineDP ι A ab u := ab.1 * ι u + ab.2 ∈ A` over `ab : F × F`.
2. Paley–Zygmund suffix detection lower bound `1 / (2 - 1 / L)` on any injective `L`-tuple
   of orbit states whenever `|A| / |F| ≥ 1 / L`, lifting directly from `dpGoodEvent` to
   `dpDetected`.
3. Exact expected distinguished-point storage `2 * M * L * (|A| / |F|)` and the ceiling
   specialization `≤ 2 * M * (1 + L / |F|)`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-- Marginal count of `affineDP`: for every `u : S`, exactly `|F| * |A|` pairs `ab : F × F`
satisfy `ab.1 * ι u + ab.2 ∈ A`. -/
lemma affineDP_marginal_card {S F : Type*} [Field F] [Fintype F]
    (ι : S → F) (A : Finset F) (u : S) :
    (Finset.univ.filter (fun ab : F × F => affineDP ι A ab u)).card =
      Fintype.card F * A.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ a : F, (∑ b : F, if affineDP ι A (a, b) u then 1 else 0) = A.card := by
    intro a
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun b _ => a * ι u + b) ?_ ?_ ?_
    · intro b hb
      exact (Finset.mem_filter.1 hb).2
    · intro b₁ _ b₂ _ heq
      exact add_left_cancel heq
    · intro y hy
      refine ⟨y - a * ι u, ?_, by ring⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only [affineDP]
      simpa using hy
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact 2-wise independence of `affineDP`: for `ι u ≠ ι v`, exactly `|A|^2` pairs
`ab : F × F` satisfy both `affineDP ι A ab u` and `affineDP ι A ab v`. -/
lemma affineDP_pair_card {S F : Type*} [Field F] [Fintype F]
    (ι : S → F) (A : Finset F) {u v : S} (huv : ι u ≠ ι v) :
    (Finset.univ.filter (fun ab : F × F => affineDP ι A ab u ∧ affineDP ι A ab v)).card =
      A.card ^ 2 := by
  have hdiff : ι u - ι v ≠ 0 := sub_ne_zero.2 huv
  have hbij :
      (Finset.univ.filter (fun ab : F × F => affineDP ι A ab u ∧ affineDP ι A ab v)).card =
        (A ×ˢ A).card := by
    refine Finset.card_bij (fun ab _ => (ab.1 * ι u + ab.2, ab.1 * ι v + ab.2)) ?_ ?_ ?_
    · intro ab hab
      have h := (Finset.mem_filter.1 hab).2
      exact Finset.mem_product.2 h
    · intro ab₁ _ ab₂ _ heq
      have h1 : ab₁.1 * ι u + ab₁.2 = ab₂.1 * ι u + ab₂.2 := (Prod.mk.inj heq).1
      have h2 : ab₁.1 * ι v + ab₁.2 = ab₂.1 * ι v + ab₂.2 := (Prod.mk.inj heq).2
      have hmul : (ab₁.1 - ab₂.1) * (ι u - ι v) = 0 := by linear_combination h1 - h2
      have ha : ab₁.1 = ab₂.1 := sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hdiff)
      have hb : ab₁.2 = ab₂.2 := by linear_combination h1 - ha * ι u
      exact Prod.ext ha hb
    · intro y hy
      rcases Finset.mem_product.1 hy with ⟨hy1, hy2⟩
      let a : F := (y.1 - y.2) * (ι u - ι v)⁻¹
      let b : F := y.1 - a * ι u
      have hval1 : a * ι u + b = y.1 := by dsimp only [b]; ring
      have hval2 : a * ι v + b = y.2 := by
        dsimp only [a, b]
        have hstep : (y.1 - y.2) * (ι u - ι v)⁻¹ * ι v +
            (y.1 - (y.1 - y.2) * (ι u - ι v)⁻¹ * ι u) =
            y.1 - (y.1 - y.2) * ((ι u - ι v)⁻¹ * (ι u - ι v)) := by ring
        rw [hstep, inv_mul_cancel₀ hdiff, mul_one]
        ring
      refine ⟨(a, b), ?_, Prod.ext hval1 hval2⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [affineDP]; rwa [hval1]
      · dsimp only [affineDP]; rwa [hval2]
  rw [hbij, Finset.card_product, sq]

/-- Paley–Zygmund lower bound on any injective `L`-element suffix under `affineDP`. -/
lemma dp_suffix_paley_zygmund {S F : Type*} [Field F] [Fintype F]
    (ι : S → F) (hι : Function.Injective ι) (A : Finset F)
    {L : ℕ} (hL : 2 ≤ L)
    (hθ : 1 / (L : ℝ) ≤ (A.card : ℝ) / (Fintype.card F : ℝ))
    (w : Fin L → S) (hw : Function.Injective w) :
    1 / (2 - 1 / (L : ℝ)) ≤ unifProb (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s)) := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set θ : ℝ := (A.card : ℝ) / (Fintype.card F : ℝ)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  let E : Finset (F × F) :=
    Finset.univ.filter (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s))
  let D : F × F → ℝ := fun ab =>
    ((Finset.univ.filter (fun s : Fin L => affineDP ι A ab (w s))).card : ℝ)
  have hD_zero : ∀ ab : F × F, ab ∉ E → D ab = 0 := by
    intro ab hab
    dsimp only [D]
    have hempty : Finset.univ.filter (fun s : Fin L => affineDP ι A ab (w s)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s _ hs
      exact hab (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s, hs⟩⟩)
    rw [hempty]; simp
  have hsumD_E : ∑ ab : F × F, D ab = ∑ ab ∈ E, D ab := by
    symm
    refine Finset.sum_subset (Finset.subset_univ E) fun ab _ hab => hD_zero ab hab
  have hcs : (∑ ab : F × F, D ab) ^ 2 ≤ (E.card : ℝ) * ∑ ab : F × F, (D ab) ^ 2 := by
    rw [hsumD_E]
    calc
      (∑ ab ∈ E, D ab) ^ 2 ≤ (E.card : ℝ) * ∑ ab ∈ E, (D ab) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ (E.card : ℝ) * ∑ ab : F × F, (D ab) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _
  have hD_ind : ∀ ab : F × F,
      D ab = ∑ s : Fin L, if affineDP ι A ab (w s) then (1 : ℝ) else 0 := by
    intro ab
    dsimp only [D]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  -- Exact 1st moment of `D`.
  have h1st : ∑ ab : F × F, D ab = (L : ℝ) * (Fintype.card F : ℝ) * (A.card : ℝ) := by
    simp_rw [hD_ind]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin L,
        (∑ ab : F × F, if affineDP ι A ab (w s) then (1 : ℝ) else 0) =
          (Fintype.card F : ℝ) * (A.card : ℝ) := by
      intro s
      have hcard : (∑ ab : F × F, if affineDP ι A ab (w s) then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun ab : F × F => affineDP ι A ab (w s))).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ab _ => by split_ifs <;> simp
      rw [hcard, affineDP_marginal_card ι A (w s)]
      push_cast; rfl
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Exact 2nd moment of `D`.
  have h2nd : ∑ ab : F × F, (D ab) ^ 2 =
      (L : ℝ) * (Fintype.card F : ℝ) * (A.card : ℝ) +
        (L : ℝ) * ((L : ℝ) - 1) * (A.card : ℝ) ^ 2 := by
    have hD_sq : ∀ ab : F × F, (D ab) ^ 2 =
        ∑ s₁ : Fin L, ∑ s₂ : Fin L,
          if affineDP ι A ab (w s₁) ∧ affineDP ι A ab (w s₂) then (1 : ℝ) else 0 := by
      intro ab
      rw [hD_ind ab, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => by split_ifs <;> simp_all
    simp_rw [hD_sq]
    rw [Finset.sum_comm]
    have hswap : ∀ s₁ : Fin L,
        (∑ ab : F × F, ∑ s₂ : Fin L,
            if affineDP ι A ab (w s₁) ∧ affineDP ι A ab (w s₂) then (1 : ℝ) else 0) =
          (Fintype.card F : ℝ) * (A.card : ℝ) + ((L : ℝ) - 1) * (A.card : ℝ) ^ 2 := by
      intro s₁
      rw [Finset.sum_comm]
      have hterm : ∀ s₂ : Fin L,
          (∑ ab : F × F, if affineDP ι A ab (w s₁) ∧ affineDP ι A ab (w s₂) then (1 : ℝ) else 0) =
            if s₂ = s₁ then (Fintype.card F : ℝ) * (A.card : ℝ) else (A.card : ℝ) ^ 2 := by
        intro s₂
        have hcard : (∑ ab : F × F, if affineDP ι A ab (w s₁) ∧ affineDP ι A ab (w s₂) then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun ab : F × F =>
              affineDP ι A ab (w s₁) ∧ affineDP ι A ab (w s₂))).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun ab _ => by split_ifs <;> simp
        rw [hcard]
        by_cases h12 : s₂ = s₁
        · subst h12
          rw [ite_eq_left rfl]
          have hfeq : Finset.univ.filter (fun ab : F × F =>
              affineDP ι A ab (w s₂) ∧ affineDP ι A ab (w s₂)) =
              Finset.univ.filter (fun ab : F × F => affineDP ι A ab (w s₂)) := by
            ext ab; simp
          rw [hfeq, affineDP_marginal_card ι A (w s₂)]
          push_cast; rfl
        · rw [ite_eq_right h12]
          have hne : ι (w s₁) ≠ ι (w s₂) := fun h => h12 (hw (hι h)).symm
          rw [affineDP_pair_card ι A hne]
          push_cast; rfl
      simp_rw [hterm]
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin L)))
        (f := fun s₂ => if s₂ = s₁ then (Fintype.card F : ℝ) * (A.card : ℝ) else (A.card : ℝ) ^ 2)
        (Finset.mem_univ s₁)
      rw [← hsplit, ite_eq_left rfl]
      congr 1
      have hcongr : ∑ s₂ ∈ Finset.univ.erase s₁,
          (if s₂ = s₁ then (Fintype.card F : ℝ) * (A.card : ℝ) else (A.card : ℝ) ^ 2) =
          ∑ _s₂ ∈ Finset.univ.erase s₁, (A.card : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun s₂ hs₂ => ite_eq_right (Finset.mem_erase.1 hs₂).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L),
        Nat.cast_one]
    simp_rw [hswap]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Convert Cauchy–Schwarz into `1 / (2 - 1/L) ≤ unifProb`.
  have hprob_eq : unifProb (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s)) =
      (E.card : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
    unfold unifProb
    rw [Fintype.card_prod, Nat.cast_mul, sq]
    congr 3
    ext ab
    simp [E]
  rw [hprob_eq]
  rw [h1st, h2nd] at hcs
  set cF : ℝ := (Fintype.card F : ℝ)
  have hcF_pos : 0 < cF := hF_pos
  have hcF_ne : cF ≠ 0 := hcF_pos.ne'
  have hA_eq : (A.card : ℝ) = θ * cF := by
    dsimp only [θ, cF]; field_simp [hcF_ne]
  have hcs_θ : (L : ℝ) ^ 2 * θ ^ 2 ≤
      ((E.card : ℝ) / cF ^ 2) *
        ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) := by
    have h1 : ((L : ℝ) * cF * (A.card : ℝ)) ^ 2 =
        cF ^ 4 * ((L : ℝ) ^ 2 * θ ^ 2) := by
      rw [hA_eq]; ring
    have h2 : (L : ℝ) * cF * (A.card : ℝ) +
        (L : ℝ) * ((L : ℝ) - 1) * (A.card : ℝ) ^ 2 =
        cF ^ 2 * ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) := by
      rw [hA_eq]; ring
    rw [h1, h2] at hcs
    have hF4_pos : 0 < cF ^ 4 := pow_pos hcF_pos 4
    have hdiv := div_le_div_of_nonneg_right hcs hF4_pos.le
    have hlhs : cF ^ 4 * ((L : ℝ) ^ 2 * θ ^ 2) / cF ^ 4 =
        (L : ℝ) ^ 2 * θ ^ 2 := by
      rw [mul_div_cancel_left₀ _ hF4_pos.ne']
    have hrhs : (E.card : ℝ) * (cF ^ 2 * ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2)) /
        cF ^ 4 =
        ((E.card : ℝ) / cF ^ 2) * ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) := by
      have hpow4 : cF ^ 4 = cF ^ 2 * cF ^ 2 := by ring
      have hcF2_ne : cF ^ 2 ≠ 0 := pow_ne_zero 2 hcF_ne
      rw [hpow4, ← mul_assoc, mul_comm (E.card : ℝ) (cF ^ 2), mul_assoc,
        mul_div_mul_left _ _ hcF2_ne, mul_div_right_comm]
    rwa [hlhs, hrhs] at hdiv
  have hdenom_pos : 0 < (L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2 := by
    have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hL_pos hθ_pos)
      (mul_nonneg (mul_nonneg hL_pos.le hL1) (sq_nonneg θ))
  have h2L_pos : 0 < 2 - 1 / (L : ℝ) := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hLθ_ge : 1 ≤ (L : ℝ) * θ := by
    have := (div_le_iff₀ hL_pos).1 hθ
    linarith
  have hstep : (L : ℝ) ^ 2 * θ ^ 2 / ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) ≤
      (E.card : ℝ) / (Fintype.card F : ℝ) ^ 2 :=
    (div_le_iff₀ hdenom_pos).2 hcs_θ
  have hbound : 1 / (2 - 1 / (L : ℝ)) ≤
      (L : ℝ) ^ 2 * θ ^ 2 / ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) := by
    rw [div_le_div_iff₀ h2L_pos hdenom_pos]
    have hident : (L : ℝ) ^ 2 * θ ^ 2 * (2 - 1 / (L : ℝ)) -
        1 * ((L : ℝ) * θ + (L : ℝ) * ((L : ℝ) - 1) * θ ^ 2) =
        (L : ℝ) * θ * ((L : ℝ) * θ - 1) := by
      field_simp [hL_pos.ne']
      ring
    nlinarith [mul_nonneg (mul_nonneg hL_pos.le hθ_pos.le) (sub_nonneg.2 hLθ_ge)]
  exact hbound.trans hstep

/-- Conditional DP detection lower bound: `1 / (2 - 1 / L) * pGood ≤ unifProb dpDetected`. -/
theorem dp_detected_ge_of_good {r k L M t : ℕ} [NeZero r]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (hL : 2 ≤ L) (B : ℝ)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k)
    (hι : Function.Injective ι) (A : Finset F)
    (hθ : 1 / (L : ℝ) ≤ (A.card : ℝ) / (Fintype.card F : ℝ)) :
    (1 / (2 - 1 / (L : ℝ))) *
      unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) =>
        dpGoodEvent Λ rep R L B (polyHash ι φ p.1) p.2) ≤
      unifProb (fun p : ((Fin t → F) × (Fin M → ZMod r)) × (F × F) =>
        dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2) := by
  let Ω₁ := (Fin t → F) × (Fin M → ZMod r)
  let Good : Finset Ω₁ :=
    Finset.univ.filter (fun p : Ω₁ => dpGoodEvent Λ rep R L B (polyHash ι φ p.1) p.2)
  have hΩ₁_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by
    have : Nonempty Ω₁ := ⟨(fun _ => 0, fun _ => 0)⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have hF2_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  -- For every good `p₁`, there is an injective `L`-element shared suffix, giving `≥ 1/(2 - 1/L)`.
  have hfiber : ∀ p₁ ∈ Good,
      (1 / (2 - 1 / (L : ℝ))) * (Fintype.card (F × F) : ℝ) ≤
        ((Finset.univ.filter (fun ab : F × F =>
          dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card : ℝ) := by
    intro p₁ hp₁
    have hgood : dpGoodEvent Λ rep R L B (polyHash ι φ p₁.1) p₁.2 := (Finset.mem_filter.1 hp₁).2
    rcases hgood with ⟨α, β, hαβ, hα_inj, _, t₁, t₂, hcoll, _⟩
    let h := polyHash ι φ p₁.1
    let w : Fin L → Orb r Λ := fun s =>
      rhoTrail Λ rep R h (orbMk Λ (p₁.2 α)) (t₁.val + s.val)
    have hw_inj : Function.Injective w := by
      intro s₁ s₂ hEq
      have h1 := hα_inj (a₁ := ⟨t₁.val + s₁.val, by omega⟩) (a₂ := ⟨t₁.val + s₂.val, by omega⟩) hEq
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
    have hpz := dp_suffix_paley_zygmund ι hι A hL hθ w hw_inj
    have hsub : Finset.univ.filter (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s)) ⊆
        Finset.univ.filter (fun ab : F × F => dpDetected Λ rep R L ι A h p₁.2 ab) := by
      intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      rcases hab with ⟨s, hs⟩
      refine ⟨α, β, hαβ, ⟨t₁.val + s.val, by omega⟩, ⟨t₂.val + s.val, by omega⟩, ?_, hs⟩
      dsimp only [rhoTrail]
      rw [Nat.add_comm t₁.val s.val, Nat.add_comm t₂.val s.val,
        Function.iterate_add_apply, Function.iterate_add_apply]
      exact congrArg ((rhoStep Λ rep R h)^[s.val]) hcoll
    have hcard_le :
        ((Finset.univ.filter (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s))).card : ℝ) ≤
          ((Finset.univ.filter (fun ab : F × F => dpDetected Λ rep R L ι A h p₁.2 ab)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    unfold unifProb at hpz
    have hmul := (le_div_iff₀ hF2_pos).1 hpz
    have hcard_eq1 :
        ((@Finset.filter (F × F) (fun ab => ∃ s : Fin L, affineDP ι A ab (w s))
            (fun ab => Classical.propDecidable _) Finset.univ).card : ℝ) =
        ((Finset.univ.filter (fun ab : F × F => ∃ s : Fin L, affineDP ι A ab (w s))).card : ℝ) := by
      congr 2; ext ab; simp
    have hcard_eq2 :
        ((Finset.univ.filter (fun ab : F × F => dpDetected Λ rep R L ι A h p₁.2 ab)).card : ℝ) =
        ((Finset.univ.filter (fun ab : F × F => dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card : ℝ) := rfl
    rw [hcard_eq1] at hmul
    rw [hcard_eq2] at hcard_le
    exact hmul.trans hcard_le
  -- Sum `hfiber` over `p₁ ∈ Good` and divide by `|Ω₁ × (F × F)|`.
  have hsum_card :
      ((Finset.univ.filter (fun p : Ω₁ × (F × F) =>
        dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)).card : ℝ) =
      ∑ p₁ : Ω₁, ((Finset.univ.filter (fun ab : F × F =>
        dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card : ℝ) := by
    have hnat :
        (Finset.univ.filter (fun p : Ω₁ × (F × F) =>
          dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)).card =
        ∑ p₁ : Ω₁, (Finset.univ.filter (fun ab : F × F =>
          dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p₁ _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  have hge :
      (Good.card : ℝ) * ((1 / (2 - 1 / (L : ℝ))) * (Fintype.card (F × F) : ℝ)) ≤
        ((Finset.univ.filter (fun p : Ω₁ × (F × F) =>
          dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)).card : ℝ) := by
    rw [hsum_card]
    calc
      (Good.card : ℝ) * ((1 / (2 - 1 / (L : ℝ))) * (Fintype.card (F × F) : ℝ))
          = ∑ _p₁ ∈ Good, (1 / (2 - 1 / (L : ℝ))) * (Fintype.card (F × F) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p₁ ∈ Good, ((Finset.univ.filter (fun ab : F × F =>
              dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card : ℝ) :=
              Finset.sum_le_sum hfiber
      _ ≤ ∑ p₁ : Ω₁, ((Finset.univ.filter (fun ab : F × F =>
              dpDetected Λ rep R L ι A (polyHash ι φ p₁.1) p₁.2 ab)).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) fun _ _ _ =>
                Nat.cast_nonneg _
  have hprod_pos : 0 < (Fintype.card Ω₁ : ℝ) * (Fintype.card (F × F) : ℝ) :=
    mul_pos hΩ₁_pos hF2_pos
  have hdiv := div_le_div_of_nonneg_right hge hprod_pos.le
  have hlhs_eq :
      (Good.card : ℝ) * ((1 / (2 - 1 / (L : ℝ))) * (Fintype.card (F × F) : ℝ)) /
        ((Fintype.card Ω₁ : ℝ) * (Fintype.card (F × F) : ℝ)) =
      (1 / (2 - 1 / (L : ℝ))) * ((Good.card : ℝ) / (Fintype.card Ω₁ : ℝ)) := by
    field_simp [hΩ₁_pos.ne', hF2_pos.ne']
  rw [hlhs_eq] at hdiv
  have hrhs_card : (Fintype.card (Ω₁ × (F × F)) : ℝ) =
      (Fintype.card Ω₁ : ℝ) * (Fintype.card (F × F) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  change (1 / (2 - 1 / (L : ℝ))) * ((Good.card : ℝ) / (Fintype.card Ω₁ : ℝ)) ≤
    ((Finset.univ.filter (fun p : Ω₁ × (F × F) =>
      dpDetected Λ rep R L ι A (polyHash ι φ p.1.1) p.1.2 p.2)).card : ℝ) /
    (Fintype.card (Ω₁ × (F × F)) : ℝ)
  rw [hrhs_card]
  exact hdiv

/-- Exact expected number of distinguished points encountered across `M` trails of length `2L`,
plus the ceiling specialization when `|A| = (|F| + L - 1) / L`. -/
theorem dp_expected_storage {r k L M t : ℕ}
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k)
    (A : Finset F) (hL : 1 ≤ L) (c : Fin t → F) (x₀ : Fin M → ZMod r) :
    (∑ ab : F × F, ((Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
        affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card : ℝ)) /
        (Fintype.card F : ℝ) ^ 2 =
      2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ∧
    (A.card = (Fintype.card F + L - 1) / L →
      2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ≤
        2 * (M : ℝ) * (1 + (L : ℝ) / (Fintype.card F : ℝ))) := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  constructor
  · have hsum_nat :
        ∑ ab : F × F, (Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
          affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card =
        M * (2 * L) * (Fintype.card F * A.card) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ q : Fin M × Fin (2 * L),
          (∑ ab : F × F,
            if affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val)
            then 1 else 0) = Fintype.card F * A.card := by
        intro q
        rw [← Finset.card_filter]
        exact affineDP_marginal_card ι A _
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    have hsum_real :
        ∑ ab : F × F, ((Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
          affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card : ℝ) =
        (M : ℝ) * (2 * (L : ℝ)) * ((Fintype.card F : ℝ) * (A.card : ℝ)) := by
      have hcast : ((∑ ab : F × F, (Finset.univ.filter (fun q : Fin M × Fin (2 * L) =>
          affineDP ι A ab (rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x₀ q.1)) q.2.val))).card : ℕ) : ℝ) =
        ((M * (2 * L) * (Fintype.card F * A.card) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
    rw [hsum_real]
    field_simp [hF_pos.ne']
  · intro hAcard
    have hmul_le : L * A.card ≤ Fintype.card F + L := by
      rw [hAcard]
      calc
        L * ((Fintype.card F + L - 1) / L) ≤ Fintype.card F + L - 1 := Nat.mul_div_le _ _
        _ ≤ Fintype.card F + L := Nat.sub_le _ _
    have hmul_real : (L : ℝ) * (A.card : ℝ) ≤ (Fintype.card F : ℝ) + (L : ℝ) := by
      exact_mod_cast hmul_le
    have hdiv : (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ≤
        1 + (L : ℝ) / (Fintype.card F : ℝ) := by
      have h1 : (L : ℝ) * (A.card : ℝ) / (Fintype.card F : ℝ) ≤
          ((Fintype.card F : ℝ) + (L : ℝ)) / (Fintype.card F : ℝ) :=
        div_le_div_of_nonneg_right hmul_real hF_pos.le
      have h2 : ((Fintype.card F : ℝ) + (L : ℝ)) / (Fintype.card F : ℝ) =
          1 + (L : ℝ) / (Fintype.card F : ℝ) := by
        field_simp [hF_pos.ne']
      linarith [mul_div_assoc (L : ℝ) (A.card : ℝ) (Fintype.card F : ℝ)]
    have hM_nonneg : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
    calc
      2 * (M : ℝ) * (L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ))
          = 2 * (M : ℝ) * ((L : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ))) := by ring
      _ ≤ 2 * (M : ℝ) * (1 + (L : ℝ) / (Fintype.card F : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hM_nonneg

end
end QuotientRhoMixing
