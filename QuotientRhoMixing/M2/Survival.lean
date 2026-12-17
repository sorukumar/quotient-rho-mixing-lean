/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Walk Memoryless Survival Ceilings

Proves a general finite-state 2-cycle survival ceiling (`pi_walk_survival_le`) by inductive prefix
conditioning over unqueried coordinates of a product function space `∀ w : S, F w`, and specializes
it to the two survival ceilings in Theorem 5 (`obstruction_fruitless_cycles_and_m3_trap`):
- Random section and random hash (`Sec × H`): `(1 - (1 - 1/k) / (m k))^K`;
- M3 `Λ`-invariant addends with any deterministic section `rep` (`H`): `(1 - (1 - 1/k) / k)^K`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Finite Equivalence and Product-Filtering Helpers -/

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h x).1 hx
  · intro x₁ _ x₂ _ hEq
    exact e.injective hEq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h, e.apply_symm_apply]
    exact hy

lemma unifProb_congr_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    unifProb P = unifProb Q := by
  unfold unifProb
  rw [card_filter_equiv e P Q h, Fintype.card_congr e]

lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (R : α × β → Prop)
    [hR : DecidablePred R] [hRb : ∀ a, DecidablePred (fun b => R (a, b))] :
    (@Finset.filter _ R hR Finset.univ).card =
      ∑ a : α, (@Finset.filter _ (fun b : β => R (a, b)) (hRb a) Finset.univ).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : R (a, b) <;> simp [h]

def piSplitFinset {S : Type*} (F : S → Type*) (U : Finset S) :
    (∀ w : S, F w) ≃ (∀ w : {w : S // w ∈ U}, F w.1) × (∀ w : {w : S // w ∉ U}, F w.1) where
  toFun f := (fun w => f w.1, fun w => f w.1)
  invFun p w := if h : w ∈ U then p.1 ⟨w, h⟩ else p.2 ⟨w, h⟩
  left_inv f := by
    funext w
    by_cases h : w ∈ U <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · funext ⟨w, hw⟩; simp [hw]
    · funext ⟨w, hw⟩; simp [hw]

def piPeelOut {S : Type*} (F : S → Type*) {U : Finset S} {u : S} (hu : u ∉ U) :
    (∀ w : {w : S // w ∉ U}, F w.1) ≃ F u × (∀ w : {w : S // w ∉ insert u U}, F w.1) where
  toFun b := (b ⟨u, hu⟩, fun w => b ⟨w.1, fun h => w.2 (Finset.mem_insert_of_mem h)⟩)
  invFun p w :=
    if h : w.1 = u then h ▸ p.1
    else p.2 ⟨w.1, by simp [Finset.mem_insert, h, w.2]⟩
  left_inv b := by
    funext ⟨w, hw⟩
    by_cases h : w = u
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨c, d⟩
    refine Prod.ext ?_ ?_
    · simp
    · funext ⟨w, hw⟩
      have hne : w ≠ u := fun h => hw (by rw [h]; exact Finset.mem_insert_self u U)
      simp [hne]

/-! ### Part 2: Abstract 2-Cycle Survival Ceiling on Product Function Spaces -/

def piWalk {S : Type*} {F : S → Type*} (step : ∀ w : S, F w → S) (x₀ : S)
    (f : ∀ w : S, F w) (t : ℕ) : S :=
  (fun w => step w (f w))^[t] x₀

def piWalkInj {S : Type*} {F : S → Type*} (step : ∀ w : S, F w → S) (x₀ : S) (n : ℕ)
    (f : ∀ w : S, F w) : Prop :=
  Function.Injective (fun t : Fin (n + 1) => piWalk step x₀ f t.val)

lemma piWalk_zero {S : Type*} {F : S → Type*} (step : ∀ w : S, F w → S) (x₀ : S)
    (f : ∀ w : S, F w) : piWalk step x₀ f 0 = x₀ := rfl

lemma piWalk_succ {S : Type*} {F : S → Type*} (step : ∀ w : S, F w → S) (x₀ : S)
    (f : ∀ w : S, F w) (t : ℕ) :
    piWalk step x₀ f (t + 1) = step (piWalk step x₀ f t) (f (piWalk step x₀ f t)) :=
  Function.iterate_succ_apply' (fun w => step w (f w)) t x₀

lemma piWalkInj_mono {S : Type*} {F : S → Type*} (step : ∀ w : S, F w → S) (x₀ : S)
    {n m : ℕ} (hnm : n ≤ m) (f : ∀ w : S, F w)
    (hinj : piWalkInj step x₀ m f) : piWalkInj step x₀ n f := by
  intro t₁ t₂ hEq
  have hcast := hinj (a₁ := ⟨t₁.val, by omega⟩) (a₂ := ⟨t₂.val, by omega⟩) hEq
  exact Fin.ext (Fin.mk.inj hcast)

lemma pi_walk_step_two_le {S : Type*} [Fintype S]
    {F : S → Type*} [∀ w, Fintype (F w)] [∀ w, Nonempty (F w)]
    (step : ∀ w : S, F w → S) (x₀ : S) (M : ℝ) (hM : 0 < M)
    (hcard : ∀ w : S, (Fintype.card (F w) : ℝ) ≤ M)
    (htrap : ∀ (w : S) (c : F w), ∃ c' : F (step w c), step (step w c) c' = w)
    (n : ℕ) :
    ((Finset.univ.filter (piWalkInj step x₀ (n + 2))).card : ℝ) ≤
      (1 - 1 / M) * ((Finset.univ.filter (piWalkInj step x₀ n)).card : ℝ) := by
  have h1M_nonneg : 0 ≤ 1 - 1 / M := by
    have hfx : (1 : ℝ) ≤ (Fintype.card (F x₀) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := F x₀)
    have hM1 : 1 ≤ M := le_trans hfx (hcard x₀)
    have hdiv : 1 / M ≤ 1 := (div_le_one hM).2 hM1
    linarith
  let GoodN := Finset.univ.filter (piWalkInj step x₀ n)
  let GoodN2 := Finset.univ.filter (piWalkInj step x₀ (n + 2))
  let InjTrails := Finset.univ.filter (fun y : Fin (n + 1) → S => Function.Injective y)
  let τ : (∀ w, F w) → (Fin (n + 1) → S) := fun f t => piWalk step x₀ f t.val
  have hpartN : GoodN.card = ∑ y ∈ InjTrails, (Finset.univ.filter (fun f => τ f = y)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := GoodN) (t := InjTrails) (f := τ)
      (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext f
    simp only [GoodN, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hEq
      refine ⟨?_, hEq⟩
      simpa only [piWalkInj, τ, hEq] using (Finset.mem_filter.1 hy).2
  have hpartN2 : GoodN2.card =
      ∑ y ∈ InjTrails, (Finset.univ.filter (fun f => f ∈ GoodN2 ∧ τ f = y)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := GoodN2) (t := InjTrails) (f := τ)
      (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        piWalkInj_mono step x₀ (by omega : n ≤ n + 2) f (Finset.mem_filter.1 hf).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (GoodN2.card : ℝ) ≤ (1 - 1 / M) * (GoodN.card : ℝ)
  rw [hpartN, hpartN2, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hy_inj : Function.Injective y := (Finset.mem_filter.1 hy).2
  let U : Finset S := Finset.univ.image (fun t : Fin n => y t.castSucc)
  let u : S := y (Fin.last n)
  have hu : u ∉ U := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    have hEq := hy_inj ht
    have hv := congrArg Fin.val hEq
    simp at hv
    omega
  let e₁ := piSplitFinset F U
  let MatchesY : (∀ w : {w : S // w ∈ U}, F w.1) → Prop := fun a =>
    y 0 = x₀ ∧ ∀ t : Fin n,
      step (y t.castSucc) (a ⟨y t.castSucc, Finset.mem_image.2 ⟨t, Finset.mem_univ t, rfl⟩⟩) = y t.succ
  have htau_iff : ∀ f : ∀ w, F w, τ f = y ↔ MatchesY (e₁ f).1 := by
    intro f
    constructor
    · intro hEq
      have hval : ∀ t : Fin (n + 1), piWalk step x₀ f t.val = y t := fun t => congrFun hEq t
      refine ⟨(hval 0).symm, ?_⟩
      intro t
      have hs := hval t.succ
      rw [Fin.val_succ, piWalk_succ, ← Fin.val_castSucc, hval t.castSucc] at hs
      exact hs
    · rintro ⟨h0, hstep⟩
      funext t
      refine Fin.induction ?_ ?_ t
      · exact h0.symm
      · intro i ih
        dsimp only [τ] at ih ⊢
        rw [Fin.val_succ, piWalk_succ, ← Fin.val_castSucc, ih]
        exact hstep i
  have hcard_denom : (Finset.univ.filter (fun f => τ f = y)).card =
      ∑ a : ∀ w : {w : S // w ∈ U}, F w.1,
        (Finset.univ.filter (fun _ : ∀ w : {w : S // w ∉ U}, F w.1 => MatchesY a)).card := by
    rw [card_filter_equiv e₁ (fun f => τ f = y) (fun p => MatchesY p.1) htau_iff,
      card_filter_prod]
  have hcard_num : (Finset.univ.filter (fun f => f ∈ GoodN2 ∧ τ f = y)).card =
      ∑ a : ∀ w : {w : S // w ∈ U}, F w.1,
        (Finset.univ.filter (fun b : ∀ w : {w : S // w ∉ U}, F w.1 =>
          e₁.symm (a, b) ∈ GoodN2 ∧ MatchesY a)).card := by
    rw [card_filter_equiv e₁
        (fun f => f ∈ GoodN2 ∧ τ f = y)
        (fun p => e₁.symm p ∈ GoodN2 ∧ MatchesY p.1)
        (fun f => by rw [e₁.symm_apply_apply, htau_iff f]),
      card_filter_prod]
  rw [hcard_num, hcard_denom, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : MatchesY a
  · have hden_a : (Finset.univ.filter (fun _ : ∀ w : {w : S // w ∉ U}, F w.1 => MatchesY a)).card =
        Fintype.card (∀ w : {w : S // w ∉ U}, F w.1) := by
      simp [ha]
    rw [hden_a]
    let e₂ := piPeelOut F hu
    have hcard_B : Fintype.card (∀ w : {w : S // w ∉ U}, F w.1) =
        ∑ _c : F u, Fintype.card (∀ w : {w : S // w ∉ insert u U}, F w.1) := by
      rw [Fintype.card_congr e₂, Fintype.card_prod, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcard_num_a : (Finset.univ.filter (fun b : ∀ w : {w : S // w ∉ U}, F w.1 =>
          e₁.symm (a, b) ∈ GoodN2 ∧ MatchesY a)).card =
        ∑ c : F u, (Finset.univ.filter (fun d : ∀ w : {w : S // w ∉ insert u U}, F w.1 =>
          e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2)).card := by
      rw [card_filter_equiv e₂
          (fun b => e₁.symm (a, b) ∈ GoodN2 ∧ MatchesY a)
          (fun p => e₁.symm (a, e₂.symm p) ∈ GoodN2)
          (fun b => by simp [e₂.symm_apply_apply, ha]),
        card_filter_prod]
    rw [hcard_num_a, hcard_B, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    let v : S := step u c
    have hwalk_base : ∀ d : ∀ w : {w : S // w ∉ insert u U}, F w.1,
        let f := e₁.symm (a, e₂.symm (c, d))
        (∀ t : Fin (n + 1), piWalk step x₀ f t.val = y t) ∧
        piWalk step x₀ f (n + 1) = v := by
      intro d f
      have htau : τ f = y := (htau_iff f).2 (by simpa [f, e₁] using ha)
      have hpre : ∀ t : Fin (n + 1), piWalk step x₀ f t.val = y t := fun t => congrFun htau t
      refine ⟨hpre, ?_⟩
      rw [piWalk_succ]
      have hn : piWalk step x₀ f n = u := by
        simpa [u] using hpre (Fin.last n)
      rw [hn]
      have hfu : f u = c := by
        dsimp only [f, e₁, e₂, piSplitFinset, piPeelOut]
        simp [hu]
      rw [hfu]
    by_cases hv : v ∈ insert u U
    · have hempty : Finset.univ.filter (fun d : ∀ w : {w : S // w ∉ insert u U}, F w.1 =>
          e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d _ hgood
        have hinj : piWalkInj step x₀ (n + 2) (e₁.symm (a, e₂.symm (c, d))) :=
          (Finset.mem_filter.1 hgood).2
        obtain ⟨hpre, hstep1⟩ := hwalk_base d
        rcases Finset.mem_insert.1 hv with hvu | hvU
        · have hEq : piWalk step x₀ (e₁.symm (a, e₂.symm (c, d))) (n + 1) =
              piWalk step x₀ (e₁.symm (a, e₂.symm (c, d))) n := by
            rw [hstep1, hvu]
            exact (hpre (Fin.last n)).symm
          have hidx := hinj (a₁ := ⟨n + 1, by omega⟩) (a₂ := ⟨n, by omega⟩) hEq
          have hval : n + 1 = n := Fin.mk.inj hidx
          omega
        · rw [Finset.mem_image] at hvU
          obtain ⟨t, _, ht⟩ := hvU
          have hEq : piWalk step x₀ (e₁.symm (a, e₂.symm (c, d))) (n + 1) =
              piWalk step x₀ (e₁.symm (a, e₂.symm (c, d))) t.val := by
            rw [hstep1, ← ht]
            exact (hpre t.castSucc).symm
          have hidx := hinj (a₁ := ⟨n + 1, by omega⟩) (a₂ := ⟨t.val, by omega⟩) hEq
          have hval : n + 1 = t.val := Fin.mk.inj hidx
          omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg h1M_nonneg (Nat.cast_nonneg _)
    · let e₃ := piPeelOut F hv
      obtain ⟨c', hc'⟩ := htrap u c
      have hbad : ∀ rest : ∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1,
          e₁.symm (a, e₂.symm (c, e₃.symm (c', rest))) ∉ GoodN2 := by
        intro rest hgood
        let d := e₃.symm (c', rest)
        let f := e₁.symm (a, e₂.symm (c, d))
        have hinj : piWalkInj step x₀ (n + 2) f := (Finset.mem_filter.1 hgood).2
        obtain ⟨hpre, hstep1⟩ := hwalk_base d
        have hfv : f v = c' := by
          have hvU : v ∉ U := fun h => hv (Finset.mem_insert_of_mem h)
          have hvu : v ≠ u := fun h => hv (by rw [h]; exact Finset.mem_insert_self u U)
          dsimp only [f, d, e₁, e₂, e₃, piSplitFinset, piPeelOut]
          simp [hvU, hvu]
        have hstep2 : piWalk step x₀ f (n + 2) = u := by
          rw [piWalk_succ, hstep1, hfv]
          exact hc'
        have hEq : piWalk step x₀ f (n + 2) = piWalk step x₀ f n := by
          rw [hstep2]
          exact (hpre (Fin.last n)).symm
        have hidx := hinj (a₁ := ⟨n + 2, by omega⟩) (a₂ := ⟨n, by omega⟩) hEq
        have hval : n + 2 = n := Fin.mk.inj hidx
        omega
      have hcard_le_nat :
          (Finset.univ.filter (fun d : ∀ w : {w : S // w ∉ insert u U}, F w.1 =>
            e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2)).card ≤
          (Fintype.card (F v) - 1) *
            Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) := by
        rw [card_filter_equiv e₃
          (fun d => e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2)
          (fun p => e₁.symm (a, e₂.symm (c, e₃.symm p)) ∈ GoodN2)
          (fun d => by rw [e₃.symm_apply_apply])]
        have hsub : Finset.univ.filter (fun p : F v × (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) =>
              e₁.symm (a, e₂.symm (c, e₃.symm p)) ∈ GoodN2) ⊆
            Finset.univ.filter (fun p : F v × (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) =>
              p.1 ≠ c') := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro hpc
          rcases p with ⟨x, rest⟩
          dsimp only at hpc
          subst hpc
          exact hbad rest hp
        calc
          (Finset.univ.filter (fun p : F v × (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) =>
              e₁.symm (a, e₂.symm (c, e₃.symm p)) ∈ GoodN2)).card
              ≤ (Finset.univ.filter (fun p : F v × (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) =>
                  p.1 ≠ c')).card := Finset.card_le_card hsub
          _ = ∑ x : F v, (Finset.univ.filter (fun _ : ∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1 =>
                x ≠ c')).card := card_filter_prod _
          _ = ∑ x : F v, (if x ≠ c' then Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ≠ c' <;> simp [hx]
          _ = (Finset.univ.erase c').card *
                Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 1
              have : Finset.univ.filter (fun x : F v => x ≠ c') = Finset.univ.erase c' := by
                ext x; simp [Finset.mem_erase]
              rw [this]
          _ = (Fintype.card (F v) - 1) *
                Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ c'), Finset.card_univ]
      have hcard_D : Fintype.card (∀ w : {w : S // w ∉ insert u U}, F w.1) =
          Fintype.card (F v) * Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) := by
        rw [Fintype.card_congr e₃, Fintype.card_prod]
      have hfv_pos : 0 < (Fintype.card (F v) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      have hfv_ge1 : 1 ≤ Fintype.card (F v) := Fintype.card_pos
      have hfv_le : (Fintype.card (F v) : ℝ) ≤ M := hcard v
      have hfrac : 1 - 1 / (Fintype.card (F v) : ℝ) ≤ 1 - 1 / M := by
        have hinv : 1 / M ≤ 1 / (Fintype.card (F v) : ℝ) :=
          one_div_le_one_div_of_le hfv_pos hfv_le
        linarith
      have hR_nonneg : (0 : ℝ) ≤ (Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℝ) :=
        Nat.cast_nonneg _
      have hle_real :
          ((Finset.univ.filter (fun d : ∀ w : {w : S // w ∉ insert u U}, F w.1 =>
            e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2)).card : ℝ) ≤
          (((Fintype.card (F v) - 1) *
            Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℕ) : ℝ) :=
        Nat.cast_le.2 hcard_le_nat
      calc
        ((Finset.univ.filter (fun d : ∀ w : {w : S // w ∉ insert u U}, F w.1 =>
            e₁.symm (a, e₂.symm (c, d)) ∈ GoodN2)).card : ℝ)
            ≤ (((Fintype.card (F v) - 1) *
                Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℕ) : ℝ) := hle_real
        _ = ((Fintype.card (F v) : ℝ) - 1) *
              (Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub hfv_ge1, Nat.cast_one]
        _ = (1 - 1 / (Fintype.card (F v) : ℝ)) *
              ((Fintype.card (F v) : ℝ) *
                (Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℝ)) := by
            have hne : (Fintype.card (F v) : ℝ) ≠ 0 := hfv_pos.ne'
            field_simp [hne]
        _ ≤ (1 - 1 / M) *
              ((Fintype.card (F v) : ℝ) *
                (Fintype.card (∀ w : {w : S // w ∉ insert v (insert u U)}, F w.1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hfrac (mul_nonneg hfv_pos.le hR_nonneg)
        _ = (1 - 1 / M) * (Fintype.card (∀ w : {w : S // w ∉ insert u U}, F w.1) : ℝ) := by
            rw [hcard_D, Nat.cast_mul]
  · simp [ha]

private lemma pi_walk_survival_le_aux {S : Type*} [Fintype S]
    {F : S → Type*} [∀ w, Fintype (F w)] [∀ w, Nonempty (F w)]
    (step : ∀ w : S, F w → S) (x₀ : S) (M : ℝ) (hM : 0 < M)
    (hcard : ∀ w : S, (Fintype.card (F w) : ℝ) ≤ M)
    (htrap : ∀ (w : S) (c : F w), ∃ c' : F (step w c), step (step w c) c' = w)
    (K : ℕ) :
    unifProb (piWalkInj step x₀ (2 * K)) ≤ (1 - 1 / M) ^ K := by
  have h1M_nonneg : 0 ≤ 1 - 1 / M := by
    have hfx : (1 : ℝ) ≤ (Fintype.card (F x₀) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := F x₀)
    have hM1 : 1 ≤ M := le_trans hfx (hcard x₀)
    have hdiv : 1 / M ≤ 1 := (div_le_one hM).2 hM1
    linarith
  have hcard_bound : ∀ K : ℕ,
      ((Finset.univ.filter (piWalkInj step x₀ (2 * K))).card : ℝ) ≤
      (1 - 1 / M) ^ K * (Fintype.card (∀ w, F w) : ℝ) := by
    intro K
    induction K with
    | zero =>
      simp only [pow_zero, one_mul]
      exact_mod_cast Finset.card_filter_le _ _
    | succ K ih =>
      have hidx : 2 * (K + 1) = 2 * K + 2 := by omega
      rw [hidx]
      calc
        ((Finset.univ.filter (piWalkInj step x₀ (2 * K + 2))).card : ℝ)
            ≤ (1 - 1 / M) * ((Finset.univ.filter (piWalkInj step x₀ (2 * K))).card : ℝ) :=
            pi_walk_step_two_le step x₀ M hM hcard htrap (2 * K)
        _ ≤ (1 - 1 / M) * ((1 - 1 / M) ^ K * (Fintype.card (∀ w, F w) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih h1M_nonneg
        _ = (1 - 1 / M) ^ (K + 1) * (Fintype.card (∀ w, F w) : ℝ) := by
            rw [pow_succ', mul_assoc]
  unfold unifProb
  have hpos : (0 : ℝ) < (Fintype.card (∀ w, F w) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ hpos]
  exact hcard_bound K

lemma pi_walk_survival_le {S : Type*} [Fintype S]
    {F : S → Type*} [∀ w, Fintype (F w)] [∀ w, Nonempty (F w)]
    [iPi : Fintype (∀ w, F w)]
    (step : ∀ w : S, F w → S) (x₀ : S) (M : ℝ) (hM : 0 < M)
    (hcard : ∀ w : S, (Fintype.card (F w) : ℝ) ≤ M)
    (htrap : ∀ (w : S) (c : F w), ∃ c' : F (step w c), step (step w c) c' = w)
    (K : ℕ) :
    @unifProb (∀ w, F w) iPi (piWalkInj step x₀ (2 * K)) ≤ (1 - 1 / M) ^ K := by
  rw [Subsingleton.elim iPi (@Pi.instFintype S F (Classical.decEq S) _ _)]
  exact pi_walk_survival_le_aux step x₀ M hM hcard htrap K

/-! ### Part 3: Specializations to Random-Section (`Sec × H`) and M3 (`H`) -/

def secHashEquiv {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) :
    ((∀ u : Orb r Λ, {x : ZMod r // orbMk Λ x = u}) × (Orb r Λ → Fin k)) ≃
      (∀ u : Orb r Λ, {x : ZMod r // orbMk Λ x = u} × Fin k) where
  toFun p u := (p.1 u, p.2 u)
  invFun f := (fun u => (f u).1, fun u => (f u).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma survival_step_rand_rep {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm_even : Even m) (hm2 : 2 ≤ m)
    (hk : 1 ≤ k) (R : Fin k → ZMod r) (K : ℕ) (x₀ : Orb r Λ) :
    let Sec := ∀ u : Orb r Λ, {x : ZMod r // orbMk Λ x = u}
    let H := Orb r Λ → Fin k
    unifProb (fun p : Sec × H =>
      Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ (fun u => (p.1 u).1) R p.2 x₀ t.val)) ≤
      (1 - (1 - 1 / (k : ℝ)) / ((m : ℝ) * (k : ℝ))) ^ K := by
  intro Sec H
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  let F : Orb r Λ → Type := fun u => {x : ZMod r // orbMk Λ x = u} × Fin k
  have hneF : ∀ u : Orb r Λ, Nonempty (F u) := fun u => by
    obtain ⟨x, hx⟩ := orbMk_surjective Λ u
    exact ⟨(⟨x, hx⟩, ⟨0, by omega⟩)⟩
  let step : ∀ u : Orb r Λ, F u → Orb r Λ := fun _ c => orbMk Λ (c.1.1 + R c.2)
  have hM : 0 < (m : ℝ) * (k : ℝ) := by positivity
  have hcard : ∀ u : Orb r Λ, (Fintype.card (F u) : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
    intro u
    have hsub : Fintype.card {x : ZMod r // orbMk Λ x = u} ≤ m := by
      rw [Fintype.card_subtype, ← hm]
      exact card_orbit_le Λ u
    have hprod : Fintype.card (F u) ≤ m * k := by
      calc
        Fintype.card (F u) = Fintype.card {x : ZMod r // orbMk Λ x = u} * Fintype.card (Fin k) :=
          Fintype.card_prod _ _
        _ = Fintype.card {x : ZMod r // orbMk Λ x = u} * k := by rw [Fintype.card_fin]
        _ ≤ m * k := Nat.mul_le_mul_right k hsub
    exact_mod_cast hprod
  have htrap : ∀ (u : Orb r Λ) (c : F u), ∃ c' : F (step u c), step (step u c) c' = u := by
    intro u c
    have horb_neg : orbMk Λ (-(c.1.1 + R c.2)) = step u c := by
      have hmul : -(c.1.1 + R c.2) = mulUnit negOne (c.1.1 + R c.2) := by
        simp [negOne, mulUnit]
      rw [hmul, orbMk_mulUnit]
    refine ⟨(⟨-(c.1.1 + R c.2), horb_neg⟩, c.2), ?_⟩
    dsimp only [step]
    have hadd : -(c.1.1 + R c.2) + R c.2 = mulUnit negOne c.1.1 := by
      simp [negOne, mulUnit]
    rw [hadd, orbMk_mulUnit, c.1.2]
  have htrail : ∀ (p : Sec × H) (t : ℕ),
      rhoTrail Λ (fun u => (p.1 u).1) R p.2 x₀ t = piWalk step x₀ (secHashEquiv Λ p) t := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [rhoTrail, Function.iterate_succ_apply', piWalk_succ, ← ih]
      rfl
  have hEqProb :
      unifProb (fun p : Sec × H =>
        Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ (fun u => (p.1 u).1) R p.2 x₀ t.val)) =
      unifProb (piWalkInj step x₀ (2 * K)) :=
    unifProb_congr_equiv (secHashEquiv Λ) _ _ (fun p => by simp only [piWalkInj, htrail])
  rw [hEqProb]
  have hsharp := @pi_walk_survival_le (Orb r Λ) _ F _ hneF _ step x₀ ((m : ℝ) * (k : ℝ)) hM hcard htrap K
  have hbase_nn : 0 ≤ 1 - 1 / ((m : ℝ) * (k : ℝ)) := by
    have hmk1 : (1 : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hdiv : 1 / ((m : ℝ) * (k : ℝ)) ≤ 1 := (div_le_one hM).2 hmk1
    linarith
  have hbase_le : 1 - 1 / ((m : ℝ) * (k : ℝ)) ≤ 1 - (1 - 1 / (k : ℝ)) / ((m : ℝ) * (k : ℝ)) := by
    have hnum : 1 - 1 / (k : ℝ) ≤ 1 := by
      have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith
    have hdiv : (1 - 1 / (k : ℝ)) / ((m : ℝ) * (k : ℝ)) ≤ 1 / ((m : ℝ) * (k : ℝ)) :=
      div_le_div_of_nonneg_right hnum hM.le
    linarith
  exact le_trans hsharp (pow_le_pow_left₀ hbase_nn hbase_le K)

lemma survival_step_m3 {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm_even : Even m) (hk : 1 ≤ k)
    (R : Fin k → ZMod r)
    (hR_sym : ∀ g : Λ, ∀ j : Fin k, ∃ j' : Fin k, R j' = mulUnit g (R j))
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (K : ℕ) (x₀ : Orb r Λ) :
    let H := Orb r Λ → Fin k
    unifProb (fun h : H =>
      Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ rep R h x₀ t.val)) ≤
      (1 - (1 - 1 / (k : ℝ)) / (k : ℝ)) ^ K := by
  intro H
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  let F : Orb r Λ → Type := fun _ => Fin k
  have hneF : ∀ u : Orb r Λ, Nonempty (F u) := fun _ => ⟨⟨0, by omega⟩⟩
  let step : ∀ u : Orb r Λ, F u → Orb r Λ := fun u j => orbMk Λ (rep u + R j)
  have hM : (0 : ℝ) < (k : ℝ) := by positivity
  have hcard : ∀ u : Orb r Λ, (Fintype.card (F u) : ℝ) ≤ (k : ℝ) := by
    intro u
    simp [F]
  have htrap : ∀ (u : Orb r Λ) (j : F u), ∃ j' : F (step u j), step (step u j) j' = u := by
    intro u j
    have horb : orbMk Λ (rep (step u j)) = orbMk Λ (rep u + R j) := hrep (step u j)
    obtain ⟨g, hg⟩ := (orbMk_eq_iff Λ _ _).1 horb
    obtain ⟨j', hj'⟩ := hR_sym (negOne * g) j
    refine ⟨j', ?_⟩
    dsimp only [step]
    have hadd : rep (orbMk Λ (rep u + R j)) + R j' = mulUnit g (rep u) := by
      rw [← hg, hj']
      simp [negOne, mulUnit]
      ring
    rw [hadd, orbMk_mulUnit, hrep u]
  have htrail : ∀ (h : H) (t : ℕ),
      rhoTrail Λ rep R h x₀ t = piWalk step x₀ h t := by
    intro h t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [rhoTrail, Function.iterate_succ_apply', piWalk_succ, ← ih]
      rfl
  have hEqProb :
      unifProb (fun h : H =>
        Function.Injective (fun t : Fin (2 * K + 1) => rhoTrail Λ rep R h x₀ t.val)) =
      unifProb (piWalkInj (F := F) step x₀ (2 * K)) :=
    unifProb_congr_equiv (Equiv.refl H) _ _ (fun h => by simp only [piWalkInj, Equiv.refl_apply, htrail])
  rw [hEqProb]
  have hsharp :
      unifProb (piWalkInj (F := F) step x₀ (2 * K)) ≤ (1 - 1 / (k : ℝ)) ^ K :=
    @pi_walk_survival_le (Orb r Λ) _ F _ hneF _ step x₀ (k : ℝ) hM hcard htrap K
  have hbase_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 1 / (k : ℝ) ≤ 1 := (div_le_one hM).2 hk1
    linarith
  have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 - (1 - 1 / (k : ℝ)) / (k : ℝ) := by
    have hnum : 1 - 1 / (k : ℝ) ≤ 1 := by
      have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith
    have hdiv : (1 - 1 / (k : ℝ)) / (k : ℝ) ≤ 1 / (k : ℝ) :=
      div_le_div_of_nonneg_right hnum hM.le
    linarith
  exact le_trans hsharp (pow_le_pow_left₀ hbase_nn hbase_le K)

end
end QuotientRhoMixing
