/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import QuotientRhoMixing.M3.PolyHash
import QuotientRhoMixing.M3.MarkovTrails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated-Trajectory Independence, Conditional Hitting (Lemma 4.6) & 2-Trail Coupling

Proves:
1. Finite `unifProb` utilities, marginalization over injective trail index selections,
   lifting `qtrail_law_equiv` to arbitrary `q`-trail events, and disjoint-support hash
   independence (`hashSplitEquiv`).
2. Exact Markov prefix marginalization (`sum_markovTrailProb_prefix`).
3. Truncated transcripts `truncKey` / `truncVset` stopped upon entering `S_heavy(B)` and
   exclusive `h|_{Ṽ(τ)}` dependence (Lemma 4.6(1)).
4. Universal conditional hitting bound `≤ j B m L^2 / r` (Lemma 4.6(2)), yielding
   `p3_triple_bound`, `p4_disj_bound`, and `p4_cross_bound`.
5. Unified 2-trail lazy-coupling lower bound (`twoTrail_coupling_lower_bound`) for both
   basic and distinguished-point multi-trail collision.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Finite Uniform Probability Utilities -/

/-- Rewrites `unifProb P` using any chosen `DecidablePred P` instance. -/
lemma unifProb_eq_div {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold unifProb
  congr 3
  ext x
  simp

lemma unifProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ unifProb P := by
  unfold unifProb; positivity

lemma unifProb_le_one {α : Type*} [Fintype α] (P : α → Prop) : unifProb P ≤ 1 := by
  unfold unifProb
  by_cases h : Fintype.card α = 0
  · simp [h]
  · have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_le_univ (Finset.univ.filter P))

lemma unifProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    unifProb P ≤ unifProb Q := by
  rw [unifProb_eq_div P, unifProb_eq_div Q]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h x (Finset.mem_filter.1 hx).2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma unifProb_congr {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    unifProb P = unifProb Q := by
  rw [unifProb_eq_div P, unifProb_eq_div Q]
  congr 3
  ext x
  simp [h x]

lemma unifProb_union_le {α : Type*} [Fintype α] (P Q : α → Prop) :
    unifProb (fun x => P x ∨ Q x) ≤ unifProb P + unifProb Q := by
  rw [unifProb_eq_div (fun x => P x ∨ Q x), unifProb_eq_div P, unifProb_eq_div Q, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun x => P x ∨ Q x) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact hx
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

lemma unifProb_sum_fiber {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (E : β → Prop) [DecidablePred E] :
    unifProb (fun x => E (f x)) =
      ∑ y ∈ Finset.univ.filter E, unifProb (fun x => f x = y) := by
  rw [unifProb_eq_div (fun x => E (f x))]
  simp_rw [unifProb_eq_div (fun x => f x = _)]
  rw [← Finset.sum_div]
  congr 1
  have hnat : (Finset.univ.filter (fun x => E (f x))).card =
      ∑ y ∈ Finset.univ.filter E, (Finset.univ.filter (fun x => f x = y)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ.filter (fun x => E (f x))) (t := Finset.univ.filter E)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact hx.2
    · intro hx; rw [hx]; exact ⟨(Finset.mem_filter.1 hy).2, rfl⟩
  exact_mod_cast hnat

lemma unifProb_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    unifProb (fun x => P (e x)) = unifProb P := by
  rw [unifProb_eq_div (fun x => P (e x)), unifProb_eq_div P, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy

lemma unifProb_prod_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    unifProb (fun p : α × β => P p.1) = unifProb P := by
  rw [unifProb_eq_div (fun p : α × β => P p.1), unifProb_eq_div P]
  have hset : Finset.univ.filter (fun p : α × β => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  push_cast
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  field_simp [hβ]

lemma unifProb_prod_and_indep {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    unifProb (fun p : α × β => P p.1 ∧ Q p.2) = unifProb P * unifProb Q := by
  rw [unifProb_eq_div (fun p : α × β => P p.1 ∧ Q p.2), unifProb_eq_div P, unifProb_eq_div Q]
  have hset : Finset.univ.filter (fun p : α × β => P p.1 ∧ Q p.2) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext ⟨a, b⟩; simp
  rw [hset, Finset.card_product, Fintype.card_prod]
  push_cast
  ring

/-- Marginalization over an injective selection `idx : Fin q → Fin M` of starting points. -/
lemma unifProb_marginal_inj {Ω γ : Type*} [Fintype Ω] [Fintype γ] [Nonempty γ]
    {q M : ℕ} (idx : Fin q → Fin M) (hidx : Function.Injective idx)
    (E : Ω → (Fin q → γ) → Prop) :
    unifProb (fun p : Ω × (Fin M → γ) => E p.1 (fun i => p.2 (idx i))) =
      unifProb (fun p : Ω × (Fin q → γ) => E p.1 p.2) := by
  let Rest := {j : Fin M // ∀ i : Fin q, idx i ≠ j}
  let e : (Fin M → γ) ≃ (Fin q → γ) × (Rest → γ) :=
    { toFun := fun x => (fun i => x (idx i), fun j => x j.1)
      invFun := fun p j =>
        if hj : ∃ i : Fin q, idx i = j then p.1 (Classical.choose hj)
        else p.2 ⟨j, fun i hi => hj ⟨i, hi⟩⟩
      left_inv := fun x => by
        funext j
        dsimp only
        by_cases hj : ∃ i : Fin q, idx i = j
        · rw [dite_eq_left hj, Classical.choose_spec hj]
        · rw [dite_eq_right hj]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext i
          dsimp only
          have hex : ∃ i' : Fin q, idx i' = idx i := ⟨i, rfl⟩
          rw [dite_eq_left hex]
          exact congrArg a (hidx (Classical.choose_spec hex))
        · funext ⟨j, hj⟩
          dsimp only
          have hno : ¬ ∃ i : Fin q, idx i = j := fun ⟨i, hi⟩ => hj i hi
          rw [dite_eq_right hno] }
  let eAll : Ω × (Fin M → γ) ≃ (Ω × (Fin q → γ)) × (Rest → γ) :=
    (Equiv.prodCongr (Equiv.refl Ω) e).trans (Equiv.prodAssoc Ω (Fin q → γ) (Rest → γ)).symm
  have hrew : (fun p : Ω × (Fin M → γ) => E p.1 (fun i => p.2 (idx i))) =
      (fun p : Ω × (Fin M → γ) => (fun q : (Ω × (Fin q → γ)) × (Rest → γ) => E q.1.1 q.1.2) (eAll p)) := by
    funext ⟨ω, x⟩; rfl
  rw [hrew, unifProb_equiv eAll (fun q : (Ω × (Fin q → γ)) × (Rest → γ) => E q.1.1 q.1.2)]
  have : Nonempty (Rest → γ) := ⟨fun _ => Classical.arbitrary γ⟩
  exact unifProb_prod_left (fun p : Ω × (Fin q → γ) => E p.1 p.2)

/-- Lifts `qtrail_law_equiv` (Lemma 4.5(2)) from single transcripts to any `q`-trail event
evaluated on `q` distinct trails `idx : Fin q → Fin M`. -/
theorem qtrail_event_equiv {r k L q M t : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k)
    (hk : 1 ≤ k) (hqt : q * (L - 1) ≤ t) (hι : Function.Injective ι) (hφ : isBalanced φ)
    (idx : Fin q → Fin M) (hidx : Function.Injective idx)
    (E : (Fin q → Fin L → Orb r Λ) → Prop) :
    unifProb (fun p : (Fin t → F) × (Fin M → ZMod r) =>
        E (fun i s => rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 (idx i))) s.val)) =
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
        E (fun i s => rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val)) := by
  have hmarg := unifProb_marginal_inj (Ω := Fin t → F) (γ := ZMod r) idx hidx
    (fun c x => E (fun i s => rhoTrail Λ rep R (polyHash ι φ c) (orbMk Λ (x i)) s.val))
  rw [hmarg]
  rw [unifProb_sum_fiber
    (f := fun p : (Fin t → F) × (Fin q → ZMod r) =>
      fun i s => rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val) E]
  rw [unifProb_sum_fiber
    (f := fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
      fun i s => rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val) E]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hl : (fun p : (Fin t → F) × (Fin q → ZMod r) =>
      (fun i s => rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val) = τ) =
      (fun p : (Fin t → F) × (Fin q → ZMod r) =>
        ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val = τ i s) := by
    funext p; exact propext ⟨fun h i s => congrFun (congrFun h i) s, fun h => funext fun i => funext fun s => h i s⟩
  have hr : (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
      (fun i s => rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val) = τ) =
      (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
        ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val = τ i s) := by
    funext p; exact propext ⟨fun h i s => congrFun (congrFun h i) s, fun h => funext fun i => funext fun s => h i s⟩
  rw [hl, hr]
  exact qtrail_law_equiv Λ rep R ι φ hk hqt hι hφ τ

/-! ### Part 2: Hash Splitting & Disjoint-Support Independence -/

/-- Stitches partial hash tables on `U` and `Uᶜ` back into a total hash function `S → Fin k`. -/
def stitchHash {S : Type*} {k : ℕ} (U : Finset S)
    (hU : {u : S // u ∈ U} → Fin k) (hUc : {u : S // u ∉ U} → Fin k) : S → Fin k :=
  fun u => if hu : u ∈ U then hU ⟨u, hu⟩ else hUc ⟨u, hu⟩

/-- Bijection splitting `S → Fin k` into its restrictions on `U` and `Uᶜ`. -/
def hashSplitEquiv {S : Type*} {k : ℕ} (U : Finset S) :
    (S → Fin k) ≃ ({u : S // u ∈ U} → Fin k) × ({u : S // u ∉ U} → Fin k) where
  toFun h := (fun u => h u.1, fun u => h u.1)
  invFun p := stitchHash U p.1 p.2
  left_inv h := by
    funext u
    by_cases hu : u ∈ U
    · simp [stitchHash, hu]
    · simp [stitchHash, hu]
  right_inv := fun ⟨hU, hUc⟩ => by
    refine Prod.ext ?_ ?_
    · funext ⟨u, hu⟩; simp [stitchHash, hu]
    · funext ⟨u, hu⟩; simp [stitchHash, hu]

/-- Disjoint-support independence on `S → Fin k`: if `Φ` depends only on `h|_U`, `Ψ` depends
only on `h|_V`, and `Disjoint U V`, then `Pr[Φ ∧ Ψ] = Pr[Φ] * Pr[Ψ]`. -/
lemma unifProb_hash_disjoint_indep {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ} (hk : 1 ≤ k)
    (U V : Finset S) (hUV : Disjoint U V)
    (Φ Ψ : (S → Fin k) → Prop)
    (hΦ : ∀ h₁ h₂, (∀ u ∈ U, h₁ u = h₂ u) → (Φ h₁ ↔ Φ h₂))
    (hΨ : ∀ h₁ h₂, (∀ u ∈ V, h₁ u = h₂ u) → (Ψ h₁ ↔ Ψ h₂)) :
    unifProb (fun h : S → Fin k => Φ h ∧ Ψ h) = unifProb Φ * unifProb Ψ := by
  let d₀ : Fin k := ⟨0, by omega⟩
  let HU := {u : S // u ∈ U} → Fin k
  let HUc := {u : S // u ∉ U} → Fin k
  let Φ' : HU → Prop := fun hU => Φ (stitchHash U hU (fun _ => d₀))
  let Ψ' : HUc → Prop := fun hUc => Ψ (stitchHash U (fun _ => d₀) hUc)
  have hΦ_eq : ∀ h : S → Fin k, Φ h ↔ Φ' (hashSplitEquiv U h).1 := by
    intro h
    refine hΦ h (stitchHash U (fun u => h u.1) (fun _ => d₀)) ?_
    intro u hu; simp [stitchHash, hu]
  have hΨ_eq : ∀ h : S → Fin k, Ψ h ↔ Ψ' (hashSplitEquiv U h).2 := by
    intro h
    refine hΨ h (stitchHash U (fun _ => d₀) (fun u => h u.1)) ?_
    intro u hu
    have hnot : u ∉ U := Finset.disjoint_right.1 hUV hu
    simp [stitchHash, hnot]
  have hboth : unifProb (fun h : S → Fin k => Φ h ∧ Ψ h) =
      unifProb (fun p : HU × HUc => Φ' p.1 ∧ Ψ' p.2) := by
    rw [← unifProb_equiv (hashSplitEquiv U) (fun p : HU × HUc => Φ' p.1 ∧ Ψ' p.2)]
    exact unifProb_congr fun h => and_congr (hΦ_eq h) (hΨ_eq h)
  have hleft : unifProb Φ = unifProb Φ' := by
    have : Nonempty HUc := ⟨fun _ => d₀⟩
    rw [← unifProb_prod_left (β := HUc) Φ', ← unifProb_equiv (hashSplitEquiv U) (fun p : HU × HUc => Φ' p.1)]
    exact unifProb_congr hΦ_eq
  have hright : unifProb Ψ = unifProb Ψ' := by
    have : Nonempty HU := ⟨fun _ => d₀⟩
    have hswap : unifProb (fun p : HU × HUc => Ψ' p.2) = unifProb Ψ' := by
      rw [← unifProb_prod_left (β := HU) Ψ', ← unifProb_equiv (Equiv.prodComm HU HUc) (fun p : HUc × HU => Ψ' p.1)]
      exact unifProb_congr fun ⟨_, _⟩ => Iff.rfl
    rw [← hswap, ← unifProb_equiv (hashSplitEquiv U) (fun p : HU × HUc => Ψ' p.2)]
    exact unifProb_congr hΨ_eq
  rw [hboth, unifProb_prod_and_indep, hleft, hright]

/-- Exact probability of constraining `hUc : {u // u ∉ U} → Fin k` independently on a finite
set `W` of states disjoint from `U`. -/
lemma unifProb_subhash_mem_sets {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ} (hk : 1 ≤ k)
    (U W : Finset S) (hUW : Disjoint U W) (A : S → Finset (Fin k)) :
    unifProb (fun hUc : {u : S // u ∉ U} → Fin k =>
      ∀ u : {u : S // u ∉ U}, u.1 ∈ W → hUc u ∈ A u.1) =
    ∏ u ∈ W, ((A u).card : ℝ) / (k : ℝ) := by
  let S' := {u : S // u ∉ U}
  let W' : Finset S' := Finset.univ.filter (fun u : S' => u.1 ∈ W)
  let A' : S' → Finset (Fin k) := fun u => A u.1
  have hcard :
      (Finset.univ.filter (fun f : S' → Fin k => ∀ u ∈ W', f u ∈ A' u)).card =
        (∏ u ∈ W', (A' u).card) * k ^ (Fintype.card S' - W'.card) := by
    let B : S' → Finset (Fin k) := fun u => if u ∈ W' then A' u else Finset.univ
    have heq : Finset.univ.filter (fun f : S' → Fin k => ∀ u ∈ W', f u ∈ A' u) =
        Fintype.piFinset B := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
      constructor
      · intro hf u
        by_cases hu : u ∈ W'
        · rw [ite_eq_left hu]; exact hf u hu
        · rw [ite_eq_right hu]; exact Finset.mem_univ _
      · intro hf u hu
        have := hf u
        rwa [ite_eq_left hu] at this
    rw [heq, Fintype.card_piFinset]
    rw [← Finset.prod_mul_prod_compl W' (fun u => (B u).card)]
    congr 1
    · refine Finset.prod_congr rfl fun u hu => by simp [B, hu]
    · have hcompl : ∏ u ∈ W'ᶜ, (B u).card = ∏ _u ∈ W'ᶜ, k := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hnot : u ∉ W' := Finset.mem_compl.1 hu
        simp [B, hnot]
      rw [hcompl, Finset.prod_const, Finset.card_compl]
  have hprod_eq : ∏ u ∈ W', ((A' u).card : ℝ) = ∏ u ∈ W, ((A u).card : ℝ) := by
    refine Finset.prod_bij (fun (u : S') _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.1 hu).2
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      have hnotU : x ∉ U := Finset.disjoint_right.1 hUW hx
      exact ⟨⟨x, hnotU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · intro _ _; rfl
  have hW'_card : W'.card = W.card := by
    refine Finset.card_bij (fun (u : S') _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.1 hu).2
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      have hnotU : x ∉ U := Finset.disjoint_right.1 hUW hx
      exact ⟨⟨x, hnotU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hle : W'.card ≤ Fintype.card S' := Finset.card_le_univ W'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hcongr : unifProb (fun hUc : S' → Fin k => ∀ u : S', u.1 ∈ W → hUc u ∈ A u.1) =
      unifProb (fun f : S' → Fin k => ∀ u ∈ W', f u ∈ A' u) :=
    unifProb_congr fun f => by simp [W', A']
  rw [hcongr, unifProb_eq_div (fun f : S' → Fin k => ∀ u ∈ W', f u ∈ A' u), hcard,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const, ← hprod_eq, ← hW'_card]
  have h1 : (k : ℝ) ^ Fintype.card S' ≠ 0 := (pow_pos hk_pos _).ne'
  have h2 : (k : ℝ) ^ W'.card ≠ 0 := (pow_pos hk_pos _).ne'
  rw [div_eq_div_iff h1 h2]
  calc
    (∏ x ∈ W', ((A' x).card : ℝ)) * (k : ℝ) ^ (Fintype.card S' - W'.card) * (k : ℝ) ^ W'.card
        = (∏ x ∈ W', ((A' x).card : ℝ)) * ((k : ℝ) ^ (Fintype.card S' - W'.card) * (k : ℝ) ^ W'.card) := by ring
    _ = (∏ x ∈ W', ((A' x).card : ℝ)) * (k : ℝ) ^ Fintype.card S' := by
          rw [← pow_add, Nat.sub_add_cancel hle]

/-- Conditioning inequality for splitting `h` into `(h_U, h_{Uᶜ})` and appending one fresh
starting point `x_new : γ` to `x_prev : Fin j → γ`. -/
lemma unifProb_cond_append_le {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ] [Nonempty γ]
    {k j : ℕ} (hk : 1 ≤ k) (U : Finset S)
    (P : (S → Fin k) → (Fin j → γ) → Prop)
    (hP_dep : ∀ x h₁ h₂, (∀ u ∈ U, h₁ u = h₂ u) → (P h₁ x ↔ P h₂ x))
    (Q : (S → Fin k) → γ → Prop) (C : ℝ) (_hC : 0 ≤ C)
    (hQ_bound : ∀ hU : {u : S // u ∈ U} → Fin k,
      unifProb (fun p : ({u : S // u ∉ U} → Fin k) × γ => Q (stitchHash U hU p.1) p.2) ≤ C) :
    unifProb (fun p : (S → Fin k) × (Fin (j + 1) → γ) =>
        P p.1 (fun i : Fin j => p.2 i.castSucc) ∧ Q p.1 (p.2 (Fin.last j))) ≤
      C * unifProb (fun p : (S → Fin k) × (Fin j → γ) => P p.1 p.2) := by
  let d₀ : Fin k := ⟨0, by omega⟩
  let HU := {u : S // u ∈ U} → Fin k
  let HUc := {u : S // u ∉ U} → Fin k
  have hHU_pos : (0 : ℝ) < (Fintype.card HU : ℝ) := by
    have : Nonempty HU := ⟨fun _ => d₀⟩; exact Nat.cast_pos.2 Fintype.card_pos
  have hHUc_pos : (0 : ℝ) < (Fintype.card HUc : ℝ) := by
    have : Nonempty HUc := ⟨fun _ => d₀⟩; exact Nat.cast_pos.2 Fintype.card_pos
  have hγ_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hγj_pos : (0 : ℝ) < (Fintype.card (Fin j → γ) : ℝ) := by
    have : Nonempty (Fin j → γ) := ⟨fun _ => Classical.arbitrary γ⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  let eFin : (Fin (j + 1) → γ) ≃ (Fin j → γ) × γ :=
    { toFun := fun x => (fun i => x i.castSucc, x (Fin.last j))
      invFun := fun p => Fin.snoc (α := fun _ => γ) p.1 p.2
      left_inv := fun x => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro k; simp [Fin.snoc]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext i; simp [Fin.snoc]
        · simp [Fin.snoc] }
  let eBig : (S → Fin k) × (Fin (j + 1) → γ) ≃ (HU × (Fin j → γ)) × (HUc × γ) :=
    (Equiv.prodCongr (hashSplitEquiv U) eFin).trans
      { toFun := fun ⟨⟨hU, hUc⟩, ⟨xp, xn⟩⟩ => ((hU, xp), (hUc, xn))
        invFun := fun ⟨⟨hU, xp⟩, ⟨hUc, xn⟩⟩ => ((hU, hUc), (xp, xn))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let P' : HU × (Fin j → γ) → Prop :=
    fun a => P (stitchHash U a.1 (fun _ => d₀)) a.2
  have hP_iff : ∀ (hU : HU) (hUc : HUc) (xp : Fin j → γ),
      P (stitchHash U hU hUc) xp ↔ P' (hU, xp) := fun hU hUc xp =>
    hP_dep xp (stitchHash U hU hUc) (stitchHash U hU (fun _ => d₀))
      (fun u hu => by simp [stitchHash, hu])
  have hlhs_rew :
      unifProb (fun p : (S → Fin k) × (Fin (j + 1) → γ) =>
        P p.1 (fun i : Fin j => p.2 i.castSucc) ∧ Q p.1 (p.2 (Fin.last j))) =
      unifProb (fun q : (HU × (Fin j → γ)) × (HUc × γ) =>
        P' q.1 ∧ Q (stitchHash U q.1.1 q.2.1) q.2.2) := by
    rw [← unifProb_equiv eBig]
    refine unifProb_congr fun ⟨h, x⟩ => ?_
    have hst : stitchHash U (fun u : {u // u ∈ U} => h u.1) (fun u : {u // u ∉ U} => h u.1) = h :=
      (hashSplitEquiv U).left_inv h
    change (P h (fun i => x i.castSucc) ∧ Q h (x (Fin.last j))) ↔
      (P' (fun u => h u.1, fun i => x i.castSucc) ∧
        Q (stitchHash U (fun u => h u.1) (fun u => h u.1)) (x (Fin.last j)))
    rw [hst]
    exact and_congr_left fun _ => by
      simpa [hst] using hP_iff (fun u => h u.1) (fun u => h u.1) (fun i => x i.castSucc)
  have hrhs_rew :
      unifProb (fun p : (S → Fin k) × (Fin j → γ) => P p.1 p.2) =
      unifProb P' := by
    let eSmall : (S → Fin k) × (Fin j → γ) ≃ (HU × (Fin j → γ)) × HUc :=
      (Equiv.prodCongr (hashSplitEquiv U) (Equiv.refl _)).trans
        { toFun := fun ⟨⟨hU, hUc⟩, xp⟩ => ((hU, xp), hUc)
          invFun := fun ⟨⟨hU, xp⟩, hUc⟩ => ((hU, hUc), xp)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have : Nonempty HUc := ⟨fun _ => d₀⟩
    rw [← unifProb_prod_left (β := HUc) P', ← unifProb_equiv eSmall (fun p : (HU × (Fin j → γ)) × HUc => P' p.1)]
    refine unifProb_congr fun ⟨h, xp⟩ => ?_
    have hst : stitchHash U (fun u : {u // u ∈ U} => h u.1) (fun u : {u // u ∉ U} => h u.1) = h :=
      (hashSplitEquiv U).left_inv h
    change P h xp ↔ P' (fun u => h u.1, xp)
    simpa [hst] using hP_iff (fun u => h u.1) (fun u => h u.1) xp
  rw [hlhs_rew, hrhs_rew,
    unifProb_eq_div (fun q : (HU × (Fin j → γ)) × (HUc × γ) => P' q.1 ∧ Q (stitchHash U q.1.1 q.2.1) q.2.2),
    unifProb_eq_div P']
  have hcard_le :
      ((Finset.univ.filter (fun q : (HU × (Fin j → γ)) × (HUc × γ) =>
        P' q.1 ∧ Q (stitchHash U q.1.1 q.2.1) q.2.2)).card : ℝ) ≤
      C * (Fintype.card (HUc × γ) : ℝ) * ((Finset.univ.filter P').card : ℝ) := by
    have hnat :
        (Finset.univ.filter (fun q : (HU × (Fin j → γ)) × (HUc × γ) =>
          P' q.1 ∧ Q (stitchHash U q.1.1 q.2.1) q.2.2)).card =
        ∑ a ∈ Finset.univ.filter P',
          (Finset.univ.filter (fun b : HUc × γ => Q (stitchHash U a.1 b.1) b.2)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hzero : ∀ a : HU × (Fin j → γ),
          (∑ b : HUc × γ, if P' a ∧ Q (stitchHash U a.1 b.1) b.2 then 1 else 0) =
            if P' a then (Finset.univ.filter (fun b : HUc × γ => Q (stitchHash U a.1 b.1) b.2)).card else 0 := by
        intro a
        by_cases ha : P' a
        · rw [ite_eq_left ha, Finset.card_filter]
          refine Finset.sum_congr rfl fun b _ => by simp [ha]
        · rw [ite_eq_right ha]
          simp [ha]
      simp_rw [hzero, ← Finset.sum_filter]
    rw [hnat, Nat.cast_sum]
    have hterm : ∀ a ∈ Finset.univ.filter P',
        ((Finset.univ.filter (fun b : HUc × γ => Q (stitchHash U a.1 b.1) b.2)).card : ℝ) ≤
          C * (Fintype.card (HUc × γ) : ℝ) := by
      intro a _
      have hb := hQ_bound a.1
      rw [unifProb_eq_div (fun p : HUc × γ => Q (stitchHash U a.1 p.1) p.2)] at hb
      have hpos : (0 : ℝ) < (Fintype.card (HUc × γ) : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul]; exact mul_pos hHUc_pos hγ_pos
      exact (div_le_iff₀ hpos).1 hb
    calc
      ∑ a ∈ Finset.univ.filter P',
          ((Finset.univ.filter (fun b : HUc × γ => Q (stitchHash U a.1 b.1) b.2)).card : ℝ)
          ≤ ∑ _a ∈ Finset.univ.filter P', C * (Fintype.card (HUc × γ) : ℝ) :=
            Finset.sum_le_sum hterm
      _ = C * (Fintype.card (HUc × γ) : ℝ) * ((Finset.univ.filter P').card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Fintype.card_prod, Nat.cast_mul]
  have h1_pos : (0 : ℝ) < (Fintype.card (HU × (Fin j → γ)) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]; exact mul_pos hHU_pos hγj_pos
  have h2_pos : (0 : ℝ) < (Fintype.card (HUc × γ) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]; exact mul_pos hHUc_pos hγ_pos
  have hdiv := div_le_div_of_nonneg_right hcard_le (mul_pos h1_pos h2_pos).le
  have hrhs_eq : C * (Fintype.card (HUc × γ) : ℝ) * ((Finset.univ.filter P').card : ℝ) /
      ((Fintype.card (HU × (Fin j → γ)) : ℝ) * (Fintype.card (HUc × γ) : ℝ)) =
      C * (((Finset.univ.filter P').card : ℝ) / (Fintype.card (HU × (Fin j → γ)) : ℝ)) := by
    field_simp [h1_pos.ne', h2_pos.ne']
  rwa [hrhs_eq] at hdiv

/-! ### Part 3: Markov Prefix Marginalization & First-Hit Bound -/

private lemma rhoTrail_step {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (u₀ : Orb r Λ) (n : ℕ) :
    rhoTrail Λ rep R h u₀ (n + 1) =
      orbMk Λ (rep (rhoTrail Λ rep R h u₀ n) + R (h (rhoTrail Λ rep R h u₀ n))) := by
  simp [rhoTrail, rhoStep, Function.iterate_succ_apply']

/-- Summing `markovTrailProb Λ P y` over all completions of a fixed prefix `(γ 0, ..., γ σ)`
yields `muOrb Λ (γ 0) * ∏_{s < σ} P (γ s) (γ (s + 1))`. -/
lemma sum_markovTrailProb_prefix {r k L : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (σ : Fin L) (γ : Fin L → Orb r Λ) :
    let P := quotKernel Λ rep R
    (∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∀ t : Fin L, t ≤ σ → y t = γ t),
      markovTrailProb Λ P y) =
    muOrb Λ (γ ⟨0, by omega⟩) *
      ∏ s : Fin σ.val, P (γ ⟨s.val, by omega⟩) (γ ⟨s.val + 1, by omega⟩) := by
  induction L with
  | zero => omega
  | succ L ih =>
    intro P
    by_cases hlast : σ.val = L
    · have huniq : Finset.univ.filter (fun y : Fin (L + 1) → Orb r Λ =>
          ∀ t : Fin (L + 1), t ≤ σ → y t = γ t) = {γ} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy; funext t; exact hy t (by show t.val ≤ σ.val; omega)
        · intro hy t _; rw [hy]
      rw [huniq, Finset.sum_singleton]
      unfold markovTrailProb
      rw [dite_eq_left (Nat.succ_pos L)]
      congr 1
      refine Finset.prod_bij (fun (t : Fin (L + 1 - 1)) _ => (⟨t.val, by omega⟩ : Fin σ.val))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · have hσL : σ.val < L := by omega
      rcases L with _ | L'
      · omega
      have hL1 : 1 ≤ L' + 1 := Nat.succ_pos L'
      let σ' : Fin (L' + 1) := ⟨σ.val, hσL⟩
      let γ' : Fin (L' + 1) → Orb r Λ := fun t => γ t.castSucc
      have hrew :
          ∑ y ∈ Finset.univ.filter (fun y : Fin (L' + 1 + 1) → Orb r Λ => ∀ t : Fin (L' + 1 + 1), t ≤ σ → y t = γ t),
            markovTrailProb Λ P y =
          ∑ y : Fin (L' + 1 + 1) → Orb r Λ,
            if (∀ t : Fin (L' + 1 + 1), t ≤ σ → y t = γ t) then markovTrailProb Λ P y else 0 := by
        rw [Finset.sum_filter]
      rw [hrew, sum_fin_succ_eq_sum_snoc]
      have hcond : ∀ (y' : Fin (L' + 1) → Orb r Λ) (v : Orb r Λ),
          (∀ t : Fin (L' + 1 + 1), t ≤ σ → Fin.snoc (α := fun _ => Orb r Λ) y' v t = γ t) ↔
          (∀ t : Fin (L' + 1), t ≤ σ' → y' t = γ' t) := by
        intro y' v
        constructor
        · intro h t ht
          have := h t.castSucc (by show t.val ≤ σ.val; exact ht)
          simpa [γ'] using this
        · intro h t ht
          have htL : t.val < L' + 1 := lt_of_le_of_lt (show t.val ≤ σ.val from ht) hσL
          have hsnoc : Fin.snoc (α := fun _ => Orb r Λ) y' v t = y' ⟨t.val, htL⟩ := by
            have hcast : t = (⟨t.val, htL⟩ : Fin (L' + 1)).castSucc := Fin.ext rfl
            calc
              Fin.snoc (α := fun _ => Orb r Λ) y' v t
                  = Fin.snoc (α := fun _ => Orb r Λ) y' v (⟨t.val, htL⟩ : Fin (L' + 1)).castSucc :=
                    congrArg (Fin.snoc (α := fun _ => Orb r Λ) y' v) hcast
              _ = y' ⟨t.val, htL⟩ := by simp [Fin.snoc, show t.val ≤ L' by omega]; rfl
          rw [hsnoc]
          exact h ⟨t.val, htL⟩ (show t.val ≤ σ.val from ht)
      have hinner : ∀ y' : Fin (L' + 1) → Orb r Λ,
          (∑ v : Orb r Λ,
            if (∀ t : Fin (L' + 1 + 1), t ≤ σ → Fin.snoc (α := fun _ => Orb r Λ) y' v t = γ t)
            then markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' v) else 0) =
          if (∀ t : Fin (L' + 1), t ≤ σ' → y' t = γ' t) then markovTrailProb Λ P y' else 0 := by
        intro y'
        by_cases hy' : ∀ t : Fin (L' + 1), t ≤ σ' → y' t = γ' t
        · rw [ite_eq_left hy']
          have hcongr : ∀ v : Orb r Λ,
              (if (∀ t : Fin (L' + 1 + 1), t ≤ σ → Fin.snoc (α := fun _ => Orb r Λ) y' v t = γ t)
               then markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' v) else 0) =
              markovTrailProb Λ P y' * P (y' ⟨L', by omega⟩) v := by
            intro v
            rw [ite_eq_left ((hcond y' v).2 hy'), markovTrailProb_snoc Λ P y' v]
          simp_rw [hcongr, ← Finset.mul_sum]
          rw [quotKernel_row_sum Λ rep hk R, mul_one]
        · rw [ite_eq_right hy']
          have hzero : ∀ v : Orb r Λ,
              (if (∀ t : Fin (L' + 1 + 1), t ≤ σ → Fin.snoc (α := fun _ => Orb r Λ) y' v t = γ t)
               then markovTrailProb Λ P (Fin.snoc (α := fun _ => Orb r Λ) y' v) else 0) = 0 := by
            intro v
            exact ite_eq_right (mt (hcond y' v).1 hy')
          simp_rw [hzero, Finset.sum_const_zero]
      simp_rw [hinner, ← Finset.sum_filter]
      exact ih hL1 σ' γ'

/-- If a deterministic trajectory hits `U` for the first time at step `σ`, then all strictly
earlier states `0, ..., σ - 1` are pairwise distinct. -/
private lemma rhoTrail_prefix_injective_before_first_hit {r k : ℕ}
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (h : Orb r Λ → Fin k) (u₀ : Orb r Λ) (U : Finset (Orb r Λ)) (σ : ℕ)
    (hmin : ∀ t < σ, rhoTrail Λ rep R h u₀ t ∉ U)
    (hhit : rhoTrail Λ rep R h u₀ σ ∈ U) :
    ∀ a b : ℕ, a < σ → b < σ → rhoTrail Λ rep R h u₀ a = rhoTrail Λ rep R h u₀ b → a = b := by
  intro a b ha hb hab
  by_contra hne
  have hlt_cycle : ∀ p q : ℕ, p < q → q < σ →
      rhoTrail Λ rep R h u₀ p = rhoTrail Λ rep R h u₀ q → False := by
    intro p q hpq hqσ heq
    have hmem : ∀ n : ℕ, ∃ t < q, rhoTrail Λ rep R h u₀ (p + n) = rhoTrail Λ rep R h u₀ t := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases hn : n < q - p
        · exact ⟨p + n, by omega, rfl⟩
        · have hsub : n - (q - p) < n := by omega
          rcases ih (n - (q - p)) hsub with ⟨t, htq, ht⟩
          refine ⟨t, htq, ?_⟩
          have hsplit : p + n = q + (n - (q - p)) := by omega
          rw [hsplit]
          dsimp only [rhoTrail] at heq ht ⊢
          rw [Nat.add_comm q _, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply,
            Nat.add_comm _ p]
          exact ht
    rcases hmem (σ - p) with ⟨t, htq, ht⟩
    have hEqσ : p + (σ - p) = σ := by omega
    rw [hEqσ] at ht
    exact hmin t (lt_trans htq hqσ) (ht ▸ hhit)
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact hlt_cycle a b h1 hb hab
  · exact hlt_cycle b a h2 ha hab.symm

/-- Universal first-hit upper bound on `h_{Uᶜ}`: for any fixed `U` and `h_U`, the probability
over `(h_{Uᶜ}, x₀)` that a fresh length-`L` trail hits `U` is at most `L * ∑ u ∈ U, nuBar u`. -/
lemma firstHit_cond_le_nuBar {r k L : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (U : Finset (Orb r Λ)) (hU : {u : Orb r Λ // u ∈ U} → Fin k) :
    let P := quotKernel Λ rep R
    unifProb (fun p : ({u : Orb r Λ // u ∉ U} → Fin k) × ZMod r =>
        ∃ t : Fin L, rhoTrail Λ rep R (stitchHash U hU p.1) (orbMk Λ p.2) t.val ∈ U) ≤
      (L : ℝ) * ∑ u ∈ U, nuBar Λ P L u := by
  intro P
  let HUc := {u : Orb r Λ // u ∉ U} → Fin k
  let Key := Fin L × (Fin L → Orb r Λ)
  let isValid : Key → Prop := fun κ =>
    (∀ t : Fin L, t < κ.1 → κ.2 t ∉ U) ∧
    (∀ a b : Fin L, a < κ.1 → b < κ.1 → κ.2 a = κ.2 b → a = b) ∧
    κ.2 κ.1 ∈ U ∧
    (∀ t : Fin L, κ.1 < t → κ.2 t = κ.2 κ.1)
  let Kvalid : Finset Key := Finset.univ.filter isValid
  let Match : Key → HUc × ZMod r → Prop := fun κ p =>
    ∀ t : Fin L, t ≤ κ.1 → rhoTrail Λ rep R (stitchHash U hU p.1) (orbMk Λ p.2) t.val = κ.2 t
  let Ext : Key → Finset (Fin L → Orb r Λ) := fun κ =>
    Finset.univ.filter (fun y : Fin L → Orb r Λ => ∀ t : Fin L, t ≤ κ.1 → y t = κ.2 t)
  have hMatch_eq : ∀ κ ∈ Kvalid,
      unifProb (Match κ) = ∑ y ∈ Ext κ, markovTrailProb Λ P y := by
    intro ⟨σ, γ⟩ hκ
    have hv : isValid (σ, γ) := (Finset.mem_filter.1 hκ).2
    rcases hv with ⟨hnotU, hinj, _, _⟩
    rw [sum_markovTrailProb_prefix Λ rep R hk hL σ γ]
    let W : Finset (Orb r Λ) := (Finset.univ.filter (fun s : Fin L => s < σ)).image γ
    have hUW : Disjoint U W := by
      rw [Finset.disjoint_right]
      intro u huW
      rcases Finset.mem_image.1 huW with ⟨s, hs, rfl⟩
      exact hnotU s (Finset.mem_filter.1 hs).2
    let A : Orb r Λ → Finset (Fin k) := fun u =>
      Finset.univ.filter (fun j : Fin k =>
        ∀ (s : Fin L) (hs : s < σ), γ s = u →
          orbMk Λ (rep u + R j) = γ ⟨s.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hs) σ.2⟩)
    have hMatch_split :
        unifProb (Match (σ, γ)) =
        unifProb (fun p : HUc × ZMod r =>
          (∀ u : {u : Orb r Λ // u ∉ U}, u.1 ∈ W → p.1 u ∈ A u.1) ∧
            orbMk Λ p.2 = γ ⟨0, by omega⟩) := by
      refine unifProb_congr fun ⟨hUc, x₀⟩ => ?_
      constructor
      · intro hm
        refine ⟨?_, ?_⟩
        · intro ⟨u, huNotU⟩ huW
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          intro s hs hγs
          have h1 : rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) s.val = γ s :=
            hm s (le_of_lt hs)
          have hs1_lt : s.val + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt (show s.val < σ.val from hs)) σ.2
          have h2 : rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) (s.val + 1) = γ ⟨s.val + 1, hs1_lt⟩ :=
            hm ⟨s.val + 1, hs1_lt⟩ (show s.val + 1 ≤ σ.val by exact Nat.succ_le_of_lt hs)
          rw [rhoTrail_step, h1, hγs] at h2
          simpa [stitchHash, huNotU] using h2
        · exact hm ⟨0, by omega⟩ (Nat.zero_le _)
      · rintro ⟨hmem, hx0⟩ t ht
        induction hn : t.val generalizing t with
        | zero =>
          have ht0 : t = ⟨0, by omega⟩ := Fin.ext hn
          rw [ht0]; simpa [rhoTrail] using hx0
        | succ n ih =>
          have hn_lt : n < σ.val := by
            have : t.val ≤ σ.val := ht
            omega
          let s : Fin L := ⟨n, lt_trans hn_lt σ.2⟩
          have hs_lt : s < σ := hn_lt
          have hprev : rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) n = γ s :=
            ih s (le_of_lt hs_lt) rfl
          have hnotU_s : γ s ∉ U := hnotU s hs_lt
          have hmem_W : γ s ∈ W := Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_lt⟩, rfl⟩
          have hA_s := hmem ⟨γ s, hnotU_s⟩ hmem_W
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA_s
          have hstep := hA_s s hs_lt rfl
          have htr : rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) (n + 1) =
              orbMk Λ (rep (γ s) + R (hUc ⟨γ s, hnotU_s⟩)) := by
            rw [rhoTrail_step, hprev]
            simp [stitchHash, hnotU_s]
          have ht_eq : (⟨n + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hn_lt) σ.2⟩ : Fin L) = t := Fin.ext hn.symm
          rw [htr, hstep, ht_eq]
    rw [hMatch_split,
      unifProb_prod_and_indep (fun hUc : HUc => ∀ u : {u : Orb r Λ // u ∉ U}, u.1 ∈ W → hUc u ∈ A u.1)
        (fun x₀ : ZMod r => orbMk Λ x₀ = γ ⟨0, by omega⟩)]
    dsimp only [HUc]
    rw [unifProb_subhash_mem_sets hk U W hUW A]
    have hmu : unifProb (fun x₀ : ZMod r => orbMk Λ x₀ = γ ⟨0, by omega⟩) =
        muOrb Λ (γ ⟨0, by omega⟩) := by
      rw [unifProb_eq_div]; unfold muOrb; rw [ZMod.card]
    rw [hmu, mul_comm]
    congr 1
    refine (Finset.prod_bij (fun (s : Fin σ.val) _ => γ ⟨s.val, lt_trans s.2 σ.2⟩) ?_ ?_ ?_ ?_).symm
    · intro s _
      exact Finset.mem_image.2 ⟨⟨s.val, lt_trans s.2 σ.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩, rfl⟩
    · intro s₁ _ s₂ _ hEq
      have hfin := hinj ⟨s₁.val, lt_trans s₁.2 σ.2⟩ ⟨s₂.val, lt_trans s₂.2 σ.2⟩ s₁.2 s₂.2 hEq
      exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hfin)
    · intro u huW
      rcases Finset.mem_image.1 huW with ⟨s, hs, rfl⟩
      exact ⟨⟨s.val, (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _, rfl⟩
    · intro s _
      unfold quotKernel
      congr 3
      ext j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj s' hs' hγ'
        have hfin := hinj s' ⟨s.val, lt_trans s.2 σ.2⟩ hs' s.2 hγ'
        have hv : s'.val = s.val := congrArg (Fin.val : Fin L → ℕ) hfin
        have heq_next : (⟨s'.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hs') σ.2⟩ : Fin L) =
            ⟨s.val + 1, by omega⟩ := Fin.ext (congrArg Nat.succ hv)
        rw [heq_next]
        exact hj
      · intro hj
        exact hj ⟨s.val, lt_trans s.2 σ.2⟩ s.2 rfl
  have hcover_p :
      Finset.univ.filter (fun p : HUc × ZMod r =>
        ∃ t : Fin L, rhoTrail Λ rep R (stitchHash U hU p.1) (orbMk Λ p.2) t.val ∈ U) ⊆
      Kvalid.biUnion (fun κ => Finset.univ.filter (Match κ)) := by
    intro ⟨hUc, x₀⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let hits : Finset (Fin L) :=
      Finset.univ.filter (fun t : Fin L => rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) t.val ∈ U)
    have hne : hits.Nonempty := by
      rcases hp with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
    let σ : Fin L := hits.min' hne
    have hσ_hit : rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) σ.val ∈ U :=
      (Finset.mem_filter.1 (Finset.min'_mem hits hne)).2
    have hσ_min : ∀ t : Fin L, t < σ →
        rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) t.val ∉ U := by
      intro t ht hmem
      have hle : σ ≤ t := Finset.min'_le hits t (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
      exact not_lt_of_ge hle ht
    let γ : Fin L → Orb r Λ := fun t =>
      if t ≤ σ then rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) t.val
      else rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) σ.val
    refine Finset.mem_biUnion.2 ⟨(σ, γ), ?_, ?_⟩
    · simp only [Kvalid, Finset.mem_filter, Finset.mem_univ, true_and, isValid]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht; simp [γ, le_of_lt ht, hσ_min t ht]
      · intro a b ha hb hEq
        simp only [γ, ite_eq_left (le_of_lt ha), ite_eq_left (le_of_lt hb)] at hEq
        have hmin_nat : ∀ t < σ.val, rhoTrail Λ rep R (stitchHash U hU hUc) (orbMk Λ x₀) t ∉ U :=
          fun t ht => hσ_min ⟨t, lt_trans ht σ.2⟩ ht
        exact Fin.ext (rhoTrail_prefix_injective_before_first_hit Λ rep R (stitchHash U hU hUc)
          (orbMk Λ x₀) U σ.val hmin_nat hσ_hit a.val b.val ha hb hEq)
      · simp [γ, hσ_hit]
      · intro t ht; simp [γ, not_le.2 ht]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Match]
      intro t ht; simp [γ, ht]
  have hExt_disj : Set.PairwiseDisjoint (Kvalid : Set Key) Ext := by
    intro κ₁ hκ₁ κ₂ hκ₂ hne
    change Disjoint (Ext κ₁) (Ext κ₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hv₁ := (Finset.mem_filter.1 hκ₁).2
    have hv₂ := (Finset.mem_filter.1 hκ₂).2
    have hm₁ := (Finset.mem_filter.1 hy₁).2
    have hm₂ := (Finset.mem_filter.1 hy₂).2
    have hσ : κ₁.1 = κ₂.1 := by
      rcases lt_trichotomy κ₁.1 κ₂.1 with hlt | heq | hgt
      · exfalso
        have h1 : y κ₁.1 = κ₁.2 κ₁.1 := hm₁ κ₁.1 le_rfl
        have h2 : y κ₁.1 = κ₂.2 κ₁.1 := hm₂ κ₁.1 (le_of_lt hlt)
        exact hv₂.1 κ₁.1 hlt (h2 ▸ h1.symm ▸ hv₁.2.2.1)
      · exact heq
      · exfalso
        have h1 : y κ₂.1 = κ₂.2 κ₂.1 := hm₂ κ₂.1 le_rfl
        have h2 : y κ₂.1 = κ₁.2 κ₂.1 := hm₁ κ₂.1 (le_of_lt hgt)
        exact hv₁.1 κ₂.1 hgt (h2 ▸ h1.symm ▸ hv₂.2.2.1)
    have hγ : κ₁.2 = κ₂.2 := by
      funext t
      by_cases ht : t ≤ κ₁.1
      · rw [← hm₁ t ht, hm₂ t (hσ ▸ ht)]
      · have hgt : κ₁.1 < t := not_le.1 ht
        rw [hv₁.2.2.2 t hgt, hv₂.2.2.2 t (hσ ▸ hgt), ← hm₁ κ₁.1 le_rfl, hσ, hm₂ κ₂.1 le_rfl]
    exact hne (Prod.ext hσ hγ)
  have hExt_sub : Kvalid.biUnion Ext ⊆
      Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, y t ∈ U) := by
    intro y hy
    rcases Finset.mem_biUnion.1 hy with ⟨κ, hκ, hyκ⟩
    have hv := (Finset.mem_filter.1 hκ).2
    have hm := (Finset.mem_filter.1 hyκ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨κ.1, ?_⟩⟩
    rw [hm κ.1 le_rfl]
    exact hv.2.2.1
  have h1 :
      unifProb (fun p : HUc × ZMod r =>
        ∃ t : Fin L, rhoTrail Λ rep R (stitchHash U hU p.1) (orbMk Λ p.2) t.val ∈ U) ≤
      ∑ κ ∈ Kvalid, unifProb (Match κ) := by
    rw [unifProb_eq_div]
    simp_rw [unifProb_eq_div (Match _)]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_le_card hcover_p).trans Finset.card_biUnion_le
  have h2 :
      ∑ κ ∈ Kvalid, unifProb (Match κ) ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, y t ∈ U),
          markovTrailProb Λ P y := by
    calc
      ∑ κ ∈ Kvalid, unifProb (Match κ)
          = ∑ κ ∈ Kvalid, ∑ y ∈ Ext κ, markovTrailProb Λ P y :=
            Finset.sum_congr rfl hMatch_eq
      _ = ∑ y ∈ Kvalid.biUnion Ext, markovTrailProb Λ P y :=
            (Finset.sum_biUnion hExt_disj).symm
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, y t ∈ U),
            markovTrailProb Λ P y :=
            Finset.sum_le_sum_of_subset_of_nonneg hExt_sub fun y _ _ =>
              markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y
  have h3 :
      ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, y t ∈ U),
        markovTrailProb Λ P y ≤
      (L : ℝ) * ∑ u ∈ U, nuBar Λ P L u := by
    have hpt : ∀ y : Fin L → Orb r Λ,
        (if (∃ t : Fin L, y t ∈ U) then markovTrailProb Λ P y else 0) ≤
          ∑ t : Fin L, ∑ u ∈ U, if y t = u then markovTrailProb Λ P y else 0 := by
      intro y
      have hnn : 0 ≤ markovTrailProb Λ P y :=
        markovTrailProb_nonneg Λ (fun u v => quotKernel_nonneg Λ rep R u v) y
      by_cases hy : ∃ t : Fin L, y t ∈ U
      · rw [ite_eq_left hy]
        rcases hy with ⟨t₀, ht₀⟩
        calc
          markovTrailProb Λ P y
              = (if y t₀ = y t₀ then markovTrailProb Λ P y else 0) := by simp
          _ ≤ ∑ u ∈ U, if y t₀ = u then markovTrailProb Λ P y else 0 :=
                Finset.single_le_sum (f := fun u => if y t₀ = u then markovTrailProb Λ P y else 0)
                  (fun u _ => by split_ifs <;> linarith) ht₀
          _ ≤ ∑ t : Fin L, ∑ u ∈ U, if y t = u then markovTrailProb Λ P y else 0 :=
                Finset.single_le_sum (f := fun t => ∑ u ∈ U, if y t = u then markovTrailProb Λ P y else 0)
                  (fun t _ => Finset.sum_nonneg fun u _ => by split_ifs <;> linarith) (Finset.mem_univ t₀)
      · rw [ite_eq_right hy]
        exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => by split_ifs <;> linarith
    have hsum_le :
        ∑ y ∈ Finset.univ.filter (fun y : Fin L → Orb r Λ => ∃ t : Fin L, y t ∈ U),
          markovTrailProb Λ P y ≤
        ∑ t : Fin L, ∑ u ∈ U, ∑ y : Fin L → Orb r Λ,
          if y t = u then markovTrailProb Λ P y else 0 := by
      rw [Finset.sum_filter]
      calc
        ∑ y : Fin L → Orb r Λ, (if (∃ t : Fin L, y t ∈ U) then markovTrailProb Λ P y else 0)
            ≤ ∑ y : Fin L → Orb r Λ, ∑ t : Fin L, ∑ u ∈ U,
                if y t = u then markovTrailProb Λ P y else 0 :=
              Finset.sum_le_sum fun y _ => hpt y
        _ = ∑ t : Fin L, ∑ y : Fin L → Orb r Λ, ∑ u ∈ U,
                if y t = u then markovTrailProb Λ P y else 0 := Finset.sum_comm
        _ = ∑ t : Fin L, ∑ u ∈ U, ∑ y : Fin L → Orb r Λ,
                if y t = u then markovTrailProb Λ P y else 0 := by
              refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
    have heval :
        ∑ t : Fin L, ∑ u ∈ U, ∑ y : Fin L → Orb r Λ,
          (if y t = u then markovTrailProb Λ P y else 0) =
        (L : ℝ) * ∑ u ∈ U, nuBar Λ P L u := by
      have htime : ∀ (t : Fin L) (u : Orb r Λ),
          (∑ y : Fin L → Orb r Λ, if y t = u then markovTrailProb Λ P y else 0) =
            (P ^ t.val).vecMul (muOrb Λ) u :=
        fun t u => sum_markovTrailProb_one_time Λ (fun w => quotKernel_row_sum Λ rep hk R w) t u
      simp_rw [htime]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold nuBar
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hL_ne]
    exact hsum_le.trans_eq heval
  exact (h1.trans h2).trans h3

/-! ### Part 4: Truncated Transcripts & Lemma 4.6 -/

/-- Stopping time `τ_heavy ∈ Fin (L + 1)` at which trail `(h, x₀)` first enters `S_heavy(B)`. -/
def truncStop {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : ZMod r) : Fin (L + 1) :=
  let P := quotKernel Λ rep R
  let bad := Finset.univ.filter (fun t : Fin L =>
    B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) t.val) <
      nuBar Λ P L (rhoTrail Λ rep R h (orbMk Λ x₀) t.val))
  if hb : bad.Nonempty then ⟨(bad.min' hb).val, by omega⟩ else Fin.last L

/-- Non-dependent encoding of the `B`-truncated transcript of length `≤ L`. -/
def truncKey {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : ZMod r) :
    Fin (L + 1) × (Fin L → Orb r Λ) :=
  let ℓ := truncStop Λ rep R L B h x₀
  (ℓ, fun t => if t.val < ℓ.val then rhoTrail Λ rep R h (orbMk Λ x₀) t.val else orbMk Λ 0)

/-- Visited orbit set `Ṽ(τ)` recorded in a truncated transcript `τ`. -/
def truncVset {r L : ℕ} (Λ : Subgroup (ZMod r)ˣ) (τ : Fin (L + 1) × (Fin L → Orb r Λ)) :
    Finset (Orb r Λ) :=
  (Finset.univ.filter (fun t : Fin L => t.val < τ.1.val)).image τ.2

lemma truncVset_card_le {r L : ℕ} (Λ : Subgroup (ZMod r)ˣ) (τ : Fin (L + 1) × (Fin L → Orb r Λ)) :
    (truncVset Λ τ).card ≤ L := by
  calc
    (truncVset Λ τ).card ≤ (Finset.univ.filter (fun t : Fin L => t.val < τ.1.val)).card :=
      Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
    _ = L := by simp

lemma truncStop_lt_iff {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : ZMod r) (t : Fin L) :
    t.val < (truncStop Λ rep R L B h x₀).val ↔
      ∀ s : Fin L, s ≤ t →
        nuBar Λ (quotKernel Λ rep R) L (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) ≤
          B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) := by
  unfold truncStop
  dsimp only
  split_ifs with hb
  · dsimp only
    constructor
    · intro ht s hst
      by_contra hlt
      push Not at hlt
      have hs_bad : s ∈ Finset.univ.filter (fun s : Fin L =>
          B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) <
            nuBar Λ (quotKernel Λ rep R) L (rhoTrail Λ rep R h (orbMk Λ x₀) s.val)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      have hle : (Finset.min' _ hb).val ≤ s.val := Finset.min'_le _ s hs_bad
      have h2 : s.val ≤ t.val := hst
      omega
    · intro hall
      have hmin_heavy : B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) (Finset.min' _ hb).val) <
          nuBar Λ (quotKernel Λ rep R) L (rhoTrail Λ rep R h (orbMk Λ x₀) (Finset.min' _ hb).val) :=
        (Finset.mem_filter.1 (Finset.min'_mem _ hb)).2
      by_contra hnot
      have hle : Finset.min' _ hb ≤ t := show (Finset.min' _ hb).val ≤ t.val by omega
      linarith [hall (Finset.min' _ hb) hle]
  · simp only [Fin.val_last, t.2, true_iff]
    intro s _
    by_contra hlt
    push Not at hlt
    exact hb ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩

lemma truncStop_eq_last_iff {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : ZMod r) :
    (truncStop Λ rep R L B h x₀).val = L ↔
      ∀ s : Fin L,
        nuBar Λ (quotKernel Λ rep R) L (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) ≤
          B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) := by
  constructor
  · intro hlast s
    have hlt : s.val < (truncStop Λ rep R L B h x₀).val := by rw [hlast]; exact s.2
    exact (truncStop_lt_iff Λ rep R L B h x₀ s).1 hlt s le_rfl
  · intro hall
    unfold truncStop
    dsimp only
    set bad := Finset.univ.filter (fun s : Fin L =>
      B * muOrb Λ (rhoTrail Λ rep R h (orbMk Λ x₀) s.val) <
        nuBar Λ (quotKernel Λ rep R) L (rhoTrail Λ rep R h (orbMk Λ x₀) s.val))
    have hno : ¬ bad.Nonempty := by
      rintro ⟨s, hs⟩
      have hheavy := (Finset.mem_filter.1 hs).2
      linarith [hall s]
    rw [dite_eq_right hno]
    simp

lemma truncVset_good {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (L : ℕ) (B : ℝ) (h : Orb r Λ → Fin k) (x₀ : ZMod r)
    {u : Orb r Λ} (hu : u ∈ truncVset Λ (truncKey Λ rep R L B h x₀)) :
    nuBar Λ (quotKernel Λ rep R) L u ≤ B * muOrb Λ u := by
  rcases Finset.mem_image.1 hu with ⟨t, ht, rfl⟩
  have htlt : t.val < (truncStop Λ rep R L B h x₀).val := (Finset.mem_filter.1 ht).2
  dsimp only [truncKey]
  rw [ite_eq_left htlt]
  exact (truncStop_lt_iff Λ rep R L B h x₀ t).1 htlt t le_rfl

/-- **Lemma 4.6(1).** The event `truncKey ... h x₀ = τ` depends exclusively on `x₀` and `h|_{Ṽ(τ)}`. -/
lemma truncKey_depends_on_Vset {r k : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (L : ℕ) (B : ℝ)
    (τ : Fin (L + 1) × (Fin L → Orb r Λ)) (x₀ : ZMod r)
    (h₁ h₂ : Orb r Λ → Fin k) (hagree : ∀ u ∈ truncVset Λ τ, h₁ u = h₂ u) :
    truncKey Λ rep R L B h₁ x₀ = τ ↔ truncKey Λ rep R L B h₂ x₀ = τ := by
  have hdir : ∀ (fa fb : Orb r Λ → Fin k),
      (∀ u ∈ truncVset Λ τ, fa u = fb u) →
      truncKey Λ rep R L B fa x₀ = τ → truncKey Λ rep R L B fb x₀ = τ := by
    intro fa fb hag hkey
    have hℓ : truncStop Λ rep R L B fa x₀ = τ.1 := congrArg Prod.fst hkey
    have hγ : (fun t : Fin L =>
        if t.val < (truncStop Λ rep R L B fa x₀).val then rhoTrail Λ rep R fa (orbMk Λ x₀) t.val
        else orbMk Λ 0) = τ.2 := congrArg Prod.snd hkey
    have htrail_eq : ∀ n : ℕ, n ≤ τ.1.val →
        rhoTrail Λ rep R fa (orbMk Λ x₀) n = rhoTrail Λ rep R fb (orbMk Λ x₀) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn_lt : n < τ.1.val := by omega
        have hn_L : n < L := lt_of_lt_of_le hn_lt (Nat.le_of_lt_succ τ.1.2)
        have hprev := ih (le_of_lt hn_lt)
        have hmemV : rhoTrail Λ rep R fa (orbMk Λ x₀) n ∈ truncVset Λ τ := by
          refine Finset.mem_image.2 ⟨⟨n, hn_L⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn_lt⟩, ?_⟩
          have hval := congrFun hγ ⟨n, hn_L⟩
          rw [hℓ] at hval
          simpa [hn_lt] using hval.symm
        rw [rhoTrail_step, rhoTrail_step, ← hprev, hag _ hmemV]
    have hstop_fb : truncStop Λ rep R L B fb x₀ = τ.1 := by
      set P := quotKernel Λ rep R
      by_cases hfull : τ.1.val = L
      · have hall_fa : ∀ s : Fin L,
            nuBar Λ P L (rhoTrail Λ rep R fa (orbMk Λ x₀) s.val) ≤
              B * muOrb Λ (rhoTrail Λ rep R fa (orbMk Λ x₀) s.val) :=
          (truncStop_eq_last_iff Λ rep R L B fa x₀).1 (hℓ.symm ▸ hfull)
        have hall_fb : ∀ s : Fin L,
            nuBar Λ P L (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val) ≤
              B * muOrb Λ (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val) := by
          intro s
          rw [← htrail_eq s.val (by omega)]
          exact hall_fa s
        have hval := (truncStop_eq_last_iff Λ rep R L B fb x₀).2 hall_fb
        exact Fin.ext (hval.trans hfull.symm)
      · have hτ_lt : τ.1.val < L := by have := τ.1.2; omega
        let t_hit : Fin L := ⟨τ.1.val, hτ_lt⟩
        have ht_hit_val : t_hit.val = τ.1.val := rfl
        have hgood_before : ∀ s : Fin L, s < t_hit →
            nuBar Λ P L (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val) ≤
              B * muOrb Λ (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val) := by
          intro s hs
          have hs_lt : s.val < (truncStop Λ rep R L B fa x₀).val := by rw [hℓ]; exact hs
          rw [← htrail_eq s.val (le_of_lt (show s.val < τ.1.val from hs))]
          exact (truncStop_lt_iff Λ rep R L B fa x₀ s).1 hs_lt s le_rfl
        have hheavy_at : B * muOrb Λ (rhoTrail Λ rep R fb (orbMk Λ x₀) t_hit.val) <
            nuBar Λ P L (rhoTrail Λ rep R fb (orbMk Λ x₀) t_hit.val) := by
          rw [← htrail_eq t_hit.val le_rfl]
          have hnot_lt : ¬ t_hit.val < (truncStop Λ rep R L B fa x₀).val := by rw [hℓ, ht_hit_val]; omega
          have hnot_all := mt (truncStop_lt_iff Λ rep R L B fa x₀ t_hit).2 hnot_lt
          push Not at hnot_all
          rcases hnot_all with ⟨s, hst, hs_heavy⟩
          by_cases hseq : s = t_hit
          · subst hseq; exact hs_heavy
          · exfalso
            have hs_le : s.val ≤ t_hit.val := hst
            have hs_ne : s.val ≠ t_hit.val := fun h => hseq (Fin.ext h)
            have hslt : s.val < (truncStop Λ rep R L B fa x₀).val := by rw [hℓ]; omega
            linarith [(truncStop_lt_iff Λ rep R L B fa x₀ s).1 hslt s le_rfl]
        unfold truncStop
        dsimp only
        set bad_fb := Finset.univ.filter (fun s : Fin L =>
          B * muOrb Λ (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val) <
            nuBar Λ P L (rhoTrail Λ rep R fb (orbMk Λ x₀) s.val))
        have hne_fb : bad_fb.Nonempty := ⟨t_hit, Finset.mem_filter.2 ⟨Finset.mem_univ _, hheavy_at⟩⟩
        rw [dite_eq_left hne_fb]
        apply Fin.ext
        dsimp only
        have hle1 : (bad_fb.min' hne_fb).val ≤ t_hit.val :=
          Finset.min'_le bad_fb t_hit (Finset.mem_filter.2 ⟨Finset.mem_univ _, hheavy_at⟩)
        have hle2 : t_hit.val ≤ (bad_fb.min' hne_fb).val := by
          by_contra hlt
          have hmin_lt : bad_fb.min' hne_fb < t_hit := by show (bad_fb.min' hne_fb).val < t_hit.val; omega
          have hmin_heavy := (Finset.mem_filter.1 (Finset.min'_mem bad_fb hne_fb)).2
          linarith [hgood_before (bad_fb.min' hne_fb) hmin_lt]
        exact (le_antisymm hle1 hle2).trans ht_hit_val
    refine Prod.ext hstop_fb ?_
    dsimp only [truncKey]
    rw [← hγ, hstop_fb, hℓ]
    funext t
    by_cases ht : t.val < τ.1.val
    · rw [ite_eq_left ht, ite_eq_left ht, ← htrail_eq t.val (le_of_lt ht)]
    · rw [ite_eq_right ht, ite_eq_right ht]
  exact ⟨hdir h₁ h₂ hagree, hdir h₂ h₁ (fun u hu => (hagree u hu).symm)⟩

/-- Helper for Lemma 4.6(2): single fixed prefix tuple `τs` conditional hitting bound. -/
private lemma cond_hitting_fixed_prefix {r m k L j : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (B : ℝ) (hB : 0 ≤ B)
    (τs : Fin j → Fin (L + 1) × (Fin L → Orb r Λ))
    (hgood : ∀ i : Fin j, ∀ u ∈ truncVset Λ (τs i),
      nuBar Λ (quotKernel Λ rep R) L u ≤ B * muOrb Λ u) :
    let U : Finset (Orb r Λ) := Finset.univ.biUnion (fun i : Fin j => truncVset Λ (τs i))
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
        (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = τs ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩ U).Nonempty) ≤
      (j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) *
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin j → ZMod r) =>
          (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i)) = τs) := by
  intro U
  set P := quotKernel Λ rep R
  have hU_card : (U.card : ℝ) ≤ (j : ℝ) * (L : ℝ) := by
    have h1 : U.card ≤ ∑ i : Fin j, (truncVset Λ (τs i)).card := Finset.card_biUnion_le
    have h2 : ∑ i : Fin j, (truncVset Λ (τs i)).card ≤ ∑ _i : Fin j, L :=
      Finset.sum_le_sum fun i _ => truncVset_card_le Λ (τs i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact_mod_cast h1.trans h2
  have hU_good : ∀ u ∈ U, nuBar Λ P L u ≤ B * (m : ℝ) / (r : ℝ) := by
    intro u hu
    rcases Finset.mem_biUnion.1 hu with ⟨i, _, hui⟩
    have h1 := hgood i u hui
    have h2 : muOrb Λ u ≤ (m : ℝ) / (r : ℝ) := by rw [← hm]; exact muOrb_le Λ u
    calc
      nuBar Λ P L u ≤ B * muOrb Λ u := h1
      _ ≤ B * ((m : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_left h2 hB
      _ = B * (m : ℝ) / (r : ℝ) := by ring
  have hnu_le : (L : ℝ) * ∑ u ∈ U, nuBar Λ P L u ≤
      (j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) := by
    have hsum : ∑ u ∈ U, nuBar Λ P L u ≤ (U.card : ℝ) * (B * (m : ℝ) / (r : ℝ)) := by
      calc
        ∑ u ∈ U, nuBar Λ P L u ≤ ∑ _u ∈ U, (B * (m : ℝ) / (r : ℝ)) := Finset.sum_le_sum hU_good
        _ = (U.card : ℝ) * (B * (m : ℝ) / (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBmr_nn : 0 ≤ B * (m : ℝ) / (r : ℝ) := by positivity
    calc
      (L : ℝ) * ∑ u ∈ U, nuBar Λ P L u
          ≤ (L : ℝ) * ((U.card : ℝ) * (B * (m : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L)
      _ ≤ (L : ℝ) * (((j : ℝ) * (L : ℝ)) * (B * (m : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU_card hBmr_nn) (Nat.cast_nonneg L)
      _ = (j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) := by ring
  have hmono :
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
        (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = τs ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩ U).Nonempty) ≤
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
        (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = τs ∧
        ∃ t : Fin L, rhoTrail Λ rep R p.1 (orbMk Λ (p.2 (Fin.last j))) t.val ∈ U) := by
    refine unifProb_mono fun p ⟨heq, ⟨u, hu⟩⟩ => ⟨heq, ?_⟩
    rcases Finset.mem_inter.1 hu with ⟨huV, huU⟩
    rcases Finset.mem_image.1 huV with ⟨t, ht, htu⟩
    have htlt : t.val < (truncStop Λ rep R L B p.1 (p.2 (Fin.last j))).val :=
      (Finset.mem_filter.1 ht).2
    dsimp only [truncKey] at htu
    rw [ite_eq_left htlt] at htu
    exact ⟨t, htu ▸ huU⟩
  refine hmono.trans ?_
  let Pτ : (Orb r Λ → Fin k) → (Fin j → ZMod r) → Prop :=
    fun h xp => (fun i : Fin j => truncKey Λ rep R L B h (xp i)) = τs
  let QU : (Orb r Λ → Fin k) → ZMod r → Prop :=
    fun h xn => ∃ t : Fin L, rhoTrail Λ rep R h (orbMk Λ xn) t.val ∈ U
  have hdep : ∀ (xp : Fin j → ZMod r) (h₁ h₂ : Orb r Λ → Fin k),
      (∀ u ∈ U, h₁ u = h₂ u) → (Pτ h₁ xp ↔ Pτ h₂ xp) := by
    intro xp h₁ h₂ hag
    constructor
    · intro h1; funext i
      exact (truncKey_depends_on_Vset Λ rep R L B (τs i) (xp i) h₁ h₂
        (fun u hu => hag u (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hu⟩))).1 (congrFun h1 i)
    · intro h2; funext i
      exact (truncKey_depends_on_Vset Λ rep R L B (τs i) (xp i) h₁ h₂
        (fun u hu => hag u (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hu⟩))).2 (congrFun h2 i)
  have hQb : ∀ hU : {u : Orb r Λ // u ∈ U} → Fin k,
      unifProb (fun p : ({u : Orb r Λ // u ∉ U} → Fin k) × ZMod r => QU (stitchHash U hU p.1) p.2) ≤
        (j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) := fun hU =>
    (firstHit_cond_le_nuBar Λ rep R hk hL U hU).trans hnu_le
  exact unifProb_cond_append_le hk U Pτ hdep QU
    ((j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ))) (by positivity) hQb

/-- **Lemma 4.6(2).** Universal conditional hitting bound: appending a fresh trail `j + 1` to
any event `Q` on the first `j` truncated transcripts multiplies the probability by at most
`j * B * m * L^2 / r`. -/
lemma universal_cond_hitting_bound {r m k L j : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (B : ℝ) (hB : 0 ≤ B)
    (Q : (Fin j → Fin (L + 1) × (Fin L → Orb r Λ)) → Prop) :
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
        Q (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
          Finset.univ.biUnion (fun i : Fin j =>
            truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) ≤
      (j : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) *
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin j → ZMod r) =>
          Q (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i))) := by
  set P := quotKernel Λ rep R
  let TK := Fin (L + 1) × (Fin L → Orb r Λ)
  let Realiz : (Fin j → TK) → Prop := fun τs =>
    Q τs ∧ ∀ i : Fin j, ∀ u ∈ truncVset Λ (τs i), nuBar Λ P L u ≤ B * muOrb Λ u
  have hsplit_lhs :
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
        Q (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
          Finset.univ.biUnion (fun i : Fin j =>
            truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) =
      ∑ τs ∈ Finset.univ.filter Realiz,
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = τs ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
            Finset.univ.biUnion (fun i : Fin j => truncVset Λ (τs i))).Nonempty) := by
    have hcongr :
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          Q (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
            Finset.univ.biUnion (fun i : Fin j =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) =
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          Realiz (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
            Finset.univ.biUnion (fun i : Fin j =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
      refine unifProb_congr fun p => ?_
      constructor
      · rintro ⟨hQ, hne⟩
        exact ⟨⟨hQ, fun i u hu => truncVset_good Λ rep R L B p.1 (p.2 i.castSucc) hu⟩, hne⟩
      · rintro ⟨⟨hQ, _⟩, hne⟩; exact ⟨hQ, hne⟩
    rw [hcongr, unifProb_eq_div]
    simp_rw [unifProb_eq_div (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
      (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = _ ∧ _)]
    rw [← Finset.sum_div]
    congr 1
    have hnat :
        (Finset.univ.filter (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          Realiz (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
            Finset.univ.biUnion (fun i : Fin j =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty)).card =
        ∑ τs ∈ Finset.univ.filter Realiz,
          (Finset.univ.filter (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
            (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) = τs ∧
            (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
              Finset.univ.biUnion (fun i : Fin j => truncVset Λ (τs i))).Nonempty)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc))
        (s := Finset.univ.filter (fun p : (Orb r Λ → Fin k) × (Fin (j + 1) → ZMod r) =>
          Realiz (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last j))) ∩
            Finset.univ.biUnion (fun i : Fin j =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty))
        (t := Finset.univ.filter Realiz)
        (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun τs hτs => ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hne⟩, heq⟩
        refine ⟨heq, ?_⟩
        have hbi : (Finset.univ.biUnion fun i : Fin j => truncVset Λ (τs i)) =
            Finset.univ.biUnion fun i : Fin j => truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)) := by
          refine Finset.biUnion_congr rfl fun i _ => congrArg (truncVset Λ) (congrFun heq.symm i)
        rwa [hbi]
      · rintro ⟨heq, hne⟩
        refine ⟨⟨heq.symm ▸ (Finset.mem_filter.1 hτs).2, ?_⟩, heq⟩
        have hbi : (Finset.univ.biUnion fun i : Fin j => truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc))) =
            Finset.univ.biUnion fun i : Fin j => truncVset Λ (τs i) := by
          refine Finset.biUnion_congr rfl fun i _ => congrArg (truncVset Λ) (congrFun heq i)
        rwa [hbi]
    exact_mod_cast hnat
  have hrhs_split :
      ∑ τs ∈ Finset.univ.filter Realiz,
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin j → ZMod r) =>
          (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i)) = τs) =
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin j → ZMod r) =>
        Q (fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i))) := by
    rw [← unifProb_sum_fiber
      (f := fun p : (Orb r Λ → Fin k) × (Fin j → ZMod r) =>
        fun i : Fin j => truncKey Λ rep R L B p.1 (p.2 i)) Realiz]
    refine unifProb_congr fun p => ?_
    constructor
    · intro hr; exact hr.1
    · intro hQ; exact ⟨hQ, fun i u hu => truncVset_good Λ rep R L B p.1 (p.2 i) hu⟩
  rw [hsplit_lhs, ← hrhs_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun τs hτs => ?_
  exact cond_hitting_fixed_prefix Λ hm rep R hk hL B hB τs (Finset.mem_filter.1 hτs).2.2

/-! ### Part 5: Bounds on `p_3`, `p_4^disj`, and `p_4^cross` -/

/-- Shared-trail triple bound `p_3 ≤ 2 (B m L^2 / r)^2`. -/
theorem p3_triple_bound {r m k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (B : ℝ) (hB : 0 ≤ B) :
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 0)) ∩
          truncVset Λ (truncKey Λ rep R L B p.1 (p.2 1))).Nonempty ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 0)) ∩
          truncVset Λ (truncKey Λ rep R L B p.1 (p.2 2))).Nonempty) ≤
      2 * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 2 := by
  let V := fun (h : Orb r Λ → Fin k) (x : ZMod r) => truncVset Λ (truncKey Λ rep R L B h x)
  have hstep1 :
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
        (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧ (V p.1 (p.2 0) ∩ V p.1 (p.2 2)).Nonempty) ≤
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 ((0 : Fin 2).castSucc))) ∩
          truncVset Λ (truncKey Λ rep R L B p.1 (p.2 ((1 : Fin 2).castSucc)))).Nonempty ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last 2))) ∩
          Finset.univ.biUnion (fun i : Fin 2 =>
            truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
    refine unifProb_mono fun p ⟨h01, h02⟩ => ⟨h01, ?_⟩
    rcases h02 with ⟨u, hu⟩
    rcases Finset.mem_inter.1 hu with ⟨hu0, hu2⟩
    refine ⟨u, Finset.mem_inter.2 ⟨hu2, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hu0⟩⟩⟩
  have h2 := universal_cond_hitting_bound Λ hm rep R hk hL B hB
    (j := 2) (fun τs => (truncVset Λ (τs 0) ∩ truncVset Λ (τs 1)).Nonempty)
  have hstep2 :
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 0)) ∩
          truncVset Λ (truncKey Λ rep R L B p.1 (p.2 1))).Nonempty) ≤
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        True ∧
        (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last 1))) ∩
          Finset.univ.biUnion (fun i : Fin 1 =>
            truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
    refine unifProb_mono fun p ⟨u, hu⟩ => ⟨trivial, ?_⟩
    rcases Finset.mem_inter.1 hu with ⟨hu0, hu1⟩
    exact ⟨u, Finset.mem_inter.2 ⟨hu1, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hu0⟩⟩⟩
  have h1 := universal_cond_hitting_bound Λ hm rep R hk hL B hB (j := 1) (fun _ => True)
  have hle1 : unifProb (fun _ : (Orb r Λ → Fin k) × (Fin 1 → ZMod r) => True) ≤ 1 :=
    unifProb_le_one _
  calc
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
        (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧ (V p.1 (p.2 0) ∩ V p.1 (p.2 2)).Nonempty)
        ≤ ((2 : ℕ) : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) *
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
              (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty) := hstep1.trans h2
    _ ≤ ((2 : ℕ) : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) *
            (((1 : ℕ) : ℝ) * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hstep2.trans h1).trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
    _ = 2 * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 2 := by push_cast; ring

/-- Helper for `p4_disj_bound`: exact factorization for one fixed disjoint 4-tuple of truncated
transcripts. -/
private lemma p4_disj_factor_single {r k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k)
    (B : ℝ) (τ₀ τ₁ τ₂ τ₃ : Fin (L + 1) × (Fin L → Orb r Λ))
    (hdisj : Disjoint (truncVset Λ τ₀ ∪ truncVset Λ τ₁) (truncVset Λ τ₂ ∪ truncVset Λ τ₃)) :
    let tk := fun (h : Orb r Λ → Fin k) (x : ZMod r) => truncKey Λ rep R L B h x
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
        ((tk p.1 (p.2 0), tk p.1 (p.2 1)), (tk p.1 (p.2 2), tk p.1 (p.2 3))) = ((τ₀, τ₁), (τ₂, τ₃))) =
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (tk p.1 (p.2 0), tk p.1 (p.2 1)) = (τ₀, τ₁)) *
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (tk p.1 (p.2 0), tk p.1 (p.2 1)) = (τ₂, τ₃)) := by
  intro tk
  let H := Orb r Λ → Fin k
  let X2 := Fin 2 → ZMod r
  let e4 : (Fin 4 → ZMod r) ≃ X2 × X2 :=
    { toFun := fun x => (![x 0, x 1], ![x 2, x 3])
      invFun := fun ⟨a, b⟩ => ![a 0, a 1, b 0, b 1]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => by refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i <;> rfl) }
  have hlhs :
      unifProb (fun p : H × (Fin 4 → ZMod r) =>
        ((tk p.1 (p.2 0), tk p.1 (p.2 1)), (tk p.1 (p.2 2), tk p.1 (p.2 3))) = ((τ₀, τ₁), (τ₂, τ₃))) =
      (∑ x₁ : X2, ∑ x₂ : X2,
        unifProb (fun h : H =>
          (tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) ∧ (tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃))) /
        (Fintype.card X2 : ℝ) ^ 2 := by
    have heq1 :
        unifProb (fun p : H × (Fin 4 → ZMod r) =>
          ((tk p.1 (p.2 0), tk p.1 (p.2 1)), (tk p.1 (p.2 2), tk p.1 (p.2 3))) = ((τ₀, τ₁), (τ₂, τ₃))) =
        unifProb (fun p : H × (X2 × X2) =>
          (tk p.1 (p.2.1 0) = τ₀ ∧ tk p.1 (p.2.1 1) = τ₁) ∧
          (tk p.1 (p.2.2 0) = τ₂ ∧ tk p.1 (p.2.2 1) = τ₃)) := by
      rw [← unifProb_equiv (Equiv.prodCongr (Equiv.refl H) e4)]
      refine unifProb_congr fun ⟨h, x⟩ => ?_
      simp [e4, Prod.mk.injEq]
    rw [heq1, unifProb_eq_div]
    have hsum_eq :
        ∑ x₁ : X2, ∑ x₂ : X2,
          unifProb (fun h : H =>
            (tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) ∧ (tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃)) =
        (∑ x₁ : X2, ∑ x₂ : X2,
          ((Finset.univ.filter (fun h : H =>
            (tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) ∧ (tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃))).card : ℝ)) /
          (Fintype.card H : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x₂ _ => unifProb_eq_div _
    rw [hsum_eq, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, sq, div_div,
      mul_comm (Fintype.card H : ℝ)]
    congr 1
    have hnat :
        (Finset.univ.filter (fun p : H × (X2 × X2) =>
          (tk p.1 (p.2.1 0) = τ₀ ∧ tk p.1 (p.2.1 1) = τ₁) ∧
          (tk p.1 (p.2.2 0) = τ₂ ∧ tk p.1 (p.2.2 1) = τ₃))).card =
        ∑ x₁ : X2, ∑ x₂ : X2,
          (Finset.univ.filter (fun h : H =>
            (tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) ∧ (tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => (Finset.card_filter _ _).symm
    rw [hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x₁ _ => Nat.cast_sum _ _
  have havg2 : ∀ (σa σb : Fin (L + 1) × (Fin L → Orb r Λ)),
      unifProb (fun p : H × X2 => (tk p.1 (p.2 0), tk p.1 (p.2 1)) = (σa, σb)) =
      (∑ x : X2, unifProb (fun h : H => tk h (x 0) = σa ∧ tk h (x 1) = σb)) / (Fintype.card X2 : ℝ) := by
    intro σa σb
    rw [unifProb_eq_div]
    have hsum_eq :
        ∑ x : X2, unifProb (fun h : H => tk h (x 0) = σa ∧ tk h (x 1) = σb) =
        (∑ x : X2, ((Finset.univ.filter (fun h : H => tk h (x 0) = σa ∧ tk h (x 1) = σb)).card : ℝ)) /
          (Fintype.card H : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => unifProb_eq_div _
    rw [hsum_eq, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm (Fintype.card H : ℝ)]
    congr 1
    have hnat :
        (Finset.univ.filter (fun p : H × X2 => (tk p.1 (p.2 0), tk p.1 (p.2 1)) = (σa, σb))).card =
        ∑ x : X2, (Finset.univ.filter (fun h : H => tk h (x 0) = σa ∧ tk h (x 1) = σb)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun h _ => by simp [Prod.mk.injEq]
    rw [hnat, Nat.cast_sum]
  rw [hlhs, havg2 τ₀ τ₁, havg2 τ₂ τ₃]
  have hind : ∀ x₁ x₂ : X2,
      unifProb (fun h : H =>
        (tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) ∧ (tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃)) =
      unifProb (fun h : H => tk h (x₁ 0) = τ₀ ∧ tk h (x₁ 1) = τ₁) *
      unifProb (fun h : H => tk h (x₂ 0) = τ₂ ∧ tk h (x₂ 1) = τ₃) := by
    intro x₁ x₂
    refine unifProb_hash_disjoint_indep hk
      (truncVset Λ τ₀ ∪ truncVset Λ τ₁) (truncVset Λ τ₂ ∪ truncVset Λ τ₃) hdisj _ _ ?_ ?_
    · intro h₁ h₂ hag
      exact and_congr
        (truncKey_depends_on_Vset Λ rep R L B τ₀ (x₁ 0) h₁ h₂
          (fun u hu => hag u (Finset.mem_union_left _ hu)))
        (truncKey_depends_on_Vset Λ rep R L B τ₁ (x₁ 1) h₁ h₂
          (fun u hu => hag u (Finset.mem_union_right _ hu)))
    · intro h₁ h₂ hag
      exact and_congr
        (truncKey_depends_on_Vset Λ rep R L B τ₂ (x₂ 0) h₁ h₂
          (fun u hu => hag u (Finset.mem_union_left _ hu)))
        (truncKey_depends_on_Vset Λ rep R L B τ₃ (x₂ 1) h₁ h₂
          (fun u hu => hag u (Finset.mem_union_right _ hu)))
  simp_rw [hind, ← Finset.mul_sum, ← Finset.sum_mul, sq, div_mul_div_comm]

/-- Non-crossing disjoint-pair bound `p_4^disj ≤ p_2^2` for ANY truncated-transcript pair
predicate `I_trunc`. -/
theorem p4_disj_bound {r k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k)
    (B : ℝ) (I_trunc : (Fin (L + 1) × (Fin L → Orb r Λ)) → (Fin (L + 1) × (Fin L → Orb r Λ)) → Prop) :
    let tk := fun (h : Orb r Λ → Fin k) (x : ZMod r) => truncKey Λ rep R L B h x
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
        I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)) ∧
        I_trunc (tk p.1 (p.2 2)) (tk p.1 (p.2 3)) ∧
        Disjoint (truncVset Λ (tk p.1 (p.2 0)) ∪ truncVset Λ (tk p.1 (p.2 1)))
                 (truncVset Λ (tk p.1 (p.2 2)) ∪ truncVset Λ (tk p.1 (p.2 3)))) ≤
      (unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)))) ^ 2 := by
  intro tk
  let TK := Fin (L + 1) × (Fin L → Orb r Λ)
  let Good4 : (TK × TK) × (TK × TK) → Prop := fun q =>
    I_trunc q.1.1 q.1.2 ∧ I_trunc q.2.1 q.2.2 ∧
    Disjoint (truncVset Λ q.1.1 ∪ truncVset Λ q.1.2) (truncVset Λ q.2.1 ∪ truncVset Λ q.2.2)
  let Good2 : TK × TK → Prop := fun q => I_trunc q.1 q.2
  rw [unifProb_sum_fiber
    (f := fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
      ((tk p.1 (p.2 0), tk p.1 (p.2 1)), (tk p.1 (p.2 2), tk p.1 (p.2 3)))) Good4]
  have hfactor : ∀ q ∈ Finset.univ.filter Good4,
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
        ((tk p.1 (p.2 0), tk p.1 (p.2 1)), (tk p.1 (p.2 2), tk p.1 (p.2 3))) = q) =
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.1) *
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.2) := by
    rintro ⟨⟨τ₀, τ₁⟩, ⟨τ₂, τ₃⟩⟩ hq
    exact p4_disj_factor_single Λ rep R hk B τ₀ τ₁ τ₂ τ₃ (Finset.mem_filter.1 hq).2.2.2
  rw [Finset.sum_congr rfl hfactor]
  have hsub : Finset.univ.filter Good4 ⊆ (Finset.univ.filter Good2) ×ˢ (Finset.univ.filter Good2) := by
    rintro ⟨q₁, q₂⟩ hq
    have h := (Finset.mem_filter.1 hq).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.1⟩⟩
  calc
    ∑ q ∈ Finset.univ.filter Good4,
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.1) *
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.2)
        ≤ ∑ q ∈ (Finset.univ.filter Good2) ×ˢ (Finset.univ.filter Good2),
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
              (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.1) *
            unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
              (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (unifProb_nonneg _) (unifProb_nonneg _)
    _ = (∑ q₁ ∈ Finset.univ.filter Good2,
          unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
            (tk p.1 (p.2 0), tk p.1 (p.2 1)) = q₁)) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
    _ = (unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          I_trunc (tk p.1 (p.2 0)) (tk p.1 (p.2 1)))) ^ 2 := by
          rw [← unifProb_sum_fiber
            (f := fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
              (tk p.1 (p.2 0), tk p.1 (p.2 1))) Good2]

/-- Crossing/coalescing 4-trail bound `p_4^cross ≤ 12 (B m L^2 / r)^3`. -/
theorem p4_cross_bound {r m k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m)
    (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (B : ℝ) (hB : 0 ≤ B) :
    let V := fun (h : Orb r Λ → Fin k) (x : ZMod r) => truncVset Λ (truncKey Λ rep R L B h x)
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
        (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
        (V p.1 (p.2 2) ∩ V p.1 (p.2 3)).Nonempty ∧
        ¬ Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) ≤
      12 * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by
  intro V
  let E_chain : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) → Prop := fun p =>
    (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
    (V p.1 (p.2 2) ∩ (V p.1 (p.2 0) ∪ V p.1 (p.2 1))).Nonempty ∧
    (V p.1 (p.2 3) ∩ (V p.1 (p.2 0) ∪ V p.1 (p.2 1) ∪ V p.1 (p.2 2))).Nonempty
  let E_swap : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) → Prop := fun p =>
    (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
    (V p.1 (p.2 3) ∩ (V p.1 (p.2 0) ∪ V p.1 (p.2 1))).Nonempty ∧
    (V p.1 (p.2 2) ∩ (V p.1 (p.2 0) ∪ V p.1 (p.2 1) ∪ V p.1 (p.2 3))).Nonempty
  have hcover : ∀ p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r),
      ((V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
       (V p.1 (p.2 2) ∩ V p.1 (p.2 3)).Nonempty ∧
       ¬ Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3))) →
      E_chain p ∨ E_swap p := by
    intro p ⟨h01, h23, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨u, hu01, hu23⟩
    rcases Finset.mem_union.1 hu23 with hu2 | hu3
    · left
      refine ⟨h01, ⟨u, Finset.mem_inter.2 ⟨hu2, hu01⟩⟩, ?_⟩
      rcases h23 with ⟨w, hw⟩
      rcases Finset.mem_inter.1 hw with ⟨hw2, hw3⟩
      exact ⟨w, Finset.mem_inter.2 ⟨hw3, Finset.mem_union_right _ hw2⟩⟩
    · right
      refine ⟨h01, ⟨u, Finset.mem_inter.2 ⟨hu3, hu01⟩⟩, ?_⟩
      rcases h23 with ⟨w, hw⟩
      rcases Finset.mem_inter.1 hw with ⟨hw2, hw3⟩
      exact ⟨w, Finset.mem_inter.2 ⟨hw2, Finset.mem_union_right _ hw3⟩⟩
  have hswap_eq : unifProb E_swap = unifProb E_chain := by
    let sw : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let eSw : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) ≃ (Orb r Λ → Fin k) × (Fin 4 → ZMod r) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr sw (Equiv.refl _))
    rw [← unifProb_equiv eSw E_chain]
    refine unifProb_congr fun ⟨h, x⟩ => ?_
    have hs0 : sw.symm 0 = 0 := by decide
    have hs1 : sw.symm 1 = 1 := by decide
    have hs2 : sw.symm 2 = 3 := by decide
    have hs3 : sw.symm 3 = 2 := by decide
    simp only [eSw, E_swap, E_chain, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      Equiv.arrowCongr_apply, Function.comp_apply, hs0, hs1, hs2, hs3]
  have hchain : unifProb E_chain ≤ 6 * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by
    let Q3 : (Fin 3 → Fin (L + 1) × (Fin L → Orb r Λ)) → Prop := fun τs =>
      (truncVset Λ (τs 0) ∩ truncVset Λ (τs 1)).Nonempty ∧
      (truncVset Λ (τs 2) ∩ (truncVset Λ (τs 0) ∪ truncVset Λ (τs 1))).Nonempty
    let Q2 : (Fin 2 → Fin (L + 1) × (Fin L → Orb r Λ)) → Prop := fun τs =>
      (truncVset Λ (τs 0) ∩ truncVset Λ (τs 1)).Nonempty
    have h3_mono :
        unifProb E_chain ≤
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
          Q3 (fun i : Fin 3 => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last 3))) ∩
            Finset.univ.biUnion (fun i : Fin 3 =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
      refine unifProb_mono fun p ⟨h01, h2, ⟨w, hw⟩⟩ => ⟨⟨h01, h2⟩, ?_⟩
      rcases Finset.mem_inter.1 hw with ⟨hw3, hw012⟩
      refine ⟨w, Finset.mem_inter.2 ⟨hw3, ?_⟩⟩
      rcases Finset.mem_union.1 hw012 with hw01 | hw2
      · rcases Finset.mem_union.1 hw01 with hw0 | hw1
        · exact Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hw0⟩
        · exact Finset.mem_biUnion.2 ⟨1, Finset.mem_univ _, hw1⟩
      · exact Finset.mem_biUnion.2 ⟨2, Finset.mem_univ _, hw2⟩
    have h3 := universal_cond_hitting_bound Λ hm rep R hk hL B hB (j := 3) Q3
    have h2_mono :
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
          Q3 (fun i : Fin 3 => truncKey Λ rep R L B p.1 (p.2 i))) ≤
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
          Q2 (fun i : Fin 2 => truncKey Λ rep R L B p.1 (p.2 i.castSucc)) ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last 2))) ∩
            Finset.univ.biUnion (fun i : Fin 2 =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
      refine unifProb_mono fun p ⟨h01, ⟨w, hw⟩⟩ => ⟨h01, ?_⟩
      rcases Finset.mem_inter.1 hw with ⟨hw2, hw01⟩
      refine ⟨w, Finset.mem_inter.2 ⟨hw2, ?_⟩⟩
      rcases Finset.mem_union.1 hw01 with hw0 | hw1
      · exact Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hw0⟩
      · exact Finset.mem_biUnion.2 ⟨1, Finset.mem_univ _, hw1⟩
    have h2 := universal_cond_hitting_bound Λ hm rep R hk hL B hB (j := 2) Q2
    have h1_mono :
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          Q2 (fun i : Fin 2 => truncKey Λ rep R L B p.1 (p.2 i))) ≤
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          True ∧
          (truncVset Λ (truncKey Λ rep R L B p.1 (p.2 (Fin.last 1))) ∩
            Finset.univ.biUnion (fun i : Fin 1 =>
              truncVset Λ (truncKey Λ rep R L B p.1 (p.2 i.castSucc)))).Nonempty) := by
      refine unifProb_mono fun p ⟨w, hw⟩ => ⟨trivial, ?_⟩
      rcases Finset.mem_inter.1 hw with ⟨hw0, hw1⟩
      exact ⟨w, Finset.mem_inter.2 ⟨hw1, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hw0⟩⟩⟩
    have h1 := universal_cond_hitting_bound Λ hm rep R hk hL B hB (j := 1) (fun _ => True)
    have hle1 : unifProb (fun _ : (Orb r Λ → Fin k) × (Fin 1 → ZMod r) => True) ≤ 1 :=
      unifProb_le_one _
    set c : ℝ := B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)
    have hb1 : unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
        Q2 (fun i : Fin 2 => truncKey Λ rep R L B p.1 (p.2 i))) ≤ c := by
      calc
        _ ≤ ((1 : ℕ) : ℝ) * c * 1 := (h1_mono.trans h1).trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
        _ = c := by push_cast; ring
    have hb2 : unifProb (fun p : (Orb r Λ → Fin k) × (Fin 3 → ZMod r) =>
        Q3 (fun i : Fin 3 => truncKey Λ rep R L B p.1 (p.2 i))) ≤ 2 * c ^ 2 := by
      calc
        _ ≤ ((2 : ℕ) : ℝ) * c * c := (h2_mono.trans h2).trans (mul_le_mul_of_nonneg_left hb1 (by positivity))
        _ = 2 * c ^ 2 := by push_cast; ring
    calc
      unifProb E_chain
          ≤ ((3 : ℕ) : ℝ) * c * (2 * c ^ 2) :=
            (h3_mono.trans h3).trans (mul_le_mul_of_nonneg_left hb2 (by positivity))
      _ = 6 * c ^ 3 := by push_cast; ring
  calc
    unifProb (fun p : (Orb r Λ → Fin k) × (Fin 4 → ZMod r) =>
        (V p.1 (p.2 0) ∩ V p.1 (p.2 1)).Nonempty ∧
        (V p.1 (p.2 2) ∩ V p.1 (p.2 3)).Nonempty ∧
        ¬ Disjoint (V p.1 (p.2 0) ∪ V p.1 (p.2 1)) (V p.1 (p.2 2) ∪ V p.1 (p.2 3)))
        ≤ unifProb (fun p => E_chain p ∨ E_swap p) := unifProb_mono hcover
    _ ≤ unifProb E_chain + unifProb E_swap := unifProb_union_le E_chain E_swap
    _ = 2 * unifProb E_chain := by rw [hswap_eq]; ring
    _ ≤ 12 * (B * (m : ℝ) * (L : ℝ) ^ 2 / (r : ℝ)) ^ 3 := by linarith

/-! ### Part 6: Unified 2-Trail Lazy-Coupling Lower Bound -/

/-- Direct finite prefix-counting 2-trail lazy coupling: if `GoodMarkov y₁ y₂` forces both
Markov trails to be injective and collide, and agreement of `(tr 0, tr 1)` with `y₁` and with
`y₂` up to the first hit `σ` implies `GoodPair (h, x₀)`, then the Markov mass of `GoodMarkov`
is a lower bound on `unifProb GoodPair`. -/
theorem twoTrail_coupling_lower_bound {r k L : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (hk : 1 ≤ k) (hL : 1 ≤ L)
    (GoodPair : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) → Prop)
    (GoodMarkov : (Fin L → Orb r Λ) → (Fin L → Orb r Λ) → Prop)
    (hInjHit : ∀ y₁ y₂, GoodMarkov y₁ y₂ →
      Function.Injective y₁ ∧ Function.Injective y₂ ∧ ∃ t : Fin L, ∃ s : Fin L, y₁ s = y₂ t)
    (hPrefixImpl : ∀ y₁ y₂, GoodMarkov y₁ y₂ →
      ∀ (σ : Fin L), (∀ t : Fin L, t < σ → ∀ s : Fin L, y₁ s ≠ y₂ t) →
        (∃ s : Fin L, y₁ s = y₂ σ) →
        ∀ (h : Orb r Λ → Fin k) (x₀ : Fin 2 → ZMod r),
          (∀ t : Fin L, rhoTrail Λ rep R h (orbMk Λ (x₀ 0)) t.val = y₁ t) →
          (∀ t : Fin L, t ≤ σ → rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) t.val = y₂ t) →
          GoodPair (h, x₀)) :
    let P := quotKernel Λ rep R
    (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
        if GoodMarkov y₁ y₂ then markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) ≤
      unifProb GoodPair := by
  intro P
  let Key₂ := (Fin L → Orb r Λ) × Fin L × (Fin L → Orb r Λ)
  let firstHit : (Fin L → Orb r Λ) → (Fin L → Orb r Λ) → Fin L := fun y₁ y₂ =>
    let hits := Finset.univ.filter (fun t : Fin L => ∃ s : Fin L, y₁ s = y₂ t)
    if hb : hits.Nonempty then hits.min' hb else ⟨0, by omega⟩
  let mkKey : (Fin L → Orb r Λ) × (Fin L → Orb r Λ) → Key₂ := fun ⟨y₁, y₂⟩ =>
    let σ := firstHit y₁ y₂
    (y₁, σ, fun t => if t ≤ σ then y₂ t else y₂ σ)
  let GoodSet : Finset ((Fin L → Orb r Λ) × (Fin L → Orb r Λ)) :=
    Finset.univ.filter (fun p => GoodMarkov p.1 p.2)
  let Kvalid : Finset Key₂ := GoodSet.image mkKey
  let Match₂ : Key₂ → (Orb r Λ → Fin k) × (Fin 2 → ZMod r) → Prop := fun ⟨y₁, σ, γ⟩ ⟨h, x₀⟩ =>
    (∀ t : Fin L, rhoTrail Λ rep R h (orbMk Λ (x₀ 0)) t.val = y₁ t) ∧
    (∀ t : Fin L, t ≤ σ → rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) t.val = γ t)
  have hK_props : ∀ κ ∈ Kvalid,
      Function.Injective κ.1 ∧
      (∀ t : Fin L, t < κ.2.1 → ∀ s : Fin L, κ.1 s ≠ κ.2.2 t) ∧
      (∀ a b : Fin L, a < κ.2.1 → b < κ.2.1 → κ.2.2 a = κ.2.2 b → a = b) ∧
      (∃ s : Fin L, κ.1 s = κ.2.2 κ.2.1) ∧
      (∀ t : Fin L, κ.2.1 < t → κ.2.2 t = κ.2.2 κ.2.1) ∧
      (∀ p, Match₂ κ p → GoodPair p) := by
    intro κ hκ
    rcases Finset.mem_image.1 hκ with ⟨⟨y₁, y₂⟩, hp, rfl⟩
    have hgm : GoodMarkov y₁ y₂ := (Finset.mem_filter.1 hp).2
    rcases hInjHit y₁ y₂ hgm with ⟨hy1_inj, hy2_inj, t₀, s₀, hhit0⟩
    set hits := Finset.univ.filter (fun t : Fin L => ∃ s : Fin L, y₁ s = y₂ t)
    have hne : hits.Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s₀, hhit0⟩⟩⟩
    have hσ_eq : firstHit y₁ y₂ = hits.min' hne := by
      dsimp only [firstHit]; rw [dite_eq_left hne]
    set σ := firstHit y₁ y₂
    have hσ_hit : ∃ s : Fin L, y₁ s = y₂ σ := by
      rw [hσ_eq]; exact (Finset.mem_filter.1 (Finset.min'_mem hits hne)).2
    have hσ_min : ∀ t : Fin L, t < σ → ∀ s : Fin L, y₁ s ≠ y₂ t := by
      intro t ht s heq
      have ht_mem : t ∈ hits := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s, heq⟩⟩
      have hle : σ ≤ t := by rw [hσ_eq]; exact Finset.min'_le hits t ht_mem
      exact not_lt_of_ge hle ht
    refine ⟨hy1_inj, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht s; dsimp only [mkKey]; rw [ite_eq_left (le_of_lt ht)]; exact hσ_min t ht s
    · intro a b ha hb hEq
      dsimp only [mkKey] at hEq
      rw [ite_eq_left (le_of_lt ha), ite_eq_left (le_of_lt hb)] at hEq
      exact hy2_inj hEq
    · dsimp only [mkKey]; rw [ite_eq_left le_rfl]; exact hσ_hit
    · intro t ht; dsimp only [mkKey]; rw [ite_eq_right (not_le.2 ht), ite_eq_left le_rfl]
    · intro ⟨h, x₀⟩ ⟨hm1, hm2⟩
      refine hPrefixImpl y₁ y₂ hgm σ hσ_min hσ_hit h x₀ hm1 ?_
      intro t ht
      have := hm2 t ht
      dsimp only [mkKey] at this
      rwa [ite_eq_left ht] at this
  have hMatch_disj : Set.PairwiseDisjoint (Kvalid : Set Key₂)
      (fun κ => Finset.univ.filter (Match₂ κ)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ hne
    change Disjoint (Finset.univ.filter (Match₂ κ₁)) (Finset.univ.filter (Match₂ κ₂))
    rw [Finset.disjoint_left]
    intro ⟨h, x₀⟩ hp₁ hp₂
    have hm₁ := (Finset.mem_filter.1 hp₁).2
    have hm₂ := (Finset.mem_filter.1 hp₂).2
    have hp1 := hK_props κ₁ hκ₁
    have hp2 := hK_props κ₂ hκ₂
    have hy1 : κ₁.1 = κ₂.1 := by
      funext t; rw [← hm₁.1 t, hm₂.1 t]
    have hσ : κ₁.2.1 = κ₂.2.1 := by
      rcases lt_trichotomy κ₁.2.1 κ₂.2.1 with hlt | heq | hgt
      · exfalso
        rcases hp1.2.2.2.1 with ⟨s, hs⟩
        have h1 : rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) κ₁.2.1.val = κ₁.2.2 κ₁.2.1 :=
          hm₁.2 κ₁.2.1 le_rfl
        have h2 : rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) κ₁.2.1.val = κ₂.2.2 κ₁.2.1 :=
          hm₂.2 κ₁.2.1 (le_of_lt hlt)
        exact hp2.2.1 κ₁.2.1 hlt s (by rw [← hy1, hs, ← h1, h2])
      · exact heq
      · exfalso
        rcases hp2.2.2.2.1 with ⟨s, hs⟩
        have h1 : rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) κ₂.2.1.val = κ₂.2.2 κ₂.2.1 :=
          hm₂.2 κ₂.2.1 le_rfl
        have h2 : rhoTrail Λ rep R h (orbMk Λ (x₀ 1)) κ₂.2.1.val = κ₁.2.2 κ₂.2.1 :=
          hm₁.2 κ₂.2.1 (le_of_lt hgt)
        exact hp1.2.1 κ₂.2.1 hgt s (by rw [hy1, hs, ← h1, h2])
    have hγ : κ₁.2.2 = κ₂.2.2 := by
      funext t
      by_cases ht : t ≤ κ₁.2.1
      · rw [← hm₁.2 t ht, hm₂.2 t (hσ ▸ ht)]
      · have hgt : κ₁.2.1 < t := not_le.1 ht
        rw [hp1.2.2.2.2.1 t hgt, hp2.2.2.2.2.1 t (hσ ▸ hgt), ← hm₁.2 κ₁.2.1 le_rfl, hσ,
          hm₂.2 κ₂.2.1 le_rfl]
    exact hne (Prod.ext hy1 (Prod.ext hσ hγ))
  have hMatch_prob : ∀ κ ∈ Kvalid,
      unifProb (Match₂ κ) =
        markovTrailProb Λ P κ.1 *
          ∑ y₂ ∈ Finset.univ.filter (fun y₂ : Fin L → Orb r Λ => ∀ t : Fin L, t ≤ κ.2.1 → y₂ t = κ.2.2 t),
            markovTrailProb Λ P y₂ := by
    intro ⟨y₁, σ, γ⟩ hκ
    rcases hK_props (y₁, σ, γ) hκ with ⟨hy1_inj, hnot_y1, hγ_inj, _, _, _⟩
    rw [sum_markovTrailProb_prefix Λ rep R hk hL σ γ]
    let W₁ : Finset (Orb r Λ) := (Finset.univ : Finset (Fin (L - 1))).image (fun t => y₁ ⟨t.val, by omega⟩)
    let W₂ : Finset (Orb r Λ) := (Finset.univ : Finset (Fin σ.val)).image (fun s => γ ⟨s.val, lt_trans s.2 σ.2⟩)
    have hdisj12 : Disjoint W₁ W₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.1 hu1 with ⟨t, _, rfl⟩
      rcases Finset.mem_image.1 hu2 with ⟨s, _, hEq⟩
      exact hnot_y1 ⟨s.val, lt_trans s.2 σ.2⟩ s.2 ⟨t.val, by omega⟩ hEq.symm
    let W : Finset (Orb r Λ) := W₁ ∪ W₂
    let A : Orb r Λ → Finset (Fin k) := fun u =>
      Finset.univ.filter (fun j : Fin k =>
        (∀ t : Fin (L - 1), y₁ ⟨t.val, by omega⟩ = u →
          orbMk Λ (rep u + R j) = y₁ ⟨t.val + 1, by omega⟩) ∧
        (∀ s : Fin σ.val, γ ⟨s.val, lt_trans s.2 σ.2⟩ = u →
          orbMk Λ (rep u + R j) = γ ⟨s.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt s.2) σ.2⟩))
    have hMatch_split :
        unifProb (Match₂ (y₁, σ, γ)) =
        unifProb (fun p : (Orb r Λ → Fin k) × (Fin 2 → ZMod r) =>
          (∀ u ∈ W, p.1 u ∈ A u) ∧
          (orbMk Λ (p.2 0) = y₁ ⟨0, by omega⟩ ∧ orbMk Λ (p.2 1) = γ ⟨0, by omega⟩)) := by
      refine unifProb_congr fun ⟨h, x₀⟩ => ?_
      constructor
      · rintro ⟨hm1, hm2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro u huW
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro t ht
            have hstep := hm1 ⟨t.val + 1, by omega⟩
            rw [rhoTrail_step, hm1 ⟨t.val, by omega⟩, ht] at hstep
            exact hstep
          · intro s hs
            have hs1_lt : s.val + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt s.2) σ.2
            have hstep := hm2 ⟨s.val + 1, hs1_lt⟩ (Nat.succ_le_of_lt s.2)
            rw [rhoTrail_step, hm2 ⟨s.val, lt_trans s.2 σ.2⟩ (le_of_lt s.2), hs] at hstep
            exact hstep
        · simpa [rhoTrail] using hm1 ⟨0, by omega⟩
        · simpa [rhoTrail] using hm2 ⟨0, by omega⟩ (Nat.zero_le _)
      · rintro ⟨hmem, hx0, hx1⟩
        constructor
        · intro t
          induction hn : t.val generalizing t with
          | zero =>
            have ht0 : t = ⟨0, by omega⟩ := Fin.ext hn
            rw [ht0]; simpa [rhoTrail] using hx0
          | succ n ih =>
            have hprev := ih ⟨n, by omega⟩ rfl
            have huW : y₁ ⟨n, by omega⟩ ∈ W :=
              Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, rfl⟩)
            have hA := (Finset.mem_filter.1 (hmem _ huW)).2.1 ⟨n, by omega⟩ rfl
            rw [rhoTrail_step, hprev, hA]
            exact congrArg y₁ (Fin.ext hn.symm)
        · intro t ht
          induction hn : t.val generalizing t with
          | zero =>
            have ht0 : t = ⟨0, by omega⟩ := Fin.ext hn
            rw [ht0]; simpa [rhoTrail] using hx1
          | succ n ih =>
            have hn_lt : n < σ.val := by
              have : t.val ≤ σ.val := ht
              omega
            have hprev := ih ⟨n, lt_trans hn_lt σ.2⟩ (le_of_lt hn_lt) rfl
            have huW : γ ⟨n, lt_trans hn_lt σ.2⟩ ∈ W :=
              Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨n, hn_lt⟩, Finset.mem_univ _, rfl⟩)
            have hA := (Finset.mem_filter.1 (hmem _ huW)).2.2 ⟨n, hn_lt⟩ rfl
            rw [rhoTrail_step, hprev, hA]
            exact congrArg γ (Fin.ext hn.symm)
    rw [hMatch_split,
      unifProb_prod_and_indep (fun h : Orb r Λ → Fin k => ∀ u ∈ W, h u ∈ A u)
        (fun x₀ : Fin 2 → ZMod r => orbMk Λ (x₀ 0) = y₁ ⟨0, by omega⟩ ∧ orbMk Λ (x₀ 1) = γ ⟨0, by omega⟩)]
    have hhash : unifProb (fun h : Orb r Λ → Fin k => ∀ u ∈ W, h u ∈ A u) =
        ∏ u ∈ W, ((A u).card : ℝ) / (k : ℝ) := by
      let eEmpty : (Orb r Λ → Fin k) ≃ ({u : Orb r Λ // u ∉ (∅ : Finset (Orb r Λ))} → Fin k) :=
        { toFun := fun h u => h u.1
          invFun := fun f u => f ⟨u, Finset.notMem_empty u⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← unifProb_subhash_mem_sets hk (∅ : Finset (Orb r Λ)) W (Finset.disjoint_empty_left W) A]
      rw [← unifProb_equiv eEmpty (fun hUc : {u : Orb r Λ // u ∉ (∅ : Finset (Orb r Λ))} → Fin k =>
        ∀ u : {u : Orb r Λ // u ∉ (∅ : Finset (Orb r Λ))}, u.1 ∈ W → hUc u ∈ A u.1)]
      refine unifProb_congr fun h => ?_
      constructor
      · intro hh u hu; exact hh u.1 hu
      · intro hh u hu; exact hh ⟨u, Finset.notMem_empty u⟩ hu
    have hprod_W₁ : ∏ u ∈ W₁, ((A u).card : ℝ) / (k : ℝ) =
        ∏ t : Fin (L - 1), P (y₁ ⟨t.val, by omega⟩) (y₁ ⟨t.val + 1, by omega⟩) := by
      refine (Finset.prod_bij (fun (t : Fin (L - 1)) _ => y₁ ⟨t.val, by omega⟩)
        (fun t _ => Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
        (fun t₁ _ t₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val (hy1_inj hEq)))
        (fun u hu => by rcases Finset.mem_image.1 hu with ⟨t, _, rfl⟩; exact ⟨t, Finset.mem_univ _, rfl⟩)
        (fun t _ => ?_)).symm
      unfold P quotKernel
      congr 3
      ext j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨?_, ?_⟩
        · intro t' ht'
          have hfin := hy1_inj ht'
          have hv : t'.val = t.val := congrArg (Fin.val : Fin L → ℕ) hfin
          have heq : (⟨t'.val + 1, by omega⟩ : Fin L) = ⟨t.val + 1, by omega⟩ :=
            Fin.ext (congrArg Nat.succ hv)
          rw [heq]; exact hj
        · intro s hs
          exact absurd hs.symm (hnot_y1 ⟨s.val, lt_trans s.2 σ.2⟩ s.2 ⟨t.val, by omega⟩)
      · intro hj; exact hj.1 t rfl
    have hprod_W₂ : ∏ u ∈ W₂, ((A u).card : ℝ) / (k : ℝ) =
        ∏ s : Fin σ.val, P (γ ⟨s.val, lt_trans s.2 σ.2⟩) (γ ⟨s.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt s.2) σ.2⟩) := by
      refine (Finset.prod_bij (fun (s : Fin σ.val) _ => γ ⟨s.val, lt_trans s.2 σ.2⟩)
        (fun s _ => Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩)
        (fun s₁ _ s₂ _ hEq => Fin.ext (congrArg (Fin.val : Fin L → ℕ) (hγ_inj ⟨s₁.val, lt_trans s₁.2 σ.2⟩ ⟨s₂.val, lt_trans s₂.2 σ.2⟩ s₁.2 s₂.2 hEq)))
        (fun u hu => by rcases Finset.mem_image.1 hu with ⟨s, _, rfl⟩; exact ⟨s, Finset.mem_univ _, rfl⟩)
        (fun s _ => ?_)).symm
      unfold P quotKernel
      congr 3
      ext j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨?_, ?_⟩
        · intro t ht
          exact absurd ht (hnot_y1 ⟨s.val, lt_trans s.2 σ.2⟩ s.2 ⟨t.val, by omega⟩)
        · intro s' hs'
          have hfin := hγ_inj ⟨s'.val, lt_trans s'.2 σ.2⟩ ⟨s.val, lt_trans s.2 σ.2⟩ s'.2 s.2 hs'
          have hv : s'.val = s.val := congrArg (Fin.val : Fin L → ℕ) hfin
          have heq : (⟨s'.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt s'.2) σ.2⟩ : Fin L) =
              ⟨s.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt s.2) σ.2⟩ :=
            Fin.ext (congrArg Nat.succ hv)
          rw [heq]; exact hj
      · intro hj; exact hj.2 s rfl
    have hx_prob :
        unifProb (fun x₀ : Fin 2 → ZMod r =>
          orbMk Λ (x₀ 0) = y₁ ⟨0, by omega⟩ ∧ orbMk Λ (x₀ 1) = γ ⟨0, by omega⟩) =
        muOrb Λ (y₁ ⟨0, by omega⟩) * muOrb Λ (γ ⟨0, by omega⟩) := by
      let e2 : (Fin 2 → ZMod r) ≃ ZMod r × ZMod r :=
        { toFun := fun x => (x 0, x 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun x => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have h1 : unifProb (fun x₀ : Fin 2 → ZMod r =>
          orbMk Λ (x₀ 0) = y₁ ⟨0, by omega⟩ ∧ orbMk Λ (x₀ 1) = γ ⟨0, by omega⟩) =
        unifProb (fun p : ZMod r × ZMod r =>
          orbMk Λ p.1 = y₁ ⟨0, by omega⟩ ∧ orbMk Λ p.2 = γ ⟨0, by omega⟩) := by
        rw [← unifProb_equiv e2]; rfl
      rw [h1,
        unifProb_prod_and_indep (fun a : ZMod r => orbMk Λ a = y₁ ⟨0, by omega⟩)
          (fun b : ZMod r => orbMk Λ b = γ ⟨0, by omega⟩),
        unifProb_eq_div, unifProb_eq_div]
      unfold muOrb
      rw [ZMod.card]
    rw [hhash, Finset.prod_union hdisj12, hprod_W₁, hprod_W₂, hx_prob]
    unfold markovTrailProb
    rw [dite_eq_left (by omega : 0 < L)]
    ring
  have hsum_lhs :
      (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
        if GoodMarkov y₁ y₂ then markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) ≤
      ∑ κ ∈ Kvalid, unifProb (Match₂ κ) := by
    have hprod :
        (∑ y₁ : Fin L → Orb r Λ, ∑ y₂ : Fin L → Orb r Λ,
          if GoodMarkov y₁ y₂ then markovTrailProb Λ P y₁ * markovTrailProb Λ P y₂ else 0) =
        ∑ p ∈ GoodSet, markovTrailProb Λ P p.1 * markovTrailProb Λ P p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hprod]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := mkKey) (s := GoodSet) (t := Kvalid)
      (fun p hp => Finset.mem_image_of_mem mkKey hp)
      (fun p => markovTrailProb Λ P p.1 * markovTrailProb Λ P p.2)
    rw [← hfib]
    refine Finset.sum_le_sum fun κ hκ => ?_
    rw [hMatch_prob κ hκ, Finset.mul_sum]
    have hsub :
        (GoodSet.filter (fun p => mkKey p = κ)).image Prod.snd ⊆
          Finset.univ.filter (fun y₂ : Fin L → Orb r Λ => ∀ t : Fin L, t ≤ κ.2.1 → y₂ t = κ.2.2 t) := by
      intro y₂ hy₂
      rcases Finset.mem_image.1 hy₂ with ⟨⟨y₁, y₂'⟩, hp, rfl⟩
      have hmk := (Finset.mem_filter.1 hp).2
      have hσ : firstHit y₁ y₂' = κ.2.1 := congrArg (fun k => k.2.1) hmk
      have hγ : (fun t => if t ≤ firstHit y₁ y₂' then y₂' t else y₂' (firstHit y₁ y₂')) = κ.2.2 :=
        congrArg (fun k => k.2.2) hmk
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t ht => ?_⟩
      have hv := congrFun hγ t
      rw [hσ, ite_eq_left ht] at hv
      exact hv
    have hsum_eq :
        ∑ p ∈ GoodSet.filter (fun p => mkKey p = κ),
          markovTrailProb Λ P p.1 * markovTrailProb Λ P p.2 =
        ∑ y₂ ∈ (GoodSet.filter (fun p => mkKey p = κ)).image Prod.snd,
          markovTrailProb Λ P κ.1 * markovTrailProb Λ P y₂ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hy1 : p.1 = κ.1 := congrArg Prod.fst (Finset.mem_filter.1 hp).2
        rw [hy1]
      · intro ⟨y₁, y₂⟩ hp₁ ⟨y₁', y₂'⟩ hp₂ hEq
        have hmk₁ := (Finset.mem_filter.1 hp₁).2
        have hmk₂ := (Finset.mem_filter.1 hp₂).2
        have hy1 : y₁ = κ.1 := congrArg Prod.fst hmk₁
        have hy1' : y₁' = κ.1 := congrArg Prod.fst hmk₂
        exact Prod.ext (hy1.trans hy1'.symm) hEq
    rw [hsum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y₂ _ _ =>
      mul_nonneg (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) κ.1)
        (markovTrailProb_nonneg Λ (fun _ _ => quotKernel_nonneg Λ rep R _ _) y₂)
  have hsum_le_good : ∑ κ ∈ Kvalid, unifProb (Match₂ κ) ≤ unifProb GoodPair := by
    rw [unifProb_eq_div GoodPair]
    simp_rw [unifProb_eq_div (Match₂ _)]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hbiu : (Kvalid.biUnion (fun κ => Finset.univ.filter (Match₂ κ))) ⊆
        Finset.univ.filter GoodPair := by
      intro p hp
      rcases Finset.mem_biUnion.1 hp with ⟨κ, hκ, hpκ⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hK_props κ hκ).2.2.2.2.2 p (Finset.mem_filter.1 hpκ).2⟩
    have hcard := (Finset.card_biUnion hMatch_disj).symm.trans_le (Finset.card_le_card hbiu)
    exact_mod_cast hcard
  exact hsum_lhs.trans hsum_le_good

end
end QuotientRhoMixing
