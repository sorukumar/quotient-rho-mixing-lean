/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `𝔽_{2^s}` `t`-Wise Independent Polynomial Hash & Exact `q`-Trail Equivalence

Proves the three parts of Theorem 6 (`gf2_poly_twise_indep_and_qtrail_equiv`):
1. Explicit finite field `𝔽_{2^s}` (`GaloisField 2 s`) with injective embedding `ι : S → F`,
   surjective `ZMod 2`-linear projection `L : F →ₗ[ZMod 2] (Fin b → ZMod 2)`, and uniform fiber
   cardinality `2^(s - b)`.
2. Exact `m`-wise (and in particular `t`-wise) independence of `polyHash` via Vandermonde
   invertibility and high-degree coefficient splitting (valid for every `m ≤ t`, even when
   `t > Fintype.card F`).
3. Exact `q`-trail law equivalence (Lemma 4.5(2)) whenever `q * (L - 1) ≤ t`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Finite Index Splitting and Cardinality Helpers -/

private def finSplitEquiv {m t : ℕ} (hm : m ≤ t) : Fin m ⊕ Fin (t - m) ≃ Fin t where
  toFun
    | Sum.inl i => Fin.castLE hm i
    | Sum.inr j => ⟨m + j.val, by omega⟩
  invFun k :=
    if h : k.val < m then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - m, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
        have hi : i.val < m := i.isLt
        simp [hi]
    | inr j =>
        have hnot : ¬ m + j.val < m := by omega
        simp [hnot]
  right_inv k := by
    by_cases hk : k.val < m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext
      dsimp only
      omega

private def funSplitEquiv {α : Type*} {m t : ℕ} (hm : m ≤ t) :
    (Fin t → α) ≃ (Fin m → α) × (Fin (t - m) → α) :=
  (Equiv.arrowCongr (finSplitEquiv hm).symm (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private lemma funSplitEquiv_fst {α : Type*} {m t : ℕ} (hm : m ≤ t) (v : Fin t → α) (i : Fin m) :
    (funSplitEquiv hm v).1 i = v (Fin.castLE hm i) := rfl

private lemma funSplitEquiv_snd {α : Type*} {m t : ℕ} (hm : m ≤ t) (v : Fin t → α) (j : Fin (t - m)) :
    (funSplitEquiv hm v).2 j = v ⟨m + j.val, by omega⟩ := rfl

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m t : ℕ} (hm : m ≤ t) (f : Fin t → M) :
    ∑ k : Fin t, f k =
      (∑ i : Fin m, f (Fin.castLE hm i)) + ∑ j : Fin (t - m), f ⟨m + j.val, by omega⟩ := by
  rw [← Equiv.sum_comp (finSplitEquiv hm) f, Fintype.sum_sum_type]
  rfl

private lemma card_filter_equiv_local {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h x).1 hx
  · intro x₁ _ x₂ _ heq
    exact e.injective heq
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (h (e.symm y)).2 (by simpa using hy)

private lemma unifProb_eq_of_dec {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold unifProb
  congr 3
  ext x
  simp

private lemma unifProb_eq_of_fintype {α : Type*} (h1 h2 : Fintype α) (P : α → Prop) :
    @unifProb α h1 P = @unifProb α h2 P := by
  cases Subsingleton.elim h1 h2
  rfl

private lemma unifProb_prod_and {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    unifProb (fun p : α × β => P p.1 ∧ Q p.2) = unifProb P * unifProb Q := by
  rw [unifProb_eq_of_dec, unifProb_eq_of_dec, unifProb_eq_of_dec]
  have hcard :
      (Finset.univ.filter (fun p : α × β => P p.1 ∧ Q p.2)).card =
        (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
    rw [← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp
  rw [hcard, Fintype.card_prod]
  push_cast
  ring

/-! ### Part 2: Explicit `𝔽_{2^s}` Field, Embedding, and Linear Projection -/

lemma exists_gf2_field_embedding_and_proj (s b : ℕ) (hs : 1 ≤ s) (hbs : b ≤ s)
    {S : Type*} [Fintype S] (hScard : Fintype.card S ≤ 2 ^ s) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (ι : S → F) (L : F →ₗ[ZMod 2] (Fin b → ZMod 2)) (e : (Fin b → ZMod 2) ≃ Fin (2 ^ b)),
      Fintype.card F = 2 ^ s ∧ Function.Injective ι ∧ Function.Surjective L ∧
      ∀ y : Fin (2 ^ b), (Finset.univ.filter (fun z : F => e (L z) = y)).card = 2 ^ (s - b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Type := GaloisField 2 s
  let : Fintype F := Fintype.ofFinite F
  have hs0 : s ≠ 0 := by omega
  have hcard : Fintype.card F = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s hs0
  have hfinrank : Module.finrank (ZMod 2) F = s := GaloisField.finrank 2 hs0
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let eF : F ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq hcard
  let ι : S → F := fun x => eF.symm (Fin.castLE hScard (eS x))
  have hι : Function.Injective ι := by
    intro x₁ x₂ hx
    have h1 : Fin.castLE hScard (eS x₁) = Fin.castLE hScard (eS x₂) := eF.symm.injective hx
    have h2 : eS x₁ = eS x₂ := Fin.castLE_injective hScard h1
    exact eS.injective h2
  let bas : Module.Basis (Fin s) (ZMod 2) F :=
    (Module.finBasis (ZMod 2) F).reindex (finCongr hfinrank)
  let proj : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v i => v (Fin.castLE hbs i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : F →ₗ[ZMod 2] (Fin b → ZMod 2) := proj.comp bas.equivFun.toLinearMap
  let φEq : F ≃ (Fin b → ZMod 2) × (Fin (s - b) → ZMod 2) :=
    bas.equivFun.toEquiv.trans (funSplitEquiv hbs)
  have hL_eq : ∀ z : F, L z = (φEq z).1 := fun z => by
    ext i
    rfl
  have hL_surj : Function.Surjective L := by
    intro w
    refine ⟨φEq.symm (w, 0), ?_⟩
    rw [hL_eq, φEq.apply_symm_apply]
  have hcard_b : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by
    simp [ZMod.card]
  let e : (Fin b → ZMod 2) ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq hcard_b
  refine ⟨F, inferInstance, inferInstance, inferInstance, ι, L, e, hcard, hι, hL_surj, ?_⟩
  intro y
  have hcard_fiber :
      (Finset.univ.filter (fun z : F => e (L z) = y)).card =
        (Finset.univ : Finset (Fin (s - b) → ZMod 2)).card := by
    refine Finset.card_bij (fun z _ => (φEq z).2) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have h1 : (φEq z₁).1 = (φEq z₂).1 := by
        rw [← hL_eq z₁, ← hL_eq z₂]
        exact e.injective (hz₁.trans hz₂.symm)
      exact φEq.injective (Prod.ext h1 h2)
    · intro r _
      refine ⟨φEq.symm (e.symm y, r), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL_eq, φEq.apply_symm_apply,
          e.apply_symm_apply]
      · simp
  rw [hcard_fiber, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-! ### Part 3: Vandermonde Bijection and Exact `m`-Wise Independence of `polyHash` -/

lemma polyHash_mwise_indep_of_le {S F : Type*} [Fintype S] [Field F] [Fintype F] {k m t : ℕ}
    (hm : m ≤ t) (ι : S → F) (φ : F → Fin k)
    (hι : Function.Injective ι) (hφ : isBalanced φ)
    (u : Fin m → S) (hu : Function.Injective u) (y : Fin m → Fin k) :
    (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin m, polyHash ι φ c (u i) = y i)).card * k ^ m =
      (Fintype.card F) ^ t := by
  let V : Matrix (Fin m) (Fin m) F := Matrix.vandermonde (fun i => ι (u i))
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 (hι.comp hu)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.2 hdet
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hunit
  have hVmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hunit
  let shift : (Fin (t - m) → F) → (Fin m → F) :=
    fun c₂ i => ∑ j : Fin (t - m), c₂ j * (ι (u i)) ^ (m + j.val)
  let evalEquiv : (Fin t → F) ≃ (Fin m → F) × (Fin (t - m) → F) :=
    { toFun := fun c =>
        let p := funSplitEquiv hm c
        (V.mulVec p.1 + shift p.2, p.2)
      invFun := fun q =>
        (funSplitEquiv hm).symm (V⁻¹.mulVec (q.1 - shift q.2), q.2)
      left_inv := fun c => by
        dsimp only
        have h1 : V⁻¹.mulVec (V.mulVec (funSplitEquiv hm c).1 + shift (funSplitEquiv hm c).2 -
            shift (funSplitEquiv hm c).2) = (funSplitEquiv hm c).1 := by
          rw [add_sub_cancel_right, Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]
        rw [h1, Prod.mk.eta, (funSplitEquiv hm).symm_apply_apply]
      right_inv := fun q => by
        dsimp only
        rw [(funSplitEquiv hm).apply_symm_apply]
        ext i
        · simp only [Pi.add_apply, Matrix.mulVec_mulVec, hVmul, Matrix.one_mulVec, Pi.sub_apply,
            sub_add_cancel]
        · rfl }
  have heval_eq : ∀ (c : Fin t → F) (i : Fin m),
      (∑ j : Fin t, c j * (ι (u i)) ^ j.val) = (evalEquiv c).1 i := by
    intro c i
    rw [sum_fin_split hm (fun j : Fin t => c j * (ι (u i)) ^ j.val)]
    simp only [evalEquiv, Equiv.coe_fn_mk, Pi.add_apply, Matrix.mulVec, dotProduct, V,
      Matrix.vandermonde_apply, shift, funSplitEquiv_fst, funSplitEquiv_snd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hcard_eq :
      (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin m, polyHash ι φ c (u i) = y i)).card =
        (Finset.univ.filter
          (fun q : (Fin m → F) × (Fin (t - m) → F) => ∀ i : Fin m, φ (q.1 i) = y i)).card := by
    refine card_filter_equiv_local evalEquiv _ _ fun c => ?_
    simp only [polyHash]
    constructor
    · intro hc i
      rw [← heval_eq c i]
      exact hc i
    · intro hq i
      rw [heval_eq c i]
      exact hq i
  have hprod_filter :
      Finset.univ.filter (fun q : (Fin m → F) × (Fin (t - m) → F) => ∀ i : Fin m, φ (q.1 i) = y i) =
        (Fintype.piFinset (fun i : Fin m => Finset.univ.filter (fun z : F => φ z = y i))) ×ˢ
          (Finset.univ : Finset (Fin (t - m) → F)) := by
    ext ⟨z, c₂⟩
    simp [Fintype.mem_piFinset]
  rw [hcard_eq, hprod_filter, Finset.card_product, Fintype.card_piFinset, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]
  calc
    (∏ i : Fin m, (Finset.univ.filter (fun z : F => φ z = y i)).card) *
        (Fintype.card F) ^ (t - m) * k ^ m
      = ((∏ i : Fin m, (Finset.univ.filter (fun z : F => φ z = y i)).card) *
          (∏ _i : Fin m, k)) * (Fintype.card F) ^ (t - m) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
    _ = (∏ i : Fin m, ((Finset.univ.filter (fun z : F => φ z = y i)).card * k)) *
          (Fintype.card F) ^ (t - m) := by
            rw [← Finset.prod_mul_distrib]
    _ = (∏ _i : Fin m, Fintype.card F) * (Fintype.card F) ^ (t - m) := by
            congr 1
            refine Finset.prod_congr rfl fun i _ => hφ (y i)
    _ = (Fintype.card F) ^ m * (Fintype.card F) ^ (t - m) := by
            simp
    _ = (Fintype.card F) ^ t := by
            rw [← pow_add, Nat.add_sub_of_le hm]

lemma polyHash_twise_indep {S F : Type*} [Fintype S] [Field F] [Fintype F] {k t : ℕ}
    (ι : S → F) (φ : F → Fin k) (hι : Function.Injective ι) (hφ : isBalanced φ)
    (u : Fin t → S) (hu : Function.Injective u) (y : Fin t → Fin k) :
    (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin t, polyHash ι φ c (u i) = y i)).card * k ^ t =
      (Fintype.card F) ^ t :=
  polyHash_mwise_indep_of_le (le_refl t) ι φ hι hφ u hu y

/-! ### Part 4: Exact `q`-Trail Law Equivalence (Lemma 4.5(2)) -/

private lemma rhoTrail_zero {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (x₀ : Orb r Λ) :
    rhoTrail Λ rep R h x₀ 0 = x₀ := rfl

private lemma rhoTrail_succ {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (x₀ : Orb r Λ) (n : ℕ) :
    rhoTrail Λ rep R h x₀ (n + 1) = rhoStep Λ rep R h (rhoTrail Λ rep R h x₀ n) :=
  Function.iterate_succ_apply' (rhoStep Λ rep R h) n x₀

private lemma single_trailMatch_iff {r k L : ℕ} (hL : 1 ≤ L)
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (h : Orb r Λ → Fin k) (x₀ : Orb r Λ) (τ : Fin L → Orb r Λ) :
    (∀ s : Fin L, rhoTrail Λ rep R h x₀ s.val = τ s) ↔
      x₀ = τ ⟨0, by omega⟩ ∧
        ∀ s : Fin (L - 1), rhoStep Λ rep R h (τ ⟨s.val, by omega⟩) = τ ⟨s.val + 1, by omega⟩ := by
  constructor
  · intro hmatch
    refine ⟨?_, ?_⟩
    · simpa [rhoTrail_zero] using hmatch ⟨0, by omega⟩
    · intro s
      have h1 := hmatch ⟨s.val, by omega⟩
      have h2 := hmatch ⟨s.val + 1, by omega⟩
      rw [rhoTrail_succ, h1] at h2
      exact h2
  · rintro ⟨h0, hstep⟩ ⟨n, hn⟩
    induction n with
    | zero =>
        simpa [rhoTrail_zero] using h0
    | succ n ih =>
        rw [rhoTrail_succ, ih (by omega)]
        exact hstep ⟨n, by omega⟩

lemma trailMatch_iff_queried_set {r k L q : ℕ} (hL : 1 ≤ L)
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    (τ : Fin q → Fin L → Orb r Λ) (h : Orb r Λ → Fin k) (x₀ : Fin q → ZMod r) :
    let U : Finset (Orb r Λ) :=
      (Finset.univ : Finset (Fin q × Fin (L - 1))).image (fun p => τ p.1 ⟨p.2.val, by omega⟩)
    let A (u : Orb r Λ) : Finset (Fin k) :=
      Finset.univ.filter (fun j : Fin k =>
        ∀ (i : Fin q) (s : Fin (L - 1)), τ i ⟨s.val, by omega⟩ = u →
          orbMk Λ (rep u + R j) = τ i ⟨s.val + 1, by omega⟩)
    (∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R h (orbMk Λ (x₀ i)) s.val = τ i s) ↔
      (∀ i : Fin q, orbMk Λ (x₀ i) = τ i ⟨0, by omega⟩) ∧ (∀ u ∈ U, h u ∈ A u) := by
  intro U A
  constructor
  · intro hmatch
    refine ⟨?_, ?_⟩
    · intro i
      exact ((single_trailMatch_iff hL Λ rep R h (orbMk Λ (x₀ i)) (τ i)).1 (hmatch i)).1
    · intro u _
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i s hτ
      have hstep := ((single_trailMatch_iff hL Λ rep R h (orbMk Λ (x₀ i)) (τ i)).1 (hmatch i)).2 s
      rw [hτ] at hstep
      exact hstep
  · rintro ⟨h0, hA⟩ i
    refine (single_trailMatch_iff hL Λ rep R h (orbMk Λ (x₀ i)) (τ i)).2 ⟨h0 i, ?_⟩
    intro s
    have hmemU : τ i ⟨s.val, by omega⟩ ∈ U := by
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(i, s), rfl⟩
    have hmemA := hA (τ i ⟨s.val, by omega⟩) hmemU
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmemA
    exact hmemA i s rfl

private lemma unifProb_polyHash_mem_sets {S F : Type*} [Fintype S] [Field F] [Fintype F]
    {k t : ℕ} (hk : 1 ≤ k) (ι : S → F) (φ : F → Fin k)
    (hι : Function.Injective ι) (hφ : isBalanced φ)
    (U : Finset S) (hU : U.card ≤ t) (A : S → Finset (Fin k)) :
    unifProb (fun c : Fin t → F => ∀ u ∈ U, polyHash ι φ c u ∈ A u) =
      (∏ u ∈ U, ((A u).card : ℝ)) / (k : ℝ) ^ U.card := by
  set m := U.card
  let eU : Fin m ≃ {u : S // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let u : Fin m → S := fun a => (eU a).1
  have hu : Function.Injective u := fun a₁ a₂ h => eU.injective (Subtype.ext h)
  let Y : Finset (Fin m → Fin k) := Fintype.piFinset (fun a : Fin m => A (u a))
  have hpred : ∀ c : Fin t → F,
      (∀ w ∈ U, polyHash ι φ c w ∈ A w) ↔ (fun a : Fin m => polyHash ι φ c (u a)) ∈ Y := by
    intro c
    simp only [Y, Fintype.mem_piFinset]
    constructor
    · intro hc a
      exact hc (u a) (eU a).2
    · intro hc w hw
      have hidx := hc (eU.symm ⟨w, hw⟩)
      simpa [u] using hidx
  have hfilt :
      Finset.univ.filter (fun c : Fin t → F => ∀ w ∈ U, polyHash ι φ c w ∈ A w) =
        Finset.univ.filter (fun c : Fin t → F => (fun a : Fin m => polyHash ι φ c (u a)) ∈ Y) := by
    ext c
    simp [hpred c]
  have hcard_mul :
      (Finset.univ.filter (fun c : Fin t → F => ∀ w ∈ U, polyHash ι φ c w ∈ A w)).card * k ^ m =
        (∏ a : Fin m, (A (u a)).card) * (Fintype.card F) ^ t := by
    rw [hfilt]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun c : Fin t → F => (fun a : Fin m => polyHash ι φ c (u a)) ∈ Y))
      (t := Y) (f := fun c a => polyHash ι φ c (u a))
      (fun c hc => (Finset.mem_filter.1 hc).2)
    rw [hfib, Finset.sum_mul]
    have hterm : ∀ y ∈ Y,
        ((Finset.univ.filter (fun c : Fin t → F => (fun a : Fin m => polyHash ι φ c (u a)) ∈ Y)).filter
          (fun c => (fun a : Fin m => polyHash ι φ c (u a)) = y)).card * k ^ m =
        (Fintype.card F) ^ t := by
      intro y hy
      have hsub :
          (Finset.univ.filter (fun c : Fin t → F => (fun a : Fin m => polyHash ι φ c (u a)) ∈ Y)).filter
            (fun c => (fun a : Fin m => polyHash ι φ c (u a)) = y) =
          Finset.univ.filter (fun c : Fin t → F => ∀ a : Fin m, polyHash ι φ c (u a) = y a) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        constructor
        · exact fun h => h.2
        · intro hc
          refine ⟨?_, hc⟩
          have heq : (fun a : Fin m => polyHash ι φ c (u a)) = y := funext hc
          rwa [heq]
      rw [hsub]
      exact polyHash_mwise_indep_of_le hU ι φ hι hφ u hu y
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]
  have hprod_eq : (∏ a : Fin m, ((A (u a)).card : ℝ)) = ∏ w ∈ U, ((A w).card : ℝ) := by
    rw [← Finset.prod_coe_sort U (fun w => ((A w).card : ℝ))]
    exact Equiv.prod_comp eU (fun w : {w : S // w ∈ U} => ((A w.1).card : ℝ))
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hF_ne : (Fintype.card F : ℝ) ^ t ≠ 0 := (pow_pos hF_pos t).ne'
  have hk_ne : (k : ℝ) ^ m ≠ 0 := (pow_pos hk_pos m).ne'
  rw [unifProb_eq_of_dec, Fintype.card_fun, Fintype.card_fin]
  have hcard_mul_R :
      ((Finset.univ.filter (fun c : Fin t → F => ∀ w ∈ U, polyHash ι φ c w ∈ A w)).card : ℝ) *
        (k : ℝ) ^ m =
      (∏ w ∈ U, ((A w).card : ℝ)) * (Fintype.card F : ℝ) ^ t := by
    have hcast :
        ((Finset.univ.filter (fun c : Fin t → F => ∀ w ∈ U, polyHash ι φ c w ∈ A w)).card : ℝ) *
          (k : ℝ) ^ m =
        (∏ a : Fin m, ((A (u a)).card : ℝ)) * (Fintype.card F : ℝ) ^ t := by
      exact_mod_cast hcard_mul
    rw [hcast, hprod_eq]
  rw [Nat.cast_pow, div_eq_div_iff hF_ne hk_ne]
  exact hcard_mul_R

private lemma unifProb_fullHash_mem_sets {S : Type*} [Fintype S] {k : ℕ} (hk : 1 ≤ k)
    (U : Finset S) (A : S → Finset (Fin k)) :
    unifProb (fun h : S → Fin k => ∀ u ∈ U, h u ∈ A u) =
      (∏ u ∈ U, ((A u).card : ℝ)) / (k : ℝ) ^ U.card := by
  have hfilt :
      Finset.univ.filter (fun h : S → Fin k => ∀ u ∈ U, h u ∈ A u) =
        Fintype.piFinset (fun u : S => if u ∈ U then A u else Finset.univ) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hh u
      split_ifs with hu
      · exact hh u hu
      · exact Finset.mem_univ _
    · intro hh u hu
      have h1 := hh u
      simpa [hu] using h1
  have hcard :
      (Finset.univ.filter (fun h : S → Fin k => ∀ u ∈ U, h u ∈ A u)).card =
        (∏ u ∈ U, (A u).card) * k ^ (Fintype.card S - U.card) := by
    rw [hfilt, Fintype.card_piFinset]
    rw [← Finset.prod_mul_prod_compl U (fun u : S => (if u ∈ U then A u else Finset.univ).card)]
    congr 1
    · refine Finset.prod_congr rfl fun u hu => by simp [hu]
    · have hcompl :
          ∏ u ∈ Uᶜ, (if u ∈ U then A u else Finset.univ).card = ∏ _u ∈ Uᶜ, k := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hnot : u ∉ U := Finset.mem_compl.1 hu
        simp [hnot]
      rw [hcompl, Finset.prod_const, Finset.card_compl]
  have hle : U.card ≤ Fintype.card S := Finset.card_le_univ U
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hkN_ne : (k : ℝ) ^ Fintype.card S ≠ 0 := (pow_pos hk_pos _).ne'
  have hkU_ne : (k : ℝ) ^ U.card ≠ 0 := (pow_pos hk_pos _).ne'
  rw [unifProb_eq_of_dec, hcard, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_eq_div_iff hkN_ne hkU_ne]
  calc
    (∏ u ∈ U, ((A u).card : ℝ)) * (k : ℝ) ^ (Fintype.card S - U.card) * (k : ℝ) ^ U.card
      = (∏ u ∈ U, ((A u).card : ℝ)) * ((k : ℝ) ^ (Fintype.card S - U.card) * (k : ℝ) ^ U.card) := by
          ring
    _ = (∏ u ∈ U, ((A u).card : ℝ)) * (k : ℝ) ^ Fintype.card S := by
          rw [← pow_add, Nat.sub_add_cancel hle]

lemma qtrail_law_equiv {r k L q t : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r) (R : Fin k → ZMod r)
    {F : Type*} [Field F] [Fintype F] (ι : Orb r Λ → F) (φ : F → Fin k)
    (hk : 1 ≤ k) (hqt : q * (L - 1) ≤ t) (hι : Function.Injective ι) (hφ : isBalanced φ)
    (τ : Fin q → Fin L → Orb r Λ) :
    unifProb (fun p : (Fin t → F) × (Fin q → ZMod r) =>
        ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val = τ i s) =
      unifProb (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
        ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val = τ i s) := by
  by_cases hL : L = 0
  · subst hL
    have hcard1 : (Fintype.card ((Fin t → F) × (Fin q → ZMod r)) : ℝ) ≠ 0 := by
      have : Nonempty (Fin t → F) := ⟨fun _ => 0⟩
      have : Nonempty (Fin q → ZMod r) := ⟨fun _ => 0⟩
      exact Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    have hcard2 : (Fintype.card ((Orb r Λ → Fin k) × (Fin q → ZMod r)) : ℝ) ≠ 0 := by
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Orb r Λ → Fin k) := ⟨fun _ => ⟨0, by omega⟩⟩
      have : Nonempty (Fin q → ZMod r) := ⟨fun _ => 0⟩
      exact Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    rw [unifProb_eq_of_dec, unifProb_eq_of_dec]
    rw [Finset.filter_true_of_mem (fun _ _ _ s => Fin.elim0 s),
      Finset.filter_true_of_mem (fun _ _ _ s => Fin.elim0 s),
      Finset.card_univ, Finset.card_univ, div_self hcard1, div_self hcard2]
  · have hL1 : 1 ≤ L := by omega
    let U : Finset (Orb r Λ) :=
      (Finset.univ : Finset (Fin q × Fin (L - 1))).image (fun p => τ p.1 ⟨p.2.val, by omega⟩)
    let A (u : Orb r Λ) : Finset (Fin k) :=
      Finset.univ.filter (fun j : Fin k =>
        ∀ (i : Fin q) (s : Fin (L - 1)), τ i ⟨s.val, by omega⟩ = u →
          orbMk Λ (rep u + R j) = τ i ⟨s.val + 1, by omega⟩)
    have hUcard : U.card ≤ t := by
      calc
        U.card ≤ (Finset.univ : Finset (Fin q × Fin (L - 1))).card := Finset.card_image_le
        _ = q * (L - 1) := by simp
        _ ≤ t := hqt
    let P1 : (Fin t → F) → Prop := fun c => ∀ u ∈ U, polyHash ι φ c u ∈ A u
    let P2 : (Orb r Λ → Fin k) → Prop := fun h => ∀ u ∈ U, h u ∈ A u
    let Q : (Fin q → ZMod r) → Prop := fun x₀ => ∀ i : Fin q, orbMk Λ (x₀ i) = τ i ⟨0, by omega⟩
    have hlhs :
        (fun p : (Fin t → F) × (Fin q → ZMod r) =>
          ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R (polyHash ι φ p.1) (orbMk Λ (p.2 i)) s.val = τ i s) =
        (fun p : (Fin t → F) × (Fin q → ZMod r) => P1 p.1 ∧ Q p.2) := by
      ext p
      exact (trailMatch_iff_queried_set hL1 Λ rep R τ (polyHash ι φ p.1) p.2).trans and_comm
    have hrhs :
        (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) =>
          ∀ (i : Fin q) (s : Fin L), rhoTrail Λ rep R p.1 (orbMk Λ (p.2 i)) s.val = τ i s) =
        (fun p : (Orb r Λ → Fin k) × (Fin q → ZMod r) => P2 p.1 ∧ Q p.2) := by
      ext p
      exact (trailMatch_iff_queried_set hL1 Λ rep R τ p.1 p.2).trans and_comm
    rw [hlhs, hrhs, unifProb_prod_and P1 Q, unifProb_prod_and P2 Q]
    congr 1
    dsimp only [P1, P2]
    rw [unifProb_polyHash_mem_sets hk ι φ hι hφ U hUcard A]
    rw [unifProb_eq_of_fintype _ _ (fun h : Orb r Λ → Fin k => ∀ u ∈ U, h u ∈ A u)]
    exact (unifProb_fullHash_mem_sets hk U A).symm

end
end QuotientRhoMixing
