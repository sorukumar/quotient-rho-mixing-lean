/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1.Fourier
public import QuotientRhoMixing.M1.Operators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Fruitless `2ℓ`-Cycles, M3 Lumpability, and M3 `m×`/`m²×` Traps

Proves the algebraic and spectral obstruction lemmas for Theorem 5 (`obstruction_fruitless_cycles_and_m3_trap`):
- Universal fruitless `2ℓ`-cycle identities for all even `m ≥ 2` and all `ℓ ≥ 1`;
- Exact M3 Markov lumpability (`rep`-independence), reversibility with respect to `μ_orb`,
  stationarity of `μ_orb`, real Cayley spectrum, and symmetrized Fourier eigenvectors;
- Exact M3 `m×` 2-cycle and `m²×` 4-cycle fruitless identities with all twists free.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Universal Fruitless `2ℓ`-Cycles -/

lemma twistedWalk_affine {r : ℕ} (step : ℕ → ZMod r) (tw : ℕ → (ZMod r)ˣ) (x₀ : ZMod r) :
    ∀ n : ℕ, twistedWalk step tw x₀ n =
      (∏ t ∈ Finset.range n, (tw t : ZMod r)) * x₀ + twistedWalk step tw 0 n
  | 0 => by simp [twistedWalk]
  | n + 1 => by
      rw [twistedWalk, twistedWalk, twistedWalk_affine step tw x₀ n, Finset.prod_range_succ]
      ring

lemma twistedWalk_add {r : ℕ} (step : ℕ → ZMod r) (tw : ℕ → (ZMod r)ˣ) (x₀ : ZMod r) (s : ℕ) :
    ∀ n : ℕ, twistedWalk step tw x₀ (s + n) =
      twistedWalk (fun t => step (s + t)) (fun t => tw (s + t)) (twistedWalk step tw x₀ s) n
  | 0 => by simp [twistedWalk]
  | n + 1 => by
      rw [← Nat.add_assoc, twistedWalk, twistedWalk, twistedWalk_add step tw x₀ s n]

lemma twistedWalk_periodic_two_mul {r : ℕ} (ℓ : ℕ) (step : ℕ → ZMod r) (tw : ℕ → (ZMod r)ˣ)
    (hstep : ∀ t, step (ℓ + t) = step t) (htw : ∀ t, tw (ℓ + t) = tw t)
    (hprod : ∏ t ∈ Finset.range ℓ, (tw t : ZMod r) = -1) (x₀ : ZMod r) :
    twistedWalk step tw x₀ (2 * ℓ) = x₀ := by
  have h2 : 2 * ℓ = ℓ + ℓ := two_mul ℓ
  rw [h2, twistedWalk_add]
  have hstep_eq : (fun t => step (ℓ + t)) = step := funext hstep
  have htw_eq : (fun t => tw (ℓ + t)) = tw := funext htw
  rw [hstep_eq, htw_eq]
  rw [twistedWalk_affine step tw _ ℓ, twistedWalk_affine step tw x₀ ℓ, hprod]
  ring

lemma universal_fruitless_2l_cycles {r m k : ℕ} [Fact (Nat.Prime r)]
    (Λ : Subgroup (ZMod r)ˣ) (hm : Fintype.card Λ = m) (hm_even : Even m)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x₀ a₀ b₀ d : ZMod r) (c e : Fin k → ZMod r)
    (j : Fin ℓ → Fin k) (lam : Fin (ℓ - 1) → Λ) :
    ∃ tw₀ : Fin ℓ → Λ,
      (∀ i : Fin (ℓ - 1), tw₀ ⟨i.val, by omega⟩ = lam i) ∧
      (∏ i : Fin ℓ, ((tw₀ i : (ZMod r)ˣ) : ZMod r)) = -1 ∧
      let tw (t : ℕ) := (tw₀ ⟨t % ℓ, Nat.mod_lt t (by omega)⟩ : (ZMod r)ˣ)
      let idx (t : ℕ) := j ⟨t % ℓ, Nat.mod_lt t (by omega)⟩
      twistedWalk (fun t => c (idx t) + d * e (idx t)) tw x₀ (2 * ℓ) = x₀ ∧
      twistedWalk (fun t => c (idx t)) tw a₀ (2 * ℓ) = a₀ ∧
      twistedWalk (fun t => e (idx t)) tw b₀ (2 * ℓ) = b₀ := by
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  let tw₀ : Fin ℓ → Λ := fun i =>
    if hi : i.val < ℓ - 1 then lam ⟨i.val, hi⟩ else negOne * (∏ s : Fin (ℓ - 1), lam s)⁻¹
  have hagree : ∀ i : Fin (ℓ - 1), tw₀ ⟨i.val, by omega⟩ = lam i := by
    intro i
    simp [tw₀, i.isLt]
  have hprod_sub : ∏ i : Fin ℓ, tw₀ i = negOne := by
    let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ tw₀ (Finset.mem_univ last)]
    have hlast : tw₀ last = negOne * (∏ s : Fin (ℓ - 1), lam s)⁻¹ := by
      simp [tw₀, last]
    have herase : ∏ i ∈ Finset.univ.erase last, tw₀ i = ∏ s : Fin (ℓ - 1), lam s := by
      symm
      refine Finset.prod_bij (fun (s : Fin (ℓ - 1)) _ => (⟨s.val, by omega⟩ : Fin ℓ)) ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp only [last] at hv
        omega
      · intro s₁ _ s₂ _ hEq
        exact Fin.ext (Fin.mk.inj hEq)
      · intro i hi
        have hne : i ≠ last := (Finset.mem_erase.1 hi).1
        have hlt : i.val < ℓ - 1 := by
          have : i.val ≠ ℓ - 1 := fun hv => hne (Fin.ext hv)
          omega
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro s _
        exact (hagree s).symm
    rw [hlast, herase, mul_assoc, inv_mul_cancel, mul_one]
  have hprod_zmod : ∏ i : Fin ℓ, ((tw₀ i : (ZMod r)ˣ) : ZMod r) = -1 := by
    let φ : Λ →* ZMod r := (Units.coeHom (ZMod r)).comp Λ.subtype
    have hφ : ∀ g : Λ, φ g = ((g : (ZMod r)ˣ) : ZMod r) := fun _ => rfl
    calc
      ∏ i : Fin ℓ, ((tw₀ i : (ZMod r)ˣ) : ZMod r)
          = ∏ i : Fin ℓ, φ (tw₀ i) := rfl
      _ = φ (∏ i : Fin ℓ, tw₀ i) := (map_prod φ tw₀ Finset.univ).symm
      _ = φ negOne := by rw [hprod_sub]
      _ = -1 := by simp [hφ, negOne]
  refine ⟨tw₀, hagree, hprod_zmod, ?_⟩
  intro tw idx
  have htw_per : ∀ t, tw (ℓ + t) = tw t := by
    intro t
    exact congrArg (fun x : Fin ℓ => (tw₀ x : (ZMod r)ˣ)) (Fin.ext (Nat.add_mod_left ℓ t))
  have hidx_per : ∀ t, idx (ℓ + t) = idx t := by
    intro t
    exact congrArg j (Fin.ext (Nat.add_mod_left ℓ t))
  have hprod_range : ∏ t ∈ Finset.range ℓ, (tw t : ZMod r) = -1 := by
    rw [← hprod_zmod]
    symm
    refine Finset.prod_bij (fun (i : Fin ℓ) _ => i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.2 i.isLt
    · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
    · intro t ht; exact ⟨⟨t, Finset.mem_range.1 ht⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      exact congrArg (fun x : Fin ℓ => ((tw₀ x : (ZMod r)ˣ) : ZMod r))
        (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)
  refine ⟨?_, ?_, ?_⟩
  · exact twistedWalk_periodic_two_mul ℓ (fun t => c (idx t) + d * e (idx t)) tw
      (fun t => by rw [hidx_per t]) htw_per hprod_range x₀
  · exact twistedWalk_periodic_two_mul ℓ (fun t => c (idx t)) tw
      (fun t => by rw [hidx_per t]) htw_per hprod_range a₀
  · exact twistedWalk_periodic_two_mul ℓ (fun t => e (idx t)) tw
      (fun t => by rw [hidx_per t]) htw_per hprod_range b₀

/-! ### Part 2: M3 Lumpability, Reversibility, Stationarity, and Fourier Eigenvectors -/

lemma mulUnit_add {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (x y : ZMod r) :
    mulUnit g (x + y) = mulUnit g x + mulUnit g y := by
  simp [mulUnit, mul_add]

lemma m3_filter_card_mulUnit {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (g : Λ) (x : ZMod r) (v : Orb r Λ) :
    (Finset.univ.filter (fun j : Fin k => orbMk Λ (mulUnit g x + R j) = v)).card =
      (Finset.univ.filter (fun j : Fin k => orbMk Λ (x + R j) = v)).card := by
  obtain ⟨σ, hσ⟩ := hR_inv g
  symm
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hσ i, ← mulUnit_add, orbMk_mulUnit, hi]
  · intro i₁ _ i₂ _ hEq
    exact σ.injective hEq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hstep := hσ (σ.symm j)
    rw [σ.apply_symm_apply] at hstep
    rw [← orbMk_mulUnit Λ g (x + R (σ.symm j)), mulUnit_add, ← hstep, hj]

lemma m3_rep_independent {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (rep₁ rep₂ : Orb r Λ → ZMod r) (hrep₁ : isSection Λ rep₁) (hrep₂ : isSection Λ rep₂) :
    quotKernel Λ rep₁ R = quotKernel Λ rep₂ R := by
  ext u v
  unfold quotKernel
  have horb : orbMk Λ (rep₁ u) = orbMk Λ (rep₂ u) := by
    rw [hrep₁ u, hrep₂ u]
  obtain ⟨g, hg⟩ := (orbMk_eq_iff Λ _ _).1 horb
  rw [← hg, m3_filter_card_mulUnit Λ R hR_inv g (rep₂ u) v]

lemma m3_reversible {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm_even : Even m) (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (u v : Orb r Λ) :
    muOrb Λ u * quotKernel Λ rep R u v = muOrb Λ v * quotKernel Λ rep R v u := by
  unfold muOrb quotKernel
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1
  have hcount : ∀ a b : Orb r Λ,
      (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = a)).card *
        (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep a + R j) = b)).card =
      (Finset.univ.filter (fun p : ZMod r × Fin k => orbMk Λ p.1 = a ∧ orbMk Λ (p.1 + R p.2) = b)).card := by
    intro a b
    let S := Finset.univ.filter (fun p : ZMod r × Fin k => orbMk Λ p.1 = a ∧ orbMk Λ (p.1 + R p.2) = b)
    let T := Finset.univ.filter (fun x : ZMod r => orbMk Λ x = a)
    have hfib : S.card = ∑ x ∈ T, (S.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩)
    rw [hfib]
    calc
      T.card * (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep a + R j) = b)).card
          = ∑ _x ∈ T, (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep a + R j) = b)).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ T, (Finset.univ.filter (fun j : Fin k => orbMk Λ (x + R j) = b)).card := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : orbMk Λ x = orbMk Λ (rep a) := by
            rw [(Finset.mem_filter.1 hx).2, hrep a]
          obtain ⟨g, hg⟩ := (orbMk_eq_iff Λ _ _).1 hxa
          rw [← hg, m3_filter_card_mulUnit Λ R hR_inv g (rep a) b]
      _ = ∑ x ∈ T, (S.filter (fun p => p.1 = x)).card := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : orbMk Λ x = a := (Finset.mem_filter.1 hx).2
          refine Finset.card_bij (fun j _ => (x, j)) ?_ ?_ ?_
          · intro j hj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨⟨hxa, hj⟩, trivial⟩
          · intro j₁ _ j₂ _ hEq
            exact congrArg Prod.snd hEq
          · intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hp.2]
            exact hp.1.2
  have hbij :
      (Finset.univ.filter (fun p : ZMod r × Fin k => orbMk Λ p.1 = u ∧ orbMk Λ (p.1 + R p.2) = v)).card =
      (Finset.univ.filter (fun p : ZMod r × Fin k => orbMk Λ p.1 = v ∧ orbMk Λ (p.1 + R p.2) = u)).card := by
    let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
    obtain ⟨σ, hσ⟩ := hR_inv negOne
    have hσ_neg : ∀ i : Fin k, R (σ i) = -R i := fun i => by
      simpa [negOne, mulUnit] using hσ i
    have hσ_symm_neg : ∀ j : Fin k, R (σ.symm j) = -R j := fun j => by
      have h := hσ_neg (σ.symm j)
      rw [σ.apply_symm_apply] at h
      calc
        R (σ.symm j) = -(-R (σ.symm j)) := (neg_neg _).symm
        _ = -R j := by rw [← h]
    refine Finset.card_bij (fun p _ => (p.1 + R p.2, σ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hp.2, ?_⟩
      rw [hσ_neg p.2, add_neg_cancel_right]
      exact hp.1
    · intro p₁ _ p₂ _ hEq
      have h2 : p₁.2 = p₂.2 := σ.injective (congrArg Prod.snd hEq)
      have h1 : p₁.1 = p₂.1 := by
        have hfst := congrArg Prod.fst hEq
        dsimp only at hfst
        rw [h2] at hfst
        exact add_right_cancel hfst
      exact Prod.ext h1 h2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.1 + R q.2, σ.symm q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hq.2, ?_⟩
        rw [hσ_symm_neg q.2, add_neg_cancel_right]
        exact hq.1
      · refine Prod.ext ?_ (σ.apply_symm_apply q.2)
        dsimp only
        rw [hσ_symm_neg q.2, add_neg_cancel_right]
  have hnat :
      (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = u)).card *
        (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep u + R j) = v)).card =
      (Finset.univ.filter (fun x : ZMod r => orbMk Λ x = v)).card *
        (Finset.univ.filter (fun j : Fin k => orbMk Λ (rep v + R j) = u)).card := by
    rw [hcount u v, hcount v u, hbij]
  rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]

lemma m3_stationary_muOrb {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm_even : Even m) (hk : 1 ≤ k) (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) :
    (quotKernel Λ rep R).vecMul (muOrb Λ) = muOrb Λ := by
  ext v
  simp only [Matrix.vecMul, dotProduct]
  calc
    ∑ u : Orb r Λ, muOrb Λ u * quotKernel Λ rep R u v
        = ∑ u : Orb r Λ, muOrb Λ v * quotKernel Λ rep R v u :=
        Finset.sum_congr rfl fun u _ => m3_reversible Λ hm hm_even R hR_inv rep hrep u v
    _ = muOrb Λ v * ∑ u : Orb r Λ, quotKernel Λ rep R v u := (Finset.mul_sum _ _ _).symm
    _ = muOrb Λ v * 1 := by rw [quotKernel_row_sum Λ rep hk R v]
    _ = muOrb Λ v := mul_one _

lemma m3_cayleyChar_im_zero {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm_even : Even m) (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (a : ZMod r) :
    (cayleyChar R a).im = 0 := by
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  obtain ⟨σ, hσ⟩ := hR_inv negOne
  have hσ_neg : ∀ i : Fin k, R (σ i) = -R i := fun i => by
    simpa [negOne, mulUnit] using hσ i
  have hconj : star (cayleyChar R a) = cayleyChar R a := by
    rw [← cayleyChar_neg R a]
    unfold cayleyChar
    congr 1
    calc
      ∑ j : Fin k, addChar a (-R j) = ∑ j : Fin k, addChar a (R (σ j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hσ_neg j]
      _ = ∑ j : Fin k, addChar a (R j) := Equiv.sum_comp σ (fun j => addChar a (R j))
  have him : (star (cayleyChar R a)).im = (cayleyChar R a).im := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma symProj_mulUnit {r : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (F : ZMod r → ℂ)
    (g : Λ) (x : ZMod r) :
    symProj Λ F (mulUnit g x) = symProj Λ F x := by
  unfold symProj
  congr 1
  calc
    ∑ h : Λ, F (mulUnit h (mulUnit g x)) = ∑ h : Λ, F (mulUnit (h * g) x) :=
      Finset.sum_congr rfl fun h _ => by rw [mulUnit_mul]
    _ = ∑ h : Λ, F (mulUnit h x) := Equiv.sum_comp (Equiv.mulRight g) (fun h => F (mulUnit h x))

lemma m3_fourier_eigenvec {r k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (R : Fin k → ZMod r)
    (hR_inv : ∀ g : Λ, ∃ σ : Equiv.Perm (Fin k), ∀ i, R (σ i) = mulUnit g (R i))
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep) (a : ZMod r) :
    let fa (u : Orb r Λ) := symProj Λ (addChar a) (rep u)
    fa (orbMk Λ 0) = 1 ∧ (matC (quotKernel Λ rep R)).mulVec fa = cayleyChar R a • fa := by
  intro fa
  have hcard0 : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · dsimp only [fa]
    rw [rep_zero_eq_zero Λ hrep]
    unfold symProj
    simp [mulUnit_zero, addChar_zero_right]
  · ext u
    rw [matC_quotKernel_mulVec_eq_cayleyOp Λ rep R fa u]
    have hfa_mk : ∀ z : ZMod r, fa (orbMk Λ z) = symProj Λ (addChar a) z := by
      intro z
      dsimp only [fa]
      have horb : orbMk Λ (rep (orbMk Λ z)) = orbMk Λ z := hrep (orbMk Λ z)
      obtain ⟨g, hg⟩ := (orbMk_eq_iff Λ _ _).1 horb
      rw [← hg, symProj_mulUnit]
    have hstep : cayleyOp R (fun z => fa (orbMk Λ z)) (rep u) =
        cayleyChar R a * symProj Λ (addChar a) (rep u) := by
      simp_rw [hfa_mk]
      unfold cayleyOp symProj cayleyChar
      calc
        (∑ j : Fin k, (∑ g : Λ, addChar a (mulUnit g (rep u + R j))) / (Fintype.card Λ : ℂ)) / (k : ℂ)
            = ((∑ j : Fin k, ∑ g : Λ, addChar a (mulUnit g (rep u + R j))) / (Fintype.card Λ : ℂ)) / (k : ℂ) := by
            rw [← Finset.sum_div]
        _ = ((∑ g : Λ, ∑ j : Fin k, addChar a (mulUnit g (rep u) + mulUnit g (R j))) / (k : ℂ)) /
              (Fintype.card Λ : ℂ) := by
            rw [div_right_comm, Finset.sum_comm]
            congr 2
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
            rw [mulUnit_add]
        _ = (∑ g : Λ, addChar a (mulUnit g (rep u)) *
              ((∑ j : Fin k, addChar a (mulUnit g (R j))) / (k : ℂ))) / (Fintype.card Λ : ℂ) := by
            congr 1
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← mul_div_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => addChar_add a _ _
        _ = (∑ g : Λ, addChar a (mulUnit g (rep u)) *
              ((∑ j : Fin k, addChar a (R j)) / (k : ℂ))) / (Fintype.card Λ : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            congr 2
            obtain ⟨σ, hσ⟩ := hR_inv g
            calc
              ∑ j : Fin k, addChar a (mulUnit g (R j)) = ∑ j : Fin k, addChar a (R (σ j)) :=
                Finset.sum_congr rfl fun j _ => by rw [hσ j]
              _ = ∑ j : Fin k, addChar a (R j) := Equiv.sum_comp σ (fun j => addChar a (R j))
        _ = ((∑ j : Fin k, addChar a (R j)) / (k : ℂ)) *
              ((∑ g : Λ, addChar a (mulUnit g (rep u))) / (Fintype.card Λ : ℂ)) := by
            rw [← Finset.sum_mul, mul_comm, mul_div_assoc]
    simpa [fa, Pi.smul_apply, smul_eq_mul] using hstep

/-! ### Part 3: M3 `m×` 2-Cycle and `m²×` 4-Cycle Fruitless Identities -/

private lemma twistedWalk_two_cancel {r k : ℕ} {Λ : Subgroup (ZMod r)ˣ}
    (f : Fin k → ZMod r) (j₀ j₁ : Fin k) (g₁ : Λ) (z₀ : ZMod r)
    (hf : f j₁ = -(((g₁ : (ZMod r)ˣ) : ZMod r) * f j₀)) :
    let tw (t : ℕ) := if t % 2 = 0 then (g₁ : (ZMod r)ˣ) else (g₁⁻¹ : (ZMod r)ˣ)
    let idx (t : ℕ) := if t % 2 = 0 then j₀ else j₁
    twistedWalk (fun t => f (idx t)) tw z₀ 2 = z₀ := by
  intro tw idx
  have h0 : tw 0 = (g₁ : (ZMod r)ˣ) := by simp [tw]
  have h1 : tw 1 = (g₁⁻¹ : (ZMod r)ˣ) := by simp [tw]
  have hi0 : idx 0 = j₀ := by simp [idx]
  have hi1 : idx 1 = j₁ := by simp [idx]
  simp only [twistedWalk, h0, h1, hi0, hi1, hf]
  have hinv : (((g₁⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) * (((g₁ : (ZMod r)ˣ) : ZMod r)) = 1 := by
    simp
  calc
    (((g₁⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) *
        ((((g₁ : (ZMod r)ˣ) : ZMod r) * (z₀ + f j₀)) + -(((g₁ : (ZMod r)ˣ) : ZMod r) * f j₀))
        = ((((g₁⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) * (((g₁ : (ZMod r)ˣ) : ZMod r))) * z₀ := by ring
    _ = 1 * z₀ := by rw [hinv]
    _ = z₀ := one_mul z₀

private lemma twistedWalk_four_cancel {r k : ℕ} {Λ : Subgroup (ZMod r)ˣ}
    (f : Fin k → ZMod r) (j₀ j₁ j₂ j₃ : Fin k) (g₁ g₂ g₃ : Λ) (z₀ : ZMod r)
    (hf2 : f j₂ = -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * f j₀))
    (hf3 : f j₃ = -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * f j₁)) :
    let tw (t : ℕ) := match t % 4 with
      | 0 => (g₁ : (ZMod r)ˣ) | 1 => (g₂ : (ZMod r)ˣ) | 2 => (g₃ : (ZMod r)ˣ) | _ => ((g₃ * g₂ * g₁)⁻¹ : (ZMod r)ˣ)
    let idx (t : ℕ) := match t % 4 with | 0 => j₀ | 1 => j₁ | 2 => j₂ | _ => j₃
    twistedWalk (fun t => f (idx t)) tw z₀ 4 = z₀ := by
  intro tw idx
  have h0 : tw 0 = (g₁ : (ZMod r)ˣ) := rfl
  have h1 : tw 1 = (g₂ : (ZMod r)ˣ) := rfl
  have h2 : tw 2 = (g₃ : (ZMod r)ˣ) := rfl
  have h3 : tw 3 = ((g₃ * g₂ * g₁)⁻¹ : (ZMod r)ˣ) := rfl
  have hi0 : idx 0 = j₀ := rfl
  have hi1 : idx 1 = j₁ := rfl
  have hi2 : idx 2 = j₂ := rfl
  have hi3 : idx 3 = j₃ := rfl
  simp only [twistedWalk, h0, h1, h2, h3, hi0, hi1, hi2, hi3, hf2, hf3]
  have hinv : ((((g₃ * g₂ * g₁)⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) *
      (((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r)) = 1 := by
    have hmul : ((((g₃ * g₂ * g₁)⁻¹ : Λ) : (ZMod r)ˣ) * ((g₃ * g₂ * g₁ : Λ) : (ZMod r)ˣ)) = 1 := by
      exact_mod_cast inv_mul_cancel (g₃ * g₂ * g₁)
    simpa [Subgroup.coe_mul, Units.val_mul] using congrArg Units.val hmul
  calc
    ((((g₃ * g₂ * g₁)⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) *
        (((g₃ : (ZMod r)ˣ) : ZMod r) *
          (((g₂ : (ZMod r)ˣ) : ZMod r) *
            (((g₁ : (ZMod r)ˣ) : ZMod r) * (z₀ + f j₀) + f j₁) +
            -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * f j₀)) +
          -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * f j₁))
        = (((((g₃ * g₂ * g₁)⁻¹ : Λ) : (ZMod r)ˣ) : ZMod r) *
            (((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r))) * z₀ := by
          ring
    _ = 1 * z₀ := by rw [hinv]
    _ = z₀ := one_mul z₀

lemma m3_fruitless_2cycle {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm_even : Even m)
    (x₀ a₀ b₀ d : ZMod r) (c e : Fin k → ZMod r)
    (hce : ∀ g : Λ, ∀ i : Fin k, ∃ i' : Fin k, c i' = mulUnit g (c i) ∧ e i' = mulUnit g (e i))
    (j₀ : Fin k) (g₁ : Λ) :
    let R i := c i + d * e i
    ∃ j₁ : Fin k,
      let tw (t : ℕ) := if t % 2 = 0 then (g₁ : (ZMod r)ˣ) else (g₁⁻¹ : (ZMod r)ˣ)
      let idx (t : ℕ) := if t % 2 = 0 then j₀ else j₁
      twistedWalk (fun t => R (idx t)) tw x₀ 2 = x₀ ∧
      twistedWalk (fun t => c (idx t)) tw a₀ 2 = a₀ ∧
      twistedWalk (fun t => e (idx t)) tw b₀ 2 = b₀ := by
  intro R
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  obtain ⟨j₁, hc1, he1⟩ := hce (negOne * g₁) j₀
  have hval : ∀ z : ZMod r, mulUnit (negOne * g₁) z = -(((g₁ : (ZMod r)ˣ) : ZMod r) * z) := fun z => by
    simp [negOne, mulUnit]
  have hc1' : c j₁ = -(((g₁ : (ZMod r)ˣ) : ZMod r) * c j₀) := by rw [hc1, hval]
  have he1' : e j₁ = -(((g₁ : (ZMod r)ˣ) : ZMod r) * e j₀) := by rw [he1, hval]
  have hR1' : R j₁ = -(((g₁ : (ZMod r)ˣ) : ZMod r) * R j₀) := by
    dsimp only [R]; rw [hc1', he1']; ring
  exact ⟨j₁,
    twistedWalk_two_cancel R j₀ j₁ g₁ x₀ hR1',
    twistedWalk_two_cancel c j₀ j₁ g₁ a₀ hc1',
    twistedWalk_two_cancel e j₀ j₁ g₁ b₀ he1'⟩

lemma m3_fruitless_4cycle {r m k : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (hm : Fintype.card Λ = m) (hm_even : Even m)
    (x₀ a₀ b₀ d : ZMod r) (c e : Fin k → ZMod r)
    (hce : ∀ g : Λ, ∀ i : Fin k, ∃ i' : Fin k, c i' = mulUnit g (c i) ∧ e i' = mulUnit g (e i))
    (j₀ j₁ : Fin k) (g₁ g₂ g₃ : Λ) :
    let R i := c i + d * e i
    ∃ j₂ j₃ : Fin k,
      let tw (t : ℕ) := match t % 4 with
        | 0 => (g₁ : (ZMod r)ˣ) | 1 => (g₂ : (ZMod r)ˣ) | 2 => (g₃ : (ZMod r)ˣ) | _ => ((g₃ * g₂ * g₁)⁻¹ : (ZMod r)ˣ)
      let idx (t : ℕ) := match t % 4 with | 0 => j₀ | 1 => j₁ | 2 => j₂ | _ => j₃
      twistedWalk (fun t => R (idx t)) tw x₀ 4 = x₀ ∧
      twistedWalk (fun t => c (idx t)) tw a₀ 4 = a₀ ∧
      twistedWalk (fun t => e (idx t)) tw b₀ 4 = b₀ := by
  intro R
  let negOne : Λ := ⟨(-1 : (ZMod r)ˣ), neg_one_mem_of_even_card Λ (hm.symm ▸ hm_even)⟩
  obtain ⟨j₂, hc2, he2⟩ := hce (negOne * g₂ * g₁) j₀
  obtain ⟨j₃, hc3, he3⟩ := hce (negOne * g₃ * g₂) j₁
  have hval2 : ∀ z : ZMod r, mulUnit (negOne * g₂ * g₁) z =
      -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * z) := fun z => by
    simp [negOne, mulUnit, mul_assoc]
  have hval3 : ∀ z : ZMod r, mulUnit (negOne * g₃ * g₂) z =
      -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * z) := fun z => by
    simp [negOne, mulUnit, mul_assoc]
  have hc2' : c j₂ = -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * c j₀) := by
    rw [hc2, hval2]
  have he2' : e j₂ = -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * e j₀) := by
    rw [he2, hval2]
  have hR2' : R j₂ = -(((g₂ : (ZMod r)ˣ) : ZMod r) * ((g₁ : (ZMod r)ˣ) : ZMod r) * R j₀) := by
    dsimp only [R]; rw [hc2', he2']; ring
  have hc3' : c j₃ = -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * c j₁) := by
    rw [hc3, hval3]
  have he3' : e j₃ = -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * e j₁) := by
    rw [he3, hval3]
  have hR3' : R j₃ = -(((g₃ : (ZMod r)ˣ) : ZMod r) * ((g₂ : (ZMod r)ˣ) : ZMod r) * R j₁) := by
    dsimp only [R]; rw [hc3', he3']; ring
  exact ⟨j₂, j₃,
    twistedWalk_four_cancel R j₀ j₁ j₂ j₃ g₁ g₂ g₃ x₀ hR2' hR3',
    twistedWalk_four_cancel c j₀ j₁ j₂ j₃ g₁ g₂ g₃ a₀ hc2' hc3',
    twistedWalk_four_cancel e j₀ j₁ j₂ j₃ g₁ g₂ g₃ b₀ he2' he3'⟩

end
end QuotientRhoMixing
