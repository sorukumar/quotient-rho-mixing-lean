/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `1 - 1/r` Discrete-Log Recovery Across `Λ`-Twists

Proves that for any section `rep : Orb r Λ → ZMod r`, any addend coefficients `c e : Fin k → ZMod r`,
any secret discrete log `d : ZMod r`, any hash `h : Orb r Λ → Fin k`, and any between-trail collision
`rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ α)) t₁ =
 rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ β)) t₂` (`α ≠ β`),
the tracked coefficients `(a_t, b_t)` recover `d` with exact probability `1 - 1 / r` over uniformly
random `b₀ : Fin M → ZMod r`.
-/

@[expose] public section

namespace QuotientRhoMixing

open scoped BigOperators Classical
noncomputable section

/-- For a valid section `rep`, `canTwist Λ rep y` moves `y` to `rep (orbMk Λ y)`. -/
lemma canTwist_spec {r : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (hrep : isSection Λ rep) (y : ZMod r) :
    mulUnit (canTwist Λ rep y) y = rep (orbMk Λ y) := by
  have hex : ∃ g : Λ, mulUnit g y = rep (orbMk Λ y) := by
    have hEq : orbMk Λ y = orbMk Λ (rep (orbMk Λ y)) := (hrep (orbMk Λ y)).symm
    exact (orbMk_eq_iff_symm Λ y (rep (orbMk Λ y))).1 hEq
  unfold canTwist
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Cumulative `Λ`-twist along a trail starting at `x₀` (independent of `b₀`). -/
private def cumTwist {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (x₀ : ZMod r) : ℕ → Λ
  | 0 => canTwist Λ rep x₀
  | t + 1 =>
    let u := rhoTrail Λ rep R h (orbMk Λ x₀) t
    let g := canTwist Λ rep (rep u + R (h u))
    g * cumTwist Λ rep R h x₀ t

/-- Cumulative additive shift on the `b`-coordinate along a trail (independent of `b₀`). -/
private def cumShiftB {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k) (x₀ : ZMod r) : ℕ → ZMod r
  | 0 => 0
  | t + 1 =>
    let R : Fin k → ZMod r := fun j => c j + d * e j
    let u := rhoTrail Λ rep R h (orbMk Λ x₀) t
    let g := canTwist Λ rep (rep u + R (h u))
    mulUnit g (cumShiftB Λ rep c e d h x₀ t + e (h u))

private lemma mulUnit_add {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (x y : ZMod r) :
    mulUnit g (x + y) = mulUnit g x + mulUnit g y := by
  simp [mulUnit, mul_add]

private lemma mulUnit_mul_left {r : ℕ} {Λ : Subgroup (ZMod r)ˣ} (g : Λ) (d y : ZMod r) :
    d * mulUnit g y = mulUnit g (d * y) := by
  simp [mulUnit]
  ring

private lemma rhoTrail_succ {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ) (rep : Orb r Λ → ZMod r)
    (R : Fin k → ZMod r) (h : Orb r Λ → Fin k) (u₀ : Orb r Λ) (t : ℕ) :
    rhoTrail Λ rep R h u₀ (t + 1) =
      orbMk Λ (rep (rhoTrail Λ rep R h u₀ t) + R (h (rhoTrail Λ rep R h u₀ t))) := by
  simp [rhoTrail, rhoStep, Function.iterate_succ_apply']

/-- Invariant and affine-in-`b₀` representation of `trackedAB`. -/
private lemma trackedAB_invariant_and_affine {r k : ℕ} (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k) (x₀ b₀ : ZMod r) :
    ∀ t : ℕ,
      let R : Fin k → ZMod r := fun j => c j + d * e j
      let ab := trackedAB Λ rep c e d h (x₀ - d * b₀) b₀ t
      ab.1 + d * ab.2 = rep (rhoTrail Λ rep R h (orbMk Λ x₀) t) ∧
      ab.2 = mulUnit (cumTwist Λ rep R h x₀ t) b₀ + cumShiftB Λ rep c e d h x₀ t := by
  intro t
  induction t with
  | zero =>
    dsimp only [trackedAB, rhoTrail, Function.iterate_zero, id_eq, cumTwist, cumShiftB]
    have hlin : (x₀ - d * b₀) + d * b₀ = x₀ := by ring
    rw [hlin]
    constructor
    · rw [mulUnit_mul_left, ← mulUnit_add, hlin, canTwist_spec Λ rep hrep x₀]
    · simp
  | succ t ih =>
    rcases ih with ⟨ih_lin, ih_b⟩
    set R : Fin k → ZMod r := fun j => c j + d * e j
    set u := rhoTrail Λ rep R h (orbMk Λ x₀) t
    set ab := trackedAB Λ rep c e d h (x₀ - d * b₀) b₀ t
    have hx : ab.1 + d * ab.2 = rep u := ih_lin
    have hu : orbMk Λ (ab.1 + d * ab.2) = u := by
      rw [hx, hrep u]
    have hj : h (orbMk Λ (ab.1 + d * ab.2)) = h u := congrArg h hu
    have hstep_arg : (ab.1 + d * ab.2) + (c (h (orbMk Λ (ab.1 + d * ab.2))) +
        d * e (h (orbMk Λ (ab.1 + d * ab.2)))) = rep u + R (h u) := by
      rw [hj, hx]
    dsimp only [trackedAB]
    rw [hstep_arg, hj]
    constructor
    · have hcomb : (ab.1 + c (h u)) + d * (ab.2 + e (h u)) = rep u + R (h u) := by
        calc
          (ab.1 + c (h u)) + d * (ab.2 + e (h u))
              = (ab.1 + d * ab.2) + (c (h u) + d * e (h u)) := by ring
          _ = rep u + R (h u) := by rw [hx]
      rw [mulUnit_mul_left, ← mulUnit_add, hcomb, canTwist_spec Λ rep hrep (rep u + R (h u)),
        rhoTrail_succ]
    · dsimp only [cumTwist, cumShiftB]
      rw [ih_b]
      rw [add_assoc, mulUnit_add, ← mulUnit_mul]

/-- Exact `1 - 1/r` recovery probability over uniform `b₀ : Fin M → ZMod r` for any fixed `h`
and any between-trail collision `α ≠ β`. -/
theorem dlog_exact_recovery_prob {r k M : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (rep : Orb r Λ → ZMod r) (hrep : isSection Λ rep)
    (c e : Fin k → ZMod r) (d : ZMod r) (h : Orb r Λ → Fin k)
    (x₀ : Fin M → ZMod r) (α β : Fin M) (hαβ : α ≠ β) (t₁ t₂ : ℕ)
    (hcoll : rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ α)) t₁ =
      rhoTrail Λ rep (fun j => c j + d * e j) h (orbMk Λ (x₀ β)) t₂) :
    unifProb (fun b₀ : Fin M → ZMod r =>
      dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂) = 1 - 1 / (r : ℝ) := by
  set R : Fin k → ZMod r := fun j => c j + d * e j
  set Λ₁ : Λ := cumTwist Λ rep R h (x₀ α) t₁
  set Λ₂ : Λ := cumTwist Λ rep R h (x₀ β) t₂
  set Δ₁ : ZMod r := cumShiftB Λ rep c e d h (x₀ α) t₁
  set Δ₂ : ZMod r := cumShiftB Λ rep c e d h (x₀ β) t₂
  have hr_pos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr_pos.ne'
  have hiff : ∀ b₀ : Fin M → ZMod r,
      dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂ ↔
        b₀ β ≠ mulUnit Λ₂⁻¹ (mulUnit Λ₁ (b₀ α) + Δ₁ - Δ₂) := by
    intro b₀
    have h1 := trackedAB_invariant_and_affine Λ rep hrep c e d h (x₀ α) (b₀ α) t₁
    have h2 := trackedAB_invariant_and_affine Λ rep hrep c e d h (x₀ β) (b₀ β) t₂
    dsimp only [dlogRecovers]
    set ab₁ := trackedAB Λ rep c e d h (x₀ α - d * b₀ α) (b₀ α) t₁
    set ab₂ := trackedAB Λ rep c e d h (x₀ β - d * b₀ β) (b₀ β) t₂
    have hlin_eq : ab₁.1 + d * ab₁.2 = ab₂.1 + d * ab₂.2 := by
      rw [h1.1, h2.1, hcoll]
    have hsub_eq : ab₁.1 - ab₂.1 = d * (ab₂.2 - ab₁.2) := by
      linear_combination hlin_eq
    have hb_eq_iff : ab₂.2 = ab₁.2 ↔ b₀ β = mulUnit Λ₂⁻¹ (mulUnit Λ₁ (b₀ α) + Δ₁ - Δ₂) := by
      rw [h1.2, h2.2]
      constructor
      · intro heq
        have hstep : mulUnit Λ₂ (b₀ β) = mulUnit Λ₁ (b₀ α) + Δ₁ - Δ₂ := by
          linear_combination heq
        have hstep' := congrArg (mulUnit Λ₂⁻¹) hstep
        simpa [← mulUnit_mul, mulUnit_one] using hstep'
      · intro heq
        rw [heq, ← mulUnit_mul, mul_inv_cancel, mulUnit_one]
        ring
    constructor
    · intro hrec
      exact mt hb_eq_iff.2 hrec.1
    · intro hne
      have hne_b : ab₂.2 ≠ ab₁.2 := mt hb_eq_iff.1 hne
      refine ⟨hne_b, ?_⟩
      have hsub_ne : ab₂.2 - ab₁.2 ≠ 0 := sub_ne_zero.2 hne_b
      rw [hsub_eq, mul_assoc, mul_inv_cancel₀ hsub_ne, mul_one]
  let splitEquiv : (Fin M → ZMod r) ≃ ZMod r × ({i : Fin M // i ≠ β} → ZMod r) :=
    { toFun := fun b => (b β, fun i => b i.1)
      invFun := fun p i => if hi : i = β then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun b => by
        funext i
        by_cases hi : i = β
        · subst hi; simp
        · simp [hi]
      right_inv := fun p => by
        rcases p with ⟨z, f⟩
        refine Prod.ext (by simp) ?_
        funext i
        simp [i.2] }
  let target : ({i : Fin M // i ≠ β} → ZMod r) → ZMod r :=
    fun f => mulUnit Λ₂⁻¹ (mulUnit Λ₁ (f ⟨α, hαβ⟩) + Δ₁ - Δ₂)
  have hcard_filter :
      (Finset.univ.filter (fun b₀ : Fin M → ZMod r =>
        dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂)).card =
      (r - 1) * Fintype.card ({i : Fin M // i ≠ β} → ZMod r) := by
    have h1 : (Finset.univ.filter (fun b₀ : Fin M → ZMod r =>
        dlogRecovers Λ rep c e d h (x₀ α) (b₀ α) (x₀ β) (b₀ β) t₁ t₂)).card =
      (Finset.univ.filter (fun p : ZMod r × ({i : Fin M // i ≠ β} → ZMod r) =>
        p.1 ≠ target p.2)).card := by
      refine Finset.card_bij (fun b₀ _ => splitEquiv b₀) ?_ ?_ ?_
      · intro b₀ hb₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₀ ⊢
        exact (hiff b₀).1 hb₀
      · intro b₁ _ b₂ _ heq
        exact splitEquiv.injective heq
      · intro p hp
        refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hiff]
        simpa [splitEquiv, target, hαβ] using hp
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    have hinner : ∀ f : {i : Fin M // i ≠ β} → ZMod r,
        (∑ z : ZMod r, if z ≠ target f then 1 else 0) = r - 1 := by
      intro f
      rw [← Finset.card_filter]
      have hset : Finset.univ.filter (fun z : ZMod r => z ≠ target f) =
          Finset.univ.erase (target f) := by
        ext z; simp [Finset.mem_erase]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard_total :
      Fintype.card (Fin M → ZMod r) =
        r * Fintype.card ({i : Fin M // i ≠ β} → ZMod r) := by
    calc
      Fintype.card (Fin M → ZMod r)
          = Fintype.card (ZMod r × ({i : Fin M // i ≠ β} → ZMod r)) :=
              Fintype.card_congr splitEquiv
      _ = Fintype.card (ZMod r) * Fintype.card ({i : Fin M // i ≠ β} → ZMod r) :=
              Fintype.card_prod _ _
      _ = r * Fintype.card ({i : Fin M // i ≠ β} → ZMod r) := by rw [ZMod.card]
  have hrest_pos : (0 : ℝ) < (Fintype.card ({i : Fin M // i ≠ β} → ZMod r) : ℝ) := by
    have : Nonempty ({i : Fin M // i ≠ β} → ZMod r) := ⟨fun _ => 0⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  unfold unifProb
  rw [hcard_filter, hcard_total]
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  push_cast
  rw [hr1]
  field_simp [hr_ne, hrest_pos.ne']

end
end QuotientRhoMixing
