/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor

/-!
# Lifting a fractional query partition to rectangles

For an arbitrary Boolean gadget, fix the smaller player's letters on the coordinates
constrained by a partial assignment. The other player can then check the required bits.
This partitions the lifted subcube into rectangles without a balance or mixing hypothesis.

## Main results

* `partition_upper` preserves the query partition's normalization, answers and error.
  Each coordinate fixed by a query term multiplies its cost by the smaller alphabet size.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype Y] in
private theorem fix_rows (G : X → Y → Bool) (τ : Fin n → Option Bool) :
    ∃ (A : Fin (Fintype.card X ^ width τ) → Set (Fin n → X))
      (B : Fin (Fintype.card X ^ width τ) → Set (Fin n → Y)),
      ∀ (x : Fin n → X) (y : Fin n → Y) (w : ℝ),
        (∑ i, (A i ×ˢ B i).indicator (fun _ => w) (x, y)) =
          w * subcube τ (fun j => G (x j) (y j)) := by
  classical
  let S := univ.filter fun j => (τ j).isSome
  let e : (S → X) ≃ Fin (Fintype.card X ^ width τ) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_coe, S, width])
  let restrict (x : Fin n → X) : S → X := fun j => x j
  refine ⟨fun i => {x | e (restrict x) = i},
    fun i => {y | ∀ j : S, τ j = some (G (e.symm i j) (y j))}, ?_⟩
  intro x y w
  have h : (∀ j : S, τ j = some (G (x j) (y j))) ↔
      ∀ j, τ j = none ∨ τ j = some (G (x j) (y j)) := by
    constructor
    · intro hh j
      by_cases hj : τ j = none
      · exact Or.inl hj
      · have hs := Option.isSome_iff_ne_none.mpr hj
        exact Or.inr (hh ⟨j, mem_filter.mpr ⟨mem_univ j, hs⟩⟩)
    · intro hh j
      exact (hh j).resolve_left (Option.isSome_iff_ne_none.mp (mem_filter.mp j.property).2)
  rw [sum_eq_single_of_mem (e (restrict x)) (mem_univ _)]
  · simp only [Set.indicator_apply, Set.mem_prod, Set.mem_ofPred_eq, Equiv.symm_apply_apply,
      restrict, true_and, h, subcube, mul_ite, mul_one, mul_zero, eq_self]
  · intro i _ hi
    simp [Ne.symm hi]

private theorem fix_smaller (G : X → Y → Bool) (τ : Fin n → Option Bool) :
    ∃ (A : Fin (min (Fintype.card X) (Fintype.card Y) ^ width τ) → Set (Fin n → X))
      (B : Fin (min (Fintype.card X) (Fintype.card Y) ^ width τ) → Set (Fin n → Y)),
      ∀ (x : Fin n → X) (y : Fin n → Y) (w : ℝ),
        (∑ i, (A i ×ˢ B i).indicator (fun _ => w) (x, y)) =
          w * subcube τ (fun j => G (x j) (y j)) := by
  classical
  rcases le_total (Fintype.card X) (Fintype.card Y) with h | h
  · rw [min_eq_left h]
    exact fix_rows G τ
  rw [min_eq_right h]
  obtain ⟨B, A, hAB⟩ := fix_rows (flip G) τ
  refine ⟨A, B, fun x y w => ?_⟩
  simpa only [Set.indicator_apply, Set.mem_prod, and_comm, flip] using hAB y x w

/-- The reverse partition inequality at the level of feasible solutions. The label
of a rectangle is the first component of its index. All refinements of a valid
label stay valid. The construction retains empty rectangles, so the cost identity
is exact even when some prescribed gadget values have empty fibers. -/
theorem partition_upper {ι : Type*} [Fintype ι] (G : X → Y → Bool)
    (D : Set (Fin n → Bool)) (valid : (Fin n → Bool) → Finset ι) (ε : ℝ)
    (c : ι → (Fin n → Option Bool) → ℝ) (hc : ∀ j τ, 0 ≤ c j τ)
    (hnorm : ∀ z, (∑ j, ∑ τ, c j τ * subcube τ z) = 1)
    (hsucc : ∀ z ∈ D, 1 - ε ≤ ∑ j ∈ valid z, ∑ τ, c j τ * subcube τ z) :
    ∃ (κ : Type) (_ : Fintype κ) (A : ι × κ → Set (Fin n → X))
      (B : ι × κ → Set (Fin n → Y)) (w : ι × κ → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ x y, (∑ i, (A i ×ˢ B i).indicator (fun _ => w i) (x, y)) = 1) ∧
      (∀ x y, (fun j => G (x j) (y j)) ∈ D →
        1 - ε ≤ ∑ i ∈ valid (fun j => G (x j) (y j)) ×ˢ univ,
          (A i ×ˢ B i).indicator (fun _ => w i) (x, y)) ∧
      (∑ i, w i) = ∑ j, ∑ τ,
        (↑(min (Fintype.card X) (Fintype.card Y)) : ℝ) ^ width τ * c j τ := by
  classical
  let s := min (Fintype.card X) (Fintype.card Y)
  let κ := Σ τ : Fin n → Option Bool, Fin (s ^ width τ)
  choose A B hAB using fun τ : Fin n → Option Bool => fix_smaller G τ
  let left : ι × κ → Set (Fin n → X) := fun (_, ⟨τ, k⟩) => A τ k
  let right : ι × κ → Set (Fin n → Y) := fun (_, ⟨τ, k⟩) => B τ k
  let w : ι × κ → ℝ := fun (j, ⟨τ, _⟩) => c j τ
  have hsum (j : ι) (x : Fin n → X) (y : Fin n → Y) :
      (∑ k : κ, (left (j, k) ×ˢ right (j, k)).indicator (fun _ => w (j, k)) (x, y)) =
        ∑ τ, c j τ * subcube τ (fun i => G (x i) (y i)) := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun τ _ => hAB τ x y (c j τ)
  refine ⟨κ, inferInstance, left, right, w, fun ⟨j, τ, _⟩ => hc j τ, ?_, ?_, ?_⟩
  · intro x y
    rw [Fintype.sum_prod_type]
    simp only [hsum, hnorm]
  · intro x y h
    rw [sum_product]
    simp only [hsum]
    exact hsucc _ h
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_sigma]
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, s]

end Cslib.Communication.Conical
