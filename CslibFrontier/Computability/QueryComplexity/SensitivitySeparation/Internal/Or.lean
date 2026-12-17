/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Defs
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Computability.QueryComplexity.OrBlocks
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Basic
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Composition

/-!
# Superquadratic sensitivity separation: OR

The disjunction `orBits` of finitely many Boolean values and `orCopies f`, the disjunction of
independent copies of a Boolean function `f`. When `f` rejects the all-false input, `orCopies f`
multiplies block sensitivity at the all-false input by the number of copies while keeping
sensitivity within `max (Fintype.card K * S₀) S₁`, where `S₀` and `S₁` bound the sensitivity of `f`
on rejected and accepted inputs.

## Main definitions

* `orBits`: disjunction of a finite family of Boolean values.
* `orCopies`: disjunction of `Fintype.card K` independent copies of `f`.

## Main results

* `orCopies_eq_true`, `orCopies_eq_false`: evaluation of `orCopies f`.
* `sensitivity_orCopies_le`: sensitivity bound for `orCopies f` in terms of the two side
  sensitivities of `f`.
* `card_le_blockSensitivityAt_orBits_zero`: `orBits` has block sensitivity at least `Fintype.card K`
  at the all-false input.
* `blockSensitivityAt_orCopies_zero`: the block sensitivity of `orCopies f` at the all-false input
  is at least `Fintype.card K` times that of `f`.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Combinatorics/Sensitivity/Or.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

variable {I K : Type} [Fintype K]

/-- Disjunction of a finite family of Boolean values. -/
def orBits (x : K → Bool) : Bool := decide (∃ k, x k = true)

/-- `orBits x` is true iff some coordinate of `x` is true. -/
@[simp] theorem orBits_eq_true (x : K → Bool) : orBits x = true ↔ ∃ k, x k = true := by
  simp [orBits]

/-- `orBits x` is false iff every coordinate of `x` is false. -/
@[simp] theorem orBits_eq_false (x : K → Bool) : orBits x = false ↔ ∀ k, x k = false := by
  simp [orBits]

/-- The OR of the all-false vector is `false`. -/
@[simp] theorem orBits_zero : orBits (fun _ : K => false) = false := by
  simp [orBits]

/-- If some coordinate `j ≠ i` of `x` is true, then flipping coordinate `i` does not change
`orBits x`. -/
private theorem orBits_flip_of_witness [DecidableEq K] (x : K → Bool) {i j : K}
    (hji : j ≠ i) (hj : x j = true) : orBits (BitString.flipOn {i} x) = orBits x := by
  rw [(orBits_eq_true x).mpr ⟨j, hj⟩]
  exact (orBits_eq_true _).mpr ⟨j, by rw [BitString.flipOn_singleton_of_ne hji x, hj]⟩

/-- Disjunction of independent copies of a Boolean function. -/
@[nospecialize, noinline] def orCopies (f : (I → Bool) → Bool) : (K × I → Bool) → Bool :=
  compose orBits f

/-- `orCopies f x` is true iff some copy of `f` accepts its slice of `x`. -/
@[simp] theorem orCopies_eq_true (f : (I → Bool) → Bool) (x : K × I → Bool) :
    orCopies f x = true ↔ ∃ k, f (fun i => x (k, i)) = true := by
  simp [orCopies]

/-- `orCopies f x` is false iff every copy of `f` rejects its slice of `x`. -/
@[simp] theorem orCopies_eq_false (f : (I → Bool) → Bool) (x : K × I → Bool) :
    orCopies f x = false ↔ ∀ k, f (fun i => x (k, i)) = false := by
  simp [orCopies]

/-- If `f` rejects the all-false input, then so does `orCopies f`. -/
theorem orCopies_zero (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false) :
    orCopies (K := K) f (fun _ => false) = false := by
  rw [orCopies, compose_zero _ _ hf, orBits_zero]

variable [Fintype I]

/-- If `f` has sensitivity at most `S₀` at every rejected input and at most `S₁` at every accepted
input, then `sensitivity (orCopies f) ≤ max (Fintype.card K * S₀) S₁`. -/
theorem sensitivity_orCopies_le (f : (I → Bool) → Bool) (S₀ S₁ : ℕ)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ S₀)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ S₁) :
    sensitivity (orCopies (K := K) f) ≤ max (Fintype.card K * S₀) S₁ := by
  classical
  refine sensitivity_le _ fun x => ?_
  change sensitivityAt (compose orBits f) x ≤ _
  rw [sensitivityAt_compose]
  let y : K → Bool := fun k => f (fun a => x (k, a))
  refine BitString.sum_le_max_of_or y _ (fun i => sensitivityAt f (fun a => x (i, a)))
    (fun j hj i hi => ?_) (fun i hi => h₀ _ hi) (fun i hi => h₁ _ hi)
  by_contra hij
  exact (Finset.mem_filter.mp hi).2
    (orBits_flip_of_witness y (Ne.symm (by simpa only [Finset.mem_singleton] using hij)) hj)

/-- The block sensitivity of `orBits` at the all-false input is at least `Fintype.card K`. -/
theorem card_le_blockSensitivityAt_orBits_zero :
    Fintype.card K ≤ blockSensitivityAt (orBits (K := K)) (fun _ => false) := by
  classical
  refine le_blockSensitivityAt_of_family orBits (fun _ => false) (fun k : K => {k})
    (fun _ => by simp)
    (fun _ _ hkl => by simpa using hkl) fun k => ?_
  simp [(orBits_eq_true (BitString.flipOn {k} fun _ : K => false)).mpr ⟨k, by simp⟩]

/-- If `f` rejects the all-false input, then `Fintype.card K` times the block sensitivity of `f` at
the all-false input is at most the block sensitivity of `orCopies f` there. -/
theorem blockSensitivityAt_orCopies_zero (f : (I → Bool) → Bool)
    (hf : f (fun _ => false) = false) :
    Fintype.card K * blockSensitivityAt f (fun _ => false) ≤
      blockSensitivityAt (orCopies (K := K) f) (fun _ => false) := by
  exact (Nat.mul_le_mul_right _ card_le_blockSensitivityAt_orBits_zero).trans
    (blockSensitivityAt_compose_zero_le orBits f hf)

end Cslib.QueryComplexity.SensitivitySeparation.Internal
