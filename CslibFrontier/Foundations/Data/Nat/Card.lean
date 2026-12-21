/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib's `Mathlib/SetTheory/Cardinal/Finite.lean`, next to `Nat.card_sum`)

public import CslibFrontier.Init
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting subtypes of sums and fibers of composite maps

The elements of `β ⊕ γ` satisfying a predicate are those of `β` and those of `γ` that satisfy it
(`Cslib.ForMathlib.Nat.card_subtype_sum`); along a decomposition `α ≃ β ⊕ γ` the same count splits
a subtype of `α` (`Cslib.ForMathlib.Nat.card_subtype_eq_add_of_equiv_sum`).

## Main results

* `Cslib.ForMathlib.Nat.card_subtype_sum`: counting a subtype of a sum.
* `Cslib.ForMathlib.Nat.card_subtype_eq_add_of_equiv_sum`: counting a subtype along a decomposition
  into a sum.
* `Cslib.ForMathlib.Nat.card_fiber_comp`: counting a composite fiber with uniform multiplicity.
* `Cslib.ForMathlib.Nat.card_fiber_equiv`: each fiber of an equivalence has cardinality one.
-/

public section

namespace Cslib.ForMathlib.Nat

variable {α β γ : Type*} [Finite β] [Finite γ]

/-- The elements of `β ⊕ γ` satisfying `P` are those of `β` and those of `γ` that satisfy it. -/
theorem card_subtype_sum (P : β ⊕ γ → Prop) :
    Nat.card {x // P x} = Nat.card {b // P (.inl b)} + Nat.card {c // P (.inr c)} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr Equiv.subtypeSum

/-- Counting along a decomposition `α ≃ β ⊕ γ`: the elements satisfying `P` are those coming
from `β` and those coming from `γ`. -/
theorem card_subtype_eq_add_of_equiv_sum (e : α ≃ β ⊕ γ) (P : α → Prop) :
    Nat.card {a // P a} =
      Nat.card {b // P (e.symm (.inl b))} + Nat.card {c // P (e.symm (.inr c))} :=
  (Nat.card_congr (e.subtypeEquiv (q := fun x => P (e.symm x)) fun a => by
    rw [e.symm_apply_apply])).trans (card_subtype_sum _)

/-- Count the fiber of a composite at a single target. Only fibers of the first map
over that target need have the same cardinality. Infinite fibers have natural cardinality zero. -/
theorem card_fiber_comp {X Y Z : Type*} {f : X → Y} (g : Y → Z) (z : Z) {a : ℕ}
    (hf : ∀ y, g y = z → Nat.card {x // f x = y} = a) :
    Nat.card {x // (g ∘ f) x = z} = a * Nat.card {y // g y = z} := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (q := fun y => g y = z)
    (p := fun x => (g ∘ f) x = z) fun _ => Iff.rfl)]
  by_cases h : ∀ y : {y // g y = z}, Finite {x // f x = y.val}
  · let e (y : {y // g y = z}) : {x // f x = y.val} ≃ Fin a :=
      letI := Fintype.ofFinite {x // f x = y.val}
      Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card.symm).trans (hf y y.property))
    rw [Nat.card_congr (Equiv.sigmaCongrRight e), Nat.card_congr (Equiv.sigmaEquivProd _ _),
      Nat.card_prod, Nat.card_fin, Nat.mul_comm]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Infinite {x // f x = y.val} := ⟨hy⟩
  have : Infinite (Σ u : {u // g u = z}, {x // f x = u.val}) :=
    Infinite.of_injective (Sigma.mk y) sigma_mk_injective
  rw [← hf y y.property, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, zero_mul]

/-- Every fiber of an equivalence consists of exactly one element. -/
theorem card_fiber_equiv {X Y : Type*} (e : X ≃ Y) (v : Y) : Nat.card {u // e u = v} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨e.symm v, e.apply_symm_apply v⟩,
    fun u => Subtype.ext (e.eq_symm_apply.mpr u.property)⟩

end Cslib.ForMathlib.Nat
