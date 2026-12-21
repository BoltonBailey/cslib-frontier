/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Extreme elements of uniform random orders

For any finite set `S` of size `k > 0` in `α` and any finite linear order `β`, a bijection
`σ : α ≃ β` puts each element `u ∈ S` least among `S` for exactly a `1 / k` fraction of all
bijections (`card_filter_least_mul_card`). By transposition symmetry, swapping `u` and `v`
in `α` gives a bijection between the orders putting `u` least and those putting `v` least.
Since every order has a unique minimum on the nonempty set `S`, these fibers partition `α ≃ β`.

The dual statements for greatest elements (`card_filter_greatest_mul_card`) and for permutations
(`card_filter_perm_least_mul_card`, `card_filter_perm_greatest_mul_card`,
`card_filter_perm_symm_greatest_mul_card`) follow immediately.

## Main results

* `Cslib.Probability.card_filter_least_mul_card`: each `u ∈ S` is minimal on `S` for a `1 / #S`
  fraction of the bijections `α ≃ β`.
* `Cslib.Probability.card_filter_greatest_mul_card`: each `u ∈ S` is maximal on `S` for a `1 / #S`
  fraction of the bijections `α ≃ β`.
* `Cslib.Probability.card_filter_perm_least_mul_card`,
  `Cslib.Probability.card_filter_perm_greatest_mul_card`,
  `Cslib.Probability.card_filter_perm_symm_greatest_mul_card`: permutation specializations.
-/

public section

open Finset

namespace Cslib.Probability

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [LinearOrder β]

/-- In a uniform random bijection `σ : α ≃ β` into a linear order `β`, each element of a nonempty
subset `S ⊆ α` is the least element of `S` for exactly a `1 / |S|` fraction of the bijections. -/
theorem card_filter_least_mul_card {S : Finset α} {u : α} (hu : u ∈ S) :
    (univ.filter fun σ : α ≃ β => ∀ w ∈ S, w ≠ u → σ u < σ w).card * S.card =
      Fintype.card (α ≃ β) := by
  set E : α → Finset (α ≃ β) := fun x => univ.filter fun σ => ∀ w ∈ S, w ≠ x → σ x < σ w
  have heq : ∀ x ∈ S, (E x).card = (E u).card := fun x hx =>
    card_equiv (Equiv.equivCongr (Equiv.swap x u) (Equiv.refl _)) fun σ => by
      simp only [E, mem_filter, mem_univ, true_and, Equiv.equivCongr_apply_apply,
        Equiv.refl_apply, Equiv.symm_swap, Equiv.swap_apply_right]
      refine (Equiv.swap x u).forall_congr fun w => ?_
      have hmem : Equiv.swap x u w ∈ S ↔ w ∈ S := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> simp_all
      simp [hmem, Equiv.swap_apply_eq_iff]
  have hcover : (univ : Finset (α ≃ β)) = S.biUnion E := by
    ext σ
    simp only [E, mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image σ ⟨u, hu⟩
    exact ⟨x, hx, fun w hw hwx => lt_of_le_of_ne (hmin w hw) fun h => hwx (σ.injective h).symm⟩
  have hdisj : (S : Set α).PairwiseDisjoint E := fun x _ y _ hxy =>
    disjoint_left.2 fun σ hx hy => by
      simp only [E, mem_filter, mem_univ, true_and] at hx hy
      exact lt_asymm (hx y ‹_› hxy.symm) (hy x ‹_› hxy)
  change (E u).card * S.card = _
  rw [← card_univ, hcover, card_biUnion hdisj, sum_congr rfl heq, sum_const, mul_comm]
  rfl

/-- In a uniform random bijection `σ : α ≃ β` into a linear order `β`, each element of a nonempty
subset `S ⊆ α` is the greatest element of `S` for exactly a `1 / |S|` fraction of the bijections. -/
theorem card_filter_greatest_mul_card {S : Finset α} {u : α} (hu : u ∈ S) :
    (univ.filter fun σ : α ≃ β => ∀ w ∈ S, w ≠ u → σ w < σ u).card * S.card =
      Fintype.card (α ≃ β) := by
  let e : (α ≃ β) ≃ (α ≃ OrderDual β) := Equiv.equivCongr (Equiv.refl α) OrderDual.toDual
  rw [card_equiv (t := univ.filter fun σ : α ≃ OrderDual β => ∀ w ∈ S, w ≠ u → σ u < σ w) e
    fun σ => by simp [e], card_filter_least_mul_card (β := OrderDual β) hu]
  exact Fintype.card_congr e

omit [Fintype β] [DecidableEq β] [LinearOrder β] in
/-- In a uniform random permutation of a finite linear order `α`, each element of a nonempty
subset `S` is least among `S` for a `1 / |S|` fraction of the permutations. -/
theorem card_filter_perm_least_mul_card [LinearOrder α] {S : Finset α} {u : α} (hu : u ∈ S) :
    (univ.filter fun σ : Equiv.Perm α => ∀ w ∈ S, w ≠ u → σ u < σ w).card * S.card =
      (Fintype.card α).factorial := by
  simpa only [Fintype.card_perm] using card_filter_least_mul_card (β := α) hu

omit [Fintype β] [DecidableEq β] [LinearOrder β] in
/-- In a uniform random permutation of a finite linear order `α`, each element of a nonempty
subset `S` is greatest among `S` for a `1 / |S|` fraction of the permutations. -/
theorem card_filter_perm_greatest_mul_card [LinearOrder α] {S : Finset α} {u : α} (hu : u ∈ S) :
    (univ.filter fun σ : Equiv.Perm α => ∀ w ∈ S, w ≠ u → σ w < σ u).card * S.card =
      (Fintype.card α).factorial := by
  simpa only [Fintype.card_perm] using card_filter_greatest_mul_card (β := α) hu

omit [Fintype β] [DecidableEq β] [LinearOrder β] in
/-- In a uniform random permutation of a finite linear order `α`, each element of a nonempty
subset `S` is mapped to the greatest position by its inverse for a `1 / |S|` fraction of the
permutations. -/
theorem card_filter_perm_symm_greatest_mul_card [LinearOrder α] {S : Finset α} {u : α}
    (hu : u ∈ S) :
    (univ.filter fun π : Equiv.Perm α => ∀ w ∈ S, w ≠ u → π.symm w < π.symm u).card * S.card =
      (Fintype.card α).factorial := by
  rw [card_equiv (t := univ.filter fun σ : Equiv.Perm α => ∀ w ∈ S, w ≠ u → σ w < σ u)
    (Equiv.symmEquiv α α) fun π => by simp [Equiv.symmEquiv]]
  exact card_filter_perm_greatest_mul_card hu

end Cslib.Probability
