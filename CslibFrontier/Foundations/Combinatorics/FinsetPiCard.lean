/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Finset` cardinality of filtered function spaces)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Cardinality of Coordinatewise-Filtered Function Spaces

Exact cardinality formulas for functions `f : ι → α` constrained by a coordinatewise predicate on
a subset `S : Finset ι` and unconstrained outside `S`:

* `Cslib.ForMathlib.Finset.card_filter_pi_on`:
  `#{f : ι → α | ∀ j ∈ S, P (f j)} = #{c | P c} ^ #S * |α| ^ (|ι| - #S)`.
* `Cslib.ForMathlib.Finset.card_filter_forall_ne`: specialization to `P := (· ≠ a)`.
* `Cslib.ForMathlib.Finset.card_filter_forall_eq`: specialization to `P := (· = a)`.
-/

public section

namespace Cslib.ForMathlib.Finset

/-- Exact cardinality of functions `f : ι → α` satisfying a coordinatewise predicate `P` on `S`:
`#{f : ι → α | ∀ j ∈ S, P (f j)} = #{c : α | P c} ^ #S * |α| ^ (|ι| - #S)`. -/
theorem card_filter_pi_on {ι α : Type*} [Fintype ι] [Fintype α] [Fintype (ι → α)]
    (S : Finset ι) (P : α → Prop) [DecidablePred P]
    [DecidablePred fun f : ι → α => ∀ j ∈ S, P (f j)] :
    (Finset.univ.filter fun f : ι → α => ∀ j ∈ S, P (f j)).card =
      (Finset.univ.filter P).card ^ S.card * (Fintype.card α) ^ (Fintype.card ι - S.card) := by
  classical
  have hpi : (Finset.univ.filter fun f : ι → α => ∀ j ∈ S, P (f j)).card =
      ∏ j : ι, (Finset.univ.filter fun c : α => j ∈ S → P c).card := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun j c => j ∈ S → P c)), Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ => Fintype.card_subtype _
  rw [hpi, ← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => (Finset.univ.filter P).card)
      fun j hj => by congr 1; ext c; simp [hj], Finset.prod_const]
  · rw [Finset.prod_congr rfl (g := fun _ => Fintype.card α) fun j hj => by
      have h : (Finset.univ.filter fun c : α => j ∈ S → P c) = Finset.univ := by
        ext c; simp [Finset.mem_compl.1 hj]
      rw [h, Finset.card_univ], Finset.prod_const, Finset.card_compl]

/-- Exact cardinality of functions `f : ι → α` avoiding a fixed value `a` on `S`. -/
theorem card_filter_forall_ne {ι α : Type*} [Fintype ι] [Fintype α] [Fintype (ι → α)]
    (S : Finset ι) (a : α) [DecidablePred fun f : ι → α => ∀ j ∈ S, f j ≠ a] :
    (Finset.univ.filter fun f : ι → α => ∀ j ∈ S, f j ≠ a).card =
      (Fintype.card α - 1) ^ S.card * (Fintype.card α) ^ (Fintype.card ι - S.card) := by
  classical
  rw [card_filter_pi_on S (· ≠ a),
    show (Finset.univ.filter fun c : α => c ≠ a) = Finset.univ.erase a by ext c; simp,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Exact cardinality of functions `f : ι → α` equal to a fixed value `a` on `S`. -/
theorem card_filter_forall_eq {ι α : Type*} [Fintype ι] [Fintype α] [Fintype (ι → α)]
    (S : Finset ι) (a : α) [DecidablePred fun f : ι → α => ∀ j ∈ S, f j = a] :
    (Finset.univ.filter fun f : ι → α => ∀ j ∈ S, f j = a).card =
      (Fintype.card α) ^ (Fintype.card ι - S.card) := by
  classical
  rw [card_filter_pi_on S (· = a),
    show (Finset.univ.filter fun c : α => c = a) = {a} by ext c; simp,
    Finset.card_singleton, one_pow, one_mul]

end Cslib.ForMathlib.Finset
