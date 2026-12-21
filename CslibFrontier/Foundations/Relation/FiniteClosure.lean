/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint

/-!
# Computing the reflexive-transitive closure on a finite type

For a decidable relation `r` on a finite type, `Cslib.ForMathlib.Relation.reflTransGenFinset r` is
the finite set of pairs related by `Relation.ReflTransGen r`. It applies the closure rules (a
reflexive pair, or an `r`-step followed by a pair already found) to the empty set once for each
pair, which reaches the least fixed point (`OrderHom.iterate_card_bot_eq_lfp`).

## Main definitions

* `Cslib.ForMathlib.Relation.reflTransGenFinset`: the reflexive-transitive closure as a computable
  `Finset`.

## Main results

* `Cslib.ForMathlib.Relation.mem_reflTransGenFinset`: membership is `Relation.ReflTransGen r`.
-/

public section

namespace Cslib.ForMathlib.Relation

open _root_.Relation

variable {α : Type*} (r : α → α → Prop)

/-- The closure rules of `ReflTransGen r`: a reflexive pair, or an `r`-step followed by `R`. -/
@[expose] def reflTransGenRule : Set (α × α) →o Set (α × α) where
  toFun R := {p | p.1 = p.2 ∨ ∃ b, r p.1 b ∧ (b, p.2) ∈ R}
  monotone' R R' hR p hp := by
    rcases hp with h | ⟨b, hb, hR'⟩
    · exact .inl h
    · exact .inr ⟨b, hb, hR hR'⟩

private theorem lfp_reflTransGenRule : (reflTransGenRule r).lfp = {p | ReflTransGen r p.1 p.2} := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro ⟨a, a'⟩ ((rfl : a = a') | ⟨b, hb, hR⟩)
    · exact .refl
    · exact .head hb hR
  · rintro ⟨a, a'⟩ (h : ReflTransGen r a a')
    induction h using ReflTransGen.head_induction_on with
    | refl => exact OrderHom.map_lfp (reflTransGenRule r) ▸ .inl rfl
    | head hb _ ih => exact OrderHom.map_lfp (reflTransGenRule r) ▸ .inr ⟨_, hb, ih⟩

variable [Fintype α] [DecidableEq α] [DecidableRel r]

/-- One application of the closure rules of `ReflTransGen r` to a finite relation. -/
@[expose] def reflTransGenStep (R : Finset (α × α)) : Finset (α × α) :=
  letI : DecidablePred (· ∈ reflTransGenRule r R) := fun p => by
    dsimp only [reflTransGenRule, DFunLike.coe, OrderHom.instFunLike, Set.mem_ofPred_eq,
      Finset.mem_coe]
    infer_instance
  Finset.univ.filter (· ∈ reflTransGenRule r R)

/-- The reflexive-transitive closure of a decidable relation on a finite type, as a `Finset`. -/
@[expose] def reflTransGenFinset : Finset (α × α) :=
  ((reflTransGenStep r)^[Fintype.card (α × α)]) ∅

/-- A pair belongs to the computed closure exactly when its endpoints are related by a path. -/
theorem mem_reflTransGenFinset {a b : α} : (a, b) ∈ reflTransGenFinset r ↔ ReflTransGen r a b := by
  have hcoe : Function.Semiconj (fun R : Finset (α × α) => (R : Set (α × α)))
      (reflTransGenStep r) (reflTransGenRule r) := by
    intro R
    ext p
    simp only [reflTransGenStep, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hclosure : (reflTransGenFinset r : Set (α × α)) = (reflTransGenRule r).lfp := by
    simpa only [reflTransGenFinset, Finset.coe_empty, ← Set.bot_eq_empty,
      OrderHom.iterate_card_bot_eq_lfp] using hcoe.iterate_right (Fintype.card (α × α)) ∅
  rw [← Finset.mem_coe, hclosure, lfp_reflTransGenRule]
  rfl

end Cslib.ForMathlib.Relation
