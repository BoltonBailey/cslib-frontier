/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Separable
public import CslibFrontier.Computability.Communication.RealProtocol

/-!
# Real communication protocols as comparison trees

A strict comparison `u x < v y` selects the false branch of the additive threshold
`0 ≤ u x - v y`. This lets the rectangle and leaf-count bounds for bi-monotone decision
trees apply directly to real protocols, including inputs with tied scores.

## Main results

* `eval_toDecisionTree` and `leafCount_toDecisionTree` give a lossless translation.
* `exists_leafCount_le_two_mul_card` gives the general upper bound for Boolean outputs.
-/

public section

namespace Cslib.Logic.PL.StabbingPlanes.RealProtocol

variable {X Y Z : Type*}

/-- Keep the shape of a real protocol, with its strict branch on the left. -/
noncomputable def toDecisionTree : RealProtocol X Y Z → DecisionTree (BiMonotoneComparison X Y) Z
  | .output z => .leaf z
  | .query u v l r =>
    .node (SeparableComparison.mk u (fun y => -v y) 0).toBiMonotone
      l.toDecisionTree r.toDecisionTree

@[simp] theorem eval_toDecisionTree (P : RealProtocol X Y Z) (x : X) (y : Y) :
    P.toDecisionTree.eval (fun q => q.eval x y) = P.run x y := by
  induction P with
  | output => rfl
  | query u v l r ihl ihr =>
    simp only [toDecisionTree, DecisionTree.eval_node, SeparableComparison.eval_toBiMonotone,
      SeparableComparison.eval, ← sub_eq_add_neg, sub_nonneg, ihl, ihr, run]
    by_cases h : u x < v y
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]

@[simp] theorem leafCount_toDecisionTree (P : RealProtocol X Y Z) :
    P.toDecisionTree.leafCount = P.leafCount := by
  induction P with
  | output => rfl
  | query _ _ _ _ ihl ihr =>
    simp only [toDecisionTree, DecisionTree.leafCount, leafCount, ihl, ihr]

/-- Alice identifies her row and Bob gives its answer. The protocol uses at most
two leaves per row, for arbitrary column types and arbitrary Boolean functions. -/
theorem exists_leafCount_le_two_mul_card [Fintype X] [Nonempty X]
    (f : X → Y → Bool) :
    ∃ P : RealProtocol X Y Bool, P.leafCount ≤ 2 * Fintype.card X ∧
      ∀ x y, P.run x y = f x y := by
  classical
  let row (a : X) : RealProtocol X Y Bool :=
    .query (fun _ => 0) (fun y => if f a y then 1 else 0) (.output true) (.output false)
  have hrow (a : X) (y : Y) : (row a).run a y = f a y := by
    cases h : f a y <;> simp [row, run, h]
  suffices ∀ S : Finset X, S.Nonempty → ∃ P : RealProtocol X Y Bool,
      P.leafCount ≤ 2 * S.card ∧ ∀ x ∈ S, ∀ y, P.run x y = f x y by
    simpa using this Finset.univ Finset.univ_nonempty
  intro S hS
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨row a, by simp [row, leafCount], by simpa using hrow a⟩
  | cons a S ha _ ih =>
    obtain ⟨P, hP, he⟩ := ih
    refine ⟨.query (fun x => if x = a then 0 else 1) (fun _ => 1) (row a) P, ?_, ?_⟩
    · simp only [leafCount, row, Finset.card_cons]
      omega
    intro x hx y
    by_cases h : x = a
    · subst x
      simpa [run] using hrow a y
    · simpa [run, h] using he x ((Finset.mem_cons.mp hx).resolve_left h) y

end Cslib.Logic.PL.StabbingPlanes.RealProtocol
