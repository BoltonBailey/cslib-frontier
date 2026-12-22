/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.DataStructure.SplayTree.WilberInterleaveLowerBound

/-!
# Regression Witnesses for `WilberInterleaveLowerBound`

Concrete binder-free witnesses exercising the public API of
`CslibFrontier.DataStructure.SplayTree.WilberInterleaveLowerBound`:
1. Exact kernel evaluation of `bitRevSeq`, `dyadicRefBST`, `wilberFirst`, `interleave`, and
   `staticBSTCost` on small instances (`k = 0, 1, 2, 3`).
2. Explicit multi-step rotation trace witnessing `TouchedStep` and `TouchedExecution` and
   instantiating `wilberFirst_le_two_mul_cost` and `wilberFirst_le_staticBSTCost`.
3. Concrete instantiations of `bitRevSeq_exact_interleave_and_optStatic` and
   `dynBST_bitRev_lower_bound_and_range_linear` (including the strict separation `127 < 130` at
   `k = 6`).
4. Strictly zero-`Real` / zero-`Complex` guards (`assert_not_exists Real`,
   `assert_not_exists Complex`).
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.DataStructure.SplayTree.WilberInterleaveLowerBound

open Cslib.DataStructure.SearchTree (elements Ordered)
open Cslib.DataStructure.SplayTree

-- Concrete evaluations of bit-reversal and dyadic reference tree quantities.
example : bitRevSeq 3 = [0, 4, 2, 6, 1, 5, 3, 7] := by decide

example : interleave (dyadicRefBST 0 2) 2 [0, 2, 1, 3] = 3 := by decide

example :
    wilberFirst (dyadicRefBST 0 0) (bitRevSeq 0) = 0 ∧
    wilberFirst (dyadicRefBST 0 1) (bitRevSeq 1) = 1 ∧
    wilberFirst (dyadicRefBST 0 2) (bitRevSeq 2) = 4 ∧
    wilberFirst (dyadicRefBST 0 3) (bitRevSeq 3) = 13 := by
  decide

example :
    staticBSTCost (dyadicRefBST 0 3) (bitRevSeq 3) = 21 ∧
    staticBSTCost (dyadicRefBST 0 3) (List.range 8) = 21 := by
  decide

-- Non-vacuous explicit rotation execution exercising `wilberFirst_le_two_mul_cost` and
-- `wilberFirst_le_staticBSTCost`.
example :
    let t₀ : BinaryTree ℕ := .node 1 (.node 0 .nil .nil) .nil
    ∃ e : TouchedExecution t₀ [0, 1],
      e.cost = 4 ∧
      wilberFirst t₀ [0, 1] ≤ 2 * e.cost ∧
      wilberFirst t₀ [0, 1] ≤ staticBSTCost t₀ [0, 1] := by
  intro t₀
  let t₁ : BinaryTree ℕ := .node 0 .nil (.node 1 .nil .nil)
  have hord₀ : Ordered t₀ := by simp [t₀, Ordered, elements]
  have hord₁ : Ordered t₁ := by simp [t₁, Ordered, elements]
  let a₁ : BSTAccess t₀ 0 t₁ :=
    { rootFocus := ⟨1, .node 0 .nil .nil, .nil, []⟩
      steps := [.moveLeft, .rotateUp]
      finalFocus := ⟨0, .nil, .node 1 .nil .nil, []⟩
      touched := {0, 1}
      hstart := rfl
      hrun := by simp [runSteps, Focus.applyStep?]
      hfinal := rfl
      haccess := by decide }
  let a₂ : BSTAccess t₁ 1 t₀ :=
    { rootFocus := ⟨0, .nil, .node 1 .nil .nil, []⟩
      steps := [.moveRight, .rotateUp]
      finalFocus := ⟨1, .node 0 .nil .nil, .nil, []⟩
      touched := {1, 0}
      hstart := rfl
      hrun := by simp [runSteps, Focus.applyStep?]
      hfinal := rfl
      haccess := by decide }
  let e : TouchedExecution t₀ [0, 1] :=
    .cons (a₁.toTouchedStep hord₀) (.cons (a₂.toTouchedStep hord₁) (.nil t₀))
  exact ⟨e, by simp [e, a₁, a₂, TouchedExecution.cost, BSTAccess.toTouchedStep],
    wilberFirst_le_two_mul_cost hord₀ hord₀ rfl e,
    wilberFirst_le_staticBSTCost hord₀ [0, 1]⟩

-- Concrete instantiation of `bitRevSeq_exact_interleave_and_optStatic` at `k = 3`.
example :
    Ordered (dyadicRefBST 0 3) ∧
    elements (dyadicRefBST 0 3) = Finset.range 8 ∧
    wilberFirst (dyadicRefBST 0 3) (bitRevSeq 3) = 13 ∧
    optStaticBSTCost (Finset.range 8) (bitRevSeq 3) = 21 ∧
    optStaticBSTCost (Finset.range 8) (List.range 8) = 21 :=
  bitRevSeq_exact_interleave_and_optStatic 3

-- Concrete instantiation of `dynBST_bitRev_lower_bound_and_range_linear` at `k = 3` and `k = 6`
-- (witnessing strict separation `127 < 130` at `k = 6`).
example :
    (∀ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (bitRevSeq 3)),
      Ordered t₀ → elements t₀ = Finset.range 8 → 6 ≤ e.cost) ∧
    (∃ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (List.range 8)),
      Ordered t₀ ∧ elements t₀ = Finset.range 8 ∧ e.cost = 15) :=
  dynBST_bitRev_lower_bound_and_range_linear (k := 3) (by decide)

example :
    (∀ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (bitRevSeq 6)),
      Ordered t₀ → elements t₀ = Finset.range 64 → 130 ≤ e.cost) ∧
    (∃ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (List.range 64)),
      Ordered t₀ ∧ elements t₀ = Finset.range 64 ∧ e.cost = 127) :=
  dynBST_bitRev_lower_bound_and_range_linear (k := 6) (by decide)

end CslibFrontierTests.DataStructure.SplayTree.WilberInterleaveLowerBound
