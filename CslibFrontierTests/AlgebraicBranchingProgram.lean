/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.BranchingProgram.AlgebraicArithmetic

/-! Tests for read-once algebraic branching programs, through an ordinary import: a program over
`ℚ` computing `x 0 ∧ x 1` with a non-affine label and a constant, its read-once condition, its
agreement with the function, and its simulation by a syntactically multilinear circuit. -/

namespace CslibFrontierTests.AlgebraicBranchingProgram

open Cslib Cslib.BranchingPrograms Cslib.Circuits BitString Polynomial

/-- Four nodes in a chain from the source to the target, with edges labelled `2 z²` in `x 0`, the
constant `1 / 2` and `z` in `x 1`. -/
noncomputable def andProgram : ABP ℚ 2 4 :=
  ((LabelledBP.target.node [(.test 1 X, 0)]).node [(.const (1 / 2), 1)]).node
    [(.test 0 (2 * X ^ 2), 2)]

theorem andProgram_isReadOnce : andProgram.IsReadOnce := by
  simp only [ABP.IsReadOnce, LabelledBP.IsReadOnce, andProgram, LabelledBP.routes,
    LabelledBP.source, LabelledBP.tests_node_last]
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, show (1 : Fin 2) = Fin.last 1 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, LabelledBP.tests_node_last]
  simp [ABP.Label.var]

theorem andProgram_agrees : andProgram.AgreesWith fun x => x 0 && x 1 := by
  intro x
  simp only [andProgram, ABP.eval, LabelledBP.value, LabelledBP.source,
    LabelledBP.sums_node_last]
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, show (1 : Fin 2) = Fin.last 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    LabelledBP.sums_node_last, LabelledBP.sums_target, ABP.Label.value]
  cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [bitVal, bitPoint, h0, h1]

example : ∃ A : Circuit (arithSignature ℚ) 2 1, A.IsSyntacticallyMultilinear ∧
    (A.ComputesMultilinear fun x => x 0 && x 1) ∧ A.size ≤ 2 + 6 * andProgram.edgeCount :=
  andProgram.exists_syntacticallyMultilinear andProgram_isReadOnce andProgram_agrees

end CslibFrontierTests.AlgebraicBranchingProgram
