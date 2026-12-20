/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate (Mathlib, degrees of polynomial determinants)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Tactic.NatDegree

/-!
# Degree of a polynomial determinant

Column-wise degree bounds on a matrix of polynomials add to bound the degree of its determinant.
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Matrix

variable {F : Type*} [Field F]

/-- If entries in column `j` have degree at most `d j`, the determinant has degree at most
the sum of the column bounds. -/
theorem natDegree_det_le_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F[X]) (d : κ → ℕ) (hM : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  nat_degree

end Cslib.ForMathlib.Matrix
