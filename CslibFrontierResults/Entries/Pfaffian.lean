/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian

/-! # Collected results: Pfaffian of an alternating matrix and Cayley's identity -/

register_result "cayley-pfaffian-sq" where
  title := "Cayley: the square of the Pfaffian of an alternating matrix equals its determinant"
  topic := "matrix analysis"
  sources := [
    { paper := Cayley1849, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.ForMathlib.Matrix.pfaffian_sq]
  corollaries := [
    Cslib.ForMathlib.Matrix.pfaffian_stdSkew,
    Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm
  ]
  review := .recorded
  scope := "For every commutative ring R (including characteristic 2), every m : ℕ, and every \
    alternating matrix A : Matrix (Fin (2 * m)) (Fin (2 * m)) R satisfying Aᵀ = -A and \
    ∀ i, A i i = 0, proves pfaffian A ^ 2 = A.det where Cslib.ForMathlib.Matrix.pfaffian is \
    defined directly on the Wick expansion Cslib.Pfaffian.wick along List.finRange (2 * m). Also \
    proves pfaffian (Cslib.ForMathlib.Matrix.stdSkew m) = 1 and congruent permutation scaling \
    Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm. The 1849 Crelle journal scan was not \
    inspected locally; citation is recorded at paper level."
