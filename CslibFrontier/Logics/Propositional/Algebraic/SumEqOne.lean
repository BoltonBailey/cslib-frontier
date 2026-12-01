/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial for a sum-to-one constraint

At an assignment `a : V → R`, `sumEqOnePoly s v` evaluates to zero exactly when
`∑ j ∈ s, a (v j) = 1`. Distinct indices with the same image under `v` contribute separately.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

variable {ι V R : Type*} [CommRing R]

/-- One minus the sum of the variables selected by `v` on `s`. -/
@[expose] noncomputable def sumEqOnePoly (s : Finset ι) (v : ι → V) : MvPolynomial V R :=
  1 - ∑ j ∈ s, X (v j)

/-- The sum-to-one polynomial on an empty index set is the constant one. -/
@[simp] theorem sumEqOnePoly_empty (v : ι → V) :
    sumEqOnePoly (R := R) ∅ v = 1 := by
  simp [sumEqOnePoly]

/-- Renaming the variables composes the coordinate map with the renaming. -/
@[simp] theorem rename_sumEqOnePoly {W : Type*} (f : V → W) (s : Finset ι) (v : ι → V) :
    rename f (sumEqOnePoly (R := R) s v) = sumEqOnePoly s (fun j => f (v j)) := by
  simp only [sumEqOnePoly, map_sub, map_one, map_sum, rename_X]

/-- Evaluating a sum-to-one polynomial subtracts the sum of the selected values from one. -/
@[simp] theorem eval_sumEqOnePoly (a : V → R) (s : Finset ι) (v : ι → V) :
    eval a (sumEqOnePoly s v) = 1 - ∑ j ∈ s, a (v j) := by
  simp only [sumEqOnePoly, map_sub, map_one, map_sum, eval_X]

/-- A sum-to-one polynomial has total degree at most one. -/
theorem totalDegree_sumEqOnePoly_le (s : Finset ι) (v : ι → V) :
    (sumEqOnePoly (R := R) s v).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans
    (max_le (by simp) (totalDegree_finsetSum_le fun j _ => totalDegree_X_le (v j)))

end Cslib.Logic.PL.Algebraic
