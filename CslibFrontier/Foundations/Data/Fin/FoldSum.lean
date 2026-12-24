/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Additive folds over `Fin n`

Relates left-folding addition over `Fin n` (`Fin.foldl n (fun acc i => acc + f i) init`) to the
finite sum `init + ∑ i : Fin n, f i` in any `AddCommMonoid`.

## Main results

* `Cslib.ForMathlib.Fin.foldl_add`: left-folding `+ f i` over `Fin n` from `init` equals
  `init + ∑ i : Fin n, f i`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- Left-folding `+ f i` over `Fin n` starting from `init` equals `init + ∑ i : Fin n, f i`. -/
theorem foldl_add {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) (init : M) :
    Fin.foldl n (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i := by
  induction n with
  | zero => simp only [Fin.foldl_zero, Fin.sum_univ_zero, add_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc, add_assoc]

end Cslib.ForMathlib.Fin
