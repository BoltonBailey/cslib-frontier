/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Splitting a finite sum at two distinct elements

`Cslib.ForMathlib.Fintype.sum_eq_add_add_sum_erase_erase` pulls two distinct summands `a ≠ b` out
of a finite sum `∑ x : ι, f x`, leaving the remaining sum over `(Finset.univ.erase a).erase b`.
-/

public section

namespace Cslib.ForMathlib.Fintype

/-- A finite sum split off at two distinct elements `a ≠ b`. -/
theorem sum_eq_add_add_sum_erase_erase {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] {a b : ι} (hab : a ≠ b) (f : ι → M) :
    ∑ x : ι, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ f hba, add_assoc]

end Cslib.ForMathlib.Fintype
