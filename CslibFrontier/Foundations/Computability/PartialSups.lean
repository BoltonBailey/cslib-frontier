/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/Partrec.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.Partrec
public import Mathlib.Order.PartialSups
import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Order.SuccPred.Nat

/-!
# Computability of partial suprema

For any uniformly computable family of natural-number sequences `T : α → ℕ → ℕ`, the partial
suprema `i ↦ partialSups (T a) i = max (T a 0) … (T a i)` are uniformly computable in `(a, i)`.

## Main results

* `Cslib.ForMathlib.computable_partialSups`: the partial suprema of a uniformly computable family of
  sequences are uniformly computable.
-/

public section

namespace Cslib.ForMathlib

/-- The partial suprema `max (T a 0) … (T a i)` of a uniformly computable family of sequences are
uniformly computable. -/
theorem computable_partialSups {α : Type*} [Primcodable α] {T : α → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ fun a i => partialSups (T a) i := by
  refine (Computable.nat_rec (f := fun p : α × ℕ => p.2) (g := fun p => T p.1 0)
    (h := fun p q => max q.2 (T p.1 (q.1 + 1))) Computable.snd
    (hT.comp Computable.fst (Computable.const 0))
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hT.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq
    fun ⟨a, i⟩ => ?_
  induction i with
  | zero => exact (partialSups_zero _).symm
  | succ i ih =>
    dsimp only at ih ⊢
    rw [partialSups_add_one (ι := ℕ), ← ih]

end Cslib.ForMathlib
