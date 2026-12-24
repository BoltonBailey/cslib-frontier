/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fin/Tuple/Basic.lean`, `.../BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Appended tuples

Two appended tuples are equal exactly when their parts are. The number of entries of
`Fin.append x y` satisfying a predicate is the number for `x` plus the number for `y`.

## Main results

* `Cslib.ForMathlib.Fin.append_inj`: `Fin.append` is injective in both arguments.
* `Cslib.ForMathlib.Fin.card_filter_append`: counting entries satisfying a predicate across
  `Fin.append`.
-/

public section

open Finset

namespace Cslib.ForMathlib.Fin

/-- Two appended tuples are equal exactly when their first parts and their second parts are. -/
theorem append_inj {α : Type*} {m n : ℕ} {u u' : Fin m → α} {v v' : Fin n → α} :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' :=
  (Fin.appendEquiv m n).injective.eq_iff.trans Prod.mk_inj

/-- The entries of `Fin.append x y` satisfying `P` are those of `x` and those of `y`. -/
theorem card_filter_append {α : Type*} {m p : ℕ} (P : α → Prop) [DecidablePred P] (x : Fin m → α)
    (y : Fin p → α) :
    #{i | P (Fin.append x y i)} = #{i | P (x i)} + #{j | P (y j)} := by
  simp only [card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end Cslib.ForMathlib.Fin
