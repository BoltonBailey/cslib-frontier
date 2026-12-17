/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-!
# Case analysis for `ZMod 2`

Elementary case splits on `ZMod 2`: `ZMod.eq_zero_or_one`, `ZMod.eq_one_of_ne_zero`,
`ZMod.eq_add_one_of_ne`,
`Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one`, and `ZMod.ne_one_iff_eq_zero`.
-/

public section

namespace ZMod

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Any nonzero element of `ZMod 2` equals `1`. -/
theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (eq_zero_or_one a).resolve_left h

/-- Two different elements of `ZMod 2` differ by `1`. -/
theorem eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x = y + 1 := by
  revert x y
  decide

end ZMod

namespace Cslib.ForMathlib.ZMod

open _root_.ZMod

/-- An element of `ZMod 2` is nonzero iff it equals `1`. -/
theorem ne_zero_iff_eq_one {a : ZMod 2} : a ≠ 0 ↔ a = 1 :=
  ⟨eq_one_of_ne_zero, fun h => h ▸ by decide⟩

end Cslib.ForMathlib.ZMod

namespace ZMod

/-- An element of `ZMod 2` is not `1` iff it equals `0`. -/
theorem ne_one_iff_eq_zero {a : ZMod 2} : a ≠ 1 ↔ a = 0 :=
  ⟨(eq_zero_or_one a).resolve_right, fun h => h ▸ by decide⟩

end ZMod
