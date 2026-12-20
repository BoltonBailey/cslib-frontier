/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.Language
public import CslibFrontier.Init

/-!
# Quotients of a language by a language

The left quotient `L \ M = {y | ∃ x ∈ L, x ++ y ∈ M}` and the right quotient
`M / L = {y | ∃ x ∈ L, y ++ x ∈ M}` of `M` by a language `L` [Yu1997, §4.2]. Mathlib's
`Language.leftQuotient` is the left quotient by a single word.

## Main definitions

* `Cslib.ForMathlib.Language.leftQuotientBy`, `Cslib.ForMathlib.Language.rightQuotientBy`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.2][Yu1997]
-/

@[expose] public section

universe u

namespace Cslib.ForMathlib.Language

variable {α : Type u}

/-- The left quotient `L \ M = {y | ∃ x ∈ L, x ++ y ∈ M}` of `M` by the language `L`. -/
def leftQuotientBy (M L : Language α) : Language α :=
  {y | ∃ x ∈ L, x ++ y ∈ M}

/-- The right quotient `M / L = {y | ∃ x ∈ L, y ++ x ∈ M}` of `M` by the language `L`. -/
def rightQuotientBy (M L : Language α) : Language α :=
  {y | ∃ x ∈ L, y ++ x ∈ M}

variable {L M : Language α}

@[simp]
theorem mem_leftQuotientBy {y : List α} :
    y ∈ leftQuotientBy M L ↔ ∃ x ∈ L, x ++ y ∈ M :=
  Iff.rfl

@[simp]
theorem mem_rightQuotientBy {y : List α} :
    y ∈ rightQuotientBy M L ↔ ∃ x ∈ L, y ++ x ∈ M :=
  Iff.rfl

@[simp]
theorem rightQuotientBy_one : rightQuotientBy M 1 = M := by
  ext y
  simp [_root_.Language.mem_one]

end Cslib.ForMathlib.Language

end
