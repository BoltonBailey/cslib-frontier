/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CNF

/-!
# Internal Shared `CNFOrd` Order and Head-Dominance Helpers

Privately imported helpers shared across `CantorNormalForm` and `Goodstein`: irreflexivity,
lexicographic decomposition (`cnfLt_oadd_iff`), asymmetry, zero simplification, and head-dominance
(`cnfHeadGe`) for `cnfLt` and `cnfAdd`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein.Internal

/-- `cnfLt` is irreflexive on all syntactic trees. -/
theorem cnfLt_irrefl : ∀ a : CNFOrd, cnfLt a a = false
  | .zero => rfl
  | .oadd _ r => by simp only [cnfLt, ↓reduceIte, cnfLt_irrefl r]

/-- Lexicographic characterization of `cnfLt` on `oadd` nodes. -/
theorem cnfLt_oadd_iff {e₁ r₁ e₂ r₂ : CNFOrd} :
    cnfLt (.oadd e₁ r₁) (.oadd e₂ r₂) = true ↔
      cnfLt e₁ e₂ = true ∨ e₁ = e₂ ∧ cnfLt r₁ r₂ = true := by
  by_cases h : e₁ = e₂
  · subst h
    simp only [cnfLt, cnfLt_irrefl, Bool.false_eq_true, ↓reduceIte, true_and, false_or]
  · simp only [cnfLt, h, ↓reduceIte, false_and, or_false]

/-- `cnfLt` is asymmetric on all syntactic trees. -/
theorem cnfLt_asymm : ∀ {a b : CNFOrd}, cnfLt a b = true → cnfLt b a = false
  | .zero, .zero, h => by cases h
  | .zero, .oadd _ _, _ => rfl
  | .oadd _ _, .zero, h => by cases h
  | .oadd e₁ r₁, .oadd e₂ r₂, h => by
    by_cases he : e₁ = e₂
    · subst he
      simp only [cnfLt, ↓reduceIte] at h ⊢
      exact cnfLt_asymm h
    · simp only [cnfLt, he, Ne.symm he, ↓reduceIte] at h ⊢
      exact cnfLt_asymm h

/-- Right-identity of `cnfAdd` at `.zero`. -/
theorem cnfAdd_zero_right (a : CNFOrd) : cnfAdd a .zero = a := by
  cases a <;> rfl

/-- Head-dominance predicate: `e` is at least the leading exponent of the second tree (if any). -/
@[expose] def cnfHeadGe (e : CNFOrd) : CNFOrd → Prop
  | .zero => True
  | .oadd e₂ _ => cnfLt e e₂ = false

/-- When `e` dominates the head of `b`, `cnfAdd (.oadd e r) b` retains head `e`. -/
theorem cnfAdd_oadd_of_headGe {e r b : CNFOrd} (hb : cnfHeadGe e b) :
    cnfAdd (.oadd e r) b = .oadd e (cnfAdd r b) := by
  cases b with
  | zero => rw [cnfAdd_zero_right, cnfAdd_zero_right]
  | oadd e₂ r₂ =>
    simp only [cnfAdd, show cnfLt e e₂ = false from hb, Bool.false_eq_true, ↓reduceIte]

end Cslib.Order.KnasterTarskiAndGoodstein.Internal
