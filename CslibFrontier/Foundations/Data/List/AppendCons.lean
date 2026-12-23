/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Splitting a list at a marker, and powers of a product

These lemmas sit in a small module, apart from `CslibFrontier.Foundations.Data.List.Append`, which
has many importers.

## Main results

* `Cslib.ForMathlib.List.append_cons_eq_append_cons_of_notMem`: comparing two splits of a list at
  an element that does not occur in the first prefix.
* `Cslib.ForMathlib.List.flatten_replicate_succ_append`: `(ab)ⁿ⁺¹ = a (ba)ⁿ b`.
-/

public section

namespace Cslib.ForMathlib.List

/-- Two splits of a list at an element `a` that does not occur in the first prefix either coincide,
or the second one is further right. -/
theorem append_cons_eq_append_cons_of_notMem {α : Type*} {a : α} {A B C D : List α}
    (hA : a ∉ A) (h : A ++ a :: B = C ++ a :: D) :
    (C = A ∧ D = B) ∨ ∃ e, C = A ++ a :: e ∧ B = e ++ a :: D := by
  rcases List.append_eq_append_iff.mp h with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩
  · rcases e with _ | ⟨b, e⟩
    · exact Or.inl ⟨by simp, (List.cons.inj he).2.symm⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact Or.inr ⟨e, rfl, rfl⟩
  · rcases e with _ | ⟨b, e⟩
    · exact Or.inl ⟨by simp, (List.cons.inj he).2⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj he
      simp at hA

/-- `(ab)ⁿ⁺¹ = a (ba)ⁿ b`. -/
theorem flatten_replicate_succ_append {α : Type*} (a b : List α) (n : ℕ) :
    (List.replicate (n + 1) (a ++ b)).flatten = a ++ (List.replicate n (b ++ a)).flatten ++ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.flatten_cons]
    simp

end Cslib.ForMathlib.List
