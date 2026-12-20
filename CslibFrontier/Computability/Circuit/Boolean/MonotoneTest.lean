/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Cslib.Foundations.Data.BitString

/-!
# Size-bounded monotone tests

A test is a Boolean function implemented by a single-output De Morgan circuit with no
negation gates. Its size budget counts every gate, including constants.
-/

public section

namespace Cslib.Circuits.Boolean

variable {n s t : ℕ}

/-- A Boolean function computed by a zero-NOT De Morgan circuit of size at most `s`. -/
@[expose] def IsTest (s : ℕ) (f : BitString n → Bool) : Prop :=
  ∃ c : Circuit signature n 1, c.size ≤ s ∧ c.program.cost notCost = 0 ∧
    ∀ x, c.eval interpretation x 0 = f x

/-- A test can also use any larger gate budget. -/
theorem IsTest.mono {f : BitString n → Bool} (h : IsTest s f) (le : s ≤ t) :
    IsTest t f := by
  obtain ⟨c, bound, zero, eq⟩ := h
  exact ⟨c, bound.trans le, zero, eq⟩

/-- A constant Boolean function is a size-one test. -/
theorem IsTest.const (b : Bool) : IsTest 1 (fun _ : BitString n => b) := by
  refine ⟨Circuit.oneGate (σ := signature) (.const b) Fin.elim0, by simp, ?_, ?_⟩
  · rw [Circuit.cost_program_oneGate]
    rfl
  · intro x
    rw [Circuit.eval_oneGate]
    rfl

end Cslib.Circuits.Boolean
