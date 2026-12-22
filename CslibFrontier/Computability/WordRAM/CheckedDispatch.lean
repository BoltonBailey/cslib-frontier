/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BankSelection
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Dispatch a continuation only after successful admission

`checked` tests the verdict before inspecting the layout register.
`checked_exec` preserves the prefix bank on both paths and requires
no layout or continuation hypothesis on rejection.
-/

public section

namespace Cslib.WordRAM.BankSelection

variable {B : Basis} {r s : ℕ}

/-- Execute the bank selection only if the prefix sets its admission bit. -/
def checked (p : Code B r) (result layout : Fin r) (q : Code B s) (zero : Fin s) :
    Code B (r + (s + s)) :=
  CheckedChoice.guarded p result (zero.castAdd s) (dispatch .skip layout q zero)

/-- Rejection preserves the memory left by the prefix. Acceptance selects the bank
specified by the decoded value. Both paths preserve all prefix registers. -/
theorem checked_exec {I : Type*} {w t u : ℕ} {p : Code B r} {q : Code B s}
    (result layout : Fin r) (zero : Fin s) (regs : Bool → Fin s → ℕ)
    (isZero : regs false zero = 0) {x y : Data r} (run : ExecWithin w p x y t)
    (choice : Option I) (selected : I → Bool) (verdict : y.regs result = choice.isSome.toNat)
    (P : I → (ℕ → ℕ) → Prop) (child : ∀ i, choice = some i →
      y.regs layout = (selected i).toNat ∧ ∃ next, ExecWithin w q ⟨regs (selected i), y.mem⟩
        next u ∧ P i next.mem) :
    ∃ z, ExecWithin w (checked p result layout q zero)
        (Data.banks x (Fin.addCases (regs false) (regs true))) z
        (t + (if choice.isSome then u + 3 else 2)) ∧
      (∀ j, z.regs (j.castAdd (s + s)) = y.regs j) ∧ (choice = none → z.mem = y.mem) ∧
      ∀ i, choice = some i → P i z.mem := by
  let banks : Fin (s + s) → ℕ := Fin.addCases (regs false) (regs true)
  have low : banks (zero.castAdd s) = 0 := by
    simp only [banks, Fin.addCases_left, isZero]
  refine CheckedChoice.dispatch (u := u + 2) result _ banks run low choice verdict
    (dispatch .skip layout q zero)
    (fun z => (∀ j, z.regs (j.castAdd (s + s)) = y.regs j) ∧
      (choice = none → z.mem = y.mem) ∧ ∀ i, choice = some i → P i z.mem) ?_ ?_
  · rintro rfl
    exact ⟨fun i => by simp only [Data.banks, Fin.addCases_left], fun _ => rfl,
      fun _ h => by cases h⟩
  · intro i h
    obtain ⟨flag, body⟩ := child i h
    have idle : ExecWithin (B := B) w .skip y y 0 := Cslib.Program.ExecWithin.skip
    obtain ⟨z, later, ok, same⟩ := dispatch_exec layout zero regs isZero idle
      (selected i) flag (P i) body
    refine ⟨z, by simpa only [Nat.zero_add] using later, same, ?_, ?_⟩
    · intro eq
      simp [h] at eq
    · intro j eq
      obtain rfl := Option.some.inj (h.symm.trans eq)
      exact ok

end Cslib.WordRAM.BankSelection
