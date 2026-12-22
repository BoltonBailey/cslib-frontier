/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.LayoutExpressionPhase
import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Write one public row and advance the compact state

## Main results

* `Bank.write_and_advance` compiles the row and the next state from the same inputs.
  The next state survives in the low registers, ready for another call.

The destination may itself be a computed expression. The program uses
the original inputs even if the next state overwrites every input register.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

/-- A fixed program writes exactly one row and advances the input bank.
Only the low registers are initialized by the caller. -/
theorem Bank.write_and_advance {α : Type*} {n r : ℕ} {env next : α → Fin n → ℕ}
    {row : α → Fin r → ℕ} {dst : α → ℕ}
    (values : Bank env row) (address : Scalar env dst) (advance : Bank env next) :
    ∃ (extra ticks : ℕ) (p : Code .exact (n + extra)),
      ∀ a (x : Data (n + extra)) w, (∀ i, x.regs (i.castAdd extra) = env a i) →
        (∀ i, Fits w (next a i)) → (∀ i, Fits w (row a i)) →
        Fits w (dst a + r) →
        ∃ y, ExecWithin w p x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (row a)).getD · 0) (dst a) r ∧
          ∀ i, y.regs (i.castAdd extra) = next a i := by
  let args a := Fin.append (row a) ![dst a, min 1 r]
  have forms : Bank env args := Bank.append values (Bank.cons address (Bank.constant _))
  let cols := List.ofFn (id : Fin r → Fin r)
  let body : Code .exact (r + 2) :=
    if r = 0 then .op (.copy RegisterRow.dest RegisterRow.dest) else RegisterRow.code cols
  obtain ⟨extra, cost, p, call⟩ :=
    Assignments.phase_for_outputs (Bank.append advance forms) body
  refine ⟨extra, cost + (2 * r + 1), p, ?_⟩
  intro a x w reads outputs words room
  have good : ∀ i, Fits w (Fin.append (next a) (args a) i) := by
    simp only [args, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    exact ⟨outputs, words, Fin.cases (room.of_le (Nat.le_add_right ..))
      (Fin.cases (room.of_le ((min_le_right 1 r).trans (Nat.le_add_left ..))) fun i => i.elim0)⟩
  let z : Data (r + 2) := ⟨args a, x.mem⟩
  have write : ∃ u, ExecWithin w body z u (2 * r + 1) ∧
      u.mem = ScratchInput.installPrefix x.mem ((List.ofFn (row a)).getD · 0) (dst a) r := by
    by_cases empty : r = 0
    · subst r
      refine ⟨z, ?_, (ScratchInput.installPrefix_zero ..).symm⟩
      simp only [body, ite_true]
      exact ExecWithin.copy_self
    have unit : z.regs RegisterRow.one = 1 := by
      simp [z, args, RegisterRow.one, min_eq_left (Nat.one_le_iff_ne_zero.mpr empty)]
    have dest : z.regs RegisterRow.dest = dst a := by simp [z, args, RegisterRow.dest]
    have len : cols.length = r := List.length_ofFn
    obtain ⟨u, run, data, _⟩ :=
      RegisterRow.exec (w := w) cols z unit (by rw [dest, len]; exact room)
    have content : RegisterRow.words z cols = List.ofFn (row a) := by
      simp [RegisterRow.words, z, args, cols, List.map_ofFn]
    rw [content, dest, len] at data
    rw [len] at run
    rw [show body = RegisterRow.code cols from ite_eq_right empty]
    exact ⟨u, run, data⟩
  obtain ⟨u, run, data⟩ := write
  obtain ⟨y, go, mem, regs⟩ := call a x w u _ reads good run
  exact ⟨y, go, mem.trans data, regs⟩

end Cslib.WordRAM.LayoutExpression
