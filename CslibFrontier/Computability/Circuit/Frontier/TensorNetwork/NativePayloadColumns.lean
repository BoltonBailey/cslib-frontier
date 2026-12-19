/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Reading eight guessed payload lengths

In at most 94 steps the program checks eight arbitrary payload lengths against a
common bound. It writes the header plus each valid length, or just the header for an
oversized length. The verdict accepts exactly when all eight lengths fit. Memory
outside the output row is unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadColumns

open WordRAM

private abbrev src : Fin 10 := 0
private abbrev dst : Fin 10 := 1
private abbrev head : Fin 10 := 2
private abbrev cap : Fin 10 := 3
private abbrev index : Fin 10 := 4
private abbrev limit : Fin 10 := 5
private abbrev one : Fin 10 := 6
/-- Rectangle admission, represented as a word. -/
abbrev verdict : Fin 10 := 7
private abbrev raw : Fin 10 := 8
private abbrev wide : Fin 10 := 9

private def init : Code .exact 10 := ram_exact[index ← #0; limit ← #8; one ← #1; verdict ← #1]
private def visit : Code .exact 10 :=
  ram_exact[raw ← *src; if cap < raw then [verdict ← #0; raw ← #0] else [⟪.skip⟫];
    wide ← head + raw; *dst ← wide; src ← src + one; dst ← dst + one; index ← index + one]

/-- Read and test a full row. Rejected columns receive the header alone. -/
def code : Code .exact 10 := .seq init (.loop (.lt index limit) visit)

/-- Read arbitrary guesses and emit every selected width. An out-of-range guess
rejects the row and is zeroed before addition, so it cannot overflow the width word. -/
theorem exec {w input output header bound : ℕ} (x : Data 10)
    (rs : x.regs 0 = input) (rd : x.regs 1 = output) (rh : x.regs 2 = header)
    (rc : x.regs 3 = bound) (old : input + 8 ≤ output) (room : Fits w (output + 8))
    (widthFit : Fits w (header + bound)) :
    ∃ y, ExecWithin w code x y 94 ∧
      (y.regs verdict = 1 ↔ ∀ j : Fin 8, x.mem (input + j.val) ≤ bound) ∧
      (y.regs verdict = 0 ∨ y.regs verdict = 1) ∧
      (∀ j : Fin 8, y.mem (output + j.val) =
        header + if x.mem (input + j.val) ≤ bound then x.mem (input + j.val) else 0) ∧
      ∀ z, z < output ∨ output + 8 ≤ z → y.mem z = x.mem z := by
  let word (i : ℕ) := x.mem (input + i)
  let width (i : ℕ) := header + if word i ≤ bound then word i else 0
  let inv (k : ℕ) (s : Data 10) := s.regs src = input + k ∧ s.regs dst = output + k ∧
    s.regs head = header ∧ s.regs cap = bound ∧ s.regs limit = 8 ∧ s.regs one = 1 ∧
    (s.regs verdict = 0 ∨ s.regs verdict = 1) ∧
    (s.regs verdict = 1 ↔ ∀ i < k, word i ≤ bound) ∧
    (∀ i < k, s.mem (output + i) = width i) ∧
    ∀ z, ¬(output ≤ z ∧ z < output + k) → s.mem z = x.mem z
  have opened : ∃ s, ExecWithin w init x s 4 ∧ inv 0 s ∧ s.regs index = 0 := by
    wram_exec [init]
    refine ⟨⟨rs, rd, rh, rc, rfl, rfl, .inr rfl, ?_, ?_, fun _ _ => rfl⟩, rfl⟩
    · change 1 = 1 ↔ ∀ i < 0, _
      simp
    · intro i hi; change i < 0 at hi; omega
  obtain ⟨s, opening, ready, zero⟩ := opened
  have advance (v : Data 10) (valid : inv (v.regs index) v) (hi : v.regs index < 8) :
      ∃ y, ExecWithin w visit v y 9 ∧ inv (v.regs index + 1) y ∧
        y.regs index = v.regs index + 1 := by
    obtain ⟨p, a, h, b, lim, unitAt, bit, ok, prev, frame⟩ := valid
    let i := v.regs index
    have data : v.mem (input + i) = word i := frame _ (by omega)
    have stored := prefix_write_step (z := Function.update v.mem (output + i) (width i))
      prev frame rfl
    by_cases bad : bound < word i
    · have widthEq : width i = header := by simp [width, Nat.not_le_of_gt bad]
      rw [widthEq] at stored
      wram_exec [visit, p, a, h, b, data, unitAt, bad, i]
      refine ⟨⟨Nat.add_assoc input i 1, Nat.add_assoc output i 1, h, b, lim,
        unitAt, .inl rfl, ?_, stored⟩, rfl⟩
      change 0 = 1 ↔ ∀ k < i + 1, word k ≤ bound
      rw [Nat.forall_lt_succ_right]
      simp [Nat.not_le_of_gt bad]
    · have good := Nat.le_of_not_gt bad
      have widthEq : width i = header + word i := by simp [width, good]
      rw [widthEq] at stored
      wram_exec [visit, p, a, h, b, data, unitAt, bad, good, i]
      refine ⟨⟨Nat.add_assoc input i 1, Nat.add_assoc output i 1, h, b, lim,
        unitAt, bit, ?_, stored⟩, rfl⟩
      change v.regs verdict = 1 ↔ ∀ k < i + 1, word k ≤ bound
      simpa only [Nat.forall_lt_succ_right, good, and_true] using ok
  obtain ⟨y, run, ⟨_, _, _, _, _, _, bit, ok, saved, outside⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (N := 8) (x := s) inv (fun _ h => h.2.2.2.2.1)
    advance (by omega) (by rwa [zero])
  exact ⟨y, (opening.seq run).mono (by rw [zero]), ok.trans (Iff.symm Fin.forall_iff),
    bit, fun j => saved j j.isLt, fun z hz => outside z (by omega)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadColumns
