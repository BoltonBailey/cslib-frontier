/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FrameHeader
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Initialize packed claim and guard guesses from a shared header

The local guard column uses one eight-register writer twice. The first three words
give the destination, count and digit width for the claim array. The next two words
give the destination and count for the one-bit guards. Both stages retain the pointer
for the rest of the column.

## Main results

* `claims_exec` and `guards_exec` establish the exact inputs of `PackedWords.exec_rename`
  from arbitrary scratch registers.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords.Header

private def args : Fin 3 ↪ Fin 8 := ⟨Fin.castAdd 5, Fin.castAdd_injective ..⟩

private def pairArgs : Fin 2 ↪ Fin 8 := ⟨Fin.castAdd 6, Fin.castAdd_injective ..⟩

private def clear : Code .exact (2 + 8) :=
  .seq (.op (.const 5 0)) <| .seq (.op (.const 6 1)) <| .seq (.op (.const 7 0)) <|
    .seq (.op (.const 8 0)) (.op (.const 9 0))

/-- Load the three claim parameters and reset the writer. -/
def claims : Code .exact (2 + 8) := .seq (FrameHeader.code 0 args) clear

/-- The guard width is always one. Only two words are read. -/
def guards : Code .exact (2 + 8) :=
  .seq (FrameHeader.pair 3 pairArgs) (.seq (.op (.const 4 1)) clear)

private theorem clear_exec {w addr base n d : ℕ} (x : Data (2 + 8))
    (hp : x.regs 0 = addr) (hb : x.regs 2 = base) (hn : x.regs 3 = n) (hd : x.regs 4 = d)
    (one : Fits w 1) :
    ∃ y, ExecWithin w clear x y 5 ∧ y.regs 0 = addr ∧
      y.comap (Fin.natAdd 2) = initial d base n x.mem := by
  wram_exec (disch := apply one.of_le; decide) [clear]
  refine ⟨by wram_simp [hp], Data.ext (funext fun i => ?_) rfl⟩
  fin_cases i <;> wram_simp [Data.comap_regs, initial] <;>
    first | exact hb | exact hn | exact hd | rfl

/-- The claim stage takes fourteen instructions, independently of the dimensions. -/
theorem claims_exec {w addr base n d : ℕ} (x : Data (2 + 8))
    (hp : x.regs 0 = addr) (header : Block.HoldsList addr [base, n, d] x.mem)
    (room : Fits w (addr + 2)) :
    ∃ y, ExecWithin w claims x y 14 ∧ y.regs 0 = addr ∧
      y.comap (Fin.natAdd 2) = initial d base n x.mem := by
  obtain ⟨a, run, ptr, hb, hn, hd, hm⟩ :=
    FrameHeader.exec (off := 0) args x hp header room
  obtain ⟨y, hy, py, ready⟩ := clear_exec a ptr hb hn hd (room.of_le (by omega))
  exact ⟨y, run.seq hy, py, hm ▸ ready⟩

/-- The guard stage can reuse the same bank even after the claim draw has overwritten it. -/
theorem guards_exec {w addr base n : ℕ} (x : Data (2 + 8))
    (hp : x.regs 0 = addr) (header : Block.HoldsList (addr + 3) [base, n] x.mem)
    (room : Fits w (addr + 4)) :
    ∃ y, ExecWithin w guards x y 12 ∧ y.regs 0 = addr ∧
      y.comap (Fin.natAdd 2) = initial 1 base n x.mem := by
  obtain ⟨a, run, ptr, hb, hn, hm⟩ :=
    FrameHeader.pair_exec (off := 3) pairArgs x hp header room
  have one : Fits w 1 := room.of_le (by omega)
  have set : ExecWithin w (.op (B := .exact) (.const 4 1)) a (a.set 4 1) 1 :=
    ExecWithin.const one
  obtain ⟨y, hy, py, ready⟩ := clear_exec (base := base) (n := n) (addr := addr) (d := 1)
    (a.set 4 1) (by wram_simp; exact ptr) (by wram_simp; exact hb) (by wram_simp; exact hn)
    (Data.set_regs_self ..) one
  rw [Data.set_mem, hm] at ready
  exact ⟨y, run.seq (set.seq hy), py, ready⟩

end Cslib.WordRAM.GuessFrame.PackedWords.Header
