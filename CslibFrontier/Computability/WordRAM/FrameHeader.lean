/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Loading a three-word frame header

## Main results

* `exec` reads three consecutive words from an offset in a configuration block.
  The bit frame starts at offset zero and the guess frame can follow it at offset three.
-/

public section

namespace Cslib.WordRAM.FrameHeader

variable {n : ℕ}

/-- Header pointer, kept separate from the loop bank. -/
abbrev ptr (n : ℕ) : Fin (2 + n) := Fin.castAdd n 0

private abbrev tmp (n : ℕ) : Fin (2 + n) := Fin.castAdd n 1

/-- Read one word at a fixed offset from the configuration pointer. -/
def load (dst : Fin (2 + n)) (offset : ℕ) : Code .exact (2 + n) :=
  .seq (.op (.const (tmp n) offset))
    (.seq (.op (.exactBin .add (tmp n) (ptr n) (tmp n))) (.op (.load dst (tmp n))))

/-- Loading one word takes three instructions and leaves memory intact. -/
theorem load_exec {w off : ℕ} (dst : Fin (2 + n)) (x : Data (2 + n))
    (room : Fits w (x.regs (ptr n) + off)) :
    ∃ y, ExecWithin w (load dst off) x y 3 ∧ y.mem = x.mem ∧
      y.regs dst = x.mem (x.regs (ptr n) + off) := by
  wram_exec [load, room, room.of_le (Nat.le_add_left ..)]
  wram_simp

/-- Location in the selected bank beyond the two loader registers. -/
abbrev slot (bank : Fin 3 ↪ Fin n) (i : Fin 3) := Fin.natAdd 2 (bank i)

/-- Load destination, table and length into the three selected registers. -/
def code (off : ℕ) (bank : Fin 3 ↪ Fin n) : Code .exact (2 + n) :=
  ((load (slot bank 0) off).seq (load (slot bank 1) (off + 1))).seq
    (load (slot bank 2) (off + 2))

/-- The loader preserves memory and the header pointer, including at a nonzero offset. -/
theorem exec {w addr off dst table len : ℕ} (bank : Fin 3 ↪ Fin n) (x : Data (2 + n))
    (hp : x.regs (ptr n) = addr) (header : Block.HoldsList (addr + off) [dst, table, len] x.mem)
    (hf : Fits w (addr + off + 2)) :
    ∃ y, ExecWithin w (code off bank) x y 9 ∧ y.regs (ptr n) = addr ∧
      y.regs (slot bank 0) = dst ∧
      y.regs (slot bank 1) = table ∧
      y.regs (slot bank 2) = len ∧ y.mem = x.mem := by
  simp only [Block.holdsList_cons_iff, Block.holdsList_nil, Nat.add_assoc, Nat.reduceAdd,
    and_true] at header
  obtain ⟨h0, h1, h2⟩ := header
  have hc (i) : ptr n ≠ slot bank i := Fin.castAdd_ne_natAdd _ _
  have ht (i) : slot bank i ≠ tmp n := (Fin.castAdd_ne_natAdd _ _).symm
  have hi : Function.Injective (slot bank) := (Fin.natAdd_injective _ 2).comp bank.injective
  have h01 := hi.ne (by decide : (0 : Fin 3) ≠ (1 : Fin 3))
  have h02 := hi.ne (by decide : (0 : Fin 3) ≠ (2 : Fin 3))
  have h12 := hi.ne (by decide : (1 : Fin 3) ≠ (2 : Fin 3))
  wram_exec (disch := first | apply hf.of_le; omega | omega) [code, load, hp, hc, hf]
  wram_simp [hp, hc, ht, h01, h02, h12, Nat.add_assoc, h0, h1, h2]

end Cslib.WordRAM.FrameHeader
