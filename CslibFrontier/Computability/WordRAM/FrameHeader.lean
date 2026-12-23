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
# Loading two or three consecutive frame header words

## Main results

* `pair_exec` loads the base and count for a one-bit guard draw.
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
abbrev slot {k : ℕ} (bank : Fin k ↪ Fin n) (i : Fin k) := Fin.natAdd 2 (bank i)

/-- Read a pair of adjacent words while retaining the configuration pointer. -/
def pair (off : ℕ) (bank : Fin 2 ↪ Fin n) : Code .exact (2 + n) :=
  (load (slot bank 0) off).seq (load (slot bank 1) (off + 1))

/-- The base and count of a packed draw need no third header word. -/
theorem pair_exec {w addr off base count : ℕ} (bank : Fin 2 ↪ Fin n) (x : Data (2 + n))
    (hp : x.regs (ptr n) = addr)
    (header : Block.HoldsList (addr + off) [base, count] x.mem)
    (hf : Fits w (addr + off + 1)) :
    ∃ y, ExecWithin w (pair off bank) x y 6 ∧ y.regs (ptr n) = addr ∧
      y.regs (slot bank 0) = base ∧ y.regs (slot bank 1) = count ∧ y.mem = x.mem := by
  simp only [Block.holdsList_cons_iff, Block.holdsList_nil, and_true] at header
  have hc (i) : ptr n ≠ slot bank i := Fin.castAdd_ne_natAdd _ _
  have ht (i) : slot bank i ≠ tmp n := (Fin.castAdd_ne_natAdd _ _).symm
  have hi : Function.Injective (slot bank) := (Fin.natAdd_injective _ 2).comp bank.injective
  have h01 := hi.ne (by decide : (0 : Fin 2) ≠ (1 : Fin 2))
  wram_exec (disch := first | apply hf.of_le; omega | omega) [pair, load, hp, hc, hf]
  wram_simp [hp, hc, ht, h01, ← Nat.add_assoc, header.1, header.2]

private def firstTwo (bank : Fin 3 ↪ Fin n) : Fin 2 ↪ Fin n :=
  ⟨fun i => bank i.castSucc, bank.injective.comp (Fin.castSucc_injective _)⟩

/-- Load destination, table and length into the three selected registers. -/
def code (off : ℕ) (bank : Fin 3 ↪ Fin n) : Code .exact (2 + n) :=
  (pair off (firstTwo bank)).seq
    (load (slot bank 2) (off + 2))

/-- The loader preserves memory and the header pointer, including at a nonzero offset. -/
theorem exec {w addr off dst table len : ℕ} (bank : Fin 3 ↪ Fin n) (x : Data (2 + n))
    (hp : x.regs (ptr n) = addr) (header : Block.HoldsList (addr + off) [dst, table, len] x.mem)
    (hf : Fits w (addr + off + 2)) :
    ∃ y, ExecWithin w (code off bank) x y 9 ∧ y.regs (ptr n) = addr ∧
      y.regs (slot bank 0) = dst ∧
      y.regs (slot bank 1) = table ∧
      y.regs (slot bank 2) = len ∧ y.mem = x.mem := by
  have hh : Block.HoldsList (addr + off) ([dst, table] ++ [len]) x.mem := header
  obtain ⟨pairHeader, last⟩ := Block.holdsList_append_iff.mp hh
  have h2 : x.mem (addr + off + 2) = len := (Block.holdsList_cons_iff.mp last).1
  obtain ⟨a, ha, hptr, h0, h1, hm⟩ := pair_exec (firstTwo bank) x hp pairHeader
    (hf.of_le (by omega))
  change a.regs (slot bank 0) = dst at h0
  change a.regs (slot bank 1) = table at h1
  have hc : ptr n ≠ slot bank 2 := Fin.castAdd_ne_natAdd _ _
  have ht (i) : slot bank i ≠ tmp n := (Fin.castAdd_ne_natAdd _ _).symm
  have hi : Function.Injective (slot bank) := (Fin.natAdd_injective _ 2).comp bank.injective
  have h02 := hi.ne (by decide : (0 : Fin 3) ≠ (2 : Fin 3))
  have h12 := hi.ne (by decide : (1 : Fin 3) ≠ (2 : Fin 3))
  apply WP.exists_execWithin
  rw [code]
  wram_call ha
  wram_exec (disch := first | apply hf.of_le; omega | omega) [load, hptr]
  wram_simp [hptr, hc, ht, h02, h12, ← Nat.add_assoc, h0, h1, h2, hm]

/-- The pair of loads occupies six instructions at every offset. -/
theorem pair_size (off : ℕ) (bank : Fin 2 ↪ Fin n) : (pair off bank).size = 6 := by
  simp only [pair, load, Code.size, Cslib.Program.Code.size]

/-- The three-field header occupies nine instructions at every offset. -/
theorem code_size (off : ℕ) (bank : Fin 3 ↪ Fin n) : (code off bank).size = 9 := by
  simp only [code, pair, load, Code.size, Cslib.Program.Code.size]

end Cslib.WordRAM.FrameHeader
