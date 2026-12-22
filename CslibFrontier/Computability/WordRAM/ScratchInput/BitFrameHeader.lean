/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Installing a bit frame from a three-word header

The caller supplies just the header pointer. The first three loads initialize
the destination, table pointer and count in the loop bank. The loop installs
the frame, preserving the header register for the next stage. The memory
holding the header can be reused as soon as the loads have finished.

## Main results

* `BitFrame.Header.exec` gives the memory image, register and time bound
  for a fixed program inside an arbitrary larger register file.
-/

public section

namespace Cslib.WordRAM.BitFrame.Header

variable {n : ℕ}

/-- Header pointer, kept separate from the loop bank. -/
abbrev ptr (n : ℕ) : Fin (2 + n) := Fin.castAdd n 0

private abbrev tmp (n : ℕ) : Fin (2 + n) := Fin.castAdd n 1

private def load (dst : Fin (2 + n)) (offset : ℕ) : Code .exact (2 + n) :=
  .seq (.op (.const (tmp n) offset))
    (.seq (.op (.exactBin .add (tmp n) (ptr n) (tmp n))) (.op (.load dst (tmp n))))

private abbrev slot (bank : Fin 10 ↪ Fin n) (i : Fin 10) := Fin.natAdd 2 (bank i)

private def init (bank : Fin 10 ↪ Fin n) : Code .exact (2 + n) :=
  ((load (slot bank Loop.base) 0).seq (load (slot bank Loop.ptr) 1)).seq
    (load (slot bank Loop.remaining) 2)

private theorem exec_init {w addr : ℕ} (bank : Fin 10 ↪ Fin n) (x : Data (2 + n))
    (hp : x.regs (ptr n) = addr) (hf : Fits w (addr + 2)) :
    ∃ y, ExecWithin w (init bank) x y 9 ∧ y.regs (ptr n) = addr ∧
      y.regs (slot bank Loop.base) = x.mem addr ∧
      y.regs (slot bank Loop.ptr) = x.mem (addr + 1) ∧
      y.regs (slot bank Loop.remaining) = x.mem (addr + 2) ∧ y.mem = x.mem := by
  have hc (i) : ptr n ≠ slot bank i := Fin.castAdd_ne_natAdd _ _
  have ht (i) : slot bank i ≠ tmp n := (Fin.castAdd_ne_natAdd _ _).symm
  have hi : Function.Injective (slot bank) := (Fin.natAdd_injective _ 2).comp bank.injective
  have h01 := hi.ne (by decide : Loop.base ≠ Loop.ptr)
  have h02 := hi.ne (by decide : Loop.base ≠ Loop.remaining)
  have h12 := hi.ne (by decide : Loop.ptr ≠ Loop.remaining)
  wram_exec (disch := first | apply hf.of_le; omega | omega) [init, load, hp, hc, hf]
  wram_simp [hp, hc, ht, h01, h02, h12, Nat.add_zero]

/-- Load the three parameters and run the descriptor loop in the selected bank. -/
def code (bank : Fin 10 ↪ Fin n) : Code .exact (2 + n) :=
  (init bank).seq (Loop.code.rename (slot bank))

/-- Install the frame within the cost of the loop plus nine instructions.
Only the addresses of source bits actually requested by the pins need bounds. -/
theorem exec {w addr dst table : ℕ} (bank : Fin 10 ↪ Fin n) (pins : List Source)
    (x : Data (2 + n)) (hp : x.regs (ptr n) = addr)
    (header : Block.HoldsList addr [dst, table, pins.length] x.mem)
    (hf : Fits w (addr + 2)) (hbase : Fits w (dst + pins.length))
    (hsep : table + 2 * pins.length ≤ dst) (ht : Loop.Table x.mem table pins)
    (hread : ∀ a i, Source.bit a i ∈ pins → a < dst ∧ Fits w (x.mem a))
    (hshift : ∀ a i, Source.bit a i ∈ pins → Fits w i) :
    ∃ y, ExecWithin w (code bank) x y (17 * pins.length + 14) ∧
      y.regs (ptr n) = addr ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) dst pins.length := by
  simp only [Block.holdsList_cons_iff, Block.holdsList_nil, Nat.add_assoc, Nat.reduceAdd,
    and_true] at header
  obtain ⟨hc0, hc1, hc2⟩ := header
  apply WP.exists_execWithin
  unfold code
  wram_call (exec_init bank x hp hf) with z ⟨hz, hb, htab, hlen, hm⟩
  rw [hc0] at hb
  rw [hc1] at htab
  rw [hc2] at hlen
  wram_call (Loop.exec pins) renamed ((Fin.natAdd_injective _ 2).comp bank.injective)
    [hb, htab, hlen, hm, hf.of_le (Nat.le_add_left ..), hbase, hsep, ht, hread, hshift]
    with y ⟨⟨hy, -, -⟩, hframe⟩
  grind

end Cslib.WordRAM.BitFrame.Header
