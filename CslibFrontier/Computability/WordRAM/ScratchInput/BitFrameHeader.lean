/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
public import CslibFrontier.Computability.WordRAM.FrameHeader
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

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

private abbrev slot (bank : Fin 10 ↪ Fin n) (i : Fin 10) := Fin.natAdd 2 (bank i)

private def inputs (bank : Fin 10 ↪ Fin n) : Fin 3 ↪ Fin n :=
  (Fin.castAddEmb 7).trans bank

/-- Load the three parameters and run the descriptor loop in the selected bank. -/
def code (bank : Fin 10 ↪ Fin n) : Code .exact (2 + n) :=
  (FrameHeader.code 0 (inputs bank)).seq (Loop.code.rename (slot bank))

/-- Install the frame within the cost of the loop plus nine instructions.
Only the addresses of source bits actually requested by the pins need bounds. -/
theorem exec {w addr dst table : ℕ} (bank : Fin 10 ↪ Fin n) (pins : List Source)
    (x : Data (2 + n)) (hp : x.regs (FrameHeader.ptr n) = addr)
    (header : Block.HoldsList addr [dst, table, pins.length] x.mem)
    (hf : Fits w (addr + 2)) (hbase : Fits w (dst + pins.length))
    (hsep : table + 2 * pins.length ≤ dst) (ht : Loop.Table x.mem table pins)
    (hread : ∀ a i, Source.bit a i ∈ pins → a < dst ∧ Fits w (x.mem a))
    (hshift : ∀ a i, Source.bit a i ∈ pins → Fits w i) :
    ∃ y, ExecWithin w (code bank) x y (17 * pins.length + 14) ∧
      y.regs (FrameHeader.ptr n) = addr ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) dst pins.length := by
  apply WP.exists_execWithin
  unfold code
  wram_call (FrameHeader.exec (off := 0) (inputs bank) x hp header hf)
    with z ⟨hz, hb, htab, hlen, hm⟩
  change z.regs (slot bank Loop.base) = dst at hb
  change z.regs (slot bank Loop.ptr) = table at htab
  change z.regs (slot bank Loop.remaining) = pins.length at hlen
  wram_call (Loop.exec pins) renamed ((Fin.natAdd_injective _ 2).comp bank.injective)
    [hb, htab, hlen, hm, hf.of_le (Nat.le_add_left ..), hbase, hsep, ht, hread, hshift]
    with y ⟨⟨hy, -, -⟩, hframe⟩
  grind

end Cslib.WordRAM.BitFrame.Header
