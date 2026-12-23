/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Read the choice slot in a terminal clock row

## Main definitions

* `initial` supplies the slot address, the length and the power of two used to split the word.
* `code` reads the slot and replaces the scan verdict and value by the choice and claim.

## Main results

* `physical_exec` recovers both components of the terminal slot directly from the
  outgoing port image. The operation preserves memory, including for zero-width claims.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand.Slot

open Layers Clock

private abbrev cap : Fin 9 := 8

/-- The decoded claimed read word. -/
abbrev claim : Fin 9 := Fin.castAdd 1 PackedFieldScan.value

/-- The decoded binary-choice flag. -/
abbrev bit : Fin 9 := Fin.castAdd 1 PackedFieldScan.verdict

private def splitWord : Code .exact 9 :=
  .seq (.op (.exactBin .div bit claim cap)) (.op (.exactBin .mod claim claim cap))

/-- Read and split the little-endian claimed load and trailing choice bit. -/
def code : Code .exact 9 := .seq (PackedFieldScan.code.rename (Fin.castAdd 1)) splitWord

/-- The only inputs are the actual slot address and public word width. -/
@[expose] def initial (w atSlot : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  (PackedFieldScan.initial atSlot (w + 1) mem).banks (fun _ : Fin 1 => 2 ^ w)

/-- Decode the physical slot while preserving the shared memory. -/
private theorem exec {m w : ℕ} (atSlot : ℕ) (mem : ℕ → ℕ) (field : BitString (w + 1))
    (room : Fits m (atSlot + (w + 1))) (width : w + 1 ≤ m)
    (image : ∀ j : Fin (w + 1), mem (atSlot + j.val) = (field j).toNat) :
    ∃ y, ExecWithin m code (initial w atSlot mem) y (11 * (w + 1) + 4) ∧
      y.mem = mem ∧ y.regs bit = (field (Fin.last w)).toNat ∧
      y.regs claim = (BitString.equivFin w (field ∘ Fin.castAdd 1)).val := by
  let lo := (BitString.equivFin w (field ∘ Fin.castAdd 1)).val
  let hi := (field (Fin.last w)).toNat
  obtain ⟨a, ha, ham, hReg, _⟩ := PackedFieldScan.exec_encoded atSlot mem field room width image
  let b := a.banks (fun _ : Fin 1 => 2 ^ w)
  have hCap : b.regs cap = 2 ^ w := rfl
  have hValue : b.regs claim = (BitString.equivFin (w + 1) field).val := by
    simpa only [claim, b, Data.banks, Fin.addCases_left] using hReg
  have hpos := Nat.two_pow_pos w
  have hLo : lo < 2 ^ w := (BitString.equivFin w _).isLt
  have hu : (BitString.equivFin (w + 1) field).val = lo + hi * 2 ^ w :=
    BitString.val_equivFin_succ field
  have hMod : (BitString.equivFin (w + 1) field).val % 2 ^ w = lo := by
    rw [hu, Nat.mul_comm hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLo]
  have hDiv : (BitString.equivFin (w + 1) field).val / 2 ^ w = hi := by
    rw [hu, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hLo, Nat.zero_add]
  have hf : Fits m lo := hLo.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf' : Fits m hi := by fits [Bool.toNat_le (field (Fin.last w))]
  have step : ∃ y, ExecWithin m splitWord b y 2 ∧ y.mem = mem ∧
      y.regs bit = hi ∧ y.regs claim = lo := by
    wram_exec [splitWord, hValue, hCap, hpos, hMod, hDiv, hf, hf']
    wram_simp [b, Data.banks, ham]
  obtain ⟨y, run, hm, hb, hc⟩ := step
  exact ⟨y, (ha.banks_left (fun _ : Fin 1 => 2 ^ w)).seq run, hm, hb, hc⟩

/-- The native bit and load word are exactly the local claim in the occupied
terminal row of the current tick. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atSlot := L.current o.val + (r + 2) * k
    let slot := slotPart (terminalTick v out o)
    Fits m (atSlot + (w + 1)) → w + 1 ≤ m →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial w atSlot mem) y (11 * (w + 1) + 4) ∧
        y.mem = mem ∧ y.regs bit = slot.1.toNat ∧ y.regs claim = slot.2.val := by
  intro L P atSlot slot room width ho
  let q : BitString (w + 1) :=
    terminalTick v out o ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  have read (j : Fin (w + 1)) : mem (atSlot + j.val) = (q j).toNat := by
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w)
      (Fin.castAdd (EventOutput.outputWidth w) (Fin.natAdd ((r + 2) * k) j))
    have rb := current_read (base := base) v fixedAt pre ticks mem out ho o b
    simpa only [b, L, atSlot, q, terminalTick, Function.comp_apply, Fin.val_castAdd,
      Fin.val_natAdd, Nat.add_assoc] using rb
  exact exec atSlot mem q room width read

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand.Slot
