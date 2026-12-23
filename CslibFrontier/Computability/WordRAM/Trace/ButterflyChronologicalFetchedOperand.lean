/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Operand lookup from a packed predecessor and a program tape

Read the PC from the second word of the predecessor, fetch the instruction,
and use one of its three operand fields as a register index. Both the selector
and the value are truncated to the simulated width. The opcode survives the
second read.

## Main results

* `exec_readback` recovers the opcode, selector and register value in one run.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand.Fetched

open Clock

private abbrev fetch : Fin 15 → Fin 33 := Fin.castAdd 18
private abbrev read : Fin 18 → Fin 33 := Fin.natAdd 15

private def argReg (i : Fin 3) : Fin 33 := fetch (![12, 13, 14] i)

/-- One of the three numeric operand fields of the instruction record. -/
@[expose] def field (f : Uniform.Record) (i : Fin 3) : ℕ := ![f.first, f.second, f.third] i

private def prepare (i : Fin 3) : Code .exact 33 :=
  .op (.exactBin .mod (read selector) (argReg i) (read 4))

/-- Fetch the program record, then read the selected operand. -/
def code (i : Fin 3) : Code .exact 33 :=
  .seq (Fetch.FromRow.code.rename fetch) (.seq (prepare i) (Operand.code.rename read))

/-- Both banks receive the same memory. The fetch bank starts at the PC word. -/
@[expose] def initial (L : Fetch.ProgramTape.Layout) (base r k w : ℕ) (mem : ℕ → ℕ) : Data 33 :=
  (Fetch.FromRow.initial L (base + k) k mem).banks (Operand.initial base 0 r k w mem).regs

/-- The decoded operand value. -/
abbrev value : Fin 33 := Fin.natAdd 15 Operand.value

/-- Fetched opcode carried forward to the datapath. -/
abbrev opcode : Fin 33 := Fin.castAdd 18 (11 : Fin 15)

/-- Truncated selector retained by the reader. -/
abbrev index : Fin 33 := Fin.natAdd 15 Operand.selector

/-- Execute an operand lookup on the serialized program, including an absent instruction
and an out-of-range register. Only a fetched record needs address space.
The modulo result must fit. Only a zero-width, in-range read needs room
for the two additional header columns independently of the row extent. -/
theorem exec_readback {m base r k w : ℕ} (L : Fetch.ProgramTape.Layout)
    (p : List (Jobs.Instruction .exact r)) (i : Fin 3)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (room : Fits m (base + (r + 2) * k)) (wide : k ≤ m)
    (img : Fetch.ProgramTape.Image L p mem)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    let f := fields p[s.pc]?
    let n := field f i % 2 ^ w
    Fits m (if k = 0 ∧ n < r then n + 2 else n) →
    (s.pc < L.count → Fits m (L.base + 4 * s.pc + 3)) →
    ∃ y, ExecWithin m (code i) (initial L base r k w mem) y (22 * k + 33) ∧
      y.mem = mem ∧ y.regs value = PublicControl.register s (field f i % 2 ^ w) ∧
        y.regs opcode = f.opcode ∧ y.regs index = field f i % 2 ^ w := by
  intro row s f n indexFit haddr
  have pc : (BitString.equivFin k (PackedFieldScan.bits mem (base + k) k)).val = s.pc := by
    rw [show PackedFieldScan.bits mem (base + k) k = _ from by
      simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul] using
        Header.block_read mem before image (0 : Fin (r + 1)).succ]
    rfl
  have hpc : Fits m (base + k + k) := room.of_le (by rw [Nat.add_mul, Nat.two_mul]; omega)
  obtain ⟨a, ha, ham, hout⟩ :=
    Fetch.FromRow.exec_readback L p (base + k) mem wide hpc img (by rwa [pc])
  rw [pc] at hout
  let regs := (Operand.initial base 0 r k w mem).regs
  let b := a.banks regs
  have left (j : Fin 15) : b.regs (fetch j) = a.regs j := by
    simp only [b, Data.banks, Fin.addCases_left]
  have arg : b.regs (argReg i) = field f i := by
    unfold argReg
    rw [left, ← show Fetch.FromRow.output a = f from hout]
    fin_cases i <;> rfl
  let c := b.set (read selector) n
  have mid : ExecWithin m (prepare i) b c 1 := by
    have pos := Nat.two_pow_pos w
    have fit : Fits m n := indexFit.of_le (by split <;> omega)
    apply WP.execWithin
    wram_exec [prepare, arg, show b.regs (read 4) = 2 ^ w from rfl, pos, fit]
    rfl
  have view : c.comap read = Operand.initial base n r k w mem := by
    have h : b.comap read = Operand.initial base 0 r k w mem :=
      Data.ext (funext fun _ => by simp only [b, Data.comap_regs, Data.banks,
        Fin.addCases_right, regs]) ham
    unfold c
    rw [Data.comap_set (Fin.natAdd_injective 18 15), h, Operand.initial, Data.set_set]
    rfl
  obtain ⟨d, hd, hdm, hdv⟩ := Operand.exec_row_with_cap (i := n) (cap := w)
    before (Operand.initial base n r k w mem) (fun _ _ => rfl)
      (fun hk hi => by simpa only [hk, hi, and_self, ↓reduceIte] using indexFit)
      (fun _ => ⟨room, wide⟩) image
  let y := d.extend read c
  have right (j : Fin 18) : y.regs (read j) = d.regs j :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 18 15) d _ j _ rfl
  refine ⟨y, ((ha.banks_left regs).seq (mid.seq
    ((view.symm ▸ hd).rename (Fin.natAdd_injective 18 15)))).mono (by omega),
    hdm, (right _).trans hdv, ?_, (right _).trans (hd.regs_eq Operand.preserves_selector)⟩
  change y.regs (fetch 11) = _
  unfold y c
  rw [Data.extend_regs_of_forall_ne d _ _ fun j => (Fin.castAdd_ne_natAdd _ j).symm,
    Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd _ _), left]
  exact congrArg Uniform.Record.opcode hout

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Operand.Fetched
