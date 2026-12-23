/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetchedOperand
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSlot
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyDatapathInstall
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Evaluate a chronological tick from physical memory

## Main definitions

* `code` reads the predecessor header, three operands and the current slot, then evaluates
  the datapath on the resulting register values.

## Main results

* `physical_exec` identifies the action, fault bit and arithmetic update with the public
  clock signals. A program address is needed only when the program counter is in range.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Prepare

open Layers Clock

private def gather : Code .exact 124 :=
  Header.code.followedBy <| (Operand.Fetched.code 0).followedBy <|
    (Operand.Fetched.code 1).followedBy <| (Operand.Fetched.code 2).followedBy Operand.Slot.code

private def gathered (d : Data 16) (a b c : Data 33) (s : Data 9) : Data 124 :=
  d.banks (a.banks (b.banks (c.banks s.regs).regs).regs).regs

private def headerBank : Fin 16 → Fin 124 := Fin.castAdd 108
private def aBank : Fin 33 → Fin 124 := Fin.natAdd 16 ∘ Fin.castAdd 75
private def bBank : Fin 33 → Fin 124 := Fin.natAdd 49 ∘ Fin.castAdd 42
private def cBank : Fin 33 → Fin 124 := Fin.natAdd 82 ∘ Fin.castAdd 9
private def slotBank : Fin 9 → Fin 124 := Fin.natAdd 115

private def source : Fin 11 → Fin 124 :=
  ![aBank Operand.Fetched.opcode, aBank Operand.Fetched.index, bBank Operand.Fetched.index,
    cBank Operand.Fetched.index, aBank Operand.Fetched.value, bBank Operand.Fetched.value,
    cBank Operand.Fetched.value, slotBank Operand.Slot.bit, slotBank Operand.Slot.claim,
    headerBank Header.status, headerBank Header.value]

private def bank : Fin 51 ↪ Fin 175 := ⟨Fin.natAdd 124, Fin.natAdd_injective _ _⟩

/-- Read the five banks and pass their eleven outputs to the datapath. -/
def code : Code .exact 175 :=
  .seq (gather.rename (Fin.castAdd 51)) (Datapath.Install.evaluate (Fin.castAdd 51 ∘ source) bank)

/-- Each operand reader sees the same program tape and predecessor address. -/
@[expose] def initial (tape : Fetch.ProgramTape.Layout) (r k w prev atSlot : ℕ)
    (mem : ℕ → ℕ) : Data 175 :=
  let arg := Operand.Fetched.initial tape prev r k w mem
  let last := arg.banks (Operand.Slot.initial w atSlot mem).regs
  let readers := (Header.initial prev k mem).banks (arg.banks (arg.banks last.regs).regs).regs
  readers.banks (Datapath.Install.template w mem).regs

/-- The complete datapath reads the physical predecessor and slot and returns the actual
chronological action, arithmetic word, and overflow flag. -/
theorem physical_exec {h low r k w base m : ℕ} (tape : Fetch.ProgramTape.Layout)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : PublicWiring.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let prev := L.previous o.val
    let atSlot := L.current o.val + (r + 2) * k
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    Fits m (prev + (r + 2) * k) → Fits m (atSlot + (w + 1)) →
    k ≤ m → Fits m (Arithmetic.budget w) →
    Fetch.ProgramTape.Image tape p mem →
    (s.pc < tape.count → Fits m (tape.base + 4 * s.pc + 3)) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m code (initial tape r k w prev atSlot mem) y
        (88 * k + 11 * (w + 1) + 185) ∧ y.mem = mem ∧
      let result := y.comap (Fin.natAdd 124)
      Datapath.action result = z.action ∧ result.regs Datapath.fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then result.regs Datapath.value else pred.regs i) else 0) ∧
      result.regs Datapath.status = (row .status).val ∧
      result.regs Datapath.pcWord = (row .value).val ∧
        result.regs Datapath.destination = f.first := by
  intro L P prev atSlot before now row s pred f slot z hPrev hSlot hk wide image pcRoom ho hi hf
  have hw : w + 1 ≤ m := wide.lt_of_pow_le (k := w) (by unfold Arithmetic.budget; omega)
  have indexFit (n : ℕ) :
      Fits m (if k = 0 ∧ n % 2 ^ w < r then n % 2 ^ w + 2 else n % 2 ^ w) := by
    have := Nat.mod_lt n (Nat.two_pow_pos w)
    apply wide.of_le
    unfold Arithmetic.budget
    split <;> omega
  have hHeader := hPrev.of_le (show prev + k + k ≤ prev + (r + 2) * k by
    rw [Nat.add_mul, Nat.two_mul]
    omega)
  obtain ⟨_, hp⟩ := fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  obtain ⟨d, hd, hdm, hds, hdv⟩ := Header.exec_row prev mem before hHeader hk
    (fun j _ => congrFun hp j)
  obtain ⟨a, ha, ham, hav, hao, hai⟩ :=
    Operand.Fetched.exec_readback tape p 0 before mem hPrev hk image hp
      (indexFit _) pcRoom
  obtain ⟨b, hb, hbm, hbv, _, hbi⟩ :=
    Operand.Fetched.exec_readback tape p 1 before mem hPrev hk image hp
      (indexFit _) pcRoom
  obtain ⟨c, hc, hcm, hcv, _, hci⟩ :=
    Operand.Fetched.exec_readback tape p 2 before mem hPrev hk image hp
      (indexFit _) pcRoom
  obtain ⟨s, hs, hsm, hsb, hsv⟩ := Operand.Slot.physical_exec (base := base) v o
    fixedAt pre ticks mem out hSlot hw ho
  let g := gathered d a b c s
  have run := hd.followedBy_banks (ha.followedBy_banks (hb.followedBy_banks
    (hc.followedBy_banks hs hcm.symm (hsm.trans hcm.symm)) hbm.symm (hcm.trans hbm.symm))
    ham.symm (hbm.trans ham.symm)) hdm.symm (ham.trans hdm.symm)
  have values (i : Fin 11) : g.regs (source i) = Datapath.Install.inputs (row .status).val
      (row .value).val f (PublicControl.register pred f.first)
      (PublicControl.register pred f.second) (PublicControl.register pred f.third) slot i := by
    fin_cases i <;>
      first | exact hao | exact hai | exact hbi | exact hci | exact hav | exact hbv
            | exact hcv | exact hsb | exact hsv | exact hds | exact hdv
  let regs := (Datapath.Install.template w mem).regs
  let x := g.banks regs
  have ready : x.comap bank = Datapath.Install.template w x.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, bank, Function.Embedding.coeFn_mk, Data.comap_regs,
      Data.banks, Fin.addCases_right]
    rfl
  obtain ⟨y, hy, _, hm, post⟩ := Datapath.Install.exec_tick (Fin.castAdd 51 ∘ source) bank
    (fun i j => Fin.castAdd_ne_natAdd _ _) control alu p before now x ready wide
    (fun i => by simpa only [Function.comp_apply, x, Data.banks, Fin.addCases_left] using values i)
  exact ⟨y, ((run.banks_left regs).seq hy).mono (by omega), hm.trans hdm, post⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Prepare
