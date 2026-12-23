/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalArithmetic
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Control and arithmetic for one chronological tick

The two banks evaluate the same packed predecessor and current slot. The control
bank produces the action packet and retains the status, PC and destination.
The arithmetic bank supplies the writeback and fault. An inactive predecessor
clears both arithmetic outputs.

## Main results

* `Arithmetic.Clocked.exec_tick` gives the arithmetic buses for all predecessor states.
* `Datapath.exec_tick` runs both banks and relates their outputs to the clock signals.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic

open PublicControl Circuits Circuits.Boolean

/-- Each running arithmetic column either keeps its old truncated word or reads
the native writeback, and the shared fault wire is its overflow comparison. -/
private theorem signal_writeback {r w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (s : Registers r) (x : BinaryChoice.Slot w) :
    let f := Action.boundedFields w (fields p[s.pc]?)
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let n := ExactArithmetic.result w f.opcode f.second (register pred f.second)
      (register pred f.third)
    let z := RowAdjacency.signals control alu w p s x
    z.fault = decide (2 ^ w ≤ n) ∧
      ∀ i, z.arithmetic i = if i.val = f.first then n % 2 ^ w else pred.regs i := by
  intro f pred n z
  let rbits := stateBus w s
  obtain ⟨left, mid, right⟩ := Action.boundedFields_fits w (fields p[s.pc]?)
  have hm : regWords rbits = pred.regs := PublicControl.stateBus_value w s
  have hn (i : ℕ) : ExactArithmetic.readReg r w i (List.ofFn rbits) = register pred i := by
    rw [PublicControl.readReg_total s.pc rbits i, hm]
  have hw := ExactArithmetic.writeback (alu.correct r w) rbits f left mid right
  simp only [z, RowAdjacency.signals, RowAdjacency.tap,
    Action.decoded_bounded w (fields p[s.pc]?), eval_joint, Fin.append_right]
  simpa only [hn, hm] using hw

namespace Clocked

private abbrev bank : Fin 24 → Fin 25 := Fin.castAdd 1
private abbrev status : Fin 25 := 24

/-- The native low word, cleared during terminal padding. -/
abbrev value : Fin 25 := Fin.castAdd 1 Arithmetic.value

/-- Arithmetic fault flag, cleared during terminal padding. -/
abbrev fault : Fin 25 := Fin.castAdd 1 Arithmetic.fault

private def clear : Code .exact 25 := .seq (.op (.const value 0)) (.op (.const fault 0))

/-- Run writeback only when the predecessor has the running flag. -/
def code : Code .exact 25 := .branch (.eq status (bank 6)) (Arithmetic.code.rename bank) clear

/-- Insert the predecessor flag next to the arithmetic argument bank. -/
@[expose] def initial (w state : ℕ) (opcode : ℕ) (imm a b : ℕ) (mem : ℕ → ℕ) : Data 25 :=
  (Arithmetic.initial w opcode imm a b mem).banks (fun _ : Fin 1 => state)

private theorem idleSignals {r w k : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (row : PublicWiring.Row r k) (x : BinaryChoice.Slot w)
    (hs : (row .status).val ≠ 0) :
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) x
    z.fault = false ∧ z.current = ⟨0, fun _ => 0⟩ ∧ (∀ i, z.arithmetic i = 0) := by
  dsimp only
  match h : (row .status).val with
  | 0 => exact (hs h).elim
  | 1 | 2 =>
    rw [RowAdjacency.readRow, h]
    simp only [RowAdjacency.clockSignals]
    split <;> simp
  | _ + 3 =>
    simp [RowAdjacency.readRow, h, RowAdjacency.clockSignals]

/-- The fixed native writeback gives exactly the clock's selected arithmetic
word and overflow, including all canonical terminal signals. -/
theorem exec_tick {m r k w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (mem : ℕ → ℕ) (wide : Fits m (budget w)) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    ∃ y, ExecWithin m code (initial w (row .status).val f.opcode f.second
          (register pred f.second) (register pred f.third) mem) y 27 ∧
      y.mem = mem ∧ y.regs fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then y.regs value else pred.regs i) else 0) := by
  intro row s pred f slot z
  let x := initial w (row .status).val f.opcode f.second (register pred f.second)
    (register pred f.third) mem
  change ∃ y, ExecWithin m code x y 27 ∧ _
  have hStatus : x.regs status = (row .status).val := rfl
  have hZero : x.regs (bank 6) = 0 := rfl
  by_cases h : (row .status).val = 0
  · have hr := fits_register (w := w) pred (fun _ => Nat.mod_lt _ (Nat.two_pow_pos w))
    let arg := Arithmetic.initial w f.opcode f.second (register pred f.second)
      (register pred f.third) mem
    obtain ⟨a, ha, ham, hvalue, hfault⟩ :=
      exec_from f.opcode arg (fun _ _ => rfl) (hr f.second) (hr f.third) wide
    let regs := fun _ : Fin 1 => (row .status).val
    let y := a.banks regs
    have run := ha.banks_left regs
    have val : y.regs value = a.regs Arithmetic.value := by
      simp only [y, value, Data.banks, Fin.addCases_left]
    have hs : z = RowAdjacency.signals control alu w p s slot := by
      simp only [z, RowAdjacency.readRow, RowAdjacency.candidate, h, s, RowAdjacency.clockSignals]
    have hwrite := signal_writeback control alu p s slot
    refine ⟨y, ExecWithin.branch_pos (by simpa only [Cond.Holds, hStatus, hZero] using h) run,
      ham, ?_, by rw [hs, RowAdjacency.signals_current, ite_eq_left h],
      fun j => by rw [hs, hwrite.2, ite_eq_left h, val, hvalue]⟩
    rw [hs, hwrite.1]
    simpa only [y, fault, Data.banks, Fin.addCases_left] using hfault
  · obtain ⟨hf, hc, har⟩ := idleSignals control alu p row slot h
    refine ⟨(x.set value 0).set fault 0, (ExecWithin.branch_neg
        (by simpa only [Cond.Holds, hStatus, hZero] using h)
        ((ExecWithin.const (fits_zero m)).seq (ExecWithin.const (fits_zero m)))).mono (by decide),
      rfl, ?_, ?_, ?_⟩
    · rw [hf]
      wram_simp [Bool.toNat_false]
    · rw [ite_eq_right h]
      exact hc
    · intro j
      rw [ite_eq_right h]
      exact har j

end Clocked

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath

open PublicControl RowAdjacency

/-- Native action and arithmetic code over separate working registers. -/
def code : Code .exact 51 :=
  Action.Clocked.code.followedBy Arithmetic.Clocked.code

/-- Read the native action packet. -/
@[expose] def action (x : Data 51) : Packet := Action.Clocked.output (x.comap (Fin.castAdd 25))

/-- The predecessor status retained by native instruction evaluation. -/
abbrev status : Fin 51 := Fin.castAdd 25 Action.Clocked.status

/-- The predecessor PC or terminal value retained by native instruction evaluation. -/
abbrev pcWord : Fin 51 := Fin.castAdd 25 Action.Clocked.returned

/-- The decoded destination of the instruction. -/
abbrev destination : Fin 51 := Fin.castAdd 25 Action.Clocked.destination

/-- Arithmetic writeback word. -/
abbrev value : Fin 51 := Fin.natAdd 26 Arithmetic.Clocked.value

/-- Arithmetic overflow flag. -/
abbrev fault : Fin 51 := Fin.natAdd 26 Arithmetic.Clocked.fault

/-- Install the decoded status, value/PC, operands and local binary/load slot. -/
@[expose] def initial (w status ret : ℕ) (f : Uniform.Record) (operA operB operC : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) : Data 51 :=
  (Action.Clocked.initial status ret f operA operB slot.1 slot.2.val mem).banks
    (Arithmetic.Clocked.initial w status f.opcode f.second operB operC mem).regs

/-- The action, arithmetic word and fault leave the physical row packet
untouched, and together specify the clock's complete arithmetic and action
buses for either a running or terminal predecessor. -/
theorem exec_tick {m r k w : ℕ} (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (mem : ℕ → ℕ) (wide : Fits m (Arithmetic.budget w)) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    ∃ y, ExecWithin m code (initial w (row .status).val (row .value).val f
          (register pred f.first) (register pred f.second) (register pred f.third) slot mem) y 63 ∧
      y.mem = mem ∧ action y = z.action ∧ y.regs fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then y.regs value else pred.regs i) else 0) ∧
      y.regs status = (row .status).val ∧ y.regs pcWord = (row .value).val ∧
      y.regs destination = f.first := by
  intro row s pred f slot z
  have h12 : Fits m 12 := wide.of_le (by unfold Arithmetic.budget; omega)
  obtain ⟨a, ha, ham, hav⟩ := Action.Clocked.exec_tick control alu p before now mem h12
  obtain ⟨c, hc, hcm, hcf, hcc, hcv⟩ :=
    Arithmetic.Clocked.exec_tick control alu p before now mem wide
  let u := Arithmetic.Clocked.initial w (row .status).val f.opcode f.second
    (register pred f.second) (register pred f.third) mem
  have run : ExecWithin m Arithmetic.Clocked.code ⟨u.regs, a.mem⟩ c 27 := by
    rw [ham]
    exact hc
  let y := c.extend (Fin.natAdd 26) (a.banks u.regs)
  have low (i : Fin 26) : y.regs (Fin.castAdd 25 i) = a.regs i := by
    unfold y
    rw [Data.extend_regs_of_forall_ne c _ _ fun j => (Fin.castAdd_ne_natAdd i j).symm]
    simp only [Data.banks, Fin.addCases_left]
  have high (i : Fin 25) : y.regs (Fin.natAdd 26 i) = c.regs i :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 25 26) c _ i _ rfl
  refine ⟨y, (ha.banks_left u.regs).seq (run.banks_right a u.regs), hcm, ?_,
    (high _).trans hcf, hcc, ?_, ?_⟩
  · have view : y.comap (Fin.castAdd 25) = a := Data.ext (funext low) (hcm.trans ham.symm)
    exact (congrArg Action.Clocked.output view).trans hav
  · simpa only [value, high] using hcv
  · simpa only [status, pcWord, destination, low] using Action.Clocked.retained_inputs ha

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath
