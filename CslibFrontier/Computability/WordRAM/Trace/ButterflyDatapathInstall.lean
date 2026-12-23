/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.FinCases

/-!
# Evaluate the clock datapath directly from live reader registers

## Main definitions

* `inputs` lists the eleven fields supplied by the header, operand and slot readers.
* `template` initializes the control constants for the datapath bank.
* `evaluate` installs the fields and executes the combined action and arithmetic program.

## Main results

* `exec_tick` proves the clock semantics in any disjoint register bank while keeping
  the original memory and the registers outside that bank unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath

open PublicControl RowAdjacency

namespace Install

private def destination : Fin 14 → Fin 51 :=
  ![0, 1, 2, 3, 4, 5, 6, 23, 24, 26, 27, 28, 29, 50]

private def argument : Fin 14 → Fin 11 :=
  ![0, 1, 3, 4, 5, 7, 8, 9, 10, 0, 2, 5, 6, 9]

/-- Words supplied by the native header, operand, and slot readers. -/
@[expose] def inputs {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) : Fin 11 → ℕ :=
  ![f.opcode, f.first, f.second, f.third, a, b, c, slot.1.toNat, slot.2.val, state, ret]

/-- Initial width and instruction constants, before loading the live inputs. -/
@[expose] def template (w : ℕ) (mem : ℕ → ℕ) : Data 51 :=
  initial w 0 0 ⟨0, 0, 0, 0⟩ 0 0 0 (false, 0) mem

/-- Install the fourteen datapath fields from eleven reader registers, then execute one tick. -/
def evaluate {s : ℕ} (source : Fin 11 → Fin s) (bank : Fin 51 ↪ Fin s) : Code .exact s :=
  .seq (copyBank (source ∘ argument) (bank ∘ destination) (bank 0)) (Datapath.code.rename bank)

private theorem at_destination {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (i : Fin 14) :
    (initial w state ret f a b c slot mem).regs (destination i) =
      inputs state ret f a b c slot (argument i) := by
  fin_cases i <;> rfl

private theorem away_left {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (j : Fin 26)
    (hj : ∀ i, destination i ≠ Fin.castAdd 25 j) :
    (Action.Clocked.initial state ret f a b slot.1 slot.2.val mem).regs j =
      (Action.Clocked.initial 0 0 ⟨0, 0, 0, 0⟩ 0 0 false 0 mem).regs j := by
  fin_cases j <;> first
    | rfl
    | exact False.elim (by revert hj; decide)

private theorem away_right (w state : ℕ) (f : Uniform.Record) (b c : ℕ) (mem : ℕ → ℕ)
    (j : Fin 25) (hj : ∀ i, destination i ≠ Fin.natAdd 26 j) :
    (Arithmetic.Clocked.initial w state f.opcode f.second b c mem).regs j =
      (Arithmetic.Clocked.initial w 0 0 0 0 0 mem).regs j := by
  fin_cases j <;> first
    | rfl
    | exact False.elim (by revert hj; decide)

private theorem away_from_destination {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (j : Fin 51)
    (hj : ∀ i, destination i ≠ j) :
    (initial w state ret f a b c slot mem).regs j = (template w mem).regs j := by
  refine Fin.addCases (m := 26) (n := 25) (fun i hi => ?_) (fun i hi => ?_) j hj
  · simpa only [initial, template, Data.banks, Fin.addCases_left, Fin.val_zero] using
      away_left state ret f a b slot mem i hi
  · simpa only [initial, template, Data.banks, Fin.addCases_right] using
      away_right w state f b c mem i hi

/-- The reader packet supplies the exact action and arithmetic inputs, with opcode, state
and the second operand shared between banks. Every register outside the datapath is framed. -/
theorem exec_tick {m r k w s : ℕ} (source : Fin 11 → Fin s) (bank : Fin 51 ↪ Fin s)
    (separate : ∀ i j, source i ≠ bank j)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (x : Data s) (ready : x.comap bank = template w x.mem) (wide : Fits m (Arithmetic.budget w)) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    (∀ i, x.regs (source i) = inputs (row .status).val (row .value).val f
      (register pred f.first) (register pred f.second) (register pred f.third) slot i) →
    ∃ y, ExecWithin m (evaluate source bank) x y 78 ∧
      (∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j) ∧
      y.mem = x.mem ∧ action (y.comap bank) = z.action ∧ y.regs (bank fault) = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then y.regs (bank value) else pred.regs i) else 0) ∧
      y.regs (bank status) = (row .status).val ∧ y.regs (bank pcWord) = (row .value).val ∧
      y.regs (bank Datapath.destination) = f.first := by
  intro row regs pred f slot z values
  obtain ⟨a, run, mem, atField, saved⟩ := copyBank_exec (B := .exact)
    (source ∘ argument) (bank ∘ destination) (bank 0) (bank.injective.comp (by decide))
    (fun i j => separate _ _) m x
  have view : a.comap bank = initial w (row .status).val (row .value).val f
      (register pred f.first) (register pred f.second) (register pred f.third) slot x.mem := by
    refine Data.ext (funext fun j => ?_) mem
    by_cases hit : ∃ i, destination i = j
    · obtain ⟨i, rfl⟩ := hit
      exact (atField i).trans ((values _).trans (at_destination _ _ _ _ _ _ _ _ _).symm)
    · push Not at hit
      exact (saved _ (fun i h => hit i (bank.injective h))).trans
        ((congrArg (fun d : Data 51 => d.regs j) ready).trans
          (away_from_destination _ _ _ _ _ _ _ _ j hit).symm)
  have tick := Datapath.exec_tick control alu p before now x.mem wide
  dsimp only at tick
  rw [← view] at tick
  obtain ⟨y, hy, ⟨hm, hv⟩, frame⟩ := ExecWithin.rename_post bank.injective tick
  exact ⟨y, run.seq hy, fun j hj => (frame j hj).trans (saved j (fun i => hj _)), hm, hv⟩

end Install

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath
