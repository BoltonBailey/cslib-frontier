/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySelectedDatapath
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiveEvent
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyActiveSweep
import CslibFrontier.Computability.WordRAM.BankUpdates
import Mathlib.Tactic.FinCases

/-!
# Check the event fields of a chronological bucket

## Main definitions

* `eventSweep` runs the selector on each offset and checks the active events.

## Main results

* `eventSweep_exec` gives the event predicate used by the chronological verifier.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry

open Layers Clock EventReplay.Caller

private abbrev lowReg : Fin 193 → Fin 235 := Fin.castAdd 41 ∘ Fin.castAdd 1
private abbrev result : Fin 235 := Fin.natAdd 194 EventReplay.verdict

private def choose : Code .exact 235 :=
  (select.rename (Fin.castAdd 1)).rename (Fin.castAdd 41)

/-- Reset the selector and event reader, then check the live packet on active rows. -/
def eventSweep : Code .exact (4 + 235 + 235) :=
  ActiveSweep.code choose (live evaluate datapath currentAddress)
    (lowReg zero) (lowReg active) result (lowReg 0)

private theorem choose_exec {m r k w : ℕ} {x y : Data 193}
    (h : ExecWithin m select x y 28) (hm : y.mem = x.mem) :
    ExecWithin m choose (liveInput r k w x) (liveInput r k w y) 28 := by
  let shift := fun _ : Fin 1 => (r + 2) * k + (w + 1)
  unfold liveInput EventReplay.Caller.template
  rw [show (y.banks shift).mem = x.mem from hm]
  exact (h.banks_left shift).banks_left _

/-- Sweep every offset of the lane. Only active offsets need space for the row,
the tape record and the event field. The reader compares both the probe and the command. -/
theorem eventSweep_exec {h low r k w base m : ℕ} (tape : Fetch.ProgramTape.Layout)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : PublicWiring.Row r k) (mem : ℕ → ℕ) (scratch : Data 235)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc
    let now := terminalTick v out
    let signals := fun o => RowAdjacency.clockSignals control alu w p
      (RowAdjacency.readRow (rowPart (before o))) (slotPart (now o))
    let window := fun o : Offset low => L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop
    let cost := 88 * k + 11 * (w + 1) + 185 + (16 * EventOutput.probeWidth w + 75)
    Fits m (2 ^ low) → (∀ o : Offset low, Fits m (L.origin + o.val)) →
    (∀ o : Offset low, window o →
      Fits m (L.previous o.val + (r + 2) * k) ∧ Fits m (L.current o.val + tickWidth r k w) ∧
      let pc := (rowPart (before o) .value).val
      pc < tape.count → Fits m (tape.base + 4 * pc + 3)) →
    k ≤ m → Fits m (Arithmetic.budget w) → Fetch.ProgramTape.Image tape p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m eventSweep
        (OffsetSweep.initial (2 ^ low) (liveInput r k w (initial tape L 0 r k w mem)) scratch) y
        (2 ^ low * (28 + (cost + 2) + 235 + 6) + 2) ∧ y.mem = mem ∧
      y.regs (OffsetSweep.verdict 235) ≤ 1 ∧ (y.regs (OffsetSweep.verdict 235) = 1 ↔
        ∀ o, window o → List.ofFn (eventPart (now o)) =
          EventOutput.format w (rowPart (before o) .status).val (signals o).action) := by
  intro L P before now signals window cost limit origin room hk wide image ho hi hf
  apply ActiveSweep.exec (T := 28) (U := cost) choose (live evaluate datapath currentAddress)
    (lowReg zero) (lowReg active) result (lowReg 0) window
    (liveInput r k w (initial tape L 0 r k w mem)) scratch
    (fun o => List.ofFn (eventPart (now o)) =
      EventOutput.format w (rowPart (before o) .status).val (signals o).action) limit
  intro o
  have reset : (initial tape L 0 r k w mem).set 0 o.val = initial tape L o.val r k w mem := by
    have low : (Chronological.initial L 0 mem).set 0 o.val = Chronological.initial L o.val mem :=
      Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
    change (initial tape L 0 r k w mem).set (Fin.castAdd 175 (Fin.castAdd 5 0)) o.val = _
    simp only [initial, Data.banks_set_left, low]
  rw [show lowReg 0 = Fin.castAdd 41 (Fin.castAdd 1 (0 : Fin 193)) from rfl, liveInput_set, reset]
  obtain ⟨a, run, hm, hz, hb, ha, ready⟩ := selected_exec (base := base) tape control alu p v o
    fixedAt pre ticks start mem out inc (origin o) (fun lo lt => by
      obtain ⟨old, current, prog⟩ := room o ⟨lo, lt⟩
      exact ⟨old, current.of_le (by unfold tickWidth L; omega), prog⟩) hk wide image ho hi hf
  have reg (i : Fin 193) : (liveInput r k w a).regs (lowReg i) = a.regs i := by
    simp only [liveInput, EventReplay.Caller.template, lowReg, Function.comp_apply,
      Data.banks, Fin.addCases_left]
  refine ⟨_, choose_exec run hm, hm, (reg zero).trans hz, (reg active).le.trans hb, ?_, ?_⟩
  · rw [reg]; exact ha
  intro h
  rw [reg] at h
  obtain ⟨u, hu, um, _, cur, action, _, _, _, status, _⟩ := ready h
  obtain ⟨y, hy, frame, bit, test⟩ := live_exec (base := base) v o fixedAt pre ticks out
    evaluate datapath currentAddress a u hu (um.trans hm.symm)
    (wide.of_le (by unfold Arithmetic.budget; omega))
    ((room o (ha.mp h)).2.1.of_le (by unfold tickWidth L; omega))
    (by rw [hm]; exact ho) cur
  rw [action, status] at test
  exact ⟨y, hy, (congrArg Data.mem frame).trans (um.trans hm.symm), bit, test⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry
