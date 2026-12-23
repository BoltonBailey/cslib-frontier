/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySelectedDatapath
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyColumnSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyActiveSweep

/-!
# Check successor rows across a clock bucket

The outer loop selects a physical offset. On an active offset the datapath
executes once in the saved bank of the inner loop, which then compares all
columns of the successor against those same results.

## Main definitions

* `successorSweep` checks the status, value and registers at each active offset.

## Main results

* `successorSweep_exec` gives the column predicate of the chronological check.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry

open Layers Clock

private abbrev liveReg (i : Fin 193) : Fin 528 :=
  AllColumns.saved (Fin.castAdd 31 (Fin.castAdd 30 (Fin.castAdd 2 i)))

/-- The inner sweep starts at the status column, with space for all reader banks. -/
@[expose] def successorInput (r k w : ℕ) (x : Data 193) (scratch : Data 262) : Data 528 :=
  AllColumns.initial r k (ColumnReplay.template k w (.status : RowAdjacency.Column r) x) scratch

private def prepareColumns (c : Code .exact 193) : Code .exact 528 :=
  AllColumns.inSaved (((c.rename (Fin.castAdd 2)).rename (Fin.castAdd 30)).rename (Fin.castAdd 31))

private theorem prepareColumns_exec {m T r k w : ℕ} {c : Code .exact 193} {x y : Data 193}
    (scratch : Data 262) (run : ExecWithin m c x y T) (mem : y.mem = x.mem) :
    ExecWithin m (prepareColumns c) (successorInput r k w x scratch)
      (successorInput r k w y scratch) T := by
  apply AllColumns.inSaved_exec
  · unfold ColumnReplay.template ColumnReplay.initial
    rw [show (y.banks (ColumnReplay.columnFields k (.status : RowAdjacency.Column r))).mem =
      x.mem from mem]
    exact ((run.banks_left _).banks_left _).banks_left _
  · exact mem

private def activeColumns : Code .exact 528 :=
  .seq (prepareColumns evaluate) (ColumnReplay.sweep datapath previousAddress currentAddress)

/-- Reset the saved row at each offset. Inactive offsets bypass the inner loop. -/
def successorSweep : Code .exact (4 + 528 + 528) :=
  ActiveSweep.code (prepareColumns select) activeColumns (liveReg zero) (liveReg active)
    (OffsetSweep.verdict 262) (liveReg 0)

/-- Verify all successor rows, preserving memory. Only active offsets need space
for the two rows, the slot and any addressed program record. -/
theorem successorSweep_exec {h low r k w base m : ℕ} (tape : Fetch.ProgramTape.Layout)
    (cmp : RowAdjacency.Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : PublicWiring.Row r k) (mem : ℕ → ℕ)
    (inner : Data 262) (scratch : Data 528)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc
    let now := terminalTick v out
    let signals := fun o => RowAdjacency.clockSignals control alu w p
      (RowAdjacency.readRow (rowPart (before o))) (slotPart (now o))
    let window := fun o : Offset low => L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop
    let cost := 88 * k + 11 * (w + 1) + 185 +
      ((r + 2) * (8 + (22 * k + 78) + 262 + 6) + 2)
    Fits m (r + 2) → Fits m (2 ^ k) →
    Fits m (2 ^ low) → (∀ o : Offset low, Fits m (L.origin + o.val)) →
    (∀ o : Offset low, window o →
      Fits m (L.previous o.val + (r + 2) * k) ∧ Fits m (L.current o.val + (r + 2) * k + (w + 1)) ∧
      let pc := (rowPart (before o) .value).val
      pc < tape.count → Fits m (tape.base + 4 * pc + 3)) →
    Fits m (Arithmetic.budget w) → Fetch.ProgramTape.Image tape p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m successorSweep
        (OffsetSweep.initial (2 ^ low) (successorInput r k w (initial tape L 0 r k w mem) inner)
          scratch) y (2 ^ low * (28 + (cost + 2) + 528 + 6) + 2) ∧ y.mem = mem ∧
      y.regs (OffsetSweep.verdict 528) ≤ 1 ∧ (y.regs (OffsetSweep.verdict 528) = 1 ↔
        ∀ o, window o → RowAdjacency.Checks cmp k (signals o) (rowPart (now o))) := by
  intro L P before now signals window cost indices wideK limit origin room wide image ho hi hf
  refine (ActiveSweep.exec (T := 28) (U := cost) (prepareColumns select) activeColumns
    (liveReg zero) (liveReg active) (OffsetSweep.verdict 262) (liveReg 0) window
    (successorInput r k w (initial tape L 0 r k w mem) inner) scratch
    (fun o => RowAdjacency.Checks cmp k (signals o) (rowPart (now o))) limit ?_).imp
    fun _ ⟨run, frame, rest⟩ => ⟨run, frame.trans (AllColumns.initial_mem ..), rest⟩
  intro o
  unfold successorInput liveReg
  rw [AllColumns.initial_set, ColumnReplay.template_set_left, initial_set_offset]
  obtain ⟨a, run, hm, hz, hb, ha, ready⟩ := selected_exec (base := base) tape control alu p v o
    fixedAt pre ticks start mem out inc (origin o) (fun lo lt => room o ⟨lo, lt⟩)
    (wideK.lt_of_pow_le le_rfl).le wide image ho hi hf
  have reg (i : Fin 193) : (successorInput r k w a inner).regs (liveReg i) = a.regs i := by
    simp only [successorInput, liveReg, AllColumns.initial_saved, ColumnReplay.template,
      ColumnReplay.initial, Data.banks, Fin.addCases_left]
  have frame : (successorInput r k w a inner).mem = mem :=
    (AllColumns.initial_mem ..).trans hm
  refine ⟨_, prepareColumns_exec inner run hm, (by rw [AllColumns.initial_mem]; exact frame),
    (reg zero).trans hz,
    (reg active).le.trans hb, ?_, ?_⟩
  · rw [reg]; exact ha
  intro h
  rw [reg] at h
  obtain ⟨u, hu, um, prev, cur, action, fault, current, arith, st, pc, target⟩ := ready h
  obtain ⟨old, present, _⟩ := room o (ha.mp h)
  obtain ⟨y, hy, ym, bit, ok⟩ := ColumnReplay.sweep_exec (base := base)
    datapath previousAddress currentAddress cmp (signals o) v o fixedAt pre ticks _ start u
    inner out inc indices old wideK (present.of_le (Nat.le_add_right ..))
    (by rw [um]; exact ho) (by rw [um]; exact hi) (by rw [um]; exact hf)
    prev cur st pc target action fault current arith
  exact ⟨y, (prepareColumns_exec inner hu (um.trans hm.symm)).seq hy,
    ym.trans (um.trans frame.symm), bit, ok⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry
