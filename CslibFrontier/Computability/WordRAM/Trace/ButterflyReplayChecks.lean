/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryGeometry

/-!
# Read the abstract clock checks from the physical verifier passes

## Main definitions

* `ReplayChecks` separates the successor-column sweep from the event sweep.

## Main results

* `terminalChecks_iff` identifies the active window and both predecessor fields.
* `bucketChecks_iff` joins reconstruction and routing with the three terminal passes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological

open Layers Clock

/-- Tests performed on the active chronological rows. Columns and events are
separate sweeps, each using the selected predecessor of the same physical word. -/
@[expose] def ReplayChecks {h low r k w : ℕ} (cmp : RowAdjacency.Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (L : Layout)
    (start : PublicWiring.Row r k) (out inc : Bool → Port h low r k w → Bool) : Prop :=
  let before := predecessorTick v L.first start out inc
  let now := terminalTick v out
  let signals := fun o => RowAdjacency.clockSignals control alu w p
    (RowAdjacency.readRow (rowPart (before o))) (slotPart (now o))
  let active := fun o : Offset low => L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop
  (∀ o, active o → RowAdjacency.Checks cmp k (signals o) (rowPart (now o))) ∧
    ∀ o, active o → List.ofFn (eventPart (now o)) =
      EventOutput.format w (rowPart (before o) .status).val (signals o).action

/-- The chronological and sorted passes read different fields of the same final
layer. Only the chronological passes are restricted to the active time window. -/
theorem terminalChecks_iff {h low r k w : ℕ} (cmp : RowAdjacency.Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (base fixedAt pre ticks : ℕ)
    (start : PublicWiring.Row r k) (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    let final := fun o b => exit (.inl (Fin.last ((h + low) * (h + low)), o, b))
    TerminalChecks pre ticks cmp control alu p start v.2 final (Neighbors.predecessor v.2 enter) ↔
      ReplayChecks cmp control alu p v L start out inc ∧
      Memory.bucket (h + low) (w + 1) w (SortedMemoryGeometry.terminal v out)
        (SortedMemoryGeometry.edge v inc) := by
  intro L mask exit enter final
  unfold TerminalChecks
  refine and_congr_left' ?_
  unfold ReplayChecks
  simp only [← forall₂_and]
  refine forall_congr' fun o => ?_
  have idx : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
  simp only [idx, dite_true_right]
  rfl

/-- The layer-zero program checks reconstruction and the neighbor schedule.
Combining its verdict with the two chronological passes and sorted memory gives
the complete local predicate used by `Clock.tensor_eq_issuedBucket`. -/
theorem bucketChecks_iff {h low r k w t : ℕ} (cmp : RowAdjacency.Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (base fixedAt pre : ℕ)
    (cap : pre + t = 2 ^ (h + low)) (start : PublicWiring.Row r k)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre t
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    let src := FreeInput.input exit
    BucketChecks pre cap cmp control alu p start v.2 literal exit enter ↔
      (localRows pre cap.le start v.2 literal (recoverTicks pre cap.le v.2 src) = src ∧
        Neighbors.checks (physicalSchedule h low r k w) (fun _ => src) v.2 exit enter) ∧
      ReplayChecks cmp control alu p v L start out inc ∧
      Memory.bucket (h + low) (w + 1) w (SortedMemoryGeometry.terminal v out)
        (SortedMemoryGeometry.edge v inc) := by
  intro L mask exit enter src
  exact and_assoc.symm.trans (and_congr_right' <|
    terminalChecks_iff cmp control alu p v base fixedAt pre t start out inc)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological
