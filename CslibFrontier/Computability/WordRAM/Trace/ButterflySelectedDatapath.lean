/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Run the physical datapath behind the chronological window test

## Main definitions

* `evaluate` runs the reader bank in place.
* `datapath` locates the live outputs for both downstream passes.

## Main results

* `selected_exec` gives the active flag and the conditional execution needed by the
  column and event checks without reevaluating the selector.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry

open Layers Clock

/-- Datapath bank as seen by both readers after the selected run. -/
abbrev datapath : Fin 51 → Fin 193 := Fin.natAdd 18 ∘ Fin.natAdd 124

/-- Run the prepared datapath in the selector's high bank. -/
def evaluate : Code .exact 193 := Prepare.code.rename (Fin.natAdd 18)

/-- The selector always returns the window test. On active offsets the datapath reads the
actual rows and slot, leaving both physical addresses available to the next reader. -/
theorem selected_exec {h low r k w base m : ℕ} (tape : Fetch.ProgramTape.Layout)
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
    Fits m (L.origin + o.val) →
    (L.first ≤ L.origin + o.val → L.origin + o.val < L.stop →
      Fits m (prev + (r + 2) * k) ∧ Fits m (atSlot + (w + 1)) ∧
      (s.pc < tape.count → Fits m (tape.base + 4 * s.pc + 3))) →
    k ≤ m → Fits m (Arithmetic.budget w) →
    Fetch.ProgramTape.Image tape p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ a, ExecWithin m select (initial tape L o.val r k w mem) a 28 ∧ a.mem = mem ∧
      a.regs zero = 0 ∧ a.regs active ≤ 1 ∧
      (a.regs active = 1 ↔ L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      (a.regs active = 1 → ∃ b, ExecWithin m evaluate a b (88 * k + 11 * (w + 1) + 185) ∧
        b.mem = mem ∧ b.regs previousAddress = prev ∧
        b.regs currentAddress = L.current o.val ∧
        let result := b.comap datapath
        Datapath.action result = z.action ∧ result.regs Datapath.fault = z.fault.toNat ∧
        (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
        (∀ i, z.arithmetic i = if (row .status).val = 0 then
          (if i.val = f.first then result.regs Datapath.value else pred.regs i) else 0) ∧
        result.regs Datapath.status = (row .status).val ∧
        result.regs Datapath.pcWord = (row .value).val ∧
          result.regs Datapath.destination = f.first) := by
  intro L P prev atSlot before now row s pred f slot z ha room hk wide image ho hi hf
  have header (lo : L.first ≤ L.origin + o.val) (hi : L.origin + o.val < L.stop) :
      Fits m (prev + k + k) :=
    (room lo hi).1.of_le (by rw [Nat.add_mul, Nat.two_mul]; omega)
  obtain ⟨a, run, am, az, ab, bit, ready⟩ :=
    select_exec (r := r) (k := k) (w := w) tape L mem ha
      (fun lo hi => ⟨header lo hi, (room lo hi).2.1⟩)
  refine ⟨a, run, am, az, ab, bit, fun h => ?_⟩
  obtain ⟨lo, hi'⟩ := bit.mp h
  obtain ⟨hPrev, hSlot, pcRoom⟩ := room lo hi'
  obtain ⟨view, hp, hc⟩ := ready h
  obtain ⟨y, hy, hym, post⟩ := Prepare.physical_exec (base := base) tape control alu p v o
    fixedAt pre ticks start mem out inc hPrev hSlot hk wide image pcRoom ho hi hf
  have inj := Fin.natAdd_injective 175 18
  let b := y.extend (Fin.natAdd 18) a
  have keep (i : Fin 18) : b.regs (Fin.castAdd 175 i) = a.regs (Fin.castAdd 175 i) :=
    Data.extend_regs_of_forall_ne _ _ _ (fun j => (Fin.castAdd_ne_natAdd i j).symm)
  refine ⟨b, (view.symm ▸ hy).rename inj, hym, (keep _).trans hp, (keep _).trans hc, ?_⟩
  have high : b.comap datapath = y.comap (Fin.natAdd 124) := by
    change (b.comap (Fin.natAdd 18 : Fin 175 → Fin 193)).comap _ = _
    rw [show b.comap (Fin.natAdd 18) = y from Data.comap_extend inj y a]
  dsimp only
  rw [high]
  exact post

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry
