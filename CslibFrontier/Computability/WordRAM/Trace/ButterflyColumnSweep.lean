/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyColumnTemplate
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns

/-!
# Verify a full successor row from the live datapath

## Main definitions

* `sweep` runs the physical reader for the status, value and register columns.

## Main results

* `sweep_exec` identifies the final verdict with `RowAdjacency.Checks` on
  the successor row. Each iteration starts from the same computed signals.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay

open Layers Clock RowAdjacency Circuits Circuits.Boolean

variable {s : ℕ} (bank : Fin 51 → Fin s) (prev current : Fin s)

/-- The two appended fields receive the column index and end offset at every step. -/
def sweep : Code .exact (4 + (6 + (s + 2 + 30 + 31)) + (6 + (s + 2 + 30 + 31))) :=
  AllColumns.code (columnRegister s)
    (code (Fin.castAdd 2 ∘ bank) (Fin.castAdd 2 prev) (Fin.castAdd 2 current)
      (Fin.natAdd s (0 : Fin 2)) (Fin.natAdd s (1 : Fin 2))) (verdict (s + 2))

/-- Check all columns using the same live datapath. Room for the successor row
covers every addressed word. The loop counter bound also covers zero-width columns. -/
theorem sweep_exec {h low r k w base m : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (v : Position h) (o : Offset low) (fixedAt pre ticks dest : ℕ)
    (start : PublicWiring.Row r k) (x : Data s)
    (scratch : Data (6 + (s + 2 + 30 + 31)))
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let a : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let result := x.comap bank
    Fits m (r + 2) →
    Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (2 ^ k) → Fits m (L.current o.val + (r + 2) * k) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, x.mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), x.mem (fixedAt + j.val) = (packedRow start j).toNat) →
    x.regs prev = L.previous o.val →
    x.regs current = L.current o.val →
    result.regs Datapath.status = state → result.regs Datapath.pcWord = (row .value).val →
    result.regs Datapath.destination = dest → Datapath.action result = z.action →
    result.regs Datapath.fault = z.fault.toNat →
    (z.current = if state = 0 then a else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result.regs Datapath.value else a.regs j % 2 ^ w) else 0) →
    ∃ y, ExecWithin m (sweep bank prev current)
        (AllColumns.initial r k (template k w (.status : Column r) x) scratch) y
        ((r + 2) * (8 + (22 * k + 78) + (6 + (s + 2 + 30 + 31)) + 6) + 2) ∧
      y.mem = x.mem ∧ y.regs (OffsetSweep.verdict (6 + (s + 2 + 30 + 31))) ≤ 1 ∧
      (y.regs (OffsetSweep.verdict (6 + (s + 2 + 30 + 31))) = 1 ↔
        RowAdjacency.Checks cmp k z (rowPart now)) := by
  intro L P before now row a state result indices oldRoom hk newRoom ho hi hf hPrev hCurrent
    status pc target action fault cur alu
  let check := code (Fin.castAdd 2 ∘ bank) (Fin.castAdd 2 prev) (Fin.castAdd 2 current)
    (Fin.natAdd s (0 : Fin 2)) (Fin.natAdd s (1 : Fin 2))
  let accepts := fun c : Column r => (cmp.circuitry r k).eval interpretation
    (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
      (rowPart now c).val)) 0 = true
  apply AllColumns.exec (T := 22 * k + 78) (columnRegister s) check (verdict (s + 2))
    (template k w (.status : Column r) x) scratch accepts indices
    (newRoom.of_le (Nat.le_add_left ..))
  intro c
  have reset : AllColumns.retarget (columnRegister s) k (template k w (.status : Column r) x) c =
      template k w c x := template_set_column k w .status c x
  rw [reset]
  let u := x.banks (columnFields k c)
  have reg (i : Fin s) : u.regs (Fin.castAdd 2 i) = x.regs i := by
    simp only [u, Data.banks, Fin.addCases_left]
  have view : u.comap (Fin.castAdd 2 ∘ bank) = result :=
    congrArg (Data.comap bank) (x.comap_banks_left (columnFields k c))
  have index : c.index < r + 2 := by cases c <;> simp [Column.index]
  have endFit : Fits m (L.current o.val + c.index * k + k) := by
    apply newRoom.of_le
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ index) _
  obtain ⟨y, run, mem, _, bit, test⟩ :=
    physical_exec (base := base) (Fin.castAdd 2 ∘ bank) (Fin.castAdd 2 prev)
      (Fin.castAdd 2 current) (Fin.natAdd s (0 : Fin 2)) (Fin.natAdd s (1 : Fin 2))
      cmp z c v o fixedAt pre ticks dest start u out inc (fun _ => indices.of_le index.le)
      oldRoom hk endFit ho hi hf ((reg prev).trans hPrev)
      (by simp [u, Data.banks, columnFields])
      (by rw [reg, hCurrent]; simp [u, Data.banks, columnFields, Nat.succ_mul, Nat.add_assoc, L])
      (view.symm ▸ status) (view.symm ▸ pc) (view.symm ▸ target) (view.symm ▸ action)
      (view.symm ▸ fault) cur (view.symm ▸ alu)
  exact ⟨y, run, mem, bit, test⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay
