/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyColumnCaller
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNormalizeCaller
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import Mathlib.Tactic.FinCases

/-!
# Replay one successor column from the physical port buffers

## Main definitions

* `code` uses the action and arithmetic result already computed by the datapath.
  The predecessor reader and the successor check share the same memory.

## Main results

* `physical_exec` identifies the verdict with the public circuit equation and
  preserves the caller bank for the next column.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay

open Layers Clock RowAdjacency Circuits Circuits.Boolean

variable {s : ℕ} (bank : Fin 51 → Fin s) (prev current lane endOffset : Fin s)

private def arguments : Fin 5 → Fin s :=
  ![prev, bank Datapath.status, bank Datapath.pcWord,
    bank Datapath.destination, bank Datapath.value]

private def source : Fin 9 → Fin (s + 30) :=
  let keep : Fin s → Fin (s + 30) := Fin.castAdd 30
  ![keep (bank 7), keep (bank 8), keep (bank 9), keep (bank 10), keep lane,
    Fin.natAdd s ColumnInput.FromRow.pcWord, Fin.natAdd s ColumnInput.FromRow.previousWord,
    Fin.natAdd s ColumnInput.FromRow.resultWord, keep (bank Datapath.fault)]

/-- Read the predecessor column, then normalize the buses and check the successor. -/
def code : Code .exact (s + 30 + 31) :=
  .seq ((ColumnInput.FromRow.Caller.read (arguments bank prev)).rename (Fin.castAdd 31))
    (Normalize.Caller.check (source bank lane) (Fin.castAdd 30 current) (Fin.castAdd 30 endOffset))

/-- Extend the live registers by the two reader templates for this column. -/
@[expose] def initial {r : ℕ} (k w : ℕ) (c : Column r) (x : Data s) : Data (s + 30 + 31) :=
  let col := ColumnInput.FromRow.initial r k w 0 0 0 0 0 (ColumnInput.FromRow.registerIndex c) x.mem
  (x.banks col.regs).banks (Normalize.initial r k 0 (fun _ => 0) x.mem).regs

/-- Verdict of the column check in a caller with `s` live registers. -/
abbrev verdict (s : ℕ) : Fin (s + 30 + 31) := Normalize.Caller.verdict (s + 30)

/-- The verdict is the Boolean circuit equation on the selected successor column.
The caller can reuse all its registers and the physical port image. -/
theorem physical_exec {h low r k w base m : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (c : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks dest : ℕ)
    (start : PublicWiring.Row r k) (x : Data s)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let a : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let result := x.comap bank
    (k = 0 → Fits m c.index) →
    Fits m (L.previous o.val + (r + 2) * k) →
    Fits m (2 ^ k) → Fits m (L.current o.val + c.index * k + k) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, x.mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), x.mem (fixedAt + j.val) = (packedRow start j).toNat) →
    x.regs prev = L.previous o.val →
    x.regs lane = c.index →
    x.regs current + x.regs endOffset = L.current o.val + c.index * k + k →
    result.regs Datapath.status = state → result.regs Datapath.pcWord = (row .value).val →
    result.regs Datapath.destination = dest → Datapath.action result = z.action →
    result.regs Datapath.fault = z.fault.toNat →
    (z.current = if state = 0 then a else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result.regs Datapath.value else a.regs j % 2 ^ w) else 0) →
    ∃ y, ExecWithin m (code bank prev current lane endOffset) (initial k w c x) y
        (22 * k + 78) ∧ y.mem = x.mem ∧
      y.comap (Fin.castAdd 31 ∘ Fin.castAdd 30) = x ∧ y.regs (verdict s) ≤ 1 ∧
      (y.regs (verdict s) = 1 ↔ (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
          (rowPart now c).val)) 0 = true) := by
  intro L P before now row a state result hr hPrevRoom hk hEndRoom ho hi hf hPrev hLane
    hEnd hState hPC hDest hAction hFault hCurrent hALU
  have arg (i : Fin 5) : x.regs (arguments bank prev i) =
      ColumnInput.FromRow.Caller.values (L.previous o.val) state (row .value).val dest
        (result.regs Datapath.value) i := by
    fin_cases i <;> first | exact hPrev | exact hState | exact hPC | exact hDest | rfl
  obtain ⟨_, image⟩ :=
    fields_read (base := base) v fixedAt pre ticks start x.mem out inc ho hi hf o
  obtain ⟨u, hu, hum, kept, hpc, hOld, hNew⟩ := ColumnInput.FromRow.Caller.exec z c dest
    (result.regs Datapath.value) before x (arguments bank prev) (fun h _ => hr h) hPrevRoom
    (hk.lt_of_pow_le (k := k) le_rfl).le image hCurrent hALU arg
  have front (i : Fin s) : u.regs (Fin.castAdd 30 i) = x.regs i :=
    congrArg (fun d : Data s => d.regs i) kept
  have loaded (i : Fin 9) : u.regs (source bank lane i) = Normalize.buses z c i := by
    unfold Normalize.buses
    rw [← hAction]
    fin_cases i <;>
      first | exact front _ | exact (front _).trans hLane | exact hpc | exact hOld
            | exact hNew | exact (front _).trans hFault
  obtain ⟨y, hy, hym, hyFront, hyBit, hyVal⟩ := Normalize.Caller.physical_exec (base := base)
    cmp z c v o fixedAt pre ticks u (source bank lane) (Fin.castAdd 30 current)
    (Fin.castAdd 30 endOffset) out hk hEndRoom (hum.symm ▸ ho) loaded (by rwa [front, front])
  rw [hum] at hy
  have hm := hym.trans hum
  refine ⟨y, ((hu.banks_left _).seq hy).mono (by omega), hm, Data.ext ?_ hm, hyBit, hyVal⟩
  funext j
  exact (congrArg (fun d : Data (s + 30) => d.regs (Fin.castAdd 30 j)) hyFront).trans (front j)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnReplay
