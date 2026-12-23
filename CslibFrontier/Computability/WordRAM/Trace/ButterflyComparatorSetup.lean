/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorPlan
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorCheck
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import Mathlib.Tactic.FinCases

/-!
# Prepare both checks of a physical comparator row

## Main definitions

* `setup` computes the plan and fills a 22-register suffix bank and a nine-register
  chronological bank. A previous iteration may have left arbitrary contents in both.

## Main results

* `setup_exec` gives the two concrete initial states and keeps the loop registers intact.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan

open Layers Clock BucketCompare

/-- The two read-only checks see the same memory. The suffix check starts with
the high key first and the stationary check compares the two chronological fields. -/
@[expose] noncomputable def inputs {h : ℕ} (v : Position h) (low r k w base : ℕ)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ) : Data 31 :=
  let p := Clock.physicalSchedule h low r k w
  let length := Clock.memoryWidth h low w
  let c := Clock.tickWidth r k w
  let width := c + length
  let P := RelayScan.physical v.1 low width base
  let own := wordBase p v.1 P.outBase layer.castSucc o + c
  let other :=
    wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + c
  let dst := wordBase p v.1 P.outBase layer.succ o + c
  let keyWidth := w + 1 + (h + low)
  let d := h + low
  let s := layer.val / d
  let sub := layer.val % d
  let time := (Batcher.row v.2 o).val
  let high := time.testBit (s - sub)
  let run := decide (sub ≤ s ∧ s < d)
  let up := BitonicSort.dirFn d true (s + 1) (BitonicSort.low (s - sub) time)
  let cmp := Update.initial (if high then own else other) (if high then other else own)
    keyWidth own other run up mem
  let stationary := RepeatedWordCheck.initial c c (wordBase p v.1 P.outBase layer.succ o)
    (wordBase p v.1 P.outBase layer.castSucc o) mem
  (Check.initial cmp dst length).banks stationary.regs

private def sources : Fin 31 → Fin 39 :=
  ![firstKey, secondKey, keyWidth, one, zero, zero, zero, zero, active, ascending,
    ownSuffix, peerSuffix, zero, zero, suffixWidth, suffixWidth, destSuffix, zero,
    one, one, zero, zero, zero, chronWidth, chronWidth, destination, own, one, one, zero, zero]

/-- Compute the row plan and overwrite the complete pair of scratch banks. -/
def setup : Code .exact 70 :=
  .seq (code.rename (Fin.castAdd 31))
    (copyBank (Fin.castAdd 31 ∘ sources) (Fin.natAdd 39) (Fin.natAdd 39 (0 : Fin 31)))

private theorem values {h low r k w base : ℕ} {v : Position h}
    {t : Fin ((h + low) * (h + low))} {o : Offset low} {y : Data 39}
    (H : Ready v low r k w base y) (a : Args v low r k w base t o y) (i : Fin 31) :
    y.regs (sources i) = (inputs v low r k w base t o y.mem).regs i := by
  have left := a.firstKey
  have right := a.secondKey
  have own := a.ownSuffix.trans (congrArg (· + tickWidth r k w) a.own)
  have peer := a.peerSuffix.trans (congrArg (· + tickWidth r k w) a.peer)
  have dest := a.destSuffix.trans (congrArg (· + tickWidth r k w) a.destination)
  rw [own, peer] at left right
  fin_cases i <;>
    first | exact left | exact right | exact own | exact peer | exact dest | exact a.live
          | exact a.direction | exact a.own | exact a.destination | (apply H <;> decide)

/-- Starting from any scratch contents, prepare the suffix and stationary inputs in
106 ticks. Preserve the cursor, accumulated verdict and geometry for the next row. -/
theorem setup_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 39)
    (scratch : Fin 31 → ℕ) (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs cursor / 2 ^ low = t.val) (ho : x.regs cursor % 2 ^ low = o.val) :
    ∃ y, ExecWithin m setup (x.banks scratch)
        (y.banks (inputs v low r k w base t o x.mem).regs) 106 ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs verdict = x.regs verdict ∧
      Ready v low r k w base y := by
  obtain ⟨y, run, hm, hc, hv, hy, a⟩ := exec x H B t o ht ho
  have load := copyBank_exec_banks (B := .exact) (w := m) (src := sources) (dst := id)
    0 y scratch (inputs v low r k w base t o y.mem).regs (fun i => (values hy a i).symm)
    (fun i hi => (hi i rfl).elim)
  refine ⟨y, ?_, hm, hc, hv, hy⟩
  rw [← hm]
  exact (run.banks_left scratch).seq load

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan
