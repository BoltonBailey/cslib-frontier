/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketHistory
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# The terminal coefficient of a physical bucket

Only the lane containing the final row can change the weight. The two
header words of that row decide whether the computation halted with
return value one. This applies to the initial row for an empty clock.

## Main results

* `BucketTerminal.exec` computes `Clock.lastWeight` for the indicator
  `haltOne` without modifying shared memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal

open Layers Clock RowAdjacency

/-- The terminal weight used by the physical coefficient network. -/
@[expose] def haltOne {r : ℕ} : Result r → ℕ
  | .halt val => (decide (val = 1)).toNat
  | _ => 0

private abbrev one : Fin 18 := Fin.natAdd 16 (1 : Fin 2)
private abbrev status : Fin 18 := Fin.castAdd 2 Chronological.Header.status
private abbrev value : Fin 18 := Fin.castAdd 2 Chronological.Header.value

/-- The final-bucket flag is overwritten with the Boolean coefficient. -/
abbrev verdict : Fin 18 := Fin.natAdd 16 (0 : Fin 2)

private def yes : Code .exact 18 := .op (.const verdict 1)
private def no : Code .exact 18 := .op (.const verdict 0)

private def compare : Code .exact 18 :=
  .branch (.eq status one) (.branch (.eq value one) yes no) no

/-- Only the final bucket reads the header. All others contribute one. -/
def code : Code .exact 18 :=
  .branch (.eq verdict one)
    (.seq (Chronological.Header.code.rename (Fin.castAdd 2)) compare) yes

/-- Initialize the two readers and mark the lane containing the final row. -/
@[expose] def initial (atWord k : ℕ) (isFinal : Bool) (mem : ℕ → ℕ) : Data 18 :=
  (Chronological.Header.initial atWord k mem).banks ![isFinal.toNat, 1]

private theorem row_weight {r k : ℕ} (row : PublicWiring.Row r k) :
    (readRow row).elim 0 haltOne =
      if (row .status).val = 1 ∧ (row .value).val = 1 then 1 else 0 := by
  unfold readRow
  by_cases he : (row .value).val = 1 <;>
    rcases (row .status).val with _ | _ | _ | _ <;> simp [haltOne, he]

/-- The terminal check needs only the status and return value. In other lanes no
address, width or memory-image condition is required. -/
theorem exec {m h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h) (z : Clock.Local pre cap.le (Tick r k w) l)
    (atWord : ℕ) (mem : ℕ → ℕ) (hOne : Fits m 1) :
    let q := Batcher.coordinates h low (finalPos h low)
    let row := field pre cap.le (@Tick.row r k w) (fun _ => start) l z q.2
    (l = q.1 → Fits m (atWord + k + k) ∧ k ≤ m ∧
      BitString.equivFin k (PackedFieldScan.bits mem atWord k) = row .status ∧
      BitString.equivFin k (PackedFieldScan.bits mem (atWord + k) k) = row .value) →
    ∃ y, ExecWithin m code (initial atWord k (decide (l = q.1)) mem) y (22 * k + 9) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ y.regs verdict = lastWeight pre cap start haltOne l z := by
  intro q row image
  apply WP.exists_execWithin
  by_cases last : l = q.1
  · rw [decide_eq_true last]
    obtain ⟨room, width, hs, hv⟩ := image last
    obtain ⟨a, ha, ham, hStatus, hValue⟩ := Chronological.Header.exec atWord mem room width
    rw [hs] at hStatus
    rw [hv] at hValue
    let b := a.banks ![1, 1]
    have runA : ExecWithin m (Chronological.Header.code.rename (Fin.castAdd 2))
        (initial atWord k true mem) b (22 * k + 4) := ha.banks_left ![1, 1]
    refine WP.branch_eq (show (initial atWord k true mem).regs verdict = 1 from rfl)
      (show (initial atWord k true mem).regs one = 1 from rfl)
      (fun _ => WP.seq (WP.of_execWithin runA ?_)) fun h => absurd rfl h
    have hbs : b.regs status = (row .status).val := by
      simp only [b, Data.banks, Fin.addCases_left, hStatus]
    have hbv : b.regs value = (row .value).val := by
      simp only [b, Data.banks, Fin.addCases_left, hValue]
    have hw : lastWeight pre cap start haltOne l z = (readRow row).elim 0 haltOne :=
      ite_eq_left last
    wram_exec [compare, yes, no, hOne, hbs, hbv, show b.regs one = 1 from rfl] <;>
      simp_all [row_weight, show b.mem = mem from ham]
  · rw [decide_eq_false last]
    have hv : (initial atWord k false mem).regs verdict = 0 := rfl
    have hu : (initial atWord k false mem).regs one = 1 := rfl
    have hw : lastWeight pre cap start haltOne l z = 1 := ite_eq_right last
    wram_exec [code, yes, hOne, hv, hu]
    exact ⟨rfl, by simp, hw.symm⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal
