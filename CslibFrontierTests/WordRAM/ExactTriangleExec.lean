/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- module: exempt (executable #guard interpreter checks)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.ExactTriangle.CountPrime
import CslibFrontier.Algorithms.ExactTriangle.ParameterChoice.CostGeometry
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Input
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Program
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.DyadicParameters
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.Program
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationInput
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.QueryValues
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime.Program
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.WitnessScan.Exec
import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.Structured.FastEval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Cslib.ForMathlib.Nat (mem_sqrtPrimeWindow_iff_sq sqrtPrimeWindow)

set_option linter.hashCommand false
/-! ## WordRAMExactTriangleDyadicParameters -/

section WordRAMExactTriangleDyadicParametersSection

/-!
# Actual parameter boundary and caller regressions

The large threshold fixture evaluates actual logarithm and power preparation, rather than ET on
a huge matrix. Kernel clients separately connect the full native initialized run, halt and
parameter geometry to the same final state, including the small/empty regime.
-/


namespace CslibFrontierTests.WordRAMExactTriangleDyadicParameters

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.WordRAM.ExactTriangle
open DyadicParameters

-- Zero is explicitly small; the nominal window/group values are one, not fast geometry.
#guard match DyadicParameters.entryProgram.eval 16 20 (.init [0]) with
  | some (y, _) => y.regs Reg.fast == 0 && y.regs Reg.window == 1 &&
      y.regs Reg.groups == 1 && y.regs Reg.level == 0 && y.mem 1 == 0
  | none => false

-- The former coarse transition is now a small input for the tuned parameter program.
#guard match DyadicParameters.entryProgram.eval 2048 2000 (.init [2 ^ 1296]) with
  | some (y, _) => y.regs Reg.fast == 0 && y.regs Reg.blocks == 0 &&
      y.regs Reg.window == 1 && y.regs Reg.groups == 1 && y.mem 1 == 2 ^ 1296
  | none => false

-- Just below the actual fast threshold, the computed block count is still zero.
#guard match DyadicParameters.entryProgram.eval 4096 2600 (.init [2 ^ 2394 - 1]) with
  | some (y, _) => y.regs Reg.fast == 0 && y.regs Reg.blocks == 0 &&
      y.regs Reg.window == 1 && y.mem 1 == 2 ^ 2394 - 1
  | none => false

-- The threshold itself enters the first fast block with all actual powers computed.
#guard match DyadicParameters.entryProgram.eval 4096 2600 (.init [2 ^ 2394]) with
  | some (y, _) => y.regs Reg.fast == 1 && y.regs Reg.blocks == 1 &&
      y.regs Reg.level == 63 && y.regs Reg.groups == 16 && y.regs Reg.window == 4 ^ 63 &&
      y.regs Reg.tensorDepth == 1323 && y.mem 1 == 2 ^ 2394
  | none => false

private def caller : Data 16 := (Data.init [777]).set Reg.side 16

-- A caller supplies n in a register; its unrelated memory is preserved by the real code.
example : ∃ y, ExecWithin 16 DyadicParameters.program caller y 49 ∧ y.regs Reg.side = 16 ∧
    y.regs Reg.fast = 0 ∧ y.regs Reg.window = 1 ∧ y.mem 1 = 777 := by
  obtain ⟨y, he, hn, _, _, hd, _, _, hf, hm⟩ :=
    DyadicParameters.exec (w := 16) (n := 16) caller rfl (by decide)
  have hd' : y.regs Reg.window = 1 := hd.trans (by decide +kernel)
  have hf' : y.regs Reg.fast = 0 := hf.trans (by decide +kernel)
  exact ⟨y, by simpa only [show DyadicParameters.timeBound 16 = 49 by decide +kernel] using he,
    hn, hf', hd', congrFun hm 1⟩

-- Every premise is discharged from a genuine empty input; the same-y prefix is polynomially
-- bounded even at a physical width larger than the minimum admission.
example : ∃ y t, t + 1 ≤ 36 ∧
    Runs 13 (DyadicParameters.entryProgram.program Reg.fast) (State.init [0])
      ⟨DyadicParameters.entryProgram.size, y⟩ t ∧
    Executes 13 (DyadicParameters.entryProgram.program Reg.fast) (State.init [0]) 0 (t + 1) ∧
    y.regs Reg.fast = 0 ∧ y.regs Reg.window = 1 ∧ ∀ i, y.regs i < 16384 := by
  obtain ⟨_, y, t, ht, run, halt, _, _, _, hd, _, _, hf, _, _⟩ :=
    DyadicParameters.runs_input (W := 13) (n := 0) (by decide +kernel)
  have hf' : y.regs Reg.fast = 0 := hf.trans (by decide +kernel)
  have hd' : y.regs Reg.window = 1 := hd.trans (by decide +kernel)
  have bounds := DyadicParameters.bounded_reachable_polynomial
    (n := 0) (W := 13) (by decide +kernel)
    ⟨DyadicParameters.entryProgram.size, y⟩ t run
  refine ⟨y, t, ?_, run, ?_, hf', hd', ?_⟩
  · simpa only [Nat.log_zero_right, Nat.mul_zero, Nat.zero_add] using ht
  · simpa only [hf'] using halt
  · simpa using bounds.1

-- This is a kernel proof client at the minimum width, with actual original-input execution,
-- rather than a result-only geometry witness or a large ET-solver interpreter experiment.
-- Permit normalization of this concrete 2394-bit boundary numeral during the final rewrites.
set_option exponentiation.threshold 2394 in
example : ∃ y t, t + 1 ≤ 38340 ∧
    Runs (DyadicParameters.admissionWidth (2 ^ 2394))
      (DyadicParameters.entryProgram.program Reg.fast) (State.init [2 ^ 2394])
      ⟨DyadicParameters.entryProgram.size, y⟩ t ∧
    Executes (DyadicParameters.admissionWidth (2 ^ 2394))
      (DyadicParameters.entryProgram.program Reg.fast) (State.init [2 ^ 2394])
      1 (t + 1) ∧ y.regs Reg.level = 63 ∧ y.regs Reg.window = 4 ^ 63 ∧
    y.regs Reg.groups = 16 ∧ y.regs Reg.tensorDepth = 1323 ∧
    y.regs Reg.window ^ 19 ≤ 2 ^ 2394 ∧ y.regs Reg.window ^ 18 ≤ 2 ^ 2394 ∧
    (y.regs Reg.groups : ℝ) ^ 2 ≤ Real.sqrt (y.regs Reg.window : ℝ) ∧
    (y.regs Reg.groups : ℝ) ^ 2 ≤ (y.regs Reg.window : ℝ) ^ (8 / 125 : ℝ) ∧
    y.mem 1 = 2 ^ 2394 := by
  obtain ⟨_, y, t, ht, run, halt, _, hb, hl, hd, hg, hL, hf, _, hm⟩ :=
    DyadicParameters.runs_input (n := 2 ^ 2394) le_rfl
  have block : ParameterChoice.blocks (2 ^ 2394) = 1 := by
    rw [ParameterChoice.blocks, Nat.log_pow (by decide)]
  have level : ParameterChoice.level (2 ^ 2394) = 63 := by
    simp only [ParameterChoice.level, block, Nat.mul_one]
  have window : ParameterChoice.window (2 ^ 2394) = 4 ^ 63 := by
    rw [ParameterChoice.window, level]
  have groups : ParameterChoice.groups (2 ^ 2394) = 16 := by
    rw [ParameterChoice.groups, block]
  have depth : ParameterChoice.tensorDepth (2 ^ 2394) = 1323 := by
    rw [ParameterChoice.tensorDepth, level]
  have hf' : y.regs Reg.fast = 1 := by
    simpa only [block, Nat.zero_lt_one, ite_true] using hf
  refine ⟨y, t, ?_, run, ?_, hl.trans level, hd.trans window, hg.trans groups,
    hL.trans depth, ?_, ?_, ?_, ?_, congrFun hm 1⟩
  · rw [Nat.log_pow (by decide : 1 < (2 : ℕ))] at ht
    exact ht
  · simpa only [hf'] using halt
  · rw [hd, ParameterChoice.window_pow, block, Nat.mul_one]
  · rw [hd]
    exact ParameterChoice.geometry (Nat.two_pow_pos 2394)
  · rw [hg, hd]
    exact ParameterChoice.groups_sq_le_sqrt _
  · rw [hg, hd]
    exact ParameterChoice.groups_sq_le_window_rpow _

end CslibFrontierTests.WordRAMExactTriangleDyadicParameters

end WordRAMExactTriangleDyadicParametersSection

/-! ## WordRAMExactTriangleFixedPrimeController -/

section WordRAMExactTriangleFixedPrimeControllerSection

/-!
# Concrete native catalogue controller regressions

These executions check actual counter delivery, failed/successful returns and the real loop's
exit guard. They are controller fixtures, not supplied-callee/full-solver execution examples.
The initialized valid-geometry solver clients are checked in their separate test module.
-/


namespace CslibFrontierTests.WordRAMExactTriangleFixedPrimeController

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle

private def fixture (flag : ℕ) : Data 416 :=
  { regs := fun j =>
      if j.val = 40 then 2 else if j.val = 41 then 7 else if j.val = 392 then flag
      else if j.val = 396 then 3
      else if j.val = 400 then 2 else if j.val = 401 then 7 else if j.val = 403 then 5
      else if j.val = 404 then 1 else 99
    mem := fun a => if a = 17 then 123 else 0 }

private def observe (code : Code .standard 416) (flag : ℕ) : Option (List ℕ × ℕ) :=
  (code.eval 16 0 (fixture flag)).map fun (y, t) =>
    ([y.regs FixedPrime.Reg.index, y.regs FixedPrime.Reg.limit,
      y.regs FixedPrime.Reg.found, y.regs FixedPrime.Reg.scans, y.regs FixedPrime.Reg.one,
      y.regs 392, y.mem 17], t)

#guard observe StreamingFixedPrime.setup 1 == some ([0, 7, 0, 0, 1, 1, 123], 5)
#guard observe StreamingFixedPrime.select 0 == some ([2, 7, 99, 5, 1, 0, 123], 1)
#guard observe FixedPrime.receive 0 == some ([3, 7, 0, 8, 1, 0, 123], 6)
#guard observe FixedPrime.receive 1 == some ([3, 3, 1, 8, 1, 1, 123], 5)

-- A successful return closes the actual loop immediately, even with zero body fuel. The
-- embedded body is the real record program, not a substitute solver.
private def stopped : Option (ℕ × ℕ) := do
  let (y, _) ← FixedPrime.receive.eval 16 0 (fixture 1)
  let (z, t) ← (Code.loop (.lt FixedPrime.Reg.index FixedPrime.Reg.limit)
    StreamingFixedPrime.step).eval 16 0 y
  pure (z.regs FixedPrime.Reg.scans, t)

#guard stopped == some (8, 2)

-- A failed record leaves more work and therefore cannot exit with zero body fuel.
private def pending : Option (Data 416 × ℕ) := do
  let (y, _) ← FixedPrime.receive.eval 16 0 (fixture 0)
  (Code.loop (.lt FixedPrime.Reg.index FixedPrime.Reg.limit) StreamingFixedPrime.step).eval 16 0 y

#guard pending.isNone

-- The single reserve pays exactly one actual success and none for an unsuccessful return.
example : 20 + 2 + (11 + 7 * (5 + 1 - 1)) ≤ 8 + 11 + 7 * (1 + 5 + 1) :=
  FixedPrime.pay_return (by decide) (by decide : 2 ≤ 1 + 1) (by decide)

end CslibFrontierTests.WordRAMExactTriangleFixedPrimeController

end WordRAMExactTriangleFixedPrimeControllerSection

/-! ## WordRAMExactTriangleQueryValues -/

section WordRAMExactTriangleQueryValuesSection

/-!
# Original pairs from an actual producer query block

The small concrete producer instance tests the readback API independently of thin-product
geometry. The kernel client starts with the original scalar headers and twelve zero weights;
neither a prepared query list nor a layout certificate is supplied as input.
-/


namespace CslibFrontierTests.WordRAMExactTriangleQueryValues

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.WordRAM.ExactTriangle

private def values : List ℤ := List.replicate 12 0
private def zeroAB : Fin 2 → Fin 2 → ℤ := fun _ _ => 0

-- The actual producer writes all four original coordinate pairs in row-major rank order.
#guard (Instances.program.eval 256 64 (Data.init (PreparationInput.input 2 1 1 2 values))).map
    (fun (y, _) => (List.range 8).map (fun j => y.mem (31 + j))) ==
  some [0, 0, 0, 1, 1, 0, 1, 1]

/-- Fully admitted initialized producer execution, connected to the new query-value API.
The original pairs occur once each and their order is the existing finite class rank. -/
example : ∃ T : ℕ, ∃ y : Data 64,
    ExecWithin 256 Instances.program (Data.init (PreparationInput.input 2 1 1 2 values)) y T ∧
    let qs := RecordProduct.decodedQueries (by decide : 0 < 2) y.mem 31 4
    qs.Nodup ∧ qs.toFinset = Finset.univ ∧
      ∀ i : Fin qs.length, rankIn (Finset.univ : Finset (Fin 2 × Fin 2)) (qs.get i) = i.val := by
  obtain ⟨y, he, hout, -, -⟩ := PreparationInput.exec_input
    (n := 2) (D := 1) (g := 1) (p := 2) (A := 0) (W := 256) values
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro z hz; exact le_of_eq (congrArg Int.natAbs (List.eq_of_mem_replicate hz)))
    (by decide)
  have hAB : ∀ a b, values.getD (pairIndex (a, b)) 0 = zeroAB a b := by
    intro a b
    change (List.replicate 12 (0 : ℤ))[pairIndex (a, b)]?.getD 0 = 0
    exact List.getElem?_getD_replicate_default_eq _ _ _
  have hcap : queryCap 2 1 = 4 := by
    have hl : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have hu : Nat.sqrt 16 < 5 := Nat.sqrt_lt.mpr (by decide)
    change Nat.sqrt 16 = 4
    omega
  have hclass : residueClass zeroAB 2 0 = Finset.univ := by decide
  have hk : 0 < numChunks (residueClass zeroAB 2 0) (queryCap 2 1) := by
    rw [hcap, hclass]
    decide
  obtain ⟨hget, hnodup, hset⟩ := RecordProduct.decodedQueries_chunkOf
    (fun q => values.getD q 0) zeroAB (by decide) (by decide) hAB
    (by decide) (by decide) hout 0 0 hk
  have hchunk : chunkOf zeroAB 1 2 0 0 = Finset.univ := by
    rw [chunkOf, chunk, hclass, hcap]
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankIn_univ]
    apply iff_true_intro
    apply Nat.div_eq_of_lt
    have ha := pair.1.isLt
    have hb := pair.2.isLt
    dsimp only [pairIndex]
    omega
  simp_rw [hcap, hclass] at hget
  simp only [hcap, hclass] at hnodup hset
  simp only [Nat.reduceAdd, Nat.reduceMul, Fin.val_zero, zero_mul, Nat.add_zero,
    Nat.sub_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    min_self] at hget hnodup hset
  refine ⟨_, y, he, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hnodup
  · exact hset.trans hchunk
  · intro i
    simpa [hcap, hclass] using (hget ⟨i.val, by
      simpa [RecordProduct.decodedQueries_length, hcap, hclass] using i.isLt⟩).2

end CslibFrontierTests.WordRAMExactTriangleQueryValues

end WordRAMExactTriangleQueryValuesSection

/-! ## WordRAMExactTriangleWitnessScan -/

section WordRAMExactTriangleWitnessScanSection

/-!
# Signed original-weight verifier executions

These test the interval verifier on small original arrays; they do not assert the much larger
thin-product geometry. The complete producer/product/recovery client is a separate test.
-/


namespace CslibFrontierTests.WordRAMExactTriangleWitnessScan

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle

private def weights (last : ℤ) : List ℤ := [2, 5, 7, 8, -1, 3, 0, 0, 4, last, 0, 0]

private def args (first length : ℕ) : WitnessScan.Args := ⟨1, 5, 9, 2, 0, 0, first, length⟩

private def fixture (last : ℤ) (first length : ℕ) : Data 32 :=
  ((Data.init ((weights last).map Signed.encode)).write 20 99)
    |>.set WitnessScan.Reg.ab 1 |>.set WitnessScan.Reg.bc 5 |>.set WitnessScan.Reg.ac 9
    |>.set WitnessScan.Reg.size 2 |>.set WitnessScan.Reg.a 0 |>.set WitnessScan.Reg.b 0
    |>.set WitnessScan.Reg.first first |>.set WitnessScan.Reg.length length

private def observe (last : ℤ) (first length : ℕ) : Option (ℕ × ℕ × ℕ × Bool) :=
  (WitnessScan.program.eval 10 8 (fixture last first length)).map fun (y, t) =>
    (y.regs WitnessScan.Reg.found, y.regs WitnessScan.Reg.witness, y.mem 20,
      decide (t ≤ 42 * length + 17))

-- c=0 fails (2-1+4=5), then the original signed weights at c=1 give 2+3-5=0.
#guard observe (-5) 0 2 == some (1, 1, 99, true)

-- A nonzero product candidate cannot turn 2+3+1 into an original zero sum.
#guard observe 1 0 2 == some (0, 0, 99, true)

-- An empty interval performs no candidate-vertex read and cannot report a witness.
#guard observe (-5) 2 0 == some (0, 2, 99, true)

-- Restricting the scan to c=0 excludes the later true witness.
#guard observe (-5) 0 1 == some (0, 0, 99, true)

private def AB (i j : ℕ) : ℤ := (weights (-5)).getD (i * 2 + j) 0
private def BC (i j : ℕ) : ℤ := (weights (-5)).getD (4 + (i * 2 + j)) 0
private def AC (i j : ℕ) : ℤ := (weights (-5)).getD (8 + (i * 2 + j)) 0

/-- Closed kernel client: every runtime, address, signed-fit and input-array premise is
discharged. The actual successful execution observes the unique original witness c=1. -/
example : ∃ y, ExecWithin 10 WitnessScan.program (fixture (-5) 0 2) y 101 ∧
    y.regs WitnessScan.Reg.found = 1 ∧ y.regs WitnessScan.Reg.witness = 1 ∧
    y.mem = (fixture (-5) 0 2).mem := by
  have hm : ∀ i < 2, ∀ j < 2,
      (fixture (-5) 0 2).mem (1 + (i * 2 + j)) = Signed.encode (AB i j) ∧
      (fixture (-5) 0 2).mem (5 + (i * 2 + j)) = Signed.encode (BC i j) ∧
      (fixture (-5) 0 2).mem (9 + (i * 2 + j)) = Signed.encode (AC i j) := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  have hb : ∀ i < 2, ∀ j < 2,
      (AB i j).natAbs ≤ 8 ∧ (BC i j).natAbs ≤ 8 ∧ (AC i j).natAbs ≤ 8 := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  obtain ⟨y, he, hy, hmem, hflag, hiff, hwit⟩ := WitnessScan.exec
    (w := 8) (U := 8) (args 0 2) AB BC AC (fixture (-5) 0 2)
    (by unfold WitnessScan.Args.InRegisters; decide)
    (by decide) (by decide) (by decide) hm hb (by decide) (by decide)
  have hf : y.regs WitnessScan.Reg.found = 1 := hiff.mpr ⟨1, by decide, by decide, by decide⟩
  obtain ⟨hlo, hhi, hz⟩ := hwit hf
  have hc : y.regs WitnessScan.Reg.witness = 1 := by
    change 0 ≤ y.regs WitnessScan.Reg.witness at hlo
    change y.regs WitnessScan.Reg.witness < 2 at hhi
    have hzero : y.regs WitnessScan.Reg.witness ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num [AB, BC, AC, weights, args] at hz
    omega
  exact ⟨y, he, hf, hc, hmem⟩

end CslibFrontierTests.WordRAMExactTriangleWitnessScan

end WordRAMExactTriangleWitnessScanSection

/-! ## WordRAMCallableFixedPrime -/

section WordRAMCallableFixedPrimeSection

/-!
# Actual caller adaptation regressions

These small interpreter runs test the copies, accumulated raw-word sum, scalar headers and
the protected low register bank. Their small dimensions do not satisfy the full thin solver's
geometry, and no complete solver execution at those dimensions is claimed.
-/


namespace CslibFrontierTests.WordRAMCallableFixedPrime

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle

private def copyInput : Data 8 :=
  ⟨![1, 10, 3, 99, 99, 99, 99, 5], fun q =>
    if q = 1 then 5 else if q = 2 then 2 else if q = 3 then 8 else 99⟩

-- Signed encodings of -2, 1, 4 are copied unchanged and added to the old accumulator five.
example : ∃ y, ExecWithin 8 ArrayCopySum.program copyInput y 28 ∧
    y.regs ArrayCopySum.Reg.total = 20 ∧ y.mem 10 = 5 ∧ y.mem 11 = 2 ∧ y.mem 12 = 8 ∧
    y.mem 1 = 5 ∧ y.mem 9 = 99 ∧ y.mem 13 = 99 := by
  refine ⟨?y, ?run, ?values⟩
  case run =>
    apply ExecWithin.of_eval (fuel := 3) (n := 28)
    · rfl
    · decide
  case values => decide +kernel

example : Fits 5 20 ∧ ¬Fits 4 20 := by decide +kernel

private def caller : Data 640 :=
  { regs := fun j =>
      if j.val = 600 then 1 else if j.val = 601 then 16 else if j.val = 602 then 1
      else if j.val = 603 then 3 else if j.val = 604 then 1 else if j.val = 605 then 2
      else if j.val = 606 then 3 else if j.val = 607 then 16 else 777
    mem := copyInput.mem }

private def adapted : Option (List ℕ × ℕ) :=
  (CallableFixedPrime.adapt.eval 16 4 caller).map fun (y, t) =>
    ([y.mem 16, y.mem 17, y.mem 18, y.mem 19, y.mem 20, y.mem 21, y.mem 22, y.mem 23,
      y.regs CallableFixedPrime.Reg.total, y.regs 0, y.regs 159, y.regs 600,
      y.mem 1, y.mem 15, y.mem 24], t)

#guard adapted == some ([7, 16, 1, 1, 3, 5, 2, 8, 15, 777, 777, 1, 5, 99, 99], 62)

private def returned (flag : ℕ) : Option (List ℕ × ℕ) :=
  let x : Data 640 :=
    { regs := fun j =>
        if j = CallableFixedPrime.sourceReg FixedPrime.Reg.found then flag
        else if j = CallableFixedPrime.sourceReg FixedPrime.Reg.scans then 3
        else 717
      mem := fun _ => 99 }
  (CallableFixedPrime.receive.eval 16 1 x).map fun (y, t) =>
    ([y.regs CallableFixedPrime.Reg.found, y.regs CallableFixedPrime.Reg.scans,
      y.regs CallableFixedPrime.Reg.witnessA, y.regs CallableFixedPrime.Reg.witnessB,
      y.regs CallableFixedPrime.Reg.witnessC, y.regs 0, y.regs 159, y.mem 77], t)

#guard returned 1 == some ([1, 3, 717, 717, 717, 717, 717, 99], 5)
#guard returned 0 == some ([0, 3, 717, 717, 717, 717, 717, 99], 5)

private def initialized : Option (List ℕ × ℕ) :=
  let x : Data 640 := .init (PreparationInput.input 1 16 1 3 [-2, 1, 4])
  (CallableFixedPrime.entryHeader.eval 16 1 x).map fun (y, t) =>
    ([y.regs 600, y.regs 601, y.regs 602, y.regs 603, y.regs 604, y.regs 605,
      y.regs 606, y.regs 607, y.regs 0, y.regs 159, y.mem 6, y.mem 7, y.mem 8], t)

#guard initialized == some ([1, 16, 1, 3, 5, 6, 7, 8, 0, 0, 2, 8, 0], 14)

end CslibFrontierTests.WordRAMCallableFixedPrime

end WordRAMCallableFixedPrimeSection

/-! ## WordRAMCountPrime -/

section WordRAMCountPrimeSection

/-!
# Complete native modular-count execution regressions

The actual initialized code computes residues, tables, padding, every Strassen product and
the coefficient sum. Triple enumeration appears only in one independent test expectation;
the tested program contains the seven-product recursive matrix multiplication instead.
These interpreter examples do not supply the general native correctness or resource theorem.
-/

-- Deliberately execute the real native interpreter for complete counter examples.

namespace CslibFrontierTests.WordRAMCountPrime

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime Cslib.ForMathlib.Nat

private def weights (xs : List ℤ) : List ℕ := xs.map encode

private def initial (n p : ℕ) (a b c : List ℤ) : Data 128 :=
  .init ([n, p] ++ weights a ++ weights b ++ weights c ++ List.replicate 256 99 ++ [777])

-- A genuinely signed zero-weight triangle; the complete leaf uses modulus three.
#guard match entryProgram.eval 20 20000 (initial 1 3 [-2] [1] [1]) with
  | some (y, _) => y.regs Reg.result == 1 && y.mem 3 == encode (-2) &&
      y.mem 4 == encode 1 && y.mem 5 == encode 1 && y.mem 262 == 777
  | none => false

-- A modular false positive counts for p=3 but not p=5; the integer sum is nonzero.
#guard match entryProgram.eval 20 20000 (initial 1 3 [-2] [1] [4]) with
  | some (y, _) => y.regs Reg.result == 1
  | none => false

#guard match entryProgram.eval 20 20000 (initial 1 5 [-2] [1] [4]) with
  | some (y, _) => y.regs Reg.result == 0
  | none => false

private def a : List ℤ := [-1, 0, 2, -3]
private def b : List ℤ := [1, -2, 3, 0]
private def c : List ℤ := [0, 4, -2, 1]

private def expected : ℕ := ((List.range 2).flatMap fun i => (List.range 2).flatMap
    fun j => (List.range 2).map fun k => (a[i * 2 + j]! + b[j * 2 + k]! + c[i * 2 + k]!) % 2)
  |>.count 0

-- Independent finite semantics agree on the asymmetric signed example; neither computation
-- is an assumption passed to the native program above or below.
example : Cslib.Algorithms.ExactTriangle.CountPrime.count 2 1
      (fun i j : Fin 2 => a[i.val * 2 + j.val]!)
      (fun i j : Fin 2 => b[i.val * 2 + j.val]!)
      (fun i j : Fin 2 => c[i.val * 2 + j.val]!) = 4 ∧
    Cslib.Algorithms.ExactTriangle.countZeroMod
      (fun i j : Fin 2 => a[i.val * 2 + j.val]!)
      (fun i j : Fin 2 => b[i.val * 2 + j.val]!)
      (fun i j : Fin 2 => c[i.val * 2 + j.val]!) 2 = 4 := by decide

example : Morton.index 1 2 = 6 ∧ Morton.index 2 1 = 9 ∧
    Morton.row 15 = 3 ∧ Morton.column 15 = 3 := by decide

-- Asymmetric BC verifies that the native construction really performs the required transpose.
#guard match entryProgram.eval 20 100000 (initial 2 2 a b c) with
  | some (y, _) => y.regs Reg.result == expected &&
      y.mem 3 == encode (-1) && y.mem 14 == encode 1 && y.mem 271 == 777
  | none => false

-- Side three forces actual zero padding to side four and two explicit recursion levels.
#guard match entryProgram.eval 24 400000
    (initial 3 2 (List.replicate 9 (-1)) (List.replicate 9 1) (List.replicate 9 0)) with
  | some (y, _) => y.regs Reg.result == 27 && y.mem 286 == 777
  | none => false

-- No pairs exist for side zero; the actual power, padding and leaf paths still terminate.
#guard match entryProgram.eval 20 20000 (initial 0 2 [] [] []) with
  | some (y, _) => y.regs Reg.result == 0 && y.mem 259 == 777
  | none => false

end CslibFrontierTests.WordRAMCountPrime

end WordRAMCountPrimeSection

/-! ## WordRAMParameterSelecting -/

section WordRAMParameterSelectingSection

/-!
# Complete parameter-selecting program on actual small inputs

These runs execute the real parameter block, its computed small flag, the real exhaustive
solver and original-argument restoration. The three matrix spans alias, high old registers
are nonzero and scratch/outside memory is dirty. No fast-geometry theorem is applied to these
small dimensions. Complete admitted large-geometry clients are separate proof clients.
-/


namespace CslibFrontierTests.WordRAMParameterSelecting

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle

private def smallInput (n : ℕ) (z : ℤ) : Data 640 :=
  { regs := fun j =>
      if j.val = 0 then n else if j.val = 1 then z.natAbs + 1
      else if j.val = 2 ∨ j.val = 3 ∨ j.val = 4 then 1
      else if j.val = 5 then n * n + 16 else 717
    mem := fun q => if 1 ≤ q ∧ q < n * n + 1 then Signed.encode z else 99 }

private def runSmall (n : ℕ) (z : ℤ) : Option (List ℕ) :=
  (ParameterSelecting.program.eval 32 12 (smallInput n z)).map fun (y, _) =>
    [y.regs 0, y.regs 1, y.regs 2, y.regs 3, y.regs 4, y.regs 5, y.regs 6,
      y.regs (ParameterSelecting.parameterBank DyadicParameters.Reg.fast),
      y.regs (ParameterSelecting.parameterBank DyadicParameters.Reg.window),
      y.regs (ParameterSelecting.parameterBank DyadicParameters.Reg.groups),
      y.mem 0, y.mem (n * n + 15), y.regs 639]

#guard runSmall 0 0 == some [0, 1, 1, 1, 1, 16, 0, 0, 1, 1, 99, 99, 717]
#guard runSmall 1 0 == some [1, 1, 1, 1, 1, 17, 1, 0, 1, 1, 99, 99, 717]
#guard runSmall 1 1 == some [1, 2, 1, 1, 1, 17, 0, 0, 1, 1, 99, 99, 717]
#guard runSmall 1 (-1) == some [1, 2, 1, 1, 1, 17, 0, 0, 1, 1, 99, 99, 717]
#guard runSmall 2 0 == some [2, 1, 1, 1, 1, 20, 1, 0, 1, 1, 99, 99, 717]

end CslibFrontierTests.WordRAMParameterSelecting

end WordRAMParameterSelectingSection

/-! ## WordRAMStreamingSlot -/

section WordRAMStreamingSlotSection

/-!
# Concrete slot reuse with dirty memory

These small native-program fixtures exercise control flow and physical memory reuse. Their
`D=1` geometry is deliberately outside the admitted endpoint theorem. Separate initialized
symbolic clients discharge the actual `D^18 ≤ n` geometry at positive threshold.
-/


namespace CslibFrontierTests.WordRAMStreamingSlot

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle

private def values (success : Bool) : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 9 (if success then 2 else -2) ++
    (List.range 9).map (fun i => if success then if i = 1 then -3 else 2 else -2)

private def fixture (success : Bool) : Data 416 :=
  let input := PreparationInput.input 3 1 1 2 (values success)
  let canonical : Data 416 := .init input
  { regs := fun _ => 2 ^ 4096 + 7
    mem := fun a => if a < input.length + 1 then canonical.mem a else 2 ^ 4096 + 7 }

private def observe (success : Bool) : Option (List ℕ × List ℕ × Bool × ℕ) :=
  (StreamingFixedPrime.program.eval 8192 1024 (fixture success)).map fun (y, t) =>
    ([y.regs FixedPrime.Reg.index, y.regs FixedPrime.Reg.limit,
      y.regs FixedPrime.Reg.found, y.regs FixedPrime.Reg.scans,
      y.regs (StreamingFixedPrime.producerBank Instances.produced),
      y.regs (StreamingFixedPrime.producerBank Instances.total),
      y.regs (StreamingFixedPrime.producerBank Instances.heap),
      y.regs (FixedPrime.recordBank (RecordWitness.productBank RecordProduct.Reg.ordinal)),
      y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessA),
      y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessB),
      y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessC),
      y.mem (y.regs (FixedPrime.recordBank (RecordWitness.productBank RecordProduct.Reg.result)))],
      (List.range 6).map (fun j => y.mem (103 + j)),
      decide (∀ q : Fin 32, y.mem q.val = (fixture success).mem q.val), t)

-- Logical records 0–4 use the same physical ordinal zero. The final query count is one,
-- whereas the first chunk has eight occurrences. Success in the later piece prevents record5.
#guard observe true == some
  ([5, 5, 1, 23, 5, 6, 103, 0, 0, 0, 1, 2], [1, 1, 79, 1, 109, 112], true, 37520)

-- Every logical record is consumed on failure, including the short final query chunk.
-- All original BC/AC weights in this fixture are negative.
#guard observe false == some
  ([6, 6, 0, 24, 6, 6, 103, 0, 0, 0, 0, 0], [1, 2, 79, 1, 109, 112], true, 43098)

private def firstSlot : Option (List ℕ × ℕ) := do
  let (a, _) ← StreamingFixedPrime.prepare.eval 8192 1024 (fixture true)
  let (b, _) ← StreamingFixedPrime.setup.eval 8192 1024 a
  let (c, t) ← StreamingFixedPrime.step.eval 8192 1024 b
  pure ((List.range 6).map (fun j => c.mem (103 + j)) ++
    [c.regs FixedPrime.Reg.index, c.regs (StreamingFixedPrime.producerBank Instances.heap),
      c.regs (FixedPrime.recordBank (RecordWitness.productBank RecordProduct.Reg.ordinal))], t)

#guard firstSlot == some ([0, 0, 61, 8, 109, 112, 1, 103, 0], 8550)

private def empty : Option (List ℕ × Bool) :=
  let input := PreparationInput.input 0 1 1 2 []
  let canonical : Data 416 := .init input
  let x : Data 416 :=
    { regs := fun _ => 717
      mem := fun a => if a < 5 then canonical.mem a else 999 }
  (StreamingFixedPrime.program.eval 32 32 x).map fun (y, _) =>
    ([y.regs FixedPrime.Reg.index, y.regs FixedPrime.Reg.limit,
      y.regs FixedPrime.Reg.found, y.regs FixedPrime.Reg.scans,
      y.regs (StreamingFixedPrime.producerBank Instances.produced),
      y.regs (StreamingFixedPrime.producerBank Instances.total),
      y.regs (StreamingFixedPrime.producerBank Instances.heap)], y.mem 7 == 999)

-- The zero-record guard leaves even the would-be slot untouched.
#guard empty == some ([0, 0, 0, 0, 0, 0, 7], true)

end CslibFrontierTests.WordRAMStreamingSlot

end WordRAMStreamingSlotSection

/-! ## WordRAMPrimeSelection -/

section WordRAMPrimeSelectionSection

/-!
# Native prime-selector controller regressions

These execute the actual selector/trial-division controller with small explicit score programs.
The scores isolate enumeration, endpoints, minimum updates and stable ties. They are not
modular triangle counters; the concrete-counter clients follow in the
`WordRAMPrimeSelectionExecution` section below.
-/


namespace CslibFrontierTests.WordRAMPrimeSelection

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection

private abbrev p : Fin 128 := 65
private abbrev result : Fin 128 := 70
private abbrev divisor : Fin 128 := 127

private def remainderScore : Code .standard 128 := ram[
  divisor ← #5; result ← p % divisor ]

private def constantScore : Code .standard 128 := ram[ result ← #1 ]

private def runScore (D : ℕ) (score : Code .standard 128) : Code .standard 160 :=
  .seq (ram[ Reg.window ← #D; Reg.side ← #0; Reg.inputAB ← #10;
    Reg.inputBC ← #20; Reg.inputAC ← #30; Reg.scratch ← #100 ]) (program score)

-- The lower endpoint 3 belongs to the D=36 window. Prime 5 then improves its score to zero.
#guard match (runScore 36 remainderScore).eval 10 1000 (.init [999]) with
  | some (y, _) => y.regs Reg.best == 5 && y.regs Reg.bestCount == 0 &&
      y.regs Reg.found == 1 && y.mem 1 == 999 && y.regs Reg.inputAB == 10
  | none => false

-- Equal scores retain the first prime, including the closed lower endpoint.
#guard match (runScore 36 constantScore).eval 10 1000 (.init [999]) with
  | some (y, _) => y.regs Reg.best == 3 && y.regs Reg.bestCount == 1 && y.mem 1 == 999
  | none => false

-- D=25 excludes the prime at the open upper endpoint 5 and the candidate below sqrt(D)/2.
#guard match (runScore 25 remainderScore).eval 10 1000 (.init [999]) with
  | some (y, _) => y.regs Reg.best == 3 && y.regs Reg.bestCount == 3
  | none => false

-- No admitted geometry is asserted here: an empty window leaves the explicit zero default.
#guard match (runScore 4 constantScore).eval 10 1000 (.init [999]) with
  | some (y, _) => y.regs Reg.best == 0 && y.regs Reg.found == 0 && y.mem 1 == 999
  | none => false

private def admittedEntry : Code .standard 160 :=
  .seq (ram[ Reg.window ← #16 ]) (program constantScore)

-- A fully discharged component client: actual State.init, real argument delivery and constant
-- score code, native trial/selection loop, same-y prefix/halt and the complete memory frame.
-- This proves nonvacuity of the controller rule, not a modular-counter specialization.
example : ∃ y t, t + 1 ≤ 287 ∧
    Runs 12 (admittedEntry.program Reg.best) (State.init [999]) ⟨admittedEntry.size, y⟩ t ∧
    Executes 12 (admittedEntry.program Reg.best) (State.init [999])
      (y.regs Reg.best) (t + 1) ∧ y.Bounded 12 ∧
    y.regs Reg.best ∈ sqrtPrimeWindow 16 ∧ y.regs Reg.bestCount = 1 ∧
    y.regs Reg.found = 1 ∧ y.mem 1 = 999 := by
  have hinput : InputFits 12 [999] := by decide
  let x : Data 160 := (Data.init (r := 160) [999]).set Reg.window 16
  have hsetup : ExecWithin (B := .standard) 12 (ram[ Reg.window ← #16 ])
      (Data.init (r := 160) [999]) x 1 :=
    ExecWithin.const (by decide)
  have hcount (z : Data 160) (hm : z.mem = (Data.init (r := 160) [999]).mem)
      (_ : ∀ i, 131 ≤ i.val ∧ i.val ≤ 136 → z.regs i = x.regs i)
      (_ : z.regs Reg.cursor ∈ sqrtPrimeWindow 16) :
      ∃ a, ExecWithin 12 (count constantScore) z a 7 ∧ a.regs Reg.countResult = 1 ∧
        a.mem = (Data.init (r := 160) [999]).mem := by
    let u := (((((z.set Reg.countSide (z.regs Reg.side)).set Reg.countPrime
      (z.regs Reg.cursor)).set Reg.countAB (z.regs Reg.inputAB)).set Reg.countBC
      (z.regs Reg.inputBC)).set Reg.countAC (z.regs Reg.inputAC)).set Reg.countScratch
      (z.regs Reg.scratch)
    have hdeliver : ExecWithin (B := .standard) 12
        (ram[ Reg.countSide ← Reg.side; Reg.countPrime ← Reg.cursor;
          Reg.countAB ← Reg.inputAB; Reg.countBC ← Reg.inputBC;
          Reg.countAC ← Reg.inputAC; Reg.countScratch ← Reg.scratch ]) z u 6 := by
      ram_eval [u, Reg.countSide, Reg.countPrime, Reg.countAB, Reg.countBC, Reg.countAC,
        Reg.countScratch, Reg.side, Reg.cursor, Reg.inputAB, Reg.inputBC, Reg.inputAC,
        Reg.scratch, Fin.mk.injEq]
    have htail : ExecWithin 12 (constantScore.rename counterRegisters) u
        (u.set Reg.countResult 1) 1 := by
      change ExecWithin 12 (.op (.const Reg.countResult 1)) u _ 1
      exact ExecWithin.const (by decide)
    refine ⟨u.set Reg.countResult 1, hdeliver.seq htail, ?_, hm⟩
    simp
  have htwo : 2 ∈ sqrtPrimeWindow 16 :=
    mem_sqrtPrimeWindow_iff_sq.2 ⟨by decide, by decide, by decide⟩
  obtain ⟨y, he, hf, hp, hc, _, hm, _⟩ := exec_of_count (w := 12) (D := 16) (T := 7)
    constantScore (fun _ => 1) (fun mem => mem = (Data.init (r := 160) [999]).mem) x
    (by decide) ⟨2, htwo⟩ rfl (by decide) rfl hcount
  have hsqrt : Nat.sqrt 16 = 4 := (Nat.eq_sqrt.2 ⟨by decide, by decide⟩).symm
  simp only [hsqrt, Nat.reduceAdd, Nat.reduceMul] at he
  have hall : ExecWithin 12 admittedEntry (Data.init (r := 160) [999]) y 286 := hsetup.seq he
  have hbounded : y.Bounded 12 := hall.bounded (Data.Bounded.init hinput)
  have hsentinel : y.mem 1 = 999 := congrFun hm 1
  obtain ⟨t, ht, hr⟩ := hall
  refine ⟨y, t, by omega, ?_, ?_, hbounded, hp, hc, hf, hsentinel⟩
  · simpa only [Nat.zero_add, State.init] using hr.runs (pc := 0)
      (p := admittedEntry.program Reg.best) (Program.Contains.self _).append_left
  · simpa only [State.init] using hr.executes Reg.best

end CslibFrontierTests.WordRAMPrimeSelection

end WordRAMPrimeSelectionSection

/-! ## WordRAMPrimeSelectionExecution -/

section WordRAMPrimeSelectionExecutionSection

/-!
# Original-input prime selection with the real modular counter

These clients discharge original numerical/magnitude/geometry premises and retain the same
native final state in prefix, halt, selected prime and count. Interpreter regressions call
the entire actual counter, complementing the separate controller-score tests.
-/


namespace CslibFrontierTests.WordRAMPrimeSelectionExecution

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle
open Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection

private def truth (n p : ℕ) (values : List ℤ) : ℕ :=
  Cslib.Algorithms.ExactTriangle.countZeroMod
    (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
    (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
    (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0) p

-- The original sum four is counted modulo two but not three, so the actual count improves.
#guard match entryProgram.eval 32 6000 (.init (CountPrime.inputWords 1 16 [4, 0, 0])) with
  | some (y, _) => y.regs Reg.best == 3 && y.regs Reg.bestCount == 0 &&
      y.regs Reg.found == 1 && y.mem 3 == 8
  | none => false

-- Signed cancellation gives equal actual counts and retains the first window prime.
#guard match entryProgram.eval 32 6000 (.init (CountPrime.inputWords 1 16 [-2, 1, 1])) with
  | some (y, _) => y.regs Reg.best == 2 && y.regs Reg.bestCount == 1 && y.mem 3 == 5
  | none => false

-- Empty original matrices still select a real prime with actual zero modular count.
#guard match entryProgram.eval 32 6000 (.init (CountPrime.inputWords 0 16 [])) with
  | some (y, _) => y.regs Reg.best == 2 && y.regs Reg.bestCount == 0 && y.mem 2 == 16
  | none => false

example : ∃ y t, t + 1 ≤ 5511 ∧
    Runs 32 (entryProgram.program Reg.best) (State.init (CountPrime.inputWords 1 16 [4, 0, 0]))
      ⟨entryProgram.size, y⟩ t ∧
    Executes 32 (entryProgram.program Reg.best) (State.init (CountPrime.inputWords 1 16 [4, 0, 0]))
      3 (t + 1) ∧ y.regs Reg.best = 3 ∧ y.regs Reg.bestCount = 0 ∧ y.mem 3 = 8 := by
  obtain ⟨_, y, t, ht, run, halt, _, hp, hc, _, frame⟩ := runs_input
    (W := 32) (n := 1) (D := 16) (A := 4) [4, 0, 0]
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 : 3 ∈ sqrtPrimeWindow 16 :=
    mem_sqrtPrimeWindow_iff_sq.2 ⟨by decide, by decide, by decide⟩
  have hw := mem_sqrtPrimeWindow_iff_sq.1 hp.1
  have hlo : 2 ≤ y.regs Reg.best := hw.1.two_le
  have hhi : y.regs Reg.best ≤ 3 := by nlinarith only [hw.2.2]
  have hb : y.regs Reg.best = 3 := by
    have cases : y.regs Reg.best = 2 ∨ y.regs Reg.best = 3 := by omega
    rcases cases with h2 | h3
    · have hm := hp.2 3 h3
      rw [h2] at hm
      change truth 1 2 [4, 0, 0] ≤ truth 1 3 [4, 0, 0] at hm
      have bad : ¬(truth 1 2 [4, 0, 0] ≤ truth 1 3 [4, 0, 0]) := by decide
      exact (bad hm).elim
    · exact h3
  have hc0 : y.regs Reg.bestCount = 0 := by
    rw [hb] at hc
    change y.regs Reg.bestCount = truth 1 3 [4, 0, 0] at hc
    exact hc.trans (by decide)
  refine ⟨y, t, ?_, run, ?_, hb, hc0, frame 3 (Or.inl (by decide))⟩
  · simpa only [show timeBound 1 16 + 16 = 5511 by decide +kernel] using ht
  · simpa only [hb] using halt

-- The geometry used for logarithmic width and the finite false-positive theorem is inhabited.
-- This is a kernel proof of the actual run, not an interpreter run on a large zero matrix.
private def zeros : List ℤ := List.replicate (3 * (16 * 16)) 0

example : ∃ y t,
    Runs 256 (entryProgram.program Reg.best) (State.init (CountPrime.inputWords 16 16 zeros))
      ⟨entryProgram.size, y⟩ t ∧
    Executes 256 (entryProgram.program Reg.best) (State.init (CountPrime.inputWords 16 16 zeros))
      (y.regs Reg.best) (t + 1) ∧
    (t + 1 : ℝ) ≤ 3704 * (Nat.sqrt 16 + 1 : ℝ) ^ 3 * (16 + 1 : ℝ) ^ (281 / 100 : ℝ) +
      42 * (16 + 1 : ℝ) ∧
    (Cslib.Algorithms.ExactTriangle.falsePositiveCount
      (fun _ _ : Fin 16 => (0 : ℤ)) (fun _ _ => 0) (fun _ _ => 0) (y.regs Reg.best) : ℝ) ≤
        Cslib.Algorithms.ExactTriangle.falsePositiveConst *
          (1 * (16 : ℝ) ^ 3 * Real.log 16 / Real.sqrt 16) := by
  have hzero (i : ℕ) : zeros.getD i 0 = 0 := by
    exact List.getElem?_getD_replicate_default_eq 0 (3 * (16 * 16)) i
  obtain ⟨_, y, t, ht, run, halt, _, hp, _, _, _⟩ := runs_input
    (W := 256) (n := 16) (D := 16) (A := 0) zeros
    (by simp only [zeros, List.length_replicate]) (by decide)
    (by
      intro z hz
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hz
      decide)
    ((admissionWidth_le_log (κ := 1) (by decide) (by decide) (by decide)).trans (by decide))
  have hp0 : Cslib.Algorithms.ExactTriangle.IsSelectedPrime
      (fun _ _ : Fin 16 => (0 : ℤ)) (fun _ _ => 0) (fun _ _ => 0) 16 (y.regs Reg.best) := by
    simpa only [hzero] using hp
  have weights : Cslib.Algorithms.ExactTriangle.WeightsBoundedBy
      (fun _ _ : Fin 16 => (0 : ℤ)) (fun _ _ => 0) (fun _ _ => 0) ((16 : ℝ) ^ (1 : ℝ)) := by
    norm_num [Cslib.Algorithms.ExactTriangle.WeightsBoundedBy]
  refine ⟨y, t, run, halt, ?_, ?_⟩
  · have htR : (t + 1 : ℝ) ≤ ((timeBound 16 16 + 16 : ℕ) : ℝ) := by exact_mod_cast ht
    exact htR.trans (timeBound_le_subcubic 16 16)
  · exact Cslib.Algorithms.ExactTriangle.falsePositiveCount_le_const_mul
      (by decide) (by decide) (by norm_num) _ _ _ weights hp0

end CslibFrontierTests.WordRAMPrimeSelectionExecution

end WordRAMPrimeSelectionExecutionSection
