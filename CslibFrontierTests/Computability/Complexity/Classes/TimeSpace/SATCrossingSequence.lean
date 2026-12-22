/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.SATCrossingSequence

/-!
# Client tests for crossing-sequence `SAT` and `1-SAT` `TISP` lower bounds

Exercises `CslibFrontier.Computability.Machines.Turing.MultiTape.CrossingSequence` and
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.SATCrossingSequence` as an ordinary
`module` client (plain `import` only, `example`s only, zero exported constants):
* Concrete satisfiability, exact `encCNF` length (`390` at `j = 1`), and buffer-splicing witnesses
  on `oneSATFamily`.
* Concrete `MultiTapeTM 0 Bool Unit` witness exercising `cutAndPaste_computes`,
  `two_le_card_canonicalSnapshot`, `card_canonicalSnapshot_lt_two_pow`, and `snapshotFits_runFrom`
  at `k = S = 0`.
* Concrete `SAT` and `UnitClauseSAT` separations at `δ = 1 / 100` (e.g., time `⌊n^(1989/1000)⌋₊`
  and space `⌊n^(1/100)⌋₊`), general `α + β < 2`, time `⌊n^(199/100)⌋₊` with polylogarithmic space,
  and the degenerate `t = 0, s = n²` case.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SATCrossingSequence

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Concrete `oneSATFamily` satisfiability, length, and splicing witnesses -/

/-- At `j = 1`, `oneSATFamily 1 0 1` is satisfiable 1-CNF, `oneSATFamily 1 0 0` is unsatisfiable,
and its `encCNF` encoding has exact length `352 * 1 + 38 = 390`. -/
example :
    oneSATFamily 1 0 1 ∈ SAT ∧
    oneSATFamily 1 0 1 ∈ UnitClauseSAT ∧
    oneSATFamily 1 0 0 ∉ SAT ∧
    (encCNF (oneSATFamily 1 0 1)).length = 390 := by
  refine ⟨oneSATFamily_mem_SAT_iff.mpr (by decide),
    oneSATFamily_mem_UnitClauseSAT_iff.mpr (by decide),
    fun h => (oneSATFamily_mem_SAT_iff.mp h) rfl, ?_⟩
  simpa using length_encCNF_oneSATFamily (j := 1) (x := 0) (y := 1) (by decide) (by decide)

/-- Concrete buffer-splicing identity at `j = 1`, cut `p = 150 ∈ [107, 283]`. -/
example :
    (encCNF (oneSATFamily 1 0 0)).take 150 ++ (encCNF (oneSATFamily 1 1 1)).drop 150 =
      encCNF (oneSATFamily 1 0 1) :=
  splice_encCNF_oneSATFamily (j := 1) (x := 0) (x' := 1) (p := 150)
    (by decide) (by decide) (by decide) (by decide)

/-! ### 2. Concrete `MultiTapeTM 0 Bool Unit` non-vacuity witness at `k = S = 0` -/

/-- A concrete 0-work-tape machine emitting `[false]` in one step exercises
`two_le_card_canonicalSnapshot`, `card_canonicalSnapshot_lt_two_pow`, `snapshotFits_runFrom`, and
`cutAndPaste_computes` at the degenerate `k = S = 0` boundary. -/
example :
    let tm : MultiTapeTM 0 Bool Unit :=
      MultiTapeTM.ofTr () fun _ _ _ => ⟨0, fun i => i.elim0, some false, none⟩
    2 ≤ Fintype.card (CanonicalSnapshot 0 Unit 0) ∧
    Fintype.card (CanonicalSnapshot 0 Unit 0) < 2 ^ snapshotBitBudget 0 Unit 0 ∧
    tm.Computes ([true, false].take 1 ++ [false, true].drop 1) [false] ∧
    SnapshotFits 0 (tm.runFrom (tm.initCfg [true, false]) 1).workOutputSnap := by
  intro tm
  have hstep (w : List Bool) :
      (tm.runFrom (tm.initCfg w) 1).Halted ∧ (tm.runFrom (tm.initCfg w) 1).output = [false] := by
    refine ⟨?_, ?_⟩ <;>
      simp [tm, runFrom, MultiTapeNTM.initCfg, Cfg.init, Cfg.Halted, step_of_state]
  have hcs : crossingSeq tm [true, false] 1 1 = crossingSeq tm [false, true] 1 1 := by
    have h0 (w : List Bool) : isCrossingTrans tm w 1 0 = false := by
      simp [isCrossingTrans, tm, runFrom, MultiTapeNTM.initCfg, Cfg.init, step_of_state]
    simp [crossingSeq, crossingTimes, List.range_one, h0]
  have hcomp : tm.ComputesInTimeAndSpace [true, false] [false] 1 0 :=
    ⟨⟨1, (hstep _).1, (hstep _).2⟩, runsInTime_of_halted (hstep _).1,
      fun p => (MultiTapeNTM.RunPath.space_le_mul_time_add_one p.toRunPath).trans_eq
        (Nat.zero_mul _)⟩
  exact ⟨two_le_card_canonicalSnapshot (k := 0) (S := 0) (State := Unit) le_rfl,
    card_canonicalSnapshot_lt_two_pow 0 0 Unit,
    cutAndPaste_computes tm rfl le_rfl (by decide)
      (hstep _).1 (hstep _).2 (hstep _).1 (hstep _).2 hcs,
    by simpa using snapshotFits_runFrom tm hcomp 1⟩

/-! ### 3. Concrete `SAT` and `UnitClauseSAT` `TISP` lower-bound instantiations -/

/-- Concrete `δ = 1/100` separation `SAT ∉ TISP(⌊n^(1989/1000)⌋₊, ⌊n^(1/100)⌋₊)`. -/
example :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ ((1989 : ℝ) / 1000)⌋₊)
      (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_rpow_one_hundredth (by norm_num)

/-- Balanced exponent tradeoff `SAT ∉ TISP(⌊n^(3/2)⌋₊, ⌊n^(49/100)⌋₊)`. -/
example :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ ((3 : ℝ) / 2)⌋₊)
      (fun n => ⌊(n : ℝ) ^ ((49 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_rpow_of_add_lt_two (by norm_num) (by norm_num)

/-- Polylogarithmic-space separation `SAT ∉ TISP(⌊n^(199/100)⌋₊, (⌊log₂ n⌋ + 1)^5)`. -/
example :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ ((199 : ℝ) / 100)⌋₊)
      (fun n => (Nat.log 2 n + 1) ^ 5) :=
  SAT_notMem_TISP_rpow_polylog (by norm_num) 5

/-- Same `δ = 1/100` separation already holds for unit-clause `1-SAT`. -/
example :
    UnitClauseSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ ((198 : ℝ) / 100)⌋₊)
      (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  UnitClauseSAT_notMem_TISP_rpow_of_add_lt_two (by norm_num) (by norm_num)

/-- Degenerate zero-time / quadratic-space edge case (`t(n) = 0, s(n) = n²`). -/
example :
    SAT ∉ TISP encCNF (fun _ => 0) (fun n => n ^ 2) :=
  SAT_notMem_TISP_of_mul_littleO_sq_nat fun _ => ⟨1, fun n hn => by simp; nlinarith⟩

end CslibFrontierTests.SATCrossingSequence
