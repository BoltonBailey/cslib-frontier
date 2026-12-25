/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The column multiplier and the incoming gate as procedures

The output of a row multiplies its estimate by the column multiplier of its task
(`RowCallData.columnMultiplierDigits`: a fixed expression over the terminal detectors of the
task) and gates it by the incoming cutoff of a rank (`columnGateFromRankDigits`). Both are fixed
expressions without reciprocals, compiled one procedure per node (`Compiled.digitProc`):

* `columnMultiplier_digitProc`: for the tasks whose count of detectors is `n`, the compiled
  multiplier over the detector procedures answers the multiplier digits. The count takes finitely
  many values (none, or at most the number of rounds), and a caller dispatches on it.
* `columnGate_digitProc`: the compiled gate over a rank procedure answers the gate digits.

The leaves are the procedures of the detectors and of the rank; a node holds O(1) registers
while its children run, so no endpoint is held across a call.

## Main results

* `columnMultiplier_digitProc`, `columnGate_digitProc`: the procedures.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The column multiplier.** For global registers whose row call `r g` has the count `n` of
detectors, the compiled multiplier over procedures `lf (some l)` answering the terminal
detectors `l` below the count answers the multiplier digits. -/
theorem columnMultiplier_digitProc {m pl J J' D b B rounds : ℕ} {ix : List ℕ → ℕ}
    {lf : Option ℕ → ℕ} {Ok : List ℕ → Prop} {r : List ℕ → RowCallData m}
    {read : VecCallData → ℕ → Dig} (n : Option ℕ)
    (hn : ∀ g, Ok g → (r g).task.multiplierCount rounds = n)
    (hc : Compiled P pl ix lf [] (columnMultiplierExpr n))
    (hdet : ∀ k, n = some k → ∀ l < k, DigitProc P w W G pl (lf (some l)) Ok
      (fun g t => (read ((r g).terminalDetectorCall l) t).val) J D b)
    (hv : ∀ g, Ok g → ∀ k, n = some k → ∀ l < k,
      |streamVal fun t => (read ((r g).terminalDetectorCall l) t).val| ≤ 1)
    (hD : 8 ≤ D) (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hWB : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + exprNeed (columnMultiplierExpr n) ≤ J) :
    DigitProc P w W G pl (ix []) Ok
      (fun g t => ((r g).columnMultiplierDigits rounds read t).val) J' D
      (b + exprCost D (columnMultiplierExpr n)) := by
  let x : List ℕ → Option ℕ → ℕ → Dig := fun g o =>
    o.elim (fun _ => zeroDig) fun l => read ((r g).terminalDetectorCall l)
  have h := Compiled.digitProc (x := x) (L := fun o => ∃ k l, n = some k ∧ l < k ∧ o = some l)
    (fun o ⟨k, l, hk, hl, ho⟩ => by subst ho; exact hdet k hk l hl)
    hD hG hWB hB (columnMultiplierExpr n) [] J' (plain_columnMultiplierExpr n) hc
    (fun g hg => by
      cases n with
      | none => simp only [columnMultiplierExpr]; exact ⟨le_rfl, by decide⟩
      | some k =>
        exact (exprγ_spec 0 (valid_detectorMaxExpr (a := fun i => streamVal fun j => (x g i j).val)
          k fun l hl => hv g hg k rfl l hl)).1)
    hJ
  refine h.congr fun g hg => ?_
  funext t
  simp only [RowCallData.columnMultiplierDigits, hn g hg]
  rfl

/-- **The incoming gate.** The compiled gate over a procedure `lr` answering a normalized rank
answers the gate digits of the rank. -/
theorem columnGate_digitProc {pl J J' D b B lr : ℕ} {ix : List ℕ → ℕ} {Ok : List ℕ → Prop}
    {rank : List ℕ → ℕ → Dig} (hc : Compiled P pl ix (fun _ => lr) [] columnGateExpr)
    (hr : DigitProc P w W G pl lr Ok (fun g t => (rank g t).val) J D b)
    (hv : ∀ g, Ok g → |streamVal fun t => (rank g t).val| ≤ 1)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + exprNeed columnGateExpr ≤ J) :
    DigitProc P w W G pl (ix []) Ok (fun g t => (columnGateFromRankDigits (rank g) t).val) J' D
      (b + exprCost D columnGateExpr) :=
  Compiled.digitProc (x := fun g _ => rank g) (L := fun _ => True) (fun _ _ => hr) hD
    (fun _ hg _ hj => hr.width_write_le hg hj) hWB hB
    columnGateExpr [] J' plain_columnGateExpr hc
    (fun g hg => NumExpr.valid_coSwitch (hv g hg) (by norm_num) (by norm_num) (by norm_num)) hJ

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
