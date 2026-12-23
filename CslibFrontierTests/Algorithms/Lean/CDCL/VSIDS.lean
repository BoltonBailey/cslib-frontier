/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.CDCL.Luby
import CslibFrontier.Algorithms.Lean.CDCL.Minimize
import CslibFrontier.Algorithms.Lean.CDCL.Phase
import CslibFrontier.Algorithms.Lean.CDCL.VSIDS

/-!
# CDCL heuristics and clause minimization: VSIDS, Luby restarts, phase saving, and minimization

Kernel-checked (`decide` / `decide +kernel`) tests for VSIDS activity and indexed variable-order
heap, the Luby restart sequence, phase saving, and basic vs. recursive learned-clause minimization.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.CDCL.VSIDS

open Cslib.Algorithms.Lean.CDCL

/-- Fresh activities: the first unassigned variable. -/
example : (Activity.init 4).pick ⟨#[]⟩ [0, 1, 2, 3] = some 0 := by decide

/-- A bumped variable is picked first. -/
example : ((Activity.init 4).bump [2]).pick ⟨#[]⟩ [0, 1, 2, 3] = some 2 := by decide

/-- A variable met twice in one analysis is bumped once. -/
example : ((Activity.init 4).bump [2, 2]).get 2 = ((Activity.init 4).bump [2]).get 2 := by decide

/-- Decay: a later bump outweighs an earlier one. -/
example : (((Activity.init 4).bump [1]).bump [3]).pick ⟨#[]⟩ [0, 1, 2, 3] = some 3 := by decide

/-- Two bumps outweigh one later bump. -/
example :
    ((((Activity.init 4).bump [1]).bump [1]).bump [3]).pick ⟨#[]⟩ [0, 1, 2, 3] = some 1 := by
  decide

/-- An assigned variable is not picked, however active. -/
example :
    ((Activity.init 4).bump [2]).pick (Assign.ofTrail [⟨(2, false), true⟩]) [0, 1, 2, 3] =
      some 0 := by
  decide

/-- Every variable assigned: no decision. -/
example : ((Activity.init 2).bump [1]).pick
    (Assign.ofTrail [⟨(0, true), true⟩, ⟨(1, true), false⟩]) [0, 1] = none := by
  decide

/-- Past the limit, activities and the increment are scaled down by `2 ^ 20`. -/
example : (Activity.bumpVar ⟨#[2 ^ 60, 5], 1⟩ 0).score = #[2 ^ 40, 0] ∧
    (Activity.bumpVar ⟨#[2 ^ 60, 5], 1⟩ 0).inc = 0 := by
  decide +kernel

-- Bumping a variable beyond the activity array does nothing: its activity stays `0`.
example : ((Activity.init 0).bumpVar 0).get 0 = 0 := by decide

-- Bumping a variable within the array adds the increment.
example : ((Activity.init 1).bumpVar 0).get 0 = 2 ^ 40 := by decide

/-- Activities `0, 5, 3, 0` for the variables `0` to `3`. -/
private abbrev act : Activity := ⟨#[0, 5, 3, 0], 1⟩

/-- The order with every variable, with room for four. -/
private abbrev order : VarOrder := (VarOrder.empty 4).addAll act [0, 1, 2, 3]

/-- Inserting records the positions: the heap and the position of each variable, plus one. -/
example : order.heap = #[1, 3, 2, 0] ∧ order.pos = #[4, 1, 3, 2] := by decide +kernel

/-- A variable already in the heap, or without room, is not inserted again. -/
example : (order.addAll act [1, 7]).heap.size = 4 := by decide +kernel

/-- Every variable occurs in the database. -/
private abbrev every : ℕ → Bool := fun _ => true

/-- Popping gives the most active variable. -/
example : (VarOrder.pop act ⟨#[]⟩ every 10 order).var = some 1 := by decide +kernel

/-- An assigned variable is skipped, and removed from the heap. -/
example :
    (VarOrder.pop act (Assign.ofTrail [⟨(1, true), true⟩]) every 10 order).var = some 2 ∧
    (VarOrder.pop act (Assign.ofTrail [⟨(1, true), true⟩]) every 10 order).order.pos =
      #[2, 0, 0, 1] := by
  decide +kernel

/-- A variable that no longer occurs in the database is skipped. -/
example : (VarOrder.pop act ⟨#[]⟩ (fun v => v != 1) 10 order).var = some 2 := by
  decide +kernel

/-- Ties are broken by variable: with equal activities, the greatest variable comes first. -/
example : (VarOrder.pop ⟨#[0, 0, 0, 0], 1⟩ ⟨#[]⟩ every 10
    ((VarOrder.empty 4).addAll ⟨#[0, 0, 0, 0], 1⟩ [0, 1, 2, 3])).var = some 3 := by
  decide +kernel

/-- Bumping moves a variable up: variable `3`, at activity `0`, bumped by `9`, comes out first. -/
example : (VarOrder.pop (VarOrder.bump ⟨#[0, 5, 3, 0], 9⟩ order [3]).1 ⟨#[]⟩ every 10
    (VarOrder.bump ⟨#[0, 5, 3, 0], 9⟩ order [3]).2).var = some 3 := by
  decide +kernel

/-- Bumping past the limit scales the activities down and rebuilds the heap: variable `1`, bumped
to `2 ^ 60`, comes first, and every variable stays in the heap. -/
example : (VarOrder.bump ⟨#[0, 2 ^ 60 - 1, 3, 0], 1⟩ order [1]).1.score = #[0, 2 ^ 40, 0, 0] ∧
    (VarOrder.pop (VarOrder.bump ⟨#[0, 2 ^ 60 - 1, 3, 0], 1⟩ order [1]).1 ⟨#[]⟩ every 10
      (VarOrder.bump ⟨#[0, 2 ^ 60 - 1, 3, 0], 1⟩ order [1]).2).var = some 1 ∧
    (VarOrder.bump ⟨#[0, 2 ^ 60 - 1, 3, 0], 1⟩ order [1]).2.heap.size = 4 := by
  decide +kernel

/-- Putting back the variables `0` and `1` after popping `1` inserts `1` only. -/
example : ((VarOrder.pop act ⟨#[]⟩ every 10 order).order.addAll act [0, 1]).heap.size = 4 := by
  decide +kernel

/-- Every variable assigned: nothing to pop, and the heap is emptied. -/
example : (VarOrder.pop act (Assign.ofTrail [⟨(0, true), true⟩, ⟨(1, true), true⟩,
    ⟨(2, true), true⟩, ⟨(3, true), true⟩]) every 10 order).var = none ∧
    (VarOrder.pop act (Assign.ofTrail [⟨(0, true), true⟩, ⟨(1, true), true⟩,
    ⟨(2, true), true⟩, ⟨(3, true), true⟩]) every 10 order).order.heap.size = 0 := by
  decide +kernel

/-- Unassigning a variable past the end of the assignment array leaves the array as it is: no
slot is allocated for it. -/
example : (Assign.unassign ⟨#[]⟩ [1000000]).vals.size = 0 := by decide

/-- Unassigning a variable within the array clears it and keeps the size. -/
example : (Assign.unassign ⟨#[2, 1]⟩ [1]).vals = #[2, 0] := by decide

section Luby

/-- The first terms, with base 2. -/
example : (List.range 15).map (luby 2) = [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8] := by
  decide

/-- The recursive description: the complete subsequence of length `2 ^ (k + 1) - 1` is two copies
of the one of length `2 ^ k - 1`, then `2 ^ k`; checked up to length 63. -/
private def lubyRef : ℕ → List ℕ
  | 0 => []
  | k + 1 => lubyRef k ++ lubyRef k ++ [2 ^ k]

example : (List.range 63).map (luby 2) = lubyRef 6 := by decide

/-- With base 3. -/
example : (List.range 7).map (luby 3) = [1, 1, 3, 1, 1, 3, 9] := by decide

end Luby

section Phase

/-- Fresh variables are decided negative. -/
example : (Phases.init 3).get 1 = false := by decide

/-- Undoing `x₁` (true) and the decision `¬x₂` saves both values; `x₀` keeps its phase. -/
example :
    let P := (Phases.init 3).save [⟨(1, true), false⟩, ⟨(2, false), true⟩]
    P.get 0 = false ∧ P.get 1 = true ∧ P.get 2 = false := by
  decide

/-- A later backjump overwrites a saved phase. -/
example :
    (((Phases.init 3).save [⟨(1, true), true⟩]).save [⟨(1, false), true⟩]).get 1 = false := by
  decide

/-- A phase saved once is kept until the variable is undone again. -/
example : (((Phases.init 3).save [⟨(1, true), true⟩]).save [⟨(2, true), true⟩]).get 1 = true := by
  decide

-- Saving a variable past the end of the array grows it: the single positive literal for
-- variable `1`, saved into the phases of one variable, reads back `true`.
example : ((Phases.init 1).save [⟨(1, true), false⟩]).get 1 = true := by decide

end Phase

section Minimize

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Algorithms.WordRAM.ClauseCode

/-- The five clauses of the formula, and the learned clause as the sixth. -/
private abbrev fx : CNF ℕ :=
  [[(0, true)], [(0, false), (1, true)], [(2, false), (3, true)], [(3, false), (4, true)],
    [(2, false), (1, false), (5, true)], [(6, false), (4, false), (5, false), (2, false)]]

/-- The array trail, oldest first (`0`, `1` at the root; decision `2`, implied `3`, `4`, `5`;
newest decision `6` at position `6`), with variable positions `vpos`. -/
private def tr : ATrail :=
  (((((((ATrail.empty.push (litCode (0, true)) 2).push (litCode (1, true)) 3).push
    (litCode (2, true)) 0).push (litCode (3, true)) 4).push (litCode (4, true)) 5).push
    (litCode (5, true)) 6).push (litCode (6, true)) 0)

private def vpos : Array ℕ := #[0, 1, 2, 3, 4, 5, 6]

/-- The learned clause `¬d ∨ ¬c ∨ ¬e ∨ ¬a`. -/
private abbrev C : Clause ℕ := [(6, false), (4, false), (5, false), (2, false)]

/-- The minimized clause and the hints of its RUP step, via `ATrail.reasonAt`, `redundant`, and
`ATrail.derivedHintsBelow` as `Learned.minimize` computes them at `p = 6`. -/
private def minimized (recursive : Bool) : Clause ℕ × List ℕ :=
  let inCArr := (⟨Array.replicate 7 0⟩ : Assign).markLits C
  let r0 := tr.firstDecGo 0 6
  let deep : ℕ → Bool :=
    if recursive then fun _ => true
    else fun v =>
      let i := vpos.getD v 0
      i < r0 && tr.lits.getD i 0 / 2 == v
  let r := redundant (LRATLog.init fx) (tr.reasonAt vpos 6) inCArr.assigned deep (tr.size + 1)
    (6, false) C ⟨Array.replicate 7 0⟩
  ((6, false) :: C.filter fun y => !(y == (6, false)) && !r.memo.holds (y.1, true),
    tr.derivedHintsBelow 6 r.memo ++ [6])

/-- Basic minimization removes `¬e` and keeps `¬c`; the hints replay the root chain and `e`. -/
example : minimized false = ([(6, false), (4, false), (2, false)], [1, 2, 5, 6]) := by
  decide +kernel

/-- Recursive minimization removes `¬c` and `¬e`, through `b`. -/
example : minimized true = ([(6, false), (2, false)], [1, 2, 3, 4, 5, 6]) := by decide +kernel

/-- Both RUP steps are accepted. -/
example : ∀ recursive : Bool, propagateHints fx.lratDB
    ((minimized recursive).1.map Std.Internal.Sat.Literal.negate)
    (minimized recursive).2 = true := by
  decide +kernel

end Minimize

end CslibFrontierTests.Algorithms.Lean.CDCL.VSIDS
