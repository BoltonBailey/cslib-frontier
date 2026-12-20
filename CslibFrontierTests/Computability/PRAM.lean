/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)


-- The kernel tests reduce `Expr.eval`, `Lane.eval`, `Stage.run`, `Program.run`,
-- `scatter`, `ofCREWStage` and `ofCREWSchedule` through their unexposed bodies.
import all CslibFrontier.Computability.PRAM.Instructions
import all CslibFrontier.Computability.PRAM.Stage
import all CslibFrontier.Computability.PRAM.SharedMemory
import all CslibFrontier.Computability.PRAM.Scatter
import all CslibFrontier.Computability.PRAM.CREWStage

/-! Executable checks of snapshot reads, arbitration, control and word boundaries. -/

-- These executable examples and their fixtures are local to the test module.
set_option linter.privateModule false

open Cslib.PRAM
open Cslib.Circuits.Boolean.ParallelMSF

private def cells (x y : ℕ) : Memory 2 4 :=
  fun a => ⟨(if a = 0 then x else y) % 16, Nat.mod_lt _ (by decide)⟩

-- Both the destination and the payload of the second lane alias a cell being written.
example :
    ((scatter (P := 2) id id).run .crew (cells 1 0)).map (fun r =>
      ((r.memory 0).val, (r.memory 1).val, r.usage)) = some (0, 1, ⟨6, 11, 6⟩) := by
  decide +kernel

-- The old word 1 is smaller than either submission. Even equal writes conflict in CREW.
example :
    let stage : Stage 2 := ⟨fun p => .store (.literal 0) (.literal (7 - p.val))⟩
    ((stage.run .minCrcw (cells 1 0)).map fun r => (r.memory 0).val) = some 6 ∧
      (stage.run .crew (cells 1 0)).isNone ∧
      ((scatter (P := 2) id id).run .crew (cells 0 0)).isNone := by
  decide +kernel

-- Overflow in an intermediate, an invalid load and an invalid store are all faults.
-- An unselected expression cannot fault.
example :
    let m := cells 15 2
    let bad := Expr.bin .add (.readAt (0 : Fin 2)) (.literal 1)
    ((Expr.bin .sub bad (.literal 1)).eval m).isNone ∧
      ((Expr.load (.literal 2)).eval m).isNone ∧
      ((Lane.store (.literal 2) (.literal 0)).eval m).isNone ∧
      (((Expr.select (.literal 0) bad (.literal 3)).eval m).map fun r => r.value.val) =
        some 3 := by
  decide +kernel

-- Only the first lane submits. Both lanes pay for the local test and the controller
-- pays once for its own branch. Two active lanes here would collide.
example :
    let stage : Stage 2 := ⟨fun p =>
      .branch (.readAt p) (.store (.literal 0) (.literal 7)) .idle⟩
    let prog := Program.branch (.readAt (0 : Fin 2)) (.stage stage) .skip
    ((prog.run .crew (cells 1 0)).map fun r => ((r.memory 0).val, r.usage)) =
        some (7, ⟨10, 13, 5⟩) ∧
      (prog.run .crew (cells 1 1)).isNone ∧
      (prog.run .crew (cells 0 1)).map Result.usage = some ⟨3, 3, 3⟩ := by
  decide +kernel

-- A barrier costs one step even when no processor participates.
example :
    let empty : Stage 0 := ⟨Fin.elim0⟩
    (empty.run .crew (cells 0 0)).map Result.usage = some ⟨1, 1, 2⟩ := by
  decide +kernel

-- Existing indirect reads use zero on an invalid pointer. A one-cell address space
-- permits zero-bit words, even for an operation that selects between two sources.
example :
    let select : CREWStage 1 1 :=
      ⟨fun _ => true, id, fun _ => .condSelect 0 0 false 0 0, fun _ _ _ _ eq => eq⟩
    let zero : Memory 1 0 := fun _ => ⟨0, by decide⟩
    (((ofCREWSchedule (pointerJumpSchedule 2 1)).run .crew (cells 3 0)).map fun r =>
      ((r.memory 0).val, (r.memory 1).val)) = some (0, 3) ∧
      ((ofCREWStage select).run .crew zero).isSome := by
  decide +kernel

private def oneWord (n : ℕ) : Memory 1 4 := fun _ => ⟨n % 16, Nat.mod_lt n (by decide)⟩

private def decrementProgram (n : ℕ) : Program 1 :=
  .whileWithin n (.load (.literal 0))
    (.stage ⟨fun _ => .store (.literal 0) (.bin .sub (.load (.literal 0)) (.literal 1))⟩)

-- Three body executions, plus four charged flag reads and controller branches.
example :
    (((decrementProgram 3).run .crew (oneWord 3)).map fun result =>
      ((result.memory 0).val, result.usage)) = some (0, ⟨33, 33, 4⟩) ∧
      ((decrementProgram 2).run .crew (oneWord 3)).isNone := by
  decide +kernel
