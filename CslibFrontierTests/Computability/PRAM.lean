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

import CslibFrontier.Computability.PRAM.BlockOr
import CslibFrontier.Computability.PRAM.OrReduction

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

-- The two stores conflict on CREW. The minimum rule charges exactly the two
-- active lanes, even with three additional idle processors.
example :
    let memory : Memory 1 2 := fun _ => ⟨0, by decide⟩
    let stage : Stage 2 := ⟨fun i => .store (.literal 0) (.literal (2 - i.val))⟩
    let padded := Stage.prefix 5 stage.lane
    (padded.run .crew memory).isNone ∧
      (padded.run .minCrcw memory).map (fun r => ((r.memory 0).val, r.usage)) =
        some (1, ⟨4, 7, 5⟩) := by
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

private def offsetFlags : Memory 6 4 := fun i =>
  if i.val = 0 then ⟨9, by decide⟩ else if i.val = 4 then ⟨1, by decide⟩
  else if i.val = 5 then ⟨8, by decide⟩ else ⟨0, by decide⟩

-- Two lanes reduce four flags. Nonzero guards flank the block.
example (rule : WriteRule) :
    let flags : Block (2 ^ 2) 6 := ⟨1, by decide⟩
    (orReduce 2 flags : Program 2).FramedSpec rule offsetFlags (Set.range flags.cell)
      ⟨16, 23, 12⟩ (fun m => (m 1).val = 1 ∧ (m 0).val = 9 ∧ (m 5).val = 8) := by
  intro flags
  have bits : ∀ i, (offsetFlags (flags.cell i)).val ≤ 1 := by decide
  obtain ⟨r, run, frame, cost, _, one⟩ :=
    orReduce_spec flags offsetFlags (by decide : 2 ^ 2 / 2 ≤ 2) (by decide) bits rule
  have outside (i : Fin 6) (h : i.val < 1 ∨ 5 ≤ i.val) : r.memory i = offsetFlags i := by
    apply frame
    rw [Set.mem_compl_iff, flags.mem_range_cell]
    change ¬(1 ≤ i.val ∧ i.val < 5)
    omega
  exact ⟨r, run, frame, cost, one.mpr ⟨3, rfl⟩,
    congrArg Subtype.val (outside 0 (by decide)), congrArg Subtype.val (outside 5 (by decide))⟩

private def overlapFlags : Memory 9 3 :=
  fun i => if i.val = 0 then ⟨6, by decide⟩ else if i.val = 3 then ⟨1, by decide⟩
    else if i.val = 8 then ⟨5, by decide⟩ else ⟨0, by decide⟩

-- Copying right by one would overwrite the only set bit under sequential reads.
example (rule : WriteRule) :
    let source : Block 3 9 := ⟨1, by decide⟩
    let scratch : Block (2 ^ 2) 9 := ⟨2, by decide⟩
    (blockOr source scratch : Program 5).FramedSpec rule overlapFlags
      (Set.range scratch.cell) ⟨21, 48, 17⟩
      (fun m => (m 2).val = 1 ∧ (m 0).val = 6 ∧ (m 8).val = 5) := by
  intro source scratch
  have bits : ∀ i, (overlapFlags (source.cell i)).val ≤ 1 := by decide
  obtain ⟨r, run, frame, cost, _, one, _⟩ :=
    blockOr_spec source scratch (by decide : 2 ^ 2 ≤ 5) (by decide) overlapFlags
      (by decide) (by decide) bits rule
  refine ⟨r, run, frame, cost, one.mpr ⟨2, rfl⟩, ?_, ?_⟩
  · exact congrArg Subtype.val (frame (x := 0)
      (by rw [Set.mem_compl_iff, scratch.mem_range_cell]; decide))
  · exact congrArg Subtype.val (frame (x := 8)
      (by rw [Set.mem_compl_iff, scratch.mem_range_cell]; decide))

-- An empty source at the end of memory requires no source address, even at zero word width.
example (rule : WriteRule) :
    let source : Block 0 3 := ⟨3, by decide⟩
    let scratch : Block (2 ^ 0) 3 := ⟨0, by decide⟩
    let zero : Memory 3 0 := fun _ => ⟨0, by decide⟩
    (blockOr source scratch : Program 1).FramedSpec rule zero
      (Set.range scratch.cell) ⟨5, 12, 5⟩ (fun m => (m 0).val = 0) := by
  intro source scratch zero
  refine (blockOr_spec source scratch (by decide) (by decide) zero
    (fun i => Fin.elim0 i) (by decide) (fun i => Fin.elim0 i) rule).map ?_
  exact fun {_} h => h.2.2.mpr (fun i => Fin.elim0 i)

-- The singleton program makes no read or write. Address 4 cannot fit in two bits.
example (rule : WriteRule) (mem : Memory 5 2) (bit : (mem 4).val ≤ 1) :
    let block : Block (2 ^ 0) 5 := ⟨4, by decide⟩
    (orReduce 0 block : Program 0).FramedSpec rule mem (Set.range block.cell)
      ⟨0, 0, 5⟩ (fun m => (m 4).val ≤ 1) := by
  intro block
  refine (orReduce_spec block mem (by decide) (by decide) ?_ rule).map (fun {_} h => h.1)
  intro i
  rw [Fin.fin_one_eq_zero i]
  exact bit

-- One lane suffices for two flags in the addressable part of a larger memory.
example :
    let block : Block (2 ^ 1) 5 := ⟨2, by decide⟩
    let mem : Memory 5 2 := fun i => ⟨if i.val = 3 then 1 else 0, by split <;> decide⟩
    (orReduce 1 block : Program 1).FramedSpec .crew mem (Set.range block.cell)
      ⟨8, 8, 8⟩ (fun m => (m 2).val = 1) := by
  intro block mem
  have bits (i : Fin (2 ^ 1)) : (mem (block.cell i)).val ≤ 1 := by
    unfold mem
    split
    · exact le_rfl
    · exact Nat.zero_le _
  refine (orReduce_spec block mem (by decide) (by decide) bits .crew).map ?_
  exact fun {_} h => h.2.mpr ⟨1, rfl⟩
