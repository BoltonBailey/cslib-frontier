/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- module: exempt (executable #guard interpreter checks)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Readback

set_option linter.hashCommand false
/-! ## WordRAMExactTriangleChunks -/

section WordRAMExactTriangleChunksSection

/-! # Native ET chunk-boundary and parameter clients -/

namespace CslibFrontierTests.WordRAMExactTriangleChunks

open Cslib.WordRAM

namespace Chunk

open Cslib.Algorithms.WordRAM.ExactTriangle.Chunks

private def boot : Code .standard 14 := ram[
  one ← #1; addr ← #1; queries ← *addr; addr ← addr + one; dst ← *addr;
  addr ← addr + one; total ← *addr; addr ← addr + one; capacity ← *addr;
  addr ← addr + one; residue ← *addr ]

private def input (n cap rho : ℕ) : List ℕ :=
  [6, 6 + 2 * n, n, cap, rho] ++ List.range (2 * n) ++ List.replicate (3 * n + 3) 88 ++ [99]

private def code : Code .standard 14 := .seq boot program

private def observe (w n cap rho : ℕ) : Option (List (ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  (code.eval w (n + 1) (.init (input n cap rho))).map fun yn =>
    ((List.range (yn.1.regs count)).map (fun k =>
      (yn.1.mem (6 + 2 * n + 3 * k), yn.1.mem (6 + 2 * n + 3 * k + 1),
        yn.1.mem (6 + 2 * n + 3 * k + 2))),
      yn.1.mem (6 + 5 * n + 3), yn.1.mem 6)

example : observe 8 5 2 7 = some ([(7, 6, 2), (7, 10, 2), (7, 14, 1)], 99, 0) := by decide

example : observe 8 4 2 7 = some ([(7, 6, 2), (7, 10, 2)], 99, 0) := by decide

example : observe 8 2 1 3 = some ([(3, 6, 1), (3, 8, 1)], 99, 0) := by decide

example : observe 8 0 3 7 = some ([], 99, 88) := by decide

/-- Insufficient address width faults in the real descriptor writer. -/
example : observe 4 5 2 7 = none := by decide

private def raw : List ℕ := input 5 2 7

/-- The complete descriptor theorem is instantiated at a shortened last chunk and connected
to the initialized compiled execution. The source pair words and outside sentinel are retained. -/
example : ∃ y t, t ≤ 104 ∧
    Runs 8 (code.program count) (State.init raw) ⟨code.size, y⟩ (t - 1) ∧
    Executes 8 (code.program count) (State.init raw) 3 t ∧
    y.mem 22 = 7 ∧ y.mem 23 = 14 ∧ y.mem 24 = 1 ∧ y.mem 6 = 0 ∧ y.mem 34 = 99 := by
  obtain ⟨b, hb, hregs, hmem⟩ : ∃ b,
      ExecWithin 8 boot (.init raw) b 11 ∧
        (b.regs queries = 6 ∧ b.regs dst = 16 ∧ b.regs total = 5 ∧
          b.regs capacity = 2 ∧ b.regs residue = 7) ∧
        b.mem = (Data.init raw : Data 14).mem := by
    refine ⟨?b, ?run, ?args, ?memory⟩
    case run => ram_eval [boot, raw, input, Data.init, Fits]
    case args => decide
    case memory => rfl
  obtain ⟨hq, hd, hn, hc, hrho⟩ := hregs
  obtain ⟨y, hy, hycount, -, hcells, hframe⟩ := exec (w := 8) b
    (by rw [hc]; decide) (by rw [hd, hn]; decide) (by rw [hq, hn]; decide)
  have hcount : y.regs count = 3 := by simpa [hn, hc, Nat.ceilDiv_eq_add_pred_div] using hycount
  have hlast := hcells 2 (by rw [hcount]; decide)
  obtain ⟨t, ht, he⟩ := hb.seq hy
  have hr := he.runs (pc := 0) (p := code.program count)
    (Program.Contains.self _).append_left
  have ht' : t ≤ 103 := by simpa only [hn] using ht
  refine ⟨y, t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [code, State.init, Nat.zero_add, Nat.add_sub_cancel] using hr
  · simpa only [code, State.init, hcount] using he.executes count
  · simpa [hd, hrho] using hlast.1
  · simpa [hd, hq, hc] using hlast.2.1
  · simpa [hd, hn, hc] using hlast.2.2
  · exact (hframe 6 (by rw [hd, hcount]; decide)).trans (congrFun hmem 6)
  · exact (hframe 34 (by rw [hd, hcount]; decide)).trans (congrFun hmem 34)

end Chunk

namespace Catalogue

open Cslib.Algorithms.WordRAM.ExactTriangle.ChunkCatalogue

private def boot : Code .standard 32 := ram[
  one ← #1; addr ← #1; counts ← *addr; addr ← addr + one; queries ← *addr;
  addr ← addr + one; size ← *addr; addr ← addr + one; modulus ← *addr;
  addr ← addr + one; dst ← *addr; addr ← addr + one; capacity ← *addr ]

private def input : List ℕ :=
  [7, 10, 2, 3, 35, 2] ++ [0, 3, 4] ++ List.range 24 ++ [99] ++
    List.replicate 12 88 ++ [77]

private def code : Code .standard 32 := .seq boot program

private def observe : Option (List (ℕ × ℕ × ℕ) × List ℕ) :=
  (code.eval 8 8 (.init input)).map fun yn =>
    ((List.range (yn.1.regs written)).map (fun k =>
      (yn.1.mem (35 + 3 * k), yn.1.mem (35 + 3 * k + 1), yn.1.mem (35 + 3 * k + 2))),
      [yn.1.regs heap, yn.1.mem 7, yn.1.mem 8, yn.1.mem 9, yn.1.mem 10,
        yn.1.mem 34, yn.1.mem 47])

/-- Empty classes consume no descriptor slots; the odd class has a shortened last chunk.
The count table, query words and both outside sentinels survive. -/
example : observe = some
    ([(1, 18, 2), (1, 22, 1), (2, 26, 2), (2, 30, 2)], [47, 0, 3, 4, 0, 99, 77]) := by
  decide

private def classSize (r : ℕ) : ℕ := if r = 1 then 3 else if r = 2 then 4 else 0

/-- The same four actual descriptors follow from the general theorem and an initialized
compiled run, with all count, separation and width premises discharged. -/
example : ∃ y t, t ≤ 287 ∧
    Runs 8 (code.program written) (State.init input) ⟨code.size, y⟩ (t - 1) ∧
    Executes 8 (code.program written) (State.init input) 4 t ∧
    y.mem 35 = 1 ∧ y.mem 39 = 22 ∧ y.mem 40 = 1 ∧ y.mem 45 = 30 ∧
    y.mem 47 = 77 ∧ y.mem 10 = 0 := by
  obtain ⟨b, hb, hregs, hmem⟩ : ∃ b,
      ExecWithin 8 boot (.init input) b 13 ∧
        (b.regs counts = 7 ∧ b.regs queries = 10 ∧ b.regs size = 2 ∧
          b.regs modulus = 3 ∧ b.regs dst = 35 ∧ b.regs capacity = 2) ∧
        b.mem = (Data.init input : Data 32).mem := by
    refine ⟨?b, ?run, ?args, ?memory⟩
    case run => ram_eval [boot, input, Data.init, Fits]
    case args => decide
    case memory => rfl
  obtain ⟨hcount, hq, hn, hp, hd, hcap⟩ := hregs
  obtain ⟨y, hy, hycount, hyheap, -, hcells, hframe⟩ := exec (w := 8) b classSize
    (by
      intro r hr
      rw [hp] at hr
      rw [hcount, hmem]
      interval_cases r <;> decide)
    (by
      intro r hr
      rw [hp] at hr
      rw [hn]
      interval_cases r <;> decide)
    (by rw [hcap]; decide) (by rw [hcount, hp, hd]; decide)
    (by rw [hq, hp, hn, hd]; decide)
    (by rw [hd, hp, hn, hcount, hq]; decide)
  have hwritten : y.regs written = 4 := by
    simpa [hcap, hp, before, classSize, Finset.sum_range_succ,
      Nat.ceilDiv_eq_add_pred_div] using hycount
  have first := hcells 1 (by rw [hp]; decide) 0 (by rw [hcap]; decide)
  have second := hcells 1 (by rw [hp]; decide) 1 (by rw [hcap]; decide)
  have last := hcells 2 (by rw [hp]; decide) 1 (by rw [hcap]; decide)
  obtain ⟨t, ht, he⟩ := hb.seq hy
  have hr := he.runs (pc := 0) (p := code.program written)
    (Program.Contains.self _).append_left
  have ht' : t ≤ 286 := by simpa only [hp, hn] using ht
  refine ⟨y, t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [code, State.init, Nat.zero_add, Nat.add_sub_cancel] using hr
  · simpa only [code, State.init, hwritten] using he.executes written
  · simpa [hd, hcap, before, classSize, Finset.sum_range_succ,
      Nat.ceilDiv_eq_add_pred_div] using first.1
  · simpa [hd, hq, hn, hcap, before, classSize, Finset.sum_range_succ,
      Nat.ceilDiv_eq_add_pred_div] using second.2.1
  · simpa [hd, hcap, before, classSize, Finset.sum_range_succ,
      Nat.ceilDiv_eq_add_pred_div] using second.2.2
  · simpa [hd, hq, hn, hcap, before, classSize, Finset.sum_range_succ,
      Nat.ceilDiv_eq_add_pred_div] using last.2.1
  · exact (hframe 47 (by rw [hd, hwritten]; decide)).trans (congrFun hmem 47)
  · exact (hframe 10 (by rw [hd, hwritten]; decide)).trans (congrFun hmem 10)

end Catalogue

namespace Params

open Cslib.Algorithms.WordRAM.ExactTriangle.Parameters
open Cslib.Algorithms.ExactTriangle

private def boot : Code .standard 15 := ram[
  one ← #1; arg ← #1; size ← *arg; arg ← arg + one; dimension ← *arg;
  arg ← arg + one; divisor ← *arg ]

private def code : Code .standard 15 := .seq boot program

private def observe (w n D g : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  (code.eval w (n * n + D + 2) (.init [n, D, g])).map fun yn =>
    (yn.1.regs middleRoot, yn.1.regs capacity, yn.1.regs pieceLength, yn.1.regs pieces)

example : observe 10 3 4 1 = some (2, 4, 2, 2) := by decide

example : observe 10 3 4 3 = some (2, 4, 1, 3) := by decide

example : observe 10 0 0 0 = some (0, 0, 0, 0) := by decide

example : observe 2 3 4 1 = none := by decide

private theorem parameters_values :
    sOf 4 = 2 ∧ queryCap 3 4 = 4 ∧ pieceSize 4 1 = 2 ∧ numPieces 3 4 1 = 2 := by
  have h4 : Nat.sqrt 4 = 2 := by
    have hlow : 2 ≤ Nat.sqrt 4 := Nat.le_sqrt.mpr (by decide)
    have hhigh : Nat.sqrt 4 < 3 := Nat.sqrt_lt.mpr (by decide)
    omega
  have h20 : Nat.sqrt 20 = 4 := by
    have hlow : 4 ≤ Nat.sqrt 20 := Nat.le_sqrt.mpr (by decide)
    have hhigh : Nat.sqrt 20 < 5 := Nat.sqrt_lt.mpr (by decide)
    omega
  simp only [sOf, queryCap, pieceSize, numPieces, Nat.ceilDiv_eq_add_pred_div]
  norm_num [h4, h20]

/-- The exported sufficient fits are satisfied, and all four computed parameters come from the
same initialized compiled run; parameter computation preserves every input cell. -/
example : ∃ y t, t ≤ 65 ∧
    Runs 10 (code.program pieces) (State.init [3, 4, 1]) ⟨code.size, y⟩ (t - 1) ∧
    Executes 10 (code.program pieces) (State.init [3, 4, 1]) 2 t ∧
    y.regs middleRoot = 2 ∧ y.regs capacity = 4 ∧ y.regs pieceLength = 2 ∧
    y.regs pieces = 2 ∧ y.mem = (Data.init [3, 4, 1] : Data 15).mem := by
  obtain ⟨b, hb, hregs, hmem⟩ : ∃ b,
      ExecWithin 10 boot (.init [3, 4, 1]) b 7 ∧
        (b.regs size = 3 ∧ b.regs dimension = 4 ∧ b.regs divisor = 1) ∧
        b.mem = (Data.init [3, 4, 1] : Data 15).mem := by
    refine ⟨?b, ?run, ?args, ?memory⟩
    case run => ram_eval [boot, Data.init, Fits]
    case args => decide
    case memory => rfl
  obtain ⟨hn, hD, hg⟩ := hregs
  obtain ⟨hS, hQ, hPiece, hPieces⟩ := parameters_values
  obtain ⟨y, hy, hs, hq, hB, hH, -, -, -, hym⟩ := exec (w := 10) b
    (by rw [hD]; decide) (by rw [hn]; decide)
    (by rw [hD, hg, hS]; decide) (by rw [hn, hD, hg, hPiece]; decide)
  have hyH : y.regs pieces = 2 := by
    simpa only [hn, hD, hg, hPieces] using hH
  obtain ⟨t, ht, he⟩ := hb.seq hy
  have hr := he.runs (pc := 0) (p := code.program pieces)
    (Program.Contains.self _).append_left
  have ht' : t ≤ 64 := by simpa only [hn, hD, hS, hQ] using ht
  refine ⟨y, t + 1, by omega, ?_, ?_, ?_, ?_, ?_, hyH, hym.trans hmem⟩
  · simpa only [code, State.init, Nat.zero_add, Nat.add_sub_cancel] using hr
  · simpa only [code, State.init, hyH] using he.executes pieces
  · simpa only [hD, hS] using hs
  · simpa only [hn, hD, hQ] using hq
  · simpa only [hD, hg, hPiece] using hB

end Params

end CslibFrontierTests.WordRAMExactTriangleChunks

end WordRAMExactTriangleChunksSection

/-! ## WordRAMExactTriangleInstance -/

section WordRAMExactTriangleInstanceSection

/-! # Native ET instance-pair records and matrix padding -/

namespace CslibFrontierTests.WordRAMExactTriangleInstance

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle.InstancePair

private def leftValues : List ℕ := [0, 1, 1, 0]
private def rightValues : List ℕ := [0, 0, 1, 1]

private def initial : Data 32 where
  regs i := match i.val with
    | 17 => 5 | 18 => 9 | 19 => 30 | 20 => 2 | 21 => 5 | 22 => 2
    | 23 => 0 | 24 => 2 | 25 => 1 | 26 => 13 | 27 => 3 | 28 => 1 | _ => 0
  mem j := if 5 ≤ j ∧ j < 9 then leftValues.getD (j - 5) 0
    else if 9 ≤ j ∧ j < 13 then rightValues.getD (j - 9) 0
    else if j = 29 then 99 else if j = 56 then 77 else if j = 13 then 41 else 88

/-- The native pair writer overwrites nonzero output garbage, writes both computed matrix
pointers, pads the fifth middle coordinate with zero, and preserves query/source sentinels. -/
example : (program.eval 8 10 initial).map (fun (y, _) =>
    ((List.range 6).map (fun i => y.mem (30 + i)),
      (List.range 10).map (fun i => y.mem (36 + i)),
      (List.range 10).map (fun i => y.mem (46 + i)), [y.mem 13, y.mem 29, y.mem 56])) =
    some ([1, 1, 13, 3, 36, 46], [0, 1, 1, 0, 0, 1, 0, 0, 1, 0],
      [1, 0, 0, 1, 1, 0, 0, 1, 0, 0], [41, 99, 77]) := by decide +kernel

/-- Fully admitted general execution produces the real record and both concrete matrix
corners/padded positions in the same memory witness. -/
example : ∃ y, ExecWithin 8 program initial y 438 ∧
    y.mem 30 = 1 ∧ y.mem 32 = 13 ∧ y.mem 34 = 36 ∧ y.mem 35 = 46 ∧
    y.mem 37 = 1 ∧ y.mem 40 = 0 ∧ y.mem 46 = 1 ∧ y.mem 55 = 0 ∧
    y.mem 13 = 41 ∧ y.mem 29 = 99 ∧ y.mem 56 = 77 := by
  have hleft : ∀ i : Fin 4,
      initial.mem (5 + i.val) = leftValues.getD i.val 0 := by decide
  have hright : ∀ i : Fin 4,
      initial.mem (9 + i.val) = rightValues.getD i.val 0 := by decide
  obtain ⟨y, hy, hrecord, hL, hR, hf⟩ := exec (w := 8) initial
    (fun i => leftValues.getD i 0) (fun i => rightValues.getD i 0)
    (by decide) (by decide)
    (by
      intro i hi
      have hv : ∀ j : Fin 4, leftValues.getD j.val 0 < 2 := by decide
      exact hv ⟨i, hi⟩)
    (by
      intro i hi
      have hv : ∀ j : Fin 4, rightValues.getD j.val 0 < 2 := by decide
      exact hv ⟨i, hi⟩)
    (by intro i hi; exact hleft ⟨i, hi⟩)
    (by intro i hi; exact hright ⟨i, hi⟩)
    (by decide) (by decide) (by decide)
  have hr0 := hrecord 0
  have hr2 := hrecord 2
  have hr4 := hrecord 4
  have hr5 := hrecord 5
  have hl1 := hL ⟨1, by decide⟩
  have hl4 := hL ⟨4, by decide⟩
  have hb0 := hR ⟨0, by decide⟩
  have hb9 := hR ⟨9, by decide⟩
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hr0
  · exact hr2
  · exact hr4
  · exact hr5
  · exact hl1
  · exact hl4
  · exact hb0
  · exact hb9
  · exact (hf 13 (by decide)).trans (by decide)
  · exact (hf 29 (by decide)).trans (by decide)
  · exact (hf 56 (by decide)).trans (by decide)

end CslibFrontierTests.WordRAMExactTriangleInstance

namespace CslibFrontierTests.WordRAMExactTriangleInstances

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle
open Cslib.Algorithms.WordRAM.ExactTriangle.Instances

private def input : List ℕ := [1, 1, 1, 2] ++ ([-1, 0, 1] : List ℤ).map Signed.encode

attribute [local irreducible] Cslib.Program.Code.eval in
example : (program.eval 10 4 (.init input)).map (fun (y, _) =>
    ([y.regs output, y.regs produced, y.regs heap],
      (List.range 8).map (fun i => y.mem (20 + i)), [y.mem 5, y.mem 17, y.mem 28])) =
    some ([20, 1, 28], [1, 0, 15, 1, 26, 27, 1, 1], [3, 1, 0]) := by decide +kernel

attribute [local irreducible] Cslib.Program.Code.eval in
example : (program.eval 10 4 (.init [0, 1, 0, 2])).map (fun (y, _) =>
    [y.regs output, y.regs produced, y.regs heap,
      y.mem 0, y.mem 1, y.mem 2, y.mem 3, y.mem 4]) =
    some [7, 0, 7, 4, 0, 1, 0, 2] := by decide +kernel

/-- The real input words fit, but the output addresses require more than four bits. -/
example : InputFits 4 input ∧ program.eval 4 4 (.init input) = none := by decide +kernel

/-- The complete public initialized theorem is inhabited for signed weights. Both the actual
prefix/halt and concrete allocation/input readback use the same returned state. -/
example : ∃ y t, t ≤ 431 ∧
    Runs (PreparationInput.width 1 1 1 2 1) PreparationInput.flatProgram
      (State.init input) ⟨program.size, y⟩ (t - 1) ∧
    Executes (PreparationInput.width 1 1 1 2 1) PreparationInput.flatProgram
      (State.init input) 20 t ∧
    y.regs produced = 1 ∧ y.regs heap = 28 ∧ y.mem 5 = 3 ∧ y.mem 28 = 0 := by
  let values : List ℤ := [-1, 0, 1]
  obtain ⟨y, t, ht, hr, he, hout, -, -⟩ := PreparationInput.runs_input
    (n := 1) (D := 1) (g := 1) (p := 2) (A := 1) values
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro z hz; simp only [values, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> decide) le_rfl
  let C := fun rho => Nat.count (fun q => (values.getD q 0 % (2 : ℤ)).toNat = rho) 1
  have hK : ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 = 1 := by
    decide
  have hH : Cslib.Algorithms.ExactTriangle.numPieces 1 1 1 = 1 := by decide
  have hcost : Instances.timeBound 1 1 2 1 1 = 431 := by decide
  change t ≤ Instances.timeBound 1 1 2
    (ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2)
    (Cslib.Algorithms.ExactTriangle.numPieces 1 1 1) at ht
  rw [hK, hH, hcost] at ht
  obtain ⟨-, -, -, hout, hcount, hheap, -, -, -, -, -, hframe⟩ := hout
  change y.regs output = 17 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 at hout
  change y.regs produced = ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 *
      Cslib.Algorithms.ExactTriangle.numPieces 1 1 1 at hcount
  change y.regs heap = 17 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 +
      ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 *
        Cslib.Algorithms.ExactTriangle.numPieces 1 1 1 * 8 at hheap
  have ho : y.regs output = 20 := by simpa only [hK, Nat.reduceAdd, Nat.reduceMul] using hout
  have hc : y.regs produced = 1 := by
    simpa only [hK, hH, Nat.reduceMul] using hcount
  have hh : y.regs heap = 28 := by
    simpa only [hK, hH, Nat.reduceAdd, Nat.reduceMul] using hheap
  refine ⟨y, t, ht, hr, ?_, hc, hh, ?_, ?_⟩
  · simpa only [ho, input, values, PreparationInput.input] using he
  · exact hframe 5 (Or.inl (by decide))
  · apply hframe 28
    apply Or.inr
    change 17 + 3 * ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 +
      ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 1 1) 2 *
        Cslib.Algorithms.ExactTriangle.numPieces 1 1 1 * 8 ≤ 28
    rw [hK, hH]

private def sourceValues : List ℤ := List.replicate 768 0

private theorem sourceValues_length : sourceValues.length = 3 * (16 * 16) := List.length_replicate

private theorem sourceValues_bound : ∀ z ∈ sourceValues, z.natAbs ≤ 0 := fun _ hz => by
  simp [(List.mem_replicate.mp hz).2]

private theorem sourceValues_residue (q : ℕ) : (sourceValues.getD q 0 % (3 : ℤ)).toNat = 0 := by
  change ((List.replicate 768 (0 : ℤ))[q]?.getD 0 % (3 : ℤ)).toNat = 0
  rw [List.getElem?_getD_replicate_default_eq]
  rfl

attribute [local irreducible] sourceValues in
/-- A source-admissible `n=D=16`, `p=3` instance checks the quantitative theorem, actual first
record, active adjacency cells, padded cells and complete allocation end. No execution premise
is supplied, and no interpreter reduction over the large composed run is needed. -/
example : ∃ y t, t ≤ 2826240 ∧
    Runs (PreparationInput.width 16 16 1 3 0) PreparationInput.flatProgram
      (State.init (PreparationInput.input 16 16 1 3 sourceValues)) ⟨program.size, y⟩ (t - 1) ∧
    Executes (PreparationInput.width 16 16 1 3 0) PreparationInput.flatProgram
      (State.init (PreparationInput.input 16 16 1 3 sourceValues)) 3092 t ∧
    y.regs produced = 16 ∧ y.regs heap = 11380 ∧
    y.mem 3094 = 1544 ∧ y.mem 3095 = 64 ∧
    y.mem 3098 = 1 ∧ y.mem 3110 = 0 ∧ y.mem 3354 = 1 ∧ y.mem 3546 = 0 := by
  have hprime : 3 ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow 16 :=
    Cslib.ForMathlib.Nat.mem_sqrtPrimeWindow_iff_sq.mpr
      ⟨by decide, by decide, by decide⟩
  obtain ⟨y, t, ht, hr, he, hout, -, -⟩ := PreparationBounds.runs_input
    (n := 16) (D := 16) (g := 1) (p := 3) (A := 0) sourceValues
    sourceValues_length
    (by decide) (by decide) (by decide) hprime
    sourceValues_bound le_rfl
  have hR := sourceValues_residue
  let C := fun rho => Nat.count (fun q => (sourceValues.getD q 0 % (3 : ℤ)).toNat = rho) 256
  have hc0 : C 0 = 256 := Nat.count_of_forall fun q _ => hR q
  have hc1 : C 1 = 0 := Nat.count_of_forall_not fun q _ => by rw [hR]; decide
  have hc2 : C 2 = 0 := Nat.count_of_forall_not fun q _ => by rw [hR]; decide
  have hQ : Cslib.Algorithms.ExactTriangle.queryCap 16 16 = 64 := by
    have hl : 64 ≤ Nat.sqrt 4096 := Nat.le_sqrt.mpr (by decide)
    have hu : Nat.sqrt 4096 < 65 := Nat.sqrt_lt.mpr (by decide)
    have hs : Nat.sqrt 4096 = 64 := by omega
    simpa only [Cslib.Algorithms.ExactTriangle.queryCap, Nat.reducePow, Nat.reduceDiv] using hs
  have hS : Cslib.Algorithms.ExactTriangle.sOf 16 = 4 := by
    change Nat.sqrt 16 = 4
    have hl : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have hu : Nat.sqrt 16 < 5 := Nat.sqrt_lt.mpr (by decide)
    omega
  have hB : Cslib.Algorithms.ExactTriangle.pieceSize 16 1 = 4 := by
    simp only [Cslib.Algorithms.ExactTriangle.pieceSize, hS, ceilDiv_one]
  have hH : Cslib.Algorithms.ExactTriangle.numPieces 16 16 1 = 4 := by
    norm_num [Cslib.Algorithms.ExactTriangle.numPieces, hB, Nat.ceilDiv_eq_add_pred_div]
  have hK : ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 = 4 := by
    simp only [ChunkCatalogue.before, Finset.sum_range_succ, Finset.sum_range_zero,
      hc0, hc1, hc2, hQ, Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨-, -, -, ho, hc, hh, -, -, -, hdesc, hblocks, -⟩ := hout
  change y.regs output = 3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 at ho
  change y.regs produced = ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 *
      Cslib.Algorithms.ExactTriangle.numPieces 16 16 1 at hc
  change y.regs heap = 3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 +
      ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 *
        Cslib.Algorithms.ExactTriangle.numPieces 16 16 1 * 518 at hh
  have hout : y.regs output = 3092 := by simpa only [hK, Nat.reduceAdd, Nat.reduceMul] using ho
  have hcount : y.regs produced = 16 := by
    simpa only [hK, hH, Nat.reduceMul] using hc
  have hheap : y.regs heap = 11380 := by
    simpa only [hK, hH, Nat.reduceAdd, Nat.reduceMul] using hh
  have hd := hdesc 0 (by decide) 0 (by change 0 < C 0 ⌈/⌉ _; rw [hc0, hQ]; decide)
  have hpref : ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 0 = 0 := by
    simp [ChunkCatalogue.before]
  have hd0 : y.mem 3080 = 0 := by
    have hd' := hd.1
    change y.mem (3080 + 3 * (ChunkCatalogue.before C
      (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 0 + 0)) = 0 at hd'
    simpa only [hpref, Nat.reduceAdd, Nat.reduceMul] using hd'
  obtain ⟨hrec, hleft, hright⟩ := hblocks 0
    (by change 0 < ChunkCatalogue.before C _ 3 * _; rw [hK, hH]; decide)
  have hr2 := hrec 2
  have hr3 := hrec 3
  have hl0 := hleft ⟨0, by change 0 < 256; decide⟩
  have hl12 := hleft ⟨12, by change 12 < 256; decide⟩
  have hb0 := hright ⟨0, by change 0 < 256; decide⟩
  have hb192 := hright ⟨192, by change 192 < 256; decide⟩
  have hd1 := hd.2.1
  simp only [Nat.zero_mul, Nat.add_zero] at hd1
  change y.mem (3080 + 3 * (ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 0 + 0) + 1) = 1544 at hd1
  rw [hpref] at hd1
  have hd2 := hd.2.2
  simp only [Nat.zero_mul] at hd2
  change y.mem (3080 + 3 * (ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 0 + 0) + 2) =
      min (Cslib.Algorithms.ExactTriangle.queryCap 16 16) (C 0 - 0) at hd2
  rw [hpref, hQ, hc0] at hd2
  simp only [hH, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
    at hr2 hr3 hl0 hl12 hb0 hb192
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 2) = y.mem 3081 at hr2
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 3) = y.mem 3082 at hr3
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 6) = _ at hl0
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 6 + 12) = _ at hl12
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 6 + 256) = _ at hb0
  change y.mem (3080 + 3 * ChunkCatalogue.before C
    (Cslib.Algorithms.ExactTriangle.queryCap 16 16) 3 + 6 + 256 + 192) = _ at hb192
  rw [hK] at hr2 hr3 hl0 hl12 hb0 hb192
  norm_num only [hH, hB, hR, hd0, WriteMatrices.entry] at hl0 hl12 hb0 hb192
  refine ⟨y, t, ht, hr, ?_, hcount, hheap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hout] using he
  · exact hr2.trans hd1
  · exact hr3.trans hd2
  · exact hl0
  · exact hl12
  · exact hb0
  · exact hb192

end CslibFrontierTests.WordRAMExactTriangleInstances

end WordRAMExactTriangleInstanceSection

/-! ## WordRAMExactTriangleMatrices -/

section WordRAMExactTriangleMatricesSection

/-! # Native ET instance-matrix clients

The input to these local matrix-builder clients is an unsigned residue matrix. The complete ET
frontend must first produce those residues from signed weights and compute the instance catalogue.
-/

namespace CslibFrontierTests.WordRAMExactTriangleMatrices

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle.WriteMatrices

private def boot : Code .standard 17 := ram[
  one ← #1; idx ← #1; src ← *idx; idx ← idx + one; dst ← *idx; idx ← idx + one;
  size ← *idx; idx ← idx + one; dimension ← *idx; idx ← idx + one;
  modulus ← *idx; idx ← idx + one; first ← *idx; idx ← idx + one;
  length ← *idx; idx ← idx + one; rho ← *idx ]

private def input (n D p c len r : ℕ) (R : List ℕ) : List ℕ :=
  [9, 9 + R.length, n, D, p, c, len, r] ++ R ++ List.replicate (n * D) 77 ++ [99]

private def code (side : Bool) : Code .standard 17 := .seq boot (program side)

private def observe (side : Bool) (w n D p c len r : ℕ) (R : List ℕ) :
    Option (List ℕ × ℕ × ℕ) :=
  ((code side).eval w (n * D + 1) (.init (input n D p c len r R))).map fun yn =>
    ((List.range (n * D)).map fun i => yn.1.mem (9 + R.length + i),
      yn.1.mem (9 + R.length + n * D), yn.1.regs idx)

/-- Two source rows, all three labels, and an extra padded middle position. -/
example : observe false 8 2 7 3 0 2 1 [0, 1, 2, 0] =
    some ([0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0], 99, 14) := by decide

/-- The right matrix uses the negated residue and the transposed input indices. -/
example : observe true 8 2 7 3 0 2 1 [0, 1, 2, 0] =
    some ([1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 99, 14) := by decide

/-- A shifted one-vertex piece reads the second column of the residue input. -/
example : observe false 8 2 4 3 1 1 2 [0, 1, 2, 0] =
    some ([1, 0, 0, 0, 0, 0, 1, 0], 99, 8) := by decide

example : observe true 8 2 4 3 1 1 2 [0, 1, 2, 0] =
    some ([0, 1, 0, 0, 1, 0, 0, 0], 99, 8) := by decide

/-- An empty outer part performs no stores and keeps the adjacent sentinel. -/
example : observe false 8 0 5 3 0 0 1 [] = some ([], 99, 0) := by decide

/-- A physical width too small for the matrix's addresses faults during actual execution. -/
example : observe true 4 2 7 3 0 2 1 [0, 1, 2, 0] = none := by decide

private def leftArgs : Args := ⟨9, 13, 2, 7, 3, 0, 2, 1⟩
private def residues (i : ℕ) : ℕ := [0, 1, 2, 0].getD i 0
private def leftInput : List ℕ := input 2 7 3 0 2 1 [0, 1, 2, 0]
private def leftOutput : List ℕ := [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]

/-- The quantitative theorem applies after a charged native header load. The witness is tied
to the actual initialized compiled run, all fourteen expected entries and the outside sentinel. -/
example : ∃ y t, t ≤ 304 ∧
    Runs 8 ((code false).program dst) (State.init leftInput) ⟨(code false).size, y⟩ (t - 1) ∧
    Executes 8 ((code false).program dst) (State.init leftInput) 13 t ∧
    (Block.mk 13 14).Realizes y.mem (fun i => leftOutput.getD i 0) ∧
    y.mem 27 = 99 ∧ y.Bounded 8 := by
  obtain ⟨b, hb, hba, hbm⟩ : ∃ b,
      ExecWithin 8 boot (.init leftInput) b 17 ∧ Entry leftArgs b ∧
        b.mem = (Data.init leftInput : Data 17).mem := by
    refine ⟨?b, ?run, ?args, ?memory⟩
    case run => ram_eval [boot, leftInput, input, Data.init, Fits]
    case args => constructor <;> decide
    case memory => rfl
  obtain ⟨y, hy, hya, -, hmatrix, hframe⟩ := exec (w := 8) false leftArgs residues b hba
    (by decide) (by decide)
    (by
      intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    (by
      intro i hi
      rw [hbm]
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, ht, he⟩ := hb.seq hy
  have hr := he.runs (pc := 0) (p := (code false).program dst)
    (Program.Contains.self _).append_left
  refine ⟨y, t + 1, by exact Nat.add_le_add_right ht 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel, Nat.zero_add, code, State.init] using hr
  · simpa only [code, State.init, hya.dst, leftArgs] using he.executes dst
  · have hv : ∀ i : Fin 14, entry false leftArgs residues i = leftOutput.getD i 0 := by decide
    intro i
    exact (hmatrix i).trans (hv i)
  · exact (hframe 27 (by change ¬(13 ≤ 27 ∧ 27 < 27); omega)).trans (congrFun hbm 27)
  · exact hr.bounded_init (by decide : InputFits 8 leftInput)

end CslibFrontierTests.WordRAMExactTriangleMatrices

end WordRAMExactTriangleMatricesSection

/-! ## WordRAMExactTriangleQueries -/

section WordRAMExactTriangleQueriesSection

/-! # Initialized native residue-class clients

These clients execute the actual header loader and class scanner. Empty classes, duplicate
residues, row-major ordering, unused output capacity and an outside sentinel are observable.
-/

namespace CslibFrontierTests.WordRAMExactTriangleQueries

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle.Classes

private def boot : Code .standard 20 := ram[
  one ← #1; addr ← #1; src ← *addr; addr ← addr + one; size ← *addr;
  addr ← addr + one; counts ← *addr; addr ← addr + one; queries ← *addr;
  addr ← addr + one; modulus ← *addr ]

private def input (n p : ℕ) (R : List ℕ) : List ℕ :=
  [6, n, 6 + R.length, 6 + R.length + p, p] ++ R ++ List.replicate p 77 ++
    List.replicate (2 * (n * n) * p) 88 ++ [99]

private def code : Code .standard 20 := .seq boot program

private def observe (w n p : ℕ) (R : List ℕ) :
    Option (List (ℕ × List (ℕ × ℕ)) × ℕ × ℕ) :=
  (code.eval w (p + 1) (.init (input n p R))).map fun yn =>
    ((List.range p).map (fun j =>
      (yn.1.mem (6 + R.length + j),
        (List.range (yn.1.mem (6 + R.length + j))).map fun k =>
          (yn.1.mem (6 + R.length + p + 2 * (n * n) * j + 2 * k),
            yn.1.mem (6 + R.length + p + 2 * (n * n) * j + 2 * k + 1)))),
      yn.1.mem (6 + R.length + p + 2 * (n * n) * p), yn.1.mem 6)

example : observe 8 2 4 [0, 1, 2, 0] =
    some ([(2, [(0, 0), (1, 1)]), (1, [(0, 1)]), (1, [(1, 0)]), (0, [])], 99, 0) := by
  decide

example : observe 8 0 3 [] = some ([(0, []), (0, []), (0, [])], 99, 0) := by decide

example : observe 8 2 0 [0, 1, 2, 0] = some ([], 99, 0) := by decide

example : observe 4 2 4 [0, 1, 2, 0] = none := by decide

private def raw : List ℕ := input 2 4 [0, 1, 2, 0]
private def residues (q : ℕ) : ℕ := [0, 1, 2, 0].getD q 0

/-- Every theorem premise is discharged for the same initialized native run. Both matching
positions in class zero are connected to its computed count, and adjacent capacity stays intact. -/
example : ∃ y t, t ≤ 298 ∧
    Runs 8 (code.program counts) (State.init raw) ⟨code.size, y⟩ (t - 1) ∧
    Executes 8 (code.program counts) (State.init raw) 10 t ∧
    y.mem 10 = 2 ∧ y.mem 13 = 0 ∧
    y.mem 14 = 0 ∧ y.mem 15 = 0 ∧ y.mem 16 = 1 ∧ y.mem 17 = 1 ∧
    y.mem 46 = 99 ∧ y.mem 6 = 0 ∧ y.Bounded 8 := by
  obtain ⟨b, hb, hregs, hmem⟩ : ∃ b,
      ExecWithin 8 boot (.init raw) b 11 ∧
        (b.regs src = 6 ∧ b.regs size = 2 ∧ b.regs counts = 10 ∧
          b.regs queries = 14 ∧ b.regs modulus = 4) ∧
        b.mem = (Data.init raw : Data 20).mem := by
    refine ⟨?b, ?run, ?args, ?memory⟩
    case run => ram_eval [boot, raw, input, Data.init, Fits]
    case args => decide
    case memory => rfl
  obtain ⟨hs, hn, hc, hq, hp⟩ := hregs
  obtain ⟨y, hy, -, hcounts, hpairs, hframe⟩ := exec (w := 8) b residues (by decide)
    (by
      intro q hq'
      rw [hs, hmem]
      rw [hn] at hq'
      have heq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases heq with rfl | rfl | rfl | rfl <;> decide)
    (by rw [hs, hn, hc]) (by rw [hc, hp, hq])
    (by rw [hc, hp]; decide) (by rw [hq, hn, hp]; decide) (by rw [hn]; decide)
  have hcregs : y.regs counts = 10 := by
    have hpres : program.Preserves counts := by decide
    exact (hy.regs_eq hpres).trans hc
  obtain ⟨t, ht, he⟩ := hb.seq hy
  have hr := he.runs (pc := 0) (p := code.program counts)
    (Program.Contains.self _).append_left
  have ht' : t ≤ 297 := by simpa only [hn, hp] using ht
  have hz := hpairs 0 (by rw [hp]; decide)
  have hz0 := hz 0 (by rw [hn]; decide) (by decide)
  have hz3 := hz 3 (by rw [hn]; decide) (by decide)
  have hcount0 : Nat.count (fun q => residues q = 0) 4 = 2 := by decide
  have hcount3 : Nat.count (fun q => residues q = 3) 4 = 0 := by decide
  have hrank3 : Nat.count (fun q => residues q = 0) 3 = 1 := by decide
  refine ⟨y, t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [code, State.init, Nat.zero_add, Nat.add_sub_cancel] using hr
  · simpa only [code, State.init, hcregs] using he.executes counts
  · simpa [hc, hn, hcount0] using hcounts 0 (by rw [hp]; decide)
  · simpa [hc, hn, hcount3] using hcounts 3 (by rw [hp]; decide)
  · simpa [hq, hn] using hz0.1
  · simpa [hq, hn] using hz0.2
  · simpa [hq, hn, hrank3] using hz3.1
  · simpa [hq, hn, hrank3] using hz3.2
  · exact (hframe 46 (by rw [hc, hp]; decide) (by rw [hq, hp, hn]; decide)).trans
      (congrFun hmem 46)
  · exact (hframe 6 (by rw [hc, hp]; decide) (by rw [hq, hp, hn]; decide)).trans
      (congrFun hmem 6)
  · exact hr.bounded_init (by decide : InputFits 8 raw)

end CslibFrontierTests.WordRAMExactTriangleQueries

end WordRAMExactTriangleQueriesSection

/-! ## WordRAMExactTriangleResidues -/

section WordRAMExactTriangleResiduesSection

/-! # Signed initialized residue/class preparation clients -/

namespace CslibFrontierTests.WordRAMExactTriangleResidues

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle.ResidueClasses

private def values : List ℤ := [-1, 0, 1, -3, -4, 5, 0, 2, 7, -8, 9, -10]

private def observe (w n p : ℕ) (xs : List ℤ) : Option (List ℕ × List ℕ × ℕ × ℕ) :=
  (program.eval w (xs.length + p + 1) (.init (input n p xs))).map fun yn =>
    ((List.range (3 * (n * n))).map fun q => yn.1.mem (3 + 3 * (n * n) + q),
      (List.range p).map fun j => yn.1.mem (3 + 6 * (n * n) + j),
      yn.1.mem 3, yn.1.mem (3 + 6 * (n * n) + p + 2 * (n * n) * p))

example : observe 8 2 3 values =
    some ([2, 0, 1, 0, 2, 2, 0, 2, 1, 1, 0, 2], [2, 1, 1], 3, 0) := by decide +kernel

example : observe 8 0 3 [] = some ([], [0, 0, 0], 0, 0) := by decide +kernel

example : observe 4 2 3 values = none := by decide +kernel

/-- The complete signed residue/class execution theorem has every premise discharged, and its
memory witnesses are connected to the actual initialized compiled run. -/
example : ∃ y t, t ≤ 517 ∧
    Runs 8 (program.program counts) (State.init (input 2 3 values)) ⟨program.size, y⟩ (t - 1) ∧
    Executes 8 (program.program counts) (State.init (input 2 3 values)) 27 t ∧
    y.mem 15 = 2 ∧ y.mem 26 = 2 ∧ y.mem 27 = 2 ∧
    y.mem 30 = 0 ∧ y.mem 31 = 1 ∧ y.mem 32 = 1 ∧ y.mem 33 = 1 ∧
    y.mem 3 = 3 ∧ y.mem 54 = 0 ∧ y.Bounded 8 := by
  obtain ⟨y, hy, -, hc, -, hr, hcounts, hpairs, hframe⟩ := exec_input (w := 6) 2 3 values
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      have hq' : q < 12 := hq
      have hfit : ∀ i : Fin 12, Cslib.GenericRAM.Signed.Fits 6 (values.getD i.val 0) := by
        decide
      exact hfit ⟨q, hq'⟩)
    (by unfold addressBound; decide)
  have hr0 := hr 0 (by decide)
  have hr11 := hr 11 (by decide)
  have hc0 := hcounts 0 (by decide)
  have hp0 := hpairs 0 (by decide) 1 (by decide) (by decide)
  have hp3 := hpairs 0 (by decide) 3 (by decide) (by decide)
  have hcount0 : Nat.count (fun q => (values.getD q 0 % (3 : ℤ)).toNat = 0) 4 = 2 := by
    decide
  have hrank1 : Nat.count (fun q => (values.getD q 0 % (3 : ℤ)).toNat = 0) 1 = 0 := by
    decide
  have hrank3 : Nat.count (fun q => (values.getD q 0 % (3 : ℤ)).toNat = 0) 3 = 1 := by
    decide
  obtain ⟨t, ht, he⟩ := hy
  have hrun := he.runs (pc := 0) (p := program.program counts)
    (Program.Contains.self _).append_left
  refine ⟨y, t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_add, State.init, Nat.add_sub_cancel] using hrun
  · simpa only [State.init, hc] using he.executes counts
  · simpa [values] using hr0
  · simpa [values] using hr11
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, hcount0] using hc0
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, hrank1] using hp0.1
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, hrank1] using hp0.2
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, hrank3] using hp3.1
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, hrank3] using hp3.2
  · exact hframe 3 (by decide)
  · exact hframe 54 (by decide)
  · exact hrun.bounded_init (by decide : InputFits 8 (input 2 3 values))

private def callerInput : List ℕ := [2, 1, 2, 3] ++ values.map Signed.encode

private def caller : Data 32 :=
  ((Data.init callerInput).set 7 23).write 0 199 |>.write 60 77

example : ((programAt 3).eval 8 16 caller).map (fun (y, _) =>
    ((List.range 12).map fun q => y.mem (17 + q),
      (List.range 3).map fun j => y.mem (29 + j),
      [y.mem 0, y.mem 1, y.mem 2, y.mem 60])) =
    some ([2, 0, 1, 0, 2, 2, 0, 2, 1, 1, 0, 2], [2, 1, 1], [199, 2, 1, 77]) := by decide +kernel

/-- Caller header and signed payload are actual memory, with unrelated prefix words preserved. -/
example : ∃ y, ExecWithin 8 (programAt 3) caller y 516 ∧
    y.mem 0 = 199 ∧ y.mem 1 = 2 ∧ y.mem 2 = 1 ∧
    y.mem 17 = 2 ∧ y.mem 29 = 2 ∧ y.mem 60 = 77 := by
  have hwords : ∀ i : Fin 12,
      caller.mem (5 + i.val) = Signed.encode (values.getD i.val 0) := by decide
  have hvalues : ∀ i : Fin 12,
      Cslib.GenericRAM.Signed.Fits 6 (values.getD i.val 0) := by decide
  obtain ⟨y, hy, -, -, -, hr, hc, -, hf⟩ := exec_at (w := 6) 3 2 3
    (fun q => values.getD q 0) caller (by decide) (by decide)
    (by intro q hq; exact hwords ⟨q, hq⟩) (by decide) (by decide)
    (by intro q hq; exact hvalues ⟨q, hq⟩) (by unfold addressBoundAt; decide)
  have hr0 := hr 0 (by decide)
  have hc0 := hc 0 (by decide)
  have hcount : Nat.count (fun q => (values.getD q 0 % (3 : ℤ)).toNat = 0) 4 = 2 := by
    decide
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hf 0 (Or.inl (by decide))).trans (by decide)
  · exact (hf 1 (Or.inl (by decide))).trans (by decide)
  · exact (hf 2 (Or.inl (by decide))).trans (by decide)
  · simpa [values] using hr0
  · simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, hcount] using hc0
  · exact (hf 60 (Or.inr (by decide))).trans (by decide)

namespace CompleteCatalogue

open Cslib.Algorithms.WordRAM.ExactTriangle

private def raw : List ℕ := [1, 1, 2, 3] ++ values.map Signed.encode

private def tiny : List ℕ := [1, 1, 1, 2] ++ ([-1, 0, 1] : List ℤ).map Signed.encode

-- The composed controller includes signed residue loops, two square-root loops and nested
-- class/chunk loops in one interpreter expression.
attribute [local irreducible] Cslib.Program.Code.eval in
example : (Catalogue.program.eval 10 4 (.init tiny)).map (fun (y, _) =>
    ([y.mem 17, y.mem 18, y.mem 19],
      [y.regs Catalogue.pieceLength, y.regs Catalogue.pieces,
        y.regs ChunkCatalogue.capacity, y.regs ChunkCatalogue.written,
        y.regs ChunkCatalogue.heap, y.mem 5, y.mem 8, y.mem 20])) =
    some ([1, 15, 1], [1, 1, 1, 1, 20, 3, 1, 0]) := by decide +kernel

/-- Every supplied value is an actual initialized word, and both parameter computations and
the descriptor count/readback come from the same charged compiled run. -/
example : ∃ y t, t ≤ 861 ∧
    Runs 10 (Catalogue.program.program ChunkCatalogue.written) (State.init raw)
      ⟨Catalogue.program.size, y⟩ (t - 1) ∧
    Executes 10 (Catalogue.program.program ChunkCatalogue.written) (State.init raw) 3 t ∧
    y.regs Catalogue.pieceLength = 1 ∧ y.regs Catalogue.pieces = 2 ∧
    y.mem 56 = 0 ∧ y.mem 57 = 32 ∧ y.mem 58 = 2 ∧
    y.mem 63 = 48 ∧ y.mem 64 = 1 ∧ y.mem 5 = 3 ∧ y.mem 65 = 0 := by
  have hwords : ∀ i : Fin 12,
      (Data.init raw : Data 32).mem (5 + i.val) = Signed.encode (values.getD i.val 0) := by
    decide
  have hvalues : ∀ i : Fin 12,
      Cslib.GenericRAM.Signed.Fits 8 (values.getD i.val 0) := by decide
  obtain ⟨y, hy, -, -, -, -, hd, hcap, hlen, hpieces, hcount, hheap, hr,
    hc, hq, hdesc, hf⟩ := Catalogue.exec_at (w := 8) 2 1 1 3
      (fun q => values.getD q 0) (.init raw)
      (by decide) (by decide) (by decide) (by decide)
      (by intro q hq; exact hwords ⟨q, hq⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro q hq; exact hvalues ⟨q, hq⟩) (by unfold Catalogue.budget; decide)
  have hQ : Cslib.Algorithms.ExactTriangle.queryCap 2 1 = 4 := by
    have hlow : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have hhigh : Nat.sqrt 16 < 5 := Nat.sqrt_lt.mpr (by decide)
    have heq : Nat.sqrt 16 = 4 := by omega
    simpa only [Cslib.Algorithms.ExactTriangle.queryCap, Nat.reducePow, Nat.div_one] using heq
  have hB : Cslib.Algorithms.ExactTriangle.pieceSize 1 1 = 1 := by decide
  have hH : Cslib.Algorithms.ExactTriangle.numPieces 2 1 1 = 2 := by decide
  let C := fun rho => Nat.count (fun q => (values.getD q 0 % (3 : ℤ)).toNat = rho) 4
  have hc0 : C 0 = 2 := by decide
  have hc1 : C 1 = 1 := by decide
  have hc2 : C 2 = 1 := by decide
  change y.regs ChunkCatalogue.written =
    ChunkCatalogue.before C (Cslib.Algorithms.ExactTriangle.queryCap 2 1) 3 at hcount
  have hbefore0 : ChunkCatalogue.before C 4 0 = 0 := by simp [ChunkCatalogue.before]
  have hbefore2 : ChunkCatalogue.before C 4 2 = 2 := by
    simp only [ChunkCatalogue.before, Finset.sum_range_succ, Finset.sum_range_zero,
      hc0, hc1, Nat.zero_add, Nat.ceilDiv_eq_add_pred_div]
  have hbefore3 : ChunkCatalogue.before C 4 3 = 3 := by
    simp only [ChunkCatalogue.before, Finset.sum_range_succ, Finset.sum_range_zero,
      hc0, hc1, hc2, Nat.zero_add, Nat.ceilDiv_eq_add_pred_div]
  have hcTotal : y.regs ChunkCatalogue.written = 3 := by
    simpa only [hQ, hbefore3] using hcount
  change (∀ rho < 3, ∀ k < C rho ⌈/⌉ Cslib.Algorithms.ExactTriangle.queryCap 2 1,
    y.mem (56 + 3 * (ChunkCatalogue.before C
      (Cslib.Algorithms.ExactTriangle.queryCap 2 1) rho + k)) = rho ∧
    y.mem (56 + 3 * (ChunkCatalogue.before C
      (Cslib.Algorithms.ExactTriangle.queryCap 2 1) rho + k) + 1) =
        32 + 2 * rho * 4 + 2 * (k * Cslib.Algorithms.ExactTriangle.queryCap 2 1) ∧
    y.mem (56 + 3 * (ChunkCatalogue.before C
      (Cslib.Algorithms.ExactTriangle.queryCap 2 1) rho + k) + 2) =
        min (Cslib.Algorithms.ExactTriangle.queryCap 2 1)
          (C rho - k * Cslib.Algorithms.ExactTriangle.queryCap 2 1)) at hdesc
  have first := hdesc 0 (by decide) 0 (by rw [hQ, hc0]; decide)
  have last := hdesc 2 (by decide) 0 (by rw [hQ, hc2]; decide)
  obtain ⟨t, ht, he⟩ := hy
  have hRun := he.runs (pc := 0) (p := Catalogue.program.program ChunkCatalogue.written)
    (Program.Contains.self _).append_left
  have hcost : Catalogue.cost 2 1 3 = 860 := by
    norm_num [Catalogue.cost, hQ, Cslib.Algorithms.ExactTriangle.sOf]
  refine ⟨y, t + 1, by rw [hcost] at ht; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [State.init, Nat.zero_add, Nat.add_sub_cancel] using hRun
  · simpa only [State.init, hcTotal] using he.executes ChunkCatalogue.written
  · simpa only [hB] using hlen
  · simpa only [hH] using hpieces
  · simpa only [hQ, hbefore0, Nat.reduceAdd, Nat.reduceMul] using first.1
  · simpa only [hQ, hbefore0, Nat.reduceAdd, Nat.reduceMul] using first.2.1
  · simpa only [hQ, hbefore0, hc0, Nat.reduceAdd, Nat.reduceMul,
      Nat.sub_zero, min_eq_right (by decide : 2 ≤ 4)]
      using first.2.2
  · simpa only [hQ, hbefore2, Nat.reduceAdd, Nat.reduceMul] using last.2.1
  · simpa only [hQ, hbefore2, hc2, Nat.reduceAdd, Nat.reduceMul,
      Nat.sub_zero, min_eq_right (by decide : 1 ≤ 4)]
      using last.2.2
  · exact hf 5 (Or.inl (by decide))
  · exact hf 65 (Or.inr (by simpa only [hcTotal] using (by decide : 65 ≤ 65)))

end CompleteCatalogue

end CslibFrontierTests.WordRAMExactTriangleResidues

end WordRAMExactTriangleResiduesSection

/-! ## WordRAMExactTriangleRecordReadback -/

section WordRAMExactTriangleRecordReadbackSection

/-!
# Pure record readback without initialized product execution

The decoded list retains ordered duplicate occurrences and ignores arbitrary dirty memory
outside its span. Numerical width clients need neither initialized product backend.
-/


namespace CslibFrontierTests.WordRAMExactTriangleRecordReadback

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle

private def dirtyWords (a : ℕ) : ℕ :=
  if a = 10 || a = 12 then 2 else if a = 11 || a = 13 then 1
  else if a = 14 then 0 else if a = 15 then 2 else 999

#guard ((RecordProduct.decodedQueries (by decide : 0 < 3) dirtyWords 10 3).map
  (fun pair => (pair.1.val, pair.2.val))) == [(2, 1), (2, 1), (0, 2)]

-- In-range words are returned exactly; the total decoder's modulo does not alter them.
example : ((RecordProduct.decodedQueries (by decide : 0 < 3) dirtyWords 10 3).get
    ⟨1, by decide⟩).1.val = 2 ∧
    ((RecordProduct.decodedQueries (by decide : 0 < 3) dirtyWords 10 3).get
      ⟨1, by decide⟩).2.val = 1 :=
  RecordProduct.decodedQueries_get_val (by decide) dirtyWords 10 3 ⟨1, by decide⟩
    (by decide) (by decide)

-- The source-only numeric API still supplies the full envelope, with its original constant.

end CslibFrontierTests.WordRAMExactTriangleRecordReadback

end WordRAMExactTriangleRecordReadbackSection
