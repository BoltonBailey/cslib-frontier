/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationBounds

/-! # Native preparation run with signed asymmetric input -/

namespace CslibFrontierTests.WordRAMExactTriangleAdjacency

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle

private def weightAt (i : Fin 768) : ℤ :=
  if i.val = 273 then 1 else if i.val = 513 then -1 else 0

private def values : List ℤ := List.ofFn weightAt

private theorem values_length : values.length = 3 * (16 * 16) :=
  List.length_ofFn

private theorem values_bound : ∀ z ∈ values, z.natAbs ≤ 1 := by
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  dsimp only [weightAt]
  split_ifs <;> decide

attribute [local irreducible] values in
/-- Signed asymmetric input (`A = 1`) discharges `PreparationBounds.runs_input` with its
charged step bound, prefix run, and halt on the same final state. -/
example : ∃ y t, t ≤ 2826240 ∧
    Runs (PreparationInput.width 16 16 1 3 1) PreparationInput.flatProgram
      (State.init (PreparationInput.input 16 16 1 3 values))
      ⟨Instances.program.size, y⟩ (t - 1) ∧
    Executes (PreparationInput.width 16 16 1 3 1) PreparationInput.flatProgram
      (State.init (PreparationInput.input 16 16 1 3 values))
      (y.regs Instances.output) t := by
  have hp : 3 ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow 16 :=
    Cslib.ForMathlib.Nat.mem_sqrtPrimeWindow_iff_sq.mpr ⟨by decide, by decide, by decide⟩
  obtain ⟨y, t, ht, hr, he, -, -, -⟩ := PreparationBounds.runs_input
    (n := 16) (D := 16) (g := 1) (p := 3) (A := 1) values
    values_length
    (by decide) (by decide) (by decide) hp values_bound le_rfl
  exact ⟨y, t, ht, hr, he⟩

end CslibFrontierTests.WordRAMExactTriangleAdjacency
