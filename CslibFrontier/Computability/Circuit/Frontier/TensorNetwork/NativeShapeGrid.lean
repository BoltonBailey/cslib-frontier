/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGridAdmission
public import CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Installing the public shape grid for shrinking

The row compiler writes one literal per pair of demand coordinates. The program fixes
the table but accepts a destination at runtime. The two conclusions of `exec` describe
the cells read by the admission test and the unchanged memory outside the grid.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeShapeGrid

open WordRAM SixPartyLayout WordRAM.LayoutExpression

variable {R : ℕ}

private def direction (ab cd : Fin (R + 1)) : Demand → Fin (R + 1)
  | .ab => ab
  | .cd => cd

private def words (bound : (Demand → Fin (R + 1)) → ℕ) :=
  (List.finRange (R + 1)).flatMap fun i =>
    List.ofFn fun j => bound (direction i j)

private theorem length_words (bound : (Demand → Fin (R + 1)) → ℕ) :
    (words bound).length = (R + 1) * (R + 1) := by
  rw [words, List.flatMap_ofFn_prod, List.length_ofFn]

/-- Write the fixed bounds in row-major order with a single temporary register. -/
def code (bound : (Demand → Fin (R + 1)) → ℕ) : Code .exact 3 :=
  Row.literals (words bound)

/-- Initialize the temporary, destination pointer and unit stride. -/
@[expose] def initial (base : ℕ) (mem : ℕ → ℕ) : Data 3 :=
  Row.initial Fin.elim0 1 base mem

/-- The three-register program fills the admission grid without changing any other cell. -/
theorem exec (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ)
    {w : ℕ} (room : Fits w (base + (R + 1) * (R + 1))) (values : ∀ z, Fits w (bound z)) :
    ∃ y, ExecWithin w (code bound) (initial base mem) y (3 * ((R + 1) * (R + 1)) + 1) ∧
      NativeGridAdmission.Holds R bound base y.mem ∧
      ∀ a, a < base ∨ base + (R + 1) * (R + 1) ≤ a → y.mem a = mem a := by
  have fits : ∀ a ∈ words bound, Fits w a := by
    intro a ha
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact values _
  obtain ⟨y, run, contents⟩ := Row.literals_exec (words bound) base mem
    (by rwa [length_words]) fits
  rw [length_words] at run contents
  refine ⟨y, run, ?_, fun a ha => ?_⟩
  · intro z
    rw [contents, ScratchInput.installPrefix_read (List.mul_add_lt_sq (z .ab).isLt (z .cd).isLt),
      words, List.getD_flatMap_ofFn]
    exact congrArg bound (funext fun d => by cases d <;> rfl)
  · rw [contents, ScratchInput.installPrefix_outside ha]

end Cslib.Circuits.Frontier.ShrinkPacking.NativeShapeGrid
