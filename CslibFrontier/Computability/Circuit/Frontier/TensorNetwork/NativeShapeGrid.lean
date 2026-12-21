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

private theorem space_le (xs : List ℕ) : Row.space (xs.map (Expr.lit (n := 0))) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih => exact max_le le_rfl ih

/-- Write the fixed bounds in row-major order with a single temporary register. -/
def code (bound : (Demand → Fin (R + 1)) → ℕ) : Code .exact 3 :=
  Row.program _ (space_le (words bound))

/-- Initialize the temporary, destination pointer and unit stride. -/
@[expose] def initial (base : ℕ) (mem : ℕ → ℕ) : Data 3 :=
  Row.initial Fin.elim0 1 base mem

private theorem literals_exec {w m : ℕ} (xs : List ℕ) (base : ℕ) (mem : ℕ → ℕ)
    (hm : Row.space (xs.map (Expr.lit (n := 0))) = m)
    (room : Fits w (base + xs.length)) (values : ∀ a ∈ xs, Fits w a) :
    ∃ y, ExecWithin w (Row.program _ hm.le) (Row.initial Fin.elim0 m base mem) y
        (3 * xs.length + 1) ∧
      y.mem = ScratchInput.installPrefix mem (xs.getD · 0) base xs.length := by
  subst m
  have peak : Fits w (Row.peak Fin.elim0 (xs.map Expr.lit)) := by
    clear room
    induction xs with
    | nil => exact Nat.two_pow_pos _
    | cons a xs ih =>
      exact max_lt (values a List.mem_cons_self)
        (ih fun b hb => values b (List.mem_cons_of_mem _ hb))
  have clock : Row.time (xs.map (Expr.lit (n := 0))) = 3 * xs.length + 1 := by
    clear room values peak
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, Row.time, Expr.time, ih, List.length_cons]
      omega
  have run := Row.exec Fin.elim0 (xs.map Expr.lit) base mem peak (by simpa using room)
  have read : (xs.map Expr.lit).map (Expr.eval (n := 0) Fin.elim0) = xs := by
    rw [List.map_map]
    exact List.map_id _
  simpa only [clock, read, List.length_map] using run

/-- The three-register program fills the admission grid without changing any other cell. -/
theorem exec (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ)
    {w : ℕ} (room : Fits w (base + (R + 1) * (R + 1))) (values : ∀ z, Fits w (bound z)) :
    ∃ y, ExecWithin w (code bound) (initial base mem) y (3 * ((R + 1) * (R + 1)) + 1) ∧
      NativeGridAdmission.Holds R bound base y.mem ∧
      ∀ a, a < base ∨ base + (R + 1) * (R + 1) ≤ a → y.mem a = mem a := by
  have size : Row.space ((words bound).map (Expr.lit (n := 0))) = 1 := by
    refine le_antisymm (space_le _) ?_
    have len := length_words bound
    cases he : words bound with
    | nil => simp [he] at len
    | cons a xs => exact Nat.le_max_left _ _
  have fits : ∀ a ∈ words bound, Fits w a := by
    intro a ha
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact values _
  obtain ⟨y, run, contents⟩ := literals_exec (words bound) base mem size
    (by rwa [length_words]) fits
  rw [length_words] at run contents
  refine ⟨y, run, ?_, fun a ha => ?_⟩
  · intro z
    rw [contents, ScratchInput.installPrefix_read (List.mul_add_lt_sq (z .ab).isLt (z .cd).isLt),
      words, List.getD_flatMap_ofFn]
    exact congrArg bound (funext fun d => by cases d <;> rfl)
  · rw [contents, ScratchInput.installPrefix_outside ha]

end Cslib.Circuits.Frontier.ShrinkPacking.NativeShapeGrid
