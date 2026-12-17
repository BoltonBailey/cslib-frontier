/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Clearing a block of memory on the exact basis

A four-register loop zeroes a contiguous block of `k` arbitrary cells using only stores and
addition. Its registers hold the current address, the stopping address, zero and one.

## Main definitions

* `Cslib.WordRAM.ClearExact.code`: the fixed exact-basis clearing loop.
* `Cslib.WordRAM.ClearExact.input`: its registers for a block and a memory.

## Main results

* `Cslib.WordRAM.ClearExact.exec` clears `k` cells in `4 * k + 2` ticks.
-/

public section

namespace Cslib.WordRAM.ClearExact

private def body : Code .exact 4 :=
  .seq (.op (.store 0 2)) (.op (.exactBin .add 0 0 3))

/-- Fixed-width exact-basis loop clearing a contiguous block of memory. -/
def code : Code .exact 4 := .loop (.lt 0 1) body

/-- The clear loop has five flat instructions. -/
theorem code_size : code.size = 5 := by
  unfold code
  rfl

/-- The clear loop holds its current address, stopping address, zero and one. -/
@[expose] def input (base count : ℕ) (mem : ℕ → ℕ) : Data 4 :=
  ⟨![base, base + count, 0, 1], mem⟩

/-- Resetting `k` arbitrary cells takes `4 * k + 2` ticks. -/
theorem exec {w : ℕ} (base k : ℕ) (mem : ℕ → ℕ) (hfit : Fits w (base + k)) :
    ∃ y, Exec w code (input base k mem) y (4 * k + 2) ∧ y.mem = clear mem base k := by
  let xs (i : ℕ) : Data 4 := ⟨![base + i, base + k, 0, 1], clear mem base i⟩
  have hbody (i : ℕ) (hi : i < k) : Exec w body (xs i) (xs (i + 1)) 2 := by
    have ha : Fits w (base + i + 1) := by fits
    refine WP.Exact.exec ?_
    wram_exec [body, xs, ha]
    · apply Data.ext
      · funext j
        fin_cases j <;> rfl
      · exact (clear_succ mem base i).symm
    · exact ha
  have hgo (i : ℕ) (hi : i < k) : (Cond.lt 0 1).Holds (xs i) := by
    change base + i < base + k
    omega
  have hstop : ¬(Cond.lt 0 1).Holds (xs k) := by
    change ¬base + k < base + k
    omega
  have hstart : xs 0 = input base k mem := by simp [xs, input]
  have h := Exec.loop xs k 2 hgo hstop hbody
  rw [hstart, show k * (2 + 2) + 2 = 4 * k + 2 by omega] at h
  exact ⟨xs k, h, rfl⟩

end Cslib.WordRAM.ClearExact
