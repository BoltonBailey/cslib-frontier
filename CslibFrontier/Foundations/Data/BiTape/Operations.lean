/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BiTape

/-!
# Reading extensionality and head-update lemmas for `BiTape`

Auxiliary extensionality and word-loading lemmas for `Cslib.Turing.BiTape`: a tape is uniquely
determined by its integer-indexed `BiTape.read` function, and erasing the head of `BiTape.mk₁`
before moving right consumes the leading symbol of the loaded word.

## Main results

* `Cslib.Turing.BiTape.read_injective`: `BiTape.read` is injective on `BiTape Symbol`.
* `Cslib.Turing.BiTape.moveRight_write_none_mk₁`: erasing the head of `mk₁ (b :: r)` and moving
  right yields `mk₁ r`.
-/

public section

namespace Cslib.Turing.BiTape

variable {Symbol : Type*}

/-- A bidirectional tape is uniquely determined by its contents relative to the head. -/
theorem read_injective : Function.Injective (read (Symbol := Symbol)) := by
  intro t₁ t₂ h
  have hread := congrFun h
  refine ext (hread 0) ?_ ?_
  · exact StackTape.equivListBlank.injective (_root_.Turing.ListBlank.ext fun n => by
      rw [StackTape.nth_equivListBlank, StackTape.nth_equivListBlank]
      exact hread (Int.negSucc n))
  · exact StackTape.equivListBlank.injective (_root_.Turing.ListBlank.ext fun n => by
      rw [StackTape.nth_equivListBlank, StackTape.nth_equivListBlank]
      exact hread (Int.ofNat (n + 1)))

/-- Erasing the head of the tape loaded with `b :: r` and moving right gives the tape loaded with
`r`. -/
@[simp] lemma moveRight_write_none_mk₁ (b : Symbol) (r : List Symbol) :
    ((mk₁ (b :: r)).write none).moveRight = mk₁ r := by
  cases r <;> rfl

end Cslib.Turing.BiTape
