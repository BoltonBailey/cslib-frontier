/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Logic/Function/Iterate.lean`)

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Iterated function application

Iterated applications of a function compose across step counts. A natural-valued projection
that increases by one per application records the initial value plus the number of steps.

## Main results

* `Function.iterate_trans`: if `f^[m] a = b` and `f^[n] b = c`, then `f^[n + m] a = c`.
* `Function.Semiconj.iterate_right_add_one`: a projection that advances by one counts steps.
-/

public section

namespace Function

variable {α : Type*}

/-- Iterated function applications compose across step counts. -/
theorem iterate_trans {f : α → α} {a b c : α} {m n : ℕ}
    (h₁ : f^[m] a = b) (h₂ : f^[n] b = c) : f^[n + m] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

/-- If each step increases a natural-valued projection by one, iterating adds the step count. -/
theorem Semiconj.iterate_right_add_one {g : α → ℕ} {f : α → α}
    (h : Semiconj g f (· + 1)) (n : ℕ) (x : α) :
    g (f^[n] x) = g x + n := by
  simpa only [add_right_iterate_apply, Nat.nsmul_eq_mul, Nat.mul_one] using h.iterate_right n x

end Function
