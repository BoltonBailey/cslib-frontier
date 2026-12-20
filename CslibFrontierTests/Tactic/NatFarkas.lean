/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatFarkas

/-! # Tests for `nat_farkas` and `nat_farkas_disch`

Positive and negative (`#guard_msgs`) regression tests for the reflected pure-`ℕ` Farkas linear
arithmetic and `Cslib.WordRAM.Fits` tactic (`CslibFrontier.Tactic.NatFarkas`) and its kernel
checker (`CslibFrontier.Tactic.NatFarkas.Core`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.NatFarkas

open Cslib.WordRAM Cslib.Tactic.NatFarkas

/-! ### Positive tests: pure-`ℕ` linear arithmetic -/

example (a b c : ℕ) (h1 : a + 2 * b ≤ c) (h2 : 1 ≤ b) : a + 2 ≤ c := by
  nat_farkas

example (a b c : ℕ) (h1 : 2 * a ≤ b) (h2 : b ≤ 2 * c) : a ≤ c := by
  nat_farkas

example (a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  nat_farkas

example (a b : ℕ) (h : a < b) : a ≠ b := by
  nat_farkas

example (a b : ℕ) (h1 : a ≤ b) (h2 : a ≠ b) : a + 1 ≤ b := by
  nat_farkas

example (a b : ℕ) (h : a - b + 3 ≤ 10) : a + 3 ≤ b + 10 := by
  nat_farkas

example (a b : ℕ) (h1 : b ≤ a) (h2 : a ≤ b + 10) : a - b ≤ 10 := by
  nat_farkas

example (a b : ℕ) (h : a ≤ 2 * b) : a / 2 ≤ b := by
  nat_farkas

example (n : ℕ) (i : Fin n) : i.val + 1 ≤ n := by
  nat_farkas

example (a b : ℕ) (h1 : a + 1 ≤ b) (h2 : b ≤ a) : False := by
  nat_farkas

example (a b : ℕ) (hnot : ¬(a ≤ b ∧ b ≤ 10)) (h1 : a ≤ b) (h2 : b < 11) : False := by
  nat_farkas

example (a b c : ℕ) (h1 : a + b ≤ c) : ¬(c < a) := by
  nat_farkas

example (a b : ℕ) (h : a ≤ b) : b ≥ a := by
  nat_farkas

example (a b : ℕ) (h : a < b) : b > a := by
  nat_farkas

example (a b : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f x ≤ x) (h : a ≤ b) : f a ≤ b := by
  nat_farkas [hf a]

/-! ### Positive tests: `Fits` bounds and dominance peels -/

example (w : ℕ) : Fits w 0 := by
  nat_farkas

example (w : ℕ) : Fits w w := by
  nat_farkas

example (w a b : ℕ) (h : Fits w a) : Fits w (a - b) := by
  nat_farkas

example (w a b : ℕ) (h : Fits w a) : Fits w (a / b) := by
  nat_farkas

example (w a b : ℕ) (h : Fits w a) : Fits w (a % b) := by
  nat_farkas

example (w a b : ℕ) (h : Fits w a) : Fits w (a &&& b) := by
  nat_farkas

example (w a b : ℕ) (h : Fits w b) : Fits w (a &&& b) := by
  nat_farkas

example (w a b : ℕ) (h : Fits w a) : Fits w (a >>> b) := by
  nat_farkas

example (w a b c : ℕ) (hfit : Fits w (a + 3 * b + 10)) (hc : c ≤ b) :
    Fits w (a + 2 * c + 5) := by
  nat_farkas

example (w a : ℕ) (h : a + 1 ≤ 2 ^ w) : Fits w a := by
  nat_farkas

/-! ### Positive tests: `nat_farkas_disch` fallback -/

example (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by
  nat_farkas_disch

example (a : ℕ) : a % 2 < 2 := by
  nat_farkas_disch

/-! ### Kernel checker boundary check (`s = 0` rejected) -/

example : checkLinLe 0 (.const 1) (.const 0) [] = false := rfl

example : checkLinLe 1 (.const 1) (.const 0) [] = false := rfl

/-! ### Negative tests (`#guard_msgs`) -/

/-- error: nat_farkas: could not prove goal
  a ≤ b -/
#guard_msgs in
example (a b : ℕ) : a ≤ b := by
  nat_farkas

/-- error: nat_farkas: could not prove goal
  a < b -/
#guard_msgs in
example (a b : ℕ) (h : a ≤ b) : a < b := by
  nat_farkas

/-- error: nat_farkas: could not prove goal
  False -/
#guard_msgs in
example (a b : ℕ) (h : a ≤ b) : False := by
  nat_farkas

/-- error: nat_farkas: could not prove goal
  Fits w (a + 1) -/
#guard_msgs in
example (w a : ℕ) (h : Fits w a) : Fits w (a + 1) := by
  nat_farkas

/-- error: nat_farkas: could not prove goal
  a = b -/
#guard_msgs in
example (a b : ℕ) (h : a ≤ b) : a = b := by
  nat_farkas

/-- error: nat_farkas: could not prove goal
  True -/
#guard_msgs in
example : True := by
  nat_farkas

end CslibFrontierTests.Tactic.NatFarkas
