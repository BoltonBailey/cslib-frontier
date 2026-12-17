/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Identities for `Nat.choose · 2`

Small pure-`ℕ` identities for the binomial coefficient `n.choose 2` without importing `ℝ`.

## Main results

* `Nat.choose_two_succ`: `(n + 1).choose 2 = n.choose 2 + n`.
-/

public section

namespace Nat

/-- Pascal's step identity for `n.choose 2`: `(n + 1).choose 2 = n.choose 2 + n`. -/
theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

end Nat
