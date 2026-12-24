/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Pairing

/-!
# Bounds on Cantor-style pairs from the diagonal

`Nat.pair` is monotone in each argument, so the diagonal pairs `Nat.pair a a` and `Nat.pair b b`
bound the mixed pair `Nat.pair a b`: it is at most the diagonal pair at the larger argument.

## Main results

* `Cslib.ForMathlib.Nat.pair_lt_of_diag`: a bound on two diagonal pairs bounds the mixed pair.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- A bound on the diagonal pairs of `a` and `b` bounds the pair of `a` and `b`: it is at most
the diagonal pair at the larger one. -/
theorem pair_lt_of_diag {a b B : ℕ} (ha : Nat.pair a a < B) (hb : Nat.pair b b < B) :
    Nat.pair a b < B := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact (Nat.pair_lt_pair_left _ h).trans hb
  · exact ha
  · exact (Nat.pair_lt_pair_right _ h).trans ha

end Cslib.ForMathlib.Nat
