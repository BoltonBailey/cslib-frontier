/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Tactic.PolyTime.Init
public import Mathlib.Data.Nat.NthRoot.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Polynomial-time unary arithmetic primitives

This module provides reusable deterministic multi-tape Turing machine complexity bounds for
arithmetic operations on unary-encoded natural numbers. Linear-time division by a constant is in
`Complexity.BigO.UnaryDivision`, which it re-exports.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.unary_nthRoot'`: polynomial-time unary integer `q`-th
  root `Nat.nthRoot`, obtained by composing `ComputableInPolyTime.binary_nthRoot'` with unary/binary
  conversions (handling the zero exponent `Nat.nthRoot 0 n = 1` via the `n + 1` output bound).
-/

public section

namespace Turing.MultiTapeTM

/-- Integer `q`-th root `Nat.nthRoot` of computed unary natural numbers is computable in
polynomial time with unary output. When `q a = 0`, `Nat.nthRoot 0 (n a) = 1 ≤ n a + 1`; when
`q a ≠ 0`, `Nat.nthRoot (q a) (n a) ≤ n a ≤ n a + 1`. -/
@[fun_prop]
theorem ComputableInPolyTime.unary_nthRoot' {α : Type} {input : α ↪ List Bool} {q n : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => Nat.nthRoot (q a) (n a)) input encUnary := by
  refine ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_nthRoot' hq (ComputableInPolyTime.unary_to_binary.comp hn))
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
    (fun a => ?_)
  rcases eq_or_ne (q a) 0 with hq0 | hq0
  · simp [hq0]
  · exact ((Nat.le_self_pow hq0 _).trans (Nat.pow_nthRoot_le (.inl hq0))).trans (Nat.le_succ (n a))

end Turing.MultiTapeTM
