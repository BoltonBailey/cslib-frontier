/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Clients of linear-time unary division and polynomial-time unary `Nat.nthRoot` -/

open Turing.MultiTapeTM

/-- Linear-time unary division by `1` (minimum positive divisor boundary). -/
example : ComputableInO (fun m : ℕ => m / 1) encUnary encUnary (fun m => m) (fun m => m) :=
  computableInO_unary_div_const (by decide)

/-- Linear-time unary division by `3`. -/
example : ComputableInO (fun m : ℕ => m / 3) encUnary encUnary (fun m => m) (fun m => m) :=
  computableInO_unary_div_const (by decide)

/-- `fun_prop` finds `ComputableInPolyTime.unary_nthRoot'` for any fixed exponent `q`. -/
example (q : ℕ) : ComputableInPolyTime (Nat.nthRoot q) encUnary encUnary := by
  fun_prop

/-- `fun_prop` finds `ComputableInPolyTime.unary_nthRoot'` for a fixed positive exponent. -/
example : ComputableInPolyTime (fun n : ℕ => Nat.nthRoot 2 n) encUnary encUnary := by
  fun_prop

/-- Zero-exponent boundary: `Nat.nthRoot 0 n = 1` is certified on unary inputs. -/
example : ComputableInPolyTime (fun n : ℕ => Nat.nthRoot 0 n) encUnary encUnary := by
  fun_prop

/-- `fun_prop` certifies the two-argument unary `Nat.nthRoot` from `(encPair encUnary encUnary)`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.nthRoot p.1 p.2)
    (encPair encUnary encUnary) encUnary := by
  fun_prop

/-- Composition with an abstract unary polynomial-time function. -/
example (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => Nat.nthRoot 3 (f n)) encUnary encUnary := by
  fun_prop

/-- Concrete boundary values of `Nat.nthRoot` (including `q = 0, n = 0`, where `Nat.nthRoot 0 0 = 1`
exceeds `n`). -/
example : Nat.nthRoot 0 0 = 1 := rfl
example : Nat.nthRoot 0 5 = 1 := rfl
example : Nat.nthRoot 1 7 = 7 := rfl
example : Nat.nthRoot 3 27 = 3 := by decide
example : Nat.nthRoot 3 26 = 2 := by decide
