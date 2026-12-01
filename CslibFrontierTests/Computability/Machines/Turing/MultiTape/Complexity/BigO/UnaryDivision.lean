/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision

/-! # Clients of linear-time unary division -/

open Turing.MultiTapeTM

/-- Linear-time unary division by `1` (minimum positive divisor boundary). -/
example : ComputableInO (fun m : ℕ => m / 1) encUnary encUnary (fun m => m) (fun m => m) :=
  computableInO_unary_div_const (by decide)

/-- Linear-time unary division by `3`. -/
example : ComputableInO (fun m : ℕ => m / 3) encUnary encUnary (fun m => m) (fun m => m) :=
  computableInO_unary_div_const (by decide)
