/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate modules)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.List

/-! Checked boundary clients for retained binary-indexed list access. -/

public section

namespace CslibFrontierTests.Machines.Turing.MultiTape.Internal.NativeCompilerList

open Turing.MultiTapeTM Turing.MultiTapeTM.Internal Turing.MultiTapeTM.Internal.NativeCompiler

/-- Binary-indexed access covers empty, in-range and out-of-range scans. -/
example :
    (listGet?NatCompiler encUnary).outputBits ([], 0) = 0 ∧
      (listGet?NatCompiler encUnary).outputBits ([3, 4], 0) = 4 ∧
      (listGet?NatCompiler encUnary).outputBits ([3, 4], 2) = 0 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([], 0) = 9 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([3, 4], 0) = 3 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([3, 4], 1) = 4 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([3, 4], 2) = 9 := by
  decide

/-- The complete clock visibly charges the encoded list scan. -/
example (input : List ℕ × ℕ) :
    (encList encUnary input.1).length ≤ (listGetDNatCompiler 9 encUnary).time input :=
  listBits_le_time_listGetDNatCompiler 9 encUnary input

end CslibFrontierTests.Machines.Turing.MultiTape.Internal.NativeCompilerList
