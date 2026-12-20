/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate modules)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Sum

/-! Checked boundary clients for retained standard-option destructors. -/

public section

namespace CslibFrontierTests.Machines.Turing.MultiTape.Internal.NativeCompilerSum

open Turing.MultiTapeTM Turing.MultiTapeTM.Internal Turing.MultiTapeTM.Internal.NativeCompiler

/-- Optional payload extraction uses the explicit default on `none` and keeps `some` payloads. -/
example :
    (optionGetD 9 encUnary).outputBits none = 9 ∧
      (optionGetD 9 encUnary).outputBits (some 3) = 3 := by
  decide

end CslibFrontierTests.Machines.Turing.MultiTape.Internal.NativeCompilerSum
