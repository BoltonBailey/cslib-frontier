/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ExecDesignPrime

/-!
# Witness tests for `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ExecDesignPrime`

Ordinary-`import` `module`-client checks (never `import all`) covering:
1. Concrete evaluations of `execDesignPrime` at boundary and prime-gap inputs
   (`m = 0, 1, 2, 4, 7`), verifying strict inequality (`execDesignPrime 2 = 3`) and agreement with
   `designPrime` via `execDesignPrime_eq`;
2. Compositional `@[fun_prop]` firing for `computableInPolyTime_execDesignPrime`.
-/

namespace CslibFrontierTests.Foundations.NumberTheory.ExecDesignPrime

open Cslib.Circuits.Arithmetic Turing.MultiTapeTM

/-! ### 1. Concrete non-vacuous evaluations and `designPrime` agreement -/

example : execDesignPrime 0 = 2 := by decide

example : execDesignPrime 1 = 2 := by decide

example : execDesignPrime 2 = 3 := by decide

example : execDesignPrime 4 = 5 := by decide

example : execDesignPrime 7 = 11 := by decide

example : designPrime 4 = 5 := by
  rw [← execDesignPrime_eq 4]
  decide

example : designPrime 7 = 11 := by
  rw [← execDesignPrime_eq 7]
  decide

/-! ### 2. `@[fun_prop]` composition certificate -/

example : ComputableInPolyTime (fun m : ℕ => execDesignPrime (m + 1)) encUnary encUnary := by
  fun_prop

end CslibFrontierTests.Foundations.NumberTheory.ExecDesignPrime
