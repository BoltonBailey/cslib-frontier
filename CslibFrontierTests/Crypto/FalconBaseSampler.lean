/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.BaseSampler

/-!
# Tests for Falcon v1.2 BaseSampler

These ordinary-import clients exercise endpoints, strict-equality boundaries, concrete mass
evaluations, and the fixed source-level component counts of Algorithm 12's reverse-cumulative
table. They do not claim the later `SamplerZ` rejection law or Falcon's Rényi discrepancy bound.
-/

-- This module checks the exported Falcon API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FalconBaseSampler

open Cslib Cslib.Crypto.Falcon

/-- Zero lies below every positive RCDT entry. -/
example : baseSamplerFromWord 0 = (18 : BaseSamplerOutput) := by decide

/-- Equality with the final threshold `1` is excluded by the strict comparison. -/
example : baseSamplerFromWord 1 = (17 : BaseSamplerOutput) ∧
    baseSamplerFromWord 1 ≠ (18 : BaseSamplerOutput) := by decide

/-- The word immediately below RCDT entry 16 sees that threshold, while equality does not. -/
example : baseSamplerFromWord 197 = (17 : BaseSamplerOutput) ∧
    baseSamplerFromWord 198 = (16 : BaseSamplerOutput) ∧
    baseSamplerFromWord 198 ≠ (17 : BaseSamplerOutput) := by decide

/-- The word immediately below the largest threshold has output one; equality has output zero. -/
example : baseSamplerFromWord 3024686241123004913665 = (1 : BaseSamplerOutput) ∧
    baseSamplerFromWord 3024686241123004913666 = (0 : BaseSamplerOutput) ∧
    baseSamplerFromWord 3024686241123004913666 ≠ (1 : BaseSamplerOutput) := by decide

/-- Both the maximal 72-bit word and inputs above `2^72` exceed every RCDT entry. -/
example : baseSamplerFromWord (2 ^ 72 - 1) = (0 : BaseSamplerOutput) ∧
    baseSamplerFromWord (2 ^ 72) = (0 : BaseSamplerOutput) := by decide

/-- Concrete evaluation of the exact mode (`z = 0`) and tail (`z = 18`) probabilities. -/
example : (ProbComp.eval baseSampler (0 : BaseSamplerOutput)).toReal =
      (1697680241746640300030 : ℝ) / 2 ^ 72 ∧
    (ProbComp.eval baseSampler (18 : BaseSamplerOutput)).toReal = (1 : ℝ) / 2 ^ 72 := by
  constructor
  · rw [eval_baseSampler]
    rfl
  · rw [eval_baseSampler]
    simp [baseSamplerProbabilityNumerator, baseSamplerProbabilityNumerators]

/-- The rarest output (`z = 18`) lies in the sampler's support. -/
example : (18 : BaseSamplerOutput) ∈ (ProbComp.eval baseSampler).support := by
  simp

end CslibFrontierTests.Crypto.FalconBaseSampler
