/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, next to `PiLp.dist_sq_eq_of_L2`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Squared distances in finite `ℓ²` products of metric spaces

The squared distance in a finite `ℓ²` product of pseudometric spaces is the sum of the squared
distances of the coordinates (`Cslib.ForMathlib.PiLp.dist_sq_eq_sum`). Mathlib's
`PiLp.dist_sq_eq_of_L2` is the version for normed groups. Moved from
`CslibFrontier/Foundations/Geometry/CAT0/Basic.lean`, so that metric constructions on `ℓ²` products
need not import the CAT(0) layer.

## Main results

* `Cslib.ForMathlib.PiLp.dist_sq_eq_sum`: the squared distance is the sum over the coordinates.
-/

public section

namespace Cslib.ForMathlib.PiLp

/-- The squared distance in a finite `ℓ²` product of metric spaces is the sum of the squared
distances of the coordinates. (`PiLp.dist_sq_eq_of_L2` is the version for normed groups.) -/
theorem dist_sq_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (f g : PiLp 2 X) :
    dist f g ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ => by positivity)]
  norm_num

end Cslib.ForMathlib.PiLp
