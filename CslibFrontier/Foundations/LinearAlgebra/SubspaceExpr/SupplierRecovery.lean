/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.Analysis.Convex.RightDerivIntegral

/-!
# Integrating threshold ranks given the root-bias limits

This is the conditional integration step toward Equation (10.1) of
[OpenAI2026HamiltonianPermanent]. For a supplier list in a space of dimension `e`,
let `r_s` denote its threshold rank after lowering each bias by `s`. Assume the rooted
value minus `s e` tends to zero at high root bias and the rooted value tends to the
original supplier value at low root bias. Then the difference between the integrals
of `r_s` on `[0, T]` and `e - r_s` on `[-T, 0]` tends to that value.

The proof integrates the right derivative of the convex rooted value. It uses the
two limits directly, with no spanning assumption. Establishing these limits for the
exterior value using the transport and entropy estimates of Section 10.1 remains
part of #8623.

## Main results

* `SupplierValue.tendsto_recovery_of_tendsto_rootVal` proves this limit of integrals.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 10.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology Module
open Cslib.ForMathlib.ConvexOn (integral_sub_rightDeriv)

namespace Cslib.SubspaceExpr

universe u v

variable {K : Type*} [Field K]

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type v} [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ)

/-- Given the two limits of the rooted value at high and low root bias, integrating
the shifted threshold ranks recovers the supplier value. This is the integration step
toward [OpenAI2026HamiltonianPermanent, Equation (10.1)]. -/
theorem tendsto_recovery_of_tendsto_rootVal
    (hhi : Tendsto (fun s => V.rootVal A lab s - s * finrank K E) atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab))) :
    Tendsto (fun T => (∫ s in (0 : ℝ)..T, V.rank A (lower lab s)) -
      ∫ s in (-T)..0, ((finrank K E : ℝ) - V.rank A (lower lab s))) atTop
        (𝓝 (V.val A lab)) := by
  have hlim := hhi.neg.add (hlo.comp tendsto_neg_atTop_atBot)
  rw [neg_zero, zero_add] at hlim
  refine hlim.congr fun T => ?_
  simp only [V.rank_lower, sub_sub_cancel, Function.comp_apply, neg_sub,
    integral_sub_rightDeriv (V.convexOn_rootVal A lab)]
  rw [mul_comm T]

end SupplierValue

end Cslib.SubspaceExpr
