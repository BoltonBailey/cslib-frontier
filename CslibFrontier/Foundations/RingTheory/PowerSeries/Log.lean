/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Tactic.Ring

/-!
# Logarithmic Identities for Formal Power Series

Chain-rule derivative and multiplicativity identities for `PowerSeries.logOf` over commutative
`ℚ`-algebras, without `Real` or `Complex` dependencies.

## Main results

* `Cslib.ForMathlib.PowerSeries.derivative_logOf`: logarithmic derivative identity
  `d⁄dX (logOf f) * f = d⁄dX f` when `constantCoeff f = 1`.
* `Cslib.ForMathlib.PowerSeries.logOf_mul`: logarithmic multiplicativity
  `logOf (f * g) = logOf f + logOf g` when `constantCoeff f = 1` and `constantCoeff g = 1`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.ForMathlib.PowerSeries

open _root_.PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Logarithmic derivative identity `d⁄dX (logOf f) * f = d⁄dX f` for formal power series with
constant coefficient `1`. -/
theorem derivative_logOf {f : PowerSeries A} (hf : constantCoeff f = 1) :
    d⁄dX (logOf f) * f = d⁄dX f := by
  have hsub : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 : (1 : PowerSeries A).subst (f - 1) = 1 := by
    rw [← coe_substAlgHom hsub, map_one]
  have hf1 : f = (1 + X : PowerSeries A).subst (f - 1) := by
    rw [subst_add hsub, h1, subst_X hsub]
    ring
  have hderiv : d⁄dX (f - 1) = d⁄dX f := by simp
  rw [logOf_eq, derivative_subst hsub, hderiv, mul_assoc]
  nth_rw 3 [hf1]
  rw [mul_comm (d⁄dX f), ← mul_assoc, ← subst_mul hsub, derivative_log_mul_one_add_X, h1, one_mul]

/-- Multiplicativity of `PowerSeries.logOf` on formal power series with constant coefficient `1`. -/
theorem logOf_mul {f g : PowerSeries A} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hdiv : HasUniqueDiv A := .of_module_rat A
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hunit : IsUnit (f * g) := isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
  refine derivative.ext ?_ ?_
  · apply hunit.mul_left_inj.mp
    rw [derivative_logOf hfg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
    calc
      f * d⁄dX g + g * d⁄dX f = d⁄dX f * g + f * d⁄dX g := by ring
      _ = (d⁄dX (logOf f) * f) * g + f * (d⁄dX (logOf g) * g) := by
        rw [derivative_logOf hf, derivative_logOf hg]
      _ = (d⁄dX (logOf f) + d⁄dX (logOf g)) * (f * g) := by ring
  · rw [map_add, constantCoeff_logOf hf, constantCoeff_logOf hg, constantCoeff_logOf hfg, add_zero]

end Cslib.ForMathlib.PowerSeries
