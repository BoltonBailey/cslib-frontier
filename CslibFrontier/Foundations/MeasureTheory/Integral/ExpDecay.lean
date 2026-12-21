/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Integral/ExpDecay.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-decay integrability on ℝ

Provides full-line exponential-decay integrability on `ℝ` for `y ↦ Real.exp (-c * |y|)` (`0 < c`),
used by both strip Poisson kernel estimates and Kadiri vertical-line Mellin inversion.

## Main results

* `Cslib.ForMathlib.MeasureTheory.integrable_exp_neg_mul_abs`: `fun y : ℝ => Real.exp (-c * |y|)`
  is Lebesgue integrable on `ℝ` whenever `0 < c`.
-/

public section

open MeasureTheory Set

namespace Cslib.ForMathlib.MeasureTheory

/-- `fun y : ℝ => Real.exp (-c * |y|)` is Lebesgue integrable on `ℝ` for `0 < c`. -/
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hIic : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun y hy => by rw [abs_of_nonpos (mem_Iic.mp hy), neg_mul_neg]) measurableSet_Iic
  have hIoi : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hc) 0).congr_fun
      (fun y hy => by rw [abs_of_pos (mem_Ioi.mp hy)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

end Cslib.ForMathlib.MeasureTheory
