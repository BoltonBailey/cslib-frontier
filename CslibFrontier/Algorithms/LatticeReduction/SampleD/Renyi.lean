/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.SampleD
public import CslibFrontier.Probability.Renyi.TrapdoorLoss
import Mathlib.Tactic.Linarith

/-!
# Rényi Divergence Bounds for Klein–GPV `SampleD`

Instantiates `Cslib.Probability.renyiMoment_le_prestRenyiBound` and
`Cslib.Probability.renyiDiv_le_log_prestRenyiBound` on canonical
`Cslib.Algorithms.LatticeReduction.sampleD` using the symmetric pointwise ratio bounds
`sampleD_ge_ratio_mul_discreteGaussian` and `sampleD_le_ratio_mul_discreteGaussian`
([Prest2017], locator not verified; [JacksonMiller2026], Lemma 4, p. 13).

## Main results

* `Cslib.Algorithms.LatticeReduction.renyiMoment_sampleD_discreteGaussian_le`:
  quadratic relative-error Rényi moment bound for `sampleD` against `ZLattice.discreteGaussian`.
* `Cslib.Algorithms.LatticeReduction.renyiDiv_sampleD_discreteGaussian_le`:
  corresponding `PMF.renyiDiv` bound with the exact `1 / (α - 1)` normalization.
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open Cslib.Probability InnerProductSpace
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

/-- **Klein–GPV `SampleD` Rényi moment bound** ([Prest2017], locator not verified;
[JacksonMiller2026], Lemma 4, p. 13): for `δ := ((1 + ε) / (1 - ε)) ^ n - 1 < 1` and `1 < α`,
`renyiMoment α (sampleD B hB s hs c) (ZLattice.discreteGaussian L s hs c) ≤ prestRenyiBound α δ`.
-/
theorem renyiMoment_sampleD_discreteGaussian_le (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    {α : ℝ} (hα : 1 < α)
    (hδ1 : ((1 + ε) / (1 - ε)) ^ n - 1 < 1) (c : E) :
    renyiMoment α (sampleD B hB s hs c)
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c) ≤
      ENNReal.ofReal (prestRenyiBound α (((1 + ε) / (1 - ε)) ^ n - 1)) := by
  set r : ℝ := ((1 + ε) / (1 - ε)) ^ n
  have hr1 : 1 ≤ r := one_le_pow₀ ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith))
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hinv_eq : ((1 - ε) / (1 + ε)) ^ n = r⁻¹ := by
    dsimp only [r]
    rw [← inv_pow, inv_div]
  have hlo_ratio : 1 - (r - 1) ≤ ((1 - ε) / (1 + ε)) ^ n := by
    rw [hinv_eq, ← one_div, le_div_iff₀ hr_pos]
    nlinarith [sq_nonneg (r - 1)]
  refine renyiMoment_le_prestRenyiBound hα (sub_nonneg.mpr hr1) hδ1 (fun v => ?_) (fun v => ?_)
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hlo_ratio) _).trans
      (sampleD_ge_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v)
  · simpa only [add_sub_cancel] using
      sampleD_le_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v

/-- **Klein–GPV `SampleD` Rényi divergence bound** ([Prest2017], locator not verified;
[JacksonMiller2026], Lemma 4, p. 13, with exact `1 / (α - 1)` normalization). -/
theorem renyiDiv_sampleD_discreteGaussian_le (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    {α : ℝ} (hα : 1 < α)
    (hδ1 : ((1 + ε) / (1 - ε)) ^ n - 1 < 1) (c : E) :
    PMF.renyiDiv α (sampleD B hB s hs c)
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c) ≤
      ENNReal.ofReal
        (Real.log (prestRenyiBound α (((1 + ε) / (1 - ε)) ^ n - 1)) / (α - 1)) := by
  set δ : ℝ := ((1 + ε) / (1 - ε)) ^ n - 1
  have hr1 : 1 ≤ ((1 + ε) / (1 - ε)) ^ n :=
    one_le_pow₀ ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith))
  have h1 : 1 ≤ prestRenyiBound α δ := one_le_prestRenyiBound hα hδ1
  have hε_nn : 0 ≤ Real.log (prestRenyiBound α δ) / (α - 1) :=
    div_nonneg (Real.log_nonneg h1) (sub_pos.mpr hα).le
  rw [PMF.renyiDiv_le_ofReal_iff hα _ _ hε_nn, mul_div_cancel₀ _ (sub_pos.mpr hα).ne',
    Real.exp_log (zero_lt_one.trans_le h1)]
  exact renyiMoment_sampleD_discreteGaussian_le B hB s hs ε hε0 hε1 hη hα hδ1 c

end Cslib.Algorithms.LatticeReduction
