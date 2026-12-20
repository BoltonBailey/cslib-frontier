/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/LaplaceTransform.lean`)

public import CslibFrontier.Foundations.Analysis.LaplaceTransform.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convolution

/-!
# The convolution theorem for the Laplace transform

For a continuous bilinear pairing `L : E →L[ℂ] F →L[ℂ] G` the **causal convolution** of
`f : ℝ → E` and `g : ℝ → F` is `causalConvolution L f g t = ∫ τ in 0..t, L (f (t - τ)) (g τ)`
(`Cslib.ForMathlib.LaplaceTransform.causalConvolution`). The pairing lets a matrix kernel act on
a vector input, as in the output formula `y = D u + ∫ τ in 0..t, h (t - τ) u τ` of an LTI system.

**The convolution theorem** (`Cslib.ForMathlib.LaplaceTransform.laplace_causalConvolution`):
wherever the Laplace transforms of `f` and `g` both converge (absolutely, as always here), so does
that of the causal convolution, and
`laplace (causalConvolution L f g) s = L (laplace f s) (laplace g s)`. No continuity or growth
hypothesis is needed beyond convergence at `s`.

It is the case `μ = volume` of the convolution theorem for a measure and a function below,
through `Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution_volume`, which agrees with
`causalConvolution` on `(0, ∞)`; the transforms see only those values (`LaplaceConvergent.congr`,
`laplace_congr`).

**Convolution of a measure with a function.** For a measure `μ` and densities `f`, the causal
convolution of the measure `f · μ` with `g` is
`causalConvolution L μ f g t = ∫ τ in Icc 0 t, L (f τ) (g (t - τ)) ∂μ`
(`Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution`); the closed interval counts atoms of
`μ`, so `δ_a ⋆ g` is the delay `t ↦ g (t - a)` for `t ≥ a`. Its transform is
`L (laplace μ f s) (laplace g s)` for s-finite `μ`
(`Cslib.ForMathlib.MeasureTheory.Measure.laplace_causalConvolution`). The proof reduces to
Mathlib's convolution over `ℝ` (`MeasureTheory.convolution`), with respect to `μ` restricted to
`[0, ∞)`, of the damped density `exp (-s t) • f t` and the damped causal extension
`(Ici 0).indicator (exp (-s t) • g t)`, and Mathlib's `MeasureTheory.integral_convolution`
(Fubini). For `μ = volume` it is the causal convolution of functions
(`Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution_volume`).

## Main definitions

* `Cslib.ForMathlib.LaplaceTransform.causalConvolution L f g t = ∫ τ in 0..t, L (f (t - τ)) (g τ)`.
* `Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution L μ f g t =`
  `∫ τ in Icc 0 t, L (f τ) (g (t - τ)) ∂μ`.

## Main results

* `Cslib.ForMathlib.LaplaceTransform.laplaceConvergent_causalConvolution`,
  `Cslib.ForMathlib.LaplaceTransform.laplace_causalConvolution`.
* `Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_causalConvolution`,
  `Cslib.ForMathlib.MeasureTheory.Measure.laplace_causalConvolution`,
  `Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution_volume`.

## References

* [Widder1941], Chapter II, §12, Definition 12 and Theorem 12.1a, pp. 91–92: for scalar
  `a`, `b` integrable on every `(0, R)`, the resultant `c(t) = ∫₀^t a(t - u) b(u) du` satisfies
  `∫₀^∞ e^{-s₀t} a(t) dt · ∫₀^∞ e^{-s₀t} b(t) dt = ∫₀^∞ e^{-s₀t} c(t) dt` when both factors
  converge absolutely, and then the right side converges absolutely. Compare
  `laplace_causalConvolution` and `laplaceConvergent_causalConvolution`, which pair
  vector-valued functions by a bilinear map and use Bochner integrals. Widder derives it from the
  Laplace–Stieltjes product theorem (§11, Theorem 11.5, p. 88); Theorems 12.1b and 12.1c, p. 92,
  weaken absolute convergence, which is not done here.
* S. Boyd, *EE263: Introduction to Linear Dynamical Systems*, Stanford, lecture notes
  "Linear dynamical systems with inputs & outputs" (Stanford Engineering Everywhere handout
  `13-lin-sys.pdf`), slide 13–8: with zero initial state `Y(s) = H(s) U(s)` and `y = h ∗ u`, the
  convolution theorem for the matrix-valued kernel of an LTI system.
-/

public section

open MeasureTheory Set

open scoped Convolution

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace Cslib.ForMathlib.LaplaceTransform

/-- The **causal convolution** `t ↦ ∫ τ in 0..t, L (f (t - τ)) (g τ)` of `f` and `g` with respect
to a continuous bilinear pairing `L`. For `t ≥ 0` it uses only the values of `f` and `g` on
`[0, t]`. -/
@[expose] def causalConvolution (L : E →L[ℂ] F →L[ℂ] G) (f : ℝ → E) (g : ℝ → F) (t : ℝ) : G :=
  ∫ τ in 0..t, L (f (t - τ)) (g τ)

end Cslib.ForMathlib.LaplaceTransform

variable (L : E →L[ℂ] F →L[ℂ] G) {f : ℝ → E} {g : ℝ → F} {s : ℂ}

/-! ### Convolution of a measure with a function -/

namespace Cslib.ForMathlib.MeasureTheory.Measure

open _root_.MeasureTheory.Measure

/-- The **causal convolution of the measure `f · μ` with the function `g`**,
`t ↦ ∫ τ in Icc 0 t, L (f τ) (g (t - τ)) ∂μ`, with respect to a continuous bilinear pairing `L`.
The closed interval counts atoms of `μ` at both ends: for `μ = δ₀` it is `L (f 0) (g t)`, the
response of a feedthrough to an impulse. -/
@[expose] def causalConvolution (μ : Measure ℝ) (f : ℝ → E) (g : ℝ → F) (t : ℝ) : G :=
  ∫ τ in Icc 0 t, L (f τ) (g (t - τ)) ∂μ

variable {μ : Measure ℝ}

/-- The causal convolution with a measure in terms of Mathlib's convolution of the damped
density on `[0, ∞)` with the damped causal extension of `g`. -/
private theorem convolution_indicator_eq_measure (t : ℝ) :
    ((fun τ : ℝ => Complex.exp (-s * τ) • f τ) ⋆[L, μ.restrict (Ici 0)]
        (Ici (0 : ℝ)).indicator fun u : ℝ => Complex.exp (-s * u) • g u) t =
      (Ici (0 : ℝ)).indicator
        (fun t => Complex.exp (-s * t) • causalConvolution L μ f g t) t := by
  rw [convolution_def]
  have h : (fun τ : ℝ => L (Complex.exp (-s * τ) • f τ)
      ((Ici (0 : ℝ)).indicator (fun u : ℝ => Complex.exp (-s * u) • g u) (t - τ))) =
      (Iic t).indicator fun τ => Complex.exp (-s * t) • L (f τ) (g (t - τ)) := by
    funext τ
    by_cases hτ : τ ≤ t
    · rw [indicator_of_mem (show t - τ ∈ Ici (0 : ℝ) from sub_nonneg.2 hτ),
        indicator_of_mem (show τ ∈ Iic t from hτ), map_smul, map_smul,
        smul_apply, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [indicator_of_notMem (show t - τ ∉ Ici (0 : ℝ) by simpa using hτ),
        indicator_of_notMem (show τ ∉ Iic t from hτ), map_zero]
  rw [h, integral_indicator measurableSet_Iic, restrict_restrict measurableSet_Iic,
    Iic_inter_Ici, integral_smul]
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), causalConvolution]
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht), Icc_eq_empty (by simpa using ht),
      restrict_empty, integral_zero_measure, smul_zero]

variable {f : ℝ → E} {g : ℝ → F}

/-- **For Lebesgue measure, the convolution with a measure is the causal convolution of
functions**: `causalConvolution L volume f g t = LaplaceTransform.causalConvolution L.flip g f t`
for `t ≥ 0`. -/
theorem causalConvolution_volume {t : ℝ} (ht : 0 ≤ t) :
    causalConvolution L volume f g t = LaplaceTransform.causalConvolution L.flip g f t := by
  rw [causalConvolution, LaplaceTransform.causalConvolution, intervalIntegral.integral_of_le ht,
    integral_Icc_eq_integral_Ioc]
  rfl

/-- **Convergence of the transform of a causal convolution with a measure.** If the transforms
of `f · μ` and of `g` converge at `s`, so does that of their causal convolution. -/
theorem laplaceConvergent_causalConvolution [SFinite μ] (hf : LaplaceConvergent μ f s)
    (hg : LaplaceTransform.LaplaceConvergent g s) :
    LaplaceTransform.LaplaceConvergent (causalConvolution L μ f g) s := by
  have hg' := (integrable_indicator_iff measurableSet_Ici).2
    (laplaceConvergent_volume_iff.2 hg)
  have h := (Integrable.convolution_integrand L (ν := μ.restrict (Ici 0)) (μ := volume) hf
    hg').integral_prod_left
  rw [← laplaceConvergent_volume_iff, LaplaceConvergent,
    ← integrable_indicator_iff measurableSet_Ici]
  exact h.congr (ae_of_all _ (convolution_indicator_eq_measure L))

/-- **The convolution theorem for a measure and a function.** If the transforms of `f · μ` and
of `g` converge at `s`, then
`laplace (causalConvolution L μ f g) s = L (laplace μ f s) (laplace g s)`. -/
theorem laplace_causalConvolution [SFinite μ] [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace G] (hf : LaplaceConvergent μ f s)
    (hg : LaplaceTransform.LaplaceConvergent g s) :
    LaplaceTransform.laplace (causalConvolution L μ f g) s =
      L (laplace μ f s) (LaplaceTransform.laplace g s) := by
  have hg' := (integrable_indicator_iff measurableSet_Ici).2
    (laplaceConvergent_volume_iff.2 hg)
  have h := integral_convolution (L := L) (ν := μ.restrict (Ici 0)) (μ := volume) hf hg'
  simp_rw [convolution_indicator_eq_measure, integral_indicator measurableSet_Ici] at h
  rw [← laplace_volume, ← laplace_volume]
  exact h

end Cslib.ForMathlib.MeasureTheory.Measure

/-! ### Convolution of functions -/

namespace Cslib.ForMathlib.LaplaceTransform

open Cslib.ForMathlib.MeasureTheory.Measure (causalConvolution_volume laplaceConvergent_volume_iff
  laplace_volume)

/-- **Convergence of the transform of a causal convolution.** If the Laplace transforms of `f`
and `g` converge at `s`, so does that of their causal convolution. -/
theorem laplaceConvergent_causalConvolution (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : LaplaceConvergent (causalConvolution L f g) s :=
  (ForMathlib.MeasureTheory.Measure.laplaceConvergent_causalConvolution L.flip
    (laplaceConvergent_volume_iff.2 hg) hf).congr fun t ht => by
      rw [causalConvolution_volume _ (le_of_lt ht), ContinuousLinearMap.flip_flip]

/-- **The convolution theorem.** If the Laplace transforms of `f` and `g` converge at `s`, then
`laplace (causalConvolution L f g) s = L (laplace f s) (laplace g s)`. -/
theorem laplace_causalConvolution [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (causalConvolution L f g) s = L (laplace f s) (laplace g s) := by
  rw [laplace_congr (g := ForMathlib.MeasureTheory.Measure.causalConvolution L.flip volume g f)
      fun t ht => by rw [causalConvolution_volume _ (le_of_lt ht), ContinuousLinearMap.flip_flip],
    ForMathlib.MeasureTheory.Measure.laplace_causalConvolution L.flip
      (laplaceConvergent_volume_iff.2 hg) hf, laplace_volume]
  rfl

end Cslib.ForMathlib.LaplaceTransform

end
