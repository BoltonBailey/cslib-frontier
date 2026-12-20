/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/ODE/TransferFunction.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.LaplaceTransferFunction

/-!
# The impulse response of an LTI system as a measure

For a real LTI system `ẋ = A x + B u`, `y = C x + D u` (`LTISystem`), the impulse response is the
matrix-valued measure `h = D δ₀ + C exp (t A) B dt` on `[0, ∞)`: the feedthrough passes an impulse
straight through, and the state carries the rest. The function transform of
`CslibFrontier.Foundations.Analysis.ODE.LaplaceTransferFunction` sees only the regular part
`C exp (t A) B` and gives `H - D`
(`Cslib.ForMathlib.LTISystem.laplace_responseKernel_eq_transferFunction_sub`). With the transform of
a measure (`Cslib.ForMathlib.MeasureTheory.Measure.laplace`) the transform of `h` is the transfer
function `H s = C (s I - A)⁻¹ B + D` exactly.

## Representation

`h` is written as a density with respect to the measure `δ₀ + volume`
(`Cslib.ForMathlib.LTISystem.impulseResponse`): `D` at `t = 0`, where `δ₀ + volume` has the atom
`δ₀`, and the response kernel `C exp (t A) B` elsewhere, where only `volume` sees it. Integrating a
function `φ` against it gives `φ 0 • D + ∫ φ t • C exp (t A) B dt`
(`Cslib.ForMathlib.MeasureTheory.Measure.laplace_add_measure` and
`Cslib.ForMathlib.MeasureTheory.Measure.laplace_dirac_zero` for the integrand `exp (-s t)`).

## Main results

* `Cslib.ForMathlib.LTISystem.laplace_impulseResponse`: on the half-plane `re s > ω` of the growth
  bound `|exp (t • A) i j| ≤ M exp (ω t)`, `ℒ[h] s = H s` entrywise.
* `Cslib.ForMathlib.LTISystem.laplace_measureOutput`: for an input that is a measure, `u = v · ν`
  with `ν` s-finite on `[0, ∞)`, the output with zero initial state is the convolution
  `h ⋆ u = D v · ν + (∫_{[0, t]} C exp ((t - τ) A) B v τ dν(τ)) dt`; its transform is
  `H s *ᵥ ℒ[u] s` wherever `ℒ[u]` converges and `re s > ω`. For `ν = volume` the convolution is
  the classical forced response `D u + h ∗ u` of `LTISystem.IsSolutionOn.output_eq_Ici`
  (`Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution_volume`); for `ν = δ_a` it is an
  impulse input.

The output for a measure input is defined by the convolution formula, as for distributional
inputs; this file does not solve the state equation for measure inputs.

## References

* S. Boyd, *EE263: Introduction to Linear Dynamical Systems*, Stanford, lecture notes
  "Linear dynamical systems with inputs & outputs" (Stanford Engineering Everywhere handout
  `13-lin-sys.pdf`), slides 13–6 to 13–8: the impulse response `h(t) = C e^{tA} B + D δ(t)`,
  `H(s) = C (sI - A)⁻¹ B + D` its Laplace transform, and `Y(s) = H(s) U(s)` for zero initial
  state. (Cited from the same handout as the parent file; the formula for `h` with the `D δ`
  term was not re-checked against the slide for this file.)
-/

public section

open Set Matrix NormedSpace MeasureTheory Cslib.ForMathlib.LaplaceTransform
open Cslib.ForMathlib.MeasureTheory.Measure (laplaceConvergent_add_measure_iff
  laplaceConvergent_dirac laplaceConvergent_volume_iff laplace_add_measure laplace_dirac_zero
  laplace_volume)

namespace Cslib.ForMathlib.LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] (S : LTISystem n m p) {M ω : ℝ} {s : ℂ}

/-- The **impulse response** `h = D δ₀ + C exp (t A) B dt` as a density with respect to the
measure `δ₀ + volume`: the feedthrough `D` at `t = 0` and the response kernel `C exp (t A) B`
at `t ≠ 0`. -/
noncomputable def impulseResponse (t : ℝ) : Matrix p m ℝ :=
  if t = 0 then S.D else S.responseKernel t

/-- Off the origin the impulse response is the response kernel. -/
theorem impulseResponse_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    impulseResponse S t = S.responseKernel t := by
  simp [impulseResponse, ht]

/-- At the origin the impulse response is the feedthrough. -/
theorem impulseResponse_zero : impulseResponse S 0 = S.D := by
  simp [impulseResponse]

private theorem eqOn_impulseResponse (i : p) (j : m) :
    EqOn (fun t => (S.responseKernel t i j : ℂ)) (fun t => (impulseResponse S t i j : ℂ))
      (Ioi 0) := fun _ ht => by
  simp [impulseResponse_of_ne_zero S (ne_of_gt ht)]

/-- The entries of the impulse response have convergent transforms on `re s > ω` under the
growth bound `|exp (t • A) i j| ≤ M exp (ω t)` for `t > 0`. -/
theorem laplaceConvergent_impulseResponse
    (hA : ∀ t ∈ Ioi (0 : ℝ), ∀ i j, |exp (t • S.A) i j| ≤ M * Real.exp (ω * t)) (hs : ω < s.re)
    (i : p) (j : m) :
    Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent (Measure.dirac (0 : ℝ) + volume)
      (fun t => (impulseResponse S t i j : ℂ)) s :=
  laplaceConvergent_add_measure_iff.2 ⟨laplaceConvergent_dirac _ _ _,
    laplaceConvergent_volume_iff.2
      ((laplaceConvergent_responseKernel S hA hs i j).congr (eqOn_impulseResponse S i j))⟩

/-- **The transform of the impulse response is the transfer function.** Under the growth bound
`|exp (t • A) i j| ≤ M exp (ω t)` for `t > 0`, for every `s` with `ω < re s` the impulse response
`h = D δ₀ + C exp (t A) B dt` has transform `ℒ[h] s = H s = C (s I - A)⁻¹ B + D`, entrywise and
with the feedthrough included. -/
theorem laplace_impulseResponse
    (hA : ∀ t ∈ Ioi (0 : ℝ), ∀ i j, |exp (t • S.A) i j| ≤ M * Real.exp (ω * t)) (hs : ω < s.re)
    (i : p) (j : m) :
    Cslib.ForMathlib.MeasureTheory.Measure.laplace (Measure.dirac (0 : ℝ) + volume)
        (fun t => (impulseResponse S t i j : ℂ)) s = S.transferFunction s i j := by
  obtain ⟨hδ, hv⟩ := laplaceConvergent_add_measure_iff.1
    (laplaceConvergent_impulseResponse S hA hs i j)
  rw [laplace_add_measure hδ hv, laplace_dirac_zero, laplace_volume,
    ← laplace_congr (eqOn_impulseResponse S i j),
    laplace_responseKernel_eq_transferFunction_sub S hA hs, impulseResponse_zero S]
  ring

variable {S} [Fintype m] {ν : Measure ℝ} [SFinite ν] {v : ℝ → m → ℝ}

/-- **The transfer-function theorem for an input that is a measure.** Let the input be the
measure `u = v · ν`, `ν` s-finite, with transform converging at `s`, and let
`|exp (t • A) i j| ≤ M exp (ω t)` for `t > 0` with `ω < re s`. The output with zero initial state
is the convolution `h ⋆ u` of the impulse response `h = D δ₀ + C exp (t A) B dt` with `u`, the
measure `D v · ν + (∑ j ∫_{[0, t]} v τ j C exp ((t - τ) A) B dν(τ)) dt`. Its transform, the
transform of the impulsive part `D v · ν` plus that of the regular part, is
`H s *ᵥ Cslib.ForMathlib.MeasureTheory.Measure.laplace ν v s`. -/
theorem laplace_measureOutput
    (hv : Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent ν (fun t j => (v t j : ℂ)) s)
    (hA : ∀ t ∈ Ioi (0 : ℝ), ∀ i j, |exp (t • S.A) i j| ≤ M * Real.exp (ω * t)) (hs : ω < s.re)
    (i : p) :
    Cslib.ForMathlib.MeasureTheory.Measure.laplace ν (fun t => (((S.D *ᵥ v t) i : ℝ) : ℂ)) s +
        laplace (fun t => ∑ j, Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution
          (ContinuousLinearMap.mul ℂ ℂ) ν
          (fun τ => (v τ j : ℂ)) (fun τ => (S.responseKernel τ i j : ℂ)) t) s =
      (S.transferFunction s *ᵥ
        Cslib.ForMathlib.MeasureTheory.Measure.laplace ν (fun t j => (v t j : ℂ)) s) i := by
  have hc : ∀ j, LaplaceConvergent (fun t =>
      Cslib.ForMathlib.MeasureTheory.Measure.causalConvolution (ContinuousLinearMap.mul ℂ ℂ) ν
        (fun τ => (v τ j : ℂ)) (fun τ => (S.responseKernel τ i j : ℂ)) t) s := fun j =>
    Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_causalConvolution _ (hv.apply j)
      (laplaceConvergent_responseKernel S hA hs i j)
  have hD : (fun t => (((S.D *ᵥ v t) i : ℝ) : ℂ)) = fun t => ∑ j, (S.D i j : ℂ) • (v t j : ℂ) := by
    funext t
    simp [mulVec, dotProduct]
  rw [laplace_sum fun j _ => hc j, hD,
    Cslib.ForMathlib.MeasureTheory.Measure.laplace_sum fun j _ => (hv.apply j).const_smul _,
    ← Finset.sum_add_distrib]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cslib.ForMathlib.MeasureTheory.Measure.laplace_const_smul,
    Cslib.ForMathlib.MeasureTheory.Measure.laplace_causalConvolution _ (hv.apply j)
      (laplaceConvergent_responseKernel S hA hs i j),
    ContinuousLinearMap.mul_apply', laplace_responseKernel_eq_transferFunction_sub S hA hs,
    Cslib.ForMathlib.MeasureTheory.Measure.laplace_apply hv, smul_eq_mul]
  ring

end Cslib.ForMathlib.LTISystem
