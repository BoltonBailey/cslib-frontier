/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/StateSpace.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Peak-to-peak bounds from the `L¹` norm of the response kernel

For an LTI system `ẋ = A x + B u`, `y = C x + D u` with response kernel `h t = C exp (t A) B`,
the zero-state output is `y t = D u t + ∫₀ᵗ h (t - s) u s ds`
(`LTISystem.IsSolutionOn.output_eq_Ici`). For an input continuous on `[0, t]` with
`|u s j| ≤ U j` there, the entrywise `L¹` norms of the kernel bound the output at time `t`:

  `|y t i| ≤ ∑ⱼ (|D i j| + ∫₀^∞ |h τ i j| dτ) U j`

(`Cslib.ForMathlib.LTISystem.abs_zeroStateOutput_apply_le`). With one input and one output and a
uniform bound on the input over `[0, ∞)`, this gives `sup |y| ≤ (|D| + ‖h‖₁) sup |u|`. The kernel
entries must be integrable on `(0, ∞)`; a certificate that bounds `∫₀^∞ |h τ i j| dτ` also proves
that (`Cslib.LinearAlgebra.L1Cert.sound`).

The bound holds at every time `t ≥ 0` and needs the solution, the continuity of the input and
the input bound only on `[0, t]`. By linearity
it also bounds the difference of the outputs of two solutions with the same initial state by the
same coefficient times a bound on the difference of their inputs
(`Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le`).

## Main results

* `Cslib.ForMathlib.abs_intervalIntegral_mul_le`:
  `|∫₀ᵗ h (t - s) u s ds| ≤ (∫₀^∞ |h|) sup_{[0, t]} |u|`, for an interval-integrable `u`.
* `Cslib.ForMathlib.LTISystem.abs_zeroStateOutput_apply_le`: the entrywise bound on the zero-state
  output.
* `Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_apply_le`: the same for a solution started at
  rest.
* `Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le`: the bound on the difference of
  two outputs.
-/

public section

open Set Matrix MeasureTheory

namespace Cslib.ForMathlib

/-- **The convolution with a bounded input.** If `h` is continuous on `[0, t]` with `|h|`
integrable on `(0, ∞)`, and `|u s| ≤ U` on `[0, t]` for an input `u` interval integrable there,
then `|∫₀ᵗ h (t - s) u s ds| ≤ (∫₀^∞ |h τ| dτ) U`. -/
theorem abs_intervalIntegral_mul_le {h u : ℝ → ℝ} {t U : ℝ} (ht : 0 ≤ t)
    (hh : ContinuousOn h (Icc 0 t)) (hu : IntervalIntegrable u volume 0 t)
    (hU : ∀ s ∈ Icc 0 t, |u s| ≤ U) (hi : IntegrableOn (fun τ => |h τ|) (Ioi 0)) :
    |∫ s in 0..t, h (t - s) * u s| ≤ (∫ τ in Ioi 0, |h τ|) * U := by
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0 ⟨le_rfl, ht⟩)
  have hc : ContinuousOn (fun s => h (t - s)) (Icc 0 t) :=
    hh.comp (continuousOn_const.sub continuousOn_id) fun s hs =>
      ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  calc |∫ s in 0..t, h (t - s) * u s| ≤ ∫ s in 0..t, |h (t - s) * u s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in 0..t, |h (t - s)| * U := by
        refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs => ?_
        · exact (hu.continuousOn_mul (by rwa [uIcc_of_le ht])).abs
        · exact (hc.abs.mul continuousOn_const).intervalIntegrable_of_Icc ht
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hU s hs) (abs_nonneg _)
    _ = (∫ τ in 0..t, |h τ|) * U := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_left (fun τ => |h τ|), sub_self, sub_zero]
    _ ≤ (∫ τ in Ioi 0, |h τ|) * U := by
        refine mul_le_mul_of_nonneg_right ?_ hU0
        rw [intervalIntegral.integral_of_le ht]
        exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          Ioc_subset_Ioi_self.eventuallySubset

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
  (S : LTISystem n m p)

/-- **The pointwise zero-state output bound.** Let the input `u` be continuous on `[0, t]` with
`|u s j| ≤ U j` there, and let every kernel entry `h τ i j` be integrable on `(0, ∞)`. Then the
zero-state output `D u t + ∫₀ᵗ h (t - s) u s ds` at output `i` is at most
`∑ⱼ (|D i j| + ∫₀^∞ |h τ i j| dτ) U j` in absolute value. -/
theorem abs_zeroStateOutput_apply_le {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) {U : m → ℝ} (hU : ∀ s ∈ Icc 0 t, ∀ j, |u s j| ≤ U j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) :
    |(S.D *ᵥ u t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u s) i| ≤
      ∑ j, (|S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j|) * U j := by
  have hk : ∀ j, Continuous fun τ => S.responseKernel τ i j := fun j =>
    S.continuous_responseKernel_apply i j
  have huj : ∀ j, ContinuousOn (fun s => u s j) (Icc 0 t) := fun j =>
    (continuous_apply j).comp_continuousOn hu
  have hint : ∀ j, IntervalIntegrable (fun s => S.responseKernel (t - s) i j * u s j) volume 0 t :=
    fun j => (((hk j).comp (continuous_const.sub continuous_id)).continuousOn.mul
      (huj j)).intervalIntegrable_of_Icc ht
  have hvec : IntervalIntegrable (fun s => S.responseKernel (t - s) *ᵥ u s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    have hK : Continuous fun s => S.responseKernel (t - s) := continuous_pi fun a =>
      continuous_pi fun b =>
        (S.continuous_responseKernel_apply a b).comp (continuous_const.sub continuous_id)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hK.continuousOn.domRestrict.matrix_mulVec hu.domRestrict)
  have happ : (∫ s in 0..t, S.responseKernel (t - s) *ᵥ u s) i =
      ∑ j, ∫ s in 0..t, S.responseKernel (t - s) i j * u s j := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p => ℝ) i).intervalIntegral_comp_comm
      hvec
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [← h, ← intervalIntegral.integral_finsetSum fun j _ => hint j]
    rfl
  have hD : |(S.D *ᵥ u t) i| ≤ ∑ j, |S.D i j| * U j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hU t ⟨ht, le_rfl⟩ j) (abs_nonneg _)
  have hC : |∑ j, ∫ s in 0..t, S.responseKernel (t - s) i j * u s j| ≤
      ∑ j, (∫ τ in Ioi 0, |S.responseKernel τ i j|) * U j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      abs_intervalIntegral_mul_le ht (hk j).continuousOn ((huj j).intervalIntegrable_of_Icc ht)
        (fun s hs => hU s hs j) (hi j).abs)
  rw [Pi.add_apply, happ]
  refine (abs_add_le _ _).trans ((add_le_add hD hC).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {S} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ}

omit [Fintype p] in
/-- **The output bound for a solution started at rest.** If `x` solves the state equation on
`[0, t]` with an input continuous there, `x 0 = 0`, and `|u s j| ≤ U j` on `[0, t]`, then the
output `y t = C x t + D u t` at `i` satisfies
`|y t i| ≤ ∑ⱼ (|D i j| + ∫₀^∞ |h τ i j| dτ) U j`. A solution on `[0, ∞)` restricts with
`IsSolutionOn.mono Icc_subset_Ici_self`. -/
theorem IsSolutionOn.abs_output_apply_le [Finite p] {t : ℝ} (hx : S.IsSolutionOn u x (Icc 0 t))
    (hu : ContinuousOn u (Icc 0 t)) (hx₀ : x 0 = 0) {U : m → ℝ}
    (hU : ∀ s ∈ Icc 0 t, ∀ j, |u s j| ≤ U j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) (ht : 0 ≤ t) :
    |(S.C *ᵥ x t + S.D *ᵥ u t) i| ≤
      ∑ j, (|S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j|) * U j := by
  have := Fintype.ofFinite p
  rw [hx.output_eq hu ⟨ht, le_rfl⟩, hx₀, mulVec_zero, mulVec_zero, zero_add]
  exact abs_zeroStateOutput_apply_le S ht hu hU i hi

omit [DecidableEq n] [Fintype p] in
/-- The difference of two solutions solves the state equation for the difference of the
inputs. -/
private theorem IsSolutionOn.sub {u' : ℝ → m → ℝ} {x' : ℝ → n → ℝ} {s : Set ℝ}
    (hx : S.IsSolutionOn u x s) (hx' : S.IsSolutionOn u' x' s) :
    S.IsSolutionOn (u - u') (x - x') s := fun t ht => by
  have h := HasDerivWithinAt.sub (hx t ht) (hx' t ht)
  rwa [show S.A *ᵥ x t + S.B *ᵥ u t - (S.A *ᵥ x' t + S.B *ᵥ u' t) =
    S.A *ᵥ (x - x') t + S.B *ᵥ (u - u') t by simp only [Pi.sub_apply, mulVec_sub]; abel] at h

omit [Fintype p] in
/-- **The output difference for solutions from the same state.** If `x` and `x'` solve the
state equation on `[0, t]` for inputs `u`, `u'` continuous there, start from the same state,
and `|u s j - u' s j| ≤ U j` on `[0, t]`, then their outputs at `t` and `i` differ by at most
`∑ⱼ (|D i j| + ∫₀^∞ |h τ i j| dτ) U j`. -/
theorem IsSolutionOn.abs_output_sub_apply_le [Finite p] {u' : ℝ → m → ℝ} {x' : ℝ → n → ℝ}
    {t : ℝ} (hx : S.IsSolutionOn u x (Icc 0 t)) (hx' : S.IsSolutionOn u' x' (Icc 0 t))
    (hu : ContinuousOn u (Icc 0 t)) (hu' : ContinuousOn u' (Icc 0 t)) (hx₀ : x 0 = x' 0)
    {U : m → ℝ} (hU : ∀ s ∈ Icc 0 t, ∀ j, |u s j - u' s j| ≤ U j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) (ht : 0 ≤ t) :
    |(S.C *ᵥ x t + S.D *ᵥ u t) i - (S.C *ᵥ x' t + S.D *ᵥ u' t) i| ≤
      ∑ j, (|S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j|) * U j := by
  simpa only [Pi.sub_apply, mulVec_sub, Pi.add_apply, add_sub_add_comm] using
    IsSolutionOn.abs_output_apply_le (IsSolutionOn.sub hx hx') (hu.sub hu') (by simp [hx₀]) hU i
      hi ht

end LTISystem

end Cslib.ForMathlib
