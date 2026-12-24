/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Checked continuous-time flows and the `MAX` replicator example

This module exercises the continuous-time model of
`CslibFrontier.Computability.Complexity.Classes.ContinuousTime`
([Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002]) in three parts:

1. **A concrete input-reading analytic flow in `CLOGAC0` (and hence `CLOG` and `CP`).**
   The language `firstBitLang := {w : List Bool | w.headD false = true}` is decided by the
   1-dimensional linear relaxation ODE `x'(t) = u(w) - x(t)` starting at `x(0) = 1 / 2`, with
   `u(w) = 1` when `w ∈ firstBitLang` and `u(w) = 0` otherwise. We verify every requirement of
   `ContinuousTimeSystem`: `IsElementaryFamily`, uniform parameter/state/speed/Jacobian-`ℓ₁`,
   spectral, and precision bounds, `LogspaceUniformAC 0` uniformity of the vector field, parameter
   extraction, initialization, and quantized threshold decoder (`thresholdBits`), ODE uniqueness and
   full-dimensional exponential attraction on `Metric.closedBall (attractor w) 1`, Hurwitz stability
   of the Jacobian `[-1]` (`τ_ref = 1`), and normalized halting time `≤ log 2 ≤ log (|w| + 2)`.

2. **Negative anti-fast-clock, uniformity, and precision checks.**
   We prove both syntactic `IsElementaryFamily` rejections (multiplying `u - x` by `1 + u²` or by
   `k + 1`) and semantic `ContinuousTimeSystem` rejections blocking auxiliary exponential state
   clocks, exponential parameter clocks (including additive zero-trajectory and nonlinear
   parameter-speedup variants), unbounded attractor spectral rates, gated state-sum / high-gain
   feedforward readout clocks `r' = (∑ x_j) z - r` (via `exists_jacobianL1Bound`, even when all
   attractor eigenvalues equal `-1`), `AC⁰` initialization loading of `PARITY` (via
   `ac0Discipline.initClass = LogspaceUniformAC 0`), coarse precision radii `≥ 1 / 2`, vanishing
   precision radii `≤ 1 / 2 ^ (L + 3)` (via `exists_precisionLowerBound`), and vanishing
   threshold-readout margins (both `precision w = 1 / 2 - 1 / 2 ^ (L + 3)` with `{0, 1}` attractors
   and constant `precision w = 1 / 4` with attractors at `1 / 2 ± (1 / 4 + 1 / 2 ^ (L + 3))`, via
   the uniform readout buffer in `ComputesFun`).

3. **The maximum-finding (`MAX`) replicator flow.**
   For an instance `a : MaxInstance` (a list of `m ≥ 2` positive integers with a unique maximum
   index `a.maxIdx`), we formalize the replicator vector field
   `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)` from [BenHurSiegelmannFishman2002]. We prove
   unconditionally for all `MaxInstance`:
   * `isElementaryFamily_maxVectorField` and `hasFormulaDepth_ac0_maxVectorField`;
   * `isIntegralCurveOn_maxFlow` and `attractsExponentiallyOn_maxBasin`: the exact closed-form flow
     `maxFlow` solves the ODE for arbitrary initial states in the full-dimensional basin
     `maxBasin c k` (which contains both `openSimplex m` and an open ball around
     `Pi.single k 1`), establishing forward invariance and exponential attraction unconditionally;
   * `jacobianMatrix_max`, `mem_spectrum_maxJacobian_iff`, `isHurwitz_maxJacobian`, and
     `characteristicTime_maxRefJacobian`: the Jacobian at every attractor `Pi.single k 1` is
     block-triangular with eigenvalues `{c_i - c_k | i ≠ k} ∪ {-c_k}`, hence
     `Cslib.ForMathlib.Matrix.IsHurwitz` on every instance with `τ_ref = 1` at `[1, 2]`;
   * `haltingTime_maxTrajectory_le` and `le_haltingTime_maxTrajectory_unitGap`: the halting time
     into `Metric.closedBall (Pi.single k 1) (1 / 4)` is `≤ log (4 * m)` whenever the gap is `≥ 1`
     and `≥ log (3 * (m - 1))` on unit-gap instances `[1, ..., 1, 2]` (`m ≥ 2`);
   * `boundedMaxIndex_mem_FCLOG`, `maxIndex_mem_FCLOG`, and `maxZeroLang_mem_CLOG`: discharging all
     five `LogspaceUniformNC 1` circuit-compilation obligations via `MaxUniformity` yields
     unconditional `MAX ∈ FCLOG` and decision `MAX ∈ CLOG` for both bounded-entry
     (`BoundedMaxInstance B`, `2 ≤ B`, feeding raw `a.entries` directly into the replicator ODE)
     and arbitrary-bit-width (`MaxInstance`, precomputing the unique-maximum indicator in
     `nc1Discipline.paramClass = LogspaceUniformNC 1` into `{2, 3}` via `maxIndicatorParams`)
     inputs, as well as `boundedMaxZeroLang_mem_CLOG`.

## Main definitions

* `Cslib.Complexity.ContinuousTime.firstBitLang`: bitstrings whose first bit is `true`.
* `Cslib.Complexity.ContinuousTime.MaxInstance`, `BoundedMaxInstance`: integer `MAX` instances.
* `Cslib.Complexity.ContinuousTime.openSimplex`, `maxVectorField`, `maxFlowDenom`, `maxFlow`,
  `maxBasin`, `maxTrajectory`, `maxJacobian`, `maxRefInstance`, `maxReadout`.

## Main results

* `Cslib.Complexity.ContinuousTime.firstBitLang_mem_CLOGAC0`: `firstBitLang ∈ CLOGAC0 encBits`.
* `Cslib.Complexity.ContinuousTime.not_isElementaryFamily_paramScaledFirstBitField`,
  `not_isElementaryFamily_sizeScaledFirstBitField`, `no_system_with_exp_auxClock`,
  `no_system_with_exp_paramClock`, `no_system_with_unbounded_spectralRate`,
  `no_system_with_gated_readoutClock`, `no_ac0_system_with_parity_init`,
  `no_system_with_unbounded_precision`, `no_system_with_vanishing_precision`,
  `no_system_with_vanishing_precisionMargin`, `no_system_with_vanishing_attractorMargin`: negative
  anti-fast-clock, uniformity, precision, and readout-margin checks.
* `Cslib.Complexity.ContinuousTime.isElementaryFamily_maxVectorField`,
  `hasFormulaDepth_ac0_maxVectorField`, `isIntegralCurveOn_maxFlow`,
  `attractsExponentiallyOn_maxBasin`, `jacobianMatrix_max`, `isHurwitz_maxJacobian`,
  `characteristicTime_maxRefJacobian`, `characteristicTime_maxRefIndicatorJacobian`,
  `haltingTime_maxTrajectory_le`, `le_haltingTime_maxTrajectory_unitGap`,
  `maxReadout_eq_of_mem_closedBall`, `boundedMaxIndex_mem_FCLOG`, `maxIndex_mem_FCLOG`,
  `maxZeroLang_mem_CLOG`, `boundedMaxZeroLang_mem_CLOG`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: `LogspaceUniformAC 0` wrappers for `firstBitLang` -/

private theorem bitComputableIn_AC0_of_head {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂) :
    BitComputableIn (LogspaceUniformAC 0) encBits encOut f := by
  let lut : Option Bool → List Bool
    | none => encOut (f [])
    | some false => encOut (f [false])
    | some true => encOut (f [true])
  let M := max (lut none).length (max (lut (some false)).length (lut (some true)).length)
  have heq (w : List Bool) : encOut (f w) = lut w.head? := by
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> exact congrArg encOut (hdep _ _ rfl)
  have hlen (w : List Bool) : (encOut (f w)).length ≤ M := by
    rw [heq w]
    cases w.head? with
    | none => exact le_max_left _ _
    | some b =>
      cases b with
      | false => exact (le_max_left _ _).trans (le_max_right _ _)
      | true => exact (le_max_right _ _).trans (le_max_right _ _)
  have hquery (Q : List Bool → ℕ → Bool) (hQ : ∀ l j, Q l j = true → j < l.length) :
      ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
        w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) ∈
        LogspaceUniformAC 0 := by
    have hlang : ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
        w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) =
        {w | ∃ (j : Fin M) (x : List Bool),
          w = encProd encUnary encBits (j.val, x) ∧ Q (lut x.head?) j.val = true} := by
      ext w
      refine ⟨fun ⟨x, j, h1, h2⟩ => ⟨⟨j, (hQ _ _ h2).trans_le (hlen x)⟩, x, h1, ?_⟩,
        fun ⟨j, x, h1, h2⟩ => ⟨x, j.val, h1, ?_⟩⟩ <;> simpa [heq x] using h2
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_prefixBits M fun j ob => Q (lut ob) j.val
  refine ⟨⟨fun _ => M, by fun_prop, hlen⟩, ?_, ?_⟩
  · have hbit : outputBitLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ (encOut (f x)).getD j false = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, List.getD_eq_getElem?_getD,
        Option.getD_eq_iff, Bool.false_eq_true, and_false, or_false]
    rw [hbit]
    exact hquery (fun l j => l.getD j false) fun l j hj => by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)] at hj
      cases hj
  · have hlenL : outputLenLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ decide (j < (encOut (f x)).length) = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, decide_eq_true_eq]
    rw [hlenL]
    exact hquery (fun l j => decide (j < l.length)) fun _ _ h => of_decide_eq_true h

private theorem bitComputableIn_AC0_const_unary {β : Type} (encOut : β ↪ List Bool) (c : β) :
    BitComputableIn (LogspaceUniformAC 0) encUnary encOut (fun _ : ℕ => c) := by
  let w0 := encOut c
  let M := w0.length
  refine ⟨⟨fun _ => M, by fun_prop, fun _ => le_rfl⟩, ?_, ?_⟩
  · have hlang : outputBitLanguage encUnary encOut (fun _ : ℕ => c) =
        {w | ∃ (j : Fin M) (k : ℕ),
          w = encProd encUnary encUnary (j.val, k) ∧ w0.getD j.val false = true} := by
      ext w
      refine ⟨fun ⟨k, j, h1, h2⟩ => ?_, fun ⟨j, k, h1, h2⟩ => ?_⟩
      · have hlt : j < M := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at h2
          cases h2
        exact ⟨⟨j, hlt⟩, k, h1, by simp [w0, List.getD_eq_getElem?_getD, h2]⟩
      · exact ⟨k, j.val, h1, by
          simpa [w0, List.getD_eq_getElem?_getD, Option.getD_eq_iff] using h2⟩
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_prefixUnary M fun j => w0.getD j.val false
  · have hlang : outputLenLanguage encUnary encOut (fun _ : ℕ => c) =
        {w | ∃ (j : Fin M) (k : ℕ),
          w = encProd encUnary encUnary (j.val, k) ∧ (fun _ : Fin M => true) j = true} := by
      ext w
      exact ⟨fun ⟨k, j, h1, h2⟩ => ⟨⟨j, h2⟩, k, h1, rfl⟩,
        fun ⟨j, k, h1, _⟩ => ⟨k, j.val, h1, j.isLt⟩⟩
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_prefixUnary M fun _ => true

/-! ### Part 2: Concrete simple analytic flow (`firstBitLang ∈ CLOGAC0`) -/

/-- Non-trivial input-reading decision problem: bitstrings whose first bit is `true`. -/
@[expose] def firstBitLang : Set (List Bool) :=
  {w | w.headD false = true}

private def firstBitField (_k : ℕ) : VectorFieldFormula 1 1 :=
  fun _ => VectorFieldExpr.sub (.param 0) (.var 0)

private theorem evalField_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    evalField (firstBitField k) u x 0 = (u 0 : ℝ) - x 0 := by
  simp [evalField, firstBitField, VectorFieldExpr.eval]

private theorem isElementaryFamily_firstBitField : IsElementaryFamily firstBitField where
  exists_constSet := ⟨∅, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [firstBitField, VectorFieldExpr.consts]⟩
  exists_degBound := ⟨1, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    total_degree⟩
  exists_coeffBound := ⟨1, by norm_num, fun _ i m => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    split_ifs <;> norm_num⟩
  noParamMul _ i := by
    rw [Fin.fin_one_eq_zero i]
    simpa [firstBitField, VectorFieldExpr.toMvPolynomial] using
      noParamMultiplier_param_sub_var (0 : Fin 1) (0 : Fin 1)

private def firstBitParams (w : List Bool) : Fin 1 → ℚ :=
  fun _ => if w.headD false then 1 else 0

private def firstBitInit (_w : List Bool) : Fin 1 → ℚ :=
  fun _ => 1 / 2

private def firstBitAttractor (w : List Bool) : Fin 1 → ℝ :=
  fun _ => (firstBitParams w 0 : ℝ)

private noncomputable def linearRelax (u : Fin 1 → ℚ) (x₀ : Fin 1 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  fun _ => (u 0 : ℝ) + (x₀ 0 - (u 0 : ℝ)) * Real.exp (-t)

private theorem isIntegralCurveOn_linearRelax (k : ℕ) (u : Fin 1 → ℚ) (x₀ : Fin 1 → ℝ) :
    IsIntegralCurveOn (linearRelax u x₀) (fun _ => evalField (firstBitField k) u) (Set.Ici 0) := by
  intro t _
  refine (hasDerivAt_pi.mpr fun i => ?_).hasDerivWithinAt
  dsimp only
  rw [Fin.fin_one_eq_zero i, evalField_firstBitField]
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  exact ((hexp.const_mul (x₀ 0 - (u 0 : ℝ))).const_add (u 0 : ℝ)).congr_deriv
    (by simp only [linearRelax]; ring)

private theorem attracts_firstBit (w : List Bool) :
    AttractsExponentiallyOn (evalField (firstBitField 1) (firstBitParams w))
      (Metric.closedBall (firstBitAttractor w) 1) (firstBitAttractor w) where
  region_mem_nhds := Metric.closedBall_mem_nhds _ zero_lt_one
  fixedPoint := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [evalField_firstBitField, firstBitAttractor]
  forwardInvariant x₀ hx₀ := by
    have hzero : linearRelax (firstBitParams w) x₀ 0 = x₀ := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [linearRelax]
    have hsol := isIntegralCurveOn_linearRelax 1 (firstBitParams w) x₀
    refine ⟨linearRelax (firstBitParams w) x₀, hzero, hsol, fun t ht => ?_, fun _ h0 hη =>
      eqOn_Ici_of_contDiff (contDiff_evalField (firstBitField 1) (firstBitParams w))
        hη hsol (h0.trans hzero.symm)⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₀ ⊢
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hinit : |x₀ 0 - (firstBitParams w 0 : ℝ)| ≤ 1 := by
      simpa [firstBitAttractor] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hx₀ 0
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, add_sub_cancel_left,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    nlinarith [Real.exp_pos (-t)]
  exponential x₀ _ γ h0 hγ := by
    refine ⟨|x₀ 0 - (firstBitParams w 0 : ℝ)|, 1, abs_nonneg _, zero_lt_one, fun t ht => ?_⟩
    have heq := eqOn_Ici_of_contDiff (contDiff_evalField (firstBitField 1) (firstBitParams w))
      hγ (isIntegralCurveOn_linearRelax 1 (firstBitParams w) x₀)
      (by ext i; rw [Fin.fin_one_eq_zero i]; simp [h0, linearRelax]) ht
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    intro i
    rw [Fin.fin_one_eq_zero i, heq]
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, add_sub_cancel_left,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t)), neg_one_mul, le_refl]

private theorem jacobianMatrix_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    jacobianMatrix (evalField (firstBitField k) u) x =
      Matrix.diagonal (fun _ : Fin 1 => (-1 : ℝ)) := by
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
  have hfd : HasFDerivAt (evalField (firstBitField k) u) L x := by
    rw [hasFDerivAt_pi]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hfn : (fun y : Fin 1 → ℝ => evalField (firstBitField k) u y 0) =
        fun y => (u 0 : ℝ) - y 0 := funext fun y => evalField_firstBitField k u y
    rw [hfn]
    exact ((hasFDerivAt_const (u 0 : ℝ) x).sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
      ).congr_fderiv (by simp)
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, jacobianMatrix_apply, hfd.fderiv]
  simp [L]

private noncomputable def firstBitSystem : ContinuousTimeSystem encBits encBool ac0Discipline where
  shape := fun _ => 1
  dim := fun _ => 1
  dim_pos := fun _ => zero_lt_one
  dim_poly := by fun_prop
  paramDim := fun _ => 1
  paramDim_poly := by fun_prop
  params := firstBitParams
  exists_paramBound := ⟨1, fun w j => by
    rw [Fin.fin_one_eq_zero j]
    dsimp [firstBitParams]
    split_ifs <;> norm_num⟩
  field := firstBitField
  elementary := isElementaryFamily_firstBitField
  shape_uniform := bitComputableIn_AC0_of_head encUnary (fun _ => 1) fun _ _ _ => rfl
  params_uniform := bitComputableIn_AC0_of_head encRatList (fun w => List.ofFn (firstBitParams w))
    fun _ _ h => by simp [firstBitParams, h]
  field_uniform := bitComputableIn_AC0_const_unary encFieldSpec ⟨1, 1, firstBitField 1⟩
  formula_depth := ⟨2, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [ac0Discipline, firstBitField, VectorFieldExpr.sub, VectorFieldExpr.depth]⟩
  init := firstBitInit
  init_uniform := bitComputableIn_AC0_of_head encRatList (fun w => List.ofFn (firstBitInit w))
    fun _ _ _ => rfl
  attractor := firstBitAttractor
  region := fun w => Metric.closedBall (firstBitAttractor w) 1
  init_mem_region w := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [Pi.sub_apply, firstBitInit, firstBitAttractor, firstBitParams, Real.norm_eq_abs]
    cases w.headD false <;> norm_num
  attracts := attracts_firstBit
  precision := fun _ => 1 / 4
  precision_lt_half := fun _ => by norm_num
  exists_precisionLowerBound := ⟨1 / 4, by norm_num, fun _ => le_rfl⟩
  trajectory w := linearRelax (firstBitParams w) fun i => (firstBitInit w i : ℝ)
  trajectory_init w := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [linearRelax]
  trajectory_isIntegralCurveOn w := isIntegralCurveOn_linearRelax 1 (firstBitParams w) _
  exists_stateBound := ⟨1, fun w t ht => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hexp1 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [linearRelax, firstBitParams, firstBitInit, Real.norm_eq_abs, abs_le]
    cases w.headD false <;> norm_num <;> constructor <;> linarith⟩
  exists_speedBound := ⟨1, fun w t ht => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i, evalField_firstBitField]
    have hexp1 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [linearRelax, firstBitParams, firstBitInit, Real.norm_eq_abs, abs_le]
    cases w.headD false <;> norm_num <;> constructor <;> linarith⟩
  exists_jacobianL1Bound := ⟨1, fun w t _ j => by
    rw [Fin.fin_one_eq_zero j, Fin.sum_univ_one, jacobianMatrix_firstBitField]
    simp⟩
  attractor_hurwitz w := by
    rw [jacobianMatrix_firstBitField]
    exact isHurwitz_diagonal fun _ => by norm_num
  exists_spectralBound := ⟨1, fun w μ hμ => by
    rw [jacobianMatrix_firstBitField, mem_spectrum_diagonal_iff] at hμ
    rcases hμ with ⟨_, rfl⟩
    simp⟩
  decode := fun bs => bs.headD false
  decode_uniform := bitComputableIn_AC0_of_head encBool (fun bs => bs.headD false)
    fun w₁ w₂ h => by cases w₁ <;> cases w₂ <;> simp_all
  ref := [true]

private theorem firstBit_readout_eq_of_mem_closedBall (w : List Bool) {r : ℝ} (hr : r < 1 / 2)
    {x : Fin 1 → ℝ} (hx : x ∈ Metric.closedBall (firstBitAttractor w) r) :
    (thresholdBits x).headD false = indicator firstBitLang w := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hx0 := (pi_norm_le_iff_of_nonneg hr0).mp hx 0
  simp only [Pi.sub_apply, firstBitAttractor, firstBitParams, Real.norm_eq_abs, abs_le] at hx0
  have hind : indicator firstBitLang w = w.headD false := by simp [indicator, firstBitLang]
  rw [hind]
  simp only [thresholdBits, List.ofFn_succ, List.ofFn_zero, List.headD_cons, Fin.isValue]
  cases hb : w.headD false
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, sub_zero] at hx0
    exact decide_eq_false (by linarith)
  · simp only [hb, ↓reduceIte, Rat.cast_one] at hx0
    exact decide_eq_true (by linarith)

/-- **`firstBitLang ∈ CLOGAC0 encBits`**: the concrete 1D relaxation flow witnesses non-vacuity
and input-reading membership in the §7 `AC⁰`-uniform logarithmic class. -/
theorem firstBitLang_mem_CLOGAC0 : firstBitLang ∈ CLOGAC0 encBits := by
  have htau : firstBitSystem.refCharacteristicTime = 1 := by
    dsimp only [ContinuousTimeSystem.refCharacteristicTime, firstBitSystem]
    rw [jacobianMatrix_firstBitField, characteristicTime_fin_one, inv_one]
  refine ⟨firstBitSystem, 1, 0, zero_le_one, le_rfl, ⟨1 / 8, by norm_num, ?_⟩, ?_⟩
  · intro w x hx
    exact firstBit_readout_eq_of_mem_closedBall w (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) hx
  · intro w
    rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul, add_zero]
    have hlog2 : Real.log 2 ≤ Real.log (((encBits w).length : ℝ) + 2) :=
      Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (encBits w).length])
    refine (haltingTime_le_of_entersAndStays (T := Real.log 2) ?_).trans hlog2
    refine ⟨Real.log_nonneg one_le_two, fun t ht => ?_⟩
    change linearRelax (firstBitParams w) (fun i => (firstBitInit w i : ℝ)) t ∈
      Metric.closedBall (firstBitAttractor w) (1 / 4)
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [Pi.sub_apply, linearRelax, firstBitAttractor, firstBitParams, firstBitInit,
      add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hcoef : |(((1 / 2 : ℚ) : ℝ) - ((if w.headD false = true then 1 else 0 : ℚ) : ℝ))| =
        1 / 2 := by
      cases w.headD false <;> norm_num
    have hexp : Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ zero_lt_two (by rw [← Real.exp_log zero_lt_two]; exact Real.exp_le_exp.mpr ht)
    rw [hcoef]
    linarith

/-! ### Part 2b: Negative anti-fast-clock and precision checks -/

/-- Syntactic anti-clock-multiplier check 1: multiplying `u₀ - x₀` by the input-dependent rate
factor `1 + u₀²` violates `IsElementaryFamily` (specifically `NoParamMultiplier`). -/
theorem not_isElementaryFamily_paramScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun _ _ => .mul (.add (.const 1) (.mul (.param 0) (.param 0)))
        (VectorFieldExpr.sub (.param 0) (.var 0))) := by
  intro hF
  have hno := hF.noParamMul 0 0
  set q : MvPolynomial (Fin 1) ℚ := MvPolynomial.C 1 + MvPolynomial.X 0 * MvPolynomial.X 0
  have hpoly : (VectorFieldExpr.mul (.add (.const 1) (.mul (.param 0) (.param 0)))
      (VectorFieldExpr.sub (.param 0) (.var 0)) : VectorFieldExpr 1 1).toMvPolynomial =
      MvPolynomial.rename Sum.inr q *
        (VectorFieldExpr.sub (.param 0) (.var 0) : VectorFieldExpr 1 1).toMvPolynomial := by
    simp [q, VectorFieldExpr.toMvPolynomial]
  have hdeg : 0 < q.totalDegree := by
    have hcoeff : q.coeff (Finsupp.single (0 : Fin 1) 2) = 1 := by
      have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 2 := fun h => by
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
        simp at this
      rw [show q = MvPolynomial.C 1 + MvPolynomial.X 0 ^ 2 by simp [q, sq],
        AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X_pow]
      simp [hne.symm]
    have hle : (Finsupp.single (0 : Fin 1) 2).sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin 1 →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    simp only [Finsupp.sum_single_index] at hle
    omega
  rw [hpoly] at hno
  exact not_noParamMultiplier_mul_nonconst q hdeg _ hno

/-- Syntactic anti-clock-multiplier check 2: multiplying `u₀ - x₀` by a size-dependent factor
`(k + 1 : ℚ)` violates `IsElementaryFamily` (unbounded monomial coefficients). -/
theorem not_isElementaryFamily_sizeScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun k _ => .mul (.const ((k + 1 : ℕ) : ℚ)) (VectorFieldExpr.sub (.param 0) (.var 0))) := by
  refine not_isElementaryFamily_of_unbounded_coeff _ fun B => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, 0, Finsupp.single (Sum.inl (0 : Fin 1)) 1, ?_⟩
  have hne : Finsupp.single (Sum.inr (0 : Fin 1)) 1 ≠ Finsupp.single (Sum.inl (0 : Fin 1)) 1 :=
    fun h => by
      have := congrArg (fun f : (Fin 1 ⊕ Fin 1) →₀ ℕ => f (Sum.inl 0)) h
      simp at this
  simp only [VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial,
    MvPolynomial.coeff_C_mul]
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  simp only [hne.symm, ↓reduceIte, zero_sub, mul_neg, mul_one, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (k + 1))]
  exact hk.trans (by exact_mod_cast Nat.lt_succ_self k)

/-- Semantic fast-clock check 1: no `ContinuousTimeSystem` can initialize an auxiliary clock
coordinate to `2 ^ w.length` (`exists_stateBound` blocks auxiliary-state clock bypasses). -/
theorem no_system_with_exp_auxClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ i, (S.init w i : ℝ) = (2 : ℝ) ^ w.length := by
  rintro ⟨S, hclock⟩
  obtain ⟨R, hR⟩ := S.exists_stateBound
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨i, hi⟩ := hclock (List.replicate n true)
  have hnorm : ‖S.trajectory (List.replicate n true) 0 i‖ ≤ R :=
    (norm_le_pi_norm _ i).trans (hR _ 0 le_rfl)
  rw [S.trajectory_init] at hnorm
  dsimp only at hnorm
  rw [hi, List.length_replicate, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  have h2n : n < 2 ^ n := Nat.lt_two_pow_self
  cast_linarith [h2n, hn, hnorm]

/-- Semantic fast-clock check 2: no `ContinuousTimeSystem` can supply an exponentially growing
parameter `2 ^ w.length` (`exists_paramBound` blocks both additive zero-trajectory clocks
`u₀ * G + y` and nonlinear parameter clocks `(u₀ + x²)(u₁ - x)`). -/
theorem no_system_with_exp_paramClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ j, (S.params w j : ℝ) = (2 : ℝ) ^ w.length := by
  rintro ⟨S, hclock⟩
  obtain ⟨B, hB⟩ := S.exists_paramBound
  obtain ⟨n, hn⟩ := exists_nat_gt (B : ℝ)
  obtain ⟨j, hj⟩ := hclock (List.replicate n true)
  have hle : |(S.params (List.replicate n true) j : ℝ)| ≤ (B : ℝ) := by
    exact_mod_cast hB (List.replicate n true) j
  rw [hj, List.length_replicate, abs_of_pos (by positivity)] at hle
  have h2n : n < 2 ^ n := Nat.lt_two_pow_self
  cast_linarith [h2n, hn, hle]

/-- Semantic fast-clock check 3: no `ContinuousTimeSystem` can inflate attractor Jacobian
eigenvalues unboundedly with input length (`exists_spectralBound` bounds attractor eigenvalues;
gated state-sum clocks and high-gain readouts with bounded attractor spectrum are separately
excluded by `exists_jacobianL1Bound`, see `no_system_with_gated_readoutClock`). -/
theorem no_system_with_unbounded_spectralRate (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool,
        ∃ μ ∈ spectrum ℂ
          ((jacobianMatrix (evalField (S.field (S.shape w)) (S.params w)) (S.attractor w)).map
            (algebraMap ℝ ℂ)),
          (w.length : ℝ) ≤ ‖μ‖ := by
  rintro ⟨S, hrate⟩
  obtain ⟨M, hM⟩ := S.exists_spectralBound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨μ, hμ, hle⟩ := hrate (List.replicate n true)
  rw [List.length_replicate] at hle
  linarith [hM (List.replicate n true) μ hμ]

private theorem jacobian_gatedReadout_entry {d k : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hDiff : DifferentiableAt ℝ F x) {rIdx zIdx : Fin d} (hrz : rIdx ≠ zIdx)
    (xIdx : Fin k → Fin d) (hxz : ∀ j, xIdx j ≠ zIdx)
    (hF : ∀ y, F y rIdx = (∑ j : Fin k, y (xIdx j)) * y zIdx - y rIdx)
    (hx1 : ∀ j, x (xIdx j) = 1) :
    jacobianMatrix F x rIdx zIdx = (k : ℝ) := by
  let Slin : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin k, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (xIdx j)
  have hS : HasFDerivAt (fun y : Fin d → ℝ => ∑ j : Fin k, y (xIdx j)) Slin x := by
    have : (fun y : Fin d → ℝ => ∑ j : Fin k, y (xIdx j)) = Slin := by ext y; simp [Slin]
    rw [this]; exact Slin.hasFDerivAt
  have hcoord : HasFDerivAt (fun y => F y rIdx)
      (((∑ j : Fin k, x (xIdx j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) zIdx +
        (x zIdx) • Slin) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx) x := by
    rw [show (fun y => F y rIdx) = fun y => (∑ j : Fin k, y (xIdx j)) * y zIdx - y rIdx from
      funext hF]
    exact (hS.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) zIdx).hasFDerivAt
      ).sub (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).hasFDerivAt
  have hproj : HasFDerivAt (fun y => F y rIdx)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).hasFDerivAt.comp x
      hDiff.hasFDerivAt
  have heq := congrArg (fun L => L (Pi.single zIdx (1 : ℝ))) (hproj.unique hcoord)
  rw [jacobianMatrix_apply]
  change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) rIdx).comp
    (fderiv ℝ F x)) (Pi.single zIdx (1 : ℝ)) = (k : ℝ)
  rw [heq]
  have hSzero : Slin (Pi.single zIdx (1 : ℝ)) = 0 := by
    simp [Slin, Pi.single_eq_of_ne (hxz _)]
  simp [hSzero, Pi.single_eq_of_ne hrz, hx1]

/-- Semantic fast-clock check 4: no `ContinuousTimeSystem` can realize a high-gain state-sum
feedforward readout `r' = (∑_{j < |w|} x_j) z - r` with `x_j(0) = 1` (`exists_jacobianL1Bound`
blocks the gated fast-clock / readout bypass even when the attractor Jacobian is triangular with
all eigenvalues equal to `-1`). -/
theorem no_system_with_gated_readoutClock (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, ∃ (rIdx zIdx : Fin (S.dim (S.shape w)))
        (xIdx : Fin w.length → Fin (S.dim (S.shape w))),
        rIdx ≠ zIdx ∧ (∀ j, xIdx j ≠ zIdx) ∧ (∀ j, S.init w (xIdx j) = 1) ∧
        ∀ y, evalField (S.field (S.shape w)) (S.params w) y rIdx =
          (∑ j : Fin w.length, y (xIdx j)) * y zIdx - y rIdx := by
  rintro ⟨S, hgate⟩
  obtain ⟨M, hM⟩ := S.exists_jacobianL1Bound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  set w := List.replicate n true
  obtain ⟨rIdx, zIdx, xIdx, hrz, hxz, hx1, hF⟩ := hgate w
  have hdiff : DifferentiableAt ℝ (evalField (S.field (S.shape w)) (S.params w))
      (S.trajectory w 0) :=
    (contDiff_evalField _ _).differentiable one_ne_zero (S.trajectory w 0)
  have hjac := jacobian_gatedReadout_entry hdiff hrz xIdx hxz hF fun j => by
    rw [S.trajectory_init]
    simp [hx1 j]
  have hle : |jacobianMatrix (evalField (S.field (S.shape w)) (S.params w)) (S.trajectory w 0)
      rIdx zIdx| ≤ M :=
    (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ rIdx)).trans
      (hM w 0 le_rfl zIdx)
  rw [hjac, List.length_replicate, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith

private theorem mem_spectrum_of_blockTriangular_injective {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℕ} (hb : Function.Injective b)
    (hbt : (M.map (algebraMap ℝ ℂ)).BlockTriangular b) {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ ∃ i : Fin m, μ = (M i i : ℂ) := by
  have hblk (i : Fin m) :
      μ ∈ spectrum ℂ ((M.map (algebraMap ℝ ℂ)).toSquareBlock b (b i)) ↔ μ = (M i i : ℂ) := by
    have : Unique {r : Fin m // b r = b i} :=
      { default := ⟨i, rfl⟩, uniq := fun ⟨r, hr⟩ => Subtype.ext (hb hr) }
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def,
      hb (default : {r : Fin m // b r = b i}).property, sub_eq_zero]
  rw [Cslib.ForMathlib.Matrix.BlockTriangular.mem_spectrum_iff hbt]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, hi⟩ => ⟨b i, (hblk i).mpr hi⟩⟩
  by_cases hne : Nonempty {i : Fin m // b i = a}
  · obtain ⟨⟨i, rfl⟩⟩ := hne
    exact ⟨i, (hblk i).mp ha⟩
  · have : IsEmpty {i : Fin m // b i = a} := not_nonempty_iff.mp hne
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_isEmpty] at ha
    simp at ha

/-- Boundary check separating `exists_jacobianL1Bound` from `exists_spectralBound`: the gated
readout ODE `r' = (∑ x_j) z - r`, `z' = -z`, `x_j' = 1 - x_j` has at its attractor
`(0, 0, 1, ..., 1)` the triangular Jacobian `J` below, whose eigenvalues are all `-1` (Hurwitz with
spectral radius `1`), yet whose `z`-column `ℓ₁` sum is `k + 1`. -/
private example (k : ℕ) :
    let J : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      Matrix.of fun i j =>
        if i = j then -1 else if i.val = 0 ∧ j.val = 1 then (k : ℝ) else 0
    Cslib.ForMathlib.Matrix.IsHurwitz J ∧
      (∀ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      ∑ i : Fin (k + 2), |J i ⟨1, by omega⟩| = (k : ℝ) + 1 := by
  intro J
  have hbt : (J.map (algebraMap ℝ ℂ)).BlockTriangular (fun i : Fin (k + 2) => i.val) := by
    intro i j hij
    dsimp only at hij
    have hne : i ≠ j := fun h => by subst h; omega
    have h0 : ¬ (i.val = 0 ∧ j.val = 1) := by omega
    simp only [Matrix.map_apply, J, Matrix.of_apply, ite_eq_right hne, ite_eq_right h0, map_zero]
  have hspec : ∀ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), μ = -1 := by
    intro μ hμ
    obtain ⟨i, rfl⟩ := (mem_spectrum_of_blockTriangular_injective Fin.val_injective hbt).mp hμ
    simp [J]
  refine ⟨fun μ hμ => by rw [hspec μ hμ]; norm_num,
    fun μ hμ => by rw [hspec μ hμ]; simp, ?_⟩
  have hsum : ∑ i : Fin (k + 2), |J i ⟨1, by omega⟩| =
      |J ⟨0, by omega⟩ ⟨1, by omega⟩| + |J ⟨1, by omega⟩ ⟨1, by omega⟩| := by
    rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩}) fun i _ hi => ?_,
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hne0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
    simp only [J, Matrix.of_apply, ite_eq_right hi.2, hne0, false_and, ↓reduceIte, abs_zero]
  rw [hsum]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [J, Matrix.of_apply, ite_eq_right h01, and_self, ↓reduceIte,
    abs_of_nonneg hk0, abs_neg, abs_one]

open Classical in
/-- Uniformity-collapse check for `CLOGAC0`: no `ac0Discipline` continuous-time system can load
`Language.ofSlices parity` into its initial state `init w = [if w ∈ parity then 1 else 0]`
(`ac0Discipline.initClass = LogspaceUniformAC 0` blocks `t = 0` `NC` precomputation). -/
theorem no_ac0_system_with_parity_init :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool ac0Discipline,
      ∀ w : List Bool, List.ofFn (S.init w) =
        [if w ∈ Language.ofSlices parity then (1 : ℚ) else 0] := by
  rintro ⟨S, hinit⟩
  have hlen0 : (encRatList [0]).length = 9 := by decide
  have hlen1 : (encRatList [1]).length = 13 := by decide
  have hAC0 : outputLenLanguage encBits encRatList (fun w => List.ofFn (S.init w)) ∈ AC0 :=
    AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass S.init_uniform.lenLang_mem
  let p : List Bool := List.replicate 18 true ++ [false]
  have hp_eq (w : List Bool) : encBitQuery encBits (9, w) = p ++ w := by
    simp only [encBitQuery, encProd_apply, encUnary_apply, encBits_apply, delimit_replicate_true, p,
      List.append_assoc, List.cons_append, List.nil_append]
  apply parity_notMem_AC0
  refine ConstDepth.of_substitute (Signature.Hom.id _) (N := fun n => p.length + n) (by fun_prop)
    (fun n j => if hj : j.val < p.length then .inr p[j.val]
      else .inl ⟨j.val - p.length, by omega⟩) (fun n x => ?_) hAC0
  have hsub : List.ofFn (substitute (fun j : Fin (p.length + n) =>
      if hj : j.val < p.length then .inr p[j.val] else .inl ⟨j.val - p.length, by omega⟩) x) =
      p ++ List.ofFn x := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, substitute]
    by_cases hip : i < p.length
    · simp [hip, List.getElem_append_left]
    · simp [hip, List.getElem_append_right (Nat.le_of_not_lt hip)]
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff, hsub, ← hp_eq]
  simp only [outputLenLanguage]
  constructor
  · intro hpar
    refine ⟨List.ofFn x, 9, rfl, ?_⟩
    rw [hinit, ite_eq_left hpar, hlen1]
    omega
  · rintro ⟨w, j, heq, hlt⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encBitQuery encBits).injective heq)
    by_contra hnot
    rw [hinit, ite_eq_right hnot, hlen0] at hlt
    omega

/-- Semantic coarse-radius check: no `ContinuousTimeSystem` can choose a coarse error radius
`precision w ≥ 2 ^ w.length - 1 / 2` (`precision_lt_half` excludes coarse error radii `≥ 1 / 2`). -/
theorem no_system_with_unbounded_precision (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, (2 : ℝ) ^ w.length - 1 / 2 ≤ S.precision w := by
  rintro ⟨S, hprec⟩
  have h1 := hprec [true]
  have h2 := S.precision_lt_half [true]
  norm_num at h1
  linarith

private theorem exists_inv_two_pow_add_three_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (2 : ℝ) ^ (n + 3) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  refine ⟨n, ?_⟩
  have hlt : (n : ℝ) < (2 : ℝ) ^ (n + 3) := by
    have hnat : n < 2 ^ (n + 3) := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by omega) (by omega))
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
  rw [div_lt_iff₀ hpos]
  have hmul : 1 < ε * (n : ℝ) := by
    simpa [mul_inv_cancel₀ hε.ne'] using mul_lt_mul_of_pos_left hn hε
  nlinarith

/-- Semantic precision-floor check: no `ContinuousTimeSystem` can shrink its precision radius
exponentially (`precision w ≤ 1 / 2 ^ (w.length + 3)`), because `exists_precisionLowerBound`
enforces a uniform positive radius floor `ε₀ > 0`. -/
theorem no_system_with_vanishing_precision (D : UniformityDiscipline) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      ∀ w : List Bool, S.precision w ≤ 1 / (2 : ℝ) ^ (w.length + 3) := by
  rintro ⟨S, hprec⟩
  obtain ⟨ε₀, hε₀, hlo⟩ := S.exists_precisionLowerBound
  obtain ⟨n, hinv⟩ := exists_inv_two_pow_add_three_lt hε₀
  have h1 := hlo (List.replicate n true)
  have h2 := hprec (List.replicate n true)
  rw [List.length_replicate] at h2
  linarith

private theorem not_computesFun_of_vanishing_coord0_margin {D : UniformityDiscipline}
    (S : ContinuousTimeSystem encBits encBool D) (f : List Bool → Bool)
    (hdec : S.decode = fun bs => bs.headD false)
    (hgap : ∀ w : List Bool,
      (if f w then S.attractor w ⟨0, S.dim_pos _⟩ - 1 / 2
        else 1 / 2 - S.attractor w ⟨0, S.dim_pos _⟩) - S.precision w ≤
        1 / (2 : ℝ) ^ (w.length + 3)) :
    ¬ S.ComputesFun f := by
  rintro ⟨η, hη, hread⟩
  obtain ⟨n, hinv⟩ := exists_inv_two_pow_add_three_lt hη
  let w : List Bool := List.replicate n true
  let i0 : Fin (S.dim (S.shape w)) := ⟨0, S.dim_pos _⟩
  have hgw := hgap w
  rw [List.length_replicate] at hgw
  have hrad : 0 ≤ S.precision w + η := by linarith [S.precision_pos w]
  have hhead (x : Fin (S.dim (S.shape w)) → ℝ) : S.readout x = decide (1 / 2 ≤ x i0) := by
    rw [ContinuousTimeSystem.readout, hdec]
    dsimp only
    rw [List.headD_eq_head?, List.head?_eq_getElem?, thresholdBits, List.getElem?_ofFn,
      dite_eq_left (S.dim_pos _), Option.getD_some]
  have hball (v : ℝ) (hv : |v - S.attractor w i0| ≤ S.precision w + η) :
      Function.update (S.attractor w) i0 v ∈
        Metric.closedBall (S.attractor w) (S.precision w + η) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
    intro i
    by_cases hi : i = i0
    · subst hi
      simpa [Real.norm_eq_abs] using hv
    · simp [Function.update_of_ne hi, hrad]
  cases hf : f w
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hgw
    let x := Function.update (S.attractor w) i0 (S.attractor w i0 + (S.precision w + η))
    have hrx : S.readout x = false := by
      rw [← hf]
      exact hread w x (hball _ (by rw [add_sub_cancel_left, abs_of_nonneg hrad]))
    have htrue : S.readout x = true := by
      rw [hhead]
      refine decide_eq_true ?_
      simp only [x, Function.update_self]
      linarith
    exact Bool.false_ne_true (hrx.symm.trans htrue)
  · simp only [hf, ↓reduceIte] at hgw
    let x := Function.update (S.attractor w) i0 (S.attractor w i0 - (S.precision w + η))
    have hrx : S.readout x = true := by
      rw [← hf]
      exact hread w x (hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hrad]))
    have hfalse : S.readout x = false := by
      rw [hhead]
      refine decide_eq_false ?_
      simp only [x, Function.update_self]
      linarith
    exact Bool.false_ne_true (hfalse.symm.trans hrx)

/-- Semantic threshold-margin check 1: no `ContinuousTimeSystem` with coordinate-0 threshold
readout and `{0, 1}`-valued attractors can let its precision radius approach `1 / 2` as
`1 / 2 - 1 / 2 ^ (w.length + 3)` and still satisfy `ComputesFun`. -/
theorem no_system_with_vanishing_precisionMargin (D : UniformityDiscipline)
    (f : List Bool → Bool) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      S.decode = (fun bs => bs.headD false) ∧
      (∀ w, S.attractor w ⟨0, S.dim_pos _⟩ = if f w then 1 else 0) ∧
      (∀ w, S.precision w = 1 / 2 - 1 / (2 : ℝ) ^ (w.length + 3)) ∧
      S.ComputesFun f := by
  rintro ⟨S, hdec, hatt, hprec, hcomp⟩
  refine not_computesFun_of_vanishing_coord0_margin S f hdec (fun w => ?_) hcomp
  rw [hatt w, hprec w]
  cases f w <;> norm_num

/-- Semantic threshold-margin check 2: even with constant precision `1 / 4`, no
`ContinuousTimeSystem` with coordinate-0 threshold readout can place its coordinate-0 attractors at
`1 / 2 ± (1 / 4 + 1 / 2 ^ (w.length + 3))` and still satisfy `ComputesFun`. -/
theorem no_system_with_vanishing_attractorMargin (D : UniformityDiscipline)
    (f : List Bool → Bool) :
    ¬ ∃ S : ContinuousTimeSystem encBits encBool D,
      S.decode = (fun bs => bs.headD false) ∧
      (∀ w, S.precision w = 1 / 4) ∧
      (∀ w, S.attractor w ⟨0, S.dim_pos _⟩ =
        if f w then 1 / 2 + (1 / 4 + 1 / (2 : ℝ) ^ (w.length + 3))
        else 1 / 2 - (1 / 4 + 1 / (2 : ℝ) ^ (w.length + 3))) ∧
      S.ComputesFun f := by
  rintro ⟨S, hdec, hprec, hatt, hcomp⟩
  refine not_computesFun_of_vanishing_coord0_margin S f hdec (fun w => ?_) hcomp
  rw [hatt w, hprec w]
  cases f w <;> norm_num

/-- Concrete separation witness for `ComputesFun`'s uniform readout margin: modifying
`firstBitSystem` to set `precision w = 1 / 2 - 1 / 2 ^ (w.length + 3)` yields a valid
`ContinuousTimeSystem` whose readout agrees with `indicator firstBitLang` on every
`haltingRegion w`, yet which fails `ComputesFun (indicator firstBitLang)`. -/
private example :
    ∃ S : ContinuousTimeSystem encBits encBool ac0Discipline,
      (∀ w, ∀ x ∈ S.haltingRegion w, S.readout x = indicator firstBitLang w) ∧
      ¬ S.ComputesFun (indicator firstBitLang) := by
  let S : ContinuousTimeSystem encBits encBool ac0Discipline :=
    { firstBitSystem with
      precision := fun w => 1 / 2 - 1 / (2 : ℝ) ^ (w.length + 3)
      precision_lt_half := fun w => by
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length + 3) := by positivity
        linarith
      exists_precisionLowerBound := ⟨3 / 8, by norm_num, fun w => by
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (w.length + 3) := by
          exact_mod_cast (show 2 ^ 3 ≤ 2 ^ (w.length + 3) from
            Nat.pow_le_pow_right (by omega) (by omega))
        have hdiv : 1 / (2 : ℝ) ^ (w.length + 3) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) hpow
        linarith⟩ }
  refine ⟨S, fun w x hx => ?_, ?_⟩
  · exact firstBit_readout_eq_of_mem_closedBall w (S.precision_lt_half w) hx
  · exact not_computesFun_of_vanishing_coord0_margin S (indicator firstBitLang) rfl fun w => by
      have hind : indicator firstBitLang w = w.headD false := by simp [indicator, firstBitLang]
      rw [hind]
      dsimp only [S, firstBitSystem, firstBitAttractor, firstBitParams]
      cases w.headD false <;> norm_num

/-! ### Part 3: The `MAX` replicator flow -/

/-- Evaluation formula for `maxVectorField m` when `2 ≤ m`. -/
theorem evalField_maxVectorField {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (x : Fin m → ℝ)
    (i : Fin m) :
    evalField (maxVectorField m) c x i = x i * ((c i : ℝ) - ∑ j : Fin m, (c j : ℝ) * x j) := by
  have hne : m ≠ 1 := by omega
  simp [evalField, maxVectorField, hne, VectorFieldExpr.eval]

/-- `maxVectorField` has constant `AC⁰` unbounded-sum algebraic depth (`≤ 5`). -/
theorem hasFormulaDepth_ac0_maxVectorField :
    ac0Discipline.HasFormulaDepth maxVectorField := by
  refine ⟨5, fun m i => ?_⟩
  simp only [ac0Discipline, Bool.false_eq_true, ↓reduceIte, mul_one]
  by_cases h1 : m = 1
  · simp [maxVectorField, h1, VectorFieldExpr.sub, VectorFieldExpr.depth]
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.depth,
      max_self, zero_add]
    have hsup : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) ≤ 1 := Finset.sup_le fun _ _ => le_rfl
    have h3 : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) + 1 + 1 ≤ 3 := by omega
    exact Nat.succ_le_succ (max_le (Nat.zero_le _)
      (Nat.succ_le_succ (max_le (Nat.zero_le _) h3)))

private noncomputable def maxPoly (m : ℕ) (i : Fin m) : MvPolynomial (Fin m ⊕ Fin m) ℚ :=
  MvPolynomial.X (Sum.inl i) *
    (MvPolynomial.X (Sum.inr i) -
      ∑ r : Fin m, MvPolynomial.X (Sum.inr r) * MvPolynomial.X (Sum.inl r))

private theorem eval₂_maxPoly {m : ℕ} (i : Fin m) (v : Fin m → ℚ) :
    MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun a => MvPolynomial.C (v a)) MvPolynomial.X)
      (maxPoly m i) =
    MvPolynomial.C (v i) *
      (MvPolynomial.X i - ∑ r : Fin m, MvPolynomial.C (v r) * MvPolynomial.X r) := by
  simp only [maxPoly, sub_eq_add_neg, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_neg, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, Sum.elim_inl,
    Sum.elim_inr]
  congr 3
  exact Finset.sum_congr rfl fun r _ => mul_comm (MvPolynomial.X r) (MvPolynomial.C (v r))

/-- Every coordinate of `maxVectorField m` satisfies `NoParamMultiplier`. -/
theorem noParamMultiplier_maxVectorField (m : ℕ) (i : Fin m) :
    NoParamMultiplier (maxVectorField m i).toMvPolynomial := by
  by_cases h1 : m = 1
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
      VectorFieldExpr.toMvPolynomial]
    refine noParamMultiplier_of_eval_state_eq_C (fun _ => 0) one_ne_zero ?_
    simp [sub_eq_add_neg]
  · have hm2 : 2 ≤ m := by have := i.isLt; omega
    obtain ⟨j, hji⟩ : ∃ j : Fin m, j ≠ i :=
      if hi0 : i.val = 0 then
        ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      else
        ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
      VectorFieldExpr.toMvPolynomial_sub]
    change NoParamMultiplier (maxPoly m i)
    refine noParamMultiplier_of_two_distinct_params hji.symm
      (Pi.single i (1 / 2)) (Pi.single i 1 + Pi.single j 1)
      (c₁ := 1 / 4) (c₂ := -1) (by norm_num) (by norm_num) ?_ ?_
    · rw [eval₂_maxPoly, Finset.sum_eq_single i (fun r _ hri => by simp [Pi.single_eq_of_ne hri])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp only [Pi.single_eq_same]
      have hq : MvPolynomial.C (σ := Fin m) (1 / 2 : ℚ) * (1 - MvPolynomial.C (1 / 2 : ℚ)) =
          MvPolynomial.C (1 / 4 : ℚ) := by
        rw [← map_one MvPolynomial.C, ← map_sub, ← map_mul]
        norm_num
      calc MvPolynomial.C (1 / 2 : ℚ) *
            (MvPolynomial.X i - MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X i)
          = MvPolynomial.C (1 / 2 : ℚ) * (1 - MvPolynomial.C (1 / 2 : ℚ)) * MvPolynomial.X i := by
            ring
        _ = MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X i := by rw [hq]
    · rw [eval₂_maxPoly]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, add_zero, map_one,
        one_mul, map_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i (fun r _ hri => by simp [Pi.single_eq_of_ne hri])
          (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single j (fun r _ hrj => by simp [Pi.single_eq_of_ne hrj])
          (fun h => absurd (Finset.mem_univ j) h)]
      simp [map_neg]

/-- **`maxVectorField` satisfies `IsElementaryFamily`** across all dimensions `m`: constants lie in
`{1}`, total degree is at most `3`, every monomial coefficient has absolute value at most `1`, and
`NoParamMultiplier` holds on every coordinate. -/
theorem isElementaryFamily_maxVectorField : IsElementaryFamily maxVectorField where
  exists_constSet := ⟨{1}, fun m i => by
    by_cases h1 : m = 1
    · simp [maxVectorField, h1, VectorFieldExpr.consts]
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.consts,
        Finset.empty_union, Finset.union_empty]
      intro x hx
      simp at hx⟩
  exists_degBound := ⟨3, fun m i => by
    by_cases h1 : m = 1 <;>
      simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
        VectorFieldExpr.toMvPolynomial] <;> total_degree⟩
  exists_coeffBound := ⟨1, zero_le_one, fun m i s => by
    by_cases h1 : m = 1
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
        VectorFieldExpr.toMvPolynomial]
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
        VectorFieldExpr.toMvPolynomial_sub]
      change |(maxPoly m i).coeff s| ≤ 1
      simp only [maxPoly, mul_sub, Finset.mul_sum, AddMonoidAlgebra.coeff_sub, sub_apply,
        MvPolynomial.coeff_sum]
      have hterm1 : (MvPolynomial.X (R := ℚ) (Sum.inl i) * MvPolynomial.X (Sum.inr i)).coeff s =
          if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s then 1 else 0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.coeff_monomial]
        exact if_congr eq_comm rfl rfl
      have hterm2 (j : Fin m) :
          (MvPolynomial.X (R := ℚ) (Sum.inl i) *
            (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl j))).coeff s =
          if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
              Finsupp.single (Sum.inl j) 1 = s then 1 else 0 := by
        rw [← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
          MvPolynomial.coeff_monomial]
        exact if_congr eq_comm rfl rfl
      simp_rw [hterm1, hterm2]
      have ha : (0 : ℚ) ≤ (if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s
          then 1 else 0) ∧
          (if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s
            then (1 : ℚ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hb0 : 0 ≤ ∑ j : Fin m, if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
          Finsupp.single (Sum.inl j) 1 = s then (1 : ℚ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hb1 : (∑ j : Fin m, if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
          Finsupp.single (Sum.inl j) 1 = s then (1 : ℚ) else 0) ≤ 1 := by
        by_cases hEx : ∃ j₀ : Fin m, Finsupp.single (Sum.inl i) 1 +
            Finsupp.single (Sum.inr j₀) 1 + Finsupp.single (Sum.inl j₀) 1 = s
        · obtain ⟨j₀, hj₀⟩ := hEx
          rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) fun j _ hjne =>
            ite_eq_right fun hj => by
              have h := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f (Sum.inr j))
                (hj.trans hj₀.symm)
              simp [hjne.symm] at h]
          simp [hj₀]
        · push Not at hEx
          simp [hEx]
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  noParamMul := noParamMultiplier_maxVectorField

/-! #### Exact general flow `maxFlow` and unconditional full-basin attraction -/

/-- Exact denominator `1 - ∑ x₀ + ∑ x₀_j * exp (c_j * t)` of the general `MAX` replicator flow. -/
@[expose] noncomputable def maxFlowDenom {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ j : Fin m, x₀ j + ∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * t)

/-- Exact closed-form solution of the `MAX` replicator ODE for an arbitrary initial state `x₀`. -/
@[expose] noncomputable def maxFlow {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) (t : ℝ)
    (i : Fin m) : ℝ :=
  x₀ i * Real.exp ((c i : ℝ) * t) / maxFlowDenom c x₀ t

/-- Full-dimensional forward-invariant attracting basin of `Pi.single k 1` for the `MAX` replicator
ODE: points with `0 < x k` whose flow denominator remains strictly positive for all `t ≥ 0`. -/
@[expose] def maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m) : Set (Fin m → ℝ) :=
  {x | 0 < x k ∧ ∀ t : ℝ, 0 ≤ t → 0 < maxFlowDenom c x t}

/-- Closed-form softmax trajectory `x_i(t) = exp (c_i * t) / ∑_j exp (c_j * t)` for the `MAX`
replicator ODE starting from the uniform simplex center `(1 / m, ..., 1 / m)`. -/
@[expose] noncomputable def maxTrajectory {m : ℕ} (c : Fin m → ℚ) (t : ℝ) (i : Fin m) : ℝ :=
  Real.exp ((c i : ℝ) * t) / ∑ j : Fin m, Real.exp ((c j : ℝ) * t)

private theorem sum_exp_pos {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- At `t = 0`, `maxFlow c x₀ 0 = x₀`. -/
theorem maxFlow_zero {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) :
    maxFlow c x₀ 0 = x₀ := by
  ext i
  simp [maxFlow, maxFlowDenom, Real.exp_zero]

/-- Starting from the uniform center `(1 / m, ..., 1 / m)`, `maxFlow` agrees with
`maxTrajectory`. -/
theorem maxFlow_uniform_eq_maxTrajectory {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    maxFlow c (fun _ => ((m : ℝ))⁻¹) t = maxTrajectory c t := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext i
  have hden : maxFlowDenom c (fun _ => ((m : ℝ))⁻¹) t =
      ((m : ℝ))⁻¹ * ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := by
    simp only [maxFlowDenom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm0, sub_self, zero_add, ← Finset.mul_sum]
  rw [maxFlow, maxTrajectory, hden, mul_div_mul_left _ _ (inv_ne_zero hm0)]

/-- Exact semigroup law for `maxFlowDenom`: `D(maxFlow c x₀ s, t) = D(x₀, s + t) / D(x₀, s)`. -/
theorem maxFlowDenom_maxFlow {m : ℕ} (c : Fin m → ℚ) (x₀ : Fin m → ℝ) {s : ℝ}
    (hs : maxFlowDenom c x₀ s ≠ 0) (t : ℝ) :
    maxFlowDenom c (maxFlow c x₀ s) t = maxFlowDenom c x₀ (s + t) / maxFlowDenom c x₀ s := by
  unfold maxFlowDenom maxFlow
  simp only [← Finset.sum_div, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← mul_add]
  have h1 : 1 - (∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * s)) / maxFlowDenom c x₀ s =
      (1 - ∑ j : Fin m, x₀ j) / maxFlowDenom c x₀ s := by
    rw [eq_div_iff hs, sub_mul, one_mul, div_mul_cancel₀ _ hs]
    unfold maxFlowDenom
    ring
  rw [h1, ← add_div]
  rfl

/-- **`maxFlow c x₀` solves the `MAX` replicator ODE** on `[0, ∞)` whenever `maxFlowDenom > 0`. -/
theorem isIntegralCurveOn_maxFlow {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (x₀ : Fin m → ℝ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < maxFlowDenom c x₀ t) :
    IsIntegralCurveOn (maxFlow c x₀) (fun _ => evalField (maxVectorField m) c) (Set.Ici 0) := by
  intro t ht
  refine (hasDerivAt_pi.mpr fun i => ?_).hasDerivWithinAt
  dsimp only
  rw [evalField_maxVectorField hm]
  have hZ : maxFlowDenom c x₀ t ≠ 0 := (hpos t ht).ne'
  have hexp (j : Fin m) : HasDerivAt (fun s : ℝ => x₀ j * Real.exp ((c j : ℝ) * s))
      (x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) t :=
    ((Real.hasDerivAt_exp ((c j : ℝ) * t)).comp t (hasDerivAt_const_mul (c j : ℝ))).const_mul (x₀ j)
  have hden : HasDerivAt (maxFlowDenom c x₀)
      (∑ j : Fin m, x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) t :=
    (HasDerivAt.fun_sum fun j _ => hexp j).const_add (1 - ∑ j : Fin m, x₀ j)
  refine ((hexp i).div hden hZ).congr_deriv ?_
  simp only [maxFlow]
  set Z := maxFlowDenom c x₀ t
  have hsum : ∑ j : Fin m, (c j : ℝ) * (x₀ j * Real.exp ((c j : ℝ) * t) / Z) =
      (∑ j : Fin m, x₀ j * (Real.exp ((c j : ℝ) * t) * (c j : ℝ))) / Z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp [hZ]

/-- The open standard simplex `openSimplex m` lies inside `maxBasin c k`. -/
theorem openSimplex_subset_maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m) :
    openSimplex m ⊆ maxBasin c k := by
  rintro x ⟨hpos, hsum⟩
  refine ⟨hpos k, fun t _ => ?_⟩
  simp only [maxFlowDenom, hsum, sub_self, zero_add]
  exact Finset.sum_pos (fun j _ => mul_pos (hpos j) (Real.exp_pos _)) ⟨k, Finset.mem_univ k⟩

/-- An open ball of radius `1 / (4 * m)` around `Pi.single k 1` lies inside `maxBasin c k`,
establishing that `maxBasin c k ∈ nhds (Pi.single k 1)`. -/
theorem ball_subset_maxBasin {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (0 : ℝ) < (c k : ℝ)) (hmax : ∀ j : Fin m, j ≠ k → (c j : ℝ) ≤ (c k : ℝ)) :
    Metric.ball (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) (1 / (4 * (m : ℝ))) ⊆ maxBasin c k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := k.isLt; omega)
  have hr_pos : 0 < 1 / (4 * (m : ℝ)) := by positivity
  have hr_le : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (by have := k.isLt; omega)
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord (j : Fin m) :
      |x j - Pi.single (M := fun _ => ℝ) k (1 : ℝ) j| < 1 / (4 * (m : ℝ)) := by
    have hle := norm_le_pi_norm (x - Pi.single (M := fun _ => ℝ) k (1 : ℝ)) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle hx
  have hxk : 3 / 4 < x k := by
    have h := abs_lt.mp (by simpa only [Pi.single_eq_same] using hcoord k)
    linarith
  refine ⟨by linarith, fun t ht => ?_⟩
  have hdiff : -(1 / 4 : ℝ) ≤ 1 - ∑ j : Fin m, x j := by
    have h1 : (1 : ℝ) - ∑ j : Fin m, x j =
        ∑ j : Fin m, (Pi.single (M := fun _ => ℝ) k (1 : ℝ) j - x j) := by
      simp [Finset.sum_sub_distrib]
    rw [h1]
    have hle : ∑ j : Fin m, (-(1 / (4 * (m : ℝ)))) ≤
        ∑ j : Fin m, (Pi.single (M := fun _ => ℝ) k (1 : ℝ) j - x j) :=
      Finset.sum_le_sum fun j _ => by linarith [(abs_lt.mp (hcoord j)).2]
    have hsum_r : ∑ _j : Fin m, (-(1 / (4 * (m : ℝ)))) = -(1 / 4 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    linarith
  have hrest : -((1 / 4 : ℝ) * Real.exp ((c k : ℝ) * t)) ≤
      ∑ j ∈ Finset.univ.erase k, x j * Real.exp ((c j : ℝ) * t) := by
    have hterm (j : Fin m) (hjk : j ≠ k) :
        -(1 / (4 * (m : ℝ))) * Real.exp ((c k : ℝ) * t) ≤ x j * Real.exp ((c j : ℝ) * t) := by
      have hxj : -(1 / (4 * (m : ℝ))) < x j := by
        simpa [Pi.single_eq_of_ne hjk] using (abs_lt.mp (hcoord j)).1
      have hexp_le : Real.exp ((c j : ℝ) * t) ≤ Real.exp ((c k : ℝ) * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmax j hjk) ht)
      nlinarith [Real.exp_pos ((c j : ℝ) * t)]
    have hsum1 := Finset.sum_le_sum (s := Finset.univ.erase k) fun j hj =>
      hterm j (Finset.ne_of_mem_erase hj)
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    have hmul : ((Finset.univ.erase k).card : ℝ) * (1 / (4 * (m : ℝ))) ≤ 1 / 4 := by
      calc ((Finset.univ.erase k).card : ℝ) * (1 / (4 * (m : ℝ)))
          ≤ (m : ℝ) * (1 / (4 * (m : ℝ))) := mul_le_mul_of_nonneg_right hcard hr_pos.le
        _ = 1 / 4 := by field_simp [hm_pos.ne']
    nlinarith [Real.exp_pos ((c k : ℝ) * t)]
  have hexpk : (1 : ℝ) ≤ Real.exp ((c k : ℝ) * t) := Real.one_le_exp (mul_nonneg hck.le ht)
  have hsp := (Finset.add_sum_erase Finset.univ
    (fun j : Fin m => x j * Real.exp ((c j : ℝ) * t)) (Finset.mem_univ k)).symm
  rw [maxFlowDenom, hsp]
  nlinarith

/-- **Tail exponential convergence bound for `maxFlow`**: once `t ≥ log (2 * S₀ / x₀ k + 1)`,
the general flow `maxFlow c x₀ t` approaches `Pi.single k 1` at rate `exp (-t)`. -/
theorem maxFlow_norm_sub_le_of_large {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (1 : ℝ) ≤ (c k : ℝ)) (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ))
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ maxBasin c k) {t : ℝ} (ht : 0 ≤ t)
    (hSe : (|1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|) * Real.exp (-t) ≤
      x₀ k / 2) :
    ‖maxFlow c x₀ t - Pi.single (M := fun _ => ℝ) k (1 : ℝ)‖ ≤
      (2 * (|1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|) / x₀ k) *
        Real.exp (-t) := by
  set S₀ : ℝ := |1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|
  have hS₀ : 0 ≤ S₀ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hxk_pos : 0 < x₀ k := hx₀.1
  have htail : |(1 - ∑ j : Fin m, x₀ j) + ∑ j ∈ Finset.univ.erase k,
      x₀ j * Real.exp ((c j : ℝ) * t)| ≤ S₀ * Real.exp (((c k : ℝ) - 1) * t) := by
    have h1 : |1 - ∑ j : Fin m, x₀ j| ≤
        |1 - ∑ j : Fin m, x₀ j| * Real.exp (((c k : ℝ) - 1) * t) :=
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith) ht))
    have h2 : |∑ j ∈ Finset.univ.erase k, x₀ j * Real.exp ((c j : ℝ) * t)| ≤
        (∑ j ∈ Finset.univ.erase k, |x₀ j|) * Real.exp (((c k : ℝ) - 1) * t) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [hgap j (Finset.ne_of_mem_erase hj)]) ht))
        (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  have hsp : ∑ j : Fin m, x₀ j * Real.exp ((c j : ℝ) * t) =
      x₀ k * Real.exp ((c k : ℝ) * t) +
        ∑ j ∈ Finset.univ.erase k, x₀ j * Real.exp ((c j : ℝ) * t) :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin m => x₀ j * Real.exp ((c j : ℝ) * t))
      (Finset.mem_univ k)).symm
  have hden_lo : x₀ k / 2 * Real.exp ((c k : ℝ) * t) ≤ maxFlowDenom c x₀ t := by
    have hprod : S₀ * Real.exp (((c k : ℝ) - 1) * t) =
        S₀ * Real.exp (-t) * Real.exp ((c k : ℝ) * t) := by
      rw [mul_assoc, ← Real.exp_add, show -t + (c k : ℝ) * t = ((c k : ℝ) - 1) * t by ring]
    have habs := (abs_le.mp htail).1
    rw [maxFlowDenom, hsp]
    nlinarith [Real.exp_pos ((c k : ℝ) * t)]
  have hdiv : S₀ * Real.exp (((c k : ℝ) - 1) * t) / maxFlowDenom c x₀ t ≤
      (2 * S₀ / x₀ k) * Real.exp (-t) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo).trans_eq ?_
    rw [show ((c k : ℝ) - 1) * t = (c k : ℝ) * t + (-t) by ring, Real.exp_add]
    field_simp [hxk_pos.ne', (Real.exp_pos ((c k : ℝ) * t)).ne']
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine le_trans ?_ hdiv
  by_cases hik : i = k
  · subst hik
    have hsub : maxFlow c x₀ t i - 1 = -((1 - ∑ j : Fin m, x₀ j) +
        ∑ j ∈ Finset.univ.erase i, x₀ j * Real.exp ((c j : ℝ) * t)) / maxFlowDenom c x₀ t := by
      rw [maxFlow, div_sub_one (hx₀.2 t ht).ne', maxFlowDenom, hsp]
      ring
    rw [Pi.single_eq_same, hsub, abs_div, abs_neg, abs_of_pos (hx₀.2 t ht)]
    exact div_le_div_of_nonneg_right htail (hx₀.2 t ht).le
  · rw [Pi.single_eq_of_ne hik, sub_zero, maxFlow, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (hx₀.2 t ht)]
    refine div_le_div_of_nonneg_right ?_ (hx₀.2 t ht).le
    have hi_le : |x₀ i| ≤ S₀ := le_trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (x₀ j))
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩))
      (le_add_of_nonneg_left (abs_nonneg _))
    exact mul_le_mul hi_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hgap i hik]) ht))
      (Real.exp_pos _).le hS₀

/-- **Unconditional full-basin exponential attraction for `MAX`**: for every `m ≥ 2` and every
positive parameter vector `c` with unique maximum `k` and gap `c_j + 1 ≤ c_k` (`j ≠ k`, `1 ≤ c_k`),
`maxBasin c k` is a full-dimensional forward-invariant exponentially attracting basin for
`Pi.single k 1`. -/
theorem attractsExponentiallyOn_maxBasin {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (k : Fin m)
    (hck : (1 : ℝ) ≤ (c k : ℝ)) (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) :
    AttractsExponentiallyOn (evalField (maxVectorField m) c) (maxBasin c k)
      (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) where
  region_mem_nhds := Filter.mem_of_superset
    (Metric.ball_mem_nhds _ (by positivity : 0 < 1 / (4 * (m : ℝ))))
    (ball_subset_maxBasin c k (by linarith) fun j hjk => by linarith [hgap j hjk])
  fixedPoint := by
    ext i
    rw [evalField_maxVectorField hm]
    have hsum : ∑ j : Fin m, (c j : ℝ) * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j = (c k : ℝ) := by
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
    by_cases hik : i = k <;> simp [hik, hsum]
  forwardInvariant x₀ hx₀ := by
    have hsol := isIntegralCurveOn_maxFlow hm c x₀ hx₀.2
    refine ⟨maxFlow c x₀, maxFlow_zero c x₀, hsol, fun s hs => ?_, fun _ h0 hη =>
      eqOn_Ici_of_contDiff (contDiff_evalField (maxVectorField m) c)
        hη hsol (h0.trans (maxFlow_zero c x₀).symm)⟩
    refine ⟨div_pos (mul_pos hx₀.1 (Real.exp_pos _)) (hx₀.2 s hs), fun t ht => ?_⟩
    rw [maxFlowDenom_maxFlow c x₀ (hx₀.2 s hs).ne' t]
    exact div_pos (hx₀.2 (s + t) (add_nonneg hs ht)) (hx₀.2 s hs)
  exponential x₀ hx₀ γ h0 hγ := by
    have huniq := eqOn_Ici_of_contDiff (contDiff_evalField (maxVectorField m) c) hγ
      (isIntegralCurveOn_maxFlow hm c x₀ hx₀.2) (by rw [h0, maxFlow_zero])
    set S₀ : ℝ := |1 - ∑ j : Fin m, x₀ j| + ∑ j ∈ Finset.univ.erase k, |x₀ j|
    have hS₀ : 0 ≤ S₀ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hxk_pos : 0 < x₀ k := hx₀.1
    set T₀ : ℝ := max 0 (Real.log (2 * S₀ / x₀ k + 1))
    have hcont : ContinuousOn (fun t => maxFlow c x₀ t - Pi.single (M := fun _ => ℝ) k (1 : ℝ))
        (Set.Icc 0 T₀) :=
      ((isIntegralCurveOn_maxFlow hm c x₀ hx₀.2).continuousOn.mono Set.Icc_subset_Ici_self).sub
        continuousOn_const
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    set C : ℝ := max (max M₀ 0 * Real.exp T₀) (2 * S₀ / x₀ k)
    refine ⟨C, 1, le_trans (by positivity) (le_max_right _ _), zero_lt_one, fun t ht => ?_⟩
    rw [huniq ht, neg_one_mul]
    by_cases htT : t ≤ T₀
    · have h1 := hM₀ t ⟨ht, htT⟩
      have h2 : Real.exp 0 ≤ Real.exp (T₀ - t) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at h2
      have hC1 : max M₀ 0 * Real.exp T₀ ≤ C := le_max_left _ _
      nlinarith [le_max_left M₀ 0, le_max_right M₀ 0, Real.exp_pos (-t), Real.exp_pos T₀]
    · push Not at htT
      have hSe : S₀ * Real.exp (-t) ≤ x₀ k / 2 := by
        have hpos : 0 < 2 * S₀ / x₀ k + 1 := by positivity
        have hexp : 2 * S₀ / x₀ k + 1 ≤ Real.exp t := by
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr ((le_max_right _ _).trans htT.le)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
        have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : (0 : ℝ) ≤ x₀ k / 2)
        have hsimp : x₀ k / 2 * (2 * S₀ / x₀ k + 1) = S₀ + x₀ k / 2 := by field_simp [hxk_pos.ne']
        linarith
      exact (maxFlow_norm_sub_le_of_large c k hck hgap hx₀ ht hSe).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! #### Softmax trajectory bounds (`Θ(log m)` halting time) -/

/-- At `t = 0`, `maxTrajectory c 0` is the uniform point `(1 / m, ..., 1 / m)`. -/
theorem maxTrajectory_zero {m : ℕ} (c : Fin m → ℚ) (i : Fin m) :
    maxTrajectory c 0 i = ((m : ℝ))⁻¹ := by
  simp [maxTrajectory, Real.exp_zero]

/-- For every `t : ℝ`, `maxTrajectory c t` lies in the open standard simplex `openSimplex m`. -/
theorem maxTrajectory_mem_openSimplex {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    maxTrajectory c t ∈ openSimplex m := by
  have hden := sum_exp_pos hm c t
  refine ⟨fun i => div_pos (Real.exp_pos _) hden, ?_⟩
  simp only [maxTrajectory, ← Finset.sum_div]
  exact div_self hden.ne'

/-- **`maxTrajectory c` solves the `MAX` replicator ODE** on `[0, ∞)` for every `2 ≤ m`. -/
theorem isIntegralCurveOn_maxTrajectory {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) :
    IsIntegralCurveOn (maxTrajectory c) (fun _ => evalField (maxVectorField m) c) (Set.Ici 0) := by
  have hm0 : 0 < m := by omega
  have heq : maxTrajectory c = maxFlow c (fun _ => ((m : ℝ))⁻¹) :=
    funext fun t => (maxFlow_uniform_eq_maxTrajectory hm0 c t).symm
  rw [heq]
  refine isIntegralCurveOn_maxFlow hm c _ fun t _ => ?_
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hden : maxFlowDenom c (fun _ => ((m : ℝ))⁻¹) t =
      ((m : ℝ))⁻¹ * ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := by
    simp only [maxFlowDenom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hmne, sub_self, zero_add, ← Finset.mul_sum]
  rw [hden]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast hm0)) (sum_exp_pos hm0 c t)

/-- **Exponential convergence of `maxTrajectory`**: when `k` is a unique maximum with integer gap
`c_j + 1 ≤ c_k` for all `j ≠ k`, `‖maxTrajectory c t - Pi.single k 1‖ ≤ m * exp (-t)`. -/
theorem maxTrajectory_norm_sub_le {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖maxTrajectory c t - Pi.single k (1 : ℝ)‖ ≤ (m : ℝ) * Real.exp (-t) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by have := k.isLt; omega)
  have hden_pos : 0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) := sum_exp_pos hm_pos c t
  have hterm_le (j : Fin m) (hjk : j ≠ k) : maxTrajectory c t j ≤ Real.exp (-t) := by
    have hk_le : Real.exp ((c k : ℝ) * t) ≤ ∑ r : Fin m, Real.exp ((c r : ℝ) * t) :=
      Finset.single_le_sum (f := fun r : Fin m => Real.exp ((c r : ℝ) * t))
        (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hk_le).trans ?_
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by nlinarith [hgap j hjk])
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le)]
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hik : i = k
  · subst hik
    simp only [Pi.single_eq_same]
    have hsum_one := (maxTrajectory_mem_openSimplex hm_pos c t).2
    have hcompl : 1 - maxTrajectory c t i = ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r := by
      have h := Finset.add_sum_erase Finset.univ (fun r => maxTrajectory c t r) (Finset.mem_univ i)
      linarith
    have hle1 : maxTrajectory c t i ≤ 1 := by
      have hnn : (0 : ℝ) ≤ ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r :=
        Finset.sum_nonneg fun r _ => (div_pos (Real.exp_pos ((c r : ℝ) * t)) hden_pos).le
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub, hcompl]
    refine (Finset.sum_le_card_nsmul _ _ _ fun r hr =>
      hterm_le r (Finset.ne_of_mem_erase hr)).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · simp only [Pi.single_eq_of_ne hik, sub_zero]
    rw [maxTrajectory, abs_of_pos (div_pos (Real.exp_pos _) hden_pos)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm_pos
    exact (hterm_le i hik).trans (le_mul_of_one_le_left (Real.exp_pos _).le hm1)

/-- **Logarithmic upper bound on the `MAX` halting time**: for any gap `c_j + 1 ≤ c_k`,
`maxTrajectory c` enters and stays in `Metric.closedBall (Pi.single k 1) (1 / 4)` within time
`Real.log (4 * m)`. -/
theorem haltingTime_maxTrajectory_le {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) :
    haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) ≤
      Real.log (4 * (m : ℝ)) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := k.isLt; omega))
  have h1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by cast_linarith [hm]
  have hentry := entersAndStays_closedBall_of_exp_bound (C := (m : ℝ)) (α := 1) (ε := 1 / 4)
    zero_lt_one (by norm_num) fun t ht => by
      simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht
  have hmax_eq : max (0 : ℝ) (Real.log ((m : ℝ) / (1 / 4)) / 1) = Real.log (4 * (m : ℝ)) := by
    rw [div_one, show (m : ℝ) / (1 / 4) = 4 * (m : ℝ) by ring]
    exact max_eq_right (Real.log_nonneg h1)
  rw [hmax_eq] at hentry
  exact haltingTime_le_of_entersAndStays hentry

/-- **Matching logarithmic lower bound on unit-gap `MAX` instances**: when `c_k = 2` and `c_j = 1`
for all `j ≠ k` (`m ≥ 2`), the halting time into `Metric.closedBall (Pi.single k 1) (1 / 4)` is at
least `Real.log (3 * (m - 1))`. -/
theorem le_haltingTime_maxTrajectory_unitGap {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    let c : Fin m → ℚ := fun j => if j = k then 2 else 1
    Real.log (3 * ((m : ℝ) - 1)) ≤
      haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
  intro c
  have hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ) := fun j hjk => by
    simp only [c, hjk, ↓reduceIte, Rat.cast_one, Rat.cast_ofNat]
    norm_num
  have hne : {T : ℝ | EntersAndStays (maxTrajectory c)
      (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) T}.Nonempty :=
    nonempty_entersAndStays_of_convergesExponentially
      ⟨(m : ℝ), 1, Nat.cast_nonneg m, zero_lt_one, fun t ht => by
        simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht⟩
      (by norm_num)
  have hpos : (0 : ℝ) < 3 * ((m : ℝ) - 1) := by cast_linarith [hm]
  have hlt_all : ∀ t : ℝ, t < Real.log (3 * ((m : ℝ) - 1)) →
      t ≤ haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
    intro t ht
    refine le_haltingTime_of_not_mem hne fun hmem => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hk_le := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hmem k
    simp only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs, abs_le] at hk_le
    have hsum : ∑ j : Fin m, Real.exp ((c j : ℝ) * t) =
        Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k, Real.exp ((c j : ℝ) * t) =
          ((m : ℝ) - 1) * Real.exp t := by
        rw [Finset.sum_congr rfl (g := fun _ => Real.exp t)
            (fun j hj => by simp [c, Finset.ne_of_mem_erase hj]),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      simp [c, hrest]
    have hden_pos : 0 < Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← hsum]
      exact sum_exp_pos (by omega) c t
    have hxk : maxTrajectory c t k =
        Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t) := by
      simp [maxTrajectory, c, hsum]
    have hmul := (le_div_iff₀ hden_pos).mp
      (by linarith [hk_le.1, hxk] :
        (3 : ℝ) / 4 ≤ Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t))
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
    have hexp_lt : Real.exp t < 3 * ((m : ℝ) - 1) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr ht
    nlinarith [h2t, hmul, hexp_lt, Real.exp_pos t]
  by_contra hlt
  push Not at hlt
  linarith [hlt_all
    ((haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) +
      Real.log (3 * ((m : ℝ) - 1))) / 2) (by linarith)]

/-! #### General Jacobian spectrum, Hurwitz stability, and reference characteristic time -/

/-- Explicit Jacobian matrix of `maxVectorField m` at the vertex attractor `Pi.single k 1`:
row `k` is `-c`, while each row `i ≠ k` has `c_i - c_k` on the diagonal and `0` elsewhere. -/
@[expose] def maxJacobian (m : ℕ) (c : Fin m → ℚ) (k : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = k then -(c j : ℝ) else if j = i then (c i : ℝ) - (c k : ℝ) else 0

private theorem jacobianMatrix_max_apply {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ)
    (x : Fin m → ℝ) (i j : Fin m) :
    jacobianMatrix (evalField (maxVectorField m) c) x i j =
      (if i = j then (c i : ℝ) - ∑ r : Fin m, (c r : ℝ) * x r else 0) - x i * (c j : ℝ) := by
  let Llin : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ r : Fin m, (c r : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun r =>
    ((c r : ℝ) - ∑ s : Fin m, (c s : ℝ) * x s) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r - (x r) • Llin
  have hfd : HasFDerivAt (evalField (maxVectorField m) c) L x := by
    rw [hasFDerivAt_pi]
    intro r
    have hfn : (fun y : Fin m → ℝ => evalField (maxVectorField m) c y r) =
        fun y => y r * ((c r : ℝ) - ∑ s : Fin m, (c s : ℝ) * y s) :=
      funext fun y => evalField_maxVectorField hm c y r
    rw [hfn]
    have hlin : HasFDerivAt (fun y : Fin m → ℝ => ∑ s : Fin m, (c s : ℝ) * y s) Llin x := by
      have : (fun y : Fin m → ℝ => ∑ s : Fin m, (c s : ℝ) * y s) = Llin := by ext y; simp [Llin]
      rw [this]; exact Llin.hasFDerivAt
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).hasFDerivAt.mul
      ((hasFDerivAt_const (c r : ℝ) x).sub hlin)).congr_fderiv ?_
    ext v
    simp only [Llin, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, add_apply, zero_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rw [jacobianMatrix_apply, hfd.fderiv]
  simp only [L, Llin, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hsumj : ∑ r : Fin m, (c r : ℝ) * Pi.single (M := fun _ => ℝ) j (1 : ℝ) r = (c j : ℝ) := by
    rw [Finset.sum_eq_single j (fun r _ hrj => by simp [Pi.single_eq_of_ne hrj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  rw [hsumj]
  by_cases hij : i = j <;> simp [hij, Pi.single_eq_of_ne]

/-- The Jacobian of `maxVectorField m` (`2 ≤ m`) at `Pi.single k 1` equals `maxJacobian m c k`. -/
theorem jacobianMatrix_max {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (k : Fin m) :
    jacobianMatrix (evalField (maxVectorField m) c) (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) =
      maxJacobian m c k := by
  have hsumStar : ∑ j : Fin m, (c j : ℝ) * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j = (c k : ℝ) := by
    rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp
  ext i j
  rw [jacobianMatrix_max_apply hm c _ i j, hsumStar]
  by_cases hik : i = k
  · subst hik
    by_cases hij : i = j <;> simp [maxJacobian, hij]
  · by_cases hij : i = j
    · subst hij
      simp [maxJacobian, hik]
    · simp [maxJacobian, hik, hij, Ne.symm hij]

/-- The complex spectrum of `maxJacobian m c k` consists exactly of `-c_k` and `c_i - c_k`
(`i ≠ k`), via block-triangularization in `AcyclicStability`. -/
theorem mem_spectrum_maxJacobian_iff {m : ℕ} (c : Fin m → ℚ) (k : Fin m) {μ : ℂ} :
    μ ∈ spectrum ℂ ((maxJacobian m c k).map (algebraMap ℝ ℂ)) ↔
      ∃ i : Fin m, μ = ((if i = k then -(c k : ℝ) else (c i : ℝ) - (c k : ℝ) : ℝ) : ℂ) := by
  let b : Fin m → ℕ := fun i => if i = k then 0 else i.val + 1
  have hb_inj : Function.Injective b := fun i j h => by
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact hi.trans hj.symm
    · simp [b, hi, hj] at h
    · simp [b, hi, hj] at h
    · simp only [b, hi, hj, ↓reduceIte, add_left_inj] at h
      exact Fin.ext h
  have hbt : ((maxJacobian m c k).map (algebraMap ℝ ℂ)).BlockTriangular b := fun i j hij => by
    have hik : i ≠ k := fun h => by simp [b, h] at hij
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [maxJacobian, hik, hji]
  rw [mem_spectrum_of_blockTriangular_injective hb_inj hbt]
  exact exists_congr fun i => by by_cases hik : i = k <;> simp [maxJacobian, hik]

/-- `maxJacobian m c k` is `Cslib.ForMathlib.Matrix.IsHurwitz` whenever `0 < c_k` and `c_i < c_k`
for all `i ≠ k`. -/
theorem isHurwitz_maxJacobian {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hck : (0 : ℝ) < (c k : ℝ)) (hmax : ∀ i : Fin m, i ≠ k → (c i : ℝ) < (c k : ℝ)) :
    Cslib.ForMathlib.Matrix.IsHurwitz (maxJacobian m c k) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := (mem_spectrum_maxJacobian_iff c k).mp hμ
  rw [Complex.ofReal_re]
  by_cases hik : i = k
  · simp [hik, hck]
  · simp only [hik, ↓reduceIte]
    linarith [hmax i hik]

/-- Spectral radius bound for `maxJacobian m c k` when `0 ≤ c_i ≤ c_k ≤ B` for all `i`. -/
theorem norm_le_of_mem_spectrum_maxJacobian {m : ℕ} (c : Fin m → ℚ) (k : Fin m) {B : ℝ}
    (hnonneg : ∀ i : Fin m, (0 : ℝ) ≤ (c i : ℝ)) (hB : (c k : ℝ) ≤ B)
    (hmax : ∀ i : Fin m, (c i : ℝ) ≤ (c k : ℝ))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((maxJacobian m c k).map (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ B := by
  obtain ⟨i, rfl⟩ := (mem_spectrum_maxJacobian_iff c k).mp hμ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]
    constructor <;> linarith [hnonneg k, hB]
  · simp only [hik, ↓reduceIte]
    constructor <;> linarith [hnonneg i, hB, hmax i]

/-- Fixed 2-element reference instance `[1, 2]` (unique maximum at index `1`) for the `MAX` flow. -/
@[expose] def maxRefInstance : MaxInstance where
  entries := [1, 2]
  two_le_length := le_rfl
  pos i := by fin_cases i <;> decide
  maxIdx := 1
  strict_max j hj := by fin_cases j <;> simp_all

private theorem characteristicTime_maxJacobian_two (c : Fin 2 → ℚ)
    (h0 : c 0 + 1 = c 1) (hc1 : (1 : ℝ) ≤ (c 1 : ℝ)) :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)))
      (by omega) = 1 := by
  rw [characteristicTime_eq, spectralDecayRate_eq]
  have hjac : jacobianMatrix (evalField (maxVectorField 2) c)
      (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)) = maxJacobian 2 c 1 :=
    jacobianMatrix_max le_rfl c 1
  have hc01 : (c 0 : ℝ) - (c 1 : ℝ) = -1 := by cast_linarith
  have hset : eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ))) = {1, (c 1 : ℝ)} := by
    ext r
    rw [mem_eigenvalueNegReals_iff, hjac]
    simp only [mem_spectrum_maxJacobian_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨μ, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · simp [hc01]
      · simp
    · rintro (rfl | rfl)
      · exact ⟨(-1 : ℝ), ⟨0, by simp [hc01]⟩, by norm_num⟩
      · exact ⟨(-(c 1 : ℝ) : ℂ), ⟨1, by simp⟩, by simp⟩
  have hmin : (eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) c)
        (Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)))).min'
      (eigenvalueNegReals_nonempty _ (by omega)) = 1 := by
    refine le_antisymm (Finset.min'_le _ 1 (by rw [hset]; simp))
      (Finset.le_min' _ _ _ fun r hr => ?_)
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> linarith
  rw [hmin, inv_one]

/-- The reference characteristic time of the `MAX` flow at `[1, 2]` is `1`. -/
theorem characteristicTime_maxRefJacobian :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))
      (by omega) = 1 :=
  characteristicTime_maxJacobian_two (maxParams maxRefInstance)
    (by
      simp [maxParams, maxRefInstance]
      norm_num)
    (by simp [maxParams, maxRefInstance])

/-- The reference characteristic time of the `{2, 3}`-indicator `MAX` flow at `[1, 2]` is `1`. -/
theorem characteristicTime_maxRefIndicatorJacobian :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) (maxIndicatorParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))
      (by omega) = 1 :=
  characteristicTime_maxJacobian_two (maxIndicatorParams maxRefInstance)
    (by
      simp [maxIndicatorParams, maxRefInstance]
      norm_num)
    (by simp [maxIndicatorParams, maxRefInstance])

/-! #### Threshold readout and unconditional `MAX` in `FCLOG` and `CLOG` -/

/-- Quantized threshold readout for `MAX`: index of the first `1 / 2`-thresholded coordinate bit,
matching `ContinuousTimeSystem.readout` with decoder `List.findIdx id`. -/
@[expose] noncomputable def maxReadout {m : ℕ} (x : Fin m → ℝ) : ℕ :=
  (thresholdBits x).findIdx id

/-- On any closed ball of radius `r < 1 / 2` around `Pi.single k 1`, `maxReadout` recovers
`k.val`. -/
theorem maxReadout_eq_of_mem_closedBall {m : ℕ} (k : Fin m) {r : ℝ} (hr : r < 1 / 2)
    {x : Fin m → ℝ}
    (hx : x ∈ Metric.closedBall (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) r) :
    maxReadout x = k.val := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hcoord (i : Fin m) : |x i - Pi.single (M := fun _ => ℝ) k (1 : ℝ) i| ≤ r := by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hr0).mp hx i
  have hk_true : decide (1 / 2 ≤ x k) = true :=
    decide_eq_true (by linarith [(abs_le.mp (by simpa using hcoord k)).1])
  have hother (j : Fin m) (hjk : j ≠ k) : decide (1 / 2 ≤ x j) = false :=
    decide_eq_false (by
      linarith [(abs_le.mp (by simpa [Pi.single_eq_of_ne hjk] using hcoord j)).2])
  unfold maxReadout thresholdBits
  rw [List.findIdx_eq (by simp [k.isLt])]
  refine ⟨by simpa using hk_true, fun j hj => ?_⟩
  have hjk : (⟨j, by omega⟩ : Fin m) ≠ k := fun h => by
    have := congrArg Fin.val h
    dsimp at this
    omega
  simpa using hother ⟨j, by omega⟩ hjk

private theorem max_length_eq (a : MaxInstance) : max a.entries.length 1 = a.entries.length := by
  have := a.two_le_length
  exact max_eq_left (by omega)

private theorem max_cast_attracts (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc1 : ∀ i, (1 : ℚ) ≤ c i) (hc_gap : ∀ j ≠ a.maxIdx, c j + 1 ≤ c a.maxIdx)
    {n : ℕ} (hn : n = a.entries.length) :
    AttractsExponentiallyOn (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      {x | (fun i => x (Fin.cast hn.symm i)) ∈ maxBasin c a.maxIdx}
      (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) := by
  subst hn
  have hck : (1 : ℝ) ≤ (c a.maxIdx : ℝ) := by exact_mod_cast hc1 a.maxIdx
  have hgap : ∀ j : Fin a.entries.length, j ≠ a.maxIdx →
      (c j : ℝ) + 1 ≤ (c a.maxIdx : ℝ) := fun j hjk => by exact_mod_cast hc_gap j hjk
  exact attractsExponentiallyOn_maxBasin a.two_le_length c a.maxIdx hck hgap

private theorem max_cast_hurwitz (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc0 : ∀ i, (0 : ℚ) < c i) (hc_lt : ∀ i ≠ a.maxIdx, c i < c a.maxIdx)
    {n : ℕ} (hn : n = a.entries.length) :
    Cslib.ForMathlib.Matrix.IsHurwitz
      (jacobianMatrix (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
        (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  rw [jacobianMatrix_max a.two_le_length]
  exact isHurwitz_maxJacobian c a.maxIdx (by exact_mod_cast hc0 a.maxIdx)
    fun i hi => by exact_mod_cast hc_lt i hi

private theorem max_cast_spectral (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    (hc_le : ∀ i, c i ≤ c a.maxIdx) {n : ℕ} (hn : n = a.entries.length) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((jacobianMatrix
      (evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))).map
        (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq] at hμ
  rw [jacobianMatrix_max a.two_le_length] at hμ
  exact norm_le_of_mem_spectrum_maxJacobian c a.maxIdx (fun i => by exact_mod_cast hc0 i)
    (by exact_mod_cast hcB a.maxIdx) (fun i => by exact_mod_cast hc_le i) hμ

private theorem maxTrajectory_weighted_sum_bounds {m : ℕ} (hm : 2 ≤ m)
    (c : Fin m → ℚ) (B : ℕ) (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ)) (t : ℝ) :
    (0 : ℝ) ≤ ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r ∧
      ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r ≤ (B : ℝ) := by
  have hsimp := maxTrajectory_mem_openSimplex (by omega) c t
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast hc0 r) (hsimp.1 r).le, ?_⟩
  calc ∑ r : Fin m, (c r : ℝ) * maxTrajectory c t r
      ≤ ∑ r : Fin m, (B : ℝ) * maxTrajectory c t r :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcB r) (hsimp.1 r).le
    _ = (B : ℝ) * ∑ r : Fin m, maxTrajectory c t r := (Finset.mul_sum ..).symm
    _ = (B : ℝ) := by rw [hsimp.2, mul_one]

private theorem max_cast_jacobianL1 (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    {n : ℕ} (hn : n = a.entries.length) (t : ℝ) (j : Fin n) :
    ∑ i : Fin n, |jacobianMatrix (evalField (maxVectorField n) (fun r => c (Fin.cast hn r)))
      (fun r => maxTrajectory c t (Fin.cast hn r)) i j| ≤ 2 * (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  obtain ⟨havg_lo, havg_hi⟩ := maxTrajectory_weighted_sum_bounds a.two_le_length c B hc0 hcB t
  have hcj0 : (0 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc0 j
  have hcjB : (c j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcB j
  calc ∑ i : Fin a.entries.length, |jacobianMatrix (evalField (maxVectorField a.entries.length) c)
          (maxTrajectory c t) i j|
      ≤ ∑ i : Fin a.entries.length,
          ((if i = j then |(c i : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r|
            else 0) + maxTrajectory c t i * (c j : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [jacobianMatrix_max_apply a.two_le_length c (maxTrajectory c t) i j]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · split_ifs <;> simp
        · rw [abs_of_nonneg (mul_nonneg (hsimp.1 i).le hcj0)]
    _ = |(c j : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r| +
          (∑ i : Fin a.entries.length, maxTrajectory c t i) * (c j : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j),
          Finset.sum_mul]
    _ = |(c j : ℝ) - ∑ r : Fin a.entries.length, (c r : ℝ) * maxTrajectory c t r| + (c j : ℝ) := by
        rw [hsimp.2, one_mul]
    _ ≤ (B : ℝ) + (B : ℝ) := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hcjB
    _ = 2 * (B : ℝ) := by ring

private theorem max_cast_speed (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    {n : ℕ} (hn : n = a.entries.length) (t : ℝ) :
    ‖evalField (maxVectorField n) (fun i => c (Fin.cast hn i))
      (fun i => maxTrajectory c t (Fin.cast hn i))‖ ≤ 2 * (B : ℝ) := by
  subst hn
  simp only [Fin.cast_refl, id_eq]
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [evalField_maxVectorField a.two_le_length]
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  have hxi1 : maxTrajectory c t i ≤ 1 := by
    rw [← hsimp.2]
    exact Finset.single_le_sum (fun j _ => (hsimp.1 j).le) (Finset.mem_univ i)
  obtain ⟨havg_lo, havg_hi⟩ := maxTrajectory_weighted_sum_bounds a.two_le_length c B hc0 hcB t
  have hci_nonneg : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc0 i
  have hci_le : (c i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcB i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hsimp.1 i)]
  have hdiff : |(c i : ℝ) - ∑ j : Fin a.entries.length, (c j : ℝ) * maxTrajectory c t j| ≤
      2 * (B : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [hsimp.1 i, hxi1, hdiff]

private theorem max_cast_integralCurve (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    {n : ℕ} (hn : n = a.entries.length) :
    IsIntegralCurveOn (fun t i => maxTrajectory c t (Fin.cast hn i))
      (fun _ => evalField (maxVectorField n) (fun i => c (Fin.cast hn i)))
      (Set.Ici 0) := by
  subst hn
  exact isIntegralCurveOn_maxTrajectory a.two_le_length c

private theorem max_cast_readout (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    {r : ℝ} (hr : r < 1 / 2) (x : Fin n → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) r) :
    maxReadout x = a.maxIdx.val := by
  subst hn
  exact maxReadout_eq_of_mem_closedBall a.maxIdx hr hx

private theorem max_cast_haltingTime (a : MaxInstance) (c : Fin a.entries.length → ℚ)
    (hc_gap : ∀ j ≠ a.maxIdx, c j + 1 ≤ c a.maxIdx) {n : ℕ} (hn : n = a.entries.length) :
    haltingTime (fun t i => maxTrajectory c t (Fin.cast hn i))
      (Metric.closedBall
        (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))
        (1 / 4)) ≤
      Real.log (4 * (a.entries.length : ℝ)) := by
  subst hn
  refine haltingTime_maxTrajectory_le c a.maxIdx fun j hjk => by exact_mod_cast hc_gap j hjk

private theorem max_paramBound (a : MaxInstance) (c : Fin a.entries.length → ℚ) (B : ℕ)
    (hc0 : ∀ i, (0 : ℚ) ≤ c i) (hcB : ∀ i, c i ≤ (B : ℚ))
    (i : Fin (max a.entries.length 1)) :
    |c (Fin.cast (max_length_eq a) i)| ≤ (B : ℚ) := by
  rw [abs_of_nonneg (hc0 _)]
  exact hcB _

private theorem max_formula_depth :
    nc1Discipline.HasFormulaDepth (fun m => maxVectorField (max m 1)) := by
  have hac0 : ac0Discipline.HasFormulaDepth (fun m => maxVectorField (max m 1)) :=
    let ⟨c, hc⟩ := hasFormulaDepth_ac0_maxVectorField
    ⟨c, fun m i => hc (max m 1) i⟩
  obtain ⟨p, hp, hlen⟩ := maxField_uniform.polyOutLen
  exact hasFormulaDepth_nc1_of_ac0 hac0 ⟨p, hp, fun m => by simpa using hlen m⟩

private theorem max_init_mem_region (a : MaxInstance) (c : Fin a.entries.length → ℚ) :
    (fun _ : Fin a.entries.length => (((a.entries.length : ℚ)⁻¹ : ℚ) : ℝ)) ∈
      maxBasin c a.maxIdx := by
  have hpos : (0 : ℝ) < (a.entries.length : ℝ) := by
    have := a.two_le_length
    exact_mod_cast (by omega : 0 < a.entries.length)
  refine openSimplex_subset_maxBasin c a.maxIdx ⟨fun _ => ?_, ?_⟩
  · simp only [Rat.cast_inv, Rat.cast_natCast]
    exact inv_pos.mpr hpos
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Rat.cast_inv, Rat.cast_natCast]
    exact mul_inv_cancel₀ hpos.ne'

private theorem max_stateBound (a : MaxInstance) (c : Fin a.entries.length → ℚ) (t : ℝ) :
    ‖fun i : Fin (max a.entries.length 1) =>
      maxTrajectory c t (Fin.cast (max_length_eq a) i)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hsimp := maxTrajectory_mem_openSimplex (by have := a.two_le_length; omega) c t
  rw [Real.norm_eq_abs, abs_of_pos (hsimp.1 _), ← hsimp.2]
  exact Finset.single_le_sum (fun j _ => (hsimp.1 j).le) (Finset.mem_univ _)

private theorem maxParams_hc1 (a : MaxInstance) : ∀ i, (1 : ℚ) ≤ maxParams a i := fun i => by
  have := a.pos i; dsimp [maxParams]; exact_mod_cast (by omega : (1 : ℤ) ≤ a.entries[i])

private theorem maxParams_hcGap (a : MaxInstance) :
    ∀ j ≠ a.maxIdx, maxParams a j + 1 ≤ maxParams a a.maxIdx := fun j hj => by
  have := a.strict_max j hj; dsimp [maxParams]
  exact_mod_cast (by omega : a.entries[j] + 1 ≤ a.entries[a.maxIdx])

private theorem indicator_hc1 (a : MaxInstance) : ∀ i, (1 : ℚ) ≤ maxIndicatorParams a i :=
  fun i => by dsimp [maxIndicatorParams]; split_ifs <;> norm_num

private theorem indicator_hcGap (a : MaxInstance) :
    ∀ j ≠ a.maxIdx, maxIndicatorParams a j + 1 ≤ maxIndicatorParams a a.maxIdx :=
  fun j hj => by simp [maxIndicatorParams, hj]; norm_num

private theorem indicator_hcLe (a : MaxInstance) :
    ∀ i, maxIndicatorParams a i ≤ (3 : ℚ) := fun i => by
  dsimp [maxIndicatorParams]; split_ifs <;> norm_num

private noncomputable def mkMaxSystem {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (toMax : α → MaxInstance) (B : ℕ)
    (paramsFn : ∀ a : α, Fin (toMax a).entries.length → ℚ)
    (hc1 : ∀ a i, (1 : ℚ) ≤ paramsFn a i)
    (hcB : ∀ a i, paramsFn a i ≤ (B : ℚ))
    (hcGap : ∀ a, ∀ j ≠ (toMax a).maxIdx, paramsFn a j + 1 ≤ paramsFn a (toMax a).maxIdx)
    (hshape : BitComputableIn nc1Discipline.paramClass encIn encUnary
      (fun a => (toMax a).entries.length))
    (hparams : BitComputableIn nc1Discipline.paramClass encIn encRatList
      (fun a => List.ofFn (paramsFn a)))
    (hinit : BitComputableIn nc1Discipline.initClass encIn encRatList
      (fun a => List.ofFn fun _ : Fin (toMax a).entries.length =>
        (((toMax a).entries.length : ℚ))⁻¹))
    (ref : α) (decode : List Bool → β)
    (hdec : BitComputableIn nc1Discipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem encIn encOut nc1Discipline where
  shape := fun a => (toMax a).entries.length
  dim := fun m => max m 1
  dim_pos := fun m => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  dim_poly := PolynomiallyBounded.of_forall_le 1 1 fun m => by simp
  paramDim := fun m => max m 1
  paramDim_poly := PolynomiallyBounded.of_forall_le 1 1 fun m => by simp
  params := fun a i => paramsFn a (Fin.cast (max_length_eq (toMax a)) i)
  exists_paramBound := ⟨(B : ℚ), fun a i => max_paramBound (toMax a) (paramsFn a) B
    (fun j => zero_le_one.trans (hc1 a j)) (hcB a) i⟩
  field := fun m => maxVectorField (max m 1)
  elementary := {
    exists_constSet :=
      let ⟨C, hC⟩ := isElementaryFamily_maxVectorField.exists_constSet
      ⟨C, fun m i => hC (max m 1) i⟩
    exists_degBound :=
      let ⟨D, hD⟩ := isElementaryFamily_maxVectorField.exists_degBound
      ⟨D, fun m i => hD (max m 1) i⟩
    exists_coeffBound :=
      let ⟨C, hC, hc⟩ := isElementaryFamily_maxVectorField.exists_coeffBound
      ⟨C, hC, fun m i s => hc (max m 1) i s⟩
    noParamMul := fun m i => isElementaryFamily_maxVectorField.noParamMul (max m 1) i
  }
  shape_uniform := hshape
  params_uniform := by
    convert hparams using 1
    funext a
    exact List.ext_getElem (by simp [max_length_eq (toMax a)]) fun _ _ _ => by
      simp only [List.getElem_ofFn, Fin.cast_mk]
  field_uniform := maxField_uniform
  formula_depth := max_formula_depth
  init := fun a _ => (((toMax a).entries.length : ℚ))⁻¹
  init_uniform := by
    convert hinit using 1
    funext a
    exact List.ext_getElem (by simp [max_length_eq (toMax a)]) fun _ _ _ => by
      simp only [List.getElem_ofFn]
  attractor := fun a i =>
    Pi.single (M := fun _ => ℝ) (toMax a).maxIdx (1 : ℝ) (Fin.cast (max_length_eq (toMax a)) i)
  region := fun a =>
    {x | (fun i : Fin (toMax a).entries.length =>
      x (Fin.cast (max_length_eq (toMax a)).symm i)) ∈
      maxBasin (paramsFn a) (toMax a).maxIdx}
  init_mem_region a := max_init_mem_region (toMax a) (paramsFn a)
  attracts a := max_cast_attracts (toMax a) (paramsFn a) (hc1 a) (hcGap a)
    (max_length_eq (toMax a))
  precision := fun _ => 1 / 4
  precision_lt_half := fun _ => by norm_num
  exists_precisionLowerBound := ⟨1 / 4, by norm_num, fun _ => le_rfl⟩
  trajectory := fun a t i =>
    maxTrajectory (paramsFn a) t (Fin.cast (max_length_eq (toMax a)) i)
  trajectory_init a := funext fun _ => by simp [maxTrajectory_zero]
  trajectory_isIntegralCurveOn a :=
    max_cast_integralCurve (toMax a) (paramsFn a) (max_length_eq (toMax a))
  exists_stateBound := ⟨1, fun a t _ => max_stateBound (toMax a) (paramsFn a) t⟩
  exists_speedBound := ⟨2 * (B : ℝ), fun a t _ =>
    max_cast_speed (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (max_length_eq (toMax a)) t⟩
  exists_jacobianL1Bound := ⟨2 * (B : ℝ), fun a t _ j =>
    max_cast_jacobianL1 (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (max_length_eq (toMax a)) t j⟩
  attractor_hurwitz a := max_cast_hurwitz (toMax a) (paramsFn a)
    (fun j => zero_lt_one.trans_le (hc1 a j))
    (fun j hj => lt_of_lt_of_le (lt_add_one _) (hcGap a j hj)) (max_length_eq (toMax a))
  exists_spectralBound := ⟨(B : ℝ), fun a _ hμ =>
    max_cast_spectral (toMax a) (paramsFn a) B (fun j => zero_le_one.trans (hc1 a j))
      (hcB a) (fun j => by
        by_cases h : j = (toMax a).maxIdx
        · simp [h]
        · linarith [hcGap a j h])
      (max_length_eq (toMax a)) hμ⟩
  decode := decode
  decode_uniform := hdec
  ref := ref

private noncomputable def boundedMaxSystemCore (B : ℕ) (hB : 2 ≤ B) {β : Type}
    {encOut : β ↪ List Bool} (decode : List Bool → β)
    (hdec : BitComputableIn nc1Discipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem (encBoundedMaxInstance B) encOut nc1Discipline :=
  mkMaxSystem BoundedMaxInstance.toMaxInstance B (fun a => maxParams a.toMaxInstance)
    (fun a => maxParams_hc1 a.toMaxInstance)
    (fun a j => by dsimp [maxParams]; exact_mod_cast a.le_bound j)
    (fun a => maxParams_hcGap a.toMaxInstance)
    (boundedMaxShape_uniform B) (boundedMaxParams_uniform B) (boundedMaxInit_uniform B)
    ⟨maxRefInstance, fun i => by fin_cases i <;> simp [maxRefInstance] <;> omega⟩
    decode hdec

private noncomputable def maxSystemCore {β : Type} {encOut : β ↪ List Bool}
    (decode : List Bool → β)
    (hdec : BitComputableIn nc1Discipline.paramClass encBits encOut decode) :
    ContinuousTimeSystem encMaxInstance encOut nc1Discipline :=
  mkMaxSystem id 3 maxIndicatorParams indicator_hc1 indicator_hcLe indicator_hcGap
    maxShape_uniform maxIndicatorParams_uniform maxInit_uniform maxRefInstance decode hdec

private theorem maxZero_readout (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    {r : ℝ} (hr : r < 1 / 2) (x : Fin n → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) r) :
    (thresholdBits x).headD false = indicator maxZeroLang a := by
  subst hn
  have h0 : 0 < a.entries.length := by have := a.two_le_length; omega
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hx0 := (pi_norm_le_iff_of_nonneg hr0).mp hx ⟨0, h0⟩
  simp only [Pi.sub_apply, Fin.cast_refl, id_eq, Real.norm_eq_abs, abs_le] at hx0
  have hhead : (thresholdBits x).headD false = decide (1 / 2 ≤ x ⟨0, h0⟩) := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, thresholdBits, List.getElem?_ofFn,
      dite_eq_left h0, Option.getD_some]
  rw [hhead]
  by_cases hzero : a.maxIdx.val = 0
  · have hi : (⟨0, h0⟩ : Fin a.entries.length) = a.maxIdx := Fin.ext hzero.symm
    rw [hi, Pi.single_eq_same, ← hi] at hx0
    simp [indicator, maxZeroLang, hzero]
    linarith
  · have hi : (⟨0, h0⟩ : Fin a.entries.length) ≠ a.maxIdx :=
      fun h => hzero (congrArg Fin.val h).symm
    simp only [Pi.single_eq_of_ne hi] at hx0
    simp [indicator, maxZeroLang, hzero]
    linarith

private theorem maxHead_uniform :
    BitComputableIn nc1Discipline.paramClass encBits encBool (fun bs => bs.headD false) :=
  (bitComputableIn_AC0_of_head encBool (fun bs => bs.headD false) fun _ _ h => by
    simp [h]).of_ac0_to_nc1

private theorem max_normalizedHaltingTime_le {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (S : ContinuousTimeSystem encIn encOut nc1Discipline) (a : α)
    (m : ℕ) (hm : 0 < m) (htau : S.refCharacteristicTime = 1)
    (hhalt : S.haltingTimeAt a ≤ Real.log (4 * (m : ℝ))) (hlen : m ≤ (encIn a).length) :
    S.normalizedHaltingTime a ≤ 1 * Real.log (((encIn a).length : ℝ) + 2) + Real.log 4 := by
  rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (((encIn a).length : ℝ) + 2) :=
    Real.log_le_log hm_pos (by exact_mod_cast Nat.le_trans hlen (Nat.le_add_right _ 2))
  have hmul : Real.log (4 * (m : ℝ)) = Real.log 4 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hm_pos.ne'
  linarith

private theorem mkMaxSystem_mem_FCLOG {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (S : ContinuousTimeSystem encIn encOut nc1Discipline)
    (toMax : α → MaxInstance) (f : α → β) (htau : S.refCharacteristicTime = 1)
    (hread : ∀ a x, x ∈ Metric.closedBall (S.attractor a) (S.precision a + 1 / 8) →
      S.readout x = f a)
    (hhalt : ∀ a, S.haltingTimeAt a ≤ Real.log (4 * ((toMax a).entries.length : ℝ)))
    (hlen : ∀ a, (toMax a).entries.length ≤ (encIn a).length) :
    f ∈ FCLOG encIn encOut :=
  ⟨S, 1, Real.log 4, zero_le_one, Real.log_nonneg (by norm_num),
    ⟨1 / 8, by norm_num, hread⟩, fun a =>
    max_normalizedHaltingTime_le S a (toMax a).entries.length
      (by have := (toMax a).two_le_length; omega) htau (hhalt a) (hlen a)⟩

/-- **Unconditional bounded-entry `MAX ∈ FCLOG`** ([BenHurSiegelmannFishman2002]):
for every integer bound `B ≥ 2`, `boundedMaxIndexFun B` lies in
`FCLOG (encBoundedMaxInstance B) encNat`, feeding raw input entries `a.entries` directly into the
replicator ODE with all dynamical, attraction, spectral, readout, `Θ(log m)` halting-time, and
`LogspaceUniformNC 1` circuit obligations proved unconditionally. -/
theorem boundedMaxIndex_mem_FCLOG (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxIndexFun B ∈ FCLOG (encBoundedMaxInstance B) encNat :=
  mkMaxSystem_mem_FCLOG (boundedMaxSystemCore B hB (fun bs => bs.findIdx id) maxDecode_uniform)
    BoundedMaxInstance.toMaxInstance (boundedMaxIndexFun B) characteristicTime_maxRefJacobian
    (fun a x hx => max_cast_readout a.toMaxInstance (max_length_eq a.toMaxInstance)
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx)
    (fun a => max_cast_haltingTime a.toMaxInstance (maxParams a.toMaxInstance)
      (maxParams_hcGap a.toMaxInstance) (max_length_eq a.toMaxInstance))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

/-- **Unconditional bounded-entry decision `MAX ∈ CLOG`**: testing whether the unique maximum of
a `BoundedMaxInstance B` (`B ≥ 2`) sits at index `0` lies in `CLOG (encBoundedMaxInstance B)`. -/
theorem boundedMaxZeroLang_mem_CLOG (B : ℕ) (hB : 2 ≤ B) :
    boundedMaxZeroLang B ∈ CLOG (encBoundedMaxInstance B) :=
  mkMaxSystem_mem_FCLOG (boundedMaxSystemCore B hB (fun bs => bs.headD false) maxHead_uniform)
    BoundedMaxInstance.toMaxInstance (indicator (boundedMaxZeroLang B))
    characteristicTime_maxRefJacobian
    (fun a x hx => by
      have hind : indicator (boundedMaxZeroLang B) a = indicator maxZeroLang a.toMaxInstance := by
        by_cases h : a.maxIdx.val = 0 <;> simp [indicator, boundedMaxZeroLang, maxZeroLang, h]
      exact (maxZero_readout a.toMaxInstance (max_length_eq a.toMaxInstance)
        (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx).trans hind.symm)
    (fun a => max_cast_haltingTime a.toMaxInstance (maxParams a.toMaxInstance)
      (maxParams_hcGap a.toMaxInstance) (max_length_eq a.toMaxInstance))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

/-- **Unconditional general `MAX ∈ FCLOG`** ([BenHurSiegelmannFishman2002]):
for arbitrary-bit-width positive integer lists `MaxInstance`, precomputing the unique-maximum
indicator into `{2, 3}` in `nc1Discipline.paramClass = LogspaceUniformNC 1`
(`maxIndicatorParams`) keeps parameter, speed, and spectral bounds `≤ 3` (`τ_ref = 1`,
halting time `O(log (L + 2))`) and places `maxIndexFun` unconditionally in
`FCLOG encMaxInstance encNat`. -/
theorem maxIndex_mem_FCLOG : maxIndexFun ∈ FCLOG encMaxInstance encNat :=
  mkMaxSystem_mem_FCLOG (maxSystemCore (fun bs => bs.findIdx id) maxDecode_uniform)
    id maxIndexFun characteristicTime_maxRefIndicatorJacobian
    (fun a x hx => max_cast_readout a (max_length_eq a)
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx)
    (fun a => max_cast_haltingTime a (maxIndicatorParams a) (indicator_hcGap a)
      (max_length_eq a))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

/-- **Unconditional general decision `MAX ∈ CLOG`** ([BenHurSiegelmannFishman2002]):
deciding whether the unique maximum of an arbitrary-bit-width `MaxInstance` sits at index `0`
(`maxZeroLang`) lies unconditionally in `CLOG encMaxInstance`, precomputing the `{2, 3}`
unique-maximum indicator in `nc1Discipline.paramClass = LogspaceUniformNC 1`. -/
theorem maxZeroLang_mem_CLOG : maxZeroLang ∈ CLOG encMaxInstance :=
  mkMaxSystem_mem_FCLOG (maxSystemCore (fun bs => bs.headD false) maxHead_uniform)
    id (indicator maxZeroLang) characteristicTime_maxRefIndicatorJacobian
    (fun a x hx => maxZero_readout a (max_length_eq a)
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 < 1 / 2) x hx)
    (fun a => max_cast_haltingTime a (maxIndicatorParams a) (indicator_hcGap a)
      (max_length_eq a))
    (fun a => Turing.MultiTapeTM.length_le_length_encList encIntBin a.entries)

end Cslib.Complexity.ContinuousTime
