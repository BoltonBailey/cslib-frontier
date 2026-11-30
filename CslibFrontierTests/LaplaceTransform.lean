/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of Laplace transforms and transfer functions)

import CslibFrontier.Foundations.Analysis.LaplaceTransform.Deriv
import CslibFrontier.Foundations.Analysis.LaplaceTransform.Uniqueness
import CslibFrontier.Foundations.Analysis.ODE.LaplaceImpulseResponse
import CslibFrontierTests.TransferFunction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # Tests for Laplace transforms of LTI responses

A `module` client using the public statements only.

* Milestone 1: `laplace (exp (-t)) s = 1 / (s + 1)` and `laplace (t exp (-t)) s = 1 / (s + 1) ^ 2`
  on `re s > -1`; holomorphy; the derivative rule for `f = exp (-t)`; the convolution theorem for
  `exp (-t) ∗ exp (-t)`; the derivative rule for `f = exp (2 t)`, whose derivative has the larger
  constant `2`.
* The RC circuit `A = -1/τ`, `B = 1/τ`, `C = 1`, `D = 0` with `τ > 0`: `H s = 1 / (τ s + 1)`,
  `laplace h s = 1 / (τ s + 1)` on `re s > -1/τ`, and `laplace y = H · laplace u` for every
  admissible input.
* The repeated pole `A = !![-1, 1; 0, -1]`, `B = (0, 1)ᵀ`, `C = (1, 0)`: `h t = t exp (-t)`,
  `H s = 1 / (s + 1) ^ 2` for `s ≠ -1`, and `laplace h = H` on a half-plane `re s > -α`, `α > 0`,
  obtained from the stability of `A`; the transform computed in milestone 1 agrees with it; `-1`
  is a pole of `H`.
* A hidden unstable mode, `A = diag (1, -1, -3)`, `B = (0, 1, 1)ᵀ`, `C = (0, 1, -2)`: `1` is an
  eigenvalue of `A` but not a pole of `H`; `laplace h = H` on `re s > -1`. The systems `hidden`
  and `Adef` and their transfer functions come from `CslibFrontierTests.TransferFunction`.
* Transforms of measures (#8866): the unit step `F = 1_{[0, ∞)}` as a `StieltjesFunction` has
  measure `δ₀`, whose transform on `[0, ∞)` counts the atom at `0` and is `1`; the closed-interval
  measure cutoffs over `[0, R]` tend to it. `ℒ[δ_a] = exp (-a s)`; convolution with `δ_a` delays,
  `ℒ[δ_a ⋆ g] = exp (-a s) ℒ[g]`.
* Impulse responses as measures: a pure gain `y = 2 u` has `h = 2 δ₀` and `ℒ[h] = H = 2`, while
  the function transform of its response kernel is `0 = H - D`; for the RC circuit with `τ > 0`,
  `ℒ[h] = 1 / (τ s + 1)` on `re s > -1/τ`, and on the same half-plane the response to an impulse
  input at `a ≥ 0` has transform `exp (-a s) / (τ s + 1)`.
* Uniqueness (Lerch's theorem), reusing the fixtures above: `exp (-t) ∗ exp (-t) = t exp (-t)`
  a.e. on `(0, ∞)`, since both have transform `1 / (s + 1) ^ 2` on `re s > -1`; the continuous
  form identifies `exp (-t)` with any continuous function of exponential order with transform
  `1 / (s + 1)`; a function whose transform converges absolutely at `1` and vanishes at
  `1, 3, 5, …` is `0` a.e. A second RC realization `rc'`, `A = -1/τ`, `B = 1`, `C = 1/τ`, has the
  same transfer function as `rc` for every `τ`: for `τ > 0` it is `1 / (τ s + 1)` on
  `re s > -1/τ` (`transferFunction_rc`), and for `τ = 0` both are `0`. So the two realizations
  have the same impulse response on `[0, ∞)` and the same zero-state output for every continuous
  input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LaplaceTransform

open Set Matrix NormedSpace LTISystem CslibFrontierTests.TransferFunction Filter Topology
  MeasureTheory

/-! ### Milestone 1 -/

theorem laplace_exp_neg {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => Complex.exp (-t)) s = 1 / (s + 1) := by
  have h := laplace_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul, sub_neg_eq_add] at h
  exact h

theorem laplaceConvergent_exp_neg {s : ℂ} (hs : -1 < s.re) :
    LaplaceConvergent (fun t : ℝ => Complex.exp (-t)) s := by
  have h := laplaceConvergent_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul] at h
  exact h

theorem laplace_mul_exp_neg {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => (t : ℂ) * Complex.exp (-t)) s = 1 / (s + 1) ^ 2 := by
  have h := laplace_mul_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul, sub_neg_eq_add] at h
  exact h

theorem laplaceConvergent_mul_exp_neg {s : ℂ} (hs : -1 < s.re) :
    LaplaceConvergent (fun t : ℝ => (t : ℂ) * Complex.exp (-t)) s := by
  have h := laplaceConvergent_mul_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul] at h
  exact h

theorem norm_exp_neg_le (t : ℝ) : ‖Complex.exp (-t)‖ ≤ 1 * Real.exp (-1 * t) := by
  rw [one_mul, Complex.norm_exp, neg_one_mul]
  simp

/-- `laplace (exp (-t))` is holomorphic on `re s > -1`. -/
example : DifferentiableOn ℂ (laplace fun t : ℝ => Complex.exp (-t)) {s | -1 < s.re} :=
  differentiableOn_laplace (Continuous.aestronglyMeasurable (by fun_prop))
    fun t _ => norm_exp_neg_le t

/-- The derivative rule for `f t = exp (-t)`, `f' t = -exp (-t)`, `f 0 = 1`:
`laplace f' s = s laplace f s - 1`. -/
example {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => -Complex.exp (-t)) s = s * (1 / (s + 1)) - 1 := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ : ℝ => Complex.exp (-τ)) (-Complex.exp (-t)) t :=
    fun t _ => by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg).cexp
  rw [laplace_deriv (Continuous.continuousWithinAt (by fun_prop)) hd
    (fun t _ => norm_exp_neg_le t) (fun t _ => by rw [norm_neg]; exact norm_exp_neg_le t)
    (by simpa using hs) (by simpa using hs), laplace_exp_neg hs]
  simp

/-- The derivative rule for `f t = exp (2 t)`, `f' t = 2 exp (2 t)`: the natural bounds have
different constants, `‖f t‖ ≤ 1 · exp (2 t)` and `‖f' t‖ ≤ 2 · exp (2 t)`. -/
example {s : ℂ} (hs : 2 < s.re) :
    laplace (fun t : ℝ => 2 * Complex.exp (2 * t)) s = s * (1 / (s - 2)) - 1 := by
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun τ : ℝ => Complex.exp (2 * τ)) (2 * Complex.exp (2 * t)) t := fun t _ => by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul 2).cexp
  rw [laplace_deriv (M := 1) (M' := 2) (σ := 2) (σ' := 2)
    (Continuous.continuousWithinAt (by fun_prop)) hd
    (fun t _ => by rw [one_mul, Complex.norm_exp]; simp)
    (fun t _ => by rw [norm_mul, Complex.norm_exp]; simp) hs hs,
    laplace_cexp (a := 2) (by simpa using hs)]
  simp

/-- The convolution theorem for `exp (-t) ∗ exp (-t)` (which is `t exp (-t)`). -/
theorem laplace_causalConvolution_exp_neg {s : ℂ} (hs : -1 < s.re) :
    laplace (causalConvolution (ContinuousLinearMap.mul ℂ ℂ) (fun t : ℝ => Complex.exp (-t))
      (fun t : ℝ => Complex.exp (-t))) s = 1 / (s + 1) ^ 2 := by
  rw [laplace_causalConvolution _ (laplaceConvergent_exp_neg hs) (laplaceConvergent_exp_neg hs),
    ContinuousLinearMap.mul_apply', laplace_exp_neg hs, div_mul_div_comm, one_mul, sq]

/-! ### The RC circuit -/

/-- The RC circuit with time constant `τ = R C`. -/
noncomputable abbrev rc (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![τ⁻¹], !![1], !![0]⟩

theorem exp_smul_rc (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exp (t • (rc τ).A) = !![Real.exp (-τ⁻¹ * t)] := by
  have h := exp_smul_mul_eq_of_hasDerivWithinAt (A := (rc τ).A)
    (X := fun σ => !![Real.exp (-τ⁻¹ * σ)]) ?_ ht
  · have h1 : (!![Real.exp (-τ⁻¹ * 0)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [h1, Matrix.mul_one] at h
    exact h
  · intro j σ _
    fin_cases j
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    fin_cases k
    have h := ((hasDerivAt_id σ).const_mul (-τ⁻¹)).exp
    simp only [id, mul_one] at h
    convert h using 1
    · funext σ
      simp
    · simp [mulVec, dotProduct]
      ring

theorem abs_exp_smul_rc_le (τ : ℝ) :
    ∀ t ∈ Ioi (0 : ℝ), ∀ i j, |exp (t • (rc τ).A) i j| ≤ 1 * Real.exp (-τ⁻¹ * t) := by
  intro t ht i j
  fin_cases i
  fin_cases j
  rw [exp_smul_rc τ (le_of_lt ht)]
  simp [abs_of_pos (Real.exp_pos _)]

theorem transferFunction_rc {τ : ℝ} (hτ : τ ≠ 0) {s : ℂ} (hs : (τ : ℂ) * s + 1 ≠ 0) :
    (rc τ).transferFunction s 0 0 = 1 / (τ * s + 1) := by
  have hne : s + (τ : ℂ)⁻¹ ≠ 0 := by
    intro h
    apply hs
    have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
    calc (τ : ℂ) * s + 1 = τ * (s + (τ : ℂ)⁻¹) := by field_simp
      _ = 0 := by rw [h, mul_zero]
  have hA : s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (rc τ).A.map (algebraMap ℝ ℂ) =
      !![s + (τ : ℂ)⁻¹] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hinv : (!![s + (τ : ℂ)⁻¹])⁻¹ = !![(s + (τ : ℂ)⁻¹)⁻¹] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [hne]
  unfold LTISystem.transferFunction
  rw [hA, hinv]
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp [Matrix.mul_apply]
  field_simp

theorem mul_add_one_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -τ⁻¹ < s.re) :
    (τ : ℂ) * s + 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re, Complex.zero_re] at h1
  have h2 : -1 < τ * s.re := by
    have := mul_lt_mul_of_pos_left hs hτ
    rwa [mul_neg, mul_inv_cancel₀ hτ.ne'] at this
  linarith

/-- **The RC circuit, impulse response.** `laplace h s = 1 / (τ s + 1)` on `re s > -1/τ`. -/
example {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -τ⁻¹ < s.re) :
    laplace (fun t => ((rc τ).responseKernel t 0 0 : ℂ)) s = 1 / (τ * s + 1) := by
  rw [laplace_responseKernel_eq_transferFunction_sub (rc τ) (abs_exp_smul_rc_le τ) hs,
    transferFunction_rc hτ.ne' (mul_add_one_ne_zero hτ hs)]
  simp

/-- **The RC circuit, forced response.** For every solution with zero initial state driven by a
continuous input whose transform converges at `s`, `laplace y s = laplace u s / (τ s + 1)` on
`re s > -1/τ`. -/
example {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -τ⁻¹ < s.re) {u : ℝ → Fin 1 → ℝ}
    {x : ℝ → Fin 1 → ℝ} (hx : (rc τ).IsSolutionOn u x (Ici 0)) (hx₀ : x 0 = 0)
    (hu : ContinuousOn u (Ici 0)) (huL : LaplaceConvergent (fun t j => (u t j : ℂ)) s) :
    laplace (fun t i => ((((rc τ).C *ᵥ x t + (rc τ).D *ᵥ u t) i : ℝ) : ℂ)) s 0 =
      1 / (τ * s + 1) * laplace (fun t j => (u t j : ℂ)) s 0 := by
  rw [hx.laplace_output hx₀ hu huL (abs_exp_smul_rc_le τ) hs]
  simp only [mulVec, dotProduct, Fin.sum_univ_one]
  rw [transferFunction_rc hτ.ne' (mul_add_one_ne_zero hτ hs)]

/-! ### The repeated pole -/

/-- A Jordan block with eigenvalue `-1`, `B = (0, 1)ᵀ`, `C = (1, 0)`, `D = 0`. -/
abbrev repeatedPole : LTISystem (Fin 2) (Fin 1) (Fin 1) :=
  ⟨!![-1, 1; 0, -1], !![0; 1], !![1, 0], 0⟩

/-- `h t = t exp (-t)`, certified from a realization. -/
theorem responseKernel_repeatedPole {t : ℝ} (ht : 0 ≤ t) :
    repeatedPole.responseKernel t = !![t * Real.exp (-t)] := by
  rw [responseKernel_eq_of_hasDerivWithinAt
    (X := fun τ => !![τ * Real.exp (-τ); Real.exp (-τ)]) _ _ ht]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro j τ _
    fin_cases j
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    have he := (hasDerivAt_neg τ).exp
    fin_cases k
    · convert (hasDerivAt_id τ).mul he using 1
      · funext σ
        simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · convert he using 1
      · funext σ
        simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The milestone-1 transform of the repeated-pole kernel: `1 / (s + 1) ^ 2` on `re s > -1`. -/
theorem laplace_responseKernel_repeatedPole {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t => (repeatedPole.responseKernel t 0 0 : ℂ)) s = 1 / (s + 1) ^ 2 := by
  rw [laplace_congr (g := fun t : ℝ => (t : ℂ) * Complex.exp (-t)) fun t ht => by
    simp [responseKernel_repeatedPole (le_of_lt ht)]]
  exact laplace_mul_exp_neg hs

theorem isHurwitz_repeatedPole : repeatedPole.A.IsHurwitz := isHurwitz_Adef

/-- `H s = 1 / (s + 1) ^ 2` for `s ≠ -1`, computed algebraically. -/
theorem transferFunction_repeatedPole {s : ℂ} (hs : s + 1 ≠ 0) :
    repeatedPole.transferFunction s 0 0 = 1 / (s + 1) ^ 2 := by
  have hA : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - repeatedPole.A.map (algebraMap ℝ ℂ) =
      !![s + 1, -1; 0, s + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv : (!![s + 1, -1; 0, s + 1])⁻¹ = !![(s + 1)⁻¹, ((s + 1) ^ 2)⁻¹; 0, (s + 1)⁻¹] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    ring
  unfold LTISystem.transferFunction
  rw [hA, hinv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The repeated pole, frequency domain.** By stability there is `α > 0` such that on
`re s > -α` the transfer function equals the transform of the impulse response; with the
milestone-1 transform this gives `H s = 1 / (s + 1) ^ 2` there, in agreement with
`transferFunction_repeatedPole`. -/
example : ∃ α > 0, ∀ s : ℂ, -α < s.re → -1 < s.re →
    repeatedPole.transferFunction s 0 0 = 1 / (s + 1) ^ 2 := by
  obtain ⟨M, α, hα, h⟩ := isHurwitz_repeatedPole.isExponentiallyStable
  refine ⟨α, hα, fun s hs h1 => ?_⟩
  have e := laplace_responseKernel_eq_transferFunction_sub repeatedPole
    (abs_exp_smul_apply_le_of_forall_norm_le h) hs 0 0
  rw [laplace_responseKernel_repeatedPole h1] at e
  simpa using e.symm

/-- Every pole of the repeated-pole transfer function has real part at most `-α` for some
`α > 0`, from the stability of `A`. -/
example : ∃ α > 0, ∀ z : ℂ,
    meromorphicOrderAt (fun s => repeatedPole.transferFunction s 0 0) z < 0 → z.re ≤ -α :=
  let ⟨α, hα, h⟩ := exists_pos_re_le_of_meromorphicOrderAt_neg_of_isExponentiallyStable
    repeatedPole isHurwitz_repeatedPole.isExponentiallyStable
  ⟨α, hα, h 0 0⟩

/-- **The repeated pole is a pole.** `-1` is a pole of `H`, although `H (-1) = 0` there by the
junk value of the matrix inverse: the order sees only a punctured neighbourhood. -/
example : meromorphicOrderAt (fun s => repeatedPole.transferFunction s 0 0) (-1) < 0 := by
  have h : (fun s => repeatedPole.transferFunction s 0 0) =ᶠ[𝓝[≠] (-1 : ℂ)]
      (· - (-1)) ^ (-2 : ℤ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ -1)
    rw [transferFunction_repeatedPole fun h => hs (eq_neg_of_add_eq_zero_left h)]
    simp [_root_.zpow_neg]
  rw [meromorphicOrderAt_congr h, meromorphicOrderAt_zpow_id_sub_const]
  decide

/-! ### The hidden unstable mode -/

/-- **Hidden-mode warning, poles.** `1` is an eigenvalue of `hidden.A` (`one_mem_spectrum`), but
it is not a pole of `H`: the order of `H` at `1` is nonnegative. -/
example : 0 ≤ meromorphicOrderAt (fun s => hidden.transferFunction s 0 0) 1 := by
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (differentiableOn_transferFunction_hidden.analyticAt
    (hopen.mem_nhds (by norm_num))).meromorphicOrderAt_nonneg

/-- `h t = exp (-t) - 2 exp (-3 t)`: the unstable mode is invisible in the impulse response. -/
theorem responseKernel_hidden (t : ℝ) :
    hidden.responseKernel t 0 0 = Real.exp (-t) - 2 * Real.exp (-3 * t) := by
  have hA : hidden.A = diagonal d := rfl
  rw [responseKernel_eq, hA, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, ← Real.exp_eq_exp_ℝ]
  simp [TransferFunction.hidden, d]
  ring_nf

/-- **Hidden-mode warning, transforms.** Although the flow of `hidden.A` grows like `exp t`, the
transform of the impulse response converges on `re s > -1` and equals `H` there. -/
example {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t => (hidden.responseKernel t 0 0 : ℂ)) s = hidden.transferFunction s 0 0 := by
  have h1 := laplaceConvergent_cexp (a := -1) (s := s) (by simpa using hs)
  have h3 := (laplaceConvergent_cexp (a := -3) (s := s) (by simp; linarith)).const_mul 2
  rw [laplace_congr (g := fun t : ℝ => Complex.exp (-1 * t) - 2 * Complex.exp (-3 * t))
    fun t _ => by simp [responseKernel_hidden], laplace_sub h1 h3, laplace_const_mul,
    laplace_cexp (by simpa using hs), laplace_cexp (by simp; linarith),
    transferFunction_hidden (ne_zero_of_re hs).1 (ne_zero_of_re hs).2, g]
  obtain ⟨n1, n3⟩ := ne_zero_of_re hs
  rw [sub_neg_eq_add, sub_neg_eq_add]
  field_simp
  ring

/-! ### The unit step -/

/-- The unit step `1_{[0, ∞)}`, right-continuous, as a Stieltjes function. -/
noncomputable def unitStep : StieltjesFunction ℝ where
  toFun t := if 0 ≤ t then 1 else 0
  mono' a b hab := by
    by_cases ha : 0 ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : 0 ≤ b <;> simp [ha, hb]
  right_continuous' x := by
    by_cases hx : 0 ≤ x
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun y (hy : x ≤ y) => by simp [hx.trans hy])
        (by simp [hx])
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hx)))
          fun y (hy : y < 0) => by simpa using hy) (by simp [hx])

/-- The measure of the unit step is the Dirac measure at `0`. -/
theorem measure_unitStep : unitStep.measure = Measure.dirac 0 := by
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [StieltjesFunction.measure_Ioc, Measure.dirac_apply' _ measurableSet_Ioc]
  change ENNReal.ofReal ((if 0 ≤ b then 1 else 0) - (if 0 ≤ a then 1 else 0)) = _
  by_cases ha : 0 ≤ a
  · simp [ha, ha.trans hab.le]
  · by_cases hb : 0 ≤ b
    · simp [ha, hb, indicator_of_mem (show (0 : ℝ) ∈ Ioc a b from ⟨not_le.1 ha, hb⟩)]
    · simp [ha, hb]

/-- **`ℒ[δ₀] = 1` from the unit step.** The transform of the unit step's measure counts the atom
at `0`, so it is `1` for every `s`. This is Widder's `∫₀^∞ e^{-st} dα(t)` for the normalized
`α` with `α(0) = 0` and `α = 1` on `(0, ∞)`; for `α = F` itself, with `F 0 = 1`, Widder's sums
telescope to `F R - F 0 = 0`. -/
example (s : ℂ) : unitStep.measure.laplace (1 : ℝ → ℂ) s = 1 := by
  rw [measure_unitStep, Measure.laplace_dirac_zero]
  rfl

/-- The closed-interval measure cutoffs `∫ t in Icc 0 R, e^{-st} ∂F.measure` of the unit step,
each counting the atom at `0`, tend to the transform `1`. -/
example (s : ℂ) : Tendsto (fun R : ℝ => ∫ t in Icc 0 R, Complex.exp (-s * t) • (1 : ℝ → ℂ) t
    ∂unitStep.measure) atTop (𝓝 1) := by
  have h := (measure_unitStep ▸ Measure.laplaceConvergent_dirac 0 (1 : ℝ → ℂ) s :
    unitStep.measure.LaplaceConvergent (1 : ℝ → ℂ) s).tendsto_setIntegral_Icc
  have e : unitStep.measure.laplace (1 : ℝ → ℂ) s = 1 := by
    rw [measure_unitStep, Measure.laplace_dirac_zero]
    rfl
  rwa [e] at h

/-! ### Dirac measures and densities -/

/-- `ℒ[δ_a] = exp (-a s)` for `a ≥ 0`. -/
example {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    (Measure.dirac a).laplace (1 : ℝ → ℂ) s = Complex.exp (-a * s) := by
  rw [Measure.laplace_dirac ha]
  simp [mul_comm]

/-- The transform of the measure `exp (-t) dt` is `1 / (s + 1)` on `re s > -1`. -/
example {s : ℂ} (hs : -1 < s.re) :
    volume.laplace (fun t : ℝ => Complex.exp (-t)) s = 1 / (s + 1) := by
  rw [Measure.laplace_volume, laplace_exp_neg hs]

/-- **Convolution with `δ_a` delays.** For `a ≥ 0`, `ℒ[δ_a ⋆ g] = exp (-a s) ℒ[g]`. -/
example {a : ℝ} (ha : 0 ≤ a) {s : ℂ} {g : ℝ → ℂ} (hg : LaplaceConvergent g s) :
    laplace ((Measure.dirac a).causalConvolution (ContinuousLinearMap.mul ℂ ℂ) 1 g) s =
      Complex.exp (-a * s) * laplace g s := by
  rw [Measure.laplace_causalConvolution _ (Measure.laplaceConvergent_dirac _ _ _) hg,
    Measure.laplace_dirac ha, ContinuousLinearMap.mul_apply']
  simp [mul_comm]

/-! ### A pure gain -/

/-- The pure gain `y = 2 u`, with a one-dimensional state that it does not use. -/
noncomputable abbrev gain : LTISystem (Fin 1) (Fin 1) (Fin 1) := ⟨0, 0, 0, !![2]⟩

theorem abs_exp_smul_gain_le : ∀ t ∈ Ioi (0 : ℝ), ∀ i j,
    |exp (t • gain.A) i j| ≤ 1 * Real.exp (0 * t) := by
  intro t _ i j
  fin_cases i
  fin_cases j
  simp

/-- **The transform of a pure gain's impulse response is its gain.** `h = 2 δ₀`, so
`ℒ[h] s = H s = 2` for every `s` with `re s > 0`. -/
example {s : ℂ} (hs : 0 < s.re) :
    (Measure.dirac (0 : ℝ) + volume).laplace (fun t => (gain.impulseResponse t 0 0 : ℂ)) s =
      2 := by
  rw [laplace_impulseResponse gain abs_exp_smul_gain_le hs]
  simp [transferFunction]

/-- The function transform of the gain's response kernel misses the impulse: it is
`0 = H s - D`. -/
example {s : ℂ} (hs : 0 < s.re) :
    laplace (fun t => (gain.responseKernel t 0 0 : ℂ)) s = 0 := by
  rw [laplace_responseKernel_eq_transferFunction_sub gain abs_exp_smul_gain_le hs]
  simp [transferFunction]

/-! ### The RC circuit -/

/-- **The RC circuit, impulse response as a measure.** `ℒ[h] s = 1 / (τ s + 1)` on
`re s > -1/τ`. -/
example {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -τ⁻¹ < s.re) :
    (Measure.dirac (0 : ℝ) + volume).laplace (fun t => ((rc τ).impulseResponse t 0 0 : ℂ)) s =
      1 / (τ * s + 1) := by
  rw [laplace_impulseResponse (rc τ) (abs_exp_smul_rc_le τ) hs,
    transferFunction_rc hτ.ne' (mul_add_one_ne_zero hτ hs)]

/-- **The RC circuit, impulse input.** The response to a unit impulse at time `a ≥ 0`,
`u = δ_a`, has transform `exp (-a s) / (τ s + 1)` on `re s > -1/τ`. -/
example {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -τ⁻¹ < s.re) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.dirac a).laplace (fun _ => ((((rc τ).D *ᵥ fun _ => (1 : ℝ)) 0 : ℝ) : ℂ)) s +
        laplace (fun t => ∑ j, (Measure.dirac a).causalConvolution
          (ContinuousLinearMap.mul ℂ ℂ) (fun _ => (1 : ℂ))
          (fun σ => ((rc τ).responseKernel σ 0 j : ℂ)) t) s =
      Complex.exp (-a * s) / (τ * s + 1) := by
  have h := laplace_measureOutput (S := rc τ) (ν := Measure.dirac a)
    (v := fun _ _ => 1) (Measure.laplaceConvergent_dirac _ _ _) (abs_exp_smul_rc_le τ) hs 0
  simp only [Complex.ofReal_one] at h
  rw [h, Measure.laplace_dirac ha]
  simp only [mulVec, dotProduct, Fin.sum_univ_one]
  rw [transferFunction_rc hτ.ne' (mul_add_one_ne_zero hτ hs)]
  simp [mul_comm, div_eq_mul_inv]

/-! ### Uniqueness (Lerch's theorem) -/

/-- **The convolution `exp (-t) ∗ exp (-t)` is `t exp (-t)`**, a.e. on `(0, ∞)`, recovered from
the two transforms by Lerch's theorem. -/
example : causalConvolution (ContinuousLinearMap.mul ℂ ℂ) (fun t : ℝ => Complex.exp (-t))
      (fun t : ℝ => Complex.exp (-t)) =ᵐ[volume.restrict (Ioi 0)]
    fun t : ℝ => (t : ℂ) * Complex.exp (-t) := by
  have h : -1 < ((-1 / 2 : ℝ) : ℂ).re := by simp; norm_num
  refine ae_eq_of_laplace_eq (σ := -1 / 2) (laplaceConvergent_causalConvolution _
    (laplaceConvergent_exp_neg h) (laplaceConvergent_exp_neg h)) (laplaceConvergent_mul_exp_neg h)
    fun s hs => ?_
  have hs' : -1 < (s : ℂ).re := by simp; linarith
  rw [laplace_causalConvolution_exp_neg hs', laplace_mul_exp_neg hs']

/-- **Identification by the continuous form.** A function continuous on `[0, ∞)`, bounded by
`M exp (-t)`, with transform `1 / (s + 1)` at every real `s > -1`, is `exp (-t)` on `[0, ∞)`. -/
example {f : ℝ → ℂ} {M : ℝ} (hf : ContinuousOn f (Ici 0))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (-1 * t))
    (hL : ∀ s : ℝ, -1 < s → laplace f s = 1 / (s + 1)) :
    EqOn f (fun t : ℝ => Complex.exp (-t)) (Ici 0) :=
  eqOn_of_laplace_eq_of_norm_le_exp hf (Continuous.continuousOn (by fun_prop)) hM
    (fun t _ => norm_exp_neg_le t) fun s hs => by
      rw [hL s hs, laplace_exp_neg (by simpa using hs)]

/-- A function whose transform converges absolutely at `1` and vanishes at `1 + 2 n` is `0`
a.e. -/
example {f : ℝ → ℂ} (hf : LaplaceConvergent f 1) (h : ∀ n : ℕ, laplace f (1 + n * 2) = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 :=
  ae_eq_zero_of_laplace_add_nat_mul_eq_zero (l := 2) two_pos hf fun n => by
    simpa using h n

/-- A second realization of the RC transfer function, with the gain `1/τ` moved from `B` to
`C`. -/
noncomputable abbrev rc' (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![1], !![τ⁻¹], !![0]⟩

/-- The two RC realizations have the same transfer function, for every `τ` and `s`. -/
theorem transferFunction_rc' (τ : ℝ) (s : ℂ) :
    (rc' τ).transferFunction s = (rc τ).transferFunction s := by
  unfold LTISystem.transferFunction
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]
  ring

/-- **The RC circuit, impulse response.** The two realizations have the same response kernel on
`[0, ∞)`, recovered from their transfer functions by Lerch's theorem. -/
example (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) : (rc τ).responseKernel t = (rc' τ).responseKernel t :=
  LTISystem.responseKernel_eq_of_transferFunction_eq (ω := 0)
    (fun s _ => (transferFunction_rc' τ s).symm) ht

/-- **The RC circuit, zero-state response.** For every continuous input, the two realizations
started at rest have the same output on `[0, ∞)`. -/
example (τ : ℝ) {u : ℝ → Fin 1 → ℝ} {x x' : ℝ → Fin 1 → ℝ}
    (hx : (rc τ).IsSolutionOn u x (Ici 0)) (hx₀ : x 0 = 0)
    (hx' : (rc' τ).IsSolutionOn u x' (Ici 0)) (hx'₀ : x' 0 = 0) (hu : ContinuousOn u (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (rc τ).C *ᵥ x t + (rc τ).D *ᵥ u t = (rc' τ).C *ᵥ x' t + (rc' τ).D *ᵥ u t :=
  hx.output_eq_of_transferFunction_eq (ω := 0) (fun s _ => (transferFunction_rc' τ s).symm)
    hx₀ hx' hx'₀ hu ht

end CslibFrontierTests.LaplaceTransform
