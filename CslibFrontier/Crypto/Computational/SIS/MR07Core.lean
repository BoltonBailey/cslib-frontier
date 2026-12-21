/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.GridSampling
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Combine
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Foundations.Probability.Gaussian.MomentsDiscrete
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite distributional core of the Micciancio–Regev `IncGDD` to `ℓ₂`-SIS reduction

This module is the umbrella entry point for the non-asymptotic, single-call distributional core of
the reduction from incremental guaranteed distance decoding (`IncGDD`) to the Euclidean short
integer solution problem (`ℓ₂`-SIS) from [MicciancioRegev2007] (§5.2, pp. 20–24), formulated on
the fine discrete grid `G_q = (1 / q) ℤⁿ` with ideal discrete-grid and quotient samplers and an
explicit dual-mass premise.

It re-exports the three supporting sub-modules:

* `CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid`: integer lattice bases (`intCol`,
  `intLattice`), the fine grid `gridLattice n q = (1 / q) ℤⁿ`, parallelepiped reduction
  `modParallelepiped`, `GridRep`, `card_gridRep`, and dual-mass monotonicity.
* `CslibFrontier.Crypto.Computational.SIS.MR07Core.GridSampling`: the ideal discrete-grid sampler
  `idealGridSample`, exact conditional discrete-Gaussian law, and marginal uniformity bound
  (discrete-grid step toward [MicciancioRegev2007], Lemma 5.7, p. 20).
* `CslibFrontier.Crypto.Computational.SIS.MR07Core.Combine`: the HNF-free quotient surjection
  `quotientHom : (ℤ / D ℤ)ⁿ ↠ SublatticeQuot B S` and discrete-grid combining procedure
  `combineColumn`, `combineMatrix`, `combineOutput` (discrete-grid step toward
  [MicciancioRegev2007], Lemma 5.8, pp. 20–21).

On top of these sub-modules, this file defines `idealIncGDDStep` (parameterized by optional
sampler laws defaulting to the ideal uniform and discrete-grid samplers) and proves its
unconditional lattice membership, single-call `IncGDD` success lower bound, `CloseTo` transfer to
approximate samplers, and `CloseTo` stability under replacing the three samplers
(`closeTo_idealIncGDDStep_of_samplers`). Strict-PPT sampler realization, exact law equality for
`singleIncGDDCall`, independent amplification, and iterative basis shortening are proved in
`CslibFrontier.Crypto.Computational.SIS.MR07Reduction`, while asymptotic worst-case-to-average-case
`SISEll2` and Ajtai collision-resistance theorems live in
`CslibFrontier.Crypto.Computational.SIS.MR07Asymptotic` (remaining endpoints are tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861)).

## Main definitions

* `Cslib.Crypto.SIS.MR07.idealIncGDDStep`: single-call finite distributional `IncGDD` step
  parameterized by optional guess, grid, and quotient sampler laws (defaulting to the ideal
  uniform and discrete-grid samplers).

## Main results

* `Cslib.Crypto.SIS.MR07.idealIncGDDStep_support_mem_intLattice`: unconditional output membership
  in `L(B)` across 100% of the support of `idealIncGDDStep`.
* `Cslib.Crypto.SIS.MR07.idealIncGDDStep_succProb_of_sisEll2`: single-call success probability
  lower bound `(1 / 3) * (δ / (2 * ⌊β⌋ * m) - m * ε / (2 * (1 - ε)))` (finite distributional
  step toward [MicciancioRegev2007], Theorem 5.9, pp. 22–24).
* `Cslib.Crypto.SIS.MR07.incGDD_succProb_of_closeTo_idealIncGDDStep`: `CloseTo` transfer of the
  single-call lower bound to any approximate sampler within statistical distance `η`.
* `Cslib.Crypto.SIS.MR07.closeTo_idealIncGDDStep_of_samplers`: `CloseTo` distance between
  `idealIncGDDStep` run on approximate guess, grid, and quotient samplers and the default ideal
  samplers.

## Implementation notes

* `idealIncGDDStep` factors (`idealIncGDDStep_eq_factor`) into a first-stage joint draw
  `(guess, C, V, z)` (recorded in `StepSample`) followed by `m` independent conditional discrete
  Gaussians `Y_i ~ D_{L(B), s, t_i + c_i}` (`shiftedGaussianPi`).
* Replacing the `m` shifted grid marginals `C` by uniform changes the probability of
  `GoodStepSample` by at most `m * ε / (2 * (1 - ε))`, while under the uniform distribution on
  `(C, V)` the query matrix `A = combineMatrix B S q V C` is exact uniform, giving success
  probability at least `δ / (2 * ⌊β⌋ * m)` on `GoodStepSample`.
* Conditioned on any `GoodStepSample`, Chebyshev's inequality (`mul_meas_ge_le_integral_of_nonneg`)
  applied to the independent shifted discrete-Gaussian second-moment bound `(2 / 3) * r^2`
  yields conditional `IncGDD` success probability at least `1 / 3`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §2 (p. 8) and §5.2 (Lemmas 5.7–5.8 and Theorem 5.9,
  pp. 20–24 of the December 27, 2005 author's copy).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open ZLattice Module MeasureTheory ProbabilityTheory Cslib.Probability
open Cslib.ForMathlib.ZLattice
  (integral_norm_sub_sq_discreteGaussian_eq_tsum integral_sub_discreteGaussian_eq_tsum
    memLp_sub_discreteGaussian norm_tsum_discreteGaussian_smul_sub_sq_le
    tsum_discreteGaussian_mul_norm_sub_sq_le)
open scoped _root_.Matrix BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Target-guessing helpers and conditional discrete-Gaussian moment bounds -/

section GuessAndMoments

variable {n m : ℕ}

/-- Gaussian width `s = 2r / (β √n)` used by the single-call `IncGDD` reduction step. -/
private noncomputable abbrev stepWidth (n : ℕ) (β r : ℝ) : ℝ :=
  2 * r / (β * Real.sqrt n)

private theorem stepWidth_pos {β r : ℝ} (hn : 1 ≤ n) (hβ : 1 ≤ β) (hr : 0 < r) :
    0 < stepWidth n β r :=
  div_pos (mul_pos two_pos hr)
    (mul_pos (lt_of_lt_of_le zero_lt_one hβ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))

/-- Nonzero integer value `±(idx + 1)` encoded by a coordinate guess `(j, sgn, idx)`. -/
private def guessVal {K : ℕ} : Fin m × Bool × Fin K → ℤ
  | (_, sgn, idx) => if sgn then ((idx : ℕ) + 1 : ℤ) else -((idx : ℕ) + 1 : ℤ)

private theorem guessVal_ne_zero {K : ℕ} (g : Fin m × Bool × Fin K) :
    guessVal g ≠ 0 := by
  rcases g with ⟨_, sgn, idx⟩
  cases sgn <;> simp [guessVal] <;> omega

/-- Per-column target vector `t_i = -t / α` when `i = j`, else `0` (MR07 Theorem 5.9, p. 22). -/
private noncomputable def guessTarget {K : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (g : Fin m × Bool × Fin K) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  if i = g.1 then (-((guessVal g : ℝ)⁻¹)) • t else 0

private theorem sum_smul_guessTarget_eq_neg {K : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (g : Fin m × Bool × Fin K) (z : Fin m → ℤ) (hz : z g.1 = guessVal g) :
    ∑ i : Fin m, (z i : ℝ) • guessTarget t g i = -t := by
  rw [Finset.sum_eq_single g.1 (fun _ _ hi => by simp [guessTarget, hi])
    (fun h => (h (Finset.mem_univ g.1)).elim)]
  have hα : (guessVal g : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (guessVal_ne_zero g)
  simp [guessTarget, hz, smul_smul, mul_inv_cancel₀ hα]

private theorem exists_guess_of_isEll2Solution {q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {β : ℝ} {z : Fin m → ℤ} (hz : SIS.IsEll2Solution A β z) :
    ∃ g : Fin m × Bool × Fin (Nat.floor β), z g.1 = guessVal g := by
  obtain ⟨j, hj⟩ : ∃ j : Fin m, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz.1 (funext h)
  have hnat_pos : 1 ≤ (z j).natAbs := Int.natAbs_pos.mpr hj
  obtain ⟨_, hcoord, _⟩ := hz.isSolution
  have hnat_le : (z j).natAbs ≤ Nat.floor β :=
    Int.ofNat_le.mp (Int.abs_eq_natAbs (z j) ▸ hcoord j)
  refine ⟨(j, decide (0 < z j), ⟨(z j).natAbs - 1, by omega⟩), ?_⟩
  by_cases hpos : 0 < z j <;> simp [guessVal, hpos] <;> omega

private theorem eps_le_small {ε : ℝ}
    (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m))) : ε ≤ 1 / 400 :=
  hε.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_left 1 (Real.sqrt m)]))

/-- `toMeasure` of `PMF.piFin` on a countable measurable space equals `Measure.pi`. -/
private theorem toMeasure_piFin {k : ℕ} {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (p : Fin k → PMF α) :
    (Cslib.Probability.PMF.piFin p).toMeasure = Measure.pi (fun i => (p i).toMeasure) := by
  refine Measure.ext_of_singleton fun v => ?_
  simp [PMF.toMeasure_apply_singleton, Measure.pi_singleton, Cslib.Probability.PMF.piFin_apply]

/-- Expectation of a continuous coordinate observable under `PMF.piFin` equals the expectation
under the corresponding marginal. -/
private theorem integral_eval_piFin {k : ℕ} {α F : Type}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [TopologicalSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (p : Fin k → PMF α) (i : Fin k) (f : α → F) (hf : Continuous f) :
    ∫ Y, f (Y i) ∂(Cslib.Probability.PMF.piFin p).toMeasure = ∫ x, f x ∂(p i).toMeasure := by
  rw [toMeasure_piFin, ← (measurePreserving_eval (fun j => (p j).toMeasure) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.measurable.aestronglyMeasurable]

/-- Numerical constant check from MR07 Theorem 5.9 (p. 24): for `ε ≤ 1 / (400 * max 1 √m)`,
`1 / (2π) + ε / (1 - ε) + m * (ε / (1 - ε))^2 ≤ 1 / 6`. -/
private theorem mr07_variance_const_le {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m))) :
    1 / (2 * Real.pi) + ε / (1 - ε) + (m : ℝ) * (ε / (1 - ε)) ^ 2 ≤ 1 / 6 := by
  have hε_small : ε ≤ 1 / 400 := eps_le_small hε
  have h1mε : (399 / 400 : ℝ) ≤ 1 - ε := by linarith
  have hmul : ε * Real.sqrt m ≤ 1 / 400 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 400 * max 1 (Real.sqrt m) by
      linarith [le_max_left 1 (Real.sqrt m)])).1 hε
    nlinarith [le_max_right (1 : ℝ) (Real.sqrt m)]
  have hm_sq : (m : ℝ) * ε ^ 2 ≤ 1 / 160000 := by
    have := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at this
    linarith
  have hterm1 : 1 / (2 * Real.pi) ≤ 1 / 6.28 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d2])
  have hterm2 : ε / (1 - ε) ≤ 1 / 399 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hterm3 : (m : ℝ) * (ε / (1 - ε)) ^ 2 ≤ 1 / 159201 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - ε))]
    nlinarith [pow_le_pow_left₀ (by norm_num) h1mε 2]
  linarith

/-- Product of `m` independent shifted discrete Gaussians `D_{L(B), s, centers i}`. -/
private noncomputable abbrev shiftedGaussianPi (B : Matrix (Fin n) (Fin n) ℤ)
    (s : ℝ) (hs : 0 < s) (centers : Fin m → EuclideanSpace ℝ (Fin n)) :
    PMF (Fin m → intLattice B) :=
  Cslib.Probability.PMF.piFin fun i : Fin m =>
    ZLattice.discreteGaussian (intLattice B) s hs (centers i)

/-- Every coordinate deviation `Y i - centers i` under `shiftedGaussianPi` is square-integrable. -/
private theorem memLp_shiftedGaussianPi (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (s : ℝ) (hs : 0 < s) (centers : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    MemLp (fun Y : Fin m → intLattice B => (Y i : EuclideanSpace ℝ (Fin n)) - centers i) 2
      (shiftedGaussianPi B s hs centers).toMeasure := by
  have := isZLattice_intLattice hB
  rw [shiftedGaussianPi, toMeasure_piFin]
  exact (memLp_sub_discreteGaussian (intLattice B) s hs
    (centers i)).comp_measurePreserving (measurePreserving_eval _ i)

/-- Second-moment bound for independent shifted discrete Gaussians (MR07 Theorem 5.9, p. 24). -/
private theorem integral_norm_sum_smul_sq_discreteGaussian_le
    (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {β r ε : ℝ} (hβ : 1 ≤ β) (hr : 0 < r)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m)))
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (2 / stepWidth n β r) 0 - 1 ≤ ε)
    (centers : Fin m → EuclideanSpace ℝ (Fin n)) (z : Fin m → ℤ)
    (hz_norm : ‖toVecℤ z‖ ≤ β)
    (hs : 0 < stepWidth n β r) :
    ∫ Y, ‖∑ i : Fin m, (z i : ℝ) • ((Y i : EuclideanSpace ℝ (Fin n)) - centers i)‖ ^ 2
        ∂(shiftedGaussianPi B (stepWidth n β r) hs centers).toMeasure ≤
      (2 / 3 : ℝ) * r ^ 2 := by
  have := isZLattice_intLattice hB
  have hε1 : ε < 1 := by linarith [eps_le_small hε]
  set s := stepWidth n β r
  let p : Fin m → PMF (intLattice B) := fun i =>
    ZLattice.discreteGaussian (intLattice B) s hs (centers i)
  -- Establish coordinate independence and per-coordinate variance/mean bounds.
  have hL2 (i : Fin m) := memLp_shiftedGaussianPi B hB s hs centers i
  have hind : iIndepFun (fun i (Y : Fin m → intLattice B) =>
      (Y i : EuclideanSpace ℝ (Fin n)) - centers i)
      (Cslib.Probability.PMF.piFin p).toMeasure :=
    toMeasure_piFin p ▸ ProbabilityTheory.iIndepFun_pi fun _ =>
      (continuous_subtypeVal.sub continuous_const).measurable.aemeasurable
  have hsq (i : Fin m) : ∫ Y, ‖(Y i : EuclideanSpace ℝ (Fin n)) - centers i‖ ^ 2
      ∂(Cslib.Probability.PMF.piFin p).toMeasure ≤
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * n := by
    rw [integral_eval_piFin p i (fun x : intLattice B => ‖(x : EuclideanSpace ℝ (Fin n)) -
        centers i‖ ^ 2) ((continuous_subtypeVal.sub continuous_const).norm.pow 2),
      integral_norm_sub_sq_discreteGaussian_eq_tsum]
    simpa [finrank_euclideanSpace_fin] using
      tsum_discreteGaussian_mul_norm_sub_sq_le (intLattice B) s hs (centers i) ε hε1 hdual
  have hmean (i : Fin m) : ‖∫ Y, (Y i : EuclideanSpace ℝ (Fin n)) - centers i
      ∂(Cslib.Probability.PMF.piFin p).toMeasure‖ ^ 2 ≤ (ε / (1 - ε)) ^ 2 * s ^ 2 * n := by
    rw [integral_eval_piFin p i (fun x : intLattice B => (x : EuclideanSpace ℝ (Fin n)) -
        centers i) (continuous_subtypeVal.sub continuous_const),
      integral_sub_discreteGaussian_eq_tsum]
    simpa [finrank_euclideanSpace_fin] using
      norm_tsum_discreteGaussian_smul_sub_sq_le (intLattice B) s hs (centers i) ε hε1 hdual
  -- Combine via the independent-sum second-moment inequality and `s^2 * n * β^2 = 4 r^2`.
  have hs2_n : s ^ 2 * n * β ^ 2 = 4 * r ^ 2 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ' : β ≠ 0 := by linarith
    dsimp only [s, stepWidth]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hn', hβ']
    ring
  have hfactor : (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * n +
      (ε / (1 - ε)) ^ 2 * s ^ 2 * n * Fintype.card (Fin m) ≤ 1 / 6 * (s ^ 2 * n) := by
    have hconst := mul_le_mul_of_nonneg_right (mr07_variance_const_le (m := m) hε0 hε)
      (by positivity : 0 ≤ s ^ 2 * n)
    simp only [Fintype.card_fin]
    linarith
  have hsum_z_sq : ∑ i : Fin m, (z i : ℝ) ^ 2 ≤ β ^ 2 :=
    norm_sq_toVecℤ z ▸ pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
  refine (ProbabilityTheory.integral_norm_sum_smul_sq_le_of_iIndepFun hind hL2 hsq hmean
    (fun i => (z i : ℝ))).trans <| (mul_le_mul hfactor hsum_z_sq
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by nlinarith [hs2_n])

/-- Conditional Gaussian norm bound (MR07 Theorem 5.9, pp. 23–24): for any fixed centers `c_i` and
integer coefficients `z` with `‖z‖₂ ≤ β`, independent discrete Gaussians `Y_i ~ D_{L(B), s, c_i}`
at width `s = 2r / (β √n)` satisfy `Pr[‖∑ z_i • (Y_i - c_i)‖ ≤ r] ≥ 1 / 3`. -/
private theorem cond_gaussian_sum_le_prob_ge_one_third
    (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {β r ε : ℝ} (hβ : 1 ≤ β) (hr : 0 < r)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m)))
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (2 / stepWidth n β r) 0 - 1 ≤ ε)
    (centers : Fin m → EuclideanSpace ℝ (Fin n)) (z : Fin m → ℤ)
    (hz_norm : ‖toVecℤ z‖ ≤ β) (hs : 0 < stepWidth n β r) :
    (1 / 3 : ℝ) ≤
      ((shiftedGaussianPi B (stepWidth n β r) hs centers).toOuterMeasure
        {Y | ‖∑ i : Fin m, (z i : ℝ) •
          ((Y i : EuclideanSpace ℝ (Fin n)) - centers i)‖ ≤ r}).toReal := by
  have := isZLattice_intLattice hB
  set P := shiftedGaussianPi B (stepWidth n β r) hs centers
  set S_good : Set (Fin m → intLattice B) :=
    {Y | ‖∑ i : Fin m, (z i : ℝ) • ((Y i : EuclideanSpace ℝ (Fin n)) - centers i)‖ ≤ r}
  have hE := integral_norm_sum_smul_sq_discreteGaussian_le hn B hB hβ hr hε0 hε hdual
    centers z hz_norm hs
  have hMem : MemLp (fun Y : Fin m → intLattice B => ∑ i : Fin m,
      (z i : ℝ) • ((Y i : EuclideanSpace ℝ (Fin n)) - centers i)) 2 P.toMeasure :=
    memLp_finsetSum _ fun i _ =>
      (memLp_shiftedGaussianPi B hB (stepWidth n β r) hs centers i).const_smul (z i : ℝ)
  -- Apply Markov's inequality to `‖∑ z_i • (Y_i - c_i)‖^2 ≥ r^2` and complement.
  have hbad := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun Y => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).1 hMem) (r ^ 2)).trans hE
  have hbad_le : (P.toMeasure {Y | r ^ 2 ≤ ‖∑ i : Fin m, (z i : ℝ) •
      ((Y i : EuclideanSpace ℝ (Fin n)) - centers i)‖ ^ 2}).toReal ≤ 2 / 3 := by
    rw [measureReal_def] at hbad
    nlinarith [sq_pos_of_pos hr]
  have hmeas : MeasurableSet S_goodᶜ := (Set.to_countable S_good).measurableSet.compl
  have hcompl_eq : P.toOuterMeasure S_goodᶜ = P.toMeasure S_goodᶜ :=
    (PMF.toMeasure_apply_eq_toOuterMeasure_apply P hmeas).symm
  have hcompl : (P.toOuterMeasure S_goodᶜ).toReal ≤ 2 / 3 :=
    hcompl_eq.symm ▸ (ENNReal.toReal_mono (measure_ne_top P.toMeasure _)
      (measure_mono fun Y hY => pow_le_pow_left₀ hr.le (not_le.1 hY).le 2)).trans hbad_le
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P S_good
  linarith

/-- Product of `m` shifted discrete-grid marginals is within `m * ε / (2 * (1 - ε))` of uniform. -/
private theorem idealGridSample_piFin_closeTo_uniform {q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) {s ε : ℝ} (hs : 0 < s)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) (2 / s) 0 - 1 ≤ ε)
    (ts : Fin m → EuclideanSpace ℝ (Fin n)) :
    CloseTo (Cslib.Probability.PMF.piFin fun i : Fin m =>
        (idealGridSample B hB q hq s hs (ts i)).map Prod.fst)
      (PMF.uniformOfFintype (Fin m → GridRep B q))
      (ENNReal.ofReal (m * ε / (2 * (1 - ε)))) := by
  have := isZLattice_intLattice hB
  have := discreteTopology_dualSubmodule (intLattice B)
  have hdual_s : gaussianMass (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) (1 / s) 0 - 1 ≤ ε :=
    (sub_le_sub_right (ZLattice.gaussianMass_le_of_le _ (one_div_pos.mpr hs)
      (div_le_div_of_nonneg_right (by norm_num) hs.le) 0) 1).trans hdual
  have h1 := CloseTo.piFin (q := fun _ : Fin m => PMF.uniformOfFintype (GridRep B q))
    fun i => idealGridSample_fst_closeTo_uniform B hB q hq hs hε0 hε1 hdual_s (ts i)
  rwa [Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.iid_uniformOfFintype,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ← mul_div_assoc] at h1

end GuessAndMoments

/-! ### Finite single-call `IncGDD` reduction step (finite MR07 Theorem 5.9 step) -/

section IncGDDStep

variable {n m q : ℕ} [NeZero q]

/-- Single-call finite reduction step from `IncGDD` to `ℓ₂`-SIS parameterized by optional guess,
grid, and quotient sampler laws (defaulting to the ideal uniform and discrete-grid samplers).
This is the finite distributional core step toward [MicciancioRegev2007], Theorem 5.9 (pp. 22–24);
its strict-PPT realization `singleIncGDDCall` and asymptotic `SISEll2` reduction steps live in
`CslibFrontier.Crypto.Computational.SIS.MR07Reduction` (#6861). -/
@[expose] noncomputable def idealIncGDDStep
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (β r : ℝ) (hβ : 1 ≤ β) (hr : 0 < r) (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    (guessLaw : Option (PMF (Fin m × Bool × Fin (Nat.floor β))) := none)
    (gridLaw : Option ((Fin m × Bool × Fin (Nat.floor β)) → Fin m →
      PMF (GridRep B q × intLattice B)) := none)
    (quotLaw : Option (PMF (Fin m → SublatticeQuot B S)) := none) :
    PMF (EuclideanSpace ℝ (Fin n)) :=
  if h : 1 ≤ n ∧ 1 ≤ m then
    have : Nonempty (Fin m) := ⟨⟨0, h.2⟩⟩
    have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
    let s : ℝ := 2 * r / (β * Real.sqrt n)
    have hs : 0 < s := div_pos (mul_pos two_pos hr)
      (mul_pos (lt_of_lt_of_le zero_lt_one hβ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1)))
    (match guessLaw with
      | some gL => gL
      | none => PMF.uniformOfFintype (Fin m × Bool × Fin (Nat.floor β))).bind
      fun ⟨j, sgn, idx⟩ =>
      let α : ℤ := if sgn then (idx.val + 1 : ℤ) else -((idx.val + 1 : ℤ))
      (Cslib.Probability.PMF.piFin fun i : Fin m =>
        match gridLaw with
        | some gL => gL (j, sgn, idx) i
        | none => idealGridSample B hB q (NeZero.pos q) s hs
            (if i = j then (-((α : ℝ)⁻¹)) • t else 0)).bind fun CY =>
          let C : Fin m → GridRep B q := fun i => (CY i).1
          let Y : Fin m → intLattice B := fun i => (CY i).2
          (match quotLaw with
            | some qL => qL
            | none => PMF.uniformOfFintype (Fin m → SublatticeQuot B S)).bind fun V =>
            (ProbComp.eval (F (combineMatrix B S q V C))).map fun z =>
              combineOutput B S q V C z - ∑ i : Fin m, z i • (Y i : EuclideanSpace ℝ (Fin n))
  else
    PMF.pure 0

/-- Unconditional lattice membership on 100% of the support of `idealIncGDDStep` (including when
the SIS solver `F` fails or returns an invalid vector). -/
theorem idealIncGDDStep_support_mem_intLattice
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B)
    (β r : ℝ) (hβ : 1 ≤ β) (hr : 0 < r) (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (idealIncGDDStep B S hB β r hβ hr t F).support) :
    v ∈ intLattice B := by
  supp_cases hv [idealIncGDDStep] with ⟨_, _, CY, _, V, z, _, rfl⟩ | ⟨_, rfl⟩
  · exact Submodule.sub_mem _
      (combineOutput_mem_intLattice B S hS hSB q (NeZero.pos q) V (fun i => (CY i).1) z)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (z i) (CY i).2.property)
  · exact (intLattice B).zero_mem

/-- Joint first-stage sample of the reduction `(guess, grid, quot, sol)`. -/
private structure StepSample {n m q K : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ) where
  guess : Fin m × Bool × Fin K
  grid : Fin m → GridRep B q
  quot : Fin m → SublatticeQuot B S
  sol : Fin m → ℤ

/-- Shorthand for `StepSample` parameterized by dimensions `(m, q)` and real norm bound `β`. -/
private abbrev StepSampleOf {n : ℕ} (m q : ℕ) (B S : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) :=
  StepSample (m := m) (q := q) (K := Nat.floor β) B S

/-- Good first-stage event: the solver returns a valid `ℓ₂`-SIS solution and the reduction
correctly guesses coordinate `j` and value `z_j`. -/
private structure GoodStepSample {B S : Matrix (Fin n) (Fin n) ℤ} (β : ℝ)
    (x : StepSampleOf m q B S β) : Prop where
  isEll2 : SIS.IsEll2Solution (combineMatrix B S q x.quot x.grid) β x.sol
  guess_eq : x.sol x.guess.1 = guessVal x.guess

/-- Continuation from `(gu, C)` to a `StepSample` by sampling uniform `V` and invoking `F`. -/
private noncomputable def stepCont (B S : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    (gu : Fin m × Bool × Fin (Nat.floor β)) (C : Fin m → GridRep B q) :
    PMF (StepSampleOf m q B S β) :=
  (PMF.uniformOfFintype (Fin m → SublatticeQuot B S)).bind fun V =>
    (ProbComp.eval (F (combineMatrix B S q V C))).map fun z => ⟨gu, C, V, z⟩

/-- First-stage joint distribution using the real discrete-grid marginals `C`. -/
private noncomputable def stepRealJoint (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (β r : ℝ) (hβ : 1 ≤ β) (hs : 0 < stepWidth n β r) (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    PMF (StepSampleOf m q B S β) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
  (PMF.uniformOfFintype _).bind fun gu =>
    (Cslib.Probability.PMF.piFin fun i : Fin m =>
      (idealGridSample B hB q (NeZero.pos q) (stepWidth n β r) hs
        (guessTarget t gu i)).map Prod.fst).bind
      (stepCont B S β F gu)

/-- First-stage joint distribution with idealized uniform `C`. -/
private noncomputable def stepIdealJoint (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (hβ : 1 ≤ β)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    PMF (StepSampleOf m q B S β) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
  (PMF.uniformOfFintype _).bind fun gu =>
    (PMF.uniformOfFintype (Fin m → GridRep B q)).bind (stepCont B S β F gu)

private theorem sisEll2Advantage_eq_pair_toReal (β : ℝ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    (sisEll2Advantage q β F : ℝ) =
      (((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
          (ProbComp.eval (F A)).map fun z => (A, z)).toOuterMeasure
        {p | SIS.IsEll2Solution p.1 β p.2}).toReal := by
  classical
  unfold sisEll2Advantage sisEll2Experiment Game.succProbability
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  change (((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
      (ProbComp.eval (F A)).bind fun z => PMF.pure (decide (SIS.IsEll2Solution A β z))) true).toReal
    = (((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
      (ProbComp.eval (F A)).map fun z => (A, z)).toOuterMeasure
        {p | SIS.IsEll2Solution p.1 β p.2}).toReal
  congr 1
  rw [PMF.bind_apply, PMF.toOuterMeasure_bind_apply
    (p := PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)))]
  refine tsum_congr fun A => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply]
  congr 1
  refine tsum_congr fun z => by by_cases h : SIS.IsEll2Solution A β z <;> simp [h]

private theorem combineOutput_sub_sum_isSolution
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B)
    {β g r : ℝ} (hg : 0 < g) (hq : g * n * Real.sqrt m * β ≤ (q : ℝ))
    (t : EuclideanSpace ℝ (Fin n)) (x : StepSampleOf m q B S β)
    (hgood : GoodStepSample β x) (Y : Fin m → intLattice B)
    (hY : ‖∑ i : Fin m, (x.sol i : ℝ) • ((Y i : EuclideanSpace ℝ (Fin n)) -
      (guessTarget t x.guess i + (x.grid i).toVec))‖ ≤ r) :
    IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r
      (combineOutput B S q x.quot x.grid x.sol -
        ∑ i : Fin m, x.sol i • (Y i : EuclideanSpace ℝ (Fin n))) := by
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨_, hnorm, hker⟩ := hgood.isEll2
  set out := combineOutput B S q x.quot x.grid x.sol
  set sumY := ∑ i : Fin m, x.sol i • (Y i : EuclideanSpace ℝ (Fin n))
  set sumC := ∑ i : Fin m, x.sol i • (x.grid i).toVec
  set diff := ∑ i : Fin m, (x.sol i : ℝ) • ((Y i : EuclideanSpace ℝ (Fin n)) -
    (guessTarget t x.guess i + (x.grid i).toVec))
  refine ⟨Submodule.sub_mem _
    (combineOutput_mem_intLattice B S hS hSB q hq_pos x.quot x.grid x.sol)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Y i).property), ?_⟩
  -- Rewrite the centered Gaussian sum using `∑ z_i • t_i = -t`.
  have hsum_eq : diff = sumY + t - sumC := by
    simp_rw [diff, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_smul_guessTarget_eq_neg t x.guess x.sol hgood.guess_eq, Int.cast_smul_eq_zsmul]
    abel
  -- Bound the discretization term by `‖S‖ / g` via Lemma 5.8 and `g · n · √m · β ≤ q`.
  have hcomb_le : ‖out - sumC‖ ≤ ‖intColCast B S hB‖ / g := by
    rw [norm_intColCast]
    have h1 := (combineOutput_mem_intLattice_and_norm_sub_le hq_pos B S hS hSB
      x.quot x.grid x.sol hker).2
    have h2 : Real.sqrt m * n * ‖intCol S‖ * ‖toVecℤ x.sol‖ / q ≤
        Real.sqrt m * n * ‖intCol S‖ * β / q := by gcongr
    refine h1.trans (h2.trans ?_)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) hg]
    nlinarith [mul_le_mul_of_nonneg_right hq (norm_nonneg (intCol S))]
  -- Combine both bounds with the triangle inequality.
  have hdecomp : out - sumY - t = (out - sumC) - diff := by
    rw [hsum_eq]
    abel
  calc ‖out - sumY - t‖
      = ‖(out - sumC) - diff‖ := congrArg norm hdecomp
    _ ≤ ‖out - sumC‖ + ‖diff‖ := norm_sub_le _ _
    _ ≤ ‖intColCast B S hB‖ / g + r := add_le_add hcomb_le hY

/-- Two-stage factorization of `idealIncGDDStep`: draw the first-stage `StepSample` from
`stepRealJoint`, then sample the conditional shifted discrete Gaussians `Y`. -/
private theorem idealIncGDDStep_eq_factor (hn : 1 ≤ n) (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (β r : ℝ) (hβ : 1 ≤ β) (hr : 0 < r) (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    (hs : 0 < stepWidth n β r) :
    idealIncGDDStep B S hB β r hβ hr t F =
      (stepRealJoint hm B S hB β r hβ hs t F).bind fun x =>
        (shiftedGaussianPi B (stepWidth n β r) hs
          (fun i => guessTarget t x.guess i + (x.grid i).toVec)).map fun Y =>
          combineOutput B S q x.quot x.grid x.sol -
            ∑ i : Fin m, x.sol i • (Y i : EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
  unfold idealIncGDDStep stepRealJoint stepCont shiftedGaussianPi
  rw [dite_eq_left ⟨hn, hm⟩]
  simp only [pmf_norm]
  pmf_swap with gu
  -- Factor each coordinate's `idealGridSample` into marginal `C_i` and conditional Gaussian `Y_i`.
  have hpi : (Cslib.Probability.PMF.piFin fun i : Fin m =>
      idealGridSample B hB q (NeZero.pos q) (stepWidth n β r) hs (guessTarget t gu i)) =
      (Cslib.Probability.PMF.piFin fun i : Fin m =>
        (idealGridSample B hB q (NeZero.pos q) (stepWidth n β r) hs
          (guessTarget t gu i)).map Prod.fst).bind
          fun C => (Cslib.Probability.PMF.piFin fun i : Fin m =>
            ZLattice.discreteGaussian (intLattice B) (stepWidth n β r) hs
              (guessTarget t gu i + (C i).toVec)).map
              fun Y i => (C i, Y i) := by
    refine (congrArg Cslib.Probability.PMF.piFin <| funext fun i =>
      idealGridSample_eq_bind_discreteGaussian B hB q (NeZero.pos q) _ hs _).trans ?_
    rw [← Cslib.Probability.PMF.piFin_bind]
    exact congrArg (PMF.bind _) (funext fun _ => Cslib.Probability.PMF.piFin_map _ _)
  change (Cslib.Probability.PMF.piFin fun i =>
    idealGridSample B hB q (NeZero.pos q) (stepWidth n β r) hs (guessTarget t gu i)).bind _ = _
  rw [hpi]
  simp only [pmf_norm]
  pmf_swap

private theorem idealJoint_good_prob_ge
    (hm : 1 ≤ m) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    {β : ℝ} (hβ : 1 ≤ β) (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    (sisEll2Advantage q β F : ℝ) / (2 * (Nat.floor β : ℝ) * m) ≤
      ((stepIdealJoint hm B S β hβ F).toOuterMeasure {x | GoodStepSample β x}).toReal := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
  set Guess := Fin m × Bool × Fin (Nat.floor β)
  set pAZ : PMF (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ℤ)) :=
    (PMF.uniformOfFintype _).bind fun A => (ProbComp.eval (F A)).map fun z => (A, z)
  -- Project `stepIdealJoint` onto `(guess, A, z)` using uniformity of `combineMatrix`.
  have hmap : (stepIdealJoint hm B S β hβ F).map
      (fun x => (x.guess, combineMatrix B S q x.quot x.grid, x.sol)) =
      pAZ.bind fun p => (PMF.uniformOfFintype Guess).map fun gu => (gu, p.1, p.2) := by
    simp only [stepIdealJoint, stepCont, pAZ, ← idealCombine_matrix_eq_uniform B S hB hS hSB,
      pmf_norm]
    pmf_swap
  set E_AZ : Set (Guess × Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ℤ)) :=
    {x | match x with | (gu, A, z) => SIS.IsEll2Solution A β z ∧ z gu.1 = guessVal gu}
  have hcard : (Fintype.card Guess : ℝ) = 2 * (Nat.floor β : ℝ) * m := by
    simp only [Guess, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  -- Whenever `F` outputs a valid `ℓ₂`-SIS solution, at least one guess hits `z_j = α`.
  have hge := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul pAZ
    (fun p => (PMF.uniformOfFintype Guess).map fun gu => (gu, p.1, p.2))
    {p | SIS.IsEll2Solution p.1 β p.2} E_AZ (s₁ := (sisEll2Advantage q β F : ℝ))
    (s₂ := (Fintype.card Guess : ℝ)⁻¹) (by positivity)
    (sisEll2Advantage_eq_pair_toReal β F).le fun p _ hp => by
      obtain ⟨gu₀, hgu₀⟩ := exists_guess_of_isEll2Solution hp
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : ({gu₀} : Set Guess) ⊆ (fun gu => (gu, p.1, p.2)) ⁻¹' E_AZ :=
        Set.singleton_subset_iff.mpr ⟨hp, hgu₀⟩
      simpa [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] using
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (PMF.uniformOfFintype Guess) hsub
  have hpre : (fun x : StepSampleOf m q B S β =>
      (x.guess, combineMatrix B S q x.quot x.grid, x.sol)) ⁻¹' E_AZ =
      {x | GoodStepSample β x} :=
    Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.isEll2, h.guess_eq⟩⟩
  rwa [← hmap, PMF.toOuterMeasure_map_apply, hpre, hcard, ← div_eq_mul_inv] at hge

/-- Non-asymptotic single-call success lower bound for `idealIncGDDStep` (finite distributional
step toward [MicciancioRegev2007], Theorem 5.9, §5.2, pp. 22–24). Uses ideal discrete-grid
samplers on `G_q = (1 / q) ℤⁿ` and the dual-mass premise `ρ_{2/s}(L(B)* \ {0}) ≤ ε`; strict-PPT
realization and amplification are not formalized here and are tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861). -/
theorem idealIncGDDStep_succProb_of_sisEll2
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B)
    {β g r ε : ℝ} (hβ : 1 ≤ β) (hg : 0 < g) (hr : 0 < r)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m)))
    (hq : g * n * Real.sqrt m * β ≤ (q : ℝ))
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (2 / (2 * r / (β * Real.sqrt n))) 0 - 1 ≤ ε)
    (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    ((1 / 3 : ℝ) *
        ((sisEll2Advantage q β F : ℝ) / (2 * (Nat.floor β : ℝ) * m) -
          m * ε / (2 * (1 - ε)))) ≤
      ((idealIncGDDStep B S hB β r hβ hr t F).toOuterMeasure
        {v | IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r v}).toReal := by
  have hε1 : ε < 1 := by linarith [eps_le_small hε]
  have hs : 0 < stepWidth n β r := stepWidth_pos hn hβ hr
  set E_good : Set (StepSampleOf m q B S β) := {x | GoodStepSample β x}
  -- Step 1: Bound the statistical distance between the real and ideal first-stage distributions.
  have hclose : CloseTo (stepRealJoint hm B S hB β r hβ hs t F) (stepIdealJoint hm B S β hβ F)
      (ENNReal.ofReal (m * ε / (2 * (1 - ε)))) :=
    CloseTo.bind_right _ fun gu _ =>
      (idealGridSample_piFin_closeTo_uniform (NeZero.pos q) B hB hs hε0 hε1 hdual
        (guessTarget t gu)).bind_left (stepCont B S β F gu)
  have hreal_ge : (sisEll2Advantage q β F : ℝ) / (2 * (Nat.floor β : ℝ) * m) -
      m * ε / (2 * (1 - ε)) ≤
      ((stepRealJoint hm B S hB β r hβ hs t F).toOuterMeasure E_good).toReal := by
    linarith [abs_le.1 (hclose.abs_toReal_sub_le (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hε0)
      (by linarith)) E_good), idealJoint_good_prob_ge hm B S hB hS hSB hβ F]
  -- Step 2: Factor `idealIncGDDStep` and apply the conditional 1/3 Gaussian norm bound on `E_good`.
  rw [idealIncGDDStep_eq_factor hn hm B S hB β r hβ hr t F hs, mul_comm]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    (stepRealJoint hm B S hB β r hβ hs t F) _ E_good _ (by norm_num) hreal_ge fun x _ hgood => ?_
  obtain ⟨_, hnorm, _⟩ := hgood.isEll2
  rw [PMF.toOuterMeasure_map_apply]
  exact (cond_gaussian_sum_le_prob_ge_one_third hn B hB hβ hr hε0 hε hdual _ _
    hnorm hs).trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun Y hY =>
      combineOutput_sub_sum_isSolution B S hB hS hSB hg hq t x hgood Y hY)

/-- Transfer of `idealIncGDDStep_succProb_of_sisEll2` to any approximate sampler `μ` within
`CloseTo` statistical distance `η` of `idealIncGDDStep`. -/
theorem incGDD_succProb_of_closeTo_idealIncGDDStep
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hSB : intLattice S ≤ intLattice B)
    {β g r ε η : ℝ} (hβ : 1 ≤ β) (hg : 0 < g) (hr : 0 < r)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt m))) (hη : 0 ≤ η)
    (hq : g * n * Real.sqrt m * β ≤ (q : ℝ))
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (2 / (2 * r / (β * Real.sqrt n))) 0 - 1 ≤ ε)
    (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    (μ : PMF (EuclideanSpace ℝ (Fin n)))
    (hclose : CloseTo μ (idealIncGDDStep B S hB β r hβ hr t F) (ENNReal.ofReal η)) :
    ((1 / 3 : ℝ) *
        ((sisEll2Advantage q β F : ℝ) / (2 * (Nat.floor β : ℝ) * m) -
          m * ε / (2 * (1 - ε)))) - η ≤
      (μ.toOuterMeasure
        {v | IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r v}).toReal := by
  have hbase := idealIncGDDStep_succProb_of_sisEll2 hn hm B S hB hS hSB hβ hg hr hε0 hε hq hdual t F
  have habs := hclose.abs_toReal_sub_le hη
    {v | IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r v}
  linarith [(abs_le.1 habs).1]

/-- Statistical-distance stability of `idealIncGDDStep` under replacing the ideal uniform guess,
discrete-grid, and quotient samplers by approximate laws `(guessLaw, gridLaw, quotLaw)`. -/
theorem closeTo_idealIncGDDStep_of_samplers
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (β r : ℝ) (hβ : 1 ≤ β) (hr : 0 < r) (t : EuclideanSpace ℝ (Fin n))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ))
    (guessLaw : PMF (Fin m × Bool × Fin (Nat.floor β)))
    (gridLaw : (Fin m × Bool × Fin (Nat.floor β)) → Fin m → PMF (GridRep B q × intLattice B))
    (quotLaw : PMF (Fin m → SublatticeQuot B S))
    {δguess δgrid δquot : ℝ≥0∞}
    (hguess :
      letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      letI : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
      CloseTo guessLaw (PMF.uniformOfFintype (Fin m × Bool × Fin (Nat.floor β))) δguess)
    (hgrid : ∀ (j : Fin m) (sgn : Bool) (idx : Fin (Nat.floor β)) (i : Fin m),
      let s : ℝ := 2 * r / (β * Real.sqrt n)
      have hs : 0 < s := div_pos (mul_pos two_pos hr)
        (mul_pos (lt_of_lt_of_le zero_lt_one hβ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
      let α : ℤ := if sgn then (idx.val + 1 : ℤ) else -((idx.val + 1 : ℤ))
      CloseTo (gridLaw (j, sgn, idx) i)
        (idealGridSample B hB q (NeZero.pos q) s hs
          (if i = j then (-((α : ℝ)⁻¹)) • t else 0)) δgrid)
    (hquot : CloseTo quotLaw (PMF.uniformOfFintype (Fin m → SublatticeQuot B S)) δquot) :
    CloseTo
      (idealIncGDDStep B S hB β r hβ hr t F (some guessLaw) (some gridLaw) (some quotLaw))
      (idealIncGDDStep B S hB β r hβ hr t F)
      (δguess + ((m : ℝ≥0∞) * δgrid + δquot)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor β)) := ⟨⟨0, Nat.floor_pos.mpr hβ⟩⟩
  unfold idealIncGDDStep
  rw [dite_eq_left ⟨hn, hm⟩, dite_eq_left ⟨hn, hm⟩]
  dsimp only
  exact hguess.bind fun ⟨j, sgn, idx⟩ _ =>
    (CloseTo.piFin (hgrid j sgn idx)).bind fun CY _ =>
      hquot.bind_left fun V =>
        (ProbComp.eval (F (combineMatrix B S q V (fun i => (CY i).1)))).map fun z =>
          combineOutput B S q V (fun i => (CY i).1) z -
            ∑ i : Fin m, z i • ((CY i).2 : EuclideanSpace ℝ (Fin n))

end IncGDDStep

end Cslib.Crypto.SIS.MR07
