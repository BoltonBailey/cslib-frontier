/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.PlanarVolume
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Profiles
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.ZeroThreshold
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Switched.Disintegration
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Arccos
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Gaussian and polynomial majorant lemmas for matched-pair layouts

This module proves the real-analytic and Gaussian probability bounds consumed by the interval
certificate soundness proof in `Majorant.lean`:

* `starStraddleCost_le`: any `IsAdmissibleStar` triple straddles any threshold with probability at
  most `140367 / 1000000`.
* `arccos_le_starQI`, `arccos_le_crossQI`: soundness of all `7` star and `18` cross concave
  quadratic `arccos` majorants in `Cert.starQI` and `Cert.crossQI`.
* `exists_admissiblePair_wlog`: dihedral order-`8` symmetry reducing `IsAdmissiblePair` to the
  wedge `0 ≤ pairO1 u ∧ pairO1 u ≤ pairO2 u`.
* `pairCost_zero_le_linear`, `pairCost_zero_le_hadamard`: Sheppard linear, drop, spanning-tree, and
  Hadamard variance bounds on `pairCost u 0`.
* `integral_abs_mul_abs_le_sqrt_prod`, `integral_abs_mul_abs_le_div_sqrt`,
  `integral_abs_mul_abs_le_cubic_corr`: bivariate Gaussian absolute-product upper bounds for
  the unit, determinant, and correlation witnesses, respectively.
* `pairCost_zero_le_planar_out`, `pairCost_zero_le_planar_in`: conditioned planar quadrilateral and
  interior-cone Gaussian upper bounds on `pairCost u 0`.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.starStraddleCost`: probability that three vectors
  straddle threshold `t` under `stdGaussian E`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.quadEval`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.quadSlope`: real polynomial and negative-derivative
  evaluators for `Cert.QuadI`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairSab`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairScd`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairRb`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairO1`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairO2`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairTau`: `6`-dimensional Gram coordinates of a
  `4`-tuple of vectors.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.hCub`: convex cubic correlation majorant
  `r + (8 / (3 * π)) * (1 - r) * (1 - r + r ^ 2 / 2)`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.starStraddleCost_le`:
  `IsAdmissibleStar u → starStraddleCost u t ≤ 140367 / 1000000`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.arccos_le_starQI`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.arccos_le_crossQI`: soundness of `Cert.starQI` and
  `Cert.crossQI`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.exists_admissiblePair_wlog`: reduction to
  `0 ≤ pairO1 u ∧ pairO1 u ≤ pairO2 u`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_zero_le_planar_out`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_zero_le_planar_in`: conditioned planar
  majorants on `pairCost u 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Interval

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

open Cslib.Circuits.Frontier.Switched

/-! ### Part 1: Polynomial `arccos` majorants and `starStraddleCost_le` -/

private noncomputable def qPoly (t : ℝ) : ℝ :=
  1414214 / 1000000 * t + 11786 / 100000 * t ^ 3 + 305 / 10000 * t ^ 5

private noncomputable def qPolyDeriv (t : ℝ) : ℝ :=
  1414214 / 1000000 + 3 * (11786 / 100000) * t ^ 2 + 5 * (305 / 10000) * t ^ 4

private noncomputable def qsPoly (r : ℝ) : ℝ :=
  293982 / 1000000 - 34526 / 10000 * (r - 9571 / 10000) -
    127 / 10 * (r - 9571 / 10000) ^ 2

private noncomputable def qoPoly (r : ℝ) : ℝ :=
  548065 / 1000000 - 192007 / 100000 * (r - 85355 / 100000) -
    185 / 100 * (r - 85355 / 100000) ^ 2

private theorem hasDerivAt_qPoly (t : ℝ) : HasDerivAt qPoly (qPolyDeriv t) t := by
  unfold qPoly qPolyDeriv
  exact ((((hasDerivAt_id t).const_mul (1414214 / 1000000 : ℝ)).add
    ((hasDerivAt_pow 3 t).const_mul (11786 / 100000 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul (305 / 10000 : ℝ))).congr_deriv (by norm_num; ring)

private theorem hasDerivAt_two_arctan_div_sqrt {t : ℝ} (ht : t ^ 2 < 2) :
    HasDerivAt (fun x : ℝ => 2 * arctan (x / √(2 - x ^ 2))) (2 / √(2 - t ^ 2)) t := by
  have hpos : 0 < 2 - t ^ 2 := by linarith
  have hspos : 0 < √(2 - t ^ 2) := sqrt_pos.mpr hpos
  have h2 : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  refine (((hasDerivAt_id t).div (h2.sqrt hpos.ne') hspos.ne').arctan.const_mul 2).congr_deriv ?_
  dsimp only [Pi.div_apply, id_eq]
  have h1 : 1 + (t / √(2 - t ^ 2)) ^ 2 ≠ 0 := by positivity
  field_simp [hspos.ne', h1]
  rw [sq_sqrt hpos.le]
  ring

private theorem qPolyDeriv_ge {t : ℝ} (ht : t ≤ 45 / 100) (ht0 : 0 ≤ t) :
    2 / √(2 - t ^ 2) ≤ qPolyDeriv t := by
  have hs1 : t ^ 2 ≤ 81 / 400 := by nlinarith
  have hpos : 0 < 2 - t ^ 2 := by linarith
  have hspos : 0 < √(2 - t ^ 2) := sqrt_pos.mpr hpos
  rw [div_le_iff₀ hspos]
  have hqd : 0 ≤ qPolyDeriv t := by unfold qPolyDeriv; positivity
  have hsq : 4 ≤ qPolyDeriv t ^ 2 * (2 - t ^ 2) := by
    set s := t ^ 2
    have hs0 : 0 ≤ s := sq_nonneg t
    have h_s3 : s ^ 3 ≤ 81 / 400 * s ^ 2 := by nlinarith [sq_nonneg s]
    have h_s4 : s ^ 4 ≤ (81 / 400) ^ 2 * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h_s3 hs0, h_s3]
    have h_s5 : s ^ 5 ≤ (81 / 400) ^ 3 * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h_s4 hs0, h_s3]
    have heq : qPolyDeriv t = 1414214 / 1000000 + 3 * (11786 / 100000) * s +
        5 * (305 / 10000) * s ^ 2 := by unfold qPolyDeriv; ring
    rw [heq]
    nlinarith [sq_nonneg s]
  have hmul_sq : (qPolyDeriv t * √(2 - t ^ 2)) ^ 2 = qPolyDeriv t ^ 2 * (2 - t ^ 2) := by
    rw [mul_pow, sq_sqrt hpos.le]
  nlinarith [mul_nonneg hqd hspos.le, hmul_sq]

private theorem arccos_one_sub_sq_le_qPoly {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 45 / 100) :
    arccos (1 - t ^ 2) ≤ qPoly t := by
  let g : ℝ → ℝ := fun x => 2 * arctan (x / √(2 - x ^ 2))
  have hg_eq : arccos (1 - t ^ 2) = g t := by
    rw [Real.arccos_eq_two_mul_arctan (by nlinarith), show 1 - (1 - t ^ 2) = t ^ 2 by ring,
      show 1 + (1 - t ^ 2) = 2 - t ^ 2 by ring, sqrt_sq ht0]
  rw [hg_eq]
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun x hx =>
      (hasDerivAt_two_arctan_div_sqrt (by nlinarith [hx.1, hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_two_arctan_div_sqrt (by nlinarith [hx.1, hx.2.le])).hasDerivWithinAt)
    (by simp [qPoly])
    (fun x _ => (hasDerivAt_qPoly x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_qPoly x).hasDerivWithinAt)
    (fun x hx => qPolyDeriv_ge hx.2.le hx.1) ⟨ht0, ht1⟩

private theorem arccos_le_of_qPoly_rem {P : ℝ → ℝ} {rmin tmax t0 c0 c1 c2 c3 r : ℝ}
    (htmax0 : 0 ≤ tmax) (htmax : tmax ≤ 45 / 100) (hmin : 1 - tmax ^ 2 ≤ rmin)
    (hr0 : rmin ≤ r) (hr1 : r ≤ 1)
    (hQ : ∀ t, 0 ≤ t → t ≤ tmax → 0 ≤ c0 - c1 * t - c2 * t ^ 2 - c3 * t ^ 3)
    (hrem : ∀ t, 0 ≤ t → t ≤ tmax → 0 ≤ P (1 - t ^ 2) - qPoly t -
      (t - t0) ^ 2 * (c0 - c1 * t - c2 * t ^ 2 - c3 * t ^ 3)) :
    arccos r ≤ P r := by
  set t := √(1 - r)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - r := sq_sqrt (by linarith only [hr1])
  have ht1 : t ≤ tmax := by nlinarith only [ht0, ht_sq, hmin, hr0, htmax0]
  rw [(show r = 1 - t ^ 2 by linarith only [ht_sq])]
  exact (arccos_one_sub_sq_le_qPoly ht0 (ht1.trans htmax)).trans
    (by linarith only [hrem t ht0 ht1, mul_nonneg (sq_nonneg (t - t0)) (hQ t ht0 ht1)])

private theorem arccos_le_qs {r : ℝ} (hr0 : 9428 / 10000 ≤ r) (hr1 : r ≤ 1) :
    arccos r ≤ qsPoly r :=
  arccos_le_of_qPoly_rem (tmax := 24 / 100) (t0 := 20689 / 100000)
    (c0 := 1430799608864091091 / 500000000000000000) (c1 := 107535650353943 / 20000000000000)
    (c2 := 1271262029 / 100000000) (c3 := 61 / 2000)
    (by norm_num) (by norm_num) (by norm_num) hr0 hr1
    (fun t ht0 ht1 => by
      have ht3 : t ^ 3 ≤ 24 / 100 * t ^ 2 := by nlinarith only [ht0, ht1, sq_nonneg t]
      nlinarith only [ht0, ht1, ht3, sq_nonneg t])
    (fun t ht0 ht1 => by unfold qsPoly qPoly; linarith)

private theorem arccos_le_qo1 {r : ℝ} (hr0 : 79998 / 100000 ≤ r) (hr1 : r ≤ 1) :
    arccos r ≤ qoPoly r :=
  arccos_le_of_qPoly_rem (tmax := 45 / 100) (t0 := 38246 / 100000)
    (c0 := 97070401435204113 / 62500000000000000) (c1 := 7731731110607 / 5000000000000)
    (c2 := 93666503 / 50000000) (c3 := 61 / 2000)
    (by norm_num) (by norm_num) (by norm_num) hr0 hr1
    (fun t ht0 ht1 => by
      have ht3 : t ^ 3 ≤ 45 / 100 * t ^ 2 := by nlinarith only [ht0, ht1, sq_nonneg t]
      nlinarith only [ht0, ht1, ht3, sq_nonneg t])
    (fun t ht0 ht1 => by unfold qoPoly qPoly; linarith)

private noncomputable def quadAt (t0 tmax r : ℝ) : ℝ :=
  qPoly t0 - qPolyDeriv t0 / (2 * t0) * (r - (1 - t0 ^ 2)) -
    132 / 100 / (2 * t0 * (tmax + t0) ^ 2) * (r - (1 - t0 ^ 2)) ^ 2

private theorem arccos_le_quadAt {t0 tmax r : ℝ} (ht0 : 0 < t0) (htm : t0 ≤ tmax)
    (hmax : tmax ≤ 45 / 100) (hr0 : 1 - tmax ^ 2 ≤ r) (hr1 : r ≤ 1) :
    arccos r ≤ quadAt t0 tmax r := by
  set t := √(1 - r)
  have ht_nn : 0 ≤ t := sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - r := sq_sqrt (by linarith only [hr1])
  have ht_le : t ≤ tmax := by nlinarith only [ht_nn, ht_sq, hr0, ht0, htm]
  have ht45 : t ≤ 45 / 100 := ht_le.trans hmax
  have ht045 : t0 ≤ 45 / 100 := htm.trans hmax
  have hr_eq : r = 1 - t ^ 2 := by linarith only [ht_sq]
  rw [hr_eq]
  refine (arccos_one_sub_sq_le_qPoly ht_nn ht45).trans ?_
  let P : ℝ := 1414214 / 1000000 - 11786 / 100000 * t0 * (2 * t + t0) -
    305 / 10000 * t0 * (2 * t ^ 3 + 4 * t ^ 2 * t0 + 6 * t * t0 ^ 2 + 3 * t0 ^ 3)
  have hP : 132 / 100 ≤ P := by
    have htsq : t ^ 2 ≤ (45 / 100) ^ 2 := pow_le_pow_left₀ ht_nn ht45 2
    have ht0sq : t0 ^ 2 ≤ (45 / 100) ^ 2 := pow_le_pow_left₀ ht0.le ht045 2
    have h1 : t0 * (2 * t + t0) ≤ 45 / 100 * (135 / 100) := by nlinarith
    have h2 : t0 * (2 * t ^ 3 + 4 * t ^ 2 * t0 + 6 * t * t0 ^ 2 + 3 * t0 ^ 3) ≤
        45 / 100 * (15 * (45 / 100) ^ 3) :=
      mul_le_mul ht045 (by nlinarith [htsq, ht0sq]) (by positivity) (by norm_num)
    dsimp only [P]
    linarith only [h1, h2]
  have hid : 2 * t0 * (qPoly t0 - qPolyDeriv t0 / (2 * t0) * (1 - t ^ 2 - (1 - t0 ^ 2)) -
      qPoly t) = (t - t0) ^ 2 * P := by
    unfold qPoly qPolyDeriv
    dsimp only [P]
    field_simp [ht0.ne']
    ring
  have hsum_pos : 0 < tmax + t0 := by linarith only [ht0, htm]
  have hsq_le : (1 - t ^ 2 - (1 - t0 ^ 2)) ^ 2 ≤ (t - t0) ^ 2 * (tmax + t0) ^ 2 := by
    rw [show (1 - t ^ 2 - (1 - t0 ^ 2)) ^ 2 = (t - t0) ^ 2 * (t + t0) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [ht_nn, ht0]) (by linarith only [ht_le]) 2) (sq_nonneg _)
  have hdiv : 132 / 100 / (tmax + t0) ^ 2 * (1 - t ^ 2 - (1 - t0 ^ 2)) ^ 2 ≤
      132 / 100 * (t - t0) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hsum_pos 2)]
    linarith only [mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 132 / 100)]
  refine le_of_mul_le_mul_left ?_ (by linarith only [ht0] : 0 < 2 * t0)
  unfold quadAt
  have hrew : 2 * t0 * (132 / 100 / (2 * t0 * (tmax + t0) ^ 2) *
      (1 - t ^ 2 - (1 - t0 ^ 2)) ^ 2) =
      132 / 100 / (tmax + t0) ^ 2 * (1 - t ^ 2 - (1 - t0 ^ 2)) ^ 2 := by
    field_simp [ht0.ne', hsum_pos.ne']
  linarith only [hid, hdiv, hrew, mul_le_mul_of_nonneg_left hP (sq_nonneg (t - t0))]

/-- Real quadratic majorant corresponding to a fixed-point `Cert.QuadI` entry at scale `10 ^ 8`. -/
@[expose] noncomputable def quadEval (q : Cert.QuadI) (r : ℝ) : ℝ :=
  (q.c0 : ℝ) / 100000000 - (q.c1 : ℝ) / 100000000 * (r - (q.r0 : ℝ) / 100000000) -
    (q.c2 : ℝ) / 100000000 * (r - (q.r0 : ℝ) / 100000000) ^ 2

/-- Negative derivative `-quadEval' q r` of `quadEval q` at `r`. -/
@[expose] noncomputable def quadSlope (q : Cert.QuadI) (r : ℝ) : ℝ :=
  (q.c1 : ℝ) / 100000000 + 2 * ((q.c2 : ℝ) / 100000000 * (r - (q.r0 : ℝ) / 100000000))

theorem quadEval_taylor (q : Cert.QuadI) (r m : ℝ) :
    quadEval q r = quadEval q m - quadSlope q m * (r - m) -
      (q.c2 : ℝ) / 100000000 * (r - m) ^ 2 := by
  unfold quadEval quadSlope; ring

theorem quadEval_anti_on {q : Cert.QuadI} {r1 r2 : ℝ} (hc2 : 0 ≤ (q.c2 : ℝ))
    (hsl : 0 ≤ quadSlope q r1) (hle : r1 ≤ r2) :
    quadEval q r2 ≤ quadEval q r1 := by
  rw [quadEval_taylor q r2 r1]
  have h1 : 0 ≤ quadSlope q r1 * (r2 - r1) := mul_nonneg hsl (by linarith)
  have h2 : 0 ≤ (q.c2 : ℝ) / 100000000 * (r2 - r1) ^ 2 :=
    mul_nonneg (div_nonneg hc2 (by norm_num)) (sq_nonneg _)
  linarith

private theorem arccos_le_quadEval_of_witness {q : Cert.QuadI} (t0 tmax : ℝ)
    {r : ℝ} (hr0 : (q.rmin : ℝ) / 100000000 ≤ r) (hr1 : r ≤ 1)
    (hc2_nn : 0 ≤ (q.c2 : ℝ) := by norm_num)
    (ht0 : 0 < t0 := by norm_num) (htm : t0 ≤ tmax := by norm_num)
    (hmax : tmax ≤ 45 / 100 := by norm_num)
    (hr0_eq : 1 - t0 ^ 2 = (q.r0 : ℝ) / 100000000 := by norm_num)
    (hrmin : 1 - tmax ^ 2 ≤ (q.rmin : ℝ) / 100000000 := by norm_num)
    (hdc2 : (q.c2 : ℝ) / 100000000 ≤ 132 / 100 / (2 * t0 * (tmax + t0) ^ 2) := by norm_num)
    (hlo : qPoly t0 - qPolyDeriv t0 / (2 * t0) *
        ((q.rmin : ℝ) / 100000000 - (q.r0 : ℝ) / 100000000) ≤
      (q.c0 : ℝ) / 100000000 - (q.c1 : ℝ) / 100000000 *
        ((q.rmin : ℝ) / 100000000 - (q.r0 : ℝ) / 100000000) := by norm_num [qPoly, qPolyDeriv])
    (hhi : qPoly t0 - qPolyDeriv t0 / (2 * t0) * (1 - (q.r0 : ℝ) / 100000000) ≤
      (q.c0 : ℝ) / 100000000 - (q.c1 : ℝ) / 100000000 * (1 - (q.r0 : ℝ) / 100000000) :=
        by norm_num [qPoly, qPolyDeriv]) :
    0 ≤ (q.c2 : ℝ) ∧ arccos r ≤ quadEval q r := by
  refine ⟨hc2_nn, (arccos_le_quadAt ht0 htm hmax (hrmin.trans hr0) hr1).trans ?_⟩
  unfold quadAt quadEval
  rw [hr0_eq]
  have hsq : (q.c2 : ℝ) / 100000000 * (r - (q.r0 : ℝ) / 100000000) ^ 2 ≤
      132 / 100 / (2 * t0 * (tmax + t0) ^ 2) * (r - (q.r0 : ℝ) / 100000000) ^ 2 :=
    mul_le_mul_of_nonneg_right hdc2 (sq_nonneg _)
  let F (u : ℝ) : ℝ := (q.c0 : ℝ) / 100000000 - (q.c1 : ℝ) / 100000000 *
    (u - (q.r0 : ℝ) / 100000000) -
    (qPoly t0 - qPolyDeriv t0 / (2 * t0) * (u - (q.r0 : ℝ) / 100000000))
  have hF_nn : 0 ≤ F r := by
    rcases eq_or_lt_of_le (hr0.trans hr1) with hreq | hrlt
    · have : r = 1 := by linarith only [hreq, hr0, hr1]
      subst this
      dsimp only [F]
      linarith only [hhi]
    · have hcomb : (1 - r) * F ((q.rmin : ℝ) / 100000000) +
          (r - (q.rmin : ℝ) / 100000000) * F 1 = (1 - (q.rmin : ℝ) / 100000000) * F r := by
        dsimp only [F]
        ring
      have h1 : 0 ≤ (1 - r) * F ((q.rmin : ℝ) / 100000000) :=
        mul_nonneg (by linarith only [hr1]) (by dsimp only [F]; linarith only [hlo])
      have h2 : 0 ≤ (r - (q.rmin : ℝ) / 100000000) * F 1 :=
        mul_nonneg (by linarith only [hr0]) (by dsimp only [F]; linarith only [hhi])
      exact nonneg_of_mul_nonneg_right (a := 1 - (q.rmin : ℝ) / 100000000)
        (by linarith only [hcomb, h1, h2]) (by linarith only [hrlt])
  dsimp only [F] at hF_nn
  linarith only [hsq, hF_nn]

theorem arccos_le_starQI {ia : Nat} {q : Cert.QuadI} (hq : Cert.starQI ia = some q)
    {r : ℝ} (hr0 : (q.rmin : ℝ) / 100000000 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ (q.c2 : ℝ) ∧ arccos r ≤ quadEval q r := by
  match ia with
  | 0 =>
    cases hq
    refine ⟨by norm_num, (arccos_le_qs (by norm_num at hr0; linarith) hr1).trans_eq ?_⟩
    unfold qsPoly quadEval; norm_num
  | 1 => cases hq; exact arccos_le_quadEval_of_witness (47 / 200) (6 / 25) hr0 hr1
  | 2 => cases hq; exact arccos_le_quadEval_of_witness (21 / 100) (6 / 25) hr0 hr1
  | 3 => cases hq; exact arccos_le_quadEval_of_witness (7 / 40) (6 / 25) hr0 hr1
  | 4 => cases hq; exact arccos_le_quadEval_of_witness (13 / 100) (6 / 25) hr0 hr1
  | 5 => cases hq; exact arccos_le_quadEval_of_witness (17 / 200) (6 / 25) hr0 hr1
  | 6 => cases hq; exact arccos_le_quadEval_of_witness (1 / 25) (6 / 25) hr0 hr1
  | n + 7 => cases hq

theorem arccos_le_crossQI {ic : Nat} {q : Cert.QuadI} (hq : Cert.crossQI ic = some q)
    {r : ℝ} (hr0 : (q.rmin : ℝ) / 100000000 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ (q.c2 : ℝ) ∧ arccos r ≤ quadEval q r := by
  match ic with
  | 0 =>
    cases hq
    refine ⟨by norm_num, (arccos_le_qo1 (by norm_num at hr0; linarith) hr1).trans_eq ?_⟩
    unfold qoPoly quadEval; norm_num
  | 1 => cases hq; exact arccos_le_quadEval_of_witness (11 / 25) (179 / 400) hr0 hr1
  | 2 => cases hq; exact arccos_le_quadEval_of_witness (21 / 50) (179 / 400) hr0 hr1
  | 3 => cases hq; exact arccos_le_quadEval_of_witness (19 / 50) (179 / 400) hr0 hr1
  | 4 => cases hq; exact arccos_le_quadEval_of_witness (7 / 20) (179 / 400) hr0 hr1
  | 5 => cases hq; exact arccos_le_quadEval_of_witness (31 / 100) (179 / 400) hr0 hr1
  | 6 => cases hq; exact arccos_le_quadEval_of_witness (13 / 50) (179 / 400) hr0 hr1
  | 7 => cases hq; exact arccos_le_quadEval_of_witness (1 / 5) (179 / 400) hr0 hr1
  | 8 => cases hq; exact arccos_le_quadEval_of_witness (13 / 100) (179 / 400) hr0 hr1
  | 9 => cases hq; exact arccos_le_quadEval_of_witness (3 / 50) (179 / 400) hr0 hr1
  | 10 => cases hq; exact arccos_le_quadEval_of_witness (7 / 20) (41 / 100) hr0 hr1
  | 11 => cases hq; exact arccos_le_quadEval_of_witness (13 / 50) (41 / 100) hr0 hr1
  | 12 => cases hq; exact arccos_le_quadEval_of_witness (1 / 5) (41 / 100) hr0 hr1
  | 13 => cases hq; exact arccos_le_quadEval_of_witness (13 / 50) (9 / 25) hr0 hr1
  | 14 => cases hq; exact arccos_le_quadEval_of_witness (1 / 5) (9 / 25) hr0 hr1
  | 15 => cases hq; exact arccos_le_quadEval_of_witness (13 / 100) (3 / 10) hr0 hr1
  | 16 => cases hq; exact arccos_le_quadEval_of_witness (13 / 100) (6 / 25) hr0 hr1
  | 17 => cases hq; exact arccos_le_quadEval_of_witness (3 / 50) (6 / 25) hr0 hr1
  | n + 18 => cases hq

private theorem star_qsPoly_sum_le {r1 r2 r3 : ℝ}
    (hr3 : 9428 / 10000 ≤ r3) (h13 : r3 ≤ 1)
    (hpoly : 4 * (9571 / 10000 : ℝ) ^ 3 -
      9571 / 10000 * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) - r1 * r2 * r3 ≤ 0) :
    qsPoly r1 + qsPoly r2 + qsPoly r3 ≤ 2 * (3141592 / 1000000) * (140367 / 1000000) := by
  let x := r1 - 9571 / 10000
  let y := r2 - 9571 / 10000
  let z := r3 - 9571 / 10000
  have hxyz : x * y * z ≤ 429 / 20000 * (x ^ 2 + y ^ 2) := by
    have habs_xy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 :=
      abs_le.mpr ⟨by nlinarith only [sq_nonneg (x + y)], by nlinarith only [sq_nonneg (x - y)]⟩
    have habs_z : |z| ≤ 429 / 10000 :=
      abs_le.mpr ⟨by dsimp only [z]; linarith only [hr3], by dsimp only [z]; linarith only [h13]⟩
    linarith only [(le_abs_self (x * y * z)).trans_eq (abs_mul (x * y) z),
      mul_le_mul habs_xy habs_z (abs_nonneg z) (by positivity)]
  have hid : qsPoly r1 + qsPoly r2 + qsPoly r3 -
      345260000 / 274812123 * (4 * (9571 / 10000 : ℝ) ^ 3 -
        9571 / 10000 * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) - r1 * r2 * r3) =
      3 * (293982 / 1000000) +
      (-127 / 10 + 345260000 / 274812123 * (9571 / 10000)) * (x ^ 2 + y ^ 2 + z ^ 2) +
      345260000 / 274812123 * (9571 / 10000) * (x * y + x * z + y * z) +
      345260000 / 274812123 * (x * y * z) := by
    unfold qsPoly
    dsimp only [x, y, z]
    ring
  nlinarith only [hid, hpoly, hxyz, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z),
    sq_nonneg x, sq_nonneg y, sq_nonneg z]

section StarAndPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Probability under `stdGaussian E` that three vectors `u : Fin 3 → E` straddle threshold `t`. -/
@[expose] noncomputable def starStraddleCost (u : Fin 3 → E) (t : ℝ) : ℝ :=
  (stdGaussian E).real {x | StraddlesOn (fun i : Fin 3 => ⟪u i, x⟫) t univ}

private def bDiff (a b : Bool) : ℕ :=
  if a != b then 1 else 0

private theorem star_bool_le :
    ∀ b0 b1 b2 : Bool,
      2 * (if (b0 && b1 && b2) = false ∧ (b0 || b1 || b2) = true then 1 else 0) ≤
        bDiff b0 b1 + bDiff b0 b2 + bDiff b1 b2 := by
  decide

private theorem bDiff_eq_indicator_uIoc (a b t : ℝ) :
    (bDiff (decide (a < t)) (decide (b < t)) : ℝ) =
      ({z : ℝ × ℝ | t ∈ Ι z.1 z.2}.indicator (1 : (ℝ × ℝ) → ℝ) (a, b)) := by
  have hmem : t ∈ Ι a b ↔ (a < t ∧ ¬b < t) ∨ (b < t ∧ ¬a < t) := by
    rw [mem_uIoc]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact Or.inl ⟨h1, by linarith⟩ | exact Or.inr ⟨h1, by linarith⟩
  by_cases ha : a < t <;> by_cases hb : b < t <;>
    simp [bDiff, hmem, ha, hb]

private theorem starStraddleCost_le_sheppard {u : Fin 3 → E} (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) :
    starStraddleCost u t ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 2⟫) / (2 * π) := by
  classical
  set μ := stdGaussian E
  set S : Set E := {x | StraddlesOn (fun i : Fin 3 => ⟪u i, x⟫) t univ}
  let D (i j : Fin 3) : Set E := {x | t ∈ Ι ⟪u i, x⟫ ⟪u j, x⟫}
  have hSm : MeasurableSet S := by
    have heq : S = (⋃ i : Fin 3, {x : E | ⟪u i, x⟫ < t}) ∩
        (⋃ i : Fin 3, {x : E | t ≤ ⟪u i, x⟫}) := by
      ext x
      simp [S, StraddlesOn]
    rw [heq]
    exact (MeasurableSet.iUnion fun i =>
        measurableSet_lt (by fun_prop : Measurable fun x : E => ⟪u i, x⟫) measurable_const).inter
      (MeasurableSet.iUnion fun i =>
        measurableSet_le measurable_const (by fun_prop : Measurable fun x : E => ⟪u i, x⟫))
  have hDm (i j : Fin 3) : MeasurableSet (D i j) :=
    measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) t
  have hpt (x : E) : 2 * S.indicator (1 : E → ℝ) x ≤
      (D 0 1).indicator (1 : E → ℝ) x + (D 0 2).indicator (1 : E → ℝ) x +
        (D 1 2).indicator (1 : E → ℝ) x := by
    let b (i : Fin 3) : Bool := decide (⟪u i, x⟫ < t)
    have hS_iff : x ∈ S ↔ (b 0 && b 1 && b 2) = false ∧ (b 0 || b 1 || b 2) = true := by
      simp only [S, mem_ofPred_eq, StraddlesOn, mem_univ, true_and, b, ← not_lt,
        Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Bool.and_eq_false_iff,
        Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
      tauto
    have hd (i j : Fin 3) : (bDiff (b i) (b j) : ℝ) = (D i j).indicator (1 : E → ℝ) x := by
      simpa only [D, indicator_apply, mem_ofPred_eq, Pi.one_apply] using
        bDiff_eq_indicator_uIoc ⟪u i, x⟫ ⟪u j, x⟫ t
    have hcast : (2 : ℝ) * (if (b 0 && b 1 && b 2) = false ∧ (b 0 || b 1 || b 2) = true
        then 1 else 0) ≤ (bDiff (b 0) (b 1) : ℝ) + bDiff (b 0) (b 2) + bDiff (b 1) (b 2) := by
      exact_mod_cast star_bool_le (b 0) (b 1) (b 2)
    simpa only [hd, indicator_apply, Pi.one_apply, hS_iff] using hcast
  have hintD (i j : Fin 3) : Integrable ((D i j).indicator (1 : E → ℝ)) μ :=
    (integrable_const 1).indicator (hDm i j)
  have hint := integral_mono (((integrable_const 1).indicator hSm).const_mul 2)
    (((hintD 0 1).add (hintD 0 2)).add (hintD 1 2)) hpt
  have ha12 := integral_add ((hintD 0 1).add (hintD 0 2)) (hintD 1 2)
  have ha01 := integral_add (hintD 0 1) (hintD 0 2)
  simp only [Pi.add_apply] at hint ha12 ha01
  rw [integral_const_mul, integral_indicator_one hSm, ha12, ha01,
    integral_indicator_one (hDm 0 1), integral_indicator_one (hDm 0 2),
    integral_indicator_one (hDm 1 2)] at hint
  have hsh (i j : Fin 3) : μ.real (D i j) ≤ arccos ⟪u i, u j⟫ / π :=
    (measureReal_stdGaussian_mem_uIoc_le_angle ((hu i).trans (hu j).symm) t).trans_eq
      (congrArg (· / π) (Cslib.ForMathlib.InnerProductGeometry.angle_eq_arccos_inner_of_norm_eq_one
        (hu i) (hu j)))
  change 2 * starStraddleCost u t ≤ _ at hint
  linarith only [hint, hsh 0 1, hsh 0 2, hsh 1 2,
    show arccos ⟪u 0, u 1⟫ / π + arccos ⟪u 0, u 2⟫ / π + arccos ⟪u 1, u 2⟫ / π =
      2 * ((arccos ⟪u 0, u 1⟫ + arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 2⟫) / (2 * π)) by ring]

/-- **Unmatched-vertex star majorant.** Any admissible triple of unit vectors straddles any
threshold `t` with probability at most `140367 / 1000000`. -/
theorem starStraddleCost_le {u : Fin 3 → E} (h : IsAdmissibleStar u) (t : ℝ) :
    starStraddleCost u t ≤ 140367 / 1000000 := by
  rcases h with ⟨hu, hr01, hr02, hr12, hpoly⟩
  have h1 (i j : Fin 3) : ⟪u i, u j⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans_eq (by rw [hu i, hu j, mul_one])
  have hpi : (3141592 / 1000000 : ℝ) < π := by linarith [pi_gt_d20]
  have hsum : arccos ⟪u 0, u 1⟫ + arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 2⟫ ≤
      2 * π * (140367 / 1000000) := by
    nlinarith [arccos_le_qs hr01 (h1 0 1), arccos_le_qs hr02 (h1 0 2),
      arccos_le_qs hr12 (h1 1 2), star_qsPoly_sum_le hr12 (h1 1 2) hpoly]
  exact (starStraddleCost_le_sheppard hu t).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

/-! ### Part 2: `6`-dimensional Gram coordinates and dihedral `D_4` symmetry -/

/-- Intra-edge inner product `⟪u 0, u 1⟫` of the first matched star. -/
@[expose] noncomputable def pairSab (u : Fin 4 → E) : ℝ := ⟪u 0, u 1⟫

/-- Intra-edge inner product `⟪u 2, u 3⟫` of the second matched star. -/
@[expose] noncomputable def pairScd (u : Fin 4 → E) : ℝ := ⟪u 2, u 3⟫

/-- Mean cross-edge inner product `(⟪u 0, u 2⟫ + ⟪u 1, u 3⟫ + ⟪u 0, u 3⟫ + ⟪u 1, u 2⟫) / 4`. -/
@[expose] noncomputable def pairRb (u : Fin 4 → E) : ℝ :=
  (⟪u 0, u 2⟫ + ⟪u 1, u 3⟫ + ⟪u 0, u 3⟫ + ⟪u 1, u 2⟫) / 4

/-- First antisymmetric cross-edge Gram coordinate of a matched pair. -/
@[expose] noncomputable def pairO1 (u : Fin 4 → E) : ℝ :=
  (⟪u 0, u 2⟫ - ⟪u 1, u 3⟫ + ⟪u 0, u 3⟫ - ⟪u 1, u 2⟫) / 4

/-- Second antisymmetric cross-edge Gram coordinate of a matched pair. -/
@[expose] noncomputable def pairO2 (u : Fin 4 → E) : ℝ :=
  (⟪u 0, u 2⟫ - ⟪u 1, u 3⟫ - ⟪u 0, u 3⟫ + ⟪u 1, u 2⟫) / 4

/-- Balanced twist cross-edge Gram coordinate of a matched pair. -/
@[expose] noncomputable def pairTau (u : Fin 4 → E) : ℝ :=
  (⟪u 0, u 2⟫ + ⟪u 1, u 3⟫ - ⟪u 0, u 3⟫ - ⟪u 1, u 2⟫) / 4

private def perm01 : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3

private def perm23 : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

private def permPairs : Fin 4 → Fin 4
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1

private theorem perm23_conj_perm01 {α : Type*} (u : Fin 4 → α) :
    u ∘ perm23 = ((u ∘ permPairs) ∘ perm01) ∘ permPairs := by
  funext i
  fin_cases i <;> rfl

private theorem schurPairIneq_of_sign {sab scd sac sbd sad sbc sac' sbd' sad' sbc' σ s1 s2 : ℝ}
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (hr : (sac' + sbd' + sad' + sbc') / 4 = (sac + sbd + sad + sbc) / 4)
    (ho1 : (sac' - sbd' + sad' - sbc') / 4 = s1 * ((sac - sbd + sad - sbc) / 4))
    (ho2 : (sac' - sbd' - sad' + sbc') / 4 = s2 * ((sac - sbd - sad + sbc) / 4))
    (ht : (sac' + sbd' - sad' - sbc') / 4 = s1 * s2 * ((sac + sbd - sad - sbc) / 4))
    (h : schurPairIneq sab scd sac sbd sad sbc (s1 * s2 * σ)) :
    schurPairIneq sab scd sac' sbd' sad' sbc' σ := by
  unfold schurPairIneq at h ⊢
  dsimp only at h ⊢
  rw [hr, ho1, ho2, ht]
  set rbar := (sac + sbd + sad + sbc) / 4
  set o1 := (sac - sbd + sad - sbc) / 4
  set o2 := (sac - sbd - sad + sbc) / 4
  set tau0 := (sac + sbd - sad - sbc) / 4
  set M11 := 2 * (3 / 14 * rbar + s1 * s2 * σ * (8 / 35) * tau0)
  set M12 := 2 * (3 / 14 * o2 + s1 * s2 * σ * (8 / 35) * o1)
  set M21 := 2 * (3 / 14 * o1 + s1 * s2 * σ * (8 / 35) * o2)
  set M22 := 2 * (3 / 14 * tau0 + s1 * s2 * σ * (8 / 35) * rbar)
  have e1 : 2 * (3 / 14 * rbar + σ * (8 / 35) * (s1 * s2 * tau0)) = M11 := by ring
  have e2 : 2 * (3 / 14 * (s2 * o2) + σ * (8 / 35) * (s1 * o1)) = s2 * M12 := by
    linear_combination -(16 / 35) * σ * s1 * o1 * hs2
  have e3 : 2 * (3 / 14 * (s1 * o1) + σ * (8 / 35) * (s2 * o2)) = s1 * M21 := by
    linear_combination -(16 / 35) * σ * s2 * o2 * hs1
  have e4 : 2 * (3 / 14 * (s1 * s2 * tau0) + σ * (8 / 35) * rbar) = s1 * s2 * M22 := by
    linear_combination -(16 / 35) * σ * rbar * (s1 ^ 2 * hs2 + hs1)
  rw [e1, e2, e3, e4]
  have hsq : (s2 * M12) ^ 2 = M12 ^ 2 ∧ (s1 * M21) ^ 2 = M21 ^ 2 ∧
      (s1 * s2 * M22) ^ 2 = M22 ^ 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_pow, hs1, hs2, one_mul]
  rw [hsq.1, hsq.2.1, hsq.2.2]
  have erhs : ∀ a b : ℝ, (a * (s2 * M12) + b * (s1 * M21) * (s1 * s2 * M22)) ^ 2 =
      (a * M12 + b * M21 * M22) ^ 2 := fun a b => by
    rw [show a * (s2 * M12) + b * (s1 * M21) * (s1 * s2 * M22) =
        s2 * (a * M12 + b * M21 * M22) by linear_combination b * M21 * M22 * s2 * hs1,
      mul_pow, hs2, one_mul]
  rwa [erhs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isAdmissiblePair_comp_perm01 {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    IsAdmissiblePair (u ∘ perm01) := by
  rcases h with ⟨hu, hab, hcd, hac, had, hbc, hbd, hs1, hs2, hs3, hs4⟩
  have c10 : ⟪u 1, u 0⟫ = ⟪u 0, u 1⟫ := real_inner_comm _ _
  have h01 {σ : ℝ} := @schurPairIneq_of_sign ⟪u 0, u 1⟫ ⟪u 2, u 3⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
    ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ ⟪u 1, u 2⟫ ⟪u 0, u 3⟫ ⟪u 1, u 3⟫ ⟪u 0, u 2⟫ σ (-1) 1
    (by norm_num) (by norm_num) (by ring) (by ring) (by ring) (by ring)
  have h23 {σ : ℝ} := @schurPairIneq_of_sign ⟪u 2, u 3⟫ ⟪u 0, u 1⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
    ⟪u 1, u 2⟫ ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ ⟪u 0, u 3⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫ σ 1 (-1)
    (by norm_num) (by norm_num) (by ring) (by ring) (by ring) (by ring)
  refine ⟨fun i => hu (perm01 i), ?_, hcd, hbc, hbd, hac, had, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, perm01, c10]
  · exact hab
  · exact h01 (by simpa only [mul_one] using hs2)
  · exact h01 (by simpa only [mul_one, neg_mul, one_mul, neg_neg] using hs1)
  · exact h23 (by simpa only [one_mul, mul_one] using hs4)
  · exact h23 (by simpa only [one_mul, neg_mul, neg_neg] using hs3)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isAdmissiblePair_comp_permPairs {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    IsAdmissiblePair (u ∘ permPairs) := by
  rcases h with ⟨hu, hab, hcd, hac, had, hbc, hbd, hs1, hs2, hs3, hs4⟩
  refine ⟨fun i => hu (permPairs i), hcd, hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, permPairs] <;>
    simp only [real_inner_comm (u 0) (u 2), real_inner_comm (u 1) (u 2),
      real_inner_comm (u 0) (u 3), real_inner_comm (u 1) (u 3)]
  exacts [hac, hbc, had, hbd, hs3, hs4, hs1, hs2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isAdmissiblePair_comp_perm23 {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    IsAdmissiblePair (u ∘ perm23) :=
  perm23_conj_perm01 u ▸ isAdmissiblePair_comp_permPairs (isAdmissiblePair_comp_perm01
    (isAdmissiblePair_comp_permPairs h))

private theorem twoVertexCost_perm01 :
    ∀ b0 b1 b2 b3 : Bool, twoVertexCost b1 b0 b2 b3 = twoVertexCost b0 b1 b2 b3 := by decide

private theorem twoVertexCost_permPairs :
    ∀ b0 b1 b2 b3 : Bool, twoVertexCost b2 b3 b0 b1 = twoVertexCost b0 b1 b2 b3 := by decide

private theorem pairCost_comp_perm01 (u : Fin 4 → E) (t : ℝ) :
    pairCost (u ∘ perm01) t = pairCost u t := by
  rw [pairCost_eq_integral_twoVertexCost, pairCost_eq_integral_twoVertexCost]
  congr 1 with x
  exact_mod_cast twoVertexCost_perm01 _ _ _ _

private theorem pairCost_comp_permPairs (u : Fin 4 → E) (t : ℝ) :
    pairCost (u ∘ permPairs) t = pairCost u t := by
  rw [pairCost_eq_integral_twoVertexCost, pairCost_eq_integral_twoVertexCost]
  congr 1 with x
  exact_mod_cast twoVertexCost_permPairs _ _ _ _

private theorem pairCost_comp_perm23 (u : Fin 4 → E) (t : ℝ) :
    pairCost (u ∘ perm23) t = pairCost u t := by
  rw [perm23_conj_perm01, pairCost_comp_permPairs, pairCost_comp_perm01, pairCost_comp_permPairs]

/-- **Dihedral `D_4` symmetry reduction.** Every `IsAdmissiblePair u` can be reindexed to an
admissible `4`-tuple `v` with identical `pairCost · 0` satisfying `0 ≤ pairO1 v ≤ pairO2 v`. -/
theorem exists_admissiblePair_wlog {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    ∃ v : Fin 4 → E, IsAdmissiblePair v ∧ pairCost u 0 = pairCost v 0 ∧
      0 ≤ pairO1 v ∧ pairO1 v ≤ pairO2 v := by
  obtain ⟨u1, hu1, hc1, ho1⟩ : ∃ u1, IsAdmissiblePair u1 ∧ pairCost u 0 = pairCost u1 0 ∧
      0 ≤ pairO1 u1 := by
    rcases le_or_gt 0 (pairO1 u) with ho1 | ho1
    · exact ⟨u, h, rfl, ho1⟩
    · exact ⟨u ∘ perm01, isAdmissiblePair_comp_perm01 h, (pairCost_comp_perm01 u 0).symm, by
        simp only [pairO1, Function.comp_apply, perm01] at ho1 ⊢; linarith⟩
  obtain ⟨u2, hu2, hc2, ho1', ho2'⟩ : ∃ u2, IsAdmissiblePair u2 ∧ pairCost u 0 = pairCost u2 0 ∧
      0 ≤ pairO1 u2 ∧ 0 ≤ pairO2 u2 := by
    rcases le_or_gt 0 (pairO2 u1) with ho2 | ho2
    · exact ⟨u1, hu1, hc1, ho1, ho2⟩
    · exact ⟨u1 ∘ perm23, isAdmissiblePair_comp_perm23 hu1,
        hc1.trans (pairCost_comp_perm23 u1 0).symm,
        by simp only [pairO1, Function.comp_apply, perm23] at ho1 ⊢; linarith,
        by simp only [pairO2, Function.comp_apply, perm23] at ho2 ⊢; linarith⟩
  rcases le_or_gt (pairO1 u2) (pairO2 u2) with hle | hgt
  · exact ⟨u2, hu2, hc2, ho1', hle⟩
  · refine ⟨u2 ∘ permPairs, isAdmissiblePair_comp_permPairs hu2,
      hc2.trans (pairCost_comp_permPairs u2 0).symm, ?_, ?_⟩ <;>
      simp only [pairO1, pairO2, Function.comp_apply, permPairs, real_inner_comm (u2 2),
        real_inner_comm (u2 3)] at ho2' hgt ⊢ <;>
      linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem admissiblePair_root_bounds {u : Fin 4 → E} (h : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) :
    (94280000 / 100000000 : ℝ) ≤ pairSab u ∧ pairSab u ≤ 1 ∧
    (94280000 / 100000000 : ℝ) ≤ pairScd u ∧ pairScd u ≤ 1 ∧
    (79998000 / 100000000 : ℝ) ≤ pairRb u ∧ pairRb u ≤ 1 ∧
    0 ≤ pairO1 u ∧ pairO1 u ≤ 10001000 / 100000000 ∧
    0 ≤ pairO2 u ∧ pairO2 u ≤ 10001000 / 100000000 ∧
    -(10001000 / 100000000 : ℝ) ≤ pairTau u ∧ pairTau u ≤ 10001000 / 100000000 ∧
    ⟪u 0, u 2⟫ = pairRb u + pairO1 u + pairO2 u + pairTau u ∧
    ⟪u 1, u 3⟫ = pairRb u - pairO1 u - pairO2 u + pairTau u ∧
    ⟪u 0, u 3⟫ = pairRb u + pairO1 u - pairO2 u - pairTau u ∧
    ⟪u 1, u 2⟫ = pairRb u - pairO1 u + pairO2 u - pairTau u ∧
    (79998000 / 100000000 : ℝ) ≤ ⟪u 0, u 2⟫ ∧ ⟪u 0, u 2⟫ ≤ 1 ∧
    (79998000 / 100000000 : ℝ) ≤ ⟪u 1, u 3⟫ ∧ ⟪u 1, u 3⟫ ≤ 1 ∧
    (79998000 / 100000000 : ℝ) ≤ ⟪u 0, u 3⟫ ∧ ⟪u 0, u 3⟫ ≤ 1 ∧
    (79998000 / 100000000 : ℝ) ≤ ⟪u 1, u 2⟫ ∧ ⟪u 1, u 2⟫ ≤ 1 := by
  rcases h with ⟨hu, hab, hcd, hac, had, hbc, hbd, _⟩
  have h1 (i j : Fin 4) : ⟪u i, u j⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans_eq (by rw [hu i, hu j, mul_one])
  dsimp only [pairSab, pairScd, pairRb, pairO1, pairO2, pairTau] at ho1 ho12 ⊢
  refine ⟨by linarith, h1 0 1, by linarith, h1 2 3, by linarith,
    by linarith [h1 0 2, h1 1 3, h1 0 3, h1 1 2], ho1, by linarith [h1 0 2, h1 0 3],
    by linarith, by linarith [h1 0 2, h1 1 2], by linarith [h1 0 3, h1 1 2],
    by linarith [h1 0 2, h1 1 3], by ring, by ring, by ring, by ring,
    by linarith, h1 0 2, by linarith, h1 1 3, by linarith, h1 0 3, by linarith, h1 1 2⟩

/-! ### Part 3: Zero-threshold Boolean inequalities and Sheppard bounds -/

private theorem twoVertexCost_four_eq :
    ∀ b0 b1 b2 b3 : Bool,
      4 * twoVertexCost b0 b1 b2 b3 =
        2 * (bDiff b0 b1 + bDiff b2 b3) +
        (bDiff b0 b2 + bDiff b1 b3 + bDiff b0 b3 + bDiff b1 b2) +
        2 * (bDiff b0 b1 * bDiff b2 b3) := by decide

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bDiff_zero_eq_indicator (a b : E) :
    (fun x : E => (bDiff (decide (⟪a, x⟫ < 0)) (decide (⟪b, x⟫ < 0)) : ℝ)) =
      {x | (0 : ℝ) ∈ Ι ⟪a, x⟫ ⟪b, x⟫}.indicator (1 : E → ℝ) :=
  funext fun x => by
    rw [bDiff_eq_indicator_uIoc ⟪a, x⟫ ⟪b, x⟫ 0]
    simp only [Set.indicator, mem_ofPred_eq, Pi.one_apply]

private theorem integral_bDiff_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∫ x, (bDiff (decide (⟪a, x⟫ < 0)) (decide (⟪b, x⟫ < 0)) : ℝ) ∂stdGaussian E =
      arccos ⟪a, b⟫ / π := by
  rw [bDiff_zero_eq_indicator,
    integral_indicator_one (measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0)]
  exact measureReal_stdGaussian_zero_mem_uIoc_eq_arccos ha hb

private theorem integrable_bDiff_zero (a b : E) :
    Integrable (fun x : E => (bDiff (decide (⟪a, x⟫ < 0)) (decide (⟪b, x⟫ < 0)) : ℝ))
      (stdGaussian E) := by
  rw [bDiff_zero_eq_indicator]
  exact (integrable_const 1).indicator
    (measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0)

private theorem integral_bDiff_prod_eq_rect {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1) :
    ∫ x, ((bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0)) *
        bDiff (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℕ) : ℝ) ∂stdGaussian E =
      (stdGaussian E).real {x | |⟪(1 / 2 : ℝ) • (u 0 + u 1), x⟫| <
          |⟪(1 / 2 : ℝ) • (u 0 - u 1), x⟫| ∧
        |⟪(1 / 2 : ℝ) • (u 2 + u 3), x⟫| < |⟪(1 / 2 : ℝ) • (u 2 - u 3), x⟫|} := by
  set R : Set E := {x | |⟪(1 / 2 : ℝ) • (u 0 + u 1), x⟫| < |⟪(1 / 2 : ℝ) • (u 0 - u 1), x⟫| ∧
      |⟪(1 / 2 : ℝ) • (u 2 + u 3), x⟫| < |⟪(1 / 2 : ℝ) • (u 2 - u 3), x⟫|}
  have hRm : MeasurableSet R :=
    (measurableSet_lt (by fun_prop : Measurable fun x : E => |⟪(1 / 2 : ℝ) • (u 0 + u 1), x⟫|)
      (by fun_prop)).inter
      (measurableSet_lt (by fun_prop : Measurable fun x : E => |⟪(1 / 2 : ℝ) • (u 2 + u 3), x⟫|)
        (by fun_prop))
  have hne (i : Fin 4) : ∀ᵐ x ∂stdGaussian E, ⟪u i, x⟫ ≠ 0 :=
    stdGaussian_inner_ne_zero_ae (norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero))
  have hae : (fun x : E => ((bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0)) *
        bDiff (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℕ) : ℝ)) =ᵐ[stdGaussian E]
      R.indicator (1 : E → ℝ) := by
    filter_upwards [hne 0, hne 1, hne 2, hne 3] with x h0 h1 h2 h3
    have hpair (i j : Fin 4) (hi : ⟪u i, x⟫ ≠ 0) (hj : ⟪u j, x⟫ ≠ 0) :
        (decide (⟪u i, x⟫ < 0) != decide (⟪u j, x⟫ < 0)) = true ↔
          |⟪(1 / 2 : ℝ) • (u i + u j), x⟫| < |⟪(1 / 2 : ℝ) • (u i - u j), x⟫| := by
      simp only [real_inner_smul_left, inner_add_left, inner_sub_left]
      have hsq : |1 / 2 * (⟪u i, x⟫ + ⟪u j, x⟫)| < |1 / 2 * (⟪u i, x⟫ - ⟪u j, x⟫)| ↔
          ⟪u i, x⟫ * ⟪u j, x⟫ < 0 := by
        rw [← sq_lt_sq]
        constructor <;> intro h <;> nlinarith only [h]
      rw [hsq, mul_neg_iff]
      rcases lt_or_gt_of_ne hi with ha | ha <;> rcases lt_or_gt_of_ne hj with hb | hb <;>
        simp [ha, hb, ha.not_gt, hb.not_gt]
    simp only [indicator_apply, R, mem_ofPred_eq, Pi.one_apply, ← hpair 0 1 h0 h1,
      ← hpair 2 3 h2 h3, bDiff]
    split_ifs <;> simp_all
  rw [integral_congr_ae hae, integral_indicator_one hRm]

private noncomputable def sixLinear (u : Fin 4 → E) (c01 c23 c02 c13 c03 c12 : ℝ) (x : E) : ℝ :=
  c01 * bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0)) +
  c23 * bDiff (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) +
  c02 * bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 2, x⟫ < 0)) +
  c13 * bDiff (decide (⟪u 1, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) +
  c03 * bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) +
  c12 * bDiff (decide (⟪u 1, x⟫ < 0)) (decide (⟪u 2, x⟫ < 0))

private theorem integrable_sixLinear (u : Fin 4 → E) (c01 c23 c02 c13 c03 c12 : ℝ) :
    Integrable (sixLinear u c01 c23 c02 c13 c03 c12) (stdGaussian E) := by
  have h (i j : Fin 4) (c : ℝ) := (integrable_bDiff_zero (u i) (u j)).const_mul c
  exact (((((h 0 1 c01).add (h 2 3 c23)).add (h 0 2 c02)).add (h 1 3 c13)).add
    (h 0 3 c03)).add (h 1 2 c12)

private theorem integral_sixLinear {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (c01 c23 c02 c13 c03 c12 : ℝ) :
    ∫ x, sixLinear u c01 c23 c02 c13 c03 c12 x ∂stdGaussian E =
      c01 * (arccos ⟪u 0, u 1⟫ / π) + c23 * (arccos ⟪u 2, u 3⟫ / π) +
      c02 * (arccos ⟪u 0, u 2⟫ / π) + c13 * (arccos ⟪u 1, u 3⟫ / π) +
      c03 * (arccos ⟪u 0, u 3⟫ / π) + c12 * (arccos ⟪u 1, u 2⟫ / π) := by
  have hi (i j : Fin 4) (c : ℝ) := (integrable_bDiff_zero (u i) (u j)).const_mul c
  have h1 := (hi 0 1 c01).add (hi 2 3 c23)
  have h2 := h1.add (hi 0 2 c02)
  have h3 := h2.add (hi 1 3 c13)
  have h4 := h3.add (hi 0 3 c03)
  have ha5 := integral_add h4 (hi 1 2 c12)
  have ha4 := integral_add h3 (hi 0 3 c03)
  have ha3 := integral_add h2 (hi 1 3 c13)
  have ha2 := integral_add h1 (hi 0 2 c02)
  have ha1 := integral_add (hi 0 1 c01) (hi 2 3 c23)
  simp only [Pi.add_apply] at ha1 ha2 ha3 ha4 ha5
  unfold sixLinear
  rw [ha5, ha4, ha3, ha2, ha1]
  simp only [integral_const_mul, integral_bDiff_zero (hu _) (hu _)]

private theorem pairCost_zero_eq_ch_add_half_rect {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1) :
    pairCost u 0 =
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) +
      1 / 2 * (stdGaussian E).real {x | |⟪(1 / 2 : ℝ) • (u 0 + u 1), x⟫| <
          |⟪(1 / 2 : ℝ) • (u 0 - u 1), x⟫| ∧
        |⟪(1 / 2 : ℝ) • (u 2 + u 3), x⟫| < |⟪(1 / 2 : ℝ) • (u 2 - u 3), x⟫|} := by
  have hprod_int : Integrable (fun x : E =>
      ((bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0)) *
        bDiff (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℕ) : ℝ)) (stdGaussian E) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((integrable_bDiff_zero (u 0) (u 1)).aestronglyMeasurable.mul
        (integrable_bDiff_zero (u 2) (u 3)).aestronglyMeasurable).congr
        (ae_of_all _ fun x => by simp only [Pi.mul_apply, Nat.cast_mul]))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Nat.abs_cast]
        unfold bDiff
        split_ifs <;> norm_num)
  have hpt (x : E) : (4 : ℝ) * (twoVertexCost (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0))
        (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℝ) =
      sixLinear u 2 2 1 1 1 1 x +
      2 * ((bDiff (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0)) *
        bDiff (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℕ) : ℝ) := by
    have hb := congrArg ((↑) : ℕ → ℝ) (twoVertexCost_four_eq (decide (⟪u 0, x⟫ < 0))
      (decide (⟪u 1, x⟫ < 0)) (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hb ⊢
    unfold sixLinear
    linarith
  have h4 : 4 * pairCost u 0 = ∫ x, 4 * (twoVertexCost (decide (⟪u 0, x⟫ < 0))
      (decide (⟪u 1, x⟫ < 0)) (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0)) : ℝ)
      ∂stdGaussian E := by
    rw [pairCost_eq_integral_twoVertexCost, integral_const_mul]
  rw [funext hpt, integral_add (integrable_sixLinear u 2 2 1 1 1 1) (hprod_int.const_mul 2),
    integral_sixLinear hu 2 2 1 1 1 1, integral_const_mul, integral_bDiff_prod_eq_rect hu] at h4
  linarith [show 2 * (arccos ⟪u 0, u 1⟫ / π) + 2 * (arccos ⟪u 2, u 3⟫ / π) +
      (1 * (arccos ⟪u 0, u 2⟫ / π) + 1 * (arccos ⟪u 1, u 3⟫ / π) +
        1 * (arccos ⟪u 0, u 3⟫ / π) + 1 * (arccos ⟪u 1, u 2⟫ / π)) =
      4 * ((arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
        (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ +
          arccos ⟪u 1, u 2⟫) / (4 * π)) by ring]

private theorem pairCost_zero_le_sixLinear {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (c01 c23 c02 c13 c03 c12 : ℝ)
    (hbool : ∀ b0 b1 b2 b3 : Bool,
      4 * (twoVertexCost b0 b1 b2 b3 : ℝ) ≤
        c01 * bDiff b0 b1 + c23 * bDiff b2 b3 + c02 * bDiff b0 b2 +
        c13 * bDiff b1 b3 + c03 * bDiff b0 b3 + c12 * bDiff b1 b2) :
    pairCost u 0 ≤
      (c01 * arccos ⟪u 0, u 1⟫ + c23 * arccos ⟪u 2, u 3⟫ + c02 * arccos ⟪u 0, u 2⟫ +
       c13 * arccos ⟪u 1, u 3⟫ + c03 * arccos ⟪u 0, u 3⟫ + c12 * arccos ⟪u 1, u 2⟫) /
      (4 * π) := by
  have hmono := integral_mono ((integrable_twoVertexCost u 0).const_mul 4)
    (integrable_sixLinear u c01 c23 c02 c13 c03 c12) fun x =>
      hbool (decide (⟪u 0, x⟫ < 0)) (decide (⟪u 1, x⟫ < 0))
        (decide (⟪u 2, x⟫ < 0)) (decide (⟪u 3, x⟫ < 0))
  rw [integral_const_mul, ← pairCost_eq_integral_twoVertexCost,
    integral_sixLinear hu c01 c23 c02 c13 c03 c12] at hmono
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hmono pi_pos.le
  field_simp [pi_pos.ne'] at hmul
  linarith

theorem pairCost_zero_le_shep_mode {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    {va vb vc0 vc1 vc2 vc3 : ℝ}
    (ha : arccos ⟪u 0, u 1⟫ ≤ va) (hb : arccos ⟪u 2, u 3⟫ ≤ vb)
    (hc0 : arccos ⟪u 0, u 2⟫ ≤ vc0) (hc1 : arccos ⟪u 1, u 3⟫ ≤ vc1)
    (hc2 : arccos ⟪u 0, u 3⟫ ≤ vc2) (hc3 : arccos ⟪u 1, u 2⟫ ≤ vc3) :
    pairCost u 0 ≤ (3 * (va + vb) + (vc0 + vc1 + vc2 + vc3)) / (4 * π) ∧
    pairCost u 0 ≤ (4 * va + 2 * vb + (vc0 + vc1 + vc2 + vc3)) / (4 * π) ∧
    pairCost u 0 ≤ (2 * va + 4 * vb + (vc0 + vc1 + vc2 + vc3)) / (4 * π) ∧
    pairCost u 0 ≤ (3 * (va + vb) + 2 * vc1 + vc2 + vc3) / (4 * π) ∧
    pairCost u 0 ≤ (3 * (va + vb) + 2 * vc0 + vc2 + vc3) / (4 * π) ∧
    pairCost u 0 ≤ (3 * (va + vb) + 2 * vc3 + vc0 + vc1) / (4 * π) ∧
    pairCost u 0 ≤ (3 * (va + vb) + 2 * vc2 + vc0 + vc1) / (4 * π) ∧
    pairCost u 0 ≤ (4 * (va + vb + vc0)) / (4 * π) ∧
    pairCost u 0 ≤ (4 * (va + vb + vc1)) / (4 * π) ∧
    pairCost u 0 ≤ (4 * (va + vb + vc2)) / (4 * π) ∧
    pairCost u 0 ≤ (4 * (va + vb + vc3)) / (4 * π) := by
  have hpi : 0 < 4 * π := by positivity
  have mk (c01 c23 c02 c13 c03 c12 : ℕ)
      (hb_ineq : ∀ b0 b1 b2 b3 : Bool, 4 * twoVertexCost b0 b1 b2 b3 ≤
        c01 * bDiff b0 b1 + c23 * bDiff b2 b3 + c02 * bDiff b0 b2 +
        c13 * bDiff b1 b3 + c03 * bDiff b0 b3 + c12 * bDiff b1 b2 := by decide) :
      pairCost u 0 ≤
        ((c01 : ℝ) * va + c23 * vb + c02 * vc0 + c13 * vc1 + c03 * vc2 + c12 * vc3) / (4 * π) := by
    refine (pairCost_zero_le_sixLinear hu c01 c23 c02 c13 c03 c12 fun b0 b1 b2 b3 => ?_).trans
      (div_le_div_of_nonneg_right ?_ hpi.le)
    · exact_mod_cast hb_ineq b0 b1 b2 b3
    · gcongr
  exact ⟨(mk 3 3 1 1 1 1).trans_eq (by ring), (mk 4 2 1 1 1 1).trans_eq (by ring),
    (mk 2 4 1 1 1 1).trans_eq (by ring), (mk 3 3 0 2 1 1).trans_eq (by ring),
    (mk 3 3 2 0 1 1).trans_eq (by ring), (mk 3 3 1 1 0 2).trans_eq (by ring),
    (mk 3 3 1 1 2 0).trans_eq (by ring), (mk 4 4 4 0 0 0).trans_eq (by ring),
    (mk 4 4 0 4 0 0).trans_eq (by ring), (mk 4 4 0 0 4 0).trans_eq (by ring),
    (mk 4 4 0 0 0 4).trans_eq (by ring)⟩

theorem pairCost_zero_le_hadamard {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    {va vb : ℝ} (ha : arccos ⟪u 0, u 1⟫ ≤ va) (hb : arccos ⟪u 2, u 3⟫ ≤ vb)
    (qc : Cert.QuadI)
    (hc0 : arccos ⟪u 0, u 2⟫ ≤ quadEval qc ⟪u 0, u 2⟫)
    (hc1 : arccos ⟪u 1, u 3⟫ ≤ quadEval qc ⟪u 1, u 3⟫)
    (hc2 : arccos ⟪u 0, u 3⟫ ≤ quadEval qc ⟪u 0, u 3⟫)
    (hc3 : arccos ⟪u 1, u 2⟫ ≤ quadEval qc ⟪u 1, u 2⟫) :
    pairCost u 0 ≤
      (3 * (va + vb) + 4 * (quadEval qc (pairRb u) -
        (qc.c2 : ℝ) / 100000000 * (pairO1 u ^ 2 + pairO2 u ^ 2 + pairTau u ^ 2))) / (4 * π) := by
  refine (pairCost_zero_le_shep_mode hu ha hb hc0 hc1 hc2 hc3).1.trans_eq ?_
  congr 2
  unfold quadEval pairRb pairO1 pairO2 pairTau
  ring

end StarAndPair

/-! ### Part 4: Gaussian moments, cubic correlation bound, and planar conditioned bounds -/

private theorem integral_Ioi_mul_exp_half :
    ∫ x in Ioi (0 : ℝ), x * exp (-2⁻¹ * x ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := ((2⁻¹ : ℝ) : ℂ)) (by norm_num)
  have h' : ((∫ x in Ioi (0 : ℝ), x * exp (-2⁻¹ * x ^ 2) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast at h ⊢
    exact h.trans (by norm_num)
  exact_mod_cast h'

private theorem integral_Ioi_cube_mul_exp_half :
    ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-2⁻¹ * x ^ 2) = 2 := by
  let F : ℝ → ℝ := fun x => -(x ^ 2 + 2) * exp (-2⁻¹ * x ^ 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x ^ 3 * exp (-2⁻¹ * x ^ 2)) x := fun x _ =>
    ((((hasDerivAt_pow 2 x).add_const (2 : ℝ)).neg).mul
      (((hasDerivAt_pow 2 x).const_mul (-2⁻¹ : ℝ)).exp)).congr_deriv (by
        dsimp only [Pi.neg_apply]
        ring)
  have hint : IntegrableOn (fun x : ℝ => x ^ 3 * exp (-2⁻¹ * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (-1 : ℝ) < 3)).congr_fun
      (fun x _ => by simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      measurableSet_Ioi
  have hlim : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => exp (-(1 / 2) * x)) atTop (nhds 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h2 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 2⁻¹) 2
      ).tendsto_zero_of_tendsto h0
    have h00 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 2⁻¹) 0
      ).tendsto_zero_of_tendsto h0
    have hcomb : Tendsto (fun x : ℝ => -(x ^ (2 : ℝ) * exp (-2⁻¹ * x ^ 2)) -
        2 * (x ^ (0 : ℝ) * exp (-2⁻¹ * x ^ 2))) atTop (nhds 0) := by
      simpa using h2.neg.sub (h00.const_mul 2)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [rpow_two, rpow_zero]
    dsimp only [F]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_num [F]

private theorem integral_abs_pow_gaussianReal_std (k : ℕ) {I : ℝ}
    (hI : ∫ x in Ioi (0 : ℝ), x ^ k * exp (-2⁻¹ * x ^ 2) = I) :
    ∫ x, |x| ^ k ∂gaussianReal 0 1 = √(2 / π) * I := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
  let f : ℝ → ℝ := fun x => (√(2 * π))⁻¹ * exp (-2⁻¹ * x ^ 2) * |x| ^ k
  have hf_int : Integrable f := by
    have hk : (-1 : ℝ) < k := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
    refine (((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹) hk).norm).const_mul
      (√(2 * π))⁻¹).congr (ae_of_all _ fun x => ?_)
    dsimp only [f]
    rw [rpow_natCast, Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le, abs_pow]
    ring
  have heq_f : (fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) * |x| ^ k) = f :=
    funext fun x => by dsimp only [f]; rw [show -(x ^ 2) / 2 = -2⁻¹ * x ^ 2 by ring]
  rw [heq_f, ← integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hf_int,
    compl_Ioi]
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    conv_lhs => rw [← neg_zero, ← integral_comp_neg_Ioi (0 : ℝ) f]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only [f, neg_sq, abs_neg]
  have hpos : ∫ x in Ioi (0 : ℝ), f x = (√(2 * π))⁻¹ * I := by
    have hrew : ∫ x in Ioi (0 : ℝ), f x =
        ∫ x in Ioi (0 : ℝ), (√(2 * π))⁻¹ * (x ^ k * exp (-2⁻¹ * x ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by
        dsimp only [f]
        rw [abs_of_pos hx]
        ring
    rw [hrew, integral_const_mul, hI]
  rw [hneg, hpos, sqrt_div zero_le_two, sqrt_mul zero_le_two]
  field_simp [sqrt_ne_zero'.mpr pi_pos, (sqrt_pos.mpr zero_lt_two).ne']
  rw [sq_sqrt zero_le_two]
  ring

private theorem integral_abs_pow_gaussianReal (v : ℝ≥0) (k : ℕ) {I : ℝ}
    (hI : ∫ x in Ioi (0 : ℝ), x ^ k * exp (-2⁻¹ * x ^ 2) = I) :
    ∫ x, |x| ^ k ∂gaussianReal 0 v = √(2 / π) * I * √(v : ℝ) ^ k := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; push_cast; simp only [sq_sqrt (NNReal.coe_nonneg v)]
  rw [hmap, integral_map (by fun_prop) (by fun_prop),
    show (fun x : ℝ => |√(v : ℝ) * x| ^ k) = fun x => √(v : ℝ) ^ k * |x| ^ k from
      funext fun x => by rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_pow],
    integral_const_mul, integral_abs_pow_gaussianReal_std k hI]
  ring

private theorem integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal 0 v = √(2 / π) * √(v : ℝ) := by
  have h := integral_abs_pow_gaussianReal v 1
    (by simpa only [pow_one] using integral_Ioi_mul_exp_half)
  simpa only [pow_one, mul_one] using h

private theorem integral_abs_cube_gaussianReal_std :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 1 = 2 * √(2 / π) := by
  rw [integral_abs_pow_gaussianReal_std 3 integral_Ioi_cube_mul_exp_half, mul_comm]

private theorem integral_abs_cube_gaussianReal (v : ℝ≥0) :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 v = 2 * √(2 / π) * √(v : ℝ) ^ 3 := by
  rw [integral_abs_pow_gaussianReal v 3 integral_Ioi_cube_mul_exp_half]
  ring

private theorem integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [id_eq, sub_zero] using h

private theorem integrable_sq_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

private theorem integrable_abs_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
  ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm

private theorem integrable_abs_cube_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 v) := by
  simpa only [id_eq, Real.norm_eq_abs] using
    (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_pow (by norm_num)

private theorem integrable_and_integral_max_zero_even {f F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (hin : ∀ x, |x| ≤ a → 0 ≤ f x) (hout : ∀ x, a ≤ |x| → f x ≤ 0)
    (hF : ∀ x ∈ Icc 0 a, HasDerivAt F (f x) x) :
    Integrable (fun x => max 0 (f x)) ∧
      ∫ x, max 0 (f x) = 2 * (F a - F 0) := by
  have hsupp : (fun x => max 0 (f x)) = (Ioc (-a) a).indicator f := funext fun x => by
    by_cases hx : x ∈ Ioc (-a) a
    · rw [indicator_of_mem hx, max_eq_right (hin x (abs_le.mpr ⟨hx.1.le, hx.2⟩))]
    · rw [indicator_of_notMem hx, max_eq_left (hout x ?_)]
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_nonpos (by linarith only [ha, hx])]; linarith only [hx]
      · rw [abs_of_nonneg (by linarith only [ha, hx])]; linarith only [hx]
  refine ⟨by
      rw [hsupp, integrable_indicator_iff measurableSet_Ioc]
      exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    ?_⟩
  rw [hsupp, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [ha]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a),
    intervalIntegral.integral_congr (fun x _ => (heven x).symm),
    intervalIntegral.integral_comp_neg, neg_zero, neg_neg, ← two_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (uIcc_of_le ha ▸ hF)
      (hf.intervalIntegrable 0 a)]

private theorem hat_cap_spec (c : ℝ) :
    Integrable (fun w : ℝ => max 0 (|c| - |w|)) ∧ ∫ w, max 0 (|c| - |w|) = c ^ 2 := by
  obtain ⟨hi, heq⟩ := integrable_and_integral_max_zero_even
    (f := fun w => |c| - |w|) (F := fun y => |c| * y - y ^ 2 / 2) (abs_nonneg c)
    (by fun_prop) (fun w => by rw [abs_neg]) (fun w hw => by linarith only [hw])
    (fun w hw => by linarith only [hw]) fun x hx =>
      (((hasDerivAt_id x).const_mul |c|).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
        (by rw [abs_of_nonneg hx.1]; ring)
  exact ⟨hi, heq.trans (by rw [← sq_abs c]; ring)⟩

private theorem integral_gaussianReal_le_inv_sqrt_mul {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf_int : Integrable f) (hf_nn : ∀ y, 0 ≤ f y) :
    Integrable f (gaussianReal 0 v) ∧
      ∫ y, f y ∂gaussianReal 0 v ≤ (√(2 * π * v))⁻¹ * ∫ y, f y := by
  have hint_prod : Integrable (fun y => gaussianPDFReal 0 v y * f y) :=
    Integrable.mono' (hf_int.const_mul (√(2 * π * v))⁻¹)
      ((continuous_gaussianPDFReal 0 v).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
          abs_of_nonneg (hf_nn y)]
        exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le 0 v y) (hf_nn y))
  refine ⟨(integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal hv).2 hint_prod, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  exact integral_mono hint_prod (hf_int.const_mul _) fun y =>
    mul_le_mul_of_nonneg_right (gaussianPDFReal_le 0 v y) (hf_nn y)

private theorem integral_abs_add_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ w, |c + w| ∂gaussianReal 0 v ≤ √(2 / π) * √(v : ℝ) + c ^ 2 / √(2 * π * v) := by
  have hint_pos : Integrable (fun w : ℝ => |c + w|) (gaussianReal 0 v) :=
    ((integrable_const c).add ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl)).norm
  have hint_neg : Integrable (fun w : ℝ => |c - w|) (gaussianReal 0 v) :=
    ((integrable_const c).sub ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl)).norm
  have hsymm : ∫ w, |c - w| ∂gaussianReal 0 v = ∫ w, |c + w| ∂gaussianReal 0 v := by
    conv_lhs => rw [← gaussianReal_zero_map_neg v]
    rw [integral_map (by fun_prop) (by fun_prop)]
    congr with w
    ring_nf
  have hpt (w : ℝ) : (|c + w| + |c - w|) / 2 = |w| + max 0 (|c| - |w|) := by
    rcases le_or_gt 0 c with hc | hc <;> rcases le_or_gt 0 w with hw | hw <;>
      rcases le_or_gt 0 (c + w) with h1 | h1 <;> rcases le_or_gt 0 (c - w) with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_neg, hc, hw, h1, h2, max_def] <;>
      split_ifs <;> linarith
  obtain ⟨hhat_i, hhat_eq⟩ := hat_cap_spec c
  obtain ⟨hint_hat_g, hhat_le⟩ :=
    integral_gaussianReal_le_inv_sqrt_mul hv hhat_i (fun _ => le_max_left _ _)
  rw [hhat_eq, inv_mul_eq_div] at hhat_le
  have havg : ∫ w, |c + w| ∂gaussianReal 0 v =
      ∫ w, |w| ∂gaussianReal 0 v + ∫ w, max 0 (|c| - |w|) ∂gaussianReal 0 v := by
    rw [← show ∫ w, (|c + w| + |c - w|) / 2 ∂gaussianReal 0 v = ∫ w, |c + w| ∂gaussianReal 0 v by
        rw [integral_div, integral_add hint_pos hint_neg, hsymm]; ring,
      funext hpt, integral_add (integrable_abs_gaussianReal v) hint_hat_g]
  rw [havg, integral_abs_gaussianReal]
  linarith only [hhat_le]

private theorem sqrt_two_pi_mul_div {D K : ℝ} (hD : 0 ≤ D) :
    √(2 * π * (D / K)) = √2 * √π * √D / √K := by
  rw [sqrt_mul (by positivity), sqrt_mul zero_le_two, sqrt_div hD, mul_div_assoc]

/-- Convex cubic correlation majorant on `[0, 1]`. -/
@[expose] noncomputable def hCub (r : ℝ) : ℝ :=
  r + 8 / (3 * π) * (1 - r) * (1 - r + r ^ 2 / 2)

section PlanarAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def orthPerp (w₁ w₂ : E) : E :=
  w₂ - (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) • w₁

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem orthPerp_spec {w₁ w₂ : E}
    (hdet : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) :
    0 < ‖w₁‖ ^ 2 ∧ ‖w₁‖₊ ^ 2 ≠ 0 ∧ ⟪w₁, orthPerp w₁ w₂⟫ = 0 ∧
      ‖orthPerp w₁ w₂‖ ^ 2 = (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) / ‖w₁‖ ^ 2 ∧
      ‖orthPerp w₁ w₂‖₊ ^ 2 ≠ 0 ∧
      ∀ x : E, ⟪w₂, x⟫ = (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) * ⟪w₁, x⟫ + ⟪orthPerp w₁ w₂, x⟫ := by
  have hK00 : 0 < ‖w₁‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun h => by
    rw [← h, zero_mul, zero_sub] at hdet; linarith [sq_nonneg ⟪w₁, w₂⟫]
  have hw1_ne : ‖w₁‖ ≠ 0 := fun h => by simp [h] at hK00
  have horth : ⟪w₁, orthPerp w₁ w₂⟫ = 0 := by
    simp only [orthPerp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw1_ne]; ring
  have hw_sq : ‖orthPerp w₁ w₂‖ ^ 2 = (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) / ‖w₁‖ ^ 2 := by
    simp only [orthPerp, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm w₁ w₂]
    field_simp [hw1_ne]; ring
  have nn_ne {v : E} (hv : 0 < ‖v‖ ^ 2) : ‖v‖₊ ^ 2 ≠ 0 := fun h => by
    have : ((‖v‖₊ ^ 2 : ℝ≥0) : ℝ) = 0 := by exact_mod_cast h
    rw [NNReal.coe_pow, coe_nnNorm] at this; linarith
  refine ⟨hK00, nn_ne hK00, horth, hw_sq, nn_ne (hw_sq ▸ div_pos hdet hK00), fun x => ?_⟩
  simp only [orthPerp, inner_sub_left, real_inner_smul_left]
  ring

private theorem integral_inner_pair_eq_prod {w₁ w₂ : E}
    (hdet : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2)
    {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ)
    (hint : Integrable (fun x => φ (⟪w₁, x⟫, ⟪w₂, x⟫)) (stdGaussian E)) :
    Integrable (fun p : ℝ × ℝ => φ (p.1, (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) * p.1 + p.2))
      ((gaussianReal 0 (‖w₁‖₊ ^ 2)).prod (gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2))) ∧
    ∫ x, φ (⟪w₁, x⟫, ⟪w₂, x⟫) ∂stdGaussian E =
      ∫ z, (∫ w, φ (z, (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) * z + w) ∂gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2))
        ∂gaussianReal 0 (‖w₁‖₊ ^ 2) := by
  obtain ⟨_, _, horth, _, _, hpt_eq⟩ := orthPerp_spec hdet
  have hlaw := stdGaussian_map_inner_prod (E := E) horth
  let ψ : ℝ × ℝ → ℝ := fun p => φ (p.1, (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) * p.1 + p.2)
  have hψm : Measurable ψ := hφm.comp (by fun_prop)
  have hψ_int : Integrable ψ
      ((gaussianReal 0 (‖w₁‖₊ ^ 2)).prod (gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2))) := by
    rw [← hlaw, integrable_map_measure hψm.aestronglyMeasurable (by fun_prop)]
    exact hint.congr (ae_of_all _ fun x => by simp only [Function.comp_apply, ψ, ← hpt_eq x])
  refine ⟨hψ_int, ?_⟩
  rw [← integral_prod _ hψ_int, ← hlaw, integral_map (by fun_prop) hψm.aestronglyMeasurable]
  congr with x
  simp only [ψ, ← hpt_eq x]

private theorem integrable_sq_inner_stdGaussian (w : E) :
    Integrable (fun x : E => ⟪w, x⟫ ^ 2) (stdGaussian E) :=
  ((stdGaussian_map_inner (E := E) w) ▸
    integrable_sq_gaussianReal (‖w‖₊ ^ 2)).comp_measurable (by fun_prop)

private theorem integrable_abs_mul_abs_inner (w₁ w₂ : E) :
    Integrable (fun x : E => |⟪w₁, x⟫| * |⟪w₂, x⟫|) (stdGaussian E) :=
  Integrable.mono'
    (((integrable_sq_inner_stdGaussian w₁).add (integrable_sq_inner_stdGaussian w₂)).div_const 2)
    (by fun_prop) (ae_of_all _ fun x => by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (|⟪w₁, x⟫| - |⟪w₂, x⟫|), sq_abs ⟪w₁, x⟫, sq_abs ⟪w₂, x⟫])

private theorem integral_sq_inner_stdGaussian (w : E) :
    ∫ x, ⟪w, x⟫ ^ 2 ∂stdGaussian E = ‖w‖ ^ 2 := by
  have h := integral_map (μ := stdGaussian E) (φ := fun x : E => ⟪w, x⟫)
    (by fun_prop) (f := fun z : ℝ => z ^ 2) (by fun_prop)
  rw [stdGaussian_map_inner, integral_sq_gaussianReal, NNReal.coe_pow, coe_nnNorm] at h
  exact h.symm

private theorem integral_abs_mul_abs_le_half_sum (w₁ w₂ : E) :
    ∫ x, |⟪w₁, x⟫| * |⟪w₂, x⟫| ∂stdGaussian E ≤ (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) / 2 := by
  have hm1 := integrable_sq_inner_stdGaussian w₁
  have hm2 := integrable_sq_inner_stdGaussian w₂
  have hmono := integral_mono (integrable_abs_mul_abs_inner w₁ w₂) ((hm1.add hm2).div_const 2)
    fun x => by
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|⟪w₁, x⟫| - |⟪w₂, x⟫|), sq_abs ⟪w₁, x⟫, sq_abs ⟪w₂, x⟫]
  simp only [Pi.add_apply] at hmono
  rwa [integral_div, integral_add hm1 hm2, integral_sq_inner_stdGaussian,
    integral_sq_inner_stdGaussian] at hmono

theorem integral_abs_mul_abs_le_sqrt_prod (w₁ w₂ : E) :
    ∫ x, |⟪w₁, x⟫| * |⟪w₂, x⟫| ∂stdGaussian E ≤ √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by
  by_cases hw1 : ‖w₁‖ = 0
  · rw [norm_eq_zero.mp hw1]; simp
  by_cases hw2 : ‖w₂‖ = 0
  · rw [norm_eq_zero.mp hw2]; simp
  have hp1 : 0 < ‖w₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw1)
  have hp2 : 0 < ‖w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw2)
  set t := √(‖w₂‖ / ‖w₁‖)
  have ht : 0 < t := sqrt_pos.mpr (div_pos hp2 hp1)
  have hscale : (fun x : E => |⟪w₁, x⟫| * |⟪w₂, x⟫|) = fun x => |⟪t • w₁, x⟫| * |⟪t⁻¹ • w₂, x⟫| :=
    funext fun x => by
      simp only [real_inner_smul_left, abs_mul, abs_of_pos ht, abs_of_pos (inv_pos.mpr ht)]
      field_simp [ht.ne']
  rw [hscale]
  refine (integral_abs_mul_abs_le_half_sum (t • w₁) (t⁻¹ • w₂)).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
    abs_of_pos (inv_pos.mpr ht), mul_pow, mul_pow, inv_pow, sq_sqrt (div_nonneg hp2.le hp1.le),
    sqrt_mul (sq_nonneg _), sqrt_sq hp1.le, sqrt_sq hp2.le]
  field_simp [hp1.ne', hp2.ne']
  ring

theorem integral_abs_mul_abs_le_div_sqrt {w₁ w₂ : E}
    (hdet : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) :
    ∫ x, |⟪w₁, x⟫| * |⟪w₂, x⟫| ∂stdGaussian E ≤
      2 / π * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) / √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) := by
  obtain ⟨hK00_pos, _, _, hw_perp_sq, hv2_ne, _⟩ := orthPerp_spec hdet
  set K00 := ‖w₁‖ ^ 2
  set α := ⟪w₁, w₂⟫ / K00
  obtain ⟨hψ_int, hexp⟩ := integral_inner_pair_eq_prod hdet
    (φ := fun p : ℝ × ℝ => |p.1| * |p.2|) (by fun_prop) (integrable_abs_mul_abs_inner w₁ w₂)
  rw [hexp]
  have hslice (z : ℝ) : ∫ w, |z| * |α * z + w| ∂gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2) ≤
      √(2 / π) * √(‖orthPerp w₁ w₂‖ ^ 2) * |z| +
        α ^ 2 / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2) * |z| ^ 3 := by
    rw [integral_const_mul]
    have h1 := integral_abs_add_gaussianReal_le hv2_ne (α * z)
    rw [NNReal.coe_pow, coe_nnNorm] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
    have hz2 : z ^ 2 * |z| = |z| ^ 3 := by rw [← sq_abs z]; ring
    linarith [show |z| * (√(2 / π) * √(‖orthPerp w₁ w₂‖ ^ 2) +
        (α * z) ^ 2 / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2)) =
        √(2 / π) * √(‖orthPerp w₁ w₂‖ ^ 2) * |z| +
          α ^ 2 / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2) * |z| ^ 3 by
      rw [mul_pow, ← hz2]; ring]
  have hmono := integral_mono hψ_int.integral_prod_left
    (((integrable_abs_gaussianReal _).const_mul _).add
      ((integrable_abs_cube_gaussianReal _).const_mul _)) hslice
  simp only [Pi.add_apply] at hmono
  rw [integral_add ((integrable_abs_gaussianReal _).const_mul _)
      ((integrable_abs_cube_gaussianReal _).const_mul _),
    integral_const_mul, integral_const_mul, integral_abs_gaussianReal,
    integral_abs_cube_gaussianReal, NNReal.coe_pow, coe_nnNorm, hw_perp_sq] at hmono
  refine hmono.trans_eq ?_
  have hw1_ne : ‖w₁‖ ≠ 0 := fun h => hK00_pos.ne' (by simp [K00, h])
  dsimp only [α, K00] at hdet ⊢
  rw [sqrt_div hdet.le, sqrt_two_pi_mul_div hdet.le, sqrt_div zero_le_two,
    sqrt_sq (norm_nonneg w₁)]
  field_simp [hw1_ne, (sqrt_pos.mpr hdet).ne', (sqrt_pos.mpr zero_lt_two).ne',
    (sqrt_pos.mpr pi_pos).ne', pi_pos.ne']
  rw [sq_sqrt zero_le_two, sq_sqrt pi_pos.le, sq_sqrt hdet.le]
  ring

private theorem parab_cap_spec {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ => max 0 (c ^ 2 - x ^ 2)) ∧
      ∫ x, max 0 (c ^ 2 - x ^ 2) = 4 / 3 * c ^ 3 := by
  obtain ⟨hi, heq⟩ := integrable_and_integral_max_zero_even
    (f := fun x => c ^ 2 - x ^ 2) (F := fun y => c ^ 2 * y - y ^ 3 / 3) hc
    (by fun_prop) (fun x => by rw [neg_sq])
    (fun x hx => sub_nonneg.mpr ((sq_abs x).symm ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2))
    (fun x hx => sub_nonpos.mpr ((sq_abs x).symm ▸ pow_le_pow_left₀ hc hx 2)) fun x _ =>
      (((hasDerivAt_id x).const_mul (c ^ 2)).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
        (by ring)
  exact ⟨hi, heq.trans (by ring)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_add_sub_unit_spec {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 = (1 + ⟪a, b⟫) / 2 ∧
    ‖(1 / 2 : ℝ) • (a - b)‖ ^ 2 = (1 - ⟪a, b⟫) / 2 ∧
    ⟪(1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (a - b)⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a] <;>
    ring

private theorem integral_abs_mul_abs_unit_le_hCub {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (hρ0 : 0 ≤ ⟪e₁, e₂⟫) :
    ∫ x, |⟪e₁, x⟫| * |⟪e₂, x⟫| ∂stdGaussian E ≤ hCub ⟪e₁, e₂⟫ := by
  set ρ := ⟪e₁, e₂⟫
  have hρ1 : ρ ≤ 1 := (real_inner_le_norm _ _).trans_eq (by rw [h1, h2, mul_one])
  rcases eq_or_lt_of_le hρ1 with hρ_eq | hρ_lt
  · have heq : e₁ = e₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [norm_sub_sq_real, h1, h2]
      linarith only [hρ_eq])))
    rw [heq, show (fun x : E => |⟪e₂, x⟫| * |⟪e₂, x⟫|) = fun x => ⟪e₂, x⟫ ^ 2 from
      funext fun x => by rw [← sq, sq_abs], integral_sq_inner_stdGaussian, h2, hρ_eq]
    norm_num [hCub]
  · set a := (1 + ρ) / 2
    set b := (1 - ρ) / 2
    have ha_pos : 0 < a := div_pos (by linarith only [hρ0]) two_pos
    have hb_pos : 0 < b := div_pos (by linarith only [hρ_lt]) two_pos
    let s_v := (1 / 2 : ℝ) • (e₁ + e₂)
    let d_v := (1 / 2 : ℝ) • (e₁ - e₂)
    obtain ⟨hs_sq, hd_sq, horth⟩ := half_add_sub_unit_spec h1 h2
    have unit_norm {v : E} {c : ℝ} (hc : 0 < c) (hv : ‖v‖ ^ 2 = c) :
        ‖‖v‖⁻¹ • v‖₊ ^ 2 = 1 ∧ ∀ x : E, ⟪v, x⟫ = ‖v‖ * ⟪‖v‖⁻¹ • v, x⟫ := by
      have hpos : 0 < ‖v‖ := by nlinarith only [hv, hc, norm_nonneg v]
      refine ⟨NNReal.eq (by
          simp only [NNReal.coe_pow, NNReal.coe_one, coe_nnNorm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hpos.ne', one_pow]),
        fun x => by
          rw [real_inner_smul_left]
          field_simp [hpos.ne']⟩
    obtain ⟨hus_n, hsx⟩ := unit_norm ha_pos hs_sq
    obtain ⟨hud_n, hdx⟩ := unit_norm hb_pos hd_sq
    let u_s := ‖s_v‖⁻¹ • s_v
    let u_d := ‖d_v‖⁻¹ • d_v
    have hpt (x : E) : |⟪e₁, x⟫| * |⟪e₂, x⟫| = |a * ⟪u_s, x⟫ ^ 2 - b * ⟪u_d, x⟫ ^ 2| := by
      have hprod_id : ⟪e₁, x⟫ * ⟪e₂, x⟫ = ⟪s_v, x⟫ ^ 2 - ⟪d_v, x⟫ ^ 2 := by
        simp only [s_v, d_v, real_inner_smul_left, inner_add_left, inner_sub_left]
        ring
      rw [← abs_mul, hprod_id, hsx x, hdx x, mul_pow, mul_pow, hs_sq, hd_sq]
    let ψ : ℝ × ℝ → ℝ := fun p => |a * p.1 ^ 2 - b * p.2 ^ 2|
    have hlaw : (stdGaussian E).map (fun x => (⟪u_s, x⟫, ⟪u_d, x⟫)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      have husd : ⟪u_s, u_d⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
      rw [stdGaussian_map_inner_prod (E := E) husd, hus_n, hud_n]
    have hψc : Continuous ψ := by fun_prop
    have hψ_int : Integrable ψ ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hlaw, integrable_map_measure hψc.aestronglyMeasurable (by fun_prop)]
      exact (integrable_abs_mul_abs_inner e₁ e₂).congr (ae_of_all _ hpt)
    rw [show ∫ x, |⟪e₁, x⟫| * |⟪e₂, x⟫| ∂stdGaussian E =
        ∫ z, (∫ y, ψ (y, z) ∂gaussianReal 0 1) ∂gaussianReal 0 1 by
      rw [← integral_prod_symm _ hψ_int, ← hlaw,
        integral_map (by fun_prop) hψc.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ hpt)]
    set r_ba := √(b / a)
    have hr_ba_sq : r_ba ^ 2 = b / a := sq_sqrt (div_nonneg hb_pos.le ha_pos.le)
    have hinner (z : ℝ) : ∫ y, ψ (y, z) ∂gaussianReal 0 1 ≤
        (a - b * z ^ 2) + (2 * a * (√(2 * π))⁻¹ * (4 / 3 * r_ba ^ 3)) * |z| ^ 3 := by
      set c := r_ba * |z|
      have hc_sq : a * c ^ 2 = b * z ^ 2 := by
        rw [show c ^ 2 = r_ba ^ 2 * |z| ^ 2 from mul_pow _ _ 2, hr_ba_sq, sq_abs]
        field_simp [ha_pos.ne']
      have hpt_y (y : ℝ) : ψ (y, z) = a * y ^ 2 - b * z ^ 2 + 2 * a * max 0 (c ^ 2 - y ^ 2) := by
        change |a * y ^ 2 - b * z ^ 2| = _
        rw [← hc_sq]
        rcases le_or_gt (c ^ 2) (y ^ 2) with hcy | hcy
        · rw [abs_of_nonneg (by nlinarith only [ha_pos, hcy]), max_eq_left (by linarith only [hcy])]
          ring
        · rw [abs_of_neg (by nlinarith only [ha_pos, hcy]), max_eq_right (by linarith only [hcy])]
          ring
      obtain ⟨hcap_i, hcap_eq⟩ := parab_cap_spec (mul_nonneg (sqrt_nonneg _) (abs_nonneg z))
      obtain ⟨hcap_g, hcap_le⟩ := integral_gaussianReal_le_inv_sqrt_mul one_ne_zero
        hcap_i (fun _ => le_max_left _ _)
      rw [hcap_eq, NNReal.coe_one, mul_one] at hcap_le
      have hlin_g : Integrable (fun y : ℝ => a * y ^ 2 - b * z ^ 2) (gaussianReal 0 1) :=
        ((integrable_sq_gaussianReal 1).const_mul a).sub (integrable_const _)
      rw [funext hpt_y, integral_add hlin_g (hcap_g.const_mul (2 * a)),
        integral_sub ((integrable_sq_gaussianReal 1).const_mul a) (integrable_const _),
        integral_const_mul, integral_sq_gaussianReal, NNReal.coe_one, mul_one,
        integral_const, probReal_univ, one_smul, integral_const_mul]
      linarith only [mul_le_mul_of_nonneg_left hcap_le (by linarith only [ha_pos] : 0 ≤ 2 * a),
        show 2 * a * ((√(2 * π))⁻¹ * (4 / 3 * c ^ 3)) =
          2 * a * (√(2 * π))⁻¹ * (4 / 3 * r_ba ^ 3) * |z| ^ 3 by
            dsimp only [c]
            ring]
    have hsub_int : Integrable (fun z : ℝ => a - b * z ^ 2) (gaussianReal 0 1) :=
      (integrable_const a).sub ((integrable_sq_gaussianReal 1).const_mul b)
    have hmono := integral_mono hψ_int.integral_prod_right
      (hsub_int.add ((integrable_abs_cube_gaussianReal 1).const_mul _)) hinner
    simp only [Pi.add_apply] at hmono
    rw [integral_add hsub_int ((integrable_abs_cube_gaussianReal 1).const_mul _),
      integral_sub (integrable_const a) ((integrable_sq_gaussianReal 1).const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_sq_gaussianReal,
      NNReal.coe_one, mul_one, integral_const_mul, integral_abs_cube_gaussianReal_std] at hmono
    refine hmono.trans ?_
    rw [show a - b + 2 * a * (√(2 * π))⁻¹ * (4 / 3 * r_ba ^ 3) * (2 * √(2 / π)) =
        ρ + 8 / (3 * π) * (1 - ρ) * r_ba by
      rw [sqrt_mul zero_le_two, sqrt_div zero_le_two, pow_succ r_ba 2, hr_ba_sq]
      field_simp [(sqrt_pos.mpr zero_lt_two).ne', (sqrt_pos.mpr pi_pos).ne', pi_pos.ne', ha_pos.ne']
      rw [sq_sqrt pi_pos.le]
      dsimp only [a, b]
      ring]
    unfold hCub
    have hr_le : r_ba ≤ 1 - ρ + ρ ^ 2 / 2 := sqrt_le_iff.mpr ⟨by nlinarith, by
      rw [div_le_iff₀ ha_pos]
      have hid : (1 - ρ + ρ ^ 2 / 2) ^ 2 * a - b = ρ ^ 3 / 8 * ((ρ - 3 / 2) ^ 2 + 7 / 4) := by
        dsimp only [a, b]
        ring
      nlinarith only [hid, show 0 ≤ ρ ^ 3 / 8 * ((ρ - 3 / 2) ^ 2 + 7 / 4) by positivity]⟩
    gcongr

private theorem hCub_le_max {r0 r1 ρ : ℝ} (h0 : r0 ≤ ρ) (h1 : ρ ≤ r1) (hr1 : r1 ≤ 1) :
    hCub ρ ≤ max (hCub r0) (hCub r1) := by
  rcases eq_or_lt_of_le (h0.trans h1) with heq | hlt
  · exact (show ρ = r0 by linarith) ▸ le_max_left _ _
  · have hid : (r1 - r0) * hCub ρ - ((r1 - ρ) * hCub r0 + (ρ - r0) * hCub r1) =
        -(4 / (3 * π)) * (r1 - r0) * (ρ - r0) * (r1 - ρ) * (3 - (r0 + r1 + ρ)) := by
      unfold hCub; ring
    have hnn : 0 ≤ (4 / (3 * π)) * (r1 - r0) * (ρ - r0) * (r1 - ρ) * (3 - (r0 + r1 + ρ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (by linarith)) (by linarith)) (by linarith)
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hlt)
    linarith [mul_le_mul_of_nonneg_left (le_max_left (hCub r0) (hCub r1)) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (le_max_right (hCub r0) (hCub r1)) (sub_nonneg.mpr h0)]

theorem integral_abs_mul_abs_le_cubic_corr {w₁ w₂ : E} {r0 r1 : ℝ}
    (hr0 : 0 ≤ r0) (hr01 : r0 ≤ r1) (hr1 : r1 ≤ 1)
    (hKK : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2)
    (hlo : r0 ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ≤ ⟪w₁, w₂⟫ ^ 2)
    (hhi : ⟪w₁, w₂⟫ ^ 2 ≤ r1 ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2)) :
    ∫ x, |⟪w₁, x⟫| * |⟪w₂, x⟫| ∂stdGaussian E ≤
      √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) * max (hCub r0) (hCub r1) := by
  have hw1 : 0 < ‖w₁‖ := lt_of_le_of_ne (norm_nonneg _) fun h => by simp [← h] at hKK
  have hw2 : 0 < ‖w₂‖ := lt_of_le_of_ne (norm_nonneg _) fun h => by simp [← h] at hKK
  let sgn : ℝ := if 0 ≤ ⟪w₁, w₂⟫ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let e₁ := ‖w₁‖⁻¹ • w₁
  let e₂ := (sgn * ‖w₂‖⁻¹) • w₂
  have he1 : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hw1.ne']
  have he2 : ‖e₂‖ = 1 := by
    simp [e₂, norm_smul, hsgn_abs, inv_mul_cancel₀ hw2.ne']
  have hρ_eq : ⟪e₁, e₂⟫ = |⟪w₁, w₂⟫| / (‖w₁‖ * ‖w₂‖) := by
    dsimp only [e₁, e₂, sgn]
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with h
    · rw [abs_of_nonneg h]
      field_simp [hw1.ne', hw2.ne']
    · rw [abs_of_neg (not_le.mp h)]
      field_simp [hw1.ne', hw2.ne']
  have hρ0 : 0 ≤ ⟪e₁, e₂⟫ := hρ_eq ▸ by positivity
  have hρ_sq : ⟪e₁, e₂⟫ ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) = ⟪w₁, w₂⟫ ^ 2 := by
    rw [hρ_eq, div_pow, sq_abs, mul_pow]
    field_simp [hw1.ne', hw2.ne']
  have hr0_le : r0 ≤ ⟪e₁, e₂⟫ := by
    have hmul : r0 ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ≤ ⟪e₁, e₂⟫ ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by
      linarith only [hlo, hρ_sq]
    nlinarith only [le_of_mul_le_mul_right hmul hKK, hr0, hρ0]
  have hr1_ge : ⟪e₁, e₂⟫ ≤ r1 := by
    have hmul : ⟪e₁, e₂⟫ ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) ≤ r1 ^ 2 * (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by
      linarith only [hhi, hρ_sq]
    nlinarith only [le_of_mul_le_mul_right hmul hKK, hr0, hr01, hρ0]
  rw [show (fun x : E => |⟪w₁, x⟫| * |⟪w₂, x⟫|) =
      fun x => √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) * (|⟪e₁, x⟫| * |⟪e₂, x⟫|) from funext fun x => by
    simp only [e₁, e₂, real_inner_smul_left, abs_mul, hsgn_abs, one_mul, abs_inv,
      abs_of_pos hw1, abs_of_pos hw2, sqrt_mul (sq_nonneg _), sqrt_sq hw1.le, sqrt_sq hw2.le]
    field_simp [hw1.ne', hw2.ne'], integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((integral_abs_mul_abs_unit_le_hCub he1 he2 hρ0).trans (hCub_le_max hr0_le hr1_ge hr1))
    (sqrt_nonneg _)

private theorem integral_sq_indicator_abs_lt_le {w₁ w₂ : E} {k : ℝ} (hk : 0 ≤ k)
    (hdet : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) :
    ∫ x, ({x : E | |⟪w₂, x⟫| < k * |⟪w₁, x⟫|}).indicator
        (fun x => ⟪w₁, x⟫ ^ 2) x ∂stdGaussian E ≤
      4 * k * (‖w₁‖ ^ 2) ^ 2 / (π * √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2)) := by
  obtain ⟨hK00_pos, _, _, hw_perp_sq, hv2_ne, _⟩ := orthPerp_spec hdet
  set K00 := ‖w₁‖ ^ 2
  set α := ⟪w₁, w₂⟫ / K00
  let φ : ℝ × ℝ → ℝ := fun q => ({p : ℝ × ℝ | |p.2| < k * |p.1|}).indicator (fun p => p.1 ^ 2) q
  have hφm : Measurable φ :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 ^ 2).indicator
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hint_x : Integrable (fun x => φ (⟪w₁, x⟫, ⟪w₂, x⟫)) (stdGaussian E) :=
    ((integrable_sq_inner_stdGaussian w₁).indicator
      (measurableSet_lt (by fun_prop : Measurable fun x : E => |⟪w₂, x⟫|)
        (by fun_prop : Measurable fun x : E => k * |⟪w₁, x⟫|))).congr
      (ae_of_all _ fun x => by simp [φ, indicator_apply])
  obtain ⟨hψ_int, hexp⟩ := integral_inner_pair_eq_prod hdet hφm hint_x
  have hcast_eq : ∫ x, ({x : E | |⟪w₂, x⟫| < k * |⟪w₁, x⟫|}).indicator
        (fun x => ⟪w₁, x⟫ ^ 2) x ∂stdGaussian E =
      ∫ x, φ (⟪w₁, x⟫, ⟪w₂, x⟫) ∂stdGaussian E := by
    congr with x
  rw [hcast_eq, hexp]
  have hslice (z : ℝ) : ∫ w, φ (z, α * z + w) ∂gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2) ≤
      2 * k / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2) * |z| ^ 3 := by
    let Sz : Set ℝ := {w | |α * z + w| < k * |z|}
    have hSz_eq : Sz = Ioo (-α * z - k * |z|) (-α * z + k * |z|) := by
      ext w; simp only [Sz, mem_ofPred_eq, abs_lt, mem_Ioo]
      constructor <;> intro hw <;> constructor <;> linarith
    rw [show (fun w => φ (z, α * z + w)) = fun w => z ^ 2 * Sz.indicator (1 : ℝ → ℝ) w from
        funext fun w => by simp [φ, Sz, indicator_apply],
      integral_const_mul, integral_indicator_one (hSz_eq ▸ measurableSet_Ioo)]
    have hmeas_le : (gaussianReal 0 (‖orthPerp w₁ w₂‖₊ ^ 2)).real Sz ≤
        2 * k * |z| / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2) := by
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((gaussianReal_le_ofReal_mul_volume 0 hv2_ne Sz).trans ?_)
      rw [NNReal.coe_pow, coe_nnNorm, hSz_eq, Real.volume_Ioo,
        show -α * z + k * |z| - (-α * z - k * |z|) = 2 * k * |z| by ring,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    linarith only [mul_le_mul_of_nonneg_left hmeas_le (sq_nonneg z),
      show z ^ 2 * (2 * k * |z| / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2)) =
        2 * k / √(2 * π * ‖orthPerp w₁ w₂‖ ^ 2) * |z| ^ 3 by rw [← sq_abs z]; ring]
  have hmono := integral_mono hψ_int.integral_prod_left
    ((integrable_abs_cube_gaussianReal _).const_mul _) hslice
  rw [integral_const_mul, integral_abs_cube_gaussianReal, NNReal.coe_pow, coe_nnNorm,
    hw_perp_sq] at hmono
  refine hmono.trans_eq ?_
  have hcube : √K00 ^ 3 = K00 * √K00 := by
    rw [pow_succ, sq_sqrt hK00_pos.le]
  rw [sqrt_two_pi_mul_div hdet.le, sqrt_div zero_le_two, hcube]
  field_simp [(sqrt_pos.mpr hK00_pos).ne', (sqrt_pos.mpr hdet).ne', (sqrt_pos.mpr zero_lt_two).ne',
    (sqrt_pos.mpr pi_pos).ne', hK00_pos.ne', pi_pos.ne']
  ring_nf
  rw [sq_sqrt pi_pos.le, sq_sqrt hK00_pos.le]
  ring

private theorem measureReal_planar_proj_le_of_volume_le {p_x p_y : E}
    (hD : 0 < ‖p_x‖ ^ 2 * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {V : ℝ} (hV : 0 ≤ V)
    (hvol : volume S ≤ ENNReal.ofReal V) :
    (stdGaussian E).real {x | (⟪p_x, x⟫, ⟪p_y, x⟫) ∈ S} ≤
      V / (2 * π * √(‖p_x‖ ^ 2 * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2)) := by
  obtain ⟨hvx_pos, hv1_ne, horth, hp_perp_sq, hv2_ne, hpt_eq⟩ := orthPerp_spec hD
  set vx := ‖p_x‖ ^ 2
  set D := vx * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2
  let β := ⟪p_x, p_y⟫ / vx
  let S' : Set (ℝ × ℝ) := {q | (q.1, β * q.1 + q.2) ∈ S}
  have hS'_m : MeasurableSet S' := hS.preimage (by fun_prop)
  have hmap_eq : stdGaussian E {x | (⟪p_x, x⟫, ⟪p_y, x⟫) ∈ S} =
      ((gaussianReal 0 (‖p_x‖₊ ^ 2)).prod (gaussianReal 0 (‖orthPerp p_x p_y‖₊ ^ 2))) S' := by
    rw [← stdGaussian_map_inner_prod horth, Measure.map_apply (by fun_prop) hS'_m]
    congr 1; ext x; simp only [S', β, vx, mem_preimage, mem_ofPred_eq, hpt_eq x]
  rw [measureReal_def, hmap_eq, Measure.prod_apply hS'_m]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h1 : ∫⁻ z₁, gaussianReal 0 (‖orthPerp p_x p_y‖₊ ^ 2) (Prod.mk z₁ ⁻¹' S')
        ∂gaussianReal 0 (‖p_x‖₊ ^ 2) ≤
      ENNReal.ofReal (√(2 * π * (D / vx)))⁻¹ *
        ∫⁻ z₁, volume (Prod.mk z₁ ⁻¹' S) ∂gaussianReal 0 (‖p_x‖₊ ^ 2) := by
    rw [← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
    refine lintegral_mono fun z₁ => (gaussianReal_le_ofReal_mul_volume 0 hv2_ne _).trans ?_
    rw [NNReal.coe_pow, coe_nnNorm, hp_perp_sq]
    exact mul_le_mul_of_nonneg_left
      (by
        change volume ((fun h => β * z₁ + h) ⁻¹' (Prod.mk z₁ ⁻¹' S)) ≤ _
        exact (measure_preimage_add volume (β * z₁) (Prod.mk z₁ ⁻¹' S)).le)
      bot_le
  have h2 : ∫⁻ z₁, volume (Prod.mk z₁ ⁻¹' S) ∂gaussianReal 0 (‖p_x‖₊ ^ 2) ≤
      ENNReal.ofReal (√(2 * π * vx))⁻¹ * volume S := by
    rw [gaussianReal_of_var_ne_zero 0 hv1_ne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _)
        (measurable_measure_prodMk_left hS), Measure.volume_eq_prod, Measure.prod_apply hS,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
    refine lintegral_mono fun z₁ => mul_le_mul_of_nonneg_right ?_ bot_le
    have hvx_coe : ((‖p_x‖₊ ^ 2 : ℝ≥0) : ℝ) = vx := by rw [NNReal.coe_pow, coe_nnNorm]
    rw [gaussianPDF, ← hvx_coe]
    exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le 0 _ z₁)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left hvol bot_le)) bot_le)
  refine h3.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2pi_pos : 0 < 2 * π := by positivity
  rw [sqrt_mul h2pi_pos.le, sqrt_div hD.le, sqrt_mul h2pi_pos.le]
  field_simp [(sqrt_pos.mpr h2pi_pos).ne', (sqrt_pos.mpr hD).ne', (sqrt_pos.mpr hvx_pos).ne',
    pi_pos.ne']
  rw [sq_sqrt h2pi_pos.le]

private theorem indepFun_planar_residual {p_x p_y w_u w_v : E}
    (h1 : ⟪p_x, w_u⟫ = 0) (h2 : ⟪p_x, w_v⟫ = 0) (h3 : ⟪p_y, w_u⟫ = 0) (h4 : ⟪p_y, w_v⟫ = 0) :
    IndepFun (fun x => (⟪p_x, x⟫, ⟪p_y, x⟫)) (fun x => (⟪w_u, x⟫, ⟪w_v, x⟫)) (stdGaussian E) := by
  let u1 : Fin 2 → E := ![p_x, p_y]
  let u2 : Fin 2 → E := ![w_u, w_v]
  have hlaw : HasGaussianLaw (fun x => (fun i => ⟪u1 i, x⟫, fun j => ⟪u2 j, x⟫))
      (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map_fun
      ((ContinuousLinearMap.pi fun i => innerSL ℝ (u1 i)).prod
        (ContinuousLinearMap.pi fun j => innerSL ℝ (u2 j)))
  have hind : IndepFun (fun x i => ⟪u1 i, x⟫) (fun x j => ⟪u2 j, x⟫) (stdGaussian E) :=
    hlaw.indepFun_of_covariance_eval fun i j => by
      have hcov := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id
        (u1 i) (u2 j)
      rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at hcov
      rw [← hcov]
      fin_cases i <;> fin_cases j <;> simp [u1, u2, h1, h2, h3, h4]
  exact hind.comp (by fun_prop : Measurable fun f : Fin 2 → ℝ => (f 0, f 1))
    (by fun_prop : Measurable fun f : Fin 2 → ℝ => (f 0, f 1))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem orth_residuals_calc {p_x p_y d_x d_y : E} {vx vy rb o1 o2 tau : ℝ}
    (hpx : ‖p_x‖ ^ 2 = vx) (hpy : ‖p_y‖ ^ 2 = vy)
    (hdx : ‖d_x‖ ^ 2 = 1 - vx) (hdy : ‖d_y‖ ^ 2 = 1 - vy)
    (hpxy : ⟪p_x, p_y⟫ = rb) (hpd_xx : ⟪p_x, d_x⟫ = 0) (hpd_yy : ⟪p_y, d_y⟫ = 0)
    (hpd_xy : ⟪p_x, d_y⟫ = o2) (hpd_yx : ⟪p_y, d_x⟫ = o1) (hdd_xy : ⟪d_x, d_y⟫ = tau)
    (hD : 0 < vx * vy - rb ^ 2) :
    let D := vx * vy - rb ^ 2
    let b1 := o1 / D
    let b2 := o2 / D
    let w_u := d_x + (b1 * rb) • p_x - (b1 * vx) • p_y
    let w_v := d_y - (b2 * vy) • p_x + (b2 * rb) • p_y
    ⟪p_x, w_u⟫ = 0 ∧ ⟪p_x, w_v⟫ = 0 ∧ ⟪p_y, w_u⟫ = 0 ∧ ⟪p_y, w_v⟫ = 0 ∧
    ‖w_u‖ ^ 2 = 1 - vx - o1 ^ 2 * vx / D ∧
    ‖w_v‖ ^ 2 = 1 - vy - o2 ^ 2 * vy / D ∧
    ⟪w_u, w_v⟫ = tau + o1 * o2 * rb / D ∧
    ∀ x : E,
      (|⟪p_x, x⟫| < |⟪d_x, x⟫| ∧ |⟪p_y, x⟫| < |⟪d_y, x⟫| ↔
        (⟪p_x, x⟫, ⟪p_y, x⟫) ∈ planarRectSet b1 b2 rb vx vy ⟪w_u, x⟫ ⟪w_v, x⟫) := by
  intro D b1 b2 w_u w_v
  have ho1 : ⟪p_x, w_u⟫ = 0 := by
    simp only [w_u, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hpx, hpxy, hpd_xx]; ring
  have ho2 : ⟪p_x, w_v⟫ = 0 := by
    simp only [w_v, b2, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hpx, hpxy, hpd_xy]
    dsimp only [D]; field_simp [hD.ne']; ring
  have ho3 : ⟪p_y, w_u⟫ = 0 := by
    simp only [w_u, b1, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hpy, real_inner_comm p_x p_y, hpxy, hpd_yx]
    dsimp only [D]
    field_simp [hD.ne']
    ring
  have ho4 : ⟪p_y, w_v⟫ = 0 := by
    simp only [w_v, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hpy, real_inner_comm p_x p_y, hpxy, hpd_yy]
    ring
  have hperp {w d : E} (h1 : ⟪p_x, w⟫ = 0) (h2 : ⟪p_y, w⟫ = 0) (c1 c2 : ℝ) :
      ⟪w, d + c1 • p_x + c2 • p_y⟫ = ⟪w, d⟫ := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm p_x w,
      real_inner_comm p_y w, h1, h2]; ring
  have hwu_eq : w_u = d_x + (b1 * rb) • p_x + (-(b1 * vx)) • p_y := by
    simp only [w_u, sub_eq_add_neg, neg_smul]
  have hwv_eq : w_v = d_y + (-(b2 * vy)) • p_x + (b2 * rb) • p_y := by
    simp only [w_v, sub_eq_add_neg, neg_smul]
  have hnorm_res {w d : E} (h1 : ⟪p_x, w⟫ = 0) (h2 : ⟪p_y, w⟫ = 0) {c1 c2 : ℝ}
      (hw : w = d + c1 • p_x + c2 • p_y) :
      ‖w‖ ^ 2 = ‖d‖ ^ 2 + c1 * ⟪p_x, d⟫ + c2 * ⟪p_y, d⟫ := by
    rw [← real_inner_self_eq_norm_sq, (congrArg (⟪w, ·⟫) hw).trans (hperp h1 h2 c1 c2), hw,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  refine ⟨ho1, ho2, ho3, ho4,
    by rw [hnorm_res ho1 ho3 hwu_eq, hdx, hpd_xx, hpd_yx]; dsimp only [b1]; ring,
    by rw [hnorm_res ho2 ho4 hwv_eq, hdy, hpd_xy, hpd_yy]; dsimp only [b2]; ring,
    by rw [(congrArg (⟪w_u, ·⟫) hwv_eq).trans (hperp ho1 ho3 _ _)]
       simp only [w_u, b1, inner_sub_left, inner_add_left, real_inner_smul_left, hdd_xy, hpd_xy,
         hpd_yy]; ring,
    fun x => by
      simp only [planarRectSet, mem_ofPred_eq, w_u, w_v, inner_add_left, inner_sub_left,
        real_inner_smul_left]
      ring_nf⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Orthogonal regression residuals `(w_u, w_v)` for `u : Fin 4 → E` when `D > 0`. -/
theorem pair_orth_residuals {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (hD : 0 < (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) :
    let vx := (1 + pairSab u) / 2
    let vy := (1 + pairScd u) / 2
    let rb := pairRb u
    let D := vx * vy - rb ^ 2
    let b1 := pairO1 u / D
    let b2 := pairO2 u / D
    let p_x := (1 / 2 : ℝ) • (u 0 + u 1)
    let p_y := (1 / 2 : ℝ) • (u 2 + u 3)
    let d_x := (1 / 2 : ℝ) • (u 0 - u 1)
    let d_y := (1 / 2 : ℝ) • (u 2 - u 3)
    let w_u := d_x + (b1 * rb) • p_x - (b1 * vx) • p_y
    let w_v := d_y - (b2 * vy) • p_x + (b2 * rb) • p_y
    ‖p_x‖ ^ 2 = vx ∧ ‖p_y‖ ^ 2 = vy ∧ ⟪p_x, p_y⟫ = rb ∧
    ⟪p_x, w_u⟫ = 0 ∧ ⟪p_x, w_v⟫ = 0 ∧ ⟪p_y, w_u⟫ = 0 ∧ ⟪p_y, w_v⟫ = 0 ∧
    ‖w_u‖ ^ 2 = (1 - pairSab u) / 2 - pairO1 u ^ 2 * vx / D ∧
    ‖w_v‖ ^ 2 = (1 - pairScd u) / 2 - pairO2 u ^ 2 * vy / D ∧
    ⟪w_u, w_v⟫ = pairTau u + pairO1 u * pairO2 u * rb / D ∧
    ∀ x : E,
      (|⟪p_x, x⟫| < |⟪d_x, x⟫| ∧ |⟪p_y, x⟫| < |⟪d_y, x⟫| ↔
        (⟪p_x, x⟫, ⟪p_y, x⟫) ∈ planarRectSet b1 b2 rb vx vy ⟪w_u, x⟫ ⟪w_v, x⟫) := by
  intro vx vy rb D b1 b2 p_x p_y d_x d_y w_u w_v
  obtain ⟨hpx, hdx, hpd_xx⟩ := half_add_sub_unit_spec (hu 0) (hu 1)
  obtain ⟨hpy, hdy, hpd_yy⟩ := half_add_sub_unit_spec (hu 2) (hu 3)
  have hpxy : ⟪p_x, p_y⟫ = rb := by
    simp only [p_x, p_y, rb, pairRb, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right]; ring
  have hpd_xy : ⟪p_x, d_y⟫ = pairO2 u := by
    simp only [p_x, d_y, pairO2, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_right]; ring
  have hpd_yx : ⟪p_y, d_x⟫ = pairO1 u := by
    simp only [p_y, d_x, pairO1, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_right, real_inner_comm (u 2), real_inner_comm (u 3)]; ring
  have hdd_xy : ⟪d_x, d_y⟫ = pairTau u := by
    simp only [d_x, d_y, pairTau, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right]; ring
  obtain ⟨ho1, ho2, ho3, ho4, hwu_sq, hwv_sq, hwuv, hiff⟩ :=
    orth_residuals_calc (vx := vx) (vy := vy) hpx hpy
      (hdx.trans (by dsimp only [vx, pairSab]; ring))
      (hdy.trans (by dsimp only [vy, pairScd]; ring))
      hpxy hpd_xx hpd_yy hpd_xy hpd_yx hdd_xy hD
  exact ⟨hpx, hpy, hpxy, ho1, ho2, ho3, ho4, hwu_sq.trans (by dsimp only [vx]; ring),
    hwv_sq.trans (by dsimp only [vy]; ring), hwuv, hiff⟩

private theorem measureReal_planarRect_cond_le {p_x p_y w_u w_v : E} {b1 b2 rb vx vy : ℝ}
    (h1 : ⟪p_x, w_u⟫ = 0) (h2 : ⟪p_x, w_v⟫ = 0) (h3 : ⟪p_y, w_u⟫ = 0) (h4 : ⟪p_y, w_v⟫ = 0)
    (hD : 0 < ‖p_x‖ ^ 2 * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2)
    {g : ℝ × ℝ → ℝ} (hg_int : Integrable (fun x => g (⟪w_u, x⟫, ⟪w_v, x⟫)) (stdGaussian E))
    (hg_nn : ∀ q, 0 ≤ g q)
    (hvol : ∀ ξ η, volume (planarRectSet b1 b2 rb vx vy ξ η) ≤ ENNReal.ofReal (g (ξ, η))) :
    (stdGaussian E).real {x | (⟪p_x, x⟫, ⟪p_y, x⟫) ∈
        planarRectSet b1 b2 rb vx vy ⟪w_u, x⟫ ⟪w_v, x⟫} ≤
      (∫ x, g (⟪w_u, x⟫, ⟪w_v, x⟫) ∂stdGaussian E) /
        (2 * π * √(‖p_x‖ ^ 2 * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2)) := by
  set μ := stdGaussian E
  let X : E → ℝ × ℝ := fun x => (⟪p_x, x⟫, ⟪p_y, x⟫)
  let Y : E → ℝ × ℝ := fun x => (⟪w_u, x⟫, ⟪w_v, x⟫)
  let Q : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.2 ∈ planarRectSet b1 b2 rb vx vy q.1.1 q.1.2}
  have hXm : Measurable X := by fun_prop
  have hYm : Measurable Y := by fun_prop
  have hQm : MeasurableSet Q :=
    (measurableSet_planarRectSet_quad b1 b2 rb vx vy).preimage measurable_swap
  have hslice_m : Measurable fun r : ℝ × ℝ => (μ.map X).real (Prod.mk r ⁻¹' Q) :=
    measurable_prod_slice (μ.map X) hQm
  rw [show μ.real {x | X x ∈ planarRectSet b1 b2 rb vx vy (Y x).1 (Y x).2} =
      ((μ.map Y).prod (μ.map X)).real Q by
    rw [measureReal_def, measureReal_def,
      ← (indepFun_planar_residual h1 h2 h3 h4).symm.map_prod_eq_prod_map_map
        hYm.aemeasurable hXm.aemeasurable, Measure.map_apply (hYm.prodMk hXm) hQm]; rfl,
    real_prod_eq_integral (μ.map Y) (μ.map X) hQm,
    integral_map hYm.aemeasurable hslice_m.aestronglyMeasurable, ← integral_div]
  refine integral_mono (Integrable.mono' (integrable_const (1 : ℝ))
      (hslice_m.comp hYm).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ))
    (hg_int.div_const _) fun x => ?_
  have hm_fib := measurableSet_planarRectSet b1 b2 rb vx vy (Y x).1 (Y x).2
  have hfib_eq : (μ.map X).real (Prod.mk (Y x) ⁻¹' Q) =
      μ.real {z | X z ∈ planarRectSet b1 b2 rb vx vy (Y x).1 (Y x).2} := by
    change ((μ.map X) (planarRectSet b1 b2 rb vx vy (Y x).1 (Y x).2)).toReal = _
    rw [Measure.map_apply hXm hm_fib, measureReal_def]
    rfl
  rw [hfib_eq]
  exact measureReal_planar_proj_le_of_volume_le hD hm_fib (hg_nn (Y x)) (hvol (Y x).1 (Y x).2)

private structure PlanarPairParams (u : Fin 4 → E) : Prop where
  hu : ∀ i, ‖u i‖ = 1
  ho1 : 0 ≤ pairO1 u
  ho2 : 0 ≤ pairO2 u
  hrb : 0 < pairRb u
  hD : 0 < (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2
  hx1 : pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u < 1
  hx2 : pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u < 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem PlanarPairParams.derived {u : Fin 4 → E} (p : PlanarPairParams u) :
    let vx := (1 + pairSab u) / 2
    let vy := (1 + pairScd u) / 2
    let rb := pairRb u
    let D := vx * vy - rb ^ 2
    let u1 := pairO1 u / D
    let u2 := pairO2 u / D
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    0 ≤ vx ∧ 0 ≤ vy ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ |u1| = u1 ∧ |u2| = u2 ∧
    0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 < 1 - x1 ∧ 0 < 1 - x2 ∧ |x1| < 1 ∧ |x2| < 1 ∧ 0 ≤ P := by
  intro vx vy rb D u1 u2 x1 x2 P
  obtain ⟨hpx, hpy, -⟩ := pair_orth_residuals p.hu p.hD
  have hvx : 0 ≤ vx := (sq_nonneg _).trans_eq hpx
  have hvy : 0 ≤ vy := (sq_nonneg _).trans_eq hpy
  have hu1 : 0 ≤ u1 := div_nonneg p.ho1 p.hD.le
  have hu2 : 0 ≤ u2 := div_nonneg p.ho2 p.hD.le
  have hx1_nn : 0 ≤ x1 := mul_nonneg hu1 p.hrb.le
  have hx2_nn : 0 ≤ x2 := mul_nonneg hu2 p.hrb.le
  exact ⟨hvx, hvy, hu1, hu2, abs_of_nonneg hu1, abs_of_nonneg hu2, hx1_nn, hx2_nn,
    sub_pos.mpr p.hx1, sub_pos.mpr p.hx2,
    abs_lt.mpr ⟨by linarith, p.hx1⟩, abs_lt.mpr ⟨by linarith, p.hx2⟩, by positivity⟩

private theorem integral_planar_quad_majorant_le {w_u w_v : E} {a b c C_ex : ℝ} (hc : 0 ≤ c)
    (hcorr : ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤ C_ex * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)) :
    Integrable (fun x : E => a * ⟪w_u, x⟫ ^ 2 + b * ⟪w_v, x⟫ ^ 2 +
      c * (|⟪w_u, x⟫| * |⟪w_v, x⟫|)) (stdGaussian E) ∧
    ∫ x, (a * ⟪w_u, x⟫ ^ 2 + b * ⟪w_v, x⟫ ^ 2 +
      c * (|⟪w_u, x⟫| * |⟪w_v, x⟫|)) ∂stdGaussian E ≤
      a * ‖w_u‖ ^ 2 + b * ‖w_v‖ ^ 2 + c * (C_ex * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)) := by
  have hm1 := integrable_sq_inner_stdGaussian w_u
  have hm2 := integrable_sq_inner_stdGaussian w_v
  have hm12 : Integrable (fun x : E => a * ⟪w_u, x⟫ ^ 2 + b * ⟪w_v, x⟫ ^ 2) (stdGaussian E) :=
    (hm1.const_mul a).add (hm2.const_mul b)
  have hmc := (integrable_abs_mul_abs_inner w_u w_v).const_mul c
  refine ⟨hm12.add hmc, ?_⟩
  rw [integral_add hm12 hmc, integral_add (hm1.const_mul a) (hm2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_inner_stdGaussian, integral_sq_inner_stdGaussian]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcorr hc)

private theorem integral_planar_tail_le {w₁ w₂ : E} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hdet : 0 < ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2) :
    Integrable (fun x : E => if |⟪w₂, x⟫| < k * |⟪w₁, x⟫| then t * ⟪w₁, x⟫ ^ 2 else 0)
      (stdGaussian E) ∧
    ∫ x, (if |⟪w₂, x⟫| < k * |⟪w₁, x⟫| then t * ⟪w₁, x⟫ ^ 2 else 0) ∂stdGaussian E ≤
      t * (4 * k * ‖w₁‖ ^ 2 / (π * √(‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - ⟪w₁, w₂⟫ ^ 2))) * ‖w₁‖ ^ 2 := by
  have hfun : (fun x : E => if |⟪w₂, x⟫| < k * |⟪w₁, x⟫| then t * ⟪w₁, x⟫ ^ 2 else 0) =
      fun x => t * ({x : E | |⟪w₂, x⟫| < k * |⟪w₁, x⟫|}).indicator (fun x => ⟪w₁, x⟫ ^ 2) x :=
    funext fun x => by
      by_cases hx : |⟪w₂, x⟫| < k * |⟪w₁, x⟫| <;>
        simp only [mem_ofPred_eq, hx, ↓reduceIte, not_false_eq_true, indicator_of_mem,
          indicator_of_notMem, mul_zero]
  have hind : Integrable (fun x : E => ({x : E | |⟪w₂, x⟫| < k * |⟪w₁, x⟫|}).indicator
      (fun x => ⟪w₁, x⟫ ^ 2) x) (stdGaussian E) :=
    (integrable_sq_inner_stdGaussian w₁).indicator (measurableSet_lt (by fun_prop) (by fun_prop))
  rw [hfun, integral_const_mul]
  refine ⟨hind.const_mul t,
    (mul_le_mul_of_nonneg_left (integral_sq_indicator_abs_lt_le hk hdet) ht).trans_eq ?_⟩
  ring

private theorem pairCost_zero_le_of_planarRect_bound {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (hD : 0 < (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)
    (g : ℝ × ℝ → ℝ) {B : ℝ}
    (hg_nn : ∀ q, 0 ≤ g q)
    (hg_vol : 0 ≤ (1 + pairSab u) / 2 → 0 ≤ (1 + pairScd u) / 2 → ∀ ξ η,
      volume (planarRectSet
        (pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2))
        (pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2))
        (pairRb u) ((1 + pairSab u) / 2) ((1 + pairScd u) / 2) ξ η) ≤ ENNReal.ofReal (g (ξ, η)))
    (hg_int : ∀ w_u w_v : E,
      ‖w_u‖ ^ 2 = (1 - pairSab u) / 2 - pairO1 u ^ 2 * ((1 + pairSab u) / 2) /
        ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ‖w_v‖ ^ 2 = (1 - pairScd u) / 2 - pairO2 u ^ 2 * ((1 + pairScd u) / 2) /
        ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ⟪w_u, w_v⟫ = pairTau u + pairO1 u * pairO2 u * pairRb u /
        ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      Integrable (fun x => g (⟪w_u, x⟫, ⟪w_v, x⟫)) (stdGaussian E) ∧
        ∫ x, g (⟪w_u, x⟫, ⟪w_v, x⟫) ∂stdGaussian E ≤ B) :
    let D := (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2
    pairCost u 0 ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) +
      B / (4 * π * √D) := by
  intro D
  set vx := (1 + pairSab u) / 2
  set vy := (1 + pairScd u) / 2
  set rb := pairRb u
  set u1 := pairO1 u / D
  set u2 := pairO2 u / D
  obtain ⟨hpx, hpy, hpxy, ho_1, ho_2, ho_3, ho_4, hwu_sq, hwv_sq, hwuv, hiff⟩ :=
    pair_orth_residuals hu hD
  set p_x := (1 / 2 : ℝ) • (u 0 + u 1)
  set p_y := (1 / 2 : ℝ) • (u 2 + u 3)
  set d_x := (1 / 2 : ℝ) • (u 0 - u 1)
  set d_y := (1 / 2 : ℝ) • (u 2 - u 3)
  set w_u := d_x + (u1 * rb) • p_x - (u1 * vx) • p_y
  set w_v := d_y - (u2 * vy) • p_x + (u2 * rb) • p_y
  obtain ⟨hg_i, hg_eval⟩ := hg_int w_u w_v hwu_sq hwv_sq hwuv
  have hD_p : 0 < ‖p_x‖ ^ 2 * ‖p_y‖ ^ 2 - ⟪p_x, p_y⟫ ^ 2 := by rwa [hpx, hpy, hpxy]
  have hcond := measureReal_planarRect_cond_le (b1 := u1) (b2 := u2) (rb := rb) (vx := vx)
    (vy := vy) ho_1 ho_2 ho_3 ho_4 hD_p hg_i hg_nn
    (hg_vol ((sq_nonneg ‖p_x‖).trans_eq hpx) ((sq_nonneg ‖p_y‖).trans_eq hpy))
  have hset_eq : {x : E | |⟪p_x, x⟫| < |⟪d_x, x⟫| ∧ |⟪p_y, x⟫| < |⟪d_y, x⟫|} =
      {x : E | (⟪p_x, x⟫, ⟪p_y, x⟫) ∈ planarRectSet u1 u2 rb vx vy ⟪w_u, x⟫ ⟪w_v, x⟫} := by
    ext x; exact hiff x
  rw [pairCost_zero_eq_ch_add_half_rect hu, hset_eq]
  rw [hpx, hpy, hpxy] at hcond
  have hpiD : 0 < 2 * π * √D := by have := pi_pos; have := sqrt_pos.mpr hD; positivity
  have hstep := hcond.trans (div_le_div_of_nonneg_right hg_eval hpiD.le)
  have hhalf : 1 / 2 * (B / (2 * π * √D)) = B / (4 * π * √D) := by ring
  linarith

theorem pairCost_zero_le_planar_out {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (ho1 : 0 ≤ pairO1 u) (ho2 : 0 ≤ pairO2 u) (hrb : 0 < pairRb u)
    {C_ex : ℝ} (_hC_ex : 0 ≤ C_ex)
    (hD : 0 < (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)
    (hx1 : pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
      pairRb u < 1)
    (hx2 : pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
      pairRb u < 1)
    (hvxy : (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) ≤ 2 * pairRb u ^ 2)
    (hdetM : 0 <
      (1 - pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u) *
      (1 - pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u) -
      pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
        (pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)) *
        ((1 + pairSab u) / 2) * ((1 + pairScd u) / 2))
    (hcorr : ∀ w_u w_v : E,
      ‖w_u‖ ^ 2 = (1 - pairSab u) / 2 - pairO1 u ^ 2 * ((1 + pairSab u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ‖w_v‖ ^ 2 = (1 - pairScd u) / 2 - pairO2 u ^ 2 * ((1 + pairScd u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ⟪w_u, w_v⟫ = pairTau u + pairO1 u * pairO2 u * pairRb u /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤ C_ex * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)) :
    let vx := (1 + pairSab u) / 2
    let vy := (1 + pairScd u) / 2
    let rb := pairRb u
    let D := vx * vy - rb ^ 2
    let u1 := pairO1 u / D
    let u2 := pairO2 u / D
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    let K00 := (1 - pairSab u) / 2 - pairO1 u ^ 2 * vx / D
    let K11 := (1 - pairScd u) / 2 - pairO2 u ^ 2 * vy / D
    pairCost u 0 ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) +
      (pairCxMax u2 vy x1 x2 detM * K00 + pairCxMax u1 vx x2 x1 detM * K11 +
        pairCAB x1 x2 P detM * (C_ex * √(K00 * K11))) / (4 * π * √D) := by
  intro vx vy rb D u1 u2 x1 x2 P detM K00 K11
  obtain ⟨hvx_nn, hvy_nn, hu1_nn, hu2_nn, habs_u1, habs_u2, hx1_nn, hx2_nn,
    h1mx1, h1mx2, hx1_abs, hx2_abs, hP_nn⟩ :=
    PlanarPairParams.derived ⟨hu, ho1, ho2, hrb, hD, hx1, hx2⟩
  have hcx_nn := pairCxMax_nonneg hu2_nn hvy_nn hx2_abs hx1_abs.ne hdetM.ne'
  have hce_nn := pairCxMax_nonneg hu1_nn hvx_nn hx1_abs hx2_abs.ne hdetM.ne'
  have hcAB_nn : 0 ≤ pairCAB x1 x2 P detM := by
    have : 0 < 1 - x1 ^ 2 := by nlinarith only [hx1_nn, h1mx1]
    have : 0 < 1 - x2 ^ 2 := by nlinarith only [hx2_nn, h1mx2]
    unfold pairCAB
    positivity
  let g : ℝ × ℝ → ℝ := fun q =>
    pairCxMax u2 vy x1 x2 detM * q.1 ^ 2 + pairCxMax u1 vx x2 x1 detM * q.2 ^ 2 +
      pairCAB x1 x2 P detM * (|q.1| * |q.2|)
  refine pairCost_zero_le_of_planarRect_bound hu hD g (fun _ => by dsimp only [g]; positivity)
    (fun hvx hvy ξ η => by
      have h := volume_planarRectSet_le_out hrb hvx hvy
        (by rwa [habs_u1]) (by rwa [habs_u2]) hvxy (by rwa [habs_u1, habs_u2]) ξ η
      simpa only [habs_u1, habs_u2, g, vx, vy, rb, D, u1, u2, x1, x2, P, detM] using h)
    fun w_u w_v hwu_sq hwv_sq hwuv => ?_
  obtain ⟨hi, hle⟩ := integral_planar_quad_majorant_le (a := pairCxMax u2 vy x1 x2 detM)
    (b := pairCxMax u1 vx x2 x1 detM) hcAB_nn (hcorr w_u w_v hwu_sq hwv_sq hwuv)
  exact ⟨hi, by rwa [hwu_sq, hwv_sq] at hle⟩

theorem pairCost_zero_le_planar_in {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1)
    (ho1 : 0 ≤ pairO1 u) (ho2 : 0 ≤ pairO2 u) (hrb : 0 < pairRb u)
    {C_ex : ℝ} (_hC_ex : 0 ≤ C_ex)
    (hD : 0 < (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)
    (hx1 : pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
      pairRb u < 1)
    (hx2 : pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
      pairRb u < 1)
    (hvxy : (1 + pairSab u) / 2 * ((1 + pairScd u) / 2) ≤ 2 * pairRb u ^ 2)
    (hdetM2 : 0 <
      (1 - pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u) *
      (1 - pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) * pairRb u) -
      2 * (pairO1 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) *
        (pairO2 u / ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)) *
        ((1 + pairSab u) / 2) * ((1 + pairScd u) / 2)))
    (hdetK : 0 <
      ((1 - pairSab u) / 2 - pairO1 u ^ 2 * ((1 + pairSab u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)) *
        ((1 - pairScd u) / 2 - pairO2 u ^ 2 * ((1 + pairScd u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)) -
      (pairTau u + pairO1 u * pairO2 u * pairRb u /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2)) ^ 2)
    (hcorr : ∀ w_u w_v : E,
      ‖w_u‖ ^ 2 = (1 - pairSab u) / 2 - pairO1 u ^ 2 * ((1 + pairSab u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ‖w_v‖ ^ 2 = (1 - pairScd u) / 2 - pairO2 u ^ 2 * ((1 + pairScd u) / 2) /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ⟪w_u, w_v⟫ = pairTau u + pairO1 u * pairO2 u * pairRb u /
          ((1 + pairSab u) / 2 * ((1 + pairScd u) / 2) - pairRb u ^ 2) →
      ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤ C_ex * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)) :
    let vx := (1 + pairSab u) / 2
    let vy := (1 + pairScd u) / 2
    let rb := pairRb u
    let D := vx * vy - rb ^ 2
    let u1 := pairO1 u / D
    let u2 := pairO2 u / D
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    let detM2 := (1 - x1) * (1 - x2) - 2 * P
    let k2 := u2 * vy * (1 - x2) / detM2
    let k1 := u1 * vx * (1 - x1) / detM2
    let cxe := pairCxe u1 u2 rb D
    let cxm := pairCxMax u2 vy x1 x2 detM
    let cem := pairCxMax u1 vx x2 x1 detM
    let cAB := pairCAB x1 x2 P detM
    let tail_cx := cxm + max 0 (cAB - cxe) * k2 + cem * k2 ^ 2
    let tail_ce := cem + max 0 (cAB - cxe) * k1 + cxm * k1 ^ 2
    let K00 := (1 - pairSab u) / 2 - pairO1 u ^ 2 * vx / D
    let K11 := (1 - pairScd u) / 2 - pairO2 u ^ 2 * vy / D
    let K01 := pairTau u + pairO1 u * pairO2 u * rb / D
    let detK := K00 * K11 - K01 ^ 2
    pairCost u 0 ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) +
      ((pairAbsCx2 u1 u2 rb vy D + tail_cx * (4 * k2 * K00 / (π * √detK))) * K00 +
        (pairAbsCe2 u1 u2 rb vx D + tail_ce * (4 * k1 * K11 / (π * √detK))) * K11 +
        cxe * (C_ex * √(K00 * K11))) / (4 * π * √D) := by
  intro vx vy rb D u1 u2 x1 x2 P detM detM2 k2 k1 cxe cxm cem cAB tail_cx tail_ce K00 K11 K01 detK
  obtain ⟨hvx_nn, hvy_nn, hu1_nn, hu2_nn, habs_u1, habs_u2, hx1_nn, _,
    h1mx1, h1mx2, hx1_abs, hx2_abs, hP_nn⟩ :=
    PlanarPairParams.derived ⟨hu, ho1, ho2, hrb, hD, hx1, hx2⟩
  have hdetM2' : 0 < detM2 := hdetM2
  have hdetM : 0 < detM := by
    dsimp only [detM, detM2] at hdetM2' ⊢
    linarith only [hdetM2', show 0 ≤ P from hP_nn]
  have hk2_nn : 0 ≤ k2 := div_nonneg (mul_nonneg (mul_nonneg hu2_nn hvy_nn) h1mx2.le) hdetM2'.le
  have hk1_nn : 0 ≤ k1 := div_nonneg (mul_nonneg (mul_nonneg hu1_nn hvx_nn) h1mx1.le) hdetM2'.le
  have hcxm_nn : 0 ≤ cxm := pairCxMax_nonneg hu2_nn hvy_nn hx2_abs hx1_abs.ne hdetM.ne'
  have hcem_nn : 0 ≤ cem := pairCxMax_nonneg hu1_nn hvx_nn hx1_abs hx2_abs.ne hdetM.ne'
  have htcx_nn : 0 ≤ tail_cx :=
    add_nonneg (add_nonneg hcxm_nn (mul_nonneg (le_max_left _ _) hk2_nn)) (by positivity)
  have htce_nn : 0 ≤ tail_ce :=
    add_nonneg (add_nonneg hcem_nn (mul_nonneg (le_max_left _ _) hk1_nn)) (by positivity)
  obtain ⟨hQp_pos, hQm_pos⟩ := pairQp_pairQm_pos (b2 := u2) hrb.le hvx_nn hvy_nn
    (by rwa [habs_u1]) (by rwa [habs_u1, habs_u2])
  have hcxe_nn : 0 ≤ cxe := by
    dsimp only [cxe, pairCxe]
    have : 0 ≤ 2 * (1 + x1) := by linarith only [hx1_nn]
    have : 0 ≤ 2 * (1 - x1) := by linarith only [h1mx1]
    positivity
  let acx := pairAbsCx2 u1 u2 rb vy D
  let ace := pairAbsCe2 u1 u2 rb vx D
  have hacx_nn : 0 ≤ acx := by
    dsimp only [acx, pairAbsCx2]
    positivity
  have hace_nn : 0 ≤ ace := by
    dsimp only [ace, pairAbsCe2]
    positivity
  let g : ℝ × ℝ → ℝ := fun q =>
    acx * q.1 ^ 2 + ace * q.2 ^ 2 + cxe * (|q.1| * |q.2|) +
      (if |q.2| < k2 * |q.1| then tail_cx * q.1 ^ 2 else 0) +
      (if |q.1| < k1 * |q.2| then tail_ce * q.2 ^ 2 else 0)
  refine pairCost_zero_le_of_planarRect_bound hu hD g
    (fun q => by
      dsimp only [g]
      split_ifs <;> positivity)
    (fun _ _ ξ η => by
      have h := volume_planarRectSet_le_in hrb hvx_nn hvy_nn
        (by rwa [habs_u1]) (by rwa [habs_u2]) hvxy (by rwa [habs_u1, habs_u2]) ξ η
      simpa only [habs_u1, habs_u2, g, acx, ace, vx, vy, rb, D, u1, u2, x1, x2, P, detM, detM2,
        k1, k2, cxe, cxm, cem, cAB, tail_cx, tail_ce] using h)
    fun w_u w_v hwu_sq hwv_sq hwuv => ?_
  have hdetK_uv : 0 < ‖w_u‖ ^ 2 * ‖w_v‖ ^ 2 - ⟪w_u, w_v⟫ ^ 2 := by rwa [hwu_sq, hwv_sq, hwuv]
  obtain ⟨hi0, hb0⟩ := integral_planar_quad_majorant_le (a := acx) (b := ace) hcxe_nn
    (hcorr w_u w_v hwu_sq hwv_sq hwuv)
  obtain ⟨hi1, hb1⟩ := integral_planar_tail_le htcx_nn hk2_nn hdetK_uv
  obtain ⟨hi2, hb2⟩ := integral_planar_tail_le htce_nn hk1_nn
    (by rwa [mul_comm (‖w_v‖ ^ 2), real_inner_comm])
  refine ⟨(hi0.add hi1).add hi2, ?_⟩
  have hadd1 := integral_add (hi0.add hi1) hi2
  have hadd0 := integral_add hi0 hi1
  simp only [Pi.add_apply] at hadd1 hadd0
  dsimp only [g]
  rw [hadd1, hadd0]
  rw [mul_comm (‖w_v‖ ^ 2), real_inner_comm] at hb2
  refine (add_le_add (add_le_add hb0 hb1) hb2).trans_eq ?_
  rw [hwu_sq, hwv_sq, hwuv]
  dsimp only [acx, ace, K00, K11, K01, detK, vx, vy, rb, D]
  ring

end PlanarAndMoments

/-! ### Part 5: Elementary real algebraic helpers for `chkPlanar` and `clampBox` -/

theorem inv_sqrt_le_secant {D D_lo slo shi c_inv : ℝ}
    (hslo : 0 < slo) (hD_lo : slo ^ 2 ≤ D_lo) (hle : D_lo ≤ D) (hshi : √D ≤ shi)
    (hc_nn : 0 ≤ c_inv) (hc_le : c_inv ≤ 1 / (slo * shi * (slo + shi))) :
    1 / √D ≤ 1 / slo - c_inv * (D - D_lo) := by
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hslo) (hD_lo.trans hle)
  have hsD : 0 < √D := sqrt_pos.mpr hD_pos
  have hshi_pos : 0 < shi := hsD.trans_le hshi
  have hslo_le_sD : slo ≤ √D := by simpa [sqrt_sq hslo.le] using sqrt_le_sqrt (hD_lo.trans hle)
  have hden_le : √D * slo * (√D + slo) ≤ slo * shi * (slo + shi) :=
    mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  have hcinv2 : c_inv ≤ 1 / (√D * slo * (√D + slo)) :=
    hc_le.trans (one_div_le_one_div_of_le (by positivity) hden_le)
  have hmul : c_inv * (D - D_lo) ≤ (D - slo ^ 2) / (√D * slo * (√D + slo)) :=
    (mul_le_mul_of_nonneg_left (by linarith) hc_nn).trans
      ((mul_le_mul_of_nonneg_right hcinv2 (by linarith)).trans_eq (one_div_mul_eq_div _ _))
  have hid : 1 / slo - 1 / √D = (D - slo ^ 2) / (√D * slo * (√D + slo)) := by
    field_simp [hslo.ne', hsD.ne', (by positivity : √D + slo ≠ 0)]
    nlinarith only [sq_sqrt hD_pos.le]
  linarith only [hmul, hid]

theorem inv_D_sqrt_ge_tangent {D sm inv2sm5 : ℝ}
    (hD : 0 < D) (hsm : 0 < sm) (h35 : 3 * D ≤ 5 * sm ^ 2)
    (_hinv_nn : 0 ≤ inv2sm5) (hinv_le : inv2sm5 ≤ 1 / (2 * sm ^ 5)) :
    inv2sm5 * (5 * sm ^ 2 - 3 * D) ≤ 1 / (D * √D) := by
  set t := √D
  have ht : 0 < t := sqrt_pos.mpr hD
  have hpoly : 0 ≤ 3 * t ^ 5 - 5 * t ^ 3 * sm ^ 2 + 2 * sm ^ 5 := by
    rw [show 3 * t ^ 5 - 5 * t ^ 3 * sm ^ 2 + 2 * sm ^ 5 =
      (t - sm) ^ 2 * (3 * t ^ 3 + 6 * t ^ 2 * sm + 4 * t * sm ^ 2 + 2 * sm ^ 3) by ring]
    positivity
  have hdiv : (5 * sm ^ 2 - 3 * D) / (2 * sm ^ 5) ≤ 1 / (D * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hrew : (5 * sm ^ 2 - 3 * D) * (D * t) = 5 * t ^ 3 * sm ^ 2 - 3 * t ^ 5 := by
      rw [← sq_sqrt hD.le]; ring
    linarith
  exact ((mul_le_mul_of_nonneg_right hinv_le (by linarith)).trans_eq
    (one_div_mul_eq_div _ _)).trans hdiv

private theorem schurPairIneq_linear_rhs_aux
    {c2 sab scd rbar tau0 A1 A2 D1 M11 M12 M21 M22 X2 σ rhs : ℝ}
    (h : (A2 * (A1 * D1 - M11 ^ 2) - A1 * M21 ^ 2) * X2 ≤ (A2 * M11 * M12 + A1 * M21 * M22) ^ 2)
    (ha1 : 0 ≤ A1) (ha2 : 0 < A2) (hx2 : 0 < X2)
    (hden : 0 < c2 - (sab + scd) / 2 + M11)
    (hrhs : (((sab - scd) / 2) ^ 2 + A1 * M21 ^ 2 / A2 +
        (A2 * |M11| * |M12| + A1 * |M21| * |M22|) ^ 2 / (A2 * X2)) /
      (c2 - (sab + scd) / 2 + M11) ≤ rhs)
    (hA1 : A1 = c2 - sab) (hD1 : D1 = c2 - scd)
    (hM11 : M11 = 2 * (3 / 14 * rbar + σ * (8 / 35) * tau0)) :
    0 ≤ (sab + scd) / 2 + 3 / 7 * rbar + σ * (16 / 35) * tau0 - c2 + rhs := by
  have hy_sq : (A2 * M11 * M12 + A1 * M21 * M22) ^ 2 ≤
      (A2 * |M11| * |M12| + A1 * |M21| * |M22|) ^ 2 := by
    refine (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans_eq ?_) 2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha2, abs_of_nonneg ha1]
  have ha2x2 : 0 < A2 * X2 := mul_pos ha2 hx2
  have h2 : A1 * D1 - M11 ^ 2 ≤
      A1 * M21 ^ 2 / A2 + (A2 * |M11| * |M12| + A1 * |M21| * |M22|) ^ 2 / (A2 * X2) := by
    rw [div_add_div _ _ ha2.ne' ha2x2.ne', le_div_iff₀ (mul_pos ha2 ha2x2),
      show (A1 * D1 - M11 ^ 2) * (A2 * (A2 * X2)) =
        A1 * M21 ^ 2 * (A2 * X2) + A2 * ((A2 * (A1 * D1 - M11 ^ 2) - A1 * M21 ^ 2) * X2) by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.trans hy_sq) ha2.le)
  have h3 : (c2 - (sab + scd) / 2 - M11) * (c2 - (sab + scd) / 2 + M11) ≤
      ((sab - scd) / 2) ^ 2 + A1 * M21 ^ 2 / A2 +
        (A2 * |M11| * |M12| + A1 * |M21| * |M22|) ^ 2 / (A2 * X2) := by
    rw [show (c2 - (sab + scd) / 2 - M11) * (c2 - (sab + scd) / 2 + M11) =
      A1 * D1 - M11 ^ 2 + ((sab - scd) / 2) ^ 2 by rw [hA1, hD1]; ring]
    linarith [h2]
  linarith [((le_div_iff₀ hden).mpr h3).trans hrhs,
    show M11 = 3 / 7 * rbar + σ * (16 / 35) * tau0 by rw [hM11]; ring]

theorem schurPairIneq_linear_rhs {sab scd sac sbd sad sbc σ rhs : ℝ}
    (h : schurPairIneq sab scd sac sbd sad sbc σ)
    (ha1 : 0 ≤ 1322905 / 1000000 - sab)
    (ha2 : 0 < 1322905 / 1000000 + sab)
    (_hm11 : 0 < 2 * (3 / 14 * ((sac + sbd + sad + sbc) / 4) +
      σ * (8 / 35) * ((sac + sbd - sad - sbc) / 4)))
    (hx2 : 0 < (1322905 / 1000000 + sab) *
        ((1322905 / 1000000 - sab) * (1322905 / 1000000 + scd) -
          (2 * (3 / 14 * ((sac - sbd - sad + sbc) / 4) +
            σ * (8 / 35) * ((sac - sbd + sad - sbc) / 4))) ^ 2) -
      (1322905 / 1000000 - sab) *
        (2 * (3 / 14 * ((sac + sbd - sad - sbc) / 4) +
          σ * (8 / 35) * ((sac + sbd + sad + sbc) / 4))) ^ 2)
    (hden : 0 < 1322905 / 1000000 - (sab + scd) / 2 +
      2 * (3 / 14 * ((sac + sbd + sad + sbc) / 4) +
        σ * (8 / 35) * ((sac + sbd - sad - sbc) / 4)))
    (hrhs : (((sab - scd) / 2) ^ 2 +
        (1322905 / 1000000 - sab) *
          (2 * (3 / 14 * ((sac - sbd + sad - sbc) / 4) +
            σ * (8 / 35) * ((sac - sbd - sad + sbc) / 4))) ^ 2 / (1322905 / 1000000 + sab) +
        ((1322905 / 1000000 + sab) *
            |2 * (3 / 14 * ((sac + sbd + sad + sbc) / 4) +
              σ * (8 / 35) * ((sac + sbd - sad - sbc) / 4))| *
            |2 * (3 / 14 * ((sac - sbd - sad + sbc) / 4) +
              σ * (8 / 35) * ((sac - sbd + sad - sbc) / 4))| +
          (1322905 / 1000000 - sab) *
            |2 * (3 / 14 * ((sac - sbd + sad - sbc) / 4) +
              σ * (8 / 35) * ((sac - sbd - sad + sbc) / 4))| *
            |2 * (3 / 14 * ((sac + sbd - sad - sbc) / 4) +
              σ * (8 / 35) * ((sac + sbd + sad + sbc) / 4))|) ^ 2 /
          ((1322905 / 1000000 + sab) *
            ((1322905 / 1000000 + sab) *
              ((1322905 / 1000000 - sab) * (1322905 / 1000000 + scd) -
                (2 * (3 / 14 * ((sac - sbd - sad + sbc) / 4) +
                  σ * (8 / 35) * ((sac - sbd + sad - sbc) / 4))) ^ 2) -
            (1322905 / 1000000 - sab) *
              (2 * (3 / 14 * ((sac + sbd - sad - sbc) / 4) +
                σ * (8 / 35) * ((sac + sbd + sad + sbc) / 4))) ^ 2))) /
      (1322905 / 1000000 - (sab + scd) / 2 +
        2 * (3 / 14 * ((sac + sbd + sad + sbc) / 4) +
          σ * (8 / 35) * ((sac + sbd - sad - sbc) / 4))) ≤ rhs) :
    0 ≤ (sab + scd) / 2 + 3 / 7 * ((sac + sbd + sad + sbc) / 4) +
      σ * (16 / 35) * ((sac + sbd - sad - sbc) / 4) - 1322905 / 1000000 + rhs :=
  schurPairIneq_linear_rhs_aux h ha1 ha2 hx2 hden hrhs rfl rfl rfl

end Cslib.Circuits.Frontier.Gaussian.PairBound
