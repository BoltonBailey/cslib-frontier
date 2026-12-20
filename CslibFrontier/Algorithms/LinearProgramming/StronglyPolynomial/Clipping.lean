/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.BigOperators
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clipped Logarithmic Comparisons, Rational Log Truncation, and Almost-Orthogonality

This module formalizes the logarithmic clipping and rational approximation layer from Sections 2–3
of [OpenAI2026StronglyPolynomialLP]:

1. **Clipped logarithmic comparisons and affine families** (`clip`, `ClipRow`, `gridFloor`,
   `comparisonRow`, `intForm`, `AffineFamily`): rational halfspace/interval constraints whose
   feasibility controls clipped four-term logarithmic combinations to error `O(η)`.
2. **Rational logarithm series and dyadic search** (`logTruncation`, `dyadicSearch`,
   `mantissaGridNumerator`): computable odd-series rational approximation to `log₂ z` on `[1, 2]`
   with explicit exponential error `(1 / 2) ^ k / 2` and polynomial denominator/numerator bit-length
   bounds.
3. **Almost-orthogonality under clipped logarithms** (`pricedMinorRow`, `normalizedMinorRow`,
   `rpow_error_of_clipped_log`, `almostOrthogonal_of_clipped_ratios`,
   `almostOrthogonal_normalizedMinorRows`, `almostOrthogonal_of_minor_assignment`): substituting
   4-term clipped substitute logarithms into two orthogonal vectors preserves orthogonality up to
   `8 * |ι| * 2 ^ (-B)`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clip`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ClipRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.comparisonRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.intForm`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.AffineFamily`: clipped comparison rows
  and rational affine generator families.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.logTruncation`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dyadicSearch`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.mantissaGridNumerator`: rational
  logarithm truncation and binary-search quantization.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pricedMinorRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.normalizedMinorRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.assignedMinorLogs`: sign-preserving
  priced and `ℓ_∞`-normalized compressed vectors.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.comparisonRow_holds_of_close`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.comparisonRow_abs_clip_sub_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.affineFamily_common_extension`:
  soundness of clipped rational comparison constraints.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.abs_log_sub_logTruncation`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.mantissaGrid_error`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.logTruncation_bitSize`: accuracy and
  polynomial bit-size of rational logarithm series.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rpow_error_of_clipped_log`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.almostOrthogonal_normalizedMinorRows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.almostOrthogonal_of_minor_assignment`:
  quantitative almost-orthogonality under clipped 4-term logarithm compression.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 2–3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{Basic,ProxySeries}` and
  `OAI.Optimization.LinearProgramming.Geometry.Clipping`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open SignType
open scoped BigOperators

section ClippedComparisons

/-- Clamp a real value to `[-B, B]`. -/
@[expose] def clip (B x : ℝ) : ℝ := max (-B) (min x B)

/-- `clip B` is 1-Lipschitz. -/
theorem abs_clip_sub_clip_le (B x y : ℝ) : |clip B x - clip B y| ≤ |x - y| := by
  calc
    _ ≤ |min x B - min y B| := by
      simpa [clip, max_comm] using abs_max_sub_max_le_abs (min x B) (min y B) (-B)
    _ ≤ _ := by
      simpa using abs_min_sub_min_le_max x B y B

/-- A rational half-line or closed interval constraint on an affine logarithmic comparison. -/
inductive ClipRow where
  /-- Lower bound `lo ≤ x`. -/
  | lower (lo : ℚ)
  /-- Upper bound `x ≤ hi`. -/
  | upper (hi : ℚ)
  /-- Closed interval `lo ≤ x ∧ x ≤ hi`. -/
  | interval (lo hi : ℚ)
  deriving DecidableEq

/-- Real semantics of a `ClipRow` constraint. -/
@[expose] def ClipRow.Holds (row : ClipRow) (x : ℝ) : Prop :=
  match row with
  | .lower lo => lo ≤ x
  | .upper hi => x ≤ hi
  | .interval lo hi => (lo : ℝ) ≤ x ∧ x ≤ hi

/-- Round `v` down to the rational grid of spacing `η`. -/
@[expose] noncomputable def gridFloor (η : ℚ) (v : ℝ) : ℚ :=
  (⌊v / (η : ℝ)⌋ : ℚ) * η

/-- Grid rounding brackets `v` within `[gridFloor η v, gridFloor η v + η)`. -/
theorem gridFloor_bounds {η : ℚ} (hη : 0 < η) (v : ℝ) :
    (gridFloor η v : ℝ) ≤ v ∧ v < (gridFloor η v : ℝ) + η := by
  have h : (0 : ℝ) < η := by exact_mod_cast hη
  simpa only [gridFloor, Rat.cast_mul, Rat.cast_intCast, add_mul, one_mul] using
    And.intro ((le_div_iff₀ h).mp (Int.floor_le _)) ((div_lt_iff₀ h).mp (Int.lt_floor_add_one _))

/-- Rational clipping constraint induced by a true logarithmic comparison `v` at cutoff `B` and
grid spacing `η`. -/
@[expose] noncomputable def comparisonRow (B η : ℚ) (v : ℝ) : ClipRow :=
  if (B : ℝ) ≤ v then .lower (B - 16 * η)
  else if v ≤ -(B : ℝ) then .upper (-B + 16 * η)
  else .interval (gridFloor η v - 16 * η) (gridFloor η v + 16 * η)

/-- Any approximation `w` within `8 * η` of `v` satisfies `comparisonRow B η v`. -/
theorem comparisonRow_holds_of_close {B η : ℚ} (hη : 0 < η) {v w : ℝ}
    (hvw : |w - v| ≤ 8 * (η : ℝ)) : (comparisonRow B η v).Holds w := by
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  have hw := abs_le.mp hvw
  have hg := gridFloor_bounds hη v
  unfold comparisonRow
  split_ifs <;>
    simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat]
  · linarith
  · linarith
  · exact ⟨by linarith, by linarith⟩

/-- Any `w` satisfying `comparisonRow B η v` agrees with `v` after clipping to `[-B, B]` up to
`17 * η`. -/
theorem comparisonRow_abs_clip_sub_le {B η : ℚ} (hB : 0 ≤ B) (hη : 0 < η) {v w : ℝ}
    (hw : (comparisonRow B η v).Holds w) : |clip (B : ℝ) w - clip B v| ≤ 17 * (η : ℝ) := by
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast hB
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  unfold comparisonRow at hw
  split_ifs at hw with hv hv'
  · simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hw
    rw [show clip B v = B by
      simp only [clip, min_eq_right hv, max_eq_right (by linarith : -(B : ℝ) ≤ B)]]
    have hlo : (B : ℝ) - 16 * η ≤ clip B w := (le_min hw (by linarith)).trans (le_max_right _ _)
    have hhi : clip B w ≤ B := max_le (by linarith) (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [ClipRow.Holds, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at hw
    rw [show clip B v = -(B : ℝ) from max_eq_left ((min_le_left _ _).trans hv')]
    have hlo : -(B : ℝ) ≤ clip B w := le_max_left _ _
    have hhi : clip B w ≤ -(B : ℝ) + 16 * η := max_le (by linarith) ((min_le_left _ _).trans hw)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at hw
    have hg := gridFloor_bounds hη v
    exact (abs_clip_sub_clip_le _ _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Integer linear combination `∑ i, (a i : ℝ) * v i`. -/
@[expose] def intForm {ι : Type*} [Fintype ι] (a : ι → ℤ) (v : ι → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * v i

/-- Perturbation bound for `intForm` in terms of the `ℓ_1` norm of integer coefficients `a`. -/
theorem intForm_error_le {ι : Type*} [Fintype ι] (a : ι → ℤ) {v w : ι → ℝ} {e : ℝ}
    (h : ∀ i, |v i - w i| ≤ e) :
    |intForm a v - intForm a w| ≤ (∑ i, |(a i : ℝ)|) * e := by
  rw [intForm, intForm, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- Family of rational affine expressions parameterized by generators `κ`. -/
structure AffineFamily (ι κ : Type*) where
  /-- Rational linear coefficients on generators `κ`. -/
  coefficient : ι → κ → ℚ
  /-- Rational constant offset for each index `ι`. -/
  offset : ι → ℚ

/-- Evaluate a rational affine family on a real generator vector `y`. -/
@[expose] def AffineFamily.eval {ι κ : Type*} [Fintype κ] (F : AffineFamily ι κ)
    (y : κ → ℝ) (u : ι) : ℝ :=
  (∑ j, (F.coefficient u j : ℝ) * y j) + F.offset u

/-- Evaluate a rational affine family on a rational generator vector `y`. -/
@[expose] def AffineFamily.evalRat {ι κ : Type*} [Fintype κ] (F : AffineFamily ι κ)
    (y : κ → ℚ) (u : ι) : ℚ :=
  (∑ j, F.coefficient u j * y j) + F.offset u

@[simp, scoped grind =]
theorem AffineFamily.cast_evalRat {ι κ : Type*} [Fintype κ] (F : AffineFamily ι κ)
    (y : κ → ℚ) (u : ι) : (F.evalRat y u : ℝ) = F.eval (fun j => (y j : ℝ)) u := by
  simp [AffineFamily.evalRat, AffineFamily.eval]

/-- Generator proxies approximating `trueLog` to within `2 * η` satisfy every 4-term clipping
constraint `comparisonRow B η`. -/
theorem affineFamily_comparisonRows_feasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : AffineFamily ι κ) (y : κ → ℝ) (proxy trueLog : ι → ℝ)
    (B η : ℚ) (hη : 0 < η) (hF : ∀ u, |F.eval y u - proxy u| ≤ (η : ℝ))
    (hl : ∀ u, |proxy u - trueLog u| ≤ (η : ℝ))
    (a : ι → ℤ) (ha : ∑ i, |(a i : ℝ)| ≤ 4) :
    (comparisonRow B η (intForm a trueLog)).Holds (intForm a (F.eval y)) := by
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
  have h (u : ι) : |F.eval y u - trueLog u| ≤ 2 * (η : ℝ) :=
    (abs_sub_le _ (proxy u) _).trans (by linarith [hF u, hl u])
  refine comparisonRow_holds_of_close hη <| (intForm_error_le a h).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hη']

/-- Any rational solution `y` to the 4-term clipping rows extends the committed replies to a
global rational assignment accurate on all clipped 4-term integer forms. -/
theorem affineFamily_common_extension {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : AffineFamily ι κ) (y : κ → ℚ) (trueLog : ι → ℝ) (B η : ℚ)
    (hB : 0 ≤ B) (hη : 0 < η) (answered : Set ι) (reply : ι → ℚ)
    (hy : ∀ u ∈ answered, F.evalRat y u = reply u)
    (hrows : ∀ a : ι → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
      (comparisonRow B η (intForm a trueLog)).Holds
        (intForm a (F.eval fun j => (y j : ℝ)))) :
    ∃ f : ι → ℚ, (∀ u ∈ answered, f u = reply u) ∧
      ∀ a : ι → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun i => (f i : ℝ))) - clip B (intForm a trueLog)| ≤ 17 * (η : ℝ) := by
  refine ⟨F.evalRat y, hy, fun a ha => ?_⟩
  simp only [AffineFamily.cast_evalRat]
  exact comparisonRow_abs_clip_sub_le hB hη (hrows a ha)

end ClippedComparisons

section RationalLogSeries

/-- First `M` terms of the odd series `2 ∑_{i < M} ((z - 1) / (z + 1))^(2i+1) / (2i + 1)`
approximating `log z` over any field `K`. -/
@[expose] def logTruncation {K : Type*} [Field K] (z : K) (M : ℕ) : K :=
  2 * ∑ i ∈ Finset.range M,
    ((z - 1) / (z + 1)) ^ (2 * i + 1) / (2 * (i : K) + 1)

@[simp, scoped grind =]
theorem cast_logTruncation (z : ℚ) (M : ℕ) :
    ((logTruncation z M : ℚ) : ℝ) = logTruncation (z : ℝ) M := by
  simp [logTruncation]

/-- Uniform error `(1 / 2) ^ M` for the `M`-term odd logarithm series on `[1, 2]`. -/
theorem abs_log_sub_logTruncation {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2) (M : ℕ) :
    |Real.log z - logTruncation z M| ≤ (1 / 2 : ℝ) ^ M := by
  let x := (z - 1) / (z + 1)
  have hx₀ : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx₁ : x ≤ 1 / 3 := (div_le_iff₀ (by linarith : 0 < z + 1)).2 (by linarith)
  have hcv : (1 + x) / (1 - x) = z := by
    have : z + 1 ≠ 0 := by linarith
    have : 1 - x ≠ 0 := by linarith
    dsimp only [x] at this ⊢
    field_simp
    ring
  have H := Real.sum_range_sub_log_div_le (abs_lt.mpr ⟨by linarith, by linarith⟩ : |x| < 1) M
  rw [hcv, abs_of_nonneg hx₀] at H
  have hterm : x ^ (2 * M + 1) ≤ (1 / 2 : ℝ) ^ M * (1 / 3) := by
    rw [pow_succ, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _) hx₁ hx₀ (by positivity)
  have hden : 2 * (x ^ (2 * M + 1) / (1 - x ^ 2)) ≤ (1 / 2 : ℝ) ^ M := by
    rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < 1 - x ^ 2)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ M)
      (by nlinarith : 0 ≤ 1 / 3 - x ^ 2)]
  rw [show Real.log z - logTruncation z M =
      2 * (1 / 2 * Real.log z - ∑ i ∈ Finset.range M, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) by
    change Real.log z - 2 * ∑ i ∈ Finset.range M, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) = _
    ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Lower bound `2 / 3 ≤ logTruncation 2 M` for every `M ≥ 1`. -/
theorem two_thirds_le_logTruncation_two {M : ℕ} (hM : 1 ≤ M) :
    2 / 3 ≤ logTruncation (2 : ℝ) M := by
  have h := Finset.single_le_sum
    (f := fun i : ℕ => (((2 : ℝ) - 1) / (2 + 1)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
    (fun i _ => div_nonneg (pow_nonneg (by norm_num) _) (by positivity)) (Finset.mem_range.mpr hM)
  unfold logTruncation
  norm_num at h ⊢
  linarith

/-- Base-two logarithm approximation error `3 * (1 / 2) ^ M` on `[1, 2]`. -/
theorem abs_logb_sub_truncation_ratio {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2)
    {M : ℕ} (hM : 1 ≤ M) :
    |logTruncation z M / logTruncation 2 M - Real.logb 2 z| ≤ 3 * (1 / 2 : ℝ) ^ M := by
  let a := logTruncation z M
  let b := logTruncation (2 : ℝ) M
  let t := Real.logb 2 z
  let e := (1 / 2 : ℝ) ^ M
  have hb : 2 / 3 ≤ b := two_thirds_le_logTruncation_two hM
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht₀ : 0 ≤ t := div_nonneg (Real.log_nonneg hz) hlog.le
  have ht₁ : t ≤ 1 := (div_le_one hlog).2 (Real.log_le_log (by linarith) hz')
  have hn : |a - t * b| ≤ 2 * e := by
    rw [show a - t * b = (a - Real.log z) + t * (Real.log 2 - b) by
      dsimp only [t, Real.logb]
      linear_combination -(div_mul_cancel₀ (Real.log z) hlog.ne')]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht₀]
    linarith [abs_sub_comm a (Real.log z) ▸ abs_log_sub_logTruncation hz hz' M,
      mul_le_of_le_one_left (abs_nonneg (Real.log 2 - b)) ht₁,
      abs_log_sub_logTruncation (by norm_num : (1 : ℝ) ≤ 2) le_rfl M]
  change |a / b - t| ≤ 3 * e
  rw [show a / b - t = (a - t * b) / b by field_simp,
    abs_div, abs_of_pos (by linarith : 0 < b), div_le_iff₀ (by linarith : 0 < b)]
  nlinarith [mul_nonneg (show 0 ≤ e by positivity) (sub_nonneg.mpr hb)]

/-- Rational base-2 log approximation with `k + 6` terms achieves error `< (1 / 2) ^ k / 4`. -/
theorem abs_rational_logbTruncation {z : ℚ} (hz : 1 ≤ z) (hz' : z ≤ 2) (k : ℕ) :
    |((logTruncation z (k + 6) / logTruncation (2 : ℚ) (k + 6) : ℚ) : ℝ) -
      Real.logb 2 (z : ℝ)| < (1 / 2 : ℝ) ^ k / 4 := by
  have H := abs_logb_sub_truncation_ratio (z := (z : ℝ)) (by exact_mod_cast hz)
    (by exact_mod_cast hz') (M := k + 6) (by omega)
  rw [pow_add] at H
  norm_num at H
  push_cast
  rw [cast_logTruncation, cast_logTruncation]
  norm_num only [Rat.cast_ofNat]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

/-- Common denominator for all partial sums of `logTruncation z` up to order `M`. -/
theorem logTruncation_den_dvd {m M : ℕ} (hm : m ≤ M) (z : ℚ) :
    (logTruncation z m).den ∣
      ((z - 1) / (z + 1)).den ^ (2 * M) * (2 * M).factorial := by
  let x := (z - 1) / (z + 1)
  have H : (∑ i ∈ Finset.range m, x ^ (2 * i + 1) / (2 * (i : ℚ) + 1)).den ∣
      x.den ^ (2 * M) * (2 * M).factorial :=
    Cslib.ForMathlib.Rat.sum_den_dvd _ _ _ fun i hi => by
      have hle : 2 * i + 1 ≤ 2 * M := by have := Finset.mem_range.mp hi; omega
      have hinv : (((2 * i + 1 : ℕ) : ℚ)⁻¹).den = 2 * i + 1 := by
        rw [Rat.den_inv, Rat.num_natCast, ite_eq_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
          Int.natAbs_natCast]
      have hterm : (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)).den ∣
          x.den ^ (2 * i + 1) * (2 * i + 1) := by
        rw [div_eq_mul_inv]
        simpa only [Rat.den_pow, hinv] using
          Rat.mul_den_dvd (x ^ (2 * i + 1)) (((2 * i + 1 : ℕ) : ℚ)⁻¹)
      push_cast at hterm
      exact hterm.trans (Nat.mul_dvd_mul (pow_dvd_pow _ hle) (Nat.dvd_factorial (by omega) hle))
  exact (Rat.mul_den_dvd 2 _).trans
    (by simpa only [show (2 : ℚ).den = 1 by decide, one_mul] using H)

private theorem logTruncation_nonneg_le {z : ℚ} (hz : 1 ≤ z) (M : ℕ) :
    0 ≤ logTruncation z M ∧ logTruncation z M ≤ 2 * (M : ℚ) := by
  let x := (z - 1) / (z + 1)
  have hx₀ : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx₁ : x ≤ 1 := (div_le_one (by linarith : 0 < z + 1)).2 (by linarith)
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (pow_nonneg hx₀ _) (by positivity)),
    mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => (div_le_one (by positivity)).2 <|
      (pow_le_one₀ hx₀ hx₁).trans (by linarith [Nat.cast_nonneg (α := ℚ) i])).trans
      (by simp)) (by norm_num)⟩

/-- Polynomial binary-size bound for every partial sum of `logTruncation z` up to order `M`. -/
theorem logTruncation_bitSize {z : ℚ} (hz : 1 ≤ z) {m M : ℕ} (hm : m ≤ M) :
    let w := (z - 1) / (z + 1)
    let B := 2 * M * (2 * M + w.den.size) + 2 * M + 1
    (logTruncation z m).den.size ≤ B ∧ (logTruncation z m).num.natAbs.size ≤ B := by
  let w := (z - 1) / (z + 1)
  let s := 2 * M
  let D := w.den ^ s * s.factorial
  let e := s * (s + w.den.size)
  have hden : (logTruncation z m).den ≤ D :=
    Nat.le_of_dvd (Nat.mul_pos (pow_pos w.den_pos _) (Nat.factorial_pos _))
      (logTruncation_den_dvd hm z)
  have hpow : D ≤ 2 ^ e :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
      ((Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))).trans_eq
      (by simp [e, ← pow_mul, ← pow_add]; ring)
  obtain ⟨hlo, hup⟩ := logTruncation_nonneg_le hz m
  have hnum : (logTruncation z m).num.natAbs ≤ s * D :=
    (Cslib.ForMathlib.Rat.numerator_le_mul_den hlo
      (hup.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hm))).trans (Nat.mul_le_mul_left _ hden)
  have hmax : s * D ≤ 2 ^ (e + s) := by
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul hpow Nat.lt_two_pow_self.le
  exact ⟨(Nat.size_le_size (hden.trans hpow)).trans
      (by rw [Nat.size_pow]; dsimp only [e, s, w]; omega),
    by simpa only [Nat.size_pow] using Nat.size_le_size (hnum.trans hmax)⟩

/-- Binary-search quantization reading one predicate bit per precision level. -/
@[expose] def dyadicSearch (test : ℕ → ℕ → Bool) : ℕ → ℕ × List Bool
  | 0 => (0, [])
  | k + 1 =>
    let prev := dyadicSearch test k
    let bit := test (2 * prev.1 + 1) (k + 1)
    (2 * prev.1 + bit.toNat, bit :: prev.2)

@[simp, scoped grind =]
theorem dyadicSearch_replies (test : ℕ → ℕ → Bool) (k : ℕ) :
    ((dyadicSearch test k).2).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dyadicSearch, ih]

/-- The numerator returned by `dyadicSearch` lies strictly below `2 ^ k`. -/
theorem dyadicSearch_numerator_lt (test : ℕ → ℕ → Bool) (k : ℕ) :
    (dyadicSearch test k).1 < 2 ^ k := by
  induction k with
  | zero => simp [dyadicSearch]
  | succ k ih =>
    simp only [dyadicSearch, pow_succ]
    cases test (2 * (dyadicSearch test k).1 + 1) (k + 1) <;> simp <;> omega

/-- Threshold test `p ≤ 2 ^ k * s` used by `dyadicSearch`. -/
@[expose] def dyadicTest {K : Type*} [Field K] [LinearOrder K]
    (s : K) (p k : ℕ) : Bool := decide ((p : K) ≤ 2 ^ k * s)

/-- `dyadicSearch (dyadicTest s) k` brackets `2 ^ k * s` within an interval of width `1`. -/
theorem dyadicSearch_brackets {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : K} (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    ((dyadicSearch (dyadicTest s) k).1 : K) ≤ 2 ^ k * s ∧
      2 ^ k * s ≤ ((dyadicSearch (dyadicTest s) k).1 : K) + 1 := by
  induction k with
  | zero => simpa [dyadicSearch] using And.intro hs hs'
  | succ k ih =>
    dsimp only [dyadicSearch, dyadicTest]
    by_cases hm : ((2 * (dyadicSearch (dyadicTest s) k).1 + 1 : ℕ) : K) ≤ 2 ^ (k + 1) * s
    · rw [decide_eq_true hm]
      simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        pow_succ] at hm ⊢
      exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
    · rw [decide_eq_false hm]
      simp only [Bool.toNat_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_zero, pow_succ] at hm ⊢
      exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩

private theorem truncationRatio_bounds {z : ℚ} (hz : 1 ≤ z) (hz' : z ≤ 2)
    {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ logTruncation z M / logTruncation (2 : ℚ) M ∧
      logTruncation z M / logTruncation (2 : ℚ) M ≤ 1 := by
  have hpos : (0 : ℝ) < (logTruncation (2 : ℚ) M : ℚ) := by
    rw [cast_logTruncation]
    norm_num only [Rat.cast_ofNat]
    linarith [two_thirds_le_logTruncation_two hM]
  have hn : 0 < logTruncation (2 : ℚ) M := by exact_mod_cast hpos
  have hx₀ : 0 ≤ (z - 1) / (z + 1) := div_nonneg (by linarith) (by linarith)
  have hx₁ : (z - 1) / (z + 1) ≤ ((2 : ℚ) - 1) / (2 + 1) :=
    (div_le_iff₀ (by linarith : 0 < z + 1)).2 (by linarith)
  refine ⟨div_nonneg (logTruncation_nonneg_le hz M).1 hn.le, (div_le_one hn).2 <|
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₀ hx₁ _) (by positivity)) (by norm_num)⟩

/-- Quantized dyadic mantissa numerator (denominator `2 ^ (k + 2)`) for `log₂ z` on `[1, 2]`. -/
@[expose] def mantissaGridNumerator {K : Type*} [Field K] [LinearOrder K]
    (z : K) (k : ℕ) : ℕ × List Bool :=
  let s := logTruncation z (k + 6) / logTruncation (2 : K) (k + 6)
  dyadicSearch (dyadicTest s) (k + 2)

/-- The quantized dyadic mantissa approximates `log₂ z` to within `(1 / 2) ^ k / 2`. -/
theorem mantissaGrid_error {z : ℚ} (hz : 1 ≤ z) (hz' : z ≤ 2) (k : ℕ) :
    |((mantissaGridNumerator z k).1 : ℝ) / 2 ^ (k + 2) - Real.logb 2 (z : ℝ)| <
      (1 / 2 : ℝ) ^ k / 2 := by
  let s := logTruncation z (k + 6) / logTruncation (2 : ℚ) (k + 6)
  let p := (mantissaGridNumerator z k).1
  let d := (2 : ℝ) ^ (k + 2)
  have hd : 0 < d := by positivity
  obtain ⟨hs₀, hs₁⟩ := truncationRatio_bounds hz hz' (M := k + 6) (by omega)
  obtain ⟨hl, hu⟩ := dyadicSearch_brackets hs₀ hs₁ (k + 2)
  have hb : |(p : ℝ) / d - (s : ℝ)| ≤ 1 / d := by
    have hl' : (p : ℝ) ≤ d * (s : ℝ) := by dsimp only [p, d, s]; exact_mod_cast hl
    have hu' : d * (s : ℝ) ≤ (p : ℝ) + 1 := by dsimp only [p, d, s]; exact_mod_cast hu
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hd).2 (mul_comm d (s : ℝ) ▸ hl'))),
      show -((p : ℝ) / d - (s : ℝ)) = (d * (s : ℝ) - (p : ℝ)) / d by field_simp; ring,
      div_le_div_iff_of_pos_right hd]
    linarith
  exact (abs_sub_le ((p : ℝ) / d) (s : ℝ) _).trans_lt <|
    (add_lt_add_of_le_of_lt hb (abs_rational_logbTruncation hz hz' k)).trans_eq
      (by dsimp only [d]; rw [pow_add, one_div_pow]; ring)

end RationalLogSeries

section AlmostOrthogonality

private lemma rpow_two_sub_le {a b : ℝ} (hab : a ≤ b) (ha : a ≤ 1) (hd : b - a ≤ 1) :
    (2 : ℝ) ^ b - 2 ^ a ≤ 2 * (b - a) := by
  have hbase : (2 : ℝ) ^ a ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha
  have hstep : (2 : ℝ) ^ (b - a) ≤ 1 + (b - a) := by
    simpa only [one_add_one_eq_two, mul_one] using
      rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (sub_nonneg.mpr hab) hd
  rw [show (2 : ℝ) ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) by
    rw [mul_sub, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_sub_cancel, mul_one]]
  exact (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)).trans
    (mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr hab))

private lemma abs_rpow_two_sub_le {a b d : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : d ≤ 1) (h : |a - b| ≤ d) : |(2 : ℝ) ^ a - 2 ^ b| ≤ 2 * d := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm] at h ⊢
    exact this hb ha h (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
  rw [abs_of_nonpos (sub_nonpos.mpr
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hab)), neg_sub]
  linarith [rpow_two_sub_le hab ha (h.trans hd)]

private lemma clip_rpow_error {B x : ℝ} (hx : x ≤ B) :
    |(2 : ℝ) ^ x - 2 ^ (clip B x)| ≤ 2 ^ (-B) := by
  rw [clip, min_eq_left hx]
  rcases le_total (-B) x with hlo | hlo
  · rw [max_eq_right hlo, sub_self, abs_zero]
    positivity
  · rw [max_eq_left hlo, abs_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlo))]
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) x]

/-- A clipped logarithmic comparison accurate to `2 ^ (-B)` controls the power-of-two difference
`|2 ^ w - 2 ^ v| ≤ 8 * 2 ^ (-B)` whenever `v ≤ 0` and `B ≥ 2`. -/
theorem rpow_error_of_clipped_log {B v w : ℝ} (hB : 2 ≤ B) (hv : v ≤ 0)
    (hclip : |clip B w - clip B v| ≤ (2 : ℝ) ^ (-B)) :
    |(2 : ℝ) ^ w - 2 ^ v| ≤ 8 * 2 ^ (-B) := by
  let d := (2 : ℝ) ^ (-B)
  have hd₁ : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hcv : clip B v ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans hv)
  have hcw : clip B w ≤ d := by linarith [(abs_le.mp hclip).2]
  have hw : w ≤ B := by
    by_contra! h
    have : B ≤ clip B w := by rw [clip, min_eq_right h.le]; exact le_max_right _ _
    linarith
  have he := abs_rpow_two_sub_le (hcw.trans hd₁) (hcv.trans zero_le_one) hd₁ hclip
  have hv' := abs_sub_comm ((2 : ℝ) ^ v) _ ▸ clip_rpow_error (hv.trans (by linarith : 0 ≤ B))
  have hd₀ : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  linarith [clip_rpow_error hw, abs_sub_le ((2 : ℝ) ^ w) (2 ^ clip B w) (2 ^ clip B v),
    abs_sub_le ((2 : ℝ) ^ w) (2 ^ clip B v) (2 ^ v)]

/-- Replacing exact logarithmic exponents by clipped approximations preserves orthogonality of a
signed sum up to `8 * |ι| * 2 ^ (-B)`. -/
theorem almostOrthogonal_of_clipped_ratios {ι : Type*} [Fintype ι]
    (orig compressed sign : ι → ℝ) (B scale : ℝ) (hB : 2 ≤ B) (hscale : 0 ≤ scale)
    (hsign : ∀ i, |sign i| ≤ 1)
    (horth : ∑ i, sign i * (2 : ℝ) ^ orig i = 0)
    (hnorm : ∀ i, sign i ≠ 0 → scale * 2 ^ compressed i ≤ 1)
    (hclip : ∀ i j, sign i ≠ 0 → sign j ≠ 0 →
      |clip B (compressed i - compressed j) - clip B (orig i - orig j)| ≤ (2 : ℝ) ^ (-B)) :
    |∑ i, sign i * (scale * (2 : ℝ) ^ compressed i)| ≤
      8 * Fintype.card ι * (2 : ℝ) ^ (-B) := by
  classical
  let s := Finset.univ.filter fun i => sign i ≠ 0
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s orig hs
    have hj0 : sign j ≠ 0 := (Finset.mem_filter.mp hj).2
    let c := scale * 2 ^ compressed j
    have hc : 0 ≤ c := mul_nonneg hscale (Real.rpow_nonneg (by norm_num) _)
    let e (i : ι) := c * (sign i * ((2 : ℝ) ^ (compressed i - compressed j) -
      2 ^ (orig i - orig j)))
    have he (i : ι) : |e i| ≤ 8 * 2 ^ (-B) := by
      by_cases hi : sign i = 0
      · simp only [e, hi, zero_mul, mul_zero, abs_zero]
        positivity
      · have h := rpow_error_of_clipped_log hB
          (sub_nonpos.mpr (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))
          (hclip i j hi hj0)
        have hc' := hnorm j hj0
        have hs' := hsign i
        simpa only [e, abs_mul, abs_of_nonneg hc, one_mul] using
          mul_le_mul hc' (mul_le_mul hs' h (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
    have hzero : ∑ i, sign i * (2 : ℝ) ^ (orig i - orig j) = 0 := by
      simp_rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), ← mul_div_assoc]
      rw [← Finset.sum_div, horth, zero_div]
    have hsum : ∑ i, sign i * (scale * (2 : ℝ) ^ compressed i) = ∑ i, e i := by
      have hrep (i : ι) : sign i * (scale * (2 : ℝ) ^ compressed i) =
          e i + c * (sign i * 2 ^ (orig i - orig j)) := by
        have hpow : (2 : ℝ) ^ compressed j * 2 ^ (compressed i - compressed j) =
            2 ^ compressed i := by
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_sub_cancel]
        dsimp only [e, c]
        linear_combination sign i * scale * (-hpow)
      simp_rw [hrep]
      rw [Finset.sum_add_distrib,
        ← Finset.mul_sum Finset.univ (fun i => sign i * (2 : ℝ) ^ (orig i - orig j)) c,
        hzero, mul_zero, add_zero]
    rw [hsum]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => he i)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  · have hall (i : ι) : sign i = 0 := by_contra fun hi =>
      hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simp only [hall, zero_mul, Finset.sum_const_zero, abs_zero]
    positivity

/-- Sign-preserving coordinate replacement
`sign (row i) * 2 ^ (logMagnitude i - price i)`. -/
@[expose] noncomputable def pricedMinorRow {ι : Type*} (row logMagnitude price : ι → ℝ)
    (i : ι) : ℝ :=
  (sign (row i) : ℝ) * (2 : ℝ) ^ (logMagnitude i - price i)

/-- `ℓ_∞`-normalized priced minor row. -/
@[expose] noncomputable def normalizedMinorRow {ι : Type*} [Fintype ι]
    (row logMagnitude price : ι → ℝ) (i : ι) : ℝ :=
  ‖pricedMinorRow row logMagnitude price‖⁻¹ * pricedMinorRow row logMagnitude price i

/-- Every coordinate of `normalizedMinorRow` has absolute value at most `1`. -/
theorem abs_normalizedMinorRow_le_one {ι : Type*} [Fintype ι]
    (row f t : ι → ℝ) (i : ι) : |normalizedMinorRow row f t i| ≤ 1 := by
  by_cases h : ‖pricedMinorRow row f t‖ = 0
  · simp [normalizedMinorRow, h]
  · rw [normalizedMinorRow, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)), mul_one]
    exact norm_le_pi_norm (pricedMinorRow row f t) i

private lemma signed_logb_reconstruct (x : ℝ) :
    (sign x : ℝ) * (2 : ℝ) ^ (Real.logb 2 |x|) = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (abs_pos.mpr h), sign_mul_abs]

/-- **Almost-orthogonality of normalized compressed rows** ([OpenAI2026StronglyPolynomialLP],
Section 2): orthogonal vectors `a ⬝ᵥ b = 0` compressed with clipped logarithms `f, g` and opposite
prices `t, -t` satisfy
`|normalizedMinorRow a f t ⬝ᵥ normalizedMinorRow b g (-t)| ≤ 8 |ι| 2^(-B)`. -/
theorem almostOrthogonal_normalizedMinorRows {ι : Type*} [Fintype ι]
    (a b f g t : ι → ℝ) (B : ℝ) (hB : 2 ≤ B)
    (horth : ∑ i, a i * b i = 0)
    (hclip : ∀ i j, a i * b i ≠ 0 → a j * b j ≠ 0 →
      |clip B ((f i + g i) - (f j + g j)) -
        clip B ((Real.logb 2 |a i| + Real.logb 2 |b i|) -
          (Real.logb 2 |a j| + Real.logb 2 |b j|))| ≤ (2 : ℝ) ^ (-B)) :
    |∑ i, normalizedMinorRow a f t i * normalizedMinorRow b g (-t) i| ≤
      8 * Fintype.card ι * (2 : ℝ) ^ (-B) := by
  let σ (i : ι) : ℝ := sign (a i * b i)
  let scale := ‖pricedMinorRow a f t‖⁻¹ * ‖pricedMinorRow b g (-t)‖⁻¹
  have hscale : 0 ≤ scale := by positivity
  have hprod (i : ι) : normalizedMinorRow a f t i * normalizedMinorRow b g (-t) i =
      σ i * (scale * (2 : ℝ) ^ (f i + g i)) := by
    have hpow : (2 : ℝ) ^ (f i - t i) * (2 : ℝ) ^ (g i - -t i) = 2 ^ (f i + g i) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), sub_neg_eq_add, sub_add_add_cancel]
    simp only [normalizedMinorRow, pricedMinorRow, Pi.neg_apply, σ, scale, sign_mul,
      SignType.coe_mul]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (sign (a i) : ℝ), hpow, mul_left_comm]
  have hnorm (i : ι) (hi : σ i ≠ 0) : scale * (2 : ℝ) ^ (f i + g i) ≤ 1 := by
    have hσ1 : |σ i| = 1 := by
      cases hs : sign (a i * b i) <;> simp [σ, hs] at hi ⊢
    have h := mul_le_mul (abs_normalizedMinorRow_le_one a f t i)
      (abs_normalizedMinorRow_le_one b g (-t) i) (abs_nonneg _) zero_le_one
    rwa [← abs_mul, hprod, abs_mul, hσ1,
      abs_of_nonneg (mul_nonneg hscale (Real.rpow_nonneg (by norm_num) _)), one_mul, one_mul] at h
  have horig (i : ι) : σ i * (2 : ℝ) ^ (Real.logb 2 |a i| + Real.logb 2 |b i|) = a i * b i := by
    simp only [σ, sign_mul, SignType.coe_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    rw [mul_mul_mul_comm, signed_logb_reconstruct, signed_logb_reconstruct]
  simp_rw [hprod]
  refine almostOrthogonal_of_clipped_ratios
    (fun i => Real.logb 2 |a i| + Real.logb 2 |b i|) (fun i => f i + g i) σ B scale
    hB hscale (fun i => by dsimp only [σ]; cases sign (a i * b i) <;> norm_num)
    (by simpa only [horig] using horth) hnorm fun i j hi hj =>
      hclip i j (fun h => hi (by simp [σ, h])) (fun h => hj (by simp [σ, h]))

/-- Rounding error for an inner product of unit-cube vectors. -/
theorem dotProduct_rounding_error {ι : Type*} [Fintype ι] (a b a' b' : ι → ℝ)
    (ea eb : ℝ) (ha : ∀ i, |a' i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (ha' : ∀ i, |a' i - a i| ≤ ea) (hb' : ∀ i, |b' i - b i| ≤ eb) :
    |(∑ i, a' i * b' i) - ∑ i, a i * b i| ≤ Fintype.card ι * (ea + eb) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ => ea + eb) fun i _ => ?_).trans_eq (by simp [mul_add])
  rw [show a' i * b' i - a i * b i = (a' i - a i) * b i + a' i * (b' i - b i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans (ha' i))
    ((mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (hb' i))

private theorem intForm_fourTerms {κ : Type*} [Fintype κ] (p q r s : κ) :
    ∃ a : κ → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 ∧ ∀ x : κ → ℝ,
      intForm a x = (x p + x q) - (x r + x s) := by
  classical
  let u (j i : κ) : ℤ := if i = j then 1 else 0
  have hu (j : κ) : ∑ i, |(u j i : ℝ)| = 1 := by simp [u, apply_ite]
  have he (j : κ) (x : κ → ℝ) : ∑ i, (u j i : ℝ) * x i = x j := by simp [u, apply_ite, ite_mul]
  refine ⟨fun i => (u p i + u q i) - (u r i + u s i), ?_, fun x => by
    simp only [intForm, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, he]⟩
  exact (Finset.sum_le_sum fun i _ => by
    simp only [Int.cast_sub, Int.cast_add]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_eq
    (by simp only [Finset.sum_add_distrib, hu]; norm_num)

/-- Specialize 4-term `intForm` clipping accuracy to any quadruple `(p, q, r, s)`. -/
theorem fourTermClip_of_intForm {κ : Type*} [Fintype κ] (ell f : κ → ℝ) (B δ : ℝ)
    (h : ∀ a : κ → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
      |clip B (intForm a f) - clip B (intForm a ell)| ≤ δ) (p q r s : κ) :
    |clip B ((f p + f q) - (f r + f s)) - clip B ((ell p + ell q) - (ell r + ell s))| ≤ δ := by
  obtain ⟨a, ha, he⟩ := intForm_fourTerms p q r s
  simpa only [he] using h a ha

/-- Look up assigned logarithms on nonzero coordinates of `row`, defaulting to `0` on zeros. -/
@[expose] noncomputable def assignedMinorLogs {ι κ : Type*} (row : ι → ℝ)
    (index : ∀ i, row i ≠ 0 → κ) (f : κ → ℝ) (i : ι) : ℝ :=
  if h : row i ≠ 0 then f (index i h) else 0

/-- Almost-orthogonality for any two orthogonal vectors whose nonzero entries are indexed into
a shared clipped-logarithm table satisfying 4-term `intForm` accuracy. -/
theorem almostOrthogonal_of_minor_assignment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b price : ι → ℝ) (u : ∀ i, a i ≠ 0 → κ) (v : ∀ i, b i ≠ 0 → κ)
    (ell f : κ → ℝ) (B : ℝ) (hB : 2 ≤ B) (horth : ∑ i, a i * b i = 0)
    (hu : ∀ i h, ell (u i h) = Real.logb 2 |a i|)
    (hv : ∀ i h, ell (v i h) = Real.logb 2 |b i|)
    (hclip : ∀ z : κ → ℤ, (∑ i, |(z i : ℝ)|) ≤ 4 →
      |clip B (intForm z f) - clip B (intForm z ell)| ≤ (2 : ℝ) ^ (-B)) :
    |∑ i, normalizedMinorRow a (assignedMinorLogs a u f) price i *
      normalizedMinorRow b (assignedMinorLogs b v f) (-price) i| ≤
      8 * Fintype.card ι * (2 : ℝ) ^ (-B) := by
  apply almostOrthogonal_normalizedMinorRows _ _ _ _ _ _ hB horth
  intro i j hi hj
  obtain ⟨hai, hbi⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨haj, hbj⟩ := mul_ne_zero_iff.mp hj
  simpa only [assignedMinorLogs, dite_eq_left hai, dite_eq_left hbi, dite_eq_left haj,
    dite_eq_left hbj, hu, hv] using
    fourTermClip_of_intForm ell f B _ hclip (u i hai) (v i hbi) (u j haj) (v j hbj)

end AlmostOrthogonality

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
