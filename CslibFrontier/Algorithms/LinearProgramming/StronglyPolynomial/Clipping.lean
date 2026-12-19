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
import Mathlib.Tactic.GCongr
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
  have h₁ := (le_div_iff₀ h).mp (Int.floor_le (v / (η : ℝ)))
  have h₂ := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (v / (η : ℝ)))
  simp only [gridFloor, Rat.cast_mul, Rat.cast_intCast, add_mul, one_mul] at *
  exact ⟨h₁, h₂⟩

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
  split
  · simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    linarith
  · split
    · simp only [ClipRow.Holds, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
      linarith
    · simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      constructor <;> linarith

/-- Any `w` satisfying `comparisonRow B η v` agrees with `v` after clipping to `[-B, B]` up to
`17 * η`. -/
theorem comparisonRow_abs_clip_sub_le {B η : ℚ} (hB : 0 ≤ B) (hη : 0 < η) {v w : ℝ}
    (hw : (comparisonRow B η v).Holds w) : |clip (B : ℝ) w - clip B v| ≤ 17 * (η : ℝ) := by
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast hB
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  unfold comparisonRow at hw
  split at hw
  · rename_i hv
    simp only [ClipRow.Holds, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hw
    have hc : clip B v = B := by
      simp only [clip, min_eq_right hv, max_eq_right (by linarith : -(B : ℝ) ≤ B)]
    rw [hc]
    have hlow : (B : ℝ) - 16 * η ≤ clip B w :=
      (le_min hw (by linarith)).trans (le_max_right _ _)
    have hhi : clip B w ≤ B := max_le (by linarith) (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · split at hw
    · rename_i hv
      simp only [ClipRow.Holds, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at hw
      have hc : clip B v = -(B : ℝ) :=
        max_eq_left ((min_le_left _ _).trans hv)
      rw [hc]
      have hlow : -(B : ℝ) ≤ clip B w := le_max_left _ _
      have hhi : clip B w ≤ -(B : ℝ) + 16 * η :=
        max_le (by linarith) ((min_le_left _ _).trans hw)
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
  calc
    _ ≤ ∑ i, |(a i : ℝ) * v i - a i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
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
  apply comparisonRow_holds_of_close hη
  have h : ∀ u, |F.eval y u - trueLog u| ≤ 2 * (η : ℝ) := fun u =>
    (abs_sub_le _ (proxy u) _).trans (by linarith [hF u, hl u])
  exact (intForm_error_le a h).trans (by
    have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hη'])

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

private theorem change_of_variable {z : ℝ} (hz : 1 ≤ z) :
    (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
  have h₁ : z + 1 ≠ 0 := by linarith
  have h₂ : (z - 1) / (z + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  field_simp [h₁, show 1 - (z - 1) / (z + 1) ≠ 0 by linarith]
  ring

/-- Uniform error `(1 / 2) ^ M` for the `M`-term odd logarithm series on `[1, 2]`. -/
theorem abs_log_sub_logTruncation {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2) (M : ℕ) :
    |Real.log z - logTruncation z M| ≤ (1 / 2 : ℝ) ^ M := by
  let x := (z - 1) / (z + 1)
  have hx₀ : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx₁ : x ≤ 1 / 3 := (div_le_iff₀ (by linarith : 0 < z + 1)).2 (by linarith)
  have hx : |x| < 1 := by rw [abs_of_nonneg hx₀]; linarith
  have H := Real.sum_range_sub_log_div_le hx M
  rw [show (1 + x) / (1 - x) = z from change_of_variable hz, abs_of_nonneg hx₀] at H
  have hx₂ : x ^ 2 ≤ 1 / 9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (by linarith : 0 ≤ 1 / 3 + x)]
  have hp : (x ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
  have hterm : x ^ (2 * M + 1) ≤ (1 / 2 : ℝ) ^ M * (1 / 3) := by
    rw [pow_succ, pow_mul]
    exact mul_le_mul hp hx₁ hx₀ (by positivity)
  have hden : 2 * (x ^ (2 * M + 1) / (1 - x ^ 2)) ≤ (1 / 2 : ℝ) ^ M := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 - x ^ 2)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ M)
      (by linarith : 0 ≤ 1 / 3 - x ^ 2)]
  unfold logTruncation
  change |Real.log z - 2 * ∑ i ∈ Finset.range M, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)| ≤ _
  have heq (a s : ℝ) : a - 2 * s = 2 * (1 / 2 * a - s) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Lower bound `2 / 3 ≤ logTruncation 2 M` for every `M ≥ 1`. -/
theorem two_thirds_le_logTruncation_two {M : ℕ} (hM : 1 ≤ M) :
    2 / 3 ≤ logTruncation (2 : ℝ) M := by
  have H : (∑ i ∈ Finset.range 1, (((2 : ℝ) - 1) / (2 + 1)) ^ (2 * i + 1) /
      (2 * (i : ℝ) + 1)) ≤ ∑ i ∈ Finset.range M,
      (((2 : ℝ) - 1) / (2 + 1)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) (fun i _ _ => by positivity)
  norm_num at H
  unfold logTruncation
  norm_num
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
  have hb₀ : 0 < b := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht₀ : 0 ≤ t := div_nonneg (Real.log_nonneg hz) hlog.le
  have ht₁ : t ≤ 1 := (div_le_one hlog).2 (Real.log_le_log (by linarith) hz')
  have ht : t * Real.log 2 = Real.log z := div_mul_cancel₀ _ hlog.ne'
  have ha : |a - Real.log z| ≤ e := by
    rw [abs_sub_comm]; exact abs_log_sub_logTruncation hz hz' M
  have hb' : |Real.log 2 - b| ≤ e := abs_log_sub_logTruncation (by norm_num) le_rfl M
  have he : 0 ≤ e := by positivity
  have hn : |a - t * b| ≤ 2 * e := calc
    |a - t * b| = |(a - Real.log z) + t * (Real.log 2 - b)| := by
      congr 1; nlinarith only [ht]
    _ ≤ |a - Real.log z| + |t * (Real.log 2 - b)| := abs_add_le _ _
    _ = |a - Real.log z| + t * |Real.log 2 - b| := by rw [abs_mul, abs_of_nonneg ht₀]
    _ ≤ e + 1 * e := add_le_add ha (mul_le_mul ht₁ hb' (abs_nonneg _) (by norm_num))
    _ = 2 * e := by ring
  change |a / b - t| ≤ 3 * e
  rw [show a / b - t = (a - t * b) / b by field_simp,
    abs_div, abs_of_pos hb₀, div_le_iff₀ hb₀]
  nlinarith [mul_nonneg he (sub_nonneg.mpr hb)]

/-- Rational base-2 log approximation with `k + 6` terms achieves error `< (1 / 2) ^ k / 4`. -/
theorem abs_rational_logbTruncation {z : ℚ} (hz : 1 ≤ z) (hz' : z ≤ 2) (k : ℕ) :
    |((logTruncation z (k + 6) / logTruncation (2 : ℚ) (k + 6) : ℚ) : ℝ) -
      Real.logb 2 (z : ℝ)| < (1 / 2 : ℝ) ^ k / 4 := by
  push_cast
  rw [cast_logTruncation, cast_logTruncation]
  norm_num only [Rat.cast_ofNat]
  have H := abs_logb_sub_truncation_ratio (z := (z : ℝ)) (by exact_mod_cast hz)
    (by exact_mod_cast hz') (M := k + 6) (by omega)
  rw [pow_add] at H
  norm_num at H
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

private theorem oddTerm_den_dvd (x : ℚ) (j : ℕ) (hj : 0 < j) :
    (x ^ j / (j : ℚ)).den ∣ x.den ^ j * j := by
  rw [div_eq_mul_inv]
  have hden : ((j : ℚ)⁻¹).den = j := by simp [Rat.den_inv, hj.ne']
  simpa only [Rat.den_pow, hden] using Rat.mul_den_dvd (x ^ j) (j : ℚ)⁻¹

/-- Common denominator for all partial sums of `logTruncation z` up to order `M`. -/
theorem logTruncation_den_dvd {m M : ℕ} (hm : m ≤ M) (z : ℚ) :
    (logTruncation z m).den ∣
      ((z - 1) / (z + 1)).den ^ (2 * M) * (2 * M).factorial := by
  let x := (z - 1) / (z + 1)
  let d := x.den ^ (2 * M) * (2 * M).factorial
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * (i : ℚ) + 1)
  have H : (∑ i ∈ Finset.range m, f i).den ∣ d := by
    apply Cslib.ForMathlib.Rat.sum_den_dvd
    intro i hi
    have hle : 2 * i + 1 ≤ 2 * M := by have := Finset.mem_range.mp hi; omega
    have hterm := oddTerm_den_dvd x (2 * i + 1) (by omega)
    push_cast at hterm
    exact hterm.trans (Nat.mul_dvd_mul (pow_dvd_pow _ hle) (Nat.dvd_factorial (by omega) hle))
  apply Dvd.dvd.trans (Rat.mul_den_dvd (2 : ℚ) (∑ i ∈ Finset.range m, f i))
  simpa only [show (2 : ℚ).den = 1 by decide, one_mul] using H

private theorem logTruncation_nonneg_le {z : ℚ} (hz : 1 ≤ z) (M : ℕ) :
    0 ≤ logTruncation z M ∧ logTruncation z M ≤ 2 * (M : ℚ) := by
  let x := (z - 1) / (z + 1)
  have hpos : 0 < z + 1 := by linarith
  have hx₀ : 0 ≤ x := div_nonneg (by linarith) hpos.le
  have hx₁ : x ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hs : ∑ i ∈ Finset.range M, x ^ (2 * i + 1) / (2 * (i : ℚ) + 1) ≤ (M : ℚ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range M, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        apply (div_le_one (by positivity)).2
        have hp : x ^ (2 * i + 1) ≤ 1 := pow_le_one₀ hx₀ hx₁
        linarith [show (0 : ℚ) ≤ i by positivity]
      _ = _ := by simp
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ =>
      div_nonneg (pow_nonneg hx₀ _) (by positivity)))
  · exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Polynomial binary-size bound for every partial sum of `logTruncation z` up to order `M`. -/
theorem logTruncation_bitSize {z : ℚ} (hz : 1 ≤ z) {m M : ℕ} (hm : m ≤ M) :
    let w := (z - 1) / (z + 1)
    let B := 2 * M * (2 * M + w.den.size) + 2 * M + 1
    (logTruncation z m).den.size ≤ B ∧ (logTruncation z m).num.natAbs.size ≤ B := by
  let w := (z - 1) / (z + 1)
  let s := 2 * M
  let D := w.den ^ s * s.factorial
  let e := s * (s + w.den.size)
  have hdpos : 0 < D := Nat.mul_pos (pow_pos w.den_pos _) (Nat.factorial_pos _)
  have hden : (logTruncation z m).den ≤ D :=
    Nat.le_of_dvd hdpos (logTruncation_den_dvd hm z)
  have hpow : D ≤ 2 ^ e := by
    calc
      D ≤ (2 ^ w.den.size) ^ s * (2 ^ s) ^ s :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
          ((Nat.factorial_le_pow s).trans
            (Nat.pow_le_pow_left (show s < 2 ^ s from Nat.lt_two_pow_self).le _))
      _ = _ := by simp [e, ← pow_mul, ← pow_add]; ring
  obtain ⟨hlo, hup⟩ := logTruncation_nonneg_le hz m
  have hup' : logTruncation z m ≤ (s : ℚ) := by
    dsimp [s]; push_cast; exact hup.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hm)
  have hnum : (logTruncation z m).num.natAbs ≤ s * D :=
    (Cslib.ForMathlib.Rat.numerator_le_mul_den hlo hup').trans (Nat.mul_le_mul_left _ hden)
  have hmax : s * D ≤ 2 ^ (e + s) := by
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul hpow (show s < 2 ^ s from Nat.lt_two_pow_self).le
  change (logTruncation z m).den.size ≤ e + s + 1 ∧
    (logTruncation z m).num.natAbs.size ≤ e + s + 1
  constructor
  · exact (Nat.size_le_size (hden.trans hpow)).trans (by rw [Nat.size_pow]; omega)
  · simpa only [Nat.size_pow] using Nat.size_le_size (hnum.trans hmax)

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
    cases test (2 * (dyadicSearch test k).1 + 1) (k + 1) <;> simp_all <;> omega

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
    let p := (dyadicSearch (dyadicTest s) k).1
    change (p : K) ≤ 2 ^ k * s ∧ 2 ^ k * s ≤ (p : K) + 1 at ih
    rw [dyadicSearch]
    change (((2 * p + (dyadicTest s (2 * p + 1) (k + 1)).toNat : ℕ) : K) ≤ 2 ^ (k + 1) * s) ∧
      2 ^ (k + 1) * s ≤ ((2 * p + (dyadicTest s (2 * p + 1) (k + 1)).toNat : ℕ) : K) + 1
    by_cases hm : ((2 * p + 1 : ℕ) : K) ≤ 2 ^ (k + 1) * s
    · have hb : dyadicTest s (2 * p + 1) (k + 1) = true := decide_eq_true hm
      simp only [hb, Bool.toNat_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        pow_succ] at hm ⊢
      constructor <;> nlinarith [ih.1, ih.2]
    · have hb : dyadicTest s (2 * p + 1) (k + 1) = false := decide_eq_false hm
      simp only [hb, Bool.toNat_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        pow_succ, Nat.cast_zero] at hm ⊢
      constructor <;> nlinarith [ih.1, ih.2]

private theorem truncationRatio_bounds {z : ℚ} (hz : 1 ≤ z) (hz' : z ≤ 2)
    {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ logTruncation z M / logTruncation (2 : ℚ) M ∧
      logTruncation z M / logTruncation (2 : ℚ) M ≤ 1 := by
  have hcast := cast_logTruncation (2 : ℚ) M
  norm_num only [Rat.cast_ofNat] at hcast
  have hpos := two_thirds_le_logTruncation_two hM
  rw [← hcast] at hpos
  have hn : 0 < logTruncation (2 : ℚ) M := by
    exact_mod_cast (show 0 < ((logTruncation (2 : ℚ) M : ℚ) : ℝ) by linarith)
  have hx₀ : 0 ≤ (z - 1) / (z + 1) := div_nonneg (by linarith) (by linarith)
  have hx₁ : (z - 1) / (z + 1) ≤ ((2 : ℚ) - 1) / (2 + 1) := by
    apply (div_le_iff₀ (by linarith : 0 < z + 1)).2
    linarith
  constructor
  · apply div_nonneg _ hn.le
    unfold logTruncation
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ =>
      div_nonneg (pow_nonneg hx₀ _) (by positivity)))
  · apply (div_le_one hn).2
    unfold logTruncation
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₀ hx₁ _) (by positivity)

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
  change (p : ℚ) ≤ 2 ^ (k + 2) * s at hl
  change 2 ^ (k + 2) * s ≤ (p : ℚ) + 1 at hu
  have hl' : (p : ℝ) ≤ d * (s : ℝ) := by dsimp only [d]; exact_mod_cast hl
  have hu' : d * (s : ℝ) ≤ (p : ℝ) + 1 := by dsimp only [d]; exact_mod_cast hu
  have hb : |(p : ℝ) / d - (s : ℝ)| ≤ 1 / d := by
    have lo := (div_le_iff₀ hd).2 (mul_comm d (s : ℝ) ▸ hl')
    rw [abs_of_nonpos (sub_nonpos.mpr lo), show -((p : ℝ) / d - (s : ℝ)) =
      (d * (s : ℝ) - (p : ℝ)) / d by field_simp; ring, div_le_div_iff_of_pos_right hd]
    linarith
  have HE := abs_rational_logbTruncation hz hz' k
  have he : 1 / d = (1 / 2 : ℝ) ^ k / 4 := by
    dsimp [d]; rw [pow_add, one_div_pow]; ring
  change |(p : ℝ) / d - Real.logb 2 (z : ℝ)| < _
  calc
    _ ≤ |(p : ℝ) / d - (s : ℝ)| + |(s : ℝ) - Real.logb 2 (z : ℝ)| := abs_sub_le _ _ _
    _ < 1 / d + (1 / 2 : ℝ) ^ k / 4 := add_lt_add_of_le_of_lt hb HE
    _ = _ := by rw [he]; ring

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
  calc
    (2 : ℝ) ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
      rw [mul_sub, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_sub_cancel, mul_one]
    _ ≤ 2 ^ a * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
    _ ≤ 2 * (b - a) := mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr hab)

private lemma abs_rpow_two_sub_le {a b d : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : d ≤ 1) (h : |a - b| ≤ d) : |(2 : ℝ) ^ a - 2 ^ b| ≤ 2 * d := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
    rw [abs_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hab)), neg_sub]
    linarith [rpow_two_sub_le hab ha (h.trans hd)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hba))]
    linarith [rpow_two_sub_le hba hb (h.trans hd)]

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
  have hd₀ : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  have hd₁ : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hcv : clip B v ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans hv)
  have hcw : clip B w ≤ d := by
    have h := (abs_le.mp hclip).2
    linarith
  have hw : w ≤ B := by
    by_contra h
    push Not at h
    have : B ≤ clip B w := by
      unfold clip
      rw [min_eq_right h.le]
      exact le_max_right _ _
    linarith
  have he := abs_rpow_two_sub_le (hcw.trans hd₁) (hcv.trans (by norm_num)) hd₁ hclip
  have hw' := clip_rpow_error hw
  have hv' := clip_rpow_error (hv.trans (by linarith : 0 ≤ B))
  have first := abs_sub_le ((2 : ℝ) ^ w) (2 ^ clip B w) (2 ^ clip B v)
  have second := abs_sub_le ((2 : ℝ) ^ w) (2 ^ clip B v) (2 ^ v)
  rw [abs_sub_comm ((2 : ℝ) ^ v)] at hv'
  change |(2 : ℝ) ^ w - 2 ^ v| ≤ 8 * d
  linarith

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
    have hc' : c ≤ 1 := hnorm j hj0
    let e (i : ι) := c * (sign i * ((2 : ℝ) ^ (compressed i - compressed j) -
      2 ^ (orig i - orig j)))
    have he (i : ι) : |e i| ≤ 8 * 2 ^ (-B) := by
      by_cases hi : sign i = 0
      · simp only [e, hi, zero_mul, mul_zero, abs_zero]
        positivity
      · have hv : orig i - orig j ≤ 0 :=
          sub_nonpos.mpr (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        have h := rpow_error_of_clipped_log hB hv (hclip i j hi hj0)
        calc
          |e i| = c * (|sign i| * |(2 : ℝ) ^ (compressed i - compressed j) -
              2 ^ (orig i - orig j)|) := by simp only [e, abs_mul, abs_of_nonneg hc]
          _ ≤ 1 * (1 * (8 * 2 ^ (-B))) := by gcongr; exact hsign i
          _ = 8 * 2 ^ (-B) := by ring
    have hzero : ∑ i, sign i * (2 : ℝ) ^ (orig i - orig j) = 0 := by
      simp_rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), ← mul_div_assoc]
      rw [← Finset.sum_div, horth, zero_div]
    have hrep (i : ι) : sign i * (scale * (2 : ℝ) ^ compressed i) =
        e i + c * (sign i * 2 ^ (orig i - orig j)) := by
      have hpow : (2 : ℝ) ^ compressed j * 2 ^ (compressed i - compressed j) =
          2 ^ compressed i := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), add_sub_cancel]
      dsimp only [e, c]
      linear_combination sign i * scale * (-hpow)
    calc
      |∑ i, sign i * (scale * (2 : ℝ) ^ compressed i)| = |∑ i, e i| := by
        simp_rw [hrep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ
          (fun i => sign i * (2 : ℝ) ^ (orig i - orig j)) c, hzero, mul_zero, add_zero]
      _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, 8 * (2 : ℝ) ^ (-B) := Finset.sum_le_sum (fun i _ => he i)
      _ = 8 * Fintype.card ι * (2 : ℝ) ^ (-B) := by simp; ring
  · have hall (i : ι) : sign i = 0 := by
      by_contra hi
      exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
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
  let a := pricedMinorRow row f t
  change |‖a‖⁻¹ * a i| ≤ 1
  rw [mul_comm, ← div_eq_mul_inv, abs_div, abs_of_nonneg (norm_nonneg _)]
  by_cases h : ‖a‖ = 0
  · simp [h]
  · apply (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).2
    exact norm_le_pi_norm a i

private lemma signed_logb_reconstruct (x : ℝ) :
    (sign x : ℝ) * (2 : ℝ) ^ (Real.logb 2 |x|) = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (abs_pos.mpr h), sign_mul_abs]

private lemma abs_coe_sign_bound (s : SignType) : |(s : ℝ)| ≤ 1 := by
  cases s <;> norm_num [SignType.cast]

private lemma abs_coe_sign_one (s : SignType) (h : (s : ℝ) ≠ 0) : |(s : ℝ)| = 1 := by
  cases s <;> norm_num [SignType.cast] at *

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
  have hscale : 0 ≤ scale := mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (inv_nonneg.mpr (norm_nonneg _))
  have hnonzero (i : ι) (h : σ i ≠ 0) : a i * b i ≠ 0 := by
    intro h'
    simp [σ, h'] at h
  have hprod (i : ι) : normalizedMinorRow a f t i * normalizedMinorRow b g (-t) i =
      σ i * (scale * (2 : ℝ) ^ (f i + g i)) := by
    have hpow : (2 : ℝ) ^ (f i + g i) = 2 ^ (f i - t i) * 2 ^ (g i - -t i) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      congr 1
      ring
    simp only [normalizedMinorRow, pricedMinorRow, Pi.neg_apply, σ, scale, sign_mul,
      SignType.coe_mul, hpow]
    ring
  have hnorm (i : ι) (hi : σ i ≠ 0) : scale * (2 : ℝ) ^ (f i + g i) ≤ 1 := by
    have h := mul_le_mul (abs_normalizedMinorRow_le_one a f t i)
      (abs_normalizedMinorRow_le_one b g (-t) i) (abs_nonneg _) zero_le_one
    rw [← abs_mul, hprod, abs_mul, abs_coe_sign_one (sign (a i * b i)) hi,
      abs_of_nonneg (mul_nonneg hscale (Real.rpow_nonneg (by norm_num) _)), one_mul, one_mul] at h
    exact h
  have horig (i : ι) : σ i * (2 : ℝ) ^ (Real.logb 2 |a i| + Real.logb 2 |b i|) =
      a i * b i := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    change (sign (a i * b i) : ℝ) * _ = _
    rw [sign_mul, SignType.coe_mul]
    calc
      _ = ((sign (a i) : ℝ) * 2 ^ Real.logb 2 |a i|) *
          ((sign (b i) : ℝ) * 2 ^ Real.logb 2 |b i|) := by ring
      _ = a i * b i := by rw [signed_logb_reconstruct, signed_logb_reconstruct]
  simp_rw [hprod]
  refine almostOrthogonal_of_clipped_ratios
    (fun i => Real.logb 2 |a i| + Real.logb 2 |b i|) (fun i => f i + g i) σ B scale
    hB hscale (fun i => abs_coe_sign_bound (sign (a i * b i))) ?_ hnorm ?_
  · simpa only [horig] using horth
  · exact fun i j hi hj => hclip i j (hnonzero i hi) (hnonzero j hj)

/-- Rounding error for an inner product of unit-cube vectors. -/
theorem dotProduct_rounding_error {ι : Type*} [Fintype ι] (a b a' b' : ι → ℝ)
    (ea eb : ℝ) (ha : ∀ i, |a' i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (ha' : ∀ i, |a' i - a i| ≤ ea) (hb' : ∀ i, |b' i - b i| ≤ eb) :
    |(∑ i, a' i * b' i) - ∑ i, a i * b i| ≤ Fintype.card ι * (ea + eb) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |a' i * b' i - a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (ea + eb) := by
      apply Finset.sum_le_sum
      intro i _
      have h : a' i * b' i - a i * b i = (a' i - a i) * b i + a' i * (b' i - b i) := by ring
      rw [h]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)).trans
        ((mul_one _).le.trans (ha' i))) ((mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)).trans
        ((one_mul _).le.trans (hb' i)))
    _ = _ := by simp [mul_add]

private theorem intForm_fourTerms {κ : Type*} [Fintype κ] (p q r s : κ) :
    ∃ a : κ → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 ∧ ∀ x : κ → ℝ,
      intForm a x = (x p + x q) - (x r + x s) := by
  classical
  let u (j i : κ) : ℤ := if i = j then 1 else 0
  have hu (j : κ) : ∑ i, |(u j i : ℝ)| = 1 := by simp [u, apply_ite]
  have he (j : κ) (x : κ → ℝ) : ∑ i, (u j i : ℝ) * x i = x j := by
    simp [u, apply_ite, ite_mul]
  let a (i : κ) := (u p i + u q i) - (u r i + u s i)
  refine ⟨a, ?_, fun x => ?_⟩
  · calc
      _ ≤ ∑ i, (|(u p i : ℝ)| + |(u q i : ℝ)| + (|(u r i : ℝ)| + |(u s i : ℝ)|)) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [a, Int.cast_sub, Int.cast_add]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ = 4 := by simp only [Finset.sum_add_distrib, hu]; norm_num
  · simp only [intForm, a, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, he]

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
