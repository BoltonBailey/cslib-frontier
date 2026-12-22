/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Discrete-Laplace histograms and counting-query release

Releasing a histogram over a finite data universe `X` by adding independent discrete Laplace noise
to each bin achieves pure `(ε, 0)`-differential privacy with `ℓ∞` error `O(log (|X| / β) / (ε n))`
([Vadhan2016, §2.3, Proposition 2.8, p. 19]). Evaluating any finite family `q : Q → X → ℝ` of
bounded counting queries (`|q j y| ≤ 1`) on the noisy histogram answers all queries simultaneously
within the unconditional Bernstein error `(2 / (ε n)) · (√(8 |X| L) + 4 L)` where
`L = log (2 |Q| / β)` (`discreteLaplaceCountingQueries_accuracy`). In the regime
`log (2 |Q| / β) ≤ |X|` this simplifies to `14 √(|X| · log (2 |Q| / β)) / (ε n)`
(`discreteLaplaceCountingQueries_accuracy_sqrt`, a conditional discrete analogue of
[Vadhan2016, §2.3, Theorem 2.9, p. 20] for arbitrary indexed bounded families).

This module builds both mechanisms on top of `discreteLaplace` (`DiscreteLaplace.lean`),
`Histogram` / `HistogramAdjacent` / `rowCount` (`Histogram.lean`), and `PMF.piFintype`:

* **Sub-exponential MGF and Bernstein concentration for discrete Laplace noise:** the exact MGF of
  `twoSidedGeometric α` is `(1 - α)² / ((1 - α exp λ)(1 - α exp (-λ)))` for `α exp |λ| < 1`
  (`tsum_twoSidedGeometric_mul_exp`). Comparing `(exp x + exp (-x) - 2) / x²` at `|λ|` and `1 / t`
  shows that `discreteLaplace t` has MGF at most `(1 - (t λ)²)⁻¹` for `|λ| < 1 / t`
  (`discreteLaplace_mgf_le_inv`)—bounded above by the continuous Laplace MGF, with equality at
  `λ = 0`—and hence at most `exp (2 t² λ²)` for `|λ| ≤ 1 / (2 t)` (`discreteLaplace_mgf_le_exp`).
  For independent draws `z ~ PMF.piFintype (fun _ : X => discreteLaplace t ht)` and weights
  `|w y| ≤ 1` with `∑ y, w y ^ 2 ≤ V`, Chernoff's method gives
  `Pr[t (√(8 V L) + 4 L) < |∑ y, w y · z y|] ≤ 2 exp (-L)` for every `L ≥ 0`
  (`piFintype_discreteLaplace_abs_sum_gt_le`).
* **Discrete-Laplace histogram mechanism ([Vadhan2016, §2.3, Proposition 2.8, p. 19]):**
  `discreteLaplaceHistogram t ht h` adds independent `discreteLaplace t ht` noise to each bin
  `h y`. It is `(1 / t, 0)`-private under `HistogramAdjacent`
  (`differentiallyPrivate_discreteLaplaceHistogram`) and `(2 / t, 0)`-private under
  `HammingAdjacent` via `rowCount` (`differentiallyPrivate_discreteLaplaceHistogram_rowCount`).
  Setting `t = 2 / ε` and normalizing by `n = |ι|` gives `discreteLaplacePointQueries`, which is
  `(ε, 0)`-private (`differentiallyPrivate_discreteLaplacePointQueries`) and answers all point
  queries within `2 log (2 |X| / β) / (ε n)` except with probability at most `β`
  (`discreteLaplacePointQueries_accuracy`).
* **Counting-query release via the noisy histogram ([Vadhan2016, §2.3, Theorem 2.9, p. 20]):**
  post-processing `discreteLaplacePointQueries` by `a ↦ fun j => ∑ y, a y * q j y` gives
  `discreteLaplaceCountingQueries`, which inherits `(ε, 0)`-privacy
  (`differentiallyPrivate_discreteLaplaceCountingQueries`) and answers any finite family
  `q : Q → X → ℝ` with `|q j y| ≤ 1` within the unconditional Bernstein bound
  `(2 / (ε n)) · (√(8 |X| L) + 4 L)` where `L = log (2 |Q| / β)`
  (`discreteLaplaceCountingQueries_accuracy`). This simplifies to
  `14 √(|X| · log (2 |Q| / β)) / (ε n)` under the explicit regime condition `log (2 |Q| / β) ≤ |X|`
  (`discreteLaplaceCountingQueries_accuracy_sqrt`).

## Main definitions

* `Cslib.Privacy.discreteLaplaceHistogram`: unnormalized noisy histogram in `PMF (X → ℤ)`.
* `Cslib.Privacy.discreteLaplacePointQueries`: normalized `(ε, 0)`-private histogram for
  `HammingAdjacent` (`PMF (X → ℝ)`).
* `Cslib.Privacy.discreteLaplaceHistogramQueries`: linear queries evaluated on
  `discreteLaplaceHistogram`.
* `Cslib.Privacy.discreteLaplaceCountingQueries`: normalized counting queries evaluated on
  `discreteLaplacePointQueries`.

## Main results

* `Cslib.Privacy.tsum_twoSidedGeometric_mul_exp`, `Cslib.Privacy.discreteLaplace_mgf_le_inv`,
  `Cslib.Privacy.discreteLaplace_mgf_le_exp`: MGF bounds for discrete Laplace noise.
* `Cslib.Privacy.piFintype_discreteLaplace_abs_sum_gt_le`: Bernstein concentration for weighted
  sums of independent discrete Laplace noise.
* `Cslib.Privacy.differentiallyPrivate_discreteLaplaceHistogram`,
  `Cslib.Privacy.differentiallyPrivate_discreteLaplacePointQueries`,
  `Cslib.Privacy.discreteLaplaceHistogram_accuracy`,
  `Cslib.Privacy.discreteLaplacePointQueries_accuracy`: [Vadhan2016, Proposition 2.8].
* `Cslib.Privacy.differentiallyPrivate_discreteLaplaceCountingQueries`,
  `Cslib.Privacy.discreteLaplaceHistogramQueries_accuracy`,
  `Cslib.Privacy.discreteLaplaceCountingQueries_accuracy`,
  `Cslib.Privacy.discreteLaplaceCountingQueries_accuracy_sqrt`: [Vadhan2016, Theorem 2.9].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §2.3 Proposition 2.8 (p. 19)
  and Theorem 2.9 (p. 20) of the August 9, 2016 tutorial manuscript.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section MGF

/-- Exact moment-generating function of `twoSidedGeometric α`: for `α ∈ [0, 1)` and `λ : ℝ` with
`α * exp |λ| < 1`,
`∑' z : ℤ, (twoSidedGeometric α z).toReal * exp (λ * z) = (1 - α)² / ((1 - α e^λ)(1 - α e^{-λ}))`.
-/
theorem hasSum_twoSidedGeometric_mul_exp {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {lam : ℝ}
    (hlam : α * Real.exp |lam| < 1) :
    HasSum (fun z : ℤ => (twoSidedGeometric α h0 h1 z).toReal * Real.exp (lam * z))
      ((1 - α) ^ 2 / ((1 - α * Real.exp lam) * (1 - α * Real.exp (-lam)))) := by
  set C : ℝ := (1 - α) / (1 + α)
  set a : ℝ := α * Real.exp lam
  set b : ℝ := α * Real.exp (-lam)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha1 : a < 1 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (le_abs_self lam)) h0).trans_lt hlam
  have hb1 : b < 1 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_abs lam)) h0).trans_lt hlam
  have hC0 : 0 ≤ C := div_nonneg (by linarith) (by linarith)
  have hterm (z : ℤ) : (twoSidedGeometric α h0 h1 z).toReal * Real.exp (lam * z) =
      C * (α ^ z.natAbs * Real.exp (lam * z)) := by
    rw [twoSidedGeometric_apply, ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg h0 _)),
      mul_assoc]
  have hpos : HasSum (fun n : ℕ => C * (α ^ (n : ℤ).natAbs * Real.exp (lam * ((n : ℤ) : ℝ))))
      (C * (1 - a)⁻¹) := by
    convert (hasSum_geometric_of_lt_one ha0 ha1).mul_left C using 1
    funext n
    rw [Int.natAbs_natCast, Int.cast_natCast, mul_pow, ← Real.exp_natCast_mul, mul_comm (n : ℝ) lam]
  have hneg : HasSum
      (fun n : ℕ => C * (α ^ (-((n : ℤ) + 1)).natAbs * Real.exp (lam * ((-((n : ℤ) + 1) : ℤ) : ℝ))))
      (C * (b * (1 - b)⁻¹)) := by
    convert ((hasSum_geometric_of_lt_one hb0 hb1).mul_left b).mul_left C using 1
    funext n
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [hn, show lam * ((-((n : ℤ) + 1) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (-lam) by push_cast; ring,
      Real.exp_natCast_mul, ← mul_pow, pow_succ']
  have hsum := HasSum.of_nat_of_neg_add_one
    (f := fun z : ℤ => C * (α ^ z.natAbs * Real.exp (lam * z))) hpos hneg
  have hab : a * b = α ^ 2 := by
    calc a * b = α * α * (Real.exp lam * Real.exp (-lam)) := by ring
      _ = α ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, sq]
  have h1a : 1 - a ≠ 0 := by linarith
  have h1b : 1 - b ≠ 0 := by linarith
  have h1α : 1 + α ≠ 0 := by linarith
  have hfrac : (1 - a)⁻¹ + b * (1 - b)⁻¹ = (1 - α ^ 2) / ((1 - a) * (1 - b)) := by
    field_simp
    linear_combination -hab
  convert hsum.congr_fun hterm using 1
  rw [← mul_add, hfrac]
  simp only [C]
  field_simp
  ring

/-- Exact `tsum` form of the MGF of `twoSidedGeometric α`. -/
theorem tsum_twoSidedGeometric_mul_exp {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {lam : ℝ}
    (hlam : α * Real.exp |lam| < 1) :
    ∑' z : ℤ, (twoSidedGeometric α h0 h1 z).toReal * Real.exp (lam * z) =
      (1 - α) ^ 2 / ((1 - α * Real.exp lam) * (1 - α * Real.exp (-lam))) :=
  (hasSum_twoSidedGeometric_mul_exp h0 h1 hlam).tsum_eq

private theorem hasSum_exp_add_exp_neg_sub_two_div_sq {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun i : ℕ => 2 * (x ^ (2 * i) / ((2 * (i + 1)).factorial : ℝ)))
      ((Real.exp x + Real.exp (-x) - 2) / x ^ 2) := by
  have hshift : HasSum (fun i : ℕ => x ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ))
      (Real.cosh x - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr x.hasSum_cosh
  have hdiv : HasSum (fun i : ℕ => x ^ (2 * i) / ((2 * (i + 1)).factorial : ℝ))
      ((Real.cosh x - 1) / x ^ 2) := by
    convert hshift.div_const (x ^ 2) using 1
    funext i
    rw [mul_add, pow_add]
    field_simp
  convert hdiv.mul_left 2 using 1
  rw [Real.cosh_eq]
  ring

/-- The moment-generating function of `discreteLaplace t` is bounded above by the continuous Laplace
MGF `(1 - (t * lam)²)⁻¹` for every `|lam| < 1 / t` (with equality at `lam = 0`). -/
theorem discreteLaplace_mgf_le_inv (t : ℝ) (ht : 0 < t) {lam : ℝ} (hlam : |lam| < 1 / t) :
    ∑' z : ℤ, (discreteLaplace t ht z).toReal * Real.exp (lam * z) ≤
      (1 - (t * lam) ^ 2)⁻¹ := by
  set s : ℝ := 1 / t
  have hs : 0 < s := by positivity
  set α : ℝ := Real.exp (-s)
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hαlam : α * Real.exp |lam| < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have htsum : ∑' z : ℤ, (discreteLaplace t ht z).toReal * Real.exp (lam * z) =
      (1 - α) ^ 2 / ((1 - α * Real.exp lam) * (1 - α * Real.exp (-lam))) := by
    rw [discreteLaplace_eq_twoSidedGeometric t ht]
    simpa only [α, s, neg_div] using tsum_twoSidedGeometric_mul_exp hα0.le hα1 hαlam
  rw [htsum]
  have hnum : (1 - α) ^ 2 = α * (Real.exp s + Real.exp (-s) - 2) := by
    have hmul : α * Real.exp s = 1 := by simp [α, ← Real.exp_add]
    have hα_eq : α = Real.exp (-s) := rfl
    nlinarith [hmul, hα_eq]
  have hgs : 0 < Real.exp s + Real.exp (-s) - 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hα1.ne')]
  have hden : (1 - α * Real.exp lam) * (1 - α * Real.exp (-lam)) =
      α * ((Real.exp s + Real.exp (-s) - 2) - (Real.exp lam + Real.exp (-lam) - 2)) := by
    have h1 : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add]; simp
    linear_combination hnum + α ^ 2 * h1
  have hratio : Real.exp lam + Real.exp (-lam) - 2 ≤
      (t * lam) ^ 2 * (Real.exp s + Real.exp (-s) - 2) := by
    rcases eq_or_ne lam 0 with rfl | hne
    · simp; norm_num
    · have habs : 0 < |lam| := abs_pos.mpr hne
      have hx := hasSum_exp_add_exp_neg_sub_two_div_sq habs.ne'
      have hy := hasSum_exp_add_exp_neg_sub_two_div_sq hs.ne'
      have hmono : (Real.exp |lam| + Real.exp (-|lam|) - 2) / |lam| ^ 2 ≤
          (Real.exp s + Real.exp (-s) - 2) / s ^ 2 := by
        rw [← hx.tsum_eq, ← hy.tsum_eq]
        exact hx.summable.tsum_le_tsum (fun i => by gcongr) hy.summable
      have heven : Real.exp |lam| + Real.exp (-|lam|) - 2 = Real.exp lam + Real.exp (-lam) - 2 := by
        rcases le_total 0 lam with h0 | h0
        · simp [abs_of_nonneg h0]
        · simp [abs_of_nonpos h0, add_comm]
      rw [heven, sq_abs] at hmono
      have hmul := mul_le_mul_of_nonneg_right hmono (sq_nonneg lam)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hne)] at hmul
      refine hmul.trans_eq ?_
      simp only [s]
      field_simp
  have htl : (t * lam) ^ 2 < 1 := by
    have h1 : |t * lam| < 1 := by
      rw [abs_mul, abs_of_pos ht]
      exact (lt_div_iff₀' ht).mp hlam
    nlinarith [sq_abs (t * lam), abs_nonneg (t * lam)]
  have hden_pos : 0 < (Real.exp s + Real.exp (-s) - 2) - (Real.exp lam + Real.exp (-lam) - 2) := by
    nlinarith
  rw [hnum, hden, mul_div_mul_left _ _ hα0.ne', div_le_iff₀ hden_pos,
    inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- Sub-exponential MGF bound for `discreteLaplace t`: for every `|lam| ≤ 1 / (2 * t)`,
`∑' z : ℤ, (discreteLaplace t ht z).toReal * exp (lam * z) ≤ exp (2 * t² * lam²)`. -/
theorem discreteLaplace_mgf_le_exp (t : ℝ) (ht : 0 < t) {lam : ℝ} (hlam : |lam| ≤ 1 / (2 * t)) :
    ∑' z : ℤ, (discreteLaplace t ht z).toReal * Real.exp (lam * z) ≤
      Real.exp (2 * t ^ 2 * lam ^ 2) := by
  have hlt : |lam| < 1 / t := hlam.trans_lt (by
    rw [div_lt_div_iff₀ (by positivity) ht]
    linarith)
  have hu : (t * lam) ^ 2 ≤ 1 / 4 := by
    have h1 : |t * lam| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht]
      calc t * |lam| ≤ t * (1 / (2 * t)) := mul_le_mul_of_nonneg_left hlam ht.le
        _ = 1 / 2 := by field_simp
    nlinarith [sq_abs (t * lam), abs_nonneg (t * lam)]
  have hinv : (1 - (t * lam) ^ 2)⁻¹ ≤ 1 + 2 * (t * lam) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [sq_nonneg (t * lam)]
  calc ∑' z : ℤ, (discreteLaplace t ht z).toReal * Real.exp (lam * z)
      ≤ (1 - (t * lam) ^ 2)⁻¹ := discreteLaplace_mgf_le_inv t ht hlt
    _ ≤ 1 + 2 * (t * lam) ^ 2 := hinv
    _ ≤ Real.exp (2 * (t * lam) ^ 2) := by linarith [Real.add_one_le_exp (2 * (t * lam) ^ 2)]
    _ = Real.exp (2 * t ^ 2 * lam ^ 2) := by congr 1; ring

private theorem tsum_discreteLaplace_mul_exp_ennreal_le (t : ℝ) (ht : 0 < t) {lam : ℝ}
    (hlam : |lam| ≤ 1 / (2 * t)) :
    ∑' z : ℤ, discreteLaplace t ht z * ENNReal.ofReal (Real.exp (lam * z)) ≤
      ENNReal.ofReal (Real.exp (2 * t ^ 2 * lam ^ 2)) := by
  have hlt : |lam| < 1 / t := hlam.trans_lt (by
    rw [div_lt_div_iff₀ (by positivity) ht]
    linarith)
  have hαlam : Real.exp (-1 / t) * Real.exp |lam| < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff, neg_div]
    linarith
  have hsumm : Summable fun z : ℤ => (discreteLaplace t ht z).toReal * Real.exp (lam * z) := by
    rw [discreteLaplace_eq_twoSidedGeometric t ht]
    exact (hasSum_twoSidedGeometric_mul_exp (Real.exp_pos (-1 / t)).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)) hαlam).summable
  have hpt (z : ℤ) : discreteLaplace t ht z * ENNReal.ofReal (Real.exp (lam * z)) =
      ENNReal.ofReal ((discreteLaplace t ht z).toReal * Real.exp (lam * z)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((discreteLaplace t ht).apply_ne_top z)]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hsumm]
  exact ENNReal.ofReal_le_ofReal (discreteLaplace_mgf_le_exp t ht hlam)

private theorem tsum_piFintype_discreteLaplace_exp_sum_le {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (w : X → ℝ) (hw : ∀ y, |w y| ≤ 1) {lam : ℝ}
    (hlam : |lam| ≤ 1 / (2 * t)) :
    ∑' z : X → ℤ, Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht) z *
        ENNReal.ofReal (Real.exp (lam * ∑ y, w y * (z y : ℝ))) ≤
      ENNReal.ofReal (Real.exp (2 * t ^ 2 * lam ^ 2 * ∑ y, w y ^ 2)) := by
  have hrewrite (z : X → ℤ) :
      Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht) z *
        ENNReal.ofReal (Real.exp (lam * ∑ y, w y * (z y : ℝ))) =
      ∏ y : X, discreteLaplace t ht (z y) *
        ENNReal.ofReal (Real.exp ((lam * w y) * (z y : ℝ))) := by
    rw [Probability.PMF.piFintype_apply, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun y _ => by rw [mul_assoc]
  simp_rw [hrewrite]
  rw [Probability.PMF.tsum_prod_fintype (f := fun y a =>
    discreteLaplace t ht a * ENNReal.ofReal (Real.exp ((lam * w y) * (a : ℝ))))]
  calc ∏ y : X, ∑' a : ℤ, discreteLaplace t ht a *
          ENNReal.ofReal (Real.exp ((lam * w y) * (a : ℝ)))
      ≤ ∏ y : X, ENNReal.ofReal (Real.exp (2 * t ^ 2 * (lam * w y) ^ 2)) :=
        Finset.prod_le_prod fun y _ =>
          tsum_discreteLaplace_mul_exp_ennreal_le t ht (by
            rw [abs_mul]
            calc |lam| * |w y| ≤ |lam| * 1 := mul_le_mul_of_nonneg_left (hw y) (abs_nonneg lam)
              _ ≤ 1 / (2 * t) := by linarith)
    _ = ENNReal.ofReal (Real.exp (2 * t ^ 2 * lam ^ 2 * ∑ y, w y ^ 2)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun y _ => by ring

private theorem piFintype_discreteLaplace_sum_gt_le_of_lam {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (w : X → ℝ) (hw : ∀ y, |w y| ≤ 1) {V r lam : ℝ}
    (hV : ∑ y, w y ^ 2 ≤ V) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / (2 * t)) :
    (Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)).toOuterMeasure
        {z | r < ∑ y, w y * (z y : ℝ)} ≤
      ENNReal.ofReal (Real.exp (2 * t ^ 2 * V * lam ^ 2 - lam * r)) := by
  set p := Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)
  have hmarkov : p.toOuterMeasure {z | r < ∑ y, w y * (z y : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-lam * r)) *
        ∑' z : X → ℤ, p z * ENNReal.ofReal (Real.exp (lam * ∑ y, w y * (z y : ℝ))) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : r < ∑ y, w y * (z y : ℝ)
    · rw [Set.indicator_of_mem hz, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      exact le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr
        (Real.one_le_exp_iff.mpr (by nlinarith)))
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hmgf := tsum_piFintype_discreteLaplace_exp_sum_le t ht w hw
    (by rwa [abs_of_nonneg hlam0])
  calc p.toOuterMeasure {z | r < ∑ y, w y * (z y : ℝ)}
      ≤ ENNReal.ofReal (Real.exp (-lam * r)) *
          ENNReal.ofReal (Real.exp (2 * t ^ 2 * lam ^ 2 * ∑ y, w y ^ 2)) :=
        hmarkov.trans (mul_le_mul_right hmgf _)
    _ = ENNReal.ofReal (Real.exp (2 * t ^ 2 * (∑ y, w y ^ 2) * lam ^ 2 - lam * r)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (2 * t ^ 2 * V * lam ^ 2 - lam * r)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hfac : 0 ≤ 2 * t ^ 2 * lam ^ 2 := by positivity
        nlinarith

private theorem piFintype_discreteLaplace_sum_gt_le {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (w : X → ℝ) (hw : ∀ y, |w y| ≤ 1) {V L : ℝ}
    (hV : ∑ y, w y ^ 2 ≤ V) (hL : 0 ≤ L) :
    (Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)).toOuterMeasure
        {z | t * (Real.sqrt (8 * V * L) + 4 * L) < ∑ y, w y * (z y : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hV
  set r := t * (Real.sqrt (8 * V * L) + 4 * L)
  by_cases hregime : V ≤ 2 * L
  · refine (piFintype_discreteLaplace_sum_gt_le_of_lam t ht w hw hV (lam := 1 / (2 * t))
      (by positivity) le_rfl).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hsqrt0 : 0 ≤ Real.sqrt (8 * V * L) := Real.sqrt_nonneg _
    have hexp : 2 * t ^ 2 * V * (1 / (2 * t)) ^ 2 - 1 / (2 * t) * r =
        V / 2 - Real.sqrt (8 * V * L) / 2 - 2 * L := by
      simp only [r]; field_simp; ring
    linarith
  · push Not at hregime
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · simpa using Probability.PMF.toOuterMeasure_le_one _ _
    · have hVpos : 0 < V := by linarith
      set lam := Real.sqrt (L / (2 * V)) / t
      have hlam_le : lam ≤ 1 / (2 * t) := by
        have hsq : L / (2 * V) ≤ (1 / 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hrt : Real.sqrt (L / (2 * V)) ≤ 1 / 2 :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
        rw [div_le_iff₀ ht]
        calc Real.sqrt (L / (2 * V)) ≤ 1 / 2 := hrt
          _ = 1 / (2 * t) * t := by field_simp
      refine (piFintype_discreteLaplace_sum_gt_le_of_lam t ht w hw hV (lam := lam)
        (by positivity) hlam_le).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hterm1 : 2 * t ^ 2 * V * lam ^ 2 = L := by
        simp only [lam, div_pow, Real.sq_sqrt (by positivity : 0 ≤ L / (2 * V))]
        field_simp
      have hterm2 : 2 * L ≤ lam * r := by
        have hmul : Real.sqrt (L / (2 * V)) * Real.sqrt (8 * V * L) = 2 * L := by
          rw [← Real.sqrt_mul (by positivity),
            show L / (2 * V) * (8 * V * L) = (2 * L) ^ 2 by field_simp; ring,
            Real.sqrt_sq (by positivity)]
        have hlr : lam * r = Real.sqrt (L / (2 * V)) * Real.sqrt (8 * V * L) +
            Real.sqrt (L / (2 * V)) * (4 * L) := by
          simp only [lam, r]; field_simp
        nlinarith [Real.sqrt_nonneg (L / (2 * V)), hL]
      linarith

/-- **Bernstein tail for weighted sums of independent discrete Laplace noise:** if
`z ~ PMF.piFintype (fun _ : X => discreteLaplace t ht)` and `w : X → ℝ` satisfies `|w y| ≤ 1`
and `∑ y, w y ^ 2 ≤ V`, then for every `L ≥ 0`,
`Pr[t (√(8 V L) + 4 L) < |∑ y, w y · z y|] ≤ 2 exp (-L)`. -/
theorem piFintype_discreteLaplace_abs_sum_gt_le {X : Type*} [Fintype X]
    (t : ℝ) (ht : 0 < t) (w : X → ℝ) (hw : ∀ y, |w y| ≤ 1) {V L : ℝ}
    (hV : ∑ y, w y ^ 2 ≤ V) (hL : 0 ≤ L) :
    (Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)).toOuterMeasure
        {z | t * (Real.sqrt (8 * V * L) + 4 * L) < |∑ y, w y * (z y : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-L)) := by
  set p := Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)
  set r := t * (Real.sqrt (8 * V * L) + 4 * L)
  have hsub : {z : X → ℤ | r < |∑ y, w y * (z y : ℝ)|} ⊆
      {z | r < ∑ y, w y * (z y : ℝ)} ∪ {z | r < ∑ y, (-w y) * (z y : ℝ)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union, neg_mul, Finset.sum_neg_distrib] at hz ⊢
    exact lt_abs.mp hz
  have hneg_w : ∀ y, |-w y| ≤ 1 := fun y => by simpa [abs_neg] using hw y
  have hneg_V : ∑ y, (-w y) ^ 2 ≤ V := by simpa only [neg_sq] using hV
  calc p.toOuterMeasure {z | r < |∑ y, w y * (z y : ℝ)|}
      ≤ p.toOuterMeasure {z | r < ∑ y, w y * (z y : ℝ)} +
          p.toOuterMeasure {z | r < ∑ y, (-w y) * (z y : ℝ)} :=
        (p.toOuterMeasure.mono hsub).trans
          (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-L)) + ENNReal.ofReal (Real.exp (-L)) :=
        add_le_add (piFintype_discreteLaplace_sum_gt_le t ht w hw hV hL)
          (piFintype_discreteLaplace_sum_gt_le t ht (fun y => -w y) hneg_w hneg_V hL)
    _ = ENNReal.ofReal (2 * Real.exp (-L)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end MGF

section HistogramMechanism

variable {X : Type*} [Fintype X]

/-- **Discrete-Laplace histogram mechanism** ([Vadhan2016, §2.3, Proposition 2.8, p. 19],
unnormalized integer form): adds independent `discreteLaplace t ht` noise to each bin `h y` of a
histogram `h : Histogram X`. -/
noncomputable def discreteLaplaceHistogram (t : ℝ) (ht : 0 < t) (h : Histogram X) :
    PMF (X → ℤ) :=
  Probability.PMF.piFintype fun y => (discreteLaplace t ht).map ((h y : ℤ) + ·)

/-- Pointwise mass formula for `discreteLaplaceHistogram`: the product of shifted discrete Laplace
masses across all bins `y : X`. -/
theorem discreteLaplaceHistogram_apply (t : ℝ) (ht : 0 < t) (h : Histogram X) (r : X → ℤ) :
    discreteLaplaceHistogram t ht h r = ∏ y : X, discreteLaplace t ht (r y - h y) := by
  rw [discreteLaplaceHistogram, Probability.PMF.piFintype_apply]
  exact Finset.prod_congr rfl fun y _ =>
    Probability.PMF.map_apply_eq_of_unique _ (by ring) fun _ _ h' => by omega

/-- `discreteLaplaceHistogram t ht h` is the shift of independent `discreteLaplace t ht` noise by
`h`. -/
theorem discreteLaplaceHistogram_eq_map_piFintype (t : ℝ) (ht : 0 < t) (h : Histogram X) :
    discreteLaplaceHistogram t ht h =
      (Probability.PMF.piFintype fun _ : X => discreteLaplace t ht).map
        fun z y => (h y : ℤ) + z y := by
  ext r
  rw [discreteLaplaceHistogram_apply,
    Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun y => r y - h y)
      (funext fun y => by ring)
      (fun z _ hz => funext fun y => by have := congrFun hz y; omega),
    Probability.PMF.piFintype_apply]

/-- Pointwise likelihood-ratio bound for `discreteLaplaceHistogram` in `ℓ₁` histogram distance. -/
theorem discreteLaplaceHistogram_apply_le (t : ℝ) (ht : 0 < t) (h₁ h₂ : Histogram X) (r : X → ℤ) :
    discreteLaplaceHistogram t ht h₁ r ≤
      ENNReal.ofReal (Real.exp ((histogramL1Dist h₁ h₂ : ℝ) / t)) *
        discreteLaplaceHistogram t ht h₂ r := by
  rw [discreteLaplaceHistogram_apply, discreteLaplaceHistogram_apply]
  have hbin (y : X) : discreteLaplace t ht (r y - h₁ y) ≤
      ENNReal.ofReal (Real.exp ((Nat.dist (h₁ y) (h₂ y) : ℝ) / t)) *
        discreteLaplace t ht (r y - h₂ y) := by
    have hshift : r y - h₁ y + ((h₁ y : ℤ) - h₂ y) = r y - h₂ y := by ring
    have hd : |(((h₁ y : ℤ) - h₂ y : ℤ) : ℝ)| ≤ (Nat.dist (h₁ y) (h₂ y) : ℝ) := by
      have hdist : |(h₁ y : ℝ) - h₂ y| = (Nat.dist (h₁ y) (h₂ y) : ℝ) := by
        unfold Nat.dist
        rcases le_total (h₁ y) (h₂ y) with hle | hle
        · have hleR : (h₁ y : ℝ) ≤ h₂ y := Nat.cast_le.mpr hle
          rw [Nat.sub_eq_zero_of_le hle, zero_add, abs_of_nonpos (sub_nonpos.mpr hleR),
            Nat.cast_sub hle]
          ring
        · have hleR : (h₂ y : ℝ) ≤ h₁ y := Nat.cast_le.mpr hle
          rw [Nat.sub_eq_zero_of_le hle, add_zero, abs_of_nonneg (sub_nonneg.mpr hleR),
            Nat.cast_sub hle]
      cast_linarith [hdist]
    simpa only [hshift] using discreteLaplace_apply_le t ht (r y - h₁ y) ((h₁ y : ℤ) - h₂ y) hd
  calc ∏ y : X, discreteLaplace t ht (r y - h₁ y)
      ≤ ∏ y : X, (ENNReal.ofReal (Real.exp ((Nat.dist (h₁ y) (h₂ y) : ℝ) / t)) *
          discreteLaplace t ht (r y - h₂ y)) :=
        Finset.prod_le_prod fun y _ => hbin y
    _ = (∏ y : X, ENNReal.ofReal (Real.exp ((Nat.dist (h₁ y) (h₂ y) : ℝ) / t))) *
          ∏ y : X, discreteLaplace t ht (r y - h₂ y) := Finset.prod_mul_distrib
    _ = ENNReal.ofReal (Real.exp ((histogramL1Dist h₁ h₂ : ℝ) / t)) *
          ∏ y : X, discreteLaplace t ht (r y - h₂ y) := by
        congr 1
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
          histogramL1Dist, Nat.cast_sum, Finset.sum_div]

/-- **Privacy of the discrete-Laplace histogram under add/remove adjacency:** adding independent
`discreteLaplace (1 / ε)` noise to each bin is `(ε, 0)`-differentially private for
`HistogramAdjacent`. -/
theorem differentiallyPrivate_discreteLaplaceHistogram {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceHistogram (X := X) (1 / ε) (by positivity)) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun h₁ h₂ h12 r => ?_
  have hle := discreteLaplaceHistogram_apply_le (1 / ε) (by positivity) h₁ h₂ r
  refine hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
  rw [div_div_eq_mul_div, div_one]
  cast_nlinarith [show histogramL1Dist h₁ h₂ ≤ 1 from h12, hε]

/-- **Privacy of the discrete-Laplace histogram under row-replacement Hamming adjacency**
([Vadhan2016, §2.3, Proposition 2.8, p. 19]): adding independent `discreteLaplace (2 / ε)` noise to
each bin of `rowCount x` is `(ε, 0)`-differentially private for `HammingAdjacent`. -/
theorem differentiallyPrivate_discreteLaplaceHistogram_rowCount {ι : Type*} [Fintype ι]
    [DecidableEq X] {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => discreteLaplaceHistogram (2 / ε) (by positivity) (rowCount x)) ε 0 := by
  have hhalf : DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceHistogram (X := X) (2 / ε) (by positivity)) (ε / 2) 0 := by
    convert differentiallyPrivate_discreteLaplaceHistogram (X := X) (half_pos hε) using 2
    ring
  simpa only [show 2 * (ε / 2) = ε by ring] using hhalf.comp_rowCount_of_pure (ι := ι)

private theorem toOuterMeasure_exists_le_of_card {α ι : Type*} [Fintype ι] (p : PMF α)
    {β : ℝ} (P : ι → α → Prop)
    (hbound : 0 < Fintype.card ι → β ≤ 2 * (Fintype.card ι : ℝ) →
      ∀ i : ι, p.toOuterMeasure {a | P i a} ≤ ENNReal.ofReal (β / Fintype.card ι)) :
    p.toOuterMeasure {a | ∃ i : ι, P i a} ≤ ENNReal.ofReal β := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have : {a : α | ∃ i : ι, P i a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => hE.elim i
    rw [this]; simp
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hcardR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  by_cases hbig : 2 * (Fintype.card ι : ℝ) < β
  · have h1β : (1 : ℝ) ≤ β := by cast_linarith [hcard, hbig]
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr h1β)
  push Not at hbig
  have hsub : {a : α | ∃ i : ι, P i a} ⊆ ⋃ i ∈ (Finset.univ : Finset ι), {a : α | P i a} :=
    fun _ ⟨i, hi⟩ => Set.mem_biUnion (Finset.mem_univ i) hi
  calc p.toOuterMeasure {a | ∃ i : ι, P i a}
      ≤ ∑ i : ι, p.toOuterMeasure {a | P i a} :=
        (p.toOuterMeasure.mono hsub).trans
          (MeasureTheory.measure_biUnion_finset_le (μ := p.toOuterMeasure) _ _)
    _ ≤ ∑ _i : ι, ENNReal.ofReal (β / Fintype.card ι) :=
        Finset.sum_le_sum fun i _ => hbound hcard hbig i
    _ = ENNReal.ofReal β := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hcardR.ne']

/-- **Uniform `ℓ∞` accuracy of `discreteLaplaceHistogram`** ([Vadhan2016, §2.3, Proposition 2.8,
p. 19], unnormalized form): for every `t > 0`, `β > 0`, and histogram `h : Histogram X`,
`Pr[∃ y : X, t * log (2 * |X| / β) < |out y - h y|] ≤ β`. -/
theorem discreteLaplaceHistogram_accuracy (t : ℝ) (ht : 0 < t) {β : ℝ} (hβ : 0 < β)
    (h : Histogram X) :
    (discreteLaplaceHistogram t ht h).toOuterMeasure
        {out | ∃ y : X, t * Real.log (2 * Fintype.card X / β) < |(out y : ℝ) - h y|} ≤
      ENNReal.ofReal β := by
  refine toOuterMeasure_exists_le_of_card (discreteLaplaceHistogram t ht h) _ fun hX hbig y => ?_
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hX
  set a := t * Real.log (2 * Fintype.card X / β)
  have ha0 : 0 ≤ a := mul_nonneg ht.le (Real.log_nonneg ((one_le_div hβ).mpr hbig))
  rw [discreteLaplaceHistogram_eq_map_piFintype, PMF.toOuterMeasure_map_apply]
  have hpre : (fun z : X → ℤ => fun y' => (h y' : ℤ) + z y') ⁻¹'
        {out | a < |(out y : ℝ) - h y|} =
      (fun z : X → ℤ => z y) ⁻¹' {u : ℤ | a < |(u : ℝ)|} := by
    ext z; simp
  rw [hpre, ← PMF.toOuterMeasure_map_apply, Probability.PMF.piFintype_map_eval]
  refine (discreteLaplace_toOuterMeasure_lt_abs_le t ht ha0).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : 2 * Real.exp (-a / t) = β / Fintype.card X := by
    rw [show -a / t = -Real.log (2 * Fintype.card X / β) by simp only [a]; field_simp,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  exact hexp.le

/-- **Normalized discrete-Laplace histogram mechanism for point queries `Q_pt(X)`**
([Vadhan2016, §2.3, Proposition 2.8, p. 19]): maps a dataset `x : ι → X` to noisy empirical
frequencies `y ↦ (rowCount x y + Lap_ℤ(2 / ε)) / |ι|`. -/
noncomputable def discreteLaplacePointQueries {ι : Type*} [Fintype ι] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) (x : ι → X) : PMF (X → ℝ) :=
  (discreteLaplaceHistogram (2 / ε) (by positivity) (rowCount x)).map
    fun out y => (out y : ℝ) / Fintype.card ι

/-- Specification equation for `discreteLaplacePointQueries`. -/
theorem discreteLaplacePointQueries_eq_map {ι : Type*} [Fintype ι] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) (x : ι → X) :
    discreteLaplacePointQueries ε hε x =
      (discreteLaplaceHistogram (2 / ε) (by positivity) (rowCount x)).map
        fun out y => (out y : ℝ) / Fintype.card ι := by
  rfl

/-- **Privacy of `discreteLaplacePointQueries`** ([Vadhan2016, §2.3, Proposition 2.8, p. 19]):
`discreteLaplacePointQueries ε hε` is `(ε, 0)`-differentially private for `HammingAdjacent`. -/
theorem differentiallyPrivate_discreteLaplacePointQueries {ι : Type*} [Fintype ι] [DecidableEq X]
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (discreteLaplacePointQueries (ι := ι) (X := X) ε hε)
      ε 0 :=
  (differentiallyPrivate_discreteLaplaceHistogram_rowCount hε).map _

/-- **Accuracy of `discreteLaplacePointQueries`** ([Vadhan2016, §2.3, Proposition 2.8, p. 19]):
on any nonempty dataset `x : ι → X` of `n = |ι|` rows, for every `ε > 0` and `β > 0`,
all point queries `y ↦ rowCount x y / n` are answered simultaneously within
`2 * log (2 * |X| / β) / (ε * n)` except with probability at most `β`. -/
theorem discreteLaplacePointQueries_accuracy {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq X]
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (x : ι → X) :
    (discreteLaplacePointQueries ε hε x).toOuterMeasure
        {a | ∃ y : X, 2 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) <
          |a y - (rowCount x y : ℝ) / Fintype.card ι|} ≤
      ENNReal.ofReal β := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteLaplacePointQueries, PMF.toOuterMeasure_map_apply]
  have hpre : (fun out : X → ℤ => fun y => (out y : ℝ) / Fintype.card ι) ⁻¹'
        {a | ∃ y : X, 2 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) <
          |a y - (rowCount x y : ℝ) / Fintype.card ι|} =
      {out | ∃ y : X, (2 / ε) * Real.log (2 * Fintype.card X / β) <
        |(out y : ℝ) - (rowCount x y : ℝ)|} := by
    ext out
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine exists_congr fun y => ?_
    rw [← sub_div, abs_div, abs_of_pos hn,
      show 2 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) =
        ((2 / ε) * Real.log (2 * Fintype.card X / β)) / Fintype.card ι by ring,
      div_lt_div_iff_of_pos_right hn]
  rw [hpre]
  exact discreteLaplaceHistogram_accuracy (2 / ε) (by positivity) hβ (rowCount x)

end HistogramMechanism

section CountingQueries

variable {X Q : Type*} [Fintype X]

/-- Linear queries `q : Q → X → ℝ` evaluated on the noisy integer histogram
`discreteLaplaceHistogram t ht h`. -/
noncomputable def discreteLaplaceHistogramQueries (t : ℝ) (ht : 0 < t) (q : Q → X → ℝ)
    (h : Histogram X) : PMF (Q → ℝ) :=
  (discreteLaplaceHistogram t ht h).map fun out j => ∑ y : X, (out y : ℝ) * q j y

/-- Specification equation for `discreteLaplaceHistogramQueries`. -/
theorem discreteLaplaceHistogramQueries_eq_map (t : ℝ) (ht : 0 < t) (q : Q → X → ℝ)
    (h : Histogram X) :
    discreteLaplaceHistogramQueries t ht q h =
      (discreteLaplaceHistogram t ht h).map fun out j => ∑ y : X, (out y : ℝ) * q j y := by
  rfl

/-- Privacy of `discreteLaplaceHistogramQueries` under add/remove `HistogramAdjacent`. -/
theorem differentiallyPrivate_discreteLaplaceHistogramQueries {ε : ℝ} (hε : 0 < ε)
    (q : Q → X → ℝ) :
    DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceHistogramQueries (1 / ε) (by positivity) q) ε 0 :=
  (differentiallyPrivate_discreteLaplaceHistogram hε).map _

/-- **Uniform accuracy of linear queries on `discreteLaplaceHistogram`** (unnormalized form of
[Vadhan2016, §2.3, Theorem 2.9, p. 20]): for any finite family `q : Q → X → ℝ` with `|q j y| ≤ 1`,
scale `t > 0`, and `β > 0`, with `L = log (2 * |Q| / β)`,
`Pr[∃ j : Q, t * (√(8 |X| L) + 4 L) < |a j - ∑ y, h y * q j y|] ≤ β`. -/
theorem discreteLaplaceHistogramQueries_accuracy [Fintype Q] (t : ℝ) (ht : 0 < t) {β : ℝ}
    (hβ : 0 < β) (q : Q → X → ℝ) (hq : ∀ j y, |q j y| ≤ 1) (h : Histogram X) :
    (discreteLaplaceHistogramQueries t ht q h).toOuterMeasure
        {a | ∃ j : Q, t * (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
            4 * Real.log (2 * Fintype.card Q / β)) < |a j - ∑ y : X, (h y : ℝ) * q j y|} ≤
      ENNReal.ofReal β := by
  set L := Real.log (2 * Fintype.card Q / β)
  set r := t * (Real.sqrt (8 * Fintype.card X * L) + 4 * L)
  rw [discreteLaplaceHistogramQueries, discreteLaplaceHistogram_eq_map_piFintype, PMF.map_comp,
    PMF.toOuterMeasure_map_apply]
  set p := Probability.PMF.piFintype (fun _ : X => discreteLaplace t ht)
  have hpre : ((fun out : X → ℤ => fun j => ∑ y : X, (out y : ℝ) * q j y) ∘
        fun z y => (h y : ℤ) + z y) ⁻¹'
        {a | ∃ j : Q, r < |a j - ∑ y : X, (h y : ℝ) * q j y|} =
      {z : X → ℤ | ∃ j : Q, r < |∑ y : X, q j y * (z y : ℝ)|} := by
    ext z
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq]
    refine exists_congr fun j => ?_
    have hdiff : (∑ y : X, (((h y : ℤ) + z y : ℤ) : ℝ) * q j y) - ∑ y : X, (h y : ℝ) * q j y =
        ∑ y : X, q j y * (z y : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by push_cast; ring
    rw [hdiff]
  rw [hpre]
  refine toOuterMeasure_exists_le_of_card p _ fun hQ hbig j => ?_
  have hQpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr hQ
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  have hq_sq : ∑ y : X, q j y ^ 2 ≤ (Fintype.card X : ℝ) := by
    calc ∑ y : X, q j y ^ 2 ≤ ∑ _y : X, (1 : ℝ) := Finset.sum_le_sum fun y _ => by
            nlinarith [sq_abs (q j y), hq j y, abs_nonneg (q j y)]
      _ = Fintype.card X := by simp
  refine (piFintype_discreteLaplace_abs_sum_gt_le t ht (q j) (hq j) hq_sq hL).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hexp : 2 * Real.exp (-L) = β / Fintype.card Q := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  exact hexp.le

/-- **Counting-query release via the discrete-Laplace histogram** ([Vadhan2016, §2.3, Theorem 2.9,
p. 20]): answers each query `q j : X → ℝ` on a dataset `x : ι → X` by `∑ y, a y * q j y` where
`a ~ discreteLaplacePointQueries ε hε x`. -/
noncomputable def discreteLaplaceCountingQueries {ι : Type*} [Fintype ι] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) (q : Q → X → ℝ) (x : ι → X) : PMF (Q → ℝ) :=
  (discreteLaplacePointQueries ε hε x).map fun a j => ∑ y : X, a y * q j y

/-- Specification equation for `discreteLaplaceCountingQueries`. -/
theorem discreteLaplaceCountingQueries_eq_map {ι : Type*} [Fintype ι] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) (q : Q → X → ℝ) (x : ι → X) :
    discreteLaplaceCountingQueries ε hε q x =
      (discreteLaplacePointQueries ε hε x).map fun a j => ∑ y : X, a y * q j y := by
  rfl

/-- **Privacy of `discreteLaplaceCountingQueries`** ([Vadhan2016, §2.3, Theorem 2.9, p. 20]):
`discreteLaplaceCountingQueries ε hε q` is `(ε, 0)`-differentially private for `HammingAdjacent`.
-/
theorem differentiallyPrivate_discreteLaplaceCountingQueries {ι : Type*} [Fintype ι]
    [DecidableEq X] {ε : ℝ} (hε : 0 < ε) (q : Q → X → ℝ) :
    DifferentiallyPrivate HammingAdjacent (discreteLaplaceCountingQueries (ι := ι) ε hε q) ε 0 :=
  (differentiallyPrivate_discreteLaplacePointQueries hε).map _

private theorem sum_apply_eq_sum_rowCount {ι : Type*} [Fintype ι] [DecidableEq X]
    (f : X → ℝ) (x : ι → X) :
    ∑ i : ι, f (x i) = ∑ y : X, (rowCount x y : ℝ) * f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset X)) (g := x)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, rowCount_apply]

/-- **Accuracy of `discreteLaplaceCountingQueries`** ([Vadhan2016, §2.3, Theorem 2.9, p. 20],
unconditional Bernstein form): for any nonempty dataset `x : ι → X`, finite family
`q : Q → X → ℝ` with `|q j y| ≤ 1`, `ε > 0`, and `β > 0`, all counting queries
`(1 / |ι|) ∑ i, q j (x i)` are answered within `(2 / (ε * |ι|)) * (√(8 |X| L) + 4 L)` where
`L = log (2 * |Q| / β)` except with probability at most `β`. -/
theorem discreteLaplaceCountingQueries_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq X] [Fintype Q] {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (q : Q → X → ℝ) (hq : ∀ j y, |q j y| ≤ 1) (x : ι → X) :
    (discreteLaplaceCountingQueries ε hε q x).toOuterMeasure
        {a | ∃ j : Q,
          (2 / (ε * Fintype.card ι)) *
            (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
              4 * Real.log (2 * Fintype.card Q / β)) <
            |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} ≤
      ENNReal.ofReal β := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlaw : discreteLaplaceCountingQueries ε hε q x =
      (discreteLaplaceHistogramQueries (2 / ε) (by positivity) q (rowCount x)).map
        fun b j => (b j : ℝ) / (Fintype.card ι : ℝ) := by
    simp only [discreteLaplaceCountingQueries, discreteLaplacePointQueries,
      discreteLaplaceHistogramQueries, PMF.map_comp]
    congr 1
    funext out j
    simp only [Function.comp_apply, Finset.sum_div, div_mul_eq_mul_div]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  have hpre : (fun b : Q → ℝ => fun j => b j / Fintype.card ι) ⁻¹'
        {a | ∃ j : Q,
          (2 / (ε * Fintype.card ι)) *
            (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
              4 * Real.log (2 * Fintype.card Q / β)) <
            |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} =
      {b | ∃ j : Q,
        (2 / ε) * (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
          4 * Real.log (2 * Fintype.card Q / β)) <
          |b j - ∑ y : X, (rowCount x y : ℝ) * q j y|} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine exists_congr fun j => ?_
    rw [sum_apply_eq_sum_rowCount (q j) x, ← sub_div, abs_div, abs_of_pos hn,
      show (2 / (ε * Fintype.card ι)) *
          (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
            4 * Real.log (2 * Fintype.card Q / β)) =
        ((2 / ε) * (Real.sqrt (8 * Fintype.card X * Real.log (2 * Fintype.card Q / β)) +
          4 * Real.log (2 * Fintype.card Q / β))) / Fintype.card ι by ring,
      div_lt_div_iff_of_pos_right hn]
  rw [hpre]
  exact discreteLaplaceHistogramQueries_accuracy (2 / ε) (by positivity) hβ q hq (rowCount x)

private theorem discreteLaplaceCountingQueries_accuracy_of_le_mul {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq X] [Fintype Q] {ε β c K : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hc : 0 ≤ c) (hK : 3 + 4 * Real.sqrt c ≤ K) (q : Q → X → ℝ) (hq : ∀ j y, |q j y| ≤ 1)
    (hreg : Real.log (2 * Fintype.card Q / β) ≤ c * Fintype.card X) (x : ι → X) :
    (discreteLaplaceCountingQueries ε hε q x).toOuterMeasure
        {a | ∃ j : Q,
          2 * K * Real.sqrt (Fintype.card X * Real.log (2 * Fintype.card Q / β)) /
              (ε * Fintype.card ι) <
            |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} ≤
      ENNReal.ofReal β := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set L := Real.log (2 * Fintype.card Q / β)
  have hscale : (2 / (ε * Fintype.card ι)) * (Real.sqrt (8 * Fintype.card X * L) + 4 * L) ≤
      2 * K * Real.sqrt (Fintype.card X * L) / (ε * Fintype.card ι) := by
    have hcoeff : 0 ≤ 2 / (ε * Fintype.card ι) := by positivity
    have hinner : Real.sqrt (8 * Fintype.card X * L) + 4 * L ≤
        K * Real.sqrt (Fintype.card X * L) := by
      rcases le_total L 0 with hL0 | hL0
      · have hX0 : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
        have hprod : 8 * (Fintype.card X : ℝ) * L ≤ 0 := by nlinarith
        have hprod2 : (Fintype.card X : ℝ) * L ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos hprod, Real.sqrt_eq_zero_of_nonpos hprod2]
        linarith
      · have h8 : Real.sqrt (8 * Fintype.card X * L) ≤ 3 * Real.sqrt (Fintype.card X * L) := by
          rw [show 8 * (Fintype.card X : ℝ) * L = 8 * ((Fintype.card X : ℝ) * L) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
          have hrt8 : Real.sqrt 8 ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right hrt8 (Real.sqrt_nonneg _)
        have h4 : L ≤ Real.sqrt c * Real.sqrt (Fintype.card X * L) := by
          rw [← Real.sqrt_mul hc, Real.le_sqrt hL0 (by positivity)]
          nlinarith
        have hrt : 0 ≤ Real.sqrt (Fintype.card X * L) := Real.sqrt_nonneg _
        nlinarith
    calc (2 / (ε * Fintype.card ι)) * (Real.sqrt (8 * Fintype.card X * L) + 4 * L)
        ≤ (2 / (ε * Fintype.card ι)) * (K * Real.sqrt (Fintype.card X * L)) :=
          mul_le_mul_of_nonneg_left hinner hcoeff
      _ = 2 * K * Real.sqrt (Fintype.card X * L) / (ε * Fintype.card ι) := by ring
  have hsub :
      {a : Q → ℝ | ∃ j : Q, 2 * K * Real.sqrt (Fintype.card X * L) / (ε * Fintype.card ι) <
        |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} ⊆
      {a : Q → ℝ | ∃ j : Q,
        (2 / (ε * Fintype.card ι)) * (Real.sqrt (8 * Fintype.card X * L) + 4 * L) <
        |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} :=
    fun _ ⟨j, hj⟩ => ⟨j, hscale.trans_lt hj⟩
  exact ((discreteLaplaceCountingQueries ε hε q x).toOuterMeasure.mono hsub).trans
    (discreteLaplaceCountingQueries_accuracy hε hβ q hq x)

/-- **Conditional square-root error bound for bounded counting queries via the discrete-Laplace
histogram** (conditional discrete analogue of [Vadhan2016, §2.3, Theorem 2.9, p. 20]): whenever
`log (2 * |Q| / β) ≤ |X|`, `discreteLaplaceCountingQueries ε hε q` answers all queries within
`14 * √(|X| * log (2 * |Q| / β)) / (ε * |ι|)` except with probability at most `β`. -/
theorem discreteLaplaceCountingQueries_accuracy_sqrt {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq X] [Fintype Q] {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (q : Q → X → ℝ) (hq : ∀ j y, |q j y| ≤ 1)
    (hreg : Real.log (2 * Fintype.card Q / β) ≤ Fintype.card X) (x : ι → X) :
    (discreteLaplaceCountingQueries ε hε q x).toOuterMeasure
        {a | ∃ j : Q,
          14 * Real.sqrt (Fintype.card X * Real.log (2 * Fintype.card Q / β)) /
              (ε * Fintype.card ι) <
            |a j - (∑ i : ι, q j (x i)) / Fintype.card ι|} ≤
      ENNReal.ofReal β := by
  simpa only [show (2 : ℝ) * 7 = 14 by norm_num] using
    discreteLaplaceCountingQueries_accuracy_of_le_mul (c := 1) (K := 7) hε hβ (by norm_num)
      (by norm_num) q hq (by simpa only [one_mul] using hreg) x

end CountingQueries

end Cslib.Privacy
