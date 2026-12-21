/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.ENNRealToReal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hellinger distance and the Bhattacharyya coefficient

The Bhattacharyya coefficient `BC(p, q) = ∑' a, √((p a).toReal * (q a).toReal)`, squared Hellinger
distance `h²(p, q) = 1 - BC(p, q) = (∑' a, (√(p a).toReal - √(q a).toReal)²) / 2`, and Hellinger
distance `h(p, q) = √(h²(p, q))` on discrete distributions (`PMF α`).

No competing `MetricSpace (PMF α)` instance is registered because `Cslib.Probability.PMF` already
uses that typeclass slot for half-`L¹` statistical distance (`dist`); instead, symmetry,
definiteness, and `hellingerDist_triangle` are exposed directly.

## Main definitions

* `Cslib.Probability.PMF.bhattacharyya`: the Bhattacharyya coefficient
  `∑' a, √((p a).toReal * (q a).toReal)`.
* `Cslib.Probability.PMF.hellingerSq`: the squared Hellinger distance `1 - bhattacharyya p q`.
* `Cslib.Probability.PMF.hellingerDist`: the Hellinger distance `√(hellingerSq p q) ∈ [0, 1]`.

## Main results

* `Cslib.Probability.PMF.bhattacharyya_nonneg`, `bhattacharyya_le_one`, `bhattacharyya_eq_one_iff`,
  `bhattacharyya_eq_zero_iff`: elementary bounds and equality/disjointness characterizations.
* `Cslib.Probability.PMF.hellingerDist_triangle`: the triangle inequality for `hellingerDist`.
* `Cslib.Probability.PMF.hellingerSq_le_dist`, `dist_le_sqrt_two_mul_hellingerDist`,
  `dist_le_hellingerDist_mul_sqrt_two_sub_hellingerSq`,
  `bhattacharyya_sq_div_two_le_one_sub_dist`: comparison with total variation distance
  (`dist`, half-`L¹`, and Mathlib `tvDist` corollaries).
* `Cslib.Probability.PMF.two_mul_hellingerSq_le_tsum_sq_div`: pointwise `χ²` upper bound on
  squared Hellinger distance for arbitrary discrete distributions.
* `Cslib.Probability.PMF.bhattacharyya_pi`, `bhattacharyya_piFin`, `bhattacharyya_iid`,
  `hellingerSq_pi_le_sum`, `hellingerSq_piFin_le_sum`, `hellingerSq_iid_le`: product and `iid`
  tensorization (including arbitrary-support `piFin`).
* `Cslib.Probability.PMF.ofReal_hellingerSq_eq_efDiv`: identification as a Csiszár `f`-divergence.
* `Cslib.Probability.PMF.hellingerDist_bind_le`, `hellingerDist_map_le`,
  `abs_bind_bool_sub_le_sqrt_two_mul_hellingerSq`, `hellingerSq_bind_le_sum`,
  `hellingerSq_map_of_injective`: data processing, Boolean-test distinguishing gap, joint
  convexity, and injective invariance via `FDivergence`.
* `Cslib.Probability.PMF.dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist`:
  `dist (iid p n) (iid q n) ≤ √(2 * n) * hellingerDist p q`.
* `Cslib.Probability.PMF.toOuterMeasure_mul_le_bhattacharyya_div_sqrt`,
  `toOuterMeasure_le_bhattacharyya`, `toOuterMeasure_iid_le_bhattacharyya_pow`,
  `bhattacharyya_pow_le_exp_hellingerSq`, `toOuterMeasure_iid_le_exp_hellingerSq`,
  `toOuterMeasure_iid_le_exp_hellingerDist`: single-sample and `n`-fold i.i.d. likelihood-ratio
  Chernoff bounds.
* `Cslib.Probability.PMF.sum_sum_hellingerSq_le`, `prod_mul_hellingerSq_biUnion_le`: `L²`
  variance inequality and Jayram's multiparty Cut-and-Paste Hellinger inequality [Jayram2009].

## References

* [Alexandre B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Springer,
  2009, Section 2.4 (note Tsybakov scales squared Hellinger by `2`, whereas we normalize
  `h(p, q) ∈ [0, 1]`).
* [Clément L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022], Foundations
  and Trends in Communications and Information Theory, 2022; locators checked against the
  author-hosted draft (March 10, 2024): Appendix B (Definition B.1, `(B.3)`, `(B.6)`, Lemma B.1)
  and Section 3.1 (`(3.3)`).
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009].
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

variable {α β ι : Type*}

/-- Summability of the pointwise geometric mean `√((p a).toReal * (q a).toReal)`. -/
theorem summable_sqrt_toReal_mul (p q : PMF α) :
    Summable (fun a => Real.sqrt ((p a).toReal * (q a).toReal)) :=
  Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_mul_le_add_div_two ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (((summable_toReal p).add (summable_toReal q)).div_const 2)

private lemma summable_sqrt_toReal_sub_sq (p q : PMF α) :
    Summable (fun a => (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) := by
  have hle (a : α) : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 ≤
      2 * ((p a).toReal + (q a).toReal) := by
    have hp : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hq : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
    nlinarith [sq_nonneg (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal),
      Real.mul_self_sqrt hp, Real.mul_self_sqrt hq]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle
    (((summable_toReal p).add (summable_toReal q)).mul_left 2)

private lemma abs_toReal_sub_eq (p q : PMF α) (a : α) :
    |(p a).toReal - (q a).toReal| =
      |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal| *
        (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := by
  have hdiff : (p a).toReal - (q a).toReal =
      (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) *
        (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := by
    nlinarith [Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
      Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := q a))]
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

/-- The Bhattacharyya coefficient `∑' a, √((p a).toReal * (q a).toReal)` between two discrete
distributions. It lies in `[0, 1]`, equals `1` iff `p = q`, and equals `0` iff the supports are
disjoint. -/
noncomputable def bhattacharyya (p q : PMF α) : ℝ :=
  ∑' a, Real.sqrt ((p a).toReal * (q a).toReal)

/-- The squared Hellinger distance `1 - bhattacharyya p q` between two discrete distributions. -/
noncomputable def hellingerSq (p q : PMF α) : ℝ :=
  1 - bhattacharyya p q

/-- The Hellinger distance `√(1 - bhattacharyya p q)` between two discrete distributions. -/
noncomputable def hellingerDist (p q : PMF α) : ℝ :=
  Real.sqrt (hellingerSq p q)

theorem bhattacharyya_eq_tsum (p q : PMF α) :
    bhattacharyya p q = ∑' a, Real.sqrt ((p a).toReal * (q a).toReal) := by
  unfold bhattacharyya
  rfl

theorem bhattacharyya_eq_sum [Fintype α] (p q : PMF α) :
    bhattacharyya p q = ∑ a, Real.sqrt ((p a).toReal * (q a).toReal) :=
  tsum_fintype _

theorem bhattacharyya_nonneg (p q : PMF α) : 0 ≤ bhattacharyya p q :=
  tsum_nonneg fun _ => Real.sqrt_nonneg _

theorem bhattacharyya_le_one (p q : PMF α) : bhattacharyya p q ≤ 1 := by
  have hsum : Summable (fun a => ((p a).toReal + (q a).toReal) / 2) :=
    ((summable_toReal p).add (summable_toReal q)).div_const 2
  have hle : bhattacharyya p q ≤ ∑' a, ((p a).toReal + (q a).toReal) / 2 :=
    Summable.tsum_le_tsum (fun _ => Real.sqrt_mul_le_add_div_two ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (summable_sqrt_toReal_mul p q) hsum
  have hrhs : ∑' a, ((p a).toReal + (q a).toReal) / 2 = 1 := by
    rw [tsum_div_const, Summable.tsum_add (summable_toReal p) (summable_toReal q),
      tsum_toReal, tsum_toReal]
    norm_num
  linarith

theorem bhattacharyya_comm (p q : PMF α) : bhattacharyya p q = bhattacharyya q p := by
  simp only [bhattacharyya, mul_comm]

@[simp]
theorem bhattacharyya_self (p : PMF α) : bhattacharyya p p = 1 := by
  simp only [bhattacharyya, ← sq, Real.sqrt_sq ENNReal.toReal_nonneg, tsum_toReal]

theorem hellingerSq_eq_one_sub_bhattacharyya (p q : PMF α) :
    hellingerSq p q = 1 - bhattacharyya p q := by
  unfold hellingerSq
  rfl

theorem hellingerSq_eq_tsum (p q : PMF α) :
    hellingerSq p q = (∑' a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2 := by
  have hpt (a : α) : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 =
      ((p a).toReal + (q a).toReal) - 2 * Real.sqrt ((p a).toReal * (q a).toReal) := by
    have hp : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hq : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul hp]
    nlinarith [Real.mul_self_sqrt hp, Real.mul_self_sqrt hq]
  simp_rw [hpt]
  rw [Summable.tsum_sub ((summable_toReal p).add (summable_toReal q))
    ((summable_sqrt_toReal_mul p q).mul_left 2), Summable.tsum_add (summable_toReal p)
    (summable_toReal q), tsum_toReal, tsum_toReal, tsum_mul_left,
    hellingerSq_eq_one_sub_bhattacharyya, ← bhattacharyya_eq_tsum]
  ring

theorem hellingerSq_eq_sum [Fintype α] (p q : PMF α) :
    hellingerSq p q = (∑ a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2 := by
  rw [hellingerSq_eq_tsum, tsum_fintype]

theorem hellingerSq_nonneg (p q : PMF α) : 0 ≤ hellingerSq p q := by
  rw [hellingerSq_eq_one_sub_bhattacharyya]
  linarith [bhattacharyya_le_one p q]

theorem hellingerSq_le_one (p q : PMF α) : hellingerSq p q ≤ 1 := by
  rw [hellingerSq_eq_one_sub_bhattacharyya]
  linarith [bhattacharyya_nonneg p q]

theorem hellingerSq_comm (p q : PMF α) : hellingerSq p q = hellingerSq q p := by
  simp only [hellingerSq, bhattacharyya_comm]

@[simp]
theorem hellingerSq_self (p : PMF α) : hellingerSq p p = 0 := by
  simp only [hellingerSq, bhattacharyya_self, sub_self]

theorem hellingerSq_eq_zero_iff (p q : PMF α) : hellingerSq p q = 0 ↔ p = q := by
  rw [hellingerSq_eq_tsum, div_eq_zero_iff, or_iff_left two_ne_zero]
  constructor
  · intro h
    ext a
    have hsq0 : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 = 0 := by
      by_contra hne
      exact ((summable_sqrt_toReal_sub_sq p q).tsum_pos (fun _ => sq_nonneg _) a
        ((sq_nonneg _).lt_of_ne' hne)).ne' h
    have ha : Real.sqrt (p a).toReal = Real.sqrt (q a).toReal :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp
      ((Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 ha)
  · rintro rfl
    simp

theorem bhattacharyya_eq_one_iff (p q : PMF α) : bhattacharyya p q = 1 ↔ p = q := by
  have := hellingerSq_eq_zero_iff p q
  rwa [hellingerSq_eq_one_sub_bhattacharyya, sub_eq_zero, eq_comm] at this

theorem bhattacharyya_eq_zero_iff (p q : PMF α) :
    bhattacharyya p q = 0 ↔ Disjoint p.support q.support := by
  rw [bhattacharyya_eq_tsum, Set.disjoint_left]
  refine ⟨fun h a hap haq => ?_, fun h => ?_⟩
  · have hsqrt : Real.sqrt ((p a).toReal * (q a).toReal) = 0 := by
      by_contra hne
      exact ((summable_sqrt_toReal_mul p q).tsum_pos (fun _ => Real.sqrt_nonneg _) a
        ((Real.sqrt_nonneg _).lt_of_ne' hne)).ne' h
    have hmul : (p a).toReal * (q a).toReal = 0 :=
      (Real.sqrt_eq_zero (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hsqrt
    rcases mul_eq_zero.mp hmul with hp0 | hq0
    · exact hap ((ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (p.apply_ne_top a))
    · exact haq ((ENNReal.toReal_eq_zero_iff _).mp hq0 |>.resolve_right (q.apply_ne_top a))
  · have hzero : ∀ a, Real.sqrt ((p a).toReal * (q a).toReal) = 0 := fun a => by
      by_cases hap : a ∈ p.support
      · simp [(PMF.apply_eq_zero_iff q a).mpr (h hap)]
      · simp [(PMF.apply_eq_zero_iff p a).mpr hap]
    simp [hzero]

theorem bhattacharyya_pure_left (a : α) (q : PMF α) :
    bhattacharyya (PMF.pure a) q = Real.sqrt (q a).toReal := by
  classical
  rw [bhattacharyya_eq_tsum, tsum_eq_single a fun x hx => by simp [PMF.pure_apply, hx]]
  simp

theorem bhattacharyya_pure_right (p : PMF α) (a : α) :
    bhattacharyya p (PMF.pure a) = Real.sqrt (p a).toReal := by
  rw [bhattacharyya_comm, bhattacharyya_pure_left]

theorem hellingerDist_eq_sqrt_hellingerSq (p q : PMF α) :
    hellingerDist p q = Real.sqrt (hellingerSq p q) := by
  unfold hellingerDist
  rfl

theorem hellingerDist_eq_sqrt_one_sub_bhattacharyya (p q : PMF α) :
    hellingerDist p q = Real.sqrt (1 - bhattacharyya p q) := by
  unfold hellingerDist hellingerSq
  rfl

@[simp]
theorem hellingerDist_sq (p q : PMF α) : hellingerDist p q ^ 2 = hellingerSq p q :=
  Real.sq_sqrt (hellingerSq_nonneg p q)

theorem hellingerDist_nonneg (p q : PMF α) : 0 ≤ hellingerDist p q :=
  Real.sqrt_nonneg _

theorem hellingerDist_le_one (p q : PMF α) : hellingerDist p q ≤ 1 :=
  Real.sqrt_le_one.mpr (hellingerSq_le_one p q)

theorem hellingerDist_comm (p q : PMF α) : hellingerDist p q = hellingerDist q p := by
  simp only [hellingerDist, hellingerSq_comm]

@[simp]
theorem hellingerDist_self (p : PMF α) : hellingerDist p p = 0 := by
  simp only [hellingerDist, hellingerSq_self, Real.sqrt_zero]

theorem hellingerDist_eq_zero_iff (p q : PMF α) : hellingerDist p q = 0 ↔ p = q := by
  rw [hellingerDist_eq_sqrt_hellingerSq, Real.sqrt_eq_zero (hellingerSq_nonneg p q),
    hellingerSq_eq_zero_iff]

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} (u v : ι → ℝ)
    (hu : Summable fun i => u i ^ 2) (hv : Summable fun i => v i ^ 2)
    (huv : Summable fun i => u i * v i) :
    (∑' i, u i * v i) ^ 2 ≤ (∑' i, u i ^ 2) * (∑' i, v i ^ 2) := by
  have hquad (t : ℝ) :
      0 ≤ (∑' i, v i ^ 2) * (t * t) + (2 * ∑' i, u i * v i) * t + ∑' i, u i ^ 2 := by
    have hnonneg : 0 ≤ ∑' i, (u i + t * v i) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have hsplit : (fun i => (u i + t * v i) ^ 2) =
        fun i => (t * t) * (v i ^ 2) + (2 * t) * (u i * v i) + u i ^ 2 := by
      funext i
      ring
    rw [hsplit, ((hv.mul_left _).add (huv.mul_left _)).tsum_add hu,
      (hv.mul_left _).tsum_add (huv.mul_left _), tsum_mul_left, tsum_mul_left] at hnonneg
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  linarith

/-- The Hellinger distance satisfies the triangle inequality. -/
theorem hellingerDist_triangle (p q r : PMF α) :
    hellingerDist p r ≤ hellingerDist p q + hellingerDist q r := by
  let u : α → ℝ := fun a => Real.sqrt (p a).toReal - Real.sqrt (q a).toReal
  let v : α → ℝ := fun a => Real.sqrt (q a).toReal - Real.sqrt (r a).toReal
  have hu : Summable fun a => u a ^ 2 := summable_sqrt_toReal_sub_sq p q
  have hv : Summable fun a => v a ^ 2 := summable_sqrt_toReal_sub_sq q r
  have huv : Summable fun a => u a * v a :=
    Summable.of_norm_bounded ((hu.add hv).div_const 2) fun a => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|u a| - |v a|), sq_abs (u a), sq_abs (v a)]
  have huv_pr : ∑' a, (u a + v a) ^ 2 = 2 * hellingerSq p r := by
    simp only [u, v, sub_add_sub_cancel, hellingerSq_eq_tsum]
    ring
  have hu2 : ∑' a, u a ^ 2 = 2 * hellingerSq p q := by rw [hellingerSq_eq_tsum]; ring
  have hv2 : ∑' a, v a ^ 2 = 2 * hellingerSq q r := by rw [hellingerSq_eq_tsum]; ring
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq u v hu hv huv
  rw [hu2, hv2] at hcs
  have hdot : ∑' a, u a * v a ≤ 2 * (hellingerDist p q * hellingerDist q r) := by
    refine le_of_sq_le_sq (hcs.trans_eq ?_) (mul_nonneg (by positivity)
      (mul_nonneg (hellingerDist_nonneg _ _) (hellingerDist_nonneg _ _)))
    rw [mul_pow, mul_pow, hellingerDist_sq, hellingerDist_sq]
    ring
  have hexp : ∑' a, (u a + v a) ^ 2 = ∑' a, u a ^ 2 + 2 * ∑' a, u a * v a + ∑' a, v a ^ 2 := by
    have hsplit : (fun a => (u a + v a) ^ 2) = fun a => u a ^ 2 + 2 * (u a * v a) + v a ^ 2 := by
      funext a
      ring
    rw [hsplit, (hu.add (huv.mul_left 2)).tsum_add hv, hu.tsum_add (huv.mul_left 2), tsum_mul_left]
  have hsq_le : hellingerSq p r ≤ (hellingerDist p q + hellingerDist q r) ^ 2 := by
    linarith [hellingerDist_sq p q, hellingerDist_sq q r]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (hellingerDist_nonneg _ _) (hellingerDist_nonneg _ _),
    hsq_le⟩

/-- Identification of squared Hellinger distance as a Csiszár `f`-divergence with generator
`hellingerSqGen` and recession slope `1 / 2`. -/
theorem ofReal_hellingerSq_eq_efDiv (p q : PMF α) :
    ENNReal.ofReal (hellingerSq p q) = efDiv hellingerSqGen (1 / 2) p q := by
  rw [hellingerSq_eq_tsum, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_sqrt_toReal_sub_sq p q).div_const 2),
    efDiv_eq_tsum]
  refine tsum_congr fun a => ?_
  rcases eq_or_ne (q a) 0 with hqa | hqa
  · simp only [hqa, ENNReal.toReal_zero, Real.sqrt_zero, sub_zero,
      Real.sq_sqrt ENNReal.toReal_nonneg, efDivTerm_zero_right]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (p.apply_ne_top a)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · rw [efDivTerm_of_ne_zero _ _ hqa, hellingerSqGen]
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
    conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal (q.apply_ne_top a)]
    rw [← ENNReal.ofReal_mul hq_pos.le]
    congr 1
    rw [← mul_div_assoc]
    congr 1
    have hsqrt : Real.sqrt (q a).toReal * Real.sqrt ((p a).toReal / (q a).toReal) =
        Real.sqrt (p a).toReal := by
      rw [← Real.sqrt_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
    conv_rhs => arg 1; rw [← Real.sq_sqrt hq_pos.le]
    rw [← mul_pow, mul_sub, mul_one, hsqrt]

/-- Lower bound on half-`L¹` statistical distance: `h²(p, q) ≤ dist p q`. -/
theorem hellingerSq_le_dist [Fintype α] (p q : PMF α) :
    hellingerSq p q ≤ dist p q := by
  have h := efDiv_mono_gen (recF := 1 / 2) (recG := 1 / 2) zero_le_one
    (fun _ ht => (hellingerSqGen_le_tvGen ht).trans_eq (one_mul _).symm) (by simp) p q
  rw [← ofReal_hellingerSq_eq_efDiv, efDiv_tvGen_eq_ofReal_dist, ENNReal.ofReal_one, one_mul] at h
  ennreal_to_real using h

/-- Le Cam's sharp upper bound relating statistical distance and Hellinger distance:
`dist p q ^ 2 ≤ hellingerSq p q * (2 - hellingerSq p q)`. -/
theorem dist_sq_le_hellingerSq_mul_two_sub [Fintype α] (p q : PMF α) :
    dist p q ^ 2 ≤ hellingerSq p q * (2 - hellingerSq p q) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal|)
    (fun a => Real.sqrt (p a).toReal + Real.sqrt (q a).toReal)
  have hsum1 : ∑ a, |Real.sqrt (p a).toReal - Real.sqrt (q a).toReal| ^ 2 =
      2 * hellingerSq p q := by
    simp only [sq_abs, hellingerSq_eq_sum]
    ring
  have hsum2 : ∑ a, (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 =
      4 - 2 * hellingerSq p q := by
    have hpt2 (a : α) : (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 =
        (p a).toReal + (q a).toReal + 2 * Real.sqrt ((p a).toReal * (q a).toReal) := by
      rw [Real.sqrt_mul ENNReal.toReal_nonneg]
      nlinarith [Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
        Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := q a))]
    simp_rw [hpt2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_toReal, sum_toReal, ← bhattacharyya_eq_sum, hellingerSq_eq_one_sub_bhattacharyya]
    ring
  rw [hsum1, hsum2] at hcs
  have hdist : (∑ a, |(p a).toReal - (q a).toReal|) = 2 * dist p q := by rw [dist_eq]; ring
  simp only [← abs_toReal_sub_eq, hdist] at hcs
  linarith

/-- Le Cam's sharp upper bound: `dist p q ≤ h(p, q) * √(2 - h²(p, q))`. -/
theorem dist_le_hellingerDist_mul_sqrt_two_sub_hellingerSq [Fintype α] (p q : PMF α) :
    dist p q ≤ hellingerDist p q * Real.sqrt (2 - hellingerSq p q) := by
  have h := Real.le_sqrt_of_sq_le (dist_sq_le_hellingerSq_mul_two_sub p q)
  rwa [Real.sqrt_mul (hellingerSq_nonneg p q)] at h

/-- Upper bound on half-`L¹` statistical distance: `dist p q ≤ √2 * hellingerDist p q`. -/
theorem dist_le_sqrt_two_mul_hellingerDist [Fintype α] (p q : PMF α) :
    dist p q ≤ Real.sqrt 2 * hellingerDist p q := by
  refine (dist_le_hellingerDist_mul_sqrt_two_sub_hellingerSq p q).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hellingerDist_nonneg p q)
  exact Real.sqrt_le_sqrt (by linarith [hellingerSq_nonneg p q])

/-- Le Cam's Bhattacharyya–total-variation inequality:
`bhattacharyya p q ^ 2 / 2 ≤ 1 - dist p q`. -/
theorem bhattacharyya_sq_div_two_le_one_sub_dist [Fintype α] (p q : PMF α) :
    bhattacharyya p q ^ 2 / 2 ≤ 1 - dist p q := by
  have h := dist_sq_le_hellingerSq_mul_two_sub p q
  rw [hellingerSq_eq_one_sub_bhattacharyya] at h
  have hsq : dist p q ^ 2 ≤ (1 - bhattacharyya p q ^ 2 / 2) ^ 2 := by
    nlinarith [bhattacharyya_nonneg p q, bhattacharyya_le_one p q]
  nlinarith [dist_nonneg (x := p) (y := q), bhattacharyya_le_one p q]

/-- Pointwise `χ²` upper bound on squared Hellinger distance for arbitrary discrete distributions
(no finiteness assumption on `α`):
`2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal` whenever `p` is
supported within `{a | 0 < (q a).toReal}` and the `χ²` series is summable. -/
theorem two_mul_hellingerSq_le_tsum_sq_div (p q : PMF α)
    (hq : ∀ a, (p a).toReal ≠ 0 → 0 < (q a).toReal)
    (hsum : Summable fun a => ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) :
    2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
  have hpt (a : α) : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 ≤
      ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
    by_cases hqa : (q a).toReal = 0
    · have hpa : (p a).toReal = 0 := by_contra fun hne => by linarith [hq a hne]
      simp [hpa, hqa]
    · have hqpos : 0 < (q a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqa)
      rw [le_div_iff₀ hqpos, ← sq_abs ((p a).toReal - _), abs_toReal_sub_eq, mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [Real.sqrt_nonneg (p a).toReal, Real.sqrt_nonneg (q a).toReal,
        Real.mul_self_sqrt hqpos.le]
  rw [hellingerSq_eq_tsum, mul_div_cancel₀ _ two_ne_zero]
  exact (summable_sqrt_toReal_sub_sq p q).tsum_le_tsum hpt hsum

/-- Lower bound on Mathlib's full-`L¹` total variation distance: `2 * h²(p, q) ≤ tvDist p q`. -/
theorem two_mul_hellingerSq_le_tvDist [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) :
    2 * hellingerSq p q ≤ MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  let := Fintype.ofFinite α
  have h := hellingerSq_le_dist p q
  rw [dist_eq_tvDist_toMeasure_div_two] at h
  linarith

/-- Upper bound on Mathlib's full-`L¹` total variation distance:
`tvDist p q ≤ 2 * √2 * hellingerDist p q`. -/
theorem tvDist_le_two_mul_sqrt_two_mul_hellingerDist [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    MeasureTheory.tvDist p.toMeasure q.toMeasure ≤ 2 * Real.sqrt 2 * hellingerDist p q := by
  let := Fintype.ofFinite α
  have h := dist_le_sqrt_two_mul_hellingerDist p q
  rw [dist_eq_tvDist_toMeasure_div_two] at h
  linarith

/-- Tensorization of the Bhattacharyya coefficient over finite independent products:
`BC(pi p, pi q) = ∏ i, BC(p i, q i)`. -/
theorem bhattacharyya_pi [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p q : ∀ i, PMF (α i)) :
    bhattacharyya (pi p) (pi q) = ∏ i, bhattacharyya (p i) (q i) := by
  let (i : ι) := Fintype.ofFinite (α i)
  classical
  rw [bhattacharyya_eq_sum]
  have hterm (u : ∀ i, α i) :
      Real.sqrt (((pi p u).toReal) * ((pi q u).toReal)) =
        ∏ i, Real.sqrt ((p i (u i)).toReal * (q i (u i)).toReal) := by
    simp only [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ (fun i _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i a => Real.sqrt ((p i a).toReal * (q i a).toReal))]
  simp_rw [← bhattacharyya_eq_sum]

/-- Tensorization of the Bhattacharyya coefficient for `n` i.i.d. draws:
`BC(iid p n, iid q n) = BC(p, q) ^ n`. -/
theorem bhattacharyya_iid [Finite α] (p q : PMF α) (n : ℕ) :
    bhattacharyya (iid p n) (iid q n) = bhattacharyya p q ^ n := by
  rw [iid_eq_pi, iid_eq_pi, bhattacharyya_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact formula for the squared Hellinger distance between finite product distributions. -/
theorem hellingerSq_pi [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p q : ∀ i, PMF (α i)) :
    hellingerSq (pi p) (pi q) = 1 - ∏ i, (1 - hellingerSq (p i) (q i)) := by
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_pi]
  refine congrArg (1 - ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [hellingerSq_eq_one_sub_bhattacharyya]
  ring

/-- Subadditivity of squared Hellinger distance for finite independent products. -/
theorem hellingerSq_pi_le_sum [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p q : ∀ i, PMF (α i)) :
    hellingerSq (pi p) (pi q) ≤ ∑ i, hellingerSq (p i) (q i) := by
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_pi]
  exact Finset.univ.one_sub_prod_le_sum_one_sub (fun i _ => bhattacharyya_nonneg (p i) (q i))
    fun i _ => bhattacharyya_le_one (p i) (q i)

/-- Tensorization of the Bhattacharyya coefficient over finite independent products `piFin` on
arbitrary types (no finiteness assumption on `α`):
`BC(piFin p, piFin q) = ∏ i, BC(p i, q i)`. -/
theorem bhattacharyya_piFin :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      bhattacharyya (piFin p) (piFin q) = ∏ i, bhattacharyya (p i) (q i)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, bhattacharyya_eq_tsum,
      tsum_eq_single Fin.elim0 fun x hx => absurd (Subsingleton.elim x Fin.elim0) hx]
    simp [piFin]
  | m + 1, p, q => by
    rw [Fin.prod_univ_succ, ← bhattacharyya_piFin (fun j => p j.succ) (fun j => q j.succ),
      bhattacharyya_eq_tsum, bhattacharyya_eq_tsum, bhattacharyya_eq_tsum,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq]
    have hpt (x : α × (Fin m → α)) :
        Real.sqrt ((piFin p (Fin.cons x.1 x.2)).toReal * (piFin q (Fin.cons x.1 x.2)).toReal) =
          Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
            Real.sqrt ((piFin (fun j => p j.succ) x.2).toReal *
              (piFin (fun j => q j.succ) x.2).toReal) := by
      simp only [piFin_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        mul_mul_mul_comm]
    have hprod_sum := (summable_sqrt_toReal_mul (piFin p) (piFin q)).comp_injective
      (Fin.consEquiv fun _ : Fin (m + 1) => α).injective
    simp only [Function.comp_def, Fin.consEquiv_apply, hpt] at hprod_sum ⊢
    exact (Summable.tsum_mul_tsum (summable_sqrt_toReal_mul (p 0) (q 0))
      (summable_sqrt_toReal_mul (piFin fun j => p j.succ) (piFin fun j => q j.succ))
      hprod_sum).symm

/-- Subadditivity of squared Hellinger distance for finite independent products `piFin` on
arbitrary types (no finiteness assumption on `α`). -/
theorem hellingerSq_piFin_le_sum {m : ℕ} (p q : Fin m → PMF α) :
    hellingerSq (piFin p) (piFin q) ≤ ∑ i, hellingerSq (p i) (q i) := by
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_piFin]
  exact Finset.univ.one_sub_prod_le_sum_one_sub (fun i _ => bhattacharyya_nonneg (p i) (q i))
    fun i _ => bhattacharyya_le_one (p i) (q i)

/-- Exact formula for the squared Hellinger distance between `n`-fold i.i.d. distributions. -/
theorem hellingerSq_iid [Finite α] (p q : PMF α) (n : ℕ) :
    hellingerSq (iid p n) (iid q n) = 1 - (1 - hellingerSq p q) ^ n := by
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_iid, hellingerSq_eq_one_sub_bhattacharyya]
  ring_nf

/-- Subadditivity of squared Hellinger distance for `n`-fold i.i.d. distributions. -/
theorem hellingerSq_iid_le [Finite α] (p q : PMF α) (n : ℕ) :
    hellingerSq (iid p n) (iid q n) ≤ n * hellingerSq p q := by
  rw [iid_eq_pi, iid_eq_pi]
  simpa using hellingerSq_pi_le_sum (fun _ : Fin n => p) (fun _ : Fin n => q)

/-- Subadditivity of Hellinger distance for `n`-fold i.i.d. distributions:
`h(iid p n, iid q n) ≤ √n * h(p, q)`. -/
theorem hellingerDist_iid_le [Finite α] (p q : PMF α) (n : ℕ) :
    hellingerDist (iid p n) (iid q n) ≤ Real.sqrt n * hellingerDist p q := by
  rw [hellingerDist_eq_sqrt_hellingerSq, hellingerDist_eq_sqrt_hellingerSq,
    ← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.sqrt_le_sqrt (hellingerSq_iid_le p q n)

/-- Product-distribution TV bound via squared Hellinger distance:
`dist (pi p) (pi q) ≤ √(2 * ∑ i, h²(p i, q i))`. -/
theorem dist_pi_le_sqrt_two_mul_sum_hellingerSq [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)) :
    dist (pi p) (pi q) ≤ Real.sqrt (2 * ∑ i, hellingerSq (p i) (q i)) := by
  refine (dist_le_sqrt_two_mul_hellingerDist (pi p) (pi q)).trans ?_
  rw [hellingerDist_eq_sqrt_hellingerSq, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hellingerSq_pi_le_sum p q) (by norm_num))

/-- Acceptance bound for `n` i.i.d. samples:
`dist (iid p n) (iid q n) ≤ √(2 * n) * hellingerDist p q`. -/
theorem dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist [Fintype α] (p q : PMF α) (n : ℕ) :
    dist (iid p n) (iid q n) ≤ Real.sqrt (2 * n) * hellingerDist p q := by
  refine (dist_le_sqrt_two_mul_hellingerDist (iid p n) (iid q n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hellingerDist_iid_le p q n) (Real.sqrt_nonneg 2)).trans_eq ?_
  rw [← mul_assoc, ← Real.sqrt_mul (by norm_num)]

/-- Square roots of outcome weights, with each coordinate weighted by the square root of
its sampling probability. -/
@[expose] noncomputable def weightedSqrt {α : Type*} (p : PMF α) (f : α → ℝ) :
    EuclideanSpace ℝ α := WithLp.toLp 2 fun i => √((p i).toReal) * √(f i)

/-- The squared norm of the weighted square roots is the mean of the outcome weights. -/
theorem norm_weightedSqrt_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ‖weightedSqrt p f‖ ^ 2 = ∑ i, (p i).toReal * f i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    simp [weightedSqrt, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf _)]

/-- The squared distance between the weighted vectors is the mean squared change in roots. -/
theorem norm_sub_weightedSqrt_sq {α : Type*} [Fintype α] (p : PMF α) (a b : α → ℝ) :
    ‖weightedSqrt p a - weightedSqrt p b‖ ^ 2 =
      ∑ i, (p i).toReal * (√(a i) - √(b i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (√((p i).toReal) * √(a i) - √((p i).toReal) * √(b i)) ^ 2 = _
  rw [← mul_sub, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Mixing nonnegative weights contracts the squared difference of their square roots.
This is the single-outcome form of joint convexity used when only acceptance is scored. -/
theorem sq_sqrt_mean_sub_le {α : Type*} [Fintype α] (p : PMF α) (a b : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (√(∑ i, (p i).toReal * a i) - √(∑ i, (p i).toReal * b i)) ^ 2 ≤
      ∑ i, (p i).toReal * (√(a i) - √(b i)) ^ 2 := by
  rw [← norm_weightedSqrt_sq p a ha, ← norm_weightedSqrt_sq p b hb, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← norm_sub_weightedSqrt_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le ..) 2

/-- Squared difference of square-root probabilities at a single outcome `b`. -/
@[expose] noncomputable def sqSqrtDiffAt {β : Type*} (b : β) (p q : PMF β) : ℝ :=
  (√((p b).toReal) - √((q b).toReal)) ^ 2

private lemma abs_sqSqrtDiffAt_le_one {β : Type*} (b : β) (p q : PMF β) :
    |sqSqrtDiffAt b p q| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have hp0 : 0 ≤ √((p b).toReal) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ √((q b).toReal) := Real.sqrt_nonneg _
  have hp1 : √((p b).toReal) ≤ 1 := Real.sqrt_le_one.mpr (toReal_apply_le_one p b)
  have hq1 : √((q b).toReal) ≤ 1 := Real.sqrt_le_one.mpr (toReal_apply_le_one q b)
  rw [sqSqrtDiffAt, sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

/-- Mixing contracts `sqSqrtDiffAt`: single-outcome joint convexity under a common first stage. -/
theorem sqSqrtDiffAt_bind_le_tsum {α β : Type*} (p : PMF α) (b : β) (x y : α → PMF β) :
    sqSqrtDiffAt b (p.bind x) (p.bind y) ≤
      ∑' a, (p a).toReal * sqSqrtDiffAt b (x a) (y a) := by
  have hk (z : α → PMF β) : Summable fun a => (p a).toReal * (z a b).toReal :=
    summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one (z a) b)
  have hx := hk x
  have hy := hk y
  have hxy := summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ => by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr (toReal_apply_le_one (y a) b))).trans
      (Real.sqrt_le_one.mpr (toReal_apply_le_one (x a) b))
  set A := ∑' a, (p a).toReal * (x a b).toReal
  set B := ∑' a, (p a).toReal * (y a b).toReal
  set C := ∑' a, (p a).toReal * (√((x a b).toReal) * √((y a b).toReal))
  have hA0 : 0 ≤ A := tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hu_eq : (fun a => (√((p a).toReal) * √((x a b).toReal)) ^ 2) =
      fun a => (p a).toReal * (x a b).toReal := funext fun a => by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hv_eq : (fun a => (√((p a).toReal) * √((y a b).toReal)) ^ 2) =
      fun a => (p a).toReal * (y a b).toReal := funext fun a => by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  have huv_eq :
      (fun a => (√((p a).toReal) * √((x a b).toReal)) * (√((p a).toReal) * √((y a b).toReal))) =
      fun a => (p a).toReal * (√((x a b).toReal) * √((y a b).toReal)) := funext fun a => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq _ _ (hu_eq ▸ hx) (hv_eq ▸ hy) (huv_eq ▸ hxy)
  rw [hu_eq, hv_eq, huv_eq] at hcs
  have hC : C ≤ √A * √B :=
    le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0])
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrhs : ∑' a, (p a).toReal * sqSqrtDiffAt b (x a) (y a) = A + B - 2 * C := by
    have hsplit : (fun a => (p a).toReal * sqSqrtDiffAt b (x a) (y a)) =
        fun a => ((p a).toReal * (x a b).toReal + (p a).toReal * (y a b).toReal) -
          2 * ((p a).toReal * (√((x a b).toReal) * √((y a b).toReal))) := by
      funext a
      rw [sqSqrtDiffAt, sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg]
      ring
    rw [hsplit, (hx.add hy).tsum_sub (hxy.mul_left 2), hx.tsum_add hy, tsum_mul_left]
  rw [hrhs, sqSqrtDiffAt, bind_apply_toReal_tsum, bind_apply_toReal_tsum, sub_sq,
    Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  linarith

/-- A uniform upper bound on `sqSqrtDiffAt` survives mixing over a common first stage. -/
theorem sqSqrtDiffAt_bind_le {α β : Type*} (p : PMF α) (b : β) (x y : α → PMF β)
    {B : ℝ} (h : ∀ a, sqSqrtDiffAt b (x a) (y a) ≤ B) :
    sqSqrtDiffAt b (p.bind x) (p.bind y) ≤ B := by
  refine (sqSqrtDiffAt_bind_le_tsum p b x y).trans ?_
  have h1 := summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ =>
    abs_sqSqrtDiffAt_le_one b (x a) (y a)
  have h2 : Summable fun a => (p a).toReal * B := (summable_toReal p).mul_right B
  exact (h1.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)
    h2).trans_eq (by rw [tsum_mul_right, tsum_toReal, one_mul])

/-- A finite-sum probability bound on `sqSqrtDiffAt` survives mixing over a common first stage. -/
theorem sqSqrtDiffAt_bind_le_mul_sum {α β γ ι : Type*} (p : PMF α) (b : β)
    (x y : α → PMF β) (s : Finset ι) (d : γ) (hits : α → ι → PMF γ) {c : ℝ}
    (h : ∀ a, sqSqrtDiffAt b (x a) (y a) ≤ c * ∑ j ∈ s, (hits a j d).toReal) :
    sqSqrtDiffAt b (p.bind x) (p.bind y) ≤
      c * ∑ j ∈ s, ((p.bind fun a => hits a j) d).toReal := by
  refine (sqSqrtDiffAt_bind_le_tsum p b x y).trans ?_
  have h1 := summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ =>
    abs_sqSqrtDiffAt_le_one b (x a) (y a)
  have hhits (j : ι) : Summable fun a => (p a).toReal * (hits a j d).toReal :=
    summable_toReal_mul_of_abs_le p _ (C := 1) fun a _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one (hits a j) d)
  have h2 : Summable fun a => c * ∑ j ∈ s, (p a).toReal * (hits a j d).toReal :=
    (summable_sum fun j _ => hhits j).mul_left c
  have hrw (a : α) : (p a).toReal * (c * ∑ j ∈ s, (hits a j d).toReal) =
      c * ∑ j ∈ s, (p a).toReal * (hits a j d).toReal := by
    rw [mul_left_comm, Finset.mul_sum]
  refine (h1.tsum_le_tsum (fun a => ?_) h2).trans_eq ?_
  · rw [← hrw a]
    exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
  · rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => hhits j)]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun j _ => (bind_apply_toReal_tsum p _ d).symm)

/-- Joint convexity of squared Hellinger distance under mixing with weights `μ`, derived from
`efDiv_bind_mixture_le`. -/
theorem hellingerSq_bind_le_sum (μ : PMF α) (p q : α → PMF β) :
    hellingerSq (μ.bind p) (μ.bind q) ≤ ∑' a, (μ a).toReal * hellingerSq (p a) (q a) := by
  have hle := efDiv_bind_mixture_le isFDivGen_hellingerSqGen μ p q
  simp only [← ofReal_hellingerSq_eq_efDiv] at hle
  have : ∀ a, 0 ≤ hellingerSq (p a) (q a) := fun a => hellingerSq_nonneg _ _
  have : (∑' a, μ a * ENNReal.ofReal (hellingerSq (p a) (q a))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun a => mul_le_of_le_one_right'
        (ENNReal.ofReal_le_one.mpr (hellingerSq_le_one _ _))).trans_eq μ.tsum_coe
  ennreal_to_real using hle

/-- Joint concavity of the Bhattacharyya coefficient under mixing with weights `μ`. -/
theorem sum_mul_bhattacharyya_le_bhattacharyya_bind (μ : PMF α) (p q : α → PMF β) :
    ∑' a, (μ a).toReal * bhattacharyya (p a) (q a) ≤ bhattacharyya (μ.bind p) (μ.bind q) := by
  have hsum_bc : Summable (fun a => (μ a).toReal * bhattacharyya (p a) (q a)) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (bhattacharyya_nonneg _ _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (bhattacharyya_le_one _ _))
      (summable_toReal μ)
  have h := hellingerSq_bind_le_sum μ p q
  simp only [hellingerSq_eq_one_sub_bhattacharyya, mul_sub, mul_one] at h
  rw [Summable.tsum_sub (summable_toReal μ) hsum_bc, tsum_toReal] at h
  linarith

/-- Data processing inequality for squared Hellinger distance under a Markov kernel, derived from
`efDiv_bind_le`. -/
theorem hellingerSq_bind_le (p q : PMF α) (kernel : α → PMF β) :
    hellingerSq (p.bind kernel) (q.bind kernel) ≤ hellingerSq p q := by
  have h := efDiv_bind_le isFDivGen_hellingerSqGen p q kernel
  rw [← ofReal_hellingerSq_eq_efDiv, ← ofReal_hellingerSq_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hellingerSq_nonneg p q)).mp h

/-- Data processing inequality for the Bhattacharyya coefficient: applying a shared Markov kernel
`kernel` never decreases `bhattacharyya`. -/
theorem bhattacharyya_le_bhattacharyya_bind (p q : PMF α) (kernel : α → PMF β) :
    bhattacharyya p q ≤ bhattacharyya (p.bind kernel) (q.bind kernel) := by
  have h := hellingerSq_bind_le p q kernel
  simp only [hellingerSq_eq_one_sub_bhattacharyya] at h
  linarith

/-- Data processing inequality for Hellinger distance under a Markov kernel. -/
theorem hellingerDist_bind_le (p q : PMF α) (kernel : α → PMF β) :
    hellingerDist (p.bind kernel) (q.bind kernel) ≤ hellingerDist p q :=
  Real.sqrt_le_sqrt (hellingerSq_bind_le p q kernel)

/-- Any randomized Boolean decision rule `K : α → PMF Bool` distinguishes `p` and `q` with
acceptance-probability gap at most `√(2 * hellingerSq p q)` (no finiteness assumption on `α`). -/
theorem abs_bind_bool_sub_le_sqrt_two_mul_hellingerSq (p q : PMF α) (K : α → PMF Bool) :
    |((p.bind K) true).toReal - ((q.bind K) true).toReal| ≤
      Real.sqrt (2 * hellingerSq p q) := by
  rw [← dist_bool]
  refine (dist_le_sqrt_two_mul_hellingerDist _ _).trans ?_
  rw [hellingerDist_eq_sqrt_hellingerSq, ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hellingerSq_bind_le p q K) zero_le_two)

/-- Data processing inequality for the Bhattacharyya coefficient under deterministic maps. -/
theorem bhattacharyya_le_bhattacharyya_map (p q : PMF α) (f : α → β) :
    bhattacharyya p q ≤ bhattacharyya (p.map f) (q.map f) := by
  simpa only [PMF.map, Function.comp_def] using
    bhattacharyya_le_bhattacharyya_bind p q (fun a => PMF.pure (f a))

/-- Data processing inequality for squared Hellinger distance under deterministic maps. -/
theorem hellingerSq_map_le (p q : PMF α) (f : α → β) :
    hellingerSq (p.map f) (q.map f) ≤ hellingerSq p q := by
  simp only [hellingerSq_eq_one_sub_bhattacharyya]
  linarith [bhattacharyya_le_bhattacharyya_map p q f]

/-- Data processing inequality for Hellinger distance under deterministic maps. -/
theorem hellingerDist_map_le (p q : PMF α) (f : α → β) :
    hellingerDist (p.map f) (q.map f) ≤ hellingerDist p q :=
  Real.sqrt_le_sqrt (hellingerSq_map_le p q f)

/-- Injective relabeling preserves squared Hellinger distance, derived from
`efDiv_map_of_injective`. -/
theorem hellingerSq_map_of_injective (p q : PMF α) {f : α → β} (hf : Function.Injective f) :
    hellingerSq (p.map f) (q.map f) = hellingerSq p q := by
  have h := efDiv_map_of_injective hellingerSqGen (1 / 2) p q hf
  rw [← ofReal_hellingerSq_eq_efDiv, ← ofReal_hellingerSq_eq_efDiv] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerSq_nonneg _ _) (hellingerSq_nonneg _ _)).mp h

/-- Injective relabeling preserves the Bhattacharyya coefficient. -/
theorem bhattacharyya_map_of_injective (p q : PMF α) {f : α → β} (hf : Function.Injective f) :
    bhattacharyya (p.map f) (q.map f) = bhattacharyya p q := by
  have h := hellingerSq_map_of_injective p q hf
  simp only [hellingerSq_eq_one_sub_bhattacharyya] at h
  linarith

/-- Injective relabeling preserves Hellinger distance. -/
theorem hellingerDist_map_of_injective (p q : PMF α) {f : α → β} (hf : Function.Injective f) :
    hellingerDist (p.map f) (q.map f) = hellingerDist p q := by
  simp only [hellingerDist_eq_sqrt_hellingerSq, hellingerSq_map_of_injective p q hf]

/-! ### Likelihood-ratio Chernoff bounds -/

/-- Weighted single-sample likelihood-ratio bound: the `p`-probability of `{a | c * p a ≤ q a}`
is at most `bhattacharyya p q / √c` for every `c > 0`. -/
theorem toOuterMeasure_mul_le_bhattacharyya_div_sqrt (p q : PMF α) {c : ℝ} (hc : 0 < c) :
    (p.toOuterMeasure {a | c * (p a).toReal ≤ (q a).toReal}).toReal ≤
      bhattacharyya p q / Real.sqrt c := by
  classical
  let s : Set α := {a | c * (p a).toReal ≤ (q a).toReal}
  rw [PMF.toOuterMeasure_apply]
  ennreal_to_real
  have hpt (a : α) :
      s.indicator (fun x => (p x).toReal) a ≤
        Real.sqrt ((p a).toReal * (q a).toReal) / Real.sqrt c := by
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, le_div_iff₀ (Real.sqrt_pos.mpr hc)]
      have hmul : (p a).toReal * (p a).toReal * c ≤ (p a).toReal * (q a).toReal := by
        rw [mul_assoc, mul_comm (p a).toReal c]
        exact mul_le_mul_of_nonneg_left ha ENNReal.toReal_nonneg
      simpa only [Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        Real.sqrt_mul_self ENNReal.toReal_nonneg] using Real.sqrt_le_sqrt hmul
    · rw [Set.indicator_of_notMem ha]
      positivity
  exact (((summable_toReal p).indicator s).tsum_le_tsum hpt
    ((summable_sqrt_toReal_mul p q).div_const _)).trans_eq
      (by rw [tsum_div_const, bhattacharyya_eq_tsum])

/-- Single-sample likelihood-ratio Chernoff bound: `(p.toOuterMeasure {a | p a ≤ q a}).toReal ≤
bhattacharyya p q`. -/
theorem toOuterMeasure_le_bhattacharyya (p q : PMF α) :
    (p.toOuterMeasure {a | p a ≤ q a}).toReal ≤ bhattacharyya p q := by
  simpa [ENNReal.toReal_le_toReal (p.apply_ne_top _) (q.apply_ne_top _)] using
    toOuterMeasure_mul_le_bhattacharyya_div_sqrt p q zero_lt_one

/-- Real-valued form of the single-sample likelihood-ratio Chernoff bound. -/
theorem toOuterMeasure_toReal_le_bhattacharyya (p q : PMF α) :
    (p.toOuterMeasure {a | (p a).toReal ≤ (q a).toReal}).toReal ≤ bhattacharyya p q := by
  simpa using toOuterMeasure_mul_le_bhattacharyya_div_sqrt p q zero_lt_one

/-- Weighted `n`-fold i.i.d. likelihood-ratio Chernoff bound: for `c > 0`,
`((iid p n).toOuterMeasure {x | c * (iid p n x).toReal ≤ (iid q n x).toReal}).toReal ≤
bhattacharyya p q ^ n / √c`. -/
theorem toOuterMeasure_iid_mul_le_bhattacharyya_pow_div_sqrt [Finite α]
    (p q : PMF α) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ((iid p n).toOuterMeasure {x | c * (iid p n x).toReal ≤ (iid q n x).toReal}).toReal ≤
      bhattacharyya p q ^ n / Real.sqrt c :=
  (toOuterMeasure_mul_le_bhattacharyya_div_sqrt (iid p n) (iid q n) hc).trans_eq
    (by rw [bhattacharyya_iid])

/-- The `n`-fold i.i.d. likelihood-ratio Chernoff bound:
`((iid p n).toOuterMeasure {x | iid p n x ≤ iid q n x}).toReal ≤ bhattacharyya p q ^ n`. -/
theorem toOuterMeasure_iid_le_bhattacharyya_pow [Finite α] (p q : PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | iid p n x ≤ iid q n x}).toReal ≤ bhattacharyya p q ^ n :=
  (toOuterMeasure_le_bhattacharyya (iid p n) (iid q n)).trans_eq (bhattacharyya_iid p q n)

/-- Product form of the `n`-fold i.i.d. likelihood-ratio Chernoff bound. -/
theorem toOuterMeasure_iid_prod_le_bhattacharyya_pow [Finite α] (p q : PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | ∏ i, p (x i) ≤ ∏ i, q (x i)}).toReal ≤
      bhattacharyya p q ^ n := by
  simpa only [← iid_apply] using toOuterMeasure_iid_le_bhattacharyya_pow p q n

/-- Real-valued product form of the `n`-fold i.i.d. likelihood-ratio Chernoff bound. -/
theorem toOuterMeasure_iid_prod_toReal_le_bhattacharyya_pow [Finite α]
    (p q : PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | ∏ i, (p (x i)).toReal ≤ ∏ i, (q (x i)).toReal}).toReal ≤
      bhattacharyya p q ^ n := by
  simpa only [← ENNReal.toReal_prod, ← iid_apply,
    ENNReal.toReal_le_toReal ((iid p n).apply_ne_top _) ((iid q n).apply_ne_top _)] using
    toOuterMeasure_iid_le_bhattacharyya_pow p q n

/-- Exponential upper bound on the `n`-th power of the Bhattacharyya coefficient:
`bhattacharyya p q ^ n ≤ Real.exp (-n * hellingerSq p q)`. -/
theorem bhattacharyya_pow_le_exp_hellingerSq (p q : PMF α) (n : ℕ) :
    bhattacharyya p q ^ n ≤ Real.exp (-(n : ℝ) * hellingerSq p q) := by
  rw [hellingerSq_eq_one_sub_bhattacharyya]
  simpa only [sub_sub_cancel, neg_mul] using Real.one_sub_pow_le_exp
    (c := (n : ℝ) * (1 - bhattacharyya p q)) (by linarith [bhattacharyya_nonneg p q]) le_rfl

/-- Exponential Hellinger form of the `n`-fold i.i.d. likelihood-ratio Chernoff bound in terms of
`hellingerSq`. -/
theorem toOuterMeasure_iid_le_exp_hellingerSq [Finite α] (p q : PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | iid p n x ≤ iid q n x}).toReal ≤
      Real.exp (-(n : ℝ) * hellingerSq p q) :=
  (toOuterMeasure_iid_le_bhattacharyya_pow p q n).trans
    (bhattacharyya_pow_le_exp_hellingerSq p q n)

/-- Exponential Hellinger form of the `n`-fold i.i.d. likelihood-ratio Chernoff bound in terms of
`hellingerDist`: `((iid p n).toOuterMeasure {x | iid p n x ≤ iid q n x}).toReal ≤
Real.exp (-n * hellingerDist p q ^ 2)`. -/
theorem toOuterMeasure_iid_le_exp_hellingerDist [Finite α] (p q : PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | iid p n x ≤ iid q n x}).toReal ≤
      Real.exp (-(n : ℝ) * hellingerDist p q ^ 2) := by
  simpa only [hellingerDist_sq] using toOuterMeasure_iid_le_exp_hellingerSq p q n

/-! ### Variance and Cut-and-Paste Hellinger inequalities -/

/-- Elementary `L²` variance inequality for squared Hellinger distance on arbitrary discrete
distributions: for any finite family `P : κ → PMF α` and base distribution `P₀`,
`∑ x, ∑ y, h²(P x, P y) ≤ 2 * |κ| * ∑ x, h²(P₀, P x)`. -/
theorem sum_sum_hellingerSq_le {κ : Type*} [Fintype κ] (P₀ : PMF α) (P : κ → PMF α) :
    ∑ x : κ, ∑ y : κ, hellingerSq (P x) (P y) ≤
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, hellingerSq P₀ (P x) := by
  let u : κ → α → ℝ := fun x a => Real.sqrt (P x a).toReal - Real.sqrt (P₀ a).toReal
  have hxy (x y : κ) (a : α) :
      (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2 = (u x a - u y a) ^ 2 := by
    simp only [u]; ring
  have h0x (x : κ) (a : α) :
      (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 = u x a ^ 2 := by
    simp only [u]; ring
  have hsu_xy (x y : κ) : Summable fun a => (u x a - u y a) ^ 2 := by
    simpa only [← hxy x y] using summable_sqrt_toReal_sub_sq (P x) (P y)
  have hsu_0x (x : κ) : Summable fun a => u x a ^ 2 := by
    simpa only [← h0x x] using summable_sqrt_toReal_sub_sq P₀ (P x)
  have hpt (a : α) : ∑ x : κ, ∑ y : κ, (u x a - u y a) ^ 2 ≤
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, u x a ^ 2 := by
    have hvar : ∑ x : κ, ∑ y : κ, (u x a - u y a) ^ 2 =
        2 * (Fintype.card κ : ℝ) * ∑ x : κ, u x a ^ 2 - 2 * (∑ x : κ, u x a) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    nlinarith [sq_nonneg (∑ x : κ, u x a)]
  have hlhs : ∑ x : κ, ∑ y : κ, hellingerSq (P x) (P y) =
      (∑' a, ∑ x : κ, ∑ y : κ, (u x a - u y a) ^ 2) / 2 := by
    simp_rw [hellingerSq_eq_tsum, hxy, ← Finset.sum_div]
    congr 1
    rw [Summable.tsum_finsetSum fun x _ => summable_sum fun y _ => hsu_xy x y]
    exact Finset.sum_congr rfl fun x _ => (Summable.tsum_finsetSum fun y _ => hsu_xy x y).symm
  have hrhs : 2 * (Fintype.card κ : ℝ) * ∑ x : κ, hellingerSq P₀ (P x) =
      (∑' a, 2 * (Fintype.card κ : ℝ) * ∑ x : κ, u x a ^ 2) / 2 := by
    simp_rw [hellingerSq_eq_tsum, h0x, ← Finset.sum_div,
      ← Summable.tsum_finsetSum fun x _ => hsu_0x x, ← mul_div_assoc, ← tsum_mul_left]
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right ((summable_sum fun x _ => summable_sum fun y _ =>
    hsu_xy x y).tsum_le_tsum hpt ((summable_sum fun x _ => hsu_0x x).mul_left _)) zero_le_two

private lemma exists_halved_cutAndPaste_family [DecidableEq ι] {m : ℕ}
    (F : Finset ι → PMF α)
    (hcp : ∀ {S T : Finset ι}, Disjoint S T →
      hellingerSq (F S) (F T) = hellingerSq (F ∅) (F (S ∪ T)))
    (A : BitString (m + 1) → Finset ι)
    (hdisj : Pairwise fun x y => Disjoint (A x) (A y)) :
    ∃ B : BitString m → Finset ι,
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      Finset.univ.biUnion B = Finset.univ.biUnion A ∧
      ((2 ^ (m + 1) : ℝ) - 1) * ∑ x : BitString m, hellingerSq (F ∅) (F (B x)) ≤
        (2 ^ (m + 1) : ℝ) * ∑ x : BitString (m + 1), hellingerSq (F ∅) (F (A x)) := by
  let D : Finset (BitString (m + 1)) := Finset.univ.erase 0
  have hDcard : (D.card : ℝ) = (2 ^ (m + 1) : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card,
      Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    simp
  have hDne : D.Nonempty := ⟨fun _ => true, Finset.mem_erase.mpr
    ⟨fun h => Bool.noConfusion (congrFun h 0), Finset.mem_univ _⟩⟩
  let P : BitString (m + 1) → PMF α := fun x => F (A x)
  have hvar := sum_sum_hellingerSq_le (F ∅) P
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hvar
  have hreindex : ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y) =
      ∑ d ∈ D, ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := by
    rw [Finset.sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.addLeft x)
      (fun d => hellingerSq (P x) (P (x + d))) (fun y => hellingerSq (P x) (P y))
      fun _ => rfl).symm, Finset.sum_comm]
    exact (Finset.sum_subset (Finset.erase_subset 0 Finset.univ) fun d _ hd => by
      have hd0 : d = 0 := by simpa [D] using hd
      simp [hd0]).symm
  obtain ⟨d, hdD, hd_le⟩ := Finset.exists_le_of_sum_le hDne (show
      ∑ d ∈ D, (D.card : ℝ) * ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) ≤
        ∑ _d ∈ D, 2 * (2 ^ (m + 1) : ℝ) * ∑ x : BitString (m + 1), hellingerSq (F ∅) (P x) by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hreindex ▸ hvar) (Nat.cast_nonneg _))
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), d k = true := by
    obtain ⟨k, hne⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hdD).1
    exact ⟨k, Bool.eq_true_of_not_eq_false hne⟩
  let emb : BitString m → BitString (m + 1) := Fin.insertNth (α := fun _ => Bool) k false
  have hemb (y : BitString (m + 1)) (hy : y k = false) : emb (Fin.removeNth k y) = y := by
    simp [emb, ← hy]
  have hcoord (x : BitString (m + 1)) : (x + d) k = !x k := by
    change (x k ^^ d k) = !x k
    simp [hk]
  let ePair : BitString m × Bool ≃ BitString (m + 1) :=
    { toFun := fun ub => if ub.2 then emb ub.1 + d else emb ub.1
      invFun := fun x =>
        if x k then (Fin.removeNth k (x + d), true) else (Fin.removeNth k x, false)
      left_inv := fun ⟨u, b⟩ => by cases b <;> simp [emb, hcoord, BitString.add_cancel_right]
      right_inv := fun x => by
        cases hxk : x k <;> simp [hxk, hemb, hcoord, BitString.add_cancel_right] }
  let B : BitString m → Finset ι := fun u => A (ePair (u, false)) ∪ A (ePair (u, true))
  refine ⟨B, fun u v huv => ?_, ?_, ?_⟩
  · have hne (b₁ b₂ : Bool) : ePair (u, b₁) ≠ ePair (v, b₂) :=
      ePair.injective.ne fun h => huv (congrArg Prod.fst h)
    simp only [B, Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hdisj (hne _ _), hdisj (hne _ _)⟩, ⟨hdisj (hne _ _), hdisj (hne _ _)⟩⟩
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_union]
    rw [ePair.surjective.exists, Prod.exists]
    simp only [Bool.exists_bool]
  · have hsplit : ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) =
        2 * ∑ u : BitString m, hellingerSq (F ∅) (F (B u)) := by
      rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcp' := hcp (hdisj (ePair.injective.ne (by simp : (u, false) ≠ (u, true))))
      have hadd' : ePair (u, true) + d = ePair (u, false) := BitString.add_cancel_right _ _
      rw [Fintype.sum_bool, show ePair (u, false) + d = ePair (u, true) from rfl, hadd',
        hellingerSq_comm (P (ePair (u, true)))]
      linarith
    rw [hDcard, hsplit] at hd_le
    linarith

private lemma prod_mul_hellingerSq_biUnion_bitString_le [DecidableEq ι]
    (F : Finset ι → PMF α)
    (hcp : ∀ {S T : Finset ι}, Disjoint S T →
      hellingerSq (F S) (F T) = hellingerSq (F ∅) (F (S ∪ T))) :
    ∀ m (A : BitString m → Finset ι),
      (Pairwise fun x y => Disjoint (A x) (A y)) →
      (∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
          hellingerSq (F ∅) (F (Finset.univ.biUnion A)) ≤
        ∑ x : BitString m, hellingerSq (F ∅) (F (A x))
  | 0, A, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    have hbi : Finset.univ.biUnion A = A Fin.elim0 := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ => by rwa [Subsingleton.elim x Fin.elim0] at hx, fun h => ⟨Fin.elim0, h⟩⟩
    rw [hbi, Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (Subsingleton.elim x Fin.elim0) hx]
  | m + 1, A, hdisj => by
    obtain ⟨B, hBdisj, hBunion, hBstep⟩ := exists_halved_cutAndPaste_family F hcp A hdisj
    have hih := prod_mul_hellingerSq_biUnion_bitString_le F hcp m B hBdisj
    rw [hBunion] at hih
    rw [Finset.prod_range_succ, mul_right_comm]
    have hpos : (0 : ℝ) < (2 ^ (m + 1) : ℝ) := by positivity
    have hfac : 1 - ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 ^ (m + 1) : ℝ) - 1) / (2 ^ (m + 1) : ℝ) := by
      rw [inv_pow]
      field_simp
    have hfac_nn : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (m + 1) := by
      linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
        (n := m + 1)]
    refine (mul_le_mul_of_nonneg_right hih hfac_nn).trans ?_
    rw [mul_comm _ (1 - _), hfac, div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith

/-- **Jayram's multiparty Hellinger inequality (*Hellinger Strikes Back*)** for arbitrary
Cut-and-Paste families `F : Finset ι → PMF α`: for every finite pairwise-disjoint family
`A : κ → Finset ι`,
`(∏ k < ⌈log₂ |κ|⌉, (1 - (1 / 2) ^ (k + 1))) * h²(F ∅, F (⋃ x, A x)) ≤ ∑ x, h²(F ∅, F (A x))`
[Jayram2009]. -/
theorem prod_mul_hellingerSq_biUnion_le {κ : Type*} [Fintype κ] [DecidableEq ι]
    (F : Finset ι → PMF α)
    (hcp : ∀ {S T : Finset ι}, Disjoint S T →
      hellingerSq (F S) (F T) = hellingerSq (F ∅) (F (S ∪ T)))
    (A : κ → Finset ι) (hdisj : Pairwise fun x y => Disjoint (A x) (A y)) :
    (∏ k ∈ Finset.range (Nat.clog 2 (Fintype.card κ)), (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
        hellingerSq (F ∅) (F (Finset.univ.biUnion A)) ≤
      ∑ x : κ, hellingerSq (F ∅) (F (A x)) := by
  let t : ℕ := Fintype.card κ
  let m : ℕ := Nat.clog 2 t
  have htm : t ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) t
  let e : BitString m ≃ Fin (2 ^ m) := BitString.equivFin m
  let eκ : Fin t ≃ κ := (Fintype.equivFin κ).symm
  let A' : BitString m → Finset ι := fun x =>
    if h : (e x).val < t then A (eκ ⟨(e x).val, h⟩) else ∅
  have hdisj' : Pairwise fun x y => Disjoint (A' x) (A' y) := fun x y hxy => by
    dsimp only [A']
    split_ifs with hx hy
    · exact hdisj (eκ.injective.ne fun h =>
        hxy (e.injective (Fin.ext (congrArg (Fin.val (n := t)) h))))
    all_goals simp
  have hunion : Finset.univ.biUnion A' = Finset.univ.biUnion A := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A']
    refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
    · split_ifs at hx with h
      · exact ⟨_, hx⟩
      · exact absurd hx (Finset.notMem_empty i)
    · refine ⟨e.symm ⟨(eκ.symm y).val, (eκ.symm y).isLt.trans_le htm⟩, ?_⟩
      simp [(eκ.symm y).isLt, hy]
  have hmain := prod_mul_hellingerSq_biUnion_bitString_le F hcp m A' hdisj'
  rw [hunion] at hmain
  have hsum_eq : ∑ x : BitString m, hellingerSq (F ∅) (F (A' x)) =
      ∑ y : κ, hellingerSq (F ∅) (F (A y)) := by
    rw [Fintype.sum_equiv e _
      (fun k : Fin (2 ^ m) => if h : k.val < t then
        hellingerSq (F ∅) (F (A (eκ ⟨k.val, h⟩))) else 0) fun x => by
        dsimp only [A']
        split_ifs <;> simp,
      ← Fintype.sum_equiv eκ (fun j : Fin t => hellingerSq (F ∅) (F (A (eκ j))))
        (fun y : κ => hellingerSq (F ∅) (F (A y))) fun _ => rfl]
    exact (Fintype.sum_of_injective (Fin.castLE htm) (Fin.castLE_injective htm) _ _
      (fun k hk => dite_eq_right fun hlt => hk ⟨⟨k.val, hlt⟩, rfl⟩)
      (fun j => by simp [j.isLt])).symm
  rwa [hsum_eq] at hmain

end Cslib.Probability.PMF
