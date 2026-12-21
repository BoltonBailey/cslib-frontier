/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MedianTrick
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union

/-!
# The median-of-means estimator

Given an estimator `g : Ω → ℝ` under a finite distribution `p : PMF Ω`, the **median-of-means**
estimator `Cslib.Probability.medianOfMeans g ω` takes `m` independent groups of `k` samples
`ω i l`, averages each group, and reports the median of the `m` averages. Specializing to `2 r`
groups (`Cslib.Probability.medianOfMeansPMF p r k`), each group average has `k` times smaller
variance (`Cslib.Probability.PMF.variance_iid_expect`, specialized to uniform averages as
`Cslib.Probability.expect_expect_sub_sq`), so by Chebyshev's inequality at most a third of the
groups miss the mean by more than `ε` once `3 * PMF.variance p g ≤ k * ε ^ 2`; the median trick
(`Cslib.Probability.pmf_iid_abs_median_sub_gt_le`) then gives failure probability at most
`(8 / 9) ^ r` (`Cslib.Probability.pmf_medianOfMeans_abs_sub_gt_le`, with simultaneous union bound
`pmf_medianOfMeans_simultaneous_le`, and uniform density form `dens_abs_medianOfMeans_sub_gt_le`).
This is the amplification step of the frequency
moment estimators of Alon, Matias and Szegedy [AlonMatiasSzegedy1999, Theorem 2.2].

## Main definitions

* `Cslib.Probability.medianOfMeans`: the median of `m` averages of `k` samples.
* `Cslib.Probability.medianOfMeansPMF`: joint `PMF` of `2 r` independent groups of `k` i.i.d.
  samples.

## Main results

* `Cslib.Probability.pmf_medianOfMeans_abs_sub_gt_le`: weighted-`PMF` median-of-means misses the
  mean by more than `ε` with probability at most `(8 / 9) ^ r`.
* `Cslib.Probability.pmf_medianOfMeans_simultaneous_le`: simultaneous union bound over finitely
  many observables.
* `Cslib.Probability.expect_expect_sub_sq`: the variance of an average of `k` independent uniform
  samples.
* `Cslib.Probability.dens_abs_medianOfMeans_sub_gt_le`: uniform density median-of-means tail bound.

## References

* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, Theorem 2.2][AlonMatiasSzegedy1999]
* [A. Chakrabarti, *Data Stream Algorithms*, Section 2.4][Chakrabarti2025]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-- The **median-of-means** estimate from `m` groups of `k` samples of `g`: the median of the
`m` group averages. -/
@[expose] noncomputable def medianOfMeans {Ω : Type*} {m k : ℕ} (g : Ω → ℝ)
    (ω : Fin m → Fin k → Ω) : ℝ :=
  median fun i => 𝔼 l, g (ω i l)

@[simp]
theorem medianOfMeans_singleton_batch {Ω : Type*} {m : ℕ} (g : Ω → ℝ)
    (ω : Fin m → Fin 1 → Ω) :
    medianOfMeans g ω = median fun i => g (ω i 0) := by
  simp [medianOfMeans]

/-- Joint sampling distribution of `2 r` independent groups, each consisting of `K` i.i.d. draws
from `p`, matching the sample space of `medianOfMeans`. -/
@[expose] noncomputable def medianOfMeansPMF {α : Type*} (p : PMF α) (r K : ℕ) :
    PMF (Fin (2 * r) → Fin K → α) :=
  PMF.iid (PMF.iid p K) (2 * r)

/-- **Median of means for finite `PMF`** [AlonMatiasSzegedy1999, Theorem 2.2]: if `0 < K`,
`0 ≤ ε`, and `3 * PMF.variance p g ≤ K * ε ^ 2`, then `medianOfMeans g` misses `PMF.expect p g`
by more than `ε` under `medianOfMeansPMF p r K` with probability at most `(8 / 9) ^ r`. -/
theorem pmf_medianOfMeans_abs_sub_gt_le {α : Type*} [Fintype α] (p : PMF α)
    {r K : ℕ} (hK : 0 < K) (g : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 3 * PMF.variance p g ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ε < |medianOfMeans g ω - PMF.expect p g|}).toReal ≤ (8 / 9) ^ r := by
  refine (pmf_iid_abs_median_sub_gt_le (PMF.iid p K) (fun v => 𝔼 l, g (v l)) (q := 1 / 3)
    ?_ (by norm_num) r).trans_eq (by norm_num)
  rcases hε.eq_or_lt with rfl | hε'
  · have h0 : PMF.variance (PMF.iid p K) (fun v => 𝔼 l, g (v l)) = 0 := by
      rw [PMF.variance_iid_expect p hK, le_antisymm (by linarith) (PMF.variance_nonneg p g),
        zero_div]
    rw [PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun v hv => ?_, ENNReal.toReal_zero]
    · positivity
    · have hterm := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp h0 v (mem_univ _)
      have hp := ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ v).mp hv, PMF.apply_ne_top _ v⟩
      rw [PMF.expect_iid_expect p hK] at hterm
      simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hp)]
  · exact (PMF.iid_expect_abs_sub_gt_le p hK g hε').trans <|
      (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Simultaneous weighted-`PMF` median-of-means bound over a finite index type `β`: if every
`j : β` satisfies `3 * PMF.variance p (g j) ≤ K * ε ^ 2`, then the probability that any `j : β`
misses its mean by more than `ε` is at most `Fintype.card β * (8 / 9) ^ r`. -/
theorem pmf_medianOfMeans_simultaneous_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : β → α → ℝ) {r K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ j : β, 3 * PMF.variance p (g j) ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|}).toReal ≤
      (Fintype.card β : ℝ) * (8 / 9) ^ r := by
  rw [← Finset.card_univ]
  exact PMF.toOuterMeasure_toReal_le_card_mul (medianOfMeansPMF p r K) Finset.univ
    (fun j => {ω | ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|})
    (fun _ ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩)
    (fun j _ => pmf_medianOfMeans_abs_sub_gt_le p hK (g j) hε (hvar j))

variable {Ω : Type*} [Fintype Ω]

/-- The average of `k` independent samples of `g` has `k` times smaller variance. -/
theorem expect_expect_sub_sq [Nonempty Ω] {k : ℕ} [NeZero k] (g : Ω → ℝ) :
    𝔼 ω : Fin k → Ω, (𝔼 l, g (ω l) - 𝔼 x, g x) ^ 2 = (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / k := by
  have hμ : 𝔼 v : Fin k → Ω, 𝔼 l, g (v l) = 𝔼 x, g x := by
    simpa only [PMF.iid_uniformOfFintype, PMF.expect_uniformOfFintype] using
      PMF.expect_iid_expect (PMF.uniformOfFintype Ω) (NeZero.pos k) g
  simpa only [PMF.iid_uniformOfFintype, PMF.variance_uniformOfFintype, hμ] using
    PMF.variance_iid_expect (PMF.uniformOfFintype Ω) (NeZero.pos k) g

/-- **Median of means** [AlonMatiasSzegedy1999, Theorem 2.2]: if `g` has variance at most
`k t² / 3` (`0 ≤ t`), the median of `2 r` averages of `k` independent samples of `g` is farther
than `t` from the mean of `g` for at most an `(8 / 9) ^ r` fraction of the samples. -/
theorem dens_abs_medianOfMeans_sub_gt_le [Nonempty Ω] {r k : ℕ} [NeZero k] (g : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hvar : 3 * 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ≤ k * t ^ 2) :
    (dens {ω : Fin (2 * r) → Fin k → Ω | t < |medianOfMeans g ω - 𝔼 x, g x|} : ℝ) ≤
      (8 / 9) ^ r := by
  classical
  simpa only [medianOfMeansPMF, PMF.iid_uniformOfFintype, PMF.expect_uniformOfFintype,
    PMF.toOuterMeasure_uniformOfFintype_toReal, Finset.nnratCast_dens, Set.mem_ofPred_eq] using
    pmf_medianOfMeans_abs_sub_gt_le (PMF.uniformOfFintype Ω) (r := r) (NeZero.pos k) g ht
      (by rwa [PMF.variance_uniformOfFintype])

end Cslib.Probability
