/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.IID
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Finite-family maximum likelihood estimation in Hellinger distance

This module bounds the Hellinger estimation error of maximum likelihood estimation (MLE) over a
finite family of models, building on the likelihood-ratio Bhattacharyya and Hellinger Chernoff
bounds in `CslibFrontier.Probability.Hellinger` (re-exported via `public import`; see
[Canonne2022] and [Tsybakov2009] for background).

## Main definitions

* `Cslib.Probability.HypothesisSelection.mle`: maximum likelihood estimator over a nonempty finite
  family of distributions indexed by `s : Finset ι`.
* `Cslib.Probability.HypothesisSelection.mleFin`: finite specialization indexed by `Fin M`.

## Main results

* `Cslib.Probability.HypothesisSelection.mle_mem`,
  `Cslib.Probability.HypothesisSelection.le_iid_mle`: membership and optimality of `mle`.
* `Cslib.Probability.HypothesisSelection.mle_hellingerDist_gt_le_sum_bhattacharyya`: sharp
  Bhattacharyya sum bound for MLE over a finite family.
* `Cslib.Probability.HypothesisSelection.mle_hellingerDist_gt_le`,
  `Cslib.Probability.HypothesisSelection.mle_hellingerDist_ge_le`,
  `Cslib.Probability.HypothesisSelection.mleFin_hellingerDist_gt_le`,
  `Cslib.Probability.HypothesisSelection.mleFin_hellingerDist_ge_le`,
  `Cslib.Probability.HypothesisSelection.mleFin_hellingerDist_ge_le_of_log`: MLE over `M`
  candidate models returns a model within Hellinger radius `r` except with probability at most
  `(M - 1) * Real.exp (-n * r ^ 2)` when the true model lies in the family.

## References

* [Clément L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022], Appendix B
  (March 10, 2024 draft; cited for background Hellinger inequalities in `Hellinger.lean`).
* [Alexandre B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009] (full text
  not inspected; cited at book level for divergence/Hellinger background).
-/

public section

namespace Cslib.Probability.HypothesisSelection

open Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {ι α : Type*}

/-- Maximum likelihood estimator over a nonempty finite family of distributions `models` indexed by
`s : Finset ι`. Returns an index `i ∈ s` maximizing `iid (models i) n x`. -/
@[expose] noncomputable def mle (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {n : ℕ} (x : Fin n → α) : ι :=
  (Finset.exists_max_image s (fun i => (iid (models i) n x).toReal) hs).choose

/-- Membership of `mle s hs models x` in `s`. -/
theorem mle_mem (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {n : ℕ} (x : Fin n → α) : mle s hs models x ∈ s :=
  (Finset.exists_max_image s (fun i => (iid (models i) n x).toReal) hs).choose_spec.1

/-- Optimality of `mle`: the selected model maximizes `iid (models i) n x` over `s`. -/
theorem le_iid_mle (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {n : ℕ} (x : Fin n → α) {j : ι} (hj : j ∈ s) :
    iid (models j) n x ≤ iid (models (mle s hs models x)) n x := by
  ennreal_to_real using
    (Finset.exists_max_image s (fun i => (iid (models i) n x).toReal) hs).choose_spec.2 j hj

private theorem mle_hellingerDist_sum_bc [DecidableEq ι] [Finite α]
    (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (n : ℕ) (P : ι → Prop) [DecidablePred P] (hP : ¬ P i₀) :
    ((iid (models i₀) n).toOuterMeasure {x | P (mle s hs models x)}).toReal ≤
      ∑ j ∈ (s.erase i₀).filter P, bhattacharyya (models i₀) (models j) ^ n := by
  let bad : Finset ι := (s.erase i₀).filter P
  have hsub : {x : Fin n → α | P (mle s hs models x)} ⊆
      ⋃ j ∈ bad, {x | iid (models i₀) n x ≤ iid (models j) n x} := by
    intro x hx
    have hmem : mle s hs models x ∈ s := mle_mem s hs models x
    have hne : mle s hs models x ≠ i₀ := fun heq => hP (heq ▸ hx)
    refine Set.mem_iUnion₂.mpr ⟨mle s hs models x, ?_, le_iid_mle s hs models x hi₀⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hmem⟩, hx⟩
  calc ((iid (models i₀) n).toOuterMeasure {x | P (mle s hs models x)}).toReal
      ≤ ((iid (models i₀) n).toOuterMeasure
          (⋃ j ∈ bad, {x | iid (models i₀) n x ≤ iid (models j) n x})).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ j ∈ bad, ((iid (models i₀) n).toOuterMeasure
          {x | iid (models i₀) n x ≤ iid (models j) n x}).toReal :=
        toOuterMeasure_toReal_biUnion_finset_le _ _ _
    _ ≤ ∑ j ∈ bad, bhattacharyya (models i₀) (models j) ^ n :=
        Finset.sum_le_sum fun j _ => toOuterMeasure_iid_le_bhattacharyya_pow _ _ n

open Classical in
/-- Sharp Bhattacharyya sum bound for MLE over a finite family when the true model `models i₀`
lies in `s`: the probability of selecting a model outside Hellinger radius `r ≥ 0` is at most
the sum of `bhattacharyya (models i₀) (models j) ^ n` over `j ∈ s.erase i₀` beyond radius `r`. -/
theorem mle_hellingerDist_gt_le_sum_bhattacharyya [DecidableEq ι] [Finite α]
    (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r < hellingerDist (models i₀) (models (mle s hs models x))}).toReal ≤
        ∑ j ∈ (s.erase i₀).filter (fun j => r < hellingerDist (models i₀) (models j)),
          bhattacharyya (models i₀) (models j) ^ n :=
  mle_hellingerDist_sum_bc s hs models hi₀ n
    (fun j => r < hellingerDist (models i₀) (models j))
    (by simp only [hellingerDist_self]; linarith)

private theorem mle_hellingerDist_pred_le [Finite α]
    (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (P : ι → Prop) (hP0 : ¬ P i₀) (hPr : ∀ j, P j → r ≤ hellingerDist (models i₀) (models j)) :
    ((iid (models i₀) n).toOuterMeasure {x | P (mle s hs models x)}).toReal ≤
      (s.card - 1 : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) := by
  classical
  have hsum := mle_hellingerDist_sum_bc s hs models hi₀ n P hP0
  let bad := (s.erase i₀).filter P
  have hterm : ∀ j ∈ bad, bhattacharyya (models i₀) (models j) ^ n ≤
      Real.exp (-(n : ℝ) * r ^ 2) := by
    intro j hj
    have hrle : r ≤ hellingerDist (models i₀) (models j) :=
      hPr j (Finset.mem_filter.mp hj).2
    have hsq : r ^ 2 ≤ hellingerSq (models i₀) (models j) := by
      rw [← hellingerDist_sq]
      exact sq_le_sq' (by linarith) hrle
    refine (bhattacharyya_pow_le_exp_hellingerSq _ _ n).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)]
  have hcard_bad : bad.card ≤ s.card - 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_erase_of_mem hi₀).le
  refine hsum.trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul, ← Nat.cast_one, ← Nat.cast_sub hs.card_pos]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_bad) (Real.exp_pos _).le

/-- Maximum likelihood estimation over `s` (`|s| = M`) returns a model within Hellinger radius
`r ≥ 0` (strict failure `r < h`) except with probability at most `(M - 1) * exp (-n * r ^ 2)`. -/
theorem mle_hellingerDist_gt_le [Finite α]
    (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r < hellingerDist (models i₀) (models (mle s hs models x))}).toReal ≤
        (s.card - 1 : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) :=
  mle_hellingerDist_pred_le s hs models hi₀ n hr
    (fun j => r < hellingerDist (models i₀) (models j))
    (by simp only [hellingerDist_self]; linarith)
    (fun _ hj => le_of_lt hj)

/-- Non-strict Hellinger radius bound `r ≤ h` for MLE when `0 < r`. -/
theorem mle_hellingerDist_ge_le [Finite α]
    (s : Finset ι) (hs : s.Nonempty) (models : ι → _root_.PMF α)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r ≤ hellingerDist (models i₀) (models (mle s hs models x))}).toReal ≤
        (s.card - 1 : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) :=
  mle_hellingerDist_pred_le s hs models hi₀ n hr.le
    (fun j => r ≤ hellingerDist (models i₀) (models j))
    (by simp only [hellingerDist_self]; linarith)
    (fun _ hj => hj)

/-- Maximum likelihood estimator over an indexed family of `M` candidate distributions (`M > 0`).
-/
@[expose] noncomputable def mleFin {M : ℕ} [NeZero M] (models : Fin M → _root_.PMF α)
    {n : ℕ} (x : Fin n → α) : Fin M :=
  mle Finset.univ Finset.univ_nonempty models x

/-- MLE over `M` models (`M > 0`) returns a model within Hellinger radius `r ≥ 0` except with
probability at most `(M - 1) * Real.exp (-n * r ^ 2)` when `models i₀` generates the samples. -/
theorem mleFin_hellingerDist_gt_le [Finite α] {M : ℕ} [NeZero M]
    (models : Fin M → _root_.PMF α) (i₀ : Fin M) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r < hellingerDist (models i₀) (models (mleFin models x))}).toReal ≤
        (M - 1 : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) := by
  simpa only [mleFin, Finset.card_univ, Fintype.card_fin] using
    mle_hellingerDist_gt_le Finset.univ Finset.univ_nonempty models (Finset.mem_univ i₀) n hr

/-- Non-strict Hellinger radius bound for `mleFin` when `0 < r`. -/
theorem mleFin_hellingerDist_ge_le [Finite α] {M : ℕ} [NeZero M]
    (models : Fin M → _root_.PMF α) (i₀ : Fin M) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r ≤ hellingerDist (models i₀) (models (mleFin models x))}).toReal ≤
        (M - 1 : ℝ) * Real.exp (-(n : ℝ) * r ^ 2) := by
  simpa only [mleFin, Finset.card_univ, Fintype.card_fin] using
    mle_hellingerDist_ge_le Finset.univ Finset.univ_nonempty models (Finset.mem_univ i₀) n hr

/-- Sample complexity of `mleFin`: `n ≥ log (M / δ) / r ^ 2` suffices for `mleFin` to succeed
within Hellinger radius `r > 0` with failure probability at most `δ > 0`. -/
theorem mleFin_hellingerDist_ge_le_of_log [Finite α] {M : ℕ} [NeZero M]
    (models : Fin M → _root_.PMF α) (i₀ : Fin M) {n : ℕ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (hn : Real.log ((M : ℝ) / δ) / r ^ 2 ≤ n) :
    ((iid (models i₀) n).toOuterMeasure
      {x | r ≤ hellingerDist (models i₀) (models (mleFin models x))}).toReal ≤ δ := by
  refine (mleFin_hellingerDist_ge_le models i₀ n hr).trans ?_
  rw [show -(n : ℝ) * r ^ 2 = -(r ^ 2 * (n : ℝ)) by ring]
  exact Real.mul_exp_neg_le_of_log (by linarith) (by cast_linarith only [NeZero.pos M])
    (sq_pos_of_pos hr) hδ hn

end Cslib.Probability.HypothesisSelection
