/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the estimator for vectors

A vector is a table with one column, whose terminal mask is full, so the walks of the row tasks
also move the environments that retain a vertex. A vector is not compressed: its estimate is the
whole schedule of its lines, clipped to the unit interval.

## Main definitions

* `vecTable`: a vector as a table.
* `vecEstimate`: the estimate of a vector.

## Main results

* `vecEstimate_vertexNormPow_le`: the error of the estimate.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-- A vector as a table with one column. -/
@[expose] def vecTable (v : Environment P J → ZMod P → ℝ) (σ : Environment P J)
    (x y : ZMod P) : ℝ :=
  if y = 0 then v σ x else 0

private theorem vecTable_zero (v : Environment P J → ZMod P → ℝ) (σ : Environment P J)
    (x : ZMod P) :
    vecTable v σ x 0 = v σ x := by simp [vecTable]

open Classical in
private theorem rowNormPow_vecTable (F : RowFrame P J) (D : ZMod P) {s : ℕ} (hs : s ≠ 0) (N u : ℝ)
    (v : Environment P J → ZMod P → ℝ) :
    rowNormPow s N u (F.X D) (F.Y D 0) (vecTable v) = vertexNormPow s N u (F.X D) v := by
  unfold rowNormPow vertexNormPow
  congr 1
  refine expect_congr rfl fun σ _ => sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (0 : ZMod P) (by
    simp only [mem_filter, mem_univ, true_and]
    exact retainedMask_zero _ _ _ _ _) fun y _ hy => by simp [vecTable, hy, hs], vecTable_zero]

open Classical in
/-- The mean of a vector over the environments that retain the vertex. -/
@[expose] noncomputable def vecMean (F : RowFrame P J) (D : ZMod P)
    (v : Environment P J → ZMod P → ℝ) (x : ZMod P) : ℝ :=
  𝔼 σ ∈ ({σ | F.X D σ x} : Finset (Environment P J)), v σ x

open Classical in
private theorem rowSliceMean_vecTable (F : RowFrame P J) (D : ZMod P)
    (v : Environment P J → ZMod P → ℝ) (x y : ZMod P) :
    rowSliceMean (F.X D) (F.Y D 0) (vecTable v) x y = if y = 0 then vecMean F D v x else 0 := by
  have hfilter : ({σ | F.X D σ x ∧ F.Y D 0 σ y} : Finset (Environment P J)) =
      ({σ | F.X D σ x} : Finset (Environment P J)) :=
    filter_congr fun σ _ => and_iff_left (retainedMask_zero _ _ _ _ _)
  unfold rowSliceMean vecMean
  rw [hfilter]
  split_ifs with h
  · simp [vecTable, h]
  · simp [vecTable, h]

/-- The estimate of a vector at budget `M`, from the lines `Z i m`, all of the same scale. -/
@[expose] noncomputable def vecEstimate {I : Type} (F : RowFrame P J) (D : ZMod P) (l M : ℕ)
    (S : Finset I) (Z : I → ℕ → Environment P J → ZMod P → ℝ) (σ : Environment P J)
    (x : ZMod P) : ℝ :=
  max 0 (min 1 (slackPrefix (F.walk D 0) l M 2 S (fun _ => 0) (fun i m => vecTable (Z i m)) 1 σ
    x 0))

theorem vecEstimate_mem {I : Type} (F : RowFrame P J) (D : ZMod P) (l M : ℕ) (S : Finset I)
    (Z : I → ℕ → Environment P J → ZMod P → ℝ) (σ : Environment P J) (x : ZMod P) :
    vecEstimate F D l M S Z σ x ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

open Classical in
/-- **The error of a vector.** The truth `w` is the sum of the true means of the lines `Z₀`, and the
errors of the lines are paid by the budget. -/
theorem vecEstimate_vertexNormPow_le {I : Type} (F : RowFrame P J) (D : ZMod P) {l M : ℕ}
    (hl : walkContraction J ^ (2 * l) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (S : Finset I) (Z₀ : I → Environment P J → ZMod P → ℝ)
    (Z : I → ℕ → Environment P J → ZMod P → ℝ) (E : I → ℕ → ℝ) (w : ZMod P → ℝ)
    (hw : ∀ x, w x ∈ Set.Icc 0 1) (hZ0 : ∀ i ∈ S, ∀ σ x, Z i 0 σ x = 0)
    (hmean : ∀ x, w x = ∑ i ∈ S, vecMean F D (Z₀ i) x)
    (hE : ∀ i ∈ S, ∀ m, Admits M 0 m → 0 ≤ E i m ∧ vertexNormPow 4 N (rate F.u) (F.X D)
      (fun σ x => Z₀ i σ x - Z i m σ x) ≤ E i m ^ 4)
    (hpay : ∀ i ∈ S, Pays M 0 δ (E i)) :
    vertexNormPow 4 N (rate F.u) (F.X D) (fun σ x => w x - vecEstimate F D l M S Z σ x) ≤
      (30 * (#S * δ)) ^ 4 := by
  have hNu : 0 ≤ N * rate F.u := mul_nonneg hN.le (rate_pos _).le
  set T := slackPrefix (F.walk D 0) l M 2 S (fun _ => 0) (fun i m => vecTable (Z i m)) 1
  set m₀ := lastBudget M 1 2 0
  have hm₀ : Admits M 0 m₀ := admits_lastBudget _ _ _
  -- the column of a table
  have hcolumn (Q : Environment P J → ZMod P → ZMod P → ℝ) :
      vertexNormPow 4 N (rate F.u) (F.X D) (fun σ x => Q σ x 0) ≤
        rowNormPow 4 N (rate F.u) (F.X D) (F.Y D 0) Q := by
    unfold rowNormPow vertexNormPow
    refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
      (inv_nonneg.2 hNu)
    exact single_le_sum (f := fun y => |Q σ x y| ^ 4) (fun _ _ => by positivity)
      (mem_filter.2 ⟨mem_univ _, retainedMask_zero _ _ _ _ _⟩)
  -- the mean of a vector
  have hmeanle (v : Environment P J → ZMod P → ℝ) :
      vertexNormPow 4 N (rate F.u) (F.X D) (fun _ x => vecMean F D v x) ≤
        vertexNormPow 4 N (rate F.u) (F.X D) v := by
    rw [← rowNormPow_vecTable F D (by decide) N _ v]
    have h := rowNormPow_conditionalTableMean_le (s := 4) (N := N) (u := rate F.u) (by decide) hNu
      (F.X D) (F.Y D 0) (vecTable v)
    refine (le_of_eq ?_).trans ((hcolumn fun _ x y =>
      conditionalTableMean (F.X D) (F.Y D 0) (vecTable v) x y).trans h)
    congr 1
    funext σ x
    exact ((rowSliceMean_vecTable F D v x 0).trans (by simp)).symm
  have hTmean (x : ZMod P) : rowSliceMean (F.X D) (F.Y D 0) T x 0 =
      ∑ i ∈ S, vecMean F D (Z i m₀) x := by
    refine (rowSliceMean_slackPrefix (F.walk D 0) l M 2 S (fun _ => 0)
      (fun i m => vecTable (Z i m)) 1 (fun i hi σ x y => by simp [vecTable, hZ0 i hi]) x 0).trans ?_
    exact sum_congr rfl fun i _ => (rowSliceMean_vecTable F D _ x 0).trans (by simp [m₀])
  -- the mean error
  have hmeanerr : vertexNormPow 4 N (rate F.u) (F.X D) (fun _ x =>
      w x - rowSliceMean (F.X D) (F.Y D 0) T x 0) ≤ (#S * (3 * δ)) ^ 4 := by
    have hone : ∀ i ∈ S, vertexNormPow 4 N (rate F.u) (F.X D) (fun _ x =>
        vecMean F D (fun σ x => Z₀ i σ x - Z i m₀ σ x) x) ≤ (3 * δ) ^ 4 := by
      intro i hi
      obtain ⟨h0, h1⟩ := hE i hi m₀ hm₀
      refine (hmeanle _).trans (h1.trans (pow_le_pow_left₀ h0 ?_ 4))
      have := (hpay i hi).mean_le hδ 1
      have hb : binNormCost 4 (((0 : ℤ)) : ℝ) = 1 := by simp [binNormCost]
      have hs : scaleMajorant 0 = 1 := by simp [scaleMajorant]
      rw [hb, hs, one_mul, mul_one, pow_one] at this
      linarith
    have h := vertexNormPow_sum_le_pow_sum (p := 4) (X := F.X D) (by decide) hNu S
      (fun i (_ : Environment P J) x => vecMean F D (fun σ x => Z₀ i σ x - Z i m₀ σ x) x)
      (fun _ => 1) (fun _ => 3 * δ) (fun _ _ => zero_le_one) (fun _ _ => by positivity) hone
    simp only [one_mul, sum_const, nsmul_eq_mul] at h
    refine (le_of_eq ?_).trans h
    congr 1
    funext σ x
    rw [hTmean, hmean, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [vecMean, expect_sub_distrib]
  -- the noise
  have hnoise : vertexNormPow 4 N (rate F.u) (F.X D) (fun σ x =>
      T σ x 0 - rowSliceMean (F.X D) (F.Y D 0) T x 0) ≤ (#S * δ) ^ 4 := by
    have hdiff : ∀ i ∈ S, ∀ m < lastBudget M 1 2 0, rowNormPow 4 N (rate F.u) (F.X D) (F.Y D 0)
        (fun σ x y => vecTable (Z i (m + 1)) σ x y - vecTable (Z i m) σ x y) ≤
          (4 * δ * 2 ^ (M - (m + 1))) ^ 4 := by
      intro i hi m hm
      have hmM : m + 1 + scaleCutoff 2 0 ≤ M := ((le_lastBudget_iff m.succ_pos).1 hm).2
      obtain ⟨h0, h1⟩ := hE i hi m (.inr (by omega))
      obtain ⟨h0', h1'⟩ := hE i hi (m + 1) (.inr hmM)
      have hps := (hpay i hi).sub_le hδ hmM
      rw [Int.cast_zero, max_self, Real.rpow_zero, one_mul] at hps
      have heq : (fun σ x y => vecTable (Z i (m + 1)) σ x y - vecTable (Z i m) σ x y) =
          vecTable (fun σ x => Z i (m + 1) σ x - Z i m σ x) := by
        funext σ x y
        simp only [vecTable]
        split_ifs <;> simp
      rw [heq, rowNormPow_vecTable F D (by decide)]
      have h := vertexNormPow_sub_le_pow_add (X := F.X D) (by decide) hNu _ _ h0 h0' h1 h1'
      refine (le_of_eq ?_).trans (h.trans (pow_le_pow_left₀ (by linarith) hps 4))
      congr 1
      funext σ x
      ring
    have hcard : ∀ z, #{i ∈ S | scaleCutoff 2 ((fun _ => 0 : I → ℤ) i) ≤ z} ≤ #S * z := by
      intro z
      rcases z with _ | z
      · simp [scaleCutoff]
      · exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_right _ z.succ_pos)
    have h : rowNormPow 4 N (rate F.u) (F.X D) (F.Y D 0) (fun σ x y => T σ x y -
        rowSliceMean (F.X D) (F.Y D 0) T x y) ≤ (#S * (3 * (4 * δ)) * (1 / 64) ^ 1) ^ 4 :=
      rowNormPow_slackPrefix_sub_mean_le (F.walk D 0) l M 2 S (fun _ => 0)
        (fun i m => vecTable (Z i m)) 1 hNu (F.walk_le D 0) (walkContraction_nonneg J) two_pos hl
        (mul_nonneg (by norm_num) hδ) hcard hdiff
    refine (hcolumn fun σ x y => T σ x y - rowSliceMean (F.X D) (F.Y D 0) T x y).trans
      (h.trans (pow_le_pow_left₀ (by positivity) ?_ 4))
    have : 0 ≤ (#S : ℝ) * δ := by positivity
    rw [pow_one]
    linarith
  have h := vertexNormPow_sub_le_pow_add (X := F.X D) (by decide) hNu _ _ (by positivity)
    (by positivity) hmeanerr hnoise
  have hclip : vertexNormPow 4 N (rate F.u) (F.X D) (fun σ x => w x - vecEstimate F D l M S Z σ x) ≤
      vertexNormPow 4 N (rate F.u) (F.X D) (fun σ x => w x - T σ x 0) := by
    unfold vertexNormPow
    refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
      (inv_nonneg.2 hNu)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    obtain ⟨h0, h1⟩ := hw x
    change |w x - max 0 (min 1 (T σ x 0))| ≤ _
    rcases le_total (T σ x 0) 1 with h | h
    · rw [min_eq_right h]
      rcases le_total 0 (T σ x 0) with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h', sub_zero, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
        linarith
    · rw [min_eq_left h, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  refine hclip.trans ((le_of_eq ?_).trans (h.trans (pow_le_pow_left₀ (by positivity) ?_ 4)))
  · congr 1
    funext σ x
    ring
  · have : 0 ≤ (#S : ℝ) * δ := by positivity
    linarith

end Matrix.HierarchyParams.H4RankEnvironment
