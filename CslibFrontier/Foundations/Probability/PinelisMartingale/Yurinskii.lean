/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-sided Yurinskii-type concentration inequalities for independent random vectors

Proves two-sided non-maximal concentration inequalities for `|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖|` (the
`x = 0` independent-sum special case) of independent random vectors in an arbitrary separable
Banach space (without smoothness assumptions), combining Pinelis's Doob-martingale / conditional
exponential estimate ([Pinelis1994], Section 5, pp. 1690–1691; `arXiv:1208.2200v2`, Lemma 5.2,
pp. 16–17) with the one-step MGF series/variational method of [Pinelis1994], Section 3 and
Section 8 (Theorems 8.5–8.7, pp. 1703–1704). Also proves a McDiarmid/Hoeffding corollary for
`‖∑_i X_i‖` under a.s. norm bounds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal NNReal Topology

namespace Cslib.ForMathlib.Probability

open PinelisInternal

/-! ### Doob-martingale one-step exponential bounds in separable Banach spaces -/

private noncomputable def tailAvg {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) (g : (∀ _ : Fin n, E) → ℝ) :
    ℕ → (∀ _ : Fin n, E) → ℝ
  | 0, v => g v
  | t + 1, v =>
    if h : t < n then
      let j : Fin n := ⟨n - 1 - t, by omega⟩
      ∫ z, tailAvg μ g t (Function.update v j z) ∂μ j
    else tailAvg μ g t v

private lemma tailAvg_update_eq_of_le {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) (g : (∀ _ : Fin n, E) → ℝ) :
    ∀ (t : ℕ) (j : Fin n), n - t ≤ j.val →
      ∀ v z, tailAvg μ g t (Function.update v j z) = tailAvg μ g t v
  | 0, j, hj, v, z => by omega
  | t + 1, j, hj, v, z => by
    dsimp only [tailAvg]
    split_ifs with ht
    · by_cases hjk : j.val = n - 1 - t
      · have heq : ∀ hk, (⟨n - 1 - t, hk⟩ : Fin n) = j := fun _ => Fin.ext hjk.symm
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        simp only [heq, Function.update_idem]
      · have hle : n - t ≤ j.val := by omega
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Function.update_comm (fun h => hjk (Fin.ext_iff.mp h)),
          tailAvg_update_eq_of_le μ g t j hle]
    · have hle : n - t ≤ j.val := by omega
      exact tailAvg_update_eq_of_le μ g t j hle v z

private lemma abs_sub_le_sum_norm_of_coord_lip {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {F : (∀ _ : Fin n, E) → ℝ}
    (hF : ∀ (j : Fin n) v x y, |F (Function.update v j x) - F (Function.update v j y)| ≤ ‖x - y‖)
    (u w : ∀ _ : Fin n, E) :
    |F u - F w| ≤ ∑ j : Fin n, ‖u j - w j‖ := by
  classical
  have hstep : ∀ s : Finset (Fin n),
      |F (fun i => if i ∈ s then u i else w i) - F w| ≤ ∑ j ∈ s, ‖u j - w j‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      let p : ∀ _ : Fin n, E := fun i => if i ∈ s then u i else w i
      have hupd : (fun i => if i ∈ insert j s then u i else w i) = Function.update p j (u j) :=
        funext fun i => by by_cases hi : i = j <;> simp [p, hi]
      have hp : p = Function.update p j (w j) :=
        funext fun i => by by_cases hi : i = j <;> simp [p, hi, hj]
      have hloc : |F (Function.update p j (u j)) - F p| ≤ ‖u j - w j‖ := by
        have hF0 := hF j p (u j) (w j)
        rwa [← hp] at hF0
      rw [hupd, Finset.sum_insert hj]
      exact (abs_sub_le (F (Function.update p j (u j))) (F p) (F w)).trans
        (add_le_add hloc ih)
  simpa using hstep Finset.univ

private lemma integrable_update_of_sum_norm_lip {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {n : ℕ} {F : (∀ _ : Fin n, E) → ℝ}
    (hF_cont : Continuous F) (hF_lip : ∀ u w, |F u - F w| ≤ ∑ i : Fin n, ‖u i - w i‖)
    {ν : Measure E} [IsFiniteMeasure ν] (hnorm : Integrable (fun z : E => ‖z‖) ν)
    (v : ∀ _ : Fin n, E) (j : Fin n) :
    Integrable (fun z => F (Function.update v j z)) ν := by
  have hupd_cont : Continuous (Function.update v j) :=
    continuous_pi fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hk]; exact continuous_const
  refine ((integrable_const |F (Function.update v j 0)|).add hnorm).mono'
    (hF_cont.comp hupd_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have htri : |F (Function.update v j z)| ≤
      |F (Function.update v j 0)| + |F (Function.update v j z) - F (Function.update v j 0)| := by
    have h := abs_sub_le (F (Function.update v j z)) (F (Function.update v j 0)) 0
    simp only [sub_zero] at h
    linarith
  have hsum : ∑ i : Fin n, ‖Function.update v j z i - Function.update v j 0 i‖ = ‖z‖ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hbd := (hF_lip (Function.update v j z) (Function.update v j 0)).trans_eq hsum
  rw [Real.norm_eq_abs]
  exact htri.trans (add_le_add le_rfl hbd)

private lemma tailAvg_lip {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (μ : ∀ _ : Fin n, Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖) :
    ∀ t : ℕ, (∀ u w, |tailAvg μ g t u - tailAvg μ g t w| ≤ ∑ i : Fin n, ‖u i - w i‖) ∧
      Continuous (tailAvg μ g t) ∧
      (∀ (j : Fin n) v, Integrable (fun z => tailAvg μ g t (Function.update v j z)) (μ j))
  | 0 => by
    have hlip := abs_sub_le_sum_norm_of_coord_lip hg_lip
    exact ⟨hlip, hg_cont, fun j v => integrable_update_of_sum_norm_lip hg_cont hlip (hnorm j) v j⟩
  | t + 1 => by
    obtain ⟨hlip_t, hcont_t, hint_t⟩ := tailAvg_lip μ hnorm hg_cont hg_lip t
    have hlip : ∀ u w,
        |tailAvg μ g (t + 1) u - tailAvg μ g (t + 1) w| ≤ ∑ i : Fin n, ‖u i - w i‖ := by
      intro u w
      dsimp only [tailAvg]
      split_ifs with ht
      · let j : Fin n := ⟨n - 1 - t, by omega⟩
        have hsub : ∫ z, tailAvg μ g t (Function.update u j z) ∂μ j -
            ∫ z, tailAvg μ g t (Function.update w j z) ∂μ j =
            ∫ z, (tailAvg μ g t (Function.update u j z) -
              tailAvg μ g t (Function.update w j z)) ∂μ j :=
          (integral_sub (hint_t j u) (hint_t j w)).symm
        rw [hsub]
        calc |∫ z, (tailAvg μ g t (Function.update u j z) -
                tailAvg μ g t (Function.update w j z)) ∂μ j|
            ≤ ∫ z, |tailAvg μ g t (Function.update u j z) -
                tailAvg μ g t (Function.update w j z)| ∂μ j := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun z => tailAvg μ g t (Function.update u j z) -
                  tailAvg μ g t (Function.update w j z))
          _ ≤ ∫ _z, ∑ i : Fin n, ‖u i - w i‖ ∂μ j := by
              refine integral_mono ((hint_t j u).sub (hint_t j w)).abs
                (integrable_const _) fun z => ?_
              refine (hlip_t _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              by_cases hi : i = j <;> simp [hi]
          _ = ∑ i : Fin n, ‖u i - w i‖ := by simp
      · exact hlip_t u w
    have hcont : Continuous (tailAvg μ g (t + 1)) :=
      (LipschitzWith.of_dist_le_mul (K := (n : ℝ≥0)) fun u w => by
        rw [NNReal.coe_natCast, Real.dist_eq]
        calc |tailAvg μ g (t + 1) u - tailAvg μ g (t + 1) w|
            ≤ ∑ i : Fin n, ‖u i - w i‖ := hlip u w
          _ ≤ ∑ _i : Fin n, dist u w :=
              Finset.sum_le_sum fun i _ => (dist_eq_norm (u i) (w i)) ▸ dist_le_pi_dist u w i
          _ = n * dist u w := by simp).continuous
    exact ⟨hlip, hcont, fun j v => integrable_update_of_sum_norm_lip hcont hlip (hnorm j) v j⟩

private lemma tailAvg_coord_continuous_lip {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (μ : ∀ _ : Fin n, Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    (t : ℕ) (i : Fin n) (v : ∀ _ : Fin n, E) :
    Continuous (fun z => tailAvg μ g t (Function.update v i z)) ∧
      ∀ z, |tailAvg μ g t (Function.update v i z) -
        tailAvg μ g t (Function.update v i 0)| ≤ ‖z‖ := by
  obtain ⟨hlip, hcont, _⟩ := tailAvg_lip μ hnorm hg_cont hg_lip t
  refine ⟨hcont.comp (continuous_pi fun k => ?_), fun z => ?_⟩
  · by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hk]; exact continuous_const
  · refine (hlip _ _).trans_eq ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma tailAvg_integral_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖) :
    ∀ t : ℕ, Integrable (tailAvg μ g t) (Measure.pi μ) ∧
      ∫ v, tailAvg μ g t v ∂Measure.pi μ = ∫ v, g v ∂Measure.pi μ
  | 0 => by
    have hsum_int : Integrable (fun v : ∀ _ : Fin n, E => |g 0| + ∑ i : Fin n, ‖v i‖)
        (Measure.pi μ) := by
      refine (integrable_const |g 0|).add (integrable_finsetSum _ fun i _ => ?_)
      exact (measurePreserving_eval μ i).integrable_comp_of_integrable (hnorm i)
    have hint0 : Integrable g (Measure.pi μ) := by
      refine hsum_int.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
      have hlip := abs_sub_le_sum_norm_of_coord_lip hg_lip v 0
      have htri : |g v| ≤ |g 0| + |g v - g 0| := by
        have h := abs_sub_le (g v) (g 0) 0
        simp only [sub_zero] at h
        linarith
      rw [Real.norm_eq_abs]
      exact htri.trans (add_le_add le_rfl (by simpa using hlip))
    exact ⟨hint0, rfl⟩
  | t + 1 => by
    obtain ⟨ih_int, ih_eq⟩ := tailAvg_integral_eq μ hnorm hg_cont hg_lip t
    dsimp only [tailAvg]
    split_ifs with ht
    · let j : Fin n := ⟨n - 1 - t, by omega⟩
      have hint1 : Integrable (fun v => ∫ z, tailAvg μ g t (Function.update v j z) ∂μ j)
          (Measure.pi μ) :=
        ((measurePreserving_update μ j).integrable_comp_of_integrable ih_int).integral_prod_left
      refine ⟨hint1, ?_⟩
      rw [integral_integral_update μ ih_int j, ih_eq]
    · exact ⟨ih_int, ih_eq⟩

private lemma tailAvg_top_eq_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    (v : ∀ _ : Fin n, E) :
    tailAvg μ g n v = ∫ w, g w ∂Measure.pi μ := by
  have hconst : ∀ u : ∀ _ : Fin n, E, tailAvg μ g n u = tailAvg μ g n 0 := fun u => by
    have hp : ∀ k ≤ n, tailAvg μ g n (fun j : Fin n => if j.val < k then u j else 0) =
        tailAvg μ g n 0 := fun k hk => by
      induction k with
      | zero => simp [Pi.zero_def]
      | succ k ih =>
        let j0 : Fin n := ⟨k, hk⟩
        have hupd : (fun j : Fin n => if j.val < k + 1 then u j else 0) =
            Function.update (fun j : Fin n => if j.val < k then u j else 0) j0 (u j0) := by
          ext i
          by_cases hi : i = j0
          · subst hi; simp [j0]
          · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [hi, hiff]
        rw [hupd, tailAvg_update_eq_of_le μ g n j0 (by simp)]
        exact ih (Nat.le_of_succ_le hk)
    simpa using hp n le_rfl
  rw [hconst v, ← (tailAvg_integral_eq μ hnorm hg_cont hg_lip n).2]
  calc tailAvg μ g n 0
      = ∫ _w, tailAvg μ g n 0 ∂Measure.pi μ := by simp
    _ = ∫ w, tailAvg μ g n w ∂Measure.pi μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => (hconst w).symm)

private lemma dPi_sum_eq_sub_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    (v : ∀ _ : Fin n, E) :
    ∑ i : Fin n, (tailAvg μ g (n - 1 - i.val) v - tailAvg μ g (n - i.val) v) =
      g v - ∫ w, g w ∂Measure.pi μ := by
  have hsum : ∑ i : Fin n, (tailAvg μ g (n - 1 - i.val) v - tailAvg μ g (n - i.val) v) =
      ∑ k ∈ Finset.range n, (tailAvg μ g k v - tailAvg μ g (k + 1) v) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => tailAvg μ g (n - 1 - k) v - tailAvg μ g (n - k) v)]
    refine (Finset.sum_congr rfl fun k hk => ?_).trans
      (Finset.sum_range_reflect (fun k => tailAvg μ g k v - tailAvg μ g (k + 1) v) n)
    have hk' : k < n := Finset.mem_range.mp hk
    rw [show n - k = n - 1 - k + 1 by omega]
  rw [hsum, Finset.sum_range_sub' (fun k => tailAvg μ g k v) n, tailAvg,
    tailAvg_top_eq_integral μ hnorm hg_cont hg_lip v]

private lemma integrable_pi_prod_of_integrable {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : Fin n → E → ℝ} (hf : ∀ i, Integrable (f i) (μ i)) (s : Finset (Fin n)) :
    Integrable (fun v : ∀ _ : Fin n, E => ∏ i ∈ s, f i (v i)) (Measure.pi μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsm : AEStronglyMeasurable
        (fun v : ∀ _ : Fin n, E => ∏ j ∈ insert i s, f j (v j)) (Measure.pi μ) :=
      Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
        ((measurePreserving_eval μ j).integrable_comp_of_integrable (hf j)).aestronglyMeasurable
    have hΦ := measurePreserving_update μ i
    rw [← hΦ.map_eq, integrable_map_measure (hΦ.map_eq.symm ▸ hsm) hΦ.measurable.aemeasurable]
    have hcomp : ((fun v => ∏ j ∈ insert i s, f j (v j)) ∘
          fun p : (∀ _ : Fin n, E) × E => Function.update p.1 i p.2) =
        fun p => (∏ j ∈ s, f j (p.1 j)) * f i p.2 := by
      ext p
      simp only [Function.comp_apply, Finset.prod_insert hi, Function.update_self, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun heq => by subst heq; exact hi hj)]
    rw [hcomp]
    exact ih.mul_prod (hf i)

private lemma exp_le_one_add_add_exp_sub {u M : ℝ} (hu : |u| ≤ M) :
    exp u ≤ 1 + u + (exp M - 1 - M) := by
  have hs1 := (exp_sub_one_sub_hasSum u).summable
  have hs2 := (exp_sub_one_sub_hasSum M).summable
  have hle : exp u - 1 - u ≤ exp M - 1 - M := by
    rw [← (exp_sub_one_sub_hasSum u).tsum_eq, ← (exp_sub_one_sub_hasSum M).tsum_eq]
    refine hs1.tsum_le_tsum (fun k => ?_) hs2
    have hpow : u ^ (k + 2) ≤ M ^ (k + 2) :=
      (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg u) hu _)
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  linarith

private lemma integrable_of_lip_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {H : E → ℝ}
    (hH_cont : Continuous H) (hH_lip : ∀ z, |H z - H 0| ≤ ‖z‖)
    (hnorm : Integrable (fun z => ‖z‖) ν) :
    Integrable (fun z => H z - H 0) ν ∧ Integrable H ν := by
  have hH0 : Integrable (fun z => H z - H 0) ν :=
    hnorm.mono' (hH_cont.sub continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hH_lip z)
  exact ⟨hH0, (hH0.add (integrable_const (H 0))).congr
    (Filter.Eventually.of_forall fun _ => sub_add_cancel _ _)⟩

private lemma exp_lip_step_le_exp_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {H : E → ℝ} (hH_cont : Continuous H) (hH_lip : ∀ z, |H z - H 0| ≤ ‖z‖)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hexp : Integrable (fun z => exp (lam * ‖z‖)) ν)
    (hnorm : Integrable (fun z => ‖z‖) ν) :
    ∫ z, exp (lam * (H z - ∫ x, H x ∂ν)) ∂ν ≤
      exp (∫ z, (exp (lam * ‖z‖) - 1 - lam * ‖z‖) ∂ν) := by
  obtain ⟨hH0_int, hH_int⟩ := integrable_of_lip_zero hH_cont hH_lip hnorm
  let b : ℝ := lam * ∫ x, (H x - H 0) ∂ν
  let a : ℝ := ∫ x, (exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂ν
  have heq_mean : ∀ z, lam * (H z - ∫ x, H x ∂ν) = lam * (H z - H 0) - b := fun z => by
    have hs : ∫ x, (H x - H 0) ∂ν = ∫ x, H x ∂ν - H 0 := by
      simpa using integral_sub hH_int (integrable_const (H 0))
    dsimp only [b]; rw [hs]; ring
  have hexp_H_int : Integrable (fun z => exp (lam * (H z - H 0))) ν := by
    refine hexp.mono' ((Real.continuous_exp.comp
      (continuous_const.mul (hH_cont.sub continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hH_lip z)) hlam)
  have hrhs_int : Integrable (fun z => 1 + lam * (H z - H 0) +
      (exp (lam * ‖z‖) - 1 - lam * ‖z‖)) ν :=
    ((integrable_const 1).add (hH0_int.const_mul lam)).add
      (((hexp.sub (integrable_const 1)).sub (hnorm.const_mul lam)))
  have hInt1 : ∫ z, exp (lam * (H z - H 0)) ∂ν ≤ 1 + b + a := by
    have hpt : ∀ z, exp (lam * (H z - H 0)) ≤
        1 + lam * (H z - H 0) + (exp (lam * ‖z‖) - 1 - lam * ‖z‖) := fun z => by
      refine exp_le_one_add_add_exp_sub ?_
      rw [abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left (hH_lip z) hlam
    have hmono := integral_mono hexp_H_int hrhs_int hpt
    have hsm : ∫ z, lam * (H z - H 0) ∂ν = b := by
      simpa [b] using integral_const_mul lam (fun z => H z - H 0)
    have hadd1 := integral_add ((integrable_const 1).add (hH0_int.const_mul lam))
      ((hexp.sub (integrable_const 1)).sub (hnorm.const_mul lam))
    have hadd2 := integral_add (integrable_const (1 : ℝ)) (hH0_int.const_mul lam)
    have hones : ∫ _z : E, (1 : ℝ) ∂ν = 1 := by simp
    refine hmono.trans_eq ?_
    calc ∫ z, 1 + lam * (H z - H 0) + (exp (lam * ‖z‖) - 1 - lam * ‖z‖) ∂ν
        = ∫ z, (1 + lam * (H z - H 0)) ∂ν + a := hadd1
      _ = (1 + b) + a := by rw [hadd2, hones, hsm]
      _ = 1 + b + a := by ring
  calc ∫ z, exp (lam * (H z - ∫ x, H x ∂ν)) ∂ν
      = ∫ z, exp (-b) * exp (lam * (H z - H 0)) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only; rw [heq_mean z, sub_eq_add_neg, Real.exp_add, mul_comm]
    _ = exp (-b) * ∫ z, exp (lam * (H z - H 0)) ∂ν := integral_const_mul _ _
    _ ≤ exp (-b) * (1 + b + a) := mul_le_mul_of_nonneg_left hInt1 (exp_pos _).le
    _ ≤ exp (-b) * exp (b + a) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b + a)]) (exp_pos _).le
    _ = exp a := by rw [← Real.exp_add]; congr 1; ring

private lemma exp_lip_step_le_subgaussian {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {H : E → ℝ} (hH_cont : Continuous H) (hH_lip : ∀ z, |H z - H 0| ≤ ‖z‖)
    {lam c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ᵐ z ∂ν, ‖z‖ ≤ c) :
    ∫ z, exp (lam * (H z - ∫ x, H x ∂ν)) ∂ν ≤ exp (c ^ 2 * lam ^ 2 / 2) := by
  have hb : ∀ᵐ z ∂ν, H z ∈ Set.Icc (H 0 - c) (H 0 + c) := by
    filter_upwards [hc] with z hz
    have hab := (hH_lip z).trans hz
    exact ⟨by linarith [neg_le_of_abs_le hab], by linarith [le_of_abs_le hab]⟩
  have hsub := hasSubgaussianMGF_of_mem_Icc hH_cont.measurable.aemeasurable hb
  have hmgf := hsub.mgf_le lam
  have hnn : (((‖H 0 + c - (H 0 - c)‖₊ / 2 : NNReal) ^ 2 : NNReal) : ℝ) = c ^ 2 := by
    have hdiff : H 0 + c - (H 0 - c) = 2 * c := by ring
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, hdiff,
      Real.norm_of_nonneg (by linarith)]
    ring
  rw [mgf] at hmgf
  rwa [hnn] at hmgf

private lemma integrable_exp_map {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Ω → E} (hX : AEMeasurable X P) {lam : ℝ}
    (h : Integrable (fun ω => exp (lam * ‖X ω‖)) P) :
    Integrable (fun z => exp (lam * ‖z‖)) (P.map X) := by
  have hsm : AEStronglyMeasurable (fun z => exp (lam * ‖z‖)) (P.map X) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  exact (integrable_map_measure hsm hX).mpr h

private lemma integrable_norm_map {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Ω → E} (hX : AEMeasurable X P) (h : Integrable (fun ω => ‖X ω‖) P) :
    Integrable (fun z => ‖z‖) (P.map X) :=
  (integrable_map_measure continuous_norm.aestronglyMeasurable hX).mpr h

private lemma tailAvg_succ_eval {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) (g : (∀ _ : Fin n, E) → ℝ) (i : Fin n) (v : ∀ _ : Fin n, E) :
    tailAvg μ g (n - i.val) v =
      ∫ z, tailAvg μ g (n - 1 - i.val) (Function.update v i z) ∂μ i := by
  have hi_lt := i.isLt
  have hsucc : n - i.val = (n - 1 - i.val) + 1 := by omega
  rw [hsucc]
  dsimp only [tailAvg]
  split_ifs with h
  · have heq_idx : ∀ hk, (⟨n - 1 - (n - 1 - i.val), hk⟩ : Fin n) = i :=
      fun _ => Fin.ext (by dsimp; omega)
    simp only [heq_idx]
  · exact absurd (by omega : n - 1 - i.val < n) h

private lemma yurinskii_pi_d_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (μ : ∀ _ : Fin n, Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hnorm : ∀ i, Integrable (fun z : E => ‖z‖) (μ i))
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    (i : Fin n) (v : ∀ _ : Fin n, E) :
    tailAvg μ g (n - 1 - i.val) v - tailAvg μ g (n - i.val) v ≤
      ‖v i‖ + ∫ z, ‖z‖ ∂μ i := by
  obtain ⟨hH_cont, hH_lip⟩ :=
    tailAvg_coord_continuous_lip μ hnorm hg_cont hg_lip (n - 1 - i.val) i v
  let H : E → ℝ := fun z => tailAvg μ g (n - 1 - i.val) (Function.update v i z)
  obtain ⟨hH0_int, hH_int⟩ := integrable_of_lip_zero hH_cont hH_lip (hnorm i)
  have hsub_int : ∫ z, (H z - H 0) ∂μ i = ∫ z, H z ∂μ i - H 0 := by
    have hH' : Integrable H (μ i) := hH_int
    rw [integral_sub hH' (integrable_const (H 0)), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  have h1 : H (v i) - H 0 ≤ ‖v i‖ := (le_abs_self _).trans (hH_lip (v i))
  have h2 : H 0 - ∫ z, H z ∂μ i ≤ ∫ z, ‖z‖ ∂μ i := by
    rw [← neg_sub, ← hsub_int]
    refine (neg_le_abs _).trans (le_trans ?_ (integral_mono hH0_int.abs (hnorm i) hH_lip))
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => H z - H 0)
  rw [show tailAvg μ g (n - 1 - i.val) v = H (v i) by simp [H], tailAvg_succ_eval μ g i v]
  change H (v i) - ∫ z, H z ∂μ i ≤ _
  linarith

private lemma yurinskii_pi_exp_sub_mean_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (μ : ∀ _ : Fin n, Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    {lam : ℝ} (hlam : 0 ≤ lam) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hX_exp : ∀ i, Integrable (fun z => exp (lam * ‖z‖)) (μ i))
    (hnorm : ∀ i, Integrable (fun z => ‖z‖) (μ i))
    (hstep : ∀ (i : Fin n) v,
      ∫ z, exp (lam * (tailAvg μ g (n - 1 - i.val) (Function.update v i z) -
        ∫ x, tailAvg μ g (n - 1 - i.val) (Function.update v i x) ∂μ i)) ∂μ i ≤ B i) :
    ∫ v, exp (lam * (g v - ∫ w, g w ∂Measure.pi μ)) ∂Measure.pi μ ≤ ∏ i : Fin n, B i := by
  let d : Fin n → (∀ _ : Fin n, E) → ℝ := fun i v =>
    tailAvg μ g (n - 1 - i.val) v - tailAvg μ g (n - i.val) v
  let F : Fin n → (∀ _ : Fin n, E) → ℝ := fun i v => exp (lam * d i v)
  have hF_nn : ∀ i v, 0 ≤ F i v := fun _ _ => (exp_pos _).le
  have hadapted : ∀ i j : Fin n, i < j → ∀ v z, F i (Function.update v j z) = F i v := by
    intro i j hij v z
    dsimp only [F, d]
    rw [tailAvg_update_eq_of_le μ g (n - 1 - i.val) j (by omega),
      tailAvg_update_eq_of_le μ g (n - i.val) j (by omega)]
  have hF_bd : ∀ (i : Fin n) v, F i v ≤ exp (lam * ∫ z, ‖z‖ ∂μ i) * exp (lam * ‖v i‖) := by
    intro i v
    have hd := yurinskii_pi_d_le μ hnorm hg_cont hg_lip i v
    calc F i v = exp (lam * d i v) := rfl
      _ ≤ exp (lam * (‖v i‖ + ∫ z, ‖z‖ ∂μ i)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hlam)
      _ = exp (lam * ∫ z, ‖z‖ ∂μ i) * exp (lam * ‖v i‖) := by rw [mul_add, Real.exp_add, mul_comm]
  have hint : ∀ s : Finset (Fin n),
      Integrable (fun v => ∏ i ∈ s, F i v) (Measure.pi μ) := fun s => by
    let C : ℝ := ∏ i ∈ s, exp (lam * ∫ z, ‖z‖ ∂μ i)
    have hprod_int := (integrable_pi_prod_of_integrable μ (fun i => hX_exp i) s).const_mul C
    have hsm : AEStronglyMeasurable (fun v => ∏ i ∈ s, F i v) (Measure.pi μ) :=
      Finset.aestronglyMeasurable_fun_prod s fun i _ => by
        obtain ⟨_, hcont_1, _⟩ := tailAvg_lip μ hnorm hg_cont hg_lip (n - 1 - i.val)
        obtain ⟨_, hcont_2, _⟩ := tailAvg_lip μ hnorm hg_cont hg_lip (n - i.val)
        exact (Real.continuous_exp.comp
          (continuous_const.mul (hcont_1.sub hcont_2))).aestronglyMeasurable
    refine hprod_int.mono' hsm (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hF_nn i v)]
    calc ∏ i ∈ s, F i v
        ≤ ∏ i ∈ s, (exp (lam * ∫ z, ‖z‖ ∂μ i) * exp (lam * ‖v i‖)) :=
          Finset.prod_le_prod₀ (fun i _ => hF_nn i v) fun i _ => hF_bd i v
      _ = C * ∏ i ∈ s, exp (lam * ‖v i‖) := Finset.prod_mul_distrib
  have hstep_upd : ∀ (i : Fin n) v, ∫ z, F i (Function.update v i z) ∂μ i ≤ B i := fun i v => by
    have hd_eq : ∀ z, d i (Function.update v i z) =
        tailAvg μ g (n - 1 - i.val) (Function.update v i z) -
          ∫ x, tailAvg μ g (n - 1 - i.val) (Function.update v i x) ∂μ i := fun z => by
      dsimp only [d]
      rw [tailAvg_succ_eval μ g i (Function.update v i z)]
      simp only [Function.update_idem]
    simpa only [F, hd_eq] using hstep i v
  have hprod := integral_finset_prod_pi_le μ F B hF_nn hB hadapted hint hstep_upd Finset.univ
  have heq_fn : (fun v => exp (lam * (g v - ∫ w, g w ∂Measure.pi μ))) =
      fun v => ∏ i : Fin n, F i v := funext fun v => by
    dsimp only [F]; rw [← Real.exp_sum]; congr 1
    rw [← dPi_sum_eq_sub_integral μ hnorm hg_cont hg_lip v, Finset.mul_sum]
  rwa [heq_fn]

private lemma yurinskii_lip_tail_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {g : (∀ _ : Fin n, E) → ℝ} (hg_cont : Continuous g)
    (hg_lip : ∀ (j : Fin n) v x y,
      |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖)
    {lam r : ℝ} (hlam : 0 ≤ lam) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P)
    (hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P)
    (hstep : ∀ (i : Fin n) v,
      ∫ z, exp (lam * (tailAvg (fun k => P.map (X k)) g (n - 1 - i.val)
        (Function.update v i z) -
        ∫ x, tailAvg (fun k => P.map (X k)) g (n - 1 - i.val)
          (Function.update v i x) ∂P.map (X i))) ∂P.map (X i) ≤ B i) :
    P.real {ω | r ≤ g (fun i => X i ω) - ∫ ω', g (fun i => X i ω') ∂P} ≤
      exp (-lam * r) * ∏ i : Fin n, B i := by
  let Φ : Ω → (∀ _ : Fin n, E) := fun ω i => X i ω
  let μ : ∀ _ : Fin n, Measure E := fun i => P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hΦ_meas : AEMeasurable Φ P := AEMeasurable.of_eval hX_meas
  have hmap : P.map Φ = Measure.pi μ := hX_indep.map_fun_eq_pi_map hX_meas
  have hexp_μ : ∀ i, Integrable (fun z => exp (lam * ‖z‖)) (μ i) := fun i =>
    integrable_exp_map (hX_meas i) (hX_exp i)
  have hnorm_μ : ∀ i, Integrable (fun z => ‖z‖) (μ i) := fun i =>
    integrable_norm_map (hX_meas i) (hX_norm i)
  have hpi := yurinskii_pi_exp_sub_mean_le μ hg_cont hg_lip hlam B hB hexp_μ hnorm_μ hstep
  have hg_mean : ∫ ω', g (Φ ω') ∂P = ∫ w, g w ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ_meas (hmap ▸ hg_cont.aestronglyMeasurable)]
  have hmgf_int : Integrable (fun v => exp (lam * (g v - ∫ w, g w ∂Measure.pi μ)))
      (Measure.pi μ) := by
    have hprod_int := (integrable_pi_prod_of_integrable μ (fun i => hexp_μ i) Finset.univ).const_mul
      (exp (lam * (g 0 - ∫ w, g w ∂Measure.pi μ)))
    have hsm : AEStronglyMeasurable (fun v => exp (lam * (g v - ∫ w, g w ∂Measure.pi μ)))
        (Measure.pi μ) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (hg_cont.sub continuous_const))).aestronglyMeasurable
    refine hprod_int.mono' hsm (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    have hgv := (le_abs_self (g v - g 0)).trans (abs_sub_le_sum_norm_of_coord_lip hg_lip v 0)
    have hgv0 : lam * (g v - ∫ w, g w ∂Measure.pi μ) ≤
        lam * (g 0 - ∫ w, g w ∂Measure.pi μ) + ∑ i : Fin n, lam * ‖v i‖ := by
      have hsub0 : g v - g 0 ≤ ∑ i : Fin n, ‖v i‖ := by simpa using hgv
      have := mul_le_mul_of_nonneg_left hsub0 hlam
      rw [Finset.mul_sum] at this
      linarith
    calc exp (lam * (g v - ∫ w, g w ∂Measure.pi μ))
        ≤ exp (lam * (g 0 - ∫ w, g w ∂Measure.pi μ) + ∑ i : Fin n, lam * ‖v i‖) :=
          Real.exp_le_exp.mpr hgv0
      _ = exp (lam * (g 0 - ∫ w, g w ∂Measure.pi μ)) * ∏ i : Fin n, exp (lam * ‖v i‖) := by
          rw [Real.exp_add, Real.exp_sum]
  let S : Set (∀ _ : Fin n, E) := {v | r ≤ g v - ∫ w, g w ∂Measure.pi μ}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (hg_cont.sub continuous_const).measurable
  have hsub : S ⊆ {v | exp (lam * r) ≤ exp (lam * (g v - ∫ w, g w ∂Measure.pi μ))} :=
    fun v hv => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa [S] using hv) hlam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ =>
    (exp_pos _).le) hmgf_int (exp (lam * r))
  have hS_pi : (Measure.pi μ).real S ≤ exp (-lam * r) * ∏ i : Fin n, B i := by
    have h1 : exp (lam * r) * (Measure.pi μ).real S ≤ ∏ i : Fin n, B i :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le).trans (hmarkov.trans hpi)
    rw [show -lam * r = -(lam * r) by ring, Real.exp_neg, ← div_eq_inv_mul,
      le_div_iff₀' (exp_pos _)]
    linarith [mul_comm (exp (lam * r)) ((Measure.pi μ).real S)]
  have hpre : Φ ⁻¹' S = {ω | r ≤ g (fun i => X i ω) - ∫ ω', g (fun i => X i ω') ∂P} := by
    ext ω; simp [S, Φ, hg_mean]
  rw [← hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_meas hS_meas, hmap,
    ← measureReal_def]
  exact hS_pi

private lemma norm_sum_continuous {E : Type*} [NormedAddCommGroup E] {n : ℕ} :
    Continuous (fun v : ∀ _ : Fin n, E => ‖∑ i : Fin n, v i‖) :=
  continuous_norm.comp (continuous_finsetSum _ fun i _ => continuous_apply i)

private lemma norm_sum_coord_lip {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (j : Fin n) (v : ∀ _ : Fin n, E) (x y : E) :
    |‖∑ i : Fin n, Function.update v j x i‖ -
      ‖∑ i : Fin n, Function.update v j y i‖| ≤ ‖x - y‖ := by
  refine (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma integrable_norm_of_integrable_exp_mul_norm {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Ω → E} (hX : AEMeasurable X P)
    {lam : ℝ} (hlam : 0 < lam) (hexp : Integrable (fun ω => exp (lam * ‖X ω‖)) P) :
    Integrable (fun ω => ‖X ω‖) P := by
  refine (hexp.const_mul lam⁻¹).mono'
    (continuous_norm.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (le_inv_mul_iff₀ hlam).mpr (by linarith [Real.add_one_le_exp (lam * ‖X ω‖)])

/-- Exponential moment bound for `‖∑_i X_i‖ - 𝔼‖∑_i X_i‖` of independent random vectors in an
arbitrary separable Banach space `E` (non-maximal `x = 0` special case combining
`arXiv:1208.2200v2`, Lemma 5.2, pp. 16–17, and [Pinelis1994], Section 5, pp. 1690–1691, with the
Section 8 conditional-step MGF method, pp. 1703–1704): if `X₀, …, X_{n-1}` are independent with
`𝔼[exp(λ ‖X_i‖)] < ∞` (`0 ≤ λ`), then
`𝔼[exp(λ (‖∑_i X_i‖ - 𝔼‖∑_i X_i‖))] ≤ exp (∑_i 𝔼[exp(λ ‖X_i‖) - 1 - λ ‖X_i‖])`. -/
theorem yurinskii_integral_exp_sub_mean_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P) :
    ∫ ω, exp (lam * (‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P)) ∂P ≤
      exp (∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  have hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P := fun i =>
    integrable_norm_of_integrable_exp_mul_norm (hX_meas i) hlam_pos (hX_exp i)
  let Φ : Ω → (∀ _ : Fin n, E) := fun ω i => X i ω
  let μ : ∀ _ : Fin n, Measure E := fun i => P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hΦ_meas : AEMeasurable Φ P := AEMeasurable.of_eval hX_meas
  have hmap : P.map Φ = Measure.pi μ := hX_indep.map_fun_eq_pi_map hX_meas
  have hexp_μ : ∀ i, Integrable (fun z => exp (lam * ‖z‖)) (μ i) := fun i =>
    integrable_exp_map (hX_meas i) (hX_exp i)
  have hnorm_μ : ∀ i, Integrable (fun z => ‖z‖) (μ i) := fun i =>
    integrable_norm_map (hX_meas i) (hX_norm i)
  let g : (∀ _ : Fin n, E) → ℝ := fun v => ‖∑ i : Fin n, v i‖
  let B : Fin n → ℝ := fun i => exp (∫ z, (exp (lam * ‖z‖) - 1 - lam * ‖z‖) ∂μ i)
  have hpi := yurinskii_pi_exp_sub_mean_le μ norm_sum_continuous norm_sum_coord_lip hlam B
    (fun _ => (exp_pos _).le) hexp_μ hnorm_μ fun i v => by
      obtain ⟨hH_cont, hH_lip⟩ := tailAvg_coord_continuous_lip μ hnorm_μ
        norm_sum_continuous norm_sum_coord_lip (n - 1 - i.val) i v
      exact exp_lip_step_le_exp_sub hH_cont hH_lip hlam (hexp_μ i) (hnorm_μ i)
  have hg_mean : ∫ ω', g (Φ ω') ∂P = ∫ w, g w ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ_meas (hmap ▸ norm_sum_continuous.aestronglyMeasurable)]
  have hlhs : ∫ ω, exp (lam * (g (Φ ω) - ∫ ω', g (Φ ω') ∂P)) ∂P =
      ∫ v, exp (lam * (g v - ∫ w, g w ∂Measure.pi μ)) ∂Measure.pi μ := by
    rw [hg_mean, ← hmap]
    have hsm : AEStronglyMeasurable
        (fun v => exp (lam * (g v - ∫ w, g w ∂P.map Φ))) (P.map Φ) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (norm_sum_continuous.sub continuous_const))).aestronglyMeasurable
    exact (integral_map hΦ_meas hsm).symm
  have hrhs : (∏ i : Fin n, B i) =
      exp (∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P) := by
    dsimp only [B]; rw [← Real.exp_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_map (hX_meas i) ?_
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
      continuous_const).sub (continuous_const.mul continuous_norm)).aestronglyMeasurable
  calc ∫ ω, exp (lam * (‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P)) ∂P
      = ∫ v, exp (lam * (g v - ∫ w, g w ∂Measure.pi μ)) ∂Measure.pi μ := hlhs
    _ ≤ ∏ i : Fin n, B i := hpi
    _ = exp (∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P) := hrhs

private lemma yurinskii_measureReal_abs_sub_ge_le_of_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {lam r : ℝ} (hlam : 0 ≤ lam) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P)
    (hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P)
    (hstep : ∀ (g : (∀ _ : Fin n, E) → ℝ), Continuous g →
      (∀ (j : Fin n) v x y, |g (Function.update v j x) - g (Function.update v j y)| ≤ ‖x - y‖) →
      ∀ (i : Fin n) v,
        ∫ z, exp (lam * (tailAvg (fun k => P.map (X k)) g (n - 1 - i.val)
          (Function.update v i z) -
          ∫ x, tailAvg (fun k => P.map (X k)) g (n - 1 - i.val)
            (Function.update v i x) ∂P.map (X i))) ∂P.map (X i) ≤ B i) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * (exp (-lam * r) * ∏ i : Fin n, B i) := by
  let gpos : (∀ _ : Fin n, E) → ℝ := fun v => ‖∑ i : Fin n, v i‖
  let gneg : (∀ _ : Fin n, E) → ℝ := fun v => -‖∑ i : Fin n, v i‖
  have hneg_cont : Continuous gneg := norm_sum_continuous.neg
  have hneg_lip : ∀ (j : Fin n) v x y,
      |gneg (Function.update v j x) - gneg (Function.update v j y)| ≤ ‖x - y‖ := by
    intro j v x y
    dsimp only [gneg]; rw [neg_sub_neg, abs_sub_comm]; exact norm_sum_coord_lip j v x y
  have hpos := yurinskii_lip_tail_le (r := r) hX_meas hX_indep norm_sum_continuous
    norm_sum_coord_lip hlam B hB hX_exp hX_norm (hstep gpos norm_sum_continuous norm_sum_coord_lip)
  have hneg := yurinskii_lip_tail_le (r := r) hX_meas hX_indep hneg_cont hneg_lip
    hlam B hB hX_exp hX_norm (hstep gneg hneg_cont hneg_lip)
  have hsub : {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ⊆
      {ω | r ≤ gpos (fun i => X i ω) - ∫ ω', gpos (fun i => X i ω') ∂P} ∪
        {ω | r ≤ gneg (fun i => X i ω) - ∫ ω', gneg (fun i => X i ω') ∂P} := by
    intro ω hω
    change r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P| at hω
    rcases le_abs'.mp hω with h | h
    · right
      have hint_neg : ∫ ω', gneg (fun i => X i ω') ∂P = -∫ ω', gpos (fun i => X i ω') ∂P := by
        simpa [gneg, gpos] using integral_neg (fun ω' => ‖∑ i, X i ω'‖)
      dsimp only [gneg, gpos] at hint_neg ⊢
      rw [Set.mem_ofPred_eq, hint_neg]
      linarith
    · exact Or.inl h
  have hu : P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      P.real {ω | r ≤ gpos (fun i => X i ω) - ∫ ω', gpos (fun i => X i ω') ∂P} +
        P.real {ω | r ≤ gneg (fun i => X i ω) - ∫ ω', gneg (fun i => X i ω') ∂P} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hpos' : P.real {ω | r ≤ gpos (fun i => X i ω) - ∫ ω', gpos (fun i => X i ω') ∂P} ≤
      exp (-lam * r) * ∏ i : Fin n, B i := by simpa [gpos] using hpos
  have hneg' : P.real {ω | r ≤ gneg (fun i => X i ω) - ∫ ω', gneg (fun i => X i ω') ∂P} ≤
      exp (-lam * r) * ∏ i : Fin n, B i := by simpa [gneg] using hneg
  linarith

/-- Two-sided non-maximal Yurinskii exponential tail bound ([Pinelis1994], Section 5,
pp. 1690–1691; `arXiv:1208.2200v2`, Lemma 5.2, pp. 16–17; Section 8 one-step MGF method,
pp. 1703–1704): for independent random vectors `X₀, …, X_{n-1}` in a separable Banach space `E`,
`P(|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| ≥ r) ≤ 2 exp (-λ r + ∑_i 𝔼[exp(λ ‖X_i‖) - 1 - λ ‖X_i‖])`. -/
theorem yurinskii_measureReal_abs_sub_ge_le_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {lam r : ℝ} (hlam : 0 ≤ lam)
    (hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * exp (-lam * r + ∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_self, integral_zero,
      Finset.sum_const_zero, add_zero]
    exact measureReal_le_one.trans (by norm_num)
  have hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P := fun i =>
    integrable_norm_of_integrable_exp_mul_norm (hX_meas i) hlam_pos (hX_exp i)
  let μ : ∀ _ : Fin n, Measure E := fun i => P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hexp_μ : ∀ i, Integrable (fun z => exp (lam * ‖z‖)) (μ i) := fun i =>
    integrable_exp_map (hX_meas i) (hX_exp i)
  have hnorm_μ : ∀ i, Integrable (fun z => ‖z‖) (μ i) := fun i =>
    integrable_norm_map (hX_meas i) (hX_norm i)
  let B : Fin n → ℝ := fun i => exp (∫ z, (exp (lam * ‖z‖) - 1 - lam * ‖z‖) ∂μ i)
  have h := yurinskii_measureReal_abs_sub_ge_le_of_step (r := r) hX_meas hX_indep hlam B
    (fun _ => (exp_pos _).le) hX_exp hX_norm fun g hg_cont hg_lip i v => by
      obtain ⟨hH_cont, hH_lip⟩ := tailAvg_coord_continuous_lip μ hnorm_μ
        hg_cont hg_lip (n - 1 - i.val) i v
      exact exp_lip_step_le_exp_sub hH_cont hH_lip hlam (hexp_μ i) (hnorm_μ i)
  have hrhs : (∏ i : Fin n, B i) =
      exp (∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P) := by
    dsimp only [B]; rw [← Real.exp_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_map (hX_meas i) ?_
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
      continuous_const).sub (continuous_const.mul continuous_norm)).aestronglyMeasurable
  rwa [hrhs, ← Real.exp_add] at h

/-- Two-sided non-maximal Yurinskii–Bernstein inequality for independent random vectors in a
separable Banach space (non-maximal `x = 0` counterpart of [Pinelis1994], Section 8 / Theorem 8.6,
pp. 1703–1704, via `arXiv:1208.2200v2`, Lemma 5.2, pp. 16–17, with the corrected Bernstein
denominator from [Pinelis1999], p. 2119): if `∑_i 𝔼‖X_i‖^m ≤ (m!/2) Γ^{m-2} b²` for all `m ≥ 2`
(`Γ > 0`, `b > 0`), then
`P(|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| ≥ r) ≤ 2 exp (-r² / (b² + Γ r + b √(b² + 2 Γ r)))`. -/
theorem yurinskii_measureReal_abs_sub_ge_le_bernstein {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {Γ b r : ℝ} (hΓ : 0 < Γ) (hb : 0 < b) (hr : 0 ≤ r)
    (hint_m : ∀ m : ℕ, 2 ≤ m → ∀ i, Integrable (fun ω => ‖X i ω‖ ^ m) P)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ m ∂P ≤ (Nat.factorial m : ℝ) * Γ ^ (m - 2) * b ^ 2 / 2) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * exp (-(r ^ 2 / (b ^ 2 + Γ * r + b * √(b ^ 2 + 2 * Γ * r)))) := by
  obtain ⟨hlam_nn, hlamΓ, hopt⟩ := pinelis_bernstein_min_eq hb hΓ hr
  set lam := (√(b ^ 2 + 2 * Γ * r) - b) / (Γ * √(b ^ 2 + 2 * Γ * r))
  have hmom_bot : ∀ k : ℕ, 2 ≤ k → ∀ᵐ _ω ∂P,
      ∑ i ∈ Finset.univ, P[fun ω' => ‖X i ω'‖ ^ k | (⊥ : MeasurableSpace Ω)] _ω ≤
        (Nat.factorial k : ℝ) * Γ ^ (k - 2) * b ^ 2 / 2 := fun k hk => by
    simp only [condExp_bot]
    exact Filter.Eventually.of_forall fun _ => hmom k hk
  obtain ⟨hexp_all, hsum_le⟩ := sum_condExp_exp_sub_one_sub_le_of_moments Finset.univ
    (fun _ => ⊥) (fun _ _ => bot_le) (fun _ _ ω => norm_nonneg _) hΓ hlam_nn hlamΓ
    (fun m hm i _ => hint_m m hm i) hmom_bot
  have htail := yurinskii_measureReal_abs_sub_ge_le_exp (r := r) hX_meas hX_indep hlam_nn
    fun i => hexp_all i (Finset.mem_univ i)
  obtain ⟨_, hsum⟩ := hsum_le.exists
  simp only [condExp_bot] at hsum
  refine htail.trans ?_
  rw [← hopt]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add le_rfl (hsum.trans_eq
      (by field_simp [(sub_pos.mpr hlamΓ).ne'])))) zero_le_two

/-- Two-sided non-maximal Yurinskii–Bennett inequality for independent random vectors in a
separable Banach space (non-maximal `x = 0` counterpart of [Pinelis1994], Section 8 / Theorem 8.7,
pp. 1703–1704, via `arXiv:1208.2200v2`, Lemma 5.2, pp. 16–17): if `‖X_i‖ ≤ a` a.s. and
`∑_i 𝔼‖X_i‖² ≤ b²` (`a > 0`, `b > 0`), then
`P(|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| ≥ r) ≤ 2 exp (r / a - (r / a + b² / a²) log (1 + r a / b²))`. -/
theorem yurinskii_measureReal_abs_sub_ge_le_bennett {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hda : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ a)
    (hsum : ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ b ^ 2) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * exp (r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2)) := by
  obtain ⟨hlam_nn, hopt⟩ := pinelis_bennett_min_eq ha hb hr
  set lam := (1 / a) * Real.log (1 + r * a / b ^ 2)
  set c := (exp (lam * a) - 1 - lam * a) / a ^ 2
  have hc0 : 0 ≤ c := div_nonneg (by linarith [Real.add_one_le_exp (lam * a)]) (sq_nonneg a)
  have hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P := fun i =>
    integrable_exp_mul_norm_of_le (hX_meas i).aestronglyMeasurable hlam_nn (hda i)
  have hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P := fun i =>
    (integrable_const a).mono'
      (continuous_norm.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
      (by filter_upwards [hda i] with ω hω; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hω)
  have hX_sq : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) P := fun i =>
    (integrable_const (a ^ 2)).mono'
      ((continuous_norm.pow 2).comp_aestronglyMeasurable (hX_meas i).aestronglyMeasurable)
      (by
        filter_upwards [hda i] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have htail := yurinskii_measureReal_abs_sub_ge_le_exp (r := r) hX_meas hX_indep hlam_nn hX_exp
  have hsum_le : ∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P ≤
      (exp (lam * a) - 1 - lam * a) * (b ^ 2 / a ^ 2) := by
    calc ∑ i, ∫ ω, (exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂P
        ≤ ∑ i, c * ∫ ω, ‖X i ω‖ ^ 2 ∂P := Finset.sum_le_sum fun i _ => by
          rw [← integral_const_mul]
          refine integral_mono_ae
            (((hX_exp i).sub (integrable_const 1)).sub ((hX_norm i).const_mul lam))
            ((hX_sq i).const_mul c) ?_
          filter_upwards [hda i] with ω hω
          exact exp_sub_one_sub_le_sq ha (norm_nonneg _) hω hlam_nn
      _ = c * ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P := (Finset.mul_sum _ _ _).symm
      _ ≤ c * b ^ 2 := mul_le_mul_of_nonneg_left hsum hc0
      _ = (exp (lam * a) - 1 - lam * a) * (b ^ 2 / a ^ 2) := by dsimp only [c]; ring
  refine htail.trans ?_
  rw [← hopt]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl hsum_le)) zero_le_two

/-- Power-form two-sided non-maximal Yurinskii–Bennett inequality for `r > 0` (non-maximal `x = 0`
counterpart of [Pinelis1994], Section 8 / Theorem 8.7, pp. 1703–1704). -/
theorem yurinskii_measureReal_abs_sub_ge_le_bennett_pow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hda : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ a)
    (hsum : ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ b ^ 2) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * (exp 1 * b ^ 2 / (r * a)) ^ (r / a) :=
  (yurinskii_measureReal_abs_sub_ge_le_bennett hX_meas hX_indep ha hb hr.le hda hsum).trans
    (mul_le_mul_of_nonneg_left (pinelis_bennett_le_pow ha hb hr) zero_le_two)

/-- McDiarmid / Hoeffding concentration corollary for sums of bounded independent random vectors in
an arbitrary separable Banach space `E` (derived from the Doob-martingale one-step MGF bound and
Hoeffding's lemma via `hasSubgaussianMGF_of_mem_Icc`; outside Theorems 8.5–8.7 of [Pinelis1994]):
if `‖X_i‖ ≤ c_i` a.s. and `0 ≤ r`, then
`P(|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| ≥ r) ≤ 2 exp (-r² / (2 ∑_i c_i²))`. -/
theorem yurinskii_measureReal_abs_sub_ge_le_hoeffding {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {X : Fin n → Ω → E}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    {c : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hdc : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c i) :
    P.real {ω | r ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤
      2 * exp (-(r ^ 2 / (2 * ∑ i : Fin n, c i ^ 2))) := by
  set S := ∑ i : Fin n, c i ^ 2
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    obtain ⟨ω, hω⟩ := (hdc i).exists
    exact (norm_nonneg _).trans hω
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · simpa [← hS_eq] using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 2 * exp 0)
  set lam := r / S
  have hlam : 0 ≤ lam := div_nonneg hr hS0
  have hX_exp : ∀ i, Integrable (fun ω => exp (lam * ‖X i ω‖)) P := fun i =>
    integrable_exp_mul_norm_of_le (hX_meas i).aestronglyMeasurable hlam (hdc i)
  have hX_norm : ∀ i, Integrable (fun ω => ‖X i ω‖) P := fun i =>
    (integrable_const (c i)).mono'
      (continuous_norm.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable
      (by filter_upwards [hdc i] with ω hω; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hω)
  let μ : ∀ _ : Fin n, Measure E := fun i => P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hnorm_μ : ∀ i, Integrable (fun z => ‖z‖) (μ i) := fun i =>
    integrable_norm_map (hX_meas i) (hX_norm i)
  have hdc_μ : ∀ i, ∀ᵐ z ∂μ i, ‖z‖ ≤ c i := fun i => by
    dsimp only [μ]
    rw [ae_map_iff (hX_meas i) (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hdc i
  let B : Fin n → ℝ := fun i => exp (c i ^ 2 * lam ^ 2 / 2)
  have htail := yurinskii_measureReal_abs_sub_ge_le_of_step (r := r) hX_meas hX_indep hlam B
    (fun _ => (exp_pos _).le) hX_exp hX_norm fun g hg_cont hg_lip i v => by
      obtain ⟨hH_cont, hH_lip⟩ := tailAvg_coord_continuous_lip μ hnorm_μ
        hg_cont hg_lip (n - 1 - i.val) i v
      exact exp_lip_step_le_subgaussian hH_cont hH_lip (hc0 i) (hdc_μ i)
  have hprod_eq : ∏ i : Fin n, B i = exp (S * lam ^ 2 / 2) := by
    dsimp only [B]; rw [← Real.exp_sum]; congr 1
    dsimp only [S]; rw [Finset.sum_mul, Finset.sum_div]
  have hexp_eq : -lam * r + S * lam ^ 2 / 2 = -(r ^ 2 / (2 * S)) := by
    dsimp only [lam]; field_simp [hS_pos.ne']; ring
  rwa [hprod_eq, ← Real.exp_add, hexp_eq] at htail

/-! ### Non-vacuous tail witness -/

private example :
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let P := Measure.pi (fun _ : Fin 2 => ν)
    let X : Fin 2 → (∀ _ : Fin 2, ℝ) → ℝ := fun i ω => ω i
    P.real {ω | (2 : ℝ) ≤ |‖∑ i, X i ω‖ - ∫ ω', ‖∑ i, X i ω'‖ ∂P|} ≤ 2 * exp (-1) ∧
      2 * exp (-1) < (1 : ℝ) := by
  intro ν P X
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, one_div, ← two_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩
  have hmeas : ∀ i, AEMeasurable (X i) P := fun i => (measurable_pi_apply i).aemeasurable
  have hindep : iIndepFun X P := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hν : ∀ᵐ z ∂ν, ‖z‖ ≤ (1 : ℝ) := ae_iff.mpr (by simp [ν])
  have hdc : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ) := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => ν) i).ae hν
  have htail := yurinskii_measureReal_abs_sub_ge_le_hoeffding hmeas hindep (c := fun _ => 1)
    (r := 2) (by norm_num) hdc
  have hsum_c : (-(2 ^ 2 / (2 * ∑ _i : Fin 2, (1 : ℝ) ^ 2)) : ℝ) = -1 := by norm_num
  have he52 : (5 / 2 : ℝ) ≤ exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hlt1 : 2 * exp (-1) < (1 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith
  exact ⟨hsum_c ▸ htail, hlt1⟩

end Cslib.ForMathlib.Probability
