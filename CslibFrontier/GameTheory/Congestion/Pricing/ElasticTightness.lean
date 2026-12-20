/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.ElasticOligopoly
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic tightness of the `2 / 3` elastic-traffic oligopoly bound

On a single zero-latency link (`Fin 1`, `latency _ _ = 0`), smoothing `u'(X) = min(1, 2 - X)` over
`[1 - ε, 1]` (`ε = 1 / (n + 2)`) yields a `C^2` utility `elasticTightnessUtility n` satisfying
`SmoothConcaveMarginalUtility` whose unique elastic Oligopoly Equilibrium `(p = 1, x = 1)` achieves
surplus `1 + ε / 2 - ε^2 / 6` while the social optimum `xS = 2` achieves `3 / 2 + ε / 2 - ε^2 / 6`,
approaching `2 / 3` from above as `n → ∞` ([OzdaglarSrikant2007], Theorem 22.4, p. 585).

## Main definitions

* `Cslib.GameTheory.elasticTightnessUtilitySecondDeriv`, `elasticTightnessUtilityDeriv`,
  `elasticTightnessUtility`, `elasticZeroLatency`: smoothed `C^2` utility and single-link zero
  latency witnessing asymptotic tightness of `2 / 3`.

## Main results

* `Cslib.GameTheory.elasticTightness_smoothConcave`,
  `Cslib.GameTheory.elasticTightness_isElasticOligopolyEquilibrium`,
  `Cslib.GameTheory.elasticTightness_isElasticSocialOptimum`,
  `Cslib.GameTheory.elasticTightness_surplus_lt_two_thirds_add`: checked asymptotic `2 / 3`
  tightness family.

## References

* [Ozdaglar2008]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

section ElasticTightnessFamily

/-- Second derivative `w_n(t)` of `elasticTightnessUtility n`: `0` on `(-∞, 1 - ε]`, linear ramp
`-(t - (1 - ε)) / ε` on `[1 - ε, 1]`, and `-1` on `[1, ∞)` where `ε = 1 / (n + 2)`. -/
@[expose] noncomputable def elasticTightnessUtilitySecondDeriv (n : ℕ) (t : ℝ) : ℝ :=
  max (-1) (min 0 (-(t - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))))

/-- First derivative `u'_n(x) = (1 + ε / 2) + ∫ t in 0..x, w_n(t)` of
`elasticTightnessUtility n`. -/
noncomputable def elasticTightnessUtilityDeriv (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 1 / (2 * ((n : ℝ) + 2))) +
    ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t

/-- Aggregate utility `u_n(x) = ∫ t in 0..x, u'_n(t)` for the `2 / 3` tightness family. -/
noncomputable def elasticTightnessUtility (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, elasticTightnessUtilityDeriv n t

private theorem continuous_elasticTightnessSecondDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilitySecondDeriv n) := by
  unfold elasticTightnessUtilitySecondDeriv
  fun_prop

private theorem antitone_elasticTightnessSecondDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilitySecondDeriv n) := fun _ _ hab => by
  simp only [elasticTightnessUtilitySecondDeriv]
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  gcongr

private theorem hasDerivAt_elasticTightnessDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n x) x := by
  have hc := continuous_elasticTightnessSecondDeriv n
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt
  unfold elasticTightnessUtilityDeriv
  exact hd.const_add (1 + 1 / (2 * ((n : ℝ) + 2)))

private theorem continuous_elasticTightnessDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilityDeriv n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_elasticTightnessDeriv n x).continuousAt

private theorem hasDerivAt_elasticTightnessUtility (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtility n) (elasticTightnessUtilityDeriv n x) x := by
  have hc := continuous_elasticTightnessDeriv n
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt

private theorem concaveOn_of_hasDerivAt_antitone {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hant : Antitone f') :
    ConcaveOn ℝ (Set.Ici 0) f := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hderiv : deriv f = f' := funext fun x => (hd x).deriv
  exact AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn (hderiv ▸ hant.antitoneOn _)

private theorem antitone_elasticTightnessDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilityDeriv n) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_elasticTightnessDeriv n) fun t => by
    simp only [elasticTightnessUtilitySecondDeriv]
    exact max_le (by norm_num) (min_le_left _ _)

theorem elasticTightness_smoothConcave (n : ℕ) :
    SmoothConcaveMarginalUtility (elasticTightnessUtility n)
      (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n) where
  zero_at_zero := by simp [elasticTightnessUtility]
  concaveOn := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessUtility n)
    (antitone_elasticTightnessDeriv n)
  concaveOn_deriv := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessDeriv n)
    (antitone_elasticTightnessSecondDeriv n)
  hasDerivAt x _ := hasDerivAt_elasticTightnessUtility n x
  hasSecondDerivAt x _ := hasDerivAt_elasticTightnessDeriv n x

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `(-∞, 1 - 1 / (n + 2)]`. -/
theorem elasticTightnessDeriv_eq_of_le (n : ℕ) {x : ℝ} (hx : x ≤ 1 - 1 / ((n : ℝ) + 2)) :
    elasticTightnessUtilityDeriv n x = 1 + 1 / (2 * ((n : ℝ) + 2)) := by
  simp only [elasticTightnessUtilityDeriv]
  have h1mε : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hcongr : ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
      ∫ _t in (0 : ℝ)..x, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
    simp only [elasticTightnessUtilitySecondDeriv]
    have ht_le : t ≤ 1 - 1 / ((n : ℝ) + 2) := (Set.mem_uIcc.mp ht).elim
      (fun h => h.2.trans hx) fun h => h.2.trans h1mε
    have : 0 ≤ -(t - (1 - 1 / ((n : ℝ) + 2))) := by linarith
    rw [min_eq_left (by positivity), max_eq_right (by norm_num)]
  simp [hcongr]

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `[1 - 1 / (n + 2), 1]`. -/
theorem elasticTightnessDeriv_eq_mid (n : ℕ) {x : ℝ}
    (hx1 : 1 - 1 / ((n : ℝ) + 2) ≤ x) (hx2 : x ≤ 1) :
    elasticTightnessUtilityDeriv n x =
      1 + 1 / (2 * ((n : ℝ) + 2)) -
        (x - (1 - 1 / ((n : ℝ) + 2))) ^ 2 / (2 * (1 / ((n : ℝ) + 2))) := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 - ε) (b := x)
    (f := fun t => elasticTightnessUtilityDeriv n t -
      (1 + 1 / (2 * ((n : ℝ) + 2)) - (t - (1 - ε)) ^ 2 / (2 * ε)))
    (f' := fun _ => 0) (fun t ht => by
      rw [Set.uIcc_of_le hx1] at ht
      have hw : elasticTightnessUtilitySecondDeriv n t = -(t - (1 - ε)) / ε := by
        simp only [elasticTightnessUtilitySecondDeriv]
        change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -(t - (1 - ε)) / ε
        rw [min_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hε.le),
          max_eq_right ((le_div_iff₀ hε).mpr (by linarith [ht.2]))]
      have hg : HasDerivAt (fun t => 1 + 1 / (2 * ((n : ℝ) + 2)) - (t - (1 - ε)) ^ 2 / (2 * ε))
          (-(t - (1 - ε)) / ε) t := by
        convert ((((hasDerivAt_id' t).sub_const (1 - ε)).fun_pow 2).div_const (2 * ε)).const_sub
          (1 + 1 / (2 * ((n : ℝ) + 2))) using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        field_simp
      simpa only [hw, sub_self] using (hasDerivAt_elasticTightnessDeriv n t).fun_sub hg)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    at hF
  linarith [elasticTightnessDeriv_eq_of_le n (le_rfl : 1 - ε ≤ 1 - 1 / ((n : ℝ) + 2))]

/-- Closed-form value `2 - x` of `elasticTightnessUtilityDeriv n x` on `[1, ∞)`. -/
theorem elasticTightnessDeriv_eq_of_ge_one (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    elasticTightnessUtilityDeriv n x = 2 - x := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have h_at1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    rw [elasticTightnessDeriv_eq_mid n (by linarith : 1 - ε ≤ 1) le_rfl]
    field_simp
    ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := x)
    (f := fun t => elasticTightnessUtilityDeriv n t - (2 - t)) (f' := fun _ => 0) (fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      have hw : elasticTightnessUtilitySecondDeriv n t = -1 := by
        simp only [elasticTightnessUtilitySecondDeriv]
        change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -1
        have hle1 : -(t - (1 - ε)) / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith [ht.1])
        rw [min_eq_right (hle1.trans (by norm_num)), max_eq_left hle1]
      simpa only [hw, sub_self] using
        (hasDerivAt_elasticTightnessDeriv n t).fun_sub ((hasDerivAt_id' t).const_sub 2))
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, h_at1] at hF
  linarith

/-- Closed-form step `elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2`. -/
theorem elasticTightnessUtility_two_eq (n : ℕ) :
    elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2 := by
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := 2)
    (f := fun t => elasticTightnessUtility n t - (2 * t - t ^ 2 / 2)) (f' := fun _ => 0)
    (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      have hg : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2 / 2) (2 - t) t := by
        convert ((hasDerivAt_id' t).const_mul 2).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      simpa only [elasticTightnessDeriv_eq_of_ge_one n ht.1, sub_self] using
        (hasDerivAt_elasticTightnessUtility n t).fun_sub hg)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hF
  linarith

/-- Zero latency on `Fin 1` for the elastic tightness family. -/
@[expose] def elasticZeroLatency (_ : Fin 1) (_ : ℝ) : ℝ := 0

theorem elasticZeroLatency_smoothConvex :
    SmoothConvexLatencies elasticZeroLatency elasticZeroLatency := by
  convert SmoothConvexLatencies.linear (Link := Fin 1) (a := fun _ => (0 : ℝ)) fun _ => le_rfl
  all_goals simp [elasticZeroLatency]

/-- `(p = 1, x = 1)` is a pure-strategy elastic Oligopoly Equilibrium for every `n : ℕ`. -/
theorem elasticTightness_isElasticOligopolyEquilibrium (n : ℕ) :
    IsElasticOligopolyEquilibrium (elasticTightnessUtilityDeriv n) elasticZeroLatency
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  have hu1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n le_rfl]
    norm_num
  refine ⟨fun _ => zero_le_one,
    ⟨fun _ => zero_le_one, fun _ _ => by simp [elasticZeroLatency, hu1],
      fun _ => by simp [elasticZeroLatency, hu1]⟩,
    fun i p' x' _ hw' => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [one_mul]
  rcases (hw'.1 0).eq_or_lt with hx0_z | hx0_pos
  · rw [← hx0_z, mul_zero]
    exact zero_le_one
  have heff := hw'.2.1 0 hx0_pos
  simp only [elasticZeroLatency, zero_add, Function.update_self, Fin.sum_univ_one] at heff
  rw [heff]
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have hhalf : 1 / (2 * ((n : ℝ) + 2)) = ε / 2 := by simp only [ε, div_div, mul_comm]
  rcases le_or_gt (x' 0) (1 - ε) with hle_left | hgt_left
  · rw [elasticTightnessDeriv_eq_of_le n hle_left, hhalf]
    nlinarith [sq_nonneg ε]
  · rcases le_or_gt (x' 0) 1 with hle_one | hgt_one
    · rw [elasticTightnessDeriv_eq_mid n hgt_left.le hle_one, hhalf]
      let s : ℝ := 1 - x' 0
      rw [show x' 0 = 1 - s by simp [s]]
      have hid : 2 * ε * (1 - (1 + ε / 2 - (1 - s - (1 - ε)) ^ 2 / (2 * ε)) * (1 - s)) =
          s ^ 2 * (1 + 2 * ε - s) := by
        field_simp
        ring
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 + 2 * ε - s by linarith)]
    · rw [elasticTightnessDeriv_eq_of_ge_one n hgt_one.le]
      nlinarith [sq_nonneg (x' 0 - 1)]

/-- `xS = 2` is an elastic social optimum for `elasticTightnessUtility n`. -/
theorem elasticTightness_isElasticSocialOptimum (n : ℕ) :
    IsElasticSocialOptimum (elasticTightnessUtility n) elasticZeroLatency
      (fun _ : Fin 1 => 2) := by
  have hu2 : elasticTightnessUtilityDeriv n 2 = 0 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n (by norm_num)]
    ring
  exact isElasticSocialOptimum_of_kkt (elasticTightness_smoothConcave n)
    elasticZeroLatency_smoothConvex (fun _ => by norm_num)
    (fun _ => by simp [elasticZeroLatency, hu2])
    (fun _ _ => by simp [elasticZeroLatency, hu2])

/-- **Asymptotic tightness of the `2 / 3` elastic-traffic bound** ([Ozdaglar and Srikant,
Theorem 22.4, p. 585][OzdaglarSrikant2007]): for every `δ > 0`, there exists `n : ℕ` whose checked
elastic Oligopoly Equilibrium `(p = 1, x = 1)` has elastic social surplus strictly below
`(2 / 3 + δ)` times the optimal elastic social surplus. -/
theorem elasticTightness_surplus_lt_two_thirds_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ,
      elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency (fun _ : Fin 1 => 1) <
        (2 / 3 + δ) *
          elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency
            (fun _ : Fin 1 => 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, ?_⟩
  simp only [elasticSocialSurplus, elasticZeroLatency, Fin.sum_univ_one, zero_mul, sub_zero,
    elasticTightnessUtility_two_eq]
  obtain ⟨hu1_ge, hu1_le⟩ :=
    ((antitone_elasticTightnessDeriv n).antitoneOn _).intervalIntegral_bounds zero_le_one
  rw [elasticTightnessDeriv_eq_of_ge_one n le_rfl] at hu1_ge
  rw [elasticTightnessDeriv_eq_of_le n
    (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))] at hu1_le
  have h2 : 1 / (6 * ((n : ℝ) + 2)) < δ :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hδ).mp hn])
  change _ ≤ elasticTightnessUtility n 1 at hu1_ge
  change elasticTightnessUtility n 1 ≤ _ at hu1_le
  have h1 : (1 / 3 : ℝ) * (1 / (2 * ((n : ℝ) + 2))) = 1 / (6 * ((n : ℝ) + 2)) := by
    simp only [one_div_mul_one_div, ← mul_assoc]
    norm_num
  nlinarith

end ElasticTightnessFamily

end Cslib.GameTheory
