/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Asymptotics
public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Monotonicity
public import CslibFrontier.Probability.OptimalStopping.Secretary
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The full-information secretary problem

In the full-information secretary problem ([GilbertMosteller1966]), `n` candidates have independent
`Uniform[0, 1)` qualities `X_0, …, X_{n-1}` observed sequentially. Upon observing `X_i`, the
decision maker irrevocably decides whether to hire candidate `i` (winning iff `X_i` is the overall
maximum) or reject and continue.

This umbrella module re-exports the finite-horizon model, optimal thresholds, backward-induction
optimality, closed form (`FullInfoSecretary.Core`), minimum-deletion monotonicity
(`FullInfoSecretary.Monotonicity`), and asymptotic convergence (`FullInfoSecretary.Asymptotics`),
and establishes the uniform lower bound `gilbertMostellerConst ≤ gmValue n 0`, the rigorous
numeric bracket `gilbertMostellerConst ∈ (58 / 100, 581 / 1000)`, and strict separation from the
no-information secretary problem (`secretary_successProb_lt_fullInfo`).

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_le_gmValue_zero`:
  `gilbertMostellerConst ≤ gmValue n 0` for every `n ≥ 1`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gilbertMostellerConst_gt_58_div_100`,
  `.gilbertMostellerConst_lt_581_div_1000`: rigorous quantitative bracket
  `58 / 100 < gilbertMostellerConst < 581 / 1000`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.winProb_gmThresholdRule_gt_58_div_100`,
  `.secretary_successProb_lt_fullInfo`: uniform `> 0.58` lower bound and strict separation from
  every rank-based (no-information) secretary rule for `n ≥ 2`.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory Filter Topology
open Cslib.ForMathlib.MeasureTheory (ofReal_intervalIntegral_eq_lintegral)
open scoped ENNReal

/-- For every `n ≥ 1`, the optimal full-information win probability is at least
`gilbertMostellerConst`. -/
theorem gilbertMostellerConst_le_gmValue_zero {n : ℕ} (hn : 1 ≤ n) :
    gilbertMostellerConst ≤ gmValue n 0 := by
  refine le_of_tendsto tendsto_gmValue_zero ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact gmValue_zero_antitoneOn hn (hn.trans hm) hm

/-! ### Finite-`M` reduction of `gmLimIntegral` and rigorous numeric bracket `(0.58, 0.581)` -/

private theorem intervalIntegrable_exp_div {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    continuousOn_id fun _ hw =>
      (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_sq {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / w ^ 2) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hw).1).ne').intervalIntegrable

private theorem intervalIntegrable_exp_div_one_add {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) / (1 + w)) volume a b :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuousOn_const.add continuousOn_id) fun w hw => by
      have := (Set.uIcc_of_le hab ▸ hw).1
      change 1 + w ≠ 0
      linarith).intervalIntegrable

private theorem integral_exp_div_one_add (c a b : ℝ) :
    ∫ w in a..b, Real.exp (-c * w) / (1 + w) =
      Real.exp c * ∫ u in (a + 1)..(b + 1), Real.exp (-c * u) / u := by
  rw [← intervalIntegral.integral_comp_add_right (fun u : ℝ => Real.exp (-c * u) / u) (1 : ℝ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [mul_div_assoc', ← Real.exp_add]
  congr 1
  · congr 1
    ring
  · ring

/-- For every `c` and `v ∈ (0, 1)`, substituting `w = v / (1 - v t)` transforms the inner integral
`∫_0^1 exp(-c v / (1 - v t)) dt` into `∫_v^{v / (1 - v)} exp(-c w) / w² dw`. -/
private theorem gmInner_eq_integral_inv_sq {c v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (∫ t in (0 : ℝ)..1, if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0) =
      ∫ w in v..(v / (1 - v)), Real.exp (-c * w) / w ^ 2 := by
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hv_le : v ≤ v / (1 - v) := (le_div_iff₀ h1mv).mpr (by nlinarith)
  have hcongr : (∫ t in (0 : ℝ)..1, if v * t < 1 then Real.exp (-c * v / (1 - v * t)) else 0) =
      ∫ t in (0 : ℝ)..1, Real.exp (-c * v / (1 - v * t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp [show v * t < 1 by nlinarith [ht.2]]
  rw [hcongr]
  let φ : ℝ → ℝ := fun w => 1 / v - 1 / w
  have hφ1 : φ (v / (1 - v)) = 1 := by
    simp only [φ]
    field_simp [hv0.ne', h1mv.ne']
    ring
  have hderiv : ∀ w ∈ Set.uIcc v (v / (1 - v)), HasDerivAt φ (1 / w ^ 2) w := fun w hw => by
    have hw0 : w ≠ 0 := (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
    exact (((hasDerivAt_const w (1 / v)).sub (hasDerivAt_inv hw0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp [φ, one_div])).congr_deriv (by ring)
  have hcont_deriv : ContinuousOn (fun w : ℝ => 1 / w ^ 2) (Set.uIcc v (v / (1 - v))) :=
    continuousOn_const.div (continuousOn_pow 2) fun _ hw =>
      pow_ne_zero 2 (lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1).ne'
  have hcont_f : ContinuousOn (fun t : ℝ => Real.exp (-c * v / (1 - v * t)))
      (φ '' Set.uIcc v (v / (1 - v))) :=
    Real.continuous_exp.comp_continuousOn <| continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) <| by
      rintro t ⟨w, hw, rfl⟩
      have hw_pos : 0 < w := lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1
      rw [show 1 - v * φ w = v / w by
        simp only [φ]
        field_simp [hv0.ne', hw_pos.ne']
        ring]
      exact (div_pos hv0 hw_pos).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := v) (b := v / (1 - v))
    (f := φ) (f' := fun w => 1 / w ^ 2) (g := fun t => Real.exp (-c * v / (1 - v * t)))
    hderiv hcont_deriv hcont_f
  rw [show φ v = 0 by simp [φ], hφ1] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hw_pos : 0 < w := lt_of_lt_of_le hv0 (Set.uIcc_of_le hv_le ▸ hw).1
  dsimp only [Function.comp_apply]
  rw [show -c * v / (1 - v * φ w) = -c * w by
    simp only [φ]
    field_simp [hv0.ne', hw_pos.ne']
    ring]
  ring

/-- Finite-cutoff `1D` approximation to `gmLimIntegral c`:
`gmFiniteIntegral c M = ∫_0^1 e^{-c w} / (1 + w) dw + ∫_1^M e^{-c w} / (w² (1 + w)) dw`. -/
private noncomputable def gmFiniteIntegral (c M : ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..1, Real.exp (-c * w) / (1 + w)) +
    ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w))

/-- Swapping the integrals after substituting `w = v / (1 - v * t)` yields a density whose
width at `w > 0` is `min w 1 - w / (1 + w)`. -/
private theorem gmLimIntegral_lintegral {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (gmLimIntegral c) =
      ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (if w ≤ 1 then Real.exp (-c * w) / (1 + w)
        else Real.exp (-c * w) / (w ^ 2 * (1 + w))) := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 / (1 - p.1)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.div (measurable_const.sub measurable_fst)))
  let f (w : ℝ) := Real.exp (-c * w) / w ^ 2
  have hf : Measurable f := by
    unfold f
    fun_prop
  let F := D.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (f p.2))
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)).indicator hD
  unfold gmLimIntegral
  rw [ofReal_intervalIntegral_eq_lintegral zero_le_one (gmLimIntegral_inner_intervalIntegrable hc)
    (fun v _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => by
      split_ifs
      exacts [(Real.exp_pos _).le, le_rfl])]
  calc
    _ = ∫⁻ v in Set.Ioo (0 : ℝ) 1, ∫⁻ w in Set.Ioi (0 : ℝ), F (v, w) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hvd : v ≤ v / (1 - v) := (le_div_iff₀ (by linarith [hv.2])).mpr (by nlinarith [hv.1])
      have hsection : {w : ℝ | (v, w) ∈ D} ∩ Set.Ioi 0 = Set.Ioo v (v / (1 - v)) := by
        ext w
        exact ⟨And.left, fun hw => ⟨hw, hv.1.trans hw.1⟩⟩
      change ENNReal.ofReal _ =
        ∫⁻ w in Set.Ioi (0 : ℝ), ({w : ℝ | (v, w) ∈ D}).indicator (fun w => ENNReal.ofReal (f w)) w
      rw [setLIntegral_indicator (show MeasurableSet {w : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_const.prodMk measurable_id)),
        hsection, gmInner_eq_integral_inv_sq hv.1 hv.2]
      exact ofReal_intervalIntegral_eq_lintegral hvd (intervalIntegrable_exp_div_sq hv.1 hvd)
        fun w _ => div_nonneg (Real.exp_pos _).le (sq_nonneg w)
    _ = ∫⁻ w in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) 1, F (v, w) := by
      rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw1 : 0 < 1 + w := by linarith [Set.mem_Ioi.mp hw]
      have hsection : {v : ℝ | (v, w) ∈ D} ∩ Set.Ioo 0 1 = Set.Ioo (w / (1 + w)) (min w 1) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, D, Set.mem_Ioo, lt_min_iff]
        constructor
        · rintro ⟨⟨hvw, hwv⟩, _, hv1⟩
          rw [lt_div_iff₀ (by linarith)] at hwv
          exact ⟨(div_lt_iff₀ hw1).mpr (by linarith), hvw, hv1⟩
        · rintro ⟨hlb, hvw, hv1⟩
          have hv0 := (div_pos hw hw1).trans hlb
          rw [div_lt_iff₀ hw1] at hlb
          exact ⟨⟨hvw, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩, hv0, hv1⟩
      change (∫⁻ v in Set.Ioo (0 : ℝ) 1,
        ({v : ℝ | (v, w) ∈ D}).indicator (fun _ => ENNReal.ofReal (f w)) v) = _
      rw [setLIntegral_indicator (show MeasurableSet {v : ℝ | (v, w) ∈ D} from
            hD.preimage (measurable_id.prodMk measurable_const)),
        hsection, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (sq_nonneg w))]
      congr 1
      split_ifs with h
      · rw [min_eq_left h]
        field_simp [hw.ne', hw1.ne']
        ring
      · rw [min_eq_right (le_of_not_ge h)]
        field_simp [hw.ne', hw1.ne']
        ring

/-- The tail of the swapped integral is bounded by integrating
`exp (-c * M) / ((1 + M) * w ^ 2)` over `w > M`. -/
private theorem gmLimIntegral_finite_bracket {c M : ℝ} (hc : 0 < c) (hM : 1 < M) :
    gmFiniteIntegral c M ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤ gmFiniteIntegral c M + Real.exp (-c * M) / (M * (M + 1)) := by
  let f (w : ℝ) := Real.exp (-c * w) / (1 + w)
  let g (w : ℝ) := Real.exp (-c * w) / (w ^ 2 * (1 + w))
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_exp_div_one_add le_rfl zero_le_one
  have hg : IntervalIntegrable g volume 1 M :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuousOn_pow 2).mul (continuousOn_const.add continuousOn_id)) fun w hw => by
        have := (Set.uIcc_of_le hM.le ▸ hw).1
        exact mul_ne_zero (pow_ne_zero 2 (by linarith))
          (show 1 + w ≠ 0 by linarith)).intervalIntegrable
  have hnonneg_f (w : ℝ) (hw : 0 ≤ w) : 0 ≤ f w := by
    unfold f
    positivity
  have hnonneg_g (w : ℝ) (hw : 0 ≤ w) : 0 ≤ g w := by
    unfold g
    positivity
  have hfin_nn : 0 ≤ gmFiniteIntegral c M :=
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun w hw => hnonneg_f w hw.1)
      (intervalIntegral.integral_nonneg hM.le fun w hw => hnonneg_g w (zero_le_one.trans hw.1))
  have hlim_nn : 0 ≤ gmLimIntegral c :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => by
        split_ifs
        exacts [(Real.exp_pos _).le, le_rfl]
  have hsplit : ENNReal.ofReal (gmLimIntegral c) =
      ENNReal.ofReal (gmFiniteIntegral c M) + ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) := by
    rw [gmLimIntegral_lintegral hc.le, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      ← Set.Ioc_union_Ioi_eq_Ioi hM.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hfirst : ∫⁻ w in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ENNReal.ofReal (∫ w in (0 : ℝ)..1, f w) := by
      rw [ofReal_intervalIntegral_eq_lintegral zero_le_one hf (fun w hw => hnonneg_f w hw.1.le),
        setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
      exact setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_left hw.2]
    have hsecond : ∫⁻ w in Set.Ioc (1 : ℝ) M, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ENNReal.ofReal (∫ w in (1 : ℝ)..M, g w) := by
      rw [ofReal_intervalIntegral_eq_lintegral hM.le hg
        (fun w hw => hnonneg_g w (zero_le_one.trans hw.1.le)), setLIntegral_congr Ioo_ae_eq_Ioc]
      exact setLIntegral_congr_fun measurableSet_Ioc fun _ hw => by rw [ite_eq_right hw.1.not_ge]
    have hthird : ∫⁻ w in Set.Ioi M, ENNReal.ofReal (if w ≤ 1 then f w else g w) =
        ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ hw => by rw [ite_eq_right (hM.trans hw).not_ge]
    change (∫⁻ w in Set.Ioc (0 : ℝ) 1, _) + ((∫⁻ w in Set.Ioc (1 : ℝ) M, _) +
      (∫⁻ w in Set.Ioi M, _)) = _
    rw [hfirst, hsecond, hthird, ← add_assoc, ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg zero_le_one fun w hw => hnonneg_f w hw.1)
      (intervalIntegral.integral_nonneg hM.le fun w hw => hnonneg_g w (zero_le_one.trans hw.1))]
    rfl
  have hM0 : 0 < M := zero_lt_one.trans hM
  let A := Real.exp (-c * M) / (M + 1)
  have htail : ∫⁻ w in Set.Ioi M, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (Real.exp (-c * M) / (M * (M + 1))) := by
    calc
      _ ≤ ∫⁻ w in Set.Ioi M, ENNReal.ofReal (A * w ^ (-2 : ℝ)) :=
        setLIntegral_mono_ae' measurableSet_Ioi <| Eventually.of_forall fun w hw => by
          have hw0 : 0 < w := hM0.trans hw
          rw [Real.rpow_neg hw0.le, Real.rpow_ofNat, ← div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold g A
          rw [mul_comm (w ^ 2), ← div_div]
          exact div_le_div_of_nonneg_right
            ((div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
              (by linarith [hw.le])).trans (div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [hw.le])) (by positivity))) (sq_nonneg w)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0).const_mul A)]
        · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0]
          norm_num only [Real.rpow_neg_one, neg_add_cancel, div_neg, neg_div, neg_neg, A]
          congr 1
          field_simp [hM0.ne', (show M + 1 ≠ 0 by positivity)]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
          exact mul_nonneg (by unfold A; positivity) (Real.rpow_nonneg (hM0.trans hw).le _)
  exact ⟨by ennreal_to_real using hsplit ▸ le_self_add,
    by ennreal_to_real using hsplit ▸ add_le_add_right htail _⟩

/-- Exact partial-fractions + integration-by-parts identity rewriting `gmFiniteIntegral c M` in
terms of the finite exponential integral `∫_1^M e^{-c w} / w dw`. -/
private theorem gmFiniteIntegral_eq {c M : ℝ} (hM : 1 < M) :
    gmFiniteIntegral c M =
      Real.exp (-c) - Real.exp (-c * M) / M +
        (Real.exp c - c - 1) * (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        Real.exp c * (∫ w in M..(M + 1), Real.exp (-c * w) / w) := by
  have hint_sq := intervalIntegrable_exp_div_sq (c := c) zero_lt_one hM.le
  have hint_E1M := intervalIntegrable_exp_div (c := c) zero_lt_one hM.le
  -- Integration by parts: `∫_1^M e^{-c w}/w² dw = e^{-c} - e^{-c M}/M - c * ∫_1^M e^{-c w}/w dw`.
  have hibp : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2 =
      Real.exp (-c) - Real.exp (-c * M) / M -
        c * ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w := by
    have hderiv : ∀ w ∈ Set.uIcc (1 : ℝ) M,
        HasDerivAt (fun u : ℝ => -(Real.exp (-c * u) / u))
          (Real.exp (-c * w) / w ^ 2 + c * (Real.exp (-c * w) / w)) w := fun w hw => by
      have hw0 : w ≠ 0 := (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hM.le ▸ hw).1).ne'
      have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) w := by
        simpa using (hasDerivAt_id' w).const_mul (-c)
      exact (h1.exp.fun_div (hasDerivAt_id' w) hw0).fun_neg.congr_deriv <| by
        field_simp [hw0]
        ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_sq.add (hint_E1M.const_mul c))
    rw [intervalIntegral.integral_add hint_sq (hint_E1M.const_mul c),
      intervalIntegral.integral_const_mul, mul_one, div_one] at hftc
    linarith
  -- Partial fractions: `1 / (w² (1 + w)) = 1 / w² - 1 / w + 1 / (1 + w)`.
  have hpf : ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (w ^ 2 * (1 + w)) =
      (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w ^ 2) -
        (∫ w in (1 : ℝ)..M, Real.exp (-c * w) / w) +
        ∫ w in (1 : ℝ)..M, Real.exp (-c * w) / (1 + w) := by
    have hint_1w := intervalIntegrable_exp_div_one_add (c := c) zero_le_one hM.le
    rw [← intervalIntegral.integral_sub hint_sq hint_E1M,
      ← intervalIntegral.integral_add (hint_sq.sub hint_E1M) hint_1w]
    refine intervalIntegral.integral_congr fun w hw => ?_
    have hw1 : 1 ≤ w := (Set.uIcc_of_le hM.le ▸ hw).1
    field_simp [show w ≠ 0 by linarith, show 1 + w ≠ 0 by linarith]
    ring
  unfold gmFiniteIntegral
  rw [hpf, hibp, integral_exp_div_one_add c 0 1, integral_exp_div_one_add c 1 M]
  norm_num only
  have hmerge := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_div (c := c) (a := 1) (b := 2) zero_lt_one (by norm_num))
    (intervalIntegrable_exp_div (c := c) (a := 2) (b := M + 1) (by norm_num) (by linarith))).trans
    (intervalIntegral.integral_add_adjacent_intervals hint_E1M
      (intervalIntegrable_exp_div (c := c) (a := M) (b := M + 1)
        (zero_lt_one.trans hM) (by linarith))).symm
  linarith [congrArg (Real.exp c * ·) hmerge]

/-- Cubic Taylor polynomial of `1 / w` around `m`, with remainder
`1 / w - invTaylor m w = (w - m)⁴ / (w · m⁴) ≥ 0` on `w > 0`. -/
private noncomputable def invTaylor (m w : ℝ) : ℝ :=
  1 / m - (w - m) / m ^ 2 + (w - m) ^ 2 / m ^ 3 - (w - m) ^ 3 / m ^ 4

/-- Exact antiderivative factor `Q(c, m, w)` satisfying
`d/dw (-e^{-c w} Q(c, m, w)) = e^{-c w} invTaylor m w`. -/
private noncomputable def invTaylorAnti (c m w : ℝ) : ℝ :=
  let u := w - m
  let p0 := 1 / m - u / m ^ 2 + u ^ 2 / m ^ 3 - u ^ 3 / m ^ 4
  let p1 := -1 / m ^ 2 + 2 * u / m ^ 3 - 3 * u ^ 2 / m ^ 4
  let p2 := 2 / m ^ 3 - 6 * u / m ^ 4
  let p3 := -6 / m ^ 4
  p0 / c + p1 / c ^ 2 + p2 / c ^ 3 + p3 / c ^ 4

/-- On any interval `[a, b]` with `0 < a ≤ b` and midpoint `m = (a + b) / 2`, the exponential
integral `∫_a^b e^{-c w} / w dw` is rigorously bracketed by evaluating `invTaylorAnti` at `a, b`
plus the `4`-th order remainder `((b - a)/2)⁴ / (a m⁴) · (e^{-c a} - e^{-c b}) / c`. -/
private theorem expInt_subinterval_bounds {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    let m := (a + b) / 2
    let main := invTaylorAnti c m a * Real.exp (-c * a) -
      invTaylorAnti c m b * Real.exp (-c * b)
    let err := ((b - a) / 2) ^ 4 / (a * m ^ 4) *
      ((Real.exp (-c * a) - Real.exp (-c * b)) / c)
    main ≤ ∫ w in a..b, Real.exp (-c * w) / w ∧
      ∫ w in a..b, Real.exp (-c * w) / w ≤ main + err := by
  intro m main err
  have hm : 0 < m := half_pos (add_pos ha (lt_of_lt_of_le ha hab))
  have hderiv : ∀ w ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(invTaylorAnti c m t * Real.exp (-c * t)))
        (Real.exp (-c * w) * invTaylor m w) w := fun w _ => by
    have hu : HasDerivAt (fun t : ℝ => t - m) 1 w := (hasDerivAt_id' w).sub_const m
    have hp0 : HasDerivAt (fun t : ℝ => 1 / m - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3 -
        (t - m) ^ 3 / m ^ 4)
        (-1 / m ^ 2 + 2 * (w - m) / m ^ 3 - 3 * (w - m) ^ 2 / m ^ 4) w :=
      ((((hasDerivAt_const w (1 / m)).sub (hu.div_const (m ^ 2))).add
        ((hu.pow 2).div_const (m ^ 3))).sub ((hu.pow 3).div_const (m ^ 4))).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun t : ℝ => -1 / m ^ 2 + 2 * (t - m) / m ^ 3 -
        3 * (t - m) ^ 2 / m ^ 4) (2 / m ^ 3 - 6 * (w - m) / m ^ 4) w :=
      (((hasDerivAt_const w (-1 / m ^ 2)).add ((hu.const_mul 2).div_const (m ^ 3))).sub
        (((hu.pow 2).const_mul 3).div_const (m ^ 4))).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t : ℝ => 2 / m ^ 3 - 6 * (t - m) / m ^ 4) (-6 / m ^ 4) w :=
      ((hasDerivAt_const w (2 / m ^ 3)).sub ((hu.const_mul 6).div_const (m ^ 4))).congr_deriv
        (by ring)
    have hQ : HasDerivAt (invTaylorAnti c m) _ w :=
      (((hp0.div_const c).add (hp1.div_const (c ^ 2))).add (hp2.div_const (c ^ 3))).add
        (hasDerivAt_const w ((-6 / m ^ 4) / c ^ 4))
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * w)) w := by
      simpa [mul_comm] using ((hasDerivAt_id w).const_mul (-c)).exp
    refine (hQ.mul hexp).neg.congr_deriv ?_
    unfold invTaylorAnti invTaylor
    field_simp [hc.ne', hm.ne']
    ring
  have hint_P : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w) * invTaylor m w) volume a b := by
    unfold invTaylor
    exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hmain_eq : ∫ w in a..b, Real.exp (-c * w) * invTaylor m w = main := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_P]
    simp only [main]
    ring
  have hint_E := intervalIntegrable_exp_div (c := c) ha hab
  have hint_exp : IntervalIntegrable (fun w : ℝ => Real.exp (-c * w)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hJ0 : ∫ w in a..b, Real.exp (-c * w) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'), integral_exp,
      smul_eq_mul]
    ring
  have hrem_id (w : ℝ) (hw : w ≠ 0) : 1 / w - invTaylor m w = (w - m) ^ 4 / (w * m ^ 4) := by
    unfold invTaylor
    field_simp [hw, hm.ne']
    ring
  constructor
  · rw [← hmain_eq]
    refine intervalIntegral.integral_mono_on hab hint_P hint_E fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hrem_id w hwpos.ne', show (0 : ℝ) ≤ (w - m) ^ 4 / (w * m ^ 4) by positivity])
      (Real.exp_pos _).le
  · have hRHS_eq : main + err =
        ∫ w in a..b, (Real.exp (-c * w) * invTaylor m w +
          ((b - a) / 2) ^ 4 / (a * m ^ 4) * Real.exp (-c * w)) := by
      rw [intervalIntegral.integral_add hint_P (hint_exp.const_mul _),
        intervalIntegral.integral_const_mul, hmain_eq, hJ0]
    rw [hRHS_eq]
    refine intervalIntegral.integral_mono_on hab hint_E (hint_P.add (hint_exp.const_mul _))
      fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le ha hw.1
    have habs : |w - m| ≤ (b - a) / 2 := abs_le.mpr ⟨by simp only [m]; linarith [hw.1],
      by simp only [m]; linarith [hw.2]⟩
    have hpow4 : (w - m) ^ 4 ≤ ((b - a) / 2) ^ 4 := by
      rw [show (w - m) ^ 4 = |w - m| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hrem_le : (w - m) ^ 4 / (w * m ^ 4) ≤ ((b - a) / 2) ^ 4 / (a * m ^ 4) :=
      (div_le_div_of_nonneg_right hpow4 (by positivity)).trans (by gcongr; exact hw.1)
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 / w ≤ invTaylor m w + ((b - a) / 2) ^ 4 / (a * m ^ 4) by
        linarith [hrem_id w hwpos.ne']) (Real.exp_pos (-c * w)).le
    linarith [show Real.exp (-c * w) / w = Real.exp (-c * w) * (1 / w) by ring]

private theorem mul_bracket_eval {q x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi) :
    (if 0 ≤ q then q * lo else q * hi) ≤ q * x ∧ q * x ≤ (if 0 ≤ q then q * hi else q * lo) := by
  constructor <;> split_ifs with h
  · exact mul_le_mul_of_nonneg_left hx.1 h
  · exact mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge h)
  · exact mul_le_mul_of_nonneg_left hx.2 h
  · exact mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge h)

/-- Rational bracket on `exp (c / 2)` driving the interval-arithmetic enclosure of
`gmLimIntegral c`. -/
private structure ExpBracket (c : ℝ) where
  e_lo : ℝ
  e_hi : ℝ
  he0 : 0 < e_lo
  he_lo : e_lo ≤ Real.exp (c / 2)
  he_hi : Real.exp (c / 2) ≤ e_hi

private noncomputable def expSegLo (c r_lo r_hi : ℝ) (ka kb : ℕ) : ℝ :=
  let a := (ka : ℝ) / 2
  let b := (kb : ℝ) / 2
  let m := (a + b) / 2
  let qa := invTaylorAnti c m a
  let qb := invTaylorAnti c m b
  (if 0 ≤ qa then qa * r_lo ^ ka else qa * r_hi ^ ka) -
    (if 0 ≤ qb then qb * r_hi ^ kb else qb * r_lo ^ kb)

private noncomputable def expSegHi (c r_lo r_hi : ℝ) (ka kb : ℕ) : ℝ :=
  let a := (ka : ℝ) / 2
  let b := (kb : ℝ) / 2
  let m := (a + b) / 2
  let qa := invTaylorAnti c m a
  let qb := invTaylorAnti c m b
  (if 0 ≤ qa then qa * r_hi ^ ka else qa * r_lo ^ ka) -
    (if 0 ≤ qb then qb * r_lo ^ kb else qb * r_hi ^ kb) +
    ((b - a) / 2) ^ 4 / (a * m ^ 4) * ((r_hi ^ ka - r_lo ^ kb) / c)

private noncomputable def expPartLo (c r_lo r_hi : ℝ) : List ℕ → ℝ
  | k1 :: k2 :: ks => expSegLo c r_lo r_hi k1 k2 + expPartLo c r_lo r_hi (k2 :: ks)
  | _ => 0

private noncomputable def expPartHi (c r_lo r_hi : ℝ) : List ℕ → ℝ
  | k1 :: k2 :: ks => expSegHi c r_lo r_hi k1 k2 + expPartHi c r_lo r_hi (k2 :: ks)
  | _ => 0

/-- Unified rational bracket for `gmLimIntegral c` at a concrete `c > 0` given an `ExpBracket c`. -/
private theorem gmLimIntegral_rat_bracket {c : ℝ} (hc : 0 < c) (B : ExpBracket c)
    (hcoeff_pos : 0 ≤ B.e_lo ^ 2 - c - 1) :
    let r_lo := 1 / B.e_hi
    let r_hi := 1 / B.e_lo
    let E_lo := expPartLo c r_lo r_hi [2, 3, 4, 6, 10, 18]
    let E_hi := expPartHi c r_lo r_hi [2, 3, 4, 6, 10, 18]
    r_lo ^ 2 - r_hi ^ 18 / 9 + (B.e_lo ^ 2 - c - 1) * E_lo +
        (r_lo ^ 16 - r_hi ^ 18) / (c * 10) ≤ gmLimIntegral c ∧
      gmLimIntegral c ≤
        r_hi ^ 2 - r_lo ^ 18 / 9 + (B.e_hi ^ 2 - c - 1) * E_hi +
          (r_hi ^ 16 - r_lo ^ 18) / (c * 9) + r_hi ^ 18 / 90 := by
  intro r_lo r_hi E_lo E_hi
  have he_hi_pos : 0 < B.e_hi := lt_of_lt_of_le B.he0 (B.he_lo.trans B.he_hi)
  have hr_lo_pos : 0 < r_lo := by positivity
  have hr_bounds : r_lo ≤ Real.exp (-(c / 2)) ∧ Real.exp (-(c / 2)) ≤ r_hi := by
    rw [Real.exp_neg, ← one_div]
    exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) B.he_hi,
      one_div_le_one_div_of_le B.he0 B.he_lo⟩
  have hpow_bounds (k : ℕ) :
      r_lo ^ k ≤ Real.exp (-c * ((k : ℝ) / 2)) ∧ Real.exp (-c * ((k : ℝ) / 2)) ≤ r_hi ^ k := by
    rw [show Real.exp (-c * ((k : ℝ) / 2)) = (Real.exp (-(c / 2))) ^ k from by
      rw [← Real.exp_natCast_mul, show (k : ℝ) * -(c / 2) = -c * ((k : ℝ) / 2) by ring]]
    exact ⟨pow_le_pow_left₀ hr_lo_pos.le hr_bounds.1 k,
      pow_le_pow_left₀ (Real.exp_pos _).le hr_bounds.2 k⟩
  have hec_bounds : B.e_lo ^ 2 ≤ Real.exp c ∧ Real.exp c ≤ B.e_hi ^ 2 := by
    rw [show Real.exp c = Real.exp (c / 2) ^ 2 from by rw [sq, ← Real.exp_add, add_halves]]
    exact ⟨pow_le_pow_left₀ B.he0.le B.he_lo 2, pow_le_pow_left₀ (Real.exp_pos _).le B.he_hi 2⟩
  have hpart : ∀ (k0 : ℕ) (ks : List ℕ), 0 < k0 → (k0 :: ks).IsChain (· ≤ ·) →
      k0 ≤ (k0 :: ks).getLast (List.cons_ne_nil _ _) ∧
      expPartLo c r_lo r_hi (k0 :: ks) ≤
        ∫ w in ((k0 : ℝ) / 2)..(((k0 :: ks).getLast (List.cons_ne_nil _ _) : ℝ) / 2),
          Real.exp (-c * w) / w ∧
      ∫ w in ((k0 : ℝ) / 2)..(((k0 :: ks).getLast (List.cons_ne_nil _ _) : ℝ) / 2),
        Real.exp (-c * w) / w ≤ expPartHi c r_lo r_hi (k0 :: ks) := by
    intro k0 ks
    induction ks generalizing k0 with
    | nil => exact fun _ _ => by simp [expPartLo, expPartHi]
    | cons k1 ks ih =>
      intro hk0 hchain
      obtain ⟨hk01, hchain'⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨hlast, hlo, hhi⟩ := ih k1 (lt_of_lt_of_le hk0 hk01) hchain'
      set a := (k0 : ℝ) / 2
      set b := (k1 : ℝ) / 2
      have ha_pos : 0 < a := by positivity
      have hab_r : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk01) zero_le_two
      have h1 := expInt_subinterval_bounds hc ha_pos hab_r
      have ha_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) a) (hpow_bounds k0)
      have hb_b := mul_bracket_eval (q := invTaylorAnti c ((a + b) / 2) b) (hpow_bounds k1)
      have herr_le := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (c := c)
          (show Real.exp (-c * a) - Real.exp (-c * b) ≤ r_hi ^ k0 - r_lo ^ k1 by
            linarith [(hpow_bounds k0).2, (hpow_bounds k1).1]) hc.le)
        (show (0 : ℝ) ≤ ((b - a) / 2) ^ 4 / (a * ((a + b) / 2) ^ 4) by positivity)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_div (c := c) ha_pos hab_r)
        (intervalIntegrable_exp_div (c := c) (lt_of_lt_of_le ha_pos hab_r)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlast) zero_le_two))
      refine ⟨hk01.trans hlast, ?_, ?_⟩
      · simp only [List.getLast_cons (List.cons_ne_nil k1 ks), expPartLo, expSegLo]
        linarith [hsplit, h1.1, ha_b.1, hb_b.2, hlo]
      · simp only [List.getLast_cons (List.cons_ne_nil k1 ks), expPartHi, expSegHi]
        linarith [hsplit, h1.2, ha_b.2, hb_b.1, herr_le, hhi]
  have hE_bd : E_lo ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ∧
      ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤ E_hi := by
    have hlast : [2, 3, 4, 6, 10, 18].getLast (List.cons_ne_nil _ _) = 18 := rfl
    simpa only [hlast, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num,
      show (18 : ℝ) / 2 = 9 by norm_num] using (hpart 2 [3, 4, 6, 10, 18] (by omega) (by decide)).2
  have hE_nn : 0 ≤ ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hw =>
      div_nonneg (Real.exp_pos _).le (by linarith [hw.1])
  have htail_bd : (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 10) ≤
        Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w ∧
      Real.exp c * ∫ w in (9 : ℝ)..10, Real.exp (-c * w) / w ≤
        (Real.exp (-c * 8) - Real.exp (-c * 9)) / (c * 9) := by
    have hsh := integral_exp_div_one_add c 8 9
    norm_num only at hsh
    rw [← hsh]
    have hint_exp89 : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u)) volume 8 9 :=
      (by fun_prop : Continuous _).intervalIntegrable 8 9
    have hint_u1 := intervalIntegrable_exp_div_one_add (c := c) (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (8 : ℝ) ≤ 9)
    have hJ89 : ∫ u in (8 : ℝ)..9, Real.exp (-c * u) =
        (Real.exp (-c * 8) - Real.exp (-c * 9)) / c := by
      rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'), integral_exp,
        smul_eq_mul]
      ring
    refine ⟨?_, ?_⟩
    · have h := intervalIntegral.integral_mono_on (by norm_num : (8 : ℝ) ≤ 9)
        (hint_exp89.div_const 10) hint_u1 fun u hu =>
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hu.1]) (by linarith [hu.2])
      rwa [intervalIntegral.integral_div, hJ89, div_div] at h
    · have h := intervalIntegral.integral_mono_on (by norm_num : (8 : ℝ) ≤ 9) hint_u1
        (hint_exp89.div_const 9) fun u hu =>
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [hu.1])
      rwa [intervalIntegral.integral_div, hJ89, div_div] at h
  have he1 := hpow_bounds 2
  have he8 := hpow_bounds 16
  have he9 := hpow_bounds 18
  have hfin := gmLimIntegral_finite_bracket hc (by norm_num : (1 : ℝ) < 9)
  have hfeq := gmFiniteIntegral_eq (c := c) (by norm_num : (1 : ℝ) < 9)
  norm_num only [mul_one] at he1 he8 he9 hfin hfeq
  have hmul_lo : (B.e_lo ^ 2 - c - 1) * E_lo ≤
      (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w := by
    have hcl : B.e_lo ^ 2 - c - 1 ≤ Real.exp c - c - 1 := by linarith [hec_bounds.1]
    by_cases hE0 : 0 ≤ E_lo
    · exact mul_le_mul hcl hE_bd.1 hE0 (hcoeff_pos.trans hcl)
    · exact (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos (le_of_not_ge hE0)).trans
        (mul_nonneg (hcoeff_pos.trans hcl) hE_nn)
  have hmul_hi : (Real.exp c - c - 1) * ∫ w in (1 : ℝ)..9, Real.exp (-c * w) / w ≤
      (B.e_hi ^ 2 - c - 1) * E_hi :=
    mul_le_mul (by linarith [hec_bounds.2]) hE_bd.2 hE_nn (by linarith [hec_bounds.1, hec_bounds.2])
  exact ⟨by
      have := div_le_div_of_nonneg_right (c := c * 10)
        (show r_lo ^ 16 - r_hi ^ 18 ≤ Real.exp (-c * 8) - Real.exp (-c * 9) by
          linarith [he8.1, he9.2]) (by positivity)
      linarith [hfin.1, hfeq, he1.1, he9.2, hmul_lo, htail_bd.1],
    by
      have := div_le_div_of_nonneg_right (c := c * 9)
        (show Real.exp (-c * 8) - Real.exp (-c * 9) ≤ r_hi ^ 16 - r_lo ^ 18 by
          linarith [he8.2, he9.1]) (by positivity)
      linarith [hfin.2, hfeq, he1.2, he9.1, hmul_hi, htail_bd.2]⟩

/-- Degree-6 Taylor polynomial lower and upper bounds on `Real.exp x` for `x ∈ [0, 1]`. -/
private theorem exp_bounds_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x ∧
      Real.exp x ≤
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 * 7 / 4320 := by
  have hsum : ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hbound := Real.exp_bound' hx0 hx1 (by omega : 0 < 6)
  have hrem : x ^ 6 * (((6 : ℕ) : ℝ) + 1) / ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ)) =
      x ^ 6 * 7 / 4320 := by
    norm_num [Nat.factorial]
  exact ⟨hsum ▸ Real.sum_le_exp_of_nonneg hx0 6, hsum ▸ hrem ▸ hbound⟩

/-- Construct an `ExpBracket c` from the degree-6 Taylor polynomial of `exp (c / 2)`. -/
private noncomputable abbrev ExpBracket.ofTaylor6 {c lo hi : ℝ} (hc0 : 0 ≤ c / 2) (hc1 : c / 2 ≤ 1)
    (hlo0 : 0 < lo)
    (hlo : lo ≤ 1 + (c / 2) + (c / 2) ^ 2 / 2 + (c / 2) ^ 3 / 6 + (c / 2) ^ 4 / 24 +
      (c / 2) ^ 5 / 120)
    (hhi : 1 + (c / 2) + (c / 2) ^ 2 / 2 + (c / 2) ^ 3 / 6 + (c / 2) ^ 4 / 24 +
      (c / 2) ^ 5 / 120 + (c / 2) ^ 6 * 7 / 4320 ≤ hi) : ExpBracket c :=
  ⟨lo, hi, hlo0, hlo.trans (exp_bounds_taylor6 hc0 hc1).1,
    (exp_bounds_taylor6 hc0 hc1).2.trans hhi⟩

/-- **Rigorous lower bound on the Gilbert–Mosteller constant**:
`58 / 100 < gilbertMostellerConst`. -/
theorem gilbertMostellerConst_gt_58_div_100 : (58 / 100 : ℝ) < gilbertMostellerConst :=
  let B : ExpBracket (8044 / 10000) := ExpBracket.ofTaylor6 (lo := 149510 / 100000)
    (hi := 149514 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  lt_of_lt_of_le (by
      dsimp only [B, ExpBracket.ofTaylor6, expPartLo, expSegLo, invTaylorAnti]
      norm_num)
    ((gmLimIntegral_rat_bracket (by norm_num) B (by norm_num)).1.trans
      (gmLimIntegral_anti gmC_pos.le (by norm_num) gmC_mem_Ioo.2.le))

/-- **Rigorous upper bound on the Gilbert–Mosteller constant**:
`gilbertMostellerConst < 581 / 1000`. -/
theorem gilbertMostellerConst_lt_581_div_1000 : gilbertMostellerConst < (581 / 1000 : ℝ) :=
  let B : ExpBracket (8043 / 10000) := ExpBracket.ofTaylor6 (lo := 149502 / 100000)
    (hi := 149506 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  lt_of_le_of_lt
    ((gmLimIntegral_anti (by norm_num) gmC_pos.le gmC_mem_Ioo.1.le).trans
      (gmLimIntegral_rat_bracket (by norm_num) B (by norm_num)).2)
    (by
      dsimp only [B, ExpBracket.ofTaylor6, expPartHi, expSegHi, invTaylorAnti]
      norm_num)

/-- For every `n ≥ 1`, the Gilbert–Mosteller full-information rule wins with probability strictly
exceeding `58 / 100` (and in fact at least `gilbertMostellerConst > 0.58`). -/
theorem winProb_gmThresholdRule_gt_58_div_100 {n : ℕ} (hn : 1 ≤ n) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n := by
  rw [winProb_gmThresholdRule]
  exact lt_of_lt_of_le gilbertMostellerConst_gt_58_div_100
    (gilbertMostellerConst_le_gmValue_zero hn)

/-- **Strict separation from the no-information secretary problem**: for every `n ≥ 2` and every
rank-based rule `rule : Secretary.Rule`, the optimal full-information rule strictly beats the
no-information success probability. -/
theorem secretary_successProb_lt_fullInfo {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    Secretary.successProb rule n < winProb (gmThresholdRule n) n := by
  have hfi := winProb_gmThresholdRule_gt_58_div_100 (n := n) (by omega)
  by_cases hn5 : 5 ≤ n
  · have hno := Secretary.successProb_le_exp_neg_one_add rule (by omega : 1 ≤ n)
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 :=
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num :
        (8 / 3 : ℝ) ≤ ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)).trans
        (Real.sum_le_exp_of_nonneg zero_le_one 4)
    have hexp_neg : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hexp1).trans (by norm_num)
    have hinv : 1 / (n : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5)
    linarith
  · have hopt := Secretary.successProb_le_successProb_optimalCutoff rule n
    set r := Secretary.optimalCutoff n
    have hr1 : 1 ≤ r := Secretary.one_le_optimalCutoff n
    have hcut_le : Secretary.successProb (Secretary.cutoffRule r) n ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hr1 with hr_eq | hr2
      · rw [← hr_eq, Secretary.successProb_cutoffRule_one (by omega : 1 ≤ n)]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      · by_cases hrn : n < r
        · obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
          rw [hs, Secretary.successProb_cutoffRule_succ, Secretary.cutoffValue_of_le (by omega)]
          norm_num
        · rw [Secretary.successProb_cutoffRule hr2 (by omega)]
          have hcases : (n = 2 ∧ r = 2) ∨ (n = 3 ∧ r = 2) ∨ (n = 3 ∧ r = 3) ∨
              (n = 4 ∧ r = 2) ∨ (n = 4 ∧ r = 3) ∨ (n = 4 ∧ r = 4) := by omega
          rcases hcases with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ |
              ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
            simp only [hr, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4),
              Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3),
              Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 4),
              Finset.Icc_self, Finset.sum_singleton] <;> norm_num
    linarith

end Cslib.Probability.OptimalStopping.FullInfoSecretary
