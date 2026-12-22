/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Limits with a power and a power of a logarithm

Facts about functions with leading term `c * exp (-l * t) * t ^ k` as `t` tends to infinity, or
equivalently `c * ε ^ l * (-log ε) ^ k` as `ε` decreases to zero. Here "leading term" means
that the quotient converges to `c`, and `c` may be zero.

## Main results

* `tendsto_of_eq_rate`, `tendsto_of_lt_rate`: let `g` have leading term
  `c * exp (-l * t) * t ^ k`, and let `(exp (b * t) * f t)' = exp (b * t) * b * g t` for large
  `t`. If `b = l`, then `f` has leading term `(c * l / (k + 1)) * exp (-l * t) * t ^ (k + 1)`.
  If `l < b`, then `f` has leading term `(c * b / (b - l)) * exp (-l * t) * t ^ k`.
* `tendsto_log_sub_log`: the substitution `t = log B - log ε` turns such a limit at infinity
  into a limit as `ε` decreases to zero.
* `tendsto_integral_exp_neg_mul`: if a bounded monotone nonnegative `V` has leading term
  `D * t ^ l * (-log t) ^ k` as `t` decreases to zero, with `l ≥ 0`, then
  `∫ u in Ioi 0, exp (-u) * V (u / n)` has leading term
  `D * Γ (l + 1) * n ^ (-l) * (log n) ^ k` as `n` tends to infinity.
-/

public section

namespace Cslib.MachineLearning.PowerLog

open Filter MeasureTheory Set Real
open scoped Topology

variable {l D : ℝ} {k : ℕ}

private theorem eventually_lower {f f' : ℝ → ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t ∧ 0 ≤ f' t) :
    ∃ c : ℝ, ∀ᶠ t in atTop, c ≤ f t := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp hd
  have hm : MonotoneOn f (Set.Ici t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t)
      (fun x hx => (ht x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (ht x (interior_subset hx)).1.hasDerivWithinAt)
      (fun x hx => (ht x (interior_subset hx)).2)
  exact ⟨f t, (eventually_ge_atTop t).mono fun x hx => hm le_rfl hx hx⟩

/- Mathlib candidate. Compare each function with a constant multiple of the other on a tail.
Only the denominator needs to tend to infinity. The numerator need not diverge. -/
private theorem ratio_tendsto {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hp : ∀ᶠ t in atTop, 0 < g' t) (ht : Tendsto g atTop atTop)
    (h : Tendsto (fun x => f' x / g' x) atTop (𝓝 c)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hbc⟩ := exists_between ha
    obtain ⟨d, hd⟩ := eventually_lower (f := fun t => f t - b * g t)
      (f' := fun t => f' t - b * g' t) (by
        filter_upwards [hf, hg, hp, h.eventually (lt_mem_nhds hbc)] with x h1 h2 h3 h4
        exact ⟨h1.sub (h2.const_mul _), sub_nonneg.mpr ((lt_div_iff₀ h3).mp h4).le⟩)
    have he := (ht.const_div_atTop d).eventually (lt_mem_nhds (sub_neg.mpr hab))
    filter_upwards [he, hd, ht.eventually (eventually_gt_atTop 0)] with x hx hdx h0
    rw [lt_div_iff₀ h0] at hx ⊢
    linarith
  · intro a ha
    obtain ⟨b, hcb, hba⟩ := exists_between ha
    obtain ⟨d, hd⟩ := eventually_lower (f := fun t => b * g t - f t)
      (f' := fun t => b * g' t - f' t) (by
        filter_upwards [hf, hg, hp, h.eventually (gt_mem_nhds hcb)] with x h1 h2 h3 h4
        exact ⟨(h2.const_mul _).sub h1, sub_nonneg.mpr ((div_lt_iff₀ h3).mp h4).le⟩)
    have he := (ht.const_div_atTop d).eventually (lt_mem_nhds (sub_neg.mpr hba))
    filter_upwards [he, hd, ht.eventually (eventually_gt_atTop 0)] with x hx hdx h0
    rw [lt_div_iff₀ h0] at hx
    rw [div_lt_iff₀ h0]
    linarith

/-- If `exp (l * t) * g t / t ^ k` tends to `c` and `exp (l * t) * f t` has derivative
`exp (l * t) * l * g t` for large `t`, then `exp (l * t) * f t / t ^ (k + 1)` tends to
`c * l / (k + 1)`. -/
theorem tendsto_of_eq_rate {f g : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (h : Tendsto (fun t => exp (l * t) * g t / t ^ k) atTop (𝓝 c)) (hd : ∀ᶠ t in atTop,
      HasDerivAt (fun x => exp (l * x) * f x) (exp (l * t) * l * g t) t) :
    Tendsto (fun t => exp (l * t) * f t / t ^ (k + 1)) atTop (𝓝 (c * l / (k + 1 : ℝ))) := by
  refine ratio_tendsto hd (g' := fun t => (k + 1 : ℝ) * t ^ k)
    ?_ ?_ (tendsto_pow_atTop (by omega)) ?_
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow (k + 1) t
  · filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  · apply ((h.mul_const l).div_const (k + 1 : ℝ)).congr
    intro x
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- If `exp (l * t) * g t / t ^ k` tends to `c`, `l < b`, and `exp (b * t) * f t` has derivative
`exp (b * t) * b * g t` for large `t`, then `exp (l * t) * f t / t ^ k` tends to
`c * b / (b - l)`. -/
theorem tendsto_of_lt_rate {f g : ℝ → ℝ} {k : ℕ} {b c : ℝ} (hb : l < b)
    (h : Tendsto (fun t => exp (l * t) * g t / t ^ k) atTop (𝓝 c)) (hd : ∀ᶠ t in atTop,
      HasDerivAt (fun x => exp (b * x) * f x) (exp (b * t) * b * g t) t) :
    Tendsto (fun t => exp (l * t) * f t / t ^ k) atTop (𝓝 (c * b / (b - l))) := by
  have hp := sub_pos.mpr hb
  let D := fun t => exp ((b - l) * t) * t ^ k
  let D' := fun t => D t * ((b - l) + k / t)
  have hd' : ∀ᶠ t : ℝ in atTop, HasDerivAt D (D' t) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have he := ((hasDerivAt_id' t).const_mul (b - l)).exp
    convert he.mul (hasDerivAt_pow k t) using 1
    unfold D' D
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < D' t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    unfold D' D
    positivity
  have htop : Tendsto D atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp))
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ ht)
  have hratio : Tendsto (fun t => exp (b * t) * b * g t / D' t) atTop
      (𝓝 (c * b / (b - l))) := by
    have hk := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (k : ℝ)
    have he := hk.const_add (b - l)
    rw [add_zero] at he
    apply ((h.mul_const b).div he hp.ne').congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    unfold D' D
    simp only [Pi.div_apply, id_eq]
    rw [sub_mul, exp_sub]
    have hpos' : 0 < b - l + k / t := by positivity
    field_simp
  apply (ratio_tendsto hd hd' hpos htop hratio).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold D
  rw [sub_mul, exp_sub]
  field_simp

/-- A limit of `exp (l * t) * f t / t ^ k` at infinity gives the limit of
`f (log B - log ε) / (ε ^ l * (-log ε) ^ k)` as `ε` decreases to zero, with the constant
multiplied by `exp (-(l * log B))`. For `B > 0` this factor is `B ^ (-l)`. -/
theorem tendsto_log_sub_log (B : ℝ) {f : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (h : Tendsto (fun t => exp (l * t) * f t / t ^ k) atTop (𝓝 c)) :
    Tendsto (fun ε : ℝ => f (log B - log ε) / (ε ^ l * (-log ε) ^ k)) (𝓝[>] 0)
      (𝓝 (c * exp (-(l * log B)))) := by
  have neglog_top : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht : Tendsto (fun ε : ℝ => log B - log ε) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (log B) neglog_top
  have hu : Tendsto (fun ε : ℝ => (log B - log ε) / (-log ε)) (𝓝[>] 0) (𝓝 1) := by
    have he := (neglog_top.const_div_atTop (log B)).add_const 1
    rw [zero_add] at he
    apply he.congr'
    filter_upwards [neglog_top.eventually (eventually_gt_atTop 0)] with ε hε
    change 0 < -log ε at hε
    rw [sub_eq_add_neg, add_div, div_self hε.ne']
  have hh := ((h.comp ht).mul (hu.pow k)).mul_const (exp (-(l * log B)))
  rw [one_pow, mul_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop 0),
    neglog_top.eventually (eventually_gt_atTop 0)] with ε he ht' hu'
  have he' : 0 < ε := he
  change 0 < log B - log ε at ht'
  change 0 < -log ε at hu'
  simp only [Function.comp_apply]
  rw [rpow_def_of_pos he', mul_sub, exp_sub, exp_neg, mul_comm (log ε) l, div_pow]
  field_simp

private theorem scaled_limit {V : ℝ → ℝ}
    (h : Tendsto (fun t => V t / (t ^ l * (-log t) ^ k)) (𝓝[>] 0) (𝓝 D))
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℝ => n ^ l / log n ^ k * V (u / n)) atTop (𝓝 (D * u ^ l)) := by
  have ht : Tendsto (fun n : ℝ => u / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop u,
      (eventually_gt_atTop (0 : ℝ)).mono fun n hn => div_pos hu hn⟩
  have hlog := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_log_atTop.const_div_atTop (log u))
  have hlim := ((h.comp ht).mul_const (u ^ l)).mul (hlog.pow k)
  rw [sub_zero, one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 u)] with n hn
  have hn' : 1 < n := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < n := by linarith
  have hu' : u < n := (le_max_right _ _).trans_lt hn
  have hln := log_pos hn'
  have hdiff : log u - log n ≠ 0 := sub_ne_zero.mpr
    (Real.log_lt_log hu hu').ne
  simp only [Function.comp_apply, log_div hu.ne' hn0.ne', Real.div_rpow hu.le hn0.le]
  rw [show 1 - log u / log n = -(log u - log n) / log n by field_simp; ring, div_pow]
  field_simp
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (neg_ne_zero.mpr hdiff))

private theorem scaled_bound {V : ℝ → ℝ} {M : ℝ} (hM : ∀ t, V t ≤ M)
    (hm : Monotone V) (hl : 0 ≤ l)
    (h : Tendsto (fun t => V t / (t ^ l * (-log t) ^ k)) (𝓝[>] 0) (𝓝 D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop, ∀ u : ℝ, 0 < u →
      n ^ l / log n ^ k * V (u / n) ≤ C * (1 + u ^ l) := by
  have hb := h.eventually (gt_mem_nhds (show D < |D| + 1 by linarith [le_abs_self D]))
  obtain ⟨δ, hd, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hb.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 from
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds))
  let C := max (|D| + 1) (M / δ ^ l)
  have hc : 0 ≤ C := (by positivity : (0 : ℝ) ≤ |D| + 1).trans (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with n hn hln
  have hlog : 0 < log n := lt_of_lt_of_le zero_lt_one hln
  have hpow : 1 ≤ log n ^ k := one_le_pow₀ hln
  have hbig (v : ℝ) (hv : 1 ≤ v) :
      n ^ l / log n ^ k * V (v / n) ≤ C * v ^ l := by
    have hv0 : 0 < v := zero_lt_one.trans_le hv
    have ht := div_pos hv0 hn
    have hV : V (v / n) ≤ C * ((v / n) ^ l * log n ^ k) := by
      by_cases hd' : v / n < δ
      · obtain ⟨hb', ht'⟩ := hb (show v / n ∈ Ioo 0 δ from ⟨ht, hd'⟩)
        have ha := neg_pos.mpr (log_neg ht ht')
        have hn' : -log (v / n) ≤ log n := by
          rw [log_div hv0.ne' hn.ne']
          linarith [log_nonneg hv]
        exact ((div_le_iff₀ (by positivity)).mp
          (hb'.le.trans (le_max_left _ _ : |D| + 1 ≤ C))).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ha.le hn' k) (by positivity)) hc)
      · have hb' : M ≤ C * δ ^ l :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hd l)).mp (le_max_right _ _)
        exact (hM _).trans (hb'.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hd.le (le_of_not_gt hd') hl).trans
            (le_mul_of_one_le_right (by positivity) hpow)) hc))
    refine (mul_le_mul_of_nonneg_left hV (show 0 ≤ n ^ l / log n ^ k by positivity)).trans_eq ?_
    rw [Real.div_rpow hv0.le hn.le]
    field_simp
  intro u hu
  rcases le_total 1 u with h1 | h1
  · exact (hbig u h1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc)
  have hsmall := hbig 1 le_rfl
  rw [Real.one_rpow, mul_one] at hsmall
  exact (mul_le_mul_of_nonneg_left (hm (div_le_div_of_nonneg_right h1 hn.le))
    (show 0 ≤ n ^ l / log n ^ k by positivity)).trans
      (hsmall.trans (le_mul_of_one_le_right hc (le_add_of_nonneg_right (by positivity))))

/-- For a bounded monotone nonnegative `V` with leading term `D * t ^ l * (-log t) ^ k` as `t`
decreases to zero and `l ≥ 0`, the integral of `exp (-u) * V (u / n)` over `u > 0`, multiplied by
`n ^ l / (log n) ^ k`, tends to `D * Γ (l + 1)`. -/
theorem tendsto_integral_exp_neg_mul {V : ℝ → ℝ} {M : ℝ}
    (h0 : ∀ t, 0 ≤ V t) (hM : ∀ t, V t ≤ M) (hm : Monotone V) (hl : 0 ≤ l)
    (h : Tendsto (fun t => V t / (t ^ l * (-log t) ^ k)) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun n : ℝ => n ^ l * (∫ u in Ioi (0 : ℝ), exp (-u) * V (u / n)) /
      log n ^ k) atTop (𝓝 (D * Gamma (l + 1))) := by
  obtain ⟨C, hc, hb⟩ := scaled_bound hM hm hl h
  let F (n u : ℝ) := exp (-u) * (n ^ l / log n ^ k * V (u / n))
  have hγ : IntegrableOn (fun u : ℝ => exp (-u) * u ^ l) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using GammaIntegral_convergent
      (show 0 < l + 1 by linarith)
  have hb' : IntegrableOn (fun u : ℝ => C * (exp (-u) + exp (-u) * u ^ l)) (Ioi 0) :=
    ((integrableOn_exp_neg_Ioi 0).add hγ).const_mul C
  have hlim : Tendsto (fun n => ∫ u in Ioi (0 : ℝ), F n u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), D * (exp (-u) * u ^ l))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb' ?_
    · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
      unfold F
      exact measurable_id.neg.exp.mul (measurable_const.mul
        (hm.measurable.comp (measurable_id.div_const n)))
    · filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with n hn hn1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have hln := log_pos hn1
      have hn' := zero_lt_one.trans hn1
      have hv := h0 (u / n)
      rw [Real.norm_of_nonneg (show 0 ≤ F n u by unfold F; positivity)]
      exact (mul_le_mul_of_nonneg_left (hn u hu') (exp_pos (-u)).le).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      convert (scaled_limit (V := V) h (show 0 < u from hu)).const_mul
        (exp (-u)) using 2
      ring
  rw [integral_const_mul, ← show Gamma (l + 1) = ∫ u in Ioi 0, exp (-u) * u ^ l by
    rw [Gamma_eq_integral (by linarith : 0 < l + 1), add_sub_cancel_right]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [mul_div_right_comm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold F
  ring

end Cslib.MachineLearning.PowerLog
