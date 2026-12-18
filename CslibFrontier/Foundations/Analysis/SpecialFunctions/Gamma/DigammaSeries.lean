/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Series representation and vertical-strip bounds for the digamma function

This module proves the classical partial-fraction series representation of the complex digamma
function `Complex.digamma = logDeriv Complex.Gamma` ([DLMF], §5.7(ii), eq. (5.7.6)): for
`z : ℂ` avoiding the poles of `Complex.Gamma` (`∀ n : ℕ, z ≠ -n`),
`Complex.digamma z = -γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))`,
where `γ = Real.eulerMascheroniConstant`. It also establishes continuity and complex
differentiability of `Complex.digamma` on the pole-free domain `{z : ℂ | ∀ n : ℕ, z ≠ -n}`,
and a logarithmic upper bound on vertical strips `a ≤ z.re ≤ b` with `0 < a` capturing the
leading-order growth of [DLMF], §5.11(i), eq. (5.11.2).

The series identity is proved via the complex logarithmic Gamma sequence `logGammaSeq`: on
bounded open substrips of `{z : ℂ | 0 < z.re}`, `logGammaSeq` converges pointwise to a
logarithm of `Complex.Gamma` (via `Complex.GammaSeq_tendsto_Gamma`), and its derivatives
converge uniformly to `-γ + ∑' n, (1 / (n + 1) - 1 / (n + z))`. Applying
`hasDerivAt_of_tendstoUniformlyOn` yields the identity on `{z | 0 < z.re}`, and the
recurrence `Complex.digamma_apply_add_one` propagates it to all `z ∉ -ℕ`.

Ported and adapted from `DigammaSeries.lean` in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
(Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`). Local adaptations move public
declarations under `Cslib.ForMathlib.Complex`, keep all auxiliary definitions and lemmas
`private`, weaken differentiability and continuity to the full pole-free domain
`∀ n : ℕ, z ≠ -(n : ℂ)`, and reuse `cast_harmonic` and `Finset.sum_Ico_inv_sq_le`.

## Main results

* `Cslib.ForMathlib.Complex.hasSum_digamma`: for `∀ n : ℕ, z ≠ -n`,
  `HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) (Complex.digamma z + γ)`
  ([DLMF], §5.7(ii), eq. (5.7.6)).
* `Cslib.ForMathlib.Complex.digamma_eq_tsum`:
  `Complex.digamma z = -γ + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))`
  ([DLMF], §5.7(ii), eq. (5.7.6)).
* `Cslib.ForMathlib.Complex.differentiableAt_digamma`,
  `Cslib.ForMathlib.Complex.continuousAt_digamma`: complex differentiability and continuity of
  `Complex.digamma` away from non-positive integers (`∀ n : ℕ, z ≠ -(n : ℂ)`).
* `Cslib.ForMathlib.Complex.exists_norm_digamma_le_log`,
  `Cslib.ForMathlib.Complex.exists_norm_digamma_div_two_le_log`: logarithmic upper bounds for
  `‖Complex.digamma z‖` and `‖Complex.digamma (w / 2)‖` on right-half-plane vertical strips
  (leading-order growth of [DLMF], §5.11(i), eq. (5.11.2)).

## References

* [DLMF], §5.7(ii), eq. (5.7.6), and §5.11(i), eq. (5.11.2).
-/

public section

open Complex Filter Topology
open scoped Nat

namespace Cslib.ForMathlib.Complex

/-! ## Elementary helper lemmas -/

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma mul_le_norm_add_natCast {a : ℝ} (ha1 : a ≤ 1) {z : ℂ} (hza : a ≤ z.re) (m : ℕ) :
    a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
  have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
  rw [add_re, natCast_re] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]

private lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

private lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := mul_le_norm_add_natCast ha1 hza m
  have hzm : z + m ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnorm_zm)
  have hz1 : ‖z - 1‖ ≤ R + 1 := by
    refine le_trans (norm_sub_le z 1) ?_
    rw [norm_one]
    linarith
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf

private lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_norm_add_natCast ha1 hza m)
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith

private lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n => by
    push_cast
    ring

private lemma summable_digammaSeries_majorant (A a : ℝ) :
    Summable (fun m : ℕ => A / (a * ((m : ℝ) + 1) ^ 2)) :=
  (summable_one_div_natCast_add_one_sq.mul_left (A / a)).congr fun m => by
    rw [mul_one_div, div_div]

private lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  refine ((summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq).tsum_le_of_sum_le
    fun s => ?_
  have hsub : s.image (· + (N + 1)) ⊆ Finset.Ico (N + 1) (s.sup id + (N + 2)) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    exact Finset.mem_Ico.mpr ⟨by omega,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Finset.le_sup (f := id) hk) (N + 1)) (by omega)⟩
  rw [show ∑ i ∈ s, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 =
      ∑ m ∈ s.image (· + (N + 1)), (1 : ℝ) / (m : ℝ) ^ 2 by
    rw [Finset.sum_image (fun _ _ _ _ hab => by omega)]
    exact Finset.sum_congr rfl fun k _ => by simp only [Nat.cast_add, Nat.cast_one, add_assoc]]
  have hle := Finset.sum_Ico_inv_sq_le (a := N + 1) (b := s.sup id + (N + 2)) (by omega)
  simpa [one_div] using
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hle

private lemma abs_log_add_one_sub_log_sub_inv_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹| ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left _ _)
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / n)
    rw [Real.log_div (by positivity) (by positivity), inv_div, one_sub_div (by positivity),
      add_sub_cancel_left, one_div] at h
    exact h
  rw [abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith [show 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 / ((n : ℝ) + 1) ^ 2 by
    rw [one_div, inv_sub_inv (by positivity) (by positivity), add_sub_cancel_left,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith]

/-! ## The complex logarithmic Gamma sequence -/

private noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)

private lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n =
      z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := fun h => by
    have hre := congrArg re h
    rw [add_re, one_re, ← Nat.cast_add_one, ← ofReal_natCast, div_ofReal_re, zero_re] at hre
    linarith [div_pos hz (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  have hxx : (((n : ℝ) + 1 : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
    push_cast
    rw [mul_add, mul_one, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero n), add_comm]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), ofReal_add, Nat.cast_add_one, ← hxx,
    log_ofReal_mul (by positivity) hx]
  push_cast
  ring

private lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  refine cauchySeq_of_summable_dist <| Summable.of_norm_bounded_eventually_nat
    (summable_digammaSeries_majorant (2 * ‖z‖ + ‖z‖ ^ 2) 1) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hn2R : 2 * ‖z‖ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn2)
  set w : ℂ := z / ((n : ℂ) + 1)
  have hw : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖w‖ ≤ 1 / 2 := hw.trans_le ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hlog_c : ‖w - log (1 + w)‖ ≤ ‖w‖ ^ 2 := by
    rw [← norm_neg, neg_sub]
    exact (norm_log_one_add_sub_self_le (by linarith)).trans (by nlinarith [sq_nonneg ‖w‖])
  rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, Nat.succ_eq_add_one,
    logGammaSeq_succ_sub hz n]
  rw [show z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + w) =
      z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) +
        (w - log (1 + w)) by
    push_cast [w]
    ring]
  have hlog_r := abs_log_add_one_sub_log_sub_inv_le hn1
  rw [div_eq_mul_inv] at hlog_r
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs, one_mul, div_eq_mul_inv]
  rw [hw, div_pow, div_eq_mul_inv] at hlog_c
  nlinarith [norm_nonneg z]

private lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m h =>
    ne_neg_natCast_of_re_pos hz m (by linear_combination h)
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)

/-! ## The series on the right half-plane -/

private lemma hasDerivAt_logGammaSeq {x : ℂ} (hx : 0 < x.re) (n : ℕ) :
    HasDerivAt (fun w => logGammaSeq w n)
      ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
  have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
      (Real.log n : ℂ) x := (hasDerivAt_mul_const _).add_const _
  have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
      (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    refine HasDerivAt.fun_sum
      (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹) fun m _ => ?_
    have hmem : x + (m : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr <| Or.inl <| by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa using! (hasDerivAt_log hmem).comp x ((hasDerivAt_id x).add_const _)
  simpa only [logGammaSeq] using! h1.sub h2

private lemma tendsto_log_sub_harmonic_succ :
    Tendsto (fun n : ℕ => ((Real.log n - (harmonic (n + 1) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic (n + 1) : ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) := by
      simpa only [neg_sub] using Real.tendsto_harmonic_sub_log.neg
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa [harmonic_succ, sub_add_eq_sub_sub] using h1.sub h2
  have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
  rwa [ofReal_neg] at h

private lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1
  have ha : 0 < a := lt_min (by linarith) one_pos
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < ‖z₀‖ + 1}
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hz₀s : z₀ ∈ s := ⟨(min_le_left _ _).trans_lt (half_lt_self hz₀), lt_add_one ‖z₀‖⟩
  have hbound : ∀ w ∈ s, ∀ m : ℕ,
      ‖((m : ℂ) + 1)⁻¹ - (w + m)⁻¹‖ ≤ (‖z₀‖ + 1 + 1) / (a * ((m : ℝ) + 1) ^ 2) :=
    fun _ hw m => norm_inv_add_one_sub_inv_le ha (min_le_right _ _) hw.1.le hw.2.le m
  have hu := summable_digammaSeries_majorant (‖z₀‖ + 1 + 1) a
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun w : ℂ => -(Real.eulerMascheroniConstant : ℂ) +
        ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    refine ((tendsto_log_sub_harmonic_succ.tendstoUniformlyOn_const s).add
      (fun u hu' => (tendsto_add_atTop_nat 1).eventually <|
        (tendstoUniformlyOn_tsum_nat hu fun m w hw => hbound w hw m) u hu')).congr
      (Filter.Eventually.of_forall fun n w _ => by
        simp only [Pi.add_apply, ofReal_sub, ofReal_ratCast, Finset.sum_sub_distrib,
          ← cast_harmonic (K := ℂ) (n + 1)]
        ring)
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (ha.trans hx.1)).tendsto_limUnder
  have hkey := hasDerivAt_of_tendstoUniformlyOn hs_open hF'
    (Filter.Eventually.of_forall fun n x hx => hasDerivAt_logGammaSeq (ha.trans hx.1) n) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := fun w hw =>
    tendsto_nhds_unique (((continuous_exp.tendsto _).comp (hptw w hw)).congr' <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (ha.trans hw.1) hn) (GammaSeq_tendsto_Gamma w)
  have hGd := (hEq z₀ hz₀s ▸ hkey.cexp).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  convert (Summable.of_norm_bounded hu (hbound z₀ hz₀s)).hasSum using 1
  rw [digamma_def, logDeriv_apply, hGd.deriv,
    mul_div_cancel_left₀ _ (Gamma_ne_zero (ne_neg_natCast_of_re_pos hz₀))]
  ring

/-! ## The main statements -/

/-- The series representation of the digamma function ([DLMF], §5.7(ii), eq. (5.7.6)): for `z`
away from the poles of `Complex.Gamma`, the series `∑ (1 / (n + 1) - 1 / (n + z))` sums to
`Complex.digamma z + Real.eulerMascheroniConstant`. -/
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    convert h using 1
    funext m
    rw [one_div, one_div, add_comm (m : ℂ) z]
  have htelR : HasSum (fun n : ℕ => ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr ?_) 1).mpr ?_
    · exact inv_anti₀ (by positivity) (by linarith)
    · have hsum_tel : ∀ m : ℕ, ∑ n ∈ Finset.range m, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) =
          1 - ((m : ℝ) + 1)⁻¹ := fun m => by
        simpa [add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) + 1)⁻¹) m
      simp_rw [hsum_tel]
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have htelC : HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) 1 := by
    simpa using ofRealCLM.hasSum htelR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re := by
    refine ⟨⌈-z.re⌉₊ + 1, ?_⟩
    rw [Nat.cast_add_one]
    linarith [Nat.le_ceil (-z.re)]
  induction N generalizing z with
  | zero => exact hasSum_digamma_of_re_pos (by simpa using hN)
  | succ N ih =>
    have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := fun n hcon =>
      hz (n + 1) (by
        push_cast
        linear_combination hcon)
    have hre1 : -(N : ℝ) < (z + 1).re := by
      rw [add_re, one_re]
      rw [Nat.cast_add_one] at hN
      linarith
    have hih := (digamma_apply_add_one z hz ▸ ih hz1 hre1).sub htelC
    refine (hasSum_nat_add_iff' 1).mp ?_
    convert hih using 1
    · funext n
      push_cast
      ring
    · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, add_zero]
      ring

/-- The series representation of the digamma function ([DLMF], §5.7(ii), eq. (5.7.6)),
written as an equality:
`Complex.digamma z = -Real.eulerMascheroniConstant + ∑' n, (1 / (n + 1) - 1 / (n + z))`
for `z` avoiding the non-positive integers. -/
theorem digamma_eq_tsum {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  rw [(hasSum_digamma hz).tsum_eq]
  ring

/-- The digamma function is complex-differentiable at every point avoiding the non-positive
integers. -/
theorem differentiableAt_digamma {z₀ : ℂ} (hz₀ : ∀ n : ℕ, z₀ ≠ -(n : ℂ)) :
    DifferentiableAt ℂ digamma z₀ := by
  let s : Set ℂ :=
    Metric.ball z₀ 1 ∩ ⋂ n ∈ Finset.range (⌈‖z₀‖⌉₊ + 1), {z : ℂ | z ≠ -(n : ℂ)}
  have hs_open : IsOpen s :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ => isOpen_ne)
  have hz₀s : z₀ ∈ s :=
    ⟨Metric.mem_ball_self one_pos, Set.mem_iInter₂.mpr fun n _ => hz₀ n⟩
  have hne : ∀ z ∈ s, ∀ n : ℕ, z ≠ -(n : ℂ) := by
    rintro z ⟨hzb, hzr⟩ n
    rcases lt_or_ge n (⌈‖z₀‖⌉₊ + 1) with hn | hn
    · exact Set.mem_iInter₂.mp hzr n (Finset.mem_range.mpr hn)
    · intro h
      have h1 : ‖z - z₀‖ < 1 := dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hzb
      have h2 : (n : ℝ) ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [h, norm_neg, Complex.norm_natCast, sub_add_cancel] using norm_add_le (z - z₀) z₀
      exact not_le_of_gt (h2.trans_lt (add_lt_add_left h1 ‖z₀‖))
        ((add_le_add_right (Nat.le_ceil ‖z₀‖) 1).trans <| by
          simpa [add_comm, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hn)
  have hdiffG : DifferentiableOn ℂ Gamma s := fun z hz =>
    (differentiableAt_Gamma z (hne z hz)).differentiableWithinAt
  have hdiffD : DifferentiableAt ℂ (deriv Gamma) z₀ :=
    (hdiffG.deriv hs_open).differentiableAt (hs_open.mem_nhds hz₀s)
  rw [show digamma = fun z => deriv Gamma z / Gamma z from
    funext fun z => by rw [digamma_def, logDeriv_apply]]
  exact hdiffD.div (differentiableAt_Gamma z₀ hz₀) (Gamma_ne_zero hz₀)

/-- The digamma function is continuous at every point avoiding the non-positive integers. -/
theorem continuousAt_digamma {z₀ : ℂ} (hz₀ : ∀ n : ℕ, z₀ ≠ -(n : ℂ)) :
    ContinuousAt digamma z₀ :=
  (differentiableAt_digamma hz₀).continuousAt

/-! ## The growth bound on vertical strips -/

private lemma norm_digammaSeries_head_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {z : ℂ}
    (hzc : c ≤ z.re) {N : ℕ} (hN1 : 1 ≤ N) (hNle : (N : ℝ) ≤ |z.im| + 2) :
    ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖ ≤
      2 / c * (1 + Real.log (|z.im| + 2)) := by
  calc ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
      ≤ ∑ n ∈ Finset.range N, 2 / (c * ((n : ℝ) + 1)) :=
        Finset.sum_le_sum fun n _ => norm_inv_add_one_sub_inv_le' hc hc1 hzc n
    _ = 2 / c * ((harmonic N : ℚ) : ℝ) := by
        rw [cast_harmonic (K := ℝ) N, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [← div_div, div_eq_mul_inv]
    _ ≤ 2 / c * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
    _ ≤ 2 / c * (1 + Real.log (|z.im| + 2)) := by
        have : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        gcongr

private lemma norm_digammaSeries_tail_le {c b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {z : ℂ}
    (hzc : c ≤ z.re) (hzb : z.re ≤ b) {N : ℕ} (hN1 : 1 ≤ N) (hNim : |z.im| ≤ N) :
    ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖ ≤ (b + 2) / c := by
  have hN_key : ‖z‖ + 1 ≤ (b + 2) * N := by
    nlinarith [norm_le_abs_re_add_abs_im z, abs_of_pos (lt_of_lt_of_le hc hzc),
      show (1 : ℝ) ≤ N by exact_mod_cast hN1]
  have hmaj := (summable_nat_add_iff N).mpr (summable_digammaSeries_majorant (‖z‖ + 1) c)
  have hs : Summable fun i : ℕ => ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc le_rfl (i + N)) hmaj
  calc ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
      ≤ ∑' i : ℕ, (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
        (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
          (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc le_rfl (i + N)) hmaj)
    _ = (‖z‖ + 1) / c * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 :=
        (tsum_congr fun i => (div_div _ _ _).symm.trans (mul_one_div _ _).symm).trans tsum_mul_left
    _ ≤ (‖z‖ + 1) / c * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN1) (by positivity)
    _ ≤ (b + 2) / c := (mul_div_right_comm _ _ _).symm.trans_le <|
        div_le_div_of_nonneg_right ((mul_inv_le_iff₀ (by positivity)).mpr hN_key) hc.le

/-- The digamma function grows at most logarithmically on vertical strips inside the right
half-plane (capturing the leading-order growth of [DLMF], §5.11(i), eq. (5.11.2)): for any
`a b : ℝ` with `0 < a`, there exists `C > 0` such that
`‖Complex.digamma z‖ ≤ C * Real.log (|z.im| + 2)` whenever `a ≤ z.re ≤ b`. -/
theorem exists_norm_digamma_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  set c : ℝ := min a 1
  have hc : 0 < c := lt_min ha one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |Real.eulerMascheroniConstant| + 2 / c + (|b| + 2) / c
  refine ⟨D / Real.log 2 + 2 / c, by positivity, fun z hza hzb => ?_⟩
  have hzc : c ≤ z.re := le_trans (min_le_left _ _) hza
  have hsum := hasSum_digamma_of_re_pos (lt_of_lt_of_le ha hza)
  set N : ℕ := ⌈|z.im|⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNim : |z.im| ≤ N := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil |z.im|]
  have hNle : (N : ℝ) ≤ |z.im| + 2 := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (abs_nonneg z.im)]
  set L : ℝ := Real.log (|z.im| + 2)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have hhead := norm_digammaSeries_head_le hc hc1 hzc hN1 hNle
  have htail := norm_digammaSeries_tail_le hc hc1 hzc hzb hN1 hNim
  have h7 : ‖digamma z‖ ≤ |Real.eulerMascheroniConstant| + (2 / c * (1 + L) + (b + 2) / c) := by
    rw [eq_sub_of_add_eq hsum.tsum_eq.symm, ← hsum.summable.sum_add_tsum_nat_add N]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith [(norm_add_le _ _).trans (_root_.add_le_add ((norm_sum_le _ _).trans hhead) htail)]
  have habs : D ≤ D / Real.log 2 * L := (div_mul_cancel₀ D hlog2.ne').symm.trans_le (by gcongr)
  have hb_abs : (b + 2) / c ≤ (|b| + 2) / c :=
    div_le_div_of_nonneg_right (add_le_add (le_abs_self b) le_rfl) hc.le
  rw [show (D / Real.log 2 + 2 / c) * L = D / Real.log 2 * L + 2 / c * L by ring]
  linarith

/-- The logarithmic growth bound on vertical strips specialized to `digamma (w / 2)`
([DLMF], §5.11(i), eq. (5.11.2)). -/
theorem exists_norm_digamma_div_two_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖digamma (w / 2)‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_digamma_le_log (a := a / 2) (b := b / 2) (by linarith)
  refine ⟨C, hC, fun w hwa hwb => ?_⟩
  have hre2 : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  refine (hbound (w / 2) (by linarith) (by linarith)).trans ?_
  have him_le : |(w / 2).im| + 2 ≤ |w.im| + 2 := by
    rw [him2, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_nonneg w.im]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) him_le) hC.le

end Cslib.ForMathlib.Complex
