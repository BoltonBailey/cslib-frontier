/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.NumberTheory.RiemannZetaHadamard
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Hadamard Logarithmic-Derivative Bridges and Orbit Cancellation for `ζ`

This module formalizes the unconditional Hadamard logarithmic-derivative expansion of the Riemann
zeta function with constant-term cancellation `Re B = -∑_ρ Re(1 / ρ)` ([Kadiri2005], §1 eq. (1)
on p. 3 and §3.1 on p. 13; see also [Hadamard1893], Part III §§34–38), reusing `riemannXi`,
`analyticOnNhd_riemannZeta_strip`, `divisorZeroIndex_zeta_mem_strip`,
`divisorZeroIndex_zeta_eq_zero`, and `logDeriv_riemannXi_eq_tsum` from
`CslibFrontier/Foundations/NumberTheory/CompletedXi.lean` and
`CslibFrontier/Foundations/NumberTheory/RiemannZetaHadamard.lean`.

## Main results

* `Cslib.ForMathlib.NumberTheory.re_completedRiemannZeta₀_zero_eq_tsum`: unconditional identity
  `(completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re` over nontrivial zeros of `ζ` (equivalent to
  Kadiri's `Re B = -∑ Re(1 / ρ)` on §3.1 p. 13, since `B = -completedRiemannZeta₀ 0`).
* `Cslib.ForMathlib.NumberTheory.logDeriv_riemannZeta_eq_tsum`: Hadamard logarithmic-derivative
  series for `riemannZeta` away from `s = 1` and zeros of `riemannZeta`.
* `Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_eq_kadiri` and
  `Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re`: Kadiri
  (2005) §1 eq. (1) expressing `Re(-ζ'(s)/ζ(s))` without `B`, together with nonnegativity
  `tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re` for `1 ≤ s.re` (extending [Kadiri2005], §1
  p. 3's `s.re > 1` positivity remark to `s.re = 1`) and its upper-bound consequence for
  `1 < s.re` (obtained from eq. (1) and the §1 p. 3 positivity remark).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
* [H. Kadiri, *Une région explicite sans zéros pour la fonction ζ de Riemann*, Acta Arith.
  117(4) (2005), 303–339; arXiv:math/0401238v1][Kadiri2005]
-/

public section

open scoped Complex Real
open Complex Filter Topology Cslib.ForMathlib.Complex

namespace Cslib.ForMathlib.NumberTheory

/-! ## Real-part identities for reciprocal zero shifts -/

/-- Exact formula for `Re (1 / (s - α))`. -/
theorem re_inv_sub_eq (s α : ℂ) :
    (1 / (s - α)).re = (s.re - α.re) / ((s.re - α.re) ^ 2 + (s.im - α.im) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]

/-- `0 ≤ Re (1 / (s - α))` whenever `α.re ≤ s.re` and `s ≠ α`. -/
theorem re_inv_sub_nonneg_of_re_le {s α : ℂ} (hre : α.re ≤ s.re) (hne : s ≠ α) :
    0 ≤ (1 / (s - α)).re := by
  have hns : 0 < (s.re - α.re) ^ 2 + (s.im - α.im) ^ 2 := by
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq] using
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [re_inv_sub_eq]
  exact div_nonneg (sub_nonneg.mpr hre) hns.le

/-! ## Unconditional Hadamard log-derivative of `ζ` and `Re B` cancellation -/

private lemma div_two_add_one_ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    w / 2 + 1 ≠ -(m : ℂ) := fun hm => by
  have hre : w.re / 2 + 1 = -(m : ℝ) := by
    simpa [Complex.add_re, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat] using
      congrArg Complex.re hm
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma div_two_add_one_ne_neg_nat_of_riemannZeta_ne_zero {s : ℂ}
    (hz : riemannZeta s ≠ 0) (m : ℕ) : s / 2 + 1 ≠ -(m : ℂ) := fun hm => by
  have hs : s = -2 * ((m : ℂ) + 1) := by linear_combination 2 * hm
  exact hz (hs ▸ riemannZeta_neg_two_mul_nat_add_one m)

private lemma riemannXi_eq_gamma_mul_riemannZeta {w : ℂ} (hw1 : w ≠ 1)
    (hm : ∀ m : ℕ, w / 2 + 1 ≠ -(m : ℂ)) :
    riemannXi w =
      (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1) * (w - 1) * riemannZeta w := by
  rw [riemannXi_def, riemannZeta_eq_mul_completedRiemannZeta₀]
  set A : ℂ := (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)
  have hpi : (Real.pi : ℂ) ^ (-w / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hA : A ≠ 0 := mul_ne_zero hpi (Complex.Gamma_ne_zero hm)
  have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [show 2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1) = 2 * A by dsimp [A]; ring]
  calc (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2
      = (w - 1) * (w * completedRiemannZeta₀ w - 1 - w / (1 - w)) / 2 := by
        field_simp [hw1']; ring
    _ = A * (w - 1) * ((w * completedRiemannZeta₀ w - 1 - w / (1 - w)) / (2 * A)) := by
        field_simp [hA]

private lemma riemannXi_ne_zero_of_not_mem_strip {z : ℂ} (hz : ¬ (0 < z.re ∧ z.re < 1)) :
    riemannXi z ≠ 0 := by
  have hge1 : ∀ w : ℂ, 1 ≤ w.re → riemannXi w ≠ 0 := fun w hw => by
    rcases eq_or_ne w 1 with rfl | hw1
    · have h1 : riemannXi 1 = 1 / 2 := by simpa using riemannXi_one_sub 0
      rw [h1]; norm_num
    · have hm := div_two_add_one_ne_neg_nat_of_re_pos (by linarith : 0 < w.re)
      rw [riemannXi_eq_gamma_mul_riemannZeta hw1 hm]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero hm))
        (sub_ne_zero.mpr hw1)) (riemannZeta_ne_zero_of_one_le_re hw)
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rcases not_and_or.mp hz with hle0 | hge1'
  · rw [← riemannXi_one_sub z]
    exact hge1 (1 - z) (by rw [Complex.sub_re, Complex.one_re]; linarith [not_lt.mp hle0])
  · exact hge1 z (not_lt.mp hge1')

private lemma divisor_riemannXi_eq_divisor_riemannZeta (z : ℂ) :
    MeromorphicOn.divisor riemannXi Set.univ z =
      MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmero_xi : MeromorphicOn riemannXi Set.univ :=
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_riemannXi).meromorphicOn
  by_cases hzU : z ∈ U
  · have hm : ∀ w ∈ U, ∀ m : ℕ, w / 2 + 1 ≠ -(m : ℂ) :=
      fun w hw => div_two_add_one_ne_neg_nat_of_re_pos hw.1
    have hw1 : ∀ w ∈ U, w ≠ (1 : ℂ) := fun w hw h => by
      rw [h] at hw; exact absurd hw.2 (by norm_num)
    have hana_zeta : AnalyticOnNhd ℂ riemannZeta U := analyticOnNhd_riemannZeta_strip
    let g : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1) * (w - 1)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hg_ana : AnalyticAt ℂ g z :=
      (DifferentiableOn.analyticOnNhd (fun w hw =>
        (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)).mul
          ((Complex.differentiableAt_Gamma _ (hm w hw)).comp w
            ((differentiableAt_id.div_const 2).add_const 1))).mul
          (differentiableAt_id.sub_const 1) |>.differentiableWithinAt) hU) z hzU
    have hgz : g z ≠ 0 := mul_ne_zero (mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (Complex.Gamma_ne_zero (hm z hzU)))
      (sub_ne_zero.mpr (hw1 z hzU))
    have heq : riemannXi =ᶠ[𝓝 z] g * riemannZeta :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun w hw => by
        simpa [g, Pi.mul_apply] using riemannXi_eq_gamma_mul_riemannZeta (hw1 w hw) (hm w hw)⟩
    rw [MeromorphicOn.divisor_apply hmero_xi (Set.mem_univ z),
      MeromorphicOn.divisor_apply hana_zeta.meromorphicOn hzU,
      meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul_of_ne_zero hg_ana hgz]
  · have hzero_zeta : MeromorphicOn.divisor riemannZeta U z = 0 := by
      by_contra hne
      exact hzU ((MeromorphicOn.divisor riemannZeta U).supportWithinDomain hne)
    rw [MeromorphicOn.divisor_apply hmero_xi (Set.mem_univ z), hzero_zeta,
      (differentiable_riemannXi.analyticAt z).meromorphicOrderAt_eq,
      (differentiable_riemannXi.analyticAt z).analyticOrderAt_eq_zero.mpr
        (riemannXi_ne_zero_of_not_mem_strip hzU)]
    rfl

private noncomputable def divisorZeroEquiv :
    DivisorZeroIndex₀ riemannXi Set.univ ≃
      DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} where
  toFun p :=
    { val := p.val
      ne_zero := p.ne_zero
      idx := p.idx
      idx_lt := by simpa only [← divisor_riemannXi_eq_divisor_riemannZeta p.val] using p.idx_lt }
  invFun p :=
    { val := p.val
      ne_zero := p.ne_zero
      idx := p.idx
      idx_lt := by simpa only [divisor_riemannXi_eq_divisor_riemannZeta p.val] using p.idx_lt }
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- The reciprocal squares of nontrivial Riemann zeta zeros (counted with multiplicity) are
summable. -/
theorem summable_inv_sq_riemannZeta_zeros :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      ‖p.val‖⁻¹ ^ (2 : ℕ)) :=
  (divisorZeroEquiv.symm.summable_iff (f := fun p : DivisorZeroIndex₀ riemannXi Set.univ =>
    ‖p.val‖⁻¹ ^ (2 : ℕ))).mpr summable_riemannXi_divisorZeroIndex₀_norm_inv_sq

private lemma riemannXi_logDeriv_one : logDeriv riemannXi 1 = completedRiemannZeta₀ 0 := by
  have hcomp : riemannXi = riemannXi ∘ (fun w : ℂ => 1 - w) :=
    funext fun w => (riemannXi_one_sub w).symm
  have hd_sub : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have hlog0 : logDeriv riemannXi 0 = -logDeriv riemannXi 1 := by
    conv_lhs => rw [hcomp]
    rw [logDeriv_comp differentiable_riemannXi.differentiableAt hd_sub.differentiableAt,
      hd_sub.deriv, sub_zero, mul_neg_one]
  rw [logDeriv_riemannXi_zero] at hlog0
  exact neg_inj.mp hlog0.symm

private lemma divisor_riemannXi_one_sub (z : ℂ) :
    MeromorphicOn.divisor riemannXi Set.univ (1 - z) =
      MeromorphicOn.divisor riemannXi Set.univ z := by
  have hana : AnalyticOnNhd ℂ riemannXi Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_riemannXi
  rw [divisor_eq_analyticOrderNatAt hana (Set.mem_univ (1 - z)),
    divisor_eq_analyticOrderNatAt hana (Set.mem_univ z)]
  have hg' : deriv (fun w : ℂ => 1 - w) z ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    rw [hd.deriv]; norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) (by fun_prop) hg'
  rw [show (riemannXi ∘ fun w : ℂ => 1 - w) = riemannXi from funext riemannXi_one_sub] at hcomp
  simp only [analyticOrderNatAt, hcomp]

private noncomputable def oneSubDivisorEquiv :
    Equiv.Perm (DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :=
  let f : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} →
      DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} := fun p =>
    { val := 1 - p.val
      ne_zero := ne_of_apply_ne Complex.re (by
        rw [Complex.sub_re, Complex.one_re, Complex.zero_re]
        linarith [(divisorZeroIndex_zeta_mem_strip p).2])
      idx := p.idx
      idx_lt := by
        rw [← divisor_riemannXi_eq_divisor_riemannZeta (1 - p.val), divisor_riemannXi_one_sub,
          divisor_riemannXi_eq_divisor_riemannZeta p.val]
        exact p.idx_lt }
  Function.Involutive.toPerm f fun p => DivisorZeroIndex₀.ext (sub_sub_cancel 1 p.val) rfl

/-- Real parts `(1 / p.val).re` are absolutely summable over nontrivial Riemann zeta zeros. -/
theorem summable_re_inv_riemannZeta_zeros :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / p.val).re) := by
  refine summable_inv_sq_riemannZeta_zeros.of_norm_bounded fun p => ?_
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hre_eq : (1 / p.val).re = p.val.re / ‖p.val‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [Real.norm_of_nonneg (by rw [hre_eq]; exact div_nonneg hmem.1.le (sq_nonneg _)), hre_eq]
  simpa [one_div, inv_pow] using div_le_div_of_nonneg_right hmem.2.le (sq_nonneg ‖p.val‖)

/-- Real parts `(1 / (s - p.val)).re` are summable over nontrivial Riemann zeta zeros for any
`s : ℂ`. -/
theorem summable_re_inv_sub_riemannZeta_zeros (s : ℂ) :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / (s - p.val)).re) := by
  refine (summable_inv_sq_riemannZeta_zeros.mul_left (4 * (‖s‖ + 1))).of_norm_bounded_eventually ?_
  have hlim : Filter.Tendsto
      (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} => ‖p.val‖)
      Filter.cofinite Filter.atTop :=
    tendsto_norm_cofinite_of_summable_inv_pow summable_inv_sq_riemannZeta_zeros (fun p => p.ne_zero)
  filter_upwards [(Filter.tendsto_atTop.1 hlim) (max 1 (2 * ‖s‖))] with p hp
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hp1 : 1 ≤ ‖p.val‖ := le_trans (le_max_left _ _) hp
  have hps : 2 * ‖s‖ ≤ ‖p.val‖ := le_trans (le_max_right _ _) hp
  have hsub : ‖p.val‖ / 2 ≤ ‖s - p.val‖ := by
    have htri := norm_sub_norm_le p.val s
    rw [norm_sub_rev] at htri
    linarith
  have hre_bd : |s.re - p.val.re| ≤ ‖s‖ + 1 := by
    have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    have h2 : |p.val.re| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩
    exact (abs_sub s.re p.val.re).trans (add_le_add h1 h2)
  have hnorm_re : ‖(1 / (s - p.val)).re‖ = |s.re - p.val.re| / ‖s - p.val‖ ^ 2 := by
    rw [re_inv_sub_eq, ← show Complex.normSq (s - p.val) =
        (s.re - p.val.re) ^ 2 + (s.im - p.val.im) ^ 2 from by
          rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq],
      Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖s - p.val‖)]
  have hden : ‖p.val‖ ^ 2 / 4 ≤ ‖s - p.val‖ ^ 2 := by
    have h0 : 0 ≤ ‖p.val‖ / 2 := by positivity
    nlinarith
  have hdiv : (‖s‖ + 1) / ‖s - p.val‖ ^ 2 ≤ 4 * (‖s‖ + 1) * ‖p.val‖⁻¹ ^ 2 := by
    calc (‖s‖ + 1) / ‖s - p.val‖ ^ 2
        ≤ (‖s‖ + 1) / (‖p.val‖ ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * (‖s‖ + 1) * ‖p.val‖⁻¹ ^ 2 := by
          rw [inv_pow]; field_simp [(by linarith : 0 < ‖p.val‖).ne']
  exact hnorm_re.symm ▸ ((div_le_div_of_nonneg_right hre_bd (sq_nonneg _)).trans hdiv)

/-- Unconditional Kadiri constant-cancellation identity ([Kadiri2005], §3.1 p. 13:
`Re B = -∑_ρ Re(1 / ρ)`), formulated here as `(completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re`
since Hadamard's constant `B` equals `-completedRiemannZeta₀ 0`. -/
theorem re_completedRiemannZeta₀_zero_eq_tsum :
    (completedRiemannZeta₀ 0).re =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
  have hxi1 : riemannXi 1 ≠ 0 := by
    have h1 : riemannXi 1 = 1 / 2 := by simpa using riemannXi_one_sub 0
    rw [h1]; norm_num
  have htsum1 := logDeriv_riemannXi_eq_tsum hxi1
  rw [riemannXi_logDeriv_one, ← divisorZeroEquiv.symm.tsum_eq] at htsum1
  simp only [divisorZeroEquiv, Equiv.coe_fn_symm_mk] at htsum1
  have hsum_pair : Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      1 / (1 - p.val) + 1 / p.val) := by
    have hne : ∀ p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 : ℂ) ≠ p.val := fun p h => by
      have hmem := divisorZeroIndex_zeta_mem_strip p
      rw [← h] at hmem; norm_num at hmem
    simpa using summable_logDerivTerms_divisorZeroIndex₀ summable_inv_sq_riemannZeta_zeros hne
  have h2eq : 2 * completedRiemannZeta₀ 0 =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val) := by
    linear_combination htsum1
  have hre : 2 * (completedRiemannZeta₀ 0).re =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val).re := by
    have h1 := congrArg Complex.re h2eq
    rw [show (2 * completedRiemannZeta₀ 0).re = 2 * (completedRiemannZeta₀ 0).re by
        rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero],
      Complex.re_tsum hsum_pair] at h1
    exact h1
  have heq_sym :
      (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / (1 - p.val)).re) =
        ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re :=
    oneSubDivisorEquiv.tsum_eq (fun p => (1 / p.val).re)
  have hsplit :
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val).re =
      2 * ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
    simp only [Complex.add_re]
    rw [(summable_re_inv_sub_riemannZeta_zeros 1).tsum_add summable_re_inv_riemannZeta_zeros,
      heq_sym, two_mul]
  linarith

/-- Unconditional Hadamard logarithmic-derivative expansion of `riemannZeta` away from `s = 1`
and zeros of `riemannZeta` (the hypothesis `riemannZeta s ≠ 0` excludes the trivial zeros
`-2 * (m + 1)` and thus all poles of `Γ(s / 2 + 1)`). -/
theorem logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      (1 / 2 : ℂ) * Real.log Real.pi - (1 / 2 : ℂ) * Complex.digamma (s / 2 + 1) -
        1 / (s - 1) - completedRiemannZeta₀ 0 +
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (s - p.val) + 1 / p.val) := by
  have hm := div_two_add_one_ne_neg_nat_of_riemannZeta_ne_zero hz
  have hpi₀ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi₀)
  have hgam : Complex.Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero hm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hxi_ne : riemannXi s ≠ 0 := by
    rw [riemannXi_eq_gamma_mul_riemannZeta hs1 hm]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hgam) hs1') hz
  have hxi_tsum := logDeriv_riemannXi_eq_tsum hxi_ne
  rw [← divisorZeroEquiv.symm.tsum_eq] at hxi_tsum
  simp only [divisorZeroEquiv, Equiv.coe_fn_symm_mk] at hxi_tsum
  let A : ℂ → ℂ := fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1) * (z - 1)
  have heq : riemannXi =ᶠ[𝓝 s] fun z => A z * riemannZeta z := by
    have hnhds : {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} ∈ 𝓝 s :=
      Filter.inter_mem (isOpen_compl_singleton.mem_nhds hs1)
        ((differentiableAt_riemannZeta hs1).continuousAt.eventually_ne hz)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hnhds, fun z hz' => ?_⟩
    exact riemannXi_eq_gamma_mul_riemannZeta hz'.1
      (div_two_add_one_ne_neg_nat_of_riemannZeta_ne_zero hz'.2)
  have hd_pi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi₀)
  have hd_gam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2 + 1)) s :=
    (Complex.differentiableAt_Gamma _ hm).comp s ((differentiableAt_id.div_const 2).add_const 1)
  have hd_sub : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
    (hasDerivAt_id s).sub_const 1 |>.differentiableAt
  have hld_pi : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * Real.log Real.pi := by
    have hp : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using (hasDerivAt_id s).neg.div_const 2
    rw [logDeriv_apply, (hp.const_cpow (Or.inl hpi₀)).deriv, Complex.ofReal_log Real.pi_pos.le]
    field_simp [hpi]
  have hld_gam : logDeriv (fun z : ℂ => Complex.Gamma (z / 2 + 1)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2 + 1) :=
    (by simpa using ((hasDerivAt_id s).div_const 2).add_const 1 :
      HasDerivAt (fun z : ℂ => z / 2 + 1) (1 / 2) s).logDeriv_Gamma hm
  have hld_sub : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    have hd : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    rw [logDeriv_apply, hd.deriv]
  have hld_A : logDeriv A s =
      -(1 / 2 : ℂ) * Real.log Real.pi + (1 / 2 : ℂ) * Complex.digamma (s / 2 + 1) +
        1 / (s - 1) := by
    have h1 := logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) *
        Complex.Gamma (z / 2 + 1)) (g := fun z : ℂ => z - 1) s
      (mul_ne_zero hpi hgam) hs1' (hd_pi.mul hd_gam) hd_sub
    have h2 := logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2 + 1)) s hpi hgam hd_pi hd_gam
    change logDeriv (fun z => ((Real.pi : ℂ) ^ (-z / 2) *
      Complex.Gamma (z / 2 + 1)) * (z - 1)) s = _
    rw [h1, h2, hld_pi, hld_gam, hld_sub]
  have hld_xi : logDeriv riemannXi s = logDeriv A s + logDeriv riemannZeta s := by
    rw [(logDeriv_congr_nhds heq).eq_of_nhds]
    exact logDeriv_fun_mul s (mul_ne_zero (mul_ne_zero hpi hgam) hs1') hz
      ((hd_pi.mul hd_gam).mul hd_sub) (differentiableAt_riemannZeta hs1)
  rw [hld_xi, hld_A] at hxi_tsum
  linear_combination hxi_tsum

/-- [Kadiri2005], §1 eq. (1) on p. 3 and §3.1 p. 13: unconditional real-part Hadamard expansion of
`-ζ'(s)/ζ(s)` with constant-term cancellation `Re B = -∑_ρ Re(1 / ρ)`. -/
theorem neg_re_logDeriv_riemannZeta_eq_kadiri {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s).re =
      -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (s / 2 + 1)).re +
        (1 / (s - 1)).re -
        ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
          (1 / (s - p.val)).re := by
  have hne : ∀ p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, s ≠ p.val :=
    fun p h => hz (h ▸ divisorZeroIndex_zeta_eq_zero p)
  have hsum_terms :
      Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
        1 / (s - p.val) + 1 / p.val) := by
    simpa using summable_logDerivTerms_divisorZeroIndex₀ summable_inv_sq_riemannZeta_zeros hne
  have hre_tsum :
      (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
          (1 / (s - p.val) + 1 / p.val)).re =
        (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
            (1 / (s - p.val)).re) +
          ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
    rw [Complex.re_tsum hsum_terms]
    simp only [Complex.add_re]
    exact (summable_re_inv_sub_riemannZeta_zeros s).tsum_add summable_re_inv_riemannZeta_zeros
  have hhalf_mul : ∀ x : ℂ, ((1 / 2 : ℂ) * x).re = (1 / 2 : ℝ) * x.re := fun x => by
    rw [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im, zero_div, zero_mul, sub_zero]
  have hre_eq := congrArg Complex.re (logDeriv_riemannZeta_eq_tsum hs1 hz)
  simp only [Complex.add_re, Complex.sub_re] at hre_eq
  rw [hhalf_mul, Complex.ofReal_re, hhalf_mul, hre_tsum,
    re_completedRiemannZeta₀_zero_eq_tsum] at hre_eq
  rw [Complex.neg_re, hre_eq]
  ring

/-- Nonnegativity of `∑' ρ, Re(1 / (s - ρ))` for `1 ≤ s.re` (extending [Kadiri2005], §1 p. 3,
which states positivity for `s.re > 1`, to the line `s.re = 1`, since every strip zero satisfies
`p.val.re < 1`). -/
theorem tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    0 ≤ ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
      (1 / (s - p.val)).re := by
  refine tsum_nonneg fun p => ?_
  have hmem := divisorZeroIndex_zeta_mem_strip p
  exact re_inv_sub_nonneg_of_re_le (by linarith [hmem.2])
    (ne_of_apply_ne Complex.re (by linarith [hmem.2]))

/-- Specialization of `neg_re_logDeriv_riemannZeta_eq_kadiri` to `1 < s.re`, obtained as a
consequence of [Kadiri2005], §1 eq. (1) and the §1 p. 3 positivity remark for
`∑_ρ Re(1 / (s - ρ))` (not a displayed formula on p. 3):
`Re(-ζ'(s)/ζ(s)) ≤ -(1/2) log π + (1/2) Re ψ(s/2 + 1) + Re(1/(s - 1))`. -/
theorem neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (-logDeriv riemannZeta s).re ≤
      -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (s / 2 + 1)).re +
        (1 / (s - 1)).re := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have heq := neg_re_logDeriv_riemannZeta_eq_kadiri hs1 hz
  linarith [tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re hs.le]

end Cslib.ForMathlib.NumberTheory

end
