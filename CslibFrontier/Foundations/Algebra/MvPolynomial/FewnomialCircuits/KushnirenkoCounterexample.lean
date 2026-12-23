/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.GaleCircuits
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Set.Card

import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.BivariateTrinomials
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dickenstein–Rojas–Rusek–Shih System and Kushnirenko Counterexamples

This module proves that the explicit degree-`6` bivariate trinomial system `drrsTrinomialSys`
attains **exactly `5`** Jacobian-nondegenerate strictly positive common zeros (refuting
Kushnirenko's bound `(3 - 1)^2 = 4` in dimension `2`), and lifts this system via decoupled block
sums to `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n` nondegenerate positive zeros in every dimension `n ≥ 2`.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.drrsTrinomialSys`: the explicit degree-`6` bivariate trinomial
  system `X₀^6 + (44/31) X₁^3 - X₁`, `X₁^6 + (44/31) X₀^3 - X₀`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five`: each polynomial in
  `drrsTrinomialSys` has support cardinality `≤ 3`, and the system has exactly `5`
  Jacobian-nondegenerate strictly positive zeros.
* `Cslib.ForMathlib.MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq`: for every `n ≥ 2`,
  there exist `n` trinomials in `MvPolynomial (Fin n) ℝ` with `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n`
  nondegenerate strictly positive common zeros.

## Implementation notes

The five isolated positive zeros of `drrsTrinomialSys` are certified by rational-box IVT and
Jacobian-sign witnesses bundled into `DRRSRealBox` and its cleared-denominator integer certificate
`DRRSNatBox`, keeping all five box verifications kernel-decidable via a single `by decide` each.

Higher-dimensional counterexamples are built by strong induction on `n` using decoupled block sums
`mvPolyBlockSum` of `drrsTrinomialSys` (for `n = 2`) and `quadTrinomialSys` (for the odd-dimension
`n = 3` base), whose Jacobian determinant factors via `Matrix.det_fromBlocks_zero₂₁`.

## References

* B. Haas, *Beiträge Algebra Geom.* 2002 [exact locator not verified offline].
* A. Dickenstein, J. M. Rojas, K. Rusek, and J. Shih, *Moscow Math. J.* 7(3):425-452, 2007
  (arXiv:math/0609485, Theorem 1.1, p. 4).
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-- The Dickenstein–Rojas–Rusek–Shih (*Moscow Math. J.* 2007, arXiv:math/0609485, Theorem 1.1,
p. 4) degree-`6` bivariate trinomial system `X₀^6 + (44/31) X₁^3 - X₁`,
`X₁^6 + (44/31) X₀^3 - X₀`. -/
@[expose] noncomputable def drrsTrinomialSys : Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => X 0 ^ 6 + C (44 / 31 : ℝ) * X 1 ^ 3 - X 1
  | 1 => X 1 ^ 6 + C (44 / 31 : ℝ) * X 0 ^ 3 - X 0

/-! ### Support cardinality and DRRS Jacobian identities -/

section SupportAndEval

private lemma support_card_X_pow_le_one {σ : Type*} (r : σ) (k : ℕ) :
    (X r ^ k : MvPolynomial σ ℝ).support.card ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact card_support_monomial_le_one _ _

private lemma support_card_C_mul_X_pow_le_one {σ : Type*} (c : ℝ) (r : σ) (k : ℕ) :
    (C c * X r ^ k : MvPolynomial σ ℝ).support.card ≤ 1 := by
  rw [C_mul_X_pow_eq_monomial]
  exact card_support_monomial_le_one _ _

private lemma support_card_add_sub_le_three {σ : Type*}
    (p q r : MvPolynomial σ ℝ) (hp : p.support.card ≤ 1) (hq : q.support.card ≤ 1)
    (hr : r.support.card ≤ 1) :
    (p + q - r).support.card ≤ 3 := by
  classical
  have hadd : (p + q).support ⊆ p.support ∪ q.support := support_add
  have hsub : (p + q - r).support ⊆ (p + q).support ∪ r.support := support_sub σ (p + q) r
  finset_card

private lemma drrsTrinomialSys_support_card_le (i : Fin 2) :
    (drrsTrinomialSys i).support.card ≤ 3 := by
  fin_cases i <;>
    exact support_card_add_sub_le_three _ _ _
      (support_card_X_pow_le_one _ _)
      (support_card_C_mul_X_pow_le_one _ _ _)
      (card_support_X_le_one _)

private lemma eval_drrsTrinomialSys_zero (x : Fin 2 → ℝ) :
    eval x (drrsTrinomialSys 0) = (x 0) ^ 6 + 44 / 31 * (x 1) ^ 3 - x 1 := by
  simp [drrsTrinomialSys]

private lemma eval_drrsTrinomialSys_one (x : Fin 2 → ℝ) :
    eval x (drrsTrinomialSys 1) = (x 1) ^ 6 + 44 / 31 * (x 0) ^ 3 - x 0 := by
  simp [drrsTrinomialSys]

private lemma det_jacMap_drrs (x : Fin 2 → ℝ) :
    ((jacobianMatrix drrsTrinomialSys).map (eval x)).det =
      36 * (x 0) ^ 5 * (x 1) ^ 5 -
        (132 / 31 * (x 0) ^ 2 - 1) * (132 / 31 * (x 1) ^ 2 - 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.det_fin_two]
  simp only [Matrix.map_apply, jacobianMatrix, Matrix.of_apply, drrsTrinomialSys]
  simp [pderiv_X_of_ne h01, pderiv_X_of_ne h10]
  ring

end SupportAndEval

/-! ### Certified box isolation for the 5 positive DRRS zeros -/

section DRRSBoxIsolation

private noncomputable def drrsH (x : ℝ) : ℝ := x - 44 / 31 * x ^ 3

private noncomputable def drrsY (x : ℝ) : ℝ := (drrsH x) ^ (1 / 6 : ℝ)

private noncomputable def drrsPhi (x : ℝ) : ℝ :=
  x ^ 6 + 44 / 31 * (drrsY x) ^ 3 - drrsY x

private lemma sixthRoot_pow_six {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

private lemma drrsH_antitone_on {xl u v : ℝ} (hxl : 0 < xl) (hsq : 31 < 132 * xl ^ 2)
    (hu : xl ≤ u) (huv : u ≤ v) : drrsH v ≤ drrsH u := by
  have hdiff : drrsH u - drrsH v = (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) := by
    simp only [drrsH]
    ring
  have hu_pos : 0 < u := hxl.trans_le hu
  have hu2 : xl ^ 2 ≤ u ^ 2 := by nlinarith
  have huv_mul : xl ^ 2 ≤ u * v := by nlinarith
  have hv2 : xl ^ 2 ≤ v ^ 2 := by nlinarith
  have hfac : 0 < 44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1 := by linarith
  have hprod : 0 ≤ (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) :=
    mul_nonneg (sub_nonneg.mpr huv) hfac.le
  linarith

private lemma cubic_strictMono_of_sq {a u v : ℝ} (ha : 0 < a) (hsq : 31 < 132 * a ^ 2)
    (hu : a ≤ u) (huv : u < v) :
    44 / 31 * u ^ 3 - u < 44 / 31 * v ^ 3 - v := by
  have hdiff : (44 / 31 * v ^ 3 - v) - (44 / 31 * u ^ 3 - u) =
      (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) := by ring
  have hu_pos : 0 < u := ha.trans_le hu
  have hu2 : a ^ 2 ≤ u ^ 2 := by nlinarith
  have huv_mul : a ^ 2 ≤ u * v := by nlinarith
  have hv2 : a ^ 2 ≤ v ^ 2 := by nlinarith
  have hfac : 0 < 44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1 := by linarith
  have hprod : 0 < (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) :=
    mul_pos (sub_pos.mpr huv) hfac
  linarith

private lemma lt_sixthRoot_of_pow_lt {a t : ℝ} (ht : 0 < t)
    (h : a ^ 6 < t) : a < t ^ (1 / 6 : ℝ) := by
  have hy_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht _
  have hy6 : (t ^ (1 / 6 : ℝ)) ^ 6 = t := sixthRoot_pow_six ht.le
  by_contra! hle
  have hpow : (t ^ (1 / 6 : ℝ)) ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ hy_pos.le hle 6
  linarith

private lemma sixthRoot_lt_of_lt_pow {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (h : t < b ^ 6) : t ^ (1 / 6 : ℝ) < b := by
  have hy_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht _
  have hy6 : (t ^ (1 / 6 : ℝ)) ^ 6 = t := sixthRoot_pow_six ht.le
  by_contra! hle
  have hpow : b ^ 6 ≤ (t ^ (1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ hb.le hle 6
  linarith

private lemma continuous_drrsPhi : Continuous drrsPhi := by
  have hh : Continuous drrsH := by
    unfold drrsH
    fun_prop
  have hy : Continuous drrsY := by
    unfold drrsY
    exact hh.rpow_const fun _ => Or.inr (by norm_num)
  unfold drrsPhi
  exact ((continuous_id.pow 6).add (continuous_const.mul (hy.pow 3))).sub hy

/-- Real-valued IVT and Jacobian-sign isolation box for a zero of `drrsTrinomialSys` with
`x 0 ∈ [xl, xr]` and `x 1 ∈ [ar, bl]`. -/
private structure DRRSRealBox (xl xr al bl ar br : ℝ) : Prop where
  xl_pos : 0 < xl
  xl_lt_xr : xl < xr
  xl_sq : 31 < 132 * xl ^ 2
  al_pos : 0 < al
  bl_pos : 0 < bl
  ar_pos : 0 < ar
  br_pos : 0 < br
  al_sq : 31 < 132 * al ^ 2
  ar_sq : 31 < 132 * ar ^ 2
  al_lo : al ^ 6 < xl - 44 / 31 * xl ^ 3
  bl_hi : xl - 44 / 31 * xl ^ 3 < bl ^ 6
  ar_lo : ar ^ 6 < xr - 44 / 31 * xr ^ 3
  br_hi : xr - 44 / 31 * xr ^ 3 < br ^ 6
  phi_sign :
    (xl ^ 6 + 44 / 31 * bl ^ 3 - bl < 0 ∧ 0 < xr ^ 6 + 44 / 31 * ar ^ 3 - ar) ∨
      (0 < xl ^ 6 + 44 / 31 * al ^ 3 - al ∧ xr ^ 6 + 44 / 31 * br ^ 3 - br < 0)
  det_sign :
    0 < 36 * xl ^ 5 * ar ^ 5 - (132 / 31 * xr ^ 2 - 1) * (132 / 31 * bl ^ 2 - 1) ∨
      36 * xr ^ 5 * bl ^ 5 - (132 / 31 * xl ^ 2 - 1) * (132 / 31 * ar ^ 2 - 1) < 0

/-- Cleared-denominator natural-number certificate implying `DRRSRealBox` at `(· / d)`. -/
private structure DRRSNatBox (d xln xrn aln bln arn brn : ℕ) : Prop where
  d_pos : 0 < d
  xln_pos : 0 < xln
  xln_lt_xrn : xln < xrn
  xln_sq : 31 * d ^ 2 < 132 * xln ^ 2
  aln_pos : 0 < aln
  bln_pos : 0 < bln
  arn_pos : 0 < arn
  brn_pos : 0 < brn
  aln_sq : 31 * d ^ 2 < 132 * aln ^ 2
  arn_sq : 31 * d ^ 2 < 132 * arn ^ 2
  aln_lo : 31 * aln ^ 6 + 44 * xln ^ 3 * d ^ 3 < 31 * xln * d ^ 5
  bln_hi : 31 * xln * d ^ 5 < 31 * bln ^ 6 + 44 * xln ^ 3 * d ^ 3
  arn_lo : 31 * arn ^ 6 + 44 * xrn ^ 3 * d ^ 3 < 31 * xrn * d ^ 5
  brn_hi : 31 * xrn * d ^ 5 < 31 * brn ^ 6 + 44 * xrn ^ 3 * d ^ 3
  phi_sign :
    (31 * xln ^ 6 + 44 * bln ^ 3 * d ^ 3 < 31 * bln * d ^ 5 ∧
        31 * arn * d ^ 5 < 31 * xrn ^ 6 + 44 * arn ^ 3 * d ^ 3) ∨
      (31 * aln * d ^ 5 < 31 * xln ^ 6 + 44 * aln ^ 3 * d ^ 3 ∧
        31 * xrn ^ 6 + 44 * brn ^ 3 * d ^ 3 < 31 * brn * d ^ 5)
  det_sign :
    (132 * xrn ^ 2 * (132 * bln ^ 2) + 961 * d ^ 4) * d ^ 6 <
        34596 * xln ^ 5 * arn ^ 5 + 4092 * (xrn ^ 2 + bln ^ 2) * d ^ 8 ∨
      34596 * xrn ^ 5 * bln ^ 5 + 4092 * (xln ^ 2 + arn ^ 2) * d ^ 8 <
        (132 * xln ^ 2 * (132 * arn ^ 2) + 961 * d ^ 4) * d ^ 6

private instance instDecidableDRRSNatBox (d xln xrn aln bln arn brn : ℕ) :
    Decidable (DRRSNatBox d xln xrn aln bln arn brn) :=
  decidable_of_iff
    (0 < d ∧ 0 < xln ∧ xln < xrn ∧ 31 * d ^ 2 < 132 * xln ^ 2 ∧
      0 < aln ∧ 0 < bln ∧ 0 < arn ∧ 0 < brn ∧
      31 * d ^ 2 < 132 * aln ^ 2 ∧ 31 * d ^ 2 < 132 * arn ^ 2 ∧
      31 * aln ^ 6 + 44 * xln ^ 3 * d ^ 3 < 31 * xln * d ^ 5 ∧
      31 * xln * d ^ 5 < 31 * bln ^ 6 + 44 * xln ^ 3 * d ^ 3 ∧
      31 * arn ^ 6 + 44 * xrn ^ 3 * d ^ 3 < 31 * xrn * d ^ 5 ∧
      31 * xrn * d ^ 5 < 31 * brn ^ 6 + 44 * xrn ^ 3 * d ^ 3 ∧
      ((31 * xln ^ 6 + 44 * bln ^ 3 * d ^ 3 < 31 * bln * d ^ 5 ∧
          31 * arn * d ^ 5 < 31 * xrn ^ 6 + 44 * arn ^ 3 * d ^ 3) ∨
        (31 * aln * d ^ 5 < 31 * xln ^ 6 + 44 * aln ^ 3 * d ^ 3 ∧
          31 * xrn ^ 6 + 44 * brn ^ 3 * d ^ 3 < 31 * brn * d ^ 5)) ∧
      ((132 * xrn ^ 2 * (132 * bln ^ 2) + 961 * d ^ 4) * d ^ 6 <
          34596 * xln ^ 5 * arn ^ 5 + 4092 * (xrn ^ 2 + bln ^ 2) * d ^ 8 ∨
        34596 * xrn ^ 5 * bln ^ 5 + 4092 * (xln ^ 2 + arn ^ 2) * d ^ 8 <
          (132 * xln ^ 2 * (132 * arn ^ 2) + 961 * d ^ 4) * d ^ 6))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩⟩

private lemma exists_nondeg_drrs_zero_in_box {xl xr al bl ar br : ℝ}
    (hb : DRRSRealBox xl xr al bl ar br) :
    ∃ x : Fin 2 → ℝ, xl ≤ x 0 ∧ x 0 ≤ xr ∧ x ∈ mvPolyNondegPosZeros drrsTrinomialSys := by
  have hh_xr_pos : 0 < drrsH xr := by
    have : 0 < ar ^ 6 := pow_pos hb.ar_pos 6
    unfold drrsH
    linarith [hb.ar_lo]
  have hh_xl_pos : 0 < drrsH xl := by
    have : 0 < al ^ 6 := pow_pos hb.al_pos 6
    unfold drrsH
    linarith [hb.al_lo]
  have hyl_lo : al < drrsY xl := lt_sixthRoot_of_pow_lt hh_xl_pos hb.al_lo
  have hyl_hi : drrsY xl < bl := sixthRoot_lt_of_lt_pow hb.bl_pos hh_xl_pos hb.bl_hi
  have hyr_lo : ar < drrsY xr := lt_sixthRoot_of_pow_lt hh_xr_pos hb.ar_lo
  have hyr_hi : drrsY xr < br := sixthRoot_lt_of_lt_pow hb.br_pos hh_xr_pos hb.br_hi
  -- Phase 1: apply IVT to `drrsPhi` on `[xl, xr]`.
  have hz_ex : ∃ z ∈ Set.Icc xl xr, drrsPhi z = 0 := by
    rcases hb.phi_sign with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
    · have hphi_xl : drrsPhi xl < 0 := by
        have hq := cubic_strictMono_of_sq hb.al_pos hb.al_sq hyl_lo.le hyl_hi
        unfold drrsPhi
        linarith
      have hphi_xr : 0 < drrsPhi xr := by
        have hq := cubic_strictMono_of_sq hb.ar_pos hb.ar_sq le_rfl hyr_lo
        unfold drrsPhi
        linarith
      exact intermediate_value_Icc hb.xl_lt_xr.le continuous_drrsPhi.continuousOn
        ⟨hphi_xl.le, hphi_xr.le⟩
    · have hphi_xl : 0 < drrsPhi xl := by
        have hq := cubic_strictMono_of_sq hb.al_pos hb.al_sq le_rfl hyl_lo
        unfold drrsPhi
        linarith
      have hphi_xr : drrsPhi xr < 0 := by
        have hq := cubic_strictMono_of_sq hb.ar_pos hb.ar_sq hyr_lo.le hyr_hi
        unfold drrsPhi
        linarith
      exact intermediate_value_Icc' hb.xl_lt_xr.le continuous_drrsPhi.continuousOn
        ⟨hphi_xr.le, hphi_xl.le⟩
  -- Phase 2: bound `drrsY z ∈ (ar, bl)` by antitonicity of `drrsH` and certify nondegeneracy.
  rcases hz_ex with ⟨z, ⟨hzl, hzr⟩, hphiz⟩
  have hhz_lo : drrsH xr ≤ drrsH z := drrsH_antitone_on hb.xl_pos hb.xl_sq hzl hzr
  have hhz_hi : drrsH z ≤ drrsH xl := drrsH_antitone_on hb.xl_pos hb.xl_sq le_rfl hzl
  have hhz_pos : 0 < drrsH z := hh_xr_pos.trans_le hhz_lo
  have hyz_pos : 0 < drrsY z := Real.rpow_pos_of_pos hhz_pos _
  have hyz_lo : ar < drrsY z := lt_sixthRoot_of_pow_lt hhz_pos (hb.ar_lo.trans_le hhz_lo)
  have hyz_hi : drrsY z < bl := sixthRoot_lt_of_lt_pow hb.bl_pos hhz_pos (hhz_hi.trans_lt hb.bl_hi)
  let pt : Fin 2 → ℝ := ![z, drrsY z]
  have hpt0 : pt 0 = z := rfl
  have hpt1 : pt 1 = drrsY z := rfl
  refine ⟨pt, hzl, hzr, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hb.xl_pos.trans_le hzl, hyz_pos⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [eval_drrsTrinomialSys_zero, hpt0, hpt1]
      exact hphiz
    · rw [eval_drrsTrinomialSys_one, hpt0, hpt1]
      have hy6 : (drrsY z) ^ 6 = drrsH z := sixthRoot_pow_six hhz_pos.le
      rw [hy6]
      unfold drrsH
      ring
  · rw [det_jacMap_drrs, hpt0, hpt1]
    have hz_pos : 0 < z := hb.xl_pos.trans_le hzl
    have hz5_lo : xl ^ 5 ≤ z ^ 5 := pow_le_pow_left₀ hb.xl_pos.le hzl 5
    have hz5_hi : z ^ 5 ≤ xr ^ 5 := pow_le_pow_left₀ hz_pos.le hzr 5
    have hy5_lo : ar ^ 5 ≤ (drrsY z) ^ 5 := pow_le_pow_left₀ hb.ar_pos.le hyz_lo.le 5
    have hy5_hi : (drrsY z) ^ 5 ≤ bl ^ 5 := pow_le_pow_left₀ hyz_pos.le hyz_hi.le 5
    have hxy5_lo : xl ^ 5 * ar ^ 5 ≤ z ^ 5 * (drrsY z) ^ 5 :=
      mul_le_mul hz5_lo hy5_lo (pow_nonneg hb.ar_pos.le 5) (pow_nonneg hz_pos.le 5)
    have hxy5_hi : z ^ 5 * (drrsY z) ^ 5 ≤ xr ^ 5 * bl ^ 5 :=
      mul_le_mul hz5_hi hy5_hi (pow_nonneg hyz_pos.le 5) (pow_nonneg (hz_pos.trans_le hzr).le 5)
    have hz2_lo : xl ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hb.xl_pos.le hzl 2
    have hz2_hi : z ^ 2 ≤ xr ^ 2 := pow_le_pow_left₀ hz_pos.le hzr 2
    have hy2_lo : ar ^ 2 ≤ (drrsY z) ^ 2 := pow_le_pow_left₀ hb.ar_pos.le hyz_lo.le 2
    have hy2_hi : (drrsY z) ^ 2 ≤ bl ^ 2 := pow_le_pow_left₀ hyz_pos.le hyz_hi.le 2
    have hfx_pos : 0 < 132 / 31 * xl ^ 2 - 1 := by linarith [hb.xl_sq]
    have hfy_pos : 0 < 132 / 31 * ar ^ 2 - 1 := by linarith [hb.ar_sq]
    have hfx_lo : 132 / 31 * xl ^ 2 - 1 ≤ 132 / 31 * z ^ 2 - 1 := by linarith
    have hfx_hi : 132 / 31 * z ^ 2 - 1 ≤ 132 / 31 * xr ^ 2 - 1 := by linarith
    have hfy_lo : 132 / 31 * ar ^ 2 - 1 ≤ 132 / 31 * (drrsY z) ^ 2 - 1 := by linarith
    have hfy_hi : 132 / 31 * (drrsY z) ^ 2 - 1 ≤ 132 / 31 * bl ^ 2 - 1 := by linarith
    have hfxy_lo : (132 / 31 * xl ^ 2 - 1) * (132 / 31 * ar ^ 2 - 1) ≤
        (132 / 31 * z ^ 2 - 1) * (132 / 31 * (drrsY z) ^ 2 - 1) :=
      mul_le_mul hfx_lo hfy_lo hfy_pos.le (hfx_pos.trans_le hfx_lo).le
    have hfxy_hi : (132 / 31 * z ^ 2 - 1) * (132 / 31 * (drrsY z) ^ 2 - 1) ≤
        (132 / 31 * xr ^ 2 - 1) * (132 / 31 * bl ^ 2 - 1) :=
      mul_le_mul hfx_hi hfy_hi (hfy_pos.trans_le hfy_lo).le
        ((hfx_pos.trans_le hfx_lo).trans_le hfx_hi).le
    rcases hb.det_sign with hpos | hneg <;> linarith

private lemma exists_nondeg_drrs_zero_in_box_nat (d xln xrn aln bln arn brn : ℕ)
    (h : DRRSNatBox d xln xrn aln bln arn brn) :
    ∃ x : Fin 2 → ℝ, (xln : ℝ) / d ≤ x 0 ∧ x 0 ≤ (xrn : ℝ) / d ∧
      x ∈ mvPolyNondegPosZeros drrsTrinomialSys := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr h.d_pos
  have hsq : ∀ {a : ℕ}, 31 * d ^ 2 < 132 * a ^ 2 → (31 : ℝ) < 132 * ((a : ℝ) / d) ^ 2 := by
    intro a ha
    have haR : (31 : ℝ) * (d : ℝ) ^ 2 < 132 * (a : ℝ) ^ 2 := by exact_mod_cast ha
    rw [div_pow, mul_div_assoc', lt_div_iff₀ (pow_pos hdR 2)]
    linarith only [haR]
  have hphi_id : ∀ a b : ℝ,
      (a / d) ^ 6 + 44 / 31 * (b / d) ^ 3 - b / d =
        (31 * a ^ 6 + 44 * b ^ 3 * (d : ℝ) ^ 3 - 31 * b * (d : ℝ) ^ 5) / (31 * (d : ℝ) ^ 6) :=
    fun a b => by field_simp [hdR.ne']
  have hphi_lt : ∀ {a b : ℕ}, 31 * a ^ 6 + 44 * b ^ 3 * d ^ 3 < 31 * b * d ^ 5 →
      ((a : ℝ) / d) ^ 6 + 44 / 31 * ((b : ℝ) / d) ^ 3 - (b : ℝ) / d < 0 := fun {a b} hab => by
    rw [hphi_id]
    have hR : (31 : ℝ) * (a : ℝ) ^ 6 + 44 * (b : ℝ) ^ 3 * (d : ℝ) ^ 3 <
        31 * (b : ℝ) * (d : ℝ) ^ 5 := by exact_mod_cast hab
    exact div_neg_of_neg_of_pos (sub_neg.mpr hR) (by positivity)
  have hphi_gt : ∀ {a b : ℕ}, 31 * b * d ^ 5 < 31 * a ^ 6 + 44 * b ^ 3 * d ^ 3 →
      0 < ((a : ℝ) / d) ^ 6 + 44 / 31 * ((b : ℝ) / d) ^ 3 - (b : ℝ) / d := fun {a b} hab => by
    rw [hphi_id]
    have hR : (31 : ℝ) * (b : ℝ) * (d : ℝ) ^ 5 <
        31 * (a : ℝ) ^ 6 + 44 * (b : ℝ) ^ 3 * (d : ℝ) ^ 3 := by exact_mod_cast hab
    exact div_pos (sub_pos.mpr hR) (by positivity)
  have hpow6_lt : ∀ {a b : ℕ}, 31 * a ^ 6 + 44 * b ^ 3 * d ^ 3 < 31 * b * d ^ 5 →
      ((a : ℝ) / d) ^ 6 < (b : ℝ) / d - 44 / 31 * ((b : ℝ) / d) ^ 3 := fun hab => by
    linarith only [hphi_lt hab]
  have hpow6_gt : ∀ {a b : ℕ}, 31 * b * d ^ 5 < 31 * a ^ 6 + 44 * b ^ 3 * d ^ 3 →
      (b : ℝ) / d - 44 / 31 * ((b : ℝ) / d) ^ 3 < ((a : ℝ) / d) ^ 6 := fun hab => by
    linarith only [hphi_gt hab]
  have hdet_id : ∀ p q r s : ℝ,
      36 * (p / d) ^ 5 * (q / d) ^ 5 -
        (132 / 31 * (r / d) ^ 2 - 1) * (132 / 31 * (s / d) ^ 2 - 1) =
      (34596 * p ^ 5 * q ^ 5 + 4092 * (r ^ 2 + s ^ 2) * (d : ℝ) ^ 8 -
        (132 * r ^ 2 * (132 * s ^ 2) + 961 * (d : ℝ) ^ 4) * (d : ℝ) ^ 6) /
        (961 * (d : ℝ) ^ 10) := fun p q r s => by
    field_simp [hdR.ne']
    ring
  refine exists_nondeg_drrs_zero_in_box
    { xl_pos := div_pos (Nat.cast_pos.mpr h.xln_pos) hdR
      xl_lt_xr := div_lt_div_of_pos_right (Nat.cast_lt.mpr h.xln_lt_xrn) hdR
      xl_sq := hsq h.xln_sq
      al_pos := div_pos (Nat.cast_pos.mpr h.aln_pos) hdR
      bl_pos := div_pos (Nat.cast_pos.mpr h.bln_pos) hdR
      ar_pos := div_pos (Nat.cast_pos.mpr h.arn_pos) hdR
      br_pos := div_pos (Nat.cast_pos.mpr h.brn_pos) hdR
      al_sq := hsq h.aln_sq
      ar_sq := hsq h.arn_sq
      al_lo := hpow6_lt h.aln_lo
      bl_hi := hpow6_gt h.bln_hi
      ar_lo := hpow6_lt h.arn_lo
      br_hi := hpow6_gt h.brn_hi
      phi_sign := h.phi_sign.imp (fun ⟨a, b⟩ => ⟨hphi_lt a, hphi_gt b⟩)
        (fun ⟨a, b⟩ => ⟨hphi_gt a, hphi_lt b⟩)
      det_sign := h.det_sign.imp
        (fun hd1 => by
          rw [hdet_id]
          have hR : ((132 * (xrn : ℝ) ^ 2 * (132 * (bln : ℝ) ^ 2) + 961 * (d : ℝ) ^ 4) *
              (d : ℝ) ^ 6) < 34596 * (xln : ℝ) ^ 5 * (arn : ℝ) ^ 5 +
              4092 * ((xrn : ℝ) ^ 2 + (bln : ℝ) ^ 2) * (d : ℝ) ^ 8 := by exact_mod_cast hd1
          exact div_pos (sub_pos.mpr hR) (by positivity))
        (fun hd2 => by
          rw [hdet_id]
          have hR : 34596 * (xrn : ℝ) ^ 5 * (bln : ℝ) ^ 5 +
              4092 * ((xln : ℝ) ^ 2 + (arn : ℝ) ^ 2) * (d : ℝ) ^ 8 <
              (132 * (xln : ℝ) ^ 2 * (132 * (arn : ℝ) ^ 2) + 961 * (d : ℝ) ^ 4) *
                (d : ℝ) ^ 6 := by exact_mod_cast hd2
          exact div_neg_of_neg_of_pos (sub_neg.mpr hR) (by positivity)) }

/-- Each polynomial in `drrsTrinomialSys` has monomial support cardinality at most `3`, and the
system has **exactly `5`** strictly positive Jacobian-nondegenerate common zeros in `ℝ_{>0}^2`
(exceeding `(3 - 1) ^ 2 = 4`; after B. Haas, *Beiträge Algebra Geom.* 2002 (locator not verified),
and A. Dickenstein, J. M. Rojas, K. Rusek, and J. Shih, *Moscow Math. J.* 2007,
arXiv:math/0609485, Theorem 1.1, p. 4). -/
theorem drrsTrinomialSys_nondegPosZeros_eq_five :
    (∀ i : Fin 2, (drrsTrinomialSys i).support.card ≤ 3) ∧
      (mvPolyNondegPosZeros drrsTrinomialSys).Finite ∧
      (mvPolyNondegPosZeros drrsTrinomialSys).ncard = 5 := by
  refine ⟨drrsTrinomialSys_support_card_le, ?_⟩
  let Z := mvPolyNondegPosZeros drrsTrinomialSys
  -- Phase 1: obtain the upper bound `≤ 5` from `ncard_nondegPosZeros_bivariateTrinomials_le`.
  let cV : Fin 3 → ℝ := fun j => match j.val with | 0 => 1 | 1 => 44 / 31 | _ => -1
  let eSix : Fin 3 → ℝ := fun j => match j.val with | 0 => 6 | _ => 0
  let eCub : Fin 3 → ℝ := fun j => match j.val with | 0 => 0 | 1 => 3 | _ => 1
  have hub := ncard_nondegPosZeros_bivariateTrinomials_le cV eSix eCub cV eCub eSix
  have hZ_eq : Z = bivariateTrinomialNondegPosZeros cV eSix eCub cV eCub eSix := by
    ext x
    simp only [Z, mvPolyNondegPosZeros, bivariateTrinomialNondegPosZeros, Set.mem_ofPred_eq]
    simp only [bivariateTrinomialEval, bivariateTrinomialJacDet]
    simp only [Fin.forall_fin_two, eval_drrsTrinomialSys_zero, eval_drrsTrinomialSys_one,
      det_jacMap_drrs, Fin.sum_univ_three]
    dsimp only [cV, eSix, eCub, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_ofNat]
    refine ⟨fun ⟨⟨hx0, hx1⟩, ⟨he0, he1⟩, hdet⟩ => ⟨hx0, hx1, ?_, ?_, ?_⟩,
      fun ⟨hx0, hx1, he0, he1, hdet⟩ => ⟨⟨hx0, hx1⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · linarith
    · linarith
    · have hx0_ne : x 0 ≠ 0 := hx0.ne'
      have hx1_ne : x 1 ≠ 0 := hx1.ne'
      convert hdet using 1
      field_simp
      ring
    · linarith
    · linarith
    · have hx0_ne : x 0 ≠ 0 := hx0.ne'
      have hx1_ne : x 1 ≠ 0 := hx1.ne'
      convert hdet using 1
      field_simp
      ring
  have hZ_fin : Z.Finite := hZ_eq ▸ hub.1
  have hZ_le : Z.ncard ≤ 5 := hZ_eq ▸ hub.2
  -- Phase 2: exhibit 5 strictly ordered positive nondegenerate zeros via rational isolation boxes.
  obtain ⟨p₀, _, hp₀_r, hp₀⟩ := exists_nondeg_drrs_zero_in_box_nat
    10000 5820 5880 8191 8192 8179 8180 (by decide)
  obtain ⟨p₁, hp₁_l, hp₁_r, hp₁⟩ := exists_nondeg_drrs_zero_in_box_nat
    150000000 108210000 108220000 113585322 113585325 113577180 113577183 (by decide)
  obtain ⟨p₂, hp₂_l, hp₂_r, hp₂⟩ := exists_nondeg_drrs_zero_in_box_nat
    100000000 74022000 74026000 74025794 74025795 74021795 74021796 (by decide)
  obtain ⟨p₃, hp₃_l, hp₃_r, hp₃⟩ := exists_nondeg_drrs_zero_in_box_nat
    50000000 37858750 37862500 36073715 36073716 36069105 36069106 (by decide)
  obtain ⟨p₄, hp₄_l, _, hp₄⟩ := exists_nondeg_drrs_zero_in_box_nat
    10000 8180 8190 5875 5876 5830 5831 (by decide)
  have h01 : p₀ 0 < p₁ 0 := hp₀_r.trans_lt (lt_of_lt_of_le (by norm_num) hp₁_l)
  have h12 : p₁ 0 < p₂ 0 := hp₁_r.trans_lt (lt_of_lt_of_le (by norm_num) hp₂_l)
  have h23 : p₂ 0 < p₃ 0 := hp₂_r.trans_lt (lt_of_lt_of_le (by norm_num) hp₃_l)
  have h34 : p₃ 0 < p₄ 0 := hp₃_r.trans_lt (lt_of_lt_of_le (by norm_num) hp₄_l)
  have hne : ∀ {u v : Fin 2 → ℝ}, u 0 < v 0 → u ≠ v := fun huv h => huv.ne (congr_fun h 0)
  let S5 : Set (Fin 2 → ℝ) := {p₀, p₁, p₂, p₃, p₄}
  have hS5_sub : S5 ⊆ Z := by
    simp only [S5, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp₀, hp₁, hp₂, hp₃, hp₄⟩
  have hn0 : p₀ ∉ ({p₁, p₂, p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne h01, hne (h01.trans h12), hne ((h01.trans h12).trans h23),
      hne (((h01.trans h12).trans h23).trans h34)⟩
  have hn1 : p₁ ∉ ({p₂, p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne h12, hne (h12.trans h23), hne ((h12.trans h23).trans h34)⟩
  have hn2 : p₂ ∉ ({p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne h23, hne (h23.trans h34)⟩
  have hS5_card : S5.ncard = 5 := by
    dsimp only [S5]
    rw [Set.ncard_insert_of_notMem hn0, Set.ncard_insert_of_notMem hn1,
      Set.ncard_insert_of_notMem hn2, Set.ncard_pair (hne h34)]
  have h5_le : 5 ≤ Z.ncard := hS5_card ▸ Set.ncard_le_ncard hS5_sub hZ_fin
  exact ⟨hZ_fin, le_antisymm hZ_le h5_le⟩

end DRRSBoxIsolation

/-! ### Decoupled block sums and Kushnirenko refutation in every dimension `n ≥ 2` -/

section BlockSums

private noncomputable def quadTrinomialSys : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ => X 0 ^ 2 + C (-3 : ℝ) * X 0 ^ 1 - C (-2 : ℝ)

private lemma quadTrinomialSys_nondegPosZeros_eq_two :
    (∀ i : Fin 1, (quadTrinomialSys i).support.card ≤ 3) ∧
      (mvPolyNondegPosZeros quadTrinomialSys).Finite ∧
      (mvPolyNondegPosZeros quadTrinomialSys).ncard = 2 := by
  refine ⟨fun _ => ?_, ?_⟩
  · have hC : (C (-2 : ℝ) : MvPolynomial (Fin 1) ℝ).support.card ≤ 1 := by
      have hC_eq : (C (-2 : ℝ) : MvPolynomial (Fin 1) ℝ) = C (-2 : ℝ) * X 0 ^ 0 := by simp
      rw [hC_eq]
      exact support_card_C_mul_X_pow_le_one _ _ _
    exact support_card_add_sub_le_three _ _ _
      (support_card_X_pow_le_one _ _)
      (support_card_C_mul_X_pow_le_one _ _ _)
      hC
  · let q₁ : Fin 1 → ℝ := fun _ => 1
    let q₂ : Fin 1 → ℝ := fun _ => 2
    have hZ_eq : mvPolyNondegPosZeros quadTrinomialSys = {q₁, q₂} := by
      ext x
      simp only [mvPolyNondegPosZeros, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.forall_fin_one]
      simp only [Matrix.det_fin_one, Matrix.map_apply, jacobianMatrix, Matrix.of_apply,
        quadTrinomialSys]
      simp only [map_sub, map_add, pderiv_pow, pderiv_C_mul, pderiv_C, pderiv_X_self]
      simp only [map_mul, map_pow, map_natCast, map_one, map_zero, eval_X, eval_C]
      refine ⟨fun ⟨_, hev, _⟩ => ?_, ?_⟩
      · have hfac : (x 0 - 1) * (x 0 - 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left
          funext r
          rw [Fin.eq_zero r]
          linarith
        · right
          funext r
          rw [Fin.eq_zero r]
          linarith
      · rintro (rfl | rfl)
        · dsimp only [q₁]
          refine ⟨by norm_num, by norm_num, by norm_num⟩
        · dsimp only [q₂]
          refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hne : q₁ ≠ q₂ := fun h => by
      have h0 : q₁ 0 = q₂ 0 := congr_fun h 0
      dsimp only [q₁, q₂] at h0
      norm_num at h0
    rw [hZ_eq]
    exact ⟨(Set.finite_singleton q₂).insert q₁, Set.ncard_pair hne⟩

private lemma support_card_rename_le {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℝ) :
    (rename f p).support.card ≤ p.support.card := by
  classical
  rw [support_rename_of_injective hf]
  exact card_image_le

private noncomputable def mvPolyBlockSum {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin m) ℝ) (Q : Fin k → MvPolynomial (Fin k) ℝ) :
    Fin (m + k) → MvPolynomial (Fin (m + k)) ℝ :=
  Fin.addCases (fun i => rename (Fin.castAdd k) (P i))
    (fun j => rename (Fin.natAdd m) (Q j))

private def finAddPiEquiv (m k : ℕ) :
    ((Fin m → ℝ) × (Fin k → ℝ)) ≃ (Fin (m + k) → ℝ) where
  toFun pq := Fin.addCases pq.fst pq.snd
  invFun z := (z ∘ Fin.castAdd k, z ∘ Fin.natAdd m)
  left_inv pq := by
    rcases pq with ⟨x, y⟩
    ext i
    · simp
    · simp
  right_inv z := by
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp
    · simp

private lemma det_jacMap_blockSum {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin m) ℝ) (Q : Fin k → MvPolynomial (Fin k) ℝ)
    (z : Fin (m + k) → ℝ) :
    ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z)).det =
      ((jacobianMatrix P).map (eval (z ∘ Fin.castAdd k))).det *
        ((jacobianMatrix Q).map (eval (z ∘ Fin.natAdd m))).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv
      ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z))]
  have hsub : ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((jacobianMatrix P).map (eval (z ∘ Fin.castAdd k))) 0 0
        ((jacobianMatrix Q).map (eval (z ∘ Fin.natAdd m))) := by
    ext (i | j) (r | s)
    · simp [jacobianMatrix, mvPolyBlockSum, pderiv_rename (Fin.strictMono_castAdd k).injective,
        eval_rename]
    · simp [jacobianMatrix, mvPolyBlockSum,
        pderiv_rename_of_ne (fun r => Fin.castAdd_ne_natAdd r s)]
    · simp [jacobianMatrix, mvPolyBlockSum,
        pderiv_rename_of_ne (fun s => (Fin.castAdd_ne_natAdd r s).symm)]
    · simp [jacobianMatrix, mvPolyBlockSum, pderiv_rename (Fin.natAdd_injective k m), eval_rename]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁]

private lemma mvPolyBlockSum_spec {m k cP cQ : ℕ}
    {P : Fin m → MvPolynomial (Fin m) ℝ} {Q : Fin k → MvPolynomial (Fin k) ℝ}
    (hPsupp : ∀ i, (P i).support.card ≤ 3) (hQsupp : ∀ j, (Q j).support.card ≤ 3)
    (hZPf : (mvPolyNondegPosZeros P).Finite) (hZPc : (mvPolyNondegPosZeros P).ncard = cP)
    (hZQf : (mvPolyNondegPosZeros Q).Finite) (hZQc : (mvPolyNondegPosZeros Q).ncard = cQ) :
    (∀ idx, (mvPolyBlockSum P Q idx).support.card ≤ 3) ∧
      (mvPolyNondegPosZeros (mvPolyBlockSum P Q)).Finite ∧
      (mvPolyNondegPosZeros (mvPolyBlockSum P Q)).ncard = cP * cQ := by
  refine ⟨fun idx => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [mvPolyBlockSum, Fin.addCases_left]
      exact (support_card_rename_le (Fin.strictMono_castAdd k).injective (P i)).trans (hPsupp i)
    · simp only [mvPolyBlockSum, Fin.addCases_right]
      exact (support_card_rename_le (Fin.natAdd_injective k m) (Q j)).trans (hQsupp j)
  · have hZ_img : mvPolyNondegPosZeros (mvPolyBlockSum P Q) =
        (finAddPiEquiv m k) '' (mvPolyNondegPosZeros P ×ˢ mvPolyNondegPosZeros Q) := by
      ext z
      constructor
      · intro ⟨hz_pos, hz_ev, hz_det⟩
        rw [det_jacMap_blockSum, mul_ne_zero_iff] at hz_det
        refine ⟨(z ∘ Fin.castAdd k, z ∘ Fin.natAdd m), ⟨?_, ?_⟩,
          (finAddPiEquiv m k).apply_symm_apply z⟩
        · refine ⟨fun r => hz_pos (Fin.castAdd k r), fun i => ?_, hz_det.1⟩
          have hi := hz_ev (Fin.castAdd k i)
          simp only [mvPolyBlockSum, Fin.addCases_left, eval_rename] at hi
          exact hi
        · refine ⟨fun s => hz_pos (Fin.natAdd m s), fun j => ?_, hz_det.2⟩
          have hj := hz_ev (Fin.natAdd m j)
          simp only [mvPolyBlockSum, Fin.addCases_right, eval_rename] at hj
          exact hj
      · rintro ⟨⟨x, y⟩, ⟨⟨hx_pos, hx_ev, hx_det⟩, ⟨hy_pos, hy_ev, hy_det⟩⟩, rfl⟩
        have hleft : (finAddPiEquiv m k (x, y)) ∘ Fin.castAdd k = x :=
          congr_arg Prod.fst ((finAddPiEquiv m k).symm_apply_apply (x, y))
        have hright : (finAddPiEquiv m k (x, y)) ∘ Fin.natAdd m = y :=
          congr_arg Prod.snd ((finAddPiEquiv m k).symm_apply_apply (x, y))
        refine ⟨?_, ?_, ?_⟩
        · intro idx
          refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · simpa [finAddPiEquiv] using hx_pos i
          · simpa [finAddPiEquiv] using hy_pos j
        · intro idx
          refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · simpa [mvPolyBlockSum, eval_rename, hleft] using hx_ev i
          · simpa [mvPolyBlockSum, eval_rename, hright] using hy_ev j
        · rw [det_jacMap_blockSum, hleft, hright]
          exact mul_ne_zero hx_det hy_det
    rw [hZ_img]
    refine ⟨(hZPf.prod hZQf).image _, ?_⟩
    rw [Set.ncard_image_of_injective _ (finAddPiEquiv m k).injective, Set.ncard_prod, hZPc, hZQc]

/-- For every `n ≥ 2`, there exist `n` trinomials in `MvPolynomial (Fin n) ℝ` with **exactly
`5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n`** strictly positive Jacobian-nondegenerate common zeros in
`ℝ_{>0}^n`, refuting Kushnirenko's conjecture in every dimension `n ≥ 2` (after B. Haas,
*Beiträge Algebra Geom.* 2002 (locator not verified), and A. Dickenstein, J. M. Rojas, K. Rusek,
and J. Shih, *Moscow Math. J.* 2007, arXiv:math/0609485, Theorem 1.1, p. 4). -/
theorem exists_mvPolyTrinomialSys_nondegPosZeros_eq (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, (P i).support.card ≤ 3) ∧
      2 ^ n < 5 ^ (n / 2) * 2 ^ (n % 2) ∧
      (mvPolyNondegPosZeros P).Finite ∧
      (mvPolyNondegPosZeros P).ncard = 5 ^ (n / 2) * 2 ^ (n % 2) := by
  rcases drrsTrinomialSys_nondegPosZeros_eq_five with ⟨hdrrs_supp, hdrrs_fin, hdrrs_card⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      exact ⟨drrsTrinomialSys, hdrrs_supp, by norm_num, hdrrs_fin, hdrrs_card⟩
    | 3 =>
      rcases quadTrinomialSys_nondegPosZeros_eq_two with ⟨hquad_supp, hquad_fin, hquad_card⟩
      rcases mvPolyBlockSum_spec hdrrs_supp hquad_supp
        hdrrs_fin hdrrs_card hquad_fin hquad_card with ⟨hsum_supp, hsum_fin, hsum_card⟩
      exact ⟨mvPolyBlockSum drrsTrinomialSys quadTrinomialSys, hsum_supp, by norm_num,
        hsum_fin, hsum_card⟩
    | n' + 4 =>
      obtain ⟨Pm, hPm_supp, hPm_lt, hPm_fin, hPm_card⟩ := ih (n' + 2) (by omega) (by omega)
      rcases mvPolyBlockSum_spec hPm_supp hdrrs_supp hPm_fin hPm_card hdrrs_fin hdrrs_card with
        ⟨hsum_supp, hsum_fin, hsum_card⟩
      have hdiv : (n' + 4) / 2 = (n' + 2) / 2 + 1 := by omega
      have hmod : (n' + 4) % 2 = (n' + 2) % 2 := by omega
      have htarget : 5 ^ ((n' + 4) / 2) * 2 ^ ((n' + 4) % 2) =
          (5 ^ ((n' + 2) / 2) * 2 ^ ((n' + 2) % 2)) * 5 := by
        rw [hdiv, hmod]
        ring
      have hpow2 : 2 ^ (n' + 4) = 2 ^ (n' + 2) * 4 := by ring
      have hlt : 2 ^ (n' + 4) < 5 ^ ((n' + 4) / 2) * 2 ^ ((n' + 4) % 2) := by
        rw [htarget, hpow2]
        omega
      refine ⟨mvPolyBlockSum (m := n' + 2) (k := 2) Pm drrsTrinomialSys,
        hsum_supp, hlt, hsum_fin, ?_⟩
      rw [htarget]
      exact hsum_card

end BlockSums

end Cslib.ForMathlib.MvPolynomial

end
