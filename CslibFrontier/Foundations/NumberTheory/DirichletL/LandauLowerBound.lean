/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
import CslibFrontier.Foundations.NumberTheory.DirichletL.ZeroFreeRegion
import CslibFrontier.Foundations.NumberTheory.PolyaVinogradov
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Effective Landau Lower Bound for `L(1, χ)` and the Landau–Page Corollary

For a nontrivial quadratic Dirichlet character `χ`, this module proves Landau's effective lower
bound on `L(1, χ)` in terms of the distance from `1` to the nearest real zero, and combines it
with `two_primitive_quad_exceptional_zero_free` (`ZeroFreeRegion.lean`) to get the Landau–Page
lower bound for two distinct primitive quadratic characters.

The proof Taylor-expands the entire function `G = dslope (ζ₁ · L(·, χ)) 1` (where `ζ₁` is
`LFunctionTrivChar₁ 1`) at `2`, with `G w = ζ(w) L(w, χ) - L(1, χ) / (w - 1)` for `w ≠ 1`.
Near `2`, `ζ L(·, χ)` is the `L`-series of Mathlib's `DirichletCharacter.zetaMul χ`, whose
coefficients are nonnegative for quadratic `χ`, so every Taylor coefficient of that part has
the favourable sign (`ArithmeticFunction.iteratedDeriv_LSeries_alternating`). Cauchy estimates
on the circle `|z - 2| = 3 / 2` bound the tail, and `ζ(σ) < 0 < L(σ, χ)` on `(0, 1)` controls
`G σ` from above.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_pos`:
  `0 < (LFunction χ 1).re` for nontrivial quadratic `χ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_ge_of_no_real_zero`:
  if `LFunction χ σ ≠ 0` on `(1 - β, 1)`, then
  `(1 / 510) * min β (1 / Real.log N) ≤ (LFunction χ 1).re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.max_norm_LFunction_one_ge_of_isPrimitive`:
  for distinct nontrivial primitive quadratic `χ₁ mod q₁`, `χ₂ mod q₂`,
  `(1 / 1530000000) / Real.log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖`.

## References

* H. Davenport, *Multiplicative Number Theory* [Davenport2000] (topic-level background on
  Landau's effective lower bound for `L(1, χ)` and the Landau–Page theorem; full text not locally
  inspected).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background on exceptional zeros; full text not locally
  inspected).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex DirichletCharacter Metric
open scoped Nat Topology ComplexOrder

namespace Cslib.ForMathlib.NumberTheory.DirichletL

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-! ### Reality and positivity on the real axis -/

section PositivityAndReality

private lemma LFunction_ofReal_im_eq_zero (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (σ : ℝ) :
    (LFunction χ σ).im = 0 := by
  have h := LFunction_conj_eq (s := (σ : ℂ)) (.inl hχ) hχ2
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

omit [NeZero N] in
private lemma abscissaOfAbsConv_zetaMul_le (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv χ.zetaMul ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs ↦ χ.LSeriesSummable_zetaMul hs

private lemma LSeries_zetaMul_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries χ.zetaMul s = riemannZeta s * LFunction χ s := by
  rw [zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution', χ.LFunction_eq_LSeries hs]
  · congr 1
    · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
        ← ArithmeticFunction.natCoe_apply]
    · exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
      ZMod.LSeriesSummable_of_one_lt_re χ hs

private lemma LFunction_ofReal_re_pos_of_one_lt (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (LFunction χ x).re := by
  have hpos := LSeries.positive (zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    ((abscissaOfAbsConv_zetaMul_le χ).trans_lt (mod_cast hx : (1 : EReal) < x))
  rw [LSeries_zetaMul_eq χ (by simpa using hx)] at hpos
  obtain ⟨hζre, hζim⟩ := pos_iff.mp (riemannZeta_pos_of_one_lt hx)
  have hre := (pos_iff.mp hpos).1
  rw [mul_re, ← hζim, zero_mul, sub_zero] at hre
  exact pos_of_mul_pos_right hre hζre.le

private lemma LFunction_ofReal_re_pos_of_no_zero (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {σ : ℝ}
    (hno : ∀ x : ℝ, σ ≤ x → x < 1 → LFunction χ x ≠ 0) : 0 < (LFunction χ σ).re := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (LFunction χ x).re) (Set.Icc σ 2) :=
    (continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
      continuous_ofReal)).continuousOn
  by_contra hle
  have hσ2 : σ ≤ 2 := by
    by_contra h2
    exact hle (LFunction_ofReal_re_pos_of_one_lt hχ2 (by linarith))
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hσ2 hcont
    ⟨not_lt.mp hle, (LFunction_ofReal_re_pos_of_one_lt hχ2 one_lt_two).le⟩
  have hz : LFunction χ c = 0 := Complex.ext hfc (LFunction_ofReal_im_eq_zero hχ hχ2 c)
  rcases lt_or_ge c 1 with hlt | hge
  · exact hno c hc.1 hlt hz
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using hge) hz

/-- **Positivity of `L(1, χ)` for nontrivial quadratic characters**: if `χ ≠ 1` and
`χ ^ 2 = 1`, then `0 < (LFunction χ 1).re`. -/
theorem LFunction_apply_one_re_pos (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    0 < (LFunction χ 1).re := by
  simpa using LFunction_ofReal_re_pos_of_no_zero hχ hχ2 (σ := 1)
    fun x h1 hlt ↦ absurd (h1.trans_lt hlt) (lt_irrefl _)

end PositivityAndReality

/-! ### Taylor expansion of `dslope (ζ₁ · L(·, χ)) 1` at `2` -/

section LandauTaylorBound

/-- The entire function `dslope (ζ₁ · L(·, χ)) 1`, equal to
`ζ(w) L(w, χ) - L(1, χ) / (w - 1)` for `w ≠ 1`. -/
private noncomputable def landauG (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  dslope (fun w ↦ LFunctionTrivChar₁ 1 w * LFunction χ w) 1

private lemma differentiable_landauG (hχ : χ ≠ 1) : Differentiable ℂ (landauG χ) := by
  have hF : Differentiable ℂ fun w ↦ LFunctionTrivChar₁ 1 w * LFunction χ w :=
    (differentiable_LFunctionTrivChar₁ 1).mul (differentiable_LFunction hχ)
  exact fun w ↦
    ((hF.differentiableOn.analyticOnNhd isOpen_univ w trivial).dslope 1).differentiableAt

private lemma landauG_eq {w : ℂ} (hw : w ≠ 1) :
    landauG χ w = riemannZeta w * LFunction χ w - LFunction χ 1 / (w - 1) := by
  have h1 : LFunctionTrivChar₁ 1 1 = 1 := by simp [LFunctionTrivChar₁]
  rw [landauG, dslope_of_ne _ hw, slope_def_field]
  simp only [h1, one_mul,
    Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hw]
  field_simp [sub_ne_zero.mpr hw]

private lemma norm_landauG_le_sphere (hχ : χ ≠ 1) {z : ℂ} (hz : z ∈ sphere (2 : ℂ) (3 / 2)) :
    ‖landauG χ z‖ ≤ 12168 * N := by
  have hz2 : ‖z - 2‖ = 3 / 2 := mem_sphere_iff_norm.mp hz
  have hre : |z.re - 2| ≤ 3 / 2 := by simpa [hz2] using abs_re_le_norm (z - 2)
  have him : |z.im| ≤ 3 / 2 := by simpa [hz2] using abs_im_le_norm (z - 2)
  have hz_le : ‖z‖ ≤ 7 / 2 := by linarith [norm_sub_norm_le z 2, norm_ofNat (2 : ℕ)]
  have hz1 : 1 / 2 ≤ ‖z - 1‖ := by
    have h := norm_sub_norm_le (z - 2) (-1)
    rw [show z - 2 - -1 = z - 1 by ring, norm_neg, norm_one, hz2] at h
    linarith
  have hz1' : ‖z - 1‖ ≤ 5 / 2 := by
    have h := norm_sub_le (z - 2) (-1)
    rw [show z - 2 - -1 = z - 1 by ring, norm_neg, norm_one, hz2] at h
    linarith
  have hre_lo : 1 / 2 ≤ z.re := by linarith [(abs_le.mp hre).1]
  have hN3 : (3 : ℝ) ≤ N := by
    exact_mod_cast
      Cslib.ForMathlib.NumberTheory.PolyaVinogradov.three_le_of_dirichletCharacter_ne_one hχ
  have hζ₁ : ‖LFunctionTrivChar₁ 1 z‖ ≤ 21 := by
    have h := norm_LFunctionTrivChar₁_le_of_re_pos 1 (by linarith : 0 < z.re)
    have hdiv : ‖z‖ / z.re ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [Nat.cast_one, one_mul] at h
    nlinarith [norm_nonneg (z - 1)]
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hL : ‖LFunction χ z‖ ≤ 288 * N := by
    have hX1 : 1 ≤ Real.sqrt N * (|z.im| + 2) := by nlinarith [abs_nonneg z.im]
    have hpow : (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 ≤ 4 * Real.sqrt N :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (max_le (by linarith) zero_le_one)).trans
        ((Real.rpow_one _).trans_le (by nlinarith))
    have hlog : Real.log (N * (|z.im| + 2)) ≤ 4 * Real.sqrt N := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.sqrt N)
      have hle : (N : ℝ) * (|z.im| + 2) ≤ (2 * Real.sqrt N) ^ 2 := by nlinarith
      have := Real.log_le_log (by positivity) hle
      rw [Real.log_pow, Nat.cast_ofNat] at this
      linarith
    have hlog0 : 0 ≤ Real.log (N * (|z.im| + 2)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg z.im])
    calc ‖LFunction χ z‖ ≤ 18 * (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 *
          Real.log (N * (|z.im| + 2)) := norm_LFunction_le_strip hχ (by linarith)
      _ ≤ 18 * (4 * Real.sqrt N) * (4 * Real.sqrt N) := by gcongr
      _ = 288 * N := by linear_combination 288 * hsq
  have hL1 : ‖LFunction χ 1‖ ≤ 36 * N := by
    have h := norm_LFunction_le_strip hχ (s := 1) (by norm_num)
    simp only [one_re, one_im, abs_zero, zero_add, sub_self, max_self, Real.rpow_zero,
      mul_one] at h
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N * 2)]
  have hz_ne : z ≠ 1 := by
    rintro rfl
    norm_num at hz1
  have h1 : LFunctionTrivChar₁ 1 1 = 1 := by simp [LFunctionTrivChar₁]
  rw [landauG, dslope_of_ne _ hz_ne, slope_def_field, norm_div]
  simp only [h1, one_mul]
  calc ‖LFunctionTrivChar₁ 1 z * LFunction χ z - LFunction χ 1‖ / ‖z - 1‖
      ≤ (21 * (288 * N) + 36 * N) / (1 / 2) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        gcongr
    _ = 12168 * N := by ring

private lemma norm_sub_taylor_le {G : ℂ → ℂ} (hG : Differentiable ℂ G) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖G z‖ ≤ M) {σ : ℝ} (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ < 1)
    (K : ℕ) :
    ‖G σ - ∑ k ∈ Finset.range K, (k ! : ℂ)⁻¹ * iteratedDeriv k G 2 * ((σ : ℂ) - 2) ^ k‖ ≤
      6 * M * (5 / 6 : ℝ) ^ K := by
  set f : ℕ → ℂ := fun k ↦ (k ! : ℂ)⁻¹ * iteratedDeriv k G 2 * ((σ : ℂ) - 2) ^ k
  have hσ : ‖(σ : ℂ) - 2‖ ≤ 5 / 4 := by
    rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by rw [ofReal_sub, ofReal_ofNat], norm_real,
      Real.norm_of_nonpos (by linarith)]
    linarith
  have hf : ∀ k, ‖f k‖ ≤ M * (5 / 6 : ℝ) ^ k := fun k ↦ by
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : (0 : ℝ) < 3 / 2) hG.diffContOnCl hM
    have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
    calc ‖f k‖ = (k ! : ℝ)⁻¹ * ‖iteratedDeriv k G 2‖ * ‖(σ : ℂ) - 2‖ ^ k := by
          simp [f, norm_pow]
      _ ≤ (k ! : ℝ)⁻¹ * (k ! * M / (3 / 2) ^ k) * (5 / 4) ^ k := by gcongr
      _ = M * (5 / 6 : ℝ) ^ k := by
          have h56 : (5 / 4 : ℝ) ^ k = (5 / 6) ^ k * (3 / 2) ^ k := by
            rw [← mul_pow]
            norm_num
          rw [h56]
          field_simp
  have hhas : HasSum f (G σ) :=
    (hasSum_taylorSeries_of_entire hG 2 σ).congr_fun fun k ↦ by simp only [f, smul_eq_mul]; ring
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)
  have hs : Summable fun i ↦ ‖f (i + K)‖ :=
    (hgeo.mul_left (M * (5 / 6 : ℝ) ^ K)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun i ↦ (hf _).trans_eq (by ring)
  rw [← hhas.tsum_eq, ← hhas.summable.sum_add_tsum_nat_add K, add_sub_cancel_left]
  calc ‖∑' i, f (i + K)‖ ≤ ∑' i, ‖f (i + K)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i, M * (5 / 6 : ℝ) ^ K * (5 / 6 : ℝ) ^ i :=
        hs.tsum_le_tsum (fun i ↦ (hf _).trans_eq (by ring)) (hgeo.mul_left _)
    _ = 6 * M * (5 / 6 : ℝ) ^ K := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

omit [NeZero N] in
private lemma one_le_re_LSeries_zetaMul_two (χ : DirichletCharacter ℂ N) (hχ2 : χ ^ 2 = 1) :
    (1 : ℂ) ≤ LSeries χ.zetaMul 2 := by
  have hs := χ.LSeriesSummable_zetaMul (s := 2) (by norm_num)
  calc (1 : ℂ) = LSeries.term χ.zetaMul 2 1 := by
        simp [LSeries.term_of_ne_zero, χ.isMultiplicative_zetaMul.map_one]
    _ ≤ LSeries χ.zetaMul 2 :=
        hs.le_tsum 1 fun n _ ↦ by
          simpa using LSeries.term_nonneg (zetaMul_nonneg hχ2 n) 2

private lemma re_sum_taylor_landauG_ge (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : σ < 1) {K : ℕ}
    (hK : 1 ≤ K) :
    1 - (LFunction χ 1).re * ∑ k ∈ Finset.range K, (2 - σ) ^ k ≤
      (∑ k ∈ Finset.range K, (k ! : ℂ)⁻¹ * iteratedDeriv k (landauG χ) 2 *
        ((σ : ℂ) - 2) ^ k).re := by
  set D : ℕ → ℂ := fun k ↦ iteratedDeriv k (LSeries χ.zetaMul) 2
  have hab : LSeries.abscissaOfAbsConv χ.zetaMul < (2 : ℝ) :=
    (abscissaOfAbsConv_zetaMul_le χ).trans_lt (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hev : landauG χ =ᶠ[𝓝 2] LSeries χ.zetaMul - fun w ↦ LFunction χ 1 * (w - 1)⁻¹ := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    rw [Pi.sub_apply, landauG_eq (fun h ↦ by simp [h] at hw), LSeries_zetaMul_eq χ hw,
      div_eq_mul_inv]
  have hderiv : ∀ k, iteratedDeriv k (landauG χ) 2 = D k - LFunction χ 1 * ((-1) ^ k * k !) :=
    fun k ↦ by
      have hinv : iteratedDeriv k (fun w : ℂ ↦ (w - 1)⁻¹) 2 = (-1) ^ k * k ! := by
        have h := congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) 2
        simp only [one_mul, one_pow, mul_one] at h
        rw [iteratedDeriv_eq_iterate, h]
        norm_num
      rw [hev.iteratedDeriv_eq, iteratedDeriv_sub
        ((LSeries_analyticOnNhd _ _ hab).contDiffAt.of_le le_top)
        (show ContDiffAt ℂ k (fun w : ℂ ↦ LFunction χ 1 * (w - 1)⁻¹) 2 from
          (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
            (by norm_num))).contDiffAt.of_le le_top),
        iteratedDeriv_const_mul_field, hinv]
  set P : ℕ → ℂ := fun k ↦ (((k ! : ℝ)⁻¹ * (2 - σ) ^ k : ℝ) : ℂ) * ((-1) ^ k * D k)
  have hP : ∀ k, 0 ≤ P k := fun k ↦
    mul_nonneg (zero_le_real.mpr (mul_nonneg (by positivity) (pow_nonneg (by linarith) k)))
      (ArithmeticFunction.iteratedDeriv_LSeries_alternating _ (zetaMul_nonneg hχ2) hab k)
  have hterm : ∀ k, (k ! : ℂ)⁻¹ * iteratedDeriv k (landauG χ) 2 * ((σ : ℂ) - 2) ^ k =
      P k - LFunction χ 1 * (((2 - σ) ^ k : ℝ) : ℂ) := fun k ↦ by
    have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hk : (k ! : ℂ)⁻¹ * k ! = 1 := inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero)
    rw [hderiv, show (σ : ℂ) - 2 = (-1) * (2 - σ) by ring, mul_pow]
    simp only [P]
    push_cast
    linear_combination (-(LFunction χ 1) * (2 - σ : ℂ) ^ k * ((k ! : ℂ)⁻¹ * k !)) * hs +
      (-(LFunction χ 1) * (2 - σ : ℂ) ^ k) * hk
  have hP0 : P 0 = LSeries χ.zetaMul 2 := by simp [P, D]
  have hsumP : (1 : ℂ) ≤ ∑ k ∈ Finset.range K, P k :=
    (one_le_re_LSeries_zetaMul_two χ hχ2).trans
      (hP0 ▸ Finset.single_le_sum (fun k _ ↦ hP k) (Finset.mem_range.mpr hK))
  simp_rw [hterm, Finset.sum_sub_distrib, sub_re, re_sum, re_mul_ofReal, ← Finset.mul_sum]
  have := (le_def.mp hsumP).1
  simp only [one_re, re_sum] at this
  linarith

private lemma re_landauG_le (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hL : 0 < (LFunction χ σ).re) : (landauG χ σ).re ≤ (LFunction χ 1).re / (1 - σ) := by
  have hσ_ne : (σ : ℂ) ≠ 1 := fun h ↦ hσ1.ne (by exact_mod_cast h)
  rw [landauG_eq hσ_ne, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by rw [ofReal_sub, ofReal_one], sub_re,
    div_ofReal_re, mul_re, LFunction_ofReal_im_eq_zero hχ hχ2 σ, mul_zero, sub_zero]
  have hζ := riemannZeta_re_neg_of_mem_Ioo_zero_one hσ0 hσ1
  have h1 : (LFunction χ 1).re / (σ - 1) = -((LFunction χ 1).re / (1 - σ)) := by
    rw [← div_neg, neg_sub]
  nlinarith [mul_neg_of_neg_of_pos hζ hL]

private lemma landau_core (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ_lo : 3 / 4 ≤ σ)
    (hσ_hi : σ < 1) (hL : 0 < (LFunction χ σ).re) {K : ℕ} (hK : 1 ≤ K) :
    1 - 6 * (12168 * N) * (5 / 6 : ℝ) ^ K ≤ (LFunction χ 1).re * (2 - σ) ^ K / (1 - σ) := by
  have htail := norm_sub_taylor_le (differentiable_landauG hχ) (by positivity)
    (fun z hz ↦ norm_landauG_le_sphere hχ hz) hσ_lo hσ_hi K
  have hre := (abs_le.mp ((abs_re_le_norm _).trans htail)).1
  rw [sub_re] at hre
  have hsum := re_sum_taylor_landauG_ge hχ2 hσ_hi hK
  have hG := re_landauG_le hχ hχ2 (by linarith) hσ_hi hL
  have hgeom : 1 / (1 - σ) + ∑ k ∈ Finset.range K, (2 - σ) ^ k = (2 - σ) ^ K / (1 - σ) := by
    rw [geom_sum_eq (by linarith : 2 - σ ≠ 1), show (2 - σ - 1 : ℝ) = 1 - σ by ring]
    field_simp [show 1 - σ ≠ 0 by linarith]
    ring
  rw [mul_div_assoc, ← hgeom, mul_add, mul_one_div]
  linarith

end LandauTaylorBound

/-! ### Main lower bounds -/

section MainLowerBounds

/-- **Landau's effective lower bound on `L(1, χ)`**: for a nontrivial quadratic character
`χ` (`χ ≠ 1`, `χ ^ 2 = 1`), if `LFunction χ σ ≠ 0` for all `σ ∈ (1 - β, 1)`, then
`(1 / 510) * min β (1 / Real.log N) ≤ (LFunction χ 1).re`. -/
theorem LFunction_apply_one_re_ge_of_no_real_zero (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β : ℝ}
    (hno_zero : ∀ σ : ℝ, 1 - β < σ → σ < 1 → LFunction χ σ ≠ 0) :
    (1 / 510 : ℝ) * min β (1 / Real.log N) ≤ (LFunction χ 1).re := by
  rcases le_or_gt β 0 with hβ0 | hβ
  · linarith [min_le_left β (1 / Real.log N), LFunction_apply_one_re_pos hχ hχ2]
  have hN3 : (3 : ℝ) ≤ N := by
    exact_mod_cast
      Cslib.ForMathlib.NumberTheory.PolyaVinogradov.three_le_of_dirichletCharacter_ne_one hχ
  have hlogN := Cslib.ForMathlib.Real.one_lt_log_of_three_le hN3
  set K : ℕ := ⌈84 * Real.log N⌉₊
  have hK84 : 84 * Real.log N ≤ K := Nat.le_ceil _
  have hK85 : (K : ℝ) ≤ 85 * Real.log N := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 84 * Real.log N)]
  have hK1 : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ K)
  have htail : 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K ≤ 1 / 2 := by
    have h65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
      rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have h3 : Real.log 146016 ≤ 11 * Real.log N := by
      have h := Real.log_le_log (by norm_num) ((by norm_num : (146016 : ℝ) ≤ 3 ^ 11).trans
        (pow_le_pow_left₀ (by norm_num) hN3 11))
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hpow : 146016 * (N : ℝ) ≤ (6 / 5 : ℝ) ^ K := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 146016 * N), ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num), Real.log_mul (by norm_num) (by positivity)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [show (5 / 6 : ℝ) ^ K = ((6 / 5 : ℝ) ^ K)⁻¹ by rw [← inv_pow, inv_div], ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  set δ : ℝ := min (β / 2) (1 / (K : ℝ))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδK : (K : ℝ) * δ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (β / 2) (1 / (K : ℝ))) (Nat.cast_nonneg K)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hδ4 : δ ≤ 1 / 4 := by nlinarith
  have hL := LFunction_ofReal_re_pos_of_no_zero hχ hχ2 (σ := 1 - δ) fun x hx hlt ↦
    hno_zero x (by linarith [min_le_left (β / 2) (1 / (K : ℝ))]) hlt
  have hcore := landau_core hχ hχ2 (σ := 1 - δ) (by linarith) (by linarith) hL hK1
  have hpow : (2 - (1 - δ)) ^ K ≤ 3 :=
    calc (2 - (1 - δ)) ^ K = (1 + δ) ^ K := by ring_nf
      _ ≤ Real.exp δ ^ K :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) K
      _ = Real.exp (K * δ) := by rw [← Real.exp_natCast_mul]
      _ ≤ 3 := (Real.exp_le_exp.mpr hδK).trans (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hL1 := (LFunction_apply_one_re_pos hχ hχ2).le
  rw [show 1 - (1 - δ) = δ by ring, le_div_iff₀ hδ] at hcore
  have h6 : δ / 6 ≤ (LFunction χ 1).re := by nlinarith [mul_le_mul_of_nonneg_left hpow hL1]
  refine le_trans ?_ h6
  rw [le_div_iff₀ (by norm_num)]
  refine le_min (by linarith [min_le_left β (1 / Real.log N)]) ?_
  calc 1 / 510 * min β (1 / Real.log N) * 6 ≤ 1 / (85 * Real.log N) := by
        rw [show 1 / (85 * Real.log N) = 1 / 510 * (1 / Real.log N) * 6 by ring]
        linarith [min_le_right β (1 / Real.log N)]
    _ ≤ 1 / K := one_div_le_one_div_of_le (by positivity) hK85

/-- **Landau–Page lower bound for `L(1, χ)`**: for two distinct nontrivial primitive quadratic
characters `χ₁ mod q₁` and `χ₂ mod q₂`,
`(1 / 1530000000) / Real.log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖`. -/
theorem max_norm_LFunction_one_ge_of_isPrimitive {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (hq₁ : χ₁ ^ 2 = 1) (hq₂ : χ₂ ^ 2 = 1) (hne₁ : χ₁ ≠ 1) (hne₂ : χ₂ ≠ 1)
    (hdiff : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩) :
    (1 / 1530000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤
      max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖ := by
  have h3 : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 → (3 : ℝ) ≤ q :=
    fun h ↦ by
      exact_mod_cast
        Cslib.ForMathlib.NumberTheory.PolyaVinogradov.three_le_of_dirichletCharacter_ne_one h
  set L : ℝ := Real.log ((q₁ : ℝ) * q₂)
  set c : ℝ := (1 / 3000000 : ℝ) / L
  have hL₁ : Real.log q₁ ≤ L := Real.log_le_log (by linarith [h3 hne₁])
    (le_mul_of_one_le_right (by linarith [h3 hne₁]) (by linarith [h3 hne₂]))
  have hL₂ : Real.log q₂ ≤ L := Real.log_le_log (by linarith [h3 hne₂])
    (le_mul_of_one_le_left (by linarith [h3 hne₂]) (by linarith [h3 hne₁]))
  have hside : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 → χ ^ 2 = 1 →
      Real.log q ≤ L → (∀ σ : ℝ, 1 - c < σ → σ < 1 → LFunction χ σ ≠ 0) →
      (1 / 1530000000 : ℝ) / L ≤ ‖LFunction χ 1‖ := by
    intro q _ χ hne hq hlog hno
    have hlogq := Cslib.ForMathlib.Real.one_lt_log_of_three_le (h3 hne)
    have hc : c ≤ 1 / Real.log q :=
      (div_le_div_of_nonneg_right (by norm_num) (by linarith)).trans
        (one_div_le_one_div_of_le (by linarith) hlog)
    have hbd := LFunction_apply_one_re_ge_of_no_real_zero hne hq hno
    rw [min_eq_left hc] at hbd
    calc (1 / 1530000000 : ℝ) / L = 1 / 510 * ((1 / 3000000 : ℝ) / L) := by ring
      _ = 1 / 510 * c := rfl
      _ ≤ ‖LFunction χ 1‖ := hbd.trans (re_le_norm _)
  by_cases h1 : ∀ σ : ℝ, 1 - c < σ → σ < 1 → LFunction χ₁ σ ≠ 0
  · exact (hside hne₁ hq₁ hL₁ h1).trans (le_max_left _ _)
  · push Not at h1
    obtain ⟨β₁, hβ₁, -, hz₁⟩ := h1
    refine (hside hne₂ hq₂ hL₂ fun β₂ hβ₂ _ hz₂ ↦ ?_).trans (le_max_right _ _)
    exact absurd (two_primitive_quad_exceptional_zero_free hp₁ hp₂ hne₁ hne₂ hdiff hz₁ hz₂)
      (not_lt.mpr (le_min hβ₁.le hβ₂.le))

end MainLowerBounds

/-! ### Non-vacuity check with `ZMod.χ₈` -/

private example :
    let χ₈ : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
    χ₈ ≠ 1 ∧ χ₈ ^ 2 = 1 ∧ 0 < (LFunction χ₈ 1).re := by
  let χ₈ : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
  have hne : χ₈ ≠ 1 := fun h1 ↦ by
    have hval : ((-1 : ℤ) : ℂ) = 1 := by
      simpa [χ₈, ZMod.χ₈, MulChar.one_apply (by decide : IsUnit (3 : ZMod 8))] using
        congrArg (fun f : DirichletCharacter ℂ 8 ↦ f (3 : ZMod 8)) h1
    norm_num at hval
  have hsq : χ₈ ^ 2 = 1 := MulChar.isQuadratic_iff_sq_eq_one.mp fun x ↦ by
    rcases ZMod.isQuadratic_χ₈ (x : ZMod 8) with h | h | h <;>
      simp [χ₈, MulChar.ringHomComp_apply, h]
  exact ⟨hne, hsq, LFunction_apply_one_re_pos hne hsq⟩

end Cslib.ForMathlib.NumberTheory.DirichletL
