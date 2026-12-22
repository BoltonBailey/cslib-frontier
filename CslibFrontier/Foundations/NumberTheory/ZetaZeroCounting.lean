/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.ZetaZeros

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofStrip
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.CriticalLineDecay
import CslibFrontier.Foundations.NumberTheory.CompletedXi
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Crude Riemann Zeta Zero Counting and Kadiri Vertical-Tail Bounds

This module formalizes the vertical-strip polynomial bound for `(s - 1) * ζ(s)` across the
critical strip, supporting Jensen unit-strip zero counts (`zetaUnitStripZeroCount_le`,
`zetaZeroCount_add_one_sub_cast_le`; not stated in [Hadamard1893] or [Kadiri2005]), the global
upper-bound order `N(T) = O(T log T)` with explicit crude Jensen constant `639`
(`zetaZeroCount_le_explicit`, matching the `O(T log T)` upper-bound order in [Hadamard1893],
Part III §§36–37, pp. 211–214, without §36's `e / 4` constant or §37's lower bound), and the
qualitative `O(log (|t| + 2))` vertical-tail reciprocal-square consequence of [Kadiri2005],
§4.1.2 Lemma 4.3 (`arXiv:math/0401238v1`, pp. 23–25, with existential constant `C > 0` at cutoff
`t₀ = 1` for all `t : ℝ`, rather than Kadiri's explicit numerical/integral constants `c₃₀(0)` and
`c₃₀(t)` in Eqs. (36)–(38) or *Acta Arith.* 117(4) pp. 329–331).

## Main results

* `Cslib.ForMathlib.NumberTheory.norm_lfunctionTrivChar₁_le_on_strip`: polynomial vertical-strip
  bound `‖(s - 1) * ζ(s)‖ ≤ 92 * (4 + |s.im|) ^ 3` on `-1 / 2 ≤ s.re ≤ 9 / 2`.
* `Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount` and `zetaUnitStripZeroCount_le`:
  multiplicity-weighted zero count in `{z | 0 < z.re < 1 ∧ t ≤ z.im ≤ t + 1}` with supporting
  Jensen bound `≤ 142 * Real.log (|t| + 2)`.
* `Cslib.ForMathlib.NumberTheory.zetaZeroCount` and `zetaZeroCount_le_explicit`:
  multiplicity-weighted critical-strip zero count `N(T)` for `0 < z.im ≤ T` with crude global
  bound `(zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T` (`2 ≤ T`), increment bound
  `zetaZeroCount_add_one_sub_cast_le`, and distinct-zero bridge `ncard_riemannZetaZeros_strip_le`.
* `Cslib.ForMathlib.NumberTheory.card_divisorZeroIndex₀_box_le` and
  `Cslib.ForMathlib.NumberTheory.tsum_inv_sq_im_sub_le`: unit-box `DivisorZeroIndex₀`
  cardinality bound and qualitative Kadiri (2005) §4.1.2 Lemma 4.3 consequence
  `∑' ρ : |γ - t| ≥ 1, 1 / (γ - t) ^ 2 ≤ C * Real.log (|t| + 2)`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
* [H. Kadiri, *Une région explicite sans zéros pour la fonction ζ de Riemann*, Acta Arith.
  117(4) (2005), 303–339; arXiv:math/0401238v1][Kadiri2005]
-/

public section

open scoped Complex Real Topology
open Complex Filter Metric Cslib.ForMathlib.Complex
open Cslib.NumberTheory.DeLaValleePoussinPNT

namespace Cslib.ForMathlib.NumberTheory

/-! ## Vertical-strip polynomial bound for `(s - 1) * ζ(s)` -/

private lemma norm_riemannZeta_re_ge_three_halves_le (u : ℂ) (hu_re : 3 / 2 ≤ u.re) :
    ‖riemannZeta u‖ ≤ 4 + |u.im| := by
  have hu1 : u ≠ 1 := ne_of_apply_ne Complex.re (by rw [Complex.one_re]; linarith)
  have hbd := norm_riemannZeta_le_of_re_pos (by linarith : 0 < u.re) hu1
  have hu_sub1 : 1 / 2 ≤ ‖u - 1‖ := by
    have hre : 1 / 2 ≤ (u - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    linarith [Complex.abs_re_le_norm (u - 1), le_abs_self (u - 1).re]
  have hu_inv : ‖u - 1‖⁻¹ ≤ 2 := by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hu_sub1]
  have hu_div : ‖u‖ / u.re ≤ 1 + (2 / 3) * |u.im| := by
    have hpos : 0 < u.re := by linarith
    have hnorm : ‖u‖ ≤ u.re + |u.im| := by
      linarith [Complex.norm_le_abs_re_add_abs_im u, abs_of_pos hpos]
    have h1 : ‖u‖ / u.re ≤ (u.re + |u.im|) / u.re := div_le_div_of_nonneg_right hnorm hpos.le
    have h2 : (u.re + |u.im|) / u.re = 1 + |u.im| / u.re := by field_simp [hpos.ne']
    have h3 : |u.im| / u.re ≤ |u.im| / (3 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg u.im) (by norm_num) hu_re
    linarith
  linarith [abs_nonneg u.im]

private lemma norm_riemannZeta_neg_half_line {s : ℂ} (hs : s.re = -(1 / 2 : ℝ)) :
    ‖riemannZeta s‖ ≤ (1 + |s.im|) * (4 + |s.im|) := by
  let u : ℂ := 1 - s
  have hu_re : u.re = 3 / 2 := by rw [Complex.sub_re, Complex.one_re, hs]; norm_num
  have hu_im : u.im = -s.im := by rw [Complex.sub_im, Complex.one_im, zero_sub]
  have hu_nat : ∀ n : ℕ, u ≠ -(n : ℂ) := fun n h => by
    have hre := congrArg Complex.re h
    rw [hu_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu1 : u ≠ 1 := ne_of_apply_ne Complex.re (by rw [Complex.one_re, hu_re]; norm_num)
  have hs_fe := riemannZeta_one_sub hu_nat hu1
  rw [show 1 - u = s by dsimp [u]; ring] at hs_fe
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcpow : ‖(2 * (Real.pi : ℂ)) ^ (-u)‖ = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, hu_re]
  have hs_neg : -s = 1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (-s)]
    rw [Complex.neg_re, hs, Complex.neg_im, Complex.ofReal_neg, Complex.ofReal_neg]; norm_num
  have hgam_eq : Complex.Gamma u = -s * Complex.Gamma (-s) :=
    (show u = -s + 1 by dsimp [u]; ring) ▸ Complex.Gamma_add_one (-s)
      (ne_of_apply_ne Complex.re (by rw [Complex.neg_re, hs, Complex.zero_re]; norm_num))
  have hsnorm : ‖-s‖ ≤ 1 + |s.im| := by
    rw [norm_neg]
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hs, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h
    linarith
  have hgam_bd : ‖Complex.Gamma (-s)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |s.im| / 2)) := by
    rw [hs_neg, ← abs_neg s.im]
    exact Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_le_exp (-s.im)
  have hpi_const : 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add h2pi_pos,
      show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp [Real.pi_pos.ne']]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    simpa only [hu_im, abs_neg] using norm_cos_pi_half_mul_le_exp u
  have hzeta_u : ‖riemannZeta u‖ ≤ 4 + |s.im| := by
    simpa only [hu_im, abs_neg] using norm_riemannZeta_re_ge_three_halves_le u (by linarith)
  rw [hs_fe]
  simp only [norm_mul, Complex.norm_ofNat]
  rw [hcpow, hgam_eq, norm_mul]
  calc 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (‖-s‖ * ‖Complex.Gamma (-s)‖) *
        ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ * ‖riemannZeta u‖
      ≤ 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * ((1 + |s.im|) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |s.im| / 2)))) *
          Real.exp (Real.pi * |s.im| / 2) * (4 + |s.im|) := by gcongr
    _ = (2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-(Real.pi * |s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2)) *
          ((1 + |s.im|) * (4 + |s.im|)) := by ring
    _ ≤ 1 * 1 * ((1 + |s.im|) * (4 + |s.im|)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; gcongr
    _ = (1 + |s.im|) * (4 + |s.im|) := by ring

private lemma norm_sub_one_le_four_add_abs_im {s : ℂ} (hlo : -(1 / 2 : ℝ) ≤ s.re)
    (hhi : s.re ≤ 9 / 2) : ‖s - 1‖ ≤ 4 + |s.im| := by
  have hre : |(s - 1).re| ≤ 4 := by
    rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
  have him : |(s - 1).im| = |s.im| := by rw [Complex.sub_im, Complex.one_im, sub_zero]
  linarith [Complex.norm_le_abs_re_add_abs_im (s - 1)]

private lemma norm_lfunctionTrivChar₁_left_line {s : ℂ} (hs : s.re = -(1 / 2 : ℝ)) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ (4 + |s.im|) ^ 3 := by
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by rw [Complex.one_re]; linarith)
  have hs_sub1 := norm_sub_one_le_four_add_abs_im hs.ge (hs.le.trans (by norm_num))
  have hzeta_s := norm_riemannZeta_neg_half_line hs
  rw [LFunctionTrivChar₁_apply_of_ne_one hs1, norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖
      ≤ (4 + |s.im|) * ((1 + |s.im|) * (4 + |s.im|)) := by gcongr
    _ ≤ (4 + |s.im|) * ((4 + |s.im|) * (4 + |s.im|)) := by gcongr; linarith
    _ = (4 + |s.im|) ^ 3 := by ring

private lemma norm_lfunctionTrivChar₁_right_line {s : ℂ} (hs : s.re = 9 / 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ (4 + |s.im|) ^ 3 := by
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by rw [Complex.one_re]; linarith)
  have hzeta : ‖riemannZeta s‖ ≤ 4 + |s.im| :=
    norm_riemannZeta_re_ge_three_halves_le s (by linarith)
  have hs_sub1 := norm_sub_one_le_four_add_abs_im (by linarith) hs.le
  rw [LFunctionTrivChar₁_apply_of_ne_one hs1, norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖
      ≤ (4 + |s.im|) * (4 + |s.im|) := by gcongr
    _ ≤ (4 + |s.im|) * (4 + |s.im|) * (4 + |s.im|) :=
        le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg s.im])
    _ = (4 + |s.im|) ^ 3 := by ring

/-- Polynomial vertical-strip bound `‖LFunctionTrivChar₁ 1 s‖ ≤ 92 * (4 + |s.im|) ^ 3` on the
strip `-1 / 2 ≤ s.re ≤ 9 / 2`, proved via Phragmén–Lindelöf strip convexity from `ZetaFiniteOrder`
and boundary bounds on `Re s = -1 / 2` and `Re s = 9 / 2`. -/
theorem norm_lfunctionTrivChar₁_le_on_strip {s : ℂ} (hlo : -(1 / 2 : ℝ) ≤ s.re)
    (hhi : s.re ≤ 9 / 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ 92 * (4 + |s.im|) ^ 3 := by
  have hgrowth : ∃ M B : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) < z.re ∧ z.re < 9 / 2 →
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ M * Real.exp (B * (1 + |z.im|) ^ 2) := by
    obtain ⟨C, hCpos, hC⟩ := zeta_minus_pole_entire_growth 1 zero_lt_one
    refine ⟨1, 36 * C, fun z hz => ?_⟩
    have hz_re : |z.re| ≤ 9 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩
    have h1z : 1 + ‖z‖ ≤ 6 * (1 + |z.im|) := by
      linarith [Complex.norm_le_abs_re_add_abs_im z, abs_nonneg z.im]
    have hsq : (1 + ‖z‖) ^ (1 + (1 : ℝ)) ≤ 36 * (1 + |z.im|) ^ 2 := by
      rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h0 : 0 ≤ 1 + ‖z‖ := by positivity
      have h1 : 0 ≤ 1 + |z.im| := by positivity
      nlinarith
    rw [one_mul]
    refine (hC z).trans (Real.exp_le_exp.mpr ?_)
    calc C * (1 + ‖z‖) ^ (1 + (1 : ℝ)) ≤ C * (36 * (1 + |z.im|) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hCpos.le
      _ = 36 * C * (1 + |z.im|) ^ 2 := by ring
  have hstrip := norm_le_on_closed_strip_of_polynomial_boundary
    (a := -(1 / 2 : ℝ)) (b := 9 / 2) (r := 4) (H := 1) (k := 3)
    (by norm_num) (by norm_num)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).diffContOnCl hgrowth
    (fun z hz => by simpa using norm_lfunctionTrivChar₁_left_line hz)
    (fun z hz => by simpa using norm_lfunctionTrivChar₁_right_line hz)
    s ⟨hlo, hhi⟩
  have hconst : (2 * (1 + (9 / 2 - -(1 / 2 : ℝ)) / 4)) ^ (3 : ℕ) * 1 ≤ 92 := by norm_num
  exact hstrip.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

/-! ## Multiplicity-weighted zero counts and Jensen box bound -/

/-- Number of nontrivial zeros of `riemannZeta` (counted with multiplicity) in the unit-height
critical-strip box `{z : ℂ | 0 < z.re ∧ z.re < 1 ∧ t ≤ z.im ∧ z.im ≤ t + 1}`. -/
noncomputable def zetaUnitStripZeroCount (t : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  else 0

/-- Defining equation for `zetaUnitStripZeroCount`. -/
theorem zetaUnitStripZeroCount_def (t : ℝ) :
    zetaUnitStripZeroCount t =
      ∑ᶠ z : ℂ, if t ≤ z.im ∧ z.im ≤ t + 1 then
        (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
      else 0 := by
  unfold zetaUnitStripZeroCount
  rfl

/-- Number `N(T)` of nontrivial zeros of `riemannZeta` (counted with multiplicity) with
`0 < z.re < 1` and `0 < z.im ≤ T`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, if 0 < z.im ∧ z.im ≤ T then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  else 0

/-- Defining equation for `zetaZeroCount`. -/
theorem zetaZeroCount_def (T : ℝ) :
    zetaZeroCount T =
      ∑ᶠ z : ℂ, if 0 < z.im ∧ z.im ≤ T then
        (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
      else 0 := by
  unfold zetaZeroCount
  rfl

private lemma divisor_strip_ne_zero {z : ℂ}
    (hne : (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat ≠ 0) :
    0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
  have hz_mem : z ∈ {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1}).supportWithinDomain
      fun h => hne (by rw [h]; rfl)
  let p : DivisorZeroIndex₀ riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    ⟨z, fun h => by rw [h] at hz_mem; norm_num at hz_mem, 0, Nat.pos_of_ne_zero hne⟩
  exact ⟨hz_mem.1, hz_mem.2, divisorZeroIndex_zeta_eq_zero p⟩

private lemma finite_support_strip_box {a b : ℝ} :
    (Function.support fun z : ℂ => if a ≤ z.im ∧ z.im ≤ b then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0).Finite := by
  refine ((isCompact_Icc (a := 0) (b := 1)).reProdIm
    (isCompact_Icc (a := a) (b := b))).inter_riemannZetaZeros_finite.subset fun z hz => ?_
  rw [Function.mem_support] at hz
  split_ifs at hz with him
  · obtain ⟨h0, h1, hζ⟩ := divisor_strip_ne_zero hz
    exact ⟨⟨⟨h0.le, h1.le⟩, him⟩, hζ⟩
  · exact absurd rfl hz

private lemma finite_support_zeroCount (T : ℝ) :
    (Function.support fun z : ℂ => if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0).Finite := by
  refine ((isCompact_Icc (a := 0) (b := 1)).reProdIm
    (isCompact_Icc (a := 0) (b := max 0 T))).inter_riemannZetaZeros_finite.subset fun z hz => ?_
  rw [Function.mem_support] at hz
  split_ifs at hz with him
  · obtain ⟨h0, h1, hζ⟩ := divisor_strip_ne_zero hz
    exact ⟨⟨⟨h0.le, h1.le⟩, ⟨him.1.le, him.2.trans (le_max_right _ _)⟩⟩, hζ⟩
  · exact absurd rfl hz

/-- `zetaZeroCount T = 0` for `T ≤ 0`. -/
theorem zetaZeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zetaZeroCount T = 0 := by
  rw [zetaZeroCount_def]
  have hzero : (fun z : ℂ => if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0) = fun _ => 0 := by
    ext z; split_ifs with h <;> [linarith [h.1, h.2]; rfl]
  rw [hzero, finsum_zero]

/-- Monotonicity of `zetaZeroCount`. -/
theorem zetaZeroCount_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCount T₁ ≤ zetaZeroCount T₂ := by
  rw [zetaZeroCount_def, zetaZeroCount_def]
  refine finsum_le_finsum (finite_support_zeroCount T₁) (finite_support_zeroCount T₂) fun z => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hT⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Unit-interval increment bound `N(T + 1) - N(T) ≤ zetaUnitStripZeroCount T`. -/
theorem zetaZeroCount_add_one_sub_le (T : ℝ) :
    zetaZeroCount (T + 1) - zetaZeroCount T ≤ zetaUnitStripZeroCount T := by
  rw [Nat.sub_le_iff_le_add, add_comm (zetaUnitStripZeroCount T) (zetaZeroCount T),
    zetaZeroCount_def, zetaZeroCount_def, zetaUnitStripZeroCount_def,
    ← finsum_add_distrib (finite_support_zeroCount T) finite_support_strip_box]
  refine finsum_le_finsum (finite_support_zeroCount (T + 1))
    (((finite_support_zeroCount T).union (finite_support_strip_box (a := T) (b := T + 1))).subset
      (Function.support_add _ _)) fun z => ?_
  by_cases h1 : 0 < z.im ∧ z.im ≤ T + 1
  · by_cases h2 : 0 < z.im ∧ z.im ≤ T
    · simp only [h1, h2]; exact Nat.le_add_right _ _
    · have h3 : T ≤ z.im ∧ z.im ≤ T + 1 :=
        ⟨(lt_of_not_ge fun hle => h2 ⟨h1.1, hle⟩).le, h1.2⟩
      simp only [h1, h3]; exact Nat.le_add_left _ _
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _

private lemma boxCenter_re_im (t : ℝ) :
    (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I).re = 2 ∧
      (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I).im = t + 1 / 2 := by
  simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.im_ofNat, Complex.mul_im, zero_add, and_self]

private lemma norm_riemannZeta_two_add_ge (t : ℝ) :
    1 / 3 ≤ ‖riemannZeta (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hc_re : c.re = 2 := (boxCenter_re_im t).1
  have hc0 : c ≠ 0 := ne_of_apply_ne Complex.re (by rw [hc_re, Complex.zero_re]; norm_num)
  have hterm : ∀ n : ℕ, ‖1 / (n : ℂ) ^ c‖ = 1 / (n : ℝ) ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Complex.zero_cpow hc0, div_zero, norm_zero]
      norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_div, norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hc_re]
      norm_num
  have hs_norm : Summable (fun n : ℕ => ‖1 / (n : ℂ) ^ c‖) := by
    simp_rw [hterm]; exact hasSum_zeta_two.summable
  have hsplit_c : riemannZeta c = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by linarith), ← hs_norm.of_norm.sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Complex.zero_cpow hc0, div_zero, zero_add, Nat.cast_one,
      Complex.one_cpow, div_one]
  have hsplit_r : ∑' n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ c‖ = Real.pi ^ 2 / 6 - 1 := by
    have h := hasSum_zeta_two.tsum_eq
    rw [← hasSum_zeta_two.summable.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    norm_num at h
    simp_rw [hterm, one_div, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hs_tail : Summable (fun n : ℕ => ‖1 / ((n + 2 : ℕ) : ℂ) ^ c‖) :=
    (summable_nat_add_iff 2).mpr hs_norm
  have htail : ‖riemannZeta c - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [show riemannZeta c - 1 = ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c by linear_combination hsplit_c]
    exact (norm_tsum_le_tsum_norm hs_tail).trans_eq hsplit_r
  have hpi_bd : Real.pi ^ 2 / 6 - 1 < 2 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have htri := norm_sub_le (riemannZeta c) (riemannZeta c - 1)
  rw [sub_sub_cancel, norm_one] at htri
  linarith

private lemma norm_lfunctionTrivChar₁_center_ge (t : ℝ) :
    1 / 3 ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hc_re : c.re = 2 := (boxCenter_re_im t).1
  have hc1 : c ≠ 1 := ne_of_apply_ne Complex.re (by rw [hc_re, Complex.one_re]; norm_num)
  have hc1_ge : 1 ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by rw [Complex.sub_re, Complex.one_re, hc_re]; norm_num
    simpa only [hre, abs_one] using Complex.abs_re_le_norm (c - 1)
  rw [LFunctionTrivChar₁_apply_of_ne_one hc1, norm_mul]
  exact le_trans (by norm_num)
    (mul_le_mul hc1_ge (norm_riemannZeta_two_add_ge t) (by norm_num) (norm_nonneg _))

private lemma unit_strip_box_subset_closedBall {t : ℝ} {z : ℂ} (hz0 : 0 < z.re)
    (hz1 : z.re < 1) (ht0 : t ≤ z.im) (ht1 : z.im ≤ t + 1) :
    z ∈ Metric.closedBall (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) |(11 / 5 : ℝ)| := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨hc_re, hc_im⟩ := boxCenter_re_im t
  rw [abs_of_pos (by norm_num), Metric.mem_closedBall, Complex.dist_eq]
  have hre : (z - c).re ^ 2 ≤ 4 := by rw [Complex.sub_re, hc_re]; nlinarith
  have him : (z - c).im ^ 2 ≤ 1 / 4 := by rw [Complex.sub_im, hc_im]; nlinarith
  have hns : ‖z - c‖ ^ 2 ≤ (11 / 5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; linarith
  nlinarith [norm_nonneg (z - c)]

private lemma analyticOnNhd_lfunctionTrivChar₁ (S : Set ℂ) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) S :=
  (analyticOnNhd_univ_iff_differentiable.mpr
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).mono (Set.subset_univ _)

private lemma divisor_lfunctionTrivChar₁_eq_strip {c : ℂ} {r : ℝ} {z : ℂ}
    (hzU : 0 < z.re ∧ z.re < 1) (hzB : z ∈ Metric.closedBall c |r|) :
    ((MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat : ℤ) =
      MeromorphicOn.divisor (DirichletCharacter.LFunctionTrivChar₁ 1)
        (Metric.closedBall c |r|) z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hana_zeta := analyticOnNhd_riemannZeta_strip
  have hana_L := analyticOnNhd_lfunctionTrivChar₁ (Metric.closedBall c |r|)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hzU; norm_num at hzU
  have heq : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 z] (fun w => w - 1) * riemannZeta :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun w hw =>
      LFunctionTrivChar₁_apply_of_ne_one fun h => by
        simp only [U, Set.mem_ofPred_eq, h] at hw; norm_num at hw⟩
  have hmul := meromorphicOrderAt_mul_of_ne_zero (g := fun w : ℂ => w - 1)
    (f := riemannZeta) (x := z) (by fun_prop) hz1
  rw [MeromorphicOn.divisor_apply hana_L.meromorphicOn hzB,
    meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds), hmul,
    ← MeromorphicOn.divisor_apply hana_zeta.meromorphicOn hzU]
  exact Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana_zeta z)

private lemma zetaUnitStripZeroCount_le_divisor_sum (t : ℝ) :
    (zetaUnitStripZeroCount t : ℝ) ≤
      (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunctionTrivChar₁ 1)
        (Metric.closedBall (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) |(11 / 5 : ℝ)|) u : ℤ) := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hana_fr := analyticOnNhd_lfunctionTrivChar₁ (Metric.closedBall c |(11 / 5 : ℝ)|)
  let g : ℂ → ℕ := fun z => if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfin_g := finite_support_strip_box (a := t) (b := t + 1)
  have hfin_f : (Function.support (MeromorphicOn.divisor
      (DirichletCharacter.LFunctionTrivChar₁ 1) (Metric.closedBall c |(11 / 5 : ℝ)|))).Finite :=
    hana_fr.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall c |(11 / 5 : ℝ)|) Set.Subset.rfl
  have hfin_gz : (Function.support fun z => (g z : ℤ)).Finite := hfin_g.subset fun z hz => by
    simp only [Function.mem_support, ne_eq, Int.natCast_eq_zero] at hz
    exact hz
  have hcast : (zetaUnitStripZeroCount t : ℤ) = ∑ᶠ z, (g z : ℤ) := by
    rw [zetaUnitStripZeroCount_def]
    exact (Nat.castAddMonoidHom ℤ).map_finsum hfin_g
  rw [← Int.cast_natCast (zetaUnitStripZeroCount t), hcast]
  refine Int.cast_le.mpr (finsum_le_finsum hfin_gz hfin_f fun z => ?_)
  by_cases hz : g z = 0
  · rw [hz, Nat.cast_zero]; exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana_fr z
  · have him : t ≤ z.im ∧ z.im ≤ t + 1 := by
      by_contra hnot; exact hz (by simp only [g, hnot, ↓reduceIte])
    obtain ⟨hz0, hz1, _⟩ := divisor_strip_ne_zero
      (by simpa only [g, him, and_self, ↓reduceIte] using hz)
    simpa only [g, him, and_self, ↓reduceIte] using
      (divisor_lfunctionTrivChar₁_eq_strip (c := c) (r := (11 / 5 : ℝ))
        ⟨hz0, hz1⟩ (unit_strip_box_subset_closedBall hz0 hz1 him.1 him.2)).le

private lemma jensen_log_ratio_le (t : ℝ) :
    Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) / Real.log ((5 / 2) / (11 / 5)) ≤
      142 * Real.log (|t| + 2) := by
  have ht2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hlog2_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith)
  have hden_ge : 3 / 25 ≤ Real.log ((5 / 2 : ℝ) / (11 / 5)) := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 25)
    rw [show ((5 / 2 : ℝ) / (11 / 5)) = (22 / 25)⁻¹ by norm_num, Real.log_inv]; linarith
  have harg : 92 * (|t| + 7) ^ 3 / (1 / 3) ≤ (|t| + 2) ^ (17 : ℕ) := by
    have hpow14 : (12000 : ℝ) ≤ (|t| + 2) ^ (14 : ℕ) :=
      (by norm_num : (12000 : ℝ) ≤ 2 ^ 14).trans (pow_le_pow_left₀ (by norm_num) ht2 14)
    calc 92 * (|t| + 7) ^ 3 / (1 / 3)
        ≤ 92 * ((7 / 2) * (|t| + 2)) ^ 3 / (1 / 3) := by gcongr; linarith [abs_nonneg t]
      _ ≤ (|t| + 2) ^ (14 : ℕ) * (|t| + 2) ^ 3 := by
        nlinarith [pow_nonneg (by linarith : 0 ≤ |t| + 2) 3]
      _ = (|t| + 2) ^ (17 : ℕ) := by ring
  have hnum : Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) ≤ 17 * Real.log (|t| + 2) :=
    (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num)
  calc Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) / Real.log ((5 / 2) / (11 / 5))
      ≤ (17 * Real.log (|t| + 2)) / (3 / 25) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
    _ ≤ 142 * Real.log (|t| + 2) := by nlinarith

/-- Supporting Jensen/Phragmén–Lindelöf unit-strip zero bound (not stated in [Hadamard1893] or
[Kadiri2005]): `(zetaUnitStripZeroCount t : ℝ) ≤ 142 * Real.log (|t| + 2)` for all `t : ℝ`. -/
theorem zetaUnitStripZeroCount_le (t : ℝ) :
    (zetaUnitStripZeroCount t : ℝ) ≤ 142 * Real.log (|t| + 2) := by
  let f := DirichletCharacter.LFunctionTrivChar₁ 1
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  let r : ℝ := 11 / 5
  let R : ℝ := 5 / 2
  let M : ℝ := 92 * (|t| + 7) ^ 3
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ |t| + 7 := by linarith [abs_nonneg t]
    nlinarith [pow_nonneg (by positivity : 0 ≤ |t| + 7) 2]
  have hfc_ge : 1 / 3 ≤ ‖f c‖ := norm_lfunctionTrivChar₁_center_ge t
  have hfc_ne : f c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hfc_ge; norm_num at hfc_ge
  have hbound : ∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M := fun z hz => by
    rw [abs_of_pos (by norm_num : 0 < R), Metric.mem_sphere, Complex.dist_eq] at hz
    have hre : |z.re - 2| ≤ 5 / 2 := by simpa [c] using (Complex.abs_re_le_norm (z - c)).trans hz.le
    have him : |z.im - (t + 1 / 2)| ≤ 5 / 2 := by
      simpa [c] using (Complex.abs_im_le_norm (z - c)).trans hz.le
    have him_bd : 4 + |z.im| ≤ |t| + 7 := by
      linarith [abs_sub_abs_le_abs_sub z.im (t + 1 / 2), abs_add_le t (1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (norm_lfunctionTrivChar₁_le_on_strip (by linarith [(abs_le.mp hre).1])
      (by linarith [(abs_le.mp hre).2])).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_bd 3) (by norm_num))
  have hjensen := (analyticOnNhd_lfunctionTrivChar₁ (Metric.closedBall c |R|)).sum_divisor_le
    (c := c) (r := r) (R := R) (M := M) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num) hM1 hfc_ne hbound
  have hlog_num : Real.log (M / ‖f c‖) ≤ Real.log (M / (1 / 3)) := Real.log_le_log
    (div_pos (by positivity) (norm_pos_iff.mpr hfc_ne))
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfc_ge)
  have hjensen' : ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |r|) u : ℤ) : ℝ) ≤
      Real.log (M / (1 / 3)) / Real.log (R / r) :=
    hjensen.trans (div_le_div_of_nonneg_right hlog_num (Real.log_pos (by norm_num [R, r])).le)
  exact ((zetaUnitStripZeroCount_le_divisor_sum t).trans hjensen').trans (jensen_log_ratio_le t)

/-! ## Global zero-counting bound `N(T) ≪ T log T` -/

/-- Supporting Jensen increment bound (not stated in [Hadamard1893] or [Kadiri2005]):
`N(T + 1) - N(T) ≤ 284 * Real.log T` for `2 ≤ T`. -/
theorem zetaZeroCount_add_one_sub_cast_le {T : ℝ} (hT : 2 ≤ T) :
    (zetaZeroCount (T + 1) : ℝ) - (zetaZeroCount T : ℝ) ≤ 284 * Real.log T := by
  have hmono : zetaZeroCount T ≤ zetaZeroCount (T + 1) := zetaZeroCount_mono (by linarith)
  have hsub_real : (zetaZeroCount (T + 1) : ℝ) - (zetaZeroCount T : ℝ) ≤
      (zetaUnitStripZeroCount T : ℝ) := by
    rw [← Nat.cast_sub hmono]
    exact_mod_cast zetaZeroCount_add_one_sub_le T
  have hbox := zetaUnitStripZeroCount_le T
  rw [abs_of_nonneg (by linarith)] at hbox
  have hlog_bd : Real.log (T + 2) ≤ 2 * Real.log T := by
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  linarith

private lemma zetaZeroCount_le_ceil_sum (T : ℝ) :
    zetaZeroCount T ≤ ∑ k ∈ Finset.range (Nat.ceil T), zetaUnitStripZeroCount k := by
  rw [zetaZeroCount_def]
  let gT : ℂ → ℕ := fun z => if 0 < z.im ∧ z.im ≤ T then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  let gB : ℕ → ℂ → ℕ := fun k z => if (k : ℝ) ≤ z.im ∧ z.im ≤ (k : ℝ) + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfinT := finite_support_zeroCount T
  rw [finsum_eq_sum _ hfinT]
  have hpt : ∀ z ∈ hfinT.toFinset, gT z ≤ ∑ k ∈ Finset.range (Nat.ceil T), gB k z := fun z hz => by
    have him : 0 < z.im ∧ z.im ≤ T := by
      by_contra hnot; exact (hfinT.mem_toFinset.mp hz) (by simp only [hnot, ↓reduceIte])
    let k : ℕ := Nat.ceil z.im - 1
    have hk_pos : 1 ≤ Nat.ceil z.im := Nat.ceil_pos.mpr him.1
    have hk_lt : k < Nat.ceil T := by have := Nat.ceil_mono him.2; omega
    have hk_lo : (k : ℝ) ≤ z.im := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; linarith [Nat.ceil_lt_add_one him.1.le]
    have hk_hi : z.im ≤ (k : ℝ) + 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_add_cancel]; exact Nat.le_ceil z.im
    have hsingle : gT z ≤ gB k z := by
      simp only [gT, gB, him, hk_lo, hk_hi, and_self, ↓reduceIte, le_rfl]
    exact hsingle.trans (Finset.single_le_sum (f := fun i => gB i z) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk_lt))
  calc ∑ z ∈ hfinT.toFinset, gT z
      ≤ ∑ z ∈ hfinT.toFinset, ∑ k ∈ Finset.range (Nat.ceil T), gB k z := Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range (Nat.ceil T), ∑ z ∈ hfinT.toFinset, gB k z := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (Nat.ceil T), zetaUnitStripZeroCount k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfinB := finite_support_strip_box (a := (k : ℝ)) (b := (k : ℝ) + 1)
        rw [zetaUnitStripZeroCount_def, finsum_eq_sum _ hfinB]
        exact Finset.sum_le_sum_of_ne_zero fun z _ hz => hfinB.mem_toFinset.mpr hz

/-- Explicit crude zero-counting upper bound `(zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T` for
all `2 ≤ T`. Establishes the `O(T log T)` upper-bound order of [Hadamard1893], Part III §§36–37
(pp. 211–214, eqs. (51)–(52) in §36 and summary on p. 214) via Jensen's formula with crude
constant `639` (neither Hadamard's §36 `e / 4` constant, §37's lower bound, nor Backlund's sharp
estimate from the unnumbered display on p. 24 and [Kadiri2005]'s derived sandwich
`N₂(u) ≤ N(u) ≤ N₁(u)` in eq. (33) on p. 24). -/
theorem zetaZeroCount_le_explicit {T : ℝ} (hT : 2 ≤ T) :
    (zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hceil_le : (Nat.ceil T : ℝ) ≤ (3 / 2) * T := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T)]
  have hterm : ∀ k ∈ Finset.range (Nat.ceil T),
      (zetaUnitStripZeroCount k : ℝ) ≤ 426 * Real.log T := fun k hk => by
    have hk_le_T : (k : ℝ) ≤ T := (Nat.lt_ceil.mp (Finset.mem_range.mp hk)).le
    have hbd := zetaUnitStripZeroCount_le (k : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hbd
    have hlog_k : Real.log ((k : ℝ) + 2) ≤ 2 * Real.log T := by
      calc Real.log ((k : ℝ) + 2) ≤ Real.log (T ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    linarith
  calc (zetaZeroCount T : ℝ)
      ≤ ∑ k ∈ Finset.range (Nat.ceil T), (zetaUnitStripZeroCount k : ℝ) := by
        exact_mod_cast zetaZeroCount_le_ceil_sum T
    _ ≤ ∑ _k ∈ Finset.range (Nat.ceil T), (426 * Real.log T) := Finset.sum_le_sum hterm
    _ = (Nat.ceil T : ℝ) * (426 * Real.log T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((3 / 2) * T) * (426 * Real.log T) := by gcongr
    _ = 639 * T * Real.log T := by ring

private lemma analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hζ : riemannZeta z = 0) :
    analyticOrderAt riemannZeta z ≠ ⊤ := fun htop => by
  have h1 : ∀ᶠ w in 𝓝[≠] z, riemannZeta w = 0 :=
    (analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ w in 𝓝[≠] z, riemannZeta w ≠ 0 :=
    Filter.inf_principal_eq_bot.mp (isDiscrete_iff_nhdsNE.mp isDiscrete_riemannZetaZeros z hζ)
  obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
  exact hw2 hw1

/-- Distinct critical-strip zero cardinality is bounded by the multiplicity-weighted `N(T)`. -/
theorem ncard_riemannZetaZeros_strip_le (T : ℝ) :
    ({z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T} ∩ riemannZetaZeros).ncard ≤
      zetaZeroCount T := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  let S_set : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T} ∩ riemannZetaZeros
  have hfin_set : S_set.Finite :=
    ((isCompact_Icc (a := 0) (b := 1)).reProdIm
      (isCompact_Icc (a := 0) (b := max 0 T))).inter_riemannZetaZeros_finite.subset
      fun z ⟨⟨h0, h1, h2, h3⟩, hz⟩ => ⟨⟨⟨h0.le, h1.le⟩, ⟨h2.le, h3.trans (le_max_right _ _)⟩⟩, hz⟩
  rw [zetaZeroCount_def, Set.ncard_eq_toFinset_card S_set hfin_set]
  have hfin_supp := finite_support_zeroCount T
  rw [finsum_eq_sum _ hfin_supp]
  have hana := analyticOnNhd_riemannZeta_strip
  have hpt : ∀ z ∈ hfin_set.toFinset,
      1 ≤ (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) := by
    intro z hz
    rcases hfin_set.mem_toFinset.mp hz with ⟨⟨hz0, hz1, hz2, hz3⟩, hζ⟩
    simp only [hz2, hz3, and_self, ↓reduceIte]
    rw [divisor_eq_analyticOrderNatAt hana ⟨hz0, hz1⟩]
    have hpos : 0 < analyticOrderAt riemannZeta z :=
      pos_iff_ne_zero.mpr ((hana z ⟨hz0, hz1⟩).analyticOrderAt_ne_zero.mpr hζ)
    rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top hζ), Nat.cast_pos] at hpos
    exact hpos
  have hsub : hfin_set.toFinset ⊆ hfin_supp.toFinset := fun z hz =>
    hfin_supp.mem_toFinset.mpr (Nat.ne_of_gt (hpt z hz))
  calc hfin_set.toFinset.card = ∑ _z ∈ hfin_set.toFinset, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ z ∈ hfin_set.toFinset,
          (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ z ∈ hfin_supp.toFinset,
          (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) :=
          Finset.sum_le_sum_of_subset hsub

/-! ## Kadiri (2005) Lemma 4.3 vertical-tail reciprocal-square bound -/

/-- Multiplicity-counted cardinality of a finite set of `DivisorZeroIndex₀` entries lying in a
unit-height box `[t, t + 1]` is bounded by `zetaUnitStripZeroCount t`. -/
theorem card_divisorZeroIndex₀_box_le (t : ℝ)
    (F : Finset (DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}))
    (hF : ∀ p ∈ F, t ≤ p.val.im ∧ p.val.im ≤ t + 1) :
    F.card ≤ zetaUnitStripZeroCount t := by
  classical
  let g : ℂ → ℕ := fun z => if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfin := finite_support_strip_box (a := t) (b := t + 1)
  let T_fin : Finset (Σ z : ℂ, ℕ) :=
    hfin.toFinset.sigma fun z => Finset.range (MeromorphicOn.divisor riemannZeta
      {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  let φ : DivisorZeroIndex₀ riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} → Σ z : ℂ, ℕ :=
    fun p => ⟨p.val, p.idx⟩
  have h_maps : ∀ p ∈ F, φ p ∈ T_fin := fun p hp => by
    have him := hF p hp
    have hpos := p.divisor_pos
    have hne : g p.val ≠ 0 := by dsimp [g]; split_ifs; omega
    exact Finset.mem_sigma.mpr ⟨hfin.mem_toFinset.mpr hne, Finset.mem_range.mpr p.idx_lt⟩
  have h_inj : Set.InjOn φ F := fun _ _ _ _ h => by
    obtain ⟨hval, hidx⟩ := Sigma.ext_iff.mp h
    exact DivisorZeroIndex₀.ext hval (eq_of_heq hidx)
  have hcard : F.card ≤ T_fin.card := Finset.card_le_card_of_injOn φ h_maps h_inj
  rw [Finset.card_sigma] at hcard
  rw [zetaUnitStripZeroCount_def, finsum_eq_sum _ hfin]
  refine hcard.trans_eq (Finset.sum_congr rfl fun z hz => ?_)
  have him : t ≤ z.im ∧ z.im ≤ t + 1 := by
    by_contra hnot; exact (hfin.mem_toFinset.mp hz) (by simp only [hnot, ↓reduceIte])
  rw [Finset.card_range]
  simp only [him, and_self, ↓reduceIte]

private lemma summable_log_add_four_div_sq :
    Summable (fun k : ℕ => Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by
  have hs32 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr
          (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    exact h.congr fun k => (Real.rpow_neg (by positivity) (3 / 2 : ℝ)).symm
  refine (hs32.mul_left 4).of_nonneg_of_le
    (fun k => div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)) fun k => ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ((k : ℝ) + 4) ≤ 4 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ (k : ℝ) + 4)
      (by norm_num : 0 < (1 / 2 : ℝ))
    have h2 : ((k : ℝ) + 4) ^ (1 / 2 : ℝ) ≤ (4 * ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hk1.le, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by norm_num] at h2
    linarith
  calc Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2
      ≤ (4 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ 2 := by gcongr
    _ = 4 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub hk1]; norm_num

private lemma tail_floor_bounds {x t : ℝ} {k : ℕ} (hx : 1 ≤ |x - t|)
    (hk : k = Nat.floor |x - t| - 1) :
    (k : ℝ) + 1 ≤ |x - t| ∧ |x - t| < (k : ℝ) + 2 := by
  have hfl : 1 ≤ Nat.floor |x - t| := Nat.le_floor (by rwa [Nat.cast_one])
  have h1 : (k : ℝ) + 1 = (Nat.floor |x - t| : ℝ) := by
    rw [hk, Nat.cast_sub hfl, Nat.cast_one, sub_add_cancel]
  exact ⟨h1 ▸ Nat.floor_le (abs_nonneg _),
    (by linarith : (Nat.floor |x - t| : ℝ) + 1 = (k : ℝ) + 2) ▸ Nat.lt_floor_add_one _⟩

private lemma kadiri_tail_half_card_le (t : ℝ) (k : ℕ) (pos : Bool)
    (G : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|})
    (hG : ∀ p ∈ G, k = Nat.floor |p.val.val.im - t| - 1 ∧ pos = decide (t ≤ p.val.val.im)) :
    G.card ≤ zetaUnitStripZeroCount (if pos then t + (k + 1) else t - (k + 2)) := by
  classical
  refine (Finset.card_image_of_injective G Subtype.coe_injective).symm.trans_le
    (card_divisorZeroIndex₀_box_le _ (G.image Subtype.val) fun p hp => ?_)
  obtain ⟨q, hqG, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hqk, hqt⟩ := hG q hqG
  obtain ⟨hlo, hhi⟩ := tail_floor_bounds q.property hqk
  cases pos
  · have hlt : q.val.val.im < t := lt_of_not_ge fun hle => by
      rw [decide_eq_true hle] at hqt; exact Bool.false_ne_true hqt
    rw [abs_of_neg (sub_neg.mpr hlt)] at hlo hhi
    simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
  · have hle : t ≤ q.val.val.im := of_decide_eq_true hqt.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlo hhi
    simp only [↓reduceIte]; constructor <;> linarith

private lemma zetaUnitStripZeroCount_shift_le (t u : ℝ) {k : ℕ} (hu : |u| ≤ (k : ℝ) + 2) :
    (zetaUnitStripZeroCount (t + u) : ℝ) ≤
      142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) := by
  refine (zetaUnitStripZeroCount_le (t + u)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have htri : |t + u| ≤ |t| + |u| := abs_add_le t u
  nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k]

private lemma kadiri_tail_slice_bound (t : ℝ) (k : ℕ)
    (F : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|}) :
    ∑ p ∈ F with k = Nat.floor |p.val.val.im - t| - 1, 1 / (p.val.val.im - t) ^ 2 ≤
      2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 := by
  classical
  let G := F.filter fun p => k = Nat.floor |p.val.val.im - t| - 1
  let G_pos := G.filter fun p => t ≤ p.val.val.im
  let G_neg := G.filter fun p => ¬ t ≤ p.val.val.im
  have hterm : ∀ p ∈ G, 1 / (p.val.val.im - t) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun p hp => by
    have hcast := (tail_floor_bounds p.property (Finset.mem_filter.mp hp).2).1
    rw [← sq_abs (p.val.val.im - t)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hcast 2)
  have hcard_pos : (G_pos.card : ℝ) ≤ (zetaUnitStripZeroCount (t + (k + 1)) : ℝ) := by
    exact_mod_cast kadiri_tail_half_card_le t k true G_pos fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
        (decide_eq_true (Finset.mem_filter.mp hp).2).symm⟩
  have hcard_neg : (G_neg.card : ℝ) ≤ (zetaUnitStripZeroCount (t - (k + 2)) : ℝ) := by
    exact_mod_cast kadiri_tail_half_card_le t k false G_neg fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
        (decide_eq_false (Finset.mem_filter.mp hp).2).symm⟩
  have hlog_pos := zetaUnitStripZeroCount_shift_le t ((k : ℝ) + 1) (k := k)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hlog_neg := zetaUnitStripZeroCount_shift_le t (-((k : ℝ) + 2)) (k := k)
    (by rw [abs_neg, abs_of_nonneg (by positivity)])
  have hsplit_sum : ∑ p ∈ G, 1 / (p.val.val.im - t) ^ 2 ≤ (G.card : ℝ) / ((k : ℝ) + 1) ^ 2 :=
    (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv])
  have hcard_split : (G.card : ℝ) = (G_pos.card : ℝ) + (G_neg.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := G)
      (p := fun p => t ≤ p.val.val.im)).symm
  rw [show t + -((k : ℝ) + 2) = t - ((k : ℝ) + 2) by ring] at hlog_neg
  exact hsplit_sum.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

private lemma kadiri_tail_finset_sum_le :
    ∃ C > 0, ∀ (t : ℝ)
      (F : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
        1 ≤ |p.val.im - t|}),
      ∑ p ∈ F, 1 / (p.val.val.im - t) ^ 2 ≤ C * Real.log (|t| + 2) := by
  let S_log := ∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2
  have hSlog_nonneg : 0 ≤ S_log :=
    tsum_nonneg fun k => div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨284 * ((Real.pi ^ 2 / 6) + S_log / Real.log 2) + 1, by positivity, fun t F => ?_⟩
  let K : ℕ := F.sup (fun p => Nat.floor |p.val.val.im - t|) + 1
  have hmaps : ∀ p ∈ F, (Nat.floor |p.val.val.im - t| - 1) ∈ Finset.range K := fun p hp =>
    Finset.mem_range.mpr (by
      have := Finset.le_sup (f := fun q => Nat.floor |q.val.val.im - t|) hp; omega)
  have hslice : ∑ p ∈ F, 1 / (p.val.val.im - t) ^ 2 ≤
      ∑ k ∈ Finset.range K,
        2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => 1 / (p.val.val.im - t) ^ 2)]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [eq_comm] using kadiri_tail_slice_bound t k F
  have hs2 : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hsplit : ∑ k ∈ Finset.range K,
      2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 =
      284 * (Real.log (|t| + 2) * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 +
        ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by
    have h1 : ∀ k : ℕ, 2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) /
        ((k : ℝ) + 1) ^ 2 =
        284 * Real.log (|t| + 2) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
          284 * (Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsum1 := sum_le_hasSum (Finset.range K) (fun _ _ => by positivity) hs2
  have hsum2 : ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2 ≤ S_log :=
    summable_log_add_four_div_sq.sum_le_tsum (Finset.range K)
      fun _ _ => div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)
  have hlog_t : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hSlog_le : S_log ≤ (S_log / Real.log 2) * Real.log (|t| + 2) := by
    rw [show (S_log / Real.log 2) * Real.log (|t| + 2) =
      S_log * (Real.log (|t| + 2) / Real.log 2) by ring]
    exact le_mul_of_one_le_right hSlog_nonneg ((one_le_div hlog2_pos).mpr hlog_t)
  rw [hsplit] at hslice
  nlinarith [lt_of_lt_of_le hlog2_pos hlog_t]

/-- [Kadiri2005], §4.1.2 Lemma 4.3 (`arXiv:math/0401238v1`, pp. 23–25): qualitative
`O(log (|t| + 2))` vertical-tail reciprocal-square bound over all nontrivial zeros of `ζ` with
`|γ - t| ≥ 1` (formalizing the `O(log t)` asymptotic consequence on p. 25 at cutoff `t₀ = 1` for
all `t : ℝ` with an existential constant `C > 0`, rather than Kadiri's explicit numerical/integral
bounds `c₃₀(0)` and `c₃₀(t)` in Eqs. (36)–(38) or *Acta Arith.* 117(4) pp. 329–331). -/
theorem tsum_inv_sq_im_sub_le :
    ∃ C > 0, ∀ t : ℝ,
      Summable (fun p : {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
        1 ≤ |p.val.im - t|} => 1 / (p.val.val.im - t) ^ 2) ∧
      ∑' p : {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
        1 ≤ |p.val.im - t|}, 1 / (p.val.val.im - t) ^ 2 ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hbd⟩ := kadiri_tail_finset_sum_le
  exact ⟨C, hC, fun t =>
    ⟨summable_of_sum_le (fun _ => by positivity) (hbd t),
     Real.tsum_le_of_sum_le (fun _ => by positivity) (hbd t)⟩⟩

end Cslib.ForMathlib.NumberTheory

end
