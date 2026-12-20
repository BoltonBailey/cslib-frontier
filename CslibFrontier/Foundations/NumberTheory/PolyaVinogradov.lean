/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Fourier.ZMod -- shake: keep
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar -- shake: keep
import Mathlib.NumberTheory.ArithmeticFunction.Moebius -- shake: keep
import Mathlib.NumberTheory.DirichletCharacter.Bounds -- shake: keep
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting Pólya–Vinogradov Character-Sum Bounds

Intermediate/supporting explicit character-sum bounds for non-principal Dirichlet characters
`χ : DirichletCharacter ℂ q` (`q ≥ 1`) over finite integer intervals, tracked under `#17957`
(downstream number-theory consumers, firsthand primary-source verification,
`CslibFrontierResults/` registration, and shared `ZMod` Fourier extraction).

## Main results

* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le_of_isPrimitive_add`: explicit
  two-term `2 / π`-leading-constant bound
  `‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ (2 / π) * √q * log q + (2 / 3) * √q` for primitive
  `χ ≠ 1` (tighter than `√q * log q` for `q ≥ 7`).
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le_of_isPrimitive`: single-term
  bound `‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ √q * log q` for primitive `χ ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le`: general bound
  `‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ 2 * √q * log q` for arbitrary non-principal `χ ≠ 1` via
  conductor reduction and `r = q / χ.conductor` divisor sieving.

## References

* G. Pólya, *Über die Verteilung der quadratischen Reste und Nichtreste* [Polya1918] (supporting
  topic-level reference; primary text not inspected, tracked under `#17957`).
* I. M. Vinogradov, *Sur la distribution des résidus et des non-résidus des puissances*
  [Vinogradov1918] (supporting topic-level reference for prime moduli; primary text not inspected,
  tracked under `#17957`).
* H. Davenport, *Multiplicative Number Theory* [Davenport2000] (topic-level background).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.PolyaVinogradov

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

/-! ### Exponential-sum and trigonometric bounds on `ZMod q` -/

private theorem pi_mul_div_le_pi_div_two {q r : ℕ} [NeZero q] (hrq : 2 * r ≤ q) :
    Real.pi * r / q ≤ Real.pi / 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [div_le_div_iff₀ hq_pos two_pos, mul_assoc]
  have h2r : (r : ℝ) * 2 ≤ q := by exact_mod_cast (by omega : r * 2 ≤ q)
  exact mul_le_mul_of_nonneg_left h2r Real.pi_pos.le

private theorem inv_sin_sub_inv_le {θ : ℝ} (h0 : 0 < θ) (hpi : θ ≤ Real.pi / 2) :
    (Real.sin θ)⁻¹ - θ⁻¹ ≤ Real.pi ^ 2 / 24 := by
  have hmul : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin h0.le hpi
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hmul
  have hcube : θ - Real.sin θ ≤ θ ^ 3 / 6 := by
    have := Real.sin_ge_sub_cube h0.le
    linarith
  have hsub : (Real.sin θ)⁻¹ - θ⁻¹ = (θ - Real.sin θ) / (θ * Real.sin θ) := by field_simp
  rw [hsub]
  calc (θ - Real.sin θ) / (θ * Real.sin θ)
      ≤ (θ ^ 3 / 6) / (θ * (2 / Real.pi * θ)) := by gcongr
    _ = Real.pi / 12 * θ := by
        have hθ : θ ≠ 0 := h0.ne'
        field_simp
        ring
    _ ≤ Real.pi / 12 * (Real.pi / 2) := by gcongr
    _ = Real.pi ^ 2 / 24 := by ring

private theorem norm_sum_Icc_stdAddChar_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      2 / ‖(1 : ℂ) - ZMod.stdAddChar a‖ := by
  set L : ℕ := (N + 1 - M).toNat
  have hsum :
      ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (a * (n : ZMod q)) =
        ZMod.stdAddChar (a * (M : ZMod q)) * ∑ k ∈ Finset.range L, (ZMod.stdAddChar a) ^ k := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.Embedding.trans_apply, addLeftEmbedding_apply, Nat.castEmbedding_apply]
    push_cast
    rw [mul_add, ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, mul_comm (k : ZMod q) a]
  rw [hsum, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  have hne : (1 : ℂ) - ZMod.stdAddChar a ≠ 0 := sub_ne_zero.mpr <| Ne.symm fun h =>
    ha (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  rw [le_div_iff₀' (norm_pos_iff.mpr hne), ← norm_mul, mul_comm, geom_sum_mul_neg]
  calc ‖(1 : ℂ) - (ZMod.stdAddChar a) ^ L‖
      ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar a ^ L‖ := norm_sub_le _ _
    _ = 1 + ‖(ZMod.stdAddChar a : ℂ)‖ ^ L := by rw [norm_one, norm_pow]
    _ = 2 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]; norm_num

private theorem norm_one_sub_stdAddChar_eq_two_sin {q : ℕ} [NeZero q] {r : ℕ}
    (hrq : 2 * r ≤ q) :
    ‖(1 : ℂ) - ZMod.stdAddChar (r : ZMod q)‖ = 2 * Real.sin (Real.pi * r / q) := by
  set θ : ℝ := Real.pi * r / q
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := pi_mul_div_le_pi_div_two hrq
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (hθ_le.trans (by linarith [Real.pi_pos]))
  have hcoe := ZMod.stdAddChar_coe (N := q) (r : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at hcoe
  have harg : (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) / (q : ℂ) =
      Complex.I * ((2 * θ : ℝ) : ℂ) := by
    dsimp only [θ]
    push_cast
    ring
  rw [norm_sub_rev, hcoe, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * θ / 2 = θ by ring, Real.norm_of_nonneg (mul_nonneg zero_le_two hsin_nn)]

private theorem inv_norm_one_sub_stdAddChar_le {q : ℕ} [NeZero q] {r : ℕ}
    (hr0 : 0 < r) (hrq : 2 * r ≤ q) (b : Bool) :
    ‖(1 : ℂ) - ZMod.stdAddChar (if b then (r : ZMod q) else -(r : ZMod q))‖⁻¹ ≤
      (q : ℝ) / (2 * Real.pi * r) + Real.pi ^ 2 / 48 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  set θ : ℝ := Real.pi * r / q
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := pi_mul_div_le_pi_div_two hrq
  have hnorm_eq : ‖(1 : ℂ) - ZMod.stdAddChar (if b then (r : ZMod q) else -(r : ZMod q))‖ =
      2 * Real.sin θ := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hconj : star ((1 : ℂ) - ZMod.stdAddChar (r : ZMod q)) =
          (1 : ℂ) - ZMod.stdAddChar (-(r : ZMod q)) := by
        rw [star_sub, star_one, ← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
      rw [← hconj, norm_star]
      exact norm_one_sub_stdAddChar_eq_two_sin hrq
    · simp only [↓reduceIte]
      exact norm_one_sub_stdAddChar_eq_two_sin hrq
  rw [hnorm_eq, mul_inv, ← div_eq_inv_mul]
  have hsin_bd := inv_sin_sub_inv_le hθ_pos hθ_le
  have hθ_inv : θ⁻¹ = (q : ℝ) / (Real.pi * r) := by
    dsimp only [θ]
    rw [inv_div]
  rw [show (q : ℝ) / (2 * Real.pi * r) = θ⁻¹ / 2 by rw [hθ_inv]; ring]
  linarith

private theorem erase_zero_subset_pm (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (ZMod q)).erase 0 ⊆
      ((Finset.Icc 1 (q / 2)) ×ˢ (Finset.univ : Finset Bool)).image
        (fun rb : ℕ × Bool => if rb.2 then (rb.1 : ZMod q) else -(rb.1 : ZMod q)) := by
  intro a ha
  have ha0 : a ≠ 0 := (mem_erase.mp ha).1
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero a).mp h)
  have ha_lt : a.val < q := a.val_lt
  rw [mem_image]
  by_cases hle : a.val ≤ q / 2
  · exact ⟨(a.val, true), mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, hle⟩, mem_univ _⟩, by simp⟩
  · refine ⟨(q - a.val, false), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_univ _⟩, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub ha_lt.le, CharP.cast_eq_zero (ZMod q) q, zero_sub, neg_neg,
      ZMod.natCast_zmod_val]

private theorem one_sub_log_two_div_pi_le :
    (1 - Real.log 2) / Real.pi + Real.pi ^ 2 / 48 ≤ 1 / 3 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hl2 := Real.log_two_gt_d9
  have h1 : (1 - Real.log 2) / Real.pi < 0.307 / 3.14 := by gcongr; linarith
  have h2 : Real.pi ^ 2 / 48 < 3.15 ^ 2 / 48 := by gcongr
  linarith

private theorem sum_inv_norm_one_sub_stdAddChar_le (q : ℕ) [NeZero q] :
    ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹ ≤
      (q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [Finset.eq_empty_of_forall_notMem fun x hx =>
      (mem_erase.mp hx).1 (Subsingleton.elim x 0), sum_empty]
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
    positivity
  set m : ℕ := q / 2
  have hm1 : 1 ≤ m := by have := NeZero.pos q; omega
  have hm_real : (m : ℝ) ≤ (q : ℝ) / 2 := by
    have : 2 * m ≤ q := Nat.mul_div_le q 2
    cast_linarith
  have hsum1 :
      ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹ ≤
        ∑ rb ∈ (Finset.Icc 1 m) ×ˢ (Finset.univ : Finset Bool),
          ((q : ℝ) / (2 * Real.pi * rb.1) + Real.pi ^ 2 / 48) := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_zero_subset_pm q) fun _ _ _ => by
      positivity).trans ((sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_)
    refine sum_le_sum fun rb hrb => ?_
    have hr := mem_Icc.mp (mem_product.mp hrb).1
    exact inv_norm_one_sub_stdAddChar_le hr.1 (by omega) rb.2
  have hsum2 :
      ∑ rb ∈ (Finset.Icc 1 m) ×ˢ (Finset.univ : Finset Bool),
          ((q : ℝ) / (2 * Real.pi * rb.1) + Real.pi ^ 2 / 48) =
        (q : ℝ) / Real.pi * (harmonic m : ℝ) + Real.pi ^ 2 / 24 * m := by
    rw [sum_product_right]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, sum_add_distrib, sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, harmonic_eq_sum_Icc, Rat.cast_sum,
      mul_sum, mul_add]
    push_cast
    congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun r _ => by ring
    · ring
  have hharm : (harmonic m : ℝ) ≤ 1 - Real.log 2 + Real.log q := by
    have h1 := harmonic_le_one_add_log m
    have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hm1) hm_real
    have hlog_div := Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) two_ne_zero
    linarith
  have hconst : (q : ℝ) / Real.pi * (1 - Real.log 2) + Real.pi ^ 2 / 48 * q ≤ (q : ℝ) / 3 := by
    have hmul := mul_le_mul_of_nonneg_left one_sub_log_two_div_pi_le (Nat.cast_nonneg q)
    linarith [show (q : ℝ) * ((1 - Real.log 2) / Real.pi + Real.pi ^ 2 / 48) =
      (q : ℝ) / Real.pi * (1 - Real.log 2) + Real.pi ^ 2 / 48 * q by ring]
  calc ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹
      ≤ (q : ℝ) / Real.pi * (harmonic m : ℝ) + Real.pi ^ 2 / 24 * m := hsum1.trans_eq hsum2
    _ ≤ (q : ℝ) / Real.pi * (1 - Real.log 2 + Real.log q) + Real.pi ^ 2 / 24 * ((q : ℝ) / 2) := by
        gcongr
    _ ≤ (q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3 := by linarith

/-! ### Primitive character-sum bounds -/

private theorem sum_Icc_eq_fourier_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
        ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q)) := by
  have hq1 : q ≠ 1 := fun h => hχ_ne (DirichletCharacter.level_one' χ h)
  have hinv : ∀ n : ZMod q, χ n = (q : ℂ)⁻¹ *
      ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ZMod.stdAddChar (k * n) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) := by
    intro n
    have h0 : χ = (ZMod.dft).symm (ZMod.dft χ) :=
      (LinearEquiv.symm_apply_apply (ZMod.dft (N := q) (E := ℂ)) χ).symm
    have hn := congrFun h0 n
    simp only [ZMod.invDFT_apply, smul_eq_mul] at hn
    rw [hn]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),
      hχ.fourierTransform_eq_inv_mul_gaussSum 0, neg_zero, χ⁻¹.map_zero' hq1,
      zero_mul, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, mul_comm (k : ZMod q) n]
  calc ∑ n ∈ Finset.Icc M N, χ (n : ZMod q)
      = ∑ n ∈ Finset.Icc M N, (q : ℂ)⁻¹ *
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ZMod.stdAddChar (k * (n : ZMod q)) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) :=
        sum_congr rfl fun n _ => hinv (n : ZMod q)
    _ = (q : ℂ)⁻¹ * ∑ n ∈ Finset.Icc M N,
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            gaussSum χ ZMod.stdAddChar * (χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q))) := by
        rw [← mul_sum]
        congr 1
        refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
    _ = (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q)) := by
        rw [sum_comm, mul_assoc]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum, ← mul_sum]

/-- Intermediate explicit two-term `2 / π`-leading-constant character-sum bound for a nontrivial
primitive Dirichlet character `χ : DirichletCharacter ℂ q`, tracked under `#17957` (see
`[Davenport2000]`, `[MontgomeryVaughan2007]`). -/
theorem norm_sum_Icc_le_of_isPrimitive_add {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤
      2 / Real.pi * Real.sqrt q * Real.log q + 2 / 3 * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [sum_Icc_eq_fourier_of_isPrimitive hχ hχ_ne M N, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast, DirichletCharacter.norm_gaussSum_stdAddChar hχ]
  have hsum_le :
      ‖∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖ ≤
        2 * ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ⁻¹ (-k)
    have h2 := norm_sum_Icc_stdAddChar_le (mem_erase.mp hk).1 M N
    calc ‖χ⁻¹ (-k)‖ * ‖∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖
        ≤ 1 * (2 / ‖(1 : ℂ) - ZMod.stdAddChar k‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹ := by rw [one_mul, div_eq_mul_inv]
  have hcoeff_nn : 0 ≤ (q : ℝ)⁻¹ * Real.sqrt q := by positivity
  calc (q : ℝ)⁻¹ * Real.sqrt q *
          ‖∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖
      ≤ (q : ℝ)⁻¹ * Real.sqrt q *
          (2 * ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    _ ≤ (q : ℝ)⁻¹ * Real.sqrt q * (2 * ((q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3)) := by
        gcongr
        exact sum_inv_norm_one_sub_stdAddChar_le q
    _ = 2 / Real.pi * Real.sqrt q * Real.log q + 2 / 3 * Real.sqrt q := by
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        field_simp

private theorem sum_range_dirichlet_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (c : ZMod q) :
    ∑ k ∈ Finset.range q, χ (c + (k : ZMod q)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne q) with ⟨m, rfl⟩
  rw [← Fin.sum_univ_eq_sum_range, ← MulChar.sum_eq_zero_of_ne_one hχ_ne]
  exact Fintype.sum_equiv (Equiv.addLeft c) _ _ fun k => by
    change χ (c + (k.val : ZMod (m + 1))) = χ (c + k)
    rw [ZMod.natCast_zmod_val]

private theorem norm_sum_Icc_le_half {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ (q : ℝ) / 2 := by
  set L : ℕ := (N + 1 - M).toNat
  set r : ℕ := L % q
  have hIcc : ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      ∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod q) := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    rfl
  have hblocks : ∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod q) =
      ∑ k ∈ Finset.range r, χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q) := by
    conv_lhs => rw [← Nat.div_add_mod L q, sum_range_add]
    have hzero : ∑ k ∈ Finset.range (q * (L / q)), χ ((M + k : ℤ) : ZMod q) = 0 := by
      rw [mul_comm, Finset.sum_range_mul_blocks]
      refine sum_eq_zero fun b _ => ?_
      have hper := sum_range_dirichlet_eq_zero hχ_ne ((M + (b * q : ℕ) : ℤ) : ZMod q)
      rw [← Fin.sum_univ_eq_sum_range] at hper
      simpa [Nat.cast_add, Int.cast_add, add_assoc] using hper
    rw [hzero, zero_add]
  rw [hIcc, hblocks]
  have hrq : r < q := Nat.mod_lt L (NeZero.pos q)
  by_cases hhalf : 2 * r ≤ q
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range r, ‖χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q)‖
        ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) := sum_le_sum fun k _ => χ.norm_le_one _
      _ = (r : ℝ) := by simp
      _ ≤ (q : ℝ) / 2 := by cast_linarith
  · have hsplit := sum_range_add_sum_Ico
      (fun k => χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q)) hrq.le
    have hfull : ∑ k ∈ Finset.range q,
        χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q) = 0 := by
      simpa [Nat.cast_add, Int.cast_add, add_assoc] using
        sum_range_dirichlet_eq_zero hχ_ne ((M + (q * (L / q) : ℕ) : ℤ) : ZMod q)
    rw [hfull] at hsplit
    have hneg : ∑ k ∈ Finset.range r, χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q) =
        -∑ k ∈ Finset.Ico r q, χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Ico r q, ‖χ ((M + (q * (L / q) + k : ℕ) : ℤ) : ZMod q)‖
        ≤ ∑ _k ∈ Finset.Ico r q, (1 : ℝ) := sum_le_sum fun k _ => χ.norm_le_one _
      _ = ((q - r : ℕ) : ℝ) := by simp
      _ ≤ (q : ℝ) / 2 := by
        rw [Nat.cast_sub hrq.le]
        have : q < 2 * r := by omega
        cast_linarith

/-- Any modulus `q` carrying a nontrivial Dirichlet character `χ ≠ 1` satisfies `3 ≤ q`. -/
theorem three_le_of_dirichletCharacter_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) : 3 ≤ q := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq1 : q ≠ 1 := fun h => hχ_ne (DirichletCharacter.level_one' χ h)
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply hχ_ne
    ext u
    rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
  omega

/-- Supporting single-term `√q * log q` character-sum bound for a nontrivial primitive Dirichlet
character `χ : DirichletCharacter ℂ q`, tracked under `#17957`. -/
theorem norm_sum_Icc_le_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ Real.sqrt q * Real.log q := by
  have hq3 : 3 ≤ q := three_le_of_dirichletCharacter_ne_one hχ_ne
  have hq_nn : (0 : ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg q
  rcases eq_or_lt_of_le hq3 with rfl | hq4
  · refine (norm_sum_Icc_le_half hχ_ne M N).trans ?_
    simp only [Nat.cast_ofNat]
    have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlog3 : 1 < Real.log 3 := Cslib.ForMathlib.Real.one_lt_log_of_three_le (by norm_num)
    have hsq : (3 : ℝ) / 2 = Real.sqrt 3 * (Real.sqrt 3 / 2) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 3)
  rcases le_or_gt q 7 with hq7 | hq8
  · refine (norm_sum_Icc_le_half hχ_ne M N).trans ?_
    have hsqrt7 : Real.sqrt q < 2.65 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; cast_linarith
    have hlog4 : 1.386 < Real.log q := by
      have h4 : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hl2 := Real.log_two_gt_d9
      linarith [Real.log_le_log (by norm_num) h4]
    have hsq : (q : ℝ) / 2 = Real.sqrt q * (Real.sqrt q / 2) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (Nat.cast_nonneg q)]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by linarith) hq_nn
  · refine (norm_sum_Icc_le_of_isPrimitive_add hχ hχ_ne M N).trans ?_
    have hlog8 : 2 < Real.log q := by
      have h8 : (8 : ℝ) ≤ q := by exact_mod_cast hq8
      have hl8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have hl2 := Real.log_two_gt_d9
      linarith [Real.log_le_log (by norm_num) h8]
    have hpi := Real.pi_gt_d2
    have hineq : 2 / Real.pi * Real.log q + 2 / 3 ≤ Real.log q := by
      have h1 : 2 / Real.pi < 2 / 3.14 := by gcongr
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hineq hq_nn]

/-! ### Conductor reduction and general character-sum bound -/

private theorem dirichletCharacter_eq_ite_coprime_primitive {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    χ (n : ZMod q) =
      if IsCoprime n ((q / χ.conductor : ℕ) : ℤ) then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  set d := χ.conductor
  set r := q / d
  have hrd : (r : ℤ) * d = q := by
    exact_mod_cast Nat.div_mul_cancel χ.conductor_dvd_level
  have hcop_q : IsCoprime n (q : ℤ) ↔ IsCoprime n (r : ℤ) ∧ IsCoprime n (d : ℤ) := by
    rw [← hrd, IsCoprime.mul_right_iff]
  by_cases hr : IsCoprime n (r : ℤ)
  · rw [ite_eq_left hr]
    by_cases hd : IsCoprime n (d : ℤ)
    · rw [χ.primitiveCharacter_apply_of_isCoprime (hcop_q.mpr ⟨hr, hd⟩)]
    · have hnq : ¬ IsCoprime n (q : ℤ) := fun hq => hd (hcop_q.mp hq).2
      rw [(χ.apply_eq_zero_iff n).mpr hnq, (χ.primitiveCharacter.apply_eq_zero_iff n).mpr hd]
  · have hnq : ¬ IsCoprime n (q : ℤ) := fun hq => hr (hcop_q.mp hq).1
    rw [ite_eq_right hr, (χ.apply_eq_zero_iff n).mpr hnq]

private theorem ite_isCoprime_eq_sum_moebius (n : ℤ) {r : ℕ} (hr : 0 < r) :
    (if IsCoprime n (r : ℤ) then (1 : ℂ) else 0) =
      ∑ k ∈ r.divisors, if (k : ℤ) ∣ n then (μ k : ℂ) else 0 := by
  set g : ℕ := Int.gcd n r
  have hg_eq : ∑ k ∈ r.divisors, (if (k : ℤ) ∣ n then (μ k : ℂ) else 0) =
      ∑ k ∈ g.divisors, (μ k : ℂ) := by
    have hgr : g ∣ r := Int.ofNat_dvd.mp (Int.gcd_dvd_right n (r : ℤ))
    rw [← sum_filter, ← Nat.divisors_filter_dvd_of_dvd hr.ne' hgr]
    refine sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [mem_filter, Nat.mem_divisors, g]
    exact ⟨fun ⟨hk, hkn⟩ => ⟨hk, Nat.dvd_gcd (Int.ofNat_dvd_left.mp hkn) hk.1⟩,
      fun ⟨hk, hkg⟩ => ⟨hk, Int.dvd_trans (Int.ofNat_dvd.mpr hkg) (Int.gcd_dvd_left n r)⟩⟩
  rw [hg_eq]
  have hzeta : (∑ k ∈ g.divisors, (μ k : ℂ)) = if g = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [hzeta]
  simp only [Int.isCoprime_iff_gcd_eq_one]
  rfl

private theorem sum_Icc_filter_dvd_eq {d : ℕ} (χ₀ : DirichletCharacter ℂ d) (M N : ℤ)
    {k : ℕ} (hk : 0 < k) :
    ∑ n ∈ (Finset.Icc M N).filter (fun n => (k : ℤ) ∣ n), χ₀ (n : ZMod d) =
      χ₀ (k : ZMod d) *
        ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)), χ₀ (m : ZMod d) := by
  have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr hk
  rw [mul_sum]
  refine (Finset.sum_bij (fun m _ => (k : ℤ) * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [mem_Icc] at hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · have h1 := (Int.le_ediv_iff_mul_le hk_pos).mp (neg_le.mp hm.1)
      linarith
    · have h2 := (Int.le_ediv_iff_mul_le hk_pos).mp hm.2
      linarith
  · intro m₁ _ m₂ _ h
    exact mul_left_cancel₀ hk_pos.ne' h
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨m, rfl⟩ := hn.2
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [neg_le, Int.le_ediv_iff_mul_le hk_pos]; linarith
    · rw [Int.le_ediv_iff_mul_le hk_pos]; linarith
  · intro m _
    push_cast
    rw [map_mul]

private theorem sum_Icc_dirichlet_eq_moebius {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M N : ℤ) :
    ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      ∑ k ∈ (q / χ.conductor).divisors, (μ k : ℂ) *
        (χ.primitiveCharacter (k : ZMod χ.conductor) *
          ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)),
            χ.primitiveCharacter (m : ZMod χ.conductor)) := by
  set d := χ.conductor
  set χ₀ := χ.primitiveCharacter
  set r := q / d
  have hr_pos : 0 < r := Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level) (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  calc ∑ n ∈ Finset.Icc M N, χ (n : ZMod q)
      = ∑ n ∈ Finset.Icc M N,
          ∑ k ∈ r.divisors, (if (k : ℤ) ∣ n then (μ k : ℂ) * χ₀ (n : ZMod d) else 0) := by
        refine sum_congr rfl fun n _ => ?_
        rw [dirichletCharacter_eq_ite_coprime_primitive χ n,
          show (if IsCoprime n (r : ℤ) then χ₀ (n : ZMod d) else 0) =
            (if IsCoprime n (r : ℤ) then (1 : ℂ) else 0) * χ₀ (n : ZMod d) by
              split_ifs <;> ring,
          ite_isCoprime_eq_sum_moebius n hr_pos, sum_mul]
        exact sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k ∈ r.divisors, (μ k : ℂ) *
          ∑ n ∈ (Finset.Icc M N).filter (fun n => (k : ℤ) ∣ n), χ₀ (n : ZMod d) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, mul_sum]
    _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_Icc_filter_dvd_eq χ₀ M N (Nat.pos_of_mem_divisors hk)]

private theorem card_divisors_le_two_mul_sqrt (r : ℕ) :
    (r.divisors.card : ℝ) ≤ 2 * Real.sqrt r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hsub : r.divisors ⊆
      Finset.Icc 1 (Nat.sqrt r) ∪ (Finset.Icc 1 (Nat.sqrt r)).image (fun k => r / k) := by
    intro k hk
    have hkd : k ∣ r := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd hr_pos
    by_cases hkle : k ≤ Nat.sqrt r
    · exact mem_union_left _ (mem_Icc.mpr ⟨hk_pos, hkle⟩)
    · have hq_pos : 0 < r / k := Nat.div_pos (Nat.le_of_dvd hr_pos hkd) hk_pos
      refine mem_union_right _ (mem_image.mpr ⟨r / k, mem_Icc.mpr ⟨hq_pos, ?_⟩, ?_⟩)
      · have hmul : (Nat.sqrt r + 1) * (r / k) ≤ k * (r / k) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hkle))
        rw [Nat.mul_div_cancel' hkd] at hmul
        have hlt : (Nat.sqrt r + 1) * (r / k) < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) :=
          hmul.trans_lt (by rw [← sq]; exact Nat.lt_succ_sqrt' r)
        exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (Nat.succ_pos _)).mp hlt)
      · exact Nat.div_eq_of_eq_mul_left hq_pos (Nat.mul_div_cancel' hkd).symm
  have hcard : r.divisors.card ≤ 2 * Nat.sqrt r := by
    calc r.divisors.card
        ≤ (Finset.Icc 1 (Nat.sqrt r) ∪ (Finset.Icc 1 (Nat.sqrt r)).image (fun k => r / k)).card :=
          card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt r)).card +
            ((Finset.Icc 1 (Nat.sqrt r)).image (fun k => r / k)).card := card_union_le _ _
      _ ≤ Nat.sqrt r + Nat.sqrt r := by
          gcongr
          · simp
          · exact card_image_le.trans (by simp)
      _ = 2 * Nat.sqrt r := by ring
  exact (Nat.cast_le.mpr hcard).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt zero_le_two)

/-- Supporting `2 * √q * log q` character-sum bound for any non-principal Dirichlet character
`χ : DirichletCharacter ℂ q`, tracked under `#17957` (see `[Davenport2000]`,
`[MontgomeryVaughan2007]`). -/
theorem norm_sum_Icc_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1)
    (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ 2 * Real.sqrt q * Real.log q := by
  set d := χ.conductor
  set χ₀ := χ.primitiveCharacter
  set r := q / d
  have : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne : χ.primitiveCharacter ≠ 1 := fun h => hχ_ne <| by
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have hbd_prim : ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤
      (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := by
    rw [sum_Icc_dirichlet_eq_moebius χ M N]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ r.divisors, ‖(μ k : ℂ) * (χ₀ (k : ZMod d) *
            ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)), χ₀ (m : ZMod d))‖
        ≤ ∑ _k ∈ r.divisors, (Real.sqrt d * Real.log d) := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hχ₀k : ‖χ₀ (k : ZMod d)‖ ≤ 1 := χ₀.norm_le_one _
          have hs := norm_sum_Icc_le_of_isPrimitive hχ₀_prim hχ₀_ne
            (-((-M) / (k : ℤ))) (N / (k : ℤ))
          calc |(μ k : ℝ)| * (‖χ₀ (k : ZMod d)‖ * _)
              ≤ 1 * (1 * (Real.sqrt d * Real.log d)) := by gcongr
            _ = Real.sqrt d * Real.log d := by ring
      _ = (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := by simp
  have hcard_le := card_divisors_le_two_mul_sqrt r
  have hrd_eq : (r : ℝ) * d = q := by
    exact_mod_cast Nat.div_mul_cancel χ.conductor_dvd_level
  have hdq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hlog_le : Real.log d ≤ Real.log q := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d)) hdq
  calc ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖
      ≤ (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := hbd_prim
    _ ≤ (2 * Real.sqrt r) * (Real.sqrt d * Real.log d) := by gcongr
    _ = 2 * (Real.sqrt r * Real.sqrt d) * Real.log d := by ring
    _ ≤ 2 * Real.sqrt q * Real.log q := by
        have hsqrt : Real.sqrt r * Real.sqrt d = Real.sqrt q := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg r), hrd_eq]
        rw [hsqrt]
        gcongr

/-! ### Non-vacuity sanity checks -/

private noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have hv := DFunLike.congr_fun h (3 : ZMod 4)
  have h1 : chi4 (3 : ZMod 4) = -1 := by simp [chi4, ZMod.χ₄]
  have h2 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  rw [h1, h2] at hv
  norm_num at hv

private example : ∃ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive ∧ χ ≠ 1 ∧
    ∀ M N : ℤ, ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod 4)‖ ≤ Real.sqrt 4 * Real.log 4 := by
  have hprim : chi4.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : chi4.conductor ∣ 4 := chi4.conductor_dvd_level
    have hne1 : chi4.conductor ≠ 1 := fun h =>
      chi4_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
    have hne2 : chi4.conductor ≠ 2 := by
      intro h2
      obtain ⟨_, χ₂, hχ₂⟩ := h2 ▸ chi4.factorsThrough_conductor
      have hχ₂1 : χ₂ = 1 := by
        by_contra h
        have := three_le_of_dirichletCharacter_ne_one h
        omega
      exact chi4_ne_one (by rw [hχ₂, hχ₂1, DirichletCharacter.changeLevel_one])
    have hne3 : chi4.conductor ≠ 3 := by
      intro h3
      rw [h3] at hdvd
      norm_num at hdvd
    have hpos := chi4.conductor_ne_zero
    have hle4 : chi4.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact ⟨chi4, hprim, chi4_ne_one, norm_sum_Icc_le_of_isPrimitive hprim chi4_ne_one⟩

private example : ∃ (χ : DirichletCharacter ℂ 8), χ ≠ 1 ∧ ¬χ.IsPrimitive ∧
    ‖∑ n ∈ Finset.Icc (1 : ℤ) 5, χ (n : ZMod 8)‖ ≤ 2 * Real.sqrt 8 * Real.log 8 := by
  let χ₈ : DirichletCharacter ℂ 8 := DirichletCharacter.changeLevel (by decide : 4 ∣ 8) chi4
  have hne8 : χ₈ ≠ 1 := fun h =>
    chi4_ne_one ((DirichletCharacter.changeLevel_eq_one_iff (by decide : 4 ∣ 8)).mp h)
  have hnprim : ¬χ₈.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel]
    have := Nat.le_of_dvd (by decide) chi4.conductor_dvd_level
    omega
  exact ⟨χ₈, hne8, hnprim, norm_sum_Icc_le hne8 1 5⟩

end Cslib.ForMathlib.NumberTheory.PolyaVinogradov
