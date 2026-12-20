/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.Bilinear
import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.DivisorMoments
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaughan–Vinogradov Exponential Sum Bounds over Primes and Möbius

Foundational step infrastructure (toward downstream consumers and `CslibFrontierResults/`
registration tracked in `#17963`, without claiming primary-source-verified endpoints) applying
Vaughan's identity and bilinear dispersion to exponential sums over `Real.fourierChar` weighted by
the von Mangoldt function `Λ` and the Möbius function `μ` (after [Vaughan1977]; [Vaughan1997];
[Davenport2000]; [IwaniecKowalski2004]).

## Main definitions

* `Cslib.NumberTheory.VaughanIdentity.minInvDist`: the clamped reciprocal distance
  `min H (1 / (2 * ‖(θ : UnitAddCircle)‖))` on `UnitAddCircle = ℝ ⧸ ℤ`.

## Main results

* `Cslib.NumberTheory.VaughanIdentity.norm_sum_Ioc_fourierChar_le_minInvDist`: geometric sum bound
  for `(Real.fourierChar (θ * n) : ℂ)`.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_minInvDist_const_le` and
  `sum_Ioc_minInvDist_div_le`: foundational steps toward `#17963` for Vinogradov's
  fractional-part spacing estimates under Diophantine approximation `|α - a / q| ≤ 1 / q ^ 2`.
* `Cslib.NumberTheory.VaughanIdentity.norm_bilinear_typeII_fourierChar_le`: foundational step
  toward `#17963` for the Type II bilinear exponential sum estimate.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_vonMangoldt_fourierChar_le`: foundational step
  toward `#17963` for the finite-cutoff prime exponential sum bound (`U = V = ⌊N ^ (2 / 5)⌋`,
  explicit constant `80`, not a verbatim textbook constant):
  `‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤`
  `80 * (N / √q + N ^ (4 / 5) + √(N * q)) * (log N + 1) ^ 4`.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_moebius_fourierChar_le`: foundational step toward
  `#17963` for the finite-cutoff Möbius exponential sum bound with `U = V = ⌊N ^ (1 / 3)⌋` and
  Cauchy–Schwarz on `d(m)` (explicit constant `50`):
  `‖∑ n ∈ Ioc 0 N, (μ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤`
  `50 * (N / √q + N ^ (5 / 6) + √(N * q)) * (log N + 1) ^ 3`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][Vaughan1977]
* [R. C. Vaughan, *The Hardy–Littlewood Method*][Vaughan1997]
-/

public section

namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Clamped reciprocal distance on `UnitAddCircle` -/

/-- Clamped reciprocal distance `min H (1 / (2 * ‖(θ : UnitAddCircle)‖))`, returning `H` when
`θ ∈ ℤ` (i.e. `(θ : UnitAddCircle) = 0`). -/
noncomputable def minInvDist (H θ : ℝ) : ℝ :=
  if (θ : UnitAddCircle) = 0 then H else min H (1 / (2 * ‖(θ : UnitAddCircle)‖))

theorem minInvDist_def (H θ : ℝ) :
    minInvDist H θ =
      if (θ : UnitAddCircle) = 0 then H else min H (1 / (2 * ‖(θ : UnitAddCircle)‖)) := by
  rfl

theorem minInvDist_nonneg {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) : 0 ≤ minInvDist H θ := by
  unfold minInvDist
  split_ifs <;> [exact hH; exact le_min hH (by positivity)]

theorem minInvDist_le (H θ : ℝ) : minInvDist H θ ≤ H := by
  unfold minInvDist
  split_ifs <;> [exact le_rfl; exact min_le_left _ _]

theorem minInvDist_le_inv {H θ : ℝ} (hθ : (θ : UnitAddCircle) ≠ 0) :
    minInvDist H θ ≤ 1 / (2 * ‖(θ : UnitAddCircle)‖) := by
  rw [minInvDist_def, ite_eq_right hθ]
  exact min_le_right _ _

theorem minInvDist_neg (H θ : ℝ) : minInvDist H (-θ) = minInvDist H θ := by
  simp only [minInvDist, AddCircle.coe_neg, neg_eq_zero, norm_neg]

theorem minInvDist_mono_left {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) (θ : ℝ) :
    minInvDist H₁ θ ≤ minInvDist H₂ θ := by
  unfold minInvDist
  split_ifs <;> [exact h; exact min_le_min_right _ h]

/-! ### Geometric exponential sum bound -/

private lemma norm_unitAddCircle_sub_le (x y : ℝ) :
    ‖(x : UnitAddCircle)‖ - |x - y| ≤ ‖(y : UnitAddCircle)‖ := by
  have h := (UnitAddCircle.norm_eq.trans_le (round_le x (round y))).trans
    (by simpa [sub_add_sub_cancel, ← UnitAddCircle.norm_eq] using abs_add_le (x - y) (y - round y))
  linarith

private theorem two_mul_norm_unitAddCircle_le_abs_sin (θ : ℝ) :
    2 * ‖(θ : UnitAddCircle)‖ ≤ |Real.sin (Real.pi * θ)| := by
  rw [show Real.pi * θ = Real.pi * (θ - round θ) + (round θ : ℝ) * Real.pi by ring,
    Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hnorm : ‖(θ : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (θ : UnitAddCircle))
  simpa only [abs_mul, abs_of_pos Real.pi_pos, ← UnitAddCircle.norm_eq, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_ne_zero] using Real.mul_abs_le_abs_sin (x := Real.pi * (θ - round θ))
    (by
      rw [abs_mul, abs_of_pos Real.pi_pos, ← UnitAddCircle.norm_eq]
      nlinarith [Real.pi_pos])

/-- Geometric exponential sum bound
`‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ minInvDist (R - L : ℕ) θ`, returning `0 ≤ ·`
when `R ≤ L` and `R - L` when `θ ∈ ℤ` (`(θ : UnitAddCircle) = 0`). -/
theorem norm_sum_Ioc_fourierChar_le_minInvDist (L R : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ minInvDist ((R - L : ℕ) : ℝ) θ := by
  have hcard : ‖∑ n ∈ Ioc L R, (Real.fourierChar (θ * n) : ℂ)‖ ≤ ((R - L : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Circle.norm_coe])
  unfold minInvDist
  split_ifs with hθ
  · exact hcard
  · refine le_min hcard ?_
    rcases le_or_gt R L with hRL | hLR
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hRL), Finset.sum_empty, norm_zero]
      positivity
    · let F : ℕ → ℂ := fun n => (Real.fourierChar (θ * n) : ℂ)
      have hden_ge : 4 * ‖(θ : UnitAddCircle)‖ ≤ ‖(Real.fourierChar θ : ℂ) - 1‖ := by
        rw [Real.fourierChar_apply, mul_comm _ Complex.I,
          Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
          show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring]
        linarith [two_mul_norm_unitAddCircle_le_abs_sin θ]
      have htel : ((Real.fourierChar θ : ℂ) - 1) * ∑ n ∈ Ioc L R, F n =
          F (R + 1) - F (L + 1) := by
        rw [Finset.mul_sum, ← Finset.Ico_succ_succ_eq_Ioc,
          ← Finset.sum_Ico_sub F (Nat.succ_le_succ hLR.le)]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [F, sub_mul, one_mul, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
        rw [show θ + θ * n = θ * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      have hnum : ‖(Real.fourierChar θ : ℂ) - 1‖ * ‖∑ n ∈ Ioc L R, F n‖ ≤ 2 := by
        rw [← norm_mul, htel]
        exact (norm_sub_le _ _).trans_eq (by simp [F, Circle.norm_coe]; norm_num)
      rw [le_div_iff₀ (mul_pos zero_lt_two (norm_pos_iff.mpr hθ))]
      nlinarith [norm_nonneg (∑ n ∈ Ioc L R, F n)]

/-! ### Vinogradov fractional-part spacing lemmas -/

private def shiftRes (b a : ℤ) (q m : ℕ) : ℕ :=
  ((b + a * m : ℤ) : ZMod q).val

private theorem injOn_shiftRes {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) :
    Set.InjOn (shiftRes b a q) (Ioc m₀ (m₀ + q) : Set ℕ) := by
  have : NeZero q := ⟨by omega⟩
  have ha : IsUnit (a : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).symm
  intro m₁ hm₁ m₂ hm₂ h
  simp only [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
  have hZ : (b : ZMod q) + a * m₁ = b + a * m₂ := by simpa [shiftRes] using ZMod.val_injective q h
  have hdvd : (q : ℤ) ∣ (m₁ : ℤ) - m₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
    exact ha.mul_left_cancel (add_left_cancel hZ))
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

private theorem sum_Ioc_block_biject_range {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc m₀ (m₀ + q), g (shiftRes b a q m) = ∑ r ∈ range q, g r := by
  have : NeZero q := ⟨by omega⟩
  have hinj := injOn_shiftRes hq hcop b m₀
  have himg : (Ioc m₀ (m₀ + q)).image (shiftRes b a q) = range q :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun m _ => Finset.mem_range.mpr (ZMod.val_lt _))
      (by simp [Finset.card_image_of_injOn hinj])
  rw [← himg, Finset.sum_image hinj]

private theorem norm_unitAddCircle_shiftRes_sub {q : ℕ} (hq : 1 ≤ q) (b a : ℤ) (m : ℕ) :
    ‖(((b + a * m : ℤ) : ℝ) / (q : ℝ) : UnitAddCircle)‖ =
      ((min (shiftRes b a q m) (q - shiftRes b a q m) : ℕ) : ℝ) / (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ (b + a * m : ℤ) - shiftRes b a q m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, shiftRes,
      ZMod.natCast_zmod_val, sub_self]
  rw [show ((b + a * m : ℤ) : ℝ) / q = (shiftRes b a q m : ℝ) / q + k by
      field_simp [show (q : ℝ) ≠ 0 by positivity]
      cast_linarith [hk],
    UnitAddCircle.norm_eq, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub,
    abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt (show shiftRes b a q m < q from ZMod.val_lt _)]

private theorem fiber_symm_card_le (q k : ℕ) :
    ((range q).filter (fun r => min r (q - r) = k)).card ≤ 2 :=
  (Finset.card_le_card (t := {k, q - k}) fun r hr => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    omega).trans Finset.card_le_two

private theorem sum_le_two_mul_sum_of_fiber_le_two {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (g : α → β) (f : β → ℝ)
    (hmaps : ∀ x ∈ s, g x ∈ t) (hf : ∀ y ∈ t, 0 ≤ f y)
    (hfib : ∀ y ∈ t, (s.filter (fun x => g x = y)).card ≤ 2) :
    ∑ x ∈ s, f (g x) ≤ 2 * ∑ y ∈ t, f y := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib y hy) (hf y hy)

private theorem sum_range_symm_le_double (q k0 : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)), f (min r (q - r)) ≤
      2 * ∑ k ∈ Icc k0 (q / 2), f k :=
  sum_le_two_mul_sum_of_fiber_le_two _ (Icc k0 (q / 2)) (fun r => min r (q - r)) f
    (fun r hr => by
      rw [Finset.mem_filter, Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨hr.2, by omega⟩)
    (fun k _ => hf k) fun k _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (fiber_symm_card_le q k)

private theorem harmonic_cast_le_log_add_one {k N : ℕ} (hkN : k ≤ N) :
    (harmonic k : ℝ) ≤ Real.log N + 1 :=
  (Rat.cast_le.mpr (harmonic_mono hkN)).trans ((harmonic_le_one_add_log N).trans_eq (add_comm 1 _))

private theorem sum_range_symm_L1 (q : ℕ) (k0 : ℕ) (hk0 : 1 ≤ k0) (c : ℝ) (hc : 0 ≤ c) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)),
        (c / ((min r (q - r) : ℕ) : ℝ)) ≤
      2 * c * (Real.log q + 1) :=
  (sum_range_symm_le_double q k0 (fun k => c / k) fun _ => by positivity).trans <|
    (show 2 * ∑ k ∈ Icc k0 (q / 2), (c / k) = 2 * c * ∑ k ∈ Icc k0 (q / 2), (k : ℝ)⁻¹ by
      simp only [Finset.mul_sum, div_eq_mul_inv, mul_assoc]).trans_le <|
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left hk0) fun _ _ _ => by positivity).trans
        (by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_cast_le_log_add_one (Nat.div_le_self q 2))) (by positivity)

private theorem minInvDist_le_of_shiftRes_approx (H : ℝ) (b₀ a : ℤ) {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    {α c k : ℝ} (hk_pos : 0 < k)
    (hck : c + k ≤ (min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ))
    (hdiff : |α * m - ((b₀ + a * m : ℤ) : ℝ) / q| ≤ c / q) :
    minInvDist H (α * m) ≤ (q : ℝ) / (2 * k) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htri := norm_unitAddCircle_sub_le (((b₀ + a * m : ℤ) : ℝ) / q) (α * m)
  rw [norm_unitAddCircle_shiftRes_sub hq b₀ a m, abs_sub_comm] at htri
  have hdist : k / q ≤ ‖(α * (m : ℝ) : UnitAddCircle)‖ := by
    linarith [div_le_div_of_nonneg_right hck hq_pos.le, add_div c k q]
  have hpos : 0 < ‖(α * (m : ℝ) : UnitAddCircle)‖ := (div_pos hk_pos hq_pos).trans_le hdist
  exact (minInvDist_le_inv (norm_pos_iff.mp hpos)).trans ((div_le_div_iff₀
    (mul_pos zero_lt_two hpos) (mul_pos zero_lt_two hk_pos)).mpr (by
      linarith [(div_le_iff₀ hq_pos).mp hdist]))

private theorem minInvDist_block_pointwise (H : ℝ) (m₀ : ℕ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) {b₀ : ℤ}
    (hb₀ : b₀ = round ((α * m₀) * q) - a * m₀) {m : ℕ} (hm : m ∈ Ioc m₀ (m₀ + q)) :
    minInvDist H (α * m) ≤ if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H
      else (2 * q : ℝ) / ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ) := by
  rw [Finset.mem_Ioc] at hm
  split_ifs with hs
  · exact minInvDist_le H _
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hs2 : (2 : ℝ) ≤ (min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) := by
      exact_mod_cast not_lt.mp hs
    refine (minInvDist_le_of_shiftRes_approx H b₀ a hq m (c := 3 / 2)
      (k := ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ) / 4)
      (by linarith) (by linarith) ?_).trans_eq (by
        rw [show 2 * (((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ) / 4) =
          ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ) / 2 by ring,
          div_div_eq_mul_div, mul_comm])
    rw [show α * m - ((b₀ + a * m : ℤ) : ℝ) / q =
        (α * m₀ * q - round (α * m₀ * q)) / q + (α - (a : ℝ) / q) * ((m - m₀ : ℕ) : ℝ) by
      rw [hb₀, Nat.cast_sub hm.1.le]
      push_cast
      field_simp [hq_pos.ne']
      ring]
    exact (abs_add_le _ _).trans <| (add_le_add
      ((div_le_div_of_nonneg_right (abs_sub_round (α * m₀ * q)) hq_pos.le).trans_eq'
        (by rw [abs_div, abs_of_pos hq_pos]))
      ((mul_le_mul hα ((Nat.cast_le (α := ℝ)).mpr (by omega : m - m₀ ≤ q)) (Nat.cast_nonneg _)
        (by positivity)).trans_eq' (by rw [abs_mul, Nat.abs_cast]))).trans_eq (by
      field_simp [hq_pos.ne']
      ring)

private theorem card_filter_min_lt_two_le (q : ℕ) :
    ((range q).filter (fun r => min r (q - r) < 2)).card ≤ 3 :=
  (Finset.card_le_card (t := {0, 1, q - 1}) fun r hr => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    omega).trans Finset.card_le_three

private theorem sum_Ioc_block_minInvDist_le {H : ℝ} (hH : 0 ≤ H) (m₀ : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m) ≤
      3 * H + 4 * q * (Real.log q + 1) := by
  let b₀ : ℤ := round ((α * m₀) * q) - a * m₀
  let f : ℕ → ℝ := fun r =>
    if min r (q - r) < 2 then H else (2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)
  calc _ ≤ ∑ m ∈ Ioc m₀ (m₀ + q), f (shiftRes b₀ a q m) :=
        Finset.sum_le_sum fun m hm => minInvDist_block_pointwise H m₀ hq hα rfl hm
    _ = ∑ r ∈ range q, f r := sum_Ioc_block_biject_range hq hcop b₀ m₀ f
    _ = ∑ r ∈ (range q).filter (fun r => min r (q - r) < 2), H +
          ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
            (2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ) := by
        rw [Finset.sum_ite]
        simp only [not_lt]
    _ ≤ 3 * H + 4 * q * (Real.log q + 1) := add_le_add
        (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_min_lt_two_le q) hH)
        ((sum_range_symm_L1 q 2 (by norm_num) (2 * q) (by positivity)).trans_eq (by ring))

private theorem shiftRes_zero_injOn_and_sub {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) :
    Set.InjOn (shiftRes 0 a q) (Ioc 0 (q / 2) : Set ℕ) ∧
      (Ioc 0 (q / 2)).image (shiftRes 0 a q) ⊆
        (range q).filter (fun r => 1 ≤ min r (q - r)) ∧
      ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
  have : NeZero q := ⟨by omega⟩
  have hinj := injOn_shiftRes hq hcop 0 0
  have h1 : ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := fun m hm => by
    have hm' := Finset.mem_Ioc.mp hm
    have hne : shiftRes 0 a q m ≠ 0 := fun h0 => by
      have := hinj (Finset.mem_Ioc.mpr ⟨hm'.1, by omega⟩) (Finset.mem_Ioc.mpr ⟨hq, by omega⟩)
        (h0.trans (by simp [shiftRes]))
      omega
    have : shiftRes 0 a q m < q := ZMod.val_lt _
    omega
  refine ⟨hinj.mono (Finset.coe_subset.mpr (Finset.Ioc_subset_Ioc_right (by omega))),
    Finset.image_subset_iff.mpr fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), h1 m hm⟩, h1⟩

private theorem half_block_pointwise (H : ℝ) {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {m : ℕ} (hm : m ∈ Ioc 0 (q / 2)) :
    minInvDist H (α * m) ≤
      (q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ) := by
  have hs1 : (1 : ℝ) ≤ (min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) := by
    exact_mod_cast (shiftRes_zero_injOn_and_sub hq hcop).2.2 m hm
  rw [Finset.mem_Ioc] at hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine (minInvDist_le_of_shiftRes_approx H 0 a hq m (c := 1 / 2)
    (k := ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ) / 2)
    (by linarith) (by linarith) ?_).trans_eq (by rw [mul_div_cancel₀ _ two_ne_zero])
  rw [zero_add, show α * m - ((a * m : ℤ) : ℝ) / q = (α - (a : ℝ) / q) * m by
      push_cast
      ring,
    abs_mul, Nat.abs_cast]
  exact (mul_le_mul hα (by cast_linarith [show 2 * m ≤ q by omega] : (m : ℝ) ≤ q / 2)
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp [hq_pos.ne'])

private theorem sum_Ioc_half_minInvDist_le (H : ℝ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 (q / 2), minInvDist H (α * m) ≤ 2 * q * (Real.log q + 1) := by
  obtain ⟨hinj, hsub, _⟩ := shiftRes_zero_injOn_and_sub hq hcop
  calc _ ≤ ∑ m ∈ Ioc 0 (q / 2),
          (q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun m hm => half_block_pointwise H hq hcop hα hm
    _ = ∑ r ∈ (Ioc 0 (q / 2)).image (shiftRes 0 a q), (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun r : ℕ => (q : ℝ) / ((min r (q - r) : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ r ∈ (range q).filter (fun r => 1 ≤ min r (q - r)),
          (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 * q * (Real.log q + 1) := sum_range_symm_L1 q 1 le_rfl q (Nat.cast_nonneg q)

private theorem sum_Ioc_le_sum_blocks {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (L R q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Ioc L R, f m ≤
      ∑ b ∈ range ((R - L) / q + 1), ∑ m ∈ Ioc (L + b * q) (L + b * q + q), f m := by
  have hcov : Ioc L R ⊆
      (range ((R - L) / q + 1)).biUnion (fun b => Ioc (L + b * q) (L + b * q + q)) := fun m hm => by
    rw [Finset.mem_Ioc] at hm
    refine Finset.mem_biUnion.mpr ⟨(m - L - 1) / q,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Finset.mem_Ioc.mpr ⟨by have := Nat.div_mul_le_self (m - L - 1) q; omega,
        by
          have h1 := Nat.lt_mul_div_succ (m - L - 1) hq
          rw [mul_add, mul_one, mul_comm q] at h1
          omega⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun m _ _ => hf m).trans_eq <|
    Finset.sum_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun m h1 h2 => by
      rw [Finset.mem_Ioc] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

/-- Foundational step toward `#17963`: Vinogradov spacing bound for constant height `H` over
`Ioc 0 M` (after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_minInvDist_const_le (M : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist H (α * m) ≤
      4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) :=
  calc _ ≤ ∑ b ∈ range (M / q + 1),
            ∑ m ∈ Ioc (0 + b * q) (0 + b * q + q), minInvDist H (α * m) := by
        simpa only [Nat.sub_zero] using
          sum_Ioc_le_sum_blocks (fun m => minInvDist_nonneg hH (α * m)) 0 M q hq
    _ ≤ ∑ _b ∈ range (M / q + 1), (3 * H + 4 * q * (Real.log q + 1)) :=
        Finset.sum_le_sum fun b _ => sum_Ioc_block_minInvDist_le hH (0 + b * q) hq hcop hα
    _ = ((M / q + 1 : ℕ) : ℝ) * (3 * H + 4 * q * (Real.log q + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) := by
        cast_nlinarith [Real.log_natCast_nonneg q]

private theorem log_cast_add_one_le {k N : ℕ} (hkN : k ≤ N) :
    0 ≤ Real.log k + 1 ∧ Real.log k + 1 ≤ Real.log N + 1 := by
  refine ⟨by linarith [Real.log_natCast_nonneg k], ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using Real.log_natCast_nonneg N
  · linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (Nat.cast_le.mpr hkN)]

private theorem sum_Ioc_minInvDist_div_tail_le (M q : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc q M, minInvDist (X / m) (α * m) ≤
      3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by
  have hlog_q : 0 ≤ Real.log q + 1 := by linarith [Real.log_natCast_nonneg q]
  have hlog_M : 0 ≤ Real.log M + 1 := by linarith [Real.log_natCast_nonneg M]
  rcases le_or_gt M q with hMq | hqM
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hMq), Finset.sum_empty]
    positivity
  · have hK_le : (M - q) / q + 1 ≤ M / q := by
      rw [← Nat.add_div_right (M - q) hq, Nat.sub_add_cancel hqM.le]
    have hMqR : (((M - q) / q + 1 : ℕ) : ℝ) * q ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_right q hK_le).trans (Nat.div_mul_le_self M q)
    have hsum_inv : ∑ b ∈ range ((M - q) / q + 1), ((b : ℝ) + 1)⁻¹ ≤ Real.log M + 1 := by
      rw [← cast_harmonic]
      exact harmonic_cast_le_log_add_one (hK_le.trans (Nat.div_le_self M q))
    calc _ ≤ ∑ b ∈ range ((M - q) / q + 1),
            ∑ m ∈ Ioc (q + b * q) (q + b * q + q), minInvDist (X / m) (α * m) :=
          sum_Ioc_le_sum_blocks (fun _ => minInvDist_nonneg (by positivity) _) q M q hq
      _ ≤ ∑ b ∈ range ((M - q) / q + 1),
            (3 * (X / q) * ((b : ℝ) + 1)⁻¹ + 4 * q * (Real.log q + 1)) :=
          Finset.sum_le_sum fun b _ =>
            ((Finset.sum_le_sum fun m hm => minInvDist_mono_left (div_le_div_of_nonneg_left hX
              (by positivity) (by cast_linarith [(Finset.mem_Ioc.mp hm).1])) _).trans
              (sum_Ioc_block_minInvDist_le (H := X / ((b + 1 : ℝ) * q)) (by positivity)
                (q + b * q) hq hcop hα)).trans_eq (by
                  rw [div_eq_mul_inv, mul_inv]
                  ring)
      _ = 3 * (X / q) * (∑ b ∈ range ((M - q) / q + 1), ((b : ℝ) + 1)⁻¹) +
            4 * ((((M - q) / q + 1 : ℕ) : ℝ) * q) * (Real.log q + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ ≤ 3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by gcongr

/-- Foundational step toward `#17963`: Vinogradov spacing bound for reciprocal heights `X / m`
over `Ioc 0 M` (after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_minInvDist_div_le (M : ℕ) {X : ℝ} (hX : 0 ≤ X)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist (X / m) (α * m) ≤
      10 * (X / q + M + q) * (Real.log (max (M : ℝ) q) + 1) := by
  have hlog_M := (log_cast_add_one_le (le_max_left M q)).2
  have hlog_q := (log_cast_add_one_le (le_max_right M q)).2
  rw [Nat.cast_max] at hlog_M hlog_q
  have hpart1 :=
    ((Finset.sum_le_sum fun m hm => minInvDist_mono_left (div_le_self hX
      (Nat.one_le_cast.mpr (Finset.mem_Ioc.mp hm).1)) _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (min_le_right M _))
        fun _ _ _ => minInvDist_nonneg hX _)).trans (sum_Ioc_half_minInvDist_le X hq hcop hα)
  have hpart2 : ∑ m ∈ Ioc (min M (q / 2)) (min M q), minInvDist (X / m) (α * m) ≤
      6 * (X / q) + 4 * q * (Real.log q + 1) :=
    (Finset.sum_le_sum fun m hm => minInvDist_mono_left (by
      have := Finset.mem_Ioc.mp hm
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
      cast_nlinarith [show q ≤ 2 * m by omega]) _).trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _)
        ((min_le_right _ _).trans (by omega)))
        fun _ _ _ => minInvDist_nonneg (by positivity) _).trans
        ((sum_Ioc_block_minInvDist_le (H := 2 * X / q) (by positivity) 0 hq hcop hα).trans_eq
          (by ring))
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (min M q)) (min_le_left M q),
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (min M (q / 2))) (min_le_min_left M (by omega)),
    show Ioc (min M q) M = Ioc q M from Finset.ext fun _ => by simp only [Finset.mem_Ioc]; omega]
  nlinarith [hpart1, hpart2, sum_Ioc_minInvDist_div_tail_le M q hX hq hcop hα,
    Real.log_natCast_nonneg q, div_nonneg hX (Nat.cast_nonneg q),
    (Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-! ### Vaughan–Vinogradov exponential sum bounds -/

private theorem nat_log2_add_one_le (N : ℕ) : (Nat.log 2 N : ℝ) + 1 ≤ 2 * (Real.log N + 1) := by
  have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N :=
    (le_div_iff₀ (by linarith [Real.log_two_gt_d9])).mp <| by
      simpa only [← Real.log_div_log, Nat.cast_ofNat] using Real.natLog_le_logb N 2
  nlinarith [Real.log_two_gt_d9, Real.log_natCast_nonneg N]

private theorem sum_Ioc_minInvDist_diff_le (R₀ V K₀ k₁ : ℕ) (hk₁ : k₁ ∈ Ioc V K₀) (α : ℝ) :
    ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤
      R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) := by
  have hk₁_mem := Finset.mem_Ioc.mp hk₁
  rw [← Finset.add_sum_erase (Ioc V K₀) _ hk₁]
  refine add_le_add (minInvDist_le R₀ _) ?_
  have hdist : ∀ k₂ ∈ (Ioc V K₀).erase k₁,
      minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) =
        minInvDist R₀ (α * (((k₁ - k₂) + (k₂ - k₁) : ℕ) : ℝ)) := fun k₂ _ => by
    rcases le_total k₂ k₁ with h | h
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
    · rw [← minInvDist_neg (R₀ : ℝ), ← mul_neg, neg_sub, Nat.sub_eq_zero_of_le h, zero_add,
        Nat.cast_sub h]
  rw [Finset.sum_congr rfl hdist]
  refine sum_le_two_mul_sum_of_fiber_le_two _ (Ioc 0 K₀) (fun k₂ => (k₁ - k₂) + (k₂ - k₁))
    (fun h => minInvDist R₀ (α * h)) (fun k₂ hk₂ => ?_)
    (fun _ _ => minInvDist_nonneg (Nat.cast_nonneg _) _) fun h _ => ?_
  · obtain ⟨hne, hk₂'⟩ := Finset.mem_erase.mp hk₂
    have := Finset.mem_Ioc.mp hk₂'
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · exact (Finset.card_le_card (t := {k₁ - h, k₁ + h}) fun k₂ hk₂ => by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk₂ ⊢
      omega).trans Finset.card_le_two

/-- Foundational step toward `#17963`: Type II bilinear exponential sum bound via Cauchy–Schwarz
dispersion and Vinogradov spacing (after [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]),
bounding `∑_{L₀ < m ≤ R₀} ∑_{V < k ≤ N/m} α_coeff m * β_coeff k * Real.fourierChar (α * m * k)`. -/
theorem norm_bilinear_typeII_fourierChar_le (L₀ R₀ V N q : ℕ) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (α_coeff β_coeff : ℕ → ℂ) :
    ‖∑ m ∈ Ioc L₀ R₀, α_coeff m * ∑ k ∈ Ioc V (N / m),
        β_coeff k * (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤
      Real.sqrt ((∑ m ∈ Ioc L₀ R₀, ‖α_coeff m‖ ^ 2) *
        (∑ k ∈ Ioc V (N / (L₀ + 1)), ‖β_coeff k‖ ^ 2) *
        (R₀ + 8 * ((N / (L₀ + 1) : ℕ) / (q : ℝ) + 1) * (R₀ + q * (Real.log q + 1)))) := by
  set K₀ := N / (L₀ + 1)
  simp_rw [← Nat.cast_mul]
  refine norm_bilinear_typeII_le_of_inner L₀ R₀ V N α_coeff β_coeff
    (fun n => (Real.fourierChar (α * n) : ℂ))
    (D := (R₀ : ℝ) + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) fun k₁ hk₁ => ?_
  have h1 : ∑ k₂ ∈ Ioc V K₀,
      ‖∑ m ∈ Ioc L₀ (min R₀ (min (N / k₁) (N / k₂))),
        (Real.fourierChar (α * ((m * k₁ : ℕ) : ℝ)) : ℂ) *
          star (Real.fourierChar (α * ((m * k₂ : ℕ) : ℝ)) : ℂ)‖ ≤
      ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) := Finset.sum_le_sum fun k₂ _ => by
    simp_rw [Circle.star_addChar, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
      show ∀ m : ℕ, α * ((m * k₁ : ℕ) : ℝ) + -(α * ((m * k₂ : ℕ) : ℝ)) =
        α * ((k₁ : ℝ) - k₂) * m from fun m => by push_cast; ring]
    exact (norm_sum_Ioc_fourierChar_le_minInvDist _ _ _).trans (minInvDist_mono_left
      (Nat.cast_le.mpr ((Nat.sub_le _ L₀).trans (min_le_left R₀ _))) _)
  have h3 : 0 ≤ (R₀ : ℝ) + q * (Real.log q + 1) := by nlinarith [Real.log_natCast_nonneg q]
  nlinarith [h1, sum_Ioc_minInvDist_diff_le R₀ V K₀ k₁ hk₁ α,
    sum_Ioc_minInvDist_const_le K₀ (H := (R₀ : ℝ)) (Nat.cast_nonneg _) hq hcop hα,
    show ((K₀ / q : ℕ) : ℝ) ≤ (K₀ : ℝ) / q from Nat.cast_div_le]

private theorem rpow_le_E_sq_triple (N q : ℕ) {K E : ℝ} (hK : 0 ≤ K)
    (hE : E = (N : ℝ) / Real.sqrt q + Real.sqrt (N * K) + Real.sqrt (N * q)) :
    (N : ℝ) * K ≤ E ^ 2 ∧ (N : ℝ) ^ 2 / q ≤ E ^ 2 ∧ (N : ℝ) * q ≤ E ^ 2 := by
  have h1 : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h2 : 0 ≤ Real.sqrt (N * K) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (N * q) := Real.sqrt_nonneg _
  refine ⟨by nlinarith [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hK)], ?_,
    by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N * q)]⟩
  rw [← Real.sq_sqrt (Nat.cast_nonneg q), ← div_pow]
  nlinarith

private theorem vaughan_cutoff_bounds {N : ℕ} (hN : 1 ≤ N) {α β τ θ : ℝ}
    (hsum : α + β = 1) (h2α : 2 * α = τ) (h1β : (1 + β) / 2 = θ) :
    let U := Nat.floor ((N : ℝ) ^ α)
    (U : ℝ) ≤ (N : ℝ) ^ α ∧ ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ τ ∧
      ((N / (U + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ β ∧
      Real.sqrt (N * (N : ℝ) ^ β) = (N : ℝ) ^ θ := by
  intro U
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
  refine ⟨hU_le,
    (Nat.cast_mul (α := ℝ) U U).symm ▸ (mul_le_mul hU_le hU_le (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by rw [← Real.rpow_add hN_pos, ← two_mul, h2α]),
    ((by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_div_le (m := N) (n := U + 1)) :
        ((N / (U + 1) : ℕ) : ℝ) ≤ N / ((U : ℝ) + 1)).trans
      (div_le_div_of_nonneg_left hN_pos.le (by positivity) (Nat.lt_floor_add_one _).le)).trans_eq
      (by rw [div_eq_iff (by positivity), ← Real.rpow_add hN_pos, add_comm, hsum, Real.rpow_one]),
    ?_⟩
  rw [← h1β, show (N : ℝ) * (N : ℝ) ^ β = ((N : ℝ) ^ ((1 + β) / 2)) ^ 2 by
      rw [sq, ← Real.rpow_add hN_pos, show (1 + β) / 2 + (1 + β) / 2 = 1 + β by ring,
        Real.rpow_add hN_pos, Real.rpow_one],
    Real.sqrt_sq (by positivity)]

private theorem norm_fourierChar_of_cutoff_regime {N q deg : ℕ} (hN : 1 ≤ N)
    {C c0 θ : ℝ} (hC : 0 ≤ C) (hCc0 : C ≤ c0) {z : ℂ} (htriv : ‖z‖ ≤ C * N)
    (hbig : q ≤ N → 1 ≤ Real.log N + 1 →
      ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ deg) :
    ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
      (Real.log N + 1) ^ deg := by
  have hL1 : 1 ≤ Real.log N + 1 := by linarith [Real.log_natCast_nonneg N]
  rcases le_or_gt q N with hqN | hNq
  · exact hbig hqN hL1
  · have hNE : (N : ℝ) ≤ (N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q) := by
      have hsq : (N : ℝ) ≤ Real.sqrt (N * q) :=
        Real.le_sqrt_of_sq_le ((sq (N : ℝ)).symm ▸ by exact_mod_cast Nat.mul_le_mul_left N hNq.le)
      linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q),
        Real.rpow_nonneg (Nat.cast_nonneg N) θ]
    exact (htriv.trans (mul_le_mul hCc0 hNE (Nat.cast_nonneg N) (hC.trans hCc0))).trans
      (le_mul_of_one_le_right (mul_nonneg (hC.trans hCc0) (by positivity)) (one_le_pow₀ hL1))

private theorem sum_Ioc_complex_ofReal_norm_sq_le (L R : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc L R, ‖(g m : ℂ)‖ ^ 2 ≤ ∑ m ∈ Ioc 0 R, g m ^ 2 :=
  (Finset.sum_congr rfl fun m _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      fun _ _ _ => sq_nonneg _)

private theorem cast_U_le_E {N q U deg : ℕ} (hN : 1 ≤ N) {α θ : ℝ} (hαθ : α ≤ θ)
    (hU : (U : ℝ) ≤ (N : ℝ) ^ α) :
    (U : ℝ) ≤ ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) * (Real.log N + 1) ^ deg :=
  ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    |>.trans' (hU.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hαθ))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [Real.log_natCast_nonneg N])))

private theorem sum_Icc_dyadic_le {a b N : ℕ} {B : ℝ} {f : ℕ → ℝ} (hb : b ≤ Nat.log 2 N)
    (hB : 0 ≤ B) (hf : ∀ j ∈ Icc a b, f j ≤ B) :
    ∑ j ∈ Icc a b, f j ≤ 2 * (Real.log N + 1) * B :=
  ((Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans <|
    mul_le_mul_of_nonneg_right
      ((by exact_mod_cast (by simp only [Nat.card_Icc]; omega : (Icc a b).card ≤ Nat.log 2 N + 1) :
        ((Icc a b).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1).trans (nat_log2_add_one_le N)) hB

private theorem norm_sum_Ioc_fourierChar_mul_le (α : ℝ) {d t M : ℕ} (ht : t ≤ M) :
    ‖∑ k ∈ Ioc 0 t, (Real.fourierChar (α * (d * k : ℝ)) : ℂ)‖ ≤
      minInvDist (M : ℝ) (α * d) := by
  simpa only [mul_assoc, Nat.sub_zero] using
    (norm_sum_Ioc_fourierChar_le_minInvDist 0 t (α * d)).trans
      (minInvDist_mono_left (Nat.cast_le.mpr ht) _)

private theorem norm_sum_dyadic_vaughan_typeII_fourierChar_le (N U q deg : ℕ)
    (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {c : ℕ → ℝ} {A_sq K_max θ C_tII : ℝ} (hA_sq : 0 ≤ A_sq) (hC_nn : 0 ≤ C_tII)
    (hNU : ((N / (U + 1) : ℕ) : ℝ) ≤ K_max) (hsqrt : Real.sqrt (N * K_max) = (N : ℝ) ^ θ)
    (hC : 328 * A_sq * (Real.log N + 1) ^ 4 ≤ (C_tII * (Real.log N + 1) ^ deg) ^ 2)
    (hc_sq : ∀ R, R ≤ N / (U + 1) → ∑ m ∈ Ioc 0 R, (c m) ^ 2 ≤ A_sq * R) :
    ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (U + 1))),
        ‖∑ m ∈ dyadicBlock U (N / (U + 1)) j, (c m : ℂ) *
          ∑ k ∈ Ioc U (N / m), (vaughanTypeIICoeff (R := ℝ) U k : ℂ) *
            (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤
      C_tII * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ (deg + 1) := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * K_max) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hL1 : 1 ≤ L := by linarith [Real.log_natCast_nonneg N]
  obtain ⟨hlogq, hlog_q⟩ := log_cast_add_one_le hqN
  have hK0 : 0 ≤ K_max := (Nat.cast_nonneg _).trans hNU
  have hE_terms := rpow_le_E_sq_triple N q hK0 (rfl : E = _)
  rw [← hsqrt]
  refine (sum_Icc_dyadic_le (B := C_tII / 2 * E * L ^ deg)
    (Nat.log_mono_right (Nat.div_le_self N (U + 1))) (by positivity) fun j _ => ?_).trans_eq
    (by
      dsimp only [E, L]
      ring)
  set L₀ := max U (2 ^ j - 1)
  set R₀ := min (N / (U + 1)) (2 ^ (j + 1) - 1)
  set K₀ := N / (L₀ + 1)
  rw [dyadicBlock_def U (N / (U + 1)) j]
  have hR₀K₀ : (R₀ : ℝ) * K₀ ≤ 2 * N := by exact_mod_cast (Nat.mul_le_mul_right K₀
    (dyadicBlock_right_le_double U _ j)).trans ((Nat.mul_le_mul_left 2
    (Nat.mul_div_le N (L₀ + 1))).trans_eq' (mul_assoc 2 (L₀ + 1) K₀).symm)
  have hα_sq := (sum_Ioc_complex_ofReal_norm_sq_le L₀ R₀ c).trans (hc_sq R₀ (min_le_left _ _))
  have hlog_K₀ := log_cast_add_one_le (Nat.div_le_self N (L₀ + 1))
  have hβ_sq : ∑ k ∈ Ioc U K₀, ‖(vaughanTypeIICoeff (R := ℝ) U k : ℂ)‖ ^ 2 ≤ K₀ * L ^ 3 :=
    ((sum_Ioc_complex_ofReal_norm_sq_le U K₀ _).trans (sum_Ioc_vaughanTypeIICoeff_sq_le U K₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_K₀.1 hlog_K₀.2 3) (Nat.cast_nonneg _))
  have hR₀K : (R₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr (min_le_left _ _)).trans hNU
  have hK₀K : (K₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr
    (Nat.div_le_div_left (Nat.succ_le_succ (le_max_left _ _)) (Nat.succ_pos U))).trans hNU
  have hD_le : (R₀ : ℝ) * K₀ *
      (R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) ≤ 82 * E ^ 2 * L :=
    calc _ = 9 * ((R₀ : ℝ) * K₀) * R₀ + 8 * ((R₀ : ℝ) * K₀) ^ 2 / q +
            8 * ((R₀ : ℝ) * K₀) * (K₀ + q) * (Real.log q + 1) := by
          field_simp [(Nat.cast_pos.mpr hq).ne']
          ring
      _ ≤ 9 * (2 * (N : ℝ)) * K_max + 8 * (2 * (N : ℝ)) ^ 2 / q +
            8 * (2 * (N : ℝ)) * (K_max + q) * L := by gcongr
      _ = 18 * (N * K_max) + 32 * ((N : ℝ) ^ 2 / q) + 16 * ((N * K_max + N * q) * L) := by ring
      _ ≤ 82 * E ^ 2 * L := by
          linarith [hE_terms.1, hE_terms.2.1,
            mul_le_mul_of_nonneg_right (add_le_add hE_terms.1 hE_terms.2.2) (by linarith : 0 ≤ L),
            mul_le_mul_of_nonneg_left hL1 (sq_nonneg E)]
  refine (norm_bilinear_typeII_fourierChar_le L₀ R₀ U N q hq hcop hα _ _).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul (mul_le_mul hα_sq hβ_sq (by positivity)
      (by positivity)) le_rfl (by positivity) (by positivity)).trans ?_⟩)
  nlinarith [mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ A_sq * L ^ 3),
    mul_le_mul_of_nonneg_right hC (sq_nonneg E)]

private theorem sum_Ioc_minInvDist_div_le_log {M N q : ℕ} (hMN : M ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist ((N : ℝ) / m) (α * m) ≤
      10 * ((N : ℝ) / q + M + q) * (Real.log N + 1) := by
  have hlog := log_cast_add_one_le (max_le hMN hqN)
  rw [Nat.cast_max] at hlog
  exact (sum_Ioc_minInvDist_div_le M (Nat.cast_nonneg N) hq hcop hα).trans
    (mul_le_mul_of_nonneg_left hlog.2 (by positivity))

private theorem sum_Ioc_divisor_card_minInvDist_div_le (M N q : ℕ) (hMN : M ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ}
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, (m.divisors.card : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤
      24 * ((N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hL1 : 1 ≤ L := by linarith [Real.log_natCast_nonneg N]
  have hE_tri := rpow_le_E_sq_triple N q (Nat.cast_nonneg M) (rfl : E = _)
  have hsum_div : (N : ℝ) * ∑ m ∈ Ioc 0 M, minInvDist ((N : ℝ) / m) (α * m) ≤
      30 * E ^ 2 * L :=
    ((mul_le_mul_of_nonneg_left (sum_Ioc_minInvDist_div_le_log hMN hq hqN hcop hα)
      (Nat.cast_nonneg N)).trans_eq (by ring : _ = 10 * ((N : ℝ) ^ 2 / q + (N : ℝ) * M +
        (N : ℝ) * q) * L)).trans (mul_le_mul_of_nonneg_right
      (by linarith [hE_tri.1, hE_tri.2.1, hE_tri.2.2]) (by linarith))
  rw [sum_Ioc_eq_sum_dyadic 0 M]
  refine (sum_Icc_dyadic_le (B := 12 * E * L ^ 2) (Nat.log_mono_right hMN) (by positivity)
    fun j _ => ?_).trans_eq (by ring)
  set P := 2 ^ j
  have hP_posR : (0 : ℝ) < P := Nat.cast_pos.mpr Nat.one_le_two_pow
  set K := min M (2 * P - 1)
  have hlogK := log_cast_add_one_le (k := K) ((min_le_left _ _).trans hMN)
  have hd_sq : ∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) ^ 2 ≤ 2 * P * L ^ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (by
      rw [dyadicBlock_def]
      exact Finset.Ioc_subset_Ioc (Nat.zero_le _) (by omega)) fun _ _ _ => sq_nonneg _).trans
      ((sum_Ioc_divisor_card_sq_le K).trans (mul_le_mul
        (by exact_mod_cast (min_le_right M (2 * P - 1)).trans (by omega) : (K : ℝ) ≤ 2 * P)
        (pow_le_pow_left₀ hlogK.1 hlogK.2 3) (pow_nonneg hlogK.1 3) (by positivity)))
  have hmin_sq2 : (P : ℝ) * ∑ m ∈ dyadicBlock 0 M j,
      (minInvDist ((N : ℝ) / m) (α * m)) ^ 2 ≤ 30 * E ^ 2 * L :=
    ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun m hm => by
      have hbd : (P : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤ N :=
        (mul_le_mul_of_nonneg_left ((minInvDist_le _ _).trans (div_le_div_of_nonneg_left
          (Nat.cast_nonneg N) hP_posR (by exact_mod_cast (mem_dyadicBlock_iff.mp hm).2.1)))
          hP_posR.le).trans_eq (mul_div_cancel₀ _ hP_posR.ne')
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd (minInvDist_nonneg (by positivity) _))).trans <|
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_dyadicBlock_iff.mp hm).1)
        fun _ _ _ => mul_nonneg (Nat.cast_nonneg N) (minInvDist_nonneg (by positivity) _)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans hsum_div
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left (by
    nlinarith [mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq (dyadicBlock 0 M j)
      (fun m => (m.divisors.card : ℝ)) (fun m => minInvDist ((N : ℝ) / m) (α * m))) hP_posR.le,
      mul_le_mul hd_sq hmin_sq2 (by positivity) (by positivity),
      show (0 : ℝ) ≤ (P : ℝ) * E ^ 2 * L ^ 4 by positivity]) hP_posR)

/-- Foundational step toward `#17963`: minor-arc Vaughan–Vinogradov exponential sum bound for
the von Mangoldt function with `U = V = ⌊N ^ (2 / 5)⌋` (after [Vaughan1977]; [Davenport2000];
[IwaniecKowalski2004]; [Vaughan1997]; explicit finite-cutoff constant `80`, not a verbatim
constant from the cited texts). -/
theorem norm_sum_vonMangoldt_fourierChar_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤
      80 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 4 := by
  have hlog4 : Real.log 4 + 4 < (27 : ℝ) / 5 := by linarith [Real.log_two_lt_d9, Real.log_four_eq]
  refine norm_fourierChar_of_cutoff_regime hN (deg := 4) (C := (27 : ℝ) / 5) (c0 := 80)
    (θ := (4 : ℝ) / 5) (by norm_num) (by norm_num) (by
      simpa only [Complex.real_smul, min_self] using (norm_vaughan_head_le (f := fun n =>
        (Real.fourierChar (α * n) : ℂ)) N N fun _ _ => (Circle.norm_coe _).le).trans
        (mul_le_mul_of_nonneg_right hlog4.le (Nat.cast_nonneg _))) fun hq_le_N hL1 => ?_
  let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  obtain ⟨hU_le, hU_sq, hNU, hsqrtE⟩ := vaughan_cutoff_bounds hN
    (α := (2 : ℝ) / 5) (β := 3 / 5) (τ := 4 / 5) (θ := 4 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  set U := Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 5))
  have htII := norm_sum_dyadic_vaughan_typeII_fourierChar_le N U q 3 hq hq_le_N
    hcop hα (c := Λ) (A_sq := (Real.log 4 + 4) * L) (K_max := (N : ℝ) ^ ((3 : ℝ) / 5)) (C_tII := 44)
    (by positivity) (by norm_num) hNU hsqrtE
    (by
      have h1 : 328 * (Real.log 4 + 4) ≤ 44 ^ 2 * L := by nlinarith [hlog4, hL1]
      exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans hL1) 5)).trans_eq'
        (by dsimp only [L]; ring)).trans_eq (by dsimp only [L]; ring))
    fun R hR => by
      rcases eq_or_ne R 0 with rfl | hR0
      · simp
      · exact (sum_Ioc_vonMangoldt_sq_le (Nat.pos_of_ne_zero hR0)).trans
          ((mul_le_mul_of_nonneg_left
            (show Real.log R ≤ L by
              linarith [(log_cast_add_one_le (hR.trans (Nat.div_le_self N _))).2])
            (by positivity)).trans_eq (by ring))
  have hmain := norm_sum_vonMangoldt_le_of_typeI_typeII N U U
    (fun n => (Real.fourierChar (α * n) : ℂ)) (B₁ := fun d => minInvDist ((N / d : ℕ) : ℝ) (α * d))
    (fun _ _ => (Circle.norm_coe _).le)
    (fun _ _ => by simpa only [Nat.cast_mul] using norm_sum_Ioc_fourierChar_mul_le α le_rfl)
    (fun _ _ _ ht => by
      simpa only [Nat.cast_mul] using norm_sum_Ioc_fourierChar_mul_le α (Finset.mem_Ioc.mp ht).2)
    fun _ _ => le_rfl
  simp_rw [Complex.real_smul, Nat.cast_mul] at hmain
  have htI_le (M : ℕ) (hM : M ≤ U * U) : Real.log N *
      ∑ m ∈ Ioc 0 (min N M), minInvDist ((N / m : ℕ) : ℝ) (α * m) ≤ 10 * E * L ^ 4 := by
    have hEq : (q : ℝ) ≤ Real.sqrt (N * q) :=
      Real.le_sqrt_of_sq_le ((sq (q : ℝ)).symm ▸ by exact_mod_cast Nat.mul_le_mul_right q hq_le_N)
    have hEN : (N : ℝ) / q ≤ (N : ℝ) / Real.sqrt q := div_le_div_of_nonneg_left
      (Nat.cast_nonneg N) (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]⟩)
    have hsum : ∑ m ∈ Ioc 0 (min N M), minInvDist ((N / m : ℕ) : ℝ) (α * m) ≤ 10 * E * L :=
      ((Finset.sum_le_sum fun _ _ => minInvDist_mono_left Nat.cast_div_le _).trans
        (sum_Ioc_minInvDist_div_le_log (min_le_left N M) hq hq_le_N hcop hα)).trans
        (mul_le_mul_of_nonneg_right (by
          dsimp only [E]
          linarith [(Nat.cast_le.mpr ((min_le_right N M).trans hM)).trans hU_sq]) (by linarith))
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith [Real.log_natCast_nonneg N, show (0 : ℝ) ≤ E by positivity,
      show Real.log N ≤ L by linarith]
  change _ ≤ 80 * E * L ^ 4
  nlinarith [hmain, hlog4, htI_le (U * U) le_rfl, htI_le U (Nat.le_mul_self U), htII,
    (cast_U_le_E (deg := 4) hN (show (2 : ℝ) / 5 ≤ 4 / 5 by norm_num) hU_le : (U : ℝ) ≤ E * L ^ 4),
    (Nat.cast_nonneg U : (0 : ℝ) ≤ U), show (0 : ℝ) ≤ E * L ^ 4 by positivity]

/-- Foundational step toward `#17963`: minor-arc exponential sum bound for the Möbius function
with `N ^ (5 / 6)` exponent obtained via Vaughan's decomposition at `U = V = ⌊N ^ (1 / 3)⌋` and
Cauchy–Schwarz on `d(m)` (after [Davenport2000]; [IwaniecKowalski2004]; explicit finite-cutoff
constant `50`, not a verbatim constant from the cited texts). -/
theorem norm_sum_moebius_fourierChar_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ioc 0 N, (μ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤
      50 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((5 : ℝ) / 6) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  have hhead_le (M : ℕ) :
      ‖∑ n ∈ Ioc 0 M, (μ n : ℂ) * (Real.fourierChar (α * n) : ℂ)‖ ≤ M :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ => by
      rw [norm_mul, Complex.norm_intCast, Circle.norm_coe, mul_one]
      exact_mod_cast (abs_moebius_le_one (n := n)))).trans_eq (by simp)
  refine norm_fourierChar_of_cutoff_regime hN (deg := 3) (C := 1) (c0 := 50) (θ := (5 : ℝ) / 6)
    zero_le_one (by norm_num) ((hhead_le N).trans_eq (one_mul _).symm) fun hq_le_N hL1 => ?_
  set U := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
  obtain ⟨hU_le, hU_sq, hNU, hsqrt23⟩ := vaughan_cutoff_bounds hN
    (α := (1 : ℝ) / 3) (β := 2 / 3) (τ := 2 / 3) (θ := 5 / 6) (by norm_num) (by norm_num)
    (by norm_num)
  let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((5 : ℝ) / 6) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hvaughan := sum_Ioc_moebius_smul_eq_vaughan (R := ℝ) (M := ℂ) N U U
    (fun n => (Real.fourierChar (α * n) : ℂ))
  simp_rw [Complex.real_smul, Complex.ofReal_intCast, Nat.cast_mul] at hvaughan
  have htI : ‖∑ m ∈ Ioc 0 (min N (U * U)),
      (vaughanMoebiusTypeICoeff (R := ℝ) U U m : ℂ) *
        ∑ k ∈ Ioc 0 (N / m), (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤ 24 * E * L ^ 3 := by
    have hmin : Real.sqrt (N * (min N (U * U) : ℕ)) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (min_le_right _ _)).trans
        hU_sq) (Nat.cast_nonneg _))).trans_eq hsqrt23
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)).trans
      ((sum_Ioc_divisor_card_minInvDist_div_le (min N (U * U)) N q (min_le_left _ _) hq hq_le_N
        hcop hα).trans (by dsimp only [E]; gcongr))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_vaughanMoebiusTypeICoeff_le_card_divisors U U m)
      ((norm_sum_Ioc_fourierChar_mul_le α le_rfl).trans (minInvDist_mono_left Nat.cast_div_le _))
      (norm_nonneg _) (by positivity)
  have htII : ‖∑ m ∈ Ioc U (N / (U + 1)), (μ m : ℂ) *
        ∑ k ∈ Ioc U (N / m), (vaughanTypeIICoeff (R := ℝ) U k : ℂ) *
          (Real.fourierChar (α * (m * k)) : ℂ)‖ ≤ 20 * E * L ^ 3 := by
    rw [sum_Ioc_eq_sum_dyadic]
    simp_rw [show ∀ m : ℕ, (μ m : ℂ) = ((μ m : ℝ) : ℂ) from fun m => by simp]
    refine (norm_sum_le _ _).trans (norm_sum_dyadic_vaughan_typeII_fourierChar_le N U q 2 hq
      hq_le_N hcop hα (c := fun m => (μ m : ℝ)) (A_sq := 1)
      (K_max := (N : ℝ) ^ ((2 : ℝ) / 3)) (C_tII := 20) zero_le_one (by norm_num) hNU hsqrt23
      (by nlinarith [pow_nonneg (zero_le_one.trans hL1) 4])
      fun R _ => (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun m _ => by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := m))).trans_eq
        (by simp))
  rw [hvaughan]
  change _ ≤ 50 * E * L ^ 3
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith [(hhead_le (min N U)).trans (Nat.cast_le.mpr (min_le_right N U)), htI, htII,
    (cast_U_le_E (deg := 3) hN (show (1 : ℝ) / 3 ≤ 5 / 6 by norm_num) hU_le : (U : ℝ) ≤ E * L ^ 3),
    show (0 : ℝ) ≤ E * L ^ 3 by positivity]

private example : minInvDist 5 0 = 5 := by
  rw [minInvDist_def]
  simp

end Cslib.NumberTheory.VaughanIdentity
