/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Tactic.FinsetCard

/-!
# Kloosterman Moments and Salié's (1931) Exact Twisted Evaluation

This module defines the Kloosterman sum `kloostermanSum` and the Salié twisted Kloosterman sum
`salieSum` over an arbitrary finite field `F`, and establishes:

* Symmetry, reality, degenerate `a = 0` value, and exact 1st, 2nd, and 3rd moments of Kloosterman
  sums over every finite field `F` (including characteristics `2` and `3`).
* Salié's (1931) closed-form evaluation of `salieSum` via quadratic Gauss sums and the immediate
  `‖salieSum ψ a b‖ ≤ 2 √|F|` bound in odd characteristic.

## Main results

* `Cslib.NumberTheory.kloostermanSum`, `Cslib.NumberTheory.salieSum`: Kloosterman and Salié sums.
* `Cslib.NumberTheory.kloostermanSum_comm`, `Cslib.NumberTheory.kloostermanSum_one_eq_sum_ite`,
  `Cslib.NumberTheory.kloostermanSum_zero_left`: symmetry, full-field `ite` rewrite, and
  degenerate `a = 0` evaluation shared with the Weil-bound and modular-inverse submodules.
* `Cslib.NumberTheory.kloostermanSum_moments`: combined statement of all symmetry, reality, and
  1st–3rd moment identities.
* `Cslib.NumberTheory.salieSum_eq_and_norm_le`: Salié's exact closed form and `2 √|F|` bound.

## References

* H. Salié, *Über die Kloostermanschen Summen `S(u, v; q)`*, Math. Z. 34 (1931), 91–109.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004, Ch. 11.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

universe u

/-! ### Definitions and elementary symmetries -/

section BasicDefs

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Kloosterman sum `K(a, b; ψ) = ∑ x : Fˣ, ψ (a * x + b * x⁻¹)` over any finite field `F`. -/
@[expose] noncomputable def kloostermanSum (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

/-- Salié twisted Kloosterman sum `S(a, b; ψ) = ∑ x : Fˣ, χ₂(x) * ψ(a * x + b * x⁻¹)`. -/
@[expose] noncomputable def salieSum (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, (quadraticChar F (x : F) : ℂ) * ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

/-- Symmetry of Kloosterman sums `K(a, b; ψ) = K(b, a; ψ)` via `x ↦ x⁻¹`. -/
theorem kloostermanSum_comm (ψ : AddChar F ℂ) (a b : F) :
    kloostermanSum ψ a b = kloostermanSum ψ b a :=
  Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun _ => by simp [add_comm]

private theorem kloostermanSum_im_eq_zero (ψ : AddChar F ℂ) (a b : F) :
    (kloostermanSum ψ a b).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [kloostermanSum, map_sum]
  refine Fintype.sum_equiv
    { toFun := fun x : Fˣ => -x, invFun := fun x => -x, left_inv := neg_neg, right_inv := neg_neg }
    _ _ fun x => ?_
  change (starRingEnd ℂ) (ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))) =
    ψ (a * ((-x : Fˣ) : F) + b * (((-x)⁻¹ : Fˣ) : F))
  rw [← AddChar.map_neg_eq_conj]
  congr 1
  simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg]
  ring

/-- Express `kloostermanSum ψ 1 a` as a full-field sum with `0` at `x = 0`. -/
theorem kloostermanSum_one_eq_sum_ite (ψ : AddChar F ℂ) (a : F) :
    (∑ x : F, if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹)) = kloostermanSum ψ 1 a := by
  have hu := sum_units_eq_sum_sub_zero (fun x : F => if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹))
  simp only [↓reduceIte, sub_zero] at hu
  exact hu.symm.trans (sum_congr rfl fun u _ => by
    rw [ite_eq_right u.ne_zero, one_mul, Units.val_inv_eq_inv_val])

end BasicDefs

/-! ### Exact 1st, 2nd, and 3rd Kloosterman moments -/

section KloostermanMoments

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Degenerate Kloosterman sum `K(0, b; ψ) = -1` for `b ≠ 0`. -/
theorem kloostermanSum_zero_left {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    kloostermanSum ψ 0 b = -1 := by
  dsimp only [kloostermanSum]
  simp only [zero_mul, zero_add]
  rw [Fintype.sum_equiv (Equiv.inv Fˣ) (fun x : Fˣ => ψ (b * ↑x⁻¹)) (fun y : Fˣ => ψ (b * ↑y))
      (fun _ => rfl), sum_units_eq_sum_sub_zero (fun y => ψ (b * y)),
    sum_addChar_mul_left_eq_zero hψ hb, mul_zero, ψ.map_zero_eq_one, zero_sub]

private theorem sum_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    (∑ a : F, kloostermanSum ψ a b) = 0 := by
  simp_rw [kloostermanSum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp_rw [ψ.map_add_eq_mul, ← sum_mul]
  rw [AddChar.sum_mulShift (x : F) (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite,
    Nat.cast_zero, ite_eq_right x.ne_zero, zero_mul]

private theorem sum_norm_sq_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F := by
  let q := Fintype.card F
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hterm : ∀ a : F, ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ) =
      kloostermanSum ψ a b * (starRingEnd ℂ) (kloostermanSum ψ a b) := fun a => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hterm]
  simp_rw [kloostermanSum, map_sum, sum_mul, mul_sum]
  rw [show (∑ a : F, ∑ x : Fˣ, ∑ y : Fˣ,
      ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) *
        (starRingEnd ℂ) (ψ (a * (y : F) + b * ((y⁻¹ : Fˣ) : F)))) =
      ∑ x : Fˣ, ∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
        ∑ a : F, ψ (a * ((x : F) - (y : F))) by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [← AddChar.map_neg_eq_conj, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      exact congrArg ψ (by ring)]
  simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero,
    sub_eq_zero, ← Units.ext_iff]
  have hdiag : ∀ x : Fˣ, (∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
      if x = y then (Fintype.card F : ℂ) else 0) = (q : ℂ) := fun x => by
    rw [sum_eq_single_of_mem x (mem_univ x) fun y _ hyx => by rw [ite_eq_right hyx.symm, mul_zero],
      sub_self, mul_zero, ψ.map_zero_eq_one, one_mul, ite_eq_left rfl]
  simp_rw [hdiag, sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
  push_cast [Fintype.card_pos (α := F)]
  ring

private theorem card_units_filter_eq (P : F → Prop) [DecidablePred P] :
    #(univ.filter fun u : Fˣ => P (u : F)) = #((univ.erase (0 : F)).filter P) := by
  rw [← card_image_of_injective _ Units.val_injective]
  congr 1
  ext t
  simp only [mem_image, mem_filter, mem_univ, mem_erase, true_and, and_true]
  exact ⟨fun ⟨u, hP, htu⟩ => ⟨htu ▸ u.ne_zero, htu ▸ hP⟩,
    fun ⟨ht0, hP⟩ => ⟨Units.mk0 t ht0, hP, rfl⟩⟩

private theorem sum_cube_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    (∑ a : F, kloostermanSum ψ a b ^ 3) =
      (Fintype.card F : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) +
        2 * (Fintype.card F : ℂ) := by
  let q := Fintype.card F
  rw [show (∑ a : F, kloostermanSum ψ a b ^ 3) =
      ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
        ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
          if (x : F) + (y : F) + (z : F) = 0 then (q : ℂ) else 0 by
    simp_rw [pow_three, kloostermanSum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ =>
      sum_comm.trans (sum_congr rfl fun z _ => ?_))
    rw [show (if (x : F) + (y : F) + (z : F) = 0 then (q : ℂ) else 0) =
        ∑ a : F, ψ (a * ((x : F) + (y : F) + (z : F))) by
      rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero],
      mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      exact congrArg ψ (by ring)]
  let w (u : Fˣ) : F := b * (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹)
  have hreidx (x : Fˣ) :
      (∑ y : Fˣ, ∑ z : Fˣ,
          ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
            if (x : F) + (y : F) + (z : F) = 0 then (q : ℂ) else 0) =
        ∑ u : Fˣ, if (1 : F) + (u : F) ≠ 0 then
          (q : ℂ) * ψ (0 * (x : F) + w u * ((x⁻¹ : Fˣ) : F)) else 0 :=
    (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun u => by
      symm
      change (∑ z : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) + (((x * u)⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
          if (x : F) + ((x * u : Fˣ) : F) + (z : F) = 0 then (q : ℂ) else 0) = _
      by_cases hu1 : (1 : F) + (u : F) ≠ 0
      · have hxu_ne : (x : F) + ((x * u : Fˣ) : F) ≠ 0 := by
          rw [Units.val_mul, show (x : F) + (x : F) * (u : F) = (x : F) * (1 + (u : F)) by ring]
          exact mul_ne_zero x.ne_zero hu1
        let z₀ : Fˣ := Units.mk0 (-((x : F) + ((x * u : Fˣ) : F))) (neg_ne_zero.mpr hxu_ne)
        rw [ite_eq_left hu1, sum_eq_single_of_mem z₀ (mem_univ z₀) fun z _ hzne => by
            rw [ite_eq_right (fun h0 => hzne (Units.ext
              (by simpa [z₀] using eq_neg_of_add_eq_zero_right h0))), mul_zero],
          ite_eq_left (by simp [z₀]), mul_comm]
        have := x.ne_zero
        have := u.ne_zero
        refine congrArg ((q : ℂ) * ψ ·) ?_
        simp only [z₀, w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp
        ring
      · rw [ite_eq_right hu1]
        push Not at hu1
        refine sum_eq_zero fun z _ => by
          rw [ite_eq_right (show (x : F) + ((x * u : Fˣ) : F) + (z : F) ≠ 0 by
            rw [Units.val_mul, show (x : F) + (x : F) * (u : F) = (x : F) * (1 + (u : F)) by ring,
              hu1, mul_zero, zero_add]
            exact z.ne_zero), mul_zero]).symm
  simp_rw [hreidx]
  rw [sum_comm]
  let S_good : Finset Fˣ := univ.filter fun u : Fˣ => (1 : F) + (u : F) ≠ 0
  rw [← sum_subset (subset_univ S_good) fun u _ hu =>
    sum_eq_zero fun _ _ => ite_eq_right (by simpa [S_good] using hu)]
  have hinner_x : ∀ u ∈ S_good,
      (∑ x : Fˣ, if (1 : F) + (u : F) ≠ 0 then
          (q : ℂ) * ψ (0 * (x : F) + w u * ((x⁻¹ : Fˣ) : F)) else 0) =
        (q : ℂ) * if (u : F) ^ 2 + (u : F) + 1 = 0 then ((q - 1 : ℕ) : ℂ) else -1 := fun u hu => by
    have hu1 : (1 : F) + (u : F) ≠ 0 := (mem_filter.mp hu).2
    simp_rw [ite_eq_left hu1, ← mul_sum]
    change (q : ℂ) * kloostermanSum ψ 0 (w u) = _
    split_ifs with hquad
    · simp [kloostermanSum, w, hquad, ψ.map_zero_eq_one, Fintype.card_units, q]
    · have := mul_ne_zero hb (mul_ne_zero hquad (inv_ne_zero (mul_ne_zero u.ne_zero hu1)))
      grind [kloostermanSum_zero_left]
  rw [sum_congr rfl hinner_x, ← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  let R_roots : Finset F := {t : F | t ^ 2 + t + 1 = 0}
  let U_roots : Finset Fˣ := S_good.filter fun u : Fˣ => (u : F) ^ 2 + (u : F) + 1 = 0
  have hS_card : #S_good = q - 2 := by
    rw [card_units_filter_eq F (fun t => (1 : F) + t ≠ 0),
      show (univ.erase (0 : F)).filter (fun t => (1 : F) + t ≠ 0) =
        (univ.erase (0 : F)).erase (-1 : F) from Finset.ext fun t => by
          simp only [mem_filter, mem_erase, mem_univ, and_true, ne_eq]
          exact ⟨fun ⟨ht0, h1⟩ => ⟨fun h => h1 (by rw [h, add_neg_cancel]), ht0⟩,
            fun ⟨ht1, ht0⟩ => ⟨ht0, fun h => ht1 (eq_neg_of_add_eq_zero_right h)⟩⟩,
      card_erase_of_mem (mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩),
      card_erase_of_mem (mem_univ 0), card_univ]
    rfl
  have hU_card : #U_roots = #R_roots := by
    rw [show U_roots = univ.filter (fun u : Fˣ => (u : F) ^ 2 + (u : F) + 1 = 0) by
      ext u
      simp only [U_roots, S_good, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hq h1 => one_ne_zero (α := F) (by linear_combination hq - ((u : F) + 1) * h1 + h1),
      card_units_filter_eq F (fun t => t ^ 2 + t + 1 = 0)]
    exact congrArg card (Finset.ext fun t => by
      simp only [R_roots, mem_filter, mem_erase, mem_univ, true_and, and_true,
        and_iff_right_iff_imp]
      exact fun hq h0 => by simp [h0] at hq)
  have hcomp : #(S_good.filter fun u : Fˣ => ¬ ((u : F) ^ 2 + (u : F) + 1 = 0)) =
      #S_good - #U_roots := by
    dsimp only [U_roots]
    finset_card
  have hle : #R_roots ≤ q - 2 := hU_card ▸ hS_card ▸ card_filter_le _ _
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  rw [hcomp, hU_card, hS_card]
  push_cast [hle, hq2, show 1 ≤ q by omega]
  ring

/-- Symmetry, reality, and exact 1st, 2nd, and Salié (1931) 3rd moments of Kloosterman sums over
every finite field `F` (including characteristics `2` and `3`). -/
theorem kloostermanSum_moments {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    (∀ a : F, kloostermanSum ψ a b = kloostermanSum ψ b a ∧ (kloostermanSum ψ a b).im = 0) ∧
      kloostermanSum ψ 0 b = -1 ∧
      (∑ a : F, kloostermanSum ψ a b) = 0 ∧
      (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F ∧
      (∑ a : F, kloostermanSum ψ a b ^ 3) =
        (Fintype.card F : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) +
          2 * (Fintype.card F : ℂ) :=
  ⟨fun a => ⟨kloostermanSum_comm ψ a b, kloostermanSum_im_eq_zero ψ a b⟩,
   kloostermanSum_zero_left F hψ hb,
   sum_kloostermanSum F hψ b,
   sum_norm_sq_kloostermanSum F hψ b,
   sum_cube_kloostermanSum F hψ hb⟩

/-! ### Salié's (1931) closed-form evaluation and `2 √|F|` bound -/

private theorem quadraticChar_eq_of_mul_eq_one {x y : F} (hx : x ≠ 0)
    (h : quadraticChar F x * quadraticChar F y = 1) :
    quadraticChar F y = quadraticChar F x := by
  linear_combination -quadraticChar F y * quadraticChar_sq_one hx + quadraticChar F x * h

private theorem quadraticChar_inv_eq {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x :=
  quadraticChar_eq_of_mul_eq_one F hx (by rw [← map_mul, mul_inv_cancel₀ hx, map_one])

private theorem sum_quadraticChar_fiber_add_inv (hchar : ringChar F ≠ 2) (t : F) :
    (∑ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
        (quadraticChar F (u : F) : ℂ)) =
      (quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ) := by
  have htwo_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hu_iff : ∀ u : Fˣ, ((u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) ↔ ((u : F) - 1) ^ 2 = t * (u : F) :=
    fun u => by
      have hu_ne := u.ne_zero
      rw [Units.val_inv_eq_inv_val]
      refine ⟨fun h => by
        have hm := congrArg (· * (u : F)) h
        rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne] at hm
        linear_combination hm, fun h => mul_right_cancel₀ hu_ne <| by
          rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne]
          linear_combination h⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hf0 : univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = 0) = {1} := by
      ext u
      rw [mem_filter, mem_singleton, hu_iff, zero_mul, sq_eq_zero_iff, sub_eq_zero,
        Units.ext_iff, Units.val_one]
      simp
    rw [hf0, sum_singleton, Units.val_one, map_one, quadraticChar_zero,
      show (0 + 4 : F) = (2 : F) ^ 2 by ring, quadraticChar_sq_one' htwo_ne]
    norm_num
  · have hval_const : ∀ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
        (quadraticChar F (u : F) : ℂ) = (quadraticChar F t : ℂ) := fun u hu => by
      have hrel := (hu_iff u).mp (mem_filter.mp hu).2
      have hu1_ne : (u : F) - 1 ≠ 0 := fun h0 =>
        mul_ne_zero ht0 u.ne_zero (by rw [← hrel, h0, zero_pow (by decide)])
      exact congrArg Int.cast (quadraticChar_eq_of_mul_eq_one F ht0
        (by rw [← map_mul, ← hrel, quadraticChar_sq_one' hu1_ne]))
    rw [sum_congr rfl hval_const, sum_const, nsmul_eq_mul]
    have hcard : (#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℤ) =
        1 + quadraticChar F (t * (t + 4)) := by
      rw [add_comm 1, ← quadraticChar_card_sqrts hchar (t * (t + 4))]
      refine Nat.cast_inj.mpr (card_bij (fun u _ => 2 * (u : F) - (t + 2)) ?_ ?_ ?_)
      · intro u hu
        rw [Set.mem_toFinset]
        have hrel := (hu_iff u).mp (mem_filter.mp hu).2
        change (2 * (u : F) - (t + 2)) ^ 2 = t * (t + 4)
        linear_combination 4 * hrel
      · exact fun _ _ _ _ hw => Units.ext (mul_left_cancel₀ htwo_ne (by linear_combination hw))
      · intro w hw
        have hsq_w : w ^ 2 = t * (t + 4) := Set.mem_toFinset.mp hw
        let uc : F := (w + (t + 2)) * (2 : F)⁻¹
        have hcand : (uc - 1) ^ 2 = t * uc := by
          dsimp only [uc]
          field_simp [htwo_ne]
          linear_combination hsq_w
        have hne : uc ≠ 0 := fun h0 => by
          rw [h0] at hcand
          norm_num at hcand
        refine ⟨Units.mk0 uc hne, mem_filter.mpr ⟨mem_univ _, (hu_iff _).mpr hcand⟩, ?_⟩
        simp only [uc, Units.val_mk0]
        field_simp [htwo_ne]
        ring
    have hcast : ((#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℕ) : ℂ) =
        1 + (quadraticChar F t : ℂ) * (quadraticChar F (t + 4) : ℂ) := by
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one, map_mul, Int.cast_mul] using
        congrArg (Int.cast : ℤ → ℂ) hcard
    rw [hcast]
    have hq2 : (quadraticChar F t : ℂ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ht0
    linear_combination (quadraticChar F (t + 4) : ℂ) * hq2

/-- Salié's (1931) exact closed-form evaluation of twisted Kloosterman sums and `2 √|F|` bound
over every odd-characteristic finite field `F`. -/
theorem salieSum_eq_and_norm_le
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    salieSum ψ a b = (quadraticChar F a : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) ∧
      ‖salieSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  set χ₂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hclosed : salieSum ψ a b = (quadraticChar F a : ℂ) * gaussSum χ₂ ψ *
      ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) := by
    by_cases hsq : IsSquare (a * b)
    · obtain ⟨c, hc_mul⟩ := hsq
      have hc_sq : c ^ 2 = a * b := (sq c).trans hc_mul.symm
      have hc_ne : c ≠ 0 := fun h0 => mul_ne_zero ha hb (by rw [← hc_sq, h0, zero_pow (by decide)])
      rw [show univ.filter (fun y : F => y ^ 2 = a * b) = {c, -c} by
        ext y
        simp [← hc_sq, sq_eq_sq_iff_eq_or_eq_neg],
        sum_pair (fun h => mul_ne_zero (Ring.two_ne_zero hchar) hc_ne (by linear_combination h))]
      let us : Fˣ := Units.mk0 c hc_ne * (Units.mk0 a ha)⁻¹
      have hscale : salieSum ψ a b = (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
          ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))) := by
        rw [salieSum, mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft us) _ _ fun u => ?_).symm
        simp only [Equiv.coe_mulLeft]
        rw [show quadraticChar F ((us * u : Fˣ) : F) =
            quadraticChar F c * quadraticChar F a * quadraticChar F (u : F) by
              rw [Units.val_mul, map_mul, show (us : F) = c * a⁻¹ from rfl, map_mul,
                quadraticChar_inv_eq F ha],
          show a * ((us * u : Fˣ) : F) + b * (((us * u)⁻¹ : Fˣ) : F) =
            c * ((u : F) + ((u⁻¹ : Fˣ) : F)) by
              simp only [us, Units.val_mul, mul_inv_rev, Units.val_inv_eq_inv_val, Units.val_mk0,
                inv_inv]
              field_simp [ha, hc_ne]
              rw [← hc_sq]
              ring]
        push_cast
        ring
      have hs_shift (k : F) : (∑ t : F, (quadraticChar F (t + k) : ℂ) * ψ (c * (t + 2))) =
          ψ (c * (2 - k)) * gaussSum χ₂ (ψ.mulShift c) := by
        rw [gaussSum, mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun t => ?_
        simp only [χ₂, Equiv.coe_addRight, MulChar.ringHomComp_apply, Int.coe_castRingHom,
          AddChar.mulShift_apply]
        rw [show c * (t + 2) = c * (2 - k) + c * (t + k) by ring, ψ.map_add_eq_mul]
        ring
      have hfib : (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) *
            ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
          (ψ (2 * c) + ψ (2 * (-c))) * gaussSum χ₂ (ψ.mulShift c) := by
        rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
          (g := fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2) (fun _ _ => mem_univ _),
          sum_congr rfl fun t _ => by
            rw [sum_congr rfl fun u hu => by rw [eq_add_of_sub_eq (mem_filter.mp hu).2], ← sum_mul,
              sum_quadraticChar_fiber_add_inv F hchar t, add_mul],
          sum_add_distrib, show (∑ x : F, (quadraticChar F x : ℂ) * ψ (c * (x + 2))) =
            ψ (2 * c) * gaussSum χ₂ (ψ.mulShift c) by
              simpa only [add_zero, sub_zero, mul_comm c 2] using hs_shift 0,
          hs_shift 4, show c * (2 - 4) = 2 * (-c) by ring, ← add_mul]
      have hm : (quadraticChar F c : ℂ) * gaussSum χ₂ (ψ.mulShift c) = gaussSum χ₂ ψ :=
        gaussSum_mulShift χ₂ ψ (Units.mk0 c hc_ne)
      rw [hscale, hfib, ← hm]
      ring
    · rw [filter_eq_empty_iff.mpr fun y _ hy => hsq ⟨y, by rw [← sq, hy]⟩, sum_empty, mul_zero]
      let uab : Fˣ := Units.mk0 b hb * (Units.mk0 a ha)⁻¹
      have hneg : salieSum ψ a b = -salieSum ψ a b := by
        rw [salieSum, ← sum_neg_distrib]
        refine Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulLeft uab)) _ _ fun x => ?_
        simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
        rw [show a * ((uab * x⁻¹ : Fˣ) : F) + b * (((uab * x⁻¹)⁻¹ : Fˣ) : F) =
            a * (x : F) + b * ((x⁻¹ : Fˣ) : F) by
              simp only [uab, Units.val_mul, mul_inv_rev, Units.val_inv_eq_inv_val, Units.val_mk0,
                inv_inv]
              field_simp [ha, hb]
              ring,
          show quadraticChar F ((uab * x⁻¹ : Fˣ) : F) = -quadraticChar F (x : F) by
            rw [Units.val_mul, map_mul, show (uab : F) = (a * b) * (a⁻¹) ^ 2 by
              simp only [uab, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
              field_simp [ha], map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
              quadraticChar_sq_one' (inv_ne_zero ha), mul_one, Units.val_inv_eq_inv_val,
              quadraticChar_inv_eq F x.ne_zero, neg_one_mul],
          Int.cast_neg, neg_mul, neg_neg]
      exact (mul_eq_zero.mp (show (2 : ℂ) * salieSum ψ a b = 0 by linear_combination hneg)
        |>.resolve_left two_ne_zero)
  refine ⟨hclosed, ?_⟩
  rw [hclosed, norm_mul, norm_mul, show ‖(quadraticChar F a : ℂ)‖ = 1 by
    rcases quadraticChar_dichotomy ha with h | h <;> simp [h], one_mul,
    ((gaussSum_norm_sq hψ χ₂).2 ((MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      Int.cast_injective).mpr (quadraticChar_ne_one hchar))).2, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Real.sqrt_nonneg _)
  simp only [addChar_norm_one, sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : #(univ.filter fun y : F => y ^ 2 = a * b) ≤ 2 := by
    by_cases h : ∃ c : F, c ^ 2 = a * b
    · obtain ⟨c, hc⟩ := h
      exact (card_le_card fun y hy => by
        simpa [sq_eq_sq_iff_eq_or_eq_neg] using (mem_filter.mp hy).2.trans hc.symm).trans
          (card_insert_le c {-c})
    · rw [filter_eq_empty_iff.mpr fun y _ hy => h ⟨y, hy⟩, card_empty]
      exact Nat.zero_le 2
  exact_mod_cast hcard_le

end KloostermanMoments

end Cslib.NumberTheory
