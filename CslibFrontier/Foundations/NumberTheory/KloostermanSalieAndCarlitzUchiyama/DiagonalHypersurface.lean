/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.WeilDiagonalCount

/-!
# Weil (1949) Diagonal Hypersurface Point-Count Bounds

This module proves Weil's (1949) exponential-sum bound for the number of solutions to a diagonal
equation `∑ i : Fin n, a i * x i ^ d i = b` over an arbitrary finite field `F`, covering both the
inhomogeneous case `b ≠ 0` and the homogeneous case `b = 0`.

## Main results

* `Cslib.NumberTheory.abs_card_diagonal_hypersurface_sub_le`: combined inhomogeneous (`b ≠ 0`) and
  homogeneous (`b = 0`) Weil (1949) diagonal hypersurface point-count bound.

## References

* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

universe u

section DiagonalHypersurface

variable (F : Type u) [Field F] [Fintype F]

private theorem exists_pow_char_gauss_expansion {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset (MulChar F ℂ),
      #S = Nat.gcd d (Fintype.card F - 1) - 1 ∧
      (∀ χ ∈ S, χ ≠ 1) ∧
      ∀ {c : F}, c ≠ 0 →
        (∑ x : F, ψ (c * x ^ d)) = ∑ χ ∈ S, χ⁻¹ c * gaussSum χ ψ := by
  classical
  let e := Nat.gcd d (Fintype.card F - 1)
  have hM_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  have he_dvd : e ∣ Fintype.card F - 1 := Nat.gcd_dvd_right d (Fintype.card F - 1)
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_right d hM_pos
  have : NeZero e := ⟨he_pos.ne'⟩
  obtain ⟨χ₁, hχ₁_ord, _⟩ := GaussJacobiAndWeil.exists_finMulChar_generator F ℂ
  let χ_e : MulChar F ℂ := χ₁ ^ ((Fintype.card F - 1) / e)
  have hχe_ord : orderOf χ_e = e := by
    have : Finite (MulChar F ℂ) :=
      Nat.finite_of_card_ne_zero <| by
        rw [GaussJacobiAndWeil.card_finMulChar]
        omega
    rw [orderOf_pow, hχ₁_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd he_dvd),
      Nat.div_div_self he_dvd hM_pos.ne']
  have hpow_inj : Function.Injective (fun k : ZMod e => χ_e ^ ZMod.val k) := fun k₁ k₂ hk =>
    ZMod.val_injective e (pow_injOn_Iio_orderOf
      (hχe_ord.symm ▸ ZMod.val_lt k₁) (hχe_ord.symm ▸ ZMod.val_lt k₂) hk)
  let S : Finset (MulChar F ℂ) := (univ.erase (0 : ZMod e)).image fun k : ZMod e => χ_e ^ k.val
  refine ⟨S, ?_, ?_, fun {c} hc => ?_⟩
  · rw [card_image_of_injective _ hpow_inj, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  · intro χ hχ h1
    obtain ⟨k, hk_mem, rfl⟩ := mem_image.mp hχ
    exact (mem_erase.mp hk_mem).1 (hpow_inj (h1.trans (by simp)))
  · rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x : F => x ^ d)
      (fun _ _ => mem_univ _), sum_congr rfl fun y _ => by
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]]
    simp_rw [GaussJacobiAndWeil.card_pow_eq_char_sum (L := ℂ) hd rfl hχe_ord, sum_mul]
    rw [sum_comm, ← add_sum_erase univ _ (mem_univ (0 : ZMod e)), show (∑ y : F,
        (if (0 : ZMod e) = 0 ∧ y = 0 then (1 : ℂ) else (χ_e ^ (0 : ZMod e).val) y) *
          ψ (c * y)) = 0 by
      rw [sum_congr rfl (g := fun y => ψ (c * y)) fun y _ => by
        by_cases hy : y = 0
        · simp [hy]
        · simp [hy, ZMod.val_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]]
      exact sum_addChar_mul_left_eq_zero hψ hc,
      zero_add, sum_image fun _ _ _ _ h => hpow_inj h]
    refine sum_congr rfl fun k hk => ?_
    simp_rw [ite_eq_right fun h : k = 0 ∧ _ => (mem_erase.mp hk).1 h.1]
    let u : Fˣ := Units.mk0 c hc
    have hinv : (χ_e ^ k.val)⁻¹ ↑u * (χ_e ^ k.val) ↑u = 1 := by
      rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply u.isUnit]
    change gaussSum (χ_e ^ k.val) (ψ.mulShift ↑u) = (χ_e ^ k.val)⁻¹ ↑u * gaussSum (χ_e ^ k.val) ψ
    rw [← gaussSum_mulShift (χ_e ^ k.val) ψ u, ← mul_assoc, hinv, one_mul]

private theorem sqrt_pow_eq_mul_rpow {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (Real.sqrt q) ^ k = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
    show (1 / 2 : ℝ) * (k : ℝ) = 1 + ((k : ℝ) - 2) / 2 by ring,
    Real.rpow_add hq_pos, Real.rpow_one]

section DiagonalHelpers

variable [DecidableEq F]

private theorem diagonal_hypersurface_orthogonality {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    (a : Fin n → F) (d : Fin n → ℕ) (target : F) :
    (Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
        (Fintype.card F : ℂ) ^ n =
      ∑ t : Fˣ, ψ (-target * (t : F)) *
        ∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i) := by
  have htotal : (∑ t : F, ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
      (Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) := by
    have hprod : ∀ t : F, ψ (-target * t) * (∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
        ∑ x : Fin n → F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target)) := fun t => by
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hp := map_prod ψ.toMonoidHom
        (fun i : Fin n => Multiplicative.ofAdd (t * a i * x i ^ d i)) univ
      rw [← ofAdd_sum] at hp
      change ψ (∑ i : Fin n, t * a i * x i ^ d i) = ∏ i : Fin n, ψ (t * a i * x i ^ d i) at hp
      change ψ (-target * t) * ∏ i : Fin n, ψ (t * a i * x i ^ d i) = _
      rw [← hp, ← ψ.map_add_eq_mul, mul_sub, mul_sum,
        sum_congr rfl fun i _ => (mul_assoc t (a i) _).symm]
      exact congrArg ψ (by ring)
    simp_rw [hprod]
    rw [sum_comm]
    have hinner : ∀ x : Fin n → F,
        (∑ t : F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target))) =
          if ∑ i : Fin n, a i * x i ^ d i = target then (Fintype.card F : ℂ) else 0 := fun x => by
      rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero]
      exact if_congr sub_eq_zero rfl rfl
    simp_rw [hinner]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have hsplit := sum_units_eq_sum_sub_zero
    (fun t : F => ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i))
  rw [htotal, show ψ (-target * 0) * ∏ i : Fin n, ∑ x : F, ψ (0 * a i * x ^ d i) =
    (Fintype.card F : ℂ) ^ n by simp [ψ.map_zero_eq_one]] at hsplit
  exact hsplit.symm

private theorem diagonal_count_error_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (b : F) :
    (Fintype.card F : ℝ) *
        |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
      (∑ χv ∈ Fintype.piFinset S,
        ‖∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖) *
        (Real.sqrt (Fintype.card F)) ^ n := by
  let q := Fintype.card F
  have hlhs : (q : ℝ) *
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) - (q : ℝ) ^ (n - 1)| =
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℕ) : ℂ) -
        (q : ℂ) ^ n‖ := by
    rw [show (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (n - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ'],
      ← mul_sub, norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast (n := q), ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, diagonal_hypersurface_orthogonality F hψ a d b]
  have hpi : ∀ t : Fˣ, (∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
      ∑ χv ∈ Fintype.piFinset S,
        ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
          ((∏ i, (χv i)⁻¹) (t : F)) := fun t => by
    simp_rw [fun i => hS_exp i (mul_ne_zero t.ne_zero (ha i))]
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun χv _ => ?_
    simp_rw [map_mul]
    rw [prod_mul_distrib, prod_mul_distrib,
      ← GaussJacobiAndWeil.mulChar_prod_apply_unit univ (fun i => (χv i)⁻¹) t]
    ring
  simp_rw [hpi, mul_sum]
  rw [sum_comm, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χv hχv => le_of_eq ?_)
  have hpull : (∑ t : Fˣ, ψ (-b * (t : F)) *
      (((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) * ((∏ i, (χv i)⁻¹) (t : F)))) =
      ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
        ∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹) (t : F)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hnorm_prod : ‖(∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ‖ = (Real.sqrt q) ^ n := by
    have h1 : ∀ i ∈ (univ : Finset (Fin n)), ‖(χv i)⁻¹ (a i)‖ = 1 :=
      fun i _ => by simpa using mulChar_unit_norm_one (χv i)⁻¹ (Units.mk0 (a i) (ha i))
    have h2 : ∀ i ∈ (univ : Finset (Fin n)), ‖gaussSum (χv i) ψ‖ = Real.sqrt q :=
      fun i _ => ((gaussSum_norm_sq hψ (χv i)).2 (hS_ne1 i _ ((Fintype.mem_piFinset.mp hχv) i))).2
    rw [norm_mul, norm_prod, norm_prod, prod_congr rfl h1, prod_const_one, one_mul,
      prod_congr rfl h2, prod_const, card_univ, Fintype.card_fin]
  rw [hpull, norm_mul, hnorm_prod, mul_comm]

private theorem abs_card_diagonal_hypersurface_ne_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    {b : F} (hb : b ≠ 0) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos (α := F)
  have ht_le : ∀ χv ∈ Fintype.piFinset S,
      ‖∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖ ≤ Real.sqrt q :=
    fun χv _ => by
      let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
      have hrew : (∑ t : Fˣ, ψ (-b * (t : F)) * χ_tot (t : F)) =
          gaussSum χ_tot (ψ.mulShift (-b)) := by
        have hu := sum_units_eq_sum_sub_zero (fun x => χ_tot x * (ψ.mulShift (-b)) x)
        rw [χ_tot.map_zero, zero_mul, sub_zero] at hu
        exact (sum_congr rfl fun t _ => by rw [AddChar.mulShift_apply, mul_comm]).trans hu
      rw [hrew]
      have hψb : ψ.mulShift (-b) ≠ 1 := (AddChar.IsPrimitive.of_ne_one hψ) (neg_ne_zero.mpr hb)
      by_cases hχ1 : χ_tot = 1
      · rw [(gaussSum_norm_sq hψb χ_tot).1 hχ1, norm_neg, norm_one]
        exact Real.one_le_sqrt.mpr (by exact_mod_cast hq_pos)
      · exact le_of_eq ((gaussSum_norm_sq hψb χ_tot).2 hχ1).2
  have herr := (diagonal_count_error_le F hψ hn a ha d S hS_ne1 hS_exp b).trans
    (mul_le_mul_of_nonneg_right (sum_le_sum ht_le) (by positivity))
  rw [sum_const, nsmul_eq_mul, mul_assoc, ← pow_succ',
    sqrt_pow_eq_mul_rpow hq_pos (n + 1),
    show (((n + 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 1) / 2 by linarith [Nat.cast_add_one (R := ℝ) n],
    Fintype.card_piFinset, Nat.cast_prod] at herr
  simp only [hS_card] at herr
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr hq_pos)

private theorem abs_card_diagonal_hypersurface_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (j : Fin n) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      ((Fintype.card F - 1 : ℕ) : ℝ) *
        (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos (α := F)
  let GoodTup := (Fintype.piFinset S).filter fun χv => (∏ i : Fin n, (χv i)⁻¹) = 1
  have ht0 : ∀ χv ∈ Fintype.piFinset S,
      ‖∑ t : Fˣ, ψ (-(0 : F) * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖ =
        if (∏ i : Fin n, (χv i)⁻¹) = 1 then ((q - 1 : ℕ) : ℝ) else 0 := fun χv _ => by
    simp only [neg_zero, zero_mul, ψ.map_zero_eq_one, one_mul]
    split_ifs with h1
    · rw [h1]
      simp [Fintype.card_units, q]
    · let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
      change ‖∑ t : Fˣ, χ_tot (t : F)‖ = 0
      rw [sum_units_eq_sum_sub_zero χ_tot, MulChar.sum_eq_zero_of_ne_one h1,
        χ_tot.map_zero, sub_zero, norm_zero]
  have hgood_card : #GoodTup ≤ ∏ i ∈ univ.erase j, (Nat.gcd (d i) (q - 1) - 1) := by
    let upd (χv : Fin n → MulChar F ℂ) : Fin n → MulChar F ℂ := Function.update χv j 1
    have hinj : Set.InjOn upd ↑GoodTup := fun χ₁ h₁ χ₂ h₂ heq => by
      have hrest : ∀ i ∈ univ.erase j, χ₁ i = χ₂ i := fun i hi => by
        simpa [upd, Function.update, (mem_erase.mp hi).1] using congrFun heq i
      funext i
      by_cases hij : i = j
      · subst hij
        have hp₁ : (∏ k : Fin n, (χ₁ k)⁻¹) = 1 := (mem_filter.mp h₁).2
        have hp₂ : (∏ k : Fin n, (χ₂ k)⁻¹) = 1 := (mem_filter.mp h₂).2
        rw [← mul_prod_erase univ _ (mem_univ i),
          prod_congr rfl fun k hk => by rw [hrest k hk]] at hp₁
        rw [← mul_prod_erase univ _ (mem_univ i)] at hp₂
        exact inv_injective (mul_right_cancel (hp₁.trans hp₂.symm))
      · exact hrest i (mem_erase.mpr ⟨hij, mem_univ i⟩)
    have hsub : GoodTup.image upd ⊆
        Fintype.piFinset (fun i : Fin n => if i = j then ({1} : Finset (MulChar F ℂ)) else S i) :=
      image_subset_iff.mpr fun χv hχv => Fintype.mem_piFinset.mpr fun i => by
        dsimp only [upd]
        by_cases hij : i = j
        · subst hij
          simp
        · simpa [Function.update, hij] using (Fintype.mem_piFinset.mp (mem_filter.mp hχv).1) i
    have hle := (card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j)] at hle
    simp only [↓reduceIte, card_singleton, one_mul] at hle
    refine hle.trans_eq (prod_congr rfl fun i hi => ?_)
    rw [ite_eq_right (mem_erase.mp hi).1, hS_card i]
  have herr := diagonal_count_error_le F hψ hn a ha d S hS_ne1 hS_exp 0
  rw [sum_congr rfl ht0, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    sqrt_pow_eq_mul_rpow hq_pos n] at herr
  have hc : (#GoodTup : ℝ) ≤ ∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hgood_card
  exact le_of_mul_le_mul_left (herr.trans <| by
    have := mul_le_mul_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (q : ℝ) * (q : ℝ) ^ (((n : ℝ) - 2) / 2))
    linarith) (Nat.cast_pos.mpr hq_pos)

/-- Weil's (1949) diagonal hypersurface point-count bound over every finite field `F` for both
`b ≠ 0` and `b = 0`. -/
theorem abs_card_diagonal_hypersurface_sub_le
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (b : F) :
    (b ≠ 0 →
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2)) ∧
    (b = 0 → ∀ j : Fin n,
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2)) := by
  classical
  obtain ⟨ψ, hψ⟩ := GaussJacobiAndWeil.exists_finAddChar_ne_one F ℂ
  choose S hS_card hS_ne1 hS_exp using
    fun i : Fin n => exists_pow_char_gauss_expansion F hψ (hd i)
  exact ⟨fun hb =>
      abs_card_diagonal_hypersurface_ne_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp hb,
    fun hb0 j =>
      hb0 ▸ abs_card_diagonal_hypersurface_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp j⟩

end DiagonalHelpers

end DiagonalHypersurface

end Cslib.NumberTheory
