/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wolstenholme, Babbage, Ljunggren, Glaisher, and Morley Supercongruences

Strictly computable (`0` `noncomputable` public declarations), zero-`Real`, and zero-`Complex`
formalization of classical harmonic and binomial congruences modulo `p²` and `p³`:

* `wolstenholme_harmonic_numerator`: Wolstenholme's harmonic and squared-harmonic numerator
  congruences modulo `p²` and `p` for every prime `p ≥ 5`.
* `ljunggren_choose_mod_prime_cube` and `glaisher_choose_pred_mod_prime_cube`: uniform `mod p³`
  binomial supercongruences `C(a * p, b * p) ≡ C(a, b)` and
  `C(a * p - 1, b * p - 1) ≡ C(a - 1, b - 1)`.
* `babbage_and_wolstenholme_binomial`: Babbage's (`p ≥ 3`, `mod p²`) and Wolstenholme's
  (`p ≥ 5`, `mod p³`) binomial congruences.
* `morley_congruence`: Morley's `mod p³` central binomial congruence
  `(-1) ^ ((p - 1) / 2) * C(p - 1, (p - 1) / 2) ≡ 4 ^ (p - 1) [ZMOD p³]`.

## Main results

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.wolstenholme_harmonic_numerator`: Wolstenholme's
  harmonic numerator congruences.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.ljunggren_choose_mod_prime_cube`: Ljunggren's
  `mod p³` binomial supercongruence.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.glaisher_choose_pred_mod_prime_cube`: Glaisher's
  `mod p³` binomial supercongruence.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.babbage_and_wolstenholme_binomial`: Babbage and
  Wolstenholme binomial congruences.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.morley_congruence`: Morley's `mod p³` central
  binomial congruence.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.NumberTheory.ZsigmondyAndWolstenholme

open scoped BigOperators

private theorem factorial_add_eq_mul_prod_Icc (n t : ℕ) :
    (n + t).factorial = n.factorial * ∏ k ∈ Finset.Icc 1 t, (n + k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [← add_assoc, Nat.factorial_succ, ih, hins, Finset.prod_insert (by simp)]
    ring

private theorem prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  simpa using (factorial_add_eq_mul_prod_Icc 0 n).symm

private theorem image_sub_Icc {a b c : ℕ} (hac : a ≤ c) (hbc : b ≤ c) :
    (Finset.Icc a b).image (fun k => c - k) = Finset.Icc (c - b) (c - a) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨_, _⟩, _⟩ => by omega,
    fun ⟨_, _⟩ => ⟨c - x, ⟨by omega, by omega⟩, by omega⟩⟩

private theorem injOn_sub_Icc {a b c : ℕ} (hbc : b ≤ c) :
    Set.InjOn (fun k => c - k) (Finset.Icc a b) := fun _ h₁ _ h₂ h => by
  dsimp only at h
  have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₁)).right
  have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₂)).right
  omega

private theorem prod_Icc_sub_eq_neg_one_pow_mul (n c p : ℕ) (h : c * n ≤ p) :
    ∏ j ∈ Finset.Icc 1 n, ((c : ℤ) * (j : ℤ) - (p : ℤ)) =
      (-1 : ℤ) ^ n * ∏ j ∈ Finset.Icc 1 n, ((p - c * j : ℕ) : ℤ) := by
  have h1 : ∏ j ∈ Finset.Icc 1 n, ((c : ℤ) * (j : ℤ) - (p : ℤ)) =
      ∏ j ∈ Finset.Icc 1 n, (-1 * ((p - c * j : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Icc.mp hj).right
    have hle : c * j ≤ p := le_trans (Nat.mul_le_mul_left c hj') h
    rw [Nat.cast_sub hle, Nat.cast_mul]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private theorem poly_eval_mul_modEq_cube (P : Polynomial ℤ) (c m : ℤ) :
    P.eval (c * m) ≡
      P.coeff 0 + P.coeff 1 * (c * m) + P.coeff 2 * (c * m) ^ 2 [ZMOD m ^ 3] := by
  let n := max (P.natDegree + 1) 3
  rw [Polynomial.eval_eq_sum_range' (n := n) (by omega),
    show n = (n - 3) + 1 + 1 + 1 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Int.modEq_iff_dvd]
  have hsub : (P.coeff 0 + P.coeff 1 * (c * m) + P.coeff 2 * (c * m) ^ 2) -
      ((∑ k ∈ Finset.range (n - 3), P.coeff (k + 1 + 1 + 1) * (c * m) ^ (k + 1 + 1 + 1)) +
        P.coeff 2 * (c * m) ^ 2 + P.coeff 1 * (c * m) ^ 1 + P.coeff 0 * (c * m) ^ 0) =
      -(∑ k ∈ Finset.range (n - 3), P.coeff (k + 3) * (c * m) ^ (k + 3)) := by ring
  rw [hsub]
  refine dvd_neg.mpr (Finset.dvd_sum fun k _ => ?_)
  rw [mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow m (by omega)) _) _

private theorem image_Icc_natCast_zmod {p : ℕ} [NeZero p] :
    (Finset.Icc 1 (p - 1)).image (fun k : ℕ => (k : ZMod p)) = Finset.univ.erase (0 : ZMod p) := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨k, ⟨hk1, hkp⟩, rfl⟩ h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
    omega
  · intro hx0
    have hv : x.val ≠ 0 := fun h0 => hx0 (by
      rw [← ZMod.natCast_zmod_val x, h0]
      simp)
    have hlt := x.val_lt
    exact ⟨x.val, ⟨by omega, by omega⟩, ZMod.natCast_zmod_val x⟩

private theorem injOn_Icc_natCast_zmod {p : ℕ} [NeZero p] :
    Set.InjOn (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 (p - 1)) := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₁)
  have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₂)
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  exact hv

private theorem zmod_cast_ne_zero_of_lt {p : ℕ} (k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := fun h0 => by
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
  omega

private theorem Icc_split_union_disjoint (m : ℕ) :
    Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) ∧
    Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun k hk1 hk2 => ?_⟩
  · ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · have := Finset.mem_Icc.mp hk1
    have := Finset.mem_Icc.mp hk2
    omega

private theorem zmod_sum_Icc_erase_prod_sq {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p)) ^ 2 =
      ((n.factorial : ZMod p) ^ 2) * ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p)⁻¹) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.mp hk
  have hkne : (k : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_lt k hk'.1 (by omega)
  have hprod : (k : ZMod p) * ∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p) =
      (n.factorial : ZMod p) := by
    rw [Finset.mul_prod_erase _ _ hk, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have heq : ∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p) =
      (n.factorial : ZMod p) * (k : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ hkne
    rw [hprod, mul_comm (n.factorial : ZMod p), ← mul_assoc, mul_inv_cancel₀ hkne, one_mul]
  rw [heq, mul_pow]

private theorem prod_C_sub_X_coeffs (s : Finset ℕ) :
    let H : Polynomial ℤ := ∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)
    H.coeff 0 = (∏ j ∈ s, (j : ℤ)) ∧
    H.coeff 1 = -(∑ k ∈ s, ∏ j ∈ s.erase k, (j : ℤ)) ∧
    2 * H.coeff 0 * H.coeff 2 =
      (H.coeff 1) ^ 2 - ∑ k ∈ s, (∏ j ∈ s.erase k, (j : ℤ)) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    dsimp only at ih ⊢
    set H := ∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)
    have hsum_pow : ∀ e : ℕ,
        ∑ k ∈ insert a s, (∏ j ∈ (insert a s).erase k, (j : ℤ)) ^ e =
          (∏ j ∈ s, (j : ℤ)) ^ e +
            (a : ℤ) ^ e * ∑ k ∈ s, (∏ j ∈ s.erase k, (j : ℤ)) ^ e := fun e => by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.erase_insert_of_ne (fun h : a = k => ha (h ▸ hk)),
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_pow]
    have hsum1 := hsum_pow 1
    simp only [pow_one] at hsum1
    rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Finset.prod_insert ha, hsum1, hsum_pow 2]
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by rw [h0], by linear_combination (a : ℤ) * h1 - h0, ?_⟩
    linear_combination (a : ℤ) ^ 2 * h2 - (H.coeff 0 + ∏ j ∈ s, (j : ℤ)) * h0

private theorem prod_C_sub_X_coeff_zero_Icc (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (Polynomial.C (j : ℤ) - Polynomial.X)).coeff 0 = (n.factorial : ℤ) := by
  rw [(prod_C_sub_X_coeffs (Finset.Icc 1 n)).left, ← prod_Icc_one_eq_factorial n, Nat.cast_prod]

private theorem zmod_sum_Icc_inv_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_cast_ne_zero_of_lt (p := p) 2 (by decide) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_cast_ne_zero_of_lt (p := p) 3 (by decide) (by omega)
  have hsq0 : ∑ x : ZMod p, x ^ 2 = 0 := by
    have hinj : Function.Injective (fun x : ZMod p => 2 * x) :=
      fun _ _ h => mul_left_cancel₀ h2ne h
    have hbij : ∑ x : ZMod p, (2 * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
      Fintype.sum_bijective (fun x : ZMod p => 2 * x)
        ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ _ _ fun _ => rfl
    have h4 : (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 = ∑ x : ZMod p, x ^ 2 := by
      rw [Finset.mul_sum, ← hbij]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.mp (show (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 by
      linear_combination h4)).resolve_left h3ne
  have hinv0 : ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 :=
    (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ 2)).trans hsq0
  have her : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hinv0
    simpa using hinv0
  rwa [← image_Icc_natCast_zmod, Finset.sum_image injOn_Icc_natCast_zmod] at her

private theorem wolstenholme_poly_map_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)).map
        (Int.castRingHom (ZMod p)) =
      Polynomial.X ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1_even : Even (p - 1) := by
    obtain ⟨t, rfl⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t, by omega⟩
  have hneg : ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X) =
      ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (k : ℤ)) := by
    calc ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
        = ∏ k ∈ Finset.Icc 1 (p - 1), (-1 * (Polynomial.X - Polynomial.C (k : ℤ))) :=
            Finset.prod_congr rfl fun _ _ => by ring
      _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
              Even.neg_one_pow hp1_even, one_mul]
  have hprod_all : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) =
      ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := by
    have hs := (Polynomial.splits_X_pow_char_sub_X (ZMod p) p).eq_prod_roots_of_monic
      (Polynomial.monic_X_pow_sub (by simp [hp.one_lt]))
    have hroots : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).roots =
        Finset.univ.val := by
      have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rwa [ZMod.card p] at h
    rw [hroots] at hs
    rw [Finset.prod_eq_multiset_prod]
    exact hs
  have hcancel : (Polynomial.X ^ (p - 1) - 1 : Polynomial (ZMod p)) =
      ∏ a ∈ Finset.univ.erase (0 : ZMod p), (Polynomial.X - Polynomial.C a) := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    calc Polynomial.X * (Polynomial.X ^ (p - 1) - 1 : Polynomial (ZMod p))
        = Polynomial.X ^ p - Polynomial.X := by
            rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]
      _ = ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := hprod_all
      _ = Polynomial.X * ∏ a ∈ Finset.univ.erase (0 : ZMod p), (Polynomial.X - Polynomial.C a) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p)),
              Polynomial.C_0, sub_zero]
  rw [hneg, Polynomial.map_prod, hcancel, ← image_Icc_natCast_zmod,
    Finset.prod_image injOn_Icc_natCast_zmod]
  exact Finset.prod_congr rfl fun _ _ => by simp

private theorem wolstenholme_poly_eval_neg_mul_prime (p r : ℕ) :
    (∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)).eval
        (-(r : ℤ) * (p : ℤ)) =
      ((∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k) : ℕ) : ℤ) := by
  rw [Polynomial.eval_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul]
  ring

private theorem wolstenholme_poly_properties {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
    H.coeff 0 = ((p - 1).factorial : ℤ) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → (p : ℤ) ∣ H.coeff j) ∧
    (5 ≤ p → (p : ℤ) ^ 2 ∣ H.coeff 1) := by
  intro H
  have : Fact p.Prime := ⟨hp⟩
  have hp1_even : Even (p - 1) := by
    obtain ⟨t, rfl⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t, by omega⟩
  have hc0 : H.coeff 0 = ((p - 1).factorial : ℤ) := prod_C_sub_X_coeff_zero_Icc (p - 1)
  have hmid_dvd : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → (p : ℤ) ∣ H.coeff j := by
    intro j hj1 hj2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc : ((H.coeff j : ℤ) : ZMod p) = (H.map (Int.castRingHom (ZMod p))).coeff j := by simp
    rw [hc, wolstenholme_poly_map_zmod hp hp3, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    simp [show j ≠ p - 1 by omega, show j ≠ 0 by omega]
  refine ⟨hc0, hmid_dvd, fun hp5 => ?_⟩
  have heval_p : H.eval (p : ℤ) = ((p - 1).factorial : ℤ) := by
    dsimp only [H]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := prod_Icc_sub_eq_neg_one_pow_mul (p - 1) 1 p (by omega)
    simp only [Nat.cast_one, one_mul] at h1
    rw [h1, Even.neg_one_pow hp1_even, one_mul,
      ← Finset.prod_image (f := fun k : ℕ => (k : ℤ)) (g := fun k => p - k)
        (injOn_sub_Icc (by omega)), image_sub_Icc (by omega) (by omega),
      Nat.sub_sub_self (by omega : 1 ≤ p), ← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have hmod := poly_eval_mul_modEq_cube H 1 (p : ℤ)
  rw [one_mul, heval_p, ← hc0, Int.modEq_iff_dvd] at hmod
  obtain ⟨q2, hq2⟩ := hmid_dvd 2 (by decide) (by omega)
  have hq2' : (p : ℤ) ^ 3 ∣ H.coeff 2 * (p : ℤ) ^ 2 :=
    ⟨q2, by linear_combination (p : ℤ) ^ 2 * hq2⟩
  obtain ⟨q, hq⟩ := dvd_sub hmod hq2'
  exact ⟨q, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linear_combination hq)⟩

/-- **Wolstenholme's Harmonic & Squared-Harmonic Numerator Congruences** (1862): for every prime
`5 ≤ p`, `p ^ 2` divides `∑_{k=1}^{p-1} ∏_{j ≠ k} j` and `p` divides
`∑_{k=1}^{p-1} (∏_{j ≠ k} j) ^ 2`. -/
theorem wolstenholme_harmonic_numerator {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p ^ 2 : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 (p - 1), ∏ j ∈ (Finset.Icc 1 (p - 1)).erase k, (j : ℤ)) ∧
    ((p : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 (p - 1), (∏ j ∈ (Finset.Icc 1 (p - 1)).erase k, (j : ℤ)) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · have hpoly := (wolstenholme_poly_properties hp (by omega)).right.right hp5
    rw [(prod_C_sub_X_coeffs (Finset.Icc 1 (p - 1))).right.left] at hpoly
    exact dvd_neg.mp hpoly
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [zmod_sum_Icc_erase_prod_sq (by omega), zmod_sum_Icc_inv_sq_eq_zero hp hp5, mul_zero]

private theorem wolstenholme_block_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) :
    (∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k)) ≡ (p - 1).factorial [MOD p ^ 3] := by
  let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
  obtain ⟨hc0, hmid, hc1_dvd⟩ := wolstenholme_poly_properties hp (by omega)
  have hmodZ : H.eval (-(r : ℤ) * (p : ℤ)) ≡ H.coeff 0 [ZMOD (p : ℤ) ^ 3] := by
    refine (poly_eval_mul_modEq_cube H (-(r : ℤ)) (p : ℤ)).trans ?_
    rw [Int.modEq_iff_dvd]
    obtain ⟨q1, hq1⟩ := hc1_dvd hp5
    obtain ⟨q2, hq2⟩ := hmid 2 (by decide) (by omega)
    exact ⟨q1 * (r : ℤ) - q2 * (r : ℤ) ^ 2,
      by linear_combination (r : ℤ) * (p : ℤ) * hq1 - (r : ℤ) ^ 2 * (p : ℤ) ^ 2 * hq2⟩
  rw [wolstenholme_poly_eval_neg_mul_prime p r, hc0] at hmodZ
  have hcast : ((p : ℤ) ^ 3) = ((p ^ 3 : ℕ) : ℤ) := by norm_cast
  rwa [hcast, Int.natCast_modEq_iff] at hmodZ

private def wolstenholmeBlocks (p m : ℕ) : ℕ :=
  ∏ r ∈ Finset.range m, ∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k)

private theorem factorial_mul_prime_split (p m : ℕ) (hp : 1 ≤ p) :
    (m * p).factorial = p ^ m * m.factorial * wolstenholmeBlocks p m := by
  induction m with
  | zero => simp [wolstenholmeBlocks]
  | succ m ih =>
    rw [wolstenholmeBlocks, Finset.prod_range_succ]
    have hmp : (m + 1) * p = (m * p + (p - 1)) + 1 := by
      have : (m + 1) * p = m * p + p := by ring
      omega
    rw [hmp, Nat.factorial_succ, factorial_add_eq_mul_prod_Icc (m * p) (p - 1), ih,
      Nat.factorial_succ, pow_succ, hmp.symm, wolstenholmeBlocks]
    ring

private theorem factorial_mul_prime_pred_split (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (m * p - 1).factorial = p ^ (m - 1) * (m - 1).factorial * wolstenholmeBlocks p m := by
  apply Nat.eq_of_mul_eq_mul_left (mul_pos hm hp)
  rw [Nat.mul_factorial_pred (mul_pos hm hp).ne', factorial_mul_prime_split p m hp]
  have hp_pow : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  rw [hp_pow, (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm]
  ring

private theorem coprime_factorial_pred_pow_prime {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    Nat.Coprime ((p - 1).factorial ^ a) (p ^ k) := by
  have hcop1 : Nat.Coprime (p - 1).factorial p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hle := hp.dvd_factorial.mp hdvd
    have := hp.two_le
    omega
  exact (hcop1.pow_left a).pow_right k

private theorem modEq_prime_cube_of_block_mul {p a b x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hba : b ≤ a)
    (hident : wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * x =
      wolstenholmeBlocks p a * y) :
    x ≡ y [MOD p ^ 3] := by
  have hP_mod : ∀ m : ℕ, wolstenholmeBlocks p m ≡ (p - 1).factorial ^ m [MOD p ^ 3] := by
    intro m
    induction m with
    | zero => simp [wolstenholmeBlocks, Nat.ModEq]
    | succ m ih =>
      rw [wolstenholmeBlocks, Finset.prod_range_succ, pow_succ]
      exact ih.mul (wolstenholme_block_mod_prime_cube hp hp5 m)
  have hmod_lhs : wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * x ≡
      (p - 1).factorial ^ a * x [MOD p ^ 3] := by
    have h1 := ((hP_mod b).mul (hP_mod (a - b))).mul_right x
    rwa [← pow_add, Nat.add_sub_cancel' hba] at h1
  exact Nat.ModEq.cancel_left_of_coprime (coprime_factorial_pred_pow_prime hp a 3).symm
    (hmod_lhs.symm.trans (hident ▸ (hP_mod a).mul_right y))

private theorem block_mul_eq_of_choose_split {p e₁ e₂ e₃ f₁ f₂ f₃ B₁ B₂ B₃ C c : ℕ}
    (hp : 0 < p) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (he : e₁ + e₂ = e₃)
    (hch_big : C * (p ^ e₁ * f₁ * B₁) * (p ^ e₂ * f₂ * B₂) = p ^ e₃ * f₃ * B₃)
    (hch_small : c * f₁ * f₂ = f₃) :
    B₁ * B₂ * C = B₃ * c := by
  apply Nat.eq_of_mul_eq_mul_left (mul_pos (Nat.pow_pos hp (n := e₃)) (mul_pos hf₁ hf₂))
  have hpow : p ^ e₃ = p ^ e₁ * p ^ e₂ := by rw [← he, pow_add]
  calc p ^ e₃ * (f₁ * f₂) * (B₁ * B₂ * C)
      = C * (p ^ e₁ * f₁ * B₁) * (p ^ e₂ * f₂ * B₂) := by
          rw [hpow]
          ring
    _ = p ^ e₃ * f₃ * B₃ := hch_big
    _ = p ^ e₃ * (c * f₁ * f₂) * B₃ := by rw [← hch_small]
    _ = p ^ e₃ * (f₁ * f₂) * (B₃ * c) := by ring

/-- **Ljunggren's (1952) `mod p³` Binomial Supercongruence:** for every prime `5 ≤ p` and all
`a b : ℕ`, `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3]`. -/
theorem ljunggren_choose_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3] := by
  by_cases hba : b ≤ a
  · refine modEq_prime_cube_of_block_mul hp hp5 hba ?_
    have hch_ap := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hba)
    rw [← Nat.sub_mul, factorial_mul_prime_split p b hp.pos,
      factorial_mul_prime_split p (a - b) hp.pos, factorial_mul_prime_split p a hp.pos] at hch_ap
    exact block_mul_eq_of_choose_split hp.pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b))
      (Nat.add_sub_cancel' hba) hch_ap (Nat.choose_mul_factorial_mul_factorial hba)
  · have hlt : a < b := Nat.lt_of_not_ge hba
    rw [Nat.choose_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hlt hp.pos)]

/-- **Glaisher's (1900) `mod p³` Binomial Supercongruence:** for every prime `5 ≤ p` and all
`1 ≤ a, 1 ≤ b`, `(a * p - 1).choose (b * p - 1) ≡ (a - 1).choose (b - 1) [MOD p ^ 3]`. -/
theorem glaisher_choose_pred_mod_prime_cube {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * p - 1).choose (b * p - 1) ≡ (a - 1).choose (b - 1) [MOD p ^ 3] := by
  by_cases hba : b ≤ a
  · refine modEq_prime_cube_of_block_mul hp hp5 hba ?_
    have hbp1 : 1 ≤ b * p := mul_pos hb hp.pos
    have hle : b * p ≤ a * p := Nat.mul_le_mul_right p hba
    have hsub : (a * p - 1) - (b * p - 1) = (a - b) * p := by
      have := (Nat.sub_mul a b p).symm
      omega
    have hch_ap := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hle 1)
    rw [hsub, factorial_mul_prime_pred_split p b hp.pos hb,
      factorial_mul_prime_split p (a - b) hp.pos,
      factorial_mul_prime_pred_split p a hp.pos ha] at hch_ap
    have hch_a := Nat.choose_mul_factorial_mul_factorial (show b - 1 ≤ a - 1 by omega)
    rw [show (a - 1) - (b - 1) = a - b by omega] at hch_a
    exact block_mul_eq_of_choose_split hp.pos (Nat.factorial_pos (b - 1))
      (Nat.factorial_pos (a - b)) (by omega) hch_ap hch_a
  · have hltp : a * p - 1 < b * p - 1 := by
      have := Nat.mul_lt_mul_of_pos_right (show a < b by omega) hp.pos
      have : 1 ≤ a * p := mul_pos ha hp.pos
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega : a - 1 < b - 1), Nat.choose_eq_zero_of_lt hltp]

/-- **Babbage's (`p ≥ 3`, `mod p²`) & Wolstenholme's (`p ≥ 5`, `mod p³`) Binomial Theorems.** -/
theorem babbage_and_wolstenholme_binomial :
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 ∣ (2 * p - 1).choose (p - 1) - 1) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      p ^ 3 ∣ (2 * p - 1).choose (p - 1) - 1 ∧ (2 * p).choose p ≡ 2 [MOD p ^ 3]) := by
  refine ⟨fun p hp hp3 => ?_, fun p hp hp5 => ?_⟩
  · let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
    obtain ⟨hc0, hmid, _⟩ := wolstenholme_poly_properties hp hp3
    have hmodZ : H.eval (-1 * (p : ℤ)) ≡ H.coeff 0 [ZMOD (p : ℤ) ^ 2] := by
      refine ((poly_eval_mul_modEq_cube H (-1) (p : ℤ)).of_dvd
        (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).trans ?_
      rw [Int.modEq_iff_dvd]
      obtain ⟨q, hq⟩ := hmid 1 le_rfl (by omega)
      exact ⟨q - H.coeff 2, by linear_combination (p : ℤ) * hq⟩
    have hev := wolstenholme_poly_eval_neg_mul_prime p 1
    simp only [Nat.cast_one, one_mul] at hev
    rw [show (-1 : ℤ) * (p : ℤ) = -(1 : ℤ) * (p : ℤ) by ring, hev, hc0] at hmodZ
    have hblock : ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) ≡ (p - 1).factorial [MOD p ^ 2] := by
      have hcast : ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) := by norm_cast
      rwa [hcast, Int.natCast_modEq_iff] at hmodZ
    have hch_prod : (2 * p - 1).choose (p - 1) * (p - 1).factorial =
        ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 1) (k := p - 1) (by omega)
      rw [show 2 * p - 1 - (p - 1) = p by omega] at h1
      have hfac : (2 * p - 1).factorial = p.factorial * ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) := by
        rw [show 2 * p - 1 = p + (p - 1) by omega, factorial_add_eq_mul_prod_Icc]
      rw [hfac] at h1
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
      linarith
    have hmod1 : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 2] :=
      Nat.ModEq.cancel_right_of_coprime
        (by simpa using (coprime_factorial_pred_pow_prime hp 1 2).symm)
        (by rwa [hch_prod, one_mul])
    exact (Nat.modEq_iff_dvd' (Nat.choose_pos (by omega))).mp hmod1.symm
  · have hgl := glaisher_choose_pred_mod_prime_cube (p := p) (a := 2) (b := 1) hp hp5
      (by decide) le_rfl
    have hlj := ljunggren_choose_mod_prime_cube hp hp5 2 1
    simp only [one_mul, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right] at hgl hlj
    exact ⟨(Nat.modEq_iff_dvd' (Nat.choose_pos (by omega))).mp hgl.symm, hlj⟩

private theorem natDegree_prod_C_sub_X_le (s : Finset ℕ) (g : ℕ → ℤ) :
    (∏ j ∈ s, (Polynomial.C (g j) - Polynomial.X)).natDegree ≤ s.card := by
  refine le_trans (Polynomial.natDegree_prod_le s _) ?_
  have hle := Finset.sum_le_card_nsmul s
    (fun j => (Polynomial.C (g j) - Polynomial.X).natDegree) 1 fun j _ => le_of_eq (by
      rw [show Polynomial.C (g j) - Polynomial.X = -(Polynomial.X - Polynomial.C (g j)) by ring,
        Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C])
  rwa [smul_eq_mul, mul_one] at hle

private theorem prod_C_two_mul_sub_X_coeff (s : Finset ℕ) (r : ℕ) (hr : r ≤ s.card) :
    (∏ j ∈ s, (Polynomial.C ((2 : ℤ) * (j : ℤ)) - Polynomial.X)).coeff r =
      (2 : ℤ) ^ (s.card - r) * (∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)).coeff r := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hr ⊢
    cases r with
    | zero =>
      simp only [Nat.sub_zero, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, sub_zero]
      rw [ih 0 (Nat.zero_le _), Nat.sub_zero, pow_succ]
      ring
    | succ r =>
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [ih r (Nat.succ_le_succ_iff.mp hr), show s.card + 1 - (r + 1) = s.card - r by omega]
      by_cases hlt : r + 1 ≤ s.card
      · rw [ih (r + 1) hlt]
        have hpow : (2 : ℤ) ^ (s.card - r) = 2 * (2 : ℤ) ^ (s.card - (r + 1)) := by
          conv_lhs => rw [show s.card - r = s.card - (r + 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        ring
      · have hgt : s.card < r + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_prod_C_sub_X_le s (fun j => (2 : ℤ) * (j : ℤ))) hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_prod_C_sub_X_le s (fun j => (j : ℤ))) hgt)]
        ring

private theorem central_choose_of_mul_eq {m x : ℕ} (hx : m.factorial * x = (2 * m).factorial) :
    m.factorial * (2 * m).choose m = x := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
  rw [show 2 * m - m = m by omega] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
  linarith

private theorem morley_eval_H {p m : ℕ} (hp : 1 ≤ p) (h2m : 2 * m = p - 1) :
    (∏ j ∈ Finset.Icc 1 m, (Polynomial.C (j : ℤ) - Polynomial.X)).eval (p : ℤ) =
      (m.factorial : ℤ) * ((-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hneg := prod_Icc_sub_eq_neg_one_pow_mul m 1 p (by omega)
  simp only [Nat.cast_one, one_mul] at hneg
  have hprod_nat : m.factorial * ∏ j ∈ Finset.Icc 1 m, (p - j) = (2 * m).factorial := by
    have hbij : ∏ j ∈ Finset.Icc 1 m, (p - j) = ∏ k ∈ Finset.Icc (m + 1) (2 * m), k := by
      rw [← Finset.prod_image (f := fun k : ℕ => k) (g := fun j => p - j)
        (injOn_sub_Icc (by omega)), image_sub_Icc (by omega) (by omega)]
      congr 1
      ext k
      simp only [Finset.mem_Icc]
      omega
    rw [hbij, ← prod_Icc_one_eq_factorial m, ← prod_Icc_one_eq_factorial (2 * m)]
    obtain ⟨hu, hd⟩ := Icc_split_union_disjoint m
    rw [hu, Finset.prod_union hd]
  rw [hneg, ← Nat.cast_prod, ← central_choose_of_mul_eq hprod_nat, Nat.cast_mul, h2m]
  ring

private theorem morley_eval_K {p m : ℕ} (hp : 1 ≤ p) (h2m : 2 * m = p - 1) :
    (2 : ℤ) ^ m *
        (∏ j ∈ Finset.Icc 1 m, (Polynomial.C ((2 : ℤ) * (j : ℤ)) - Polynomial.X)).eval (p : ℤ) =
      (m.factorial : ℤ) * ((-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hneg := prod_Icc_sub_eq_neg_one_pow_mul m 2 p (by omega)
  simp only [Nat.cast_ofNat] at hneg
  have heven_odd : m.factorial * (2 ^ m * ∏ j ∈ Finset.Icc 1 m, (p - 2 * j)) =
      (2 * m).factorial := by
    have heven : m.factorial * 2 ^ m = ∏ j ∈ Finset.Icc 1 m, (2 * j) := by
      rw [← prod_Icc_one_eq_factorial m, mul_comm, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, Nat.add_sub_cancel]
    rw [← mul_assoc, heven, ← prod_Icc_one_eq_factorial (2 * m),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (2 * m)) Even]
    congr 1
    · refine Finset.prod_bij (fun j _ => 2 * j)
        (fun j hj => by
          have := Finset.mem_Icc.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => by
          obtain ⟨hk_icc, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hk
          have := Finset.mem_Icc.mp hk_icc
          exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun j _ => p - 2 * j)
        (fun j hj => by
          have := Finset.mem_Icc.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Nat.not_even_iff_odd.mpr ⟨m - j, by omega⟩⟩)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := Finset.mem_Icc.mp hj₁
          have := Finset.mem_Icc.mp hj₂
          omega)
        (fun k hk => by
          obtain ⟨hk_icc, hk_ne⟩ := Finset.mem_filter.mp hk
          have := Finset.mem_Icc.mp hk_icc
          obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hk_ne
          exact ⟨m - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
  have hchZ : (m.factorial : ℤ) * ((p - 1).choose m : ℤ) =
      (2 : ℤ) ^ m * ((∏ j ∈ Finset.Icc 1 m, (p - 2 * j) : ℕ) : ℤ) := by
    rw [← h2m]
    exact_mod_cast central_choose_of_mul_eq heven_odd
  rw [hneg, ← Nat.cast_prod]
  linear_combination (-1 : ℤ) ^ m * hchZ.symm

private theorem morley_rel_a2 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h2m : 2 * m = p - 1) :
    let H : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C (j : ℤ) - Polynomial.X)
    (p : ℤ) ∣ 2 * H.coeff 0 * H.coeff 2 - (-H.coeff 1) ^ 2 := by
  intro H
  have : Fact p.Prime := ⟨hp⟩
  have hsq_eq : 2 * H.coeff 0 * H.coeff 2 - (-H.coeff 1) ^ 2 =
      -(∑ k ∈ Finset.Icc 1 m, (∏ j ∈ (Finset.Icc 1 m).erase k, (j : ℤ)) ^ 2) := by
    linarith [(prod_C_sub_X_coeffs (Finset.Icc 1 m)).right.right]
  rw [hsq_eq, dvd_neg, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [zmod_sum_Icc_erase_prod_sq (by omega)]
  have hupper : ∑ k ∈ Finset.Icc (m + 1) (2 * m), ((k : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p)⁻¹) ^ 2 := by
    have himg : Finset.Icc (m + 1) (2 * m) = (Finset.Icc 1 m).image (fun k => p - k) := by
      rw [image_sub_Icc (by omega) (by omega)]
      congr 1
      omega
    rw [himg, Finset.sum_image (injOn_sub_Icc (by omega))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg, neg_sq]
  obtain ⟨hu, hd⟩ := Icc_split_union_disjoint m
  have h2sum : (2 : ZMod p) * ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
    have hfull := zmod_sum_Icc_inv_sq_eq_zero hp hp5
    rwa [← h2m, hu, Finset.sum_union hd, hupper, ← two_mul] at hfull
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_cast_ne_zero_of_lt (p := p) 2 (by decide) (by omega)
  rw [(mul_eq_zero.mp h2sum).resolve_left h2ne, mul_zero]

private theorem morley_elim_mod_cube {p : ℕ} {a₀ a₁ a₂ M x : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpx : (p : ℤ) ∣ x)
    (heq1 : a₀ * M ≡ a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3])
    (heq2 : 4 * a₀ * M ≡ (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)
      [ZMOD (p : ℤ) ^ 3])
    (hrel_a2 : (p : ℤ) ∣ 2 * a₀ * a₂ - a₁ ^ 2) :
    4 * a₀ ^ 2 * (1 - x) * M ≡ 4 * a₀ ^ 2 * (1 - x) * (1 + x) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
  obtain ⟨t, ht⟩ := hpx
  have ha1_mod : (p : ℤ) ∣ a₁ + 2 * a₀ * t := by
    have hdiff := (heq2.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).sub
      ((heq1.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).mul_left 4)
    rw [show 4 * a₀ * M - 4 * (a₀ * M) = 0 by ring] at hdiff
    obtain ⟨q, hq⟩ := dvd_sub (Int.modEq_zero_iff_dvd.mp hdiff.symm)
      (dvd_mul_right ((p : ℤ) ^ 2) (-2 * t * a₁ + (t * (p : ℤ) - 3) * a₂))
    have hdiv4 : (p : ℤ) ∣ 2 * (a₁ + 2 * a₀ * t) :=
      ⟨q, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
        (by linear_combination hq + (-4 * a₀ + 2 * a₁ * (p : ℤ) - a₂ * (p : ℤ) ^ 2) * ht)⟩
    refine ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv4).resolve_left fun hp2 => ?_
    have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hp2)
    have := Nat.le_of_dvd (by decide) h2
    omega
  have h2a0a2_p3 : 2 * a₀ * a₂ * (p : ℤ) ^ 2 ≡ 4 * a₀ ^ 2 * x ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    have h1 : (p : ℤ) ∣ a₁ ^ 2 - 4 * a₀ ^ 2 * t ^ 2 := by
      rw [show a₁ ^ 2 - 4 * a₀ ^ 2 * t ^ 2 = (a₁ - 2 * a₀ * t) * (a₁ + 2 * a₀ * t) by ring]
      exact dvd_mul_of_dvd_right ha1_mod _
    obtain ⟨q, hq⟩ := dvd_add hrel_a2 h1
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linear_combination 4 * a₀ ^ 2 * (x + (p : ℤ) * t) * ht - (p : ℤ) ^ 2 * hq⟩
  have hcomb := ((heq2.mul_left 2).sub (heq1.mul_left (4 * (1 + x)))).mul_left a₀
  rw [show a₀ * (2 * (4 * a₀ * M) - 4 * (1 + x) * (a₀ * M)) = 4 * a₀ ^ 2 * (1 - x) * M by ring,
    show a₀ * (2 * ((1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)) -
        4 * (1 + x) * (a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)) =
      4 * a₀ ^ 2 * (1 + x) - (1 + x) * (2 * a₀ * a₂ * (p : ℤ) ^ 2) by ring] at hcomb
  have hsub := Int.ModEq.sub_left (4 * a₀ ^ 2 * (1 + x)) (h2a0a2_p3.mul_left (1 + x))
  rw [show 4 * a₀ ^ 2 * (1 + x) - (1 + x) * (4 * a₀ ^ 2 * x ^ 2) =
    4 * a₀ ^ 2 * (1 - x) * (1 + x) ^ 2 by ring] at hsub
  exact hcomb.trans hsub

private theorem morley_K_modEq {p m : ℕ} (hp : 1 ≤ p) (hm2 : 2 ≤ m) (h2m : 2 * m = p - 1) :
    let H : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C (j : ℤ) - Polynomial.X)
    let M : ℤ := (-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)
    let x : ℤ := (2 : ℤ) ^ (p - 1) - 1
    4 * H.coeff 0 * M ≡
      (1 + x) * (4 * H.coeff 0 - 2 * (-H.coeff 1) * (p : ℤ) + H.coeff 2 * (p : ℤ) ^ 2)
        [ZMOD (p : ℤ) ^ 3] := by
  intro H M x
  let K : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C ((2 : ℤ) * (j : ℤ)) - Polynomial.X)
  have hcard_m : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
  have hK_mod : K.eval (p : ℤ) ≡
      (2 : ℤ) ^ m * H.coeff 0 - (2 : ℤ) ^ (m - 1) * (-H.coeff 1) * (p : ℤ) +
        (2 : ℤ) ^ (m - 2) * H.coeff 2 * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    have hk0 := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 0 (by omega)
    have hk1 := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 1 (by omega)
    have hk2 := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 2 (by omega)
    simp only [hcard_m, Nat.sub_zero] at hk0 hk1 hk2
    have h := poly_eval_mul_modEq_cube K 1 (p : ℤ)
    rw [one_mul, hk0, hk1, hk2] at h
    convert h using 1
    ring
  have hmul := hK_mod.mul_left (4 * (2 : ℤ) ^ m)
  have h2m_sq : (2 : ℤ) ^ m * (2 : ℤ) ^ m = 1 + x := by
    dsimp only [x]
    rw [← pow_add, ← two_mul, h2m]
    ring
  have hpow1 : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ, mul_comm]
  have hpow2 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
    conv_lhs => rw [show m = m - 2 + 2 by omega, pow_add]
    ring
  have hlhs : 4 * (2 : ℤ) ^ m * K.eval (p : ℤ) = 4 * H.coeff 0 * M := by
    have hKe := morley_eval_K hp h2m
    rw [← prod_C_sub_X_coeff_zero_Icc m] at hKe
    linear_combination 4 * hKe
  have hrhs : 4 * (2 : ℤ) ^ m * ((2 : ℤ) ^ m * H.coeff 0 -
        (2 : ℤ) ^ (m - 1) * (-H.coeff 1) * (p : ℤ) +
        (2 : ℤ) ^ (m - 2) * H.coeff 2 * (p : ℤ) ^ 2) =
      (1 + x) * (4 * H.coeff 0 - 2 * (-H.coeff 1) * (p : ℤ) + H.coeff 2 * (p : ℤ) ^ 2) := by
    linear_combination
      (4 * H.coeff 0 - 2 * (-H.coeff 1) * (p : ℤ) + H.coeff 2 * (p : ℤ) ^ 2) * h2m_sq +
      2 * (2 : ℤ) ^ m * (-H.coeff 1) * (p : ℤ) * hpow1 -
      (2 : ℤ) ^ m * H.coeff 2 * (p : ℤ) ^ 2 * hpow2
  rwa [hlhs, hrhs] at hmul

/-- **Morley's `mod p³` Central Binomial Congruence** (1895): for every prime `5 ≤ p`,
`(-1) ^ ((p - 1) / 2) * C(p - 1, (p - 1) / 2) ≡ 4 ^ (p - 1) [ZMOD p ^ 3]`. -/
theorem morley_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).choose ((p - 1) / 2) : ℤ) ≡
      (4 : ℤ) ^ (p - 1) [ZMOD (p : ℤ) ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  let m : ℕ := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    obtain ⟨t, rfl⟩ := hp.odd_of_ne_two (by omega)
    dsimp only [m]
    omega
  let M : ℤ := (-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)
  let x : ℤ := (2 : ℤ) ^ (p - 1) - 1
  have hpx : (p : ℤ) ∣ x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      simpa using zmod_cast_ne_zero_of_lt (p := p) 2 (by decide) (by omega)
    dsimp only [x]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one h2ne, sub_self]
  let H : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C (j : ℤ) - Polynomial.X)
  have ha₀_eq : H.coeff 0 = (m.factorial : ℤ) := prod_C_sub_X_coeff_zero_Icc m
  have heq1 : H.coeff 0 * M ≡ H.coeff 0 - (-H.coeff 1) * (p : ℤ) + H.coeff 2 * (p : ℤ) ^ 2
      [ZMOD (p : ℤ) ^ 3] := by
    have h := poly_eval_mul_modEq_cube H 1 (p : ℤ)
    rw [one_mul, morley_eval_H hp.pos h2m, ← ha₀_eq] at h
    convert h using 1
    ring
  have helim := morley_elim_mod_cube hp hp5 hpx heq1 (morley_K_modEq hp.pos (by omega) h2m)
    (morley_rel_a2 hp hp5 h2m)
  have hnot_dvd : ¬ (p : ℤ) ∣ 4 * H.coeff 0 ^ 2 * (1 - x) := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h4a | h1x
    · rcases hpZ.dvd_or_dvd h4a with h4 | ha2
      · have h4n : p ∣ 4 := Int.natCast_dvd_natCast.mp (by simpa using h4)
        have := Nat.le_of_dvd (by decide) h4n
        omega
      · have := hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp (ha₀_eq ▸ hpZ.dvd_of_dvd_pow ha2))
        omega
    · exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp
        (show (p : ℤ) ∣ 1 from (show (1 : ℤ) = (1 - x) + x by ring) ▸ dvd_add h1x hpx))
  have hcop : IsCoprime (4 * H.coeff 0 ^ 2 * (1 - x)) ((p : ℤ) ^ 3) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm _ _ ▸
      hp.coprime_iff_not_dvd.mpr fun h => hnot_dvd (Int.natCast_dvd.mpr h))).pow_right
  have hfinal : M ≡ (1 + x) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd] at helim ⊢
    exact hcop.symm.dvd_of_dvd_mul_left (by
      rwa [show 4 * H.coeff 0 ^ 2 * (1 - x) * ((1 + x) ^ 2 - M) =
        4 * H.coeff 0 ^ 2 * (1 - x) * (1 + x) ^ 2 - 4 * H.coeff 0 ^ 2 * (1 - x) * M by ring])
  have h4eq : (1 + x) ^ 2 = (4 : ℤ) ^ (p - 1) := by
    dsimp only [x]
    calc (1 + ((2 : ℤ) ^ (p - 1) - 1)) ^ 2 = ((2 : ℤ) ^ (p - 1)) ^ 2 := by ring
      _ = ((2 : ℤ) ^ 2) ^ (p - 1) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℤ) ^ (p - 1) := by norm_num
  rwa [h4eq] at hfinal

end Cslib.NumberTheory.ZsigmondyAndWolstenholme
