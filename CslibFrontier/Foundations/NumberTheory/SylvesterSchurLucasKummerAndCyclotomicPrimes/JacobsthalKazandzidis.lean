/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Jacobsthal–Kazandzidis Valuation-Boosted Binomial Supercongruence

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of the Jacobsthal (1952) and
Kazandzidis (1968) unbounded valuation-boosted binomial supercongruence:

* For every prime `p ≥ 5` and all `1 ≤ b < a`,
  `p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b))) ∣ C(p a, p b) - C(a, b)`.
* For `p = 3` and all `1 ≤ b < a`,
  `3 ^ (2 + v_3(a) + v_3(b) + v_3(a - b) + v_3(C(a, b))) ∣ C(3 a, 3 b) - C(a, b)`.
* Sharpness at `p = 3`: `¬ 3 ^ 3 ∣ C(6, 3) - C(2, 1)`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.jacobsthal_kazandzidis_choose_dvd`: valuation-boosted
  Jacobsthal–Kazandzidis supercongruence for `p ≥ 5` and `p = 3`, with exact sharpness witness.

## Implementation notes

For a prime `p ≥ 3` and `m : ℕ`, let `nonMultiplesUpTo p m` be the set of integers in `[1, p m]`
coprime to `p` and `nonMultiplesPoly p m = ∏ r, (X + r)` over `ℤ`. The proof factors into three
reusable modular-arithmetic steps:

1. `nonMultiplesPoly_map_coeffs` expresses `coeff 1` and `2 * coeff 2` modulo `p ^ k` in terms of
   inverse-power sums `∑ r⁻¹` and `∑ r⁻²`.
2. `sum_inv_sq_nonMultiples_three_mul` partitions `nonMultiplesUpTo p m` into `m / p ^ s` complete
   unit blocks modulo `p ^ (s + 1)` (`s = v_p(m)`) to prove `3 * ∑ r⁻² = 0` in `ZMod (p ^ (s + 1))`.
3. `two_mul_sum_inv_nonMultiples` pairs `r` with `p m - r` to express `2 * ∑ r⁻¹` as
   `-(p m) * ∑ r⁻²` modulo `p ^ K` for all `K ≤ 2 * (s + 1)`.

Choosing whichever of `a`, `b`, `a - b` attains the maximum `p`-adic valuation
(`padicValNat_add_min_eq`) aligns `choose_scaled_identity_one` or `choose_scaled_identity_two` with
`jk_eval_sub_dvd`. The binomial-to-interval product identity `choose_add_mul_factorial` is marked
`protected` for reuse by `SylvesterSchur`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

private def nonMultiplesUpTo (p m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)

private noncomputable def nonMultiplesPoly (p m : ℕ) : Polynomial ℤ :=
  ∏ r ∈ nonMultiplesUpTo p m, (Polynomial.X + Polynomial.C (r : ℤ))

private theorem prod_linear_coeff_zero_one_two {ι R : Type*} [CommRing R] (s : Finset ι)
    (a : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 0 = 1 ∧
      (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 1 = ∑ i ∈ s, a i ∧
      2 * (∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)).coeff 2 =
        (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, add_mul, one_mul, mul_assoc, Finset.sum_insert hi,
      Finset.sum_insert hi]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_mul, mul_zero, zero_add, h0, h1]
    refine ⟨trivial, by ring, ?_⟩
    linear_combination h2

/-- Rewrites `(x + y).choose y * y!` as the consecutive-integer product
`∏ r ∈ Finset.Icc 1 y, (x + r)`. -/
protected theorem choose_add_mul_factorial (x y : ℕ) :
    (x + y).choose y * y.factorial = ∏ r ∈ Finset.Icc 1 y, (x + r) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel, mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range]
  simp only [Nat.add_assoc]

private theorem pow_succ_padicValNat_dvd (p m : ℕ) :
    p ^ (padicValNat p m + 1) ∣ p * m := by
  rw [pow_succ']
  exact mul_dvd_mul_left p (Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat p m))

private theorem sub_mem_nonMultiplesUpTo {p m r : ℕ} (hr : r ∈ nonMultiplesUpTo p m) :
    p * m - r ∈ nonMultiplesUpTo p m := by
  simp only [nonMultiplesUpTo, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  have hlt : r < p * m := lt_of_le_of_ne hr.1.2 fun h => hr.2 (h ▸ dvd_mul_right p m)
  refine ⟨⟨by omega, by omega⟩, fun h => hr.2 ?_⟩
  simpa only [Nat.sub_sub_self hr.1.2] using Nat.dvd_sub (dvd_mul_right p m) h

private theorem image_sub_nonMultiplesUpTo (p m : ℕ) :
    (nonMultiplesUpTo p m).image (fun r => p * m - r) = nonMultiplesUpTo p m := by
  ext r
  simp only [Finset.mem_image]
  refine ⟨?_, fun hr => ⟨p * m - r, sub_mem_nonMultiplesUpTo hr,
    Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact sub_mem_nonMultiplesUpTo hx

section OddPrime

variable {p : ℕ} (hp : p.Prime)
include hp

private theorem coprime_pow_of_lt {a : ℕ} (ha : 0 < a) (hlt : a < p) (k : ℕ) :
    Nat.Coprime a (p ^ k) :=
  Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd ha hd
    omega).symm

private theorem cancel_two_zmod_pow (hp3 : 3 ≤ p) (k : ℕ) (x : ZMod (p ^ k))
    (hx : (2 : ZMod (p ^ k)) * x = 0) : x = 0 :=
  ((ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr
    (coprime_pow_of_lt hp (by decide) (by omega) k)).mul_left_cancel
    (by rw [Nat.cast_ofNat, hx, mul_zero])

private theorem sum_inv_sq_units_zmod_pow (hp3 : 3 ≤ p) (k : ℕ) :
    haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    (3 : ZMod (p ^ k)) *
      (∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))⁻¹) ^ 2) = 0 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let u2 := ZMod.unitOfCoprime 2 (coprime_pow_of_lt hp (by decide) (by omega) k)
  let S : ZMod (p ^ k) := ∑ u : (ZMod (p ^ k))ˣ, ((u : ZMod (p ^ k))⁻¹) ^ 2
  have hperm : ∑ u : (ZMod (p ^ k))ˣ, ((↑(u2 * u) : ZMod (p ^ k))⁻¹) ^ 2 = S :=
    Fintype.sum_equiv (Equiv.mulLeft u2) _ _ fun _ => rfl
  have hscale : (4 : ZMod (p ^ k)) * S = S := by
    nth_rw 1 [← hperm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h4 : (4 : ZMod (p ^ k)) = (u2 : ZMod (p ^ k)) ^ 2 := by
      rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
      ring
    rw [h4, ← mul_pow, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ← Units.val_mul,
      mul_comm u2 u, mul_inv_rev, mul_inv_cancel_left]
  change (3 : ZMod (p ^ k)) * S = 0
  linear_combination hscale

private theorem mem_nonMultiplesUpTo_coprime {m r : ℕ} (hr : r ∈ nonMultiplesUpTo p m) :
    Nat.Coprime r p :=
  (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).right).symm

private theorem invMod_castHom {m k₁ k₂ r : ℕ} (hle : k₁ ≤ k₂) (hr : r ∈ nonMultiplesUpTo p m) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) ((r : ZMod (p ^ k₂))⁻¹) =
      (r : ZMod (p ^ k₁))⁻¹ := by
  refine (ZMod.inv_eq_of_mul_eq_one (p ^ k₁) (r : ZMod (p ^ k₁)) _ ?_).symm
  have h2 := ZMod.coe_mul_inv_eq_one r
    (Nat.Coprime.pow_right k₂ (mem_nonMultiplesUpTo_coprime hp hr))
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))) h2

private theorem castHom_eq_zero_mul {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (z : ZMod (p ^ k₂))
    (hz : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) z = 0) :
    ((p ^ (k₂ - k₁) : ℕ) : ZMod (p ^ k₂)) * z = 0 := by
  have : NeZero (p ^ k₂) := ⟨(pow_pos hp.pos _).ne'⟩
  have : NeZero (p ^ k₁) := ⟨(pow_pos hp.pos _).ne'⟩
  have hval : (z.val : ZMod (p ^ k₁)) = 0 := by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))),
      ZMod.natCast_zmod_val, hz]
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  rw [← ZMod.natCast_zmod_val z, hw, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨w, by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]⟩

private theorem nonMultiplesPoly_map_coeffs (m k : ℕ) :
    ((nonMultiplesPoly p m).coeff 1 : ZMod (p ^ k)) =
      ((∏ r ∈ nonMultiplesUpTo p m, r : ℕ) : ZMod (p ^ k)) *
        ∑ r ∈ nonMultiplesUpTo p m, (r : ZMod (p ^ k))⁻¹ ∧
    (2 : ZMod (p ^ k)) * ((nonMultiplesPoly p m).coeff 2 : ZMod (p ^ k)) =
      ((∏ r ∈ nonMultiplesUpTo p m, r : ℕ) : ZMod (p ^ k)) *
        ((∑ r ∈ nonMultiplesUpTo p m, (r : ZMod (p ^ k))⁻¹) ^ 2 -
          ∑ r ∈ nonMultiplesUpTo p m, ((r : ZMod (p ^ k))⁻¹) ^ 2) := by
  set U := nonMultiplesUpTo p m
  have hP_map : (nonMultiplesPoly p m).map (Int.castRingHom (ZMod (p ^ k))) =
      Polynomial.C ((∏ r ∈ U, r : ℕ) : ZMod (p ^ k)) *
        ∏ r ∈ U, (Polynomial.C ((r : ZMod (p ^ k))⁻¹) * Polynomial.X + 1) := by
    rw [Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib, nonMultiplesPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hmul := ZMod.coe_mul_inv_eq_one r
      (Nat.Coprime.pow_right k (mem_nonMultiplesUpTo_coprime hp hr))
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_intCast, Int.cast_natCast,
      mul_add, mul_one, ← mul_assoc, ← map_mul, hmul, map_one, one_mul, Polynomial.C_eq_natCast]
  obtain ⟨_, h1, h2⟩ := prod_linear_coeff_zero_one_two U (fun r => (r : ZMod (p ^ k))⁻¹)
  have hcoeff : ∀ j, ((nonMultiplesPoly p m).coeff j : ZMod (p ^ k)) =
      ((∏ r ∈ U, r : ℕ) : ZMod (p ^ k)) *
        (∏ r ∈ U, (Polynomial.C ((r : ZMod (p ^ k))⁻¹) * Polynomial.X + 1)).coeff j := fun j => by
    simpa only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] using
      congrArg (fun f : Polynomial (ZMod (p ^ k)) => f.coeff j) hP_map
  exact ⟨by rw [hcoeff 1, h1], by rw [hcoeff 2, mul_left_comm, h2]⟩

private theorem sum_inv_sq_nonMultiples_three_mul (hp3 : 3 ≤ p) (m : ℕ) :
    (3 : ZMod (p ^ (padicValNat p m + 1))) *
      (∑ r ∈ nonMultiplesUpTo p m, ((r : ZMod (p ^ (padicValNat p m + 1)))⁻¹) ^ 2) = 0 := by
  set s := padicValNat p m
  set L := p ^ (s + 1)
  have hL_pos : 0 < L := pow_pos hp.pos _
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
  obtain ⟨d, hd_eq⟩ := pow_succ_padicValNat_dvd p m
  have hsum : ∑ r ∈ nonMultiplesUpTo p m, ((r : ZMod L)⁻¹) ^ 2 =
      (d : ZMod L) * ∑ u : (ZMod L)ˣ, ((u : ZMod L)⁻¹) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_range d, ← Finset.sum_const, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => x.1 * L + (x.2 : ZMod L).val) ?_ ?_ ?_ ?_
    · rintro ⟨b, u⟩ hbu
      dsimp only
      have hb : b < d := Finset.mem_range.mp (Finset.mem_product.mp hbu).1
      have hu_lt : (u : ZMod L).val < L := ZMod.val_lt _
      have hcop : Nat.Coprime (u : ZMod L).val L :=
        (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
      have hndvd : ¬ p ∣ (u : ZMod L).val :=
        fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpL)
      have hu_pos : 1 ≤ (u : ZMod L).val := Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero p)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩,
        fun h => hndvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpL b)).mp h)⟩
      have hle : (b + 1) * L ≤ d * L := Nat.mul_le_mul_right L hb
      rw [Nat.add_mul, one_mul] at hle
      rw [hd_eq, mul_comm L d]
      omega
    · rintro ⟨b₁, u₁⟩ _ ⟨b₂, u₂⟩ _ heq
      change b₁ * L + (u₁ : ZMod L).val = b₂ * L + (u₂ : ZMod L).val at heq
      have h1 : (u₁ : ZMod L).val < L := ZMod.val_lt _
      have h2 : (u₂ : ZMod L).val < L := ZMod.val_lt _
      have hmod : (u₁ : ZMod L).val = (u₂ : ZMod L).val := by
        simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
          congrArg (· % L) heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hL_pos (show b₁ * L = b₂ * L by omega))
        (Units.ext (ZMod.val_injective L hmod))
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hlt_pm : r < d * L := by
        have hlt : r < p * m := lt_of_le_of_ne (Finset.mem_Icc.mp hr'.1).2
          fun h => hr'.2 (h ▸ dvd_mul_right p m)
        rwa [hd_eq, mul_comm] at hlt
      have hcop : Nat.Coprime (r % L) L :=
        Nat.Coprime.pow_right (s + 1) ((hp.coprime_iff_not_dvd.mpr fun h => hr'.2 (by
          simpa only [Nat.div_add_mod] using
            Nat.dvd_add (dvd_mul_of_dvd_left hpL (r / L)) h)).symm)
      refine ⟨(r / L, ZMod.unitOfCoprime (r % L) hcop),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (mul_comm d L ▸ hlt_pm)),
          Finset.mem_univ _⟩, ?_⟩
      dsimp only
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mod, mul_comm, Nat.div_add_mod]
    · rintro ⟨b, u⟩ _
      dsimp only
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  rw [hsum, ← mul_assoc, mul_comm (3 : ZMod L), mul_assoc,
    sum_inv_sq_units_zmod_pow hp hp3 (s + 1), mul_zero]

private theorem two_mul_sum_inv_nonMultiples (m K : ℕ) (hK : K ≤ 2 * (padicValNat p m + 1)) :
    (2 : ZMod (p ^ K)) * (∑ r ∈ nonMultiplesUpTo p m, (r : ZMod (p ^ K))⁻¹) =
      -((p * m : ℕ) : ZMod (p ^ K)) * (∑ r ∈ nonMultiplesUpTo p m, ((r : ZMod (p ^ K))⁻¹) ^ 2) := by
  set U := nonMultiplesUpTo p m
  set M := p ^ K
  obtain ⟨d, hd_eq⟩ := pow_succ_padicValNat_dvd p m
  have hq2_zero : ((p * m : ℕ) : ZMod M) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine (pow_dvd_pow p hK).trans ?_
    rw [hd_eq, mul_pow, mul_comm 2, pow_mul]
    exact dvd_mul_right _ _
  have hsum_flip : ∑ r ∈ U, ((p * m - r : ℕ) : ZMod M)⁻¹ = ∑ r ∈ U, (r : ZMod M)⁻¹ := by
    nth_rw 2 [show U = U.image (fun r => p * m - r) from (image_sub_nonMultiplesUpTo p m).symm]
    rw [Finset.sum_image]
    intro x hx y hy h
    dsimp only at h
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    omega
  have hterm : ∀ r ∈ U,
      (r : ZMod M)⁻¹ + ((p * m - r : ℕ) : ZMod M)⁻¹ =
        -((p * m : ℕ) : ZMod M) * ((r : ZMod M)⁻¹) ^ 2 := fun r hr => by
    have hu := ZMod.coe_mul_inv_eq_one r
      (Nat.Coprime.pow_right K (mem_nonMultiplesUpTo_coprime hp hr))
    have hv := ZMod.coe_mul_inv_eq_one (p * m - r)
      (Nat.Coprime.pow_right K (mem_nonMultiplesUpTo_coprime hp (sub_mem_nonMultiplesUpTo hr)))
    have huv : (r : ZMod M) + ((p * m - r : ℕ) : ZMod M) = ((p * m : ℕ) : ZMod M) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2]
    linear_combination (1 + ((p * m : ℕ) : ZMod M) * (r : ZMod M)⁻¹) *
      ((r : ZMod M)⁻¹ * ((p * m - r : ℕ) : ZMod M)⁻¹ * huv -
        ((p * m - r : ℕ) : ZMod M)⁻¹ * hu - (r : ZMod M)⁻¹ * hv) +
      ((r : ZMod M)⁻¹) ^ 2 * ((p * m - r : ℕ) : ZMod M)⁻¹ * hq2_zero
  calc
    (2 : ZMod M) * ∑ r ∈ U, (r : ZMod M)⁻¹
      = (∑ r ∈ U, (r : ZMod M)⁻¹) + ∑ r ∈ U, ((p * m - r : ℕ) : ZMod M)⁻¹ := by
        rw [hsum_flip, two_mul]
    _ = ∑ r ∈ U, (-((p * m : ℕ) : ZMod M) * ((r : ZMod M)⁻¹) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
    _ = -((p * m : ℕ) : ZMod M) * ∑ r ∈ U, ((r : ZMod M)⁻¹) ^ 2 := (Finset.mul_sum _ _ _).symm

private theorem jk_coeff_dvd {δ : ℕ} (hδ : 5 ≤ p ∧ δ = 3 ∨ p = 3 ∧ δ = 2) (m : ℕ) :
    (p : ℤ) ^ (δ - 1 + 2 * padicValNat p m) ∣ (nonMultiplesPoly p m).coeff 1 ∧
      (p : ℤ) ^ (δ - 2 + padicValNat p m) ∣ (nonMultiplesPoly p m).coeff 2 := by
  have hp3 : 3 ≤ p := by omega
  set U := nonMultiplesUpTo p m
  set s := padicValNat p m
  set k₂ := δ - 2 + s
  obtain ⟨d, hd_eq⟩ := pow_succ_padicValNat_dvd p m
  have hS_lift : ∀ {e k₁ k₂ : ℕ} (hle : k₁ ≤ k₂),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (∑ r ∈ U, ((r : ZMod (p ^ k₂))⁻¹) ^ e) =
        ∑ r ∈ U, ((r : ZMod (p ^ k₁))⁻¹) ^ e := fun {e _ _} hle => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [map_pow, invMod_castHom hp hle hr]
  have hS2_zero : (∑ r ∈ U, ((r : ZMod (p ^ k₂))⁻¹) ^ 2) = 0 := by
    have hS2_three := sum_inv_sq_nonMultiples_three_mul hp hp3 m
    rcases hδ with ⟨hp5, rfl⟩ | ⟨rfl, rfl⟩
    · have hk2 : k₂ = s + 1 := by omega
      rw [hk2]
      exact ((ZMod.isUnit_iff_coprime 3 (p ^ (s + 1))).mpr
        (coprime_pow_of_lt hp (by decide) (by omega) (s + 1))).mul_left_cancel
        (by rw [Nat.cast_ofNat, hS2_three, mul_zero])
    · set z : ZMod (3 ^ (s + 1)) := ∑ r ∈ U, ((r : ZMod (3 ^ (s + 1)))⁻¹) ^ 2
      have : NeZero (3 ^ (s + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
      have hdvd : 3 ^ s ∣ z.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp (pow_succ' 3 s ▸
        (ZMod.natCast_eq_zero_iff _ _).mp (by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hS2_three))
      rw [show k₂ = s by omega, ← hS_lift (e := 2) (Nat.le_succ s)]
      change ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ s)) (ZMod (3 ^ s)) z = 0
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd
  have hS1_zero : (∑ r ∈ U, (r : ZMod (p ^ (k₂ + (s + 1))))⁻¹) = 0 := by
    apply cancel_two_zmod_pow hp hp3 (k₂ + (s + 1))
    rw [two_mul_sum_inv_nonMultiples hp m (k₂ + (s + 1)) (by omega), hd_eq, Nat.cast_mul]
    set S2 := ∑ r ∈ U, ((r : ZMod (p ^ (k₂ + (s + 1))))⁻¹) ^ 2
    have hmul0 : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (k₂ + (s + 1)))) * S2 = 0 := by
      simpa only [Nat.add_sub_cancel_left] using
        castHom_eq_zero_mul hp (Nat.le_add_right k₂ (s + 1))
        S2 (by rw [hS_lift (e := 2) (Nat.le_add_right k₂ (s + 1)), hS2_zero])
    rw [neg_mul, mul_right_comm, hmul0, zero_mul, neg_zero]
  refine ⟨?_, ?_⟩
  · have hexp : δ - 1 + 2 * s = k₂ + (s + 1) := by omega
    rw [hexp, ← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      (nonMultiplesPoly_map_coeffs hp m (k₂ + (s + 1))).1, hS1_zero, mul_zero]
  · rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply cancel_two_zmod_pow hp hp3 k₂
    rw [(nonMultiplesPoly_map_coeffs hp m k₂).2]
    have hS1_sub : (∑ r ∈ U, (r : ZMod (p ^ k₂))⁻¹) = 0 := by
      simpa only [pow_one, hS1_zero, map_zero] using
        (hS_lift (e := 1) (Nat.le_add_right k₂ (s + 1))).symm
    rw [hS1_sub, hS2_zero]
    ring

private theorem jk_eval_sub_dvd {m t δ : ℕ} {X : ℤ}
    (hδ : 5 ≤ p ∧ δ = 3 ∨ p = 3 ∧ δ = 2) (ht : (p : ℤ) ^ t ∣ X) (hst : padicValNat p m ≤ t) :
    (p : ℤ) ^ (δ + t + 2 * padicValNat p m) ∣
      (∏ r ∈ nonMultiplesUpTo p m, ((p : ℤ) * X + (r : ℤ))) -
        ∏ r ∈ nonMultiplesUpTo p m, (r : ℤ) := by
  set U := nonMultiplesUpTo p m
  set P := nonMultiplesPoly p m
  set s := padicValNat p m
  obtain ⟨hc1, hc2⟩ := jk_coeff_dvd hp hδ m
  have heval_G : ∀ T : ℤ, P.eval T = ∏ r ∈ U, (T + (r : ℤ)) := fun T => by
    simp only [P, U, nonMultiplesPoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  have hpx_dvd : (p : ℤ) ^ (1 + t) ∣ (p : ℤ) * X := by
    rw [pow_add, pow_one]
    exact mul_dvd_mul_left (p : ℤ) ht
  have h0 : ∏ r ∈ U, (r : ℤ) = P.eval 0 := by simp only [heval_G, zero_add]
  rw [← heval_G, h0, Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
    ← Polynomial.coeff_zero_eq_eval_zero, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ => ?_
  have hpxj : (p : ℤ) ^ ((1 + t) * (j + 1)) ∣ ((p : ℤ) * X) ^ (j + 1) :=
    pow_mul (p : ℤ) (1 + t) (j + 1) ▸ pow_dvd_pow_of_dvd hpx_dvd (j + 1)
  rcases j with _ | _ | j
  · have hmul := mul_dvd_mul hc1 (by simpa only [mul_one] using hpxj)
    rw [← pow_add] at hmul
    exact (pow_dvd_pow (p : ℤ) (by omega)).trans hmul
  · have hmul := mul_dvd_mul hc2 hpxj
    rw [← pow_add] at hmul
    exact (pow_dvd_pow (p : ℤ) (by omega)).trans hmul
  · have hle : δ + t + 2 * s ≤ (1 + t) * (j + 3) :=
      le_trans (by omega : δ + t + 2 * s ≤ (1 + t) * 3) (Nat.mul_le_mul_left (1 + t) (by omega))
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) hle).trans hpxj) _

private theorem filter_dvd_Icc_mul (m : ℕ) :
    (Finset.Icc 1 (p * m)).filter (fun r => p ∣ r) = (Finset.Icc 1 m).image (fun j => p * j) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hr1, hrpm⟩, ⟨j, rfl⟩⟩
    exact ⟨j, ⟨Nat.pos_of_mul_pos_left hr1, Nat.le_of_mul_le_mul_left hrpm hp.pos⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hp.pos hj1, Nat.mul_le_mul_left p hjm⟩, dvd_mul_right p j⟩

private theorem prod_Icc_mul_split (m : ℕ) (f : ℕ → ℕ) :
    ∏ r ∈ Finset.Icc 1 (p * m), f r =
      (∏ j ∈ Finset.Icc 1 m, f (p * j)) * ∏ r ∈ nonMultiplesUpTo p m, f r := by
  rw [nonMultiplesUpTo, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m))
    (fun r => p ∣ r), filter_dvd_Icc_mul hp,
    Finset.prod_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

private theorem factorial_mul_split (m : ℕ) :
    (p * m).factorial = p ^ m * m.factorial * ∏ r ∈ nonMultiplesUpTo p m, r := by
  have hprod_Icc : ∀ k : ℕ, k.factorial = ∏ r ∈ Finset.Icc 1 k, r := fun k => by
    simpa only [zero_add, Nat.choose_self, one_mul] using
      SylvesterSchurAndKummer.choose_add_mul_factorial 0 k
  rw [hprod_Icc (p * m), prod_Icc_mul_split hp m (fun r => r), Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← hprod_Icc m]

private theorem choose_scaled_identity_two {a b : ℕ} (hba : b ≤ a) :
    a.choose b ≤ (p * a).choose (p * b) ∧
    (∏ r ∈ nonMultiplesUpTo p (a - b), (r : ℤ)) *
        (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p (a - b), ((p * b : ℤ) + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p (a - b), (r : ℤ)) := by
  set c := a - b
  have ha : b + c = a := Nat.add_sub_of_le hba
  set U := nonMultiplesUpTo p c
  have hsymm : (p * a).choose (p * b) = (p * b + p * c).choose (p * c) := by
    rw [← Nat.mul_add, ha, ← Nat.choose_symm (Nat.mul_le_mul_left p hba),
      ← Nat.mul_sub_left_distrib]
  have hnat_eq : (p * a).choose (p * b) * ∏ r ∈ U, r = a.choose b * ∏ r ∈ U, (p * b + r) := by
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (pow_pos hp.pos c) (Nat.factorial_pos c)) ?_
    calc
      p ^ c * c.factorial * ((p * a).choose (p * b) * ∏ r ∈ U, r)
        = (p * b + p * c).choose (p * c) * (p * c).factorial := by
          rw [hsymm, factorial_mul_split hp c]
          ring
      _ = (∏ j ∈ Finset.Icc 1 c, (p * (b + j))) * ∏ r ∈ U, (p * b + r) := by
          rw [SylvesterSchurAndKummer.choose_add_mul_factorial, prod_Icc_mul_split hp]
          exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => (Nat.mul_add p b j).symm)
      _ = p ^ c * c.factorial * (a.choose b * ∏ r ∈ U, (p * b + r)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
            ← SylvesterSchurAndKummer.choose_add_mul_factorial, ha, ← Nat.choose_symm hba]
          ring
  have hE_pos : 0 < ∏ r ∈ U, r :=
    Finset.prod_pos fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hle : a.choose b ≤ (p * a).choose (p * b) := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    rw [hnat_eq]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun r _ => Nat.le_add_left r (p * b))
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat_eq
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at hint
  exact ⟨hle, by linear_combination hint⟩

private theorem choose_scaled_identity_one (hp3 : 3 ≤ p) {a b : ℕ} (hba : b ≤ a) :
    (∏ r ∈ nonMultiplesUpTo p b, (r : ℤ)) * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p b, (-(p * a : ℤ) + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p b, (r : ℤ)) := by
  set U := nonMultiplesUpTo p b
  have hid := (choose_scaled_identity_two hp (Nat.sub_le a b)).2
  rw [Nat.sub_sub_self hba, Nat.choose_symm hba,
    show (p * a).choose (p * (a - b)) = (p * a).choose (p * b) by
      rw [Nat.mul_sub_left_distrib, Nat.choose_symm (Nat.mul_le_mul_left p hba)]] at hid
  have hcard : U.card = (p - 1) * b := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 (p * b)) (p := fun r => p ∣ r)
    rw [filter_dvd_Icc_mul hp,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h1
    have hsub : b + (p - 1) * b = p * b := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    change b + U.card = p * b at h1
    omega
  have hU_even : Even U.card := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨t * b, ?_⟩
    rw [hcard, show p - 1 = 2 * t by omega]
    ring
  have hflip : ∏ r ∈ U, ((p : ℤ) * ((a - b : ℕ) : ℤ) + (r : ℤ)) =
      ∏ r ∈ U, (-(p * a : ℤ) + (r : ℤ)) := by
    calc
      ∏ r ∈ U, ((p : ℤ) * ((a - b : ℕ) : ℤ) + (r : ℤ))
        = ∏ r ∈ U, ((p : ℤ) * ((a - b : ℕ) : ℤ) + ((p * b - r : ℕ) : ℤ)) := by
          nth_rw 1 [show U = U.image (fun r => p * b - r) from
            (image_sub_nonMultiplesUpTo p b).symm]
          rw [Finset.prod_image]
          intro x hx y hy h
          dsimp only at h
          have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
          have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
          omega
      _ = ∏ r ∈ U, ((-1 : ℤ) * (-(p * a : ℤ) + (r : ℤ))) :=
          Finset.prod_congr rfl fun r hr => by
            rw [Nat.cast_sub (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2,
              Nat.cast_sub hba, Nat.cast_mul]
            ring
      _ = ∏ r ∈ U, (-(p * a : ℤ) + (r : ℤ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hU_even.neg_one_pow, one_mul]
  rwa [hflip] at hid

private theorem padicValNat_add_min_eq {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (padicValNat p b ≤ padicValNat p (b + c) ∧ padicValNat p b = padicValNat p c) ∨
      (padicValNat p c ≤ padicValNat p b ∧ padicValNat p c = padicValNat p (b + c)) ∨
      (padicValNat p (b + c) ≤ padicValNat p c ∧ padicValNat p (b + c) = padicValNat p b) := by
  have hdvd : ∀ {x k : ℕ}, 1 ≤ x → (p ^ k ∣ x ↔ k ≤ padicValNat p x) := fun {x k} hx => by
    rw [Nat.padicValNat_def]
    exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)
  have h1 : min (padicValNat p b) (padicValNat p c) ≤ padicValNat p (b + c) :=
    (hdvd (by omega)).mp
      (Nat.dvd_add ((hdvd hb).mpr (min_le_left _ _)) ((hdvd hc).mpr (min_le_right _ _)))
  have h2 : min (padicValNat p (b + c)) (padicValNat p c) ≤ padicValNat p b := by
    refine (hdvd hb).mp ?_
    have hsub := Nat.dvd_sub ((hdvd (x := b + c) (by omega)).mpr (min_le_left _ _))
      ((hdvd hc).mpr (min_le_right _ _))
    rwa [Nat.add_sub_cancel] at hsub
  have h3 : min (padicValNat p (b + c)) (padicValNat p b) ≤ padicValNat p c := by
    refine (hdvd hc).mp ?_
    have hsub := Nat.dvd_sub ((hdvd (x := b + c) (by omega)).mpr (min_le_left _ _))
      ((hdvd hb).mpr (min_le_right _ _))
    rwa [Nat.add_sub_cancel_left] at hsub
  omega

private theorem jacobsthal_kazandzidis_core (hp3 : 3 ≤ p) {a b δ : ℕ}
    (hδ : 5 ≤ p ∧ δ = 3 ∨ p = 3 ∧ δ = 2) (hb : 1 ≤ b) (hba : b < a) :
    p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
        padicValNat p (a.choose b)) ∣
      (p * a).choose (p * b) - a.choose b := by
  set c := a - b
  have hc : 1 ≤ c := by omega
  have ha : b + c = a := Nat.add_sub_of_le (Nat.le_of_lt hba)
  have hpow_int : ∀ x : ℕ, (p : ℤ) ^ padicValNat p x ∣ (x : ℤ) := fun x => by
    exact_mod_cast Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p x
  have hle_ch : a.choose b ≤ (p * a).choose (p * b) :=
    (choose_scaled_identity_two hp (Nat.le_of_lt hba)).1
  have hfinish : ∀ (m : ℕ) (X : ℤ) (t : ℕ),
      (p : ℤ) ^ t ∣ X → padicValNat p m ≤ t →
      t + 2 * padicValNat p m = padicValNat p a + padicValNat p b + padicValNat p c →
      (∏ r ∈ nonMultiplesUpTo p m, (r : ℤ)) *
        (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) *
        ((∏ r ∈ nonMultiplesUpTo p m, ((p : ℤ) * X + (r : ℤ))) -
          ∏ r ∈ nonMultiplesUpTo p m, (r : ℤ)) →
      p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b)) ∣
        (p * a).choose (p * b) - a.choose b := by
    intro m X t hX hst hsum hid
    have hprod_dvd : (p : ℤ) ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b)) ∣
        (∏ r ∈ nonMultiplesUpTo p m, (r : ℤ)) *
          (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) := by
      rw [hid, show δ + padicValNat p a + padicValNat p b + padicValNat p c +
          padicValNat p (a.choose b) =
          padicValNat p (a.choose b) + (δ + t + 2 * padicValNat p m) by omega, pow_add]
      exact mul_dvd_mul (hpow_int (a.choose b)) (jk_eval_sub_dvd hp hδ hX hst)
    rw [← Nat.cast_sub hle_ch, ← Nat.cast_prod, ← Nat.cast_mul, ← Int.natCast_pow,
      Int.natCast_dvd_natCast] at hprod_dvd
    have hE_cop : Nat.Coprime (∏ r ∈ nonMultiplesUpTo p m, r) p :=
      Nat.Coprime.prod_left fun r hr => mem_nonMultiplesUpTo_coprime hp hr
    exact (Nat.Coprime.pow_left _ hE_cop.symm).dvd_of_dvd_mul_left hprod_dvd
  have htri := padicValNat_add_min_eq hp hb hc
  rw [ha] at htri
  rcases htri with ⟨hle, heq⟩ | ⟨hle, heq⟩ | ⟨hle, heq⟩
  · refine hfinish b (-(a : ℤ)) (padicValNat p a) (dvd_neg.mpr (hpow_int a)) hle (by omega) ?_
    simpa only [mul_neg, ← Int.natCast_mul] using
      choose_scaled_identity_one hp hp3 (Nat.le_of_lt hba)
  · refine hfinish c (b : ℤ) (padicValNat p b) (hpow_int b) hle (by omega) ?_
    simpa only [← Int.natCast_mul] using (choose_scaled_identity_two hp (Nat.le_of_lt hba)).2
  · have hid := (choose_scaled_identity_two hp (Nat.sub_le a b)).2
    rw [Nat.sub_sub_self (Nat.le_of_lt hba), Nat.choose_symm (Nat.le_of_lt hba),
      show (p * a).choose (p * c) = (p * a).choose (p * b) by
        rw [Nat.mul_sub_left_distrib,
          Nat.choose_symm (Nat.mul_le_mul_left p (Nat.le_of_lt hba))]] at hid
    exact hfinish b (c : ℤ) (padicValNat p c) (hpow_int c) (by omega) (by omega)
      (by simpa only [← Int.natCast_mul] using hid)

end OddPrime

/-- E. Jacobsthal (1952) and G. S. Kazandzidis's (1968) valuation-boosted binomial supercongruence:
for every prime `p ≥ 5` and all `1 ≤ b < a`, `C(p a, p b) - C(a, b)` is divisible by
`p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b)))`; for `p = 3` it is divisible by
`3 ^ (2 + v_3(a) + v_3(b) + v_3(a - b) + v_3(C(a, b)))`, and `3 ^ 3` fails at `(a, b) = (2, 1)`. -/
theorem jacobsthal_kazandzidis_choose_dvd :
    (∀ p a b : ℕ, p.Prime → 5 ≤ p → 1 ≤ b → b < a →
        p ^ (3 + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
            padicValNat p (a.choose b)) ∣
          (p * a).choose (p * b) - a.choose b) ∧
      (∀ a b : ℕ, 1 ≤ b → b < a →
        3 ^ (2 + padicValNat 3 a + padicValNat 3 b + padicValNat 3 (a - b) +
            padicValNat 3 (a.choose b)) ∣
          (3 * a).choose (3 * b) - a.choose b) ∧
      ¬ 3 ^ 3 ∣ (3 * 2).choose (3 * 1) - (2 : ℕ).choose 1 :=
  ⟨fun _ _ _ hp hp5 hb hba =>
      jacobsthal_kazandzidis_core hp (by omega) (Or.inl ⟨hp5, rfl⟩) hb hba,
    fun _ _ hb hba =>
      jacobsthal_kazandzidis_core Nat.prime_three le_rfl (Or.inr ⟨rfl, rfl⟩) hb hba,
    by decide⟩

end Cslib.NumberTheory.SylvesterSchurAndKummer
