/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Exponents of polynomials over finite fields

The exponent of `a` is the order of `X` in the quotient by `a`, written
`orderOf (AdjoinRoot.root a)`. Over a finite field this is positive exactly when
`a` is coprime to `X`. Nonzero constants have exponent one, since the quotient
is then the zero ring.

## Main results

* `Cslib.isLeast_orderOf_root` identifies the exponent with the least positive `n`
  such that `a` divides `X ^ n - 1`.
* `Cslib.dvd_X_pow_sub_one_iff_orderOf_root_dvd` characterizes all such powers.
* `Cslib.separable_of_coprime_orderOf_root` gives simple roots when the exponent
  is coprime to the size of the field.
* `Cslib.orderOf_root_X_pow_sub_one` gives exponent `n` for `X ^ n - 1`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §8.3, pp. 247–248][Roth2006]
-/

public section

namespace Cslib

open Polynomial

/-- Roth [Roth2006], Proposition 8.5, p. 247. For a polynomial coprime to `X` over a finite
field, divisibility by the exponent tests whether `a` divides `X ^ n - 1`. The equivalence
holds over any commutative ring, including when the order is zero and only `n = 0` works. -/
theorem dvd_X_pow_sub_one_iff_orderOf_root_dvd {R : Type*} [CommRing R] {a : R[X]} {n : ℕ} :
    a ∣ X ^ n - 1 ↔ orderOf (AdjoinRoot.root a) ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk a),
    AdjoinRoot.mk_eq_mk]

/-- The exponent of `X ^ n - 1` is exactly `n`. This includes `n = 0`, when the
quotient is the full polynomial ring and `X` has infinite order. -/
theorem orderOf_root_X_pow_sub_one (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    orderOf (AdjoinRoot.root (X ^ n - 1 : R[X])) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, sub_self]
    apply Nat.eq_zero_of_not_pos
    intro he
    have hd := (dvd_X_pow_sub_one_iff_orderOf_root_dvd (a := (0 : R[X]))).mpr (dvd_refl _)
    rw [zero_dvd_iff] at hd
    exact X_pow_sub_C_ne_zero he (1 : R) (by simpa using hd)
  refine (orderOf_eq_iff hn).mpr ⟨orderOf_dvd_iff_pow_eq_one.mp
    (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mp dvd_rfl), ?_⟩
  intro m hmn hm he
  have hd := dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr (orderOf_dvd_iff_pow_eq_one.mpr he)
  rw [← map_one (C : R →+* R[X])] at hd
  have hle := (monic_X_pow_sub_C (1 : R) hn.ne').natDegree_le_of_dvd
    (X_pow_sub_C_ne_zero hm 1) hd
  rw [natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hle
  exact hmn.not_ge hle

variable {K : Type*} [Field K] {a : K[X]}

/-- Over a finite field the class of `X` has positive order exactly when `a` is coprime to
`X`, equivalently when the constant coefficient of `a` is nonzero. -/
theorem orderOf_root_pos_iff [Finite K] :
    0 < orderOf (AdjoinRoot.root a) ↔ IsCoprime a X := by
  constructor
  · intro h
    exact (IsCoprime.sub_one_left_of_dvd (dvd_pow_self X h.ne')).of_isCoprime_of_dvd_left
      (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr (dvd_refl _))
  · intro ha
    have ha0 : a ≠ 0 := fun h => irreducible_X.not_isUnit (isCoprime_zero_left.mp (h ▸ ha))
    have : Module.Finite K (AdjoinRoot a) := (AdjoinRoot.powerBasis ha0).finite
    have : Finite (AdjoinRoot a) := Module.finite_of_finite K
    have hu := ha.map (AdjoinRoot.mk a)
    rw [AdjoinRoot.mk_self, AdjoinRoot.mk_X, isCoprime_zero_left] at hu
    exact hu.isOfFinOrder.orderOf_pos

/-- The two definitions of the exponent in Roth [Roth2006], §8.3, p. 247, agree. -/
theorem isLeast_orderOf_root [Finite K] (ha : IsCoprime a X) :
    IsLeast {n : ℕ | 0 < n ∧ a ∣ X ^ n - 1} (orderOf (AdjoinRoot.root a)) :=
  ⟨⟨orderOf_root_pos_iff.mpr ha, dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr (dvd_refl _)⟩,
    fun _ hn => Nat.le_of_dvd hn.1 (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mp hn.2)⟩

/-- Roth [Roth2006], Proposition 8.6(i), p. 248. If the exponent is coprime to the field
size, the polynomial has only simple roots in every extension, by `Polynomial.Separable.map`.
The argument proves separability over any finite commutative ring. Over a finite field the
coprimality forces a positive exponent, so `orderOf_root_pos_iff` supplies Roth's remaining
hypothesis. -/
theorem separable_of_coprime_orderOf_root {R : Type*} [CommRing R] [Fintype R] {a : R[X]}
    (hc : Nat.Coprime (orderOf (AdjoinRoot.root a)) (Fintype.card R)) : a.Separable := by
  have h := hc.cast (R := R)
  rw [Nat.cast_card_eq_zero, isCoprime_zero_right] at h
  have hs := separable_X_pow_sub_C_unit 1 h
  rw [Units.val_one, map_one] at hs
  exact hs.of_dvd (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr (dvd_refl _))

-- The least exponent at the constant-polynomial boundary is one.
private example (R : Type*) [CommRing R] : orderOf (AdjoinRoot.root (1 : R[X])) = 1 :=
  Nat.eq_one_of_dvd_one (dvd_X_pow_sub_one_iff_orderOf_root_dvd.mp (one_dvd _))

end Cslib
