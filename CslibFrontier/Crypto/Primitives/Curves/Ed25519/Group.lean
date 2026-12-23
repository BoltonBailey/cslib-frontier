/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Curve25519
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Ed25519 twisted Edwards curve group and extended coordinates

This module formalizes the twisted Edwards curve `edwards25519`
(`-x² + y² = 1 + d x² y²` over `Fp25519` with `d = -121665 / 121666`), its explicit isomorphism
`toUntwistedEquiv` to `untwistedEdwards25519 : Cslib.ForMathlib.EdwardsCurve Fp25519`, its
complete unified
`AddCommGroup` law (`Ed25519Point`), the RFC 7748 Section 4.1 birational group isomorphism
`toWeierstrassAddEquiv` to `curve25519.toWeierstrass.toAffine.Point`, and RFC 8032 Section 5.1.4
extended homogeneous coordinates (`ExtPoint`).

## Main definitions

* `Cslib.Crypto.Ed25519.d25519`, `Cslib.Crypto.Ed25519.sqrtMinusOne`,
  `Cslib.Crypto.Ed25519.birationalC`: curve parameter `d`, square root of `-1`, and birational map
  scaling constant.
* `Cslib.Crypto.Ed25519.untwistedEdwards25519`, `Cslib.Crypto.Ed25519.Ed25519Point`: untwisted
  model and affine twisted Edwards group with complete `AddCommGroup` law.
* `Cslib.Crypto.Ed25519.toUntwistedEquiv`, `Cslib.Crypto.Ed25519.toWeierstrassAddEquiv`:
  explicit isomorphisms to `untwistedEdwards25519` and `curve25519.toWeierstrass.toAffine.Point`.
* `Cslib.Crypto.Ed25519.ExtPoint`, `Cslib.Crypto.Ed25519.extAdd`, `Cslib.Crypto.Ed25519.extMul8`,
  `Cslib.Crypto.Ed25519.extScalarMulBits`: RFC 8032 Section 5.1.4 extended coordinates.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.4.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Section 4.1 (with
  [Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)).
-/

public section

namespace Cslib.Crypto.Ed25519

open Cslib.Crypto Cslib.Crypto.Curve25519 WeierstrassCurve
open Cslib.ForMathlib (EdwardsCurve)

/-! ### Constants and field-theoretic properties -/

/-- Canonical integer representative of `d = -121665 / 121666 (mod p25519)`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def d25519Nat : ℕ :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- The twisted Edwards curve parameter `d = -121665 / 121666` in `Fp25519`. -/
@[expose] def d25519 : Fp25519 := (d25519Nat : Fp25519)

/-- Canonical integer representative of `sqrt(-1) = 2 ^ ((p25519 - 1) / 4) mod p25519`
([JosefssonLiusvaara2017], Section 5.1.1). -/
@[expose] def sqrtMinusOneNat : ℕ :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- The canonical square root of `-1` in `Fp25519`. -/
@[expose] def sqrtMinusOne : Fp25519 := (sqrtMinusOneNat : Fp25519)

/-- Integer representative of the positive (even) square root `sqrt(-486664) mod p25519`
matching the RFC 7748 Section 4.1 birational base point correspondence (as corrected by
[RFC 7748 Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)). -/
@[expose] def birationalCNat : ℕ :=
  6853475219497561581579357271197624642482790079785650197046958215289687604742

/-- The scaling factor `c = sqrt(-486664)` in `Fp25519` for the birational map between
`edwards25519` and `curve25519` ([LangleyHamburgTurner2016], Section 4.1, with
[RFC 7748 Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)). -/
@[expose] def birationalC : Fp25519 := (birationalCNat : Fp25519)

/-- `d25519Nat < p25519`. -/
theorem d25519Nat_lt : d25519Nat < p25519 := by decide

/-- `sqrtMinusOneNat < p25519`. -/
theorem sqrtMinusOneNat_lt : sqrtMinusOneNat < p25519 := by decide

/-- `sqrtMinusOneNat = Nat.powMod 2 ((p25519 - 1) / 4) p25519`. -/
theorem sqrtMinusOneNat_eq_powMod :
    sqrtMinusOneNat = Nat.powMod 2 ((p25519 - 1) / 4) p25519 := by decide +kernel

/-- `sqrtMinusOne ^ 2 = -1` in `Fp25519`. -/
@[simp, scoped grind =] theorem sqrtMinusOne_sq : sqrtMinusOne ^ 2 = -1 := by
  have h : (sqrtMinusOneNat ^ 2 + 1) % p25519 = 0 := by decide +kernel
  have hcast : ((sqrtMinusOneNat ^ 2 + 1 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `sqrtMinusOne ≠ 0` in `Fp25519`. -/
theorem sqrtMinusOne_ne_zero : sqrtMinusOne ≠ 0 := by
  intro h
  have h1 : (0 : Fp25519) = -1 := by simpa [h] using sqrtMinusOne_sq
  exact neg_ne_zero.mpr one_ne_zero h1.symm

/-- `d25519 = -(121665 : Fp25519) / 121666`. -/
theorem d25519_eq : d25519 = -(121665 : Fp25519) / (121666 : Fp25519) := by
  have h121666 : (121666 : Fp25519) ≠ 0 := by
    intro h
    have hd := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 121666 p25519).mp h)
    exact absurd hd (by decide)
  rw [eq_div_iff h121666]
  have hmod : (d25519Nat * 121666 + 121665) % p25519 = 0 := by decide +kernel
  have hcast : ((d25519Nat * 121666 + 121665 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `birationalC ^ 2 = -((montgomeryA : Fp25519) + 2)`. -/
theorem birationalC_sq : birationalC ^ 2 = -((montgomeryA : Fp25519) + 2) := by
  have hmod : (birationalCNat ^ 2 + (montgomeryA + 2)) % p25519 = 0 := by decide +kernel
  have hcast : ((birationalCNat ^ 2 + (montgomeryA + 2) : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `birationalC ≠ 0`. -/
theorem birationalC_ne_zero : birationalC ≠ 0 := by
  intro h
  have h0 : ((montgomeryA : Fp25519) + 2) = 0 := by
    have := birationalC_sq
    rw [h, zero_pow two_ne_zero] at this
    exact neg_eq_zero.mp this.symm
  have hmod : (montgomeryA + 2) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0))
  exact absurd hmod (by decide)

/-- Relation `d25519 * (montgomeryA + 2) = 2 - montgomeryA` in `Fp25519`. -/
theorem d25519_mul_add_two :
    d25519 * ((montgomeryA : Fp25519) + 2) = 2 - (montgomeryA : Fp25519) := by
  have hmod : (d25519Nat * (montgomeryA + 2) + montgomeryA) % p25519 = 2 % p25519 := by
    decide +kernel
  have hcast : ((d25519Nat * (montgomeryA + 2) + montgomeryA : ℕ) : Fp25519) = (2 : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  push_cast at hcast
  rw [d25519]
  linear_combination hcast

/-- Euler's criterion helper: if `a ^ ((p25519 - 1) / 2) = -1` in `Fp25519`, then `a` is not a
square in `Fp25519`. -/
theorem not_isSquare_of_euler_neg_one {a : Fp25519}
    (heuler : a ^ ((p25519 - 1) / 2) = -1) : ¬ IsSquare a := by
  intro hsq
  have ha : a ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide : (p25519 - 1) / 2 ≠ 0)] at heuler
    exact neg_ne_zero.mpr one_ne_zero heuler.symm
  have h1 : a ^ ((p25519 - 1) / 2) = 1 := by
    simpa only [show p25519 / 2 = (p25519 - 1) / 2 by decide] using
      (ZMod.euler_criterion p25519 ha).mp hsq
  exact two_ne_zero_fp25519 (by linear_combination heuler - h1)

/-- `d25519` is not a square in `Fp25519`. -/
theorem not_isSquare_d25519 : ¬ IsSquare d25519 :=
  not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `-d25519` is not a square in `Fp25519` (since `-1 = sqrtMinusOne ^ 2` is a square). -/
theorem not_isSquare_neg_d25519 : ¬ IsSquare (-d25519) := by
  rintro ⟨r, hr⟩
  refine not_isSquare_d25519 ⟨r / sqrtMinusOne, ?_⟩
  have hi : sqrtMinusOne ≠ 0 := sqrtMinusOne_ne_zero
  field_simp [hi]
  linear_combination hr + d25519 * sqrtMinusOne_sq

/-- `montgomeryA - 2 = 486660` is not a square in `Fp25519`, so `u = -1` never occurs on
`curve25519`. -/
theorem not_isSquare_montgomeryA_sub_two : ¬ IsSquare ((montgomeryA : Fp25519) - 2) := by
  have hcast : ((montgomeryA - 2 : ℕ) : Fp25519) = (montgomeryA : Fp25519) - 2 := by
    rw [Nat.cast_sub (by decide : 2 ≤ montgomeryA), Nat.cast_ofNat]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `montgomeryA ^ 2 - 4` is not a square in `Fp25519`, so `(0, 0)` is the unique 2-torsion point
on `curve25519`. -/
theorem not_isSquare_montgomeryA_sq_sub_four : ¬ IsSquare ((montgomeryA : Fp25519) ^ 2 - 4) := by
  have hcast : ((montgomeryA ^ 2 - 4 : ℕ) : Fp25519) = (montgomeryA : Fp25519) ^ 2 - 4 := by
    rw [Nat.cast_sub (by decide : 4 ≤ montgomeryA ^ 2), Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `d25519 ≠ 0` in `Fp25519`. -/
theorem d25519_ne_zero : d25519 ≠ 0 := fun h => not_isSquare_d25519 (h ▸ IsSquare.zero)

/-- `d25519 ≠ -1` in `Fp25519`. -/
theorem d25519_ne_neg_one : d25519 ≠ -1 := fun h =>
  not_isSquare_d25519 ⟨sqrtMinusOne, by rw [h, ← sq, sqrtMinusOne_sq]⟩

/-- `1 + d25519 ≠ 0` in `Fp25519`. -/
theorem one_add_d25519_ne_zero : 1 + d25519 ≠ 0 := fun h =>
  d25519_ne_neg_one (eq_neg_of_add_eq_zero_right h)

/-- `d25519 * y ^ 2 + 1 ≠ 0` for all `y : Fp25519`. -/
theorem d25519_mul_sq_add_one_ne_zero (y : Fp25519) : d25519 * y ^ 2 + 1 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · rw [hy, zero_pow two_ne_zero, mul_zero, zero_add] at h
    exact one_ne_zero h
  · refine not_isSquare_d25519 ⟨sqrtMinusOne / y, ?_⟩
    field_simp [hy]
    linear_combination h - sqrtMinusOne_sq

private lemma one_sub_d25519_mul_sq_ne_zero (x : Fp25519) : 1 - d25519 * x ^ 2 ≠ 0 := by
  intro h
  by_cases hx : x = 0
  · simp [hx] at h
  · refine not_isSquare_d25519 ⟨1 / x, ?_⟩
    field_simp [hx]
    linear_combination -h

private lemma birationalC_sq_mul_one_add_d : birationalC ^ 2 * (1 + d25519) = -4 := by
  linear_combination (1 + d25519) * birationalC_sq - d25519_mul_add_two

/-! ### Untwisted Edwards bridge and `Ed25519Point` -/

/-- The untwisted Edwards curve `u² + v² = 1 + (-d25519) u² v²` over `Fp25519`, isomorphic to
`edwards25519` via `(x, y) ↦ (sqrtMinusOne * x, y)`. -/
@[expose] def untwistedEdwards25519 : EdwardsCurve Fp25519 where
  d := -d25519
  d_ne_zero := neg_ne_zero.mpr d25519_ne_zero
  d_ne_one := fun h => d25519_ne_neg_one (by linear_combination -h)

/-- The affine twisted Edwards equation `-x² + y² = 1 + d25519 * x² * y²` defining `edwards25519`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def Equation (x y : Fp25519) : Prop :=
  -x ^ 2 + y ^ 2 = 1 + d25519 * x ^ 2 * y ^ 2

instance (x y : Fp25519) : Decidable (Equation x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An affine point `(x, y)` on `edwards25519`. -/
@[ext]
structure Ed25519Point where
  /-- The `x`-coordinate in `Fp25519`. -/
  x : Fp25519
  /-- The `y`-coordinate in `Fp25519`. -/
  y : Fp25519
  /-- Witness that `(x, y)` satisfies the twisted Edwards curve equation. -/
  eq : Equation x y
  deriving DecidableEq

/-- Explicit bijection `(x, y) ↦ (sqrtMinusOne * x, y)` from `Ed25519Point` to
`untwistedEdwards25519.Point`. -/
@[expose] def toUntwistedEquiv : Ed25519Point ≃ untwistedEdwards25519.Point where
  toFun P :=
    ⟨sqrtMinusOne * P.x, P.y, by
      have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
      simp only [EdwardsCurve.Equation, untwistedEdwards25519]
      linear_combination heq + (P.x ^ 2 + d25519 * P.x ^ 2 * P.y ^ 2) * sqrtMinusOne_sq⟩
  invFun Q :=
    ⟨-sqrtMinusOne * Q.x, Q.y, by
      have heq : Q.x ^ 2 + Q.y ^ 2 = 1 + -d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      simp only [Equation]
      linear_combination heq - (Q.x ^ 2 + d25519 * Q.x ^ 2 * Q.y ^ 2) * sqrtMinusOne_sq⟩
  left_inv P := by
    ext
    · change -sqrtMinusOne * (sqrtMinusOne * P.x) = P.x
      linear_combination -P.x * sqrtMinusOne_sq
    · rfl
  right_inv Q := by
    ext
    · change sqrtMinusOne * (-sqrtMinusOne * Q.x) = Q.x
      linear_combination -Q.x * sqrtMinusOne_sq
    · rfl

/-- The `x`-coordinate of `toUntwistedEquiv P` is `sqrtMinusOne * P.x`. -/
@[simp] theorem toUntwistedEquiv_x (P : Ed25519Point) :
    (toUntwistedEquiv P).x = sqrtMinusOne * P.x := rfl

/-- The `y`-coordinate of `toUntwistedEquiv P` is `P.y`. -/
@[simp] theorem toUntwistedEquiv_y (P : Ed25519Point) :
    (toUntwistedEquiv P).y = P.y := rfl

private lemma untwisted_d_prod (P Q : Ed25519Point) :
    (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y =
      d25519 * P.x * Q.x * P.y * Q.y := by
  linear_combination -d25519 * P.x * Q.x * P.y * Q.y * sqrtMinusOne_sq

private lemma untwisted_add_x (P Q : Ed25519Point) :
    (untwistedEdwards25519.add (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).x =
      sqrtMinusOne * ((P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)) := by
  have h0 := untwistedEdwards25519.add_x
    (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at h0
  change _ = (sqrtMinusOne * P.x * Q.y + sqrtMinusOne * Q.x * P.y) /
      (1 + (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y) at h0
  rw [h0, untwisted_d_prod]
  ring

private lemma untwisted_add_y (P Q : Ed25519Point) :
    (untwistedEdwards25519.add (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).y =
      (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y) := by
  have h0 := untwistedEdwards25519.add_y
    (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at h0
  change _ = (P.y * Q.y - sqrtMinusOne * P.x * (sqrtMinusOne * Q.x)) /
      (1 - (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y) at h0
  rw [h0, untwisted_d_prod]
  congr 1
  linear_combination -P.x * Q.x * sqrtMinusOne_sq

/-- Both denominators `1 ± d25519 * P.x * Q.x * P.y * Q.y` of the twisted Edwards addition law
never vanish on `Ed25519Point`. -/
theorem denom_ne_zero (P Q : Ed25519Point) :
    1 + d25519 * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d25519 * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have hden := untwistedEdwards25519.denom_ne_zero not_isSquare_neg_d25519
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at hden
  change 1 + (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y ≠ 0 ∧
    1 - (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y ≠ 0 at hden
  rwa [untwisted_d_prod] at hden

/-- The neutral point `(0, 1)` on `edwards25519`. -/
private def edZero : Ed25519Point := ⟨0, 1, by simp [Equation]⟩

/-- Point negation `(x, y) ↦ (-x, y)` on `edwards25519`. -/
private def edNeg (P : Ed25519Point) : Ed25519Point :=
  ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩

/-- Complete unified twisted Edwards addition law on `Ed25519Point`
([JosefssonLiusvaara2017], Section 3). -/
private def edAdd (P Q : Ed25519Point) : Ed25519Point where
  x := (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y)
  eq := by
    have hsum := (untwistedEdwards25519.add not_isSquare_neg_d25519
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).eq
    rw [EdwardsCurve.Equation, untwisted_add_x, untwisted_add_y] at hsum
    simp only [Equation, untwistedEdwards25519] at hsum ⊢
    set X := (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)
    set Y := (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y)
    linear_combination hsum - (X ^ 2 + d25519 * X ^ 2 * Y ^ 2) * sqrtMinusOne_sq

private lemma edAdd_zero_left (P : Ed25519Point) : edAdd edZero P = P := by
  ext <;> simp [edAdd, edZero]

private lemma edAdd_zero_right (P : Ed25519Point) : edAdd P edZero = P := by
  ext <;> simp [edAdd, edZero]

private lemma edAdd_comm (P Q : Ed25519Point) : edAdd P Q = edAdd Q P := by
  ext <;> simp [edAdd] <;> ring

private lemma edAdd_neg_left (P : Ed25519Point) : edAdd (edNeg P) P = edZero := by
  have hden := (denom_ne_zero (edNeg P) P).2
  have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [edNeg] at hden
  ext
  · simp only [edAdd, edNeg, edZero]
    ring
  · simp only [edAdd, edNeg, edZero]
    rw [div_eq_one_iff_eq hden]
    linear_combination heq

/-- The unique order-2 point `(0, -1)` on `edwards25519`. -/
@[expose] def order2Point : Ed25519Point := ⟨0, -1, by simp [Equation]⟩

private lemma edAdd_order2Point (P : Ed25519Point) :
    edAdd order2Point P = ⟨-P.x, -P.y, by simpa [Equation] using P.eq⟩ := by
  ext <;> simp [edAdd, order2Point]

private lemma edAdd_order2Point_assoc (P Q : Ed25519Point) :
    edAdd P (edAdd order2Point Q) = edAdd order2Point (edAdd P Q) := by
  rw [edAdd_order2Point, edAdd_order2Point]
  ext <;> simp only [edAdd] <;> ring

/-! ### Birational isomorphism with `curve25519` and `AddCommGroup Ed25519Point` -/

private lemma edCurve_birational (P : Ed25519Point) :
    birationalC ^ 2 * (1 - P.y ^ 2) * (1 + P.x ^ 2) = 4 * P.x ^ 2 * P.y ^ 2 := by
  have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  linear_combination -birationalC ^ 2 * heq - P.x ^ 2 * P.y ^ 2 * birationalC_sq_mul_one_add_d

private lemma weierstrass_u_ne_neg_one {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u ≠ -1 := by
  intro hu
  rw [toWeierstrass_equation_iff, hu] at h
  exact not_isSquare_montgomeryA_sub_two ⟨v, by linear_combination -h⟩

private lemma weierstrass_v_ne_zero_of_u_ne_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) (hu : u ≠ 0) : v ≠ 0 := by
  intro hv
  rw [toWeierstrass_equation_iff, hv] at h
  have hquad : u ^ 2 + (montgomeryA : Fp25519) * u + 1 = 0 :=
    mul_left_cancel₀ hu (by linear_combination -h)
  exact not_isSquare_montgomeryA_sq_sub_four ⟨2 * u + (montgomeryA : Fp25519), by
    linear_combination -4 * hquad⟩

private lemma weierstrass_u_eq_zero_iff_v_eq_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u = 0 ↔ v = 0 := by
  constructor
  · intro hu
    rw [toWeierstrass_equation_iff, hu] at h
    exact sq_eq_zero_iff.mp (by linear_combination h)
  · intro hv
    by_contra hu
    exact weierstrass_v_ne_zero_of_u_ne_zero h hu hv

private def weierstrassOrder2 : curve25519.toWeierstrass.toAffine.Point :=
  .some 0 0 (Affine.equation_iff_nonsingular.mp
    ((toWeierstrass_equation_iff 0 0).mpr (by ring)))

/-- Any point on `edwards25519` with `y² = 1` satisfies `x = 0`. -/
theorem x_eq_zero_of_y_sq_eq_one {P : Ed25519Point} (hy : P.y ^ 2 = 1) : P.x = 0 := by
  have heq := P.eq
  simp only [Equation, hy, mul_one] at heq
  exact sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linear_combination -heq : (1 + d25519) * P.x ^ 2 = 0)).resolve_left
      one_add_d25519_ne_zero)

private lemma ed_x_eq_zero_iff (P : Ed25519Point) : P.x = 0 ↔ P.y = 1 ∨ P.y = -1 := by
  constructor
  · intro hx
    have heq := P.eq
    simp only [Equation, hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    exact sq_eq_one_iff.mp heq
  · rintro (hy | hy)
    · exact x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow])
    · exact x_eq_zero_of_y_sq_eq_one (by rw [hy, neg_sq, one_pow])

private lemma toWeierstrass_equation_of_ne {P : Ed25519Point} (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    curve25519.toWeierstrass.toAffine.Equation ((1 + P.y) / (1 - P.y))
      (birationalC * ((1 + P.y) / (1 - P.y)) / P.x) := by
  rw [toWeierstrass_equation_iff]
  have h1my : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  field_simp [h1my, hx]
  linear_combination (1 + P.y) * edCurve_birational P -
    (1 + P.y) ^ 2 * (1 - P.y) * P.x ^ 2 * birationalC_sq

/-- Forward birational map `Ed25519Point → curve25519.toWeierstrass.toAffine.Point`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def toWeierstrass (P : Ed25519Point) : curve25519.toWeierstrass.toAffine.Point :=
  if hy : P.y = 1 then
    0
  else if hx : P.x = 0 then
    .some 0 0 (Affine.equation_iff_nonsingular.mp
      ((toWeierstrass_equation_iff 0 0).mpr (by ring)))
  else
    let u := (1 + P.y) / (1 - P.y)
    let v := birationalC * u / P.x
    Affine.Point.some u v (Affine.equation_iff_nonsingular.mp (by
      exact toWeierstrass_equation_of_ne hy hx))

/-- Inverse birational map `curve25519.toWeierstrass.toAffine.Point → Ed25519Point`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def ofWeierstrass : curve25519.toWeierstrass.toAffine.Point → Ed25519Point
  | 0 => ⟨0, 1, by simp [Equation]⟩
  | .some u v hns =>
    if hu : u = 0 then
      order2Point
    else
      let x := birationalC * u / v
      let y := (u - 1) / (u + 1)
      ⟨x, y, by
        have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
          (toWeierstrass_equation_iff u v).mp hns.1
        have hu1 : u + 1 ≠ 0 := fun h =>
          weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
        have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
        have hAd : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
          eq_div_of_mul_eq montgomeryA_add_two_ne_zero d25519_mul_add_two
        change -x ^ 2 + y ^ 2 = 1 + d25519 * x ^ 2 * y ^ 2
        dsimp only [x, y]
        rw [hAd]
        field_simp [hu1, hv, montgomeryA_add_two_ne_zero]
        rw [birationalC_sq, heq]
        ring⟩

private lemma ed_one_sub_add_y_ne {P : Ed25519Point} (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    1 - P.y ≠ 0 ∧ 1 + P.y ≠ 0 :=
  ⟨sub_ne_zero.mpr hy.symm,
    fun h => hx ((ed_x_eq_zero_iff P).mpr (Or.inr (eq_neg_of_add_eq_zero_right h)))⟩

private lemma ofWeierstrass_toWeierstrass (P : Ed25519Point) :
    ofWeierstrass (toWeierstrass P) = P := by
  unfold toWeierstrass
  split_ifs with hy hx
  · ext
    · exact ((ed_x_eq_zero_iff P).mpr (Or.inl hy)).symm
    · exact hy.symm
  · have hy' : P.y = -1 := ((ed_x_eq_zero_iff P).mp hx).resolve_left hy
    ext
    · exact hx.symm
    · exact hy'.symm
  · obtain ⟨h1my, h1py⟩ := ed_one_sub_add_y_ne hy hx
    have hu : (1 + P.y) / (1 - P.y) ≠ 0 := div_ne_zero h1py h1my
    simp only [ofWeierstrass, hu, ↓reduceDIte]
    ext
    · field_simp [h1my, h1py, hx, birationalC_ne_zero]
    · field_simp [h1my]
      rw [show 1 + P.y + (1 - P.y) = 2 by ring, div_eq_iff two_ne_zero_fp25519]
      ring

private lemma toWeierstrass_ofWeierstrass (W : curve25519.toWeierstrass.toAffine.Point) :
    toWeierstrass (ofWeierstrass W) = W := by
  cases W with
  | zero =>
    change toWeierstrass edZero = 0
    simp [toWeierstrass, edZero]
  | some u v hns =>
    simp only [ofWeierstrass]
    split_ifs with hu
    · have hv : v = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero hns.1).mp hu
      have h1 : (-1 : Fp25519) ≠ 1 := fun h => two_ne_zero_fp25519 (by linear_combination -h)
      simp only [toWeierstrass, order2Point, h1, ↓reduceDIte]
      subst hu hv
      rfl
    · have hu1 : u + 1 ≠ 0 := fun h =>
        weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
      have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
      have hy1 : (u - 1) / (u + 1) ≠ 1 := fun h =>
        two_ne_zero_fp25519 (by linear_combination -(div_eq_one_iff_eq hu1).mp h)
      have hx0 : birationalC * u / v ≠ 0 := div_ne_zero (mul_ne_zero birationalC_ne_zero hu) hv
      simp only [toWeierstrass, hy1, hx0, ↓reduceDIte, Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · field_simp [hu1]
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff two_ne_zero_fp25519]
        ring
      · field_simp [hu1, hv, hu, birationalC_ne_zero]
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff two_ne_zero_fp25519]
        ring

private lemma toWeierstrass_neg (P : Ed25519Point) :
    toWeierstrass (edNeg P) = -toWeierstrass P := by
  by_cases hy : P.y = 1
  · simp only [toWeierstrass, edNeg, hy, ↓reduceDIte, neg_zero]
  · by_cases hx : P.x = 0
    · simp only [toWeierstrass, edNeg, hy, hx, neg_zero, ↓reduceDIte, Affine.Point.neg_some,
        toWeierstrass_negY]
    · have hnx : -P.x ≠ 0 := neg_ne_zero.mpr hx
      simp only [toWeierstrass, edNeg, hy, hx, hnx, ↓reduceDIte, Affine.Point.neg_some,
        toWeierstrass_negY, div_neg]

private lemma toWeierstrass_zero : toWeierstrass edZero = 0 := by simp [toWeierstrass, edZero]

private lemma toWeierstrass_order2Point : toWeierstrass order2Point = weierstrassOrder2 := by
  have h1 : (-1 : Fp25519) ≠ 1 := fun h => two_ne_zero_fp25519 (by linear_combination -h)
  simp only [toWeierstrass, order2Point, h1, ↓reduceDIte, weierstrassOrder2]

private lemma toWeierstrass_add_order2 (P : Ed25519Point) :
    toWeierstrass (edAdd order2Point P) = weierstrassOrder2 + toWeierstrass P := by
  by_cases hy : P.y = 1
  · have hP : P = edZero := Ed25519Point.ext ((ed_x_eq_zero_iff P).mpr (Or.inl hy)) hy
    subst hP
    rw [edAdd_zero_right]
    change toWeierstrass order2Point = weierstrassOrder2 + 0
    rw [add_zero, toWeierstrass_order2Point]
  · by_cases hx : P.x = 0
    · have hP : P = order2Point :=
        Ed25519Point.ext hx (((ed_x_eq_zero_iff P).mp hx).resolve_left hy)
      subst hP
      have hadd0 : weierstrassOrder2 + weierstrassOrder2 = 0 :=
        Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY]; ring)
      rw [toWeierstrass_order2Point, hadd0, edAdd_order2Point]
      simp [toWeierstrass, order2Point]
    · obtain ⟨h1my, h1py⟩ := ed_one_sub_add_y_ne hy hx
      have hu : (1 + P.y) / (1 - P.y) ≠ 0 := div_ne_zero h1py h1my
      have hny1 : -P.y ≠ 1 := fun h => h1py (by linear_combination -h)
      have hnx : -P.x ≠ 0 := neg_ne_zero.mpr hx
      simp only [edAdd_order2Point, toWeierstrass, hy, hx, hny1, hnx, ↓reduceDIte,
        weierstrassOrder2]
      rw [Affine.Point.add_some (fun ⟨h, _⟩ => hu h.symm)]
      have hslope : curve25519.toWeierstrass.toAffine.slope 0 ((1 + P.y) / (1 - P.y)) 0
          (birationalC * ((1 + P.y) / (1 - P.y)) / P.x) = birationalC / P.x := by
        rw [toWeierstrass_slope_of_ne hu.symm, sub_zero, sub_zero]
        field_simp [hu, hx]
      have haddX : curve25519.toWeierstrass.toAffine.addX 0 ((1 + P.y) / (1 - P.y))
          (birationalC / P.x) = (1 - P.y) / (1 + P.y) := by
        rw [toWeierstrass_addX]
        field_simp [h1my, h1py, hx]
        linear_combination edCurve_birational P - (1 + P.y) * (1 - P.y) * P.x ^ 2 * birationalC_sq
      simp only [Affine.Point.some.injEq, hslope, haddX]
      refine ⟨by ring, ?_⟩
      rw [toWeierstrass_addY, haddX]
      field_simp [h1my, h1py, hx]
      ring

private lemma toWeierstrass_double {P : Ed25519Point} (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    toWeierstrass (edAdd P P) = toWeierstrass P + toWeierstrass P := by
  obtain ⟨h1my, h1py⟩ := ed_one_sub_add_y_ne hy hx
  have h1my2 : 1 - P.y ^ 2 ≠ 0 := fun h =>
    hx (x_eq_zero_of_y_sq_eq_one (by linear_combination -h))
  have hden := denom_ne_zero P P
  have heqP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  have hd1 : 1 + d25519 * P.x * P.x * P.y * P.y = P.y ^ 2 - P.x ^ 2 := by linear_combination -heqP
  have hd2 : 1 - d25519 * P.x * P.x * P.y * P.y = 2 - P.y ^ 2 + P.x ^ 2 := by
    linear_combination heqP
  set u := (1 + P.y) / (1 - P.y)
  set v := birationalC * u / P.x
  have hv : v ≠ 0 := div_ne_zero (mul_ne_zero birationalC_ne_zero (div_ne_zero h1py h1my)) hx
  have hne : v ≠ curve25519.toWeierstrass.toAffine.negY u v := by
    rw [toWeierstrass_negY]
    exact fun h => mul_ne_zero two_ne_zero_fp25519 hv (by linear_combination h)
  have hns : curve25519.toWeierstrass.toAffine.Equation u v := toWeierstrass_equation_of_ne hy hx
  by_cases hy0 : P.y = 0
  · have hP2 : edAdd P P = order2Point := by
      ext
      · simp [edAdd, order2Point, hy0]
      · simp only [edAdd, order2Point, hy0, mul_zero, zero_add, sub_zero, div_one]
        rw [hy0] at heqP
        linear_combination -heqP
    rw [hP2, toWeierstrass_order2Point]
    simp only [toWeierstrass, hy, hx, ↓reduceDIte, weierstrassOrder2]
    rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h), Affine.Point.some.injEq]
    have hu3_0 : curve25519.toWeierstrass.toAffine.addX u u
        (curve25519.toWeierstrass.toAffine.slope u u v v) = 0 := by
      rw [toWeierstrass_addX_double hns hv]
      simp [u, hy0]
    have hns3 := (Affine.nonsingular_add (h₁ := Affine.equation_iff_nonsingular.mp hns)
      (h₂ := Affine.equation_iff_nonsingular.mp hns) (fun ⟨_, h⟩ => hne h)).1
    exact ⟨hu3_0.symm, ((weierstrass_u_eq_zero_iff_v_eq_zero hns3).mp hu3_0).symm⟩
  · have hx3_ne : (edAdd P P).x ≠ 0 := by
      simp only [edAdd, show P.x * P.y + P.x * P.y = 2 * P.x * P.y by ring]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero_fp25519 hx) hy0) hden.1
    have hy3_ne : (edAdd P P).y ≠ 1 := fun h => by
      have h1 : P.y * P.y + P.x * P.x = 2 - P.y ^ 2 + P.x ^ 2 :=
        hd2 ▸ (div_eq_one_iff_eq hden.2).mp h
      exact mul_ne_zero two_ne_zero_fp25519 h1my2 (by linear_combination -h1)
    have hu3_eq : (1 + (edAdd P P).y) / (1 - (edAdd P P).y) = (1 + P.x ^ 2) / (1 - P.y ^ 2) := by
      have hden2 : 2 - P.y ^ 2 + P.x ^ 2 ≠ 0 := hd2 ▸ hden.2
      rw [div_eq_div_iff (sub_ne_zero.mpr hy3_ne.symm) h1my2]
      simp only [edAdd, hd2]
      field_simp [hden2]
      ring
    simp only [toWeierstrass, hy, hx, hy3_ne, hx3_ne, ↓reduceDIte]
    rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h), Affine.Point.some.injEq]
    have hX : (1 + (edAdd P P).y) / (1 - (edAdd P P).y) =
        curve25519.toWeierstrass.toAffine.addX u u
          (curve25519.toWeierstrass.toAffine.slope u u v v) := by
      rw [hu3_eq, toWeierstrass_addX_double hns hv]
      dsimp only [u, v]
      field_simp [h1my, h1py, h1my2, hx, birationalC_ne_zero, four_ne_zero_fp25519]
      linear_combination 4 * (1 - P.y ^ 2) * edCurve_birational P
    refine ⟨hX, ?_⟩
    rw [toWeierstrass_addY, ← hX, hu3_eq, toWeierstrass_slope_double hv]
    have hden1 : P.y ^ 2 - P.x ^ 2 ≠ 0 := hd1 ▸ hden.1
    have hA : (montgomeryA : Fp25519) = -birationalC ^ 2 - 2 := by linear_combination birationalC_sq
    simp only [edAdd, hd1, hA, show P.x * P.y + P.x * P.y = 2 * P.x * P.y by ring]
    have hD1 : 2 * v = 2 * birationalC * (1 + P.y) / (P.x * (1 - P.y)) := by
      dsimp only [u, v]
      field_simp [h1my, hx]
    rw [hD1]
    field_simp [h1my, h1py, h1my2, hx, hy0, birationalC_ne_zero, two_ne_zero_fp25519, hden1]
    linear_combination (1 - P.y) *
      (2 * P.y + 5 * P.y ^ 2 + 2 * P.y ^ 3 - P.x ^ 2 - 2 * P.x ^ 2 * P.y) * edCurve_birational P

private lemma toWeierstrass_add (P Q : Ed25519Point) :
    toWeierstrass (edAdd P Q) = toWeierstrass P + toWeierstrass Q := by
  rcases eq_or_ne P.x 0 with hPx | hPx
  · rcases (ed_x_eq_zero_iff P).mp hPx with hPy | hPy
    · rw [(Ed25519Point.ext hPx hPy : P = edZero), edAdd_zero_left, toWeierstrass_zero, zero_add]
    · rw [(Ed25519Point.ext hPx hPy : P = order2Point), toWeierstrass_order2Point,
        toWeierstrass_add_order2]
  rcases eq_or_ne Q.x 0 with hQx | hQx
  · rcases (ed_x_eq_zero_iff Q).mp hQx with hQy | hQy
    · rw [(Ed25519Point.ext hQx hQy : Q = edZero), edAdd_zero_right, toWeierstrass_zero, add_zero]
    · rw [(Ed25519Point.ext hQx hQy : Q = order2Point), edAdd_comm, toWeierstrass_order2Point,
        add_comm, toWeierstrass_add_order2]
  have hPy : P.y ≠ 1 := fun h => hPx ((ed_x_eq_zero_iff P).mpr (Or.inl h))
  have hQy : Q.y ≠ 1 := fun h => hQx ((ed_x_eq_zero_iff Q).mpr (Or.inl h))
  have hPeq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  have hQeq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
  by_cases hy2 : Q.y ^ 2 = P.y ^ 2
  · have hx2 : Q.x ^ 2 = P.x ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -hQeq + hPeq + (1 - d25519 * Q.x ^ 2) * hy2 :
        (d25519 * P.y ^ 2 + 1) * (Q.x ^ 2 - P.x ^ 2) = 0)).resolve_left
      (d25519_mul_sq_add_one_ne_zero P.y))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx | hx
    · rw [(Ed25519Point.ext hx hy : Q = P)]
      exact toWeierstrass_double hPy hPx
    · rw [(Ed25519Point.ext hx hy : Q = edNeg P), edAdd_comm, edAdd_neg_left, toWeierstrass_neg,
        add_neg_cancel, toWeierstrass_zero]
    · rw [(by ext <;> simp [edAdd_order2Point, edNeg, hx, hy] : Q = edAdd order2Point (edNeg P)),
        edAdd_order2Point_assoc, edAdd_comm P (edNeg P), edAdd_neg_left, edAdd_zero_right,
        toWeierstrass_add_order2, toWeierstrass_neg, toWeierstrass_order2Point]
      abel
    · rw [(by ext <;> simp [edAdd_order2Point, hx, hy] : Q = edAdd order2Point P),
        edAdd_order2Point_assoc, toWeierstrass_add_order2, toWeierstrass_add_order2,
        toWeierstrass_double hPy hPx]
      abel
  · have h1my1 : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hPy)
    have h1my2 : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hQy)
    have hy_ne : Q.y - P.y ≠ 0 := fun h => hy2 (by rw [sub_eq_zero.mp h])
    have hxy_sq_ne : P.x ^ 2 * Q.y ^ 2 ≠ Q.x ^ 2 * P.y ^ 2 := fun hsq =>
      hy2 (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination P.y ^ 2 * (Q.x ^ 2 * hPeq - P.x ^ 2 * hQeq) - (1 - P.y ^ 2) * hsq :
          P.x ^ 2 * (P.y ^ 2 - Q.y ^ 2) * (1 - d25519 * (Q.x * P.y) ^ 2) = 0)).resolve_right
        (one_sub_d25519_mul_sq_ne_zero (Q.x * P.y)))).resolve_left (pow_ne_zero 2 hPx))).symm
    have hxy_sub_ne : P.x * Q.y - Q.x * P.y ≠ 0 := fun h =>
      hxy_sq_ne (by linear_combination (P.x * Q.y + Q.x * P.y) * h)
    have hxy_add_ne : P.x * Q.y + Q.x * P.y ≠ 0 := fun h =>
      hxy_sq_ne (by linear_combination (P.x * Q.y - Q.x * P.y) * h)
    have hx_add_ne : P.x + Q.x ≠ 0 := fun h => hy2 (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hQeq - hPeq + (1 + d25519 * Q.y ^ 2) * (Q.x - P.x) * h :
        (1 - d25519 * P.x ^ 2) * (Q.y ^ 2 - P.y ^ 2) = 0)).resolve_left
      (one_sub_d25519_mul_sq_ne_zero P.x)))
    have hden := denom_ne_zero P Q
    have hy3_eq : (edAdd P Q).y = (P.x * P.y - Q.x * Q.y) / (P.x * Q.y - Q.x * P.y) := by
      rw [edAdd, div_eq_div_iff hden.2 hxy_sub_ne]
      linear_combination P.x * P.y * hQeq - Q.x * Q.y * hPeq
    have hy3_ne : (edAdd P Q).y ≠ 1 := fun h =>
      mul_ne_zero hx_add_ne hy_ne
        (by linear_combination -((div_eq_one_iff_eq hxy_sub_ne).mp (hy3_eq ▸ h)))
    have hx3_ne : (edAdd P Q).x ≠ 0 := div_ne_zero hxy_add_ne hden.1
    have hu3_eq : (1 + (edAdd P Q).y) / (1 - (edAdd P Q).y) =
        ((P.x - Q.x) * (P.y + Q.y)) / ((P.x + Q.x) * (Q.y - P.y)) := by
      rw [hy3_eq, one_add_div hxy_sub_ne, one_sub_div hxy_sub_ne,
        div_div_div_cancel_right₀ hxy_sub_ne]
      congr 1 <;> ring
    set u₁ := (1 + P.y) / (1 - P.y)
    set u₂ := (1 + Q.y) / (1 - Q.y)
    set v₁ := birationalC * u₁ / P.x
    set v₂ := birationalC * u₂ / Q.x
    have hdiff_u : u₂ - u₁ = 2 * (Q.y - P.y) / ((1 - P.y) * (1 - Q.y)) := by
      dsimp only [u₁, u₂]
      field_simp [h1my1, h1my2]
      ring
    have hu12 : u₁ ≠ u₂ := fun h =>
      (div_eq_zero_iff.mp (hdiff_u ▸ sub_eq_zero.mpr h.symm)).elim
        (mul_ne_zero two_ne_zero_fp25519 hy_ne) (mul_ne_zero h1my1 h1my2)
    simp only [toWeierstrass, hPy, hPx, hQy, hQx, hy3_ne, hx3_ne, ↓reduceDIte]
    rw [Affine.Point.add_some (fun ⟨h, _⟩ => hu12 h), Affine.Point.some.injEq]
    have hX : (1 + (edAdd P Q).y) / (1 - (edAdd P Q).y) =
        curve25519.toWeierstrass.toAffine.addX u₁ u₂
          (curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂) := by
      rw [hu3_eq, toWeierstrass_addX, toWeierstrass_slope_of_ne hu12, hdiff_u,
        (by linear_combination birationalC_sq : (montgomeryA : Fp25519) = -birationalC ^ 2 - 2)]
      dsimp only [u₁, u₂, v₁, v₂]
      field_simp [h1my1, h1my2, hPx, hQx, hx_add_ne, hy_ne, two_ne_zero_fp25519]
      linear_combination
        Q.x ^ 2 * (1 - Q.y) ^ 2 * (P.x * (1 - 3 * P.y + 3 * Q.y - P.y * Q.y) -
          Q.x * (1 + P.y) * (1 - Q.y)) * edCurve_birational P +
        P.x ^ 2 * (1 - P.y) ^ 2 * (Q.x * (1 - 3 * Q.y + 3 * P.y - P.y * Q.y) -
          P.x * (1 + Q.y) * (1 - P.y)) * edCurve_birational Q
    refine ⟨hX, ?_⟩
    rw [toWeierstrass_addY, ← hX, hu3_eq, toWeierstrass_slope_of_ne hu12, hdiff_u]
    dsimp only [edAdd, u₁, u₂, v₁, v₂]
    field_simp [h1my1, h1my2, hPx, hQx, hx_add_ne, hy_ne, hxy_add_ne, hden.1, two_ne_zero_fp25519]
    linear_combination 2 * birationalC * (1 - P.y) * (P.x - Q.x) * P.y * Q.y *
      (Q.x ^ 2 * hPeq - P.x ^ 2 * hQeq)

private lemma edAdd_assoc (P Q R : Ed25519Point) :
    edAdd (edAdd P Q) R = edAdd P (edAdd Q R) := by
  have h : toWeierstrass (edAdd (edAdd P Q) R) = toWeierstrass (edAdd P (edAdd Q R)) := by
    simp only [toWeierstrass_add, add_assoc]
  simpa only [ofWeierstrass_toWeierstrass] using congrArg ofWeierstrass h

/-- Complete `AddCommGroup` structure on `Ed25519Point` using the unified twisted Edwards
addition law (`0 = (0, 1)`, `-P = (-P.x, P.y)`). -/
instance instAddCommGroupEd25519Point : AddCommGroup Ed25519Point where
  zero := ⟨0, 1, by simp [Equation]⟩
  neg P := ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩
  add P Q :=
    ⟨(P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y),
      (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y), by exact (edAdd P Q).eq⟩
  add_assoc := by exact edAdd_assoc
  zero_add := by exact edAdd_zero_left
  add_zero := by exact edAdd_zero_right
  neg_add_cancel := by exact edAdd_neg_left
  add_comm := by exact edAdd_comm
  nsmul := @nsmulRec _ ⟨⟨0, 1, by simp [Equation]⟩⟩
    ⟨fun P Q => ⟨(P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y),
      (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y), by exact (edAdd P Q).eq⟩⟩
  zsmul := @zsmulRec _ ⟨⟨0, 1, by simp [Equation]⟩⟩
    ⟨fun P Q => ⟨(P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y),
      (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y), by exact (edAdd P Q).eq⟩⟩
    ⟨fun P => ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩⟩
    (@nsmulRec _ ⟨⟨0, 1, by simp [Equation]⟩⟩
      ⟨fun P Q => ⟨(P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y),
        (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y), by exact (edAdd P Q).eq⟩⟩)

/-- `toUntwistedEquiv` preserves addition. -/
theorem toUntwistedEquiv_add (P Q : Ed25519Point) :
    toUntwistedEquiv (P + Q) =
      untwistedEdwards25519.add not_isSquare_neg_d25519
        (toUntwistedEquiv P) (toUntwistedEquiv Q) := by
  ext
  · exact (untwisted_add_x P Q).symm
  · exact (untwisted_add_y P Q).symm

/-- The `x`-coordinate of `0 : Ed25519Point` is `0`. -/
@[simp, scoped grind =] theorem zero_x : (0 : Ed25519Point).x = 0 := rfl

/-- The `y`-coordinate of `0 : Ed25519Point` is `1`. -/
@[simp, scoped grind =] theorem zero_y : (0 : Ed25519Point).y = 1 := rfl

/-- The `x`-coordinate of `-P` is `-P.x`. -/
@[simp, scoped grind =] theorem neg_x (P : Ed25519Point) : (-P).x = -P.x := rfl

/-- The `y`-coordinate of `-P` is `P.y`. -/
@[simp, scoped grind =] theorem neg_y (P : Ed25519Point) : (-P).y = P.y := rfl

/-- The `x`-coordinate of `P + Q`. -/
@[simp, scoped grind =] theorem add_x (P Q : Ed25519Point) :
    (P + Q).x = (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y) := rfl

/-- The `y`-coordinate of `P + Q`. -/
@[simp, scoped grind =] theorem add_y (P Q : Ed25519Point) :
    (P + Q).y = (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y) := rfl

/-- The RFC 7748 Section 4.1 birational group isomorphism
`Ed25519Point ≃+ curve25519.toWeierstrass.toAffine.Point`. -/
@[expose] def toWeierstrassAddEquiv :
    Ed25519Point ≃+ curve25519.toWeierstrass.toAffine.Point where
  toFun := toWeierstrass
  invFun := ofWeierstrass
  left_inv := by exact ofWeierstrass_toWeierstrass
  right_inv := by exact toWeierstrass_ofWeierstrass
  map_add' := by exact toWeierstrass_add

/-- `Ed25519Point` is finite. -/
instance instFiniteEd25519Point : Finite Ed25519Point :=
  Finite.of_equiv _ toWeierstrassAddEquiv.toEquiv.symm

/-! ### RFC 8032 Section 5.1.4 extended homogeneous coordinates -/

/-- Extended homogeneous coordinates `(X, Y, Z, T)` modulo `p25519` representing `(X/Z, Y/Z)` with
`T/Z = (X/Z)*(Y/Z)` ([JosefssonLiusvaara2017], Section 5.1.4). -/
structure ExtPoint where
  /-- Projective `X` coordinate modulo `p25519`. -/
  X : ℕ
  /-- Projective `Y` coordinate modulo `p25519`. -/
  Y : ℕ
  /-- Projective `Z` coordinate modulo `p25519`. -/
  Z : ℕ
  /-- Auxiliary product coordinate `T` modulo `p25519`. -/
  T : ℕ
  deriving DecidableEq, Repr

/-- Neutral element `(0, 1, 1, 0)` in extended homogeneous coordinates. -/
@[expose] def extZero : ExtPoint := ⟨0, 1, 1, 0⟩

/-- Lift an affine `Ed25519Point` into extended coordinates `(x, y, 1, x * y)`. -/
@[expose] def extOfAffine (P : Ed25519Point) : ExtPoint :=
  ⟨P.x.val, P.y.val, 1, fpMul P.x.val P.y.val⟩

/-- Complete extended-coordinate point addition ([JosefssonLiusvaara2017], Section 5.1.4). -/
@[expose] def extAdd (P Q : ExtPoint) : ExtPoint :=
  let A := fpMul (fpSub P.Y P.X) (fpSub Q.Y Q.X)
  let B := fpMul (fpAdd P.Y P.X) (fpAdd Q.Y Q.X)
  let C := fpMul (fpMul (fpMul P.T 2) d25519Nat) Q.T
  let D := fpMul (fpMul P.Z 2) Q.Z
  let E := fpSub B A
  let F := fpSub D C
  let G := fpAdd D C
  let H := fpAdd B A
  ⟨fpMul E F, fpMul G H, fpMul F G, fpMul E H⟩

/-- Multiply an extended point by the cofactor `8` via three doublings. -/
@[expose] def extMul8 (P : ExtPoint) : ExtPoint :=
  let P2 := extAdd P P
  let P4 := extAdd P2 P2
  extAdd P4 P4

/-- Binary double-and-add loop in extended coordinates with explicit step bound `fuel`. -/
@[expose] def extScalarMulLoop : ℕ → ℕ → ExtPoint → ExtPoint → ExtPoint
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then extAdd acc cur else acc
      extScalarMulLoop fuel (k / 2) acc' (extAdd cur cur)

/-- Executable scalar multiplication `[k] P` in extended coordinates for `k < 2 ^ bits`. -/
@[expose] def extScalarMulBits (bits k : ℕ) (P : ExtPoint) : ExtPoint :=
  extScalarMulLoop bits k extZero P

/-- Projective equality check on extended coordinates ([JosefssonLiusvaara2017], Section 6). -/
@[expose] def extEq (P Q : ExtPoint) : Bool :=
  fpMul P.X Q.Z == fpMul Q.X P.Z && fpMul P.Y Q.Z == fpMul Q.Y P.Z

/-- Soundness predicate: extended point `E` represents affine point `P : Ed25519Point`. -/
@[expose] def ExtPoint.Represents (E : ExtPoint) (P : Ed25519Point) : Prop :=
  (E.Z : Fp25519) ≠ 0 ∧
    (E.X : Fp25519) = P.x * (E.Z : Fp25519) ∧
    (E.Y : Fp25519) = P.y * (E.Z : Fp25519) ∧
    (E.T : Fp25519) = P.x * P.y * (E.Z : Fp25519)

/-- `extZero` represents `0 : Ed25519Point`. -/
theorem extZero_represents : extZero.Represents 0 := by
  simp [ExtPoint.Represents, extZero]

/-- `extOfAffine P` represents `P`. -/
theorem extOfAffine_represents (P : Ed25519Point) : (extOfAffine P).Represents P := by
  simp [ExtPoint.Represents, extOfAffine]

/-- `extAdd` preserves `ExtPoint.Represents` for all points on `edwards25519`. -/
theorem extAdd_represents {E₁ E₂ : ExtPoint} {P Q : Ed25519Point}
    (h₁ : E₁.Represents P) (h₂ : E₂.Represents Q) :
    (extAdd E₁ E₂).Represents (P + Q) := by
  rcases h₁ with ⟨hZ₁, hX₁, hY₁, hT₁⟩
  rcases h₂ with ⟨hZ₂, hX₂, hY₂, hT₂⟩
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hden := denom_ne_zero P Q
  set a : Fp25519 := P.x * Q.y + Q.x * P.y
  set b : Fp25519 := P.y * Q.y + P.x * Q.x
  set c : Fp25519 := d25519 * P.x * Q.x * P.y * Q.y
  set z : Fp25519 := (E₁.Z : Fp25519) * (E₂.Z : Fp25519)
  have hE : (((fpSub (fpMul (fpAdd E₁.Y E₁.X) (fpAdd E₂.Y E₂.X))
      (fpMul (fpSub E₁.Y E₁.X) (fpSub E₂.Y E₂.X)) : ℕ) : Fp25519)) = 2 * a * z := by
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, a, z]
    ring
  have hH : (((fpAdd (fpMul (fpAdd E₁.Y E₁.X) (fpAdd E₂.Y E₂.X))
      (fpMul (fpSub E₁.Y E₁.X) (fpSub E₂.Y E₂.X)) : ℕ) : Fp25519)) = 2 * b * z := by
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, b, z]
    ring
  have hF : (((fpSub (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 - c) * z := by
    simp only [natCast_fpSub, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]
    ring
  have hG : (((fpAdd (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 + c) * z := by
    simp only [natCast_fpAdd, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]
    ring
  have hz_ne : z ≠ 0 := mul_ne_zero hZ₁ hZ₂
  have hF_ne : 2 * (1 - c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.2) hz_ne
  have hG_ne : 2 * (1 + c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.1) hz_ne
  simp only [ExtPoint.Represents, extAdd, natCast_fpMul, hE, hF, hG, hH, add_x, add_y]
  change (2 * (1 - c) * z) * (2 * (1 + c) * z) ≠ 0 ∧
    (2 * a * z) * (2 * (1 - c) * z) = a / (1 + c) * ((2 * (1 - c) * z) * (2 * (1 + c) * z)) ∧
    (2 * (1 + c) * z) * (2 * b * z) = b / (1 - c) * ((2 * (1 - c) * z) * (2 * (1 + c) * z)) ∧
    (2 * a * z) * (2 * b * z) =
      (a / (1 + c)) * (b / (1 - c)) * ((2 * (1 - c) * z) * (2 * (1 + c) * z))
  refine ⟨mul_ne_zero hF_ne hG_ne, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hden.1]
    ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden.2]
    ring
  · rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden.1 hden.2)]
    ring

/-- `extMul8` represents `8 • P`. -/
theorem extMul8_represents {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    (extMul8 E).Represents (8 • P) := by
  have h2 := extAdd_represents h h
  have h4 := extAdd_represents h2 h2
  have h8 := extAdd_represents h4 h4
  have heq : ((P + P) + (P + P)) + ((P + P) + (P + P)) = 8 • P := by
    rw [show (8 : ℕ) = 2 * 2 * 2 by rfl]
    simp only [mul_nsmul, two_nsmul]
  rwa [heq] at h8

private lemma extScalarMulLoop_represents : ∀ (fuel k : ℕ) (acc cur : ExtPoint)
    (A Q : Ed25519Point), k < 2 ^ fuel → acc.Represents A → cur.Represents Q →
    (extScalarMulLoop fuel k acc cur).Represents (A + k • Q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc cur A Q hk hacc _
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [extScalarMulLoop] using hacc
  | succ f ih =>
    intro k acc cur A Q hk hacc hcur
    rw [extScalarMulLoop]
    split_ifs with hk0 hodd
    · subst hk0
      simpa using hacc
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk
        omega
      have hres := ih (k / 2) (extAdd acc cur) (extAdd cur cur) (A + Q) (Q + Q) hkdiv
        (extAdd_represents hacc hcur) (extAdd_represents hcur hcur)
      have hsmul : A + Q + (k / 2) • (Q + Q) = A + k • Q := by
        rw [← two_nsmul, ← mul_nsmul', add_assoc]
        conv_lhs =>
          arg 2
          arg 1
          rw [← one_nsmul Q]
        rw [← add_nsmul, show 1 + k / 2 * 2 = k by omega]
      rwa [hsmul] at hres
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk
        omega
      have hres := ih (k / 2) acc (extAdd cur cur) A (Q + Q) hkdiv hacc
        (extAdd_represents hcur hcur)
      have hsmul : A + (k / 2) • (Q + Q) = A + k • Q := by
        rw [← two_nsmul, ← mul_nsmul', show k / 2 * 2 = k by omega]
      rwa [hsmul] at hres

/-- Soundness of `extScalarMulBits`: whenever `k < 2 ^ bits`, `extScalarMulBits bits k E`
represents `k • P`. -/
theorem extScalarMulBits_represents {bits k : ℕ} {E : ExtPoint} {P : Ed25519Point}
    (hk : k < 2 ^ bits) (hE : E.Represents P) :
    (extScalarMulBits bits k E).Represents (k • P) := by
  simpa [extScalarMulBits] using
    extScalarMulLoop_represents bits k extZero E 0 P hk extZero_represents hE

/-- `extEq` decides equality of the represented `Ed25519Point`s. -/
theorem extEq_iff_eq {E₁ E₂ : ExtPoint} {P Q : Ed25519Point}
    (h₁ : E₁.Represents P) (h₂ : E₂.Represents Q) :
    extEq E₁ E₂ = true ↔ P = Q := by
  rcases h₁ with ⟨hZ₁, hX₁, hY₁, _⟩
  rcases h₂ with ⟨hZ₂, hX₂, hY₂, _⟩
  simp only [extEq, Bool.and_eq_true, beq_iff_eq, fpMul, ← natCast_fp25519_eq_iff,
    Nat.cast_mul, hX₁, hY₁, hX₂, hY₂]
  constructor
  · rintro ⟨hx, hy⟩
    ext
    · exact mul_right_cancel₀ (mul_ne_zero hZ₁ hZ₂) (by linear_combination hx)
    · exact mul_right_cancel₀ (mul_ne_zero hZ₁ hZ₂) (by linear_combination hy)
  · rintro rfl
    exact ⟨by ring, by ring⟩

end Cslib.Crypto.Ed25519
