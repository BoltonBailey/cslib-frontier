/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ristretto255.Group
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ristretto255 canonical codec and `DecodablePrimeOrderGroupFamily` instance

This module builds on `CslibFrontier.Crypto.Primitives.Curves.Ristretto255.Group` to formalize
RFC 9496 [deValenceGriggTankersleyValsorda2023] Section 4.3 canonical encoding (`encode`) and
decoding (`decode`), prove round-trip (`decode_encode`), canonicality (`encode_of_decode_eq_some`),
non-canonical rejection, and polynomial-time computability of the 256-bit group operations, and
instantiate both `Cslib.Crypto.PrimeOrderGroupFamily` (`Cslib.Crypto.ristretto255GroupFamily`) and
`Cslib.Crypto.DecodablePrimeOrderGroupFamily` (`Cslib.Crypto.ristretto255DecodableGroupFamily`).

## Main definitions

* `Cslib.Crypto.Ristretto255.encodeExtNat`, `Cslib.Crypto.Ristretto255.encodePointNat`,
  `Cslib.Crypto.Ristretto255.encodeField`, `Cslib.Crypto.Ristretto255.encode`:
  RFC 9496 Section 4.3.2 canonical encoding.
* `Cslib.Crypto.Ristretto255.DecodeResult`, `Cslib.Crypto.Ristretto255.decodeCore`,
  `Cslib.Crypto.Ristretto255.decodeField`, `Cslib.Crypto.Ristretto255.decode`:
  RFC 9496 Section 4.3.1 canonical decoding.
* `Cslib.Crypto.Ristretto255.encodeBits`, `Cslib.Crypto.Ristretto255.decodeBits`,
  `Cslib.Crypto.Ristretto255.isElemBits`, `Cslib.Crypto.Ristretto255.addBits`,
  `Cslib.Crypto.Ristretto255.smulBits`, `Cslib.Crypto.Ristretto255.encodeAffineIfSubgroup`:
  256-bit encodings, polynomial-time group operations, and affine prime-order subgroup encoder.
* `Cslib.Crypto.ristretto255GroupFamily`, `Cslib.Crypto.ristretto255DecodableGroupFamily`:
  canonical `PrimeOrderGroupFamily` and `DecodablePrimeOrderGroupFamily` instances.

## Main results

* `Cslib.Crypto.Ristretto255.encodePointNat_eq_of_ristrettoRel`: encoding invariance across
  4-torsion cosets.
* `Cslib.Crypto.Ristretto255.decode_encode`, `Cslib.Crypto.Ristretto255.encode_of_decode_eq_some`:
  canonical round-trip laws for 32-byte RFC 9496 serialization.
* `Cslib.Crypto.Ristretto255.computableInPolyTime_sqrtRatioM1Nat`,
  `Cslib.Crypto.Ristretto255.computableInPolyTime_isElemBits`,
  `Cslib.Crypto.Ristretto255.computableInPolyTime_addBits`,
  `Cslib.Crypto.Ristretto255.computableInPolyTime_smulBits`,
  `Cslib.Crypto.Ristretto255.computableInPolyTime_encodeAffineIfSubgroup`: polynomial-time
  computability certificates for `ristretto255`.

## References

* [H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley and F. Valsorda,
  *The ristretto255 and decaf448 Groups*, RFC 9496,
  December 2023][deValenceGriggTankersleyValsorda2023], Section 4.3.
-/

public section

namespace Cslib.Crypto.Ristretto255

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519

/-! ### RFC 9496 Section 4.3.2 canonical encoding -/

/-- RFC 9496 Section 4.3.2 encoding from extended homogeneous coordinates `(X, Y, Z, T)` to a
canonical field element `s ∈ [0, p25519)`. -/
@[expose] def encodeExtNat (E : ExtPoint) : ℕ :=
  let u1 := fpMul (fpAdd E.Z E.Y) (fpSub E.Z E.Y)
  let u2 := fpMul E.X E.Y
  let invsqrt := (sqrtRatioM1Nat 1 (fpMul u1 (fpSq u2))).2
  let den1 := fpMul invsqrt u1
  let den2 := fpMul invsqrt u2
  let zInv := fpMul (fpMul den1 den2) E.T
  let ix0 := fpMul E.X sqrtMinusOneNat
  let iy0 := fpMul E.Y sqrtMinusOneNat
  let enchanted := fpMul den1 invSqrtAMinusDNat
  let rotate := fpMul E.T zInv % 2 == 1
  let x := if rotate then iy0 else E.X
  let y0 := if rotate then ix0 else E.Y
  let denInv := if rotate then enchanted else den2
  let y := if fpMul x zInv % 2 == 1 then fpSub 0 y0 else y0
  fpAbsNat (fpMul denInv (fpSub E.Z y))

/-- RFC 9496 Section 4.3.2 encoding on an affine `Ed25519Point`. -/
@[expose] def encodePointNat (P : Ed25519Point) : ℕ := encodeExtNat (extOfAffine P)

/-- `encodeExtNat E < p25519`. -/
theorem encodeExtNat_lt (E : ExtPoint) : encodeExtNat E < p25519 := fpAbsNat_lt _

/-- `encodeExtNat E` is always even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem encodeExtNat_mod_two (E : ExtPoint) :
    encodeExtNat E % 2 = 0 := fpAbsNat_mod_two _

private def canonicalRepStep1 (P : Ed25519Point) : Ed25519Point :=
  if isNeg (P.x * P.y) then P + fourTorsionPoint else P

private def canonicalRep (P : Ed25519Point) : Ed25519Point :=
  let P1 := canonicalRepStep1 P
  if isNeg P1.x then P1 + order2Point else P1

/-- `canonicalRep P` is the unique representative `Q` in `P + E[4]` with `isNeg Q.x = false`
and `isNeg (Q.x * Q.y) = false` whenever `P ∉ fourTorsion`. -/
private lemma canonicalRep_spec {P : Ed25519Point} (hP : P ∉ fourTorsion) :
    RistrettoRel P (canonicalRep P) ∧
      isNeg (canonicalRep P).x = false ∧ isNeg ((canonicalRep P).x * (canonicalRep P).y) = false ∧
      ∀ Q' : Ed25519Point, RistrettoRel P Q' →
        isNeg Q'.x = false → isNeg (Q'.x * Q'.y) = false → Q' = canonicalRep P := by
  have hx0 : P.x ≠ 0 := fun h => hP ((mem_fourTorsion_iff P).mpr (Or.inl h))
  have hy0 : P.y ≠ 0 := fun h => hP ((mem_fourTorsion_iff P).mpr (Or.inr h))
  have ht0 : P.x * P.y ≠ 0 := mul_ne_zero hx0 hy0
  set P1 := canonicalRepStep1 P
  have hP1_rel : P1 - P ∈ fourTorsion := by
    dsimp [P1, canonicalRepStep1]
    split_ifs
    · rw [add_sub_cancel_left]
      exact AddSubgroup.mem_zmultiples fourTorsionPoint
    · simp
  have hP1_xy : isNeg (P1.x * P1.y) = false := by
    dsimp [P1, canonicalRepStep1]
    split_ifs with hneg
    · rw [add_fourTorsionPoint, show (sqrtMinusOne * P.y) * (sqrtMinusOne * P.x) = -(P.x * P.y) by
        linear_combination P.x * P.y * sqrtMinusOne_sq, isNeg_neg ht0, hneg]
      rfl
    · simpa using hneg
  have hP1_x0 : P1.x ≠ 0 := by
    dsimp [P1, canonicalRepStep1]
    split_ifs
    · rw [add_fourTorsionPoint]
      exact mul_ne_zero sqrtMinusOne_ne_zero hy0
    · exact hx0
  set Q := canonicalRep P
  have hQ_rel : Q - P ∈ fourTorsion := by
    dsimp [Q, canonicalRep]
    split_ifs
    · have hord : order2Point ∈ fourTorsion := by
        rw [← fourTorsionPoint_add_self, ← two_nsmul]
        exact nsmul_mem (AddSubgroup.mem_zmultiples fourTorsionPoint) 2
      rw [show P1 + order2Point - P = (P1 - P) + order2Point by abel]
      exact add_mem hP1_rel hord
    · exact hP1_rel
  have hQ_x : isNeg Q.x = false := by
    dsimp [Q, canonicalRep]
    split_ifs with hneg
    · rw [add_order2Point, isNeg_neg hP1_x0, hneg]
      rfl
    · simpa using hneg
  have hQ_xy : isNeg (Q.x * Q.y) = false := by
    dsimp [Q, canonicalRep]
    split_ifs
    · rw [add_order2Point]
      simpa using hP1_xy
    · exact hP1_xy
  refine ⟨(ristrettoRel_iff_sub_mem_fourTorsion P Q).mpr hQ_rel, hQ_x, hQ_xy, ?_⟩
  intro Q' hrel' hQ'x hQ'xy
  have hsub : Q' - Q ∈ fourTorsion := by
    rw [show Q' - Q = (Q' - P) - (Q - P) by abel]
    exact sub_mem ((ristrettoRel_iff_sub_mem_fourTorsion P Q').mp hrel') hQ_rel
  have hQnot4 : Q ∉ fourTorsion :=
    not_mem_fourTorsion_of_ristrettoRel hP ((ristrettoRel_iff_sub_mem_fourTorsion P Q).mpr hQ_rel)
  have hQx0 : Q.x ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inl h))
  have hQxy0 : Q.x * Q.y ≠ 0 :=
    mul_ne_zero hQx0 fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inr h))
  rcases mem_fourTorsion_cases hsub with h | h | h | h
  · exact sub_eq_zero.mp h
  · rw [show Q' = Q + order2Point by rw [← h]; abel, add_order2Point, isNeg_neg hQx0, hQ_x] at hQ'x
    exact absurd hQ'x (by decide)
  · rw [show Q' = Q + fourTorsionPoint by rw [← h]; abel, add_fourTorsionPoint,
      show (sqrtMinusOne * Q.y) * (sqrtMinusOne * Q.x) = -(Q.x * Q.y) by
        linear_combination Q.x * Q.y * sqrtMinusOne_sq, isNeg_neg hQxy0, hQ_xy] at hQ'xy
    exact absurd hQ'xy (by decide)
  · have hneg4 : -fourTorsionPoint = fourTorsionPoint + order2Point := by
      refine (eq_neg_of_add_eq_zero_left ?_).symm
      rw [← fourTorsionPoint_add_self, show fourTorsionPoint + (fourTorsionPoint + fourTorsionPoint)
          + fourTorsionPoint = 4 • fourTorsionPoint by
        rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]; abel]
      exact four_smul_fourTorsionPoint
    rw [show Q' = Q + fourTorsionPoint + order2Point by rw [add_assoc, ← hneg4, ← h]; abel,
      add_order2Point, add_fourTorsionPoint,
      show (-(sqrtMinusOne * Q.y)) * (-(sqrtMinusOne * Q.x)) = -(Q.x * Q.y) by
        linear_combination Q.x * Q.y * sqrtMinusOne_sq, isNeg_neg hQxy0, hQ_xy] at hQ'xy
    exact absurd hQ'xy (by decide)

/-- `encodeExtNat E = 0` whenever `E` represents a point in `fourTorsion`. -/
theorem encodeExtNat_eq_zero_of_mem_fourTorsion {E : ExtPoint} {P : Ed25519Point}
    (hE : E.Represents P) (hP4 : P ∈ fourTorsion) : encodeExtNat E = 0 := by
  rcases hE with ⟨_, hX, hY, _⟩
  set u1 := fpMul (fpAdd E.Z E.Y) (fpSub E.Z E.Y)
  set u2 := fpMul E.X E.Y
  set u1u2Sq := fpMul u1 (fpSq u2)
  have hzero : (u1u2Sq : Fp25519) = 0 := by
    have hcast : (u1u2Sq : Fp25519) =
        (E.Z : Fp25519) ^ 6 * ((1 - P.y ^ 2) * (P.x * P.y) ^ 2) := by
      simp only [u1u2Sq, u1, u2, natCast_fpMul, natCast_fpAdd, natCast_fpSub, natCast_fpSq, hX, hY]
      ring
    rw [hcast]
    rcases (mem_fourTorsion_iff P).mp hP4 with h | h <;> simp [h]
  have hsr := sqrtRatioM1Nat_zero_right (u := 1) (v := u1u2Sq) one_ne_zero hzero
  unfold encodeExtNat
  change fpAbsNat (fpMul (if fpMul E.T (fpMul (fpMul (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u1)
      (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u2)) E.T) % 2 == 1 then
    fpMul (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u1) invSqrtAMinusDNat else
    fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u2) _) = 0
  rw [hsr]
  simp only [fpMul, Nat.zero_mul, Nat.zero_mod, ite_self, fpAbsNat,
    show (0 = 1) = False by decide, ↓reduceIte]

/-- Core algebraic characterization of `encodeExtNat` off `fourTorsion`: for
`P ∈ evenSubgroup \ fourTorsion` and the canonical representative `Q ∈ P + E[4]`,
`1 + Q.y ≠ 0` and `(encodeExtNat E : Fp25519) ^ 2 = (1 - Q.y) / (1 + Q.y)`. -/
theorem encodeExtNat_spec {E : ExtPoint} {P Q : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hE : E.Represents P) (hPnot4 : P ∉ fourTorsion)
    (hrel : RistrettoRel P Q) (hQx : isNeg Q.x = false) (hQxy : isNeg (Q.x * Q.y) = false) :
    1 + Q.y ≠ 0 ∧ (encodeExtNat E : Fp25519) ^ 2 = (1 - Q.y) / (1 + Q.y) := by
  rcases hE with ⟨hZ, hX, hY, hT⟩
  set u1 := fpMul (fpAdd E.Z E.Y) (fpSub E.Z E.Y)
  set u2 := fpMul E.X E.Y
  set u1u2Sq := fpMul u1 (fpSq u2)
  have hu1_cast : (u1 : Fp25519) = (E.Z : Fp25519) ^ 2 * (1 - P.y ^ 2) := by
    simp only [u1, natCast_fpMul, natCast_fpAdd, natCast_fpSub, hY]
    ring
  have hu2_cast : (u2 : Fp25519) = (E.Z : Fp25519) ^ 2 * (P.x * P.y) := by
    simp only [u2, natCast_fpMul, hX, hY]
    ring
  have hu1u2_cast : (u1u2Sq : Fp25519) =
      (E.Z : Fp25519) ^ 6 * ((1 - P.y ^ 2) * (P.x * P.y) ^ 2) := by
    simp only [u1u2Sq, natCast_fpMul, natCast_fpSq, hu1_cast, hu2_cast]
    ring
  have hPx0 : P.x ≠ 0 := fun h => hPnot4 ((mem_fourTorsion_iff P).mpr (Or.inl h))
  have hPy0 : P.y ≠ 0 := fun h => hPnot4 ((mem_fourTorsion_iff P).mpr (Or.inr h))
  have h1my2_ne : 1 - P.y ^ 2 ≠ 0 := fun h =>
    hPx0 (x_eq_zero_of_y_sq_eq_one (by linear_combination -h))
  have hu1u2_ne : (u1u2Sq : Fp25519) ≠ 0 := hu1u2_cast ▸
    mul_ne_zero (pow_ne_zero 6 hZ) (mul_ne_zero h1my2_ne (pow_ne_zero 2 (mul_ne_zero hPx0 hPy0)))
  have hu1u2_sq : IsSquare ((1 : Fp25519) / (u1u2Sq : Fp25519)) := by
    rcases isSquare_one_sub_y_sq_of_mem_evenSubgroup hP with ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h => h1my2_ne (by rw [ha, h, mul_zero])
    refine ⟨1 / ((E.Z : Fp25519) ^ 3 * a * (P.x * P.y)), ?_⟩
    rw [hu1u2_cast, ha]
    field_simp [hZ, ha0, hPx0, hPy0]
  have hspec := sqrtRatioM1Nat_spec_nonzero (u := 1) (v := u1u2Sq) one_ne_zero hu1u2_ne
  set invsqrt := (sqrtRatioM1Nat 1 u1u2Sq).2
  have hinv_exp : (E.Z : Fp25519) ^ 6 * ((1 - P.y ^ 2) * (P.x * P.y) ^ 2) *
      (invsqrt : Fp25519) ^ 2 = 1 :=
    hu1u2_cast ▸ (by simpa using hspec.2.1 (hspec.1.mpr (by simpa using hu1u2_sq)))
  set den1 := fpMul invsqrt u1
  set den2 := fpMul invsqrt u2
  set zInv := fpMul (fpMul den1 den2) E.T
  have hzInv_cast : (zInv : Fp25519) = (E.Z : Fp25519)⁻¹ := eq_inv_of_mul_eq_one_left (by
    simp only [zInv, den1, den2, natCast_fpMul, hu1_cast, hu2_cast, hT]
    linear_combination hinv_exp)
  have hrot_eq : (fpMul E.T zInv % 2 == 1) = isNeg (P.x * P.y) := by
    rw [← isNeg_natCast_of_lt (fpMul_lt _ _)]
    simp only [natCast_fpMul, hT, hzInv_cast, mul_inv_cancel_right₀ hZ]
  have hQnot4 : Q ∉ fourTorsion := not_mem_fourTorsion_of_ristrettoRel hPnot4 hrel
  have h1pQy_ne : 1 + Q.y ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inl
    (x_eq_zero_of_y_sq_eq_one (by linear_combination -(1 - Q.y) * h))))
  refine ⟨h1pQy_ne, ?_⟩
  rw [(canonicalRep_spec hPnot4).2.2.2 Q hrel hQx hQxy] at h1pQy_ne ⊢
  set P1 := canonicalRepStep1 P
  set xNat := if (fpMul E.T zInv % 2 == 1) then fpMul E.Y sqrtMinusOneNat else E.X
  set y0Nat := if (fpMul E.T zInv % 2 == 1) then fpMul E.X sqrtMinusOneNat else E.Y
  set denInvNat := if (fpMul E.T zInv % 2 == 1) then fpMul den1 invSqrtAMinusDNat else den2
  have hxNat_cast : (xNat : Fp25519) = P1.x * (E.Z : Fp25519) := by
    simp only [xNat, hrot_eq, P1, canonicalRepStep1]
    split_ifs
    · simp only [add_fourTorsionPoint, natCast_fpMul, hY, sqrtMinusOne]
      ring
    · exact hX
  have hy0Nat_cast : (y0Nat : Fp25519) = P1.y * (E.Z : Fp25519) := by
    simp only [y0Nat, hrot_eq, P1, canonicalRepStep1]
    split_ifs
    · simp only [add_fourTorsionPoint, natCast_fpMul, hX, sqrtMinusOne]
      ring
    · exact hY
  have hnegx_eq : (fpMul xNat zInv % 2 == 1) = isNeg P1.x := by
    rw [← isNeg_natCast_of_lt (fpMul_lt _ _)]
    simp only [natCast_fpMul, hxNat_cast, hzInv_cast, mul_inv_cancel_right₀ hZ]
  set yNat := if (fpMul xNat zInv % 2 == 1) then fpSub 0 y0Nat else y0Nat
  have hyNat_cast : (yNat : Fp25519) = (canonicalRep P).y * (E.Z : Fp25519) := by
    simp only [yNat, hnegx_eq, canonicalRep]
    split_ifs
    · rw [add_order2Point, natCast_fpSub, Nat.cast_zero, zero_sub, hy0Nat_cast, ← neg_mul]
    · exact hy0Nat_cast
  have hQsel_y2 : (canonicalRep P).y ^ 2 = P1.y ^ 2 := by
    simp only [canonicalRep, P1]
    split_ifs <;> simp [add_order2Point]
  have hdenInv_sq :
      (denInvNat : Fp25519) ^ 2 * ((E.Z : Fp25519) ^ 2 * (1 - (canonicalRep P).y ^ 2)) = 1 := by
    rw [hQsel_y2]
    simp only [denInvNat, hrot_eq, P1, canonicalRepStep1]
    split_ifs
    · have hinvD : (invSqrtAMinusDNat : Fp25519) = invSqrtAMinusD := rfl
      rw [add_fourTorsionPoint]
      simp only [den1, natCast_fpMul, mul_pow, hu1_cast, sqrtMinusOne_sq, hinvD]
      linear_combination (invsqrt : Fp25519) ^ 2 * (E.Z : Fp25519) ^ 6 * (1 - P.y ^ 2) *
        invSqrtAMinusD ^ 2 * one_sub_y_sq_mul_one_add_x_sq P +
        invSqrtAMinusD ^ 2 * (-1 - d25519) * hinv_exp + invSqrtAMinusD_sq
    · simp only [den2, natCast_fpMul, mul_pow, hu2_cast]
      linear_combination hinv_exp
  change (fpAbsNat (fpMul denInvNat (fpSub E.Z yNat)) : Fp25519) ^ 2 =
    (1 - (canonicalRep P).y) / (1 + (canonicalRep P).y)
  rw [natCast_fpAbsNat_sq, natCast_fpMul, natCast_fpSub, hyNat_cast, mul_pow, eq_div_iff h1pQy_ne]
  linear_combination (1 - (canonicalRep P).y) * hdenInv_sq

private lemma encodeExtNat_eq_of_sq_eq {E₁ E₂ : ExtPoint}
    (hsq : (encodeExtNat E₁ : Fp25519) ^ 2 = (encodeExtNat E₂ : Fp25519) ^ 2) :
    encodeExtNat E₁ = encodeExtNat E₂ := by
  have hcast := eq_of_sq_eq_of_isNeg_false hsq (isNeg_natCast_fpAbsNat _) (isNeg_natCast_fpAbsNat _)
  have hmod := (natCast_fp25519_eq_iff _ _).mp hcast
  rwa [Nat.mod_eq_of_lt (encodeExtNat_lt E₁), Nat.mod_eq_of_lt (encodeExtNat_lt E₂)] at hmod

/-- `encodeExtNat` agrees with `encodePointNat` on every extended representative of an even point.
-/
theorem encodeExtNat_eq_encodePointNat {E : ExtPoint} {P : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hE : E.Represents P) :
    encodeExtNat E = encodePointNat P := by
  unfold encodePointNat
  by_cases hP4 : P ∈ fourTorsion
  · rw [encodeExtNat_eq_zero_of_mem_fourTorsion hE hP4,
      encodeExtNat_eq_zero_of_mem_fourTorsion (extOfAffine_represents P) hP4]
  · obtain ⟨hrel, hQx, hQxy, _⟩ := canonicalRep_spec hP4
    exact encodeExtNat_eq_of_sq_eq
      ((encodeExtNat_spec hP hE hP4 hrel hQx hQxy).2.trans
        (encodeExtNat_spec hP (extOfAffine_represents P) hP4 hrel hQx hQxy).2.symm)

/-- RFC 9496 encoding is invariant across 4-torsion-equivalent even points. -/
theorem encodePointNat_eq_of_ristrettoRel {P Q : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hQ : Q ∈ evenSubgroup) (hrel : RistrettoRel P Q) :
    encodePointNat P = encodePointNat Q := by
  unfold encodePointNat
  have hsub : Q - P ∈ fourTorsion := (ristrettoRel_iff_sub_mem_fourTorsion P Q).mp hrel
  by_cases hP4 : P ∈ fourTorsion
  · rw [encodeExtNat_eq_zero_of_mem_fourTorsion (extOfAffine_represents P) hP4,
      encodeExtNat_eq_zero_of_mem_fourTorsion (extOfAffine_represents Q)
        (by simpa only [sub_add_cancel] using add_mem hsub hP4)]
  · have hQnot4 : Q ∉ fourTorsion := not_mem_fourTorsion_of_ristrettoRel hP4 hrel
    obtain ⟨hPC, hCx, hCxy, _⟩ := canonicalRep_spec hP4
    have hQC : RistrettoRel Q (canonicalRep P) := (ristrettoRel_iff_sub_mem_fourTorsion _ _).mpr (by
      have h1' := (ristrettoRel_iff_sub_mem_fourTorsion P _).mp hPC
      simpa only [sub_sub_sub_cancel_right] using sub_mem h1' hsub)
    exact encodeExtNat_eq_of_sq_eq
      ((encodeExtNat_spec hP (extOfAffine_represents P) hP4 hPC hCx hCxy).2.trans
        (encodeExtNat_spec hQ (extOfAffine_represents Q) hQnot4 hQC hCx hCxy).2.symm)

/-- Canonical field-element encoding `RistrettoPoint → ℕ` in `[0, p25519)`. -/
@[expose] def encodeField (x : RistrettoPoint) : ℕ :=
  Quotient.liftOn x (fun P => encodePointNat P.val) fun P Q hrel => by
    have hmem : -P + Q ∈ fourTorsionInEven := (QuotientAddGroup.leftRel_apply).mp hrel
    have hrel' : RistrettoRel P.val Q.val :=
      (ristrettoRel_iff_sub_mem_fourTorsion P.val Q.val).mpr (by
        simpa [fourTorsionInEven, AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm]
          using hmem)
    exact encodePointNat_eq_of_ristrettoRel P.property Q.property hrel'

/-- `encodeField (quotientMk P) = encodePointNat P.val`. -/
@[simp, scoped grind =] theorem encodeField_quotientMk (P : evenSubgroup) :
    encodeField (quotientMk P) = encodePointNat P.val := rfl

/-- `encodeField x < p25519`. -/
theorem encodeField_lt (x : RistrettoPoint) : encodeField x < p25519 :=
  Quotient.inductionOn x fun _ => encodeExtNat_lt _

/-- `encodeField x` is even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem encodeField_mod_two (x : RistrettoPoint) :
    encodeField x % 2 = 0 :=
  Quotient.inductionOn x fun _ => encodeExtNat_mod_two _

/-- RFC 9496 Section 4.3.2 canonical 32-byte little-endian encoding of a `RistrettoPoint`. -/
@[expose] def encode (x : RistrettoPoint) : List Byte := natToBytesLE 32 (encodeField x)

/-- `encode x` always has length `32`. -/
@[simp, scoped grind =] theorem length_encode (x : RistrettoPoint) : (encode x).length = 32 :=
  length_natToBytesLE 32 _

/-- Computing `encode (quotientMk P)` from any extended homogeneous representative `E` of `P`. -/
theorem encode_quotientMk_of_represents {E : ExtPoint} {P : evenSubgroup}
    (hE : E.Represents P.val) :
    encode (quotientMk P) = natToBytesLE 32 (encodeExtNat E) := by
  rw [encode, encodeField_quotientMk, encodeExtNat_eq_encodePointNat P.property hE]

/-! ### RFC 9496 Section 4.3.1 canonical decoding -/

/-- Result of the RFC 9496 Section 4.3.1 arithmetic decoding core: validity flag and canonical
affine/extended coordinates `(x, y, t)`. -/
structure DecodeResult where
  /-- Whether the input passed all canonicality and square-root checks. -/
  ok : Bool
  /-- Non-negative `x`-coordinate modulo `p25519`. -/
  x : ℕ
  /-- Canonical `y`-coordinate modulo `p25519`. -/
  y : ℕ
  /-- Product coordinate `t = x * y mod p25519`. -/
  t : ℕ
  deriving DecidableEq, Repr

/-- Pure arithmetic RFC 9496 Section 4.3.1 decode core returning `⟨ok, x, y, t⟩`. -/
@[expose] def decodeCore (s : ℕ) : DecodeResult :=
  let ss := fpSq s
  let u1 := fpSub 1 ss
  let u2 := fpAdd 1 ss
  let u2Sq := fpSq u2
  let v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
  let sr := sqrtRatioM1Nat 1 (fpMul v u2Sq)
  let invsqrt := sr.2
  let denX := fpMul invsqrt u2
  let denY := fpMul (fpMul invsqrt denX) v
  let x := fpAbsNat (fpMul (fpMul 2 s) denX)
  let y := fpMul u1 denY
  let t := fpMul x y
  let ok := !(p25519 ≤ s || s % 2 == 1 || !sr.1 || t % 2 == 1 || y == 0)
  ⟨ok, x, y, t⟩

/-- Shared algebraic step for RFC 9496 Section 4.3.1 decoding when `invsqrt` satisfies
`v * u2² * invsqrt² = 1`. -/
private lemma decode_xy_of_invsqrt {s invsqrt : ℕ}
    (hinv : ((fpMul (fpSub (fpSub 0 (fpMul d25519Nat (fpSq (fpSub 1 (fpSq s)))))
      (fpSq (fpAdd 1 (fpSq s)))) (fpSq (fpAdd 1 (fpSq s))) : ℕ) : Fp25519) *
      (invsqrt : Fp25519) ^ 2 = 1) :
    let u1 := fpSub 1 (fpSq s)
    let u2 := fpAdd 1 (fpSq s)
    let v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) (fpSq u2)
    let denX := fpMul invsqrt u2
    let x := fpAbsNat (fpMul (fpMul 2 s) denX)
    let y := fpMul u1 (fpMul (fpMul invsqrt denX) v)
    (u2 : Fp25519) ≠ 0 ∧ (v : Fp25519) ≠ 0 ∧
      (y : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) ∧
      (x : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) := by
  intro u1 u2 v denX x y
  have hu2_ne : (u2 : Fp25519) ≠ 0 := fun h0 => by
    have hz : ((fpMul v (fpSq u2) : ℕ) : Fp25519) = 0 := by simp [h0]
    rw [hz, zero_mul] at hinv
    exact zero_ne_one hinv
  have hv_ne : (v : Fp25519) ≠ 0 := fun h0 => by
    have hz : ((fpMul v (fpSq u2) : ℕ) : Fp25519) = 0 := by simp [h0]
    rw [hz, zero_mul] at hinv
    exact zero_ne_one hinv
  have hinv_v : (v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2) = 1 := by
    simp only [natCast_fpMul, natCast_fpSq] at hinv
    linear_combination hinv
  refine ⟨hu2_ne, hv_ne, ?_, ?_⟩
  · simp only [y, denX, natCast_fpMul]
    rw [eq_div_iff hu2_ne]
    calc (u1 : Fp25519) * ((invsqrt : Fp25519) * ((invsqrt : Fp25519) * (u2 : Fp25519)) *
          (v : Fp25519)) * (u2 : Fp25519)
        = (u1 : Fp25519) * ((v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2)) :=
          by ring
      _ = (u1 : Fp25519) := by rw [hinv_v, mul_one]
  · simp only [x, denX, natCast_fpAbsNat_sq, natCast_fpMul, Nat.cast_ofNat]
    rw [eq_div_iff hv_ne]
    calc (2 * (s : Fp25519) * ((invsqrt : Fp25519) * (u2 : Fp25519))) ^ 2 * (v : Fp25519)
        = 4 * (s : Fp25519) ^ 2 *
            ((v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2)) := by ring
      _ = 4 * (s : Fp25519) ^ 2 := by rw [hinv_v, mul_one]

/-- Algebraic soundness of `decodeCore`: whenever `(decodeCore s).ok = true`, `(x, y)` lies in
`evenSubgroup` with canonical signs, `y ≠ 0`, `1 + s² ≠ 0`, `y = (1 - s²) / (1 + s²)`,
and `t = x * y` modulo `p25519`. -/
theorem decodeCore_spec {s : ℕ} (hok : (decodeCore s).ok = true) :
    let r := decodeCore s
    s < p25519 ∧ s % 2 = 0 ∧
      1 + (s : Fp25519) ^ 2 ≠ 0 ∧
      Equation (r.x : Fp25519) (r.y : Fp25519) ∧
      IsSquare (1 - (r.y : Fp25519) ^ 2) ∧
      (r.y : Fp25519) = (1 - (s : Fp25519) ^ 2) / (1 + (s : Fp25519) ^ 2) ∧
      ((s : Fp25519) = 0 ↔ (r.x : Fp25519) = 0) ∧
      (r.y : Fp25519) ≠ 0 ∧
      isNeg (r.x : Fp25519) = false ∧
      isNeg ((r.x : Fp25519) * (r.y : Fp25519)) = false ∧
      (r.t : Fp25519) = (r.x : Fp25519) * (r.y : Fp25519) := by
  dsimp only [decodeCore] at hok ⊢
  set ss := fpSq s
  set u1 := fpSub 1 ss
  set u2 := fpAdd 1 ss
  set u2Sq := fpSq u2
  set v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
  set sr := sqrtRatioM1Nat 1 (fpMul v u2Sq)
  set invsqrt := sr.2
  set denX := fpMul invsqrt u2
  set denY := fpMul (fpMul invsqrt denX) v
  set x := fpAbsNat (fpMul (fpMul 2 s) denX)
  set y := fpMul u1 denY
  set t := fpMul x y
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, beq_eq_false_iff_ne, not_le] at hok
  rcases hok with ⟨⟨⟨⟨hs_lt, hs_even⟩, hwasSq⟩, ht_even⟩, hy_ne0⟩
  have hinv : ((fpMul v u2Sq : ℕ) : Fp25519) * (invsqrt : Fp25519) ^ 2 = 1 := by
    simpa [sr, invsqrt] using sqrtRatioM1Nat_mul_sq_of_true hwasSq
  obtain ⟨hu2_ne, hv_ne, hy_eq, hx_sq⟩ := decode_xy_of_invsqrt hinv
  change (u2 : Fp25519) ≠ 0 at hu2_ne
  change (v : Fp25519) ≠ 0 at hv_ne
  change (y : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) at hy_eq
  change (x : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) at hx_sq
  have hu1_c : (u1 : Fp25519) = 1 - (s : Fp25519) ^ 2 := by simp [u1, ss]
  have hu2_c : (u2 : Fp25519) = 1 + (s : Fp25519) ^ 2 := by simp [u2, ss]
  have hv_c : (v : Fp25519) = -(d25519 * (u1 : Fp25519) ^ 2) - (u2 : Fp25519) ^ 2 := by
    simp [v, u2Sq, d25519]
  have heq : Equation (x : Fp25519) (y : Fp25519) := by
    simp only [Equation, hx_sq, hy_eq]
    field_simp [hu2_ne, hv_ne]
    rw [hv_c, hu1_c, hu2_c]
    ring
  have hsq : IsSquare (1 - (y : Fp25519) ^ 2) := by
    refine ⟨2 * (s : Fp25519) / (u2 : Fp25519), ?_⟩
    rw [hy_eq]
    field_simp [hu2_ne]
    rw [hu1_c, hu2_c]
    ring
  have hsx : (s : Fp25519) = 0 ↔ (x : Fp25519) = 0 := by
    constructor
    · intro h0
      apply sq_eq_zero_iff.mp
      rw [hx_sq, h0]
      simp
    · intro hx0
      have hsq0 : 4 * (s : Fp25519) ^ 2 / (v : Fp25519) = 0 := by
        rw [← hx_sq, hx0, zero_pow two_ne_zero]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
        ((div_eq_zero_iff.mp hsq0).resolve_right hv_ne)).resolve_left four_ne_zero_fp25519)
  have hy_cast_ne : (y : Fp25519) ≠ 0 := fun hy0 => hy_ne0 (by
    have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff y p25519).mp hy0)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _)] at this)
  have ht_cast : (t : Fp25519) = (x : Fp25519) * (y : Fp25519) := by simp [t]
  have ht_nn : isNeg ((x : Fp25519) * (y : Fp25519)) = false := by
    rw [← ht_cast, isNeg_natCast_of_lt (fpMul_lt _ _)]
    exact beq_false_of_ne ht_even
  refine ⟨hs_lt, by omega, hu2_c ▸ hu2_ne, heq, hsq, by rw [hy_eq, hu1_c, hu2_c], hsx,
    hy_cast_ne, isNeg_natCast_fpAbsNat _, ht_nn, ht_cast⟩

private def decodeFieldRaw (s : ℕ) : Option evenSubgroup :=
  if hok : (decodeCore s).ok = true then
    let st := decodeCore s
    let P : Ed25519Point := ⟨(st.x : Fp25519), (st.y : Fp25519), by
      obtain ⟨_, _, _, heq, _⟩ := decodeCore_spec hok
      exact heq⟩
    some ⟨P, (mem_evenSubgroup_iff_isSquare P).mpr (by
      obtain ⟨_, _, _, _, hsq, _⟩ := decodeCore_spec hok
      exact hsq)⟩
  else none

/-- RFC 9496 Section 4.3.1 decoding from a field representative `s : ℕ` to `Option RistrettoPoint`.
-/
def decodeField (s : ℕ) : Option RistrettoPoint := (decodeFieldRaw s).map quotientMk

/-- RFC 9496 Section 4.3.1 canonical 32-byte decoding to `Option RistrettoPoint`. -/
def decode (bs : List Byte) : Option RistrettoPoint :=
  if bs.length != 32 then none else decodeField (bytesToNatLE bs)

/-- `decodeField` rejects non-canonical inputs `s ≥ p25519`. -/
theorem decodeField_none_of_ge {s : ℕ} (hs : p25519 ≤ s) : decodeField s = none := by
  simp [decodeField, decodeFieldRaw, decodeCore, hs]

/-- `decodeField` rejects negative (odd) field elements `s % 2 = 1`. -/
theorem decodeField_none_of_odd {s : ℕ} (hs : s % 2 = 1) : decodeField s = none := by
  simp [decodeField, decodeFieldRaw, decodeCore, hs]

/-- Decoding rejects byte strings whose length is not `32`. -/
theorem decode_none_of_length_ne {bs : List Byte} (h : bs.length ≠ 32) : decode bs = none := by
  simp [decode, h]

/-- Decoding rejects non-canonical 32-byte encodings whose value is `≥ p25519`. -/
theorem decode_none_of_ge {bs : List Byte} (hs : p25519 ≤ bytesToNatLE bs) :
    decode bs = none := by
  rw [decode]
  split_ifs <;> simp [decodeField_none_of_ge hs]

/-- Decoding rejects negative (odd) 32-byte encodings. -/
theorem decode_none_of_odd {bs : List Byte} (hs : bytesToNatLE bs % 2 = 1) :
    decode bs = none := by
  rw [decode]
  split_ifs <;> simp [decodeField_none_of_odd hs]

/-- Canonicality of field-level decoding: `decodeField s = some x → encodeField x = s`. -/
theorem encodeField_of_decodeField_eq_some {s : ℕ} {x : RistrettoPoint}
    (h : decodeField s = some x) : encodeField x = s := by
  unfold decodeField decodeFieldRaw at h
  split_ifs at h with hok
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [encodeField_quotientMk]
    obtain ⟨hs_lt, hs_even, h1ps2, heq, hsq, hy_eq, hsx, hy_ne, hPx_nn, hPxy_nn, _⟩ :=
      decodeCore_spec hok
    set P : Ed25519Point := ⟨((decodeCore s).x : Fp25519), ((decodeCore s).y : Fp25519), heq⟩
    unfold encodePointNat
    by_cases hs0 : s = 0
    · subst hs0
      exact encodeExtNat_eq_zero_of_mem_fourTorsion (extOfAffine_represents P)
        ((mem_fourTorsion_iff P).mpr (Or.inl (hsx.mp Nat.cast_zero)))
    · have hs_ne : (s : Fp25519) ≠ 0 := fun h0 => hs0 (by
        have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s p25519).mp h0)
        rwa [Nat.mod_eq_of_lt hs_lt] at this)
      have hPnot4 : P ∉ fourTorsion := fun h4 =>
        ((mem_fourTorsion_iff P).mp h4).elim (fun hx0 => hs_ne (hsx.mpr hx0)) hy_ne
      have ⟨_, henc_sq⟩ := encodeExtNat_spec ((mem_evenSubgroup_iff_isSquare P).mpr hsq)
        (extOfAffine_represents P) hPnot4 (Or.inl (mul_comm _ _)) hPx_nn hPxy_nn
      have h1py_eq : (1 - P.y) / (1 + P.y) = (s : Fp25519) ^ 2 := by
        change (1 - ((decodeCore s).y : Fp25519)) / (1 + ((decodeCore s).y : Fp25519)) = _
        rw [hy_eq]
        field_simp [h1ps2]
        rw [show 1 + (s : Fp25519) ^ 2 + (1 - (s : Fp25519) ^ 2) = 2 by ring,
          div_eq_iff two_ne_zero_fp25519]
        ring
      have hs_nn : isNeg (s : Fp25519) = false := by
        simp only [isNeg_natCast_of_lt hs_lt, hs_even]
        decide
      have hcast_eq : (encodeExtNat (extOfAffine P) : Fp25519) = (s : Fp25519) :=
        eq_of_sq_eq_of_isNeg_false (henc_sq.trans h1py_eq) (isNeg_natCast_fpAbsNat _) hs_nn
      have hmod := (natCast_fp25519_eq_iff _ _).mp hcast_eq
      rwa [Nat.mod_eq_of_lt (encodeExtNat_lt _), Nat.mod_eq_of_lt hs_lt] at hmod
  · simp at h

private lemma decodeCore_zero : decodeCore 0 = ⟨true, 0, 1, 0⟩ := by decide +kernel

/-- Decoding the canonical zero field representative yields the identity element `0`. -/
@[simp, scoped grind =] theorem decodeField_zero : decodeField 0 = some 0 := by
  unfold decodeField decodeFieldRaw
  have hok0 : (decodeCore 0).ok = true := by rw [decodeCore_zero]
  simp only [hok0, ↓reduceDIte, Option.map_some, Option.some.injEq]
  change quotientMk _ = quotientMk 0
  rw [quotientMk_eq_iff_ristrettoRel, ristrettoRel_iff_sub_mem_fourTorsion]
  simp only [AddSubgroup.coe_zero, zero_sub, neg_mem_iff, decodeCore_zero]
  exact (mem_fourTorsion_iff _).mpr (Or.inl rfl)

/-- Round-trip law for field-level encoding/decoding: `decodeField (encodeField x) = some x`. -/
@[simp, scoped grind =] theorem decodeField_encodeField (x : RistrettoPoint) :
    decodeField (encodeField x) = some x := by
  induction x using Quotient.inductionOn with
  | h P =>
    change decodeField (encodePointNat P.val) = some (quotientMk P)
    by_cases hP4 : P.val ∈ fourTorsion
    · rw [encodePointNat, encodeExtNat_eq_zero_of_mem_fourTorsion (extOfAffine_represents _) hP4,
        decodeField_zero]
      exact congrArg some ((quotientMk_eq_iff_ristrettoRel P 0).mpr
        ((ristrettoRel_iff_sub_mem_fourTorsion _ _).mpr (by simpa using neg_mem hP4))).symm
    · obtain ⟨hPQ, hQx, hQxy, _⟩ := canonicalRep_spec hP4
      set Q := canonicalRep P.val
      have ⟨h1pQy, hs_sq⟩ := encodeExtNat_spec P.property (extOfAffine_represents P.val) hP4
        hPQ hQx hQxy
      set s := encodePointNat P.val
      change (s : Fp25519) ^ 2 = (1 - Q.y) / (1 + Q.y) at hs_sq
      have hQnot4 : Q ∉ fourTorsion := not_mem_fourTorsion_of_ristrettoRel hP4 hPQ
      have hQx0 : Q.x ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inl h))
      have hQy0 : Q.y ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inr h))
      have hs_ne0 : (s : Fp25519) ≠ 0 := fun h0 => hQx0 (x_eq_zero_of_y_sq_eq_one (by
        have hy1 : Q.y = 1 := by
          linear_combination -((div_eq_zero_iff.mp (by simpa [h0] using hs_sq.symm)).resolve_right
            h1pQy)
        rw [hy1, one_pow]))
      set u1 := fpSub 1 (fpSq s)
      set u2 := fpAdd 1 (fpSq s)
      set u2Sq := fpSq u2
      set v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
      have hu1_c : (u1 : Fp25519) = 2 * Q.y / (1 + Q.y) := by
        simp only [u1, natCast_fpSub, natCast_fpSq, Nat.cast_one, hs_sq]
        field_simp [h1pQy]
        ring
      have hu2_c : (u2 : Fp25519) = 2 / (1 + Q.y) := by
        simp only [u2, natCast_fpAdd, natCast_fpSq, Nat.cast_one, hs_sq]
        field_simp [h1pQy]
        ring
      have hu2_ne : (u2 : Fp25519) ≠ 0 := hu2_c ▸ div_ne_zero two_ne_zero_fp25519 h1pQy
      have hv_c : (v : Fp25519) = -(u2 : Fp25519) ^ 2 * (d25519 * Q.y ^ 2 + 1) := by
        simp only [v, u2Sq, natCast_fpSub, natCast_fpMul, natCast_fpSq, Nat.cast_zero, zero_sub,
          d25519, hu1_c, hu2_c]
        field_simp [h1pQy]
        ring
      have hv_ne : (v : Fp25519) ≠ 0 := hv_c ▸
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hu2_ne)) (d25519_mul_sq_add_one_ne_zero Q.y)
      have hv_eq_4s2 : (v : Fp25519) * Q.x ^ 2 = 4 * (s : Fp25519) ^ 2 := by
        rw [hv_c, hu2_c, hs_sq]
        have heqQ : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        field_simp [h1pQy]
        linear_combination 4 * heqQ
      have hvu2_ne : ((fpMul v u2Sq : ℕ) : Fp25519) ≠ 0 := by
        simp only [u2Sq, natCast_fpMul, natCast_fpSq]
        exact mul_ne_zero hv_ne (pow_ne_zero 2 hu2_ne)
      have hvu2_sq : IsSquare ((1 : Fp25519) / ((fpMul v u2Sq : ℕ) : Fp25519)) := by
        refine ⟨Q.x / (2 * (s : Fp25519) * (u2 : Fp25519)), ?_⟩
        simp only [u2Sq, natCast_fpMul, natCast_fpSq]
        field_simp [two_ne_zero_fp25519, hs_ne0, hu2_ne, hv_ne]
        linear_combination hv_eq_4s2.symm
      have hsr_spec := sqrtRatioM1Nat_spec_nonzero (u := 1) (v := fpMul v u2Sq) one_ne_zero hvu2_ne
      have hwasSq : (sqrtRatioM1Nat 1 (fpMul v u2Sq)).1 = true :=
        hsr_spec.1.mpr (by simpa only [Nat.cast_one] using hvu2_sq)
      set invsqrt := (sqrtRatioM1Nat 1 (fpMul v u2Sq)).2
      obtain ⟨_, _, hy1, hx1⟩ := decode_xy_of_invsqrt
        (by simpa only [Nat.cast_one] using hsr_spec.2.1 hwasSq)
      set xNat := fpAbsNat (fpMul (fpMul 2 s) (fpMul invsqrt u2))
      set yNat := fpMul u1 (fpMul (fpMul invsqrt (fpMul invsqrt u2)) v)
      set tNat := fpMul xNat yNat
      have hy_eq : (yNat : Fp25519) = Q.y := by
        rw [show (yNat : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) from hy1, hu1_c, hu2_c]
        field_simp [h1pQy, two_ne_zero_fp25519]
      have hx_eq : (xNat : Fp25519) = Q.x := by
        refine eq_of_sq_eq_of_isNeg_false ?_ (isNeg_natCast_fpAbsNat _) hQx
        rw [show (xNat : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) from hx1,
          div_eq_iff hv_ne]
        linear_combination -hv_eq_4s2
      have ht_even : (tNat % 2 == 1) = false := by
        rw [← isNeg_natCast_of_lt (fpMul_lt xNat yNat)]
        simpa only [tNat, natCast_fpMul, hx_eq, hy_eq] using hQxy
      have hy_ne0 : (yNat == 0) = false :=
        beq_eq_false_iff_ne.mpr fun h0 => hQy0 (by rw [← hy_eq, h0, Nat.cast_zero])
      have hcore : decodeCore s = ⟨true, xNat, yNat, tNat⟩ := by
        have hs_lt : s < p25519 := encodeExtNat_lt _
        have hs_even : s % 2 = 0 := encodeExtNat_mod_two _
        change (⟨!(decide (p25519 ≤ s) || (s % 2 == 1) || !(sqrtRatioM1Nat 1 (fpMul v u2Sq)).1 ||
          (tNat % 2 == 1) || (yNat == 0)), xNat, yNat, tNat⟩ : DecodeResult) =
          ⟨true, xNat, yNat, tNat⟩
        rw [decide_eq_false (not_le.mpr hs_lt), hs_even, hwasSq, ht_even, hy_ne0]
        rfl
      have hok : (decodeCore s).ok = true := by rw [hcore]
      unfold decodeField decodeFieldRaw
      simp only [hok, ↓reduceDIte, Option.map_some, Option.some.injEq]
      rw [quotientMk_eq_iff_ristrettoRel]
      convert ristrettoRel_symm hPQ using 1
      ext <;> simp only [hcore, hx_eq, hy_eq]

/-- Round-trip law for 32-byte RFC 9496 encoding and decoding: `decode (encode x) = some x`. -/
@[simp, scoped grind =] theorem decode_encode (x : RistrettoPoint) :
    decode (encode x) = some x := by
  have hlt : encodeField x < 256 ^ 32 := lt_trans (encodeField_lt x) (by decide)
  unfold decode encode
  simp only [length_natToBytesLE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hlt, decodeField_encodeField]

/-- Canonicality of 32-byte RFC 9496 decoding: `decode bs = some x → encode x = bs`. -/
theorem encode_of_decode_eq_some {bs : List Byte} {x : RistrettoPoint}
    (h : decode bs = some x) : encode x = bs := by
  unfold decode at h
  split_ifs at h with hlen
  have hlen' : bs.length = 32 := by simpa only [bne_iff_ne, ne_eq, not_not] using hlen
  rw [encode, encodeField_of_decodeField_eq_some h, ← hlen', natToBytesLE_bytesToNatLE]

/-! ### Bit-string representation and polynomial-time group operations -/

/-- Canonical 256-bit little-endian encoding of a `RistrettoPoint`. -/
@[expose] def encodeBits (x : RistrettoPoint) : List Bool :=
  Cslib.BitString.lowBits 256 (encodeField x)

/-- `encodeBits x` always has length `256`. -/
@[simp, scoped grind =] theorem length_encodeBits (x : RistrettoPoint) :
    (encodeBits x).length = 256 := Cslib.BitString.length_lowBits 256 _

/-- `encodeBits` is injective. -/
theorem encodeBits_injective : Function.Injective encodeBits := by
  intro x y h
  have hlt_x : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hlt_y : encodeField y < 2 ^ 256 := lt_trans (encodeField_lt y) (by decide)
  have hval : encodeField x = encodeField y := by
    have := congrArg Turing.MultiTapeTM.ofBits h
    rwa [encodeBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt_x,
      Turing.MultiTapeTM.ofBits_lowBits hlt_y] at this
  simpa only [decodeField_encodeField, Option.some.injEq] using congrArg decodeField hval

/-- Canonical 256-bit decoder for `RistrettoPoint`. -/
def decodeBits (w : List Bool) : Option RistrettoPoint :=
  if w.length = 256 then decodeField (Turing.MultiTapeTM.ofBits w) else none

/-- Decoding an encoded bit string recovers the `RistrettoPoint`. -/
@[simp, scoped grind =] theorem decodeBits_encodeBits (x : RistrettoPoint) :
    decodeBits (encodeBits x) = some x := by
  have hlt : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  simp [decodeBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt]

private lemma lowBits_ofBits {w : List Bool} {n : ℕ} (hlen : w.length = n) :
    Cslib.BitString.lowBits n (Turing.MultiTapeTM.ofBits w) = w := by
  have hlt : Turing.MultiTapeTM.ofBits w < 2 ^ n := by
    rw [← List.reverse_reverse w, Turing.MultiTapeTM.ofBits_reverse, ← hlen, ← List.length_reverse]
    exact Cslib.BitString.binaryValue_lt_two_pow w.reverse
  apply List.reverse_injective
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · simp [hlen]
  · rw [← Turing.MultiTapeTM.ofBits_reverse, List.reverse_reverse,
      Turing.MultiTapeTM.ofBits_lowBits hlt, ← Turing.MultiTapeTM.ofBits_reverse,
      List.reverse_reverse]

/-- `decodeBits` accepts only canonical 256-bit encodings. -/
theorem encodeBits_eq_of_decodeBits_eq_some {w : List Bool} {x : RistrettoPoint}
    (h : decodeBits w = some x) : w = encodeBits x := by
  unfold decodeBits at h
  split_ifs at h with hlen
  rw [encodeBits, encodeField_of_decodeField_eq_some h, lowBits_ofBits hlen]

/-- Pure arithmetic membership test for a field element `s` to be a valid ristretto255 encoding. -/
@[expose] def isElemField (s : ℕ) : Bool := (decodeCore s).ok

private lemma isSome_decodeField_eq_isElemField (s : ℕ) :
    (decodeField s).isSome = isElemField s := by
  unfold decodeField decodeFieldRaw isElemField
  split_ifs with h <;> simp [h]

/-- A 32-byte string fails `decode` iff `isElemField` returns `false` on its little-endian value.
-/
theorem decode_eq_none_iff_isElemField_false {bs : List Byte} (hlen : bs.length = 32) :
    decode bs = none ↔ isElemField (bytesToNatLE bs) = false := by
  rw [decode, ite_eq_right_iff.mpr (fun h => absurd hlen (by simpa using h)),
    ← Option.isNone_iff_eq_none, ← Option.not_isSome,
    isSome_decodeField_eq_isElemField, Bool.not_eq_true']

/-- Bit-level membership test for `ristretto255`. -/
@[expose] def isElemBits (p : Unit × List Bool) : Bool :=
  decide (p.2.length = 256) && isElemField (Turing.MultiTapeTM.ofBits p.2)

/-- `(decodeBits w).isSome = isElemBits ((), w)`. -/
theorem isSome_decodeBits_eq_isElemBits (p : Unit × List Bool) :
    (decodeBits p.2).isSome = isElemBits p := by
  unfold decodeBits isElemBits
  split_ifs with hlen <;>
    simp [hlen, isSome_decodeField_eq_isElemField]

private def decodeToExt (s : ℕ) : ExtPoint :=
  let st := decodeCore s
  if st.ok then ⟨st.x, st.y, 1, st.t⟩ else extZero

private lemma decodeToExt_represents_of_decodeFieldRaw {s : ℕ} {P : evenSubgroup}
    (h : decodeFieldRaw s = some P) : (decodeToExt s).Represents P.val := by
  unfold decodeFieldRaw at h
  split_ifs at h with hok
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := decodeCore_spec hok
  simp only [decodeToExt, hok, ↓reduceIte, ExtPoint.Represents, Nat.cast_one, mul_one,
    ne_eq, one_ne_zero, not_false_eq_true, true_and]
  exact ht

/-- Word-level addition of encoded `ristretto255` elements. -/
def addBits : Unit × List Bool × List Bool → List Bool
  | (_, x, y) =>
    Cslib.BitString.lowBits 256 (encodeExtNat (extAdd
      (decodeToExt (Turing.MultiTapeTM.ofBits x))
      (decodeToExt (Turing.MultiTapeTM.ofBits y))))

/-- `addBits` computes group addition on encoded `RistrettoPoint`s. -/
theorem addBits_encodeBits (x y : RistrettoPoint) :
    addBits ((), encodeBits x, encodeBits y) = encodeBits (x + y) := by
  have hltx : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hlty : encodeField y < 2 ^ 256 := lt_trans (encodeField_lt y) (by decide)
  have hdecx := decodeField_encodeField x
  have hdecy := decodeField_encodeField y
  cases hrx : decodeFieldRaw (encodeField x) with
  | none => simp [decodeField, hrx] at hdecx
  | some Px =>
    cases hry : decodeFieldRaw (encodeField y) with
    | none => simp [decodeField, hry] at hdecy
    | some Py =>
      simp only [decodeField, hrx, hry, Option.map_some, Option.some.injEq] at hdecx hdecy
      have hrep := extAdd_represents (decodeToExt_represents_of_decodeFieldRaw hrx)
        (decodeToExt_represents_of_decodeFieldRaw hry)
      have hxy : x + y = quotientMk (Px + Py) := by rw [← hdecx, ← hdecy, map_add]
      have henc := encodeExtNat_eq_encodePointNat (Px + Py).property hrep
      simp only [addBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hltx,
        Turing.MultiTapeTM.ofBits_lowBits hlty, henc, hxy, encodeField_quotientMk]

/-- Word-level scalar multiplication of an encoded `ristretto255` element by `a : ℕ`. -/
def smulBits : Unit × ℕ × List Bool → List Bool
  | (_, a, x) =>
    Cslib.BitString.lowBits 256 (encodeExtNat (extScalarMulBits 253 (a % ell25519)
      (decodeToExt (Turing.MultiTapeTM.ofBits x))))

/-- `smulBits` computes scalar multiplication on encoded `RistrettoPoint`s. -/
theorem smulBits_encodeBits (a : ℕ) (x : RistrettoPoint) :
    smulBits ((), a, encodeBits x) = encodeBits ((a : ZMod ell25519) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  have hlt : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hdec := decodeField_encodeField x
  cases hr : decodeFieldRaw (encodeField x) with
  | none => simp [decodeField, hr] at hdec
  | some Px =>
    simp only [decodeField, hr, Option.map_some, Option.some.injEq] at hdec
    have hk_lt : a % ell25519 < 2 ^ 253 :=
      lt_trans (Nat.mod_lt a ell25519_prime.pos) ell25519_lt_two_pow_253
    have hrep := extScalarMulBits_represents hk_lt (decodeToExt_represents_of_decodeFieldRaw hr)
    have hmod_smul : a • x = (a % ell25519) • x := by
      calc a • x = (ell25519 * (a / ell25519) + a % ell25519) • x := by rw [Nat.div_add_mod]
        _ = (a / ell25519) • (ell25519 • x) + (a % ell25519) • x := by rw [add_nsmul, mul_nsmul]
        _ = (a % ell25519) • x := by rw [ell25519_smul, smul_zero, zero_add]
    have hsmul_q : (a % ell25519) • x = quotientMk ((a % ell25519) • Px) := by
      rw [← hdec, map_nsmul]
    have henc := encodeExtNat_eq_encodePointNat ((a % ell25519) • Px).property hrep
    simp only [smulBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt, henc, hmod_smul,
      hsmul_q, encodeField_quotientMk]

/-! ### Polynomial-time computability certificates -/

section PolyTime

open Turing.MultiTapeTM

private abbrev ExtTuple := ℕ × ℕ × ℕ × ℕ

private abbrev encExtTuple : ExtTuple ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

private def extToTuple (E : ExtPoint) : ExtTuple := (E.X, E.Y, E.Z, E.T)

private def extOfTuple (t : ExtTuple) : ExtPoint := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

private lemma extOfTuple_extToTuple (E : ExtPoint) : extOfTuple (extToTuple E) = E := by
  cases E
  rfl

section
variable {α : Type} {enc : α ↪ List Bool}

@[local fun_prop]
private lemma pt_fpAdd {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpAdd (f a) (g a)) enc encNat := by
  polytime [fpAdd]

@[local fun_prop]
private lemma pt_fpSub {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpSub (f a) (g a)) enc encNat := by
  polytime [fpSub]

@[local fun_prop]
private lemma pt_fpMul {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpMul (f a) (g a)) enc encNat := by
  polytime [fpMul]

@[local fun_prop]
private lemma pt_fpSq {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpSq (f a)) enc encNat := by
  polytime [fpSq]

@[local fun_prop]
private lemma pt_fpAbsNat {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpAbsNat (f a)) enc encNat := by
  have hr : ComputableInPolyTime (fun a => f a % p25519) enc encNat := by polytime
  exact (by polytime : ComputableInPolyTime
    (fun a => if decide (f a % p25519 % 2 = 1) then fpSub 0 (f a % p25519) else f a % p25519)
    enc encNat).of_enc_eq fun a => by
      dsimp only [fpAbsNat]
      split_ifs <;> simp_all

@[local fun_prop]
private lemma pt_fpPow_const {f : α → ℕ} (e : ℕ) (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpPow (f a) e) enc encNat :=
  (ComputableInPolyTime.binary_powMod hf (.const e) (.const p25519)
    (fun _ => p25519_prime.pos)).of_enc_eq fun _ => congrArg encNat (Nat.powMod_def _ _ _)

@[local fun_prop]
private lemma pt_lowBits_const {f : α → ℕ} (k : ℕ) (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => Cslib.BitString.lowBits k (f a)) enc encBits :=
  ComputableInPolyTime.bitsLow (.const (encOut := encUnary) k) hf

@[local fun_prop]
private lemma pt_extX {f : α → ExtTuple} (hf : ComputableInPolyTime f enc encExtTuple) :
    ComputableInPolyTime (fun a => (extOfTuple (f a)).X) enc encNat := by
  polytime [extOfTuple]

@[local fun_prop]
private lemma pt_extY {f : α → ExtTuple} (hf : ComputableInPolyTime f enc encExtTuple) :
    ComputableInPolyTime (fun a => (extOfTuple (f a)).Y) enc encNat := by
  polytime [extOfTuple]

@[local fun_prop]
private lemma pt_extZ {f : α → ExtTuple} (hf : ComputableInPolyTime f enc encExtTuple) :
    ComputableInPolyTime (fun a => (extOfTuple (f a)).Z) enc encNat := by
  polytime [extOfTuple]

@[local fun_prop]
private lemma pt_extT {f : α → ExtTuple} (hf : ComputableInPolyTime f enc encExtTuple) :
    ComputableInPolyTime (fun a => (extOfTuple (f a)).T) enc encNat := by
  polytime [extOfTuple]

private lemma pt_extTuple {fX fY fZ fT : α → ℕ}
    (hX : ComputableInPolyTime fX enc encNat) (hY : ComputableInPolyTime fY enc encNat)
    (hZ : ComputableInPolyTime fZ enc encNat) (hT : ComputableInPolyTime fT enc encNat) :
    ComputableInPolyTime (fun a => (fX a, fY a, fZ a, fT a)) enc encExtTuple := by
  polytime

private lemma pt_isOdd {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => f a % 2 == 1) enc encBool :=
  (by polytime : ComputableInPolyTime (fun a => decide (f a % 2 = 1)) enc encBool).of_enc_eq
    fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))

end

/-- `sqrtRatioM1Nat` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_sqrtRatioM1Nat :
    ComputableInPolyTime (fun p : ℕ × ℕ => sqrtRatioM1Nat p.1 p.2)
      (encProd encNat encNat) (encProd encBool encNat) := by
  have heqOr_fn : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ => (q.1 == q.2.1) || (q.1 == q.2.2))
      (encProd encNat (encProd encNat encNat)) encBool := by polytime
  have hu : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p25519)
      (encProd encNat encNat) encNat := by polytime
  have hv : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % p25519)
      (encProd encNat encNat) encNat := by polytime
  let fu (p : ℕ × ℕ) := p.1 % p25519
  let fv (p : ℕ × ℕ) := p.2 % p25519
  let fv3 (p : ℕ × ℕ) := fpMul (fpSq (fv p)) (fv p)
  let fv7 (p : ℕ × ℕ) := fpMul (fpMul (fv3 p) (fv3 p)) (fv p)
  let fr (p : ℕ × ℕ) := fpMul (fpMul (fu p) (fv3 p)) (fpPow (fpMul (fu p) (fv7 p)) decodeExp)
  let fchk (p : ℕ × ℕ) := fpMul (fv p) (fpSq (fr p))
  let fnu (p : ℕ × ℕ) := fpSub 0 (fu p)
  let fnui (p : ℕ × ℕ) := fpMul (fnu p) sqrtMinusOneNat
  let fri (p : ℕ × ℕ) := fpMul sqrtMinusOneNat (fr p)
  have hv3 : ComputableInPolyTime fv3 (encProd encNat encNat) encNat := pt_fpMul (pt_fpSq hv) hv
  have hv7 : ComputableInPolyTime fv7 (encProd encNat encNat) encNat :=
    pt_fpMul (pt_fpMul hv3 hv3) hv
  have hr : ComputableInPolyTime fr (encProd encNat encNat) encNat :=
    pt_fpMul (pt_fpMul hu hv3) (pt_fpPow_const decodeExp (pt_fpMul hu hv7))
  have hchk : ComputableInPolyTime fchk (encProd encNat encNat) encNat := pt_fpMul hv (pt_fpSq hr)
  have hnu : ComputableInPolyTime fnu (encProd encNat encNat) encNat := pt_fpSub (.const 0) hu
  have hnui : ComputableInPolyTime fnui (encProd encNat encNat) encNat :=
    pt_fpMul hnu (.const sqrtMinusOneNat)
  have hri : ComputableInPolyTime fri (encProd encNat encNat) encNat :=
    pt_fpMul (.const sqrtMinusOneNat) hr
  have hwas : ComputableInPolyTime
      (fun p => (fchk p == fu p) || (fchk p == fnu p))
      (encProd encNat encNat) encBool :=
    (heqOr_fn.comp (hchk.prod (hu.prod hnu))).of_enc_eq fun _ => rfl
  have hrot : ComputableInPolyTime
      (fun p => (fchk p == fnu p) || (fchk p == fnui p))
      (encProd encNat encNat) encBool :=
    (heqOr_fn.comp (hchk.prod (hnu.prod hnui))).of_enc_eq fun _ => rfl
  exact (hwas.prod (pt_fpAbsNat (hrot.ite' hri hr))).of_enc_eq fun _ => rfl

private lemma pt_sqrtRatio1 {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => sqrtRatioM1Nat 1 (f a)) enc (encProd encBool encNat) :=
  (computableInPolyTime_sqrtRatioM1Nat.comp ((ComputableInPolyTime.const 1).prod hf)).of_enc_eq
    fun _ => rfl

private def decodeResToTuple (r : DecodeResult) : Bool × ℕ × ℕ × ℕ := (r.ok, r.x, r.y, r.t)

@[local fun_prop]
private lemma computableInPolyTime_decodeCore :
    ComputableInPolyTime (fun s => decodeResToTuple (decodeCore s)) encNat
      (encProd encBool (encProd encNat (encProd encNat encNat))) := by
  have hok_fn : ComputableInPolyTime
      (fun q : ℕ × Bool × ℕ × ℕ =>
        !(decide (p25519 ≤ q.1) || q.1 % 2 == 1 || !q.2.1 || q.2.2.1 % 2 == 1 || q.2.2.2 == 0))
      (encProd encNat (encProd encBool (encProd encNat encNat))) encBool :=
    (by polytime : ComputableInPolyTime
      (fun q : ℕ × Bool × ℕ × ℕ =>
        !(decide (p25519 ≤ q.1) || decide (q.1 % 2 = 1) || !q.2.1 ||
          decide (q.2.2.1 % 2 = 1) || decide (q.2.2.2 = 0)))
      (encProd encNat (encProd encBool (encProd encNat encNat))) encBool).of_enc_eq fun q =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  let fss (s : ℕ) := fpSq s
  let fu1 (s : ℕ) := fpSub 1 (fss s)
  let fu2 (s : ℕ) := fpAdd 1 (fss s)
  let fu2Sq (s : ℕ) := fpSq (fu2 s)
  let fv (s : ℕ) := fpSub (fpSub 0 (fpMul d25519Nat (fpSq (fu1 s)))) (fu2Sq s)
  let fsr (s : ℕ) := sqrtRatioM1Nat 1 (fpMul (fv s) (fu2Sq s))
  let finv (s : ℕ) := (fsr s).2
  let fdenX (s : ℕ) := fpMul (finv s) (fu2 s)
  let fdenY (s : ℕ) := fpMul (fpMul (finv s) (fdenX s)) (fv s)
  let fx (s : ℕ) := fpAbsNat (fpMul (fpMul 2 s) (fdenX s))
  let fy (s : ℕ) := fpMul (fu1 s) (fdenY s)
  let ft (s : ℕ) := fpMul (fx s) (fy s)
  have hss : ComputableInPolyTime fss encNat encNat := pt_fpSq .id'
  have hu1 : ComputableInPolyTime fu1 encNat encNat := pt_fpSub (.const 1) hss
  have hu2 : ComputableInPolyTime fu2 encNat encNat := pt_fpAdd (.const 1) hss
  have hu2Sq : ComputableInPolyTime fu2Sq encNat encNat := pt_fpSq hu2
  have hv : ComputableInPolyTime fv encNat encNat :=
    pt_fpSub (pt_fpSub (.const 0) (pt_fpMul (.const d25519Nat) (pt_fpSq hu1))) hu2Sq
  have hsr : ComputableInPolyTime fsr encNat (encProd encBool encNat) :=
    pt_sqrtRatio1 (pt_fpMul hv hu2Sq)
  have hinv : ComputableInPolyTime finv encNat encNat := hsr.snd'
  have hdenX : ComputableInPolyTime fdenX encNat encNat := pt_fpMul hinv hu2
  have hdenY : ComputableInPolyTime fdenY encNat encNat := pt_fpMul (pt_fpMul hinv hdenX) hv
  have hx : ComputableInPolyTime fx encNat encNat :=
    pt_fpAbsNat (pt_fpMul (pt_fpMul (.const 2) .id') hdenX)
  have hy : ComputableInPolyTime fy encNat encNat := pt_fpMul hu1 hdenY
  have ht : ComputableInPolyTime ft encNat encNat := pt_fpMul hx hy
  have hok : ComputableInPolyTime
      (fun s => !(decide (p25519 ≤ s) || s % 2 == 1 || !(fsr s).1 || ft s % 2 == 1 || fy s == 0))
      encNat encBool :=
    (hok_fn.comp (ComputableInPolyTime.id'.prod (hsr.fst'.prod (ht.prod hy)))).of_enc_eq
      fun _ => rfl
  exact (hok.prod (hx.prod (hy.prod ht))).of_enc_eq fun _ => rfl

/-- `isElemBits` is computable in polynomial time. -/
theorem computableInPolyTime_isElemBits :
    ComputableInPolyTime isElemBits (encProd encUnit encBits) encBool := by
  have hcomb : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Bool => decide (q.1.1 = q.1.2) && q.2)
      (encProd (encProd encBits encBits) encBool) encBool := by polytime
  have hof : ComputableInPolyTime (fun p : Unit × List Bool => ofBits p.2)
      (encProd encUnit encBits) encNat := by polytime
  have hlow : ComputableInPolyTime
      (fun p : Unit × List Bool => Cslib.BitString.lowBits 256 (ofBits p.2))
      (encProd encUnit encBits) encBits := pt_lowBits_const 256 hof
  have hdec : ComputableInPolyTime
      (fun p : Unit × List Bool => (decodeResToTuple (decodeCore (ofBits p.2))).1)
      (encProd encUnit encBits) encBool := (computableInPolyTime_decodeCore.comp hof).fst'
  have hsnd : ComputableInPolyTime (fun p : Unit × List Bool => p.2)
      (encProd encUnit encBits) encBits := by polytime
  refine (hcomb.comp ((hlow.prod hsnd).prod hdec)).of_enc_eq fun ⟨_, w⟩ => ?_
  have hiff : Cslib.BitString.lowBits 256 (ofBits w) = w ↔ w.length = 256 :=
    ⟨fun h => by rw [← h, Cslib.BitString.length_lowBits], lowBits_ofBits⟩
  simp only [isElemBits, isElemField, decodeResToTuple, Function.comp_apply,
    decide_eq_decide.mpr hiff]

@[local fun_prop]
private lemma computableInPolyTime_decodeToExtTuple :
    ComputableInPolyTime (fun s : ℕ => extToTuple (decodeToExt s)) encNat encExtTuple := by
  have hite : ComputableInPolyTime
      (fun r : Bool × ℕ × ℕ × ℕ =>
        if r.1 then (r.2.1, r.2.2.1, 1, r.2.2.2) else extToTuple extZero)
      (encProd encBool (encProd encNat (encProd encNat encNat))) encExtTuple := by
    polytime [extToTuple, extZero]
  refine (hite.comp computableInPolyTime_decodeCore).of_enc_eq fun s => ?_
  dsimp only [Function.comp_apply, decodeToExt, decodeResToTuple, extToTuple, extZero]
  split_ifs <;> rfl

@[local fun_prop]
private lemma computableInPolyTime_encodeExtTuple :
    ComputableInPolyTime (fun t : ExtTuple => encodeExtNat (extOfTuple t)) encExtTuple encNat := by
  have hX := pt_extX (ComputableInPolyTime.id' (encIn := encExtTuple))
  have hY := pt_extY (ComputableInPolyTime.id' (encIn := encExtTuple))
  have hZ := pt_extZ (ComputableInPolyTime.id' (encIn := encExtTuple))
  have hT := pt_extT (ComputableInPolyTime.id' (encIn := encExtTuple))
  have hu1 := pt_fpMul (pt_fpAdd hZ hY) (pt_fpSub hZ hY)
  have hu2 := pt_fpMul hX hY
  have hinv := (pt_sqrtRatio1 (pt_fpMul hu1 (pt_fpSq hu2))).snd'
  have hden1 := pt_fpMul hinv hu1
  have hden2 := pt_fpMul hinv hu2
  have hzInv := pt_fpMul (pt_fpMul hden1 hden2) hT
  have hix0 := pt_fpMul hX (.const sqrtMinusOneNat)
  have hiy0 := pt_fpMul hY (.const sqrtMinusOneNat)
  have hench := pt_fpMul hden1 (.const invSqrtAMinusDNat)
  have hrot := pt_isOdd (pt_fpMul hT hzInv)
  have hx := hrot.ite' hiy0 hX
  have hy0 := hrot.ite' hix0 hY
  have hdenInv := hrot.ite' hench hden2
  have hy := (pt_isOdd (pt_fpMul hx hzInv)).ite' (pt_fpSub (.const 0) hy0) hy0
  exact (pt_fpAbsNat (pt_fpMul hdenInv (pt_fpSub hZ hy))).of_enc_eq fun _ => rfl

@[local fun_prop]
private lemma computableInPolyTime_extAddTuple :
    ComputableInPolyTime
      (fun p : ExtTuple × ExtTuple => extToTuple (extAdd (extOfTuple p.1) (extOfTuple p.2)))
      (encProd encExtTuple encExtTuple) encExtTuple := by
  have h1 := ComputableInPolyTime.fst encExtTuple encExtTuple
  have h2 := ComputableInPolyTime.snd encExtTuple encExtTuple
  have hX1 := pt_extX h1
  have hY1 := pt_extY h1
  have hZ1 := pt_extZ h1
  have hT1 := pt_extT h1
  have hX2 := pt_extX h2
  have hY2 := pt_extY h2
  have hZ2 := pt_extZ h2
  have hT2 := pt_extT h2
  have hA := pt_fpMul (pt_fpSub hY1 hX1) (pt_fpSub hY2 hX2)
  have hB := pt_fpMul (pt_fpAdd hY1 hX1) (pt_fpAdd hY2 hX2)
  have hC := pt_fpMul (pt_fpMul (pt_fpMul hT1 (.const 2)) (.const d25519Nat)) hT2
  have hD := pt_fpMul (pt_fpMul hZ1 (.const 2)) hZ2
  have hE := pt_fpSub hB hA
  have hF := pt_fpSub hD hC
  have hG := pt_fpAdd hD hC
  have hH := pt_fpAdd hB hA
  exact (pt_extTuple (pt_fpMul hE hF) (pt_fpMul hG hH)
    (pt_fpMul hF hG) (pt_fpMul hE hH)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_extScalarMulLoopTuple (fuel : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        extToTuple (extScalarMulLoop fuel p.1 (extOfTuple p.2.1) (extOfTuple p.2.2)))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple := by
  induction fuel with
  | zero => polytime [extScalarMulLoop, extToTuple, extOfTuple]
  | succ f ih =>
    have hadd := computableInPolyTime_extAddTuple
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ExtTuple × ExtTuple =>
          (p.1 / 2,
            if decide (p.1 % 2 = 1) then
              extToTuple (extAdd (extOfTuple p.2.1) (extOfTuple p.2.2))
            else p.2.1,
            extToTuple (extAdd (extOfTuple p.2.2) (extOfTuple p.2.2))))
        (encProd encNat (encProd encExtTuple encExtTuple))
        (encProd encNat (encProd encExtTuple encExtTuple)) := by polytime
    have hrec := ih.comp hstep
    exact (by polytime : ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        if decide (p.1 = 0) then p.2.1 else
          (fun q => extToTuple (extScalarMulLoop f q.1 (extOfTuple q.2.1) (extOfTuple q.2.2)))
            (p.1 / 2,
              if decide (p.1 % 2 = 1) then
                extToTuple (extAdd (extOfTuple p.2.1) (extOfTuple p.2.2))
              else p.2.1,
              extToTuple (extAdd (extOfTuple p.2.2) (extOfTuple p.2.2))))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple).of_enc_eq fun p => by
      dsimp only [extScalarMulLoop]
      by_cases h0 : p.1 = 0
      · simp only [h0, decide_true, ↓reduceIte]
        rfl
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 % 2 = 1
        · simp only [h1, decide_true, ↓reduceIte, extOfTuple_extToTuple]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, extOfTuple_extToTuple]

private lemma polyTime_addBits_aux
    (dec : ℕ → ExtPoint) (enc : ExtPoint → ℕ) (op : ExtPoint → ExtPoint → ExtPoint)
    (hdec : ComputableInPolyTime (fun s => extToTuple (dec s)) encNat encExtTuple)
    (hop : ComputableInPolyTime
      (fun p : ExtTuple × ExtTuple => extToTuple (op (extOfTuple p.1) (extOfTuple p.2)))
      (encProd encExtTuple encExtTuple) encExtTuple)
    (henc : ComputableInPolyTime (fun t => enc (extOfTuple t)) encExtTuple encNat) :
    ComputableInPolyTime
      (fun (_, x, y) =>
        Cslib.BitString.lowBits 256 (enc (op (dec (ofBits x)) (dec (ofBits y)))))
      (encDescBitsPair encUnit) encBits := by
  have hval : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        enc (op (dec (ofBits p.2.1)) (dec (ofBits p.2.2))))
      (encDescBitsPair encUnit) encNat :=
    (by polytime : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        enc (extOfTuple (extToTuple (op (extOfTuple (extToTuple (dec (ofBits p.2.1))))
          (extOfTuple (extToTuple (dec (ofBits p.2.2))))))))
      (encDescBitsPair encUnit) encNat).of_enc_eq fun p =>
      congrArg (fun E => encNat (enc E))
        ((congrArg₂ op (extOfTuple_extToTuple _).symm (extOfTuple_extToTuple _).symm).trans
          (extOfTuple_extToTuple _).symm)
  exact (pt_lowBits_const 256 hval).of_enc_eq fun ⟨_, _, _⟩ => rfl

/-- `addBits` is computable in polynomial time. -/
theorem computableInPolyTime_addBits :
    ComputableInPolyTime addBits (encDescBitsPair encUnit) encBits :=
  polyTime_addBits_aux decodeToExt encodeExtNat extAdd
    computableInPolyTime_decodeToExtTuple computableInPolyTime_extAddTuple
    computableInPolyTime_encodeExtTuple

private lemma polyTime_smulBits_aux
    (dec : ℕ → ExtPoint) (enc : ExtPoint → ℕ)
    (loop : ℕ → ExtPoint → ExtPoint → ExtPoint) (z0 : ExtPoint)
    (hdec : ComputableInPolyTime (fun s => extToTuple (dec s)) encNat encExtTuple)
    (hloop : ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        extToTuple (loop p.1 (extOfTuple p.2.1) (extOfTuple p.2.2)))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple)
    (henc : ComputableInPolyTime (fun t => enc (extOfTuple t)) encExtTuple encNat) :
    ComputableInPolyTime
      (fun (_, a, x) =>
        Cslib.BitString.lowBits 256 (enc (loop (a % ell25519) z0 (dec (ofBits x)))))
      (encProd encUnit (encProd encNat encBits)) encBits := by
  have hval : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => enc (loop (p.2.1 % ell25519) z0 (dec (ofBits p.2.2))))
      (encProd encUnit (encProd encNat encBits)) encNat :=
    (by polytime : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        enc (extOfTuple (extToTuple (loop (p.2.1 % ell25519)
          (extOfTuple (extToTuple z0)) (extOfTuple (extToTuple (dec (ofBits p.2.2))))))))
      (encProd encUnit (encProd encNat encBits)) encNat).of_enc_eq fun p =>
      congrArg (fun E => encNat (enc E))
        ((congrArg₂ (loop (p.2.1 % ell25519))
          (extOfTuple_extToTuple _).symm (extOfTuple_extToTuple _).symm).trans
          (extOfTuple_extToTuple _).symm)
  exact (pt_lowBits_const 256 hval).of_enc_eq fun ⟨_, _, _⟩ => rfl

/-- `smulBits` is computable in polynomial time. -/
theorem computableInPolyTime_smulBits :
    ComputableInPolyTime smulBits (encProd encUnit (encProd encNat encBits)) encBits :=
  polyTime_smulBits_aux decodeToExt encodeExtNat (extScalarMulLoop 253) extZero
    computableInPolyTime_decodeToExtTuple (computableInPolyTime_extScalarMulLoopTuple 253)
    computableInPolyTime_encodeExtTuple

/-- Given canonical affine coordinates `(x, y)` of a point on `edwards25519`, check prime-order
subgroup membership `ell25519 • (x, y) = 0` via extended coordinates and return its canonical
256-bit `ristretto255` encoding if it belongs to `Ed25519Subgroup`, or `none` otherwise. -/
@[expose] def encodeAffineIfSubgroup (q : ℕ × ℕ) : Option (List Bool) :=
  let E : ExtPoint := ⟨q.1, q.2, 1, fpMul q.1 q.2⟩
  if extEq (extScalarMulBits 253 ell25519 E) extZero then
    some (Cslib.BitString.lowBits 256 (encodeExtNat E))
  else none

/-- Exact specification of `encodeAffineIfSubgroup` on canonical coordinates `(Q.x.val, Q.y.val)`
of an affine `Ed25519Point`: succeeds iff `Q ∈ Ed25519Subgroup`, returning
`encodeBits (ed25519SubgroupEquivRistretto ⟨Q, hQ⟩)`. -/
theorem encodeAffineIfSubgroup_eq_some_iff (Q : Ed25519Point) (w : List Bool) :
    encodeAffineIfSubgroup (Q.x.val, Q.y.val) = some w ↔
      ∃ hQ : Q ∈ AddSubgroup.zmultiples Ed25519.basePoint,
        w = encodeBits (ed25519SubgroupEquivRistretto ⟨Q, hQ⟩) := by
  have hrep : (extOfAffine Q).Represents Q := extOfAffine_represents Q
  have hmul_rep := extScalarMulBits_represents ell25519_lt_two_pow_253 hrep
  have heq_iff :
      extEq (extScalarMulBits 253 ell25519 (extOfAffine Q)) extZero = true ↔
        Q ∈ AddSubgroup.zmultiples Ed25519.basePoint := by
    rw [extEq_iff_eq hmul_rep extZero_represents, mem_ed25519Subgroup_iff]
  change (if extEq (extScalarMulBits 253 ell25519 (extOfAffine Q)) extZero = true then
      some (Cslib.BitString.lowBits 256 (encodeExtNat (extOfAffine Q))) else none) = some w ↔ _
  split_ifs with hchk
  · have hQ : Q ∈ AddSubgroup.zmultiples Ed25519.basePoint := heq_iff.mp hchk
    simp only [Option.some.injEq]
    constructor
    · intro hw
      refine ⟨hQ, hw.symm.trans ?_⟩
      rw [encodeBits, ed25519SubgroupEquivRistretto_apply, encodeField_quotientMk, encodePointNat]
    · rintro ⟨_, rfl⟩
      rw [encodeBits, ed25519SubgroupEquivRistretto_apply, encodeField_quotientMk, encodePointNat]
  · constructor
    · intro h
      cases h
    · rintro ⟨hQ, _⟩
      exact absurd (heq_iff.mpr hQ) hchk

private lemma polyTime_encodeAffineIfSubgroup_aux
    (enc : ExtPoint → ℕ)
    (loop : ℕ → ExtPoint → ExtPoint → ExtPoint) (z0 : ExtPoint)
    (hloop : ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        extToTuple (loop p.1 (extOfTuple p.2.1) (extOfTuple p.2.2)))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple)
    (henc : ComputableInPolyTime (fun t => enc (extOfTuple t)) encExtTuple encNat) :
    ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        let E : ExtPoint := ⟨q.1, q.2, 1, fpMul q.1 q.2⟩
        if extEq (loop ell25519 z0 E) z0 then
          some (Cslib.BitString.lowBits 256 (enc E))
        else none)
      (encProd encNat encNat) (encSilentOption encBits) := by
  have hE : ComputableInPolyTime (fun q : ℕ × ℕ => (q.1, q.2, 1, fpMul q.1 q.2))
      (encProd encNat encNat) encExtTuple :=
    pt_extTuple (by polytime) (by polytime) (.const 1) (pt_fpMul (by polytime) (by polytime))
  have hmul : ComputableInPolyTime
      (fun q : ℕ × ℕ => extToTuple (loop ell25519 z0 ⟨q.1, q.2, 1, fpMul q.1 q.2⟩))
      (encProd encNat encNat) encExtTuple :=
    (hloop.comp ((ComputableInPolyTime.const ell25519).prod
      ((ComputableInPolyTime.const (extToTuple z0)).prod hE))).of_enc_eq fun q =>
        congrArg (fun E => encExtTuple (extToTuple E))
          (congrArg₂ (loop ell25519) (extOfTuple_extToTuple z0).symm rfl)
  have hchk_fn : ComputableInPolyTime
      (fun t : ExtTuple =>
        decide (fpMul t.1 z0.Z = fpMul z0.X t.2.2.1) &&
          decide (fpMul t.2.1 z0.Z = fpMul z0.Y t.2.2.1))
      encExtTuple encBool := by polytime [fpMul]
  have hchk : ComputableInPolyTime
      (fun q : ℕ × ℕ => extEq (loop ell25519 z0 ⟨q.1, q.2, 1, fpMul q.1 q.2⟩) z0)
      (encProd encNat encNat) encBool :=
    (hchk_fn.comp hmul).of_enc_eq fun q => by
      simp only [Function.comp_apply, extEq, extToTuple, beq_eq_decide]
  have hbits : ComputableInPolyTime
      (fun q : ℕ × ℕ => Cslib.BitString.lowBits 256 (enc ⟨q.1, q.2, 1, fpMul q.1 q.2⟩))
      (encProd encNat encNat) encBits :=
    (pt_lowBits_const 256 (henc.comp hE)).of_enc_eq fun _ => rfl
  exact (hchk.ite' ((ComputableInPolyTime.optionSome encBits).comp hbits)
    (.const none)).of_enc_eq fun _ => rfl

/-- `encodeAffineIfSubgroup` is computable in polynomial time. -/
theorem computableInPolyTime_encodeAffineIfSubgroup :
    ComputableInPolyTime encodeAffineIfSubgroup
      (encProd encNat encNat) (encSilentOption encBits) :=
  polyTime_encodeAffineIfSubgroup_aux encodeExtNat (extScalarMulLoop 253) extZero
    (computableInPolyTime_extScalarMulLoopTuple 253) computableInPolyTime_encodeExtTuple

end PolyTime

end Cslib.Crypto.Ristretto255

namespace Cslib.Crypto

open Ristretto255 Turing.MultiTapeTM

/-- The `ristretto255` prime-order group instantiated as a `PrimeOrderGroupFamily`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def ristretto255GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := Ed25519.ell25519
  prime_order _ := Ed25519.ell25519_prime
  Carrier _ := RistrettoPoint
  generator _ := generator
  card_carrier _ := natCard_ristrettoPoint
  generator_ne_zero _ := generator_ne_zero
  encode _ := encodeBits
  encode_injective _ := encodeBits_injective
  add := addBits
  add_encode _ := addBits_encodeBits
  smul := smulBits
  smul_encode _ := smulBits_encodeBits
  computableInPolyTime_order := ComputableInPolyTime.const Ed25519.ell25519
  computableInPolyTime_generator := ComputableInPolyTime.const (encodeBits generator)
  computableInPolyTime_add := computableInPolyTime_addBits
  computableInPolyTime_smul := computableInPolyTime_smulBits

/-- The `ristretto255` prime-order group instantiated as a `DecodablePrimeOrderGroupFamily`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def ristretto255DecodableGroupFamily : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := ristretto255GroupFamily
  decode _ := decodeBits
  decode_encode _ := decodeBits_encodeBits
  encode_eq_of_decode_eq_some := encodeBits_eq_of_decodeBits_eq_some
  computableInPolyTime_isElem :=
    computableInPolyTime_isElemBits.of_enc_eq fun p =>
      congrArg encBool (isSome_decodeBits_eq_isElemBits p)

end Cslib.Crypto
