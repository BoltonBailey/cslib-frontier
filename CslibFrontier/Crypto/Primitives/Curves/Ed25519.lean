/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519.Group
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.GroupTheory.CofactorTorsion
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ed25519 subgroup order, canonical codec, and digital signature scheme

This module builds on `CslibFrontier.Crypto.Primitives.Curves.Ed25519.Group` to formalize the
prime-order subgroup `Ed25519Subgroup` of order `ell25519`, the full curve order `8 * ell25519`
via Hasse's bound (`natCard_ed25519Point`), RFC 8032 canonical 32-byte point encoding/decoding
(`encodePoint`, `decodePoint`, `decodePoint_encodePoint`, `encodePoint_of_decodePoint_eq_some`),
and RFC 8032 Ed25519 `keygen`, `sign`, and cofactored `verify` with honest verification correctness
(`verify_sign`).

## Main definitions

* `Cslib.Crypto.Ed25519.ell25519`, `Cslib.Crypto.Ed25519.basePoint`,
  `Cslib.Crypto.Ed25519.Ed25519Subgroup`: prime subgroup order, canonical base point, and cyclic
  subgroup.
* `Cslib.Crypto.Ed25519.encodePoint`, `Cslib.Crypto.Ed25519.decodePoint`: RFC 8032 Section 5.1.2–3
  canonical 32-byte point encoding and decoding.
* `Cslib.Crypto.Ed25519.keygen`, `Cslib.Crypto.Ed25519.sign`, `Cslib.Crypto.Ed25519.verify`:
  RFC 8032 Sections 5.1.5–5.1.7 Ed25519 key generation, signing, and cofactored verification.

## Main results

* `Cslib.Crypto.Ed25519.ell25519_prime`, `Cslib.Crypto.Ed25519.ell25519_smul_basePoint`,
  `Cslib.Crypto.Ed25519.natCard_ed25519Subgroup`, `Cslib.Crypto.Ed25519.natCard_ed25519Point`,
  `Cslib.Crypto.Ed25519.mem_ed25519Subgroup_iff`: Pratt-certified subgroup primality, exact curve
  order `8 * ell25519`, and `ell25519`-torsion characterization of `Ed25519Subgroup`.
* `Cslib.Crypto.Ed25519.x25519_dh_ne_allZero`: honest clamped X25519 scalars never produce
  `Curve25519.allZero32` on honest keys.
* `Cslib.Crypto.Ed25519.decodePoint_encodePoint`,
  `Cslib.Crypto.Ed25519.encodePoint_of_decodePoint_eq_some`: round-trip and canonicality laws for
  RFC 8032 point compression.
* `Cslib.Crypto.Ed25519.verify_sign`: honest Ed25519 signature verification correctness.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Section 4.1 (with
  [Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)).
-/

public section

namespace Cslib.Crypto.Ed25519

open Cslib.Crypto Cslib.Crypto.Curve25519 WeierstrassCurve

/-! ### Prime order `ell25519`, base point `B`, and exact curve cardinality -/

/-- The Ed25519 prime subgroup order `L = 2 ^ 252 + 27742317777372353535851937790883648493`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def ell25519 : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

/-- 48-step Pratt primality certificate for `ell25519`. -/
private def ell25519PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨11, 2, [2, 5]⟩, ⟨23, 5, [2, 11]⟩,
    ⟨47, 5, [2, 23]⟩, ⟨34123, 2, [2, 3, 11, 11, 47]⟩, ⟨409477, 2, [2, 2, 3, 34123]⟩,
    ⟨14741173, 2, [2, 2, 3, 3, 409477]⟩, ⟨58964693, 2, [2, 2, 14741173]⟩,
    ⟨7, 3, [2, 3]⟩, ⟨17, 3, [2, 2, 2, 2]⟩, ⟨43, 3, [2, 3, 7]⟩,
    ⟨30703, 3, [2, 3, 7, 17, 43]⟩, ⟨13, 2, [2, 2, 3]⟩, ⟨79, 3, [2, 3, 13]⟩,
    ⟨41081, 3, [2, 2, 2, 5, 13, 79]⟩, ⟨82163, 2, [2, 41081]⟩, ⟨67, 2, [2, 3, 11]⟩,
    ⟨22111, 6, [2, 3, 5, 11, 67]⟩, ⟨132667, 5, [2, 3, 22111]⟩, ⟨41, 6, [2, 2, 2, 5]⟩,
    ⟨1723, 3, [2, 3, 7, 41]⟩, ⟨17231, 13, [2, 5, 1723]⟩, ⟨137849, 3, [2, 2, 2, 17231]⟩,
    ⟨3044861653679985063343, 5, [2, 3, 11, 30703, 82163, 132667, 137849]⟩,
    ⟨198211423230930754013084525763697, 5,
      [2, 2, 2, 2, 3, 23, 58964693, 3044861653679985063343]⟩,
    ⟨269, 2, [2, 2, 67]⟩, ⟨73, 5, [2, 2, 2, 3, 3]⟩, ⟨307, 5, [2, 3, 3, 17]⟩,
    ⟨113, 3, [2, 2, 2, 2, 7]⟩, ⟨2939, 2, [2, 13, 113]⟩, ⟨5879, 11, [2, 2939]⟩,
    ⟨292386187, 2, [2, 3, 3, 3, 3, 307, 5879]⟩, ⟨213441916511, 13, [2, 5, 73, 292386187]⟩,
    ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩, ⟨19, 2, [2, 3, 3]⟩, ⟨2851, 2, [2, 3, 5, 5, 19]⟩,
    ⟨3797, 2, [2, 2, 13, 73]⟩, ⟨531581, 2, [2, 2, 5, 7, 3797]⟩,
    ⟨2551, 6, [2, 3, 5, 5, 17]⟩, ⟨1224481, 13, [2, 2, 2, 2, 2, 3, 5, 2551]⟩,
    ⟨1257559732178653, 2, [2, 2, 3, 7, 23, 531581, 1224481]⟩,
    ⟨4434155615661930479, 17, [2, 41, 43, 1257559732178653]⟩,
    ⟨172054593956031949258510691, 2, [2, 5, 1361, 2851, 4434155615661930479]⟩,
    ⟨19757330305831588566944191468367130476339, 2,
      [2, 269, 213441916511, 172054593956031949258510691]⟩,
    ⟨276602624281642239937218680557139826668747, 2,
      [2, 7, 19757330305831588566944191468367130476339]⟩,
    ⟨7237005577332262213973186563042994240857116359379907606001950938285454250989, 2,
      [2, 2, 3, 11, 198211423230930754013084525763697,
        276602624281642239937218680557139826668747]⟩ ]

/-- Kernel-verified primality of `ell25519` via `Cslib.Pratt`. -/
theorem ell25519_prime : Nat.Prime ell25519 :=
  Cslib.Pratt.prime_of_certifies (cert := ell25519PrattCert) (by decide +kernel)

/-- `Fact` instance for primality of `ell25519`. -/
instance instFactPrimeEll25519 : Fact ell25519.Prime := ⟨ell25519_prime⟩

/-- `NeZero` instance for `ell25519`. -/
instance instNeZeroEll25519 : NeZero ell25519 := ⟨ell25519_prime.ne_zero⟩

/-- `ell25519 < 2 ^ 253`. -/
theorem ell25519_lt_two_pow_253 : ell25519 < 2 ^ 253 := by decide

/-- The canonical Ed25519 base point `x`-coordinate ([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePointXNat : ℕ :=
  15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- The canonical Ed25519 base point `y`-coordinate `4 / 5 mod p25519`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePointYNat : ℕ :=
  46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- `basePointY = 4 / 5` in `Fp25519`. -/
theorem basePointY_eq_four_div_five : (basePointYNat : Fp25519) = 4 / 5 := by
  have h5 : (5 : Fp25519) ≠ 0 := by
    intro h
    have hd := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 5 p25519).mp h)
    exact absurd hd (by decide)
  rw [eq_div_iff h5]
  have hmod : (basePointYNat * 5) % p25519 = 4 % p25519 := by decide +kernel
  exact_mod_cast (natCast_fp25519_eq_iff _ _).mpr hmod

/-- `basePointX` is positive (even). -/
theorem basePointX_even : (basePointXNat : Fp25519).val % 2 = 0 := by decide +kernel

/-- `(basePointXNat, basePointYNat)` lies on `edwards25519`. -/
theorem basePoint_equation : Equation (basePointXNat : Fp25519) (basePointYNat : Fp25519) := by
  simp only [Equation, d25519]
  have hmod : (basePointYNat ^ 2) % p25519 =
      (basePointXNat ^ 2 + 1 + d25519Nat * basePointXNat ^ 2 * basePointYNat ^ 2) % p25519 := by
    decide +kernel
  have hcast : ((basePointYNat ^ 2 : ℕ) : Fp25519) =
      ((basePointXNat ^ 2 + 1 + d25519Nat * basePointXNat ^ 2 * basePointYNat ^ 2 : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  push_cast at hcast
  linear_combination hcast

/-- The canonical Ed25519 base point `B` ([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePoint : Ed25519Point :=
  ⟨(basePointXNat : Fp25519), (basePointYNat : Fp25519), basePoint_equation⟩

/-- Extended coordinates of the canonical Ed25519 base point `B`. -/
@[expose] def extBasePoint : ExtPoint :=
  ⟨basePointXNat, basePointYNat, 1, fpMul basePointXNat basePointYNat⟩

/-- `extBasePoint` represents `basePoint`. -/
theorem extBasePoint_represents : extBasePoint.Represents basePoint := by
  have hx : (basePointXNat : Fp25519).val = basePointXNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : basePointXNat < p25519)]
  have hy : (basePointYNat : Fp25519).val = basePointYNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : basePointYNat < p25519)]
  simpa [extBasePoint, extOfAffine, basePoint, hx, hy] using extOfAffine_represents basePoint

/-- `basePoint ≠ 0`. -/
theorem basePoint_ne_zero : basePoint ≠ 0 := by
  intro h
  have hx := congrArg Ed25519Point.x h
  simp only [basePoint, zero_x] at hx
  have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp hx)
  exact absurd hmod (by decide)

/-- The birational isomorphism sends `Ed25519.basePoint` to `Curve25519.basePointWeierstrass`
([LangleyHamburgTurner2016], Section 4.1, as corrected by
[RFC 7748 Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)). -/
theorem toWeierstrass_basePoint :
    toWeierstrassAddEquiv basePoint = Curve25519.basePointWeierstrass := by
  change toWeierstrass basePoint = Curve25519.basePointWeierstrass
  have hy : (basePointYNat : Fp25519) ≠ 1 := by
    intro h
    have hmod := (natCast_fp25519_eq_iff basePointYNat 1).mp h
    exact absurd hmod (by decide)
  have hx : (basePointXNat : Fp25519) ≠ 0 := by
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp h)
    exact absurd hmod (by decide)
  simp only [toWeierstrass, basePoint, hy, hx, ↓reduceDIte, Curve25519.basePointWeierstrass,
    Affine.Point.some.injEq]
  have h1my : 1 - (basePointYNat : Fp25519) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu : (1 + (basePointYNat : Fp25519)) / (1 - (basePointYNat : Fp25519)) =
      (basePointU : Fp25519) := by
    rw [div_eq_iff h1my, basePointY_eq_four_div_five]
    have h5 : (5 : Fp25519) ≠ 0 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 5 p25519).mp h)) (by decide)
    simp only [basePointU, Nat.cast_ofNat]
    field_simp [h5]
    ring
  refine ⟨hu, ?_⟩
  rw [hu, div_eq_iff hx]
  have hmod : (birationalCNat * basePointU) % p25519 =
      (basePointV * basePointXNat) % p25519 := by decide +kernel
  have hcast : ((birationalCNat * basePointU : ℕ) : Fp25519) =
      ((basePointV * basePointXNat : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  simpa [birationalC] using hcast

-- Regression check for RFC 7748 Errata ID 4730 post-erratum `basePointV` and `birationalCNat`.
private example :
    basePointV =
      43114425171068552920764898935933967039370386198203806730763910166200978582548 ∧
    birationalCNat =
      6853475219497561581579357271197624642482790079785650197046958215289687604742 ∧
    basePointV < p25519 ∧ birationalCNat < p25519 ∧ birationalCNat % 2 = 0 ∧
    (birationalCNat * basePointU) % p25519 = (basePointV * basePointXNat) % p25519 := by
  decide +kernel

/-- Kernel-checked base-point order equation `ell25519 • basePoint = 0`. -/
theorem ell25519_smul_basePoint : ell25519 • basePoint = 0 := by
  have hrep := extScalarMulBits_represents (bits := 253) (k := ell25519)
    ell25519_lt_two_pow_253 extBasePoint_represents
  exact (extEq_iff_eq hrep extZero_represents).mp (by decide +kernel)

/-- The additive order of `basePoint` is `ell25519`. -/
theorem addOrderOf_basePoint : addOrderOf basePoint = ell25519 :=
  addOrderOf_eq_prime ell25519_smul_basePoint basePoint_ne_zero

/-- The prime-order cyclic subgroup `⟨B⟩ ⊆ Ed25519Point`. -/
abbrev Ed25519Subgroup : Type := AddSubgroup.zmultiples basePoint

/-- Every element of `Ed25519Subgroup` is annihilated by `ell25519`. -/
theorem ell25519_smul_subgroup (P : Ed25519Subgroup) : ell25519 • P = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp P.property
  apply Subtype.ext
  change ell25519 • (P : Ed25519Point) = 0
  rw [← hk, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
    ell25519_smul_basePoint, zsmul_zero]

/-- `Ed25519Subgroup` is a `ZMod ell25519`-module. -/
instance instModuleZModEd25519Subgroup : Module (ZMod ell25519) Ed25519Subgroup :=
  AddCommMonoid.zmodModule ell25519_smul_subgroup

/-- The cardinality of `Ed25519Subgroup` is `ell25519`. -/
theorem natCard_ed25519Subgroup : Nat.card Ed25519Subgroup = ell25519 := by
  rw [Nat.card_zmultiples, addOrderOf_basePoint]

/-- Exact group order of `edwards25519` over `Fp25519`: `#Ed25519(Fp25519) = 8 * ell25519`,
proved via Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`). -/
theorem natCard_ed25519Point : Nat.card Ed25519Point = 8 * ell25519 := by
  have hcard_eq : Nat.card Ed25519Point = Nat.card curve25519.toWeierstrass.toAffine.Point :=
    Nat.card_congr toWeierstrassAddEquiv.toEquiv
  have h4 : 4 ∣ Nat.card Ed25519Point := by
    rw [hcard_eq]
    exact curve25519.four_dvd_natCard_toWeierstrass_point (by
      rw [ringChar_fp25519]
      decide)
  have hell : ell25519 ∣ Nat.card Ed25519Point := by
    rw [← addOrderOf_basePoint]
    exact addOrderOf_dvd_natCard basePoint
  have hcop : Nat.Coprime 4 ell25519 := by
    have hodd : ¬ (2 ∣ ell25519) := by decide
    have h2 : Nat.Coprime 2 ell25519 := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd
    simpa [show (4 : ℕ) = 2 ^ 2 by rfl] using h2.pow_left 2
  have h4ell : 4 * ell25519 ∣ Nat.card Ed25519Point := hcop.mul_dvd_of_dvd_of_dvd h4 hell
  obtain ⟨k, hk⟩ := h4ell
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound curve25519.toWeierstrass
  rw [ZMod.card, ← hcard_eq, hk] at hhasse
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    have h0 : Nat.card Ed25519Point = 0 := by rw [hk, hk0, mul_zero]
    have hpos : 0 < Nat.card Ed25519Point := Nat.card_pos
    omega
  have hk_ge_two : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hbad : ¬ (((4 * ell25519 * 1 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤ 4 * (p25519 : ℤ) := by
      decide +kernel
    exact hbad hhasse
  have hk_le_two : k ≤ 2 := by
    by_contra hgt
    have hk3 : 3 ≤ k := by omega
    have hdiff : ((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1) ≤
        ((4 * ell25519 * k : ℕ) : ℤ) - ((p25519 : ℤ) + 1) := by
      have : 4 * ell25519 * 3 ≤ 4 * ell25519 * k := Nat.mul_le_mul_left _ hk3
      omega
    have hpos3 : (0 : ℤ) ≤ ((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1) := by decide +kernel
    have hsq : (((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤
        (((4 * ell25519 * k : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 := by
      nlinarith
    have hbad : ¬ (((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤
        4 * (p25519 : ℤ) := by decide +kernel
    exact hbad (le_trans hsq hhasse)
  have hk2 : k = 2 := by omega
  rw [hk, hk2]
  ring

/-- Every point on `edwards25519` is annihilated by `8 * ell25519`. -/
theorem eight_mul_ell25519_smul (P : Ed25519Point) : (8 * ell25519) • P = 0 := by
  rw [← natCard_ed25519Point]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P)

/-! ### RFC 8032 Sections 5.1.2–5.1.3 canonical 32-byte point encoding and decoding -/

/-- Encode an `Ed25519Point` as 32 little-endian bytes: the 255-bit `y`-coordinate with the least
significant bit of `x` stored in bit 255 ([JosefssonLiusvaara2017], Section 5.1.2). -/
@[expose] def encodePoint (P : Ed25519Point) : List Byte :=
  natToBytesLE 32 (P.y.val + (P.x.val % 2) * 2 ^ 255)

/-- `encodePoint P` always has length `32`. -/
@[simp, scoped grind =] theorem length_encodePoint (P : Ed25519Point) :
    (encodePoint P).length = 32 :=
  length_natToBytesLE 32 _

/-- Exponent `(p25519 - 5) / 8` used in RFC 8032 Section 5.1.3 square-root recovery. -/
@[expose] def decodeExp : ℕ := (p25519 - 5) / 8

/-- Algebraic identity for the RFC 8032 / RFC 9496 square-root candidate
`c = u v³ (u v⁷)^((p - 5) / 8)`: `v c² = u (u v⁷)^((p - 1) / 4)`. -/
theorem sqrtRatioCand_mul_sq (u v : Fp25519) :
    v * (u * v ^ 3 * (u * v ^ 7) ^ decodeExp) ^ 2 =
      u * (u * v ^ 7) ^ ((p25519 - 1) / 4) := by
  have hexp : 2 * decodeExp + 1 = (p25519 - 1) / 4 := by decide
  conv_rhs => rw [← hexp, pow_succ, pow_mul]
  ring

/-- Decode a 32-byte RFC 8032 point encoding into an `Ed25519Point`, rejecting wrong lengths,
non-canonical `y ≥ p25519`, non-square `x²`, and negative zero `(x = 0, sign = 1)`
([JosefssonLiusvaara2017], Section 5.1.3). -/
@[expose] def decodePoint (bs : List Byte) : Option Ed25519Point :=
  if bs.length != 32 then none
  else
    let n := bytesToNatLE bs
    let xSign := n / 2 ^ 255
    let yNat := n % 2 ^ 255
    if _hy : p25519 ≤ yNat then none
    else
      let ySq := fpSq yNat
      let u := fpSub ySq 1
      let v := fpAdd (fpMul d25519Nat ySq) 1
      let v3 := fpPow v 3
      let v7 := fpMul (fpMul v3 v3) v
      let xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
      let vx2 := fpMul v (fpSq xCand)
      let finish (xR : ℕ) (heq : Equation (xR : Fp25519) (yNat : Fp25519)) : Option Ed25519Point :=
        if xR = 0 && xSign = 1 then none
        else
          let xFinal := if xR % 2 != xSign then fpSub 0 xR else xR
          some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
            dsimp only [xFinal]
            split_ifs
            · simpa only [Equation, natCast_fpSub, Nat.cast_zero, zero_sub, neg_sq] using heq
            · exact heq⟩
      if h1 : vx2 = u then
        finish xCand (by
          have hcast : ((vx2 : ℕ) : Fp25519) = (u : Fp25519) := congrArg Nat.cast h1
          simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpSub, natCast_fpAdd,
            Nat.cast_one] at hcast
          simp only [Equation, d25519]
          linear_combination -hcast)
      else if h2 : vx2 = fpSub 0 u then
        finish (fpMul xCand sqrtMinusOneNat) (by
          have hcast : ((vx2 : ℕ) : Fp25519) = ((fpSub 0 u : ℕ) : Fp25519) :=
            congrArg Nat.cast h2
          simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpSub, natCast_fpAdd,
            Nat.cast_zero, Nat.cast_one, zero_sub] at hcast
          have hsq_i : (sqrtMinusOneNat : Fp25519) ^ 2 = -1 := sqrtMinusOne_sq
          simp only [Equation, natCast_fpMul, mul_pow, d25519]
          linear_combination hcast -
            (((d25519Nat : Fp25519) * (yNat : Fp25519) ^ 2 + 1) * (xCand : Fp25519) ^ 2) * hsq_i)
      else none

/-- Round-trip law for RFC 8032 point compression: decoding an encoded `Ed25519Point` always
recovers the exact point. -/
@[simp, scoped grind =] theorem decodePoint_encodePoint (P : Ed25519Point) :
    decodePoint (encodePoint P) = some P := by
  have hy_255 : P.y.val < 2 ^ 255 := lt_trans P.y.val_lt p25519_lt_two_pow_255
  have hdec_n : bytesToNatLE (encodePoint P) = P.y.val + (P.x.val % 2) * 2 ^ 255 := by
    have hsign_lt : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [encodePoint, bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (P.y.val + (P.x.val % 2) * 2 ^ 255) / 2 ^ 255 = P.x.val % 2 := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hy_255, Nat.zero_add]
  have hmod : (P.y.val + (P.x.val % 2) * 2 ^ 255) % 2 ^ 255 = P.y.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_255]
  have heq : (d25519 * P.y ^ 2 + 1) * P.x ^ 2 = P.y ^ 2 - 1 := by
    have hP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
    linear_combination -hP
  have hv_ne : d25519 * P.y ^ 2 + 1 ≠ 0 := d25519_mul_sq_add_one_ne_zero P.y
  set ySq := fpSq P.y.val
  set u := fpSub ySq 1
  set v := fpAdd (fpMul d25519Nat ySq) 1
  set v3 := fpPow v 3
  set v7 := fpMul (fpMul v3 v3) v
  set xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
  set vx2 := fpMul v (fpSq xCand)
  have hu_cast : (u : Fp25519) = P.y ^ 2 - 1 := by
    simp only [u, ySq, natCast_fpSub, natCast_fpSq, ZMod.natCast_zmod_val, Nat.cast_one]
  have hv_cast : (v : Fp25519) = d25519 * P.y ^ 2 + 1 := by
    simp only [v, ySq, natCast_fpAdd, natCast_fpMul, natCast_fpSq, ZMod.natCast_zmod_val,
      Nat.cast_one, d25519]
  have hfin : ∀ (xR : ℕ) (_ : xR < p25519) (heqF),
      (v : Fp25519) * (xR : Fp25519) ^ 2 = (u : Fp25519) →
      (if xR = 0 && P.x.val % 2 = 1 then none
        else some ⟨((if xR % 2 != P.x.val % 2 then fpSub 0 xR else xR : ℕ) : Fp25519),
          (P.y.val : Fp25519), heqF⟩) = some P := by
    intro xR hxR heqF hvx_u
    have hxR_pm : (xR : Fp25519) = P.x ∨ (xR : Fp25519) = -P.x :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (hv_cast ▸ hv_ne)
        (by rw [hvx_u, hu_cast, hv_cast, heq]))
    have hxR_val : (xR : Fp25519).val = xR := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR]
    split
    · rename_i hbad
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
      have hPx0 : P.x = 0 :=
        hxR_pm.elim (fun h => (hbad.1 ▸ h).symm) (fun h => neg_eq_zero.mp (hbad.1 ▸ h).symm)
      simp [hPx0] at hbad
    · apply congrArg some
      refine Ed25519Point.ext ?_ (ZMod.natCast_zmod_val P.y)
      dsimp only
      rcases hxR_pm with h | h
      · have hval : xR = P.x.val := hxR_val ▸ congrArg ZMod.val h
        simp only [hval, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]
      · by_cases hPx0 : P.x = 0
        · simp [hxR_val ▸ congrArg ZMod.val h, hPx0]
        · have hval : xR = (-P.x).val := hxR_val ▸ congrArg ZMod.val h
          rw [hval, neg_val_parity_fp25519 hPx0,
            bne_iff_ne.mpr (by omega : 1 - P.x.val % 2 ≠ P.x.val % 2)]
          simp only [↓reduceIte, natCast_fpSub, Nat.cast_zero, zero_sub, ← hval, h, neg_neg]
  unfold decodePoint
  simp only [length_encodePoint, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdec_n, hdiv,
    hmod, not_le.mpr P.y.val_lt, ↓reduceDIte]
  split
  · rename_i h1
    exact hfin xCand (fpMul_lt _ _) _ (by
      simpa only [natCast_fpMul, natCast_fpSq] using
        (congrArg Nat.cast h1 : ((fpMul v (fpSq xCand) : ℕ) : Fp25519) = (u : Fp25519)))
  · rename_i h1
    have hPx0 : P.x ≠ 0 := fun hPx => h1 (show vx2 = u by
      have hu0 : u = 0 := by
        have := congrArg ZMod.val (show (u : Fp25519) = 0 by
          rw [hu_cast, ← heq, hPx, zero_pow two_ne_zero, mul_zero])
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpSub_lt _ _), ZMod.val_zero] at this
      simp only [vx2, xCand, hu0, fpMul, fpSq, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero])
    have hvx2_cast : (vx2 : Fp25519) =
        (u : Fp25519) * ((v : Fp25519) ^ 4 * P.x) ^ ((p25519 - 1) / 2) := by
      have hv7_cast : (v7 : Fp25519) = (v : Fp25519) ^ 7 := by
        simp only [v7, v3, natCast_fpMul, natCast_fpPow]
        ring
      have hsq : (vx2 : Fp25519) =
          (u : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 7) ^ ((p25519 - 1) / 4) := by
        simpa only [vx2, xCand, v3, hv7_cast, natCast_fpMul, natCast_fpSq, natCast_fpPow] using
          sqrtRatioCand_mul_sq (u : Fp25519) (v : Fp25519)
      rw [hsq, show (u : Fp25519) * (v : Fp25519) ^ 7 = ((v : Fp25519) ^ 4 * P.x) ^ 2 by
          rw [hu_cast, hv_cast, ← heq]
          ring,
        ← pow_mul, show 2 * ((p25519 - 1) / 4) = (p25519 - 1) / 2 by decide]
    have hm1 : ((v : Fp25519) ^ 4 * P.x) ^ ((p25519 - 1) / 2) = -1 :=
      (sq_eq_one_iff.mp (by
        rw [← pow_mul, show (p25519 - 1) / 2 * 2 = p25519 - 1 by decide]
        exact ZMod.pow_card_sub_one_eq_one
          (mul_ne_zero (pow_ne_zero 4 (hv_cast ▸ hv_ne)) hPx0))).resolve_left fun h => h1 (by
        have := (natCast_fp25519_eq_iff vx2 u).mp (by rwa [h, mul_one] at hvx2_cast)
        rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this)
    rw [hm1, mul_neg_one] at hvx2_cast
    have h2 : vx2 = fpSub 0 u := by
      have := (natCast_fp25519_eq_iff vx2 (fpSub 0 u)).mp
        (by simpa only [natCast_fpSub, Nat.cast_zero, zero_sub] using hvx2_cast)
      rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this
    split
    · refine hfin (fpMul xCand sqrtMinusOneNat) (fpMul_lt _ _) _ ?_
      simp only [vx2, natCast_fpMul, natCast_fpSq] at hvx2_cast
      simp only [natCast_fpMul, mul_pow, show (sqrtMinusOneNat : Fp25519) = sqrtMinusOne from rfl]
      linear_combination (v : Fp25519) * (xCand : Fp25519) ^ 2 * sqrtMinusOne_sq - hvx2_cast
    · exact absurd h2 ‹_›

/-- Canonicality of RFC 8032 point decoding: `decodePoint` accepts only the unique canonical
encoding `encodePoint P`. -/
theorem encodePoint_of_decodePoint_eq_some {bs : List Byte} {P : Ed25519Point}
    (h : decodePoint bs = some P) : encodePoint P = bs := by
  unfold decodePoint at h
  split at h
  · cases h
  · rename_i hlen
    simp only [bne_iff_ne, ne_eq, not_not] at hlen
    dsimp only at h
    split at h
    · cases h
    · rename_i hy
      have hfin : ∀ {xR : ℕ} (hxR_lt : xR < p25519)
          (heqF : Equation ((if xR % 2 != bytesToNatLE bs / 2 ^ 255 then fpSub 0 xR else xR : ℕ) :
            Fp25519) ((bytesToNatLE bs % 2 ^ 255 : ℕ) : Fp25519)),
          (if xR = 0 && bytesToNatLE bs / 2 ^ 255 = 1 then none
            else some ⟨((if xR % 2 != bytesToNatLE bs / 2 ^ 255 then fpSub 0 xR else xR : ℕ) :
              Fp25519), ((bytesToNatLE bs % 2 ^ 255 : ℕ) : Fp25519), heqF⟩) = some P →
          encodePoint P = bs := by
        intro xR hxR_lt heqF hf
        split at hf
        · cases hf
        · rename_i hneg
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hneg
          simp only [Option.some.injEq] at hf
          have hlt_pow : bytesToNatLE bs < 256 ^ 32 := by
            simpa only [hlen] using bytesToNatLE_lt_pow bs
          have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
          have hsign_lt : bytesToNatLE bs / 2 ^ 255 < 2 := by omega
          have hy_val : ((bytesToNatLE bs % 2 ^ 255 : ℕ) : Fp25519).val =
              bytesToNatLE bs % 2 ^ 255 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hx_par :
              (((if xR % 2 != bytesToNatLE bs / 2 ^ 255 then fpSub 0 xR else xR : ℕ) :
                Fp25519)).val % 2 = bytesToNatLE bs / 2 ^ 255 := by
            split_ifs with hpar
            · have hne0 : xR ≠ 0 := fun h0 => hneg h0 (by
                simp only [h0, Nat.zero_mod, bne_iff_ne, ne_eq] at hpar; omega)
              have hlt_sub : p25519 - xR < p25519 := by omega
              rw [fpSub_zero_val hxR_lt hne0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_sub]
              have hodd : p25519 % 2 = 1 := p25519_odd
              have hne_par : xR % 2 ≠ bytesToNatLE bs / 2 ^ 255 := by
                simpa only [bne_iff_ne, ne_eq] using hpar
              omega
            · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
              simpa only [bne_iff_ne, ne_eq, not_not] using hpar
          have hrecomb : bytesToNatLE bs % 2 ^ 255 + (bytesToNatLE bs / 2 ^ 255) * 2 ^ 255 =
              bytesToNatLE bs := by
            have := Nat.div_add_mod (bytesToNatLE bs) (2 ^ 255); linarith
          rw [encodePoint, ← hf, hy_val, hx_par, hrecomb, ← hlen, natToBytesLE_bytesToNatLE]
      split at h
      · exact hfin (fpMul_lt _ _) _ h
      · split at h
        · exact hfin (fpMul_lt _ _) _ h
        · cases h

/-- Non-canonical `y ≥ p25519` encodings are rejected by `decodePoint`. -/
theorem decodePoint_none_of_y_ge {y sign : ℕ} (hy_ge : p25519 ≤ y) (hy_lt : y < 2 ^ 255) :
    decodePoint (natToBytesLE 32 (y + sign * 2 ^ 255)) = none := by
  have hmod : (y + sign * 2 ^ 255) % 256 ^ 32 % 2 ^ 255 = y := by
    rw [Nat.mod_mod_of_dvd _ ⟨2, by decide⟩, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  unfold decodePoint
  simp only [length_natToBytesLE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    bytesToNatLE_natToBytesLE, hmod, hy_ge, ↓reduceDIte]

/-! ### RFC 8032 Sections 5.1.5–5.1.7 Ed25519 key generation, signing, and verification -/

/-- RFC 8032 Section 5.1.5 Ed25519 public-key derivation from a 32-byte private key seed. -/
@[expose] def keygen (sk : List Byte) : List Byte :=
  let h := SHA2.sha512Bytes sk
  let s := clampScalar (bytesToNatLE (h.take 32))
  let Aext := extScalarMulBits 255 s extBasePoint
  let zInv := fpInv Aext.Z
  let Ax := fpMul Aext.X zInv
  let Ay := fpMul Aext.Y zInv
  natToBytesLE 32 (Ay + (Ax % 2) * 2 ^ 255)

/-- RFC 8032 Section 5.1.6 Ed25519 deterministic signature generation. -/
@[expose] def sign (sk msg : List Byte) : List Byte :=
  let h := SHA2.sha512Bytes sk
  let s := clampScalar (bytesToNatLE (h.take 32))
  let prefixBytes := h.drop 32
  let Aext := extScalarMulBits 255 s extBasePoint
  let AzInv := fpInv Aext.Z
  let pk := natToBytesLE 32 (fpMul Aext.Y AzInv + (fpMul Aext.X AzInv % 2) * 2 ^ 255)
  let r := bytesToNatLE (SHA2.sha512Bytes (prefixBytes ++ msg)) % ell25519
  let Rext := extScalarMulBits 253 r extBasePoint
  let RzInv := fpInv Rext.Z
  let Renc := natToBytesLE 32 (fpMul Rext.Y RzInv + (fpMul Rext.X RzInv % 2) * 2 ^ 255)
  let k := bytesToNatLE (SHA2.sha512Bytes (Renc ++ pk ++ msg)) % ell25519
  let S := (r + k * s) % ell25519
  Renc ++ natToBytesLE 32 S

/-- RFC 8032 Section 5.1.7 Ed25519 cofactored signature verification checking
`[8][S] B = [8] R + [8][k] A'`. -/
@[expose] def verify (pk msg sig : List Byte) : Bool :=
  if pk.length != 32 || sig.length != 64 then false
  else
    match decodePoint pk, decodePoint (sig.take 32) with
    | some A, some R =>
      let S := bytesToNatLE (sig.drop 32)
      if ell25519 ≤ S then false
      else
        let k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
        let lhs := extMul8 (extScalarMulBits 253 S extBasePoint)
        let rhs := extAdd (extMul8 (extOfAffine R))
          (extMul8 (extScalarMulBits 253 k (extOfAffine A)))
        extEq lhs rhs
    | _, _ => false

/-- `keygen sk` always produces a 32-byte public key. -/
@[simp, scoped grind =] theorem length_keygen (sk : List Byte) : (keygen sk).length = 32 :=
  length_natToBytesLE 32 _

/-- `sign sk msg` always produces a 64-byte signature. -/
@[simp, scoped grind =] theorem length_sign (sk msg : List Byte) : (sign sk msg).length = 64 := by
  simp [sign, List.length_append, length_natToBytesLE]

private lemma encodeExt_eq_encodePoint {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    natToBytesLE 32 (fpMul E.Y (fpInv E.Z) + (fpMul E.X (fpInv E.Z) % 2) * 2 ^ 255) =
      encodePoint P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  have hcoord : ∀ {n : ℕ} {a : Fp25519}, (n : Fp25519) = a * (E.Z : Fp25519) →
      fpMul n (fpInv E.Z) = a.val := by
    intro n a hn
    have hcast : ((fpMul n (fpInv E.Z) : ℕ) : Fp25519) = a := by
      simp [hn, mul_inv_cancel_right₀ hZ]
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at this
  rw [hcoord hX, hcoord hY]
  rfl

/-- In `verify`, reducing the SHA-512 challenge `k` modulo `ell25519` agrees with the unreduced
512-bit challenge `k` in RFC 8032 Section 5.1.7 because `8 * ell25519` annihilates every point on
`edwards25519`. -/
theorem eight_smul_mod_ell25519 (k : ℕ) (P : Ed25519Point) :
    8 • ((k % ell25519) • P) = 8 • (k • P) := by
  have hdiv := Nat.div_add_mod k ell25519
  symm
  calc 8 • (k • P)
      = 8 • ((ell25519 * (k / ell25519) + k % ell25519) • P) := by rw [hdiv]
    _ = (k / ell25519) • ((8 * ell25519) • P) + 8 • ((k % ell25519) • P) := by
          rw [add_nsmul, smul_add, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
          congr 2
          ring
    _ = 8 • ((k % ell25519) • P) := by rw [eight_mul_ell25519_smul, smul_zero, zero_add]

/-- **Ed25519 verification correctness**: every signature produced by `sign sk msg` verifies
under `keygen sk` and `msg` ([JosefssonLiusvaara2017], Section 5.1.7). -/
theorem verify_sign (sk msg : List Byte) : verify (keygen sk) msg (sign sk msg) = true := by
  set h := SHA2.sha512Bytes sk
  set s := clampScalar (bytesToNatLE (h.take 32))
  set prefixBytes := h.drop 32
  set A : Ed25519Point := s • basePoint
  have hs_lt : s < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hA_rep := extScalarMulBits_represents hs_lt extBasePoint_represents
  have hpk : keygen sk = encodePoint A := encodeExt_eq_encodePoint hA_rep
  have hAenc := encodeExt_eq_encodePoint hA_rep
  change _ = encodePoint A at hAenc
  set r := bytesToNatLE (SHA2.sha512Bytes (prefixBytes ++ msg)) % ell25519
  set R : Ed25519Point := r • basePoint
  have hr_lt : r < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  have hR_rep := extScalarMulBits_represents hr_lt extBasePoint_represents
  have hRenc := encodeExt_eq_encodePoint hR_rep
  change _ = encodePoint R at hRenc
  set k := bytesToNatLE (SHA2.sha512Bytes (encodePoint R ++ encodePoint A ++ msg)) % ell25519
  set S := (r + k * s) % ell25519
  have hsig : sign sk msg = encodePoint R ++ natToBytesLE 32 S := by
    simp only [sign, h, s, prefixBytes, hAenc, r, hRenc, k, S]
  have hsig_take : (sign sk msg).take 32 = encodePoint R := by
    rw [hsig, List.take_left' (length_encodePoint R)]
  have hsig_drop : (sign sk msg).drop 32 = natToBytesLE 32 S := by
    rw [hsig, List.drop_left' (length_encodePoint R)]
  have hS_lt_ell : S < ell25519 := Nat.mod_lt _ ell25519_prime.pos
  have hS_lt_253 : S < 2 ^ 253 := lt_trans hS_lt_ell ell25519_lt_two_pow_253
  have hS_lt_256 : S < 256 ^ 32 := lt_trans hS_lt_253 (by decide)
  have hS_dec : bytesToNatLE (sign sk msg |>.drop 32) = S := by
    rw [hsig_drop, bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hS_lt_256]
  have hk_lt_253 : k < 2 ^ 253 :=
    lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  unfold verify
  rw [hpk]
  simp only [length_encodePoint, length_sign, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hsig_take, decodePoint_encodePoint, hS_dec, not_le.mpr hS_lt_ell]
  change extEq (extMul8 (extScalarMulBits 253 S extBasePoint))
    (extAdd (extMul8 (extOfAffine R))
      (extMul8 (extScalarMulBits 253 k (extOfAffine A)))) = true
  have hlhs_rep : (extMul8 (extScalarMulBits 253 S extBasePoint)).Represents
      (8 • (S • basePoint)) :=
    extMul8_represents (extScalarMulBits_represents hS_lt_253 extBasePoint_represents)
  have hrhs_rep : (extAdd (extMul8 (extOfAffine R))
      (extMul8 (extScalarMulBits 253 k (extOfAffine A)))).Represents
      (8 • R + 8 • (k • A)) :=
    extAdd_represents (extMul8_represents (extOfAffine_represents R))
      (extMul8_represents (extScalarMulBits_represents hk_lt_253 (extOfAffine_represents A)))
  rw [extEq_iff_eq hlhs_rep hrhs_rep]
  have hS_base : S • basePoint = (r + k * s) • basePoint := by
    have hdiv := Nat.div_add_mod (r + k * s) ell25519
    calc S • basePoint
        = (ell25519 * ((r + k * s) / ell25519)) • basePoint + S • basePoint := by
            rw [mul_nsmul, ell25519_smul_basePoint, smul_zero, zero_add]
      _ = (ell25519 * ((r + k * s) / ell25519) + S) • basePoint := (add_nsmul _ _ _).symm
      _ = (r + k * s) • basePoint := by rw [hdiv]
  rw [hS_base, add_nsmul, mul_nsmul', smul_add]

/-! ### Prime-order subgroup torsion characterization and X25519 non-degeneracy -/

/-- An `Ed25519Point` belongs to `Ed25519Subgroup` if and only if it is annihilated by `ell25519`.
-/
theorem mem_ed25519Subgroup_iff (Q : Ed25519Point) :
    Q ∈ AddSubgroup.zmultiples basePoint ↔ ell25519 • Q = 0 :=
  Cslib.GroupTheory.mem_iff_nsmul_eq_zero_of_coprime_index (AddSubgroup.zmultiples basePoint)
    ell25519_prime.ne_zero natCard_ed25519Point natCard_ed25519Subgroup (by decide) Q

/-- RFC 7748 clamped scalars are never divisible by `ell25519`. -/
theorem not_ell25519_dvd_clampScalar (k : ℕ) : ¬ (ell25519 ∣ clampScalar k) := by
  obtain ⟨m, hm, hform⟩ := clampScalar_form k
  have h8 : clampScalar k = 8 * (2 ^ 251 + m) := by
    rw [hform, show (2 ^ 254 : ℕ) = 8 * 2 ^ 251 by decide]
    ring
  rw [h8, ell25519_prime.dvd_mul]
  rintro (hd8 | hdm)
  · exact absurd (Nat.le_of_dvd (by decide) hd8) (by decide)
  · have hpos : 0 < 2 ^ 251 + m := by positivity
    have hlt : 2 ^ 251 + m < ell25519 := by
      have : 2 ^ 251 + 2 ^ 251 < ell25519 := by decide
      omega
    exact absurd (Nat.le_of_dvd hpos hdm) (by omega)

/-- On `Ed25519Point`, the Montgomery `u`-coordinate vanishes if and only if the point is `0` or
`order2Point`. -/
theorem uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 (Q : Ed25519Point) :
    uCoord (toWeierstrass Q) = 0 ↔ Q = 0 ∨ Q = order2Point := by
  constructor
  · intro h
    by_cases hy : Q.y = 1
    · left
      exact Ed25519Point.ext (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow])) hy
    · by_cases hx : Q.x = 0
      · right
        have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        rw [hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul, add_zero] at hEq
        exact Ed25519Point.ext hx ((sq_eq_one_iff.mp hEq).resolve_left hy)
      · exfalso
        simp only [toWeierstrass, hy, hx, ↓reduceDIte, uCoord_some, div_eq_zero_iff] at h
        have hym1 : Q.y = -1 :=
          eq_neg_of_add_eq_zero_right (h.resolve_right (sub_ne_zero.mpr (Ne.symm hy)))
        exact hx (x_eq_zero_of_y_sq_eq_one (by rw [hym1, neg_sq, one_pow]))
  · rintro (rfl | rfl)
    · change uCoord (toWeierstrassAddEquiv 0) = 0
      rw [map_zero, uCoord_zero]
    · have hne : (-1 : Fp25519) ≠ 1 := fun h => two_ne_zero_fp25519 (by linear_combination -h)
      simp [toWeierstrass, order2Point, hne]

/-- Whenever `uCoord (toWeierstrass Q) ≠ 0`, `Q` has `Q.x ≠ 0`, `Q.y ≠ 1`, and its Montgomery
`u`-coordinate equals `(1 + Q.y) / (1 - Q.y)`. -/
theorem uCoord_toWeierstrass_eq_div_of_ne_zero {Q : Ed25519Point}
    (hu : uCoord (toWeierstrass Q) ≠ 0) :
    Q.x ≠ 0 ∧ Q.y ≠ 1 ∧ uCoord (toWeierstrass Q) = (1 + Q.y) / (1 - Q.y) := by
  have h02 := mt (uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 Q).mpr hu
  have hy1 : Q.y ≠ 1 := fun hy =>
    h02 (Or.inl (Ed25519Point.ext (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow])) hy))
  have hx0 : Q.x ≠ 0 := fun hx => by
    have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
    rw [hx] at hEq
    exact h02 (Or.inr (Ed25519Point.ext hx
      ((sq_eq_one_iff.mp (by linear_combination hEq)).resolve_left hy1)))
  refine ⟨hx0, hy1, ?_⟩
  simp only [toWeierstrass, hy1, hx0, ↓reduceDIte, uCoord_some]

/-- **Honest X25519 shared secrets are never all-zero**: for any two byte-list secret keys
`aliceSk` and `bobSk`, RFC 7748 clamping guarantees `x25519 aliceSk (x25519KeyGen bobSk)` is
distinct from `Curve25519.allZero32` ([LangleyHamburgTurner2016], Section 6.1). -/
theorem x25519_dh_ne_allZero (aliceSk bobSk : List Byte) :
    x25519 aliceSk (x25519KeyGen bobSk) ≠ allZero32 := by
  intro hall
  simp only [x25519KeyGen, x25519, x25519Base, decodeUCoordinate_encodeUCoordinate,
    montgomeryLadder_mod_u] at hall
  have hzero := (encodeUCoordinate_eq_allZero32_iff _).mp hall
  set a := decodeScalar25519 aliceSk
  set b := decodeScalar25519 bobSk
  have ha_lt : a < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hb_lt : b < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have h9 : (uCoord basePointWeierstrass).val = basePointU := by
    rw [basePointWeierstrass, uCoord_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by decide : basePointU < p25519)]
  have hval (k : ℕ) (Q : curve25519.toWeierstrass.toAffine.Point) :
      montgomeryLadder k (uCoord Q).val = (uCoord ((k % 2 ^ 255) • Q)).val := by
    have h := congrArg ZMod.val (montgomeryLadder_eq_uCoord Q k)
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)] at h
  have hu0 : uCoord ((a * b) • basePointWeierstrass) = 0 := by
    rw [← h9, hval b basePointWeierstrass, hval a _, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt, ← mul_nsmul', Nat.mod_eq_of_lt (ZMod.val_lt _)] at hzero
    exact ZMod.val_eq_zero _ |>.mp hzero
  rw [← toWeierstrass_basePoint, ← map_nsmul] at hu0
  have hndvd : ¬ (ell25519 ∣ a * b) := by
    rw [ell25519_prime.dvd_mul]; push Not
    exact ⟨not_ell25519_dvd_clampScalar _, not_ell25519_dvd_clampScalar _⟩
  rcases (uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 _).mp hu0 with h0 | h2
  · exact hndvd (addOrderOf_basePoint ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
  · have h20 : (2 * (a * b)) • basePoint = 0 := by
      rw [mul_nsmul', h2, two_nsmul]
      ext <;> simp [order2Point]
    have hdvd2 := addOrderOf_basePoint ▸ addOrderOf_dvd_of_nsmul_eq_zero h20
    rcases ell25519_prime.dvd_mul.mp hdvd2 with h2' | hab
    · exact absurd (Nat.le_of_dvd (by decide) h2') (by decide)
    · exact hndvd hab

end Cslib.Crypto.Ed25519
