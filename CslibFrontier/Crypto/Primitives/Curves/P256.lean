/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassSEC1
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt

/-!
# NIST P-256 (`secp256r1`) Elliptic Curve

Canonical formalization of the NIST P-256 (`secp256r1`) prime-order elliptic curve from
[NIST SP 800-186][NISTSP800186], Section 3.2.1.3 (referenced by [NIST FIPS 186-5][NISTFIPS1865],
Section 6.1, with SEC 1 point serialization):

* Prime base field `Fp256 := ZMod p256P` with `p256P = 2^256 - 2^224 + 2^192 + 2^96 - 1`, and
  prime basepoint order `p256N`. Both `p256P` and `p256N` are proved prime in the kernel using
  `Cslib.Pratt.prime_of_certifies` and `decide +kernel` (without `native_decide` or axioms).
* Short Weierstrass model `p256Curve : WeierstrassCurve Fp256` (`y² = p256Cubic x`), proved
  nonsingular (`p256Curve.IsElliptic`) via nonzero discriminant.
* Standard generator `G : P256Point`, proved on-curve, nonzero, and satisfying `p256N • G = 0` via
  shared executable short-Weierstrass arithmetic (`ShortWeierstrassRaw`, specialized to `rawAdd`,
  `rawSmul`, `rawSmulAux`) proved equivalent to Mathlib's `WeierstrassCurve.Affine.Point` group
  law.
* Canonical SEC 1 compressed (`0x02`/`0x03 || x`), uncompressed (`0x04 || x || y`), and infinity
  (`[0x00]`) point encodings and decoder `decodeSEC1`, using `p256P ≡ 3 (mod 4)` square roots,
  with two-sided round-trip theorems and exact rejection of invalid, non-canonical, and off-curve
  byte strings (`decodeSEC1_eq_some_iff`).
* `p256GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily` and
  `p256DecodableGroupFamily : Cslib.Crypto.DecodablePrimeOrderGroupFamily` over
  `P256Subgroup := AddSubgroup.zmultiples G` with exact cofactor-1 group order
  `Nat.card P256Point = p256N` (derived from `p256N_prime`, `G_ne_zero`, `p256N_smul_G`, and
  Hasse's bound via `Cslib.ForMathlib.WeierstrassCurve.natCard_eq_of_hasse_cofactor_one`) and
  polynomial-time group-operation and subgroup-membership certificates.

## Main definitions

* `Cslib.Crypto.P256.p256P`, `p256N`, `p256A`, `p256B`, `p256Cubic`: NIST SP 800-186 domain
  parameters and curve cubic.
* `Cslib.Crypto.P256.Fp256`, `p256Curve`, `P256Point`, `G`: base field, Weierstrass curve, point
  group, and basepoint.
* `Cslib.Crypto.P256.AffineNat`, `toRaw`, `rawAdd`, `rawSmul`, `rawSmulAux`: executable
  short-Weierstrass arithmetic in `ℕ` backed by `Cslib.Crypto.ShortWeierstrassRaw`.
* `Cslib.Crypto.P256.sqrtFp256`, `encodeUncompressed`, `encodeCompressed`, `decodeSEC1`,
  `encodeXCoord`: square-root helper, canonical SEC 1 point serialization, and 32-byte big-endian
  `x`-coordinate serialization.
* `Cslib.Crypto.P256.P256Subgroup`, `p256GroupFamily`, `p256DecodableGroupFamily`: prime-order
  cyclic subgroup and `PrimeOrderGroupFamily` / `DecodablePrimeOrderGroupFamily` instances.

## Main results

* `Cslib.Crypto.P256.p256P_prime`, `p256N_prime`: kernel-checked Pratt primality theorems.
* `Cslib.Crypto.P256.p256Curve_Δ_ne_zero`: `p256Curve` is an elliptic curve (`IsElliptic`).
* `Cslib.Crypto.P256.rawAdd_toRaw`, `rawSmul_toRaw`: exact agreement between executable
  arithmetic and Mathlib's `WeierstrassCurve.Affine.Point` group law.
* `Cslib.Crypto.P256.p256N_smul_G`, `card_P256Subgroup`, `natCard_P256Point`, `mem_zmultiples_G`,
  `zmultiples_G_eq_top`: exact prime order `p256N` of `G` and cofactor-1 equality
  `P256Subgroup = ⊤`.
* `Cslib.Crypto.P256.decodeSEC1_encodeUncompressed`, `decodeSEC1_encodeCompressed`,
  `decodeSEC1_eq_some_iff`, `encodeXCoord_eq_iff`: canonical SEC 1 round-trip, invalid-input
  rejection, and `{P, -P}` `x`-coordinate fiber theorems.

## References

* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Section 3.2.1.3.
* [National Institute of Standards and Technology, *Digital Signature Standard (DSS)*,
  FIPS PUB 186-5, February 2023][NISTFIPS1865], Section 6.1.
* [A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood,
  *Hashing to Elliptic Curves*, RFC 9380, August 2023][FazHernandezScottSullivanWahbyWood2023],
  Section 8.2.
-/

public section

namespace Cslib.Crypto.P256

open Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw Turing.MultiTapeTM

/-! ### Domain parameters and kernel-checked Pratt primality -/

/-- NIST P-256 base field prime `p = 2^256 - 2^224 + 2^192 + 2^96 - 1` ([NISTSP800186],
Section 3.2.1.3). -/
@[expose] def p256P : ℕ :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- NIST P-256 basepoint order `n` ([NISTSP800186], Section 3.2.1.3). -/
@[expose] def p256N : ℕ :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- NIST P-256 short-Weierstrass coefficient `a = p - 3 ≡ -3 (mod p)` as a natural number. -/
@[expose] def p256ANat : ℕ := p256P - 3

/-- NIST P-256 short-Weierstrass coefficient `b` as a natural number ([NISTSP800186],
Section 3.2.1.3). -/
@[expose] def p256BNat : ℕ :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- NIST P-256 basepoint `x`-coordinate as a natural number ([NISTSP800186], Section 3.2.1.3). -/
@[expose] def p256GxNat : ℕ :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- NIST P-256 basepoint `y`-coordinate as a natural number ([NISTSP800186], Section 3.2.1.3). -/
@[expose] def p256GyNat : ℕ :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- Closed-form Solinas identity `p256P = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
theorem p256P_eq : p256P = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by
  decide +kernel

/-- `p256P ≡ 3 (mod 4)`, enabling direct square-root extraction `a ^ ((p + 1) / 4)`. -/
theorem p256P_mod_four : p256P % 4 = 3 := by decide

/-- Every field element fits in 32 big-endian bytes (`p256P < 256 ^ 32`). -/
theorem p256P_lt_two_pow_256 : p256P < 256 ^ 32 := by decide

private def p256PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩
  , ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩
  , ⟨1531, 2, [2, 3, 3, 5, 17]⟩
  , ⟨65537, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨53, 2, [2, 2, 13]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨661, 2, [2, 2, 3, 5, 11]⟩
  , ⟨490463, 14, [2, 7, 53, 661]⟩
  , ⟨727, 5, [2, 3, 11, 11]⟩
  , ⟨17449, 14, [2, 2, 2, 3, 727]⟩
  , ⟨6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩
  , ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩
  , ⟨2411, 6, [2, 5, 241]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨107, 2, [2, 53]⟩
  , ⟨157, 5, [2, 2, 3, 13]⟩
  , ⟨3769, 7, [2, 2, 2, 3, 157]⟩
  , ⟨204061199, 11, [2, 11, 23, 107, 3769]⟩
  , ⟨34282281433, 17, [2, 2, 2, 3, 7, 204061199]⟩
  , ⟨43, 3, [2, 3, 7]⟩
  , ⟨173, 2, [2, 2, 43]⟩
  , ⟨197, 2, [2, 2, 7, 7]⟩
  , ⟨919, 7, [2, 3, 3, 3, 17]⟩
  , ⟨3677, 2, [2, 2, 919]⟩
  , ⟨66417393611, 6, [2, 5, 53, 173, 197, 3677]⟩
  , ⟨11290956913871, 13, [2, 5, 17, 66417393611]⟩
  , ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩
  , ⟨18169, 11, [2, 2, 2, 3, 757]⟩
  , ⟨181, 2, [2, 2, 3, 3, 5]⟩
  , ⟨1087, 3, [2, 3, 181]⟩
  , ⟨4349, 2, [2, 2, 1087]⟩
  , ⟨78283, 3, [2, 3, 3, 4349]⟩
  , ⟨313, 10, [2, 2, 2, 3, 13]⟩
  , ⟨704251, 2, [2, 3, 3, 5, 5, 5, 313]⟩
  , ⟨46076956964474543, 5, [2, 23, 18169, 78283, 704251]⟩
  , ⟨774023187263532362759620327192479577272145303, 3,
      [2, 3, 3, 2411, 34282281433, 11290956913871, 46076956964474543]⟩
  , ⟨835945042244614951780389953367877943453916927241, 11,
      [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]⟩
  , ⟨p256P, 6,
      [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417,
        835945042244614951780389953367877943453916927241]⟩
  , ⟨71, 7, [2, 5, 7]⟩
  , ⟨131, 2, [2, 5, 13]⟩
  , ⟨31, 3, [2, 3, 5]⟩
  , ⟨373, 2, [2, 2, 3, 31]⟩
  , ⟨3407, 5, [2, 13, 131]⟩
  , ⟨37, 2, [2, 2, 3, 3]⟩
  , ⟨9547, 2, [2, 3, 37, 43]⟩
  , ⟨38189, 2, [2, 2, 9547]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨229, 6, [2, 2, 3, 19]⟩
  , ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩
  , ⟨9350987, 2, [2, 17, 229, 1201]⟩
  , ⟨187019741, 2, [2, 2, 5, 9350987]⟩
  , ⟨29, 2, [2, 2, 7]⟩
  , ⟨311, 17, [2, 5, 31]⟩
  , ⟨311245691, 2, [2, 5, 7, 17, 29, 29, 311]⟩
  , ⟨622491383, 5, [2, 311245691]⟩
  , ⟨263, 5, [2, 131]⟩
  , ⟨126241, 7, [2, 2, 2, 2, 2, 3, 5, 263]⟩
  , ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩
  , ⟨104471, 11, [2, 5, 31, 337]⟩
  , ⟨3969899, 2, [2, 19, 104471]⟩
  , ⟨1002328039319, 19, [2, 126241, 3969899]⟩
  , ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩
  , ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩
  , ⟨16879, 3, [2, 3, 29, 97]⟩
  , ⟨127, 3, [2, 3, 3, 7]⟩
  , ⟨151, 6, [2, 3, 5, 5]⟩
  , ⟨1511, 11, [2, 5, 151]⟩
  , ⟨3023, 5, [2, 1511]⟩
  , ⟨41, 6, [2, 2, 2, 5]⟩
  , ⟨155317, 5, [2, 2, 3, 7, 43, 43]⟩
  , ⟨191039911, 3, [2, 3, 5, 41, 155317]⟩
  , ⟨208150935158385979, 2, [2, 3, 11, 43, 127, 3023, 191039911]⟩
  , ⟨2624747550333869278416773953, 7,
      [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]⟩
  , ⟨p256N, 7,
      [2, 2, 2, 2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741,
        622491383, 1002328039319, 2624747550333869278416773953]⟩ ]

private theorem p256PrattCert_valid : Cslib.Pratt.check p256PrattCert = true := by
  decide +kernel

/-- The NIST P-256 base field modulus `p256P` is prime (certified via `Cslib.Pratt`). -/
theorem p256P_prime : Nat.Prime p256P :=
  Cslib.Pratt.prime_of_certifies (cert := p256PrattCert) (by
    simp only [Cslib.Pratt.Certifies, p256PrattCert_valid, Bool.true_and]
    decide)

/-- The NIST P-256 basepoint order `p256N` is prime (certified via `Cslib.Pratt`). -/
theorem p256N_prime : Nat.Prime p256N :=
  Cslib.Pratt.prime_of_certifies (cert := p256PrattCert) (by
    simp only [Cslib.Pratt.Certifies, p256PrattCert_valid, Bool.true_and]
    decide)

instance : Fact p256P.Prime := ⟨p256P_prime⟩
instance : Fact p256N.Prime := ⟨p256N_prime⟩
instance : NeZero p256P := ⟨p256P_prime.ne_zero⟩
instance : NeZero p256N := ⟨p256N_prime.ne_zero⟩

/-! ### Base field, Weierstrass curve, and basepoint -/

/-- The NIST P-256 prime base field `𝔽_{p256P}`. -/
abbrev Fp256 := ZMod p256P

/-- The NIST P-256 curve coefficient `a = -3` in `Fp256`. -/
@[expose] def p256A : Fp256 := (-3 : Fp256)

/-- The NIST P-256 curve coefficient `b` in `Fp256`. -/
@[expose] def p256B : Fp256 := (p256BNat : Fp256)

/-- The NIST P-256 short-Weierstrass cubic `g(x) = x³ + p256A * x + p256B`. -/
@[expose] def p256Cubic (x : Fp256) : Fp256 := x ^ 3 + p256A * x + p256B

/-- Casting `p256ANat` into `Fp256` equals `p256A = -3`. -/
@[simp, scoped grind =] theorem natCast_p256ANat : (p256ANat : Fp256) = p256A := by
  have hle : 3 ≤ p256P := by decide
  simp only [p256ANat, p256A, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]

/-- The NIST P-256 elliptic curve `y² = x³ - 3x + b` over `Fp256`. -/
@[expose] def p256Curve : WeierstrassCurve Fp256 := ⟨0, 0, 0, p256A, p256B⟩

/-- The affine model of `p256Curve`. -/
abbrev P256Affine : WeierstrassCurve.Affine Fp256 := p256Curve.toAffine

/-- The additive group of affine points (with infinity) on NIST P-256. -/
abbrev P256Point : Type := P256Affine.Point

/-- The discriminant of `p256Curve` in short-Weierstrass form is `-16 * (4a³ + 27b²)`. -/
theorem p256Curve_Δ_eq :
    p256Curve.Δ = -(16 * (4 * p256A ^ 3 + 27 * p256B ^ 2)) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, p256Curve]
  ring

/-- The discriminant of NIST P-256 is nonzero modulo `p256P`. -/
theorem p256Curve_Δ_ne_zero : p256Curve.Δ ≠ 0 := by
  rw [p256Curve_Δ_eq, neg_ne_zero, ← natCast_p256ANat, p256B]
  have hmod : (16 * (4 * p256ANat ^ 3 + 27 * p256BNat ^ 2)) % p256P ≠ 0 := by
    decide +kernel
  intro h0
  have hcast : ((16 * (4 * p256ANat ^ 3 + 27 * p256BNat ^ 2) : ℕ) : Fp256) = 0 := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast))

instance : p256Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact p256Curve_Δ_ne_zero

/-- Simplified affine curve equation `y² = p256Cubic x` for `P256Affine`. -/
@[simp, scoped grind =] theorem P256Affine_equation_iff (x y : Fp256) :
    P256Affine.Equation x y ↔ y ^ 2 = p256Cubic x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [P256Affine, p256Curve, p256Cubic, zero_mul, add_zero]

/-- On `P256Affine`, every curve solution is nonsingular. -/
theorem P256Affine_nonsingular_iff (x y : Fp256) :
    P256Affine.Nonsingular x y ↔ P256Affine.Equation x y :=
  (P256Affine.equation_iff_nonsingular_of_Δ_ne_zero p256Curve_Δ_ne_zero).symm

/-- NIST P-256 basepoint `x`-coordinate in `Fp256`. -/
@[expose] def Gx : Fp256 := (p256GxNat : Fp256)

/-- NIST P-256 basepoint `y`-coordinate in `Fp256`. -/
@[expose] def Gy : Fp256 := (p256GyNat : Fp256)

/-- The NIST P-256 basepoint `(Gx, Gy)` lies on `p256Curve`. -/
theorem G_equation : P256Affine.Equation Gx Gy := by
  rw [P256Affine_equation_iff, p256Cubic, Gx, Gy, ← natCast_p256ANat, p256B]
  have hmod :
      p256GyNat ^ 2 % p256P =
        (p256GxNat ^ 3 + p256ANat * p256GxNat + p256BNat) % p256P := by
    decide +kernel
  have hcast := (ZMod.natCast_eq_natCast_iff' _ _ p256P).mpr hmod
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast

/-- The NIST P-256 basepoint `(Gx, Gy)` is nonsingular on `p256Curve`. -/
theorem G_nonsingular : P256Affine.Nonsingular Gx Gy :=
  (P256Affine_nonsingular_iff Gx Gy).mpr G_equation

/-- The standard NIST P-256 basepoint `G` on `p256Curve`. -/
@[expose] def G : P256Point := WeierstrassCurve.Affine.Point.some Gx Gy G_nonsingular

/-- The NIST P-256 basepoint `G` is not the point at infinity. -/
theorem G_ne_zero : G ≠ 0 := by
  simp [G]

/-! ### Executable short-Weierstrass arithmetic -/

/-- Natural-number affine coordinates `(x, y)` for executable P-256 arithmetic. -/
abbrev AffineNat : Type := RawAffine ℕ

/-- Bit-string encoding of `Option AffineNat`: empty word for `none` (infinity), `true ::`
followed by framed `x` and unframed `y` for `some P`. -/
abbrev encRawPoint : Option AffineNat ↪ List Bool :=
  ShortWeierstrassRaw.encRawPoint ℕ encNat

/-- Total polynomial-time decoder inverting `encRawPoint`. -/
abbrev decRawPoint : Decoder encRawPoint :=
  ShortWeierstrassRaw.decRawPoint Decoder.nat

/-- Extract canonical natural-number coordinates (`< p256P`) from a `P256Point`. -/
abbrev toRaw : P256Point → Option AffineNat :=
  ShortWeierstrassRaw.toRaw (W := p256Curve) ZMod.val

/-- `toRaw` on the basepoint `G` produces `(p256GxNat, p256GyNat)`. -/
theorem toRaw_G : toRaw G = some ⟨p256GxNat, p256GyNat⟩ := by
  have hx : p256GxNat < p256P := by decide
  have hy : p256GyNat < p256P := by decide
  simp [toRaw, G, Gx, Gy, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

/-- Distinct points on `p256Curve` have distinct raw coordinates. -/
theorem toRaw_injective : Function.Injective toRaw :=
  ShortWeierstrassRaw.toRaw_injective (ZMod.val_injective p256P)

/-- Executable short-Weierstrass addition on `Option AffineNat` modulo `p256P`. -/
abbrev rawAdd : Option AffineNat → Option AffineNat → Option AffineNat :=
  ShortWeierstrassRaw.rawAdd (primeFieldOps p256P) p256ANat

/-- `rawAdd` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `p256Curve`. -/
theorem rawAdd_toRaw (P Q : P256Point) : rawAdd (toRaw P) (toRaw Q) = toRaw (P + Q) :=
  ShortWeierstrassRaw.rawAdd_toRaw (primeFieldSpec p256P) rfl rfl rfl natCast_p256ANat.symm P Q

/-- Executable MSB-first scalar multiplication on `Option AffineNat`. -/
abbrev rawSmul : ℕ → Option AffineNat → Option AffineNat :=
  ShortWeierstrassRaw.rawSmul rawAdd (rawNorm (primeFieldOps p256P)) none

/-- `rawSmul k` agrees with `k • P` on `p256Curve`. -/
theorem rawSmul_toRaw (k : ℕ) (P : P256Point) : rawSmul k (toRaw P) = toRaw (k • P) :=
  ShortWeierstrassRaw.rawSmul_toRaw rfl (rawNorm_toRaw (primeFieldSpec p256P)) rawAdd_toRaw k P

/-- Fuel-bounded LSB-first scalar multiplication for fast kernel reduction (`decide +kernel`). -/
abbrev rawSmulAux : ℕ → ℕ → Option AffineNat → Option AffineNat → Option AffineNat :=
  ShortWeierstrassRaw.rawSmulAux rawAdd

/-- `rawSmulAux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmulAux_toRaw (fuel k : ℕ) (cur acc : P256Point) (hk : k < 2 ^ fuel) :
    rawSmulAux fuel k (toRaw cur) (toRaw acc) = toRaw (acc + k • cur) :=
  ShortWeierstrassRaw.rawSmulAux_toRaw rawAdd_toRaw fuel k cur acc hk

/-- The NIST P-256 basepoint `G` has order dividing `p256N`: `p256N • G = 0`. -/
theorem p256N_smul_G : p256N • G = 0 := by
  apply toRaw_injective
  have hlt : p256N < 2 ^ 256 := by decide
  have haux := rawSmulAux_toRaw 256 p256N G 0 hlt
  simp only [zero_add, toRaw, ShortWeierstrassRaw.toRaw_zero] at haux ⊢
  rw [show ShortWeierstrassRaw.toRaw ZMod.val G = some ⟨p256GxNat, p256GyNat⟩ from toRaw_G] at haux
  rw [← haux]
  decide +kernel

/-! ### Square roots in `Fp256` and canonical SEC 1 point serialization -/

/-- Square-root exponent `(p256P + 1) / 4` (valid because `p256P ≡ 3 (mod 4)`). -/
@[expose] def sqrtExp : ℕ := (p256P + 1) / 4

/-- Candidate square root `a ^ ((p256P + 1) / 4)` in `Fp256`, evaluated via `Nat.powMod`. -/
@[expose] def sqrtFp256 (a : Fp256) : Fp256 :=
  (Nat.powMod a.val sqrtExp p256P : Fp256)

/-- `sqrtFp256 a` equals `a ^ sqrtExp` in `Fp256`. -/
theorem sqrtFp256_eq_pow (a : Fp256) : sqrtFp256 a = a ^ sqrtExp :=
  ShortWeierstrassSEC1.sqrt3Mod4_eq_pow p256P a

/-- Whenever `a : Fp256` is a square, `(sqrtFp256 a) ^ 2 = a`. -/
theorem sqrtFp256_sq_of_isSquare {a : Fp256} (ha : IsSquare a) : (sqrtFp256 a) ^ 2 = a :=
  ShortWeierstrassSEC1.sqrt3Mod4_sq_of_isSquare p256P_mod_four ha

/-- An element `a : Fp256` is a square if and only if `(sqrtFp256 a) ^ 2 = a`. -/
theorem isSquare_iff_sqrtFp256_sq (a : Fp256) : IsSquare a ↔ (sqrtFp256 a) ^ 2 = a :=
  ShortWeierstrassSEC1.isSquare_iff_sqrt3Mod4_sq p256P_mod_four a

/-- Canonical SEC 1 uncompressed point encoding: `[0x00]` for infinity, `0x04 || x || y` (65 bytes)
for finite affine points. -/
@[expose] def encodeUncompressed : P256Point → List Byte
  | 0 => [0x00]
  | .some x y _ =>
    0x04 :: ((natToFixedBytesBE 32 x.val).toList ++ (natToFixedBytesBE 32 y.val).toList)

/-- Canonical SEC 1 compressed point encoding: `[0x00]` for infinity, `(0x02 | 0x03) || x`
(33 bytes) for finite affine points, where `0x02` denotes even `y.val` and `0x03` denotes odd. -/
@[expose] def encodeCompressed : P256Point → List Byte
  | 0 => [0x00]
  | .some x y _ =>
    (if y.val % 2 == 0 then 0x02 else 0x03) :: (natToFixedBytesBE 32 x.val).toList

private theorem encodeUncompressed_eq (P : P256Point) :
    encodeUncompressed P = ShortWeierstrassSEC1.encodeUncompressed 32 P := by
  cases P <;> rfl

private theorem encodeCompressed_eq (P : P256Point) :
    encodeCompressed P = ShortWeierstrassSEC1.encodeCompressed 32 P := by
  cases P <;> rfl

/-- `encodeUncompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeUncompressed_zero : encodeUncompressed 0 = [0x00] := rfl

/-- `encodeCompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeCompressed_zero : encodeCompressed 0 = [0x00] := rfl

/-- Byte length of `encodeUncompressed`: `1` for infinity and `65` for finite points. -/
theorem encodeUncompressed_length (P : P256Point) :
    (encodeUncompressed P).length = if P = 0 then 1 else 65 := by
  rw [encodeUncompressed_eq]
  exact ShortWeierstrassSEC1.encodeUncompressed_length 32 P

/-- Byte length of `encodeCompressed`: `1` for infinity and `33` for finite points. -/
theorem encodeCompressed_length (P : P256Point) :
    (encodeCompressed P).length = if P = 0 then 1 else 33 := by
  rw [encodeCompressed_eq]
  exact ShortWeierstrassSEC1.encodeCompressed_length 32 P

/-- Canonical SEC 1 point decoder accepting `[0x00]`, 33-byte compressed encodings (`0x02`/`0x03`),
and 65-byte uncompressed encodings (`0x04`), rejecting non-canonical coordinates (`≥ p256P`),
off-curve coordinates, and malformed prefixes or lengths. -/
@[expose] def decodeSEC1 (bs : List Byte) : Option P256Point :=
  ShortWeierstrassSEC1.decodeSEC1 32 bs

/-- The empty byte list is rejected by `decodeSEC1`. -/
@[simp, scoped grind =] theorem decodeSEC1_nil : decodeSEC1 [] = none := rfl

/-- Decoding an uncompressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeUncompressed (P : P256Point) :
    decodeSEC1 (encodeUncompressed P) = some P := by
  rw [encodeUncompressed_eq]
  exact ShortWeierstrassSEC1.decodeSEC1_encodeUncompressed 32 p256P_lt_two_pow_256.le P

/-- Decoding a compressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeCompressed (P : P256Point) :
    decodeSEC1 (encodeCompressed P) = some P := by
  rw [encodeCompressed_eq]
  exact ShortWeierstrassSEC1.decodeSEC1_encodeCompressed 32 p256P_mod_four p256P_lt_two_pow_256.le P

/-- Complete characterization of `decodeSEC1`: a byte string decodes to `P` if and only if it is
the canonical uncompressed or canonical compressed SEC 1 encoding of `P`. Every malformed,
non-canonical (`≥ p256P`), wrong-length, or off-curve byte string is rejected (`none`). -/
theorem decodeSEC1_eq_some_iff (bs : List Byte) (P : P256Point) :
    decodeSEC1 bs = some P ↔ bs = encodeUncompressed P ∨ bs = encodeCompressed P := by
  rw [encodeUncompressed_eq, encodeCompressed_eq]
  exact ShortWeierstrassSEC1.decodeSEC1_eq_some_iff 32 p256P_mod_four p256P_lt_two_pow_256.le bs P

/-- Serialize the `x`-coordinate of a finite NIST P-256 point as 32 big-endian bytes, returning
`none` for the point at infinity `0`. -/
@[expose] def encodeXCoord (P : P256Point) : Option (List Byte) :=
  ShortWeierstrassSEC1.encodeXCoord 32 P

/-- `encodeXCoord 0 = none`. -/
@[simp, scoped grind =] theorem encodeXCoord_zero : encodeXCoord 0 = none := rfl

/-- `encodeXCoord P` returns `none` if and only if `P` is the point at infinity `0`. -/
theorem encodeXCoord_eq_none_iff (P : P256Point) : encodeXCoord P = none ↔ P = 0 :=
  ShortWeierstrassSEC1.encodeXCoord_eq_none_iff 32 P

/-- Every output of `encodeXCoord` has exact length 32 bytes. -/
theorem length_encodeXCoord {P : P256Point} {bs : List Byte} (h : encodeXCoord P = some bs) :
    bs.length = 32 :=
  ShortWeierstrassSEC1.length_encodeXCoord 32 h

/-- Negating a point on `p256Curve` preserves its `x`-coordinate encoding. -/
@[simp, scoped grind =] theorem encodeXCoord_neg (P : P256Point) :
    encodeXCoord (-P) = encodeXCoord P :=
  ShortWeierstrassSEC1.encodeXCoord_neg 32 P

/-- Two NIST P-256 points share the same `x`-coordinate serialization if and only if they are equal
or additive inverses. -/
theorem encodeXCoord_eq_iff (P Q : P256Point) :
    encodeXCoord P = encodeXCoord Q ↔ P = Q ∨ P = -Q :=
  ShortWeierstrassSEC1.encodeXCoord_eq_iff 32 p256P_lt_two_pow_256.le P Q

/-! ### Prime-order subgroup, `PrimeOrderGroupFamily`, and `DecodablePrimeOrderGroupFamily` -/

/-- The cyclic prime-order subgroup of NIST P-256 generated by the standard basepoint `G`. -/
abbrev P256Subgroup : Type := AddSubgroup.zmultiples G

/-- The additive order of the NIST P-256 basepoint `G` is `p256N`. -/
theorem addOrderOf_G : addOrderOf G = p256N :=
  addOrderOf_eq_prime p256N_smul_G G_ne_zero

/-- The cardinality of `P256Subgroup` is `p256N`. -/
theorem card_P256Subgroup : Nat.card P256Subgroup = p256N := by
  rw [Nat.card_zmultiples, addOrderOf_G]

/-- Every element of `P256Subgroup` has order dividing `p256N`. -/
theorem nsmul_p256N (x : P256Subgroup) : p256N • x = 0 :=
  nsmul_zmultiples_eq_zero p256N_smul_G x

instance : Module (ZMod p256N) P256Subgroup :=
  AddCommMonoid.zmodModule nsmul_p256N

/-- The canonical generator of `P256Subgroup`. -/
@[expose] def subgroupGenerator : P256Subgroup :=
  ⟨G, AddSubgroup.mem_zmultiples G⟩

/-- The canonical generator of `P256Subgroup` is nonzero. -/
theorem subgroupGenerator_ne_zero : subgroupGenerator ≠ 0 := fun h =>
  G_ne_zero (congrArg Subtype.val h)

/-- Exact group order of `p256Curve` over `Fp256`: `#P256Point = p256N` (cofactor 1), proved via
Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.natCard_eq_of_hasse_cofactor_one`). -/
theorem natCard_P256Point : Nat.card P256Point = p256N :=
  Cslib.ForMathlib.WeierstrassCurve.natCard_eq_of_hasse_cofactor_one p256Curve
    G_ne_zero p256N_smul_G (by decide +kernel) (by decide +kernel)

/-- `AddSubgroup.zmultiples G` is the entire NIST P-256 curve group (`cofactor = 1`). -/
theorem zmultiples_G_eq_top : AddSubgroup.zmultiples G = ⊤ :=
  have _ : Finite P256Subgroup :=
    Nat.finite_of_card_ne_zero (card_P256Subgroup ▸ p256N_prime.ne_zero)
  AddSubgroup.eq_top_of_card_eq _ (card_P256Subgroup.trans natCard_P256Point.symm)

/-- Every point on `p256Curve` belongs to `AddSubgroup.zmultiples G` (cofactor 1). -/
theorem mem_zmultiples_G (P : P256Point) : P ∈ AddSubgroup.zmultiples G :=
  zmultiples_G_eq_top ▸ AddSubgroup.mem_top P

/-- Every point on `p256Curve` is annihilated by `p256N`. -/
theorem p256N_smul (P : P256Point) : p256N • P = 0 := by
  have h0 := congrArg Subtype.val (nsmul_p256N ⟨P, mem_zmultiples_G P⟩)
  simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h0

/-- Canonical bit-string encoding of `P256Subgroup` elements via `encRawPoint`. -/
@[expose] def encodeSubgroup (_ : Unit) (P : P256Subgroup) : List Bool :=
  encRawPoint (toRaw P.val)

/-- `encodeSubgroup` is injective. -/
theorem encodeSubgroup_injective (d : Unit) : Function.Injective (encodeSubgroup d) :=
  fun _ _ h => Subtype.ext (toRaw_injective (encRawPoint.injective h))

/-- Word-level P-256 addition on `encRawPoint`-encoded words. -/
abbrev wordAdd : Unit × List Bool × List Bool → List Bool :=
  ShortWeierstrassRaw.wordAdd decRawPoint rawAdd

/-- `wordAdd` agrees with group addition on encoded `P256Subgroup` elements. -/
theorem wordAdd_encode (d : Unit) (x y : P256Subgroup) :
    wordAdd (d, encodeSubgroup d x, encodeSubgroup d y) = encodeSubgroup d (x + y) := by
  simp only [wordAdd, wordAdd_apply, encodeSubgroup, decRawPoint.decode_enc,
    AddSubgroup.coe_add, rawAdd_toRaw]

/-- Word-level P-256 scalar multiplication on `encRawPoint`-encoded words. -/
abbrev wordSmul : Unit × ℕ × List Bool → List Bool :=
  ShortWeierstrassRaw.wordSmul decRawPoint rawAdd (rawNorm (primeFieldOps p256P)) none

/-- `wordSmul` agrees with `ZMod p256N`-scalar multiplication on encoded `P256Subgroup`
elements. -/
theorem wordSmul_encode (d : Unit) (a : ℕ) (x : P256Subgroup) :
    wordSmul (d, a, encodeSubgroup d x) = encodeSubgroup d ((a : ZMod p256N) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul, wordSmul_apply, encodeSubgroup, decRawPoint.decode_enc,
    AddSubgroup.coe_nsmul, rawSmul_toRaw]

/-- `wordAdd` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd :
    ComputableInPolyTime wordAdd (encDescBitsPair encUnit) encBits :=
  ShortWeierstrassRaw.computableInPolyTime_wordAdd decRawPoint
    (computableInPolyTime_rawAdd (primeFieldPPT p256P_prime.pos) p256ANat)

/-- `wordSmul` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul :
    ComputableInPolyTime wordSmul (encProd encUnit (encProd encNat encBits)) encBits :=
  computableInPolyTime_wordSmul_prime (p := p256P) p256ANat

/-- NIST P-256 (`P256Subgroup`) packaged as a `Cslib.Crypto.PrimeOrderGroupFamily`. -/
@[expose] def p256GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := p256N
  prime_order _ := p256N_prime
  Carrier _ := P256Subgroup
  generator _ := subgroupGenerator
  card_carrier _ := card_P256Subgroup
  generator_ne_zero _ := subgroupGenerator_ne_zero
  encode := encodeSubgroup
  encode_injective := encodeSubgroup_injective
  add := wordAdd
  add_encode := wordAdd_encode
  smul := wordSmul
  smul_encode := wordSmul_encode
  computableInPolyTime_order := .const p256N
  computableInPolyTime_generator := .const (encodeSubgroup () subgroupGenerator)
  computableInPolyTime_add := computableInPolyTime_wordAdd
  computableInPolyTime_smul := computableInPolyTime_wordSmul

/-- Polynomial-time membership test for canonical `encRawPoint`-encoded elements of
`P256Subgroup`: because `p256Curve` has cofactor `1` (`zmultiples_G_eq_top`), verifying canonical
encoding, reduced coordinates `< p256P`, and the short-Weierstrass curve equation suffices. -/
@[expose] def isElemSubgroup (p : Unit × List Bool) : Bool :=
  isOnShortWeierstrassRaw p256P p256ANat p256BNat p

/-- Canonical decoder for `encRawPoint`-encoded `P256Subgroup` elements, rejecting every
non-canonical or off-curve word. -/
def decodeSubgroup : Unit → List Bool → Option P256Subgroup :=
  decodeCofactorOneSubgroup (p := p256P) (aNat := p256ANat) (bNat := p256BNat)
    rfl rfl rfl natCast_p256ANat.symm rfl mem_zmultiples_G

/-- `decodeSubgroup` accepts only canonical encodings of `P256Subgroup` elements. -/
theorem encode_eq_of_decodeSubgroup_eq_some {d : Unit} {w : List Bool} {x : P256Subgroup}
    (h : decodeSubgroup d w = some x) : w = encodeSubgroup d x :=
  encode_eq_of_decodeCofactorOneSubgroup_eq_some h

/-- Every encoded `P256Subgroup` element passes `isElemSubgroup`. -/
theorem isElemSubgroup_encode (d : Unit) (x : P256Subgroup) :
    isElemSubgroup (d, encodeSubgroup d x) = true :=
  isOnShortWeierstrassRaw_encode rfl rfl rfl natCast_p256ANat.symm rfl d x.val

/-- Decoding an encoded `P256Subgroup` element recovers it. -/
theorem decodeSubgroup_encode (d : Unit) (x : P256Subgroup) :
    decodeSubgroup d (encodeSubgroup d x) = some x :=
  decodeCofactorOneSubgroup_encode rfl rfl rfl natCast_p256ANat.symm rfl mem_zmultiples_G d x

/-- `(decodeSubgroup d w).isSome` agrees with `isElemSubgroup (d, w)`. -/
@[simp] theorem isSome_decodeSubgroup_eq_isElemSubgroup (p : Unit × List Bool) :
    (decodeSubgroup p.1 p.2).isSome = isElemSubgroup p :=
  isSome_decodeCofactorOneSubgroup_eq rfl rfl rfl natCast_p256ANat.symm rfl mem_zmultiples_G p

/-- `isElemSubgroup` is computable in polynomial time. -/
theorem computableInPolyTime_isElemSubgroup :
    ComputableInPolyTime isElemSubgroup (encProd encUnit encBits) encBool :=
  computableInPolyTime_isOnShortWeierstrassRaw p256P p256ANat p256BNat

/-- NIST P-256 (`P256Subgroup`) packaged as a `Cslib.Crypto.DecodablePrimeOrderGroupFamily`. -/
@[expose] def p256DecodableGroupFamily : Cslib.Crypto.DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := p256GroupFamily
  decode := decodeSubgroup
  decode_encode := decodeSubgroup_encode
  encode_eq_of_decode_eq_some := encode_eq_of_decodeSubgroup_eq_some
  computableInPolyTime_isElem :=
    computableInPolyTime_isElemSubgroup.of_enc_eq fun p =>
      congrArg encBool (isSome_decodeSubgroup_eq_isElemSubgroup p)

end Cslib.Crypto.P256
