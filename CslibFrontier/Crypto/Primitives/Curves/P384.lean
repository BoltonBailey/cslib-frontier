/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassSEC1
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.Map

/-!
# NIST P-384 (`secp384r1`) Elliptic Curve

Canonical formalization of the NIST P-384 (`secp384r1`) prime-order elliptic curve from
[NIST SP 800-186][NISTSP800186], Section 3.2.1.4 (referenced by [NIST FIPS 186-5][NISTFIPS1865],
Section 6.1, with SEC 1 point serialization and CFRG hybrid-KEM scalar derivation):

* Prime base field `Fp384 := ZMod p384P` with `p384P = 2^384 - 2^128 - 2^96 + 2^32 - 1`, and
  prime basepoint order `p384N`. Both `p384P` and `p384N` are proved prime in the kernel using
  `Cslib.Pratt.prime_of_certifies` and `decide +kernel` (without `native_decide` or axioms).
* Short Weierstrass model `p384Curve : WeierstrassCurve Fp384` (`y² = p384Cubic x`), proved
  nonsingular (`p384Curve.IsElliptic`) via nonzero discriminant.
* Standard generator `G : P384Point`, proved on-curve, nonzero, and satisfying `p384N • G = 0` via
  shared executable short-Weierstrass arithmetic (`ShortWeierstrassRaw`, specialized to `rawAdd`,
  `rawSmul`) proved equivalent to Mathlib's `WeierstrassCurve.Affine.Point` group law.
* Canonical SEC 1 uncompressed (`0x04 || x || y`, 97 bytes), compressed (`0x02`/`0x03 || x`,
  49 bytes), and infinity (`[0x00]`) point encodings and decoder `decodeSEC1`, using
  `p384P ≡ 3 (mod 4)` square roots, with two-sided round-trip theorems (`decodeSEC1_eq_some_iff`)
  and the 48-byte big-endian `x`-coordinate serializer `encodeXCoord` (with exact `{P, -P}` fiber
  characterization `encodeXCoord_eq_iff`).
* `P384Subgroup := AddSubgroup.zmultiples G` of exact prime cardinality `p384N`, proved equal to
  the full curve (`natCard_P384Point : Nat.card P384Point = p384N`, `zmultiples_G_eq_top`,
  cofactor `1`) via Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`), packaged as
  both `p384GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily` and
  `p384DecodableGroupFamily : Cslib.Crypto.DecodablePrimeOrderGroupFamily`.
* Concrete 48-byte rejection-sampling scalar derivation `randomScalarP384` (matching
  `draft-irtf-cfrg-concrete-hybrid-kems`, Section 3.1.1), with exact output PMF on uniform
  `FixedBytes 48` seeds and proved rejection-failure bound `< 2 ^ (-192)`.

## Main definitions

* `Cslib.Crypto.P384.p384P`, `p384N`, `p384A`, `p384B`, `p384Cubic`: NIST SP 800-186 domain
  parameters and curve cubic.
* `Cslib.Crypto.P384.Fp384`, `p384Curve`, `P384Point`, `G`: base field, Weierstrass curve, point
  group, and basepoint.
* `Cslib.Crypto.P384.AffineNat`, `toRaw`, `rawAdd`, `rawSmul`: executable short-Weierstrass
  arithmetic in `ℕ` backed by `Cslib.Crypto.ShortWeierstrassRaw`.
* `Cslib.Crypto.P384.sqrtFp384`, `encodeUncompressed`, `encodeCompressed`, `decodeSEC1`,
  `encodeXCoord`: square-root helper, canonical SEC 1 point serialization, and 48-byte
  `x`-coordinate serializer.
* `Cslib.Crypto.P384.P384Subgroup`, `p384GroupFamily`, `p384DecodableGroupFamily`: prime-order
  cyclic subgroup and `PrimeOrderGroupFamily` / `DecodablePrimeOrderGroupFamily` instances.
* `Cslib.Crypto.P384.randomScalarP384`: 48-byte big-endian rejection-sampling scalar derivation.

## Main results

* `Cslib.Crypto.P384.p384P_prime`, `p384N_prime`: kernel-checked Pratt primality theorems.
* `Cslib.Crypto.P384.p384Curve_Δ_ne_zero`: `p384Curve` is an elliptic curve (`IsElliptic`).
* `Cslib.Crypto.P384.rawAdd_toRaw`, `rawSmul_toRaw`: exact agreement between executable
  arithmetic and Mathlib's `WeierstrassCurve.Affine.Point` group law.
* `Cslib.Crypto.P384.p384N_smul_G`, `card_P384Subgroup`, `natCard_P384Point`,
  `zmultiples_G_eq_top`: exact prime order `p384N` of `G` and cofactor-1 curve order via Hasse's
  bound.
* `Cslib.Crypto.P384.decodeSEC1_encodeUncompressed`, `decodeSEC1_encodeCompressed`,
  `decodeSEC1_eq_some_iff`, `encodeXCoord_eq_iff`: canonical SEC 1 round-trip, rejection, and
  `x`-coordinate fiber theorems.
* `Cslib.Crypto.P384.randomScalarP384_pmf_some`, `randomScalarP384_pmf_none`,
  `randomScalarP384_failure_prob_lt`: exact distribution and `< 2 ^ (-192)` failure bound for
  `randomScalarP384`.

## References

* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Section 3.2.1.4.
* [National Institute of Standards and Technology, *Digital Signature Standard (DSS)*,
  FIPS PUB 186-5, February 2023][NISTFIPS1865], Section 6.1.
-/

public section

namespace Cslib.Crypto.P384

open Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Domain parameters and kernel-checked Pratt primality -/

/-- NIST P-384 base field prime `p = 2^384 - 2^128 - 2^96 + 2^32 - 1` ([NISTSP800186],
Section 3.2.1.4). -/
@[expose] def p384P : ℕ :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff

/-- NIST P-384 basepoint order `n` ([NISTSP800186], Section 3.2.1.4). -/
@[expose] def p384N : ℕ :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

/-- NIST P-384 short-Weierstrass coefficient `a = p - 3 ≡ -3 (mod p)` as a natural number. -/
@[expose] def p384ANat : ℕ := p384P - 3

/-- NIST P-384 short-Weierstrass coefficient `b` as a natural number ([NISTSP800186],
Section 3.2.1.4). -/
@[expose] def p384BNat : ℕ :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

/-- NIST P-384 basepoint `x`-coordinate as a natural number ([NISTSP800186], Section 3.2.1.4). -/
@[expose] def p384GxNat : ℕ :=
  0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7

/-- NIST P-384 basepoint `y`-coordinate as a natural number ([NISTSP800186], Section 3.2.1.4). -/
@[expose] def p384GyNat : ℕ :=
  0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f

/-- Closed-form Solinas identity `p384P = 2^384 - 2^128 - 2^96 + 2^32 - 1`. -/
theorem p384P_eq : p384P = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by
  decide +kernel

/-- `p384P ≡ 3 (mod 4)`, enabling direct square-root extraction `a ^ ((p + 1) / 4)`. -/
theorem p384P_mod_four : p384P % 4 = 3 := by decide

/-- Every field element fits in 48 big-endian bytes (`p384P < 256 ^ 48`). -/
theorem p384P_lt_two_pow_384 : p384P < 256 ^ 48 := by decide

/-- Every scalar modulo `p384N` fits in 48 big-endian bytes (`p384N < 256 ^ 48`). -/
theorem p384N_lt_two_pow_384 : p384N < 256 ^ 48 := by decide

private def p384PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨67, 2, [2, 3, 11]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨47, 5, [2, 23]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨157, 5, [2, 2, 3, 13]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨1373, 2, [2, 2, 7, 7, 7]⟩
  , ⟨79, 3, [2, 3, 13]⟩
  , ⟨2213, 2, [2, 2, 7, 79]⟩
  , ⟨2862218959, 3, [2, 3, 157, 1373, 2213]⟩
  , ⟨807145746439, 3, [2, 3, 47, 2862218959]⟩
  , ⟨29, 2, [2, 2, 7]⟩
  , ⟨233, 3, [2, 2, 2, 29]⟩
  , ⟨8389, 6, [2, 2, 3, 3, 233]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨38557, 2, [2, 2, 3, 3, 3, 3, 7, 17]⟩
  , ⟨271, 6, [2, 3, 3, 3, 5]⟩
  , ⟨3253, 2, [2, 2, 3, 271]⟩
  , ⟨312289, 14, [2, 2, 2, 2, 2, 3, 3253]⟩
  , ⟨131, 2, [2, 5, 13]⟩
  , ⟨263, 5, [2, 131]⟩
  , ⟨1579, 3, [2, 3, 263]⟩
  , ⟨6317, 2, [2, 2, 1579]⟩
  , ⟨59, 2, [2, 29]⟩
  , ⟨599, 7, [2, 13, 23]⟩
  , ⟨661, 2, [2, 2, 3, 5, 11]⟩
  , ⟨513928823, 5, [2, 11, 59, 599, 661]⟩
  , ⟨53448597593, 3, [2, 2, 2, 13, 513928823]⟩
  , ⟨1357291859799823621, 2, [2, 2, 3, 5, 67, 6317, 53448597593]⟩
  , ⟨181, 2, [2, 2, 3, 3, 5]⟩
  , ⟨211, 2, [2, 3, 5, 7]⟩
  , ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩
  , ⟨105957871, 3, [2, 3, 5, 19, 211, 881]⟩
  , ⟨139, 2, [2, 3, 23]⟩
  , ⟨21407, 5, [2, 7, 11, 139]⟩
  , ⟨246608641, 19, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 21407]⟩
  , ⟨529709925838459440593, 3, [2, 2, 2, 2, 7, 181, 105957871, 246608641]⟩
  , ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩
  , ⟨6051631, 6, [2, 3, 5, 13, 59, 263]⟩
  , ⟨336757, 2, [2, 2, 3, 7, 19, 211]⟩
  , ⟨41, 6, [2, 2, 2, 5]⟩
  , ⟨43, 3, [2, 3, 7]⟩
  , ⟨1033, 5, [2, 2, 2, 3, 43]⟩
  , ⟨568151, 17, [2, 5, 5, 11, 1033]⟩
  , ⟨73, 5, [2, 2, 2, 3, 3]⟩
  , ⟨293, 2, [2, 2, 73]⟩
  , ⟨3517, 2, [2, 2, 3, 293]⟩
  , ⟨61, 2, [2, 2, 3, 5]⟩
  , ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩
  , ⟨363557, 2, [2, 2, 97, 937]⟩
  , ⟨532247449, 7, [2, 2, 2, 3, 61, 363557]⟩
  , ⟨44925942675193, 5, [2, 2, 2, 3, 3517, 532247449]⟩
  , ⟨35581458644053887931343, 5, [2, 17, 41, 568151, 44925942675193]⟩
  , ⟨23964610537191310276190549303, 5, [2, 336757, 35581458644053887931343]⟩
  , ⟨862725979338887169942859774909, 2, [2, 2, 3, 3, 23964610537191310276190549303]⟩
  , ⟨20705423504133292078628634597817, 5, [2, 2, 2, 3, 862725979338887169942859774909]⟩
  , ⟨413244619895455989650825325680172591660047, 5,
      [2, 17, 97, 6051631, 20705423504133292078628634597817]⟩
  , ⟨12397338596863679689524759770405177749801411, 2,
      [2, 3, 5, 413244619895455989650825325680172591660047]⟩
  , ⟨0x23108c4e1b4108ec0ae7f9ac9f118677a6c53e44fd12fcacc07b805145240aae82349d3ce0e376778bd1, 3,
      [2, 2, 2, 2, 11, 11, 11, 8389, 38557, 312289, 1357291859799823621, 529709925838459440593,
        12397338596863679689524759770405177749801411]⟩
  , ⟨p384P, 19,
      [2, 19, 67, 807145746439,
        0x23108c4e1b4108ec0ae7f9ac9f118677a6c53e44fd12fcacc07b805145240aae82349d3ce0e376778bd1]⟩
  , ⟨1553, 3, [2, 2, 2, 2, 97]⟩
  , ⟨151, 6, [2, 3, 5, 5]⟩
  , ⟨34429, 2, [2, 2, 3, 19, 151]⟩
  , ⟨31, 3, [2, 3, 5]⟩
  , ⟨1117, 2, [2, 2, 3, 3, 31]⟩
  , ⟨455737, 11, [2, 2, 2, 3, 17, 1117]⟩
  , ⟨154950581, 2, [2, 2, 5, 17, 455737]⟩
  , ⟨491, 2, [2, 5, 7, 7]⟩
  , ⟨89, 3, [2, 2, 2, 11]⟩
  , ⟨3739, 7, [2, 3, 7, 89]⟩
  , ⟨290064143, 5, [2, 79, 491, 3739]⟩
  , ⟨120699720968197491947347, 3, [2, 3, 13, 34429, 154950581, 290064143]⟩
  , ⟨1124679999981664229965379347, 2, [2, 3, 1553, 120699720968197491947347]⟩
  , ⟨173, 2, [2, 2, 43]⟩
  , ⟨347, 2, [2, 173]⟩
  , ⟨179, 2, [2, 89]⟩
  , ⟨1276987, 2, [2, 3, 29, 41, 179]⟩
  , ⟨163, 2, [2, 3, 3, 3, 3]⟩
  , ⟨653, 2, [2, 2, 163]⟩
  , ⟨16979, 2, [2, 13, 653]⟩
  , ⟨1087, 3, [2, 3, 181]⟩
  , ⟨4349, 2, [2, 2, 1087]⟩
  , ⟨8699, 2, [2, 4349]⟩
  , ⟨330563, 2, [2, 19, 8699]⟩
  , ⟨1436833069313, 3, [2, 2, 2, 2, 2, 2, 2, 2, 16979, 330563]⟩
  , ⟨251, 6, [2, 5, 5, 5]⟩
  , ⟨248431, 3, [2, 3, 5, 7, 7, 13, 13]⟩
  , ⟨113, 3, [2, 2, 2, 2, 7]⟩
  , ⟨37447, 3, [2, 3, 79, 79]⟩
  , ⟨8463023, 5, [2, 113, 37447]⟩
  , ⟨53, 2, [2, 2, 13]⟩
  , ⟨107, 2, [2, 53]⟩
  , ⟨37, 2, [2, 2, 3, 3]⟩
  , ⟨149, 2, [2, 2, 37]⟩
  , ⟨311, 17, [2, 5, 31]⟩
  , ⟨9863677, 5, [2, 2, 3, 3, 311, 881]⟩
  , ⟨37344768852931, 3, [2, 3, 5, 7, 11, 11, 149, 9863677]⟩
  , ⟨55942463741690639, 7, [2, 7, 107, 37344768852931]⟩
  , ⟨64901, 2, [2, 2, 5, 5, 11, 59]⟩
  , ⟨659, 2, [2, 7, 47]⟩
  , ⟨421, 2, [2, 2, 3, 5, 7]⟩
  , ⟨272109983, 5, [2, 19, 73, 233, 421]⟩
  , ⟨228572385721, 23, [2, 2, 2, 3, 5, 7, 272109983]⟩
  , ⟨23314383343543, 3, [2, 3, 17, 228572385721]⟩
  , ⟨426632512014427833817, 11, [2, 2, 2, 3, 13, 89, 659, 23314383343543]⟩
  , ⟨1495199339761412565498084319, 6, [2, 3, 3, 3, 64901, 426632512014427833817]⟩
  , ⟨17942392077136950785977011829, 6, [2, 2, 3, 1495199339761412565498084319]⟩
  , ⟨1059392654943455286185473617842338478315215895509773412096307, 2,
      [2, 251, 248431, 8463023, 55942463741690639, 17942392077136950785977011829]⟩
  , ⟨3055465788140352002733946906144561090641249606160407884365391979704929268480326390471, 12,
      [2, 3, 5, 151, 347, 1276987, 1436833069313,
        1059392654943455286185473617842338478315215895509773412096307]⟩
  , ⟨p384N, 2,
      [2, 3, 3, 7, 7, 13, 1124679999981664229965379347,
        3055465788140352002733946906144561090641249606160407884365391979704929268480326390471]⟩ ]

private theorem p384PrattCert_valid : Cslib.Pratt.check p384PrattCert = true := by
  decide +kernel

/-- The NIST P-384 base field modulus `p384P` is prime (certified via `Cslib.Pratt`). -/
theorem p384P_prime : Nat.Prime p384P :=
  Cslib.Pratt.prime_of_certifies (cert := p384PrattCert) (by
    rw [Cslib.Pratt.Certifies, p384PrattCert_valid, Bool.true_and]
    decide)

/-- The NIST P-384 basepoint order `p384N` is prime (certified via `Cslib.Pratt`). -/
theorem p384N_prime : Nat.Prime p384N :=
  Cslib.Pratt.prime_of_certifies (cert := p384PrattCert) (by
    rw [Cslib.Pratt.Certifies, p384PrattCert_valid, Bool.true_and]
    decide)

instance : Fact p384P.Prime := ⟨p384P_prime⟩
instance : Fact p384N.Prime := ⟨p384N_prime⟩
instance : NeZero p384P := ⟨p384P_prime.ne_zero⟩
instance : NeZero p384N := ⟨p384N_prime.ne_zero⟩

/-! ### Base field, Weierstrass curve, and basepoint -/

/-- The NIST P-384 prime base field `𝔽_{p384P}`. -/
abbrev Fp384 := ZMod p384P

/-- The NIST P-384 curve coefficient `a = -3` in `Fp384`. -/
@[expose] def p384A : Fp384 := (-3 : Fp384)

/-- The NIST P-384 curve coefficient `b` in `Fp384`. -/
@[expose] def p384B : Fp384 := (p384BNat : Fp384)

/-- The NIST P-384 short-Weierstrass cubic `g(x) = x³ + p384A * x + p384B`. -/
@[expose] def p384Cubic (x : Fp384) : Fp384 := x ^ 3 + p384A * x + p384B

/-- Casting `p384ANat` into `Fp384` equals `p384A = -3`. -/
@[simp, scoped grind =] theorem natCast_p384ANat : (p384ANat : Fp384) = p384A := by
  rw [p384ANat, Nat.cast_sub (by decide : 3 ≤ p384P), ZMod.natCast_self, zero_sub]
  rfl

/-- The NIST P-384 elliptic curve `y² = x³ - 3x + b` over `Fp384`. -/
@[expose] def p384Curve : WeierstrassCurve Fp384 := ⟨0, 0, 0, p384A, p384B⟩

/-- The affine model of `p384Curve`. -/
abbrev P384Affine : WeierstrassCurve.Affine Fp384 := p384Curve.toAffine

/-- The additive group of affine points (with infinity) on NIST P-384. -/
abbrev P384Point : Type := P384Affine.Point

/-- The discriminant of `p384Curve` in short-Weierstrass form is `-16 * (4a³ + 27b²)`. -/
theorem p384Curve_Δ_eq :
    p384Curve.Δ = -(16 * (4 * p384A ^ 3 + 27 * p384B ^ 2)) := by
  dsimp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, p384Curve]
  ring

/-- The discriminant of NIST P-384 is nonzero modulo `p384P`. -/
theorem p384Curve_Δ_ne_zero : p384Curve.Δ ≠ 0 := by
  have hndvd : ¬ p384P ∣ 16 * (4 * p384ANat ^ 3 + 27 * p384BNat ^ 2) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    decide +kernel
  rw [p384Curve_Δ_eq, neg_ne_zero, ← natCast_p384ANat, p384B]
  exact_mod_cast (mt (ZMod.natCast_eq_zero_iff _ _).mp hndvd)

instance : p384Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact p384Curve_Δ_ne_zero

/-- Simplified affine curve equation `y² = p384Cubic x` for `P384Affine`. -/
@[simp, scoped grind =] theorem P384Affine_equation_iff (x y : Fp384) :
    P384Affine.Equation x y ↔ y ^ 2 = p384Cubic x := by
  simp [WeierstrassCurve.Affine.equation_iff, P384Affine, p384Curve, p384Cubic]

/-- On `P384Affine`, every curve solution is nonsingular. -/
theorem P384Affine_nonsingular_iff (x y : Fp384) :
    P384Affine.Nonsingular x y ↔ P384Affine.Equation x y :=
  (P384Affine.equation_iff_nonsingular_of_Δ_ne_zero p384Curve_Δ_ne_zero).symm

/-- NIST P-384 basepoint `x`-coordinate in `Fp384`. -/
@[expose] def Gx : Fp384 := (p384GxNat : Fp384)

/-- NIST P-384 basepoint `y`-coordinate in `Fp384`. -/
@[expose] def Gy : Fp384 := (p384GyNat : Fp384)

/-- The NIST P-384 basepoint `(Gx, Gy)` lies on `p384Curve`. -/
theorem G_equation : P384Affine.Equation Gx Gy := by
  rw [P384Affine_equation_iff, p384Cubic, Gx, Gy, ← natCast_p384ANat, p384B]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff' _ _ p384P).mpr (by
    decide +kernel :
      p384GyNat ^ 2 % p384P = (p384GxNat ^ 3 + p384ANat * p384GxNat + p384BNat) % p384P)

/-- The NIST P-384 basepoint `(Gx, Gy)` is nonsingular on `p384Curve`. -/
theorem G_nonsingular : P384Affine.Nonsingular Gx Gy :=
  (P384Affine_nonsingular_iff Gx Gy).mpr G_equation

/-- The standard NIST P-384 basepoint `G` on `p384Curve`. -/
@[expose] def G : P384Point := WeierstrassCurve.Affine.Point.some Gx Gy G_nonsingular

/-- The NIST P-384 basepoint `G` is not the point at infinity. -/
theorem G_ne_zero : G ≠ 0 := by
  simp [G]

/-! ### Executable short-Weierstrass arithmetic -/

/-- Natural-number affine coordinates `(x, y)` for executable P-384 arithmetic. -/
abbrev AffineNat : Type := RawAffine ℕ

/-- Bit-string encoding of `Option AffineNat`: empty word for `none` (infinity), `true ::`
followed by framed `x` and unframed `y` for `some P`. -/
abbrev encRawPoint : Option AffineNat ↪ List Bool :=
  ShortWeierstrassRaw.encRawPoint ℕ encNat

/-- Total polynomial-time decoder inverting `encRawPoint`. -/
abbrev decRawPoint : Decoder encRawPoint :=
  ShortWeierstrassRaw.decRawPoint Decoder.nat

/-- Extract canonical natural-number coordinates (`< p384P`) from a `P384Point`. -/
abbrev toRaw : P384Point → Option AffineNat :=
  ShortWeierstrassRaw.toRaw (W := p384Curve) ZMod.val

/-- `toRaw` on the basepoint `G` produces `(p384GxNat, p384GyNat)`. -/
theorem toRaw_G : toRaw G = some ⟨p384GxNat, p384GyNat⟩ := by
  simp [toRaw, G, Gx, Gy, ZMod.val_natCast_of_lt (by decide : p384GxNat < p384P),
    ZMod.val_natCast_of_lt (by decide : p384GyNat < p384P)]

/-- Distinct points on `p384Curve` have distinct raw coordinates. -/
theorem toRaw_injective : Function.Injective toRaw :=
  ShortWeierstrassRaw.toRaw_injective (ZMod.val_injective p384P)

/-- Executable short-Weierstrass addition on `Option AffineNat` modulo `p384P`. -/
abbrev rawAdd : Option AffineNat → Option AffineNat → Option AffineNat :=
  ShortWeierstrassRaw.rawAdd (primeFieldOps p384P) p384ANat

/-- `rawAdd` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `p384Curve`. -/
theorem rawAdd_toRaw (P Q : P384Point) : rawAdd (toRaw P) (toRaw Q) = toRaw (P + Q) :=
  ShortWeierstrassRaw.rawAdd_toRaw (primeFieldSpec p384P) rfl rfl rfl natCast_p384ANat.symm P Q

/-- Executable MSB-first scalar multiplication on `Option AffineNat`. -/
abbrev rawSmul : ℕ → Option AffineNat → Option AffineNat :=
  ShortWeierstrassRaw.rawSmul rawAdd (rawNorm (primeFieldOps p384P)) none

/-- `rawSmul k` agrees with `k • P` on `p384Curve`. -/
theorem rawSmul_toRaw (k : ℕ) (P : P384Point) : rawSmul k (toRaw P) = toRaw (k • P) :=
  ShortWeierstrassRaw.rawSmul_toRaw rfl (rawNorm_toRaw (primeFieldSpec p384P)) rawAdd_toRaw k P

private def rawSmulMSB : ℕ → ℕ → Option AffineNat → Option AffineNat → Option AffineNat
  | 0, _, _, acc => acc
  | fuel + 1, k, base, acc =>
    let acc' := rawSmulMSB fuel (k / 2) base acc
    let dbl := rawAdd acc' acc'
    if k % 2 == 1 then rawAdd dbl base else dbl

private theorem rawSmulMSB_toRaw (fuel k : ℕ) (base acc : P384Point) (hk : k < 2 ^ fuel) :
    rawSmulMSB fuel k (toRaw base) (toRaw acc) = toRaw (2 ^ fuel • acc + k • base) := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rawSmulMSB]
  | succ fuel ih =>
    have hdiv : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
    have hmod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    simp only [rawSmulMSB, ih (k / 2) hdiv, rawAdd_toRaw]
    split_ifs with hodd
    · have h1 : k % 2 = 1 := beq_iff_eq.mp hodd
      congr 1
      conv_rhs => rw [hmod, h1]
      rw [Nat.pow_succ', mul_nsmul', two_nsmul, add_nsmul, one_nsmul, mul_nsmul', two_nsmul]
      abel
    · have h0 : k % 2 = 0 := by
        have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hodd)
        omega
      congr 1
      conv_rhs => rw [hmod, h0]
      rw [Nat.pow_succ', mul_nsmul', two_nsmul, add_zero, mul_nsmul', two_nsmul]
      abel

private def checkHornerChain (base : Option AffineNat) :
    Option AffineNat → List (ℕ × Option AffineNat) → Option AffineNat → Bool
  | cur, [], target => cur == target
  | cur, (limb, next) :: rest, target =>
    decide (limb < 2 ^ 32) && (rawSmulMSB 32 limb base cur == next) &&
      checkHornerChain base next rest target

private def hornerVal : ℕ → List (ℕ × Option AffineNat) → ℕ
  | acc, [] => acc
  | acc, (limb, _) :: rest => hornerVal (2 ^ 32 * acc + limb) rest

private theorem checkHornerChain_sound (base : P384Point) :
    ∀ (steps : List (ℕ × Option AffineNat)) (m : ℕ) (cur target : Option AffineNat),
      toRaw (m • base) = cur →
      checkHornerChain (toRaw base) cur steps target = true →
      toRaw (hornerVal m steps • base) = target
  | [], m, cur, target, hcur, hchk => by
    simp only [checkHornerChain, beq_iff_eq] at hchk
    simpa [hornerVal, hchk] using hcur
  | (limb, next) :: rest, m, cur, target, hcur, hchk => by
    simp only [checkHornerChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hstep : toRaw ((2 ^ 32 * m + limb) • base) = next := by
      rw [add_nsmul, mul_nsmul', ← rawSmulMSB_toRaw 32 limb base (m • base) hchk.1.1, hcur,
        hchk.1.2]
    exact checkHornerChain_sound base rest (2 ^ 32 * m + limb) next target hstep hchk.2

private def p384Mid1 : Option AffineNat := some (RawAffine.mk
  0x6488912f76b3b099a8d5244c34bd18b398ad613b216d2cadb2a2e89030c096cdb86128ab7f618af3c9fde3e2f6bd0c1e
  0x6a8e65ff892903790b6a28cae02e411976852bd4002a46746a6da69f56f2c039403ee4f5f9f09bfcc3efa172c19d36ce
)
private def p384Mid2 : Option AffineNat := some (RawAffine.mk
  0xedffedaa638c9f2f1624d6174d21cc7f1ab0a27109a538680d22a8038a4ddf4bb0db19c2bacc9fdca9fbf1bf31528b72
  0x90e979bb7b5672a75084d80ab8a76886cc7fd98f52b32254bb4b1b3e17866446f6d8b595a9d3a11bd5f50158b9dda2f1
)
private def p384OrderSteps1 : List (ℕ × Option AffineNat) := [
  (0xffffffff, some (RawAffine.mk
  0x87f848cc5b1f5b35f1f4b41f36c711fddff923476380b9bacd8f17aaef082f2e3cb013872310f24a9e91f5e697bc06f1
  0x653210ed6ce50bd29245a4c30e4aa93b9944450ee93173a28157b46b8eb1cf2ca51e34ffd434553734e7254deb552f65
  )),
  (0xffffffff, some (RawAffine.mk
  0x127988c63c9328dd60dfd83b205a3ae1123e7f8f89e7d9e726c1f58ea69039a6e24efc663a13fde1af118ef7617501ff
  0xfa5a1db9013191fad4311e5ebe5c4d37cd63c1ee5337ecec8baa7efe5774e95701476776ac4a3fe80eac6612282529a9
  )),
  (0xffffffff, some (RawAffine.mk
  0xbaac2a11737aa82e4813b41d785143251494915bf86ecc5daff1c5630b161411a8dbbcaca70d49bc9e42211289932178
  0x5d1519d1e04d5f69424327ecd2a1bd5e51426088eaf88612b78d90015896f7ee563c325940abad953b2ca660ff65802f
  )),
  (0xffffffff, p384Mid1)
]
private def p384OrderSteps2 : List (ℕ × Option AffineNat) := [
  (0xffffffff, some (RawAffine.mk
  0x7198d988d8123a39e940d2dafe5bc83673a50315c3367fea1cd8a6a00423ff28b2acaccf5e6d1568b8ab4a78dfec8495
  0xc8df32d3e5c522c67d1e37b760802fc2ebd00499b8cf15529b8cb40cfe138e88ce55b72630a57935f051876138829662
  )),
  (0xffffffff, some (RawAffine.mk
  0x730e90447dac560aa1fce5d08d605c328c549f505153eaab712cc1a78a3e1486bda87653bd3c0dbb64868eae18242720
  0x956ab7f4d2096d9061fdc871806ce74914ea5b0b1d7c62955451f99b0e84dcc5a841ff398e0760fd35d70f188477d2bb
  )),
  (0xc7634d81, some (RawAffine.mk
  0xa9df4dcf08deaf3d8d0bfdb388d85a47e0d7fa383d72d997a8ad23ab071b307901a62819bdefed027704353cc9c840fc
  0x8b4d66181527bdb6cfbdef5ff9b4ea1fc6c2f5e0f1784bff7e0f7a60077538c9c98a9768c9a082c59133043f475e35c9
  )),
  (0xf4372ddf, p384Mid2)
]
private def p384OrderSteps3 : List (ℕ × Option AffineNat) := [
  (0x581a0db2, some (RawAffine.mk
  0xf8fd272e94fd7f36050c92db447d4f5042bc4bad53c4d5f9ec7c3086cf2fec6bf31e49d7c1861b6ace340d6168668ec2
  0xcf8a31c5bb91e7cc87239307bec6b8d694b02738eec16cfbc9aa8ff16b276f0a9c1e7f1c3daa4c6f0a9fa300183e364b
  )),
  (0x48b0a77a, some (RawAffine.mk
  0xe5a7c8b99c1d2b900934e3328eaa52c7cb8387479dcf92b79bf28b3fc18106f58dfad4fbf0a5cd9a288c01ae13ca30eb
  0x6cee6b3a4f8856f8410b54a418bc8d8d4f38de1484746e4f400768dcd1501bbf54d3239b367ca9b764aee6fccf8b3ee9
  )),
  (0xecec196a, some (RawAffine.mk
  0x6c343030b27884e86d5ad8545be5b14c652e8d37cfe257d6318f09788aa5615fd7bd90ea50463368a0f5aeeb74cbfc33
  0xe5db6d20be46ab955a880b5c43022f16795c87766e9ffbf208aff28b11e2617f9e336264c407364a517c1d6234d52cd3
  )),
  (0xccc52973, none)
]

private theorem p384OrderSteps1_ok :
    checkHornerChain (some ⟨p384GxNat, p384GyNat⟩) none p384OrderSteps1 p384Mid1 = true := by
  decide +kernel

private theorem p384OrderSteps2_ok :
    checkHornerChain (some ⟨p384GxNat, p384GyNat⟩) p384Mid1 p384OrderSteps2 p384Mid2 = true := by
  decide +kernel

private theorem p384OrderSteps3_ok :
    checkHornerChain (some ⟨p384GxNat, p384GyNat⟩) p384Mid2 p384OrderSteps3 none = true := by
  decide +kernel

/-- The NIST P-384 basepoint `G` has order dividing `p384N`: `p384N • G = 0`. -/
theorem p384N_smul_G : p384N • G = 0 := by
  have h1 := checkHornerChain_sound G p384OrderSteps1 0 none p384Mid1
    (by simp [toRaw]) (toRaw_G ▸ p384OrderSteps1_ok)
  have h2 := checkHornerChain_sound G p384OrderSteps2 _ p384Mid1 p384Mid2 h1
    (toRaw_G ▸ p384OrderSteps2_ok)
  have h3 := checkHornerChain_sound G p384OrderSteps3 _ p384Mid2 none h2
    (toRaw_G ▸ p384OrderSteps3_ok)
  have hn : hornerVal (hornerVal (hornerVal 0 p384OrderSteps1) p384OrderSteps2)
      p384OrderSteps3 = p384N := by decide +kernel
  exact toRaw_injective (by rw [← hn, h3]; rfl)

/-! ### Square roots in `Fp384`, SEC 1 serialization, and `x`-coordinate helper -/

/-- Square-root exponent `(p384P + 1) / 4` (valid because `p384P ≡ 3 (mod 4)`). -/
@[expose] def sqrtExp : ℕ := (p384P + 1) / 4

/-- Candidate square root `a ^ ((p384P + 1) / 4)` in `Fp384`, evaluated via `Nat.powMod`. -/
@[expose] def sqrtFp384 (a : Fp384) : Fp384 :=
  (Nat.powMod a.val sqrtExp p384P : Fp384)

/-- `sqrtFp384 a` equals `a ^ sqrtExp` in `Fp384`. -/
theorem sqrtFp384_eq_pow (a : Fp384) : sqrtFp384 a = a ^ sqrtExp :=
  ShortWeierstrassSEC1.sqrt3Mod4_eq_pow p384P a

/-- Whenever `a : Fp384` is a square, `(sqrtFp384 a) ^ 2 = a`. -/
theorem sqrtFp384_sq_of_isSquare {a : Fp384} (ha : IsSquare a) : (sqrtFp384 a) ^ 2 = a :=
  ShortWeierstrassSEC1.sqrt3Mod4_sq_of_isSquare p384P_mod_four ha

/-- An element `a : Fp384` is a square if and only if `(sqrtFp384 a) ^ 2 = a`. -/
theorem isSquare_iff_sqrtFp384_sq (a : Fp384) : IsSquare a ↔ (sqrtFp384 a) ^ 2 = a :=
  ShortWeierstrassSEC1.isSquare_iff_sqrt3Mod4_sq p384P_mod_four a

/-- Canonical SEC 1 uncompressed point encoding: `[0x00]` for infinity, `0x04 || x || y` (97 bytes)
for finite affine points. -/
@[expose] def encodeUncompressed (P : P384Point) : List Byte :=
  ShortWeierstrassSEC1.encodeUncompressed 48 P

/-- Canonical SEC 1 compressed point encoding: `[0x00]` for infinity, `(0x02 | 0x03) || x`
(49 bytes) for finite affine points, where `0x02` denotes even `y.val` and `0x03` denotes odd. -/
@[expose] def encodeCompressed (P : P384Point) : List Byte :=
  ShortWeierstrassSEC1.encodeCompressed 48 P

/-- `encodeUncompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeUncompressed_zero : encodeUncompressed 0 = [0x00] := rfl

/-- `encodeCompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeCompressed_zero : encodeCompressed 0 = [0x00] := rfl

/-- Byte length of `encodeUncompressed`: `1` for infinity and `97` for finite points. -/
theorem encodeUncompressed_length (P : P384Point) :
    (encodeUncompressed P).length = if P = 0 then 1 else 97 :=
  ShortWeierstrassSEC1.encodeUncompressed_length 48 P

/-- Every finite NIST P-384 point has a 97-byte uncompressed SEC 1 encoding. -/
theorem length_encodeUncompressed {P : P384Point} (hP : P ≠ 0) :
    (encodeUncompressed P).length = 97 := by
  rw [encodeUncompressed_length, ite_eq_right hP]

/-- Byte length of `encodeCompressed`: `1` for infinity and `49` for finite points. -/
theorem encodeCompressed_length (P : P384Point) :
    (encodeCompressed P).length = if P = 0 then 1 else 49 :=
  ShortWeierstrassSEC1.encodeCompressed_length 48 P

/-- Canonical SEC 1 point decoder accepting `[0x00]`, 49-byte compressed encodings (`0x02`/`0x03`),
and 97-byte uncompressed encodings (`0x04`), rejecting non-canonical coordinates (`≥ p384P`),
off-curve coordinates, and malformed prefixes or lengths. -/
@[expose] def decodeSEC1 (bs : List Byte) : Option P384Point :=
  ShortWeierstrassSEC1.decodeSEC1 48 bs

/-- The empty byte list is rejected by `decodeSEC1`. -/
@[simp, scoped grind =] theorem decodeSEC1_nil : decodeSEC1 [] = none := rfl

/-- Decoding an uncompressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeUncompressed (P : P384Point) :
    decodeSEC1 (encodeUncompressed P) = some P :=
  ShortWeierstrassSEC1.decodeSEC1_encodeUncompressed 48 p384P_lt_two_pow_384.le P

/-- Decoding a compressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeCompressed (P : P384Point) :
    decodeSEC1 (encodeCompressed P) = some P :=
  ShortWeierstrassSEC1.decodeSEC1_encodeCompressed 48 p384P_mod_four p384P_lt_two_pow_384.le P

/-- Complete characterization of `decodeSEC1`: a byte string decodes to `P` if and only if it is
the canonical uncompressed or canonical compressed SEC 1 encoding of `P`. Every malformed,
non-canonical (`≥ p384P`), wrong-length, or off-curve byte string is rejected (`none`). -/
theorem decodeSEC1_eq_some_iff (bs : List Byte) (P : P384Point) :
    decodeSEC1 bs = some P ↔ bs = encodeUncompressed P ∨ bs = encodeCompressed P :=
  ShortWeierstrassSEC1.decodeSEC1_eq_some_iff 48 p384P_mod_four p384P_lt_two_pow_384.le bs P

/-- Serialize the `x`-coordinate of a finite NIST P-384 point as 48 big-endian bytes
(matching `ElementToSharedSecret` in `draft-irtf-cfrg-concrete-hybrid-kems`, Section 3.1.1),
returning `none` for the point at infinity `0`. -/
@[expose] def encodeXCoord (P : P384Point) : Option (List Byte) :=
  ShortWeierstrassSEC1.encodeXCoord 48 P

/-- `encodeXCoord 0 = none`. -/
@[simp, scoped grind =] theorem encodeXCoord_zero : encodeXCoord 0 = none := rfl

/-- `encodeXCoord P` returns `none` if and only if `P` is the point at infinity `0`. -/
theorem encodeXCoord_eq_none_iff (P : P384Point) : encodeXCoord P = none ↔ P = 0 :=
  ShortWeierstrassSEC1.encodeXCoord_eq_none_iff 48 P

/-- Every output of `encodeXCoord` has exact length 48 bytes. -/
theorem length_encodeXCoord {P : P384Point} {bs : List Byte} (h : encodeXCoord P = some bs) :
    bs.length = 48 :=
  ShortWeierstrassSEC1.length_encodeXCoord 48 h

/-- Negating a point on `p384Curve` preserves its `x`-coordinate encoding. -/
@[simp, scoped grind =] theorem encodeXCoord_neg (P : P384Point) :
    encodeXCoord (-P) = encodeXCoord P :=
  ShortWeierstrassSEC1.encodeXCoord_neg 48 P

/-- Two NIST P-384 points share the same `x`-coordinate serialization if and only if they are equal
or additive inverses (`k = 2` preimage characterization for encoded Diffie–Hellman). -/
theorem encodeXCoord_eq_iff (P Q : P384Point) :
    encodeXCoord P = encodeXCoord Q ↔ P = Q ∨ P = -Q :=
  ShortWeierstrassSEC1.encodeXCoord_eq_iff 48 p384P_lt_two_pow_384.le P Q

/-! ### Prime-order subgroup, `PrimeOrderGroupFamily`, and `DecodablePrimeOrderGroupFamily` -/

/-- The cyclic prime-order subgroup of NIST P-384 generated by the standard basepoint `G`. -/
abbrev P384Subgroup : Type := AddSubgroup.zmultiples G

/-- The additive order of the NIST P-384 basepoint `G` is `p384N`. -/
theorem addOrderOf_G : addOrderOf G = p384N :=
  addOrderOf_eq_prime p384N_smul_G G_ne_zero

/-- The cardinality of `P384Subgroup` is `p384N`. -/
theorem card_P384Subgroup : Nat.card P384Subgroup = p384N := by
  rw [Nat.card_zmultiples, addOrderOf_G]

/-- Every element of `P384Subgroup` has order dividing `p384N`. -/
theorem nsmul_p384N (x : P384Subgroup) : p384N • x = 0 :=
  nsmul_zmultiples_eq_zero p384N_smul_G x

instance : Module (ZMod p384N) P384Subgroup :=
  AddCommMonoid.zmodModule nsmul_p384N

/-- The canonical generator of `P384Subgroup`. -/
@[expose] def subgroupGenerator : P384Subgroup :=
  ⟨G, AddSubgroup.mem_zmultiples G⟩

/-- The canonical generator of `P384Subgroup` is nonzero. -/
theorem subgroupGenerator_ne_zero : subgroupGenerator ≠ 0 := fun h =>
  G_ne_zero (congrArg Subtype.val h)

/-- Exact group order of `p384Curve` over `Fp384`: `#P384Point = p384N` (cofactor 1), proved via
Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`). -/
theorem natCard_P384Point : Nat.card P384Point = p384N := by
  have hdvd : p384N ∣ Nat.card P384Point := by
    rw [← addOrderOf_G]
    exact addOrderOf_dvd_natCard G
  obtain ⟨k, hk⟩ := hdvd
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound p384Curve
  rw [ZMod.card, hk] at hhasse
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hhasse
    have hbad : ¬ (((0 : ℕ) : ℤ) - ((p384P : ℤ) + 1)) ^ 2 ≤ 4 * (p384P : ℤ) := by decide +kernel
    exact hbad hhasse
  have hk_le_one : k ≤ 1 := by
    by_contra hgt
    have hk2 : 2 ≤ k := by omega
    have hdiff : ((p384N * 2 : ℕ) : ℤ) - ((p384P : ℤ) + 1) ≤
        ((p384N * k : ℕ) : ℤ) - ((p384P : ℤ) + 1) := by
      have := Nat.mul_le_mul_left p384N hk2
      omega
    have hpos2 : (0 : ℤ) ≤ ((p384N * 2 : ℕ) : ℤ) - ((p384P : ℤ) + 1) := by decide +kernel
    have hsq : (((p384N * 2 : ℕ) : ℤ) - ((p384P : ℤ) + 1)) ^ 2 ≤
        (((p384N * k : ℕ) : ℤ) - ((p384P : ℤ) + 1)) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hdiff hdiff hpos2 (le_trans hpos2 hdiff)
    have hbad : ¬ (((p384N * 2 : ℕ) : ℤ) - ((p384P : ℤ) + 1)) ^ 2 ≤ 4 * (p384P : ℤ) := by
      decide +kernel
    exact hbad (le_trans hsq hhasse)
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]

/-- Every point on `p384Curve` belongs to `AddSubgroup.zmultiples G` (cofactor 1). -/
theorem mem_zmultiples_G (P : P384Point) : P ∈ AddSubgroup.zmultiples G := by
  have : Finite P384Point :=
    Nat.finite_of_card_ne_zero (by rw [natCard_P384Point]; exact p384N_prime.ne_zero)
  have : Fintype P384Point := Fintype.ofFinite P384Point
  have : Fintype P384Subgroup := Fintype.ofFinite P384Subgroup
  have hbij : Function.Bijective (Subtype.val : P384Subgroup → P384Point) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_P384Subgroup,
        natCard_P384Point]⟩
  obtain ⟨⟨Q, hQ⟩, hQP⟩ := hbij.2 P
  exact hQP ▸ hQ

/-- `AddSubgroup.zmultiples G` is the entire NIST P-384 curve group (`cofactor = 1`). -/
theorem zmultiples_G_eq_top : AddSubgroup.zmultiples G = ⊤ := by
  ext P
  exact ⟨fun _ => trivial, fun _ => mem_zmultiples_G P⟩

/-- Every point on `p384Curve` is annihilated by `p384N`. -/
theorem p384N_smul (P : P384Point) : p384N • P = 0 := by
  have h0 := congrArg Subtype.val (nsmul_p384N ⟨P, mem_zmultiples_G P⟩)
  simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h0

/-- Canonical bit-string encoding of `P384Subgroup` elements via `encRawPoint`. -/
@[expose] def encodeSubgroup (_ : Unit) (P : P384Subgroup) : List Bool :=
  encRawPoint (toRaw P.val)

/-- `encodeSubgroup` is injective. -/
theorem encodeSubgroup_injective (d : Unit) : Function.Injective (encodeSubgroup d) :=
  fun _ _ h => Subtype.ext (toRaw_injective (encRawPoint.injective h))

/-- Word-level P-384 addition on `encRawPoint`-encoded words. -/
abbrev wordAdd : Unit × List Bool × List Bool → List Bool :=
  ShortWeierstrassRaw.wordAdd decRawPoint rawAdd

/-- `wordAdd` agrees with group addition on encoded `P384Subgroup` elements. -/
theorem wordAdd_encode (d : Unit) (x y : P384Subgroup) :
    wordAdd (d, encodeSubgroup d x, encodeSubgroup d y) = encodeSubgroup d (x + y) := by
  simp only [wordAdd, wordAdd_apply, encodeSubgroup, decRawPoint.decode_enc,
    AddSubgroup.coe_add, rawAdd_toRaw]

/-- Word-level P-384 scalar multiplication on `encRawPoint`-encoded words. -/
abbrev wordSmul : Unit × ℕ × List Bool → List Bool :=
  ShortWeierstrassRaw.wordSmul decRawPoint rawAdd (rawNorm (primeFieldOps p384P)) none

/-- `wordSmul` agrees with `ZMod p384N`-scalar multiplication on encoded `P384Subgroup`
elements. -/
theorem wordSmul_encode (d : Unit) (a : ℕ) (x : P384Subgroup) :
    wordSmul (d, a, encodeSubgroup d x) = encodeSubgroup d ((a : ZMod p384N) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul, wordSmul_apply, encodeSubgroup, decRawPoint.decode_enc,
    AddSubgroup.coe_nsmul, rawSmul_toRaw]

/-- `wordAdd` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd :
    ComputableInPolyTime wordAdd (encDescBitsPair encUnit) encBits :=
  ShortWeierstrassRaw.computableInPolyTime_wordAdd decRawPoint
    (computableInPolyTime_rawAdd (primeFieldPPT p384P_prime.pos) p384ANat)

/-- `wordSmul` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul :
    ComputableInPolyTime wordSmul (encProd encUnit (encProd encNat encBits)) encBits :=
  computableInPolyTime_wordSmul_prime (p := p384P) p384ANat

/-- NIST P-384 (`P384Subgroup`) packaged as a `Cslib.Crypto.PrimeOrderGroupFamily`. -/
@[expose] def p384GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := p384N
  prime_order _ := p384N_prime
  Carrier _ := P384Subgroup
  generator _ := subgroupGenerator
  card_carrier _ := card_P384Subgroup
  generator_ne_zero _ := subgroupGenerator_ne_zero
  encode := encodeSubgroup
  encode_injective := encodeSubgroup_injective
  add := wordAdd
  add_encode := wordAdd_encode
  smul := wordSmul
  smul_encode := wordSmul_encode
  computableInPolyTime_order := .const p384N
  computableInPolyTime_generator := .const (encodeSubgroup () subgroupGenerator)
  computableInPolyTime_add := computableInPolyTime_wordAdd
  computableInPolyTime_smul := computableInPolyTime_wordSmul

/-- Polynomial-time membership test for canonical `encRawPoint`-encoded elements of
`P384Subgroup`: because `p384Curve` has cofactor `1` (`zmultiples_G_eq_top`), verifying canonical
encoding, reduced coordinates `< p384P`, and the short-Weierstrass curve equation suffices. -/
@[expose] def isElemSubgroup (p : Unit × List Bool) : Bool :=
  isOnShortWeierstrassRaw p384P p384ANat p384BNat p

/-- Canonical decoder for `encRawPoint`-encoded `P384Subgroup` elements, rejecting every
non-canonical or off-curve word. -/
def decodeSubgroup (_ : Unit) (w : List Bool) : Option P384Subgroup :=
  if h : isElemSubgroup ((), w) = true then
    match hraw : decRawPoint.decode w with
    | none => some 0
    | some P =>
      have hcurve : P.x < p384P ∧ P.y < p384P ∧
          P.y * P.y % p384P = (P.x * P.x * P.x + p384ANat * P.x + p384BNat) % p384P := by
        simp only [isElemSubgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true,
          decide_eq_true_eq] at h
        exact h.2
      have hEq : P384Affine.Equation (P.x : Fp384) (P.y : Fp384) := by
        rw [P384Affine_equation_iff, p384Cubic, ← natCast_p384ANat, p384B]
        have hcast := (ZMod.natCast_eq_natCast_iff' _ _ p384P).mpr hcurve.2.2
        simpa [pow_two, pow_succ, Nat.cast_add, Nat.cast_mul] using hcast
      let pt : P384Point :=
        .some (P.x : Fp384) (P.y : Fp384) ((P384Affine_nonsingular_iff _ _).mpr hEq)
      some ⟨pt, mem_zmultiples_G pt⟩
  else none

/-- `decodeSubgroup` accepts only canonical encodings of `P384Subgroup` elements. -/
theorem encode_eq_of_decodeSubgroup_eq_some {d : Unit} {w : List Bool} {x : P384Subgroup}
    (h : decodeSubgroup d w = some x) : w = encodeSubgroup d x := by
  by_cases he : isElemSubgroup ((), w) = true
  · simp only [decodeSubgroup, he, ↓reduceDIte] at h
    split at h
    · next hraw =>
      cases h
      simp only [isElemSubgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true, beq_iff_eq] at he
      exact he.1.symm
    · next P hraw =>
      cases h
      simp only [isElemSubgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at he
      refine he.1.symm.trans (congrArg encRawPoint ?_)
      simp [toRaw, ZMod.val_natCast_of_lt he.2.1, ZMod.val_natCast_of_lt he.2.2.1]
  · simp [decodeSubgroup, he] at h

/-- Every encoded `P384Subgroup` element passes `isElemSubgroup`. -/
theorem isElemSubgroup_encode (d : Unit) (x : P384Subgroup) :
    isElemSubgroup (d, encodeSubgroup d x) = true := by
  rcases x with ⟨P, hP⟩
  cases P with
  | zero =>
    change isOnShortWeierstrassRaw p384P p384ANat p384BNat (d, encRawPoint (toRaw 0)) = true
    have h0 : toRaw (0 : P384Point) = none := rfl
    simp only [isOnShortWeierstrassRaw, h0, decRawPoint.decode_enc, beq_self_eq_true, Bool.true_and]
  | some x y hns =>
    have heq := (P384Affine_equation_iff x y).mp ((P384Affine_nonsingular_iff x y).mp hns)
    have hmod : y.val * y.val % p384P =
        (x.val * x.val * x.val + p384ANat * x.val + p384BNat) % p384P := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa [p384Cubic, pow_two, pow_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        natCast_p384ANat, p384B] using heq
    simp only [isElemSubgroup, isOnShortWeierstrassRaw, encodeSubgroup, decRawPoint.decode_enc,
      ShortWeierstrassRaw.toRaw_some, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact ⟨ZMod.val_lt x, ZMod.val_lt y, hmod⟩

/-- Decoding an encoded `P384Subgroup` element recovers it. -/
theorem decodeSubgroup_encode (d : Unit) (x : P384Subgroup) :
    decodeSubgroup d (encodeSubgroup d x) = some x := by
  cases h : decodeSubgroup d (encodeSubgroup d x) with
  | none =>
    simp only [decodeSubgroup, isElemSubgroup_encode d x, ↓reduceDIte] at h
    split at h <;> cases h
  | some y =>
    exact congrArg some (encodeSubgroup_injective d (encode_eq_of_decodeSubgroup_eq_some h).symm)

/-- `(decodeSubgroup d w).isSome` agrees with `isElemSubgroup (d, w)`. -/
@[simp] theorem isSome_decodeSubgroup_eq_isElemSubgroup (p : Unit × List Bool) :
    (decodeSubgroup p.1 p.2).isSome = isElemSubgroup p := by
  by_cases h : isElemSubgroup ((), p.2) = true
  · cases p with
    | mk u w =>
      cases u
      simp only [decodeSubgroup, h, ↓reduceDIte]
      split <;> rfl
  · cases p with
    | mk u w =>
      cases u
      simp [decodeSubgroup, h]

/-- `isElemSubgroup` is computable in polynomial time. -/
theorem computableInPolyTime_isElemSubgroup :
    ComputableInPolyTime isElemSubgroup (encProd encUnit encBits) encBool :=
  computableInPolyTime_isOnShortWeierstrassRaw p384P p384ANat p384BNat

/-- NIST P-384 (`P384Subgroup`) packaged as a `Cslib.Crypto.DecodablePrimeOrderGroupFamily`. -/
@[expose] def p384DecodableGroupFamily : Cslib.Crypto.DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := p384GroupFamily
  decode := decodeSubgroup
  decode_encode := decodeSubgroup_encode
  encode_eq_of_decode_eq_some := encode_eq_of_decodeSubgroup_eq_some
  computableInPolyTime_isElem :=
    computableInPolyTime_isElemSubgroup.of_enc_eq fun p =>
      congrArg encBool (isSome_decodeSubgroup_eq_isElemSubgroup p)

/-! ### Concrete rejection-sampling scalar derivation (`randomScalarP384`) -/

/-- Concrete P-384 rejection-sampling scalar derivation from a 48-byte seed
(`draft-irtf-cfrg-concrete-hybrid-kems`, Section 3.1.1): interprets a 48-byte big-endian seed
via `os2ip`, returning `none` if the seed length is not `48` or the parsed scalar is `0` or
`≥ p384N`, and `some (s : ZMod p384N)` otherwise. -/
@[expose] def randomScalarP384 (seed : List Byte) : Option (ZMod p384N) :=
  if seed.length == 48 then
    if 0 < os2ip seed ∧ os2ip seed < p384N then some (os2ip seed : ZMod p384N) else none
  else none

/-- On 48-byte seeds, `randomScalarP384` fails if and only if `os2ip seed = 0` or
`p384N ≤ os2ip seed`. -/
@[simp, scoped grind =] theorem randomScalarP384_eq_none_iff {seed : List Byte}
    (hlen : seed.length = 48) :
    randomScalarP384 seed = none ↔ os2ip seed = 0 ∨ p384N ≤ os2ip seed := by
  simp only [randomScalarP384, hlen, beq_self_eq_true, ↓reduceIte]
  split_ifs with h
  · simp; omega
  · simp; omega

/-- Every scalar returned by `randomScalarP384` is nonzero in `ZMod p384N`. -/
theorem randomScalarP384_ne_zero {seed : List Byte} {k : ZMod p384N}
    (h : randomScalarP384 seed = some k) : k ≠ 0 := by
  dsimp only [randomScalarP384] at h
  split_ifs at h with hlen hrange
  have hk := Option.some.inj h
  subst hk
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hrange.2, ZMod.val_zero] at hval
  omega

/-- Exact fiber characterization of `randomScalarP384` on 48-byte fixed arrays: a seed yields
`some k` if and only if `k ≠ 0` and the seed is the 48-byte big-endian encoding of `k.val`. -/
theorem randomScalarP384_fixedBytes_eq_some_iff (b : FixedBytes 48) (k : ZMod p384N) :
    randomScalarP384 b.toList = some k ↔ k ≠ 0 ∧ b = natToFixedBytesBE 48 k.val := by
  constructor
  · intro h
    have hk : k ≠ 0 := randomScalarP384_ne_zero h
    simp only [randomScalarP384, FixedBytes.length_toList, beq_self_eq_true, ↓reduceIte] at h
    split_ifs at h with hrange
    have heq := Option.some.inj h
    subst heq
    refine ⟨hk, FixedBytes.toList_injective ?_⟩
    have hval : ((os2ip b.toList : ZMod p384N).val) = os2ip b.toList :=
      ZMod.val_natCast_of_lt hrange.2
    have hlt : os2ip b.toList < 256 ^ 48 := by
      simpa [FixedBytes.length_toList] using os2ip_lt_pow b.toList
    apply os2ip_injective_of_length_eq
      ((FixedBytes.length_toList _).trans (FixedBytes.length_toList _).symm)
    rw [hval, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hlt]
  · rintro ⟨hk, rfl⟩
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
    have hklt : k.val < p384N := ZMod.val_lt k
    have hos : os2ip (natToFixedBytesBE 48 k.val).toList = k.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_trans hklt p384N_lt_two_pow_384)]
    simp only [randomScalarP384, FixedBytes.length_toList, beq_self_eq_true, ↓reduceIte, hos,
      hkpos, hklt, and_self, ZMod.natCast_zmod_val]

private theorem p384_rejection_count_lt : 2 ^ 384 - (p384N - 1) < 2 ^ 192 := by decide +kernel

/-- Exact count of rejected 48-byte seeds for `randomScalarP384`: `2 ^ 384 - (p384N - 1)`. -/
theorem card_randomScalarP384_none :
    (Finset.univ.filter fun b : FixedBytes 48 => randomScalarP384 b.toList = none).card =
      2 ^ 384 - (p384N - 1) := by
  rw [show (384 : ℕ) = 8 * 48 from rfl]
  exact FixedBytes.card_filter_reject_os2ip (m := 48) (n := p384N) p384N_lt_two_pow_384.le
    (fun b : FixedBytes 48 => randomScalarP384 b.toList = none)
    (fun b => randomScalarP384_eq_none_iff (FixedBytes.length_toList b))

/-- Under a uniform 48-byte seed, `randomScalarP384` assigns probability `0` to `some 0` and
uniform probability `(2 ^ 384)⁻¹` to every nonzero `k : ZMod p384N`. -/
theorem randomScalarP384_pmf_some (k : ZMod p384N) :
    (((Cslib.Probability.PMF.uniformOfFintype (FixedBytes 48)).map
        fun b => randomScalarP384 b.toList) (some k)).toNNReal =
      if k = 0 then 0 else ((2 ^ 384 : ℕ) : ℝ≥0)⁻¹ := by
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, FixedBytes.card 48,
    show 8 * 48 = 384 from rfl]
  split_ifs with hk
  · subst hk
    have : IsEmpty {b : FixedBytes 48 // randomScalarP384 b.toList = some 0} :=
      ⟨fun ⟨_, hb⟩ => randomScalarP384_ne_zero hb rfl⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, ENNReal.zero_div,
      ENNReal.toNNReal_zero]
  · have : Unique {b : FixedBytes 48 // randomScalarP384 b.toList = some k} :=
      { default := ⟨natToFixedBytesBE 48 k.val,
          (randomScalarP384_fixedBytes_eq_some_iff _ k).mpr ⟨hk, rfl⟩⟩
        uniq := fun ⟨b, hb⟩ => Subtype.ext ((randomScalarP384_fixedBytes_eq_some_iff b k).mp hb).2 }
    simp only [Nat.card_unique, Nat.cast_one, one_div, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]

/-- Exact rejection probability of `randomScalarP384` on a uniform 48-byte seed:
`(2 ^ 384 - (p384N - 1)) / 2 ^ 384`. -/
theorem randomScalarP384_pmf_none :
    (((Cslib.Probability.PMF.uniformOfFintype (FixedBytes 48)).map
        fun b => randomScalarP384 b.toList) none).toNNReal =
      ((2 ^ 384 - (p384N - 1) : ℕ) : ℝ≥0) / ((2 ^ 384 : ℕ) : ℝ≥0) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_randomScalarP384_none, FixedBytes.card 48,
    show 8 * 48 = 384 from rfl, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast]

/-- Concrete failure-probability bound for P-384 rejection sampling
(`draft-irtf-cfrg-concrete-hybrid-kems`, Section 3.1.1):
`Pr[randomScalarP384 = none] < 2 ^ (-192)`. -/
theorem randomScalarP384_failure_prob_lt :
    (((Cslib.Probability.PMF.uniformOfFintype (FixedBytes 48)).map
        fun b => randomScalarP384 b.toList) none).toNNReal <
      ((2 : ℝ≥0) ^ 192)⁻¹ := by
  rw [randomScalarP384_pmf_none]
  have hlt : ((2 ^ 384 - (p384N - 1) : ℕ) : ℝ≥0) < ((2 ^ 192 : ℕ) : ℝ≥0) :=
    Nat.cast_lt.mpr p384_rejection_count_lt
  have h384 : ((2 ^ 384 : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ 192 * (2 : ℝ≥0) ^ 192 := by
    rw [show (384 : ℕ) = 192 + 192 from rfl, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos384 : (0 : ℝ≥0) < ((2 ^ 384 : ℕ) : ℝ≥0) := by positivity
  have hpos192 : (2 : ℝ≥0) ^ 192 ≠ 0 := by positivity
  rw [div_lt_iff₀ hpos384, h384, inv_mul_cancel_left₀ hpos192]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt

/-! ### Concrete boundary checks -/

private example : randomScalarP384 [] = none := by decide
private example : randomScalarP384 (List.replicate 48 0x00) = none := by decide
private example : randomScalarP384 (natToFixedBytesBE 48 p384N).toList = none := by
  rw [randomScalarP384_eq_none_iff (FixedBytes.length_toList _)]
  right
  rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt p384N_lt_two_pow_384]
private example : randomScalarP384 (natToFixedBytesBE 48 1).toList = some 1 := by
  have h1 : (1 : ZMod p384N).val = 1 := ZMod.val_natCast_of_lt p384N_prime.one_lt
  rw [randomScalarP384_fixedBytes_eq_some_iff, h1]
  exact ⟨one_ne_zero, rfl⟩

end Cslib.Crypto.P384
