/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# BLS12-381 Pairing-Friendly Elliptic Curves (`G₁` and `G₂`)

Canonical formalization of the BLS12-381 pairing-friendly curve family (a Barreto–Lynn–Scott
embedding-degree-12 curve from [BarretoLynnScott2002] with seed `z = -0xd201000000010000`,
introduced by Bowe and specified in the IRTF CFRG pairing-friendly curves specification and
[FazHernandezScottSullivanWahbyWood2023], Section 8.8 and Appendix G.3):

* 381-bit base prime `bls12P` (`bls12P ≡ 3 (mod 4)`) and 255-bit scalar subgroup prime `bls12R`,
  both proved prime in the kernel via `Cslib.Pratt.prime_of_certifies` and `decide +kernel`
  (zero `native_decide`, zero extra axioms), together with the standard cofactors `bls12H1` and
  `bls12H2`.
* Base field `Fp381 := ZMod bls12P` and explicit quadratic extension `Fp2` representing
  `𝔽_p[u] / (u² + 1)` with a full `Field Fp2` instance (using `bls12P ≡ 3 (mod 4)` so `-1` is
  a non-square in `Fp381`).
* Curves `E1 : y² = x³ + 4` over `Fp381` and sextic twist `E2 : y² = x³ + 4(1 + u)` over `Fp2`
  as Mathlib `WeierstrassCurve`s, both proved nonsingular (`IsElliptic`).
* Standard generators `G1` on `E1` and `G2` on `E2`, proved on-curve, nonzero, and of exact prime
  order `bls12R` (`bls12R • G1 = 0`, `bls12R • G2 = 0`) via shared executable arithmetic
  (`ShortWeierstrassRaw`) proved equivalent to Mathlib's `WeierstrassCurve.Affine.Point` group
  laws.
* Cyclic prime-order subgroups `G1Subgroup` and `G2Subgroup`, packaged as
  `bls12G1GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily` and
  `bls12G2Companion : bls12G1GroupFamily.Companion`.

**Scope note:** This module constructs the concrete prime-order source groups `G₁`
(`bls12G1GroupFamily`) and `G₂` (`bls12G2Companion`) on BLS12-381 with kernel-verified base/scalar
primality and generator orders, supplying the two source-group arguments to
`Cslib.Crypto.PairingGroupFamily.ofSmulGenerator`. Concrete `𝔽_{p¹²}` extension-tower arithmetic,
the target cyclotomic subgroup `GT`, and optimal Ate pairing evaluation are tracked in
[#18322](https://github.com/cslib-community/cslib-frontier/issues/18322).

## Main definitions

* `Cslib.Crypto.BLS12381.bls12Z`, `bls12P`, `bls12R`, `bls12H1`, `bls12H2`: BLS12-381 domain
  parameters and cofactors.
* `Cslib.Crypto.BLS12381.Fp381`, `Fp2`: base field and quadratic extension `𝔽_p[u]/(u²+1)`.
* `Cslib.Crypto.BLS12381.E1`, `E2`, `G1`, `G2`: curves and standard prime-order generators.
* `Cslib.Crypto.BLS12381.G1AffineNat`, `rawAdd1`, `rawSmul1`, `rawSmul1Aux`, `G2AffineNat`,
  `rawAdd2`, `rawSmul2`, `rawSmul2Aux`: executable `E1` and `E2` arithmetic backed by
  `Cslib.Crypto.ShortWeierstrassRaw`.
* `Cslib.Crypto.BLS12381.G1Subgroup`, `G2Subgroup`, `bls12G1GroupFamily`, `bls12G2Companion`:
  prime-order source subgroups and pairing-group family components.

## Main results

* `Cslib.Crypto.BLS12381.bls12P_prime`, `bls12R_prime`: kernel-checked Pratt primality proofs.
* `Cslib.Crypto.BLS12381.neg_one_not_square`, `Fp2.norm_eq_zero_iff`: non-square `-1` and
  field structure on `Fp2`.
* `Cslib.Crypto.BLS12381.E1_Δ_ne_zero`, `E2_Δ_ne_zero`: `IsElliptic` proofs for `E1` and `E2`.
* `Cslib.Crypto.BLS12381.rawAdd1_toRaw1`, `rawSmul1_toRaw1`, `rawAdd2_toRaw2`, `rawSmul2_toRaw2`:
  agreement with Mathlib's `WeierstrassCurve.Affine.Point` group laws.
* `Cslib.Crypto.BLS12381.bls12R_smul_G1`, `bls12R_smul_G2`, `card_G1Subgroup`,
  `card_G2Subgroup`: exact prime order `bls12R` of `G1` and `G2`.

## References

* [P. S. L. M. Barreto, B. Lynn, and M. Scott, *Constructing Elliptic Curves with Prescribed
  Embedding Degrees*, SCN 2002, LNCS 2576, 2003][BarretoLynnScott2002], pp. 257–267.
* [A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood,
  *Hashing to Elliptic Curves*, RFC 9380, August 2023][FazHernandezScottSullivanWahbyWood2023],
  Section 8.8 and Appendix G.3.
-/

public section

namespace Cslib.Crypto.BLS12381

open Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw Turing.MultiTapeTM

/-! ### Domain parameters, cofactors, and kernel-checked Pratt primality -/

/-- BLS12-381 seed parameter `z = -0xd201000000010000`. -/
@[expose] def bls12Z : ℤ := -0xd201000000010000

/-- BLS12-381 381-bit base field prime `p` ([FazHernandezScottSullivanWahbyWood2023], Sec. 8.8). -/
@[expose] def bls12P : ℕ :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- BLS12-381 255-bit prime subgroup order `r`. -/
@[expose] def bls12R : ℕ :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- BLS12-381 `G₁` cofactor `h₁ = (z - 1)² / 3`. -/
@[expose] def bls12H1 : ℕ :=
  0x396c8c005555e1568c00aaab0000aaab

/-- BLS12-381 `G₂` cofactor `h₂`. -/
@[expose] def bls12H2 : ℕ :=
  0x5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddf * 2 ^ 256 +
    0xa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5

/-- `bls12P ≡ 3 (mod 4)`, so `-1` is a non-square in `Fp381`. -/
theorem bls12P_mod_four : bls12P % 4 = 3 := by decide

/-- BLS polynomial parametrization for `r = z⁴ - z² + 1`. -/
theorem bls12R_eq_poly : (bls12R : ℤ) = bls12Z ^ 4 - bls12Z ^ 2 + 1 := by
  decide +kernel

/-- BLS polynomial parametrization for `p = (z - 1)² * r / 3 + z`. -/
theorem bls12P_eq_poly :
    3 * ((bls12P : ℤ) - bls12Z) = (bls12Z - 1) ^ 2 * (bls12R : ℤ) := by
  decide +kernel

/-- Cofactor relation `3 * h₁ = (z - 1)²` and `#E₁(𝔽_p) = p + 1 - (z + 1) = h₁ * r`. -/
theorem bls12H1_mul_r : ((bls12P : ℤ) - bls12Z) = (bls12H1 : ℤ) * (bls12R : ℤ) := by
  decide +kernel

/-- Cofactor polynomial relation for `h₂`. -/
theorem bls12H2_eq_poly :
    9 * (bls12H2 : ℤ) =
      bls12Z ^ 8 - 4 * bls12Z ^ 7 + 5 * bls12Z ^ 6 - 4 * bls12Z ^ 4 +
        6 * bls12Z ^ 3 - 4 * bls12Z ^ 2 - 4 * bls12Z + 13 := by
  decide +kernel

private def bls12PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨47, 5, [2, 23]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨53, 2, [2, 2, 13]⟩
  , ⟨10177, 7, [2, 2, 2, 2, 2, 2, 3, 53]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨47737, 5, [2, 2, 2, 3, 3, 3, 13, 17]⟩
  , ⟨859267, 2, [2, 3, 3, 47737]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨43, 3, [2, 3, 7]⟩
  , ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩
  , ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩
  , ⟨609743, 5, [2, 7, 97, 449]⟩
  , ⟨52437899, 2, [2, 43, 609743]⟩
  , ⟨89, 3, [2, 2, 2, 11]⟩
  , ⟨941, 2, [2, 2, 5, 47]⟩
  , ⟨947, 2, [2, 11, 43]⟩
  , ⟨7577, 3, [2, 2, 2, 947]⟩
  , ⟨67, 2, [2, 3, 11]⟩
  , ⟨181, 2, [2, 2, 3, 3, 5]⟩
  , ⟨1087, 3, [2, 3, 181]⟩
  , ⟨4349, 2, [2, 2, 1087]⟩
  , ⟨582767, 5, [2, 67, 4349]⟩
  , ⟨9272813673901, 2, [2, 2, 3, 5, 5, 7, 7577, 582767]⟩
  , ⟨1928745244171409, 3, [2, 2, 2, 2, 13, 9272813673901]⟩
  , ⟨7259797099061183477, 2, [2, 2, 941, 1928745244171409]⟩
  , ⟨2584487767265781317813, 2, [2, 2, 89, 7259797099061183477]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨191, 19, [2, 5, 19]⟩
  , ⟨1686913, 10, [2, 2, 2, 2, 2, 2, 2, 3, 23, 191]⟩
  , ⟨475709467, 2, [2, 3, 47, 1686913]⟩
  , ⟨31, 3, [2, 3, 5]⟩
  , ⟨29, 2, [2, 2, 7]⟩
  , ⟨233, 3, [2, 2, 2, 29]⟩
  , ⟨467, 2, [2, 233]⟩
  , ⟨137, 3, [2, 2, 2, 17]⟩
  , ⟨2741, 2, [2, 2, 5, 137]⟩
  , ⟨16447, 3, [2, 3, 2741]⟩
  , ⟨409, 21, [2, 2, 2, 3, 17]⟩
  , ⟨1453, 2, [2, 2, 3, 11, 11]⟩
  , ⟨43591, 11, [2, 3, 5, 1453]⟩
  , ⟨927093389, 3, [2, 2, 13, 409, 43591]⟩
  , ⟨64881703735777, 5, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 927093389]⟩
  , ⟨92691255082156974996979, 3, [2, 3, 31, 467, 16447, 64881703735777]⟩
  , ⟨281, 3, [2, 2, 2, 5, 7]⟩
  , ⟨3373, 5, [2, 2, 3, 281]⟩
  , ⟨151, 6, [2, 3, 5, 5]⟩
  , ⟨8101, 6, [2, 2, 3, 3, 3, 3, 5, 5]⟩
  , ⟨51376543, 3, [2, 3, 7, 151, 8101]⟩
  , ⟨43670061551, 7, [2, 5, 5, 17, 51376543]⟩
  , ⟨113, 3, [2, 2, 2, 2, 7]⟩
  , ⟨41, 6, [2, 2, 2, 5]⟩
  , ⟨1151, 17, [2, 5, 5, 23]⟩
  , ⟨755057, 3, [2, 2, 2, 2, 41, 1151]⟩
  , ⟨1327, 3, [2, 3, 13, 17]⟩
  , ⟨421987, 2, [2, 3, 53, 1327]⟩
  , ⟨13090036741, 10, [2, 2, 3, 5, 11, 47, 421987]⟩
  , ⟨3819663927398918131021, 6, [2, 2, 3, 3, 5, 19, 113, 755057, 13090036741]⟩
  , ⟨1125266252156850182658904441386709967, 5,
      [2, 3373, 43670061551, 3819663927398918131021]⟩
  , ⟨15778400344354997994418419698270088123916926905054652752758194827714659, 2,
      [2, 3, 53, 475709467, 92691255082156974996979,
        1125266252156850182658904441386709967]⟩
  , ⟨bls12P, 2,
      [2, 3, 3, 11, 23, 47, 10177, 859267, 52437899, 2584487767265781317813,
        15778400344354997994418419698270088123916926905054652752758194827714659]⟩
  , ⟨523, 2, [2, 3, 3, 29]⟩
  , ⟨20921, 3, [2, 2, 2, 5, 523]⟩
  , ⟨125527, 5, [2, 3, 20921]⟩
  , ⟨73, 5, [2, 2, 2, 3, 3]⟩
  , ⟨1607, 5, [2, 11, 73]⟩
  , ⟨906349, 2, [2, 2, 3, 47, 1607]⟩
  , ⟨79, 3, [2, 3, 13]⟩
  , ⟨2508409, 11, [2, 2, 2, 3, 3, 3, 3, 7, 7, 79]⟩
  , ⟨18329, 3, [2, 2, 2, 29, 79]⟩
  , ⟨2529403, 2, [2, 3, 23, 18329]⟩
  , ⟨179, 2, [2, 89]⟩
  , ⟨359, 7, [2, 179]⟩
  , ⟨110573, 3, [2, 2, 7, 11, 359]⟩
  , ⟨2653753, 5, [2, 2, 2, 3, 110573]⟩
  , ⟨63690073, 7, [2, 2, 2, 3, 2653753]⟩
  , ⟨254760293, 2, [2, 2, 63690073]⟩
  , ⟨bls12R, 7,
      [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
        2, 2, 3, 11, 19, 10177, 125527, 859267, 906349, 906349, 2508409, 2529403, 52437899,
        254760293, 254760293]⟩ ]

private theorem bls12PrattCert_valid : Cslib.Pratt.check bls12PrattCert = true := by
  decide +kernel

/-- The BLS12-381 base field modulus `bls12P` is prime (certified via `Cslib.Pratt`). -/
theorem bls12P_prime : Nat.Prime bls12P :=
  Cslib.Pratt.prime_of_certifies (cert := bls12PrattCert) (by
    simp only [Cslib.Pratt.Certifies, bls12PrattCert_valid, Bool.true_and]
    decide)

/-- The BLS12-381 prime subgroup order `bls12R` is prime (certified via `Cslib.Pratt`). -/
theorem bls12R_prime : Nat.Prime bls12R :=
  Cslib.Pratt.prime_of_certifies (cert := bls12PrattCert) (by
    simp only [Cslib.Pratt.Certifies, bls12PrattCert_valid, Bool.true_and]
    decide)

instance : Fact bls12P.Prime := ⟨bls12P_prime⟩
instance : Fact bls12R.Prime := ⟨bls12R_prime⟩
instance : NeZero bls12P := ⟨bls12P_prime.ne_zero⟩
instance : NeZero bls12R := ⟨bls12R_prime.ne_zero⟩

/-! ### Base field `Fp381` and quadratic extension `Fp2 = 𝔽_p[u]/(u² + 1)` -/

/-- The BLS12-381 381-bit prime base field `𝔽_{bls12P}`. -/
abbrev Fp381 := ZMod bls12P

/-- `-1` is not a square in `Fp381` because `bls12P ≡ 3 (mod 4)`. -/
theorem neg_one_not_square : ¬ IsSquare (-1 : Fp381) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  simp [bls12P_mod_four]

/-- Over `Fp381`, `a² + b² = 0` holds if and only if `a = 0 ∧ b = 0`. -/
theorem sq_add_sq_eq_zero_iff (a b : Fp381) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply neg_one_not_square
      refine ⟨a / b, ?_⟩
      rw [← pow_two, div_pow]
      field_simp [hb]
      linear_combination -h
  · rintro ⟨rfl, rfl⟩
    simp

/-- Element `c0 + c1 * u` of the quadratic extension `𝔽_{p²} = 𝔽_p[u] / (u² + 1)`. -/
@[ext] structure Fp2 where
  /-- Constant coefficient (`1`-coordinate). -/
  c0 : Fp381
  /-- Imaginary coefficient (`u`-coordinate, where `u² = -1`). -/
  c1 : Fp381

instance : DecidableEq Fp2
  | ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ =>
    if h0 : a₀ = b₀ then
      if h1 : a₁ = b₁ then isTrue (by subst h0; subst h1; rfl)
      else isFalse fun h => h1 (congrArg Fp2.c1 h)
    else isFalse fun h => h0 (congrArg Fp2.c0 h)

namespace Fp2

/-- The quadratic norm `N(c0 + c1 * u) = c0² + c1²` in `Fp381`. -/
@[expose] def norm (z : Fp2) : Fp381 := z.c0 ^ 2 + z.c1 ^ 2

/-- The imaginary generator `u` satisfying `u² = -1`. -/
@[expose] def u : Fp2 := ⟨0, 1⟩

instance : Zero Fp2 := ⟨⟨0, 0⟩⟩
instance : One Fp2 := ⟨⟨1, 0⟩⟩
instance : Add Fp2 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg Fp2 := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance : Sub Fp2 := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance : Mul Fp2 :=
  ⟨fun x y => ⟨x.c0 * y.c0 - x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0⟩⟩
instance : Inv Fp2 :=
  ⟨fun x => ⟨x.c0 * x.norm⁻¹, -(x.c1 * x.norm⁻¹)⟩⟩
instance : NatCast Fp2 := ⟨fun n => ⟨(n : Fp381), 0⟩⟩
instance : IntCast Fp2 := ⟨fun n => ⟨(n : Fp381), 0⟩⟩

/-- Real coordinate of `0 : Fp2`. -/
@[simp, scoped grind =] theorem zero_c0 : (0 : Fp2).c0 = 0 := rfl
/-- Imaginary coordinate of `0 : Fp2`. -/
@[simp, scoped grind =] theorem zero_c1 : (0 : Fp2).c1 = 0 := rfl
/-- Real coordinate of `1 : Fp2`. -/
@[simp, scoped grind =] theorem one_c0 : (1 : Fp2).c0 = 1 := rfl
/-- Imaginary coordinate of `1 : Fp2`. -/
@[simp, scoped grind =] theorem one_c1 : (1 : Fp2).c1 = 0 := rfl
/-- Real coordinate of `x + y` in `Fp2`. -/
@[simp, scoped grind =] theorem add_c0 (x y : Fp2) : (x + y).c0 = x.c0 + y.c0 := rfl
/-- Imaginary coordinate of `x + y` in `Fp2`. -/
@[simp, scoped grind =] theorem add_c1 (x y : Fp2) : (x + y).c1 = x.c1 + y.c1 := rfl
/-- Real coordinate of `-x` in `Fp2`. -/
@[simp, scoped grind =] theorem neg_c0 (x : Fp2) : (-x).c0 = -x.c0 := rfl
/-- Imaginary coordinate of `-x` in `Fp2`. -/
@[simp, scoped grind =] theorem neg_c1 (x : Fp2) : (-x).c1 = -x.c1 := rfl
/-- Real coordinate of `x - y` in `Fp2`. -/
@[simp, scoped grind =] theorem sub_c0 (x y : Fp2) : (x - y).c0 = x.c0 - y.c0 := rfl
/-- Imaginary coordinate of `x - y` in `Fp2`. -/
@[simp, scoped grind =] theorem sub_c1 (x y : Fp2) : (x - y).c1 = x.c1 - y.c1 := rfl
/-- Real coordinate of `x * y` in `Fp2`. -/
@[simp, scoped grind =] theorem mul_c0 (x y : Fp2) :
    (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c1 := rfl
/-- Imaginary coordinate of `x * y` in `Fp2`. -/
@[simp, scoped grind =] theorem mul_c1 (x y : Fp2) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
/-- Real coordinate of `x⁻¹` in `Fp2`. -/
@[simp, scoped grind =] theorem inv_c0 (x : Fp2) : x⁻¹.c0 = x.c0 * x.norm⁻¹ := rfl
/-- Imaginary coordinate of `x⁻¹` in `Fp2`. -/
@[simp, scoped grind =] theorem inv_c1 (x : Fp2) : x⁻¹.c1 = -(x.c1 * x.norm⁻¹) := rfl
/-- Real coordinate of a natural cast `(n : Fp2)`. -/
@[simp, scoped grind =] theorem natCast_c0 (n : ℕ) : (n : Fp2).c0 = (n : Fp381) := rfl
/-- Imaginary coordinate of a natural cast `(n : Fp2)`. -/
@[simp, scoped grind =] theorem natCast_c1 (n : ℕ) : (n : Fp2).c1 = 0 := rfl
/-- Real coordinate of an integer cast `(n : Fp2)`. -/
@[simp, scoped grind =] theorem intCast_c0 (n : ℤ) : (n : Fp2).c0 = (n : Fp381) := rfl
/-- Imaginary coordinate of an integer cast `(n : Fp2)`. -/
@[simp, scoped grind =] theorem intCast_c1 (n : ℤ) : (n : Fp2).c1 = 0 := rfl

/-- `norm z = 0` if and only if `z = 0`. -/
@[simp, scoped grind =] theorem norm_eq_zero_iff (z : Fp2) : z.norm = 0 ↔ z = 0 := by
  rw [norm, sq_add_sq_eq_zero_iff, Fp2.ext_iff]
  rfl

instance : CommRing Fp2 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Field Fp2 where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h0 := congrArg c0 h
    simp at h0⟩
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := fun h0 => ha ((norm_eq_zero_iff a).mp h0)
    ext
    · simp only [mul_c0, inv_c0, inv_c1, one_c0]
      have hcalc : a.c0 * (a.c0 * a.norm⁻¹) - a.c1 * -(a.c1 * a.norm⁻¹) =
          (a.c0 ^ 2 + a.c1 ^ 2) * a.norm⁻¹ := by ring
      rw [hcalc]
      exact mul_inv_cancel₀ hn
    · simp only [mul_c1, inv_c0, inv_c1, one_c1]
      ring
  inv_zero := by
    ext <;> simp [norm]
  nnqsmul := _
  qsmul := _

/-- Real part of a numeral `n ≥ 2` in `Fp2`. -/
@[simp] theorem ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Fp2).c0 = ofNat(n) := by
  rw [← Nat.cast_ofNat (R := Fp2), natCast_c0, Nat.cast_ofNat]

/-- Imaginary part of a numeral `n ≥ 2` in `Fp2` is `0`. -/
@[simp] theorem ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Fp2).c1 = 0 := by
  rw [← Nat.cast_ofNat (R := Fp2), natCast_c1]

/-- `u² = -1` in `Fp2`. -/
@[simp, scoped grind =] theorem u_sq : u ^ 2 = -1 := by
  rw [sq]
  ext <;> simp [u]

/-- Equivalence between `Fp2` and `Fp381 × Fp381`. -/
@[expose] def equivProd : Fp2 ≃ Fp381 × Fp381 where
  toFun z := (z.c0, z.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Fp2 := Fintype.ofEquiv (Fp381 × Fp381) equivProd.symm

/-- `Fp2` has cardinality `bls12P ^ 2`. -/
theorem card_Fp2 : Nat.card Fp2 = bls12P ^ 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_zmod, sq]

end Fp2

/-! ### Curves `E1` over `Fp381` and `E2` over `Fp2`, with generators `G1` and `G2` -/

/-- BLS12-381 curve `E₁ : y² = x³ + 4` over `Fp381`. -/
@[expose] def E1 : WeierstrassCurve Fp381 := ⟨0, 0, 0, 0, 4⟩

/-- Affine model of `E1`. -/
abbrev E1Affine : WeierstrassCurve.Affine Fp381 := E1.toAffine

/-- Additive group of affine points (with infinity) on `E1`. -/
abbrev E1Point : Type := E1Affine.Point

/-- The discriminant of `E1` is `-6912 ≠ 0` in `Fp381`. -/
theorem E1_Δ_ne_zero : E1.Δ ≠ 0 := by
  have hΔ : E1.Δ = -((6912 : ℕ) : Fp381) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E1]
    norm_num
  rw [hΔ, neg_ne_zero]
  have hmod : 6912 % bls12P ≠ 0 := by decide
  intro h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))

instance : E1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact E1_Δ_ne_zero

/-- Simplified affine curve equation `y² = x³ + 4` for `E1Affine`. -/
@[simp, scoped grind =] theorem E1Affine_equation_iff (x y : Fp381) :
    E1Affine.Equation x y ↔ y ^ 2 = x ^ 3 + 4 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E1Affine, E1, zero_mul, add_zero]

/-- On `E1Affine`, every curve solution is nonsingular. -/
theorem E1Affine_nonsingular_iff (x y : Fp381) :
    E1Affine.Nonsingular x y ↔ E1Affine.Equation x y :=
  (E1Affine.equation_iff_nonsingular_of_Δ_ne_zero E1_Δ_ne_zero).symm

/-- BLS12-381 sextic twist `E₂ : y² = x³ + 4(1 + u)` over `Fp2`. -/
@[expose] def E2 : WeierstrassCurve Fp2 := ⟨0, 0, 0, 0, ⟨4, 4⟩⟩

/-- Affine model of `E2`. -/
abbrev E2Affine : WeierstrassCurve.Affine Fp2 := E2.toAffine

/-- Additive group of affine points (with infinity) on `E2`. -/
abbrev E2Point : Type := E2Affine.Point

/-- The discriminant of `E2` is `-13824 * u ≠ 0` in `Fp2`. -/
theorem E2_Δ_ne_zero : E2.Δ ≠ 0 := by
  have hΔ : E2.Δ = ⟨0, -((13824 : ℕ) : Fp381)⟩ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E2]
    ext
    · simp [pow_two]
    · simp [pow_two]
      norm_num
  rw [hΔ]
  intro h0
  have hc1 := congrArg Fp2.c1 h0
  simp only [Fp2.zero_c1, neg_eq_zero] at hc1
  have hmod : 13824 % bls12P ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hc1))

instance : E2.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact E2_Δ_ne_zero

/-- Simplified affine curve equation `y² = x³ + 4(1 + u)` for `E2Affine`. -/
@[simp, scoped grind =] theorem E2Affine_equation_iff (x y : Fp2) :
    E2Affine.Equation x y ↔ y ^ 2 = x ^ 3 + ⟨4, 4⟩ := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E2Affine, E2, zero_mul, add_zero]

/-- On `E2Affine`, every curve solution is nonsingular. -/
theorem E2Affine_nonsingular_iff (x y : Fp2) :
    E2Affine.Nonsingular x y ↔ E2Affine.Equation x y :=
  (E2Affine.equation_iff_nonsingular_of_Δ_ne_zero E2_Δ_ne_zero).symm

/-- Standard BLS12-381 `G₁` generator `x`-coordinate as a natural number. -/
@[expose] def G1xNat : ℕ :=
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb

/-- Standard BLS12-381 `G₁` generator `y`-coordinate as a natural number. -/
@[expose] def G1yNat : ℕ :=
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

/-- Standard BLS12-381 `G₁` generator `x`-coordinate in `Fp381`. -/
@[expose] def G1x : Fp381 := (G1xNat : Fp381)

/-- Standard BLS12-381 `G₁` generator `y`-coordinate in `Fp381`. -/
@[expose] def G1y : Fp381 := (G1yNat : Fp381)

/-- The standard `G₁` generator lies on `E1`. -/
theorem G1_equation : E1Affine.Equation G1x G1y := by
  rw [E1Affine_equation_iff, G1x, G1y]
  have hmod : G1yNat ^ 2 % bls12P = (G1xNat ^ 3 + 4) % bls12P := by decide +kernel
  have hcast := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hmod
  simpa [Nat.cast_add, Nat.cast_pow] using hcast

/-- The standard `G₁` generator is nonsingular on `E1`. -/
theorem G1_nonsingular : E1Affine.Nonsingular G1x G1y :=
  (E1Affine_nonsingular_iff G1x G1y).mpr G1_equation

/-- The standard BLS12-381 generator `G₁` on `E1`. -/
@[expose] def G1 : E1Point := WeierstrassCurve.Affine.Point.some G1x G1y G1_nonsingular

/-- The standard generator `G1` is nonzero. -/
theorem G1_ne_zero : G1 ≠ 0 := by simp [G1]

/-- Standard BLS12-381 `G₂` generator `x.c0` coordinate as a natural number. -/
@[expose] def G2x0Nat : ℕ :=
  0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8

/-- Standard BLS12-381 `G₂` generator `x.c1` coordinate as a natural number. -/
@[expose] def G2x1Nat : ℕ :=
  0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e

/-- Standard BLS12-381 `G₂` generator `y.c0` coordinate as a natural number. -/
@[expose] def G2y0Nat : ℕ :=
  0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801

/-- Standard BLS12-381 `G₂` generator `y.c1` coordinate as a natural number. -/
@[expose] def G2y1Nat : ℕ :=
  0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be

/-- Standard BLS12-381 `G₂` generator `x`-coordinate in `Fp2`. -/
@[expose] def G2x : Fp2 := ⟨(G2x0Nat : Fp381), (G2x1Nat : Fp381)⟩

/-- Standard BLS12-381 `G₂` generator `y`-coordinate in `Fp2`. -/
@[expose] def G2y : Fp2 := ⟨(G2y0Nat : Fp381), (G2y1Nat : Fp381)⟩

/-- The standard `G₂` generator lies on `E2`. -/
theorem G2_equation : E2Affine.Equation G2x G2y := by
  rw [E2Affine_equation_iff, G2x, G2y]
  have hc0 : (G2y0Nat ^ 2 + 3 * G2x0Nat * G2x1Nat ^ 2) % bls12P =
      (G2y1Nat ^ 2 + G2x0Nat ^ 3 + 4) % bls12P := by decide +kernel
  have hc1 : (2 * G2y0Nat * G2y1Nat + G2x1Nat ^ 3) % bls12P =
      (3 * G2x0Nat ^ 2 * G2x1Nat + 4) % bls12P := by decide +kernel
  have h0 := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hc0
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hc1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0 h1
  ext
  · simp only [pow_two, pow_three, Fp2.mul_c0, Fp2.mul_c1, Fp2.add_c0]
    linear_combination h0
  · simp only [pow_two, pow_three, Fp2.mul_c0, Fp2.mul_c1, Fp2.add_c1]
    linear_combination h1

/-- The standard `G₂` generator is nonsingular on `E2`. -/
theorem G2_nonsingular : E2Affine.Nonsingular G2x G2y :=
  (E2Affine_nonsingular_iff G2x G2y).mpr G2_equation

/-- The standard BLS12-381 generator `G₂` on `E2`. -/
@[expose] def G2 : E2Point := WeierstrassCurve.Affine.Point.some G2x G2y G2_nonsingular

/-- The standard generator `G2` is nonzero. -/
theorem G2_ne_zero : G2 ≠ 0 := by simp [G2]

/-! ### Executable `E1` arithmetic and order-`r` proof for `G1` -/

/-- Natural-number affine coordinates `(x, y)` for executable `E1` arithmetic. -/
abbrev G1AffineNat : Type := RawAffine ℕ

/-- Bit-string encoding of `Option G1AffineNat`. -/
abbrev encG1Raw : Option G1AffineNat ↪ List Bool :=
  ShortWeierstrassRaw.encRawPoint ℕ encNat

/-- Total polynomial-time decoder inverting `encG1Raw`. -/
abbrev decG1Raw : Decoder encG1Raw :=
  ShortWeierstrassRaw.decRawPoint Decoder.nat

/-- Extract canonical natural-number coordinates from an `E1Point`. -/
abbrev toRaw1 : E1Point → Option G1AffineNat :=
  ShortWeierstrassRaw.toRaw (W := E1) ZMod.val

/-- `toRaw1` on `G1` produces `(G1xNat, G1yNat)`. -/
theorem toRaw1_G1 : toRaw1 G1 = some ⟨G1xNat, G1yNat⟩ := by
  have hx : G1xNat < bls12P := by decide
  have hy : G1yNat < bls12P := by decide
  simp [toRaw1, G1, G1x, G1y, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

/-- Distinct points on `E1` have distinct raw coordinates. -/
theorem toRaw1_injective : Function.Injective toRaw1 :=
  ShortWeierstrassRaw.toRaw_injective (ZMod.val_injective bls12P)

/-- Executable addition on `Option G1AffineNat` for `E1`. -/
abbrev rawAdd1 : Option G1AffineNat → Option G1AffineNat → Option G1AffineNat :=
  ShortWeierstrassRaw.rawAdd (primeFieldOps bls12P) 0

/-- `rawAdd1` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `E1`. -/
theorem rawAdd1_toRaw1 (P Q : E1Point) : rawAdd1 (toRaw1 P) (toRaw1 Q) = toRaw1 (P + Q) :=
  ShortWeierstrassRaw.rawAdd_toRaw (primeFieldSpec bls12P) rfl rfl rfl
    (by simp [E1, primeFieldSpec]) P Q

/-- Executable MSB-first scalar multiplication on `Option G1AffineNat`. -/
abbrev rawSmul1 : ℕ → Option G1AffineNat → Option G1AffineNat :=
  ShortWeierstrassRaw.rawSmul rawAdd1 (rawNorm (primeFieldOps bls12P)) none

/-- `rawSmul1 k` agrees with `k • P` on `E1`. -/
theorem rawSmul1_toRaw1 (k : ℕ) (P : E1Point) : rawSmul1 k (toRaw1 P) = toRaw1 (k • P) :=
  ShortWeierstrassRaw.rawSmul_toRaw rfl (rawNorm_toRaw (primeFieldSpec bls12P)) rawAdd1_toRaw1 k P

/-- Fuel-bounded LSB-first scalar multiplication on `E1` for fast kernel reduction. -/
abbrev rawSmul1Aux :
    ℕ → ℕ → Option G1AffineNat → Option G1AffineNat → Option G1AffineNat :=
  ShortWeierstrassRaw.rawSmulAux rawAdd1

/-- `rawSmul1Aux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmul1Aux_toRaw1 (fuel k : ℕ) (cur acc : E1Point) (hk : k < 2 ^ fuel) :
    rawSmul1Aux fuel k (toRaw1 cur) (toRaw1 acc) = toRaw1 (acc + k • cur) :=
  ShortWeierstrassRaw.rawSmulAux_toRaw rawAdd1_toRaw1 fuel k cur acc hk

/-- The BLS12-381 `G₁` generator has order dividing `bls12R`: `bls12R • G1 = 0`. -/
theorem bls12R_smul_G1 : bls12R • G1 = 0 := by
  apply toRaw1_injective
  have hlt : bls12R < 2 ^ 256 := by decide
  have haux := rawSmul1Aux_toRaw1 256 bls12R G1 0 hlt
  simp only [zero_add, toRaw1, ShortWeierstrassRaw.toRaw_zero] at haux ⊢
  rw [show ShortWeierstrassRaw.toRaw ZMod.val G1 = some ⟨G1xNat, G1yNat⟩ from toRaw1_G1] at haux
  rw [← haux]
  decide +kernel

/-! ### Executable `Fp2` and `E2` arithmetic and order-`r` proof for `G2` -/

/-- Natural-number representation `(c0, c1)` of an element of `Fp2`. -/
@[ext] structure Fp2Nat where
  /-- Constant coefficient `< bls12P`. -/
  c0 : ℕ
  /-- Imaginary coefficient `< bls12P`. -/
  c1 : ℕ
  deriving Repr

instance : DecidableEq Fp2Nat
  | ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ =>
    if h0 : a₀ = b₀ then
      if h1 : a₁ = b₁ then isTrue (by subst h0; subst h1; rfl)
      else isFalse fun h => h1 (congrArg Fp2Nat.c1 h)
    else isFalse fun h => h0 (congrArg Fp2Nat.c0 h)

/-- Encoding and total polynomial-time decoder for `Fp2Nat`. -/
dec_structure encFp2Nat decFp2Nat : Fp2Nat where
  c0 : Decoder.nat, c1 : Decoder.nat

/-- Cast `Fp2Nat` into `Fp2`. -/
@[expose] def Fp2Nat.toFp2 (a : Fp2Nat) : Fp2 := ⟨(a.c0 : Fp381), (a.c1 : Fp381)⟩

/-- Extract canonical natural-number coordinates from `Fp2`. -/
@[expose] def Fp2.toNat (z : Fp2) : Fp2Nat := ⟨z.c0.val, z.c1.val⟩

/-- Casting `z.toNat` back into `Fp2` recovers `z`. -/
@[simp, scoped grind =] theorem Fp2Nat.toFp2_toNat (z : Fp2) : z.toNat.toFp2 = z := by
  ext <;> simp [Fp2Nat.toFp2, Fp2.toNat]

/-- Executable `Fp2` addition in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Add (a b : Fp2Nat) : Fp2Nat :=
  ⟨(a.c0 + b.c0) % bls12P, (a.c1 + b.c1) % bls12P⟩

/-- Executable `Fp2` subtraction in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Sub (a b : Fp2Nat) : Fp2Nat :=
  ⟨modSub bls12P a.c0 b.c0, modSub bls12P a.c1 b.c1⟩

/-- Executable `Fp2` multiplication in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Mul (a b : Fp2Nat) : Fp2Nat :=
  ⟨modSub bls12P ((a.c0 * b.c0) % bls12P) ((a.c1 * b.c1) % bls12P),
   (a.c0 * b.c1 + a.c1 * b.c0) % bls12P⟩

/-- Executable `Fp2` multiplicative inverse in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Inv (a : Fp2Nat) : Fp2Nat :=
  let n := (a.c0 * a.c0 + a.c1 * a.c1) % bls12P
  let inv := modInv bls12P n
  ⟨(a.c0 * inv) % bls12P, modSub bls12P 0 ((a.c1 * inv) % bls12P)⟩

/-- Executable `Fp2` normalization modulo `bls12P`. -/
@[expose] def fp2Norm (a : Fp2Nat) : Fp2Nat :=
  ⟨a.c0 % bls12P, a.c1 % bls12P⟩

/-- `fp2Add` agrees with addition in `Fp2`. -/
theorem fp2Add_toFp2 (a b : Fp2Nat) : (fp2Add a b).toFp2 = a.toFp2 + b.toFp2 := by
  ext <;> simp [fp2Add, Fp2Nat.toFp2, ZMod.natCast_mod]

/-- `fp2Sub` agrees with subtraction in `Fp2`. -/
theorem fp2Sub_toFp2 (a b : Fp2Nat) : (fp2Sub a b).toFp2 = a.toFp2 - b.toFp2 := by
  ext <;> simp [fp2Sub, Fp2Nat.toFp2]

/-- `fp2Mul` agrees with multiplication in `Fp2`. -/
theorem fp2Mul_toFp2 (a b : Fp2Nat) : (fp2Mul a b).toFp2 = a.toFp2 * b.toFp2 := by
  ext <;> simp [fp2Mul, Fp2Nat.toFp2, ZMod.natCast_mod]

/-- `fp2Inv` agrees with inversion in `Fp2` on nonzero elements. -/
theorem fp2Inv_toFp2 {a : Fp2Nat} (ha : a.toFp2 ≠ 0) : (fp2Inv a).toFp2 = a.toFp2⁻¹ := by
  have hn_ne : (((a.c0 * a.c0 + a.c1 * a.c1) % bls12P : ℕ) : Fp381) ≠ 0 := by
    rw [ZMod.natCast_mod]
    have hnorm : ((a.c0 * a.c0 + a.c1 * a.c1 : ℕ) : Fp381) = a.toFp2.norm := by
      simp [Fp2.norm, Fp2Nat.toFp2, sq]
    rw [hnorm]
    exact fun h0 => ha ((Fp2.norm_eq_zero_iff a.toFp2).mp h0)
  have hinv : (modInv bls12P ((a.c0 * a.c0 + a.c1 * a.c1) % bls12P) : Fp381) = a.toFp2.norm⁻¹ := by
    rw [natCast_modInv hn_ne, ZMod.natCast_mod]
    congr 1
    simp [Fp2.norm, Fp2Nat.toFp2, sq]
  ext
  · simp [fp2Inv, Fp2Nat.toFp2, ZMod.natCast_mod, hinv]
  · simp [fp2Inv, Fp2Nat.toFp2, ZMod.natCast_mod, hinv]

/-- Executable `RawFieldOps` bundle for `Fp2Nat`. -/
@[expose] def fp2Ops : RawFieldOps Fp2Nat where
  norm := fp2Norm
  zero := ⟨0, 0⟩
  two := ⟨2, 0⟩
  three := ⟨3, 0⟩
  add := fp2Add
  sub := fp2Sub
  mul := fp2Mul
  inv := fp2Inv

private def fp2Spec : RawFieldSpec Fp2 Fp2Nat fp2Ops where
  toField := Fp2Nat.toFp2
  ofField := Fp2.toNat
  Bounded a := a.c0 < bls12P ∧ a.c1 < bls12P
  toField_ofField := Fp2Nat.toFp2_toNat
  bounded_ofField z := ⟨ZMod.val_lt z.c0, ZMod.val_lt z.c1⟩
  bounded_norm _ := ⟨Nat.mod_lt _ bls12P_prime.pos, Nat.mod_lt _ bls12P_prime.pos⟩
  norm_eq_self h := Fp2Nat.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt h.2)
  bounded_sub _ _ := ⟨modSub_lt bls12P_prime.pos _ _, modSub_lt bls12P_prime.pos _ _⟩
  toField_two := by ext <;> simp [fp2Ops, Fp2Nat.toFp2]
  toField_three := by ext <;> simp [fp2Ops, Fp2Nat.toFp2]
  toField_add := fp2Add_toFp2
  toField_sub := fp2Sub_toFp2
  toField_mul := fp2Mul_toFp2
  toField_inv := fp2Inv_toFp2
  add_eq_zero_iff := by
    intro x y
    rw [eq_neg_iff_add_eq_zero, Fp2.ext_iff, Fp2Nat.ext_iff]
    simp only [fp2Ops, fp2Add, Fp2.toNat, Fp2.add_c0, Fp2.add_c1, Fp2.zero_c0, Fp2.zero_c1,
      ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
  ofField_toField_of_bounded h :=
    Fp2Nat.ext (ZMod.val_natCast_of_lt h.1) (ZMod.val_natCast_of_lt h.2)

/-- Natural-number affine coordinates `(x, y)` in `Fp2Nat` for executable `E2` arithmetic. -/
abbrev G2AffineNat : Type := RawAffine Fp2Nat

/-- Bit-string encoding of `Option G2AffineNat`. -/
abbrev encG2Raw : Option G2AffineNat ↪ List Bool :=
  ShortWeierstrassRaw.encRawPoint Fp2Nat encFp2Nat

/-- Total polynomial-time decoder inverting `encG2Raw`. -/
abbrev decG2Raw : Decoder encG2Raw :=
  ShortWeierstrassRaw.decRawPoint decFp2Nat

/-- Extract canonical natural-number coordinates from an `E2Point`. -/
abbrev toRaw2 : E2Point → Option G2AffineNat :=
  ShortWeierstrassRaw.toRaw (W := E2) Fp2.toNat

/-- `toRaw2` on `G2` produces `⟨⟨G2x0Nat, G2x1Nat⟩, ⟨G2y0Nat, G2y1Nat⟩⟩`. -/
theorem toRaw2_G2 :
    toRaw2 G2 = some ⟨⟨G2x0Nat, G2x1Nat⟩, ⟨G2y0Nat, G2y1Nat⟩⟩ := by
  have hx0 : G2x0Nat < bls12P := by decide
  have hx1 : G2x1Nat < bls12P := by decide
  have hy0 : G2y0Nat < bls12P := by decide
  have hy1 : G2y1Nat < bls12P := by decide
  simp [toRaw2, G2, G2x, G2y, Fp2.toNat, ZMod.val_natCast_of_lt hx0, ZMod.val_natCast_of_lt hx1,
    ZMod.val_natCast_of_lt hy0, ZMod.val_natCast_of_lt hy1]

/-- Distinct points on `E2` have distinct raw coordinates. -/
theorem toRaw2_injective : Function.Injective toRaw2 :=
  ShortWeierstrassRaw.toRaw_injective fp2Spec.ofField_injective

/-- Executable addition on `Option G2AffineNat` for `E2`. -/
abbrev rawAdd2 : Option G2AffineNat → Option G2AffineNat → Option G2AffineNat :=
  ShortWeierstrassRaw.rawAdd fp2Ops ⟨0, 0⟩

/-- `rawAdd2` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `E2`. -/
theorem rawAdd2_toRaw2 (P Q : E2Point) : rawAdd2 (toRaw2 P) (toRaw2 Q) = toRaw2 (P + Q) :=
  ShortWeierstrassRaw.rawAdd_toRaw fp2Spec rfl rfl rfl (by ext <;> simp [E2, fp2Spec, Fp2Nat.toFp2])
    P Q

/-- Executable MSB-first scalar multiplication on `Option G2AffineNat`. -/
abbrev rawSmul2 : ℕ → Option G2AffineNat → Option G2AffineNat :=
  ShortWeierstrassRaw.rawSmul rawAdd2 (rawNorm fp2Ops) none

/-- `rawSmul2 k` agrees with `k • P` on `E2`. -/
theorem rawSmul2_toRaw2 (k : ℕ) (P : E2Point) : rawSmul2 k (toRaw2 P) = toRaw2 (k • P) :=
  ShortWeierstrassRaw.rawSmul_toRaw rfl (rawNorm_toRaw fp2Spec) rawAdd2_toRaw2 k P

/-- Fuel-bounded LSB-first scalar multiplication on `E2` for fast kernel reduction. -/
abbrev rawSmul2Aux :
    ℕ → ℕ → Option G2AffineNat → Option G2AffineNat → Option G2AffineNat :=
  ShortWeierstrassRaw.rawSmulAux rawAdd2

/-- `rawSmul2Aux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmul2Aux_toRaw2 (fuel k : ℕ) (cur acc : E2Point) (hk : k < 2 ^ fuel) :
    rawSmul2Aux fuel k (toRaw2 cur) (toRaw2 acc) = toRaw2 (acc + k • cur) :=
  ShortWeierstrassRaw.rawSmulAux_toRaw rawAdd2_toRaw2 fuel k cur acc hk

/-- The BLS12-381 `G₂` generator has order dividing `bls12R`: `bls12R • G2 = 0`. -/
theorem bls12R_smul_G2 : bls12R • G2 = 0 := by
  apply toRaw2_injective
  have hlt : bls12R < 2 ^ 256 := by decide
  have haux := rawSmul2Aux_toRaw2 256 bls12R G2 0 hlt
  simp only [zero_add, toRaw2, ShortWeierstrassRaw.toRaw_zero] at haux ⊢
  rw [show ShortWeierstrassRaw.toRaw Fp2.toNat G2 =
      some ⟨⟨G2x0Nat, G2x1Nat⟩, ⟨G2y0Nat, G2y1Nat⟩⟩ from toRaw2_G2] at haux
  rw [← haux]
  decide +kernel

/-! ### Subgroups, `PrimeOrderGroupFamily`, and `Companion` -/

/-- The cyclic prime-order subgroup `G₁` of `E1` generated by `G1`. -/
abbrev G1Subgroup : Type := AddSubgroup.zmultiples G1

/-- The cyclic prime-order subgroup `G₂` of `E2` generated by `G2`. -/
abbrev G2Subgroup : Type := AddSubgroup.zmultiples G2

/-- The additive order of `G1` is `bls12R`. -/
theorem addOrderOf_G1 : addOrderOf G1 = bls12R :=
  addOrderOf_eq_prime bls12R_smul_G1 G1_ne_zero

/-- The additive order of `G2` is `bls12R`. -/
theorem addOrderOf_G2 : addOrderOf G2 = bls12R :=
  addOrderOf_eq_prime bls12R_smul_G2 G2_ne_zero

/-- `G1Subgroup` has cardinality `bls12R`. -/
theorem card_G1Subgroup : Nat.card G1Subgroup = bls12R := by
  rw [Nat.card_zmultiples, addOrderOf_G1]

/-- `G2Subgroup` has cardinality `bls12R`. -/
theorem card_G2Subgroup : Nat.card G2Subgroup = bls12R := by
  rw [Nat.card_zmultiples, addOrderOf_G2]

/-- Every element of `G1Subgroup` has order dividing `bls12R`. -/
theorem nsmul_bls12R_G1 (x : G1Subgroup) : bls12R • x = 0 :=
  nsmul_zmultiples_eq_zero bls12R_smul_G1 x

/-- Every element of `G2Subgroup` has order dividing `bls12R`. -/
theorem nsmul_bls12R_G2 (x : G2Subgroup) : bls12R • x = 0 :=
  nsmul_zmultiples_eq_zero bls12R_smul_G2 x

instance : Module (ZMod bls12R) G1Subgroup := AddCommMonoid.zmodModule nsmul_bls12R_G1
instance : Module (ZMod bls12R) G2Subgroup := AddCommMonoid.zmodModule nsmul_bls12R_G2

/-- Canonical generator of `G1Subgroup`. -/
@[expose] def g1Generator : G1Subgroup := ⟨G1, AddSubgroup.mem_zmultiples G1⟩

/-- Canonical generator of `G2Subgroup`. -/
@[expose] def g2Generator : G2Subgroup := ⟨G2, AddSubgroup.mem_zmultiples G2⟩

/-- `g1Generator` is nonzero in `G1Subgroup`. -/
theorem g1Generator_ne_zero : g1Generator ≠ 0 := fun h => G1_ne_zero (congrArg Subtype.val h)

/-- `g2Generator` is nonzero in `G2Subgroup`. -/
theorem g2Generator_ne_zero : g2Generator ≠ 0 := fun h => G2_ne_zero (congrArg Subtype.val h)

/-- Canonical bit-string encoding of `G1Subgroup` elements via `encG1Raw`. -/
@[expose] def encodeG1 (_ : Unit) (P : G1Subgroup) : List Bool := encG1Raw (toRaw1 P.val)

/-- Canonical bit-string encoding of `G2Subgroup` elements via `encG2Raw`. -/
@[expose] def encodeG2 (_ : Unit) (P : G2Subgroup) : List Bool := encG2Raw (toRaw2 P.val)

/-- `encodeG1` is injective on `G1Subgroup`. -/
theorem encodeG1_injective (d : Unit) : Function.Injective (encodeG1 d) :=
  fun _ _ h => Subtype.ext (toRaw1_injective (encG1Raw.injective h))

/-- `encodeG2` is injective on `G2Subgroup`. -/
theorem encodeG2_injective (d : Unit) : Function.Injective (encodeG2 d) :=
  fun _ _ h => Subtype.ext (toRaw2_injective (encG2Raw.injective h))

/-- Word-level addition on `G1Subgroup`. -/
abbrev wordAdd1 : Unit × List Bool × List Bool → List Bool :=
  ShortWeierstrassRaw.wordAdd decG1Raw rawAdd1

/-- Word-level scalar multiplication on `G1Subgroup`. -/
abbrev wordSmul1 : Unit × ℕ × List Bool → List Bool :=
  ShortWeierstrassRaw.wordSmul decG1Raw rawAdd1 (rawNorm (primeFieldOps bls12P)) none

/-- Word-level addition on `G2Subgroup`. -/
abbrev wordAdd2 : Unit × List Bool × List Bool → List Bool :=
  ShortWeierstrassRaw.wordAdd decG2Raw rawAdd2

/-- Word-level scalar multiplication on `G2Subgroup`. -/
abbrev wordSmul2 : Unit × ℕ × List Bool → List Bool :=
  ShortWeierstrassRaw.wordSmul decG2Raw rawAdd2 (rawNorm fp2Ops) none

/-- `wordAdd1` implements `G1Subgroup` addition on encoded bit-strings. -/
theorem wordAdd1_encode (d : Unit) (x y : G1Subgroup) :
    wordAdd1 (d, encodeG1 d x, encodeG1 d y) = encodeG1 d (x + y) := by
  simp only [wordAdd1, wordAdd_apply, encodeG1, decG1Raw.decode_enc,
    AddSubgroup.coe_add, rawAdd1_toRaw1]

/-- `wordSmul1` implements `ZMod bls12R`-scalar multiplication on encoded `G1Subgroup` elements. -/
theorem wordSmul1_encode (d : Unit) (a : ℕ) (x : G1Subgroup) :
    wordSmul1 (d, a, encodeG1 d x) = encodeG1 d ((a : ZMod bls12R) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul1, wordSmul_apply, encodeG1, decG1Raw.decode_enc,
    AddSubgroup.coe_nsmul, rawSmul1_toRaw1]

/-- `wordAdd2` implements `G2Subgroup` addition on encoded bit-strings. -/
theorem wordAdd2_encode (d : Unit) (x y : G2Subgroup) :
    wordAdd2 (d, encodeG2 d x, encodeG2 d y) = encodeG2 d (x + y) := by
  simp only [wordAdd2, wordAdd_apply, encodeG2, decG2Raw.decode_enc,
    AddSubgroup.coe_add, rawAdd2_toRaw2]

/-- `wordSmul2` implements `ZMod bls12R`-scalar multiplication on encoded `G2Subgroup` elements. -/
theorem wordSmul2_encode (d : Unit) (a : ℕ) (x : G2Subgroup) :
    wordSmul2 (d, a, encodeG2 d x) = encodeG2 d ((a : ZMod bls12R) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul2, wordSmul_apply, encodeG2, decG2Raw.decode_enc,
    AddSubgroup.coe_nsmul, rawSmul2_toRaw2]

/-! ### Polynomial-time certificates for `G₁` and `G₂` operations -/

/-- `wordAdd1` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd1 :
    ComputableInPolyTime wordAdd1 (encDescBitsPair encUnit) encBits :=
  ShortWeierstrassRaw.computableInPolyTime_wordAdd decG1Raw
    (computableInPolyTime_rawAdd (primeFieldPPT bls12P_prime.pos) 0)

/-- `wordSmul1` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul1 :
    ComputableInPolyTime wordSmul1 (encProd encUnit (encProd encNat encBits)) encBits :=
  computableInPolyTime_wordSmul_prime (p := bls12P) 0

private theorem fp2PPT : RawFieldPPT fp2Ops encFp2Nat where
  norm := by realize_ppt [fp2Ops, fp2Norm]
  add := by realize_ppt [fp2Ops, fp2Add]
  sub := by
    have _ := computableInPolyTime_modSub bls12P
    realize_ppt [fp2Ops, fp2Sub]
  mul := by
    have _ := computableInPolyTime_modSub bls12P
    realize_ppt [fp2Ops, fp2Mul]
  inv := by
    have _ := computableInPolyTime_modSub bls12P
    have _ := computableInPolyTime_modInv bls12P_prime.pos
    realize_ppt [fp2Ops, fp2Inv]

private theorem length_encFp2Nat_of_bounded {a : Fp2Nat} (h : fp2Spec.Bounded a) :
    (encFp2Nat a).length ≤ (2 * (encNat bls12P).length + 1) + (encNat bls12P).length := by
  have h0 : (encNat a.c0).length ≤ (encNat bls12P).length := length_encNat_mono (Nat.le_of_lt h.1)
  have h1 : (encNat a.c1).length ≤ (encNat bls12P).length := length_encNat_mono (Nat.le_of_lt h.2)
  enc_len [encFp2Nat_apply]

/-- `wordAdd2` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd2 :
    ComputableInPolyTime wordAdd2 (encDescBitsPair encUnit) encBits :=
  ShortWeierstrassRaw.computableInPolyTime_wordAdd decG2Raw
    (computableInPolyTime_rawAdd fp2PPT ⟨0, 0⟩)

/-- `wordSmul2` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul2 :
    ComputableInPolyTime wordSmul2 (encProd encUnit (encProd encNat encBits)) encBits :=
  ShortWeierstrassRaw.computableInPolyTime_wordSmul decG2Raw
    (computableInPolyTime_rawAdd fp2PPT ⟨0, 0⟩)
    (computableInPolyTime_rawNorm fp2PPT)
    (RawPointBounded fp2Spec.Bounded) trivial
    (rawPointBounded_rawAdd fp2Spec ⟨0, 0⟩)
    (2 * ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1 +
      ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1)
    fun _ h => length_encRawPoint_of_bounded (fun _ => length_encFp2Nat_of_bounded) h

/-- BLS12-381 `G₁` (`G1Subgroup`) packaged as a `Cslib.Crypto.PrimeOrderGroupFamily`. -/
abbrev bls12G1GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := bls12R
  prime_order _ := bls12R_prime
  Carrier _ := G1Subgroup
  generator _ := g1Generator
  card_carrier _ := card_G1Subgroup
  generator_ne_zero _ := g1Generator_ne_zero
  encode := encodeG1
  encode_injective := encodeG1_injective
  add := wordAdd1
  add_encode := wordAdd1_encode
  smul := wordSmul1
  smul_encode := wordSmul1_encode
  computableInPolyTime_order := .const bls12R
  computableInPolyTime_generator := .const (encodeG1 () g1Generator)
  computableInPolyTime_add := computableInPolyTime_wordAdd1
  computableInPolyTime_smul := computableInPolyTime_wordSmul1

/-- BLS12-381 `G₂` (`G2Subgroup`) packaged as a `Companion` of `bls12G1GroupFamily`. -/
abbrev bls12G2Companion : bls12G1GroupFamily.Companion where
  Carrier _ := G2Subgroup
  generator _ := g2Generator
  card_carrier _ := card_G2Subgroup
  generator_ne_zero _ := g2Generator_ne_zero
  encode := encodeG2
  encode_injective := encodeG2_injective
  add := wordAdd2
  add_encode := wordAdd2_encode
  smul := wordSmul2
  smul_encode := wordSmul2_encode
  computableInPolyTime_generator := .const (encodeG2 () g2Generator)
  computableInPolyTime_add := computableInPolyTime_wordAdd2
  computableInPolyTime_smul := computableInPolyTime_wordSmul2

end Cslib.Crypto.BLS12381
