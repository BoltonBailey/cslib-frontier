/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FRI.Protocol
public import CslibFrontier.Foundations.FieldTheory.Finite.BinomialExt
public import CslibFrontier.Foundations.FieldTheory.Finite.BinomialExt8
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Small-Prime STARK Fields: Goldilocks, BabyBear, and KoalaBear

Kernel-checked algebraic definitions, binomial extension fields, and concrete `FRISmoothParams`
builders for three standard small-prime STARK fields:

* **Goldilocks:** `p_G = 2 ^ 64 - 2 ^ 32 + 1` (exact two-adicity `32`), primitive `2 ^ 32`-th root
  `ω_{G,32} = 1753635133440165772`, quadratic extension
  `GoldilocksExt2 = QuadraticAlgebra (ZMod p_G) 7 0 ≅ 𝔽_{p_G}[u] / (u ^ 2 - 7)` of cardinality
  `p_G ^ 2`, and quartic extension `GoldilocksExt4 = 𝔽_{p_G}[u] / (u ^ 4 - 7)` of cardinality
  `p_G ^ 4`.
* **BabyBear:** `p_B = 2 ^ 31 - 2 ^ 27 + 1` (exact two-adicity `27`), primitive `2 ^ 27`-th root
  `ω_{B,27} = 440564289`, and quartic extension `BabyBearExt4 = 𝔽_{p_B}[u] / (u ^ 4 - 11)` of
  cardinality `p_B ^ 4`.
* **KoalaBear:** `p_K = 2 ^ 31 - 2 ^ 24 + 1` (exact two-adicity `24`), primitive `2 ^ 24`-th root
  `ω_{K,24} = 1791270792`, quartic extension `KoalaBearExt4 = 𝔽_{p_K}[u] / (u ^ 4 - 3)` of
  cardinality `p_K ^ 4`, and octic extension `KoalaBearExt8 = 𝔽_{p_K}[u] / (u ^ 8 - 3)` of
  cardinality `p_K ^ 8`.

All three moduli are certified prime in a single shared `Cslib.Pratt` certificate via one
`decide +kernel` check (without `native_decide`). Half-order root-of-unity checks and Euler
non-square witnesses are discharged via `Nat.powMod` and `decide +kernel`
(`Cslib.zmod_pow_eq_neg_one_of_powMod` and `Cslib.zmod_not_isSquare_of_powMod`), and `-1`
squareness for Goldilocks, BabyBear, and KoalaBear uses `ZMod.exists_sq_eq_neg_one_iff`. Exact
two-adicity of each `p - 1` is recorded by `goldilocks_twoAdicity`, `babyBear_twoAdicity`, and
`koalaBear_twoAdicity`.

**Source note:** The concrete parameter choices (moduli, non-residues, coset shifts, and roots)
follow the Plonky2 and Plonky3 conventions (locators not verified against the source repositories
here); the algebraic properties below are proved directly in Lean for the stated constants.

## Scope

This module supplies the concrete base fields, extension fields, algebraic field witnesses, and
`FRISmoothParams` builders wiring all eight fields into
`CslibFrontier.Crypto.Protocols.FRI.Protocol`.
Serialization codecs and low-level NTT/folding implementations live outside this module.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.goldilocksP`, `babyBearP`, `koalaBearP`: prime moduli together with
  their non-residue/shift, two-adicity, and maximal 2-adic root constants.
* `Cslib.Crypto.Protocols.FRI.GoldilocksExt2`, `GoldilocksExt4`, `BabyBearExt4`, `KoalaBearExt4`,
  `KoalaBearExt8`: concrete binomial extension fields (`GoldilocksExt2` reusing Mathlib's
  `QuadraticAlgebra`, the quartic fields reusing `Cslib.BinomialExt4`, and `KoalaBearExt8` reusing
  `Cslib.BinomialExt8`), equipped with `Field`, `Fintype`, `CharP`, and `DecidableEq`.
* `Cslib.Crypto.Protocols.FRI.goldilocksExt2TwoAdicRoot`, `goldilocksExt4TwoAdicRoot`,
  `babyBearExt4TwoAdicRoot`, `koalaBearExt4TwoAdicRoot`, `koalaBearExt8TwoAdicRoot`: lifted 2-adic
  roots of unity in the five extensions.
* `Cslib.Crypto.Protocols.FRI.goldilocksFRIParams`, `goldilocksExt2FRIParams`,
  `goldilocksExt4FRIParams`, `babyBearFRIParams`, `babyBearExt4FRIParams`, `koalaBearFRIParams`,
  `koalaBearExt4FRIParams`, `koalaBearExt8FRIParams`: concrete `FRISmoothParams` builders
  populating the certified coset shift, primitive root, and characteristic-`≠ 2` witnesses for each
  base and extension field.

## Main results

* `Cslib.Crypto.Protocols.FRI.goldilocksP_prime`, `babyBearP_prime`, `koalaBearP_prime`:
  kernel-checked Pratt primality theorems (with `Fact (Nat.Prime _)` and `NeZero _` instances).
* `Cslib.Crypto.Protocols.FRI.goldilocksOmega32_isPrimitiveRoot`,
  `babyBearOmega27_isPrimitiveRoot`, `koalaBearOmega24_isPrimitiveRoot`,
  `goldilocks_twoAdicRoot_isPrimitiveRoot`, `babyBear_twoAdicRoot_isPrimitiveRoot`,
  `koalaBear_twoAdicRoot_isPrimitiveRoot`, `goldilocksExt2_twoAdicRoot_isPrimitiveRoot`,
  `goldilocksExt4_twoAdicRoot_isPrimitiveRoot`, `babyBearExt4_twoAdicRoot_isPrimitiveRoot`,
  `koalaBearExt4_twoAdicRoot_isPrimitiveRoot`, `koalaBearExt8_twoAdicRoot_isPrimitiveRoot`:
  primitive 2-adic roots of unity in the base fields and their extension-field lifts.
* `Cslib.Crypto.Protocols.FRI.goldilocksW_not_isSquare`, `babyBearW_not_isSquare`,
  `koalaBearW_not_isSquare`, `goldilocks_ext4_irreducible`, `babyBear_ext4_irreducible`,
  `koalaBear_ext4_irreducible`, `koalaBear_ext8_irreducible`: non-square witnesses and
  irreducibility of `X ^ 4 - C 7`, `X ^ 4 - C 11`, `X ^ 4 - C 3`, and `X ^ 8 - C 3`.
* `Cslib.Crypto.Protocols.FRI.goldilocksExt2_card`, `goldilocksExt4_card`, `babyBearExt4_card`,
  `koalaBearExt4_card`, `koalaBearExt8_card`: exact extension cardinalities `p_G ^ 2`, `p_G ^ 4`,
  `p_B ^ 4`, `p_K ^ 4`, and `p_K ^ 8`.

## References

* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* [V. R. Pratt, *Every prime has a succinct certificate*][Pratt1975], rules p. 215,
  Theorems 1–2, pp. 216–217.
* Polygon Zero, *Plonky2: Fast Recursive Arguments with PLONK and FRI*, 2022 (locator not
  verified).
* Polygon Zero, *Plonky3* (`goldilocks`, `baby-bear`, `koala-bear`; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Polynomial

/-! ### 1. Field Constants -/

/-- Goldilocks prime `p_G = 2 ^ 64 - 2 ^ 32 + 1 = 0xFFFFFFFF00000001`. -/
@[expose] def goldilocksP : ℕ := 18446744069414584321

/-- Goldilocks quadratic non-residue and coset shift `W_G = 7` (also used as the primitive-root
witness in the private Pratt certificate; primitivity is not exported separately). -/
@[expose] def goldilocksW : ℕ := 7

/-- Goldilocks primitive `2 ^ 32`-th root of unity `1753635133440165772`. -/
@[expose] def goldilocksOmega32 : ℕ := 1753635133440165772

/-- Goldilocks exact two-adicity (`32`). -/
@[expose] def goldilocksTwoAdicity : ℕ := 32

/-- BabyBear prime `p_B = 2 ^ 31 - 2 ^ 27 + 1 = 0x78000001`. -/
@[expose] def babyBearP : ℕ := 2013265921

/-- BabyBear coset shift `g_B = 31` (also used as the primitive-root witness in the private Pratt
certificate; primitivity is not exported separately). -/
@[expose] def babyBearGen : ℕ := 31

/-- BabyBear quadratic non-residue `W_B = 11` defining `X ^ 4 - C 11`. -/
@[expose] def babyBearW : ℕ := 11

/-- BabyBear primitive `2 ^ 27`-th root of unity `440564289`. -/
@[expose] def babyBearOmega27 : ℕ := 440564289

/-- BabyBear exact two-adicity (`27`). -/
@[expose] def babyBearTwoAdicity : ℕ := 27

/-- KoalaBear prime `p_K = 2 ^ 31 - 2 ^ 24 + 1 = 0x7F000001`. -/
@[expose] def koalaBearP : ℕ := 2130706433

/-- KoalaBear quadratic non-residue and coset shift `W_K = 3` defining `X ^ 4 - C 3` and
`X ^ 8 - C 3` (also used as the primitive-root witness in the private Pratt certificate;
primitivity is not exported separately). -/
@[expose] def koalaBearW : ℕ := 3

/-- KoalaBear primitive `2 ^ 24`-th root of unity `1791270792`. -/
@[expose] def koalaBearOmega24 : ℕ := 1791270792

/-- KoalaBear exact two-adicity (`24`). -/
@[expose] def koalaBearTwoAdicity : ℕ := 24

/-! ### 2. Shared Pratt Primality Certificate and Exact Two-Adicity -/

private def babyBearStep : Cslib.Pratt.Step :=
  ⟨babyBearP, 31, List.replicate 27 2 ++ [3, 5]⟩

private def koalaBearStep : Cslib.Pratt.Step :=
  ⟨koalaBearP, 3, List.replicate 24 2 ++ [127]⟩

private def goldilocksStep : Cslib.Pratt.Step :=
  ⟨goldilocksP, 7, List.replicate 32 2 ++ [3, 5, 17, 257, 65537]⟩

private def starkPrimeCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨127, 3, [2, 3, 3, 7]⟩
  , ⟨257, 3, List.replicate 8 2⟩
  , ⟨65537, 3, List.replicate 16 2⟩
  , babyBearStep
  , koalaBearStep
  , goldilocksStep ]

private theorem starkPrimeCert_valid : Cslib.Pratt.check starkPrimeCert = true := by
  decide +kernel

/-- Goldilocks modulus `p_G = 2 ^ 64 - 2 ^ 32 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem goldilocksP_prime : Nat.Prime goldilocksP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := goldilocksStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

/-- BabyBear modulus `p_B = 2 ^ 31 - 2 ^ 27 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem babyBearP_prime : Nat.Prime babyBearP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := babyBearStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

/-- KoalaBear modulus `p_K = 2 ^ 31 - 2 ^ 24 + 1` is prime (certified via `Cslib.Pratt`). -/
theorem koalaBearP_prime : Nat.Prime koalaBearP :=
  Cslib.Pratt.prime_of_check starkPrimeCert_valid (s := koalaBearStep)
    (by simp only [starkPrimeCert, List.mem_cons, true_or, or_true])

instance : Fact (Nat.Prime goldilocksP) := ⟨goldilocksP_prime⟩
instance : Fact (Nat.Prime babyBearP) := ⟨babyBearP_prime⟩
instance : Fact (Nat.Prime koalaBearP) := ⟨koalaBearP_prime⟩
instance : NeZero goldilocksP := ⟨goldilocksP_prime.ne_zero⟩
instance : NeZero babyBearP := ⟨babyBearP_prime.ne_zero⟩
instance : NeZero koalaBearP := ⟨koalaBearP_prime.ne_zero⟩

/-- `2 ≠ 0` in `ZMod goldilocksP`. -/
theorem goldilocks_two_ne_zero : (2 : ZMod goldilocksP) ≠ 0 := by decide

/-- `2 ≠ 0` in `ZMod babyBearP`. -/
theorem babyBear_two_ne_zero : (2 : ZMod babyBearP) ≠ 0 := by decide

/-- `2 ≠ 0` in `ZMod koalaBearP`. -/
theorem koalaBear_two_ne_zero : (2 : ZMod koalaBearP) ≠ 0 := by decide

/-- Exact two-adicity of `goldilocksP - 1`: divisible by `2 ^ 32` and not by `2 ^ 33`. -/
theorem goldilocks_twoAdicity :
    2 ^ goldilocksTwoAdicity ∣ goldilocksP - 1 ∧
      ¬ 2 ^ (goldilocksTwoAdicity + 1) ∣ goldilocksP - 1 := by
  decide

/-- Exact two-adicity of `babyBearP - 1`: divisible by `2 ^ 27` and not by `2 ^ 28`. -/
theorem babyBear_twoAdicity :
    2 ^ babyBearTwoAdicity ∣ babyBearP - 1 ∧
      ¬ 2 ^ (babyBearTwoAdicity + 1) ∣ babyBearP - 1 := by
  decide

/-- Exact two-adicity of `koalaBearP - 1`: divisible by `2 ^ 24` and not by `2 ^ 25`. -/
theorem koalaBear_twoAdicity :
    2 ^ koalaBearTwoAdicity ∣ koalaBearP - 1 ∧
      ¬ 2 ^ (koalaBearTwoAdicity + 1) ∣ koalaBearP - 1 := by
  decide

/-! ### 3. Primitive 2-Adic Roots of Unity -/

/-- `goldilocksOmega32` is a primitive `2 ^ goldilocksTwoAdicity`-th root of unity. -/
theorem goldilocksOmega32_isPrimitiveRoot :
    IsPrimitiveRoot (goldilocksOmega32 : ZMod goldilocksP) (2 ^ goldilocksTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 31) goldilocks_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod goldilocksOmega32 (2 ^ 31) goldilocksP
      (by decide) (by decide +kernel))

/-- `babyBearOmega27` is a primitive `2 ^ babyBearTwoAdicity`-th root of unity. -/
theorem babyBearOmega27_isPrimitiveRoot :
    IsPrimitiveRoot (babyBearOmega27 : ZMod babyBearP) (2 ^ babyBearTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 26) babyBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod babyBearOmega27 (2 ^ 26) babyBearP
      (by decide) (by decide +kernel))

/-- `koalaBearOmega24` is a primitive `2 ^ koalaBearTwoAdicity`-th root of unity. -/
theorem koalaBearOmega24_isPrimitiveRoot :
    IsPrimitiveRoot (koalaBearOmega24 : ZMod koalaBearP) (2 ^ koalaBearTwoAdicity) :=
  isPrimitiveRoot_two_pow_of_pow_half (k := 23) koalaBear_two_ne_zero
    (zmod_pow_eq_neg_one_of_powMod koalaBearOmega24 (2 ^ 23) koalaBearP
      (by decide) (by decide +kernel))

/-- Primitive `2 ^ k`-th root of unity in `ZMod goldilocksP` for `k ≤ goldilocksTwoAdicity`. -/
theorem goldilocks_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ goldilocksTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 k : ℕ) : ZMod goldilocksP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot goldilocksOmega32_isPrimitiveRoot hk

/-- Primitive `2 ^ k`-th root of unity in `ZMod babyBearP` for `k ≤ babyBearTwoAdicity`. -/
theorem babyBear_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ babyBearTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot babyBearP babyBearTwoAdicity babyBearOmega27 k : ℕ) : ZMod babyBearP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot babyBearOmega27_isPrimitiveRoot hk

/-- Primitive `2 ^ k`-th root of unity in `ZMod koalaBearP` for `k ≤ koalaBearTwoAdicity`. -/
theorem koalaBear_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ koalaBearTwoAdicity) :
    IsPrimitiveRoot
      ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 k : ℕ) : ZMod koalaBearP)
      (2 ^ k) :=
  twoAdicRoot_isPrimitiveRoot koalaBearOmega24_isPrimitiveRoot hk

/-! ### 4. Non-Square Witnesses and Extension-Polynomial Irreducibility -/

/-- `7` is not a square in `ZMod goldilocksP`. -/
theorem goldilocksW_not_isSquare : ¬ IsSquare (goldilocksW : ZMod goldilocksP) :=
  zmod_not_isSquare_of_powMod goldilocksW goldilocksP goldilocks_two_ne_zero (by decide +kernel)

/-- `X ^ 4 - C 7` is irreducible over `ZMod goldilocksP`. -/
theorem goldilocks_ext4_irreducible :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (goldilocksW : ZMod goldilocksP)) :=
  irreducible_X_pow_four_sub_C goldilocksW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

/-- `11` is not a square in `ZMod babyBearP`. -/
theorem babyBearW_not_isSquare : ¬ IsSquare (babyBearW : ZMod babyBearP) :=
  zmod_not_isSquare_of_powMod babyBearW babyBearP babyBear_two_ne_zero (by decide +kernel)

/-- `X ^ 4 - C 11` is irreducible over `ZMod babyBearP`. -/
theorem babyBear_ext4_irreducible :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (babyBearW : ZMod babyBearP)) :=
  irreducible_X_pow_four_sub_C babyBearW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

/-- `3` is not a square in `ZMod koalaBearP`. -/
theorem koalaBearW_not_isSquare : ¬ IsSquare (koalaBearW : ZMod koalaBearP) :=
  zmod_not_isSquare_of_powMod koalaBearW koalaBearP koalaBear_two_ne_zero (by decide +kernel)

/-- `X ^ 4 - C 3` is irreducible over `ZMod koalaBearP`. -/
theorem koalaBear_ext4_irreducible :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (koalaBearW : ZMod koalaBearP)) :=
  irreducible_X_pow_four_sub_C koalaBearW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

/-- `X ^ 8 - C 3` is irreducible over `ZMod koalaBearP`. -/
theorem koalaBear_ext8_irreducible :
    Irreducible (Polynomial.X ^ 8 - Polynomial.C (koalaBearW : ZMod koalaBearP)) :=
  irreducible_X_pow_eight_sub_C koalaBearW_not_isSquare
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by decide))

instance : Fact (¬ IsSquare (goldilocksW : ZMod goldilocksP)) := ⟨goldilocksW_not_isSquare⟩
instance :
    Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C (goldilocksW : ZMod goldilocksP))) :=
  ⟨goldilocks_ext4_irreducible⟩
instance : Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C (babyBearW : ZMod babyBearP))) :=
  ⟨babyBear_ext4_irreducible⟩
instance : Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C (koalaBearW : ZMod koalaBearP))) :=
  ⟨koalaBear_ext4_irreducible⟩
instance :
    Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C (koalaBearW : ZMod koalaBearP))) :=
  ⟨koalaBear_ext8_irreducible⟩

/-! ### 5. Concrete Extension Fields and Lifted Primitive Roots -/

/-- Goldilocks quadratic extension field
`QuadraticAlgebra (ZMod p_G) 7 0 ≅ 𝔽_{p_G}[u] / (u ^ 2 - 7)`. -/
abbrev GoldilocksExt2 : Type :=
  QuadraticAlgebra (ZMod goldilocksP) (goldilocksW : ZMod goldilocksP) 0

instance instFintypeGoldilocksExt2 : Fintype GoldilocksExt2 :=
  Fintype.ofEquiv (ZMod goldilocksP × ZMod goldilocksP)
    (QuadraticAlgebra.equivProd (goldilocksW : ZMod goldilocksP) 0).symm

instance instCharPGoldilocksExt2 : CharP GoldilocksExt2 goldilocksP :=
  charP_of_injective_algebraMap
    (R := ZMod goldilocksP) (A := GoldilocksExt2)
    QuadraticAlgebra.algebraMap_injective goldilocksP

/-- Goldilocks quartic extension field `𝔽_{p_G ^ 4} = 𝔽_{p_G}[u] / (u ^ 4 - 7)`. -/
abbrev GoldilocksExt4 : Type := BinomialExt4 (ZMod goldilocksP) (goldilocksW : ZMod goldilocksP)

/-- BabyBear quartic extension field `𝔽_{p_B ^ 4} = 𝔽_{p_B}[u] / (u ^ 4 - 11)`. -/
abbrev BabyBearExt4 : Type := BinomialExt4 (ZMod babyBearP) (babyBearW : ZMod babyBearP)

/-- KoalaBear quartic extension field `𝔽_{p_K ^ 4} = 𝔽_{p_K}[u] / (u ^ 4 - 3)`. -/
abbrev KoalaBearExt4 : Type := BinomialExt4 (ZMod koalaBearP) (koalaBearW : ZMod koalaBearP)

/-- KoalaBear octic extension field `𝔽_{p_K ^ 8} = 𝔽_{p_K}[u] / (u ^ 8 - 3)`. -/
abbrev KoalaBearExt8 : Type := BinomialExt8 (ZMod koalaBearP) (koalaBearW : ZMod koalaBearP)

/-- Exact cardinality `|GoldilocksExt2| = goldilocksP ^ 2`. -/
theorem goldilocksExt2_card : Fintype.card GoldilocksExt2 = goldilocksP ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (goldilocksW : ZMod goldilocksP) 0),
    Fintype.card_prod, ZMod.card, sq]

/-- Exact cardinality `|GoldilocksExt4| = goldilocksP ^ 4`. -/
theorem goldilocksExt4_card : Fintype.card GoldilocksExt4 = goldilocksP ^ 4 := by
  rw [BinomialExt4.card, ZMod.card]

/-- Exact cardinality `|BabyBearExt4| = babyBearP ^ 4`. -/
theorem babyBearExt4_card : Fintype.card BabyBearExt4 = babyBearP ^ 4 := by
  rw [BinomialExt4.card, ZMod.card]

/-- Exact cardinality `|KoalaBearExt4| = koalaBearP ^ 4`. -/
theorem koalaBearExt4_card : Fintype.card KoalaBearExt4 = koalaBearP ^ 4 := by
  rw [BinomialExt4.card, ZMod.card]

/-- Exact cardinality `|KoalaBearExt8| = koalaBearP ^ 8`. -/
theorem koalaBearExt8_card : Fintype.card KoalaBearExt8 = koalaBearP ^ 8 := by
  rw [BinomialExt8.card, ZMod.card]

/-- Lifted primitive `2 ^ k`-th root of unity in `GoldilocksExt2` for `k ≤ goldilocksTwoAdicity`. -/
@[expose] def goldilocksExt2TwoAdicRoot (k : ℕ) : GoldilocksExt2 :=
  algebraMap (ZMod goldilocksP) GoldilocksExt2
    ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 k : ℕ) : ZMod goldilocksP)

/-- Primitivity of `goldilocksExt2TwoAdicRoot k` for `k ≤ goldilocksTwoAdicity`. -/
theorem goldilocksExt2_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ goldilocksTwoAdicity) :
    IsPrimitiveRoot (goldilocksExt2TwoAdicRoot k) (2 ^ k) :=
  (goldilocks_twoAdicRoot_isPrimitiveRoot hk).map_of_injective
    (QuadraticAlgebra.algebraMap_injective (R := ZMod goldilocksP)
      (a := (goldilocksW : ZMod goldilocksP)) (b := 0))

/-- Lifted primitive `2 ^ k`-th root of unity in `GoldilocksExt4` for `k ≤ goldilocksTwoAdicity`. -/
@[expose] def goldilocksExt4TwoAdicRoot (k : ℕ) : GoldilocksExt4 :=
  algebraMap (ZMod goldilocksP) GoldilocksExt4
    ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 k : ℕ) : ZMod goldilocksP)

/-- Primitivity of `goldilocksExt4TwoAdicRoot k` for `k ≤ goldilocksTwoAdicity`. -/
theorem goldilocksExt4_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ goldilocksTwoAdicity) :
    IsPrimitiveRoot (goldilocksExt4TwoAdicRoot k) (2 ^ k) :=
  BinomialExt4.isPrimitiveRoot_ofBase (goldilocks_twoAdicRoot_isPrimitiveRoot hk)

/-- Lifted primitive `2 ^ k`-th root of unity in `BabyBearExt4` for `k ≤ babyBearTwoAdicity`. -/
@[expose] def babyBearExt4TwoAdicRoot (k : ℕ) : BabyBearExt4 :=
  algebraMap (ZMod babyBearP) BabyBearExt4
    ((twoAdicRoot babyBearP babyBearTwoAdicity babyBearOmega27 k : ℕ) : ZMod babyBearP)

/-- Primitivity of `babyBearExt4TwoAdicRoot k` for `k ≤ babyBearTwoAdicity`. -/
theorem babyBearExt4_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ babyBearTwoAdicity) :
    IsPrimitiveRoot (babyBearExt4TwoAdicRoot k) (2 ^ k) :=
  BinomialExt4.isPrimitiveRoot_ofBase (babyBear_twoAdicRoot_isPrimitiveRoot hk)

/-- Lifted primitive `2 ^ k`-th root of unity in `KoalaBearExt4` for `k ≤ koalaBearTwoAdicity`. -/
@[expose] def koalaBearExt4TwoAdicRoot (k : ℕ) : KoalaBearExt4 :=
  algebraMap (ZMod koalaBearP) KoalaBearExt4
    ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 k : ℕ) : ZMod koalaBearP)

/-- Primitivity of `koalaBearExt4TwoAdicRoot k` for `k ≤ koalaBearTwoAdicity`. -/
theorem koalaBearExt4_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ koalaBearTwoAdicity) :
    IsPrimitiveRoot (koalaBearExt4TwoAdicRoot k) (2 ^ k) :=
  BinomialExt4.isPrimitiveRoot_ofBase (koalaBear_twoAdicRoot_isPrimitiveRoot hk)

/-- Lifted primitive `2 ^ k`-th root of unity in `KoalaBearExt8` for `k ≤ koalaBearTwoAdicity`. -/
@[expose] def koalaBearExt8TwoAdicRoot (k : ℕ) : KoalaBearExt8 :=
  algebraMap (ZMod koalaBearP) KoalaBearExt8
    ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 k : ℕ) : ZMod koalaBearP)

/-- Primitivity of `koalaBearExt8TwoAdicRoot k` for `k ≤ koalaBearTwoAdicity`. -/
theorem koalaBearExt8_twoAdicRoot_isPrimitiveRoot {k : ℕ} (hk : k ≤ koalaBearTwoAdicity) :
    IsPrimitiveRoot (koalaBearExt8TwoAdicRoot k) (2 ^ k) :=
  BinomialExt8.isPrimitiveRoot_ofBase (koalaBear_twoAdicRoot_isPrimitiveRoot hk)

/-- `2 ≠ 0` in `GoldilocksExt2`. -/
theorem goldilocksExt2_two_ne_zero : (2 : GoldilocksExt2) ≠ 0 := fun h =>
  goldilocks_two_ne_zero (congrArg QuadraticAlgebra.re h)

/-- `2 ≠ 0` in `GoldilocksExt4`. -/
theorem goldilocksExt4_two_ne_zero : (2 : GoldilocksExt4) ≠ 0 := fun h =>
  goldilocks_two_ne_zero (congrArg BinomialExt4.c0 h)

/-- `2 ≠ 0` in `BabyBearExt4`. -/
theorem babyBearExt4_two_ne_zero : (2 : BabyBearExt4) ≠ 0 := fun h =>
  babyBear_two_ne_zero (congrArg BinomialExt4.c0 h)

/-- `2 ≠ 0` in `KoalaBearExt4`. -/
theorem koalaBearExt4_two_ne_zero : (2 : KoalaBearExt4) ≠ 0 := fun h =>
  koalaBear_two_ne_zero (congrArg BinomialExt4.c0 h)

/-- `2 ≠ 0` in `KoalaBearExt8`. -/
theorem koalaBearExt8_two_ne_zero : (2 : KoalaBearExt8) ≠ 0 := fun h =>
  koalaBear_two_ne_zero (congrArg BinomialExt8.c0 h)

/-- Goldilocks coset shift `7 ≠ 0` in `GoldilocksExt2`. -/
theorem goldilocksExt2_shift_ne_zero :
    algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP) ≠ 0 := fun h =>
  (by decide : (goldilocksW : ZMod goldilocksP) ≠ 0) (congrArg QuadraticAlgebra.re h)

/-- Goldilocks coset shift `7 ≠ 0` in `GoldilocksExt4`. -/
theorem goldilocksExt4_shift_ne_zero :
    algebraMap (ZMod goldilocksP) GoldilocksExt4 (goldilocksW : ZMod goldilocksP) ≠ 0 := fun h =>
  (by decide : (goldilocksW : ZMod goldilocksP) ≠ 0) (congrArg BinomialExt4.c0 h)

/-- BabyBear coset shift `31 ≠ 0` in `BabyBearExt4`. -/
theorem babyBearExt4_shift_ne_zero :
    algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP) ≠ 0 := fun h =>
  (by decide : (babyBearGen : ZMod babyBearP) ≠ 0) (congrArg BinomialExt4.c0 h)

/-- KoalaBear coset shift `3 ≠ 0` in `KoalaBearExt4`. -/
theorem koalaBearExt4_shift_ne_zero :
    algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP) ≠ 0 := fun h =>
  (by decide : (koalaBearW : ZMod koalaBearP) ≠ 0) (congrArg BinomialExt4.c0 h)

/-- KoalaBear coset shift `3 ≠ 0` in `KoalaBearExt8`. -/
theorem koalaBearExt8_shift_ne_zero :
    algebraMap (ZMod koalaBearP) KoalaBearExt8 (koalaBearW : ZMod koalaBearP) ≠ 0 := fun h =>
  (by decide : (koalaBearW : ZMod koalaBearP) ≠ 0) (congrArg BinomialExt8.c0 h)

/-! ### 6. Smooth FRI Parameter Builders -/

/-- Smooth FRI parameters over `ZMod goldilocksP` using coset shift `goldilocksW` and the
primitive `2 ^ d`-th root from `twoAdicRoot`. -/
@[expose] def goldilocksFRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ goldilocksTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams (ZMod goldilocksP) :=
  { d, m, stepLog, kFinal, q
    g := (goldilocksW : ZMod goldilocksP)
    ω :=
      ((twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 d : ℕ) : ZMod goldilocksP)
    hstepPos, htotal, hkPos, hkLe
    hg := by decide
    h2 := goldilocks_two_ne_zero
    hω := goldilocks_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `GoldilocksExt2` using embedded coset shift `goldilocksW` and
`goldilocksExt2TwoAdicRoot d`. -/
@[expose] def goldilocksExt2FRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ goldilocksTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams GoldilocksExt2 :=
  { d, m, stepLog, kFinal, q
    g := algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP)
    ω := goldilocksExt2TwoAdicRoot d
    hstepPos, htotal, hkPos, hkLe
    hg := goldilocksExt2_shift_ne_zero
    h2 := goldilocksExt2_two_ne_zero
    hω := goldilocksExt2_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `GoldilocksExt4` using embedded coset shift `goldilocksW` and
`goldilocksExt4TwoAdicRoot d`. -/
@[expose] def goldilocksExt4FRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ goldilocksTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams GoldilocksExt4 :=
  { d, m, stepLog, kFinal, q
    g := algebraMap (ZMod goldilocksP) GoldilocksExt4 (goldilocksW : ZMod goldilocksP)
    ω := goldilocksExt4TwoAdicRoot d
    hstepPos, htotal, hkPos, hkLe
    hg := goldilocksExt4_shift_ne_zero
    h2 := goldilocksExt4_two_ne_zero
    hω := goldilocksExt4_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `ZMod babyBearP` using coset shift `babyBearGen` and the
primitive `2 ^ d`-th root from `twoAdicRoot`. -/
@[expose] def babyBearFRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ babyBearTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams (ZMod babyBearP) :=
  { d, m, stepLog, kFinal, q
    g := (babyBearGen : ZMod babyBearP)
    ω := ((twoAdicRoot babyBearP babyBearTwoAdicity babyBearOmega27 d : ℕ) : ZMod babyBearP)
    hstepPos, htotal, hkPos, hkLe
    hg := by decide
    h2 := babyBear_two_ne_zero
    hω := babyBear_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `BabyBearExt4` using embedded coset shift `babyBearGen` and
`babyBearExt4TwoAdicRoot d`. -/
@[expose] def babyBearExt4FRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ babyBearTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams BabyBearExt4 :=
  { d, m, stepLog, kFinal, q
    g := algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP)
    ω := babyBearExt4TwoAdicRoot d
    hstepPos, htotal, hkPos, hkLe
    hg := babyBearExt4_shift_ne_zero
    h2 := babyBearExt4_two_ne_zero
    hω := babyBearExt4_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `ZMod koalaBearP` using coset shift `koalaBearW` and the
primitive `2 ^ d`-th root from `twoAdicRoot`. -/
@[expose] def koalaBearFRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ koalaBearTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams (ZMod koalaBearP) :=
  { d, m, stepLog, kFinal, q
    g := (koalaBearW : ZMod koalaBearP)
    ω := ((twoAdicRoot koalaBearP koalaBearTwoAdicity koalaBearOmega24 d : ℕ) : ZMod koalaBearP)
    hstepPos, htotal, hkPos, hkLe
    hg := by decide
    h2 := koalaBear_two_ne_zero
    hω := koalaBear_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `KoalaBearExt4` using embedded coset shift `koalaBearW` and
`koalaBearExt4TwoAdicRoot d`. -/
@[expose] def koalaBearExt4FRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ koalaBearTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams KoalaBearExt4 :=
  { d, m, stepLog, kFinal, q
    g := algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP)
    ω := koalaBearExt4TwoAdicRoot d
    hstepPos, htotal, hkPos, hkLe
    hg := koalaBearExt4_shift_ne_zero
    h2 := koalaBearExt4_two_ne_zero
    hω := koalaBearExt4_twoAdicRoot_isPrimitiveRoot hd }

/-- Smooth FRI parameters over `KoalaBearExt8` using embedded coset shift `koalaBearW` and
`koalaBearExt8TwoAdicRoot d`. -/
@[expose] def koalaBearExt8FRIParams (d m : ℕ) (stepLog : Fin m → ℕ) (kFinal q : ℕ)
    (hd : d ≤ koalaBearTwoAdicity) (hstepPos : ∀ i : Fin m, 1 ≤ stepLog i)
    (htotal : friCumLog stepLog m ≤ d) (hkPos : 1 ≤ kFinal)
    (hkLe : kFinal ≤ 2 ^ (d - friCumLog stepLog m)) : FRISmoothParams KoalaBearExt8 :=
  { d, m, stepLog, kFinal, q
    g := algebraMap (ZMod koalaBearP) KoalaBearExt8 (koalaBearW : ZMod koalaBearP)
    ω := koalaBearExt8TwoAdicRoot d
    hstepPos, htotal, hkPos, hkLe
    hg := koalaBearExt8_shift_ne_zero
    h2 := koalaBearExt8_two_ne_zero
    hω := koalaBearExt8_twoAdicRoot_isPrimitiveRoot hd }

-- Sanity witnesses for `Field`/`CharP` synthesis, `twoAdicRoot`, realistic `FRISmoothParams`
-- instantiations, and full-coordinate inverses evaluating `QuadraticAlgebra.instInv`,
-- `BinomialExt4.invFn`, and `BinomialExt8.invFn` (supplying only the scalar `ZMod.inv` step via
-- `inv_eq_of_mul_eq_one_right` because `ZMod.inv` uses `Nat.strongRec`).
private example : Field GoldilocksExt2 := inferInstance
private example : Field GoldilocksExt4 := inferInstance
private example : Field BabyBearExt4 := inferInstance
private example : Field KoalaBearExt4 := inferInstance
private example : Field KoalaBearExt8 := inferInstance
private example : CharP GoldilocksExt2 goldilocksP := inferInstance
private example : CharP GoldilocksExt4 goldilocksP := inferInstance
private example : CharP BabyBearExt4 babyBearP := inferInstance
private example : CharP KoalaBearExt4 koalaBearP := inferInstance
private example : CharP KoalaBearExt8 koalaBearP := inferInstance

private example :
    twoAdicRoot goldilocksP goldilocksTwoAdicity goldilocksOmega32 1 = goldilocksP - 1 := by
  decide +kernel

private example :
    (goldilocksExt2FRIParams 20 4 (fun _ => 2) 256 32
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide)).totalLog = 8 := by
  decide

private example :
    (goldilocksExt4FRIParams 20 4 (fun _ => 2) 256 32
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide)).totalLog = 8 := by
  decide

private example :
    (babyBearExt4FRIParams 20 4 (fun _ => 2) 256 32
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide)).totalLog = 8 := by
  decide

private example :
    (koalaBearExt4FRIParams 20 4 (fun _ => 2) 256 32
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide)).totalLog = 8 := by
  decide

private example :
    (koalaBearExt8FRIParams 20 4 (fun _ => 2) 256 32
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide)).totalLog = 8 := by
  decide

private theorem invFn_ext4_check {p : ℕ} [Fact p.Prime] {W : ZMod p}
    [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W))]
    (a b : BinomialExt4 (ZMod p) W) (n0 n1 d di : ZMod p)
    (hn0 : a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3) = n0)
    (hn1 : 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3)) = n1)
    (hd : n0 * n0 - W * (n1 * n1) = d) (hdi : d * di = 1)
    (hb : (⟨a.c0, -a.c1, a.c2, -a.c3⟩ : BinomialExt4 (ZMod p) W) *
      ⟨n0 * di, 0, (-n1) * di, 0⟩ = b) :
    a⁻¹ = b := by
  change BinomialExt4.invFn a = b
  dsimp only [BinomialExt4.invFn, BinomialExt4.towerNorm]
  rw [hn0, hn1, hd, inv_eq_of_mul_eq_one_right hdi, hb]

private example : (⟨3, 1⟩ : GoldilocksExt2)⁻¹ = ⟨9223372034707292162, 9223372034707292160⟩ := by
  have hn : QuadraticAlgebra.norm (⟨3, 1⟩ : GoldilocksExt2) = 2 := by decide
  rw [QuadraticAlgebra.inv_def, hn,
    inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod goldilocksP) * 9223372034707292161 = 1)]
  decide

private example :
    (⟨1, 2, 3, 4⟩ : GoldilocksExt4)⁻¹ =
      ⟨14840051427074313514, 8965911045340978602, 2500729783671062999, 974321935410605745⟩ :=
  invFn_ext4_check ⟨1, 2, 3, 4⟩
    ⟨14840051427074313514, 8965911045340978602, 2500729783671062999, 974321935410605745⟩
    18446744069414584273 18446744069414584211 18446744069414501925 5894513381761451898
    (by decide) (by decide) (by decide) (by decide) (by decide)

private example :
    (⟨1, 2, 3, 4⟩ : BabyBearExt4)⁻¹ = ⟨1587469345, 920666518, 1160282443, 647153706⟩ :=
  invFn_ext4_check ⟨1, 2, 3, 4⟩ ⟨1587469345, 920666518, 1160282443, 647153706⟩
    2013265845 2013265747 2012938661 1357973271
    (by decide) (by decide) (by decide) (by decide) (by decide)

private example :
    (⟨1, 2, 3, 4⟩ : KoalaBearExt4)⁻¹ = ⟨476435702, 408373459, 502227710, 126094261⟩ :=
  invFn_ext4_check ⟨1, 2, 3, 4⟩ ⟨476435702, 408373459, 502227710, 126094261⟩
    2130706413 2130706387 2130700485 877286492
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem invFn_ext8_check {p : ℕ} [Fact p.Prime] {W : ZMod p}
    [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W))]
    (a b : BinomialExt8 (ZMod p) W) (m mInv : BinomialExt4 (ZMod p) W) (n0 n1 d di : ZMod p)
    (hm : (⟨a.c0, a.c2, a.c4, a.c6⟩ : BinomialExt4 (ZMod p) W) * ⟨a.c0, a.c2, a.c4, a.c6⟩ -
      BinomialExt4.gen * ((⟨a.c1, a.c3, a.c5, a.c7⟩ : BinomialExt4 (ZMod p) W) *
        ⟨a.c1, a.c3, a.c5, a.c7⟩) = m)
    (hn0 : m.c0 * m.c0 + W * (m.c2 * m.c2) - 2 * W * (m.c1 * m.c3) = n0)
    (hn1 : 2 * (m.c0 * m.c2) - (m.c1 * m.c1 + W * (m.c3 * m.c3)) = n1)
    (hd : n0 * n0 - W * (n1 * n1) = d) (hdi : d * di = 1)
    (hmInv : (⟨m.c0, -m.c1, m.c2, -m.c3⟩ : BinomialExt4 (ZMod p) W) *
      ⟨n0 * di, 0, (-n1) * di, 0⟩ = mInv)
    (hb : (BinomialExt8.equivEvenOdd (ZMod p) W).symm
      ((⟨a.c0, a.c2, a.c4, a.c6⟩ : BinomialExt4 (ZMod p) W) * mInv,
       (-(⟨a.c1, a.c3, a.c5, a.c7⟩ : BinomialExt4 (ZMod p) W)) * mInv) = b) :
    a⁻¹ = b := by
  change BinomialExt8.invFn a = b
  dsimp only [BinomialExt8.invFn]
  rw [hm]
  dsimp only [BinomialExt4.invFn, BinomialExt4.towerNorm]
  rw [hn0, hn1, hd, inv_eq_of_mul_eq_one_right hdi, hmInv, hb]

private example :
    (⟨1, 2, 3, 4, 5, 6, 7, 8⟩ : KoalaBearExt8)⁻¹ =
      ⟨1309665986, 881121459, 1550895112, 1431595488,
       1485373253, 1371113772, 1101742987, 1508695011⟩ :=
  invFn_ext8_check ⟨1, 2, 3, 4, 5, 6, 7, 8⟩
    ⟨1309665986, 881121459, 1550895112, 1431595488,
     1485373253, 1371113772, 1101742987, 1508695011⟩
    ⟨2130706395, 2130706345, 2130706295, 2130706245⟩
    ⟨375796375, 1461204794, 1002351429, 942328703⟩
    2130665745 2130603145 1610877007 1479375285
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Cslib.Crypto.Protocols.FRI
