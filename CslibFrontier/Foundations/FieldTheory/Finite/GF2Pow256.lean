/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate
import Mathlib.Tactic.Ring

/-!
# Explicit Modulus and Fast Reduction for `BinaryField 256` (`X^256 + X^10 + X^5 + X^2 + 1`)

Identifies the canonical degree-256 binary field `Cslib.BinaryField 256` with the standard
FAEST-256s quotient `𝔽₂[X] / (X^256 + X^10 + X^5 + X^2 + 1)` (`0x425`):

1. Proves `irreducible_gf256Poly` via `Cslib.irreducible_polyOfCode_of_rabin_pow2` using
   kernel-checked `Cslib.powModCode` Frobenius evaluations and a `Cslib.mulCode` Bézout witness.
2. Certifies that every degree-256 binary polynomial with smaller code (`< 2^256 + 0x425`) is
   reducible (even codes are divisible by `X`; each of the 530 odd codes has an explicit factor of
   degree `≤ 65`), proving `leastIrreducible 256 = gf256Poly`.
3. Equips `Cslib.BinaryField 256` with loop-free two-pass bitwise reduction `reduceGf256Code` on
   codes below `2^512` and the exact `BinaryField.equivFin` coordinate multiplication law
   (`reduceGf256Code ∘ clmul`, complementing `Cslib.BinaryField.val_equivFin_add`).

## Main definitions

* `Cslib.GF2Pow256.gf256ModCode`, `Cslib.GF2Pow256.gf256Poly`: defining binary polynomial code
  `2^256 + 0x425` and monic degree-256 polynomial `X^256 + X^10 + X^5 + X^2 + 1` over `ZMod 2`.
* `Cslib.GF2Pow256.reduceGf256Code`: two-pass bitwise reduction modulo
  `X^256 + X^10 + X^5 + X^2 + 1` sending any code `< 2^512` to its canonical representative
  `< 2^256`.

## Main results

* `Cslib.GF2Pow256.irreducible_gf256Poly`: Rabin irreducibility proof for `gf256Poly` over
  `ZMod 2`.
* `Cslib.GF2Pow256.leastIrreducible_256`, `Cslib.GF2Pow256.leastIrreducible_256_eq`:
  `Cslib.leastIrreducible 256 = gf256Poly = X^256 + X^10 + X^5 + X^2 + 1`.
* `Cslib.GF2Pow256.reduceGf256Code_lt`, `Cslib.GF2Pow256.mk_polyOfCode_reduceGf256Code`: range and
  correctness of two-pass bitwise reduction modulo `gf256Poly`.
* `Cslib.GF2Pow256.val_equivFin_mul_256`: carryless-multiply + bitwise-reduction multiplication
  on `BinaryField 256` coordinates.

## References

* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b], MIT/LCS/TR-213
  (Jan. 1979 preprint), §1, Lemma 1, eqs. (2)-(3), printed p. 7 / PDF p. 11.
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST], §3.2, pp. 14-15
  (`P_256(alpha) = alpha^256 + alpha^10 + alpha^5 + alpha^2 + 1`).
* `CslibFrontier.Foundations.FieldTheory.Finite.BinaryField`
* `CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate`
-/

public section

namespace Cslib.GF2Pow256

open BitString Polynomial Cslib

/-! ### Defining polynomial `X^256 + X^10 + X^5 + X^2 + 1` -/

/-- Binary polynomial code `2^256 + 0x425` for `X^256 + X^10 + X^5 + X^2 + 1`. -/
@[expose] def gf256ModCode : ℕ := 2 ^ 256 + 0x425

/-- Defining polynomial `X^256 + X^10 + X^5 + X^2 + 1` over `ZMod 2`. -/
@[expose] noncomputable def gf256Poly : (ZMod 2)[X] :=
  polyOfCode gf256ModCode

/-- Explicit monomial expansion `gf256Poly = X^256 + X^10 + X^5 + X^2 + 1`. -/
theorem gf256Poly_eq :
    gf256Poly =
      Polynomial.X ^ 256 + Polynomial.X ^ 10 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 := by
  have h10 : polyOfCode 0x425 =
      Polynomial.X ^ 10 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 := by
    rw [show (0x425 : ℕ) = 2 ^ 10 + (2 ^ 5 + (2 ^ 2 + 1)) by decide,
      polyOfCode_two_pow_add (by decide), polyOfCode_two_pow_add (by decide),
      polyOfCode_two_pow_add (by decide), polyOfCode_one]
    ring
  rw [gf256Poly, gf256ModCode, polyOfCode_two_pow_add (by decide), h10]
  ring

/-- `gf256Poly` is nonzero. -/
theorem gf256Poly_ne_zero : gf256Poly ≠ 0 :=
  (polyOfCode_ne_zero_and_natDegree (by decide : gf256ModCode ≠ 0)).1

/-- `gf256Poly` is monic over `ZMod 2`. -/
theorem monic_gf256Poly : gf256Poly.Monic :=
  monic_of_ne_zero gf256Poly_ne_zero

/-- `gf256Poly` has degree `256`. -/
theorem natDegree_gf256Poly : gf256Poly.natDegree = 256 := by
  rw [gf256Poly_eq]
  compute_degree!

/-! ### Two-pass bitwise reduction modulo `gf256Poly` -/

/-- Two-pass bitwise reduction modulo `X^256 + X^10 + X^5 + X^2 + 1`, sending any code `< 2^512`
to its canonical representative `< 2^256`. -/
@[expose] def reduceGf256Code (c : ℕ) : ℕ :=
  pentanomialReduce 256 2 5 10 c

/-- `reduceGf256Code` preserves polynomial classes modulo `gf256Poly`. -/
theorem mk_polyOfCode_reduceGf256Code (c : ℕ) :
    AdjoinRoot.mk gf256Poly (polyOfCode (reduceGf256Code c)) =
      AdjoinRoot.mk gf256Poly (polyOfCode c) :=
  mk_polyOfCode_pentanomialReduce gf256Poly_eq c

/-- Any polynomial code below `2^512` reduces to a code below `2^256`. -/
theorem reduceGf256Code_lt (c : ℕ) (hc : c < 2 ^ 512) : reduceGf256Code c < 2 ^ 256 :=
  pentanomialReduce_lt (by decide) (by decide) (by decide)
    (by rwa [show 2 * 256 = 512 by decide])

/-! ### Kernel-checked Rabin irreducibility and minimality -/

private def rabinR128Code : ℕ :=
  0x2220d78c13d87c2ffc1c5bd25e53444bc74da1980d2519c9d41f22f67f2f9863

private def rabinUCode : ℕ :=
  0x8b1a0274495b90d616ae2bae812272df459c3cc8ef82bd5b03e5bedd3afde48

private def rabinVCode : ℕ :=
  0x41d07da235f08b92d026035887191e2fd91148129c622b9bd3caaa61ed5af509

private theorem rabin_frob_128_code : powModCode 2 (2 ^ 128) gf256ModCode = rabinR128Code := by
  decide +kernel

private theorem rabin_frob_256_code : powModCode rabinR128Code (2 ^ 128) gf256ModCode = 2 := by
  decide +kernel

private theorem rabin_bezout_code :
    mulCode rabinUCode gf256ModCode ^^^ mulCode rabinVCode (rabinR128Code ^^^ 2) = 1 := by
  decide +kernel

/-- **Rabin irreducibility theorem for `GF(2^256)` (`0x425`)**: `X^256 + X^10 + X^5 + X^2 + 1` is
irreducible over `𝔽₂ = ZMod 2`. -/
theorem irreducible_gf256Poly : Irreducible gf256Poly :=
  irreducible_polyOfCode_of_rabin_pow2 (e := 8) (by decide) natDegree_gf256Poly
    rabin_frob_128_code rabin_frob_256_code rabin_bezout_code

private def oddLowFactors : List ℕ :=
  [3, 0x17e93, 7, 3, 47, 3, 3, 59, 19, 3, 3, 7, 3, 11, 13, 3, 7, 3, 3, 1153, 3, 0x8ee04baa829,
   9803, 3, 3, 7, 1531, 3, 0x356d, 3, 3, 0xf9f05d4c9b5, 13, 3, 3, 37, 3, 91, 7, 3, 3, 55, 11, 3,
   73, 3, 3, 7, 3, 115, 117, 3, 7, 3, 3, 11, 97, 3, 3, 103, 3, 7, 109, 3, 3053, 3, 3, 7, 3, 13,
   137, 3, 3, 1347, 7, 3, 31, 3, 3, 0x5513, 3, 7, 13, 3, 0x7aa2edd, 3, 3, 19, 7, 3, 3, 25, 3,
   191, 11, 3, 3, 0x7c73d4d, 19, 3, 11, 3, 3, 7, 213, 3, 3, 13, 3, 31, 7, 3, 25, 3, 3, 0x4053, 3,
   7, 1107, 3, 3, 11, 241, 3, 7, 3, 3, 3487, 7, 3, 3, 19, 3, 0x1e8aaa09, 0x18ebd825, 3, 3, 7, 25,
   3, 11, 3, 3, 13, 3, 11, 7, 3, 41, 3, 3, 47, 13, 3, 3, 7, 3, 59, 61, 3, 3, 13, 757, 3, 7, 3, 3,
   333, 911, 3, 3, 11, 3, 7, 351, 3, 355, 3, 3, 357, 3, 361, 7, 3, 3, 369, 375, 3, 379, 3, 3, 7,
   3, 7, 11, 3, 13, 3, 3, 397, 7, 3, 3, 0x16875, 3, 0xb401, 415, 3, 59, 3, 3, 7, 3, 425, 0xaff7,
   3, 3, 61, 7, 3, 19, 3, 3, 11, 451, 3, 3, 0xc44b, 3, 7, 47, 3, 3, 19, 13, 3, 7, 3, 3, 41, 3,
   0xd8d9, 487, 3, 0x1691b, 3, 3, 7, 11, 3, 3, 501, 3, 13, 7, 3, 1199, 3, 3, 25, 3, 0x340cf1fb,
   7, 3, 3, 3413, 2927, 3, 13, 3, 3, 7, 3, 3971, 11, 3, 7, 3, 3, 213, 0x30b5, 3, 3, 13, 3, 7, 19,
   3, 3, 193, 7, 3, 1915, 3, 3, 31, 11, 3, 3, 7, 3, 799, 37, 3, 7, 3, 3, 59, 3, 11, 1969, 3, 3,
   7, 203, 3, 0x7c23da7c1, 3, 3, 2955, 3, 11, 0x54db5, 3, 31, 3, 3, 7, 1961, 3, 3, 61, 3, 55, 7,
   3, 13, 3, 3, 47, 3, 7, 5641, 3, 3, 0xa499, 0x6bae141, 3, 7, 3, 3, 229, 247, 3, 3, 7, 3, 31,
   11, 3, 3, 13, 7, 3, 5827, 3, 3, 0x469d4c977106b, 3, 7, 0x1e7a5, 3, 19, 3, 3,
   0x24012684923b2c451, 7, 3, 3, 11, 3, 3367, 13, 3, 3, 1473, 31, 3, 7, 3, 3, 0x272dae21, 2891,
   3, 3, 3427, 3, 7, 11, 3, 8955, 3, 3, 11, 3, 19, 7, 3, 3, 2293, 13, 3, 191, 3, 3, 7, 7, 3, 3,
   13, 3, 539, 55, 3, 3, 7, 171, 3, 1917, 3, 3, 25, 3, 47, 7, 3, 11, 3, 3, 2011, 167, 3, 3, 7, 3,
   0x7a98062e7, 3583, 3, 11, 3, 3, 2879, 3, 7, 13, 3, 3, 0x355473c7564a8a273, 19, 3, 7, 3, 3,
   0x19e57, 3, 13, 25, 3, 143, 3, 3, 7, 0x568d3a4d1dd7d, 3, 3, 6079, 3, 11, 7, 3, 3, 7, 5913, 3,
   59, 3, 3, 11, 7, 3, 3, 157, 3, 0x6d79e1b, 0xc929, 3, 37, 3, 3, 7, 3, 41, 1989, 3, 3, 25, 7, 3,
   0x45e83, 3, 3, 13, 1311, 3, 3, 7, 3, 0x8497, 0x2d0d, 3, 3, 11, 7, 3, 0x1a5495e6930bfcc0d, 3,
   3, 0xbc0c1c5a07, 3, 7]

private theorem oddLowFactors_ok :
    oddLowFactors.length = 530 ∧ checkOddFactors 256 66 1 oddLowFactors = true := by
  decide +kernel

/-- `Cslib.leastIrreducible 256` is `gf256Poly` (`X^256 + X^10 + X^5 + X^2 + 1`): every
degree-256 binary polynomial with a smaller code is reducible. -/
theorem leastIrreducible_256 : leastIrreducible 256 = gf256Poly :=
  leastIrreducible_eq_of_oddFactors (n := 256) (maxDeg := 66) (low := 0x425)
    (by decide) (by decide) irreducible_gf256Poly
    (by rw [oddLowFactors_ok.1]) oddLowFactors_ok.2

/-- Explicit monomial formula for `Cslib.leastIrreducible 256`. -/
theorem leastIrreducible_256_eq :
    leastIrreducible 256 =
      Polynomial.X ^ 256 + Polynomial.X ^ 10 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 :=
  leastIrreducible_256.trans gf256Poly_eq

/-! ### Fast coordinate arithmetic on `Cslib.BinaryField 256` -/

/-- Multiplication in `BinaryField 256` corresponds to carryless multiplication `clmul` followed
by two-pass bitwise reduction `reduceGf256Code` on `BinaryField.equivFin` coordinates. -/
theorem val_equivFin_mul_256 (x y : BinaryField 256) :
    (BinaryField.equivFin (by decide) (x * y)).val =
      reduceGf256Code
        (clmul (BinaryField.equivFin (by decide) x).val
          (BinaryField.equivFin (by decide) y).val) :=
  BinaryField.val_equivFin_mul_of_reduce (by decide) reduceGf256Code
    (fun c hc => reduceGf256Code_lt c (by rwa [show 2 * 256 = 512 by decide] at hc))
    (fun c _ => by
      rw [leastIrreducible_256]
      exact mk_polyOfCode_reduceGf256Code c) x y

-- Concrete reduction witnesses verifying `X^256 ≡ X^10 + X^5 + X^2 + 1` and two-pass boundary
-- wraparound (pass 1 leaves bits in `[256, 265]`, reaching bit `265` at `1 <<< 511`).
private example : reduceGf256Code (1 <<< 256) = 0x425 := by decide
private example :
    pentanomialReduceStep 256 2 5 10 (1 <<< 510) ≥ 1 <<< 256 ∧
      reduceGf256Code (1 <<< 510) < 1 <<< 256 := by
  decide
private example :
    pentanomialReduceStep 256 2 5 10 (1 <<< 511) ≥ 1 <<< 265 ∧
      reduceGf256Code (1 <<< 511) < 1 <<< 256 := by
  decide

end Cslib.GF2Pow256
