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
# Explicit Modulus and Fast Reduction for `BinaryField 64` (`X^64 + X^4 + X^3 + X + 1`)

Identifies the canonical degree-64 binary field `Cslib.BinaryField 64` with the standard subfield
quotient `𝔽₂[X] / (X^64 + X^4 + X^3 + X + 1)` (`0x1b`):

1. Proves `irreducible_gf64Poly` via `Cslib.irreducible_polyOfCode_of_rabin_pow2` using
   kernel-checked `Cslib.powModCode` Frobenius evaluations and a `Cslib.mulCode` Bézout witness.
2. Certifies that every degree-64 binary polynomial with smaller code (`< 2^64 + 0x1b`) is
   reducible (even codes are divisible by `X`; each of the 13 odd codes has a factor of degree
   `≤ 9`), proving `leastIrreducible 64 = gf64Poly`.
3. Equips `Cslib.BinaryField 64` with loop-free two-pass bitwise reduction `reduceGf64Code` on
   codes below `2^128` and the exact `BinaryField.equivFin` coordinate multiplication law
   (`reduceGf64Code ∘ clmul`, complementing `Cslib.BinaryField.val_equivFin_add`).

## Main definitions

* `Cslib.GF2Pow64.gf64ModCode`, `Cslib.GF2Pow64.gf64Poly`: defining binary polynomial code
  `2^64 + 0x1b` and monic degree-64 polynomial `X^64 + X^4 + X^3 + X + 1` over `ZMod 2`.
* `Cslib.GF2Pow64.reduceGf64Code`: two-pass bitwise reduction modulo `X^64 + X^4 + X^3 + X + 1`
  sending any code `< 2^128` to its canonical representative `< 2^64`.

## Main results

* `Cslib.GF2Pow64.irreducible_gf64Poly`: Rabin irreducibility proof for `gf64Poly` over `ZMod 2`.
* `Cslib.GF2Pow64.leastIrreducible_64`, `Cslib.GF2Pow64.leastIrreducible_64_eq`:
  `Cslib.leastIrreducible 64 = gf64Poly = X^64 + X^4 + X^3 + X + 1`.
* `Cslib.GF2Pow64.reduceGf64Code_lt`, `Cslib.GF2Pow64.mk_polyOfCode_reduceGf64Code`: range and
  correctness of two-pass bitwise reduction modulo `gf64Poly`.
* `Cslib.GF2Pow64.val_equivFin_mul_64`: carryless-multiply + bitwise-reduction multiplication
  on `BinaryField 64` coordinates.

## References

* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b], MIT/LCS/TR-213
  (Jan. 1979 preprint), §1, Lemma 1, eqs. (2)-(3), printed p. 7 / PDF p. 11.
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* `CslibFrontier.Foundations.FieldTheory.Finite.BinaryField`
* `CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate`
-/

public section

namespace Cslib.GF2Pow64

open BitString Polynomial Cslib

/-! ### Defining polynomial `X^64 + X^4 + X^3 + X + 1` -/

/-- Binary polynomial code `2^64 + 0x1b` for `X^64 + X^4 + X^3 + X + 1`. -/
@[expose] def gf64ModCode : ℕ := 2 ^ 64 + 0x1b

/-- Defining polynomial `X^64 + X^4 + X^3 + X + 1` over `ZMod 2`. -/
@[expose] noncomputable def gf64Poly : (ZMod 2)[X] :=
  polyOfCode gf64ModCode

/-- Explicit monomial expansion `gf64Poly = X^64 + X^4 + X^3 + X + 1`. -/
theorem gf64Poly_eq :
    gf64Poly = Polynomial.X ^ 64 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 := by
  rw [gf64Poly, gf64ModCode, polyOfCode_two_pow_add (by decide),
    show (0x1b : ℕ) = 2 * (2 * (2 * (2 * 1 + 1)) + 1) + 1 by decide,
    polyOfCode_two_mul_add_one, polyOfCode_two_mul_add_one, polyOfCode_two_mul,
    polyOfCode_two_mul_add_one, polyOfCode_one]
  ring

/-- `gf64Poly` is nonzero. -/
theorem gf64Poly_ne_zero : gf64Poly ≠ 0 :=
  (polyOfCode_ne_zero_and_natDegree (by decide : gf64ModCode ≠ 0)).1

/-- `gf64Poly` is monic over `ZMod 2`. -/
theorem monic_gf64Poly : gf64Poly.Monic :=
  monic_of_ne_zero gf64Poly_ne_zero

/-- `gf64Poly` has degree `64`. -/
theorem natDegree_gf64Poly : gf64Poly.natDegree = 64 := by
  rw [gf64Poly, natDegree_polyOfCode (by decide : gf64ModCode ≠ 0)]
  exact (Nat.log_eq_iff (by decide)).mpr ⟨by decide, by decide⟩

/-! ### Two-pass bitwise reduction modulo `gf64Poly` -/

/-- Two-pass bitwise reduction modulo `X^64 + X^4 + X^3 + X + 1`, sending any code `< 2^128` to
its canonical representative `< 2^64`. -/
@[expose] def reduceGf64Code (c : ℕ) : ℕ :=
  pentanomialReduce 64 1 3 4 c

/-- `reduceGf64Code` preserves polynomial classes modulo `gf64Poly`. -/
theorem mk_polyOfCode_reduceGf64Code (c : ℕ) :
    AdjoinRoot.mk gf64Poly (polyOfCode (reduceGf64Code c)) =
      AdjoinRoot.mk gf64Poly (polyOfCode c) :=
  mk_polyOfCode_pentanomialReduce
    (by rw [gf64Poly_eq, pow_one] :
      gf64Poly = Polynomial.X ^ 64 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 1 + 1) c

/-- Any polynomial code below `2^128` reduces to a code below `2^64`. -/
theorem reduceGf64Code_lt (c : ℕ) (hc : c < 2 ^ 128) : reduceGf64Code c < 2 ^ 64 :=
  pentanomialReduce_lt (by decide) (by decide) (by decide) hc

/-! ### Kernel-checked Rabin irreducibility and minimality -/

private def rabinR032Code : ℕ := 0x5c62236777028505
private def rabinUCode : ℕ := 0x12014269067698ac
private def rabinVCode : ℕ := 0x53cad161bf5a89c7

private theorem rabin_frob_32_code : powModCode 2 (2 ^ 32) gf64ModCode = rabinR032Code := by
  decide +kernel

private theorem rabin_frob_64_code : powModCode rabinR032Code (2 ^ 32) gf64ModCode = 2 := by
  decide +kernel

private theorem rabin_bezout_code :
    mulCode rabinUCode gf64ModCode ^^^ mulCode rabinVCode (rabinR032Code ^^^ 2) = 1 := by
  decide +kernel

/-- **Rabin irreducibility theorem for `GF(2^64)` (`0x1b`)**: `X^64 + X^4 + X^3 + X + 1` is
irreducible over `𝔽₂ = ZMod 2`. -/
theorem irreducible_gf64Poly : Irreducible gf64Poly :=
  irreducible_polyOfCode_of_rabin_pow2 (e := 6) (by decide) natDegree_gf64Poly
    rabin_frob_32_code rabin_frob_64_code rabin_bezout_code

private def oddLowFactors : List ℕ :=
  [3, 19, 7, 3, 11, 3, 3, 13, 361, 3, 3, 7, 3]

private theorem oddLowFactors_ok :
    oddLowFactors.length = 13 ∧ checkOddFactors 64 10 1 oddLowFactors = true := by
  decide +kernel

/-- `Cslib.leastIrreducible 64` is `gf64Poly` (`X^64 + X^4 + X^3 + X + 1`): every degree-64
binary polynomial with a smaller code is reducible. -/
theorem leastIrreducible_64 : leastIrreducible 64 = gf64Poly :=
  leastIrreducible_eq_of_oddFactors (n := 64) (maxDeg := 10) (low := 0x1b)
    (by decide) (by decide) irreducible_gf64Poly
    (by rw [oddLowFactors_ok.1]) oddLowFactors_ok.2

/-- Explicit monomial formula for `Cslib.leastIrreducible 64`. -/
theorem leastIrreducible_64_eq :
    leastIrreducible 64 =
      Polynomial.X ^ 64 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :=
  leastIrreducible_64.trans gf64Poly_eq

/-! ### Fast coordinate arithmetic on `Cslib.BinaryField 64` -/

/-- Multiplication in `BinaryField 64` corresponds to carryless multiplication `clmul` followed
by two-pass bitwise reduction `reduceGf64Code` on `BinaryField.equivFin` coordinates. -/
theorem val_equivFin_mul_64 (x y : BinaryField 64) :
    (BinaryField.equivFin (by decide) (x * y)).val =
      reduceGf64Code
        (clmul (BinaryField.equivFin (by decide) x).val
          (BinaryField.equivFin (by decide) y).val) :=
  BinaryField.val_equivFin_mul_of_reduce (by decide) reduceGf64Code reduceGf64Code_lt
    (fun c _ => by rw [leastIrreducible_64]; exact mk_polyOfCode_reduceGf64Code c) x y

-- Concrete reduction witnesses verifying `X^64 ≡ X^4 + X^3 + X + 1` and two-pass boundary
-- wraparound (pass 1 leaves bits in `[64, 67]`, reaching bit `67` at `1 <<< 127`).
private example : reduceGf64Code (1 <<< 64) = 0x1b := by decide
private example :
    pentanomialReduceStep 64 1 3 4 (1 <<< 126) ≥ 2 ^ 64 ∧
      reduceGf64Code (1 <<< 126) < 2 ^ 64 := by
  decide
private example :
    pentanomialReduceStep 64 1 3 4 (1 <<< 127) ≥ 2 ^ 67 ∧
      reduceGf64Code (1 <<< 127) < 2 ^ 64 := by
  decide

end Cslib.GF2Pow64
