/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Computability.Machines.Turing.MultiTape.Native.GF256
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# UOV concrete binary fields and element encodings

UOV v3.0 uses
`F16 = F2[X] / (X ^ 4 + X + 1)` and
`F256 = F2[X] / (X ^ 8 + X ^ 4 + X ^ 3 + X + 1)`.  These are exactly the existing
`Cslib.BinaryField 4` and `Cslib.BinaryField 8`: their least-code irreducible moduli have binary
codes `19 = 0b10011` and `283 = 0b100011011`, respectively.

The source stores a field element as the coefficients of its polynomial-basis representative.
Thus bit zero is the constant coefficient and the most significant bit of a nibble or byte is the
coefficient of `X ^ 3` or `X ^ 7`.  The equivalences below are the existing power-basis
`Cslib.BinaryField.equivBits` followed by the little-endian numbering
`Cslib.BitString.equivFin`.  In particular, `f256EquivByte` is definitionally identical to the
shared executable byte layer's `Cslib.GF256.equivBinaryField`, and `f256_modulus` and
`val_f256EquivByte_root_pow_eight` reuse `Cslib.GF256.modulusBits` and `Cslib.GF256.pow` directly.
For `F16`, two elements are packed into one byte with the first element in the least-significant
nibble [UOV2026, Section 3.3, p. 19].

This module identifies only the concrete fields and individual-element/pair encodings.  It does
not define UOV keys, matrices, vector serialization, signing, retry behavior, assumptions, or
security games.

## Main definitions

* `Cslib.Crypto.UOV.F16`, `Cslib.Crypto.UOV.F256`: the two UOV implementation fields.
* `Cslib.Crypto.UOV.f16EquivNibble`: polynomial-basis encoding of `F16` by a nibble.
* `Cslib.Crypto.UOV.f256EquivByte`: polynomial-basis encoding of `F256` by a byte.
* `Cslib.Crypto.UOV.f16PairEquivByte`: low-nibble-first packing of two `F16` elements.

## Main results

* `Cslib.Crypto.UOV.f16_modulus`, `Cslib.Crypto.UOV.f256_modulus`: the existing binary fields use
  the exact UOV irreducible polynomials.
* `Cslib.Crypto.UOV.val_f16EquivNibble_mk_polyOfCode`,
  `Cslib.Crypto.UOV.val_f256EquivByte_mk_polyOfCode`: bounded polynomial codes round-trip through
  the source encodings.
* `Cslib.Crypto.UOV.val_f16EquivNibble_root_pow_four`,
  `Cslib.Crypto.UOV.val_f256EquivByte_root_pow_eight`: convention-sensitive evaluations of the
  two quotient relations.

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
  Documentation*, v3.0, Section 3.3, p. 19][UOV2026]
-/

public section

namespace Cslib.Crypto.UOV

open BitString Polynomial

/-- UOV's `F16`, using the library's explicit degree-four binary field. -/
abbrev F16 := BinaryField 4

/-- UOV's `F256`, using the library's explicit degree-eight binary field. -/
abbrev F256 := BinaryField 8

private theorem polyOfCode_step {n k : ℕ} (h : n = 2 * k) : polyOfCode n = X * polyOfCode k :=
  h ▸ polyOfCode_two_mul k

private theorem polyOfCode_step_odd {n k : ℕ} (h : n = 2 * k + 1) :
    polyOfCode n = 1 + X * polyOfCode k :=
  h ▸ polyOfCode_two_mul_add_one k

private theorem polyOfCode_nineteen : polyOfCode 19 = X ^ 4 + X + 1 := by
  rw [polyOfCode_step_odd (k := 9) rfl, polyOfCode_step_odd (k := 4) rfl,
    polyOfCode_step (k := 2) rfl, polyOfCode_two]
  ring

/-- The least-code degree-four irreducible binary polynomial has code `19 = 0b10011`. -/
theorem f16_modulus_code : leastIrreducible 4 = polyOfCode 19 := by
  rw [← polyOfCode_leastIrreducibleCode (B := 32) (by norm_num) (by norm_num),
    show leastIrreducibleCode 32 4 = 19 by decide]

/-- `BinaryField 4` uses UOV's modulus `X ^ 4 + X + 1`. -/
theorem f16_modulus : leastIrreducible 4 = X ^ 4 + X + 1 := by
  rw [f16_modulus_code, polyOfCode_nineteen]

/-- `BinaryField 8` uses UOV's modulus `X ^ 8 + X ^ 4 + X ^ 3 + X + 1`, matching
`Cslib.GF256.modulusBits`. -/
theorem f256_modulus : leastIrreducible 8 = X ^ 8 + X ^ 4 + X ^ 3 + X + 1 := by
  rw [← GF256.polyOfBits_modulusBits, GF256.modulusBits]
  simp only [polyOfBits_cons, polyOfBits_nil, bitEquiv_symm_true, bitEquiv_symm_false,
    map_one, map_zero, zero_add, mul_zero, add_zero]
  ring

/-- UOV's polynomial-basis encoding of an `F16` element as one nibble.  Coordinate zero is the
constant coefficient. -/
noncomputable def f16EquivNibble : F16 ≃ Fin 16 :=
  BinaryField.equivFin (w := 4) (by norm_num)

/-- UOV's polynomial-basis encoding of an `F256` element as one byte, matching
`Cslib.GF256.equivBinaryField`.  Coordinate zero is the constant coefficient. -/
@[expose] noncomputable def f256EquivByte : F256 ≃ Fin 256 :=
  BinaryField.equivFin (w := 8) (by norm_num)

/-- A bounded polynomial code is unchanged by UOV's `F16` nibble encoding. -/
theorem val_f16EquivNibble_mk_polyOfCode {c : ℕ} (hc : c < 16) :
    (f16EquivNibble (AdjoinRoot.mk (leastIrreducible 4) (polyOfCode c))).val = c := by
  simpa only [f16EquivNibble] using
    BinaryField.val_equivFin_mk_polyOfCode (w := 4) (c := c) (by norm_num) (by omega)

/-- Decoding a nibble gives the class of the binary polynomial with that code. -/
theorem f16EquivNibble_symm_apply (c : Fin 16) :
    f16EquivNibble.symm c = AdjoinRoot.mk (leastIrreducible 4) (polyOfCode c.val) := by
  simpa only [f16EquivNibble] using
    BinaryField.equivFin_symm_eq_mk_polyOfCode (w := 4) (by norm_num) c

/-- A bounded polynomial code is unchanged by UOV's `F256` byte encoding. -/
theorem val_f256EquivByte_mk_polyOfCode {c : ℕ} (hc : c < 256) :
    (f256EquivByte (AdjoinRoot.mk (leastIrreducible 8) (polyOfCode c))).val = c := by
  simpa only [f256EquivByte] using
    BinaryField.val_equivFin_mk_polyOfCode (w := 8) (c := c) (by norm_num) (by omega)

/-- Decoding a byte gives the class of the binary polynomial with that code. -/
theorem f256EquivByte_symm_apply (c : Fin 256) :
    f256EquivByte.symm c = AdjoinRoot.mk (leastIrreducible 8) (polyOfCode c.val) := by
  simpa only [f256EquivByte] using
    BinaryField.equivFin_symm_eq_mk_polyOfCode (w := 8) (by norm_num) c

/-- Pack two `F16` elements into one byte.  The first element is the low nibble and the second is
the high nibble, as in UOV v3.0, Section 3.3. -/
@[expose] noncomputable def f16PairEquivByte : F16 × F16 ≃ Fin 256 :=
  ((Equiv.prodCongr f16EquivNibble f16EquivNibble).trans (Equiv.prodComm _ _)).trans
    finProdFinEquiv

/-- Low-nibble-first packing has unsigned value `low + 16 * high`. -/
theorem val_f16PairEquivByte (low high : F16) :
    (f16PairEquivByte (low, high)).val =
      (f16EquivNibble low).val + 16 * (f16EquivNibble high).val :=
  rfl

/-- The polynomial-basis generator `X` has nibble value `2`, not the bit-reversed value `4`. -/
theorem val_f16EquivNibble_root :
    (f16EquivNibble (AdjoinRoot.root (leastIrreducible 4))).val = 2 := by
  have h := val_f16EquivNibble_mk_polyOfCode (c := 2) (by norm_num)
  simpa only [polyOfCode_two, AdjoinRoot.mk_X] using h

/-- The multiplicative identity has nibble value `1`. -/
theorem val_f16EquivNibble_one : (f16EquivNibble (1 : F16)).val = 1 := by
  simpa only [polyOfCode_one, map_one] using
    val_f16EquivNibble_mk_polyOfCode (c := 1) (by norm_num)

private theorem adjoinRoot_pow_eq_mk {w k : ℕ} {p : Polynomial (ZMod 2)}
    (h : X ^ k + p = leastIrreducible w) :
    AdjoinRoot.root (leastIrreducible w) ^ k = AdjoinRoot.mk (leastIrreducible w) p := by
  change (AdjoinRoot.mk (leastIrreducible w) X) ^ k = _
  rw [← map_pow, ← sub_eq_zero, CharTwo.sub_eq_add, ← map_add, h, AdjoinRoot.mk_self]

/-- In UOV's `F16`, the quotient relation is `X ^ 4 = X + 1`, encoded as `0x3`. -/
theorem val_f16EquivNibble_root_pow_four :
    (f16EquivNibble (AdjoinRoot.root (leastIrreducible 4) ^ 4)).val = 3 := by
  rw [adjoinRoot_pow_eq_mk (p := polyOfCode 3) (by rw [f16_modulus, polyOfCode_three]; ring),
    val_f16EquivNibble_mk_polyOfCode (by norm_num)]

/-- The polynomial-basis generator `X` has byte value `2`, not the bit-reversed value `64`. -/
theorem val_f256EquivByte_root :
    (f256EquivByte (AdjoinRoot.root (leastIrreducible 8))).val = 2 := by
  have h := val_f256EquivByte_mk_polyOfCode (c := 2) (by norm_num)
  simpa only [polyOfCode_two, AdjoinRoot.mk_X] using h

/-- In UOV's `F256`, the quotient relation is
`X ^ 8 = X ^ 4 + X ^ 3 + X + 1`, encoded as `0x1b` and verified via `Cslib.GF256.pow`. -/
theorem val_f256EquivByte_root_pow_eight :
    (f256EquivByte (AdjoinRoot.root (leastIrreducible 8) ^ 8)).val = 0x1b := by
  have hroot : GF256.field ⟨2, by norm_num⟩ = AdjoinRoot.root (leastIrreducible 8) := by
    change f256EquivByte.symm ⟨2, by norm_num⟩ = _
    rw [f256EquivByte_symm_apply, polyOfCode_two, AdjoinRoot.mk_X]
  have hpow : GF256.pow (⟨2, by norm_num⟩, 8) = ⟨0x1b, by norm_num⟩ := by decide
  have hfield := GF256.field_pow (⟨2, by norm_num⟩, 8)
  rw [hpow, hroot] at hfield
  have heq : f256EquivByte (AdjoinRoot.root (leastIrreducible 8) ^ 8) = ⟨0x1b, by norm_num⟩ := by
    rw [← hfield]
    exact f256EquivByte.apply_symm_apply _
  exact congrArg Fin.val heq

end Cslib.Crypto.UOV
