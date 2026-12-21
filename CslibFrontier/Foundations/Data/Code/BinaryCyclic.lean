/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Systematic binary polynomial codes on bit vectors

Bit zero is the constant coefficient. A nonzero binary polynomial encoded by `p` has degree
`p.log2`. The low bits of a systematic codeword hold the remainder of the shifted message
modulo this polynomial. This convention does not reverse the bits.

The remainder map is additive for XOR. Its kernel is precisely the words divisible by the
generator, so every encoded word lies in the code of multiples of the generator
(`Cslib.Code.BinaryCyclic.encode_mem`), and two words have the same remainder iff their XOR is an
encoded word (`Cslib.Code.BinaryCyclic.syndrome_eq_iff_encode_extract`). That code is
`cyclicCodeOfGen`, defined by divisibility alone. It is cyclic when the generator divides
`X ^ n - 1`, the setting of MacWilliams and Sloane, but the statements here do not need that, and
for other generators it need not be cyclic.

The fixed-width shift-and-XOR algorithm `shiftXorRem` holds the whole dividend in a register and
performs the detached-coefficient long division of MacWilliams and Sloane, Ch. 7, §8: each quotient
bit of `1` adds the generator, shifted, into the dividend. It computes this remainder whenever the
register is at least as wide as the word (`Cslib.Code.BinaryCyclic.shiftXorRem_eq_syndrome`). It is
not the serial feedback circuit of their Figs. 7.6–7.9, which takes one coefficient per clock in a
register of `p.log2` delay elements; both compute the same remainder.

## Main definitions

* `Cslib.Code.BinaryCyclic.syndrome`: the remainder modulo the generator, in `p.log2` bits.
* `Cslib.Code.BinaryCyclic.encode`: the message in the high bits, the remainder of the shifted
  message in the low bits; `Cslib.Code.BinaryCyclic.systematic`: the high bits of an encoding are
  the message.
* `Cslib.Code.BinaryCyclic.shiftXorRem`: fixed-width shift-and-XOR long division.

## Main results

* `Cslib.Code.BinaryCyclic.encode_mem`: every encoded word is a multiple of the generator.
* `Cslib.Code.BinaryCyclic.syndrome_eq_iff_encode_extract`: equal remainders give an explicit
  message for the XOR of the two words.
* `Cslib.Code.BinaryCyclic.shiftXorRem_eq_syndrome`: the register computes the remainder.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], third printing 1981, Ch. 7, §8, pp. 209–212: the binary Encoder #1
  and the long division on pp. 209–210, and the extension to other cyclic codes on p. 212. Over a
  general field divisibility needs the negative of the remainder, which follows from the division
  algorithm; in characteristic two it is the remainder.
-/

public section

namespace Cslib.Code.BinaryCyclic

open Polynomial BitString BerlekampMasseyBCHForney

variable {n k p : ℕ}

/-- Reading low bits first gives the same polynomial as the natural number representation. -/
private theorem wordToPolyF_bits (v : BitVec n) :
    wordToPolyF (toZModSpace _ (equivBitVec.symm v)) = polyOfCode v.toNat := by
  ext i
  rw [wordToPolyF_coeff, coeff_polyOfCode]
  split
  · rfl
  · next h =>
    change 0 = bitEquiv.symm (v.getLsbD i)
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h), bitEquiv_symm_false]

variable (hp : p ≠ 0)

/-- Binary polynomial remainder in exactly as many bits as the degree of the modulus. -/
@[expose] def syndrome (hp : p ≠ 0) (v : BitVec n) : BitVec p.log2 :=
  BitVec.ofFin ⟨modCode v.toNat p, modCode_lt hp _⟩

/-- Append the remainder to the high message bits. -/
@[expose] def encode (hp : p ≠ 0) (m : BitVec k) : BitVec (k + p.log2) :=
  m ++ syndrome hp (m ++ 0#p.log2)

/-- Reading the high bits recovers the message. -/
theorem systematic (m : BitVec k) : (encode hp m).extractLsb' p.log2 k = m :=
  BitVec.extractLsb'_append_eq_left

/-- The systematic bits distinguish messages for every nonzero generator. -/
theorem encode_injective : Function.Injective (encode (k := k) hp) :=
  Function.LeftInverse.injective (g := BitVec.extractLsb' p.log2 k) (systematic hp)

/-- The syndrome is additive for bitwise XOR. -/
private theorem syndrome_xor (a b : BitVec n) :
    syndrome hp (a ^^^ b) = syndrome hp a ^^^ syndrome hp b := by
  apply BitVec.eq_of_toNat_eq
  apply polyOfCode_injective
  simp only [syndrome, BitVec.toNat_xor, BitVec.toNat_ofFin, polyOfCode_xor,
    polyOfCode_modCode hp, add_modByMonic]

/-- The systematic encoding is additive for bitwise XOR. -/
theorem encode_xor (a b : BitVec k) : encode hp (a ^^^ b) = encode hp a ^^^ encode hp b := by
  have shifted : (a ^^^ b) ++ 0#p.log2 = (a ++ 0#p.log2) ^^^ (b ++ 0#p.log2) := by
    rw [BitVec.xor_append, BitVec.xor_self]
  unfold encode
  rw [shifted, syndrome_xor, BitVec.xor_append]

/-- A word supported below the generator degree is its own remainder. -/
theorem syndrome_low (k : ℕ) (r : BitVec p.log2) : syndrome hp (0#k ++ r) = r := by
  apply BitVec.eq_of_toNat_eq
  change modCode (0#k ++ r).toNat p = r.toNat
  rw [BitVec.toNat_append, BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]
  exact modCode_of_lt r.isLt

/-- A received word's syndrome is the discrepancy between its expected and actual parity. -/
private theorem syndrome_append (m : BitVec k) (r : BitVec p.log2) :
    syndrome hp (m ++ r) = syndrome hp (m ++ 0#p.log2) ^^^ r := by
  have split : m ++ r = (m ++ 0#p.log2) ^^^ (0#k ++ r) := by
    rw [BitVec.xor_append, BitVec.xor_zero, BitVec.zero_xor]
  rw [split, syndrome_xor, syndrome_low]

/-- Encoded words have zero syndrome. -/
private theorem syndrome_encode (m : BitVec k) : syndrome hp (encode hp m) = 0#p.log2 := by
  rw [encode, syndrome_append, BitVec.xor_self]

/-- A word has zero syndrome exactly when its coefficient vector belongs to the code. -/
private theorem syndrome_eq_zero_iff (v : BitVec n) :
    syndrome hp v = 0 ↔ toZModSpace _ (equivBitVec.symm v) ∈ cyclicCodeOfGen n (polyOfCode p) := by
  rw [mem_cyclicCodeOfGen_iff, wordToPolyF_bits, ← modByMonic_eq_zero_iff_dvd
    (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1), ← polyOfCode_modCode hp,
    ← polyOfCode_zero, polyOfCode_injective.eq_iff]
  exact BitVec.toNat_eq

/-- The coefficient vector of every systematic encoding is divisible by the generator. -/
theorem encode_mem (m : BitVec k) :
    toZModSpace _ (equivBitVec.symm (encode hp m)) ∈
      cyclicCodeOfGen (k + p.log2) (polyOfCode p) :=
  (syndrome_eq_zero_iff hp _).mp (syndrome_encode hp m)

/-- Re-encoding the high bits and adding the padded syndrome reconstructs any word. -/
private theorem syndrome_decomposition (v : BitVec (k + p.log2)) :
    (0#k ++ syndrome hp v) ^^^ encode hp (v.extractLsb' p.log2 k) = v := by
  suffices ∀ (m : BitVec k) (r : BitVec p.log2),
      (0#k ++ syndrome hp (m ++ r)) ^^^ encode hp m = m ++ r by
    simpa only [BitVec.extractLsb'_append_extractLsb'] using
      this (v.extractLsb' p.log2 k) (v.extractLsb' 0 p.log2)
  intro m r
  rw [syndrome_append, encode, BitVec.xor_append, BitVec.zero_xor, xor_xor_cancel_comm]

/-- Two words have equal syndromes exactly when re-encoding the high bits of their XOR
reproduces that XOR. In particular, taking the second word to be a proposed error gives
a compatible message without searching the code. -/
theorem syndrome_eq_iff_encode_extract (x y : BitVec (k + p.log2)) :
    syndrome hp x = syndrome hp y ↔
      encode hp ((x ^^^ y).extractLsb' p.log2 k) = x ^^^ y := by
  rw [← BitVec.xor_eq_zero_iff, ← syndrome_xor]
  constructor
  · intro h
    simpa only [h, BitVec.zero_append_zero, BitVec.zero_xor] using
      syndrome_decomposition (k := k) hp (x ^^^ y)
  · intro h
    exact h ▸ syndrome_encode hp _

/-! ## Fixed-width polynomial long division -/

/-- Process `k` potential quotient bits, highest first. At position `i` the leading
coefficient of `p` is aligned with bit `p.log2 + i` of the current dividend.
The scan uses a fixed number of positions, including zero bits. -/
def shiftXorRem (p : ℕ) : ℕ → BitVec n → BitVec n
  | 0, v => v
  | i + 1, v =>
    shiftXorRem p i (if v.getLsbD (p.log2 + i) then v ^^^ (BitVec.ofNat n p <<< i) else v)

private theorem shiftXorRem_aux (v : BitVec n) (hw : p.log2 + k ≤ n)
    (hv : v.toNat < 2 ^ (p.log2 + k)) :
    shiftXorRem p k v = (syndrome hp v).setWidth n := by
  induction k generalizing v with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    rw [shiftXorRem, BitVec.toNat_setWidth_of_le hw]
    exact (modCode_of_lt hv).symm
  | succ i ih =>
    have hw' : p.log2 + i < n := hw
    have small : p <<< i < 2 ^ (p.log2 + (i + 1)) := by
      rw [show p.log2 + (i + 1) = p.log2 + 1 + i by omega]
      exact Nat.shiftLeft_lt Nat.lt_log2_self
    have mask : (BitVec.ofNat n p <<< i).toNat = p <<< i := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_two_pow_shiftLeft_mod_two_pow,
        Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right two_pos hw))]
    rw [shiftXorRem, ← BitVec.testBit_toNat]
    by_cases hlo : v.toNat < 2 ^ (p.log2 + i)
    · simpa [Nat.testBit_lt_two_pow hlo] using ih v hw'.le hlo
    · have hv0 : v.toNat ≠ 0 := by have := Nat.two_pow_pos (p.log2 + i); omega
      have hlog : v.toNat.log2 = p.log2 + i := (Nat.log2_eq_iff hv0).2 ⟨by omega, hv⟩
      simp only [← hlog, Nat.testBit_log2 hv0, ↓reduceIte]
      have zero : syndrome hp (BitVec.ofNat n p <<< i) = 0#p.log2 := by
        apply (syndrome_eq_zero_iff hp _).mpr
        rw [mem_cyclicCodeOfGen_iff, wordToPolyF_bits, mask, polyOfCode_shiftLeft]
        exact dvd_mul_left _ _
      rw [ih _ hw'.le, syndrome_xor, zero, BitVec.xor_zero]
      rw [BitVec.toNat_xor, mask]
      have h := xor_shiftLeft_lt hp (a := v.toNat)
        ((Nat.pow_le_pow_right two_pos (Nat.le_add_right _ i)).trans (not_lt.mp hlo))
      rwa [hlog, Nat.add_sub_cancel_left] at h

/-- Long division in a register wide enough for the dividend computes the syndrome,
zero-extended back to the register width. -/
theorem shiftXorRem_eq_syndrome (v : BitVec (k + p.log2)) (hw : k + p.log2 ≤ n) :
    shiftXorRem p k (v.setWidth n) = (syndrome hp v).setWidth n := by
  have h := BitVec.toNat_setWidth_of_le (b := v) hw
  rw [shiftXorRem_aux hp _ (by omega) (by rw [h, Nat.add_comm p.log2 k]; exact v.isLt)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  exact congrArg (fun a => modCode a p) h

-- Dividing X⁴ + X² + X + 1 by X³ + X + 1 cancels the leading term and skips bit 3.
private example : shiftXorRem 0b1011 2 0b10111#5 = 1#5 := by decide

end Cslib.Code.BinaryCyclic
