/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Foundations.Data.Code.BinaryCyclic
import CslibFrontier.Foundations.Data.Code.CyclicBurst
import CslibFrontier.Foundations.Data.Code.SystematicCyclic
import Mathlib.Data.List.GetD

/-!
# Cyclic redundancy checks

A cyclic redundancy check of width `w` is the final state of a `w`-bit shift register with
exclusive-or feedback. It is given by the low coefficients of a binary generator of degree `w`, a
starting state and a mask added to the final state. Bits are listed in transmission order, and the
first one has the highest degree. The check field follows the message, most significant bit first.

The register is `Cslib.Code.SystematicCyclic.step` over `ZMod 2` on a packed bit vector. With zero
starting state and mask, a message followed by its check value is the systematic cyclic encoding,
listed from the highest coefficient down. `Cslib.Code.BinaryCyclic.encode` gives that encoding for
fixed-width messages.

Several standards, among them the CRC-32 of zlib, transmit each octet least significant bit first
and print the check value reversed. That changes how octets are listed as bits, not the register,
so it is left to the caller.

The starting state and the mask make the set of accepted frames an affine translate, for each
length, of the multiples of the generator. The difference of two accepted frames of equal length
is therefore still a multiple, which is all that error detection uses.

Blahut treats cyclic codes, possibly shortened, checked by a zero remainder. The starting state
and the mask are a generalization made here. His general statement covers bursts of length less
than `n - k`, including cyclically wrapping ones, and his example with `n - k = 32` covers length
at most 32. The bound here is length at most `w = n - k`, for bursts that do not wrap.

## Main definitions

* `Cslib.Code.CRC`: the parameters of a check.
* `Cslib.Code.CRC.checksum`: the check value computed by the register.
* `Cslib.Code.CRC.frame`: the message followed by a check field.

## Main results

* `Cslib.Code.CRC.checksum_eq_iff_dvd`: a received check field is correct exactly when the
  generator divides the polynomial of the frame plus an offset depending only on its length.
* `Cslib.Code.CRC.eq_of_burst`: a frame that passes the check and differs from a transmitted frame
  of the same length only within `w` consecutive bits carries the transmitted message. So every
  burst of at most `w` bits is detected, including one that crosses into the check field.

## References

* [R. E. Blahut, *Algebraic Codes for Data Transmission*][Blahut2003], §5.11, pp. 127–128.
-/

public section

namespace Cslib.Code

open Polynomial BitString BerlekampMasseyBCHForney

/-- Parameters of a cyclic redundancy check of width `w`. -/
structure CRC (w : ℕ) where
  /-- Coefficients of the generator below its leading term `X ^ w`. -/
  poly : BitVec w
  /-- State of the register before the first message bit. -/
  init : BitVec w
  /-- Mask added to the final state. -/
  xorOut : BitVec w

namespace CRC

variable {w : ℕ} (c : CRC w)

/-- The generator, with its leading term restored. -/
@[expose] noncomputable def generator : (ZMod 2)[X] := X ^ w + polyOfCode c.poly.toNat

/-- Shift the register up by one bit. Add the low coefficients of the generator if the bit
shifted out differs from the incoming bit. -/
@[expose] def step (state : BitVec w) (b : Bool) : BitVec w :=
  (state <<< 1) ^^^ (if b ^^ state.msb then c.poly else 0)

/-- The check value of a message. -/
@[expose] def checksum (m : List Bool) : BitVec w := m.foldl c.step c.init ^^^ c.xorOut

/-- A message followed by a check field, both in transmission order. -/
@[expose] def frame (m : List Bool) (r : BitVec w) : List Bool :=
  m ++ List.ofFn fun i : Fin w => r.getMsbD i

theorem monic_generator : c.generator.Monic :=
  monic_X_pow_add (degree_polyOfCode_lt c.poly.isLt)

theorem degree_generator : c.generator.degree = w := by
  rw [generator, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_polyOfCode_lt c.poly.isLt

/-- Register bits as coefficients in increasing degree. -/
private def coeffs (v : BitVec w) : Fin w → ZMod 2 := toZModSpace _ (equivBitVec.symm v)

private theorem coeffs_apply (v : BitVec w) (i : Fin w) :
    coeffs v i = bitEquiv.symm (v.getLsbD i) := rfl

private theorem coeff_generator (i : Fin w) : c.generator.coeff i = coeffs c.poly i := by
  rw [generator, coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add, coeff_polyOfCode,
    BitVec.testBit_toNat, coeffs_apply]

/-- In characteristic two the register is the one of the systematic cyclic encoder. -/
private theorem coeffs_step (state : BitVec w) (b : Bool) :
    coeffs (c.step state b) =
      SystematicCyclic.step (coeffs c.poly) (coeffs state) (bitEquiv.symm b) := by
  funext i
  simp only [coeffs_apply, step, SystematicCyclic.step, CharTwo.sub_eq_add, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, decide_eq_true i.isLt, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  apply bitEquiv.injective
  simp only [RingEquiv.apply_symm_apply, map_add, map_mul, Bool.add_eq_xor, Bool.mul_eq_and]
  by_cases h : 0 < i.val
  · simp only [dite_eq_left h, show ¬ i.val < 1 by omega, decide_false, Bool.not_false,
      Bool.true_and, RingEquiv.apply_symm_apply]
    split <;> simp_all
  · simp only [dite_eq_right h, show i.val < 1 by omega, decide_true, Bool.not_true,
      Bool.false_and, map_zero, Bool.zero_eq_false]
    split <;> simp_all

private theorem coeffs_foldl (state : BitVec w) (m : List Bool) :
    coeffs (m.foldl c.step state) =
      (m.map bitEquiv.symm).foldl (SystematicCyclic.step (coeffs c.poly)) (coeffs state) := by
  induction m generalizing state with
  | nil => rfl
  | cons b m ih => rw [List.foldl_cons, ih, coeffs_step, List.map_cons, List.foldl_cons]

/-- The check value is the remainder of the shifted message, corrected for the starting state
and the mask. -/
private theorem polyOfCode_checksum (m : List Bool) :
    polyOfCode (c.checksum m).toNat =
      (polyOfCode c.init.toNat * X ^ m.length + polyOfBits m.reverse * X ^ w) %ₘ c.generator +
        polyOfCode c.xorOut.toNat := by
  have h := SystematicCyclic.foldl_step_eq_modByMonic c.monic_generator c.degree_generator
    (coeffs c.init) (m.map bitEquiv.symm)
  simp only [coeff_generator, ← coeffs_foldl] at h
  rw [checksum, BitVec.toNat_xor, polyOfCode_xor, ← BinaryCyclic.wordToPolyF_bits,
    ← BinaryCyclic.wordToPolyF_bits c.init]
  simpa only [coeffs, CharTwo.sub_eq_add, List.length_map, ← List.map_reverse, polyOfBits]
    using congrArg (· + polyOfCode c.xorOut.toNat) h

private theorem polyOfBits_frame (m : List Bool) (r : BitVec w) :
    polyOfBits (frame m r).reverse = polyOfCode r.toNat + polyOfBits m.reverse * X ^ w := by
  have hr : polyOfBits (List.ofFn fun i : Fin w => r.getMsbD i).reverse = polyOfCode r.toNat := by
    ext i
    rw [coeff_polyOfBits, coeff_polyOfCode, BitVec.testBit_toNat]
    by_cases hi : i < w
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse, List.getElem_ofFn]
      simp only [List.length_ofFn, BitVec.getMsbD]
      rw [decide_eq_true (by omega), Bool.true_and, show w - 1 - (w - 1 - i) = i by omega]
    · rw [List.getD_eq_default _ _ (by simpa using hi), BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [frame, List.reverse_append, polyOfBits_append, hr, List.length_reverse, List.length_ofFn,
    mul_comm]

/-- A check field is correct exactly when the generator divides the polynomial of the frame plus
the contributions of the starting state and the mask. When both are zero, the register accepts
exactly the frames that pass the zero remainder test of [Blahut2003], §5.11, p. 128. -/
theorem checksum_eq_iff_dvd (m : List Bool) (r : BitVec w) :
    c.checksum m = r ↔ c.generator ∣ polyOfBits (frame m r).reverse +
      (polyOfCode c.init.toNat * X ^ m.length + polyOfCode c.xorOut.toNat) := by
  have low (v : BitVec w) : polyOfCode v.toNat %ₘ c.generator = polyOfCode v.toNat :=
    (modByMonic_eq_self_iff c.monic_generator).mpr
      ((degree_polyOfCode_lt v.isLt).trans_eq c.degree_generator.symm)
  rw [← BitVec.toNat_inj, ← polyOfCode_injective.eq_iff, polyOfCode_checksum,
    ← CharTwo.add_eq_zero, ← modByMonic_eq_zero_iff_dvd c.monic_generator, polyOfBits_frame]
  simp only [add_modByMonic, low]
  exact Eq.congr_left (by ring)

/-- Burst detection. A transmitted frame and a received frame of the same length differ only
within `w` consecutive positions, which may include check bits. If the received check field is
correct for the received message, then the message is unchanged. The generator must have a
nonzero constant term.

[Blahut2003], §5.11, p. 128, states this for cyclic codes, without a starting state or mask. The
general sentence there is for length less than `n - k` and includes bursts that wrap around, which
are not covered here. The example there with `n - k = 32` has length at most 32, as here. -/
theorem eq_of_burst (h0 : c.poly.getLsbD 0 = true) {m m' : List Bool} {r : BitVec w} {s : ℕ}
    (hlen : m'.length = m.length)
    (hburst : ∀ i, i ∉ Set.Ico s (s + w) →
      (frame m' r)[i]? = (frame m (c.checksum m))[i]?)
    (hr : c.checksum m' = r) : m' = m := by
  have hw : 0 < w := by
    by_contra hw
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at h0
    contradiction
  have hcop : IsCoprime c.generator X := by
    rw [isCoprime_comm, irreducible_X.coprime_iff_not_dvd, X_dvd_iff,
      c.coeff_generator ⟨0, hw⟩, coeffs_apply, h0, bitEquiv_symm_true]
    exact one_ne_zero
  have hdvd := dvd_sub ((c.checksum_eq_iff_dvd m' r).mp hr) ((c.checksum_eq_iff_dvd m _).mp rfl)
  rw [hlen, add_sub_add_right_eq_sub] at hdvd
  have hl (n : List Bool) (v : BitVec w) : (frame n v).length = n.length + w := by simp [frame]
  by_contra hne
  refine not_dvd_of_burst (s := m.length - s) (t := w) hcop (fun he => hne ?_) (fun i hi => ?_)
    (natDegree_eq_of_degree_eq_some c.degree_generator).ge hdvd
  · have := ofCoeffList_injective_of_length_eq (by simp [hl, hlen]) (sub_eq_zero.mp he)
    have := List.reverse_injective (List.map_injective_iff.mpr bitEquiv.symm.injective this)
    exact (List.append_inj this hlen).1
  · rw [coeff_sub, sub_eq_zero, coeff_polyOfBits, coeff_polyOfBits, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    by_cases hi' : i < m.length + w
    · rw [List.getElem?_reverse (by rw [hl]; omega), List.getElem?_reverse (by rw [hl]; omega),
        hl, hl, hlen, hburst _ (by simp only [Set.mem_Ico] at hi ⊢; omega)]
    · rw [List.getElem?_eq_none (by simp [hl]; omega), List.getElem?_eq_none (by simp [hl]; omega)]

end CRC

end Cslib.Code
