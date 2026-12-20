/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.RMRS.Codec

/-!
# Concatenated RMRS Error-Correction Radius and Minimum Distance

This module proves the exact hard-decision error-correction theorems and minimum-distance product
lower bound for the concatenated HQC RMRS codec
(`CslibFrontier.Crypto.Primitives.HQC.RMRS.Codec`).

## Mathematical structure

1. **Outer recovery (`outerDecode_encode_of_hammingDist_le`)**: combining
   `HQCReedSolomonInstance.bmForneyDecode_encode` with `SystematicCyclic.encode_systematic`
   recovers the exact outer byte vector `m` whenever at most `p.capacity` (`t₁`) outer bytes
   suffer errors.
2. **Block-threshold concatenated decoding (`rmrsDecode_add_eq_of_badBlocks_le`)**: an inner block
   `i` decodes to the wrong byte only when `32 * μ ≤ weight (blockSlice p e i)` (the contrapositive
   of `Code.drmDecode_add_eq_of_two_mul_weight_lt`). Therefore whenever at most `t₁` inner blocks
   reach weight `≥ 32 * μ`, `rmrsDecode p (rmrsEncode p m + e) = m`.
3. **Guaranteed binary weight radius (`rmrsDecode_add_eq_of_weight_le`)**: by double counting over
   failing blocks, every binary error vector `e` of total Hamming weight at most
   `guaranteedRadius p = (32 * μ) * (t₁ + 1) - 1` (`1535` for HQC-1, `2719` for HQC-3, `4799` for
   HQC-5) triggers at most `t₁` failing inner blocks, so `rmrsDecode p (rmrsEncode p m + e) = m`.
4. **Concatenated minimum distance (`le_minDist_range_rmrsEncode`)**: combining
   `HQCReedSolomonInstance.minDist_range`, `Code.sixtyFour_mul_le_hammingDist_drmEncode`, and
   `Code.le_minDist_image_concat` yields minimum distance at least `(2 t₁ + 1) * (64 μ)`
   (`5952`, `10560`, `18880`).

## Main results

* `Cslib.Crypto.HQC.RMRS.outerDecode_encode_of_hammingDist_le`: outer Reed--Solomon recovery.
* `Cslib.Crypto.HQC.RMRS.rmrsDecode_add_eq_of_badBlocks_le`: block-count concatenated decoding.
* `Cslib.Crypto.HQC.RMRS.rmrsDecode_add_eq_of_weight_le`: exact guaranteed binary weight radius.
* `Cslib.Crypto.HQC.RMRS.rmrsDecode_leftInverse`: noiseless left-inverse property.
* `Cslib.Crypto.HQC.RMRS.le_minDist_range_rmrsEncode`: concatenated minimum distance lower bound.

## References

* [HQC specification, version 5.1][HQC2026], §3.5.2–§3.5.3.
* [G. D. Forney, *Concatenated Codes*][Forney1966].
-/

public section

namespace Cslib.Crypto.HQC.RMRS

open BitString Code Finset

/-! ### Outer and concatenated decoding correctness -/

/-- Outer Berlekamp--Massey--Forney decoding followed by systematic extraction recovers every
message byte vector within Hamming distance `p.capacity` (`t₁`) of its Reed--Solomon codeword. -/
theorem outerDecode_encode_of_hammingDist_le (p : HQCReedSolomonInstance)
    (m : Fin p.messageLength → BinaryField 8)
    (rx : Fin (outerBlockLen p) → BinaryField 8)
    (h : hammingDist rx (p.encode m) ≤ p.capacity) :
    outerDecode p rx = m := by
  funext i
  unfold outerDecode
  rw [p.bmForneyDecode_encode m rx h]
  exact SystematicCyclic.encode_systematic _ m le_rfl i

private theorem innerDecodeBlocks_add_eq_of_weight_lt (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (i : Fin (outerBlockLen p)) (hi : weight (blockSlice p e i) < innerThreshold p) :
    innerDecodeBlocks p (rmrsEncode p m + e) i = p.encode (messageBitsEquiv p m) i := by
  unfold innerDecodeBlocks
  rw [blockSlice_add, blockSlice_rmrsEncode]
  have htwo : 2 * weight (blockSlice p e i) < 64 * multiplicity p := by
    unfold innerThreshold at hi
    omega
  rw [drmDecode_add_eq_of_two_mul_weight_lt (outerRMCodeword p m i) (blockSlice p e i) htwo]
  exact byteFieldEquivRMMessage.symm_apply_apply _

private theorem innerThreshold_le_weight_of_innerDecode_ne (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (i : Fin (outerBlockLen p))
    (hne : innerDecodeBlocks p (rmrsEncode p m + e) i ≠ p.encode (messageBitsEquiv p m) i) :
    innerThreshold p ≤ weight (blockSlice p e i) := by
  by_contra hlt
  exact hne (innerDecodeBlocks_add_eq_of_weight_lt p m e i (Nat.lt_of_not_ge hlt))

/-- **Block-level concatenated decoding theorem**: whenever at most `p.capacity` (`t₁`) inner
duplicated Reed--Muller blocks have error weight `≥ innerThreshold p`, hard-decision concatenated
RMRS decoding recovers the exact message `m`. -/
theorem rmrsDecode_add_eq_of_badBlocks_le (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (hbad : (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
        innerThreshold p ≤ weight (blockSlice p e i)).card ≤ p.capacity) :
    rmrsDecode p (rmrsEncode p m + e) = m := by
  have hdist : hammingDist (innerDecodeBlocks p (rmrsEncode p m + e))
      (p.encode (messageBitsEquiv p m)) ≤ p.capacity := by
    refine le_trans (Finset.card_le_card ?_) hbad
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, innerThreshold_le_weight_of_innerDecode_ne p m e i hi.2⟩
  unfold rmrsDecode
  rw [outerDecode_encode_of_hammingDist_le p (messageBitsEquiv p m) _ hdist]
  exact (messageBitsEquiv p).symm_apply_apply m

private theorem innerThreshold_mul_badBlocks_le_weight (p : HQCReedSolomonInstance)
    (e : BitString (codewordBits p)) :
    innerThreshold p * (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
        innerThreshold p ≤ weight (blockSlice p e i)).card ≤ weight e := by
  let bad := Finset.univ.filter fun i : Fin (outerBlockLen p) =>
    innerThreshold p ≤ weight (blockSlice p e i)
  calc
    innerThreshold p * bad.card = ∑ _i ∈ bad, innerThreshold p := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ bad, weight (blockSlice p e i) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin (outerBlockLen p), weight (blockSlice p e i) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = weight e := (weight_eq_sum_blockSlice p e).symm

/-- **Exact guaranteed concatenated RMRS error-correction radius**: every binary error vector `e`
of Hamming weight at most `guaranteedRadius p = (32 * μ) * (t₁ + 1) - 1` (`1535` for HQC-1,
`2719` for HQC-3, `4799` for HQC-5) decodes losslessly back to `m`. -/
theorem rmrsDecode_add_eq_of_weight_le (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (he : weight e ≤ guaranteedRadius p) :
    rmrsDecode p (rmrsEncode p m + e) = m := by
  apply rmrsDecode_add_eq_of_badBlocks_le p m e
  have hcount := innerThreshold_mul_badBlocks_le_weight p e
  have hlt : innerThreshold p * (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
      innerThreshold p ≤ weight (blockSlice p e i)).card <
      innerThreshold p * (p.capacity + 1) := by
    have hrad := guaranteedRadius_add_one p
    omega
  have hcard_lt : (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
      innerThreshold p ≤ weight (blockSlice p e i)).card < p.capacity + 1 :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Noiseless left-inverse property of concatenated RMRS encoding and decoding. -/
theorem rmrsDecode_leftInverse (p : HQCReedSolomonInstance) :
    Function.LeftInverse (rmrsDecode p) (rmrsEncode p) := fun m => by
  have h0 : weight (0 : BitString (codewordBits p)) ≤ guaranteedRadius p := by
    simp only [weight_eq_hammingNorm, hammingNorm_zero, Nat.zero_le]
  simpa only [add_zero] using rmrsDecode_add_eq_of_weight_le p m 0 h0

/-- **Concatenated minimum distance lower bound** [Forney1966]: combining
`HQCReedSolomonInstance.minDist_range`, `Code.sixtyFour_mul_le_hammingDist_drmEncode`, and
`Code.le_minDist_image_concat`, the binary RMRS code has minimum distance at least
`(2 t₁ + 1) * (64 μ)` (`5952` for HQC-1, `10560` for HQC-3, `18880` for HQC-5). -/
theorem le_minDist_range_rmrsEncode (p : HQCReedSolomonInstance) :
    ((concatenatedMinDistBound p : ℕ) : ℕ∞) ≤ minDist (Set.range (rmrsEncode p)) := by
  have houter : ((2 * p.capacity + 1 : ℕ) : ℕ∞) ≤ minDist (Set.range (outerRMCodeword p)) := by
    refine Code.le_minDist_iff.mpr ?_
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
    have hne_rs : p.encode (messageBitsEquiv p m₁) ≠ p.encode (messageBitsEquiv p m₂) := fun h =>
      hne (funext fun i => congrArg byteFieldEquivRMMessage (congrFun h i))
    have hmd := Code.minDist_le_hammingDist
      (Set.mem_range_self (messageBitsEquiv p m₁))
      (Set.mem_range_self (messageBitsEquiv p m₂)) hne_rs
    rw [p.minDist_range] at hmd
    have hdist : hammingDist (outerRMCodeword p m₁) (outerRMCodeword p m₂) =
        hammingDist (p.encode (messageBitsEquiv p m₁)) (p.encode (messageBitsEquiv p m₂)) := by
      simp only [hammingDist, outerRMCodeword]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        EmbeddingLike.apply_eq_iff_eq]
    simpa only [hdist] using hmd
  have hconcat := Code.le_minDist_image_concat houter
    (fun a b hab => Code.sixtyFour_mul_le_hammingDist_drmEncode (multiplicity p) hab)
  refine Code.le_minDist_iff.mpr ?_
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
  have hne_c : Code.concat (drmEncode (multiplicity p)) (outerRMCodeword p m₁) ≠
      Code.concat (drmEncode (multiplicity p)) (outerRMCodeword p m₂) := fun h =>
    hne (funext fun idx => congrFun h ((codewordIndexEquiv p).symm idx))
  have hle := Code.le_minDist_iff.mp hconcat
    _ ⟨outerRMCodeword p m₁, Set.mem_range_self m₁, rfl⟩
    _ ⟨outerRMCodeword p m₂, Set.mem_range_self m₂, rfl⟩ hne_c
  have hdist : hammingDist (rmrsEncode p m₁) (rmrsEncode p m₂) =
      hammingDist (Code.concat (drmEncode (multiplicity p)) (outerRMCodeword p m₁))
        (Code.concat (drmEncode (multiplicity p)) (outerRMCodeword p m₂)) := by
    rw [hammingDist_eq_sum_blockSlice, Code.hammingDist_concat]
    simp only [blockSlice_rmrsEncode]
  simpa only [concatenatedMinDistBound, hdist] using hle

end Cslib.Crypto.HQC.RMRS
