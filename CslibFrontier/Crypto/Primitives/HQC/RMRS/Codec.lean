/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.ReedSolomonGenerator
public import CslibFrontier.Foundations.Data.Code.DuplicatedReedMuller

/-!
# Concatenated RMRS Codec for HQC

This module composes the HQC outer shortened systematic Reed--Solomon code
(`CslibFrontier.Crypto.Primitives.HQC.ReedSolomonGenerator`) with the inner duplicated first-order
Reed--Muller code `RM(1, 7)` (`CslibFrontier.Foundations.Data.Code.DuplicatedReedMuller`) into the
concatenated RMRS encoder `rmrsEncode` and hard-decision concatenated decoder `rmrsDecode` for the
three parameter sets `HQC-1` (`hqc1`), `HQC-3` (`hqc3`), and `HQC-5` (`hqc5`) of [HQC2026].

Each outer byte in `BinaryField 8` is mapped canonically through `BinaryField.equivBits` and
`Code.rmMessageByteEquiv` to an `RMMessage` (`byteFieldEquivRMMessage`), matching the
least-significant-bit-first byte layout of [HQC2026], §2.1 and §3.5.3. Outer message bits are
grouped into `k₁` bytes (`16, 24, 32` bytes = `128, 192, 256` bits), systematically
Reed--Solomon encoded into `n₁ = k₁ + 2 t₁` bytes (`46, 56, 90` bytes), and each outer byte is
inner-encoded by `drmEncode μ` with multiplicity `μ ∈ {3, 5, 5}` (`384, 640, 640` bits per block),
producing binary codewords of lengths `17664`, `35840`, and `57600` bits.

Decoding unpacks each inner block of `128 * μ` bits, applies the deterministic Walsh--Hadamard
nearest-codeword decoder `drmDecode` blockwise to obtain an `n₁`-byte word over `BinaryField 8`,
runs the Berlekamp--Massey--Forney decoder `bmForneyDecode` up to `t₁` byte errors, and reads back
the systematic message bytes above the `2 t₁` parity positions.

## Main definitions

* `Cslib.Crypto.HQC.RMRS.multiplicity`, `outerBlockLen`, `innerBlockBits`, `messageBits`,
  `codewordBits`, `truncationLen`, `ringLen`, `innerThreshold`, `guaranteedRadius`,
  `concatenatedMinDistBound`: concatenated RMRS code dimensions and decoding thresholds for
  `HQCReedSolomonInstance`.
* `Cslib.Crypto.HQC.RMRS.byteFieldEquivRMMessage`: canonical byte-layout equivalence
  `BinaryField 8 ≃ Code.RMMessage`.
* `Cslib.Crypto.HQC.RMRS.messageBitsEquiv`: equivalence between flat message bits
  `BitString (messageBits p)` and byte vectors `Fin p.messageLength → BinaryField 8`.
* `Cslib.Crypto.HQC.RMRS.codewordIndexEquiv`: equivalence between block-indexed concatenated
  coordinates `Fin (outerBlockLen p) × (Fin (multiplicity p) × Code.RMPoint)` and flat codeword
  coordinates `Fin (codewordBits p)`.
* `Cslib.Crypto.HQC.RMRS.blockSlice`: extract the `i`-th duplicated Reed--Muller block of a flat
  binary word.
* `Cslib.Crypto.HQC.RMRS.outerDecode`: Berlekamp--Massey--Forney decoding followed by systematic
  message extraction.
* `Cslib.Crypto.HQC.RMRS.rmrsEncode`, `Cslib.Crypto.HQC.RMRS.rmrsDecode`: concatenated RMRS
  encoder and decoder on flat binary words.

## Main results

* `Cslib.Crypto.HQC.RMRS.blockSlice_rmrsEncode`: the `i`-th inner block of `rmrsEncode p m` is
  the duplicated Reed--Muller encoding of the `i`-th outer Reed--Solomon byte.
* `Cslib.Crypto.HQC.RMRS.weight_eq_sum_blockSlice`: the Hamming weight of a flat binary word is
  the sum of the Hamming weights of its `n₁` inner blocks.

## References

* [HQC specification, version 5.1][HQC2026], §2.1, §3.5.2–§3.5.3, Tables 2 and 6.
* [G. D. Forney, *Concatenated Codes*][Forney1966].
-/

public section

namespace Cslib.Crypto.HQC.RMRS

open BitString Code Code.BerlekampMasseyBCHForney Finset

/-! ### Concatenated RMRS parameter dimensions -/

/-- Duplication multiplicity `μ` of the inner `RM(1, 7)` code (`3` for HQC-1, `5` for HQC-3 and
HQC-5; [HQC2026], §3.5.3). -/
@[expose] def multiplicity : HQCReedSolomonInstance → ℕ
  | .hqc1 => 3
  | .hqc3 => 5
  | .hqc5 => 5

/-- Outer shortened Reed--Solomon block length `n₁ = k₁ + 2 t₁` in bytes (`46, 56, 90`). -/
abbrev outerBlockLen (p : HQCReedSolomonInstance) : ℕ :=
  p.messageLength + 2 * p.capacity

/-- Inner duplicated `RM(1, 7)` block length `n₂ = μ * 128` in bits (`384, 640, 640`). -/
abbrev innerBlockBits (p : HQCReedSolomonInstance) : ℕ :=
  multiplicity p * 2 ^ 7

/-- Message length in bits `k = k₁ * 8` (`128, 192, 256`). -/
abbrev messageBits (p : HQCReedSolomonInstance) : ℕ :=
  p.messageLength * 8

/-- Concatenated RMRS codeword length in bits `n₁ * n₂` (`17664, 35840, 57600`). -/
abbrev codewordBits (p : HQCReedSolomonInstance) : ℕ :=
  outerBlockLen p * innerBlockBits p

/-- Number of trailing coordinates truncated from the HQC quasi-cyclic ring word (`5, 11, 37`). -/
@[expose] def truncationLen : HQCReedSolomonInstance → ℕ
  | .hqc1 => 5
  | .hqc3 => 11
  | .hqc5 => 37

/-- Ambient quasi-cyclic ring length `n = n₁ * n₂ + ℓ` (`17669, 35851, 57637`). -/
@[expose] def ringLen (p : HQCReedSolomonInstance) : ℕ :=
  codewordBits p + truncationLen p

/-- Minimum inner-block error weight required to defeat unique `drmDecode` decoding:
`32 * μ` (`96` for HQC-1, `160` for HQC-3 and HQC-5). Every inner error of weight strictly below
`innerThreshold p` is corrected losslessly by `drmDecode`. -/
@[expose] def innerThreshold (p : HQCReedSolomonInstance) : ℕ :=
  32 * multiplicity p

/-- Exact guaranteed total binary error-correction radius of hard-decision concatenated RMRS
decoding: `(32 * μ) * (t₁ + 1) - 1` (`1535` for HQC-1, `2719` for HQC-3, `4799` for HQC-5).
Any binary error vector of weight at most `guaranteedRadius p` corrupts at most `t₁` inner blocks
to weight `≥ 32 * μ`. -/
@[expose] def guaranteedRadius (p : HQCReedSolomonInstance) : ℕ :=
  innerThreshold p * (p.capacity + 1) - 1

/-- Minimum distance product lower bound `(2 * t₁ + 1) * (64 * μ)` (`5952, 10560, 18880`). -/
@[expose] def concatenatedMinDistBound (p : HQCReedSolomonInstance) : ℕ :=
  (2 * p.capacity + 1) * (64 * multiplicity p)

/-- Exact threshold-product form of `guaranteedRadius p + 1`. -/
theorem guaranteedRadius_add_one (p : HQCReedSolomonInstance) :
    guaranteedRadius p + 1 = innerThreshold p * (p.capacity + 1) := by
  cases p <;> decide

/-- Every HQC parameter set has `truncationLen p < ringLen p`. -/
theorem truncationLen_lt_ringLen (p : HQCReedSolomonInstance) :
    truncationLen p < ringLen p := by
  cases p <;> decide

/-! ### Canonical byte, message, and codeword index equivalences -/

/-- Canonical equivalence between the HQC byte field `BinaryField 8` and `Code.RMMessage`,
matching the least-significant-bit-first polynomial-basis byte layout of [HQC2026], §2.1 and
§3.5.3. -/
@[expose] noncomputable def byteFieldEquivRMMessage : BinaryField 8 ≃ Code.RMMessage :=
  (BinaryField.equivBits (w := 8) (by decide)).toEquiv.trans Code.rmMessageByteEquiv.symm

/-- Canonical equivalence between flat message bit strings `BitString (messageBits p)` and
outer Reed--Solomon message byte vectors `Fin p.messageLength → BinaryField 8`. -/
@[expose] noncomputable def messageBitsEquiv (p : HQCReedSolomonInstance) :
    BitString (messageBits p) ≃ (Fin p.messageLength → BinaryField 8) where
  toFun m i := (BinaryField.equivBits (w := 8) (by decide)).symm fun b =>
    m (finProdFinEquiv (i, b))
  invFun v idx :=
    let pair := finProdFinEquiv.symm idx
    BinaryField.equivBits (w := 8) (by decide) (v pair.1) pair.2
  left_inv m := by
    funext idx
    simp only [AddEquiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := by
    funext i
    apply (BinaryField.equivBits (w := 8) (by decide)).injective
    funext b
    simp only [AddEquiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Canonical coordinate equivalence between block-indexed duplicated Reed--Muller coordinates
`Fin (outerBlockLen p) × (Fin (multiplicity p) × Code.RMPoint)` and flat codeword coordinates
`Fin (codewordBits p)`. -/
@[expose] def codewordIndexEquiv (p : HQCReedSolomonInstance) :
    Fin (outerBlockLen p) × (Fin (multiplicity p) × Code.RMPoint) ≃ Fin (codewordBits p) :=
  (Equiv.prodCongrRight fun _ =>
    (Equiv.prodCongrRight fun _ => BitString.equivFin 7).trans finProdFinEquiv).trans
      finProdFinEquiv

/-- Extract the `i`-th duplicated Reed--Muller block (`128 * μ` bits) from a flat binary word of
length `codewordBits p`. -/
@[expose] def blockSlice (p : HQCReedSolomonInstance) (w : BitString (codewordBits p))
    (i : Fin (outerBlockLen p)) : DRMWord (multiplicity p) :=
  fun x => w (codewordIndexEquiv p (i, x))

@[simp, scoped grind =]
theorem blockSlice_apply (p : HQCReedSolomonInstance) (w : BitString (codewordBits p))
    (i : Fin (outerBlockLen p)) (x : Fin (multiplicity p) × Code.RMPoint) :
    blockSlice p w i x = w (codewordIndexEquiv p (i, x)) := rfl

@[simp, scoped grind =]
theorem blockSlice_add (p : HQCReedSolomonInstance) (w₁ w₂ : BitString (codewordBits p))
    (i : Fin (outerBlockLen p)) :
    blockSlice p (w₁ + w₂) i = blockSlice p w₁ i + blockSlice p w₂ i := rfl

@[simp, scoped grind =]
theorem blockSlice_zero (p : HQCReedSolomonInstance) (i : Fin (outerBlockLen p)) :
    blockSlice p 0 i = 0 := rfl

/-- The Hamming weight of a flat RMRS word equals the sum of the Hamming weights of its `n₁` inner
duplicated Reed--Muller blocks. -/
theorem weight_eq_sum_blockSlice (p : HQCReedSolomonInstance) (w : BitString (codewordBits p)) :
    weight w = ∑ i : Fin (outerBlockLen p), weight (blockSlice p w i) := by
  have hsum : ∀ {ι : Type} [Fintype ι] (f : ι → Bool),
      weight f = ∑ x : ι, if f x = true then 1 else 0 := fun f => by
    simp only [weight, Finset.card_filter]
  rw [hsum w]
  calc
    (∑ idx : Fin (codewordBits p), if w idx = true then 1 else 0) =
        ∑ q : Fin (outerBlockLen p) × (Fin (multiplicity p) × Code.RMPoint),
          if w (codewordIndexEquiv p q) = true then 1 else 0 :=
      (Equiv.sum_comp (codewordIndexEquiv p) fun idx => if w idx = true then 1 else 0).symm
    _ = ∑ i : Fin (outerBlockLen p),
          ∑ x : Fin (multiplicity p) × Code.RMPoint,
            if blockSlice p w i x = true then 1 else 0 :=
      Fintype.sum_prod_type _
    _ = ∑ i : Fin (outerBlockLen p), weight (blockSlice p w i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (hsum (blockSlice p w i)).symm

/-- Hamming distance between two flat RMRS words equals the Hamming distance between their
unflattened block views. -/
theorem hammingDist_eq_sum_blockSlice (p : HQCReedSolomonInstance)
    (w₁ w₂ : BitString (codewordBits p)) :
    hammingDist w₁ w₂ =
      ∑ i : Fin (outerBlockLen p), hammingDist (blockSlice p w₁ i) (blockSlice p w₂ i) := by
  rw [hammingDist_eq_weight_add, weight_eq_sum_blockSlice]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockSlice_add, ← hammingDist_eq_weight_add]

/-! ### Concatenated RMRS encoder and hard-decision decoder -/

/-- Outer shortened Reed--Solomon encoding of a flat message, converted byte-by-byte to
`Code.RMMessage`. -/
@[expose] noncomputable def outerRMCodeword (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) : Fin (outerBlockLen p) → Code.RMMessage :=
  fun i => byteFieldEquivRMMessage (p.encode (messageBitsEquiv p m) i)

/-- **HQC concatenated RMRS encoder**: systematically Reed--Solomon encodes the `k₁` message bytes
using `HQCReedSolomonInstance.encode` (`#18421`), then inner-encodes each of the `n₁` outer bytes
with `Code.drmEncode (multiplicity p)` via `Code.concat`, and flattens to
`BitString (codewordBits p)`. -/
@[expose] noncomputable def rmrsEncode (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) : BitString (codewordBits p) :=
  fun idx =>
    Code.concat (drmEncode (multiplicity p)) (outerRMCodeword p m)
      ((codewordIndexEquiv p).symm idx)

/-- Extracting the `i`-th inner block of `rmrsEncode p m` recovers the duplicated Reed--Muller
encoding of the `i`-th outer byte. -/
@[simp, scoped grind =]
theorem blockSlice_rmrsEncode (p : HQCReedSolomonInstance) (m : BitString (messageBits p))
    (i : Fin (outerBlockLen p)) :
    blockSlice p (rmrsEncode p m) i = drmEncode (multiplicity p) (outerRMCodeword p m i) := by
  funext x
  simp only [blockSlice, rmrsEncode, Equiv.symm_apply_apply, Code.concat_apply]

/-- Outer Reed--Solomon decoder: runs `bmForneyDecode` up to `p.capacity` symbol errors and reads
the systematic message symbols above the `2 * p.capacity` parity positions. -/
@[expose] noncomputable def outerDecode (p : HQCReedSolomonInstance)
    (rx : Fin (outerBlockLen p) → BinaryField 8) : Fin p.messageLength → BinaryField 8 :=
  let decoded := bmForneyDecode (fun i => hqcAlpha ^ i.val) 1 p.capacity rx
  fun i => decoded ⟨i.val + 2 * p.capacity, by
    change i.val + 2 * p.capacity < p.messageLength + 2 * p.capacity
    omega⟩

/-- Inner blockwise hard-decision decoding of a flat received RMRS word into `n₁` bytes over
`BinaryField 8`. -/
@[expose] noncomputable def innerDecodeBlocks (p : HQCReedSolomonInstance)
    (w : BitString (codewordBits p)) : Fin (outerBlockLen p) → BinaryField 8 :=
  fun i => byteFieldEquivRMMessage.symm (drmDecode (blockSlice p w i))

/-- **HQC concatenated RMRS decoder**: applies `drmDecode` independently to each of the `n₁` inner
blocks, then runs `outerDecode` (Berlekamp--Massey--Forney + systematic extraction), and repacks
the `k₁` recovered bytes into `BitString (messageBits p)`. -/
@[expose] noncomputable def rmrsDecode (p : HQCReedSolomonInstance)
    (w : BitString (codewordBits p)) : BitString (messageBits p) :=
  (messageBitsEquiv p).symm (outerDecode p (innerDecodeBlocks p w))

end Cslib.Crypto.HQC.RMRS
