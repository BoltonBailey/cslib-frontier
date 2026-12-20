/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.MerkleIndex
public import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Shared Primitives for Stateful Hash-Based Signatures (RFC 8391 and RFC 8554)

This module provides the shared encoding, address, digit-checksum, uniform sampling, and generic
finite-chain primitives reused across `WOTSPlus`, `LMOTS`, `XMSS`, and `LMS` (and re-exports binary
Merkle indexing from `CslibFrontier.Crypto.Primitives.MerkleIndex`):

1. **Fixed-width big-endian integer encoders** (`u16Bytes`, `u32Bytes`, `u64Bytes`) built on
   `Cslib.Crypto.natToFixedBytesBE` / `Cslib.Crypto.i2osp`, with exact length and injectivity
   theorems.
2. **RFC 8391 Section 2.5 `ADRS` (32-byte address):** `ADRSType`, `ADRS`, typed constructors and
   mutators, `encodeADRS : ADRS → List Cslib.Crypto.Byte`, exact 32-byte length
   (`encodeADRS_length`), and full injectivity / domain separation (`encodeADRS_injective`).
3. **Shared `base_w` injectivity, checksum range, and complement-checksum incomparability**
   (`base2b_injective_of_mul_eq`, `sum_base2b_natToFixedBytesBE`, `exists_append_lt_of_checksum`,
   `complementChecksum_lt`).
4. **Uniform `FixedBytes` samplers, coordinate-update invariance, and strict-PPT certificates**
   (`sampleFixedBytes`, `sampleFixedBytesVec`, `sampleFixedBytesTable`,
   `eval_sampleFixedBytesVec_update`, `eval_sampleFixedBytesTable_update`,
   `isPPTOn_sampleFixedBytes`, `isPPTOn_sampleFixedBytesVec`, `isPPTOn_sampleFixedBytesTable`).
5. **Generic finite hash-chain iteration, collision finding, and backwards-digit selection**
   (`extendStep`, `iterChain`, `iterChain_add`, `iterChain_same_end`, `iterChain_step_of_eq`,
   `findIterChainCollision`, `findIterChainCollision_spec`, `firstBackwardsDigit`,
   `exists_firstBackwardsDigit_eq_some`).
6. **Shared game-bound lifts, uniform-pair coordinate coupling, and sequential stateful signing
   loops** (`succProbability_le_natMul_add`, `succProbability_le_add_sum`,
   `eval_uniform_pair_sampleVec_update`, `runSeqRounds`, `eval_runSeqRounds_add`,
   `eval_runSeqRounds_split_at`, `runSeqRounds_congr`, `eval_runSeqRounds_bind_fst`,
   `runSeqRounds_inv`).

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Section 2.5.
* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Section 3.1.
* [NIST, *Stateless Hash-Based Digital Signature Standard*, Section 4.4][NISTFIPS205]
  (for the shared `base2b` bit-slicing layer).
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Fixed-width big-endian integer encoders and RFC 8391 `ADRS` -/

/-- Encode a 16-bit unsigned integer as 2 big-endian bytes (`I2OSP(x, 2)`). -/
@[expose] def u16Bytes (x : Fin (2 ^ 16)) : List Byte :=
  (natToFixedBytesBE 2 x.val).toList

/-- Encode a 32-bit unsigned integer as 4 big-endian bytes (`I2OSP(x, 4)`). -/
@[expose] def u32Bytes (x : Fin (2 ^ 32)) : List Byte :=
  (natToFixedBytesBE 4 x.val).toList

/-- Encode a 64-bit unsigned integer as 8 big-endian bytes (`I2OSP(x, 8)`). -/
@[expose] def u64Bytes (x : Fin (2 ^ 64)) : List Byte :=
  (natToFixedBytesBE 8 x.val).toList

/-- `u16Bytes` always produces 2 bytes. -/
@[simp, scoped grind =] theorem u16Bytes_length (x : Fin (2 ^ 16)) :
    (u16Bytes x).length = 2 := FixedBytes.length_toList _

/-- `u32Bytes` always produces 4 bytes. -/
@[simp, scoped grind =] theorem u32Bytes_length (x : Fin (2 ^ 32)) :
    (u32Bytes x).length = 4 := FixedBytes.length_toList _

/-- `u64Bytes` always produces 8 bytes. -/
@[simp, scoped grind =] theorem u64Bytes_length (x : Fin (2 ^ 64)) :
    (u64Bytes x).length = 8 := FixedBytes.length_toList _

private theorem i2osp_u16Bytes (x : Fin (2 ^ 16)) : i2osp 2 x.val = some (u16Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

private theorem i2osp_u32Bytes (x : Fin (2 ^ 32)) : i2osp 4 x.val = some (u32Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

private theorem i2osp_u64Bytes (x : Fin (2 ^ 64)) : i2osp 8 x.val = some (u64Bytes x) :=
  i2osp_eq_natToFixedBytesBE x.isLt

/-- `u16Bytes` is injective. -/
theorem u16Bytes_injective : Function.Injective u16Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u16Bytes a) (h ▸ i2osp_u16Bytes b))

/-- `u32Bytes` is injective. -/
theorem u32Bytes_injective : Function.Injective u32Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u32Bytes a) (h ▸ i2osp_u32Bytes b))

private theorem u64Bytes_injective : Function.Injective u64Bytes := fun a b h =>
  Fin.ext (i2osp_injective (i2osp_u64Bytes a) (h ▸ i2osp_u64Bytes b))

/-- The three RFC 8391 Section 2.5 address types (`type = 0, 1, 2`). -/
inductive ADRSType where
  /-- OTS hash address (`type = 0`, RFC 8391 Section 2.5). -/
  | otsHash
  /-- L-tree address (`type = 1`, RFC 8391 Section 2.5). -/
  | ltree
  /-- Hash tree address (`type = 2`, RFC 8391 Section 2.5). -/
  | hashTree
  deriving DecidableEq, Repr

namespace ADRSType

/-- RFC 8391 Section 2.5 numeric type code (`0`, `1`, or `2`). -/
@[expose] def toNat : ADRSType → ℕ
  | .otsHash => 0
  | .ltree => 1
  | .hashTree => 2

/-- RFC 8391 Section 2.5 32-bit big-endian type word. -/
@[expose] def toWord (t : ADRSType) : Fin (2 ^ 32) :=
  ⟨t.toNat, by cases t <;> decide⟩

private theorem toWord_injective : Function.Injective toWord := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)

end ADRSType

/-- RFC 8391 Section 2.5 32-byte hash function address (`ADRS`): a 4-byte layer address, an 8-byte
tree address, a 4-byte type word, three 4-byte type-specific words, and a 4-byte `keyAndMask`
word. -/
@[ext]
structure ADRS where
  /-- Layer address (bytes `0..3`). -/
  layerAddress : Fin (2 ^ 32)
  /-- Tree address (bytes `4..11`). -/
  treeAddress : Fin (2 ^ 64)
  /-- Address type (bytes `12..15`: `0` = OTS, `1` = L-tree, `2` = hash tree). -/
  addrType : ADRSType
  /-- Type-specific word 4 (bytes `16..19`: `OTS address`, `L-tree address`, or padding `0`). -/
  word4 : Fin (2 ^ 32)
  /-- Type-specific word 5 (bytes `20..23`: `chain address` or `tree height`). -/
  word5 : Fin (2 ^ 32)
  /-- Type-specific word 6 (bytes `24..27`: `hash address` or `tree index`). -/
  word6 : Fin (2 ^ 32)
  /-- Key-and-mask selector (bytes `28..31`: `0` for key, `1`/`2` for bitmasks). -/
  keyAndMask : Fin (2 ^ 32)
  deriving DecidableEq, Repr

namespace ADRS

/-- Construct an OTS hash address (`type = 0`). -/
@[expose] def ots (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (otsAddr chainAddr hashAddr keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .otsHash, otsAddr, chainAddr, hashAddr, keyMask⟩

/-- Construct an L-tree address (`type = 1`). -/
@[expose] def ltree (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (ltreeAddr treeHeight treeIdx keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .ltree, ltreeAddr, treeHeight, treeIdx, keyMask⟩

/-- Construct a hash-tree address (`type = 2`, with padding word `4` fixed to `0`). -/
@[expose] def hashTree (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (treeHeight treeIdx keyMask : Fin (2 ^ 32)) : ADRS :=
  ⟨layer, tree, .hashTree, 0, treeHeight, treeIdx, keyMask⟩

/-- Set the WOTS+ chain address (word 5). -/
@[expose] def setChainAddress (a : ADRS) (chainAddr : Fin (2 ^ 32)) : ADRS :=
  { a with word5 := chainAddr }

/-- Set the WOTS+ hash address (word 6). -/
@[expose] def setHashAddress (a : ADRS) (hashAddr : Fin (2 ^ 32)) : ADRS :=
  { a with word6 := hashAddr }

/-- Set the tree height (word 5). -/
@[expose] def setTreeHeight (a : ADRS) (height : Fin (2 ^ 32)) : ADRS :=
  { a with word5 := height }

/-- Set the tree index (word 6). -/
@[expose] def setTreeIndex (a : ADRS) (idx : Fin (2 ^ 32)) : ADRS :=
  { a with word6 := idx }

/-- Set the `keyAndMask` field (word 7). -/
@[expose] def setKeyAndMask (a : ADRS) (km : Fin (2 ^ 32)) : ADRS :=
  { a with keyAndMask := km }

end ADRS

/-- Canonical 32-byte big-endian serialization of an RFC 8391 `ADRS` (`toByte` on each field). -/
@[expose] def encodeADRS (a : ADRS) : List Byte :=
  u32Bytes a.layerAddress ++ u64Bytes a.treeAddress ++ u32Bytes a.addrType.toWord ++
    u32Bytes a.word4 ++ u32Bytes a.word5 ++ u32Bytes a.word6 ++ u32Bytes a.keyAndMask

/-- Every serialized RFC 8391 `ADRS` has exact length 32 bytes. -/
@[simp, scoped grind =] theorem encodeADRS_length (a : ADRS) : (encodeADRS a).length = 32 := by
  simp only [encodeADRS, List.length_append, u32Bytes_length, u64Bytes_length]

/-- **ADRS domain separation**: `encodeADRS` is injective on all `ADRS` values. -/
theorem encodeADRS_injective : Function.Injective encodeADRS := by
  intro a b h
  unfold encodeADRS at h
  obtain ⟨h, hkm⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h6⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp)
  obtain ⟨h, ht⟩ := List.append_inj' h (by simp)
  obtain ⟨hlayer, htree⟩ := List.append_inj' h (by simp)
  exact ADRS.ext (u32Bytes_injective hlayer) (u64Bytes_injective htree)
    (ADRSType.toWord_injective (u32Bytes_injective ht))
    (u32Bytes_injective h4) (u32Bytes_injective h5) (u32Bytes_injective h6)
    (u32Bytes_injective hkm)

/-! ### 2. Shared `base_w` bit-slicing and complement-checksum incomparability -/

private theorem binaryValue_take_drop_mul (bits : List Bool) (b k : ℕ)
    (hlen : bits.length = k * b) :
    ∑ j : Fin k, binaryValue ((bits.drop (j.val * b)).take b) * (2 ^ b) ^ (k - 1 - j.val) =
      binaryValue bits := by
  induction k generalizing bits with
  | zero =>
    have hnil : bits = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hnil
    rfl
  | succ k ih =>
    have hdrop_len : (bits.drop b).length = k * b := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Nat.sub_zero, Fin.val_succ,
      Nat.add_sub_cancel]
    have htail :
        (∑ x : Fin k, binaryValue ((bits.drop ((x.val + 1) * b)).take b) *
          (2 ^ b) ^ (k - (x.val + 1))) = binaryValue (bits.drop b) := by
      rw [← ih (bits.drop b) hdrop_len]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : k - (x.val + 1) = k - 1 - x.val := by omega
      rw [hexp, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [htail]
    have hsplit : bits = bits.take b ++ bits.drop b := (List.take_append_drop b bits).symm
    conv_rhs => rw [hsplit, binaryValue_append, hdrop_len, Nat.mul_comm k b, Nat.pow_mul]

/-- `SLHDSA.base2b` is injective on equal-length byte lists whenever
`outLen * b = 8 * xs.length`. -/
theorem base2b_injective_of_mul_eq {b outLen : ℕ} {xs ys : List Byte}
    (hlen : xs.length = ys.length) (hmul : outLen * b = 8 * xs.length)
    {hx : SLHDSA.Base2bInput xs b outLen} {hy : SLHDSA.Base2bInput ys b outLen}
    (heq : SLHDSA.base2b xs b outLen hx = SLHDSA.base2b ys b outLen hy) : xs = ys := by
  refine bytesToBitsBE_injective ?_
  refine binaryValue_injective_of_length_eq
    (by rw [length_bytesToBitsBE, length_bytesToBitsBE, hlen]) ?_
  rw [← binaryValue_take_drop_mul (bytesToBitsBE xs) b outLen
        (by rw [length_bytesToBitsBE, hmul]),
      ← binaryValue_take_drop_mul (bytesToBitsBE ys) b outLen
        (by rw [length_bytesToBitsBE, ← hlen, hmul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrArg (fun f => (f j).val) heq
  simpa only [SLHDSA.base2b_val] using congrArg (· * (2 ^ b) ^ (outLen - 1 - j.val)) hj

private theorem binaryWord_mul_two_pow {w p c : ℕ} (hc : c < 2 ^ w) :
    binaryWord (w + p) (c * 2 ^ p) = binaryWord w c ++ List.replicate p false := by
  have hlt : c * 2 ^ p < 2 ^ (w + p) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos p)
  refine binaryValue_injective_of_length_eq ?_ ?_
  · rw [length_binaryWord hlt, List.length_append, length_binaryWord hc, List.length_replicate]
  · rw [binaryValue_binaryWord, binaryValue_append, binaryValue_binaryWord,
      List.length_replicate, binaryValue_replicate_false, Nat.add_zero]

/-- Reassembling the `k` consecutive `b`-bit big-endian digits extracted by `SLHDSA.base2b` from
`natToFixedBytesBE numBytes (c * 2 ^ pad)` recovers `c` whenever `c < 2 ^ (k * b)` and
`k * b + pad = 8 * numBytes`. -/
theorem sum_base2b_natToFixedBytesBE {b k pad numBytes c : ℕ}
    (hc : c < 2 ^ (k * b)) (hbits : k * b + pad = 8 * numBytes)
    (hin : SLHDSA.Base2bInput (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k) :
    ∑ j : Fin k,
        (SLHDSA.base2b (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k hin j).val *
          (2 ^ b) ^ (k - 1 - j.val) = c := by
  have hlt : c * 2 ^ pad < 2 ^ (8 * numBytes) := by
    rw [← hbits, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos pad)
  have hbe : bytesToBitsBE (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList =
      binaryWord (k * b) c ++ List.replicate pad false := by
    rw [bytesToBitsBE_natToFixedBytesBE, Nat.mod_eq_of_lt hlt, ← hbits, binaryWord_mul_two_pow hc]
  have hchunk : ∀ j : Fin k,
      (((bytesToBitsBE (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList).drop (j.val * b)).take
        b) = ((binaryWord (k * b) c).drop (j.val * b)).take b := fun j => by
    rw [hbe, List.drop_append_of_le_length, List.take_append_of_le_length]
    · rw [List.length_drop, length_binaryWord hc]
      have hmul : (j.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [length_binaryWord hc]
      exact Nat.mul_le_mul_right b (Nat.le_of_lt j.isLt)
  have hsum :
      ∑ j : Fin k,
          (SLHDSA.base2b (natToFixedBytesBE numBytes (c * 2 ^ pad)).toList b k hin j).val *
            (2 ^ b) ^ (k - 1 - j.val) =
        ∑ j : Fin k, binaryValue (((binaryWord (k * b) c).drop (j.val * b)).take b) *
          (2 ^ b) ^ (k - 1 - j.val) :=
    Finset.sum_congr rfl fun j _ => by simp only [SLHDSA.base2b_val, hchunk j]
  rw [hsum, binaryValue_take_drop_mul (binaryWord (k * b) c) b k (length_binaryWord hc),
    binaryValue_binaryWord]

/-- **Complement-checksum incomparability**: for any two distinct base-`w` message digit vectors
`m₁ ≠ m₂` whose checksum digit vectors `c₁, c₂` represent `∑ (w - 1 - m_i)` in base `w`, there
exists a combined coordinate `k : Fin (len₁ + len₂)` where the second vector is strictly smaller
than the first. -/
theorem exists_append_lt_of_checksum {w len₁ len₂ : ℕ}
    {m₁ m₂ : Fin len₁ → Fin w} {c₁ c₂ : Fin len₂ → Fin w} (hne : m₁ ≠ m₂)
    (hc₁ : ∑ j : Fin len₂, (c₁ j).val * w ^ (len₂ - 1 - j.val) =
      ∑ i : Fin len₁, (w - 1 - (m₁ i).val))
    (hc₂ : ∑ j : Fin len₂, (c₂ j).val * w ^ (len₂ - 1 - j.val) =
      ∑ i : Fin len₁, (w - 1 - (m₂ i).val)) :
    ∃ k : Fin (len₁ + len₂), (Fin.append m₂ c₂ k).val < (Fin.append m₁ c₁ k).val := by
  by_cases hmsg : ∃ i : Fin len₁, (m₂ i).val < (m₁ i).val
  · obtain ⟨i, hi⟩ := hmsg
    exact ⟨Fin.castAdd len₂ i, by simpa only [Fin.append_left] using hi⟩
  · push Not at hmsg
    have hlt_exists : ∃ i : Fin len₁, (m₁ i).val < (m₂ i).val := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => Fin.ext (le_antisymm (hmsg i) (hall i)))
    obtain ⟨i₀, hi₀⟩ := hlt_exists
    have hcsum_gt :
        ∑ i : Fin len₁, (w - 1 - (m₂ i).val) < ∑ i : Fin len₁, (w - 1 - (m₁ i).val) := by
      refine Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_left (hmsg i) (w - 1)) ?_
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have h2 := (m₂ i₀).isLt
      omega
    rw [← hc₁, ← hc₂] at hcsum_gt
    by_contra hno
    push Not at hno
    have hle :
        ∑ j : Fin len₂, (c₁ j).val * w ^ (len₂ - 1 - j.val) ≤
          ∑ j : Fin len₂, (c₂ j).val * w ^ (len₂ - 1 - j.val) := by
      refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
      have hj := hno (Fin.natAdd len₁ j)
      simpa only [Fin.append_right] using hj
    omega

/-- A complement checksum `∑ i : Fin m, (base - 1 - (d i).val)` fits strictly below
`base ^ (Nat.log base (m * (base - 1)) + 1)` whenever `2 ≤ base`. -/
theorem complementChecksum_lt {m base : ℕ} (hbase : 2 ≤ base) (d : Fin m → Fin base) :
    ∑ i : Fin m, (base - 1 - (d i).val) < base ^ (Nat.log base (m * (base - 1)) + 1) := by
  have hle : ∑ i : Fin m, (base - 1 - (d i).val) ≤ m * (base - 1) :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq (by simp)
  exact hle.trans_lt (Nat.lt_pow_succ_log_self (by omega) _)

/-! ### 3. Fixed-byte encodings, uniform samplers, and coordinate-update invariance -/

/-- Canonical encoding of a `List Byte` as framed unary bytes. -/
abbrev encByteString : List Byte ↪ List Bool :=
  encList (encFinEnum Byte)

/-- Canonical encoding of a fixed-length `n`-byte block `FixedBytes n`. -/
abbrev encFixedBytes (n : ℕ) : FixedBytes n ↪ List Bool :=
  encFinFn n (encFinEnum Byte)

/-- Canonical encoding of `k` fixed-length `n`-byte blocks `Fin k → FixedBytes n`. -/
abbrev encFixedBytesVec (k n : ℕ) : (Fin k → FixedBytes n) ↪ List Bool :=
  encFinFn k (encFixedBytes n)

/-- Zero `n`-byte block. -/
@[expose] def zeroFixedBytes (n : ℕ) : FixedBytes n := fun _ => 0

/-- Lift a `Fin k → FixedBytes n` table to `Fin k → List Byte`. -/
@[expose] def toByteListVec {k n : ℕ} (v : Fin k → FixedBytes n) : Fin k → List Byte :=
  fun i => (v i).toList

/-- Converting `FixedBytes n` to `List Byte` is polynomial-time computable. -/
theorem computableInPolyTime_fixedBytes_toList (n : ℕ) :
    ComputableInPolyTime (fun x : FixedBytes n => x.toList)
      (encFixedBytes n) encByteString := by
  change ComputableInPolyTime (fun x : FixedBytes n => List.ofFn x) _ _
  realize_ppt

/-- Sample one uniform `n`-byte block from `8 * n` fair bits. -/
@[expose] noncomputable def sampleFixedBytes (n : ℕ) : ProbComp (FixedBytes n) :=
  bitsToFixedBytesBE n <$> BitString.sampleList (8 * n)

/-- Sample `k` independent uniform `n`-byte blocks as `Fin k → FixedBytes n`. -/
@[expose] noncomputable def sampleFixedBytesVec (k n : ℕ) : ProbComp (Fin k → FixedBytes n) :=
  OracleComp.replicateFin k (sampleFixedBytes n)

/-- Coordinate-update invariance specialized to `sampleFixedBytesVec`. -/
theorem eval_sampleFixedBytesVec_update {k : ℕ} (n : ℕ) (i : Fin k) :
    ProbComp.eval (do
      let middle ← sampleFixedBytes n
      let v ← sampleFixedBytesVec k n
      return Function.update v i middle) =
    ProbComp.eval (sampleFixedBytesVec k n) := by
  simpa only [sampleFixedBytesVec, OracleComp.replicateFin, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map, Function.comp_def] using
    ProbComp.eval_bind_pi_update (fun _ : Fin k => sampleFixedBytes n) i

/-- `sampleFixedBytes n` is uniformly strict PPT (constant bit length `8 * n`). -/
theorem isPPTOn_sampleFixedBytes {γ : Type} (encIn : γ ↪ List Bool) (n : ℕ) :
    IsPPTOn encIn (encFixedBytes n) (fun _ => sampleFixedBytes n) := by
  have hbits : IsPPTOn encIn encBits (fun _ => BitString.sampleList (8 * n)) :=
    (ComputableInPolyTime.const (8 * n)).sampleList
  have hpad : ComputableInPolyTime
      (fun (bs : List Bool) (i : Fin (8 * n)) => bs.getD i.val false)
      encBits (encFinFn (8 * n) encBool) :=
    ComputableInPolyTime.finFn fun i => by realize_ppt
  have hfin : ComputableInPolyTime
      (fun v : Fin (8 * n) → Bool => bitsToFixedBytesBE n (List.ofFn v))
      (encFinFn (8 * n) encBool) (encFixedBytes n) :=
    ComputableInPolyTime.of_finite _
  refine (hbits.map (hfin.comp hpad)).congr fun _ => ?_
  simp only [sampleFixedBytes, ProbComp.eval_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun bs hbs => ?_
  rw [BitString.eval_sampleList] at hbs
  have hlen : bs.length = 8 * n := BitString.length_of_mem_support_uniformList hbs
  have hof : List.ofFn (fun i : Fin (8 * n) => bs.getD i.val false) = bs := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi₂]
  simp only [Function.comp_def, hof]

/-- `sampleFixedBytesVec k n` is uniformly strict PPT (fixed `k` and `n`). -/
theorem isPPTOn_sampleFixedBytesVec {γ : Type} (encIn : γ ↪ List Bool) (k n : ℕ) :
    IsPPTOn encIn (encFixedBytesVec k n) (fun _ => sampleFixedBytesVec k n) :=
  (isPPTOn_sampleFixedBytes encIn n).replicateFin k

/-- Canonical encoding of an `m × k` table of `FixedBytes n` blocks (e.g., all `2 ^ h` leaf
one-time secret keys of an LMS or XMSS tree). -/
abbrev encFixedBytesTable (m k n : ℕ) : (Fin m → Fin k → FixedBytes n) ↪ List Bool :=
  encFinFn m (encFixedBytesVec k n)

/-- Sample an `m × k` table of independent uniform `FixedBytes n` blocks. -/
@[expose] noncomputable def sampleFixedBytesTable (m k n : ℕ) :
    ProbComp (Fin m → Fin k → FixedBytes n) :=
  OracleComp.replicateFin m (sampleFixedBytesVec k n)

/-- Coordinate-update invariance specialized to `sampleFixedBytesTable`. -/
theorem eval_sampleFixedBytesTable_update {m : ℕ} (k n : ℕ) (u : Fin m) :
    ProbComp.eval (do
      let skU ← sampleFixedBytesVec k n
      let other ← sampleFixedBytesTable m k n
      return Function.update other u skU) =
    ProbComp.eval (sampleFixedBytesTable m k n) := by
  simpa only [sampleFixedBytesTable, OracleComp.replicateFin, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map, Function.comp_def] using
    ProbComp.eval_bind_pi_update (fun _ : Fin m => sampleFixedBytesVec k n) u

/-- `sampleFixedBytesTable m k n` is uniformly strict PPT (fixed `m`, `k`, and `n`). -/
theorem isPPTOn_sampleFixedBytesTable {γ : Type} (encIn : γ ↪ List Bool) (m k n : ℕ) :
    IsPPTOn encIn (encFixedBytesTable m k n) (fun _ => sampleFixedBytesTable m k n) :=
  (isPPTOn_sampleFixedBytesVec encIn k n).replicateFin m

/-- Wrapping a polytime `List Byte`-valued function of constant length `n` into
`FixedBytes.ofListExact` preserves `ComputableInPolyTime`. -/
theorem computableInPolyTime_ofListExact {α : Type} {encIn : α ↪ List Bool} {n : ℕ}
    {f : α → List Byte} (hf : ComputableInPolyTime f encIn encByteString)
    (hlen : ∀ x, (f x).length = n) :
    ComputableInPolyTime (fun x => FixedBytes.ofListExact (f x) (hlen x)) encIn
      (encFixedBytes n) := by
  refine ComputableInPolyTime.finFn fun i => ?_
  have hget : ComputableInPolyTime (fun x => (f x).getD i.val 0) encIn (encFinEnum Byte) := by
    realize_ppt
  exact hget.of_enc_eq fun x => congrArg (encFinEnum Byte) (by
    have h2 : (FixedBytes.ofListExact (f x) (hlen x)).toList.getD i.val 0 =
        FixedBytes.ofListExact (f x) (hlen x) i := by
      rw [List.getD_eq_getElem _ _ (by rw [FixedBytes.length_toList]; exact i.isLt)]
      simp [FixedBytes.toList]
    rw [← h2, FixedBytes.toList_ofListExact])

/-! ### 4. Generic finite hash-chain iteration, collision finding, and backwards digits -/

/-- Extend a bounded step function `Fin N → α → α` to `ℕ → α → α` (identity for `t ≥ N`). -/
@[expose] def extendStep {α : Type*} {N : ℕ} (f : Fin N → α → α) (t : ℕ) (x : α) : α :=
  if ht : t < N then f ⟨t, ht⟩ x else x

/-- `extendStep` agrees with `f` on in-bounds indices. -/
@[simp, scoped grind =] theorem extendStep_of_lt {α : Type*} {N : ℕ} (f : Fin N → α → α)
    {t : ℕ} (ht : t < N) (x : α) : extendStep f t x = f ⟨t, ht⟩ x := by
  simp only [extendStep, ht, ↓reduceDIte]

/-- `extendStep` preserves any predicate preserved by `f`. -/
theorem extendStep_preserves {α : Type*} {N : ℕ} {f : Fin N → α → α} {P : α → Prop}
    (hf : ∀ (t : Fin N) (a : α), P a → P (f t a)) (t : ℕ) (a : α) (ha : P a) :
    P (extendStep f t a) := by
  by_cases ht : t < N
  · simpa only [extendStep, ht, ↓reduceDIte] using hf ⟨t, ht⟩ a ha
  · simpa only [extendStep, ht, ↓reduceDIte] using ha

/-- Iterate a step function `step : ℕ → α → α` starting at position `start` for `steps` steps. -/
@[expose] def iterChain {α : Type*} (step : ℕ → α → α) (x : α) (start : ℕ) : ℕ → α
  | 0 => x
  | s + 1 => step (start + s) (iterChain step x start s)

/-- Zero steps of `iterChain` is the identity. -/
@[simp, scoped grind =] theorem iterChain_zero {α : Type*} (step : ℕ → α → α) (x : α)
    (start : ℕ) : iterChain step x start 0 = x := rfl

/-- One-step unfolding of `iterChain`. -/
theorem iterChain_succ {α : Type*} (step : ℕ → α → α) (x : α) (start s : ℕ) :
    iterChain step x start (s + 1) = step (start + s) (iterChain step x start s) := rfl

/-- `iterChain` preserves any step-invariant predicate. -/
theorem iterChain_preserves {α : Type*} {step : ℕ → α → α} {P : α → Prop}
    (hP : ∀ t a, P a → P (step t a)) {x : α} (hx : P x) (start steps : ℕ) :
    P (iterChain step x start steps) := by
  induction steps with
  | zero => exact hx
  | succ s ih => exact hP _ _ ih

/-- Adjacent segments of `iterChain` compose identically. -/
theorem iterChain_add {α : Type*} (step : ℕ → α → α) (x : α) (start s t : ℕ) :
    iterChain step (iterChain step x start s) (start + s) t = iterChain step x start (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterChain_succ, ih, Nat.add_assoc]
    rfl

/-- Resuming a `0`-based chain at `s ≤ t` for `t - s` steps reaches position `t`. -/
theorem iterChain_zero_sub {α : Type*} (step : ℕ → α → α) (x : α) {s t : ℕ} (h : s ≤ t) :
    iterChain step (iterChain step x 0 s) s (t - s) = iterChain step x 0 t := by
  simpa only [Nat.zero_add, Nat.add_sub_of_le h] using iterChain_add step x 0 s (t - s)

private theorem iterChain_shift_one {α : Type*} (step : ℕ → α → α) (x : α) (start s : ℕ) :
    iterChain step (step start x) (start + 1) s = iterChain step x start (s + 1) := by
  simpa only [iterChain_succ, iterChain_zero, Nat.add_zero, Nat.add_comm 1 s] using
    iterChain_add step x start 1 s

/-- Shared chain-splitting identity: if a forged chain starting at `dStar` reaches the same
endpoint at `bound` as an honest chain starting at `0`, then advancing both to `d₁`
(`dStar ≤ d₁ ≤ bound`) leaves two values whose remaining `bound - d₁` steps agree. -/
theorem iterChain_same_end {α : Type*} {step : ℕ → α → α} {x y : α} {dStar d₁ bound : ℕ}
    (hlt : dStar ≤ d₁) (hd₁ : d₁ ≤ bound)
    (hend : iterChain step y dStar (bound - dStar) = iterChain step x 0 bound) :
    iterChain step (iterChain step y dStar (d₁ - dStar)) d₁ (bound - d₁) =
      iterChain step (iterChain step x 0 d₁) d₁ (bound - d₁) := by
  have h1 : dStar + (d₁ - dStar) = d₁ := by omega
  have h2 : (d₁ - dStar) + (bound - d₁) = bound - dStar := by omega
  have h3 : d₁ + (bound - d₁) = bound := by omega
  have hl := iterChain_add step y dStar (d₁ - dStar) (bound - d₁)
  rw [h1, h2] at hl
  rw [hl, hend]
  simpa only [Nat.zero_add, h3] using (iterChain_add step x 0 d₁ (bound - d₁)).symm

/-- Shared one-step inversion identity: if `y` at height `dStar < d₁` chains forward to `x` at
height `d₁`, then advancing `y` to height `d₁ - 1` yields a preimage under `step (d₁ - 1)`. -/
theorem iterChain_step_of_eq {α : Type*} {step : ℕ → α → α} {x y : α} {dStar d₁ : ℕ}
    (hlt : dStar < d₁)
    (heq : iterChain step y dStar (d₁ - dStar) = iterChain step x 0 d₁) :
    step (d₁ - 1) (iterChain step y dStar (d₁ - 1 - dStar)) =
      iterChain step x 0 (d₁ - 1 + 1) := by
  have h1 : d₁ - dStar = (d₁ - 1 - dStar) + 1 := by omega
  have h2 : dStar + (d₁ - 1 - dStar) = d₁ - 1 := by omega
  have h3 : d₁ - 1 + 1 = d₁ := by omega
  rw [h1, iterChain_succ, h2] at heq
  simpa only [h3] using heq

/-- Find the first step `t ∈ [start, start + steps)` where two iterated chains differ yet map to
the same next node under `step t`. -/
@[expose] def findIterChainCollision {α : Type*} [DecidableEq α] (step : ℕ → α → α)
    (x y : α) (start : ℕ) : ℕ → Option (ℕ × α × α)
  | 0 => none
  | s + 1 =>
      let xNext := step start x
      let yNext := step start y
      if y ≠ x ∧ yNext = xNext then some (start, x, y)
      else findIterChainCollision step xNext yNext (start + 1) s

/-- Specification of `findIterChainCollision`: any two distinct starts reaching the same endpoint
after `steps` steps contain a colliding step `(t, xt, yt)` where `xt` and `yt` are the intermediate
nodes at step `t`, `yt ≠ xt`, and `step t yt = step t xt`. -/
theorem findIterChainCollision_spec {α : Type*} [DecidableEq α] {step : ℕ → α → α}
    {x y : α} {start steps : ℕ} (hne : y ≠ x)
    (heq : iterChain step y start steps = iterChain step x start steps) :
    ∃ t xt yt, start ≤ t ∧ t < start + steps ∧
      findIterChainCollision step x y start steps = some (t, xt, yt) ∧
      xt = iterChain step x start (t - start) ∧
      yt = iterChain step y start (t - start) ∧
      yt ≠ xt ∧ step t yt = step t xt := by
  induction steps generalizing start x y with
  | zero => exact absurd heq hne
  | succ s ih =>
    simp only [findIterChainCollision]
    by_cases hnow : y ≠ x ∧ step start y = step start x
    · exact ⟨start, x, y, le_refl _, by omega, by simp [hnow], by simp, by simp, hnow.1, hnow.2⟩
    · have hneNext : step start y ≠ step start x := fun hs => hnow ⟨hne, hs⟩
      have heqNext : iterChain step (step start y) (start + 1) s =
          iterChain step (step start x) (start + 1) s := by
        rwa [iterChain_shift_one, iterChain_shift_one]
      obtain ⟨t, xt, yt, hlo, hhi, hfc, hxt, hyt, hdiff, hstep⟩ := ih hneNext heqNext
      have hsub : t - start = (t - (start + 1)) + 1 := by omega
      refine ⟨t, xt, yt, by omega, by omega, by simp [hnow, hfc], ?_, ?_, hdiff, hstep⟩
      · simpa only [← hsub] using hxt.trans (iterChain_shift_one step x start (t - (start + 1)))
      · simpa only [← hsub] using hyt.trans (iterChain_shift_one step y start (t - (start + 1)))

/-- Select the first chain index where `dStar` is strictly smaller than `d₁`. -/
@[expose] def firstBackwardsDigit {k base : ℕ} (d₁ dStar : Fin k → Fin base) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide ((dStar i).val < (d₁ i).val)

/-- Whenever `dStar` is strictly smaller than `d₁` at some coordinate,
`firstBackwardsDigit d₁ dStar` returns some coordinate `i` with `(dStar i).val < (d₁ i).val`. -/
theorem exists_firstBackwardsDigit_eq_some {k base : ℕ} {d₁ dStar : Fin k → Fin base}
    (hex : ∃ i : Fin k, (dStar i).val < (d₁ i).val) :
    ∃ i : Fin k, firstBackwardsDigit d₁ dStar = some i ∧ (dStar i).val < (d₁ i).val := by
  obtain ⟨i₀, hi₀⟩ := hex
  cases hf : firstBackwardsDigit d₁ dStar with
  | none =>
    have hnone := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
    simp only [decide_eq_true_eq] at hnone
    exact absurd hi₀ hnone
  | some i =>
    have hi := List.find?_some hf
    simp only [decide_eq_true_eq] at hi
    exact ⟨i, rfl, hi⟩

/-! ### 5. Shared game-bound lifts, uniform-pair coupling, and sequential signing rounds -/

/-- Lift a pointwise `ℝ≥0∞` scaled-additive bound `g₁ true ≤ (a * b) * g₂ true + g₃ true` to
`Game.succProbability`. -/
theorem succProbability_le_natMul_add {g₁ g₂ g₃ : Game} {a b : ℕ}
    (h : g₁ true ≤ ((a : ℝ≥0∞) * (b : ℝ≥0∞)) * g₂ true + g₃ true) :
    Game.succProbability g₁ ≤
      ((a * b : ℕ) : ℝ≥0) * Game.succProbability g₂ + Game.succProbability g₃ := by
  refine ENNReal.coe_le_coe.mp ?_
  push_cast
  simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using h

/-- Lift a pointwise `ℝ≥0∞` additive-plus-finite-sum bound to `Game.succProbability`. -/
theorem succProbability_le_add_sum {ι : Type*} [Fintype ι] {g₁ g₂ : Game} {hs : ι → Game}
    (h : g₁ true ≤ g₂ true + ∑ u : ι, hs u true) :
    Game.succProbability g₁ ≤
      Game.succProbability g₂ + ∑ u : ι, Game.succProbability (hs u) := by
  refine ENNReal.coe_le_coe.mp ?_
  push_cast
  simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using h

/-- Shared coordinate-update coupling for one-time chain-inversion games over uniform `(i, k₀)` and
`sampleFixedBytesVec k n`. -/
theorem eval_uniform_pair_sampleVec_update {α : Type} {k m n : ℕ}
    [Nonempty (Fin k)] [Nonempty (Fin m)]
    {f : Fin k → Fin m → FixedBytes n → (Fin k → FixedBytes n) → PMF α}
    {g : (Fin k → FixedBytes n) → Fin k → Fin m → PMF α}
    (h : ∀ i k₀ sk₀ otherSK, f i k₀ sk₀ otherSK = g (Function.update otherSK i sk₀) i k₀) :
    ((PMF.uniformOfFintype (Fin k)).bind fun i =>
      (PMF.uniformOfFintype (Fin m)).bind fun k₀ =>
        (ProbComp.eval (sampleFixedBytes n)).bind fun sk₀ =>
          (ProbComp.eval (sampleFixedBytesVec k n)).bind fun otherSK => f i k₀ sk₀ otherSK) =
      ((PMF.uniformOfFintype (Fin k)).bind fun i =>
        (PMF.uniformOfFintype (Fin m)).bind fun k₀ =>
          (ProbComp.eval (sampleFixedBytesVec k n)).bind fun sk => g sk i k₀) := by
  refine PMF.bind_congr_on_support _ _ _ fun i _ =>
    PMF.bind_congr_on_support _ _ _ fun k₀ _ => ?_
  conv_rhs => rw [← eval_sampleFixedBytesVec_update n i]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_congr_on_support _ _ _ fun sk₀ _ =>
    PMF.bind_congr_on_support _ _ _ fun otherSK _ => h i k₀ sk₀ otherSK

/-- Generic sequential stateful signing loop executing `steps` rounds indexed by
`start, …, start + steps - 1` (below `N`), where each round computes `(st', msg)` independently of
the query log and updates the log via `upd`. -/
@[expose] noncomputable def runSeqRounds {N : ℕ} {State Msg Log : Type}
    (body : Fin N → State → ProbComp (State × Msg)) (upd : Fin N → Msg → Log → Log) :
    (start steps : ℕ) → start + steps ≤ N → State → Log → ProbComp (State × Log)
  | _, 0, _, st, log => pure (st, log)
  | start, s + 1, hb, st, log => do
      let (st', msg) ← body ⟨start, by omega⟩ st
      runSeqRounds body upd (start + 1) s (by omega) st' (upd ⟨start, by omega⟩ msg log)

/-- Sequential signing rounds compose additively across `s₁ + s₂` steps. -/
theorem eval_runSeqRounds_add {N : ℕ} {State Msg Log : Type}
    (body : Fin N → State → ProbComp (State × Msg)) (upd : Fin N → Msg → Log → Log)
    (start s₁ s₂ : ℕ) (hb : start + (s₁ + s₂) ≤ N) (st : State) (log : Log) :
    ProbComp.eval (runSeqRounds body upd start (s₁ + s₂) hb st log) =
      ProbComp.eval (do
        let (st₁, log₁) ← runSeqRounds body upd start s₁ (by omega) st log
        runSeqRounds body upd (start + s₁) s₂ (by omega) st₁ log₁) := by
  induction s₁ generalizing start st log with
  | zero => simp [runSeqRounds]
  | succ s₁ ih =>
    conv_lhs => rw [show runSeqRounds body upd start (s₁ + 1 + s₂) hb st log =
        runSeqRounds body upd start ((s₁ + s₂) + 1) (by omega) st log by congr 1; omega]
    simp only [runSeqRounds, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨st', msg⟩ _ => ?_
    simpa only [ProbComp.eval_bind, Nat.add_assoc, Nat.add_comm 1 s₁] using
      ih (start + 1) (by omega) st' (upd ⟨start, by omega⟩ msg log)

/-- Split `q` sequential signing rounds starting at `0` around leaf `u < q`. -/
theorem eval_runSeqRounds_split_at {N : ℕ} {State Msg Log : Type}
    (body : Fin N → State → ProbComp (State × Msg)) (upd : Fin N → Msg → Log → Log)
    {q : ℕ} (hq : q ≤ N) {u : Fin N} (hu : u.val < q) (st₀ : State) (log₀ : Log) :
    ProbComp.eval (runSeqRounds body upd 0 q (by omega) st₀ log₀) =
      ProbComp.eval (do
        let (stU, logU) ← runSeqRounds body upd 0 u.val (by omega) st₀ log₀
        let (stNext, msgU) ← body u stU
        runSeqRounds body upd (u.val + 1) (q - 1 - u.val) (by omega) stNext (upd u msgU logU)) := by
  have heq : runSeqRounds body upd 0 q (by omega) st₀ log₀ =
      runSeqRounds body upd 0 (u.val + (1 + (q - 1 - u.val))) (by omega) st₀ log₀ := by
    congr 1; omega
  rw [heq, eval_runSeqRounds_add]
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨stU, logU⟩ _ => ?_
  simpa only [Nat.zero_add, runSeqRounds, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind] using eval_runSeqRounds_add body upd u.val 1 (q - 1 - u.val) (by omega) stU logU

/-- Pointwise body congruence for `runSeqRounds` on indices in `[start, start + steps)`. -/
theorem runSeqRounds_congr {N : ℕ} {State Msg Log : Type}
    {body₁ body₂ : Fin N → State → ProbComp (State × Msg)} (upd : Fin N → Msg → Log → Log)
    {start steps : ℕ} (hb : start + steps ≤ N)
    (h : ∀ i : Fin N, start ≤ i.val → i.val < start + steps → body₁ i = body₂ i)
    (st : State) (log : Log) :
    runSeqRounds body₁ upd start steps hb st log =
      runSeqRounds body₂ upd start steps hb st log := by
  induction steps generalizing start st log with
  | zero => rfl
  | succ s ih =>
    have hhead := h ⟨start, by omega⟩ (le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos s))
    simp only [runSeqRounds, hhead]
    congr 1; funext ⟨st', msg⟩
    exact ih (by omega) (fun i h1 h2 => h i (by omega) (by omega)) st' _

/-- Any continuation reading only the final `State` of `runSeqRounds` is independent of the initial
log `log₁` vs `log₂`. -/
theorem eval_runSeqRounds_bind_fst {N : ℕ} {State Msg Log α : Type}
    (body : Fin N → State → ProbComp (State × Msg)) (upd : Fin N → Msg → Log → Log)
    {start steps : ℕ} (hb : start + steps ≤ N) (st : State) (log₁ log₂ : Log) (f : State → PMF α) :
    (ProbComp.eval (runSeqRounds body upd start steps hb st log₁)).bind (fun p => f p.1) =
      (ProbComp.eval (runSeqRounds body upd start steps hb st log₂)).bind (fun p => f p.1) := by
  induction steps generalizing start st log₁ log₂ with
  | zero => simp [runSeqRounds]
  | succ s ih =>
    simp only [runSeqRounds, ProbComp.eval_bind, PMF.bind_bind]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨st', _⟩ _ => ih ..

/-- Log invariant preservation along the support of `runSeqRounds`. -/
theorem runSeqRounds_inv {N : ℕ} {State Msg Log : Type}
    {body : Fin N → State → ProbComp (State × Msg)} {upd : Fin N → Msg → Log → Log}
    {start steps : ℕ} {hb : start + steps ≤ N} {st st' : State} {log log' : Log}
    {P : Log → Prop}
    (hstep : ∀ i : Fin N, start ≤ i.val → i.val < start + steps → ∀ msg l, P l → P (upd i msg l))
    (hsupp : (st', log') ∈ (ProbComp.eval (runSeqRounds body upd start steps hb st log)).support)
    (hP : P log) : P log' := by
  induction steps generalizing start st log with
  | zero =>
    simp only [runSeqRounds, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    exact hsupp.2 ▸ hP
  | succ s ih =>
    simp only [runSeqRounds, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨⟨st₁, msg⟩, _, hrest⟩ := hsupp
    exact ih (fun i h1 h2 => hstep i (by omega) (by omega)) hrest
      (hstep ⟨start, by omega⟩ (le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos s)) msg log hP)

/-- Pointwise congruence for `runSeqRounds` when `body₁` and `body₂` agree on all indices `i ≠ u`
and `u` lies outside `[start, start + steps)`. -/
theorem runSeqRounds_congr_ne {N : ℕ} {State Msg Log : Type}
    {body₁ body₂ : Fin N → State → ProbComp (State × Msg)} (upd : Fin N → Msg → Log → Log)
    {u : Fin N} {start steps : ℕ} (hb : start + steps ≤ N)
    (hnot : u.val < start ∨ start + steps ≤ u.val)
    (h : ∀ i : Fin N, i ≠ u → body₁ i = body₂ i) (st : State) (log : Log) :
    runSeqRounds body₁ upd start steps hb st log =
      runSeqRounds body₂ upd start steps hb st log :=
  runSeqRounds_congr upd hb (fun i h1 h2 => h i fun heq => by subst heq; omega) st log

/-- Generic per-leaf reduction inequality for sequential stateful signing loops: bounds the
probability of a Boolean event `Event logEnd r` after `q` rounds of `runSeqRounds` by a
`u < q` / `u ≥ q` split that isolates round `u` and forgets the log on the suffix using a log
invariant `P` preserved on rounds `i > u`. -/
theorem eval_runSeqRounds_le_leaf {N : ℕ} {State Msg Log Out : Type}
    {body : Fin N → State → ProbComp (State × Msg)} {upd : Fin N → Msg → Log → Log}
    {finish : State → ProbComp Out} {q : ℕ} {hq : q ≤ N} {u : Fin N}
    {st₀ : State} {log₀ logDummy : Log}
    {Event : State × Log → Out → Bool} {HitQ : State × Msg → Out → Bool} {HitUnq : Out → Bool}
    (P : Msg → Log → Prop)
    (hinit : ∀ msgU logU, P msgU (upd u msgU logU))
    (hstep : ∀ msgU (i : Fin N), u.val + 1 ≤ i.val → i.val < q →
      ∀ msg l, P msgU l → P msgU (upd i msg l))
    (himpQ : ∀ stNext msgU stEnd logEnd r, P msgU logEnd →
      Event (stEnd, logEnd) r = true → HitQ (stNext, msgU) r = true)
    (himpUnq : ∀ stEnd logEnd r, Event (stEnd, logEnd) r = true → HitUnq r = true) :
    ((ProbComp.eval (runSeqRounds body upd 0 q (by omega) st₀ log₀)).bind fun p =>
      (ProbComp.eval (finish p.1)).bind fun r => PMF.pure (Event p r)) true ≤
    (if hu : u.val < q then
      (ProbComp.eval (runSeqRounds body upd 0 u.val (by omega) st₀ log₀)).bind fun p =>
        (ProbComp.eval (body u p.1)).bind fun q' =>
          (ProbComp.eval (runSeqRounds body upd (u.val + 1) (q - 1 - u.val) (by omega)
            q'.1 logDummy)).bind fun p' =>
            (ProbComp.eval (finish p'.1)).bind fun r => PMF.pure (HitQ q' r)
    else
      (ProbComp.eval (runSeqRounds body upd 0 q (by omega) st₀ log₀)).bind fun p =>
        (ProbComp.eval (finish p.1)).bind fun r => PMF.pure (HitUnq r)) true := by
  by_cases hu : u.val < q
  · simp only [hu, ↓reduceDIte]
    rw [eval_runSeqRounds_split_at body upd hq hu st₀ log₀]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨stU, logU⟩ _ =>
      PMF.bind_apply_mono_on_support _ _ fun ⟨stNext, msgU⟩ _ => ?_
    conv_rhs => rw [eval_runSeqRounds_bind_fst (log₂ := upd u msgU logU)
      (f := fun stEnd => (ProbComp.eval (finish stEnd)).bind _)]
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨stEnd, logEnd⟩ hsupp =>
      PMF.bind_apply_mono_on_support _ _ fun r _ =>
        PMF.pure_bool_le fun hev => himpQ stNext msgU stEnd logEnd r
          (runSeqRounds_inv (fun i h1 h2 => hstep msgU i h1 (by omega)) hsupp (hinit msgU logU)) hev
  · simp only [hu, ↓reduceDIte]
    refine PMF.bind_apply_mono_on_support _ _ fun ⟨stEnd, logEnd⟩ _ =>
      PMF.bind_apply_mono_on_support _ _ fun r _ =>
        PMF.pure_bool_le (himpUnq stEnd logEnd r)

end Cslib.Crypto.Protocols.HashSig
