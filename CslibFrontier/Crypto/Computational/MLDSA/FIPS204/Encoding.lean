/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
public import CslibFrontier.Crypto.Computational.MLDSA.Signing
public import CslibFrontier.Crypto.Primitives.Hash.ExtendableOutput
public import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.Flatten
import Mathlib.Data.List.Flatten

/-!
# ML-DSA XOF interface, parameters, and byte encodings (FIPS 204)

Defines the FIPS 204 XOF pair (`Xofs`), standardized parameter levels (`Level`), coefficient
bit-packing, public-key and private-key byte encodings (Algorithms 17, 19, 22, 23, 24, 25), sparse
hint and signature byte encodings (Algorithms 20, 21, 26, 27), and message-representative /
commitment input encodings ([NISTFIPS204]).

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.Xofs`, `Xofs.shake`: abstract SHAKE128/SHAKE256 pair and its
  FIPS 202 instantiation.
* `Cslib.Crypto.MLDSA.FIPS204.Level`, `Level.params`, `digestBytes`, `hintLimit`: standardized
  ML-DSA-44/65/87 parameter levels and Table 1 byte widths.
* `Cslib.Crypto.MLDSA.FIPS204.packCoeffs`, `unpackCoeff`, `packSigned`, `unpackSigned`:
  fixed-width low-bit-first coefficient packing and signed-offset unpacking.
* `Cslib.Crypto.MLDSA.FIPS204.encodePublic`, `decodeRounded`, `publicKey`, `KeyPair`,
  `PrivateKey`, `PrivateKey.encode`, `decodePrivate`: public-key and private-key serialization
  and decoding.
* `Cslib.Crypto.MLDSA.FIPS204.Signature`, `hintEnd`, `hintRow`, `hintRows`, `encodeHint`,
  `unpackHint`, `sigDecode`, `encodeSignature`, `signatureBytes`, `registerBytes`: canonical
  hint and signature encoding, decoding, and digest-register conversion.
* `Cslib.Crypto.MLDSA.FIPS204.Xofs.representativeFromTr`, `Xofs.messageRepresentative`,
  `SharedDigest.OnCommitmentGrid`, `commitmentInput`, `unpackCommitment`,
  `Xofs.commitmentDigest`, `hintedCommitment`: message-representative and high-bit commitment
  inputs.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.unpackSigned_packSigned`: fixed-width signed-coefficient round trip.
* `Cslib.Crypto.MLDSA.FIPS204.short_of_decodePrivate`, `decodePrivate_encode`: Algorithm 24/25
  private-key secret-shortness soundness and round trip.
* `Cslib.Crypto.MLDSA.FIPS204.decode_encodePublic`, `highTerm_publicKey`: Algorithm 23
  (`pkDecode`) public-key decoding recovers the dilated high vector `2^13 t₁` and is invariant
  under rounding.
* `Cslib.Crypto.MLDSA.FIPS204.eq_of_sigDecode`, `sigDecode_encodeSignature`: canonical
  uniqueness and round-trip correctness for Algorithms 20, 21, 26, and 27.
* `Cslib.Crypto.MLDSA.FIPS204.unpackCommitment_input`, `eq_of_commitmentInput_eq`: high-bit
  commitment packing round trip and injectivity.

## Implementation notes

All fixed-width byte encodings share the single low-bit-first bit-packing normal form
`packCoeffs` / `unpackCoeff`, so round-trip proofs for signed vectors (`unpackSigned_packSigned`),
private keys (`decodePrivate_encode`), public keys (`decode_encodePublic`), signatures
(`sigDecode_encodeSignature`), and commitment high bits (`unpackCommitment_input`) all reduce to
`unpack_packCoeffs`. Sparse hint decoding (`unpackHint`) is characterized once through the
`Prop`-valued `HintSpec` structure (`unpackHint_eq_some_iff`), which both the round-trip proof
and canonical byte injectivity (`unpackHint_inj`) consume.

## References

* [NIST FIPS 204, *Module-Lattice-Based Digital Signature Standard*][NISTFIPS204],
  Table 1, Table 2, Algorithms 17, 19-27.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

/-! ### XOFs and parameter levels -/

/-- The two XOFs used by FIPS 204. Each SHAKE variant has a single raw-bit input space,
shared by key generation, signing, verification and external queries. -/
@[ext] structure Xofs where
  /-- The XOF used to expand the public matrix. -/
  h128 : ExtendableOutput
  /-- The XOF used for secret expansion, masks, message representatives and challenges. -/
  h256 : ExtendableOutput

/-- FIPS 202 instantiation of the two FIPS 204 XOFs. -/
@[expose] def Xofs.shake : Xofs :=
  let xof (layout : Keccak.SpongeLayout) : ExtendableOutput :=
    { read := Keccak.bitSponge layout [true, true, true, true]
      length_read := Keccak.length_bitSponge layout _
      take_read := fun x _ _ h => Keccak.take_bitSponge layout _ x h }
  ⟨xof Keccak.shake128Layout, xof Keccak.shake256Layout⟩

/-- SHAKE256 evaluation in the FIPS 202 instantiation uses the four-one domain-separation suffix. -/
@[simp] theorem shake_h256_read (word : List Bool) (n : ℕ) :
    Xofs.shake.h256.read word n =
      Keccak.bitSponge Keccak.shake256Layout [true, true, true, true] word n := rfl

/-- The parameter choices from FIPS 204, Table 1. -/
inductive Level where
  | mlDSA44 | mlDSA65 | mlDSA87
deriving DecidableEq

/-- Ring and shortness parameters for the selected standard parameter set. -/
abbrev Level.params (s : Level) : Params :=
  let p := match s with
    | .mlDSA44 => Params.mldsa44
    | .mlDSA65 => Params.mldsa65
    | .mlDSA87 => Params.mldsa87
  { p with n := 256, q := 8380417 }

/-- Each FIPS parameter set satisfies the ring, challenge and rounding conditions. -/
theorem Level.valid (s : Level) : s.params.Valid := by
  cases s
  · exact Params.valid_mldsa44
  · exact Params.valid_mldsa65
  · exact Params.valid_mldsa87

/-- Byte length of the commitment digest (FIPS 204, Table 1, `2λ` bits). -/
@[expose] def digestBytes : Level → ℕ
  | .mlDSA44 => 32 | .mlDSA65 => 48 | .mlDSA87 => 64

/-- Maximum Hamming weight of the complete hint vector (Table 1). -/
@[expose] def hintLimit : Level → ℕ
  | .mlDSA44 => 80 | .mlDSA65 => 55 | .mlDSA87 => 75

/-- A coefficient polynomial in the FIPS 204 negacyclic ring. -/
abbrev Poly := Fin 256 → ZMod 8380417

/-- The coefficient representation of the public module matrix for the selected parameter set. -/
abbrev PublicMatrix (s : Level) := Matrix (Fin s.params.k) (Fin s.params.ℓ) Poly

/-! ### Coefficient bit-packing -/

/-- Pack fixed-width nonnegative coefficients in row-major, low-bit-first order (truncating
each entry modulo `2 ^ width`). -/
@[expose] def packCoeffs {rows : ℕ} (width : ℕ) (coeff : Fin rows → Fin 256 → ℕ) : List Byte :=
  let bits := (List.finRange rows).flatMap fun i =>
    (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)
  (bits.toChunks 8).map Keccak.bitsToByteLE

/-- Extract an unsigned `width`-bit little-endian coefficient at flat index `index`
(zero-padding high bits when `bits.length < width * (index + 1)`). -/
@[expose] def unpackCoeff (bits : List Bool) (width index : ℕ) : ℕ :=
  BitString.lsbValue ((bits.drop (width * index)).take width)

/-- Fixed-width packing uses exactly 32 times the field width bytes per polynomial. -/
@[simp] theorem length_packCoeffs {rows width : ℕ} (coeff : Fin rows → Fin 256 → ℕ) :
    (packCoeffs width coeff).length = 32 * width * rows := by
  let bits := (List.finRange rows).flatMap fun i =>
    (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)
  have hlen : bits.length = rows * (256 * width) := by
    simp only [bits, List.length_flatMap, BitString.length_lowBits, List.map_const',
      List.length_finRange, List.sum_replicate_nat]
  have hdiv8 : 8 ∣ bits.length := hlen ▸ ⟨rows * (32 * width), by ring⟩
  have he := congrArg List.length (Keccak.bytesToBitsLE_toChunks hdiv8)
  rw [Keccak.length_bytesToBitsLE, hlen] at he
  change ((bits.toChunks 8).map Keccak.bitsToByteLE).length = _
  nlinarith

private theorem unpack_packCoeffs {rows width : ℕ} (coeff : Fin rows → Fin 256 → ℕ)
    (hc : ∀ i j, coeff i j < 2 ^ width) (i : Fin rows) (j : Fin 256) :
    unpackCoeff (Keccak.bytesToBitsLE (packCoeffs width coeff)) width (256 * i + j) =
      coeff i j := by
  -- Re-index the nested `(row, coeff)` bit table into a single flat list of width-`width` chunks.
  let flat : Fin (rows * 256) → List Bool := fun a =>
    BitString.lowBits width (coeff ⟨a / 256, by omega⟩ ⟨a % 256, by omega⟩)
  have hflat (a : Fin (rows * 256)) : (flat a).length = width := BitString.length_lowBits _ _
  have hbits : ((List.finRange rows).flatMap fun r => (List.finRange 256).flatMap
      fun c => BitString.lowBits width (coeff r c)) = (List.ofFn flat).flatten := by
    rw [List.ofFn_mul flat]
    simp only [List.flatMap_def, ← List.ofFn_eq_map, List.flatten_flatten, List.map_ofFn,
      Function.comp_def]
    congr 3
    funext a
    congr 2
    funext b
    simp [flat, Nat.mul_comm a.val 256, Nat.mul_add_div (by decide : 0 < 256),
      Nat.div_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt]
  have hlen : (List.ofFn flat).flatten.length = rows * 256 * width := by
    simp [List.length_flatten, Function.comp_def, hflat, mul_assoc]
  -- Extract the `(i, j)` slice using `listRow_flatten_ofFn` and decode its low-bit value.
  let idx : Fin (rows * 256) := ⟨256 * i.val + j.val, by omega⟩
  have hrow := BitString.listRow_flatten_ofFn flat hflat idx
  have hrem : width ≤ ((List.ofFn flat).flatten.drop (idx.val * width)).length := by
    rw [List.length_drop, hlen]
    exact Nat.le_sub_of_add_le' (by nlinarith [idx.isLt])
  rw [BitString.listRow, List.take_append_of_le_length hrem] at hrow
  have hchunk : 8 ∣ (List.ofFn flat).flatten.length := hlen ▸ ⟨rows * 32 * width, by ring⟩
  simp only [packCoeffs, hbits, Keccak.bytesToBitsLE_toChunks hchunk, unpackCoeff]
  rw [Nat.mul_comm width]
  change BitString.lsbValue (((List.ofFn flat).flatten.drop (idx.val * width)).take width) = _
  rw [hrow]
  simpa [flat, idx, Nat.mul_add_div (by decide : 0 < 256), Nat.mul_add_mod,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt] using BitString.lsbValue_lowBits (hc i j)

private theorem natCast_toNat_sub_valMinAbs {upper : ℕ} {z : ZMod 8380417}
    (h : 0 ≤ (upper : ℤ) - z.valMinAbs) :
    (((upper : ℤ) - z.valMinAbs).toNat : ZMod 8380417) = (upper : ZMod 8380417) - z := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  push_cast
  rfl

/-- Algorithms 17 and 24: pack signed coefficients as fixed-width offsets from their upper bound. -/
@[expose] def packSigned {rows : ℕ} (width upper : ℕ) (v : Fin rows → Poly) : List Byte :=
  packCoeffs width fun i j => ((upper : ℤ) - (v i j).valMinAbs).toNat

/-- Packing `rows` polynomials of `width`-bit signed coefficients yields `32 * width * rows`
bytes. -/
@[simp] theorem length_packSigned {rows : ℕ} (width upper : ℕ) (v : Fin rows → Poly) :
    (packSigned width upper v).length = 32 * width * rows :=
  length_packCoeffs ..

/-- Algorithm 19 (`BitUnpack`) reads fixed-width signed offsets from the first field in a byte
string. Array slices keep each coefficient lookup linear in its own width. -/
@[expose] def unpackSigned (rows width upper : ℕ) (bytes : List Byte) :
    Vector (Vector (ZMod 8380417) 256) rows :=
  let bits := (Keccak.bytesToBitsLE (bytes.take (32 * width * rows))).toArray
  Vector.ofFn fun i : Fin rows => Vector.ofFn fun j : Fin 256 =>
    let start := width * (256 * i.val + j.val)
    (upper : ZMod 8380417) - ↑(BitString.lsbValue (bits.extract start (start + width)).toList)

/-- The signed field round trip, even when other fields follow it in the input. -/
theorem unpackSigned_packSigned {rows width upper : ℕ} (v : Fin rows → Poly) (tail : List Byte)
    (hr : ∀ i j, 0 ≤ (upper : ℤ) - (v i j).valMinAbs ∧
      (upper : ℤ) - (v i j).valMinAbs < (2 ^ width : ℕ))
    (i : Fin rows) (j : Fin 256) :
    ((unpackSigned rows width upper (packSigned width upper v ++ tail)).get i).get j = v i j := by
  have hu := unpack_packCoeffs (width := width) (fun i j => ((upper : ℤ) - (v i j).valMinAbs).toNat)
    (fun i j => (Int.toNat_lt (hr i j).1).mpr (hr i j).2) i j
  have hlen : (packSigned width upper v).length = 32 * width * rows := length_packCoeffs ..
  unfold unpackSigned
  rw [Vector.get_ofFn, Vector.get_ofFn, ← hlen, List.take_left]
  simp only [Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]
  change (upper : ZMod 8380417) -
    ↑(unpackCoeff (Keccak.bytesToBitsLE (packSigned width upper v)) width (256 * i.val + j.val)) = _
  rw [packSigned, hu, natCast_toNat_sub_valMinAbs (hr i j).1, sub_sub_cancel]

/-! ### Key encodings and public-key decoding (Algorithms 22-25) -/

/-- Public-key bytes of Algorithm 6, lines 6–8: concatenate the matrix seed and the ten
high bits of each coefficient of the full public vector, in row and coefficient order. -/
@[expose] def encodePublic (s : Level) (rho : List Byte) (t : Fin s.params.k → Poly) : List Byte :=
  rho ++ packCoeffs 10 (fun i j => (power2Round 8380417 13 (t i j)).1.toNat)

/-- Algorithm 22 appends 320 bytes per rounded polynomial to the supplied matrix seed. -/
@[simp] theorem length_encodePublic (s : Level) (rho : List Byte) (t : Fin s.params.k → Poly) :
    (encodePublic s rho t).length = rho.length + 320 * s.params.k := by
  simp [encodePublic]

/-- The seed used to expand the matrix can be read from the published bytes. -/
@[simp] theorem take_encodePublic (s : Level) (rho : FixedBytes 32) (t : Fin s.params.k → Poly) :
    (encodePublic s rho.toList t).take 32 = rho.toList := by
  simp [encodePublic]

/-- Algorithm 6's two encoded output keys. -/
structure KeyPair where
  /-- The public key, including the matrix seed. -/
  publicKey : List Byte
  /-- The private key containing the signing seed, public-key hash and three short vectors. -/
  secretKey : List Byte

/-- The six fields of the FIPS 204 private-key encoding (Algorithms 24 and 25). -/
structure PrivateKey (s : Level) where
  /-- The seed for the public matrix. -/
  rho : List Byte
  /-- The secret signing seed. -/
  key : List Byte
  /-- The public-key hash. -/
  tr : List Byte
  /-- The short secret vector. -/
  s₁ : Fin s.params.ℓ → Poly
  /-- The short error vector. -/
  s₂ : Fin s.params.k → Poly
  /-- The low public vector from Power2Round. -/
  t₀ : Fin s.params.k → Poly

/-- Decodes the stored private-key fields from their fixed-width encodings following FIPS 204
Section 7.2 (Algorithms 24-25) and Table 1. While FIPS 204 Algorithm 25 (`skDecode`) itself does
not enforce `[-η, η]` bounds on malformed inputs, `decodePrivate` checks total byte length and
defensively enforces Algorithm 24's / Table 1's `[-η, η]` secret-key domain on `s₁` and `s₂`. -/
@[expose] def decodePrivate (s : Level) (bytes : List Byte) : Option (PrivateKey s) := do
  let width := (2 * s.params.η).log2 + 1
  let len₁ := 32 * width * s.params.ℓ
  let len₂ := 32 * width * s.params.k
  guard (bytes.length = 128 + len₁ + len₂ + 32 * 13 * s.params.k)
  let key := bytes.drop 32
  let tr := key.drop 32
  let first := tr.drop 64
  let second := first.drop len₁
  let low := second.drop len₂
  let s₁ := ringVectorCoeffs (unpackSigned _ width s.params.η first)
  let s₂ := ringVectorCoeffs (unpackSigned _ width s.params.η second)
  guard ((∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η) ∧
    (∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η))
  return ⟨bytes.take 32, key.take 32, tr.take 64, s₁, s₂,
    ringVectorCoeffs (unpackSigned _ 13 4096 low)⟩

/-- Unpack the 10-bit rounded public coefficient `(i, j)` from an encoded public key. -/
@[expose] def decodeRounded (s : Level) (bytes : List Byte) (i : Fin s.params.k) (j : Fin 256) :
    Fin 1024 :=
  Fin.ofNat 1024 (unpackCoeff (Keccak.bytesToBitsLE (bytes.drop 32)) 10 (256 * i.val + j.val))

/-- Decode the rounded public coefficients and lift them by the FIPS factor `2^13`. -/
@[expose] def publicKey (s : Level) (bytes : List Byte) (matrix : PublicMatrix s) :
    MLDSA.PublicKey s.params :=
  let t := Vector.ofFn fun i : Fin s.params.k => Vector.ofFn fun j : Fin 256 =>
    ((decodeRounded s bytes i j).val : ZMod 8380417) * 8192
  ⟨matrix, fun i j => t[i.val][j.val]⟩

/-- Public-key decoding retains the matrix obtained from the published seed. -/
@[simp] theorem publicKey_matrix (s : Level) (bytes : List Byte) (matrix : PublicMatrix s) :
    (publicKey s bytes matrix).A = matrix := by
  simp [publicKey]

private theorem highPart_range (r : ZMod 8380417) :
    0 ≤ (power2Round 8380417 13 r).1 ∧ (power2Round 8380417 13 r).1 < 1024 := by
  have h := power2Round_high_mul_add_low (d := 13) r
  have hlo := power2Round_low_mem_Ioc (by decide : 0 < 13) r
  have hr := r.val_lt
  change (power2Round 8380417 13 r).1 * 8192 + (power2Round 8380417 13 r).2 = (r.val : ℤ) at h
  change -4096 < (power2Round 8380417 13 r).2 ∧ (power2Round 8380417 13 r).2 ≤ 4096 at hlo
  omega

/-- Decoding the public-key bytes recovers the dilated high vector `2^13 t₁` coefficientwise,
including the upper endpoint 1023 in the ten-bit encoding. -/
theorem decode_encodePublic (s : Level) (rho : FixedBytes 32) (A : PublicMatrix s)
    (t : Fin s.params.k → Poly) :
    (publicKey s (encodePublic s rho.toList t) A).t = publicKeyHighTerm s.params 13 ⟨A, t⟩ := by
  funext i j
  have bounds (a b) := highPart_range (t a b)
  have hb (a b) : (power2Round 8380417 13 (t a b)).1.toNat < 1024 :=
    (Int.toNat_lt (bounds a b).1).mpr (bounds a b).2
  have hbits := unpack_packCoeffs (width := 10)
    (fun a b => (power2Round 8380417 13 (t a b)).1.toNat) hb i j
  unfold publicKey publicKeyHighTerm power2RoundVec
  simp only [Vector.getElem_ofFn, decodeRounded, encodePublic,
    List.drop_left' (FixedBytes.length_toList rho), hbits, Fin.val_ofNat, Nat.mod_eq_of_lt (hb i j)]
  rw [← Int.cast_natCast (R := ZMod 8380417), Int.toNat_of_nonneg (bounds i j).1]
  push_cast
  rfl

/-- A decoded public coefficient lies in `[0, 1023]`. Multiplication by `2^13` preserves the
canonical lift, so rounding this lifted key recovers exactly Algorithm 8's public term. -/
theorem highTerm_publicKey (s : Level) (bytes : List Byte) (matrix : PublicMatrix s) :
    publicKeyHighTerm s.params 13 (publicKey s bytes matrix) =
      (publicKey s bytes matrix).t := by
  funext i j
  simp only [publicKey, publicKeyHighTerm, power2RoundVec, Vector.getElem_ofFn]
  set v := decodeRounded s bytes i j
  have hval : ((v.val : ZMod 8380417) * 8192).val = v.val * 8192 := by
    change ((v.val : ZMod 8380417) * (8192 : ℕ)).val = v.val * 8192
    rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hzero : (8192 : ZMod (2 ^ 13)) = 0 := by decide
  have hrem : ((((v.val * 8192 : ℕ) : ℤ) : ZMod (2 ^ 13))).valMinAbs = 0 := by
    push_cast
    simp [hzero]
  simp only [power2Round, hval, hrem, sub_zero]
  push_cast
  norm_num

/-- Algorithm 24 encodes the private-key fields at their fixed FIPS bit widths. -/
@[expose] def PrivateKey.encode {s : Level} (v : PrivateKey s) : List Byte :=
  let width := (2 * s.params.η).log2 + 1
  v.rho ++ (v.key ++ (v.tr ++ (packSigned width s.params.η v.s₁ ++
    (packSigned width s.params.η v.s₂ ++ packSigned 13 4096 v.t₀))))

/-- Byte length of an encoded private key with valid seed, key, and hash lengths. -/
theorem PrivateKey.length_encode {s : Level} (w : PrivateKey s)
    (hr : w.rho.length = 32) (hk : w.key.length = 32) (ht : w.tr.length = 64) :
    w.encode.length = 128 +
      32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ +
      32 * ((2 * s.params.η).log2 + 1) * s.params.k + 32 * 13 * s.params.k := by
  simp only [PrivateKey.encode, List.length_append, hr, hk, ht, length_packSigned]
  lia

/-- Decoded seed, key and public-key hash lengths are bounded by their FIPS byte widths. -/
theorem lengths_of_decodePrivate {s : Level} {sk : PrivateKey s} {key : List Byte}
    (hd : decodePrivate s key = some sk) :
    sk.rho.length ≤ 32 ∧ sk.key.length ≤ 32 ∧ sk.tr.length ≤ 64 := by
  simp only [decodePrivate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq] at hd
  obtain ⟨_, _, _, _, rfl⟩ := hd
  simp only [List.length_take, inf_le_left, and_self]

/-- Every private key accepted by `decodePrivate` has `η`-short secret vectors `s₁` and `s₂`,
defensively enforcing the `[-η, η]` secret-key domain of FIPS 204 Table 1 and Section 7.2
(Algorithms 24-25; Algorithm 25 (`skDecode`) itself does not check `[-η, η]` on malformed
inputs). -/
theorem short_of_decodePrivate {s : Level} {sk : PrivateKey s} {bytes : List Byte}
    (hd : decodePrivate s bytes = some sk) :
    (∀ i j, |(sk.s₁ i j).valMinAbs| ≤ s.params.η) ∧
      (∀ i j, |(sk.s₂ i j).valMinAbs| ≤ s.params.η) := by
  simp only [decodePrivate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq] at hd
  obtain ⟨_, _, _, hshort, rfl⟩ := hd
  exact hshort

/-- Algorithms 24 and 25 round-trip every private key with valid seed/hash lengths, `η`-short
secret and error vectors `s₁` and `s₂`, and `Power2Round` low public vector `t₀`. -/
theorem decodePrivate_encode {s : Level} (v : PrivateKey s) (hr : v.rho.length = 32)
    (hk : v.key.length = 32) (ht : v.tr.length = 64)
    (h₁ : ∀ i j, |(v.s₁ i j).valMinAbs| ≤ s.params.η)
    (h₂ : ∀ i j, |(v.s₂ i j).valMinAbs| ≤ s.params.η)
    (h₀ : ∀ i j, -4096 < (v.t₀ i j).valMinAbs ∧ (v.t₀ i j).valMinAbs ≤ 4096) :
    decodePrivate s v.encode = some v := by
  let w := (2 * s.params.η).log2 + 1
  have hsmall : 2 * s.params.η < 2 ^ w := by cases s <;> decide
  have toOffset {z : ZMod 8380417} (hz : |z.valMinAbs| ≤ s.params.η) :
      0 ≤ (s.params.η : ℤ) - z.valMinAbs ∧ (s.params.η : ℤ) - z.valMinAbs < (2 ^ w : ℕ) := by
    obtain ⟨_, _⟩ := abs_le.mp hz
    omega
  have hfirst := List.drop_left'
    (l₂ := packSigned w s.params.η v.s₂ ++ packSigned 13 4096 v.t₀)
    (length_packSigned w s.params.η v.s₁)
  have hsecond := List.drop_left'
    (l₂ := packSigned 13 4096 v.t₀)
    (length_packSigned w s.params.η v.s₂)
  have hs₁ : ringVectorCoeffs (unpackSigned s.params.ℓ w s.params.η
      (packSigned w s.params.η v.s₁ ++
        (packSigned w s.params.η v.s₂ ++ packSigned 13 4096 v.t₀))) = v.s₁ :=
    funext₂ fun i j => unpackSigned_packSigned _ _ (fun i j => toOffset (h₁ i j)) i j
  have hs₂ : ringVectorCoeffs (unpackSigned s.params.k w s.params.η
      (packSigned w s.params.η v.s₂ ++ packSigned 13 4096 v.t₀)) = v.s₂ :=
    funext₂ fun i j => unpackSigned_packSigned _ _ (fun i j => toOffset (h₂ i j)) i j
  have ht₀ : ringVectorCoeffs (unpackSigned s.params.k 13 4096 (packSigned 13 4096 v.t₀)) =
      v.t₀ :=
    funext₂ fun i j => by
      simpa only [List.append_nil, ringVectorCoeffs] using
        unpackSigned_packSigned (width := 13) (upper := 4096) v.t₀ [] (fun i j => by
          have := h₀ i j
          omega) i j
  simp only [decodePrivate, v.length_encode hr hk ht, guard, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  rw [PrivateKey.encode, List.take_left' hr, List.drop_left' hr, List.take_left' hk,
    List.drop_left' hk, List.take_left' ht, List.drop_left' ht, hfirst, hsecond]
  dsimp only [w] at hs₁ hs₂
  rw [hs₁, hs₂, ht₀]
  simp only [h₁, h₂, implies_true, and_self, ↓reduceIte, Option.bind_some]

/-! ### Hints and signature encoding (Algorithms 20, 21, 26, and 27) -/

/-- The components of a FIPS 204 signature after Algorithm 27 has checked its encoding. -/
structure Signature (s : Level) where
  /-- The complete λ/4-byte commitment hash. -/
  digest : List Byte
  /-- The response polynomials decoded from their signed range. -/
  z : Fin s.params.ℓ → Poly
  /-- The decoded hint bits. -/
  h : Fin s.params.k → Fin 256 → Bool

/-- Cumulative byte endpoint after `i` hint rows (so row `i` slices
`[hintEnd ω bytes i, hintEnd ω bytes (i + 1))`) in a packed hint array of weight limit `ω`. -/
@[expose] def hintEnd (ω : ℕ) (bytes : List Byte) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ((bytes.drop ω)[i]?.getD 0).val

/-- Slice of packed hint indices for polynomial row `i`. -/
@[expose] def hintRow (ω : ℕ) (bytes : List Byte) (i : ℕ) : List Byte :=
  (bytes.drop (hintEnd ω bytes i)).take (hintEnd ω bytes (i + 1) - hintEnd ω bytes i)

/-- Algorithm 21 (`HintBitUnpack`) decoding of a `hintLimit s + s.params.k`-byte packed hint
vector, checking exact length, monotonicity, and zero padding. -/
@[expose] def unpackHint (s : Level) (bytes : List Byte) :
    Option (Fin s.params.k → Fin 256 → Bool) :=
  let endAt := hintEnd (hintLimit s) bytes
  let row := hintRow (hintLimit s) bytes
  if bytes.length == hintLimit s + s.params.k &&
      ((List.range s.params.k).all fun i =>
        decide (endAt i ≤ endAt (i + 1) ∧ endAt (i + 1) ≤ hintLimit s ∧
          (row i).Pairwise (· < ·))) &&
      ((bytes.take (hintLimit s)).drop (endAt s.params.k)).all (· == 0) then
    some fun i j => (row i.val).contains j
  else none

/-- Canonical Algorithm 21 validity conditions for a decoded sparse hint vector. -/
private structure HintSpec (s : Level) (bytes : List Byte)
    (h : Fin s.params.k → Fin 256 → Bool) : Prop where
  /-- Packed hint array has exact length `hintLimit s + s.params.k`. -/
  length_eq : bytes.length = hintLimit s + s.params.k
  /-- Row endpoints are monotone, stay within `hintLimit s`, and each row is strictly increasing. -/
  row_valid : ∀ i < s.params.k,
    hintEnd (hintLimit s) bytes i ≤ hintEnd (hintLimit s) bytes (i + 1) ∧
    hintEnd (hintLimit s) bytes (i + 1) ≤ hintLimit s ∧
    (hintRow (hintLimit s) bytes i).Pairwise (· < ·)
  /-- All unused hint slots after the final row endpoint are zero. -/
  padding_zero : ∀ u ∈ (bytes.take (hintLimit s)).drop (hintEnd (hintLimit s) bytes s.params.k),
    u = 0
  /-- Row membership reproduces every decoded hint bit. -/
  contains_eq : ∀ (i : Fin s.params.k) (j : Fin 256),
    (hintRow (hintLimit s) bytes i.val).contains j = h i j

private theorem unpackHint_eq_some_iff {s : Level} {bytes : List Byte}
    {h : Fin s.params.k → Fin 256 → Bool} :
    unpackHint s bytes = some h ↔ HintSpec s bytes h := by
  simp only [unpackHint, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨hl, hr⟩, hp⟩, he⟩ => ⟨hl, hr, hp, fun i j => congrFun (congrFun he i) j⟩,
    fun hs => ⟨⟨⟨hs.length_eq, hs.row_valid⟩, hs.padding_zero⟩, funext₂ hs.contains_eq⟩⟩

/-- List of nonzero bit positions per polynomial row in a hint vector. -/
@[expose] def hintRows {s : Level} (h : Fin s.params.k → Fin 256 → Bool) : List (List Byte) :=
  List.ofFn fun i => (List.finRange 256).filter (h i)

private theorem hintRows_weight {s : Level} (h : Fin s.params.k → Fin 256 → Bool) :
    (hintRows h).flatten.length = hintWeight s.params h := by
  simp [hintRows, List.length_flatten, Function.comp_def, List.sum_ofFn,
    ← List.countP_eq_length_filter, ← Fin.countP_eq_countP_map_finRange, hintWeight]

/-- Algorithm 20 (`HintBitPack`) encoding of a hint vector into `hintLimit s + s.params.k`
bytes when `hintWeight s.params h ≤ hintLimit s`. If `hintWeight s.params h > hintLimit s`,
zero padding saturates to `0` bytes (giving length `hintWeight s.params h + s.params.k`) and
row endpoints wrap modulo `256` at weight `≥ 256`. -/
@[expose] def encodeHint {s : Level} (h : Fin s.params.k → Fin 256 → Bool) : List Byte :=
  let rows := hintRows h
  let ends := List.ofFn fun i : Fin s.params.k =>
    Fin.ofNat 256 (rows.take (i.val + 1)).flatten.length
  rows.flatten ++ List.replicate (hintLimit s - rows.flatten.length) 0 ++ ends

private theorem length_encodeHint {s : Level} (h : Fin s.params.k → Fin 256 → Bool)
    (hw : hintWeight s.params h ≤ hintLimit s) :
    (encodeHint h).length = hintLimit s + s.params.k := by
  simp only [encodeHint, List.length_append, List.length_replicate, List.length_ofFn,
    hintRows_weight]
  omega

private theorem unpackHint_encodeHint {s : Level} (h : Fin s.params.k → Fin 256 → Bool)
    (hw : hintWeight s.params h ≤ hintLimit s) : unpackHint s (encodeHint h) = some h := by
  -- Establish cumulative row endpoints and row slices in `encodeHint h`.
  let rows := hintRows h
  let stop (i : ℕ) := (rows.take i).flatten.length
  let ends := List.ofFn fun i : Fin s.params.k => Fin.ofNat 256 (stop (i.val + 1))
  let pad := List.replicate (hintLimit s - rows.flatten.length) (0 : Byte)
  have lk : rows.length = s.params.k := List.length_ofFn ..
  have weight : rows.flatten.length ≤ hintLimit s := (hintRows_weight h) ▸ hw
  have bound (i : ℕ) : stop i ≤ hintLimit s :=
    le_trans (List.take_sublist i rows).flatten.length_le weight
  have hωlt : hintLimit s < 256 := by cases s <;> decide
  have used : (rows.flatten ++ pad).length = hintLimit s := by
    rw [List.length_append, List.length_replicate]
    omega
  have packed : encodeHint h = (rows.flatten ++ pad) ++ ends := rfl
  have stopEq (i : ℕ) (hi : i ≤ s.params.k) : hintEnd (hintLimit s) (encodeHint h) i = stop i := by
    cases i with
    | zero => rfl
    | succ i =>
      have hiEnds : i < ends.length := (List.length_ofFn ..).symm ▸ Nat.lt_of_succ_le hi
      rw [hintEnd, packed, List.drop_left' used, List.getElem?_eq_getElem hiEnds, Option.getD_some]
      simp [ends, Nat.mod_eq_of_lt (lt_of_le_of_lt (bound _) hωlt)]
  have rowEq (i : ℕ) (hi : i < s.params.k) :
      hintRow (hintLimit s) (encodeHint h) i = rows[i]'(lk ▸ hi) := by
    have hir : i < rows.length := lk ▸ hi
    have hdiff : stop (i + 1) - stop i = rows[i].length := by
      dsimp only [stop]
      rw [List.length_flatten_take_succ rows hir, Nat.add_sub_cancel_left]
    rw [hintRow, stopEq i (by omega), stopEq (i + 1) hi, hdiff, encodeHint, List.append_assoc,
      List.drop_append_of_le_length (List.take_sublist i rows).flatten.length_le,
      List.drop_flatten_take rows hir, List.append_assoc, List.take_left]
  -- Discharge the `HintSpec` obligations via `unpackHint_eq_some_iff`.
  rw [unpackHint_eq_some_iff]
  refine ⟨length_encodeHint h hw, fun i hi => ?_, fun u hu => ?_, fun i j => ?_⟩
  · have hir : i < rows.length := lk ▸ hi
    rw [stopEq i (by omega), stopEq (i + 1) hi, rowEq i hi]
    refine ⟨?_, bound _, by simpa [rows, hintRows] using (List.pairwise_lt_finRange 256).filter _⟩
    dsimp only [stop]
    rw [List.length_flatten_take_succ rows hir]
    exact Nat.le_add_right _ _
  · rw [stopEq s.params.k le_rfl, packed, List.take_left' used] at hu
    have hdrop : (rows.flatten ++ pad).drop (stop s.params.k) = pad := by
      dsimp only [stop]
      rw [← lk, List.take_length, List.drop_left]
    exact List.eq_of_mem_replicate (hdrop ▸ hu)
  · rw [rowEq i i.isLt]
    simp [rows, hintRows]

private theorem unpackHint_inj {s : Level} {a b : List Byte} {h : Fin s.params.k → Fin 256 → Bool}
    (ha : unpackHint s a = some h) (hb : unpackHint s b = some h) : a = b := by
  have sa := unpackHint_eq_some_iff.mp ha
  have sb := unpackHint_eq_some_iff.mp hb
  -- Strictly increasing hint rows with identical membership are equal.
  have rowEq (i : ℕ) (hi : i < s.params.k) :
      hintRow (hintLimit s) a i = hintRow (hintLimit s) b i :=
    (sa.row_valid i hi).2.2.eq_of_mem_iff (sb.row_valid i hi).2.2 fun u => iff_of_eq <| by
      simpa only [List.contains_eq_mem, decide_eq_true_eq] using
        congrArg (· = true) ((sa.contains_eq ⟨i, hi⟩ u).trans (sb.contains_eq ⟨i, hi⟩ u).symm)
  -- Induct on the row count to equate cumulative endpoints and active hint prefixes.
  have pref (n : ℕ) (hn : n ≤ s.params.k) :
      hintEnd (hintLimit s) a n = hintEnd (hintLimit s) b n ∧
      a.take (hintEnd (hintLimit s) a n) = b.take (hintEnd (hintLimit s) b n) := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      obtain ⟨prev, before⟩ := ih (by omega)
      obtain ⟨am, aw, _⟩ := sa.row_valid i hn
      obtain ⟨bm, bw, _⟩ := sb.row_valid i hn
      have lens := congrArg List.length (rowEq i hn)
      simp only [hintRow, List.length_take, List.length_drop, sa.length_eq, sb.length_eq] at lens
      refine ⟨by omega, ?_⟩
      rw [← Nat.add_sub_of_le am, List.take_add, ← Nat.add_sub_of_le bm, List.take_add]
      exact congrArg₂ (· ++ ·) before (rowEq i hn)
  -- Combine the active prefix, zero padding, and trailing row-end bytes.
  obtain ⟨lastEq, used⟩ := pref s.params.k le_rfl
  have hk : 0 < s.params.k := by cases s <;> decide
  have leω : hintEnd (hintLimit s) a s.params.k ≤ hintLimit s :=
    Nat.sub_add_cancel hk ▸ (sa.row_valid (s.params.k - 1) (by omega)).2.1
  have pads : (a.take (hintLimit s)).drop (hintEnd (hintLimit s) a s.params.k) =
      (b.take (hintLimit s)).drop (hintEnd (hintLimit s) b s.params.k) := by
    rw [List.eq_replicate_of_mem sa.padding_zero, List.eq_replicate_of_mem sb.padding_zero]
    simp [sa.length_eq, sb.length_eq, lastEq]
  have left : a.take (hintLimit s) = b.take (hintLimit s) := by
    rw [← List.take_append_drop (hintEnd (hintLimit s) a s.params.k) (a.take (hintLimit s)),
      ← List.take_append_drop (hintEnd (hintLimit s) b s.params.k) (b.take (hintLimit s))]
    simpa only [List.take_take, Nat.min_eq_left leω, Nat.min_eq_left (lastEq ▸ leω)] using
      congrArg₂ (· ++ ·) used pads
  have ends : a.drop (hintLimit s) = b.drop (hintLimit s) :=
    List.ext_getElem (by simp [sa.length_eq, sb.length_eq]) fun i hi hj => by
      have hik : i < s.params.k :=
        Nat.add_sub_cancel_left (hintLimit s) s.params.k ▸ sa.length_eq ▸ List.length_drop ▸ hi
      simpa only [hintEnd, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some, Fin.ext_iff] using (pref (i + 1) hik).1
  exact (List.take_append_drop (hintLimit s) a).symm.trans <|
    (congrArg₂ (· ++ ·) left ends).trans (List.take_append_drop (hintLimit s) b)

private theorem responseBytes_inj {s : Level} {x y : List Byte}
    (w : ℕ) (hw : w = s.params.γ₁.log2 + 1)
    (hx : 32 * w * s.params.ℓ ≤ x.length) (hy : 32 * w * s.params.ℓ ≤ y.length)
    (he : ∀ (i : Fin s.params.ℓ) (j : Fin 256),
      ((unpackCoeff (Keccak.bytesToBitsLE x) w (256 * i.val + j.val) : ℕ) : ZMod 8380417) =
        ↑(unpackCoeff (Keccak.bytesToBitsLE y) w (256 * i.val + j.val))) :
    x.take (32 * w * s.params.ℓ) = y.take (32 * w * s.params.ℓ) := by
  have hq : 2 ^ w ≤ 8380417 := hw ▸ by cases s <;> decide
  have len {l : List Byte} (hl : 32 * w * s.params.ℓ ≤ l.length) {u : ℕ}
      (hu : u < 256 * s.params.ℓ) :
      (((Keccak.bytesToBitsLE l).drop (w * u)).take w).length = w := by
    rw [List.length_take, List.length_drop, Keccak.length_bytesToBitsLE]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' (by nlinarith))
  have bound {l : List Byte} (hl : 32 * w * s.params.ℓ ≤ l.length) {u : ℕ}
      (hu : u < 256 * s.params.ℓ) : unpackCoeff (Keccak.bytesToBitsLE l) w u < 8380417 :=
    lt_of_lt_of_le (by simpa only [unpackCoeff, len hl hu] using
      BitString.lsbValue_lt (((Keccak.bytesToBitsLE l).drop (w * u)).take w)) hq
  have eqBlock {u : ℕ} (hu : u < 256 * s.params.ℓ) :
      ((Keccak.bytesToBitsLE x).drop (w * u)).take w =
        ((Keccak.bytesToBitsLE y).drop (w * u)).take w := by
    have valEq := congrArg ZMod.val
      (he ⟨u / 256, Nat.div_lt_of_lt_mul hu⟩ ⟨u % 256, Nat.mod_lt _ (by decide)⟩)
    rw [Nat.div_add_mod u 256, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (bound hx hu), Nat.mod_eq_of_lt (bound hy hu)] at valEq
    exact BitString.lsbValue_injective ((len hx hu).trans (len hy hu).symm) valEq
  have words (n' : ℕ) (hn' : n' ≤ 256 * s.params.ℓ) :
      (Keccak.bytesToBitsLE x).take (w * n') = (Keccak.bytesToBitsLE y).take (w * n') := by
    induction n' with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ, List.take_add, List.take_add, ih (by omega), eqBlock hn']
  have hbits : 8 * (32 * w * s.params.ℓ) = w * (256 * s.params.ℓ) := by ring
  apply Keccak.bytesToBitsLE_injective
  rw [Keccak.bytesToBitsLE_take, Keccak.bytesToBitsLE_take, hbits]
  exact words (256 * s.params.ℓ) le_rfl

/-- Algorithm 27, including the prescribed total length, increasing hint indices within each
row, monotone row ends, the hint-weight bound, and zero padding (Algorithm 21). -/
@[expose] def sigDecode (s : Level) (bytes : List Byte) : Option (Signature s) := do
  let width := s.params.γ₁.log2 + 1
  let hintOffset := digestBytes s + 32 * width * s.params.ℓ
  guard (bytes.length == hintOffset + hintLimit s + s.params.k)
  let hints ← unpackHint s (bytes.drop hintOffset)
  let bits := Keccak.bytesToBitsLE (bytes.drop (digestBytes s))
  let response := Vector.ofFn fun i : Fin s.params.ℓ => Vector.ofFn fun j : Fin 256 =>
    (s.params.γ₁ : ZMod 8380417) - ↑(unpackCoeff bits width (256 * i.val + j.val))
  return ⟨bytes.take (digestBytes s), fun i j => response[i.val][j.val], hints⟩

/-- Decoded components of a valid FIPS 204 signature byte string. -/
private structure SigDecodeSpec (s : Level) (x : List Byte) (σ : Signature s) : Prop where
  /-- Total signature byte length matches Table 2. -/
  length_eq : x.length =
    digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k
  /-- The leading bytes are the commitment digest. -/
  take_digest : x.take (digestBytes s) = σ.digest
  /-- The trailing bytes decode canonically to the hint vector. -/
  unpackHint_eq :
    unpackHint s (x.drop (digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ)) = some σ.h
  /-- Each signed response coefficient matches its packed offset. -/
  coeff_eq : ∀ (i : Fin s.params.ℓ) (j : Fin 256),
    (s.params.γ₁ : ZMod 8380417) -
      ↑(unpackCoeff (Keccak.bytesToBitsLE (x.drop (digestBytes s))) (s.params.γ₁.log2 + 1)
        (256 * i.val + j.val)) = σ.z i j

private theorem sigDecode_parts {s : Level} {x : List Byte} {σ : Signature s}
    (hx : sigDecode s x = some σ) : SigDecodeSpec s x σ := by
  simp only [sigDecode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    beq_iff_eq, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨_, hl, _, hh, rfl⟩ := hx
  exact ⟨hl, rfl, hh, fun i j => by simp⟩

/-- The commitment digest occupies the first bytes of a successfully decoded signature. -/
theorem digest_of_sigDecode {s : Level} {x : List Byte} {σ : Signature s}
    (hx : sigDecode s x = some σ) : x.take (digestBytes s) = σ.digest :=
  (sigDecode_parts hx).take_digest

/-- A successfully decoded signature carries a digest of the parameter set's exact byte length. -/
theorem length_digest_of_sigDecode {s : Level} {x : List Byte} {σ : Signature s}
    (hx : sigDecode s x = some σ) : σ.digest.length = digestBytes s := by
  have parts := sigDecode_parts hx
  rw [← parts.take_digest, List.length_take, parts.length_eq]
  exact Nat.min_eq_left (by lia)

/-- FIPS 204 Algorithms 21 and 27 give each successfully decoded signature exactly one byte
representation. The hint rows determine their cumulative ends and their zero padding. -/
theorem eq_of_sigDecode {s : Level} {a b : List Byte} {σ : Signature s}
    (ha : sigDecode s a = some σ) (hb : sigDecode s b = some σ) : a = b := by
  obtain ⟨la, da, ha', za⟩ := sigDecode_parts ha
  obtain ⟨lb, db, hb', zb⟩ := sigDecode_parts hb
  let t := digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ
  have hints := unpackHint_inj ha' hb'
  have resp := responseBytes_inj (x := a.drop (digestBytes s)) (y := b.drop (digestBytes s))
    (s.params.γ₁.log2 + 1) rfl (by simp [la, Nat.add_assoc]) (by simp [lb, Nat.add_assoc])
    (fun i j => sub_right_inj.mp ((za i j).trans (zb i j).symm))
  have hdr : a.take t = b.take t := by
    rw [List.take_add, List.take_add, da.trans db.symm, resp]
  exact (List.take_append_drop t a).symm.trans <|
    (congrArg₂ (· ++ ·) hdr hints).trans (List.take_append_drop t b)

/-- Consecutive little-endian bytes in a commitment digest register. -/
@[expose] def registerBytes (s : Level) (d : BitString (8 * digestBytes s)) : List Byte :=
  ((Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm d).toList

/-- A coherent commitment digest register supplies exactly the required number of bytes. -/
@[simp] theorem length_registerBytes (s : Level) (d : BitString (8 * digestBytes s)) :
    (registerBytes s d).length = digestBytes s := by
  simp [registerBytes]

/-- A literal digest of the prescribed length round-trips through the XOR register. -/
theorem registerBytes_ofList (s : Level) (bytes : List Byte) (h : bytes.length = digestBytes s) :
    registerBytes s (BitString.ofList (8 * digestBytes s) (Keccak.bytesToBitsLE bytes)) =
      bytes := by
  obtain ⟨v, rfl⟩ := FixedBytes.exists_toList h
  rw [← Keccak.ofFn_fixedBytesEquivBitsLE, BitString.ofList_ofFn]
  simp [registerBytes]

/-- Algorithm 26 serializes the commitment digest, signed response and sparse hint. -/
@[expose] def encodeSignature (s : Level) (σ : Signature s) : List Byte :=
  σ.digest ++ packSigned (s.params.γ₁.log2 + 1) s.params.γ₁ σ.z ++ encodeHint σ.h

/-- The leading `digestBytes s` bytes of an encoded signature recover its commitment digest. -/
theorem take_encodeSignature (s : Level) (σ : Signature s) (hd : σ.digest.length = digestBytes s) :
    (encodeSignature s σ).take (digestBytes s) = σ.digest := by
  rw [encodeSignature, List.append_assoc, List.take_left' hd]

/-- Length in bytes of an encoded signature (FIPS 204, Table 2). -/
@[expose] def signatureBytes (s : Level) : ℕ :=
  digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k

/-- Encoding a signature satisfying the hint and digest bounds has its prescribed length. -/
theorem length_encodeSignature (s : Level) (σ : Signature s)
    (hd : σ.digest.length = digestBytes s) (hh : hintWeight s.params σ.h ≤ hintLimit s) :
    (encodeSignature s σ).length = signatureBytes s := by
  simp [encodeSignature, signatureBytes, hd, length_encodeHint σ.h hh, Nat.add_assoc]

private theorem unpackCoeff_append_left {a b : List Byte} {w idx : ℕ}
    (h : w * (idx + 1) ≤ 8 * a.length) :
    unpackCoeff (Keccak.bytesToBitsLE (a ++ b)) w idx =
      unpackCoeff (Keccak.bytesToBitsLE a) w idx := by
  have hlen : (a.flatMap Keccak.byteBitsLE).length = 8 * a.length := Keccak.length_bytesToBitsLE a
  have htake : w ≤ ((a.flatMap Keccak.byteBitsLE).drop (w * idx)).length := by
    rw [List.length_drop, hlen]
    exact Nat.le_sub_of_add_le' (by nlinarith)
  simp only [unpackCoeff, Keccak.bytesToBitsLE, List.flatMap_append]
  rw [List.drop_append_of_le_length (by nlinarith), List.take_append_of_le_length htake]

/-- Algorithms 26 and 27 round-trip every signature with the prescribed digest length,
an accepted response norm, and at most `ω` hint bits. -/
theorem sigDecode_encodeSignature (s : Level) (σ : Signature s)
    (hd : σ.digest.length = digestBytes s) (hz : ResponseShort s.params σ.z)
    (hh : hintWeight s.params σ.h ≤ hintLimit s) :
    sigDecode s (encodeSignature s σ) = some σ := by
  -- Identify the total encoded length and the trailing hint slice.
  let w := s.params.γ₁.log2 + 1
  let resp := packSigned w s.params.γ₁ σ.z
  have plen : resp.length = 32 * w * s.params.ℓ := length_packSigned ..
  have len := length_encodeSignature s σ hd hh
  have tail : (encodeSignature s σ).drop (digestBytes s + 32 * w * s.params.ℓ) =
      encodeHint σ.h :=
    List.drop_left' (by simp [hd, w])
  -- Bound the shifted response offsets and verify each decoded response coefficient.
  have hpow : 2 ^ w = 2 * s.params.γ₁ := by cases s <;> decide
  have bounds (i j) : 0 ≤ (s.params.γ₁ : ℤ) - (σ.z i j).valMinAbs ∧
      (s.params.γ₁ : ℤ) - (σ.z i j).valMinAbs < (2 ^ w : ℕ) := by
    obtain ⟨_, _⟩ := abs_lt.mp (hz i j)
    lia
  have coeff (i : Fin s.params.ℓ) (j : Fin 256) :
      (s.params.γ₁ : ZMod 8380417) -
        ↑(unpackCoeff (Keccak.bytesToBitsLE (resp ++ encodeHint σ.h)) w
          (256 * i.val + j.val)) = σ.z i j := by
    rw [unpackCoeff_append_left (by nlinarith [i.isLt, j.isLt, plen])]
    dsimp only [resp, packSigned]
    rw [unpack_packCoeffs _ fun i j => (Int.toNat_lt (bounds i j).1).mpr (bounds i j).2,
      natCast_toNat_sub_valMinAbs (bounds i j).1, sub_sub_cancel]
  -- Evaluate `sigDecode` on `encodeSignature s σ` using the length, hint, and coefficient lemmas.
  dsimp only [sigDecode]
  rw [len, signatureBytes, tail, unpackHint_encodeHint σ.h hh, encodeSignature, List.append_assoc,
    List.take_left' hd, List.drop_left' hd]
  simp only [BEq.rfl, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  congr 1
  cases σ
  simp only [Signature.mk.injEq, true_and, and_true]
  exact funext₂ fun i j => by simpa only [Vector.getElem_ofFn] using coeff i j

/-! ### Message representatives and commitment inputs -/

/-- The raw SHAKE256 input for the message representative, with its public-key hash prefix. -/
@[expose] def representativeInput (tr : List Byte) (formatted : List Bool) : List Bool :=
  Keccak.bytesToBitsLE tr ++ formatted

/-- The 64-byte representative of a formatted bit string given the public-key hash `tr`. -/
@[expose] def Xofs.representativeFromTr (H : Xofs) (tr : List Byte) (formatted : List Bool) :
    List Bool :=
  Keccak.bytesToBitsLE (H.h256.read (representativeInput tr formatted) 64)

/-- FIPS 202 specialization of `Xofs.representativeFromTr`. -/
abbrev representativeFromTr := Xofs.representativeFromTr Xofs.shake

/-- The message representative fits exactly in the 512-bit measured register. -/
@[simp] theorem length_representativeFromTr {H : Xofs} (tr : List Byte) (formatted : List Bool) :
    (H.representativeFromTr tr formatted).length = 512 := by
  rw [Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, H.h256.length_read]

/-- SHAKE256 on `BytesToBits(H(pk,64)) || M'`. In particular a formatted message may end
between two byte boundaries (Algorithm 8, lines 6–7). -/
@[expose] def Xofs.messageRepresentative (H : Xofs) (pk : List Byte)
    (formatted : List Bool) : List Bool :=
  H.representativeFromTr (H.h256.readBytes pk 64) formatted

/-- FIPS 202 specialization of `Xofs.messageRepresentative`. -/
abbrev messageRepresentative := Xofs.messageRepresentative Xofs.shake

namespace SharedDigest

/-- A module product on the canonical FIPS commitment grid is determined by its high bits. -/
@[expose] def OnCommitmentGrid (s : Level) (v : Fin s.params.k → Poly) : Prop :=
  ∀ i j, v i j = ((highBitsVec s.params v i j * (2 * s.params.γ₂ : ℕ) : ℤ) : ZMod 8380417)

instance (s : Level) (v : Fin s.params.k → Poly) : Decidable (OnCommitmentGrid s v) :=
  inferInstanceAs
    (Decidable (∀ i j, v i j = ((highBitsVec s.params v i j * (2 * s.params.γ₂ : ℕ) : ℤ) :
      ZMod 8380417)))

end SharedDigest

/-- SHAKE256 input in Algorithm 8, line 12, including the message representative and
the fixed-width packing of the recovered high bits. -/
@[expose] def commitmentInput (s : Level) (w : Fin s.params.k → Fin 256 → ℤ) (μ : List Bool) :
    List Bool :=
  let width := ((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1
  μ ++ Keccak.bytesToBitsLE (packCoeffs width fun i j => (w i j).toNat)

/-- Bit length of the 512-bit representative followed by FIPS 204's packed high bits.
It is 6656 at ML-DSA-44 and -65, and 8704 at ML-DSA-87. -/
@[expose] def Level.commitmentInputBits (s : Level) : ℕ :=
  512 + 8 * (32 * (((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1) * s.params.k)

/-- Packing a commitment after a full message representative has the parameter-set bit width. -/
theorem commitmentInput_length (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    {μ : List Bool} (hμ : μ.length = 512) :
    (commitmentInput s w μ).length = s.commitmentInputBits := by
  simp only [commitmentInput, List.length_append, hμ, Keccak.length_bytesToBitsLE,
    Level.commitmentInputBits]
  exact congrArg (fun n => 512 + 8 * n)
    (length_packCoeffs (rows := s.params.k) (width := _) fun i j => (w i j).toNat)

/-- The message representative occupies the prefix of the Algorithm 8 preimage. -/
theorem take_commitmentInput (s : Level) (w : Fin s.params.k → Fin 256 → ℤ) (μ : List Bool) :
    (commitmentInput s w μ).take μ.length = μ := by
  simp [commitmentInput]

/-- Replacing the message prefix of a commitment input yields the commitment input for the new
representative. -/
theorem append_drop_commitmentInput (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    (μ₁ μ₂ : List Bool) :
    μ₂ ++ (commitmentInput s w μ₁).drop μ₁.length = commitmentInput s w μ₂ := by
  simp [commitmentInput]

/-- Read the packed high-bit coefficients after a message prefix of the given bit length. -/
@[expose] def unpackCommitment (s : Level) (prefixLength : ℕ) (raw : List Bool) :
    Fin s.params.k → Fin 256 → ℤ := fun i j =>
  unpackCoeff (raw.drop prefixLength) (((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1)
    (256 * i.val + j.val)

/-- The two SHAKE256 inputs in the FIPS challenge computation have different lengths:
the 512-bit message representative is followed by a nonempty packed commitment, whereas the
digest seed for Algorithm 29 occupies at most 512 bits. -/
theorem commitmentInput_ne_digestInput {s : Level} (w : Fin s.params.k → Fin 256 → ℤ)
    {μ : List Bool} (hμ : μ.length = 512) {d : List Byte} (hd : d.length = digestBytes s) :
    commitmentInput s w μ ≠ Keccak.bytesToBitsLE d := by
  intro he
  have h := congrArg List.length he
  simp only [commitmentInput, List.length_append, hμ, Keccak.length_bytesToBitsLE, hd] at h
  rw [length_packCoeffs] at h
  cases s <;> revert h <;> decide

/-- Unpacking the canonical FIPS address recovers each bounded high-bit coefficient. -/
theorem unpackCommitment_input {s : Level} {w : Fin s.params.k → Fin 256 → ℤ} (μ : List Bool)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j < (((s.params.q - 1) / (2 * s.params.γ₂) : ℕ) : ℤ)) :
    unpackCommitment s μ.length (commitmentInput s w μ) = w := by
  have hsize :
      (s.params.q - 1) / (2 * s.params.γ₂) ≤
        2 ^ (((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1) := by
    cases s <;> decide
  have hstrict (i j) :
      (w i j).toNat < 2 ^ (((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1) :=
    (Int.toNat_lt (hw i j).1).mpr (lt_of_lt_of_le (hw i j).2 (Nat.cast_le.mpr hsize))
  funext i j
  simp only [unpackCommitment, commitmentInput, List.drop_left]
  rw [unpack_packCoeffs _ hstrict, Int.toNat_of_nonneg (hw i j).1]

/-- Fixed-width packing distinguishes all high-bit vectors in the range of UseHint. -/
theorem eq_of_commitmentInput_eq {s : Level} {w v : Fin s.params.k → Fin 256 → ℤ} {μ : List Bool}
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j < (((s.params.q - 1) / (2 * s.params.γ₂) : ℕ) : ℤ))
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j < (((s.params.q - 1) / (2 * s.params.γ₂) : ℕ) : ℤ))
    (he : commitmentInput s w μ = commitmentInput s v μ) : w = v := by
  simpa only [unpackCommitment_input μ hw, unpackCommitment_input μ hv] using
    congrArg (unpackCommitment s μ.length) he

/-- The full FIPS hash of the message representative and packed reconstructed commitment. -/
@[expose] def Xofs.commitmentDigest (H : Xofs) (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    (μ : List Bool) : List Byte :=
  H.h256.read (commitmentInput s w μ) (digestBytes s)

/-- FIPS 202 specialization of `Xofs.commitmentDigest`. -/
abbrev commitmentDigest := Xofs.commitmentDigest Xofs.shake

/-- The commitment hash has the parameter set's exact digest length. -/
@[simp] theorem length_commitmentDigest {H : Xofs} (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    (μ : List Bool) : (H.commitmentDigest s w μ).length = digestBytes s :=
  H.h256.length_read ..

/-- Algorithm 8 reconstructs the high commitment from the public key, response, hint and
expanded challenge. -/
@[expose] def hintedCommitment (s : Level) (pk : MLDSA.PublicKey s.params)
    (σ : Signature s) (c : Poly) : Fin s.params.k → Fin 256 → ℤ :=
  fun i => useHintVec s.params.q s.params.γ₂ (σ.h i)
    (moduleSISMap pk.A σ.z i - negacyclicMul c (pk.t i))

end Cslib.Crypto.MLDSA.FIPS204
