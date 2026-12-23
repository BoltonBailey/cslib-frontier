/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Big-endian byte encodings, decoders, and polynomial-time lowerings

Bridges executable byte representations (`Cslib.Crypto.Byte`, `UInt8`, `Cslib.Crypto.FixedBytes n`,
`List Cslib.Crypto.Byte`, `List UInt8`, and `ByteArray`) to multitape Turing-machine bit strings
(`List Bool`), following the big-endian within-byte bit order of
`CslibFrontier.Crypto.Primitives.ByteString` (`Cslib.Crypto.byteBitsBE` and
`Cslib.Crypto.bytesToBitsBE`). Together with `Encodings.BitVec`, this supplies the executable-to-TM
bridge for polynomial-time efficiency witnesses on cryptographic reductions and byte-oriented
protocols (#5293, #18171).

All six encodings are raw (unframed) big-endian bit streams: each byte occupies exactly `8` bits
most-significant-bit-first, so `encByte b` and `encUInt8 u` have length `8`, `encFixedBytes n x`
has length `8 * n`, `encByteList xs` and `encUInt8List xs` have length `8 * xs.length`, and
`encByteArray a` has length `8 * a.size`. Because `Turing.MultiTapeTM.encBitVec 8` is LSB-first,
the bridge to `BitVec 8` reverses each 8-bit chunk (`encByte_eq_reverse_encBitVec`,
`encUInt8_eq_reverse_encBitVec`).

Each type receives exact length and round-trip equations (`@[simp, scoped grind =]`), a total
`Turing.MultiTapeTM.Decoder` (directly usable in `dec_structure` and `dec_enc%`), a strict optional
decoder (`dec*`), `ListEncoding` / `SizedListEncoding` instances for `encByteList` and
`encUInt8List`, and `@[fun_prop]` / `@[program_certificate]` polynomial-time certificates for
conversions, bitwise operations, concatenation, slicing, and indexing.

## Main definitions

* `Turing.MultiTapeTM.byteEquivUInt8`: computable equivalence between `Cslib.Crypto.Byte` and
  `UInt8`.
* `Turing.MultiTapeTM.encByte`, `Turing.MultiTapeTM.encUInt8`, `Turing.MultiTapeTM.encFixedBytes`,
  `Turing.MultiTapeTM.encByteList`, `Turing.MultiTapeTM.encUInt8List`,
  `Turing.MultiTapeTM.encByteArray`: raw big-endian MultiTapeTM encodings.
* `Turing.MultiTapeTM.decByte`, `Turing.MultiTapeTM.decUInt8`, `Turing.MultiTapeTM.decFixedBytes`,
  `Turing.MultiTapeTM.decByteList`, `Turing.MultiTapeTM.decUInt8List`,
  `Turing.MultiTapeTM.decByteArray`: strict optional decoders inverting each encoding.
* `Turing.MultiTapeTM.Decoder.byte`, `Turing.MultiTapeTM.Decoder.uint8`,
  `Turing.MultiTapeTM.Decoder.fixedBytes`, `Turing.MultiTapeTM.Decoder.byteList`,
  `Turing.MultiTapeTM.Decoder.uint8List`, `Turing.MultiTapeTM.Decoder.byteArray`: total
  polynomial-time decoders for `dec_structure` and `dec_enc%`.

## Main results

* `Turing.MultiTapeTM.length_encByte`, `Turing.MultiTapeTM.length_encUInt8`,
  `Turing.MultiTapeTM.length_encFixedBytes`, `Turing.MultiTapeTM.length_encByteList`,
  `Turing.MultiTapeTM.length_encUInt8List`, `Turing.MultiTapeTM.length_encByteArray`: exact bit
  lengths.
* `Turing.MultiTapeTM.decByte_eq_some_iff`, `Turing.MultiTapeTM.decUInt8_eq_some_iff`,
  `Turing.MultiTapeTM.decFixedBytes_eq_some_iff`, `Turing.MultiTapeTM.decByteList_eq_some_iff`,
  `Turing.MultiTapeTM.decUInt8List_eq_some_iff`, `Turing.MultiTapeTM.decByteArray_eq_some_iff`:
  exact image characterizations of the strict decoders.
* `Turing.MultiTapeTM.encByte_eq_reverse_encBitVec`,
  `Turing.MultiTapeTM.encUInt8_eq_reverse_encBitVec`: endianness bridge between big-endian bytes
  and LSB-first `BitVec 8`.
* `Turing.MultiTapeTM.encByteList_zipWith_xor`: pointwise XOR on byte lists zips their big-endian
  bit encodings with `Bool.xor`.
* `Turing.MultiTapeTM.ComputableInPolyTime.byteListToFramed`,
  `Turing.MultiTapeTM.ComputableInPolyTime.framedToByteList`: polynomial-time conversion between
  raw `encByteList` and framed `encList encByte`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Crypto

/-! ### Equivalence between `Byte` and `UInt8` -/

/-- Computable equivalence between `Cslib.Crypto.Byte` (`Fin (2 ^ 8)`) and `UInt8`. -/
@[expose] def byteEquivUInt8 : Byte ≃ UInt8 where
  toFun b := UInt8.ofNat b.val
  invFun u := ⟨u.toNat, u.toNat_lt⟩
  left_inv b := Fin.ext (by simp)
  right_inv u := UInt8.ofNat_toNat

/-! ### Auxiliary big-endian byte-stream lemmas -/

private theorem bytesToBitsBE_eq_flatMap : ∀ xs : List Byte,
    bytesToBitsBE xs = xs.flatMap byteBitsBE
  | [] => rfl
  | b :: xs => by simp only [bytesToBitsBE, List.flatMap_cons, bytesToBitsBE_eq_flatMap xs]

/-! ### `Cslib.Crypto.Byte` encoding and decoders -/

/-- Encode a byte `Cslib.Crypto.Byte` as its raw 8 big-endian bits (`Cslib.Crypto.byteBitsBE`),
without framing. -/
@[expose] def encByte : Byte ↪ List Bool :=
  ⟨byteBitsBE, fun _ _ h => by
    simpa only [byteOfBitsBE_byteBitsBE] using congrArg byteOfBitsBE h⟩

/-- Unfold `encByte b` to `Cslib.Crypto.byteBitsBE b`. -/
theorem encByte_apply (b : Byte) : encByte b = byteBitsBE b := rfl

/-- Every encoded byte has exact bit length `8`. -/
@[simp, scoped grind =]
theorem length_encByte (b : Byte) : (encByte b).length = 8 :=
  Cslib.BitString.length_binaryWord b.isLt

/-- Big-endian `encByte b` is the exact bit-reversal of LSB-first `encBitVec 8 (BitVec.ofFin b)`. -/
theorem encByte_eq_reverse_encBitVec (b : Byte) :
    encByte b = (encBitVec 8 (BitVec.ofFin b)).reverse := by
  rw [show BitVec.ofFin b = BitVec.ofNat 8 b.val from BitVec.eq_of_toNat_eq (by simp),
    encBitVec_ofNat, ← Cslib.BitString.binaryWord_reverse_eq_lowBits b.isLt, List.reverse_reverse]
  rfl

/-- Bitwise XOR on `Byte` zips `encByte` with `Bool.xor`. -/
@[scoped grind =]
theorem encByte_xor (a b : Byte) :
    encByte (a ^^^ b) = (encByte a).zipWith Bool.xor (encByte b) := by
  have h : BitVec.ofFin (a ^^^ b) = BitVec.ofFin a ^^^ BitVec.ofFin b :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt))
  simp only [encByte_eq_reverse_encBitVec, h, encBitVec_xor]
  exact List.reverse_zipWith (by simp)

/-- Bitwise AND on `Byte` zips `encByte` with `Bool.and`. -/
@[scoped grind =]
theorem encByte_and (a b : Byte) :
    encByte (a &&& b) = (encByte a).zipWith Bool.and (encByte b) := by
  have h : BitVec.ofFin (a &&& b) = BitVec.ofFin a &&& BitVec.ofFin b :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Nat.and_lt_two_pow a.val b.isLt))
  simp only [encByte_eq_reverse_encBitVec, h, encBitVec_and]
  exact List.reverse_zipWith (by simp)

/-- Bitwise OR on `Byte` zips `encByte` with `Bool.or`. -/
@[scoped grind =]
theorem encByte_or (a b : Byte) :
    encByte (a ||| b) = (encByte a).zipWith Bool.or (encByte b) := by
  have h : BitVec.ofFin (a ||| b) = BitVec.ofFin a ||| BitVec.ofFin b :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt))
  simp only [encByte_eq_reverse_encBitVec, h, encBitVec_or]
  exact List.reverse_zipWith (by simp)

/-- Strict optional decoder for `encByte`: accepts exact 8-bit big-endian words and returns `none`
on any other length. -/
@[expose] def decByte (w : List Bool) : Option Byte :=
  if w.length = 8 then some (byteOfBitsBE w) else none

/-- Decoding an encoded `Byte` recovers it. -/
@[simp, scoped grind =]
theorem decByte_encByte (b : Byte) : decByte (encByte b) = some b := by
  rw [decByte, length_encByte, ite_eq_left rfl, encByte_apply, byteOfBitsBE_byteBitsBE]

/-- `decByte w = some b` holds if and only if `w = encByte b`. -/
@[simp, scoped grind =]
theorem decByte_eq_some_iff (w : List Bool) (b : Byte) :
    decByte w = some b ↔ w = encByte b := by
  grind [decByte, encByte_apply, byteBitsBE_byteOfBitsBE, byteOfBitsBE_byteBitsBE]

/-- `decByte w` fails if and only if `w.length ≠ 8`. -/
@[simp, scoped grind =]
theorem decByte_eq_none_iff (w : List Bool) : decByte w = none ↔ w.length ≠ 8 := by
  simp only [decByte, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- `decByte w` succeeds if and only if `w.length = 8`. -/
@[simp, scoped grind =]
theorem decByte_isSome_iff (w : List Bool) : (decByte w).isSome ↔ w.length = 8 := by
  simp only [Option.isSome_iff_ne_none, ne_eq, decByte_eq_none_iff, not_not]

/-- Total polynomial-time decoder for `encByte`, right-padding short words with `false` to 8 bits
and ignoring trailing bits beyond 8. Compatible with `dec_structure` and `dec_enc%`. -/
@[expose] def Decoder.byte : Decoder encByte where
  decode w := byteOfBitsBE ((w ++ List.replicate 8 false).take 8)
  decode_enc b := by
    rw [List.take_left' (length_encByte b), encByte_apply, byteOfBitsBE_byteBitsBE]
  computable := by
    have htake : ComputableInPolyTime
        (fun w : List Bool => (w ++ List.replicate 8 false).take 8) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend .id' (.const (List.replicate 8 false))) (.const 8)
    exact (htake.of_enc_eq fun w => by
      rw [encByte_apply, encBits_apply, byteBitsBE_byteOfBitsBE _ (by simp)]).exists_degree

/-- Decoding an encoded `Byte` with `Decoder.byte` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.byte_decode_enc (b : Byte) : Decoder.byte.decode (encByte b) = b :=
  Decoder.byte.decode_enc b

/-! ### `UInt8` encoding and decoders -/

/-- Encode `UInt8` as its raw 8 big-endian bits, agreeing identically with `encByte` under
`byteEquivUInt8`. -/
@[expose] def encUInt8 : UInt8 ↪ List Bool :=
  ⟨fun u => encByte (byteEquivUInt8.symm u),
    encByte.injective.comp byteEquivUInt8.symm.injective⟩

/-- Unfold `encUInt8 u` to `encByte (byteEquivUInt8.symm u)`. -/
theorem encUInt8_apply (u : UInt8) : encUInt8 u = encByte (byteEquivUInt8.symm u) := rfl

/-- Every encoded `UInt8` has exact bit length `8`. -/
@[simp, scoped grind =]
theorem length_encUInt8 (u : UInt8) : (encUInt8 u).length = 8 :=
  length_encByte _

/-- `encUInt8` agrees identically with `encByte` across `byteEquivUInt8`. -/
@[simp, scoped grind =]
theorem encUInt8_byteEquivUInt8 (b : Byte) : encUInt8 (byteEquivUInt8 b) = encByte b := by
  simp only [encUInt8_apply, Equiv.symm_apply_apply]

/-- `encByte` agrees identically with `encUInt8` across `byteEquivUInt8.symm`. -/
@[simp, scoped grind =]
theorem encByte_byteEquivUInt8_symm (u : UInt8) : encByte (byteEquivUInt8.symm u) = encUInt8 u :=
  rfl

/-- Big-endian `encUInt8 u` is the exact bit-reversal of LSB-first `encBitVec 8 u.toBitVec`. -/
theorem encUInt8_eq_reverse_encBitVec (u : UInt8) :
    encUInt8 u = (encBitVec 8 u.toBitVec).reverse := by
  rw [encUInt8_apply, encByte_eq_reverse_encBitVec]
  exact congrArg (fun v => (encBitVec 8 v).reverse)
    (BitVec.eq_of_toNat_eq (by simp [byteEquivUInt8]))

/-- Bitwise complement on `UInt8` negates every bit of `encUInt8`. -/
@[scoped grind =]
theorem encUInt8_not (u : UInt8) : encUInt8 (~~~u) = (encUInt8 u).map (!·) := by
  simp only [encUInt8_eq_reverse_encBitVec, UInt8.toBitVec_not, encBitVec_not, List.map_reverse]

/-- Bitwise XOR on `UInt8` zips `encUInt8` with `Bool.xor`. -/
@[scoped grind =]
theorem encUInt8_xor (a b : UInt8) :
    encUInt8 (a ^^^ b) = (encUInt8 a).zipWith Bool.xor (encUInt8 b) := by
  simp only [encUInt8_eq_reverse_encBitVec, UInt8.toBitVec_xor, encBitVec_xor]
  exact List.reverse_zipWith (by simp)

/-- Bitwise AND on `UInt8` zips `encUInt8` with `Bool.and`. -/
@[scoped grind =]
theorem encUInt8_and (a b : UInt8) :
    encUInt8 (a &&& b) = (encUInt8 a).zipWith Bool.and (encUInt8 b) := by
  simp only [encUInt8_eq_reverse_encBitVec, UInt8.toBitVec_and, encBitVec_and]
  exact List.reverse_zipWith (by simp)

/-- Bitwise OR on `UInt8` zips `encUInt8` with `Bool.or`. -/
@[scoped grind =]
theorem encUInt8_or (a b : UInt8) :
    encUInt8 (a ||| b) = (encUInt8 a).zipWith Bool.or (encUInt8 b) := by
  simp only [encUInt8_eq_reverse_encBitVec, UInt8.toBitVec_or, encBitVec_or]
  exact List.reverse_zipWith (by simp)

/-- Strict optional decoder for `encUInt8`: accepts exact 8-bit big-endian words and returns `none`
on any other length. -/
@[expose] def decUInt8 (w : List Bool) : Option UInt8 :=
  (decByte w).map byteEquivUInt8

/-- Decoding an encoded `UInt8` recovers it. -/
@[simp, scoped grind =]
theorem decUInt8_encUInt8 (u : UInt8) : decUInt8 (encUInt8 u) = some u := by
  simp only [decUInt8, encUInt8_apply, decByte_encByte, Option.map_some, Equiv.apply_symm_apply]

/-- `decUInt8 w = some u` holds if and only if `w = encUInt8 u`. -/
@[simp, scoped grind =]
theorem decUInt8_eq_some_iff (w : List Bool) (u : UInt8) :
    decUInt8 w = some u ↔ w = encUInt8 u := by
  grind [decUInt8, Option.map_eq_some_iff, Equiv.apply_symm_apply]

/-- `decUInt8 w` fails if and only if `w.length ≠ 8`. -/
@[simp, scoped grind =]
theorem decUInt8_eq_none_iff (w : List Bool) : decUInt8 w = none ↔ w.length ≠ 8 := by
  simp only [decUInt8, Option.map_eq_none_iff, decByte_eq_none_iff]

/-- `decUInt8 w` succeeds if and only if `w.length = 8`. -/
@[simp, scoped grind =]
theorem decUInt8_isSome_iff (w : List Bool) : (decUInt8 w).isSome ↔ w.length = 8 := by
  simp only [decUInt8, Option.isSome_map, decByte_isSome_iff]

/-- Total polynomial-time decoder for `encUInt8`. Compatible with `dec_structure` and `dec_enc%`. -/
@[expose] def Decoder.uint8 : Decoder encUInt8 :=
  Decoder.byte.map byteEquivUInt8 byteEquivUInt8.symm byteEquivUInt8.apply_symm_apply fun b =>
    encUInt8_byteEquivUInt8 b

/-- Decoding an encoded `UInt8` with `Decoder.uint8` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.uint8_decode_enc (u : UInt8) : Decoder.uint8.decode (encUInt8 u) = u :=
  Decoder.uint8.decode_enc u

/-! ### `Cslib.Crypto.FixedBytes n` encoding and decoders -/

/-- Encode `Cslib.Crypto.FixedBytes n` as its raw `8 * n` big-endian bits
(`Cslib.Crypto.bytesToBitsBE x.toList`), without framing. -/
@[expose] def encFixedBytes (n : ℕ) : FixedBytes n ↪ List Bool :=
  ⟨fun x => bytesToBitsBE x.toList, fun x y h => by
    dsimp only at h
    exact List.ofFn_injective (bytesToBitsBE_injective h)⟩

/-- Unfold `encFixedBytes n x` to `Cslib.Crypto.bytesToBitsBE x.toList`. -/
theorem encFixedBytes_apply (n : ℕ) (x : FixedBytes n) :
    encFixedBytes n x = bytesToBitsBE x.toList := rfl

/-- Every encoded `FixedBytes n` has exact bit length `8 * n`. -/
@[simp, scoped grind =]
theorem length_encFixedBytes (n : ℕ) (x : FixedBytes n) : (encFixedBytes n x).length = 8 * n := by
  simp only [encFixedBytes_apply, length_bytesToBitsBE, FixedBytes.length_toList]

/-- Concatenating two fixed-width byte strings via `Fin.append` concatenates their encodings. -/
@[scoped grind =]
theorem encFixedBytes_append {n m : ℕ} (x : FixedBytes n) (y : FixedBytes m) :
    encFixedBytes (n + m) (Fin.append x y) = encFixedBytes n x ++ encFixedBytes m y := by
  simp only [encFixedBytes_apply, FixedBytes.toList, List.ofFn_fin_append, bytesToBitsBE_append]

private theorem bytesToBitsBE_zipWith_xor : ∀ xs ys : List Byte,
    bytesToBitsBE (xs.zipWith (· ^^^ ·) ys) =
      (bytesToBitsBE xs).zipWith Bool.xor (bytesToBitsBE ys)
  | [], _ | _, [] => by simp [bytesToBitsBE]
  | a :: xs, b :: ys => by
    simpa [bytesToBitsBE, ← encByte_apply, encByte_xor, bytesToBitsBE_zipWith_xor xs ys] using
      (List.zipWith_append (f := Bool.xor)
        (by simp [← encByte_apply] : (byteBitsBE a).length = (byteBitsBE b).length)).symm

private theorem bytesToBitsBE_drop : ∀ (xs : List Byte) (k : ℕ),
    bytesToBitsBE (xs.drop k) = (bytesToBitsBE xs).drop (8 * k)
  | [], _ | _, 0 => by simp [bytesToBitsBE]
  | b :: xs, k + 1 => by
    rw [List.drop_succ_cons, bytesToBitsBE, Nat.mul_succ, List.drop_append, ← encByte_apply,
      List.drop_eq_nil_of_le (show (encByte b).length ≤ 8 * k + 8 by simp), List.nil_append,
      length_encByte, Nat.add_sub_cancel_right, bytesToBitsBE_drop xs k]

/-- Bytewise XOR of two `FixedBytes n` strings zips their bit encodings with `Bool.xor`. -/
theorem encFixedBytes_xor {n : ℕ} (x y : FixedBytes n) :
    encFixedBytes n (fun i => x i ^^^ y i) =
      (encFixedBytes n x).zipWith Bool.xor (encFixedBytes n y) := by
  have h : FixedBytes.toList (fun i : Fin n => x i ^^^ y i) =
      x.toList.zipWith (· ^^^ ·) y.toList :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [FixedBytes.toList]
  simpa only [encFixedBytes_apply, h] using bytesToBitsBE_zipWith_xor x.toList y.toList

/-- Taking a prefix of `FixedBytes n` via `Fin.take` takes the first `8 * m` encoded bits. -/
@[scoped grind =]
theorem encFixedBytes_take {n : ℕ} (m : ℕ) (h : m ≤ n) (x : FixedBytes n) :
    encFixedBytes m (Fin.take m h x) = (encFixedBytes n x).take (8 * m) := by
  have hsplit : x.toList = FixedBytes.toList (Fin.take m h x) ++ x.toList.drop m :=
    List.ext_getElem (by grind [FixedBytes.length_toList]) fun i hi _ => by
      simp only [FixedBytes.toList, List.getElem_append, List.length_ofFn, List.getElem_ofFn,
        List.getElem_drop]
      split_ifs
      · rfl
      · exact congrArg x (Fin.ext (by grind))
  rw [encFixedBytes_apply, encFixedBytes_apply, hsplit, bytesToBitsBE_append,
    List.take_left' (by simp)]

/-- Reading byte `i : Fin n` from `encFixedBytes n x` extracts the 8-bit slice at `8 * i.val`. -/
theorem encByte_fixedBytes_apply {n : ℕ} (x : FixedBytes n) (i : Fin n) :
    encByte (x i) = ((encFixedBytes n x).drop (8 * i.val)).take 8 := by
  have hcons : x.toList.drop i.val = x i :: x.toList.drop (i.val + 1) := by
    simpa [FixedBytes.toList] using List.drop_eq_getElem_cons (l := x.toList) (by simp)
  rw [encFixedBytes_apply, ← bytesToBitsBE_drop, hcons, bytesToBitsBE, ← encByte_apply,
    List.take_left' (length_encByte _)]

/-- Strict optional decoder for `encFixedBytes n`: accepts exact `8 * n`-bit big-endian words and
returns `none` on any other length. -/
@[expose] def decFixedBytes (n : ℕ) (w : List Bool) : Option (FixedBytes n) :=
  if w.length = 8 * n then some (bitsToFixedBytesBE n w) else none

/-- Decoding an encoded `FixedBytes n` recovers it. -/
@[simp, scoped grind =]
theorem decFixedBytes_encFixedBytes (n : ℕ) (x : FixedBytes n) :
    decFixedBytes n (encFixedBytes n x) = some x := by
  simp [decFixedBytes, encFixedBytes_apply]

/-- `decFixedBytes n w = some x` holds if and only if `w = encFixedBytes n x`. -/
@[simp, scoped grind =]
theorem decFixedBytes_eq_some_iff (n : ℕ) (w : List Bool) (x : FixedBytes n) :
    decFixedBytes n w = some x ↔ w = encFixedBytes n x := by
  grind [decFixedBytes, encFixedBytes_apply, bytesToBitsBE_bitsToFixedBytesBE,
    bitsToFixedBytesBE_bytesToBitsBE]

/-- `decFixedBytes n w` fails if and only if `w.length ≠ 8 * n`. -/
@[simp, scoped grind =]
theorem decFixedBytes_eq_none_iff (n : ℕ) (w : List Bool) :
    decFixedBytes n w = none ↔ w.length ≠ 8 * n := by
  simp only [decFixedBytes, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- `decFixedBytes n w` succeeds if and only if `w.length = 8 * n`. -/
@[simp, scoped grind =]
theorem decFixedBytes_isSome_iff (n : ℕ) (w : List Bool) :
    (decFixedBytes n w).isSome ↔ w.length = 8 * n := by
  simp only [Option.isSome_iff_ne_none, ne_eq, decFixedBytes_eq_none_iff, not_not]

/-- Total polynomial-time decoder for `encFixedBytes n`, right-padding short words with `false` to
`8 * n` bits and ignoring trailing bits beyond `8 * n`. Compatible with `dec_structure` and
`dec_enc%`. -/
@[expose] def Decoder.fixedBytes (n : ℕ) : Decoder (encFixedBytes n) where
  decode w := bitsToFixedBytesBE n ((w ++ List.replicate (8 * n) false).take (8 * n))
  decode_enc x := by
    rw [List.take_left' (length_encFixedBytes n x), encFixedBytes_apply,
      bitsToFixedBytesBE_bytesToBitsBE]
  computable := by
    have htake : ComputableInPolyTime
        (fun w : List Bool => (w ++ List.replicate (8 * n) false).take (8 * n)) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend .id' (.const (List.replicate (8 * n) false)))
        (.const (8 * n))
    exact (htake.of_enc_eq fun w => by
      rw [encFixedBytes_apply, encBits_apply,
        bytesToBitsBE_bitsToFixedBytesBE n _ (by simp)]).exists_degree

/-- Decoding an encoded `FixedBytes n` with `Decoder.fixedBytes n` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.fixedBytes_decode_enc (n : ℕ) (x : FixedBytes n) :
    (Decoder.fixedBytes n).decode (encFixedBytes n x) = x :=
  (Decoder.fixedBytes n).decode_enc x

/-! ### `List Cslib.Crypto.Byte` raw big-endian encoding, decoders, and `ListEncoding` -/

/-- Encode a byte list `List Cslib.Crypto.Byte` as its raw unframed big-endian bit stream
(`Cslib.Crypto.bytesToBitsBE`), using `8` bits per byte. -/
@[expose] def encByteList : List Byte ↪ List Bool :=
  ⟨bytesToBitsBE, bytesToBitsBE_injective⟩

/-- Unfold `encByteList xs` to `Cslib.Crypto.bytesToBitsBE xs`. -/
theorem encByteList_apply (xs : List Byte) : encByteList xs = bytesToBitsBE xs := rfl

/-- Every encoded byte list has exact bit length `8 * xs.length`. -/
@[simp, scoped grind =]
theorem length_encByteList (xs : List Byte) : (encByteList xs).length = 8 * xs.length :=
  length_bytesToBitsBE xs

/-- The empty byte list encodes to `[]`. -/
@[simp, scoped grind =]
theorem encByteList_nil : encByteList [] = [] := rfl

/-- Prepending a byte prepends its 8 big-endian bits. -/
@[simp, scoped grind =]
theorem encByteList_cons (b : Byte) (xs : List Byte) :
    encByteList (b :: xs) = encByte b ++ encByteList xs := rfl

/-- Concatenating byte lists concatenates their raw bit streams. -/
@[simp, scoped grind =]
theorem encByteList_append (xs ys : List Byte) :
    encByteList (xs ++ ys) = encByteList xs ++ encByteList ys :=
  bytesToBitsBE_append xs ys

/-- `encByteList` of `x.toList` equals `encFixedBytes n x`. -/
@[simp, scoped grind =]
theorem encByteList_toList {n : ℕ} (x : FixedBytes n) :
    encByteList x.toList = encFixedBytes n x := rfl

/-- Taking `k` bytes takes the first `8 * k` encoded bits. -/
@[scoped grind =]
theorem encByteList_take : ∀ (xs : List Byte) (k : ℕ),
    encByteList (xs.take k) = (encByteList xs).take (8 * k)
  | [], _ | _, 0 => by simp
  | b :: xs, k + 1 => by
    rw [List.take_succ_cons, encByteList_cons, encByteList_cons, Nat.mul_succ, List.take_append,
      List.take_of_length_le (show (encByte b).length ≤ 8 * k + 8 by simp), length_encByte,
      Nat.add_sub_cancel_right, encByteList_take xs k]

/-- Dropping `k` bytes drops the first `8 * k` encoded bits. -/
@[scoped grind =]
theorem encByteList_drop (xs : List Byte) (k : ℕ) :
    encByteList (xs.drop k) = (encByteList xs).drop (8 * k) :=
  bytesToBitsBE_drop xs k

/-- Pointwise XOR on byte lists zips their big-endian encodings with `Bool.xor`. -/
@[scoped grind =]
theorem encByteList_zipWith_xor (xs ys : List Byte) :
    encByteList (xs.zipWith (· ^^^ ·) ys) =
      (encByteList xs).zipWith Bool.xor (encByteList ys) :=
  bytesToBitsBE_zipWith_xor xs ys

private theorem encByteList_bitsToFixedBytesBE_prefix (w : List Bool) :
    encByteList (bitsToFixedBytesBE (w.length / 8) (w.take (8 * (w.length / 8)))).toList =
      w.take (8 * (w.length / 8)) :=
  bytesToBitsBE_bitsToFixedBytesBE (w.length / 8) _ (by simp [Nat.mul_div_le])

/-- Total polynomial-time decoder for `encByteList`, reading complete 8-bit big-endian bytes and
dropping any trailing partial byte of fewer than 8 bits. Compatible with `dec_structure` and
`dec_enc%`. -/
@[expose] def Decoder.byteList : Decoder encByteList where
  decode w := (bitsToFixedBytesBE (w.length / 8) (w.take (8 * (w.length / 8)))).toList
  decode_enc xs := by
    apply encByteList.injective
    rw [encByteList_bitsToFixedBytesBE_prefix, length_encByteList,
      show 8 * (8 * xs.length / 8) = 8 * xs.length by omega, ← length_encByteList xs,
      List.take_length]
  computable := by
    exact ((ComputableInPolyTime.bitsTakeWithInput .id'
      (ComputableInPolyTime.unary_mul' (.const 8)
        (ComputableInPolyTime.unary_div' ComputableInPolyTime.length_bits (.const 8)))).of_enc_eq
      fun w => encByteList_bitsToFixedBytesBE_prefix w).exists_degree

/-- Decoding an encoded byte list with `Decoder.byteList` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.byteList_decode_enc (xs : List Byte) :
    Decoder.byteList.decode (encByteList xs) = xs :=
  Decoder.byteList.decode_enc xs

/-- Strict optional decoder for `encByteList`: accepts bit strings whose length is a multiple of 8
and returns `none` otherwise. -/
@[expose] def decByteList (w : List Bool) : Option (List Byte) :=
  if w.length % 8 = 0 then some (Decoder.byteList.decode w) else none

/-- Decoding an encoded byte list recovers it. -/
@[simp, scoped grind =]
theorem decByteList_encByteList (xs : List Byte) : decByteList (encByteList xs) = some xs := by
  simp [decByteList]

/-- `decByteList w = some xs` holds if and only if `w = encByteList xs`. -/
@[simp, scoped grind =]
theorem decByteList_eq_some_iff (w : List Bool) (xs : List Byte) :
    decByteList w = some xs ↔ w = encByteList xs := by
  grind [decByteList, Decoder.byteList, encByteList_bitsToFixedBytesBE_prefix, List.take_length]

/-- `decByteList w` fails if and only if `w.length % 8 ≠ 0`. -/
@[simp, scoped grind =]
theorem decByteList_eq_none_iff (w : List Bool) : decByteList w = none ↔ w.length % 8 ≠ 0 := by
  simp only [decByteList, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- `decByteList w` succeeds if and only if `w.length % 8 = 0`. -/
@[simp, scoped grind =]
theorem decByteList_isSome_iff (w : List Bool) : (decByteList w).isSome ↔ w.length % 8 = 0 := by
  simp only [Option.isSome_iff_ne_none, ne_eq, decByteList_eq_none_iff, not_not]

/-- Finite-state transducer that keeps the first 8 symbols of a bit list. -/
@[simps q₀ step final]
private def takeByteT : Transducer Bool (Fin 9) where
  q₀ := 0
  step q b := if h : q.val < 8 then (⟨q.val + 1, by omega⟩, [b]) else (q, [])
  final _ := []
  length_step_le q b := by split_ifs <;> simp
  length_final_le _ := by simp

private theorem takeByteT_run (q : Fin 9) : ∀ w : List Bool,
    takeByteT.run q w = w.take (8 - q.val)
  | [] => by simp [Transducer.run, takeByteT_final]
  | b :: w => by
    rw [Transducer.run_cons, takeByteT_step]
    split_ifs with h
    · simp [takeByteT_run, show 8 - q.val = 8 - (q.val + 1) + 1 by omega]
    · simp [takeByteT_run, show 8 - q.val = 0 by omega]

private theorem mkByteListEncoding {α : Type} {encElem : α ↪ List Bool} {encL : List α ↪ List Bool}
    (hlen : ∀ x, (encElem x).length = 8) (hnil : encL [] = [])
    (hcons : ∀ x xs, encL (x :: xs) = encElem x ++ encL xs) : ListEncoding encElem encL where
  headD d := .of_isEmpty_ite d (fun l hl => by cases l with | nil => rfl | cons _ _ => grind)
    (.of_transducer takeByteT fun ⟨l, hl⟩ => by
      cases l with
      | nil => simp [hnil] at hl
      | cons x xs => simp [takeByteT_run, hcons, List.take_left' (hlen x)])
  tail := .of_transducer (Transducer.dropPrefix 8) fun l => by
    rw [Transducer.run_dropPrefix]
    cases l with
    | nil => simp [hnil]
    | cons x xs => simp [Transducer.dropPrefix, hcons, List.drop_left' (hlen x)]
  isEmpty := .of_isEmpty fun l => by
    cases l with
    | nil => simp [hnil]
    | cons x xs => simp [List.isEmpty_eq_false_iff.mpr (by grind : encL (x :: xs) ≠ [])]

private theorem mkByteSizedListEncoding {α : Type} {encElem : α ↪ List Bool}
    {encL : List α ↪ List Bool} (hlen : ∀ x, (encElem x).length = 8)
    (hllen : ∀ xs, (encL xs).length = 8 * xs.length) : SizedListEncoding encElem encL where
  length_le l := by grind
  length_elem_le l a ha := by grind [List.length_pos_of_mem ha]
  length_drop_le l i := by grind [List.length_drop]

/-- `encByteList` supports linear-time `headD`, `tail`, and `isEmpty` via fixed 8-bit prefix
transducers. -/
instance : ListEncoding encByte encByteList :=
  mkByteListEncoding length_encByte encByteList_nil encByteList_cons

/-- `encByteList` satisfies all size bounds of `SizedListEncoding`. -/
instance : SizedListEncoding encByte encByteList :=
  mkByteSizedListEncoding length_encByte length_encByteList

/-! ### `List UInt8` and `ByteArray` raw big-endian encodings and decoders -/

/-- Encode `List UInt8` as its raw unframed big-endian bit stream (`8` bits per byte). -/
@[expose] def encUInt8List : List UInt8 ↪ List Bool :=
  ⟨fun xs => encByteList (xs.map byteEquivUInt8.symm),
    encByteList.injective.comp (List.map_injective_iff.mpr byteEquivUInt8.symm.injective)⟩

/-- Unfold `encUInt8List xs` to `encByteList (xs.map byteEquivUInt8.symm)`. -/
theorem encUInt8List_apply (xs : List UInt8) :
    encUInt8List xs = encByteList (xs.map byteEquivUInt8.symm) := rfl

/-- Every encoded `List UInt8` has exact bit length `8 * xs.length`. -/
@[simp, scoped grind =]
theorem length_encUInt8List (xs : List UInt8) : (encUInt8List xs).length = 8 * xs.length := by
  simp only [encUInt8List_apply, length_encByteList, List.length_map]

/-- The empty `List UInt8` encodes to `[]`. -/
@[simp, scoped grind =]
theorem encUInt8List_nil : encUInt8List [] = [] := rfl

/-- Prepending a `UInt8` prepends its 8 big-endian bits. -/
@[simp, scoped grind =]
theorem encUInt8List_cons (u : UInt8) (xs : List UInt8) :
    encUInt8List (u :: xs) = encUInt8 u ++ encUInt8List xs := rfl

/-- Concatenating `List UInt8` values concatenates their raw bit streams. -/
@[simp, scoped grind =]
theorem encUInt8List_append (xs ys : List UInt8) :
    encUInt8List (xs ++ ys) = encUInt8List xs ++ encUInt8List ys := by
  simp only [encUInt8List_apply, List.map_append, encByteList_append]

/-- Taking `k` `UInt8` bytes takes the first `8 * k` encoded bits. -/
@[scoped grind =]
theorem encUInt8List_take (xs : List UInt8) (k : ℕ) :
    encUInt8List (xs.take k) = (encUInt8List xs).take (8 * k) := by
  simp only [encUInt8List_apply, List.map_take, encByteList_take]

/-- Dropping `k` `UInt8` bytes drops the first `8 * k` encoded bits. -/
@[scoped grind =]
theorem encUInt8List_drop (xs : List UInt8) (k : ℕ) :
    encUInt8List (xs.drop k) = (encUInt8List xs).drop (8 * k) := by
  simp only [encUInt8List_apply, List.map_drop, encByteList_drop]

/-- Strict optional decoder for `encUInt8List`. -/
@[expose] def decUInt8List (w : List Bool) : Option (List UInt8) :=
  (decByteList w).map (List.map byteEquivUInt8)

/-- Decoding an encoded `List UInt8` recovers it. -/
@[simp, scoped grind =]
theorem decUInt8List_encUInt8List (xs : List UInt8) :
    decUInt8List (encUInt8List xs) = some xs := by
  simp [decUInt8List, encUInt8List_apply, Function.comp_def]

/-- `decUInt8List w = some xs` holds if and only if `w = encUInt8List xs`. -/
@[simp, scoped grind =]
theorem decUInt8List_eq_some_iff (w : List Bool) (xs : List UInt8) :
    decUInt8List w = some xs ↔ w = encUInt8List xs := by
  refine ⟨fun h => ?_, fun h => h ▸ decUInt8List_encUInt8List xs⟩
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [(decByteList_eq_some_iff w bs).mp hbs, encUInt8List_apply, Function.comp_def]

/-- `decUInt8List w` fails if and only if `w.length % 8 ≠ 0`. -/
@[simp, scoped grind =]
theorem decUInt8List_eq_none_iff (w : List Bool) :
    decUInt8List w = none ↔ w.length % 8 ≠ 0 := by
  simp only [decUInt8List, Option.map_eq_none_iff, decByteList_eq_none_iff]

/-- `decUInt8List w` succeeds if and only if `w.length % 8 = 0`. -/
@[simp, scoped grind =]
theorem decUInt8List_isSome_iff (w : List Bool) :
    (decUInt8List w).isSome ↔ w.length % 8 = 0 := by
  simp only [decUInt8List, Option.isSome_map, decByteList_isSome_iff]

/-- Total polynomial-time decoder for `encUInt8List`. Compatible with `dec_structure` and
`dec_enc%`. -/
@[expose] def Decoder.uint8List : Decoder encUInt8List :=
  Decoder.byteList.map (List.map byteEquivUInt8) (List.map byteEquivUInt8.symm)
    (fun xs => by
      simp only [List.map_map]
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using List.map_id' xs)
    (fun bs => by
      simp only [encUInt8List_apply, List.map_map]
      congr 1
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using List.map_id' bs)

/-- Decoding an encoded `List UInt8` with `Decoder.uint8List` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.uint8List_decode_enc (xs : List UInt8) :
    Decoder.uint8List.decode (encUInt8List xs) = xs :=
  Decoder.uint8List.decode_enc xs

/-- `encUInt8List` supports linear-time `headD`, `tail`, and `isEmpty`. -/
instance : ListEncoding encUInt8 encUInt8List :=
  mkByteListEncoding length_encUInt8 encUInt8List_nil encUInt8List_cons

/-- `encUInt8List` satisfies all size bounds of `SizedListEncoding`. -/
instance : SizedListEncoding encUInt8 encUInt8List :=
  mkByteSizedListEncoding length_encUInt8 length_encUInt8List

/-- Encode `ByteArray` as its raw unframed big-endian bit stream (`8` bits per byte, matching
`encUInt8List a.data.toList`). -/
@[expose] def encByteArray : ByteArray ↪ List Bool :=
  ⟨fun a => encUInt8List a.data.toList, fun _ _ h =>
    ByteArray.ext (Array.toList_inj.mp (encUInt8List.injective h))⟩

/-- Unfold `encByteArray a` to `encUInt8List a.data.toList`. -/
theorem encByteArray_apply (a : ByteArray) : encByteArray a = encUInt8List a.data.toList := rfl

/-- Every encoded `ByteArray` has exact bit length `8 * a.size`. -/
@[simp, scoped grind =]
theorem length_encByteArray (a : ByteArray) : (encByteArray a).length = 8 * a.size := by
  rw [encByteArray_apply, length_encUInt8List, Array.length_toList, ByteArray.size_data]

/-- The empty `ByteArray` encodes to `[]`. -/
@[simp, scoped grind =]
theorem encByteArray_empty : encByteArray ByteArray.empty = [] := by
  simp only [encByteArray_apply, ByteArray.data_empty, Array.toList_empty, encUInt8List_nil]

/-- Concatenating `ByteArray` values concatenates their raw bit streams. -/
@[simp, scoped grind =]
theorem encByteArray_append (a b : ByteArray) :
    encByteArray (a ++ b) = encByteArray a ++ encByteArray b := by
  simp only [encByteArray_apply, ByteArray.data_append, Array.toList_append, encUInt8List_append]

/-- `encByteArray` of `xs.toByteArray` equals `encUInt8List xs`. -/
@[simp, scoped grind =]
theorem encByteArray_toByteArray (xs : List UInt8) :
    encByteArray xs.toByteArray = encUInt8List xs := by
  simp only [encByteArray_apply, List.data_toByteArray, List.toList_toArray]

/-- Strict optional decoder for `encByteArray`. -/
@[expose] def decByteArray (w : List Bool) : Option ByteArray :=
  (decUInt8List w).map List.toByteArray

/-- Decoding an encoded `ByteArray` recovers it. -/
@[simp, scoped grind =]
theorem decByteArray_encByteArray (a : ByteArray) : decByteArray (encByteArray a) = some a := by
  simp [decByteArray, encByteArray_apply, ByteArray.ext_iff]

/-- `decByteArray w = some a` holds if and only if `w = encByteArray a`. -/
@[simp, scoped grind =]
theorem decByteArray_eq_some_iff (w : List Bool) (a : ByteArray) :
    decByteArray w = some a ↔ w = encByteArray a := by
  grind [decByteArray, Option.map_eq_some_iff]

/-- `decByteArray w` fails if and only if `w.length % 8 ≠ 0`. -/
@[simp, scoped grind =]
theorem decByteArray_eq_none_iff (w : List Bool) :
    decByteArray w = none ↔ w.length % 8 ≠ 0 := by
  simp only [decByteArray, Option.map_eq_none_iff, decUInt8List_eq_none_iff]

/-- `decByteArray w` succeeds if and only if `w.length % 8 = 0`. -/
@[simp, scoped grind =]
theorem decByteArray_isSome_iff (w : List Bool) :
    (decByteArray w).isSome ↔ w.length % 8 = 0 := by
  simp only [decByteArray, Option.isSome_map, decUInt8List_isSome_iff]

/-- Total polynomial-time decoder for `encByteArray`. Compatible with `dec_structure` and
`dec_enc%`. -/
@[expose] def Decoder.byteArray : Decoder encByteArray :=
  Decoder.uint8List.map List.toByteArray (fun a => a.data.toList)
    (fun a => ByteArray.ext (by rw [List.data_toByteArray, Array.toArray_toList]))
    encByteArray_toByteArray

/-- Decoding an encoded `ByteArray` with `Decoder.byteArray` recovers it. -/
@[simp, scoped grind =]
theorem Decoder.byteArray_decode_enc (a : ByteArray) :
    Decoder.byteArray.decode (encByteArray a) = a :=
  Decoder.byteArray.decode_enc a

/-! ### Polynomial-time certificates -/

namespace ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! #### Serializers, decoders, and conversions -/

/-- `Cslib.Crypto.byteBitsBE` is polynomial-time on `encByte`. -/
@[fun_prop, program_certificate]
theorem byteBitsBE : ComputableInPolyTime Cslib.Crypto.byteBitsBE encByte encBits :=
  of_eq fun _ => rfl

/-- Strict optional byte decoding `decByte` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decByte :
    ComputableInPolyTime Turing.MultiTapeTM.decByte encBits (encSilentOption encByte) :=
  (ite_decide (decide_eq' length_bits (const 8))
    ((optionSome encByte).comp Decoder.byte.computableInPolyTime)
    (const none)).of_enc_eq fun w => by
    by_cases h : w.length = 8 <;>
      simp [Turing.MultiTapeTM.decByte, Decoder.byte, h, List.take_left']

/-- Strict optional `UInt8` decoding `decUInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decUInt8 :
    ComputableInPolyTime Turing.MultiTapeTM.decUInt8 encBits (encSilentOption encUInt8) :=
  decByte.of_enc_eq fun w => by
    cases h : Turing.MultiTapeTM.decByte w <;> simp [Turing.MultiTapeTM.decUInt8, h]

/-- Strict optional fixed-bytes decoding `decFixedBytes n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decFixedBytes (n : ℕ) :
    ComputableInPolyTime (Turing.MultiTapeTM.decFixedBytes n) encBits
      (encSilentOption (encFixedBytes n)) :=
  (ite_decide (decide_eq' length_bits (const (8 * n)))
    ((optionSome (encFixedBytes n)).comp (Decoder.fixedBytes n).computableInPolyTime)
    (const none)).of_enc_eq fun w => by
    by_cases h : w.length = 8 * n <;>
      simp [Turing.MultiTapeTM.decFixedBytes, Decoder.fixedBytes, h, List.take_left']

/-- `Cslib.Crypto.bytesToBitsBE` is polynomial-time from `encByteList` to `encBits`. -/
@[fun_prop, program_certificate]
theorem bytesToBitsBE : ComputableInPolyTime Cslib.Crypto.bytesToBitsBE encByteList encBits :=
  of_eq fun _ => rfl

/-- `Cslib.Crypto.FixedBytes.toList` is polynomial-time from `encFixedBytes n` to `encByteList`. -/
@[fun_prop, program_certificate]
theorem fixedBytes_toList (n : ℕ) :
    ComputableInPolyTime (FixedBytes.toList (n := n)) (encFixedBytes n) encByteList :=
  of_eq fun _ => rfl

/-- `Cslib.Crypto.natToFixedBytesBE n` is polynomial-time from `encNat` to `encFixedBytes n`. -/
@[fun_prop, program_certificate]
theorem natToFixedBytesBE (n : ℕ) :
    ComputableInPolyTime (Cslib.Crypto.natToFixedBytesBE n) encNat (encFixedBytes n) :=
  (Cslib.Complexity.binaryWord_polyTime (const (8 * n))
    (binary_mod_two_pow id' (const (8 * n)))).of_enc_eq fun _ =>
    bytesToBitsBE_natToFixedBytesBE n _

/-- Strict optional byte-list decoding `decByteList` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decByteList :
    ComputableInPolyTime Turing.MultiTapeTM.decByteList encBits (encSilentOption encByteList) :=
  (ite_decide (decide_eq' (unary_mod' length_bits (const 8)) (const 0))
    ((optionSome encByteList).comp Decoder.byteList.computableInPolyTime)
    (const none)).of_enc_eq fun _ => rfl

/-- Strict optional `List UInt8` decoding `decUInt8List` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decUInt8List :
    ComputableInPolyTime Turing.MultiTapeTM.decUInt8List encBits (encSilentOption encUInt8List) :=
  decByteList.of_enc_eq fun w => by
    cases h : Turing.MultiTapeTM.decByteList w <;>
      simp [Turing.MultiTapeTM.decUInt8List, h, encUInt8List_apply, Function.comp_def]

/-- Strict optional `ByteArray` decoding `decByteArray` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem decByteArray :
    ComputableInPolyTime Turing.MultiTapeTM.decByteArray encBits (encSilentOption encByteArray) :=
  decUInt8List.of_enc_eq fun w => by
    cases h : Turing.MultiTapeTM.decUInt8List w <;> simp [Turing.MultiTapeTM.decByteArray, h]

/-! #### `Byte ↔ UInt8 ↔ BitVec 8` bridges -/

/-- Converting `Byte` to `UInt8` via `byteEquivUInt8` is polynomial-time. -/
@[fun_prop]
theorem byteToUInt8 : ComputableInPolyTime byteEquivUInt8 encByte encUInt8 :=
  of_eq fun b => encUInt8_byteEquivUInt8 b

/-- Converting `UInt8` to `Byte` via `byteEquivUInt8.symm` is polynomial-time. -/
@[fun_prop]
theorem uint8ToByte : ComputableInPolyTime byteEquivUInt8.symm encUInt8 encByte :=
  of_eq fun _ => rfl

/-- `UInt8.toBitVec` (reversing from big-endian to LSB-first) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_toBitVec : ComputableInPolyTime UInt8.toBitVec encUInt8 (encBitVec 8) :=
  (bitsReverse.comp (encoding_comp id')).of_enc_eq fun _ => by
    simp [encUInt8_eq_reverse_encBitVec]

/-- `UInt8.ofBitVec` (reversing from LSB-first to big-endian) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_ofBitVec : ComputableInPolyTime UInt8.ofBitVec (encBitVec 8) encUInt8 :=
  (bitsReverse.comp (encoding_comp id')).of_enc_eq fun _ => encUInt8_eq_reverse_encBitVec _

/-- `BitVec.ofFin` at byte width `8` (converting `Byte` to `BitVec 8`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byte_toBitVec : ComputableInPolyTime (BitVec.ofFin (w := 8)) encByte (encBitVec 8) :=
  (bitsReverse.comp (encoding_comp id')).of_enc_eq fun _ => by
    rw [Function.comp_apply, encBits_apply, encByte_eq_reverse_encBitVec, List.reverse_reverse]

/-- `BitVec.toFin` at byte width `8` (converting `BitVec 8` to `Byte`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem bitVec_toByte : ComputableInPolyTime (BitVec.toFin (w := 8)) (encBitVec 8) encByte :=
  (bitsReverse.comp (encoding_comp id')).of_enc_eq fun _ => by
    rw [Function.comp_apply, encBits_apply, encByte_eq_reverse_encBitVec, BitVec.ofFin_toFin]

/-- `ByteArray.data.toList` is polynomial-time from `encByteArray` to `encUInt8List`. -/
@[fun_prop]
theorem byteArray_toUInt8List :
    ComputableInPolyTime (fun a : ByteArray => a.data.toList) encByteArray encUInt8List :=
  of_eq fun _ => rfl

/-- `List.toByteArray` is polynomial-time from `encUInt8List` to `encByteArray`. -/
@[fun_prop, program_certificate]
theorem list_toByteArray : ComputableInPolyTime List.toByteArray encUInt8List encByteArray :=
  of_eq fun xs => encByteArray_toByteArray xs

/-! #### Operations on `Byte` and `UInt8` -/

/-- Bitwise XOR on `Byte` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byte_xor' {x y : α → Byte}
    (hx : ComputableInPolyTime x input encByte)
    (hy : ComputableInPolyTime y input encByte) :
    ComputableInPolyTime (fun a => x a ^^^ y a) input encByte :=
  (bitsZipWithInput Bool.xor (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encByte_xor (x a) (y a)

/-- Bitwise AND on `Byte` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byte_and' {x y : α → Byte}
    (hx : ComputableInPolyTime x input encByte)
    (hy : ComputableInPolyTime y input encByte) :
    ComputableInPolyTime (fun a => x a &&& y a) input encByte :=
  (bitsZipWithInput Bool.and (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encByte_and (x a) (y a)

/-- Bitwise OR on `Byte` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byte_or' {x y : α → Byte}
    (hx : ComputableInPolyTime x input encByte)
    (hy : ComputableInPolyTime y input encByte) :
    ComputableInPolyTime (fun a => x a ||| y a) input encByte :=
  (bitsZipWithInput Bool.or (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encByte_or (x a) (y a)

/-- Unsigned integer value `(x a).val` of a `Byte` in binary (`encNat`) is polynomial-time. -/
@[fun_prop]
theorem byte_val' {x : α → Byte} (hx : ComputableInPolyTime x input encByte) :
    ComputableInPolyTime (fun a => (x a).val) input encNat :=
  (bitsBinaryValue.comp (encoding_comp hx)).of_enc_eq fun _ => by
    simp [encByte_apply, Cslib.Crypto.byteBitsBE]

/-- Bitwise complement on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_not' {x : α → UInt8} (hx : ComputableInPolyTime x input encUInt8) :
    ComputableInPolyTime (fun a => ~~~x a) input encUInt8 :=
  (bitsMapWithInput (f := fun _ b => !b) (encoding_comp hx)
    (bool_not.comp (snd input encBool))).of_enc_eq fun a => encUInt8_not (x a)

/-- Bitwise XOR on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_xor' {x y : α → UInt8}
    (hx : ComputableInPolyTime x input encUInt8)
    (hy : ComputableInPolyTime y input encUInt8) :
    ComputableInPolyTime (fun a => x a ^^^ y a) input encUInt8 :=
  (bitsZipWithInput Bool.xor (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encUInt8_xor (x a) (y a)

/-- Bitwise AND on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_and' {x y : α → UInt8}
    (hx : ComputableInPolyTime x input encUInt8)
    (hy : ComputableInPolyTime y input encUInt8) :
    ComputableInPolyTime (fun a => x a &&& y a) input encUInt8 :=
  (bitsZipWithInput Bool.and (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encUInt8_and (x a) (y a)

/-- Bitwise OR on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_or' {x y : α → UInt8}
    (hx : ComputableInPolyTime x input encUInt8)
    (hy : ComputableInPolyTime y input encUInt8) :
    ComputableInPolyTime (fun a => x a ||| y a) input encUInt8 :=
  (bitsZipWithInput Bool.or (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encUInt8_or (x a) (y a)

/-- Modular addition on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_add' {x y : α → UInt8}
    (hx : ComputableInPolyTime x input encUInt8)
    (hy : ComputableInPolyTime y input encUInt8) :
    ComputableInPolyTime (fun a => x a + y a) input encUInt8 :=
  (uint8_ofBitVec.comp (bitVec_add' (uint8_toBitVec.comp hx) (uint8_toBitVec.comp hy))).of_enc_eq
    fun _ => by simp [← UInt8.toBitVec_add]

/-- Modular subtraction on `UInt8` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_sub' {x y : α → UInt8}
    (hx : ComputableInPolyTime x input encUInt8)
    (hy : ComputableInPolyTime y input encUInt8) :
    ComputableInPolyTime (fun a => x a - y a) input encUInt8 :=
  (uint8_ofBitVec.comp (bitVec_sub' (uint8_toBitVec.comp hx) (uint8_toBitVec.comp hy))).of_enc_eq
    fun _ => by simp [← UInt8.toBitVec_sub]

/-- `UInt8.toNat` in binary (`encNat`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_toNat' {x : α → UInt8} (hx : ComputableInPolyTime x input encUInt8) :
    ComputableInPolyTime (fun a => (x a).toNat) input encNat :=
  (bitVec_toNat' (uint8_toBitVec.comp hx)).of_enc_eq fun _ => by simp

/-- `UInt8.ofNat` from binary (`encNat`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8_ofNat' {k : α → ℕ} (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun a => UInt8.ofNat (k a)) input encUInt8 :=
  (uint8_ofBitVec.comp (bitVec_ofNat' 8 hk)).of_enc_eq fun _ => rfl

/-! #### Operations on `FixedBytes n`, `List Byte`, and `ByteArray` -/

/-- Concatenating two `FixedBytes` values via `Fin.append` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem fixedBytes_append' {n m : ℕ} {x : α → FixedBytes n} {y : α → FixedBytes m}
    (hx : ComputableInPolyTime x input (encFixedBytes n))
    (hy : ComputableInPolyTime y input (encFixedBytes m)) :
    ComputableInPolyTime (fun a => Fin.append (x a) (y a)) input (encFixedBytes (n + m)) :=
  (bitsAppend (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encFixedBytes_append (x a) (y a)

/-- Bytewise XOR of two `FixedBytes n` strings is polynomial-time. -/
theorem fixedBytes_xor' {n : ℕ} {x y : α → FixedBytes n}
    (hx : ComputableInPolyTime x input (encFixedBytes n))
    (hy : ComputableInPolyTime y input (encFixedBytes n)) :
    ComputableInPolyTime (fun a i => x a i ^^^ y a i) input (encFixedBytes n) :=
  (bitsZipWithInput Bool.xor (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encFixedBytes_xor (x a) (y a)

/-- Prefix slicing `Fin.take m h (x a)` on `FixedBytes n` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem fixedBytes_take' {n : ℕ} (m : ℕ) (h : m ≤ n) {x : α → FixedBytes n}
    (hx : ComputableInPolyTime x input (encFixedBytes n)) :
    ComputableInPolyTime (fun a => Fin.take m h (x a)) input (encFixedBytes m) :=
  (bitsTakeWithInput (encoding_comp hx) (const (8 * m))).of_enc_eq fun a =>
    encFixedBytes_take m h (x a)

/-- Reading a fixed byte index `x a i` from `FixedBytes n` is polynomial-time. -/
theorem fixedBytes_get' {n : ℕ} {x : α → FixedBytes n} (i : Fin n)
    (hx : ComputableInPolyTime x input (encFixedBytes n)) :
    ComputableInPolyTime (fun a => x a i) input encByte :=
  (bitsTakeWithInput (bitsDropWithInput (encoding_comp hx) (const (8 * i.val)))
    (const 8)).of_enc_eq fun a => encByte_fixedBytes_apply (x a) i

/-- Prepending a `Byte` to a raw byte list (`encByteList`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteList_cons' {b : α → Byte} {xs : α → List Byte}
    (hb : ComputableInPolyTime b input encByte)
    (hxs : ComputableInPolyTime xs input encByteList) :
    ComputableInPolyTime (fun a => b a :: xs a) input encByteList :=
  (bitsAppend (encoding_comp hb) (encoding_comp hxs)).of_enc_eq fun a =>
    encByteList_cons (b a) (xs a)

/-- Concatenating raw byte lists (`encByteList`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteList_append' {xs ys : α → List Byte}
    (hxs : ComputableInPolyTime xs input encByteList)
    (hys : ComputableInPolyTime ys input encByteList) :
    ComputableInPolyTime (fun a => xs a ++ ys a) input encByteList :=
  (bitsAppend (encoding_comp hxs) (encoding_comp hys)).of_enc_eq fun a =>
    encByteList_append (xs a) (ys a)

/-- Unary length `(xs a).length` of a raw byte list (`encByteList`) is polynomial-time. -/
@[fun_prop]
theorem byteList_length' {xs : α → List Byte}
    (hxs : ComputableInPolyTime xs input encByteList) :
    ComputableInPolyTime (fun a => (xs a).length) input encUnary :=
  (unary_div' (length_bits_comp (encoding_comp hxs)) (const 8)).of_enc_eq fun a => by
    simp [length_encByteList]

/-- Prefix slicing `(xs a).take (k a)` of a raw byte list at a unary length is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteList_take' {xs : α → List Byte} {k : α → ℕ}
    (hxs : ComputableInPolyTime xs input encByteList)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => (xs a).take (k a)) input encByteList :=
  (bitsTakeWithInput (encoding_comp hxs) (unary_mul' (const 8) hk)).of_enc_eq fun a =>
    encByteList_take (xs a) (k a)

/-- Suffix slicing `(xs a).drop (k a)` of a raw byte list at a unary offset is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteList_drop' {xs : α → List Byte} {k : α → ℕ}
    (hxs : ComputableInPolyTime xs input encByteList)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => (xs a).drop (k a)) input encByteList :=
  (bitsDropWithInput (encoding_comp hxs) (unary_mul' (const 8) hk)).of_enc_eq fun a =>
    encByteList_drop (xs a) (k a)

/-- Defaulted byte lookup `(xs a).getD (i a) d` at a unary index is polynomial-time on
`encByteList`. -/
@[fun_prop, program_certificate]
theorem byteList_getD' {xs : α → List Byte} {i : α → ℕ}
    (hxs : ComputableInPolyTime xs input encByteList)
    (hi : ComputableInPolyTime i input encUnary) (d : Byte) :
    ComputableInPolyTime (fun a => (xs a).getD (i a) d) input encByte :=
  (ite' (unary_lt' hi (byteList_length' hxs))
    (Decoder.byte.computableInPolyTime.comp
      (bitsTakeWithInput (bitsDropWithInput (encoding_comp hxs) (unary_mul' (const 8) hi))
        (const 8)))
    (const d)).of_enc_eq fun a => by
    by_cases hlt : i a < (xs a).length
    · simp only [decide_eq_true hlt, ↓reduceIte, Function.comp_apply, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some, ← encByteList_drop,
        List.drop_eq_getElem_cons hlt, encByteList_cons, List.take_left' (length_encByte _),
        Decoder.byte_decode_enc]
    · simp [hlt, List.getD_eq_getElem?_getD]

/-- Pointwise XOR `(xs a).zipWith (· ^^^ ·) (ys a)` on raw byte lists is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteList_zipWith_xor' {xs ys : α → List Byte}
    (hxs : ComputableInPolyTime xs input encByteList)
    (hys : ComputableInPolyTime ys input encByteList) :
    ComputableInPolyTime (fun a => (xs a).zipWith (· ^^^ ·) (ys a)) input encByteList :=
  (bitsZipWithInput Bool.xor (encoding_comp hxs) (encoding_comp hys)).of_enc_eq fun a =>
    encByteList_zipWith_xor (xs a) (ys a)

/-- Convert a raw big-endian byte stream (`encByteList`) to a framed list (`encList encByte`). -/
theorem byteListToFramed : ComputableInPolyTime (fun xs : List Byte => xs)
    encByteList (encList encByte) :=
  ((map Decoder.byte.computableInPolyTime).comp
    (bitsRowsWithInput (byteList_length' id') (const 8) (of_eq fun _ => rfl))).of_enc_eq
    fun xs => by
      have hflat : (xs.map Cslib.Crypto.byteBitsBE).flatten = Cslib.Crypto.bytesToBitsBE xs := by
        rw [List.flatten_eq_flatMap, List.flatMap_map]
        exact (bytesToBitsBE_eq_flatMap xs).symm
      have hlen : ∀ w ∈ xs.map Cslib.Crypto.byteBitsBE, w.length = 8 :=
        fun _ hw => (List.mem_map.mp hw).elim fun b ⟨_, hb⟩ => hb ▸ length_encByte b
      simpa only [Function.comp_apply, encByteList_apply, ← hflat,
        ← List.length_map (f := Cslib.Crypto.byteBitsBE),
        Cslib.BitString.listRows_flatten _ hlen, List.map_map, Function.comp_def, ← encByte_apply,
        Decoder.byte_decode_enc] using congrArg (encList encByte) (List.map_id' xs).symm

/-- Convert a framed byte list (`encList encByte`) to a raw big-endian byte stream
(`encByteList`). -/
theorem framedToByteList : ComputableInPolyTime (fun xs : List Byte => xs)
    (encList encByte) encByteList :=
  (flatMapToBitsWithInput (f := fun _ b => Cslib.Crypto.byteBitsBE b)
    (id' (encIn := encList encByte))
    (byteBitsBE.comp (snd (encList encByte) encByte))).of_enc_eq fun xs =>
    bytesToBitsBE_eq_flatMap xs

/-- Prepending a `UInt8` to a raw `List UInt8` (`encUInt8List`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8List_cons' {u : α → UInt8} {xs : α → List UInt8}
    (hu : ComputableInPolyTime u input encUInt8)
    (hxs : ComputableInPolyTime xs input encUInt8List) :
    ComputableInPolyTime (fun a => u a :: xs a) input encUInt8List :=
  (bitsAppend (encoding_comp hu) (encoding_comp hxs)).of_enc_eq fun a =>
    encUInt8List_cons (u a) (xs a)

/-- Concatenating raw `List UInt8` values (`encUInt8List`) is polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8List_append' {xs ys : α → List UInt8}
    (hxs : ComputableInPolyTime xs input encUInt8List)
    (hys : ComputableInPolyTime ys input encUInt8List) :
    ComputableInPolyTime (fun a => xs a ++ ys a) input encUInt8List :=
  (bitsAppend (encoding_comp hxs) (encoding_comp hys)).of_enc_eq fun a =>
    encUInt8List_append (xs a) (ys a)

/-- Unary length `(xs a).length` of a raw `List UInt8` (`encUInt8List`) is polynomial-time. -/
@[fun_prop]
theorem uint8List_length' {xs : α → List UInt8}
    (hxs : ComputableInPolyTime xs input encUInt8List) :
    ComputableInPolyTime (fun a => (xs a).length) input encUnary :=
  (unary_div' (length_bits_comp (encoding_comp hxs)) (const 8)).of_enc_eq fun a => by
    simp [length_encUInt8List]

/-- Prefix slicing `(xs a).take (k a)` of a raw `List UInt8` at a unary length is
polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8List_take' {xs : α → List UInt8} {k : α → ℕ}
    (hxs : ComputableInPolyTime xs input encUInt8List)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => (xs a).take (k a)) input encUInt8List :=
  (bitsTakeWithInput (encoding_comp hxs) (unary_mul' (const 8) hk)).of_enc_eq fun a =>
    encUInt8List_take (xs a) (k a)

/-- Suffix slicing `(xs a).drop (k a)` of a raw `List UInt8` at a unary offset is
polynomial-time. -/
@[fun_prop, program_certificate]
theorem uint8List_drop' {xs : α → List UInt8} {k : α → ℕ}
    (hxs : ComputableInPolyTime xs input encUInt8List)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => (xs a).drop (k a)) input encUInt8List :=
  (bitsDropWithInput (encoding_comp hxs) (unary_mul' (const 8) hk)).of_enc_eq fun a =>
    encUInt8List_drop (xs a) (k a)

/-- Unary size `(x a).size` of a `ByteArray` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteArray_size' {x : α → ByteArray}
    (hx : ComputableInPolyTime x input encByteArray) :
    ComputableInPolyTime (fun a => (x a).size) input encUnary :=
  (unary_div' (length_bits_comp (encoding_comp hx)) (const 8)).of_enc_eq fun a => by
    simp [length_encByteArray]

/-- Concatenating `ByteArray` values `x a ++ y a` is polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteArray_append' {x y : α → ByteArray}
    (hx : ComputableInPolyTime x input encByteArray)
    (hy : ComputableInPolyTime y input encByteArray) :
    ComputableInPolyTime (fun a => x a ++ y a) input encByteArray :=
  (bitsAppend (encoding_comp hx) (encoding_comp hy)).of_enc_eq fun a =>
    encByteArray_append (x a) (y a)

/-- Extracting a slice `(x a).extract (b a) (e a)` from a `ByteArray` at unary endpoints is
polynomial-time. -/
@[fun_prop, program_certificate]
theorem byteArray_extract' {x : α → ByteArray} {b e : α → ℕ}
    (hx : ComputableInPolyTime x input encByteArray)
    (hb : ComputableInPolyTime b input encUnary)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => (x a).extract (b a) (e a)) input encByteArray :=
  (bitsTakeWithInput (bitsDropWithInput (encoding_comp hx) (unary_mul' (const 8) hb))
    (unary_mul' (const 8) (unary_sub' he hb))).of_enc_eq fun a => by
    simp [encByteArray_apply, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop, encUInt8List_take, encUInt8List_drop]

end ComputableInPolyTime

end Turing.MultiTapeTM
