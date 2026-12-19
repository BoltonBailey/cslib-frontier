/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for `Encodings.BitVec` and `Encodings.Bytes`

Verifies bit-level encodings (LSB-first `encBitVec` vs. big-endian `encByte`, `encUInt8`,
`encFixedBytes`, `encByteList`, `encUInt8List`, and `encByteArray`), strict optional and total
decoders, `scoped grind` length/round-trip laws, `dec_structure` / `dec_enc%` integration on a
domain structure mixing all five representations, and one-line `realize_ppt` lowering of a typed
domain-separated XOR-masking specification to `MultiTapeTM` `ComputableInPolyTime` and `IsPPTOn`.
-/

public section

namespace CslibFrontierTests.Computability.EncodingsBytesBitVec

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Turing.MultiTapeTM

/-! ### Bit-level encoding and endianness checks -/

-- LSB-first `encBitVec` vs. big-endian `encByte` / `encUInt8` on concrete values.
example :
    encBitVec 4 5#4 = [true, false, true, false] ∧
    decBitVec 4 [true, false, true, false] = some 5#4 ∧
    decBitVec 4 [true, false] = none ∧
    encBitVec 8 1#8 = [true, false, false, false, false, false, false, false] ∧
    encByte ⟨0x01, by decide⟩ = [false, false, false, false, false, false, false, true] ∧
    encByte ⟨0xA5, by decide⟩ = [true, false, true, false, false, true, false, true] ∧
    encUInt8 (0x01 : UInt8) = [false, false, false, false, false, false, false, true] ∧
    encUInt8 (0x81 : UInt8) = [true, false, false, false, false, false, false, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Concrete `FixedBytes`, `List Byte`, `List UInt8`, and `ByteArray` serializations.
example :
    let b0 : Byte := ⟨0x80, by decide⟩
    let b1 : Byte := ⟨0x01, by decide⟩
    let fb : FixedBytes 2 := ![b0, b1]
    encFixedBytes 2 fb =
      [true, false, false, false, false, false, false, false,
       false, false, false, false, false, false, false, true] ∧
    encByteList [b0, b1] = encFixedBytes 2 fb ∧
    encUInt8List [0x80, 0x01] = encFixedBytes 2 fb ∧
    encByteArray [0x80, 0x01].toByteArray = encFixedBytes 2 fb :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Strict decoders accept exact encodings and reject short and overlong inputs.
example :
    let bits9 := List.replicate 9 false
    decBitVec 4 [true, false, true, false, true] = none ∧
    decByte [true, false, true, false, false, true, false, true] = some ⟨0xA5, by decide⟩ ∧
    decByte [true, false] = none ∧
    decByte bits9 = none ∧
    decUInt8 [false, false, false, false, false, false, false, true] = some (0x01 : UInt8) ∧
    decUInt8 [true] = none ∧
    decUInt8 bits9 = none ∧
    decFixedBytes 1 [true, false, false, false, false, false, false, false] =
      some ![⟨0x80, by decide⟩] ∧
    decFixedBytes 2 [true, false, false, false, false, false, false, false] = none ∧
    decFixedBytes 1 bits9 = none ∧
    decByteList [false, false, false, false, false, false, false, true] =
      some [⟨0x01, by decide⟩] ∧
    decByteList [true, false, true] = none ∧
    decByteList bits9 = none ∧
    decUInt8List [false, false, false, false, false, false, false, true] = some [0x01] ∧
    decUInt8List [true, false, true] = none ∧
    decUInt8List bits9 = none ∧
    decByteArray [false, false, false, false, false, false, false, true] =
      some [0x01].toByteArray ∧
    decByteArray [true, false, true] = none ∧
    decByteArray bits9 = none :=
  ⟨rfl,
   (decByte_eq_some_iff _ _).2 rfl,
   (decByte_eq_none_iff _).2 (by decide),
   (decByte_eq_none_iff _).2 (by decide),
   (decUInt8_eq_some_iff _ _).2 rfl,
   (decUInt8_eq_none_iff _).2 (by decide),
   (decUInt8_eq_none_iff _).2 (by decide),
   (decFixedBytes_eq_some_iff _ _ _).2 rfl,
   (decFixedBytes_eq_none_iff _ _).2 (by decide),
   (decFixedBytes_eq_none_iff _ _).2 (by decide),
   (decByteList_eq_some_iff _ _).2 rfl,
   (decByteList_eq_none_iff _).2 (by decide),
   (decByteList_eq_none_iff _).2 (by decide),
   (decUInt8List_eq_some_iff _ _).2 rfl,
   (decUInt8List_eq_none_iff _).2 (by decide),
   (decUInt8List_eq_none_iff _).2 (by decide),
   (decByteArray_eq_some_iff _ _).2 rfl,
   (decByteArray_eq_none_iff _).2 (by decide),
   (decByteArray_eq_none_iff _).2 (by decide)⟩

-- Boundary values: `n = 0` (`BitVec 0`, `FixedBytes 0`), empty byte lists, and `ByteArray.empty`.
example :
    encBitVec 0 0#0 = [] ∧
    decBitVec 0 [] = some 0#0 ∧
    decBitVec 0 [false] = none ∧
    encFixedBytes 0 Fin.elim0 = [] ∧
    decFixedBytes 0 [] = some Fin.elim0 ∧
    decFixedBytes 0 [false] = none ∧
    encByteList [] = [] ∧
    decByteList [] = some [] ∧
    encUInt8List [] = [] ∧
    decUInt8List [] = some [] ∧
    encByteArray ByteArray.empty = [] ∧
    decByteArray [] = some ByteArray.empty :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   (decFixedBytes_eq_some_iff 0 [] Fin.elim0).2 rfl,
   (decFixedBytes_eq_none_iff 0 [false]).2 (by decide),
   rfl,
   (decByteList_eq_some_iff [] []).2 rfl,
   rfl,
   (decUInt8List_eq_some_iff [] []).2 rfl,
   encByteArray_empty,
   (decByteArray_eq_some_iff [] ByteArray.empty).2 encByteArray_empty.symm⟩

-- `scoped grind` discharges length, concatenation, and round-trip goals automatically.
example (x y : BitVec 32) (z : BitVec 16) (b : Byte) (fb : FixedBytes 16)
    (xs ys : List Byte) (a : ByteArray) :
    (encBitVec 48 (x ++ z)).length = 48 ∧
    decBitVec 32 (encBitVec 32 (x ^^^ y)) = some (x ^^^ y) ∧
    (encByte b).length = 8 ∧
    (encFixedBytes 16 fb).length = 128 ∧
    (encByteList (xs ++ ys)).length = 8 * xs.length + 8 * ys.length ∧
    decByteArray (encByteArray a) = some a := by
  grind

/-! ### `dec_structure` integration across typed byte and `BitVec` fields -/

/-- Domain-separated packet combining all five typed byte/bitvector representations. -/
structure MaskedPacket where
  /-- Protocol domain-separation tag byte. -/
  domain : UInt8
  /-- Fixed 16-byte nonce. -/
  nonce : FixedBytes 16
  /-- 32-bit block counter. -/
  counter : BitVec 32
  /-- Raw big-endian message payload. -/
  payload : List Byte
  /-- Associated data byte array. -/
  aad : ByteArray

/-- MultiTapeTM encoding and total polynomial-time decoder for `MaskedPacket`. -/
dec_structure encMaskedPacket decMaskedPacket : MaskedPacket where
  domain : Decoder.uint8,
  nonce : (Decoder.fixedBytes 16),
  counter : (Decoder.bitVec 32),
  payload : Decoder.byteList,
  aad : Decoder.byteArray

example (p : MaskedPacket) :
    (dec_enc% decMaskedPacket) = encMaskedPacket ∧
    encMaskedPacket p =
      encProd encUInt8
        (encProd (encFixedBytes 16)
          (encProd (encBitVec 32) (encProd encByteList encByteArray)))
        (p.domain, p.nonce, p.counter, p.payload, p.aad) ∧
    decMaskedPacket.decode (encMaskedPacket p) = p :=
  ⟨rfl, rfl, decMaskedPacket.decode_enc p⟩

/-! ### Typed cryptographic-style specification lowered via `realize_ppt` -/

/-- Domain-separated nonce/counter XOR-masking step on `MaskedPacket`. -/
@[expose] def maskPacket (p : MaskedPacket) : MaskedPacket :=
  let maskHead : Byte :=
    byteEquivUInt8.symm (p.domain ^^^ UInt8.ofBitVec (p.counter.truncate 8))
  let maskStream : List Byte := maskHead :: p.nonce.toList
  { domain := p.domain + 1
    nonce := p.nonce
    counter := p.counter + 1#32
    payload := p.payload.zipWith (· ^^^ ·) maskStream
    aad := p.aad ++ [p.domain].toByteArray }

/-- `maskPacket` lowers directly to a `MultiTapeTM` polynomial-time certificate. -/
theorem maskPacket_polyTime :
    ComputableInPolyTime maskPacket encMaskedPacket encMaskedPacket := by
  realize_ppt [maskPacket]

/-- Randomized fresh-nonce variant sampling a 128-bit nonce and applying XOR masking. -/
@[expose] noncomputable def sampleMaskedPacket (p : MaskedPacket) : ProbComp MaskedPacket := do
  let nonceBits ← BitString.sampleList 128
  let freshNonce := (Decoder.fixedBytes 16).decode nonceBits
  let tag : UInt8 := p.domain ^^^ UInt8.ofBitVec (p.counter.truncate 8)
  let maskStream : List Byte := byteEquivUInt8.symm tag :: freshNonce.toList
  pure {
    domain := tag
    nonce := freshNonce
    counter := p.counter + 1#32
    payload := p.payload.zipWith (· ^^^ ·) maskStream
    aad := p.aad }

/-- `sampleMaskedPacket` lowers directly to a `MultiTapeTM` `IsPPTOn` certificate. -/
theorem sampleMaskedPacket_isPPTOn :
    IsPPTOn encMaskedPacket encMaskedPacket sampleMaskedPacket := by
  realize_ppt [sampleMaskedPacket]

/-! ### Additional `BitVec`, `FixedBytes`, `List Byte`, `List UInt8`, and `ByteArray` lowerings -/

-- BitVec bitwise, concatenation, extraction, zero-extension, and equality lowerings.
example : ComputableInPolyTime
    (fun p : BitVec 16 × BitVec 16 =>
      let joined : BitVec 32 := p.1 ++ p.2
      let hi : BitVec 8 := joined.extractLsb 31 24
      let ext : BitVec 16 := hi.zeroExtend 16
      ((ext ^^^ ~~~p.1) &&& (p.2 ||| 1#16)) == p.1)
    (encProd (encBitVec 16) (encBitVec 16)) encBool := by
  realize_ppt

-- FixedBytes append/take/toList, raw byte-list slicing/indexing, `List UInt8`, and `ByteArray`.
example : ComputableInPolyTime
    (fun (p : FixedBytes 16 × FixedBytes 8) =>
      let joined : FixedBytes 24 := Fin.append p.1 p.2
      let pref : FixedBytes 8 := Fin.take 8 (by decide) joined
      pref.toList)
    (encProd (encFixedBytes 16) (encFixedBytes 8)) encByteList := by
  realize_ppt

example : ComputableInPolyTime
    (fun (p : List Byte × List UInt8 × ByteArray) =>
      let (xs, us, arr) := p
      let headByte : Byte := xs.getD 0 (⟨0, by decide⟩ : Byte)
      (headByte :: (xs.take 4 ++ xs.drop 4),
        (us ++ us).take us.length,
        arr.extract 0 arr.size))
    (encProd encByteList (encProd encUInt8List encByteArray))
    (encProd encByteList (encProd encUInt8List encByteArray)) := by
  realize_ppt

-- Bytewise `FixedBytes` XOR and constant-index byte extraction lower directly.
example (i : Fin 16) :
    ComputableInPolyTime
      (fun p : FixedBytes 16 × FixedBytes 16 =>
        ((fun j => p.1 j ^^^ p.2 j) : FixedBytes 16) i)
      (encProd (encFixedBytes 16) (encFixedBytes 16)) encByte :=
  ComputableInPolyTime.fixedBytes_get' i
    (ComputableInPolyTime.fixedBytes_xor'
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))

-- Round-trip between raw `encByteList` and framed `encList encByte` via polytime bridges.
example :
    ComputableInPolyTime (fun xs : List Byte => xs) encByteList encByteList :=
  ComputableInPolyTime.framedToByteList.comp ComputableInPolyTime.byteListToFramed

-- Strict decoders lower directly through `realize_ppt`.
example :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => (decBitVec 8 p.1, decByteList p.2))
      (encProd encBits encBits)
      (encProd (encSilentOption (encBitVec 8)) (encSilentOption encByteList)) := by
  realize_ppt

end CslibFrontierTests.Computability.EncodingsBytesBitVec

end
