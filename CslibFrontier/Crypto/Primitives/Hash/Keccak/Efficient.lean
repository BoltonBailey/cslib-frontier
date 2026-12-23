/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Crypto.Primitives.Hash.Keccak.Circuit
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform polynomial-time certificates for SHA3-256, SHA3-512 and SHAKE256

This module gives uniform multitape-Turing-machine certificates for the byte-oriented FIPS 202
functions in `CslibFrontier.Crypto.Primitives.Hash.Keccak`. A byte is represented by exactly eight
bits in the same least-significant-bit-first order as the executable specification. Byte strings
use the ordinary framed list encoding, and an XOF request pairs that string with a unary output
length. The unary length charges every requested output byte.

The fixed Keccak-p[1600, 24] transformation is realized by the direct retained Boolean circuit in
`CslibFrontier.Crypto.Primitives.Hash.Keccak.Circuit`: the uniform certificate below is derived
from that construction, not from a finite-function table. Its named compiler separately retains
exact time, workspace, input, output, and complete generated transition-table size. The surrounding
variable-length sponge proofs in this module are asymptotic certificates; they do not claim a
concrete bound for the whole sponge.

## Main definitions

* `Cslib.Crypto.Keccak.encByteLE`: the exact eight-bit, least-significant-bit-first byte encoding.
* `Cslib.Crypto.Keccak.encByteStringLE`, `Cslib.Crypto.Keccak.decByteStringLE`: framed lists of
  encoded bytes and their strict partial decoder.
* `Cslib.Crypto.Keccak.bitsToBytesLE`: decode a fixed number of little-endian bytes from raw bits.
* `Cslib.Crypto.Keccak.encByteXofInput`: a byte string followed by a unary output-byte count.
* `Cslib.Crypto.Keccak.encSpongeView`: framed rate bits followed by framed capacity bits.

## Main results

* `Cslib.Crypto.Keccak.computableInPolyTime_bytesToBitsLE`,
  `Cslib.Crypto.Keccak.computableInPolyTime_bitsToBytesLE`: polynomial-time LE byte/bit conversion.
* `Cslib.Crypto.Keccak.computableInPolyTime_byteSponge`: every fixed lane-aligned layout and
  suffix has a uniform polynomial-time byte-sponge implementation.
* `Cslib.Crypto.Keccak.computableInPolyTime_sha3256`: uniform polynomial time for SHA3-256.
* `Cslib.Crypto.Keccak.computableInPolyTime_sha3512`: uniform polynomial time for SHA3-512.
* `Cslib.Crypto.Keccak.computableInPolyTime_shake256`: uniform polynomial time for SHAKE256,
  including its requested output length.
-/

public section

namespace Cslib.Crypto.Keccak

open Cslib Turing.MultiTapeTM

/-- A byte as its eight FIPS 202 bits, least significant bit first. -/
@[expose] def encByteLE : Fin 256 ↪ List Bool where
  toFun := byteBitsLE
  inj' := by
    intro a b h
    have := congrArg bitsToByteLE h
    simpa using this

/-- A byte string as an ordinary framed list of eight-bit little-endian bytes. -/
abbrev encByteStringLE : List (Fin 256) ↪ List Bool := encList encByteLE

/-- The input to a byte XOF: framed little-endian bytes, followed by a unary output-byte count. -/
abbrev encByteXofInput : (List (Fin 256) × ℕ) ↪ List Bool :=
  encProd encByteStringLE encUnary

/-- A split Keccak state as a framed pair: the `64 * rateLanes` rate bits first, then the
`64 * capacityLanes` capacity bits. -/
abbrev encSpongeView (layout : SpongeLayout) : SpongeView layout ↪ List Bool :=
  encProd (encBitString (64 * layout.rateLanes))
    (encBitString (64 * layout.capacityLanes))

/-- Expand a framed LE byte string into raw little-endian bits (`bytesToBitsLE`) in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_bytesToBitsLE :
    ComputableInPolyTime bytesToBitsLE encByteStringLE encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput .id'
    ((ComputableInPolyTime.snd encByteStringLE encByteLE).of_enc_eq fun _ => rfl)

@[local fun_prop]
private theorem cpt_bitsToByteLE {α : Type} {input : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => bitsToByteLE (w x)) input encByteLE := by
  have hval : ComputableInPolyTime (fun x => BitString.lsbValue ((w x).take 8)) input encNat :=
    ComputableInPolyTime.bitsLsbValue (by realize_ppt)
  exact (ComputableInPolyTime.bitsLow (ComputableInPolyTime.const 8) hval).of_enc_eq fun x => by
    simp only [encByteLE, Function.Embedding.coeFn_mk, byteBitsLE, bitsToByteLE, encBits_apply]

/-- Strict partial decoder for `encByteLE`: accepts exactly 8-bit words. -/
private def decByteLE : PartialDecoder encByteLE :=
  PartialDecoder.checked
    (fun bits => if bits.length == 8 then some (bitsToByteLE bits) else none)
    (fun b => by
      simp only [encByteLE, Function.Embedding.coeFn_mk, byteBitsLE,
        BitString.length_lowBits, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      exact bitsToByteLE_byteBitsLE b)
    (by realize_ppt)

/-- Strict partial decoder for `encByteStringLE`. -/
def decByteStringLE : PartialDecoder encByteStringLE :=
  PartialDecoder.list decByteLE

/-- Decode `n` consecutive little-endian bytes from a raw bit string (zero-padding short tails). -/
@[expose] def bitsToBytesLE (n : ℕ) (bits : List Bool) : List (Fin 256) :=
  (List.range n).map fun i => bitsToByteLE ((bits.drop (8 * i)).take 8)

/-- `bitsToBytesLE` always returns exactly `n` bytes. -/
@[simp] theorem length_bitsToBytesLE (n : ℕ) (bits : List Bool) :
    (bitsToBytesLE n bits).length = n := by
  simp [bitsToBytesLE]

/-- `bitsToBytesLE` recovers any byte list of length `n` from `bytesToBitsLE`. -/
theorem bitsToBytesLE_bytesToBitsLE {n : ℕ} {bs : List (Fin 256)} (hlen : bs.length = n) :
    bitsToBytesLE n (bytesToBitsLE bs) = bs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi' : i < bs.length := hlen.symm ▸ (by simpa using hi)
  have hslice : ((bytesToBitsLE bs).drop (8 * i)).take 8 = byteBitsLE bs[i] := by
    have hsplit : bs = bs.take i ++ bs[i] :: bs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
    conv_lhs => rw [hsplit]
    simp only [bytesToBitsLE, List.flatMap_append, List.flatMap_cons]
    have hpre : ((bs.take i).flatMap byteBitsLE).length = 8 * i := by
      change (bytesToBitsLE (bs.take i)).length = 8 * i
      rw [length_bytesToBitsLE, List.length_take, Nat.min_eq_left hi'.le]
    rw [List.drop_left' hpre, List.take_left' (by simp [byteBitsLE])]
  simp only [bitsToBytesLE, List.getElem_map, List.getElem_range, hslice, bitsToByteLE_byteBitsLE]

/-- Decoding `n` little-endian bytes from raw bits is polynomial-time when `n` is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_bitsToBytesLE {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {bits : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbits : ComputableInPolyTime bits input encBits) :
    ComputableInPolyTime (fun x => bitsToBytesLE (n x) (bits x)) input encByteStringLE := by
  realize_ppt [bitsToBytesLE]

@[local fun_prop] private theorem computableInPolyTime_toBlocks (rate : ℕ) :
    ComputableInPolyTime (BitString.toBlocks rate) encBits
      (encList (encBitString rate)) := by
  have hraw : ComputableInPolyTime
      (fun p : List Bool × ℕ => (List.range rate).map fun i => p.1.getD (p.2 * rate + i) false)
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : List Bool × ℕ => fun i : Fin rate => p.1.getD (p.2 * rate + i) false)
      (encProd encBits encUnary) (encBitString rate) :=
    hraw.of_enc_eq fun _ => by simp [encBitString, List.map_range_eq_ofFn]
  exact (by realize_ppt : ComputableInPolyTime
      (fun bits : List Bool => (List.range (bits.length / rate)).map fun b =>
        fun i : Fin rate => bits.getD (b * rate + i) false)
      encBits (encList (encBitString rate))).of_enc_eq fun bits => by
    rw [BitString.toBlocks_eq_map_range]

private theorem computableInPolyTime_keccakP1600Bits : ComputableInPolyTime
    (fun bits : BitString 1600 => stateBits (keccakP1600Rounds24 (stateOfBits bits)))
    (encBitString 1600) (encBitString 1600) :=
  (Cslib.Circuits.Boolean.computableInPolyTime_evalFixedCircuit
    keccakP1600Circuit).of_enc_eq fun bits =>
      congrArg (encBitString 1600) (eval_keccakP1600Circuit bits).symm

/-- Keccak-p[1600, 24] is polynomial-time on every fixed rate/capacity split, by encoding the
split as the exact flat state consumed by the retained circuit and converting the result back. -/
theorem computableInPolyTime_keccakP1600Rounds24View (layout : SpongeLayout) :
    ComputableInPolyTime (keccakP1600Rounds24View layout)
      (encSpongeView layout) (encSpongeView layout) := by
  have h₁ : ComputableInPolyTime (fun bits => toSpongeView layout (stateOfBits bits))
      (encBitString 1600) (encSpongeView layout) := .of_finite _
  have h₂ : ComputableInPolyTime (fun state => stateBits (ofSpongeView layout state))
      (encSpongeView layout) (encBitString 1600) := .of_finite _
  exact (h₁.comp (computableInPolyTime_keccakP1600Bits.comp h₂)).of_enc_eq fun _ => by
    simp only [Function.comp_apply, keccakP1600Rounds24View, stateOfBits_stateBits]

@[local fun_prop] private theorem computableInPolyTime_absorb (layout : SpongeLayout) :
    ComputableInPolyTime
      (Sponge.absorb (keccakP1600Rounds24View layout))
      (encList (encBitString (64 * layout.rateLanes))) (encSpongeView layout) := by
  let encStep := encProd (encSpongeView layout) (encBitString (64 * layout.rateLanes))
  have hrate : ComputableInPolyTime
      (fun p : SpongeView layout × BitString (64 * layout.rateLanes) => List.ofFn p.1.1)
      encStep encBits :=
    (by realize_ppt : ComputableInPolyTime (fun p => p.1.1) encStep
      (encBitString (64 * layout.rateLanes))).of_enc_eq fun _ => rfl
  have hblock : ComputableInPolyTime
      (fun p : SpongeView layout × BitString (64 * layout.rateLanes) => List.ofFn p.2)
      encStep encBits :=
    (by realize_ppt : ComputableInPolyTime (fun p => p.2) encStep
      (encBitString (64 * layout.rateLanes))).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime
      (fun p : SpongeView layout × BitString (64 * layout.rateLanes) => p.1.1 + p.2)
      encStep (encBitString (64 * layout.rateLanes)) :=
    (ComputableInPolyTime.bitsZipWithInput Bool.xor hrate hblock).of_enc_eq fun p =>
      Cslib.BitString.ofFn_add p.1.1 p.2
  have _ := computableInPolyTime_keccakP1600Rounds24View layout
  exact ComputableInPolyTime.foldl_of_bounded_growth
    (encA := encBitString (64 * layout.rateLanes)) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (growth := 0) fun _ _ => by simp [encSpongeView]

@[local fun_prop] private theorem computableInPolyTime_iteratePermutation (layout : SpongeLayout) :
    ComputableInPolyTime
      (fun p : SpongeView layout × ℕ =>
        (keccakP1600Rounds24View layout)^[p.2] p.1)
      (encProd (encSpongeView layout) encUnary) (encSpongeView layout) :=
  ComputableInPolyTime.iterate_of_bounded_growth (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_keccakP1600Rounds24View layout) (growth := 0) fun _ => by
      simp [encSpongeView]

private theorem squeeze_eq_map_range {R C O : Type*} (P : R × C → R × C)
    (out : R × C → O) (count : ℕ) (state : R × C) :
    Sponge.squeeze P out count state =
      (List.range count).map fun i => out (P^[i] state) := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    rw [Sponge.squeeze, ih]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    cases i <;> simp [← Function.iterate_succ_apply, Function.iterate_succ_apply']

@[local fun_prop] private theorem computableInPolyTime_squeezeRates (layout : SpongeLayout) :
    ComputableInPolyTime
      (fun p : SpongeView layout × ℕ =>
        Sponge.squeeze (keccakP1600Rounds24View layout) Prod.fst p.2 p.1)
      (encProd (encSpongeView layout) encUnary)
      (encList (encBitString (64 * layout.rateLanes))) :=
  (by realize_ppt : ComputableInPolyTime
      (fun p : SpongeView layout × ℕ => (List.range p.2).map fun i =>
        ((keccakP1600Rounds24View layout)^[i] p.1).1)
      (encProd (encSpongeView layout) encUnary)
      (encList (encBitString (64 * layout.rateLanes)))).of_enc_eq fun _ => by
    rw [squeeze_eq_map_range]

@[local fun_prop] private theorem computableInPolyTime_squeezeBytesFor (layout : SpongeLayout) :
    ComputableInPolyTime
      (fun p : List (BitString (64 * layout.rateLanes)) × ℕ =>
        squeezeBytesFor layout p.1 p.2)
      (encProd (encList (encBitString (64 * layout.rateLanes))) encUnary)
      encByteStringLE :=
  ComputableInPolyTime.flatMapWithInput (by realize_ppt [Sponge.hashBlocks])
    ((ComputableInPolyTime.of_finite (rateBytesFor layout)).comp (by realize_ppt))

/-- For every fixed Keccak-p[1600] lane split and suffix, the executable byte sponge is uniformly
polynomial-time in the framed input bytes and the unary requested output length. -/
@[fun_prop] theorem computableInPolyTime_byteSponge (layout : SpongeLayout)
    (suffix : List Bool) :
    ComputableInPolyTime
      (fun p : List (Fin 256) × ℕ => byteSponge layout suffix p.1 p.2)
      encByteXofInput encByteStringLE := by
  have _ : ComputableInPolyTime
      (fun p : List (Fin 256) × ℕ => p.2 ⌈/⌉ (8 * layout.rateLanes))
      encByteXofInput encUnary :=
    (by realize_ppt : ComputableInPolyTime
        (fun p : List (Fin 256) × ℕ => (p.2 + 8 * layout.rateLanes - 1) / (8 * layout.rateLanes))
        encByteXofInput encUnary).of_enc_eq fun _ => rfl
  realize_ppt [byteSponge, bitSponge, pad10star1]

/-- SHA3-256 is uniformly polynomial-time in its framed little-endian input bytes. -/
@[fun_prop] theorem computableInPolyTime_sha3256 :
    ComputableInPolyTime sha3256 encByteStringLE encByteStringLE := by
  realize_ppt [sha3256]

/-- SHA3-512 is uniformly polynomial-time in its framed little-endian input bytes. -/
@[fun_prop] theorem computableInPolyTime_sha3512 :
    ComputableInPolyTime sha3512 encByteStringLE encByteStringLE := by
  realize_ppt [sha3512]

/-- SHAKE256 is uniformly polynomial-time when the requested number of output bytes is unary. -/
@[fun_prop] theorem computableInPolyTime_shake256 :
    ComputableInPolyTime (fun p : List (Fin 256) × ℕ => shake256 p.1 p.2)
      encByteXofInput encByteStringLE := by
  simpa only [shake256, byteXof] using
    computableInPolyTime_byteSponge shake256Layout [true, true, true, true]

end Cslib.Crypto.Keccak
