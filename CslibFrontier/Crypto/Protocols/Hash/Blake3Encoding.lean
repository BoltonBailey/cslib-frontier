/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree

/-!
# Canonical Domain Encodings and Strict Decoders for BLAKE3 Tree Mode

Canonical `enc_structure` encodings, total polynomial-time `Decoder`s, and strict
`PartialDecoder`s for BLAKE3 tree-mode compression inputs, outputs, chunks, multi-mode tree
queries, and mode-tagged chunk queries ([C2SPBLAKE3], Sections 1.1, 2.4, 3.1, and 4.1–4.3).

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.1, 2.4, 3.1, and 4.1–4.3.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-- A full structured multi-mode input `(key, mode, chunks)` to BLAKE3 `treeRoot`. -/
structure TreeQuery (CV Block : Type) where
  /-- Initial 8-word chaining value (IV or secret key). -/
  key : CV
  /-- BLAKE3 mode flag (`hash`, `keyedHash`, `deriveKeyContext`, `deriveKeyMaterial`). -/
  mode : Mode
  /-- Sequence of chunks (valid inputs are non-empty). -/
  chunks : List (Chunk Block)
  deriving DecidableEq

/-- A structured mode-tagged query `(mode, chunks)` across BLAKE3 compression mode flags. -/
structure ModeQuery (Block : Type) where
  /-- BLAKE3 compression mode (`hash`, `keyedHash`, `deriveKeyContext`, `deriveKeyMaterial`). -/
  mode : Mode
  /-- Sequence of chunks (valid queries are non-empty). -/
  chunks : List (Chunk Block)
  deriving DecidableEq

/-- Two-bit equivalence for `Blake3Tree.Mode`. -/
@[expose] def modeEquivBoolProd : Mode ≃ Bool × Bool where
  toFun
    | .hash => (false, false)
    | .keyedHash => (false, true)
    | .deriveKeyContext => (true, false)
    | .deriveKeyMaterial => (true, true)
  invFun
    | (false, false) => .hash
    | (false, true) => .keyedHash
    | (true, false) => .deriveKeyContext
    | (true, true) => .deriveKeyMaterial
  left_inv m := by cases m <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Canonical 2-bit encoding of `Mode`. -/
abbrev encMode : Mode ↪ List Bool :=
  modeEquivBoolProd.toEmbedding.trans (encProd encBool encBool)

/-- Total polynomial-time decoder for `Mode`. -/
@[expose] def decMode : Decoder encMode :=
  (Decoder.bool.pair Decoder.bool).mapEquiv modeEquivBoolProd

/-- Structure encoding of `BlockInput Block` (block with unary `blockLen`). -/
enc_structure encBlockInput (Block : Type) (encBlock : Block ↪ List Bool) :
    BlockInput Block where
  block : encBlock, blockLen : encUnary

/-- Structure encoding of `Chunk Block` (unary `blockLen` per block). -/
enc_structure encChunk (Block : Type) (encBlock : Block ↪ List Bool) : Chunk Block where
  first : (encBlockInput Block encBlock), rest : (encList (encBlockInput Block encBlock))

/-- Structure encoding of `CompressInput CV Block` (unary `counter` and `blockLen`). -/
enc_structure encCompressInput (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : CompressInput CV Block where
  cv : encCV, block : encBlock, counter : encUnary, blockLen : encUnary, flags : (encBitVec 32)

/-- Structure encoding of `Output CV Block` (unary `counter` and `blockLen`). -/
enc_structure encOutput (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : Output CV Block where
  inputCV : encCV, block : encBlock, counter : encUnary, blockLen : encUnary, flags : (encBitVec 32)

/-- Structure encoding of `TreeQuery CV Block` (unary `blockLen` per block). -/
enc_structure encTreeQuery (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : TreeQuery CV Block where
  key : encCV, mode : encMode, chunks : (encList (encChunk Block encBlock))

/-- Structure encoding of `ModeQuery Block` (unary `blockLen` per block). -/
enc_structure encModeQuery (Block : Type) (encBlock : Block ↪ List Bool) :
    ModeQuery Block where
  mode : encMode, chunks : (encList (encChunk Block encBlock))

section Decoders

variable {CV Block : Type} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}

/-- Framed list encoding of `List (Chunk Block)`. -/
abbrev encChunks (encBlock : Block ↪ List Bool) : List (Chunk Block) ↪ List Bool :=
  encList (encChunk Block encBlock)

/-- Total polynomial-time decoder for `BlockInput Block`. -/
@[expose] def decBlockInput (decBlock : Decoder encBlock) :
    Decoder (encBlockInput Block encBlock) :=
  (decBlock.pair Decoder.unary).map (fun p => ⟨p.1, p.2⟩) (fun b => (b.block, b.blockLen))
    (fun _ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `Chunk Block`. -/
@[expose] def decChunk (decBlock : Decoder encBlock) : Decoder (encChunk Block encBlock) :=
  ((decBlockInput decBlock).pair (decBlockInput decBlock).list).map (fun p => ⟨p.1, p.2⟩)
    (fun c => (c.first, c.rest)) (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `List (Chunk Block)`. -/
@[expose] def partialDecChunks (decBlock : Decoder encBlock) :
    PartialDecoder (encChunks encBlock) :=
  PartialDecoder.ofDecoder (decChunk decBlock).list

/-- Total polynomial-time decoder for `CompressInput CV Block`. -/
@[expose] def decCompressInput (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    Decoder (encCompressInput CV Block encCV encBlock) :=
  (decCV.pair (decBlock.pair (Decoder.unary.pair (Decoder.unary.pair (Decoder.bitVec 32))))).map
    (fun ⟨cv, block, counter, blockLen, flags⟩ => ⟨cv, block, counter, blockLen, flags⟩)
    (fun i => (i.cv, i.block, i.counter, i.blockLen, i.flags)) (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `CompressInput CV Block`. -/
@[expose] def partialDecCompressInput (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    PartialDecoder (encCompressInput CV Block encCV encBlock) :=
  PartialDecoder.ofDecoder (decCompressInput decCV decBlock)

/-- Strict canonical partial decoder for `TreeQuery CV Block`. -/
@[expose] def partialDecTreeQuery (decCV : Decoder encCV) (decBlock : Decoder encBlock) :
    PartialDecoder (encTreeQuery CV Block encCV encBlock) :=
  PartialDecoder.ofDecoder <|
    (decCV.pair (decMode.pair (decChunk decBlock).list)).map
      (fun ⟨key, mode, chunks⟩ => ⟨key, mode, chunks⟩) (fun q => (q.key, q.mode, q.chunks))
      (fun _ => rfl) (fun _ => rfl)

/-- Strict canonical partial decoder for `ModeQuery Block`. -/
@[expose] def partialDecModeQuery (decBlock : Decoder encBlock) :
    PartialDecoder (encModeQuery Block encBlock) :=
  PartialDecoder.ofDecoder <|
    (decMode.pair (decChunk decBlock).list).map
      (fun ⟨mode, chunks⟩ => ⟨mode, chunks⟩) (fun q => (q.mode, q.chunks))
      (fun _ => rfl) (fun _ => rfl)

/-- Encoding of `(param, compressInput)`. -/
abbrev encParamCompress {Param : Type} (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    Param × CompressInput CV Block ↪ List Bool :=
  encProd encParam (encCompressInput CV Block encCV encBlock)

/-- Encoding of `(param, leftCV, rightCV)`. -/
abbrev encParamPairCV {Param : Type} (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) :
    Param × CV × CV ↪ List Bool :=
  encProd encParam (encProd encCV encCV)

end Decoders

end Cslib.Crypto.Protocols.Hash.Blake3
