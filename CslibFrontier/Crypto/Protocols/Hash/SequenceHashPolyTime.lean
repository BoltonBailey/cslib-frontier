/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Protocols.Hash.SequenceHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Canonical Encodings and Polynomial-Time Certificates for `SequenceHash` and `SequenceMAC`

Canonical `dec_structure` encodings, total polynomial-time `Decoder`s, strict `PartialDecoder`s,
and uniform `ComputableInPolyTime` certificates for `SequenceHash`/`SequenceMAC` framing, outer
hash body computation (`outerBody`), and deterministic collision extraction
(`extractSequenceCollision`) from `SequenceHash`, reusing the canonical 8-bit big-endian byte
encodings `Turing.MultiTapeTM.encByte` and `Turing.MultiTapeTM.encByteList`.

## References

* [O. Wright, S. Arciszewski, *SequenceHash and SequenceMAC*, v1.0.0][C2SPSequenceHash].
-/

public section

namespace Cslib.Crypto.Protocols.Hash.SequenceHash

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### Domain query records and strict canonical encodings -/

/-- A full structured input `(key, custom, indicator, items)` to `SequenceFunction`. -/
structure SequenceInput where
  /-- Key byte string (empty for `SequenceHash`, at least 32 bytes for `SequenceMAC`). -/
  key : List Byte
  /-- Customization string `S`. -/
  custom : List Byte
  /-- Function indicator (`seqMAC` or `seqHash`). -/
  indicator : FunctionIndicator
  /-- Sequence of message items `M_1, ..., M_n`. -/
  items : List (List Byte)
  deriving DecidableEq

/-- A structured `(custom, items)` pair for fixed-key `SequenceHash` or `SequenceMAC` queries. -/
structure CustomItems where
  /-- Customization string `S`. -/
  custom : List Byte
  /-- Sequence of message items `M_1, ..., M_n`. -/
  items : List (List Byte)
  deriving DecidableEq

/-- Framed list encoding of an item sequence `List (List Byte)` over canonical `encByteList`. -/
abbrev encItemList : List (List Byte) ↪ List Bool := encList encByteList

/-- One-bit equivalence for `FunctionIndicator` (`seqMAC ↦ false`, `seqHash ↦ true`). -/
@[expose] def indicatorEquivBool : FunctionIndicator ≃ Bool where
  toFun | .seqMAC => false | .seqHash => true
  invFun | false => .seqMAC | true => .seqHash
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Canonical one-bit encoding of `FunctionIndicator`. -/
abbrev encIndicator : FunctionIndicator ↪ List Bool :=
  indicatorEquivBool.toEmbedding.trans encBool

/-- Total polynomial-time decoder for `List (List Byte)`. -/
@[expose] def decItemList : Decoder encItemList := Decoder.byteList.list

/-- Total polynomial-time decoder for `FunctionIndicator`. -/
@[expose] def decIndicator : Decoder encIndicator := Decoder.bool.mapEquiv indicatorEquivBool

/-- Strict canonical partial decoder for `List Byte` (over `Turing.MultiTapeTM.encByteList`). -/
@[expose] def partialDecByteList : PartialDecoder encByteList :=
  PartialDecoder.ofDecoder Decoder.byteList

/-- Structure encoding and total decoder for `SequenceInput`. -/
dec_structure encSequenceInput decSequenceInput : SequenceInput where
  key : Decoder.byteList, custom : Decoder.byteList, indicator : decIndicator, items : decItemList

/-- Strict canonical partial decoder for `SequenceInput`. -/
@[expose] def partialDecSequenceInput : PartialDecoder encSequenceInput :=
  PartialDecoder.ofDecoder decSequenceInput

/-- Structure encoding and total decoder for `CustomItems`. -/
dec_structure encCustomItems decCustomItems : CustomItems where
  custom : Decoder.byteList, items : decItemList

/-- Strict canonical partial decoder for `CustomItems`. -/
@[expose] def partialDecCustomItems : PartialDecoder encCustomItems :=
  PartialDecoder.ofDecoder decCustomItems

/-- Encoding of `(param, bytes)` over canonical `encByteList`. -/
abbrev encParamBytes {Param : Type} (encParam : Param ↪ List Bool) :
    Param × List Byte ↪ List Bool := encProd encParam encByteList

/-- Encoding of `(param, input)`. -/
abbrev encParamSeqInput {Param : Type} (encParam : Param ↪ List Bool) :
    Param × SequenceInput ↪ List Bool := encProd encParam encSequenceInput

/-- Encoding of `(param, input₁, input₂)`. -/
abbrev encParamSeqPair {Param : Type} (encParam : Param ↪ List Bool) :
    Param × SequenceInput × SequenceInput ↪ List Bool :=
  encProd encParam (encProd encSequenceInput encSequenceInput)

/-- Outer hash suffix shared by `outerInput` (prepended with `K_O`) and `sequenceMACOuterBody`. -/
@[expose] def outerBody (H : HashSpec) (q : SequenceInput) : Option (List Byte) := do
  let hdrO ← headerO H.blockSize q.indicator q.custom q.key
  let nBytes ← i2osp 16 q.items.length
  let lBytes ← i2osp 16 H.digestLen
  let inner ← innerInput H q.key q.indicator q.items
  return hdrO ++ deriveBlock H.hash H.blockSize 0x00 q.custom ++ nBytes ++ lBytes ++ H.hash inner

/-- `outerInput` prepends `deriveBlock H.hash H.blockSize 0xaa q.key` to `outerBody H q`. -/
theorem outerInput_eq_map_outerBody (H : HashSpec) (q : SequenceInput) :
    outerInput H q.key q.custom q.indicator q.items =
      (outerBody H q).map (deriveBlock H.hash H.blockSize 0xaa q.key ++ ·) := by
  simp only [outerInput, outerBody, Bind.bind, Option.bind, Pure.pure]
  cases headerO H.blockSize q.indicator q.custom q.key <;> [rfl;
    cases i2osp 16 q.items.length <;> [rfl;
      cases i2osp 16 H.digestLen <;> [rfl;
        cases innerInput H q.key q.indicator q.items <;> simp [List.append_assoc]]]]

/-! ### Polynomial-time certificates for `SequenceHash` primitives -/

private theorem computableInPolyTime_i2osp (k : ℕ) :
    ComputableInPolyTime (i2osp k) encUnary (encSilentOption encByteList) := by
  have _ : ComputableInPolyTime (fun n : ℕ => (natToFixedBytesBE k n).toList)
      encUnary encByteList :=
    (ComputableInPolyTime.fixedBytes_toList k).comp
      ((ComputableInPolyTime.natToFixedBytesBE k).comp ComputableInPolyTime.unary_to_binary)
  have _ := ComputableInPolyTime.binary_lt' ComputableInPolyTime.unary_to_binary (.const (256 ^ k))
  refine (by polytime : ComputableInPolyTime (fun n : ℕ =>
      if n < 256 ^ k then some (natToFixedBytesBE k n).toList else none)
    encUnary (encSilentOption encByteList)).of_enc_eq fun n => ?_
  by_cases h : n < 256 ^ k
  · simp only [h, ↓reduceIte, i2osp_eq_natToFixedBytesBE h]
  · simp only [h, ↓reduceIte, i2osp_eq_none_iff.mpr (Nat.le_of_not_lt h)]

@[local fun_prop]
private theorem computableInPolyTime_encodeLSBF :
    ComputableInPolyTime encodeLSBF encUnary (encSilentOption encByteList) := by
  have _ := computableInPolyTime_i2osp 16
  have _ : ComputableInPolyTime (List.reverse : List Byte → List Byte) encByteList encByteList :=
    ComputableInPolyTime.framedToByteList.comp
      ((ComputableInPolyTime.listReverse encByte).comp ComputableInPolyTime.byteListToFramed)
  unfold encodeLSBF Option.map
  option_match_to_elim
  polytime

@[local fun_prop]
private theorem computableInPolyTime_pad :
    ComputableInPolyTime (fun p : ℕ × List Byte => pad p.1 p.2)
      (encProd encUnary encByteList) encByteList := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Byte => p.2.length % p.1)
      (encProd encUnary encByteList) encUnary :=
    ComputableInPolyTime.unary_mod' (by polytime) (.fst _ _)
  have _ : ComputableInPolyTime (fun p : ℕ × List Byte => List.replicate p.1 (0 : Byte))
      (encProd encUnary encByteList) encByteList :=
    ComputableInPolyTime.framedToByteList.comp
      (ComputableInPolyTime.replicate (.fst _ _) (.const (0 : Byte)))
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Byte => List.replicate (p.1 - p.2.length % p.1) (0 : Byte))
      (encProd encUnary encByteList) encByteList :=
    ComputableInPolyTime.framedToByteList.comp
      (ComputableInPolyTime.replicate (by polytime) (.const (0 : Byte)))
  unfold pad
  polytime

@[local fun_prop]
private theorem computableInPolyTime_encodeItem :
    ComputableInPolyTime encodeItem encByteList (encSilentOption encByteList) := by
  unfold encodeItem Option.map
  option_match_to_elim
  polytime

private theorem encodeItems_eq_foldl (items : List (List Byte)) :
    encodeItems items = items.foldl (fun acc m =>
      acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)) (some []) := by
  suffices ∀ pref : Option (List Byte),
      items.foldl (fun acc m =>
        acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)) pref =
      pref.elim none fun p => (encodeItems items).map (p ++ ·) by
    simpa only [Option.elim_some, List.nil_append, Option.map_id'] using (this (some [])).symm
  induction items with
  | nil => intro pref; cases pref <;> simp [encodeItems]
  | cons m ms ih =>
    intro pref
    simp only [List.foldl_cons, ih, encodeItems]
    cases pref with
    | none => rfl
    | some p => cases encodeItem m with
      | none => rfl
      | some em => cases encodeItems ms <;> simp [List.append_assoc]

@[local fun_prop]
private theorem computableInPolyTime_encodeItems :
    ComputableInPolyTime encodeItems encItemList (encSilentOption encByteList) := by
  let step : Unit → Option (List Byte) → List Byte → Option (List Byte) :=
    fun _ acc m => acc.elim none fun p => (encodeItem m).elim none fun em => some (p ++ em)
  have hstep : ComputableInPolyTime (fun p : (Unit × Option (List Byte)) × List Byte =>
      step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnit (encSilentOption encByteList)) encByteList)
      (encSilentOption encByteList) := by
    dsimp only [step]
    polytime
  have hfold : ComputableInPolyTime (fun xs : List (List Byte) => xs.foldl (step ()) (some []))
      encItemList (encSilentOption encByteList) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encByteList) (encL := encItemList) (encP := encUnit)
      (encB := encSilentOption encByteList)
      (.const ()) .id' (.const (some [])) hstep
      (growth := fun xs => (encItemList xs).length + 128) (by growth_poly) ?_
    intro xs acc m hm
    cases acc with
    | none => simp [step]
    | some p =>
      cases hem : encodeItem m with
      | none => simp [step, hem]
      | some em =>
        simp only [step, hem, Option.elim_some, encSilentOption_some, List.length_cons]
        obtain ⟨lm, hlm, rfl⟩ := Option.map_eq_some_iff.mp hem
        have hmle : (encByteList m).length ≤ (encItemList xs).length :=
          SizedListEncoding.length_elem_le (encA := encByteList) (encL := encItemList) xs m hm
        simp only [length_encByteList, List.length_append, encodeLSBF_length hlm] at hmle ⊢
        omega
  exact hfold.of_enc_eq fun xs => congrArg (encSilentOption encByteList) (encodeItems_eq_foldl xs)

private theorem computableInPolyTime_code :
    ComputableInPolyTime FunctionIndicator.code encIndicator encUnary := by
  have : Finite FunctionIndicator := Finite.of_equiv Bool indicatorEquivBool.symm
  exact ComputableInPolyTime.of_finite _

section PolyTimeHelpers

variable {Param : Type} {encParam : Param ↪ List Bool} {H : Param → HashSpec}
  (hBlock : ComputableInPolyTime (fun d => (H d).blockSize) encParam encUnary)
  (hHash : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).hash p.2)
    (encParamBytes encParam) encByteList)
include hBlock hHash

private theorem computableInPolyTime_deriveBlock (tweak : Byte) :
    ComputableInPolyTime (fun p : Param × List Byte =>
      deriveBlock (H p.1).hash (H p.1).blockSize tweak p.2)
      (encParamBytes encParam) encByteList := by
  have hb : ComputableInPolyTime (fun p : Param × List Byte => (H p.1).blockSize)
      (encParamBytes encParam) encUnary := hBlock.comp (.fst _ _)
  have hbase : ComputableInPolyTime
      (fun p : Param × List Byte =>
        if p.2.length ≤ (H p.1).blockSize then pad (H p.1).blockSize p.2
        else pad (H p.1).blockSize ((H p.1).hash p.2))
      (encParamBytes encParam) encByteList :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le'
        (by polytime : ComputableInPolyTime (fun p : Param × List Byte => p.2.length)
          (encParamBytes encParam) encUnary) hb)
      (computableInPolyTime_pad.comp (hb.prod (.snd _ _)))
      (computableInPolyTime_pad.comp (hb.prod hHash))
  have hxor : ComputableInPolyTime (fun b : Byte => xorByte b tweak) encByte encByte :=
    (ComputableInPolyTime.byte_xor' .id' (.const tweak)).of_enc_eq fun b =>
      congrArg encByte (Fin.ext (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow b.isLt tweak.isLt)).symm)
  have hhead : ComputableInPolyTime (fun bs : List Byte => bs.headD (0 : Byte))
      encByteList encByte :=
    (ComputableInPolyTime.byteList_getD' .id' (.const 0) 0).of_enc_eq fun bs => by
      cases bs <;> rfl
  have hxf : ComputableInPolyTime (xorFirstByte tweak) encByteList encByteList :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.listIsEmpty (encA := encByte) (encL := encByteList))
      (.const []) (ComputableInPolyTime.byteList_cons' (hxor.comp hhead)
        (ComputableInPolyTime.tail (encA := encByte) (encL := encByteList)))).of_enc_eq fun bs =>
      by cases bs <;> rfl
  exact hxf.comp hbase

private theorem computableInPolyTime_innerInput :
    ComputableInPolyTime
      (fun p : Param × SequenceInput => innerInput (H p.1) p.2.key p.2.indicator p.2.items)
      (encParamSeqInput encParam) (encSilentOption encByteList) := by
  let b : Param → ℕ := fun d => (H d).blockSize
  let kI : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0x55 p.2
  have _ : ComputableInPolyTime b encParam encUnary := hBlock
  have _ : ComputableInPolyTime kI (encParamBytes encParam) encByteList :=
    computableInPolyTime_deriveBlock hBlock hHash 0x55
  have _ := computableInPolyTime_i2osp 16
  have _ := computableInPolyTime_code
  have hhdr : ComputableInPolyTime
      (fun p : Param × SequenceInput => headerI (b p.1) p.2.indicator p.2.key)
      (encParamSeqInput encParam) (encSilentOption encByteList) := by
    unfold headerI
    option_match_to_elim
    polytime
  change ComputableInPolyTime (fun p : Param × SequenceInput =>
    (headerI (b p.1) p.2.indicator p.2.key).bind fun h =>
      (encodeItems p.2.items).bind fun e => some (kI (p.1, p.2.key) ++ h ++ e)) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `outerBody`. -/
theorem computableInPolyTime_outerBody
    (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary) :
    ComputableInPolyTime (fun p : Param × SequenceInput => outerBody (H p.1) p.2)
      (encParamSeqInput encParam) (encSilentOption encByteList) := by
  let b : Param → ℕ := fun d => (H d).blockSize
  let inn : Param × SequenceInput → Option (List Byte) :=
    fun p => innerInput (H p.1) p.2.key p.2.indicator p.2.items
  let dLen : Param → ℕ := fun d => (H d).digestLen
  let sD : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0x00 p.2
  let hf : Param × List Byte → List Byte := fun p => (H p.1).hash p.2
  have _ : ComputableInPolyTime b encParam encUnary := hBlock
  have _ : ComputableInPolyTime inn (encParamSeqInput encParam) (encSilentOption encByteList) :=
    computableInPolyTime_innerInput hBlock hHash
  have _ : ComputableInPolyTime dLen encParam encUnary := hDigest
  have _ : ComputableInPolyTime sD (encParamBytes encParam) encByteList :=
    computableInPolyTime_deriveBlock hBlock hHash 0x00
  have _ : ComputableInPolyTime hf (encParamBytes encParam) encByteList := hHash
  have _ := computableInPolyTime_i2osp 16
  have _ := computableInPolyTime_code
  have hhdr : ComputableInPolyTime
      (fun p : Param × SequenceInput => headerO (b p.1) p.2.indicator p.2.custom p.2.key)
      (encParamSeqInput encParam) (encSilentOption encByteList) := by
    unfold headerO
    option_match_to_elim
    polytime
  change ComputableInPolyTime (fun p : Param × SequenceInput =>
    (headerO (b p.1) p.2.indicator p.2.custom p.2.key).bind fun h =>
      (i2osp 16 p.2.items.length).bind fun nB =>
        (i2osp 16 (dLen p.1)).bind fun lB => (inn p).bind fun i =>
          some (h ++ sD (p.1, p.2.custom) ++ nB ++ lB ++ hf (p.1, i))) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for deterministic `SequenceFunction` collision extraction
`extractSequenceCollision`, returning the two `encByteList`-encoded `H`-inputs. -/
theorem computableInPolyTime_extractSequenceCollision
    (hDigest : ComputableInPolyTime (fun d => (H d).digestLen) encParam encUnary) :
    ComputableInPolyTime
      (fun p : Param × SequenceInput × SequenceInput =>
        let r := extractSequenceCollision (H p.1)
          p.2.1.key p.2.1.custom p.2.1.indicator p.2.1.items
          p.2.2.key p.2.2.custom p.2.2.indicator p.2.2.items
        (encByteList r.1, encByteList r.2))
      (encParamSeqPair encParam) (encProd encBits encBits) := by
  have henc1 : ComputableInPolyTime (fun p : List Byte × List Byte => encByteList p.1)
      (encProd encByteList encByteList) encBits :=
    (ComputableInPolyTime.fst encByteList encByteList).of_enc_eq fun _ => rfl
  have henc2 : ComputableInPolyTime (fun p : List Byte × List Byte => encByteList p.2)
      (encProd encByteList encByteList) encBits :=
    (ComputableInPolyTime.snd encByteList encByteList).of_enc_eq fun _ => rfl
  refine (henc1.prod henc2).comp ?_
  let body : Param × SequenceInput → Option (List Byte) := fun p => outerBody (H p.1) p.2
  let kO : Param × List Byte → List Byte :=
    fun p => deriveBlock (H p.1).hash (H p.1).blockSize 0xaa p.2
  let out : Param × SequenceInput → Option (List Byte) :=
    fun p => outerInput (H p.1) p.2.key p.2.custom p.2.indicator p.2.items
  let inn : Param × SequenceInput → Option (List Byte) :=
    fun p => innerInput (H p.1) p.2.key p.2.indicator p.2.items
  have _ : ComputableInPolyTime body (encParamSeqInput encParam) (encSilentOption encByteList) :=
    computableInPolyTime_outerBody hBlock hHash hDigest
  have _ : ComputableInPolyTime kO (encParamBytes encParam) encByteList :=
    computableInPolyTime_deriveBlock hBlock hHash 0xaa
  have _ : ComputableInPolyTime out (encParamSeqInput encParam) (encSilentOption encByteList) := by
    have hmap : ComputableInPolyTime (fun p : Param × SequenceInput =>
        (body p).map (kO (p.1, p.2.key) ++ ·))
        (encParamSeqInput encParam) (encSilentOption encByteList) := by
      unfold Option.map
      option_match_to_elim
      polytime
    exact hmap.of_enc_eq fun ⟨d, q⟩ =>
      congrArg (encSilentOption encByteList) (outerInput_eq_map_outerBody (H d) q)
  have _ : ComputableInPolyTime inn (encParamSeqInput encParam) (encSilentOption encByteList) :=
    computableInPolyTime_innerInput hBlock hHash
  change ComputableInPolyTime (fun p : Param × SequenceInput × SequenceInput =>
    match out (p.1, p.2.1), out (p.1, p.2.2) with
    | some o₁, some o₂ =>
      if o₁ ≠ o₂ then (o₁, o₂) else if p.2.1.key ≠ p.2.2.key then (p.2.1.key, p.2.2.key)
      else if p.2.1.custom ≠ p.2.2.custom then (p.2.1.custom, p.2.2.custom)
      else match inn (p.1, p.2.1), inn (p.1, p.2.2) with
        | some i₁, some i₂ => (i₁, i₂) | _, _ => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

end PolyTimeHelpers

end Cslib.Crypto.Protocols.Hash.SequenceHash
