/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.TapeField
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Reading a binary field record from two bit tapes in linear time

A field record `RawCut` selects one of two bit tapes and gives an offset, a length and a
zero padding. Encoded with its numbers in binary, a record holding `w`-bit numbers has
length `O(w)`, however many bits it selects (`RawCut.length_encoding_le`). A fixed
multitape machine reads the field from the record and the two tapes, as words holding one
bit each, in time and space linear in the input length plus the offset, the length and the
padding (`readWordCut_inO`). The numbers are charged by value, since the machine converts
them to unary cursors.

## Main definitions

* `Cslib.BitString.TapeField.RawCut.encoding`: a field record as its tape flag and three
  binary numbers.
* `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.CutInput`: a field record with
  the two bit tapes it reads.
* `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.readCutInput`: the field it
  selects.
* `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.cutEncoding`: the record followed
  by the two tapes.
* `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.cutCost`: the input length plus
  the offset, the length and the padding.

## Main results

* `Cslib.BitString.TapeField.RawCut.length_encoding_le`: a record of `w`-bit numbers
  encodes in at most `5 * w + 5` bits.
* `Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.readWordCut_inO`: the field,
  as one-bit words, within `O(cutCost)` time and space.
-/

public section

namespace Cslib.BitString.TapeField

open Turing.MultiTapeTM Cslib.WordRAM

/-- The framed tape flag, binary offset and binary length, then the trailing binary padding. -/
enc_structure RawCut.encoding : RawCut where
  hidden : encBool, start : encNat, length : encNat, padding : encNat

/-- A record whose offset, length and padding fit in `w` bits encodes in `O(w)` bits, however
many bits it selects. -/
theorem RawCut.length_encoding_le {w : ℕ} (c : RawCut)
    (hStart : Fits w c.start) (hLength : Fits w c.length) (hPadding : Fits w c.padding) :
    (RawCut.encoding c).length ≤ 5 * w + 5 := by
  have hs := length_encNat_le_of_lt_two_pow hStart
  have hl := length_encNat_le_of_lt_two_pow hLength
  have hp := length_encNat_le_of_lt_two_pow hPadding
  enc_len [RawCut.encoding_apply]

end Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Cslib.BitString.TapeField Turing.MultiTapeTM

/-- A field record together with the exterior and hidden bit tapes. -/
abbrev CutInput := RawCut × (List Bool × List Bool)

/-- The field that the record selects from the two tapes. -/
@[expose] def readCutInput : CutInput → List Bool
  | (cut, exterior, hidden) => readCut cut exterior hidden

/-- The framed binary field record, the framed exterior bits and the trailing hidden bits. -/
abbrev cutEncoding : CutInput ↪ List Bool :=
  encProd RawCut.encoding (encProd encBits encBits)

/-- The input length plus the offset, the length and the padding, charged by value. -/
@[expose] def cutCost (a : CutInput) : ℕ :=
  (cutEncoding a).length + a.1.start + a.1.length + a.1.padding

/-- The field as bits, within `O(cutCost)` time and space. -/
private theorem readCut_inO :
    ComputableInOWithOutput readCutInput cutEncoding encBits cutCost cutCost := by
  let cut := ComputableInOWithOutput.fst RawCut.encoding (encProd encBits encBits)
  let tapes := ComputableInOWithOutput.snd RawCut.encoding (encProd encBits encBits)
  let start := ComputableInOWithOutput.natToUnary.comp (RawCut.encoding_start_inO.comp_linear cut)
  let len := ComputableInOWithOutput.natToUnary.comp (RawCut.encoding_length_inO.comp_linear cut)
  let pad := ComputableInOWithOutput.natToUnary.comp (RawCut.encoding_padding_inO.comp_linear cut)
  let selected := (RawCut.encoding_hidden_inO.comp_linear cut).ite tapes.snd' tapes.fst'
  let zeros := (ComputableInDegree.bitsReplicate false).inO_one.comp pad
  have h := ((selected.bitsDrop' start).bitsTake' len).bitsAppend' zeros
  refine (h.of_enc_eq (g := readCutInput) fun _ => rfl).mono 100 (fun a => ?_) fun a => ?_
  all_goals
    rcases a with ⟨⟨bit, s, l, p⟩, ext, hid⟩
    simp only [cutCost, RawCut.encoding_apply, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate, Function.comp_apply] at *
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- The field, as words holding one bit each, within `O(cutCost)` time and space. -/
theorem readWordCut_inO : ComputableInOWithOutput (fun a => (readCutInput a).map Bool.toNat)
    cutEncoding (encList encNat) cutCost cutCost := by
  refine (ComputableInOWithOutput.bitsToNats.comp readCut_inO).mono 2 (fun a => ?_) fun a => ?_
  all_goals
    rcases a with ⟨cut, exterior, hidden⟩
    have hTake := Nat.min_le_left cut.length
      (((if cut.hidden then hidden else exterior).drop cut.start).length)
    simp only [readCutInput, readCut, List.length_append, List.length_take, List.length_replicate,
      cutCost]
    omega

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
