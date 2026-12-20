/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ZeroWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Prepare the physical local motif from the compact guessed frame

The issued motif descriptor carries the prepared fixed register and table
words, nine slice records, a binary scratch count and the dense claim. The
public bit tape stays in the descriptor. A single private word supplies all
hidden references.

## Main definitions

* `RawFrame.encoding` stores the frame using binary metadata and delimited lists.
* `frameWords` assembles its nine fields, scratch space and claim after a guess is supplied.

## Main results

* `frameWords_inO` bounds assembly time and space by the input, scratch and cut costs.
* `RawFrame.encoding_length` and `frameCost_le` give explicit size and cost bounds.
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Turing.MultiTapeTM Cslib.WordRAM

/-- The compact frame for one local occurrence, before its private guesses. -/
structure RawFrame where
  /-- The fixed register image and fixed lookup tables, in physical order. -/
  head : List ℕ
  /-- Eight supply fields in supply order, then the padded exterior field. -/
  cuts : Fin 9 → RawCut
  /-- Number of zero scratch words before the supplied claim. -/
  scratch : ℕ
  /-- The literal claim in scalar number order. -/
  claim : List ℕ
  /-- The public tape addressed by the exterior field references. -/
  exterior : List Bool

noncomputable section

/-- Frame the head list, table of nine cuts, binary scratch count and claim list
in that order, then append the exterior bits. Both lists hold binary naturals. -/
enc_structure RawFrame.encoding : RawFrame where
  head : (encList encNat),
  cuts : (encPi (Index := Fin 9) RawCut.encoding),
  scratch : encNat,
  claim : (encList encNat),
  exterior : encBits

end

/-- The framed public descriptor followed by the private bits without a delimiter. -/
noncomputable abbrev framedInput : RawFrame × List Bool ↪ List Bool :=
  encProd RawFrame.encoding encBits

/-- Read one field from the two physical bit tapes. -/
@[expose] def RawFrame.cutInput (a : RawFrame × List Bool) (j : Fin 9) : CutInput :=
  (a.1.cuts j, (a.1.exterior, a.2))

/-- Concatenate the selected fields as one bit per word in the given order. -/
@[expose] def frameFields (a : RawFrame × List Bool) (js : List (Fin 9)) : List ℕ :=
  js.flatMap fun j => (readCutInput (RawFrame.cutInput a j)).map Bool.toNat

/-- Expand into the exact input-list order consumed by the fixed processor. -/
@[expose] def frameWords (a : RawFrame × List Bool) : List ℕ :=
  a.1.head ++ frameFields a (List.finRange 9) ++ List.replicate a.1.scratch 0 ++ a.1.claim

/-- Charge each of the nine cuts and the allocated scratch, plus the full input encoding. -/
@[expose] noncomputable def frameCost (a : RawFrame × List Bool) : ℕ :=
  (framedInput a).length + a.1.scratch + ∑ j : Fin 9, cutCost (RawFrame.cutInput a j)

private theorem cut_input_inO (j : Fin 9) :
    ComputableInOWithOutput (fun a => RawFrame.cutInput a j) framedInput cutEncoding
      (fun a => (framedInput a).length) (fun a => (framedInput a).length) := by
  let d := ComputableInOWithOutput.fst RawFrame.encoding encBits
  let g := ComputableInOWithOutput.snd RawFrame.encoding encBits
  let cuts := RawFrame.encoding_cuts_inO.comp_linear d
  let ex := RawFrame.encoding_exterior_inO.comp_linear d
  let cj := (ComputableInOWithOutput.pi_apply RawCut.encoding j).comp_linear cuts
  refine ((cj.prod (ex.prod g)).of_enc_eq (encC := cutEncoding) (g := fun a =>
    RawFrame.cutInput a j) (fun _ => rfl)).mono 5 (fun a => ?_) fun a => ?_
  all_goals
    dsimp only [Function.comp_apply, framedInput]
    omega

private theorem frame_fields_inO (js : List (Fin 9)) :
    ComputableInOWithOutput (fun a => frameFields a js) framedInput (encList encNat)
      (fun a => (framedInput a).length +
        (js.map (fun j => (framedInput a).length + cutCost (RawFrame.cutInput a j))).sum)
      (fun a => (framedInput a).length +
        (js.map (fun j => (framedInput a).length + cutCost (RawFrame.cutInput a j))).sum) := by
  induction js with
  | nil =>
    simpa only [frameFields, List.flatMap_nil, List.map_nil, List.sum_nil, Nat.add_zero] using
      (ComputableInOWithOutput.const (encIn := framedInput) (encMid := encList encNat) [])
  | cons j js ih =>
    simpa only [frameFields, List.flatMap_cons, List.map_cons, List.sum_cons,
      Function.comp_apply, Nat.add_left_comm] using
      (ComputableInOWithOutput.listAppend' (readWordCut_inO.comp (cut_input_inO j)) ih)

/-- Assembly time, workspace and encoded output size are linear in the combined input
length, number of scratch words and sum of the nine cut costs. -/
theorem frameWords_inO :
    ComputableInOWithOutput frameWords framedInput (encList encNat) frameCost frameCost := by
  let d := ComputableInOWithOutput.fst RawFrame.encoding encBits
  have head := RawFrame.encoding_head_inO.comp_linear d
  have claim := RawFrame.encoding_claim_inO.comp_linear d
  have pad := RawFrame.encoding_scratch_inO.comp_linear d
  have tail := (ComputableInOWithOutput.zeroWords_inO.comp pad).listAppend' claim
  have full := head.listAppend' ((frame_fields_inO (List.finRange 9)).listAppend' tail)
  have hEq := full.of_enc_eq (g := frameWords) (encC := encList encNat) (fun a => by
    simp only [frameWords, Function.comp_apply, List.append_assoc])
  refine hEq.mono 14 (fun a => ?_) fun a => ?_
  all_goals
    dsimp only [Function.comp_apply, id_eq]
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [frameCost, framedInput]
    omega

/-- The public encoding charges the actual exterior tape and only word-sized metadata,
including the nine field records. No expansion of a private field is transmitted. -/
theorem RawFrame.encoding_length {w : ℕ} (f : RawFrame)
    (hHead : ∀ x ∈ f.head, Fits w x) (hClaim : ∀ x ∈ f.claim, Fits w x)
    (hScratch : Fits w f.scratch)
    (hCut : ∀ i, Fits w (f.cuts i).start ∧
      Fits w (f.cuts i).length ∧ Fits w (f.cuts i).padding) :
    (RawFrame.encoding f).length ≤ f.exterior.length +
      (f.head.length + f.claim.length) * (4 * w + 2) + (182 * w + 202) := by
  have hHead' := length_encList_le encNat f.head (b := w)
    (fun x hx => length_encNat_le_of_lt_two_pow (hHead x hx))
  have hClaim' := length_encList_le encNat f.claim (b := w)
    (fun x hx => length_encNat_le_of_lt_two_pow (hClaim x hx))
  have hScratch' := length_encNat_le_of_lt_two_pow hScratch
  have hCuts' := length_encPi_le RawCut.encoding f.cuts (bound := 5 * w + 5)
    (fun i => by
      obtain ⟨ha, hb, hc⟩ := hCut i
      exact (f.cuts i).length_encoding_le ha hb hc)
  simp only [Fintype.card_fin] at hCuts'
  simp only [RawFrame.encoding_apply, RawFrame.encodingFields, length_encProd, encBits_apply]
  nlinarith

/-- The sum-of-cuts initialization charges at most nine scans of the two tape
lengths, plus their binary headers and numeric cursor bounds. -/
theorem frameCost_le {w cap : ℕ} (f : RawFrame) (guess : List Bool)
    (hCuts : ∀ i, Fits w (f.cuts i).start ∧
      Fits w (f.cuts i).length ∧ Fits w (f.cuts i).padding)
    (hCap : ∀ i, (f.cuts i).start + (f.cuts i).length + (f.cuts i).padding ≤ cap) :
    frameCost (f, guess) ≤ (framedInput (f, guess)).length + f.scratch +
      9 * (10 * w + 12 + 2 * f.exterior.length + guess.length + cap) := by
  unfold frameCost
  apply Nat.add_le_add_left
  let charge := 10 * w + 12 + 2 * f.exterior.length + guess.length + cap
  have hCharge : (∑ _ : Fin 9, charge) = 9 * charge := by simp
  change _ ≤ 9 * charge
  rw [← hCharge]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha, hb, hc⟩ := hCuts i
  have hEnc := (f.cuts i).length_encoding_le ha hb hc
  have hi := hCap i
  simp only [cutCost, RawFrame.cutInput, cutEncoding, length_encProd, encBits_apply]
  omega

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
