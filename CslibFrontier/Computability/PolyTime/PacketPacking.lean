/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.PacketPacking.Helpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Computing the packing of Lemma D.3 in polynomial time

`Cslib.PacketPacking.packing` packs the edges of a bipartite multigraph into packets (Lemma D.3 of
[OpenAI2026ETH], §D.4.2, pp. 58–59). This umbrella module re-exports the native algorithm and
semantic correctness bridges (`PacketPacking.Helpers`) and establishes polynomial-time
computability for the label pass, packet assignment, full packing, and packet symbol decoding.

**Labels.** `labelPass` runs the conditional-expectation pass of `partialLabels` over the rows,
then the columns. For each slot it streams the `r ^ a` candidates in radix order with
`Cslib.BalancedSchedules.streamBestSlotLabel`, the selector of Lemma 4.5, scoring them by the
cleared incidence potential alone: the group term vanishes for zero variables
(`clearedJointScore_zero_one`). The candidate count is capped (`cappedLength`): in the active
regime `0 < r ∧ r ^ a ≤ M`, for `M` the number of edges, the selector streams all candidates, and
otherwise (`r = 0` or `M < r ^ a`) it clamps the word length to `0` and streams one empty word.
So every step runs in polynomial time, and under `0 < r ∧ r ^ a ≤ M`, which (D.6) implies
(`pow_le_card_of_packing`), the pass is exactly `partialLabels` (`labelPass_eq`).

**Packets.** `packingOfWords` follows `Packing.ofLabels`: it numbers the edges within their
classes (`classIndices`), takes the largest class (`maxLoadOf`) and the number of packets
(`numPacketsOf`), and gives each edge its packet (`packetOf`) and slot (`slotOf`) by the
arithmetic of `packetEquiv` and `BitString.equivFin`. `packetSymbols` decodes the symbols of a
packet. These are exact for any labels (`packingOfWords_eq`, `packetSymbols_eq`).

**Inputs.** The numbers of rows and columns and the label length are in unary, the alphabet size
and the `(row, column)` edges in binary (`encPackingInput`). The active regime `0 < r ∧ r ^ a ≤ M`
is not required for polynomial-time execution: outside it (`r = 0` or `M < r ^ a`), `cappedLength`
clamps to `0` and the native output is still computed in polynomial time with empty label words
(`labelWords_eq_of_not_active`), though it need not be `packing`.

## Main definitions

* `Cslib.PacketPacking.PackingDims`, `Cslib.PacketPacking.PackingInput`,
  `Cslib.PacketPacking.WordsHeader`, `Cslib.PacketPacking.WordsInput`: structured input records for
  the label pass and packet packing, with `enc_structure` encodings `encWordParams`,
  `encLabelParams`, `encPackingDims`, `encPackingInput`, `encWordsHeader`, `encWordsInput`,
  plus `encStepIn`, `encPlacements`, `encNativePacking`.

## Main results

* `Cslib.PacketPacking.computableInPolyTime_bestLabel`,
  `Cslib.PacketPacking.computableInPolyTime_labelStep`,
  `Cslib.PacketPacking.computableInPolyTime_labelPass`,
  `Cslib.PacketPacking.computableInPolyTime_labelWords`,
  `Cslib.PacketPacking.computableInPolyTime_packingOfWords`,
  `Cslib.PacketPacking.computableInPolyTime_nativePacking`,
  `Cslib.PacketPacking.computableInPolyTime_packetSymbols`: polynomial time.

## References

* [OpenAI2026ETH], Appendix D.4.2, Lemma D.3 and its proof, pp. 58–59.
-/

public section

namespace Cslib.PacketPacking

open Finset Cslib.BalancedSchedules Cslib.GenericRAM Turing.MultiTapeTM
open scoped Cslib.BalancedSchedules

/-! ### Polynomial time of the label pass -/

/-- Encoding of `WordParams`: framed unary `wordLen`, then binary `alphabet`. -/
enc_structure encWordParams : WordParams where
  wordLen : encUnary,
  alphabet : encNat

/-- Encoding of `LabelParams`: framed `encWordParams` (`wordLen` in unary, `alphabet` in binary),
then binary `(column, row)` incidence list `incidences`. -/
enc_structure encLabelParams : LabelParams where
  toWordParams : encWordParams,
  incidences : (encList (encProd encNat encNat))

/-- Unary dimension parameters `(numRows, numCols, wordLen)` for `PackingInput`. -/
structure PackingDims where
  /-- Number of rows `nR` (encoded in unary). -/
  numRows : ℕ
  /-- Number of columns `nC` (encoded in unary). -/
  numCols : ℕ
  /-- Label word length `a` (encoded in unary). -/
  wordLen : ℕ
  deriving DecidableEq

/-- Input record for the native packet packing: unary dimensions `(numRows, numCols, wordLen)`,
binary alphabet size `alphabet`, and binary `(row, column)` edge list `edges`. -/
structure PackingInput extends PackingDims where
  /-- Label alphabet size `r` (encoded in binary). -/
  alphabet : ℕ
  /-- Bipartite `(row, column)` edge list (encoded in binary). -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Encoding of `PackingDims`: framed unary `numRows`, framed unary `numCols`, then unary
`wordLen`. -/
enc_structure encPackingDims : PackingDims where
  numRows : encUnary,
  numCols : encUnary,
  wordLen : encUnary

/-- Encoding of `PackingInput`: framed `encPackingDims` (`(numRows, numCols, wordLen)` in unary),
framed binary `alphabet`, then binary `(row, column)` edge list `edges`. -/
enc_structure encPackingInput : PackingInput where
  toPackingDims : encPackingDims,
  alphabet : encNat,
  edges : (encList (encProd encNat encNat))

/-- The capped label length on `LabelParams`, in unary. -/
private theorem computableInPolyTime_cappedLength :
    ComputableInPolyTime
      (fun p : LabelParams => cappedLength p.wordLen p.alphabet p.incidences.length)
      encLabelParams encUnary := by
  have hm : ComputableInPolyTime (fun p : LabelParams => p.incidences.length)
      encLabelParams encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have _ := ComputableInPolyTime.binary_lt' hm (by polytime :
    ComputableInPolyTime (fun p : LabelParams => p.alphabet ^ p.wordLen) encLabelParams encNat)
  have _ := ComputableInPolyTime.decide_eq'
    (by polytime : ComputableInPolyTime (fun p : LabelParams => p.alphabet) encLabelParams encNat)
    (.const (encOut := encNat) 0)
  refine (by polytime : ComputableInPolyTime (fun p : LabelParams =>
    if !decide (p.alphabet = 0) && !decide (p.incidences.length < p.alphabet ^ p.wordLen)
    then p.wordLen else 0)
    encLabelParams encUnary).of_enc_eq fun p => ?_
  simp only [cappedLength, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_lt, Nat.pos_iff_ne_zero]

/-- Label-pass parameters paired with the current partial schedules. -/
private structure StepState where
  /-- Pass parameters `(wordLen, alphabet, incidences)`. -/
  params : LabelParams
  /-- Current partial row and column schedules. -/
  words : PartialSchedules

private enc_structure encStepState : StepState where
  params : encLabelParams,
  words : encPartialSchedules

private example (p : LabelParams) (words : PartialSchedules) :
    encStepState ⟨p, words⟩ = encProd encLabelParams encPartialSchedules (p, words) := rfl

/-- Structured arguments to `bestLabel`, matching `encStepIn` bit-for-bit. -/
private structure StepArgs extends StepState where
  /-- Target `(isCol, slotIdx)` slot. -/
  slot : Bool × ℕ

private enc_structure encStepArgs : StepArgs where
  toStepState : encStepState,
  slot : (encProd encBool encUnary)

/-- The selector input of `bestLabel`. -/
private def bestLabelIn (q : StepArgs) : StreamSlotIn :=
  ⟨⟨⟨0, cappedLength q.params.wordLen q.params.alphabet q.params.incidences.length⟩,
    ⟨q.params.alphabet, 1⟩, q.params.incidences⟩, q.slot, q.words⟩

/-- Encoding of the arguments `((p, words), slot)` of `bestLabel` and `labelStep`: framed
`encLabelParams` and `encPartialSchedules`, then the `(isCol, idx)` slot with `isCol` framed as a
Boolean and `idx` in unary. -/
abbrev encStepIn : (LabelParams × PartialSchedules) × (Bool × ℕ) ↪ List Bool :=
  encProd (encProd encLabelParams encPartialSchedules) (encProd encBool encUnary)

private theorem computableInPolyTime_bestLabelIn :
    ComputableInPolyTime bestLabelIn encStepArgs encStreamSlotIn := by
  have _ := computableInPolyTime_cappedLength.comp
    (by polytime : ComputableInPolyTime (fun q : StepArgs => q.params) encStepArgs encLabelParams)
  polytime [bestLabelIn]

/-- **`bestLabel` is polynomial-time**: the capped selector streams at most `m + 1` candidates. -/
theorem computableInPolyTime_bestLabel :
    ComputableInPolyTime
      (fun (((p, words), slot) : (LabelParams × PartialSchedules) × (Bool × ℕ)) =>
        bestLabel p words slot)
      encStepIn (encList encNat) := by
  obtain ⟨poly, hpoly, -, hB⟩ := streamBestSlotCertificate_bounds
  let cIn := NativeCertificate.ofPolyTime computableInPolyTime_bestLabelIn
  have hIn := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_bestLabelIn
  let c := streamBestSlotCertificate.comp cIn
  -- The selector streams `r ^ cappedLength … ≤ max m 1 ≤ m + 1` candidates, `m ≤` the input length.
  have hcount (q : StepArgs) :
      q.params.alphabet ^ cappedLength q.params.wordLen q.params.alphabet q.params.incidences.length
        + 1 ≤ (encStepArgs q).length + 2 := by
    have hm : q.params.incidences.length ≤ (encStepArgs q).length := by
      refine (length_le_length_encList (enc := encProd encNat encNat) q.params.incidences).trans ?_
      enc_len [encStepArgs_apply, encStepArgsFields, encStepState_apply, encStepStateFields,
        encLabelParams_apply, encLabelParamsFields]
    have hpow := pow_cappedLength_le q.params.wordLen q.params.alphabet q.params.incidences.length
    omega
  have hc : c.IsPolynomial := by
    refine ⟨?_, ?_⟩
    · growth_poly [hIn.1, hpoly, computableInPolyTime_bestLabelIn,
        fun q => (hB (bestLabelIn q)).1.trans (Nat.mul_le_mul_right _ (hcount q))]
    · growth_poly [hIn.2, hpoly, computableInPolyTime_bestLabelIn,
        fun q => (hB (bestLabelIn q)).2]
  have hto : ComputableInPolyTime
      (fun (((p, words), slot) : (LabelParams × PartialSchedules) × (Bool × ℕ)) =>
        StepArgs.mk ⟨p, words⟩ slot)
      encStepIn encStepArgs :=
    ComputableInPolyTime.of_eq fun ((_, _), _) => rfl
  exact ((c.polyTime hc).comp hto).of_enc_eq fun ((_, _), _) => rfl

/-- One step of the pass is polynomial-time. -/
theorem computableInPolyTime_labelStep :
    ComputableInPolyTime
      (fun (((p, words), slot) : (LabelParams × PartialSchedules) × (Bool × ℕ)) =>
        labelStep p words slot)
      encStepIn encPartialSchedules := by
  have _ := computableInPolyTime_bestLabel
  have _ := computableInPolyTime_readSlotSchedule
  have _ := computableInPolyTime_updateSlotSchedules
  polytime [labelStep, encStepIn]

/-- The invariant of the pass: two lists of the right lengths, holding words of the capped length
with digits below `max r 1`. -/
private def WordsInvariant (nR nC len r : ℕ) (words : PartialSchedules) : Prop :=
  words.varSched.length = nR ∧ words.facSched.length = nC ∧
    (∀ o ∈ words.varSched, ∀ w, o = some w → w.length = len ∧ ∀ y ∈ w, y < max r 1) ∧
    (∀ o ∈ words.facSched, ∀ w, o = some w → w.length = len ∧ ∀ y ∈ w, y < max r 1)

private theorem wordsInvariant_labelStep {nR nC a r : ℕ} {incidences : List (ℕ × ℕ)}
    {words : PartialSchedules}
    (h : WordsInvariant nR nC (cappedLength a r incidences.length) r words) (slot : Bool × ℕ) :
    WordsInvariant nR nC (cappedLength a r incidences.length) r
      (labelStep ⟨⟨a, r⟩, incidences⟩ words slot) := by
  obtain ⟨h1, h2, hw1, hw2⟩ := h
  unfold labelStep
  split_ifs
  · exact ⟨h1, h2, hw1, hw2⟩
  have hlen := length_bestLabel ⟨⟨a, r⟩, incidences⟩ words slot
  have hdig {y : ℕ} (hy : y ∈ bestLabel ⟨⟨a, r⟩, incidences⟩ words slot) : y < max r 1 :=
    (mem_bestLabel_lt hy).trans_le (le_max_left _ _)
  have hset {L : List (Option (List ℕ))} {i : ℕ}
      (hL : ∀ o ∈ L, ∀ w, o = some w →
        w.length = cappedLength a r incidences.length ∧ ∀ y ∈ w, y < max r 1) :
      ∀ o ∈ L.set i (some (bestLabel ⟨⟨a, r⟩, incidences⟩ words slot)), ∀ w, o = some w →
        w.length = cappedLength a r incidences.length ∧ ∀ y ∈ w, y < max r 1 := by
    intro o ho w hw
    rcases List.mem_or_eq_of_mem_set ho with hmem | rfl
    · exact hL o hmem w hw
    · cases hw
      exact ⟨hlen, fun _ hy => hdig hy⟩
  unfold updateSlotSchedules
  split_ifs
  · exact ⟨h1, by rw [List.length_set, h2], hw1, hset hw2⟩
  · exact ⟨by rw [List.length_set, h1], h2, hset hw1, hw2⟩

/-- **The label pass is polynomial-time.** -/
theorem computableInPolyTime_labelPass :
    ComputableInPolyTime
      (fun x : PackingInput => labelPass x.numRows x.numCols x.wordLen x.alphabet x.edges)
      encPackingInput encPartialSchedules := by
  have hpar : ComputableInPolyTime
      (fun x : PackingInput => LabelParams.mk ⟨x.wordLen, x.alphabet⟩ (x.edges.map Prod.swap))
      encPackingInput encLabelParams := by
    polytime [Prod.swap]
  have hlist : ComputableInPolyTime (fun x : PackingInput => labelSlots x.numRows x.numCols)
      encPackingInput (encList (encProd encBool encUnary)) := by
    polytime [labelSlots]
  have hinit : ComputableInPolyTime
      (fun x : PackingInput => (⟨List.replicate x.numRows none, List.replicate x.numCols none⟩ :
        PartialSchedules)) encPackingInput encPartialSchedules := by
    polytime
  refine (ComputableInPolyTime.foldlWith_spec hpar hlist hinit computableInPolyTime_labelStep
    (fun x _ words => WordsInvariant x.numRows x.numCols (cappedLength x.wordLen x.alphabet
      (x.edges.map Prod.swap).length) x.alphabet words)
    (fun x => ?_) (fun x _ words slot _ h => wordsInvariant_labelStep h slot)
    (size := fun x => 2 * (2 * (encPackingInput x).length) *
      (2 * (encPackingInput x).length * (2 * (encPackingInput x).length + 1) + 3) + 1)
    (by growth_poly) (fun x _ words _ h => ?_)).1
  · refine ⟨List.length_replicate, List.length_replicate, ?_, ?_⟩ <;>
      intro o ho w hw <;> rcases List.mem_replicate.mp ho with ⟨_, rfl⟩ <;> cases hw
  · obtain ⟨h1, h2, hw1, hw2⟩ := h
    refine (length_encPartialSchedules_le h1 h2 hw1 hw2).trans ?_
    rcases x with ⟨⟨nR, nC, a⟩, r, edges⟩
    set L := (encPackingInput ⟨⟨nR, nC, a⟩, r, edges⟩).length
    have hcap : cappedLength a r (edges.map Prod.swap).length ≤ a :=
      cappedLength_le a r (edges.map Prod.swap).length
    have ⟨hr, hn, ha⟩ : (encNat r).length ≤ L ∧ nR + nC ≤ 2 * L ∧ a ≤ L := by
      enc_len [L, encPackingInput_apply, encPackingInputFields, encPackingDims_apply,
        encPackingDimsFields]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hcap.trans ha))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1)) 3)) 1

/-- **The row and column words are polynomial-time.** -/
theorem computableInPolyTime_labelWords :
    ComputableInPolyTime
      (fun x : PackingInput => labelWords x.numRows x.numCols x.wordLen x.alphabet x.edges)
      encPackingInput (encProd (encList (encList encNat)) (encList (encList encNat))) := by
  have _ := computableInPolyTime_labelPass
  have hcap : ComputableInPolyTime
      (fun x : PackingInput => cappedLength x.wordLen x.alphabet x.edges.length)
      encPackingInput encUnary :=
    computableInPolyTime_cappedLength.comp
      (by polytime : ComputableInPolyTime
        (fun x : PackingInput => LabelParams.mk ⟨x.wordLen, x.alphabet⟩ x.edges)
        encPackingInput encLabelParams)
  have _ : ComputableInPolyTime
      (fun p : PackingInput × Option (List ℕ) =>
        cappedLength p.1.wordLen p.1.alphabet p.1.edges.length)
      (encProd encPackingInput encPartialWord) encUnary :=
    hcap.comp (ComputableInPolyTime.fst _ _)
  polytime [labelWords]

/-! ### Polynomial time of the packets -/

/-- Label-word parameters paired with complete row and column label-word tables. -/
structure WordsHeader extends WordParams where
  /-- Row label words (encoded in binary). -/
  rowWords : List (List ℕ)
  /-- Column label words (encoded in binary). -/
  colWords : List (List ℕ)
  deriving DecidableEq

/-- Input record for `packingOfWords`: label-word parameters, row and column label-word tables,
and the bipartite `(row, column)` edge list. -/
structure WordsInput extends WordsHeader where
  /-- Bipartite `(row, column)` edge list (encoded in binary). -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Encoding of `WordsHeader`: framed `encWordParams` (`wordLen` in unary, `alphabet` in binary),
framed binary `rowWords`, then binary `colWords`. -/
enc_structure encWordsHeader : WordsHeader where
  toWordParams : encWordParams,
  rowWords : (encList (encList encNat)),
  colWords : (encList (encList encNat))

/-- Encoding of `WordsInput`: framed `encWordsHeader`, then binary `(row, column)` edge list
`edges`. -/
enc_structure encWordsInput : WordsInput where
  toWordsHeader : encWordsHeader,
  edges : (encList (encProd encNat encNat))

/-- The output encoding of `packingOfWords`: the number of packets and the `(packet, slot)` pairs,
in binary. -/
@[expose] def encPlacements : ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encProd encNat (encList (encProd encNat encNat))

/-- Packing parameters paired with an edge's row and column label words. -/
private structure EdgePair extends WordParams where
  /-- Row endpoint label word. -/
  rowWord : List ℕ
  /-- Column endpoint label word. -/
  colWord : List ℕ

private enc_structure encEdgePair : EdgePair where
  toWordParams : encWordParams,
  rowWord : (encList encNat),
  colWord : (encList encNat)

/-- Full input `((a, r), (ρ, κ), c)` to `slotOf` and `packetOf`, with class index `c` in unary. -/
private structure EdgeIn extends EdgePair where
  /-- Unary within-class index `c`. -/
  classIdx : ℕ

private enc_structure encEdgeIn : EdgeIn where
  toEdgePair : encEdgePair,
  classIdx : encUnary

private example (a r : ℕ) (rowWord colWord : List ℕ) (c : ℕ) :
    encEdgeIn ⟨⟨⟨a, r⟩, rowWord, colWord⟩, c⟩ =
      encProd (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
        encUnary (((a, r), (rowWord, colWord)), c) := rfl

private theorem computableInPolyTime_slotOf :
    ComputableInPolyTime (fun q : EdgeIn => slotOf q.wordLen q.rowWord q.colWord q.classIdx)
      encEdgeIn encNat := by
  polytime [slotOf]

attribute [local fun_prop] ComputableInPolyTime.binary_min' ComputableInPolyTime.binary_max'
  ComputableInPolyTime.binary_pow' ComputableInPolyTime.binary_mul' in
private theorem computableInPolyTime_packetOf :
    ComputableInPolyTime
      (fun q : EdgeIn => packetOf q.wordLen q.alphabet q.rowWord q.colWord q.classIdx)
      encEdgeIn encNat := by
  polytime [packetOf]

/-- A class number is below the number of edges. -/
private theorem mem_classIndices_lt {pairs : List (List ℕ × List ℕ)} {c : ℕ}
    (hc : c ∈ classIndices pairs) : c < pairs.length := by
  simp only [classIndices, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  exact (List.countP_le_length.trans (List.length_range).le).trans_lt hi

private theorem computableInPolyTime_edgeWordPairs :
    ComputableInPolyTime
      (fun y : WordsInput => edgeWordPairs y.rowWords y.colWords y.edges)
      encWordsInput (encList (encProd (encList encNat) (encList encNat))) := by
  unfold edgeWordPairs
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  exact (ComputableInPolyTime.listGetD_binary [] (by polytime) (by polytime)).prod
    (ComputableInPolyTime.listGetD_binary [] (by polytime) (by polytime))

private theorem computableInPolyTime_classIndices :
    ComputableInPolyTime classIndices (encList (encProd (encList encNat) (encList encNat)))
      (encList encUnary) := by
  polytime [classIndices]

private theorem computableInPolyTime_maxLoadOf :
    ComputableInPolyTime (fun y : WordsInput =>
      maxLoadOf (classIndices (edgeWordPairs y.rowWords y.colWords y.edges)))
      encWordsInput encUnary := by
  have hcs := computableInPolyTime_classIndices.comp computableInPolyTime_edgeWordPairs
  unfold maxLoadOf
  have hstep : ComputableInPolyTime (fun (((_, s), v) : (ℕ × ℕ) × ℕ) => max s v)
      (encProd (encProd encUnary encUnary) encUnary) encUnary :=
    ((by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + (p.2 - p.1))
      (encProd encUnary encUnary) encUnary).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))).of_enc_eq fun ((_, s), v) => by
      congr 1
      simp only [Function.comp_apply]
      omega
  have hlist : ComputableInPolyTime (fun y : WordsInput =>
      (classIndices (edgeWordPairs y.rowWords y.colWords y.edges)).map (· + 1))
      encWordsInput (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hcs (by polytime)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (par := fun _ : WordsInput => (0 : ℕ))
    (step := fun _ s v => max s v) (encP := encUnary) (.const 0) hlist (.const 0) hstep
    (growth := fun y => (encWordsInput y).length + 1) (by growth_poly) ?_
  intro y s v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  have hlt := mem_classIndices_lt hc
  have hlen : (edgeWordPairs y.rowWords y.colWords y.edges).length ≤
      (encWordsInput y).length := by
    refine (le_of_eq (List.length_map _)).trans ((length_le_length_encList
      (enc := encProd encNat encNat) y.edges).trans ?_)
    enc_len [encWordsInput_apply, encWordsInputFields]
  enc_len

private theorem computableInPolyTime_numPacketsOf :
    ComputableInPolyTime (fun y : WordsInput =>
      numPacketsOf y.wordLen y.alphabet
        (classIndices (edgeWordPairs y.rowWords y.colWords y.edges)))
      encWordsInput encNat := by
  have _ := computableInPolyTime_maxLoadOf
  polytime [numPacketsOf]

/-- **The packing for given words is polynomial-time.** -/
theorem computableInPolyTime_packingOfWords :
    ComputableInPolyTime
      (fun y : WordsInput => packingOfWords y.wordLen y.alphabet y.rowWords y.colWords y.edges)
      encWordsInput encPlacements := by
  have hzip := (ComputableInPolyTime.zip _ _).comp
    (computableInPolyTime_edgeWordPairs.prod
      (computableInPolyTime_classIndices.comp computableInPolyTime_edgeWordPairs))
  have htoPair : ComputableInPolyTime
      (fun ((w, (ρ, κ)) : WordParams × (List ℕ × List ℕ)) => EdgePair.mk w ρ κ)
      (encProd encWordParams (encProd (encList encNat) (encList encNat))) encEdgePair :=
    ComputableInPolyTime.of_eq fun (_, (_, _)) => rfl
  have htoEdge := encEdgeIn_mk_polyTime
    (htoPair.comp ((encWordsHeader_toWordParams_polyTime
      (encWordsInput_toWordsHeader_polyTime (ComputableInPolyTime.fst _ _))).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hstep := ((computableInPolyTime_packetOf.prod computableInPolyTime_slotOf).comp
    htoEdge).of_enc_eq (g := fun ((y, ((ρ, κ), c)) : WordsInput × ((List ℕ × List ℕ) × ℕ)) =>
      (packetOf y.wordLen y.alphabet ρ κ c, slotOf y.wordLen ρ κ c))
    fun (_, ((_, _), _)) => rfl
  exact (computableInPolyTime_numPacketsOf.prod
    (ComputableInPolyTime.mapWithInput hzip hstep)).of_enc_eq fun _ => by congr 1

/-- The output encoding of `nativePacking`. -/
@[expose] def encNativePacking :
    (List (List ℕ) × List (List ℕ)) × ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd (encList (encList encNat)) (encList (encList encNat))) encPlacements

/-- **The native packing is polynomial-time.** With `nativePacking_eq`, Lemma D.3's packing is
computable in polynomial time whenever `0 < r` and `r ^ a` is at most the number of edges. -/
theorem computableInPolyTime_nativePacking :
    ComputableInPolyTime
      (fun x : PackingInput => nativePacking x.numRows x.numCols x.wordLen x.alphabet x.edges)
      encPackingInput encNativePacking := by
  have hW := computableInPolyTime_labelWords
  exact (hW.prod (computableInPolyTime_packingOfWords.comp
    (by polytime : ComputableInPolyTime
      (fun x : PackingInput =>
        let w := labelWords x.numRows x.numCols x.wordLen x.alphabet x.edges
        WordsInput.mk ⟨⟨x.wordLen, x.alphabet⟩, w.1, w.2⟩ x.edges)
      encPackingInput encWordsInput))).of_enc_eq fun _ => rfl

attribute [local fun_prop] ComputableInPolyTime.binary_min' ComputableInPolyTime.binary_max'
  ComputableInPolyTime.binary_pow' ComputableInPolyTime.binary_mul'
  ComputableInPolyTime.binary_div' ComputableInPolyTime.binary_mod' in
/-- **The symbols of a packet are polynomial-time**, with `a` and `i` in unary. -/
theorem computableInPolyTime_packetSymbols {γ : Type} {encIn : γ ↪ List Bool}
    {a r p i : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hr : ComputableInPolyTime r encIn encNat) (hp : ComputableInPolyTime p encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => packetSymbols (a x) (r x) (p x) (i x)) encIn
      (encProd encNat encNat) := by
  polytime [packetSymbols]

end Cslib.PacketPacking
