/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ChunkParser
import CslibFrontier.Computability.WordRAM.Trace.ChunkWitnesses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.UnaryPower
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Degree

/-!
# A signed universal processor for each raw job chunk

One program simulates a fixed private job description on any sufficiently large processor.
Its raw input contains the framed program, pinned chunk parameters, the reserved chunk and
padding. Its machine guesses one rectangular indexed witness and checks the chunk on each
branch. Counting the accepting branches recovers exactly the product of the private job counts.

The pinned prefix `processorSlotPrefix` contains the program header and the parameters
of `processorChunkInput`. Its length gives the starting position of the interleaved
chunk bits to a caller computing individual slot addresses.

## Main results

* `processorWord_length`: the framed processor word has exactly `n` bits.
* `exists_processorWord_count`: one fixed signed program fits the `n ^ 100` clock and its
  universal count equals the raw chunk count.
* `processorSlots_eval` and `processorSlots_length` give the content and size of the template.
* `processorSlots_getElem?_eq_inr_iff` identifies the unique slot of each raw chunk bit.
  `processorSlotAddress_injective` and `processorSlotAddress_lt` give disjoint, in-range addresses.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  private processors][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeCTM Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.Universal.Signed

private structure ProcessorInput where
  program : List Bool
  chunk : ChunkInput
  padding : List Bool

private enc_structure eProcessorInput : ProcessorInput where
  program : encBits, chunk : eChunkInput, padding : encBits

/-- Use the reservation's header width, payload cap and record limit. -/
@[expose] def processorChunkInput (n : ℕ) (bits : List Bool) : ChunkInput :=
  ⟨headerWidth n, n.sqrt, n / 8, bits⟩

/-- The literal signed program, the framed raw chunk with its parameters, then zero padding. -/
def processorWord (program : Desc) (n : ℕ) (bits : List Bool) : List Bool :=
  let header := delimit (eDesc program) ++ delimit (eChunkInput (processorChunkInput n bits))
  header ++ List.replicate (n - header.length) false

private def wordParts (program : Desc) (n : ℕ) (bits : List Bool) : ProcessorInput :=
  let header := delimit (eDesc program) ++ delimit (eChunkInput (processorChunkInput n bits))
  ⟨eDesc program, processorChunkInput n bits, List.replicate (n - header.length) false⟩

private theorem processorWord_eq (program : Desc) (n : ℕ) (bits : List Bool) :
    processorWord program n bits = eProcessorInput (wordParts program n bits) := by
  simp only [processorWord, wordParts, eProcessorInput_apply, encProd_apply, encBits_apply,
    List.append_assoc]

/-- A fixed controller and a reserved chunk fit an `n`-bit processor after zero padding,
for every sufficiently large `n`. -/
theorem processorWord_length (program : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hh : 16 * (eDesc program).length + 64 ≤ n) (bits : List Bool) (hb : bits.length = n / 8) :
    (processorWord program n bits).length = n := by
  have hs : 64 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have ht : 64 * n.sqrt ≤ n := (Nat.mul_le_mul_right n.sqrt hs).trans (Nat.sqrt_le n)
  have hw : headerWidth n ≤ n.sqrt :=
    headerWidth_le_iff.mpr Nat.lt_two_pow_self
  simp only [processorWord, processorChunkInput, eChunkInput_apply, List.length_append,
    length_delimit, length_encProd, encUnary_apply, List.length_replicate, encBits_apply, hb]
  omega

private def parsedJobs (a : ProcessorInput) : Option (List (List Bool)) :=
  readChunk a.chunk.width a.chunk.cap a.chunk.fuel a.chunk.bits

private abbrev ReplayInput := ProcessorInput × List Bool
private abbrev eReplayInput : ReplayInput ↪ List Bool := encProd eProcessorInput encBits

private def intoWitnessArgs (p : ReplayInput) : WitnessArgs :=
  ⟨(eProcessorInput p.1).length ^ 20, (parsedJobs p.1).getD [], p.2⟩

private def pairedJobs (p : ReplayInput) : Option (List (List ℕ × List Bool)) :=
  attachRawWitnesses (intoWitnessArgs p)

private def verifyWord (d : Desc) (p : ReplayInput) : List Bool :=
  if (parsedJobs p.1).isSome && (pairedJobs p).any (checkReplayJobs d) then [true] else []

private theorem verifyWord_eq (d : Desc) (p : ReplayInput) :
    verifyWord d p =
      if acceptRawReplay d p.1.chunk.width p.1.chunk.cap p.1.chunk.fuel
        ((eProcessorInput p.1).length ^ 20) p.1.chunk.bits p.2 then [true] else [] := by
  unfold verifyWord acceptRawReplay
  rw [← show parsedJobs p.1 = readChunk p.1.chunk.width p.1.chunk.cap
    p.1.chunk.fuel p.1.chunk.bits from rfl]
  cases h : parsedJobs p.1 <;> simp [h, pairedJobs, intoWitnessArgs]

private theorem verifyWord_ne_false (d : Desc) (p : ReplayInput) :
    verifyWord d p ≠ [false] := by
  rw [verifyWord_eq]
  split_ifs <;> decide

private theorem sum_verifyWord (d e : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hh : 16 * (eDesc e).length + 64 ≤ n) (bits : List Bool) (hb : bits.length = n / 8) :
    ((BitString.enumList ((eProcessorInput (wordParts e n bits)).length ^ 21)).countP
      (fun word => verifyWord d (wordParts e n bits, word) == [true]) : ℤ) =
        chunkCount n d bits := by
  let a := wordParts e n bits
  have ht : (eProcessorInput a).length = n :=
    (congrArg List.length (processorWord_eq e n bits).symm).trans
      (processorWord_length e n hn hh bits hb)
  change ((BitString.enumList ((eProcessorInput a).length ^ 21)).countP
    (fun word => verifyWord d (a, word) == [true]) : ℤ) = _
  rw [ht, BitString.countP_enumList, Finset.natCast_card_filter,
    chunkCount_eq_sum_acceptRawReplay d n bits]
  apply Finset.sum_congr rfl
  intro v _
  rw [verifyWord_eq]
  change (if ((if acceptRawReplay d (headerWidth n) n.sqrt (n / 8)
        ((eProcessorInput a).length ^ 20) bits (List.ofFn v) then [true] else []) == [true])
      then (1 : ℤ) else 0) = _
  rw [ht]
  by_cases hv : acceptRawReplay d (headerWidth n) n.sqrt (n / 8) (n ^ 20) bits (List.ofFn v)
    <;> simp [hv]

private def parseCost (p : ReplayInput) : ℕ :=
  (eReplayInput p).length + (eProcessorInput p.1).length +
    ((eChunkInput p.1.chunk).length + 1) ^ 4

private def pairingCost (p : ReplayInput) : ℕ :=
  ((eReplayInput p).length + (eProcessorInput p.1).length +
    ((eProcessorInput p.1).length + 1) ^ 61) +
  (parseCost p + (eDecodedChunk (parsedJobs p.1)).length + (eReplayInput p).length) +
    ((eWitnessArgs (intoWitnessArgs p)).length + 1) ^ 3

private def verifyCost (p : ReplayInput) : ℕ :=
  parseCost p + (eDecodedChunk (parsedJobs p.1)).length +
    2 * (pairingCost p + (eAttachedWitnesses (pairedJobs p)).length) +
    replayJobsTime ((pairedJobs p).getD []) + replayJobsSpace ((pairedJobs p).getD []) + 7

private theorem inputLength_degree {α : Type} (e : α ↪ List Bool) :
    ComputableInDegree (fun a => (e a).length) e encUnary 1 1 := by
  have h : ComputableInDegree (fun a => e a) e encBits 1 1 := .of_eq fun _ => rfl
  exact (ComputableInOWithOutput.lengthUnary.computableInDegree DegreeBounded.self
    DegreeBounded.self (show 1 ≤ 1 from le_rfl)).comp h

private theorem verifyWord_inO (d : Desc) :
    ComputableInOWithOutput (verifyWord d) eReplayInput encBits verifyCost verifyCost := by
  have ha := ComputableInOWithOutput.fst eProcessorInput encBits
  have hb := ComputableInOWithOutput.snd eProcessorInput encBits
  have hChunk : ComputableInDegree ProcessorInput.chunk eProcessorInput eChunkInput 1 1 := by degree
  have hParse : ComputableInOWithOutput (fun p : ReplayInput => parsedJobs p.1)
      eReplayInput eDecodedChunk parseCost parseCost :=
    (readChunk_degree.mono (d' := 4) (e' := 1)).inO.comp (hChunk.inO_one.comp ha)
  have hJobs := (ComputableInDegree.optionGetD (encList encBits) []).inO_one.comp hParse
  have hClock := (ComputableInDegree.unary_pow_degree 20).inO.comp
    ((inputLength_degree eProcessorInput).inO_one.comp ha)
  have hChosen := (hClock.prod (hJobs.prod hb)).of_enc_eq
    (g := intoWitnessArgs) (encC := eWitnessArgs) (fun _ => rfl)
  have hPair : ComputableInOWithOutput pairedJobs eReplayInput eAttachedWitnesses
      pairingCost pairingCost := by
    have hc := attachRawWitnesses_degree.inO.comp hChosen
    refine (hc.mono_le ?_ ?_).of_enc_eq (fun _ => rfl)
    all_goals
      intro p
      simp only [Function.comp_apply, pairingCost, eReplayInput, eDecodedChunk,
        encUnary_apply, List.length_replicate, show 3 * 20 + 1 = 61 by decide,
        le_refl]
  have hParseOK := (ComputableInDegree.isSome (encList encBits)).inO_one.comp hParse
  have hPairOK := (ComputableInDegree.isSome eReplayJobs).inO_one.comp hPair
  have hcheck := (checkReplayJobs_inO d).comp
    ((ComputableInDegree.optionGetD eReplayJobs []).inO_one.comp hPair)
  have hmerge := (ComputableInDegree.of_finite
    (encIn := encProd encBool (encProd encBool encBool)) (encMid := encBits)
    (fun p : Bool × Bool × Bool => if p.1 && p.2.1 && p.2.2 then [true] else [])).inO_one
  have h := hmerge.comp (hParseOK.prod (hPairOK.prod hcheck))
  refine (h.mono 1 (fun p => ?_) fun p => ?_).of_enc_eq fun p => ?_
  rotate_left 2
  · cases hc : pairedJobs p <;> simp [Function.comp_def, hc, verifyWord, Bool.and_assoc]
  all_goals
    simp only [Function.comp_apply, verifyCost, eDecodedChunk, eAttachedWitnesses,
      length_encProd, encBool_apply, List.length_singleton]
    omega

private theorem processorInput_bounds (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    2 ≤ n ∧ (eChunkInput a.chunk).length ≤ n ∧
      a.chunk.cap ≤ n ∧ a.chunk.fuel ≤ n := by
  have hc : a.chunk.cap + a.chunk.fuel ≤ (eChunkInput a.chunk).length := by
    enc_len [eChunkInput_apply]
  dsimp only
  enc_len [eProcessorInput_apply]

private theorem parsedJobs_bounds (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    let js := (parsedJobs a).getD []
    js.length ≤ n ∧ ∀ j ∈ js, j.length ≤ n := by
  obtain ⟨_, _, hcap, hfuel⟩ := processorInput_bounds a
  dsimp only
  cases hp : parsedJobs a with
  | none => simp
  | some js =>
    obtain ⟨hcount, hlen⟩ := readChunk_bounds (show
      readChunk a.chunk.width a.chunk.cap a.chunk.fuel a.chunk.bits = some js from hp)
    exact ⟨hcount.trans hfuel, fun j hj => (hlen j hj).trans hcap⟩

private theorem jobList_size (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    ((encList encBits) ((parsedJobs a).getD [])).length ≤ 3 * (n + 1) ^ 2 := by
  let n := (eProcessorInput a).length
  obtain ⟨hcount, hjob⟩ := parsedJobs_bounds a
  have h := length_encList_le_mul encBits (b := n) hcount (fun j hj => hjob j hj)
  change _ ≤ 3 * (n + 1) ^ 2
  nlinarith

private theorem pairedJobs_bounds (a : ProcessorInput) (word : List Bool) :
    let n := (eProcessorInput a).length
    let js := (pairedJobs (a, word)).getD []
    js.length ≤ n ∧
      ∀ p ∈ js, p.1.length ≤ n ∧ (∀ bit ∈ p.1, bit ≤ 1) ∧ p.2.length = n ^ 20 := by
  let n := (eProcessorInput a).length
  let js := (parsedJobs a).getD []
  obtain ⟨hc, hj⟩ := parsedJobs_bounds a
  change ((attachRawWitnesses ⟨n ^ 20, js, word⟩).getD []).length ≤ n ∧
    ∀ p ∈ (attachRawWitnesses ⟨n ^ 20, js, word⟩).getD [],
      p.1.length ≤ n ∧ (∀ bit ∈ p.1, bit ≤ 1) ∧ p.2.length = n ^ 20
  cases hp : attachRawWitnesses ⟨n ^ 20, js, word⟩ with
  | none => simp
  | some ps =>
    obtain ⟨words, rfl⟩ := exists_of_attachRawWitnesses_eq_some hp
    rw [Option.getD_some]
    refine ⟨by simpa only [attachReplayWords, List.length_ofFn] using hc, ?_⟩
    intro p hp
    unfold attachReplayWords at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨by simpa only [List.length_map] using hj (js.get i) (List.get_mem ..), ?_,
      List.length_ofFn⟩
    intro s h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases b <;> decide

private theorem verifyCost_le (a : ProcessorInput) (word : List Bool)
    (hw : word.length = (eProcessorInput a).length ^ 21) :
    verifyCost (a, word) ≤ 1000000 * ((eProcessorInput a).length + 1) ^ 84 := by
  let n := (eProcessorInput a).length
  let m := n + 1
  let p : ReplayInput := (a, word)
  have hm : 1 ≤ m := Nat.succ_pos n
  have hpow {i j : ℕ} (h : i ≤ j) : m ^ i ≤ m ^ j := Nat.pow_le_pow_right hm h
  have hnpow {i j : ℕ} (h : i ≤ j) : n ^ i ≤ m ^ j :=
    (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (hpow h)
  obtain ⟨hn, hraw, _, _⟩ := processorInput_bounds a
  have ha : n ≤ m ^ 84 := by simpa using hnpow (show 1 ≤ 84 by decide)
  have h1 : 1 ≤ m ^ 84 := Nat.one_le_pow _ _ hm
  have hRaw4 : ((eChunkInput a.chunk).length + 1) ^ 4 ≤ m ^ 84 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hraw) 4).trans (hpow (by decide))
  have hW : word.length ≤ m ^ 21 := hw.trans_le (hnpow (by decide))
  have hEnc : (eReplayInput p).length ≤ 4 * m ^ 84 := by
    have := hW.trans (hpow (show 21 ≤ 84 by decide))
    enc_len [p, eReplayInput]
  have hjs : ((encList encBits) ((parsedJobs a).getD [])).length ≤ 3 * m ^ 2 := jobList_size a
  have hDecoded : (eDecodedChunk (parsedJobs a)).length ≤ 3 * m ^ 2 + 1 := by
    apply length_encOption_le
    rintro js hj
    simpa only [hj, Option.getD_some] using hjs
  have hWitness : (eWitnessArgs (intoWitnessArgs p)).length + 1 ≤ 12 * m ^ 21 := by
    have h2 := hpow (show 2 ≤ 21 by decide)
    have ht : (eProcessorInput a).length ^ 20 ≤ m ^ 21 := hnpow (by decide)
    have := Nat.one_le_pow 21 _ hm
    enc_len [p, intoWitnessArgs, eWitnessArgs_apply]
  have hCube : ((eWitnessArgs (intoWitnessArgs p)).length + 1) ^ 3 ≤ 1728 * m ^ 84 := by
    refine (Nat.pow_le_pow_left hWitness 3).trans ?_
    rw [Nat.mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (hpow (by decide))
  obtain ⟨hjobs, hfit⟩ := pairedJobs_bounds a word
  obtain ⟨hT, hS⟩ := replayJobs_resources_le n (by omega)
    ((pairedJobs p).getD []) hjobs fun j hj => by
      obtain ⟨hl, hb, he⟩ := hfit j hj
      exact ⟨hl, hb, he.le⟩
  have h84 := hnpow (show 81 ≤ 84 by decide)
  have hT' := hT.trans (Nat.mul_le_mul_left _ h84)
  have hS' := hS.trans (Nat.mul_le_mul_left _ h84)
  have hAttached : (eAttachedWitnesses (pairedJobs p)).length ≤
      replayJobsSpace ((pairedJobs p).getD []) + 1 := by
    apply length_encOption_le
    rintro js hj
    simpa only [hj, Option.getD_some] using length_eReplayJobs_le_space js
  have hp := hpow (show 2 ≤ 84 by decide)
  have hP61 := hpow (show 61 ≤ 84 by decide)
  change verifyCost p ≤ 1000000 * m ^ 84
  dsimp only [verifyCost, pairingCost, parseCost, p, m, n] at *
  omega

/-- A fixed signed universal program realizes the exact completion count of a reserved raw
chunk. Its binary guessing, parsing and replay all fit the physical processor clock. -/
theorem exists_processorWord_count (d : Desc) :
    ∃ (program : Desc) (N : ℕ), Turing.MultiTapeTM.Universal.Signed.valid program ∧
      ∀ (n : ℕ), N ≤ n → ∀ bits : List Bool, bits.length = n / 8 →
        (processorWord program n bits).length = n ∧
        universalCount (processorWord program n bits) = chunkCount n d bits := by
  let target (a : ProcessorInput) := (eProcessorInput a).length ^ 21
  let T (a : ProcessorInput) := ((eProcessorInput a).length + 1) ^ 64
  let budget (a : ProcessorInput) := 1000000 * ((eProcessorInput a).length + 1) ^ 84
  have hp : ComputableInDegree target eProcessorInput encUnary 64 21 :=
    ((ComputableInDegree.unary_pow_degree 21).comp
      (inputLength_degree eProcessorInput)).mono (by decide) (by decide)
  obtain ⟨K, k, Q, _, machine, clock, hbin, _, hclock, hrun⟩ :=
    exists_verifier_machine_onLength_bigO eProcessorInput target T T
      (by obtain ⟨c, hc, _⟩ := hp.inO; exact ⟨c, hc⟩) (verifyWord d)
      (verifyCost ∘ Subtype.val) (verifyCost ∘ Subtype.val) (by
        obtain ⟨c, ⟨k, Q, hQ, tm, htm⟩, _⟩ := verifyWord_inO d
        exact ⟨c, k, Q, hQ, tm, fun a => htm a.val⟩)
      budget (fun a => verifyCost_le _ _ a.property)
  let _ := Fintype.ofFinite Q
  let e : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let program := descCounting e machine
  let C := K * 1000004 * 2 ^ 84
  refine ⟨program, max 4096 (max (16 * (eDesc program).length + 64) C),
    valid_descCounting e machine hbin, fun n hn bits hb => ?_⟩
  obtain ⟨hn', hdesc, hC⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hn
  let a := wordParts program n bits
  have hl := processorWord_length program n hn' hdesc bits hb
  have hparts : processorWord program n bits = eProcessorInput a := processorWord_eq _ _ _
  have hlen : (eProcessorInput a).length = n := (congrArg List.length hparts.symm).trans hl
  have hsmall : clock a ≤ K * 1000004 * (n + 1) ^ 84 := by
    have hpow {i : ℕ} (hi : i ≤ 84) := Nat.pow_le_pow_right (show 0 < n + 1 by omega) hi
    have h64 := hpow (show 64 ≤ 84 by decide)
    have h21 := (Nat.pow_le_pow_left (Nat.le_succ n) 21).trans (hpow (by decide))
    have hN : n + 1 ≤ (n + 1) ^ 84 := by simpa only [pow_one] using hpow (show 1 ≤ 84 by decide)
    refine (hclock a).trans ?_
    simp only [T, target, budget, hlen, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hlimit : clock a ≤ n ^ 100 := by
    have hpow : (n + 1) ^ 84 ≤ 2 ^ 84 * n ^ 84 :=
      (Nat.pow_le_pow_left (show n + 1 ≤ 2 * n by omega) 84).trans_eq (Nat.mul_pow ..)
    calc
      _ ≤ C * n ^ 84 := hsmall.trans
        ((Nat.mul_le_mul_left _ hpow).trans_eq (Nat.mul_assoc ..).symm)
      _ ≤ n * n ^ 84 := Nat.mul_le_mul_right _ hC
      _ = n ^ 85 := (pow_succ' n 84).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨hl, ?_⟩
  have hsigned := run_descCounting e machine hbin (n ^ 100)
    (delimit (eChunkInput a.chunk) ++ a.padding)
  dsimp only at hsigned
  rw [← show eProcessorInput a = delimit (eDesc program) ++
    (delimit (eChunkInput a.chunk) ++ a.padding) from rfl] at hsigned
  obtain ⟨hhalt, hemp⟩ := hrun a
  have hcount (q : List Bool → Bool) :
      machine.branchCount q (n ^ 100) (machine.initialConfig (eProcessorInput a)).tapes =
        (BitString.enumList (target a)).countP (fun word => q (verifyWord d (a, word))) := by
    rw [hhalt.branchCount_eq hlimit, hhalt.branchCount_eq_countP]
    simpa only [List.countP_map, Function.comp_def] using hemp.countP_eq q
  have hzero : (BitString.enumList (target a)).countP
      (fun word => verifyWord d (a, word) == [false]) = 0 :=
    List.countP_eq_zero.mpr fun word _ h => verifyWord_ne_false d (a, word) (beq_iff_eq.mp h)
  rw [hparts, universalCount, hlen, hsigned, MultiTapeCTM.acceptCount, hcount, hcount,
    hzero, Nat.cast_zero, sub_zero]
  exact sum_verifyWord d program n hn' hdesc bits hb

private theorem chunk_bits_append (n : ℕ) (raw : List Bool) :
    eChunkInput (processorChunkInput n raw) = eChunkInput (processorChunkInput n []) ++ raw := by
  simp only [eChunkInput_apply, encProd_apply, processorChunkInput, encBits_apply,
    List.append_nil, List.append_assoc]

private def dataSlots {α : Type} (xs : List α) : List (Bool ⊕ α) :=
  xs.flatMap fun i => [.inl true, .inr i]

private theorem map_dataSlots {α : Type} (xs : List α) (f : α → Bool) :
    (dataSlots xs).map (Sum.elim id f) = doubled (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons _ _ hi => simp [dataSlots, ← hi]

/-- Pinned prefix of a private chunk processor before the interleaved raw chunk fields. -/
@[expose] def processorSlotPrefix (program : Desc) (n : ℕ) : List Bool :=
  delimit (eDesc program) ++ doubled (eChunkInput (processorChunkInput n []))

/-- A processor input slot is either a pinned bit or a single position from its raw chunk. -/
def processorSlots (program : Desc) (n : ℕ) : List (Bool ⊕ Fin (n / 8)) :=
  let pins : List (Bool ⊕ Fin (n / 8)) :=
    (processorSlotPrefix program n).map Sum.inl
  let body := pins ++ dataSlots (List.ofFn id) ++ [.inl false]
  body ++ List.replicate (n - body.length) (.inl false)

private theorem dataSlots_length {α : Type} (xs : List α) :
    (dataSlots xs).length = 2 * xs.length := by
  simp [dataSlots, List.length_flatMap, Nat.mul_comm]

/-- Wiring the raw chunk bits into the template gives the pinned prefix, the doubled chunk, then
`false` bits. -/
theorem processorSlots_map (program : Desc) (n : ℕ) (bits : BitString (n / 8)) :
    (processorSlots program n).map (Sum.elim id bits) =
      processorSlotPrefix program n ++ doubled (List.ofFn bits) ++ false ::
        List.replicate (n - ((processorSlotPrefix program n).length + 2 * (n / 8) + 1)) false := by
  simp [processorSlots, map_dataSlots, dataSlots_length, List.map_ofFn, Function.comp_def,
    Nat.add_assoc]

/-- Wiring the raw chunk to the processor template produces its literal signed input word. -/
theorem processorSlots_eval (program : Desc) (n : ℕ) (bits : BitString (n / 8)) :
    (processorSlots program n).map (Sum.elim id bits) =
      processorWord program n (List.ofFn bits) := by
  have h : (doubled (List.ofFn bits)).length = 2 * (n / 8) := by
    simp [doubled, List.length_flatMap, Function.comp_def, Nat.mul_comm]
  rw [processorSlots_map, processorWord]
  simp only [chunk_bits_append n (List.ofFn bits), delimit_eq_doubled (_ ++ _), doubled_append,
    processorSlotPrefix, List.append_assoc, List.length_append, List.cons_append, List.nil_append,
    List.length_singleton, h, Nat.add_assoc]

/-- The pinned wiring has precisely the number of input slots of its physical processor. -/
theorem processorSlots_length (program : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hp : 16 * (eDesc program).length + 64 ≤ n) :
    (processorSlots program n).length = n := by
  let bits : BitString (n / 8) := fun _ => false
  have h := (congrArg List.length (processorSlots_eval program n bits)).trans
    (processorWord_length program n hn hp (List.ofFn bits) List.length_ofFn)
  simpa only [List.length_map] using h

private theorem dataSlots_getElem?_eq_inr_iff {m j : ℕ} (i : Fin m) :
    (dataSlots (List.ofFn (id : Fin m → Fin m)))[j]? = some (.inr i) ↔ j = 2 * i.val + 1 := by
  by_cases hj : j < 2 * m
  · have hq : j / 2 < (List.ofFn (id : Fin m → Fin m)).length := by
      rw [List.length_ofFn]; omega
    have h := List.getElem?_flatMap_mul_add (List.ofFn (id : Fin m → Fin m))
      (fun t => [Sum.inl true, Sum.inr t]) 2 (fun _ _ => rfl) hq (Nat.mod_lt j (by decide))
    rw [Nat.div_add_mod', List.getElem_ofFn] at h
    rw [dataSlots, h]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp [h0]; omega
    · simp [h1, Fin.ext_iff]; omega
  · rw [List.getElem?_eq_none (by rw [dataSlots_length, List.length_ofFn]; omega)]
    simp; omega

/-- The exact physical bit index receiving a raw chunk bit in its private processor. -/
@[expose] def processorSlotAddress (program : Desc) (n : ℕ) (i : Fin (n / 8)) : ℕ :=
  (processorSlotPrefix program n).length + 2 * i.val + 1

/-- A slot reads a raw chunk bit exactly at the corresponding processor address. -/
theorem processorSlots_getElem?_eq_inr_iff (program : Desc) (n j : ℕ) (i : Fin (n / 8)) :
    (processorSlots program n)[j]? = some (.inr i) ↔ j = processorSlotAddress program n i := by
  let p := processorSlotPrefix program n
  let d := dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8)))
  have hd : d.length = 2 * (n / 8) := by rw [dataSlots_length, List.length_ofFn]
  change ((p.map Sum.inl ++ d ++ [Sum.inl false]) ++ _)[j]? = _ ↔ j = p.length + 2 * i.val + 1
  by_cases hj : j < p.length + d.length
  · rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega)]
    by_cases hp : j < p.length
    · rw [List.getElem?_append_left (by simpa using hp)]
      simp [hp]; omega
    · rw [List.getElem?_append_right (by simpa using not_lt.mp hp), List.length_map,
        dataSlots_getElem?_eq_inr_iff]
      omega
  · rw [List.append_assoc, List.getElem?_append_right
        (by simp only [List.length_append, List.length_map]; omega),
      List.singleton_append, ← List.replicate_succ,
      List.getElem?_replicate]
    split <;> simp <;> omega

/-- The named raw chunk bit occurs at the stated index. -/
theorem processorSlotAddress_source (program : Desc) (n : ℕ) (i : Fin (n / 8)) :
    (processorSlots program n)[processorSlotAddress program n i]? = some (.inr i) :=
  (processorSlots_getElem?_eq_inr_iff program n _ i).mpr rfl

/-- Distinct raw chunk bits are wired to distinct private input positions. -/
theorem processorSlotAddress_injective (program : Desc) (n : ℕ) :
    Function.Injective (processorSlotAddress program n) := by
  intro i j h
  apply Fin.ext
  simp only [processorSlotAddress] at h
  omega

/-- The selected private input position lies within the literal processor word. -/
theorem processorSlotAddress_lt (program : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hp : 16 * (eDesc program).length + 64 ≤ n) (i : Fin (n / 8)) :
    processorSlotAddress program n i < n := by
  simpa only [processorSlots_length program n hn hp] using
    (List.getElem?_eq_some_iff.mp (processorSlotAddress_source program n i)).choose

end Cslib.WordRAM.RegisterTrace.Jobs
