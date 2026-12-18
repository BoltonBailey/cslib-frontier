/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Tactic.Degree

/-!
# Native parsing of private job chunks

A fixed multitape machine computes `readChunk`, the parser of one fixed-size chunk of job
records. The machine advances a cursor, made of the unread bits and the jobs read so far, once
for each of the at most `fuel` records. Each length header is decoded in binary and capped at one
above the payload cap before it is written in unary, so a malformed header costs only linear
time. A record moves at least as many encoded bits out of the unread bits as it adds to the jobs,
so the cursor never outgrows the input, and the parse takes quadratic time.

## Main definitions

* `ChunkInput`, `eChunkInput`: a raw chunk with the header width, payload cap and record limit
  of `readChunk`.
* `eDecodedChunk`: the encoding of the optional list of parsed jobs.

## Main results

* `readChunk_degree`: a fixed multitape machine computes `readChunk` in quadratic time, with
  encoded output of linear size.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §14.2,
  proof of Theorem 14.1(1), “Each job record has a start bit, a fixed-width length and the
  data bits” (p. 60) and “Wire each chunk’s J outputs” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Algorithms.Lean.Huffman Turing.MultiTapeTM

/-- The arguments of `readChunk`: a raw chunk with its header width, payload cap and record
limit. -/
structure ChunkInput where
  /-- Number of bits in a record length header. -/
  width : ℕ
  /-- Maximum accepted payload length. -/
  cap : ℕ
  /-- Maximum number of job records. -/
  fuel : ℕ
  /-- The raw chunk bits. -/
  bits : List Bool

/-- Unary header width, unary payload cap and unary record limit, followed by the raw chunk. -/
enc_structure eChunkInput : ChunkInput where
  width : encUnary, cap : encUnary, fuel : encUnary, bits : encBits

/-- The result of `readChunk`: the empty word for a rejected chunk, otherwise `true` followed by
the framed list of parsed jobs. -/
abbrev eDecodedChunk : Option (List (List Bool)) ↪ List Bool :=
  encSilentOption (encList encBits)

private structure ChunkCursor where
  rest : List Bool
  jobs : List (List Bool)

private enc_structure eChunkCursor : ChunkCursor where
  rest : encBits, jobs : (encList encBits)

/- Read one record, or keep the cursor once a zero bit or the end of the chunk is reached.
The header is capped at `cap + 1`, which rejects exactly the headers above `cap`. -/
private def cursorNext (w cap : ℕ) (c : ChunkCursor) : Option ChunkCursor :=
  if c.rest.headD false then
    let rest := c.rest.tail
    let len := min (cap + 1) (natOfBits (rest.take w))
    let data := rest.drop w
    if w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length then
      some ⟨data.drop len, c.jobs ++ [data.take len]⟩
    else none
  else some c

private def parserFinish (o : Option ChunkCursor) : Option (List (List Bool)) :=
  o.bind fun c => if c.rest.all (!·) then some c.jobs else none

private theorem cursorNext_true (w cap : ℕ) (rest : List Bool) (jobs : List (List Bool)) :
    cursorNext w cap ⟨true :: rest, jobs⟩ =
      let len := natOfBits (rest.take w)
      let data := rest.drop w
      if w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length then
        some ⟨data.drop len, jobs ++ [data.take len]⟩
      else none := by
  simp only [cursorNext, List.headD_cons, List.tail_cons, ite_true]
  by_cases hcap : natOfBits (rest.take w) ≤ cap
  · simp [Nat.min_eq_right (hcap.trans (Nat.le_succ _)), hcap]
  · simp [Nat.min_eq_left (show cap + 1 ≤ natOfBits (rest.take w) by omega), hcap]

private theorem parserFinish_foldl (w cap fuel : ℕ) (rest : List Bool)
    (jobs : List (List Bool)) :
    parserFinish ((List.replicate fuel true).foldl (fun o _ => o.bind (cursorNext w cap))
      (some ⟨rest, jobs⟩)) = (readChunk w cap fuel rest).map (jobs ++ ·) := by
  induction fuel generalizing rest jobs with
  | zero =>
    rcases rest with _ | ⟨_ | _, rest⟩ <;> simp [parserFinish, readChunk, apply_ite]
  | succ fuel ih =>
    rw [List.replicate_succ, List.foldl_cons, Option.bind_some]
    rcases rest with _ | ⟨_ | _, rest⟩
    · exact (ih [] jobs).trans (by simp [readChunk])
    · exact (ih (false :: rest) jobs).trans (by simp [readChunk])
    · rw [cursorNext_true]
      simp only [readChunk]
      split
      · rw [ih]
        cases readChunk w cap fuel ((rest.drop w).drop (natOfBits (rest.take w))) <;>
          simp [List.append_assoc]
      · rw [List.foldl_fixed' (fun _ => rfl)]
        rfl

private theorem cursorNext_degree :
    ComputableInDegree (fun p : ChunkInput × ChunkCursor => cursorNext p.1.width p.1.cap p.2)
      (encProd eChunkInput eChunkCursor) (encSilentOption eChunkCursor) 1 1 := by
  have hw : ComputableInDegree (fun p : ChunkInput × ChunkCursor => p.1.width)
      (encProd eChunkInput eChunkCursor) encUnary 1 1 := by degree
  have hc : ComputableInDegree (fun p : ChunkInput × ChunkCursor => p.1.cap)
      (encProd eChunkInput eChunkCursor) encUnary 1 1 := by degree
  have hcur : ComputableInDegree (fun p : ChunkInput × ChunkCursor => p.2)
      (encProd eChunkInput eChunkCursor) eChunkCursor 1 1 := by degree
  have hb : ComputableInDegree (fun p : ChunkInput × ChunkCursor => p.2.rest)
      (encProd eChunkInput eChunkCursor) encBits 1 1 := by degree
  have hj : ComputableInDegree (fun p : ChunkInput × ChunkCursor => p.2.jobs)
      (encProd eChunkInput eChunkCursor) (encList encBits) 1 1 := by degree
  have hsize : ComputableInDegree List.length encBits encUnary 1 1 :=
    ComputableInOWithOutput.lengthUnary.computableInDegree .self .self le_rfl
  have hhead := (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp hb
  have hrest := (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).comp hb
  have hheader := ComputableInDegree.bitsTake.comp (hrest.prod hw)
  have hdata := ComputableInDegree.bitsDrop.comp (hrest.prod hw)
  have hlen := ComputableInDegree.binaryMinUnary.comp
    ((ComputableInDegree.unary_succ.comp hc).prod (ComputableInDegree.binaryValue.comp hheader))
  have hcut := ComputableInDegree.bitsTake.comp (hdata.prod hlen)
  have htail := ComputableInDegree.bitsDrop.comp (hdata.prod hlen)
  have hkept := (ComputableInDegree.snoc encBits).comp (hj.prod hcut)
  have hwide := ComputableInDegree.natLe_le (ComputableInDegree.unaryToNat.comp hw)
    (ComputableInDegree.unaryToNat.comp (hsize.comp hrest)) (d := 1) (e := 0) (by decide) le_rfl
  have hshort := ComputableInDegree.natLe_le (ComputableInDegree.unaryToNat.comp hlen)
    (ComputableInDegree.unaryToNat.comp hc) (d := 1) (e := 0) (by decide) le_rfl
  have hfit := ComputableInDegree.natLe_le (ComputableInDegree.unaryToNat.comp hlen)
    (ComputableInDegree.unaryToNat.comp (hsize.comp hdata)) (d := 1) (e := 0) (by decide) le_rfl
  have hfits := ComputableInDegree.boolAnd_le hwide
    (ComputableInDegree.boolAnd_le hshort hfit (d := 1) (e := 0) (by decide) le_rfl)
    (d := 1) (e := 0) (by decide) le_rfl
  have hsome : ComputableInDegree some eChunkCursor (encSilentOption eChunkCursor) 1 1 :=
    ComputableInDegree.optionSome
  have hcandidate : ComputableInDegree (fun p : ChunkInput × ChunkCursor =>
      let len := min (p.1.cap + 1) (BitString.binaryValue (p.2.rest.tail.take p.1.width))
      let data := p.2.rest.tail.drop p.1.width
      (⟨data.drop len, p.2.jobs ++ [data.take len]⟩ : ChunkCursor))
      (encProd eChunkInput eChunkCursor) eChunkCursor 1 1 :=
    ((htail.prod hkept).of_enc_eq fun _ => rfl).mono
  have hp := ComputableInDegree.ite_le hfits (hsome.comp hcandidate)
    (ComputableInDegree.const (encMid := encSilentOption eChunkCursor) none)
    (d := 1) (e := 1) (by decide) (by decide)
  refine (ComputableInDegree.ite_le hhead hp (hsome.comp hcur) (by decide) (by decide)).of_enc_eq
    fun p => ?_
  simp only [cursorNext, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/- A step never lengthens the encoded cursor: a record moves its start bit, header and
payload out of the unread bits, and adds only the framed payload to the jobs. -/
private theorem length_bind_cursorNext_le (w cap : ℕ) (o : Option ChunkCursor) :
    (encSilentOption eChunkCursor (o.bind (cursorNext w cap))).length ≤
      (encSilentOption eChunkCursor o).length := by
  rcases o with _ | ⟨(_ | ⟨_ | _, rest⟩), jobs⟩
  · rfl
  · rfl
  · rfl
  · rw [Option.bind_some, cursorNext_true]
    dsimp only
    split_ifs with hfit
    · simp only [encSilentOption_some, List.length_cons, eChunkCursor_apply, length_encProd,
        encBits_apply, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, length_delimit, List.length_drop, List.length_take]
      have hlen := hfit.2.2
      rw [List.length_drop] at hlen
      omega
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]

private theorem length_foldl_cursorNext_le (w cap : ℕ) (l : List Bool) (o : Option ChunkCursor) :
    (encSilentOption eChunkCursor (l.foldl (fun o _ => o.bind (cursorNext w cap)) o)).length ≤
      (encSilentOption eChunkCursor o).length := by
  induction l generalizing o with
  | nil => exact le_rfl
  | cons _ l ih => exact (ih _).trans (length_bind_cursorNext_le w cap o)

private theorem parserFinish_degree :
    ComputableInDegree parserFinish (encSilentOption eChunkCursor) eDecodedChunk 1 1 := by
  have hb : ComputableInDegree (fun q : Option ChunkCursor × ChunkCursor => q.2.rest)
      (encProd (encSilentOption eChunkCursor) eChunkCursor) encBits 1 1 := by degree
  have hj : ComputableInDegree (fun q : Option ChunkCursor × ChunkCursor => q.2.jobs)
      (encProd (encSilentOption eChunkCursor) eChunkCursor) (encList encBits) 1 1 := by degree
  have hbody := ComputableInDegree.ite_le
    (ComputableInDegree.bitsAll_le (!·) hb (d := 1) (e := 0) (by decide) le_rfl)
    ((ComputableInDegree.optionSome (enc := eDecodedChunk)).comp hj)
    (ComputableInDegree.const (encMid := eDecodedChunk) none)
    (d := 1) (e := 1) (by decide) (by decide)
  refine (ComputableInDegree.optionElim_le ComputableInDegree.id'
    (ComputableInDegree.const (encMid := eDecodedChunk) none)
    (body := fun _ c => if c.rest.all (!·) then some c.jobs else none) hbody
    (d := 1) (e := 1) (by decide) (by decide)).of_enc_eq fun o => ?_
  cases o <;> rfl

/-- A fixed multitape machine computes `readChunk` in quadratic time, with encoded output of
linear size. -/
theorem readChunk_degree :
    ComputableInDegree (fun a : ChunkInput => readChunk a.width a.cap a.fuel a.bits)
      eChunkInput eDecodedChunk 2 1 := by
  have hlist : ComputableInDegree (fun a : ChunkInput => List.replicate a.fuel true) eChunkInput
      encBits 1 1 :=
    (ComputableInDegree.of_eq (f := fun n => List.replicate n true) (encIn := encUnary)
      (encMid := encBits) fun _ => rfl).comp
      (by degree : ComputableInDegree ChunkInput.fuel eChunkInput encUnary 1 1)
  have hinit : ComputableInDegree (fun a : ChunkInput => some (⟨a.bits, []⟩ : ChunkCursor))
      eChunkInput (encSilentOption eChunkCursor) 1 1 := by degree
  have hstep : ComputableInDegree
      (fun p : (ChunkInput × Option ChunkCursor) × Bool =>
        p.1.2.bind (cursorNext p.1.1.width p.1.1.cap))
      (encProd (encProd eChunkInput (encSilentOption eChunkCursor)) encBool)
      (encSilentOption eChunkCursor) 1 1 := by
    have hv : ComputableInDegree (fun p : (ChunkInput × Option ChunkCursor) × Bool => p.1.2)
        (encProd (encProd eChunkInput (encSilentOption eChunkCursor)) encBool)
        (encSilentOption eChunkCursor) 1 1 := by degree
    have harg : ComputableInDegree
        (fun q : ((ChunkInput × Option ChunkCursor) × Bool) × ChunkCursor => (q.1.1.1, q.2))
        (encProd (encProd (encProd eChunkInput (encSilentOption eChunkCursor)) encBool)
          eChunkCursor) (encProd eChunkInput eChunkCursor) 1 1 := by degree
    refine (ComputableInDegree.optionElim_le hv
      (ComputableInDegree.const (encMid := encSilentOption eChunkCursor) none)
      (body := fun (p : (ChunkInput × Option ChunkCursor) × Bool) c =>
        cursorNext p.1.1.width p.1.1.cap c)
      (cursorNext_degree.comp harg) (d := 1) (e := 1) (by decide) (by decide)).of_enc_eq
      fun p => ?_
    cases p.1.2 <;> rfl
  have hB : DegreeBounded (fun a => (eChunkInput a).length)
      (fun a => (encSilentOption eChunkCursor (some ⟨a.bits, []⟩)).length) 1 :=
    ⟨2, fun a => by
      simp only [encSilentOption_some, List.length_cons, eChunkCursor_apply, length_encProd,
        encBits_apply, encList_nil, List.length_nil, eChunkInput_apply, pow_one]
      omega⟩
  have hfold := ComputableInDegree.foldlWith
    (step := fun a o _ => o.bind (cursorNext a.width a.cap)) ComputableInDegree.id' hlist hinit
    hstep hB fun a i _ => length_foldl_cursorNext_le _ _ _ _
  refine ((parserFinish_degree.comp hfold).mono (by decide) (by decide)).of_enc_eq fun a => ?_
  rw [Function.comp_apply, parserFinish_foldl]
  simp

end Cslib.WordRAM.RegisterTrace.Jobs
