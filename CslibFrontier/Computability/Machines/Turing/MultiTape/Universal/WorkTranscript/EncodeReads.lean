/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.GuessReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordMachines
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FinCases

/-!
# Translating guessed reads into transition-key fields

The two passes convert the scanner's paired bits into the ordinary list of framed optional
unary symbols. A trailing bit records whether every pair is canonical. A blank cell has
only one accepted tag, and an incomplete pair never passes. The native work-register
interface writes the encoded read word and exposes its final flag on a separate register.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding

private def unaryTags : Transducer Bool (Bool × Option Bool) where
  q₀ := (true, none)
  step
    | (valid, none), present => ((valid, some present), if present then [true] else [])
    | (valid, some present), bit =>
      ((valid && (present || !bit), none), if present && bit then [true, false] else [false])
  final q := [q.1 && q.2.isNone]
  length_step_le := by
    rintro ⟨valid, _ | present⟩ b
    · cases b <;> simp
    · cases present <;> cases b <;> simp
  length_final_le _ := by simp

private def expandBit (b : Bool) : List Bool := if b then [true, true] else [false]

private def delimitTags : Transducer Bool (Option Bool) where
  q₀ := none
  step prev bit := (some bit, prev.elim [] expandBit)
  final := Option.toList
  length_step_le := by
    rintro (_ | b) _
    · simp
    · cases b <;> simp [expandBit]
  length_final_le := by rintro (_ | _) <;> simp

private theorem delimitTags_run (w : List Bool) (flag : Bool) :
    delimitTags.run none (w ++ [flag]) = w.flatMap expandBit ++ [flag] := by
  have hp (w : List Bool) (b : Bool) :
      delimitTags.run (some b) (w ++ [flag]) = expandBit b ++ w.flatMap expandBit ++ [flag] := by
    induction w generalizing b with
    | nil => simp [delimitTags, Transducer.run]
    | cons a rest ih =>
      rw [List.cons_append, Transducer.run_cons]
      change expandBit b ++ delimitTags.run (some a) (rest ++ [flag]) = _
      rw [ih, List.flatMap_cons]
      simp only [List.append_assoc]
  cases w with
  | nil => rfl
  | cons a w => exact hp w a

private theorem unaryTags_nonempty (q : Bool × Option Bool) (bits : List Bool) :
    unaryTags.run q bits ≠ [] := by
  induction bits generalizing q with
  | nil => simp [unaryTags, Transducer.run]
  | cons b rest ih => simp [ih]

private theorem last_unaryTags (valid : Bool) (w : List Bool) :
    (unaryTags.run (valid, none) w).getLast? = some true ↔
      valid = true ∧ ∃ reads, w = tagCells reads := by
  induction w using List.twoStepInduction generalizing valid with
  | nil =>
    have h : ∃ reads, tagCells reads = [] := ⟨[], rfl⟩
    simp [unaryTags, Transducer.run, h]
  | singleton b =>
    have hf : (unaryTags.run (valid, none) [b]).getLast? = some false := by
      cases valid <;> cases b <;> rfl
    rw [hf]
    constructor
    · simp
    · rintro ⟨_, reads, hs⟩
      have hh := congrArg List.length hs
      simp only [List.length_singleton, length_tagCells] at hh
      omega
  | cons_cons p b rest ih _ =>
    rw [Transducer.run_cons, Transducer.run_cons]
    change ((if p then [true] else []) ++
      ((if p && b then [true, false] else [false]) ++
        unaryTags.run (valid && (p || !b), none) rest)).getLast? = _ ↔ _
    rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (unaryTags_nonempty _ _), ih]
    constructor
    · rintro ⟨hab, reads, rfl⟩
      rcases Bool.and_eq_true_iff.mp hab with ⟨hv, hp⟩
      refine ⟨hv, (if p then some b else none) :: reads, ?_⟩
      cases p <;> cases b <;> simp_all [tagCells, List.flatMap_cons, peekWord]
    · rintro ⟨hv, reads, hs⟩
      cases reads with
      | nil => simp [tagCells] at hs
      | cons a reads =>
        simp only [tagCells, List.flatMap_cons, peekWord, List.cons_append, List.nil_append,
          List.cons.injEq] at hs
        obtain ⟨rfl, rfl, hs⟩ := hs
        exact ⟨by cases a <;> simp [hv], reads, hs⟩

private def symbolTags (a : Option Bool) : List Bool :=
  List.replicate ((eSym (a.map eBit)).length) true ++ [false]

private theorem unaryTags_run_tagCells (reads : List (Option Bool)) :
    unaryTags.run (true, none) (tagCells reads) = reads.flatMap symbolTags ++ [true] := by
  induction reads with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | none => exact congrArg (false :: ·) ih
    | some a =>
      cases a
      · exact congrArg (fun w => true :: false :: w) ih
      · exact congrArg (fun w => true :: true :: false :: w) ih

/-- Convert guessed presence/value bits to the standard encoded work-symbol list, then
append the canonical-tag verdict. Inspect the last bit before using the payload. -/
public def encodeReadWord (bits : List Bool) : List Bool :=
  delimitTags.run none (unaryTags.run (true, none) bits)

/-- The final bit accepts exactly the canonical words. -/
public theorem encodeReadWord_valid_iff (bits : List Bool) :
    (encodeReadWord bits).getLast? = some true ↔ ∃ reads, bits = tagCells reads := by
  let word := unaryTags.run (true, none) bits
  have h : word ≠ [] := unaryTags_nonempty (true, none) bits
  have hw : word = word.dropLast ++ [word.getLast h] := (List.dropLast_append_getLast h).symm
  have hlast (pref : List Bool) (flag : Bool) :
      (delimitTags.run none (pref ++ [flag])).getLast? = (pref ++ [flag]).getLast? := by
    rw [delimitTags_run]
    simp
  have hv := last_unaryTags true bits
  change word.getLast? = some true ↔ _ at hv
  change (delimitTags.run none word).getLast? = some true ↔ _
  rw [show (delimitTags.run none word).getLast? = word.getLast? from hw ▸ hlast _ _]
  simpa using hv

/-- On a canonical word, the payload is exactly the encoding used in an interpreter's
key and the final bit is true. -/
public theorem encodeReadWord_tagCells (reads : List (Option Bool)) :
    encodeReadWord (tagCells reads) = encList eSym (reads.map (Option.map eBit)) ++ [true] := by
  rw [encodeReadWord, unaryTags_run_tagCells, delimitTags_run]
  congr 1
  induction reads with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_cons, encList_cons, List.flatMap_append, ih]
    congr 1
    cases a with
    | none => rfl
    | some b => cases b <;> rfl

/-- At the required width, a valid raw word encodes a vector of that many read cells. -/
public theorem encodeReadWord_valid_iff_vector {width : ℕ} {bits : List Bool}
    (hlen : bits.length = 2 * width) :
    (encodeReadWord bits).getLast? = some true ↔
      ∃ reads : Fin width → Option Bool, bits = tagCells (List.ofFn reads) := by
  refine ⟨?_, fun ⟨reads, h⟩ => (encodeReadWord_valid_iff bits).mpr ⟨List.ofFn reads, h⟩⟩
  intro hv
  obtain ⟨cells, he⟩ := (encodeReadWord_valid_iff bits).mp hv
  rw [he, length_tagCells] at hlen
  have hc : cells.length = width := by omega
  let vector : Fin width → Option Bool := cells.get ∘ Fin.cast hc.symm
  have hvector : List.ofFn vector = cells := by
    change (List.ofFn fun i => cells.get (Fin.cast hc.symm i)) = cells
    rw [← List.ofFn_congr, List.ofFn_get]
    exact hc
  exact ⟨vector, he.trans (congrArg tagCells hvector.symm)⟩

open Cslib in
/-- Restricting the raw word enumeration to valid encodings gives one occurrence per
read vector. This permutation can be mapped to endpoints before counting. -/
public theorem filter_validReadWords_perm (width : ℕ) :
    ((BitString.enumList (2 * width)).filter fun bits =>
      decide ((encodeReadWord bits).getLast? = some true)).Perm
      ((Finset.univ : Finset (Fin width → Option Bool)).toList.map
        (fun reads => tagCells (List.ofFn reads))) := by
  let tags (reads : Fin width → Option Bool) := tagCells (List.ofFn reads)
  let reads : Finset (Fin width → Option Bool) := Finset.univ
  have htags : Function.Injective tags := fun _ _ h => List.ofFn_injective (tagCells_injective h)
  apply (List.perm_ext_iff_of_nodup ((BitString.nodup_enumList _).filter _)
    ((Finset.nodup_toList reads).map htags)).mpr
  intro bits
  rw [List.mem_filter, decide_eq_true_eq, List.mem_map]
  refine ⟨?_, ?_⟩
  · intro ⟨hm, hv⟩
    obtain ⟨xs, he⟩ := (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hm)).mp hv
    exact ⟨xs, Finset.mem_toList.mpr (Finset.mem_univ _), he.symm⟩
  · rintro ⟨xs, -, rfl⟩
    exact ⟨BitString.mem_enumList.mpr (by simp [tags]),
      (encodeReadWord_valid_iff _).mpr ⟨List.ofFn xs, rfl⟩⟩

open Cslib in
/-- Counting valid guesses against any verdict on the raw word counts the corresponding
vectors of read cells exactly once. -/
public theorem countP_validReadWords (width : ℕ) (verdict : List Bool → Bool) :
    ((BitString.enumList (2 * width)).countP fun bits =>
      (decide ((encodeReadWord bits).getLast? = some true) && verdict bits)) =
      (Finset.univ.filter fun reads : Fin width → Option Bool =>
        verdict (tagCells (List.ofFn reads))).card := by
  classical
  have hcount : ((BitString.enumList (2 * width)).countP fun bits =>
      decide ((encodeReadWord bits).getLast? = some true) && verdict bits) =
      (((BitString.enumList (2 * width)).filter fun bits =>
        decide ((encodeReadWord bits).getLast? = some true)).countP verdict) := by
    rw [List.countP_filter]
    simp only [Bool.and_comm]
  rw [hcount, (filter_validReadWords_perm width).countP_eq, List.countP_map]
  simpa [Function.comp_def] using
    ((Finset.nodup_toList (Finset.univ : Finset (Fin width → Option Bool))).card_eq_countP
      (P := fun reads => verdict (tagCells (List.ofFn reads)))).symm

/-- The canonicality check and translation are a pair of finite-state scans. Their native
composition takes linear time and workspace in the guessed word. -/
public theorem encodeReadWord_computable :
    ∃ c, ComputableInTimeAndSpace encodeReadWord encBits encBits
      (fun bits => 20 * bits.length + 41) (fun bits => 10 * bits.length + c) := by
  let tm₁ := unaryTags.toTM.seq (rewindInput Bool)
  let tm₂ := delimitTags.toTM.seq (rewindInput Bool)
  refine ⟨30, 2, _, inferInstance, tm₂.comp tm₁ true, fun bits => ?_⟩
  have hlen (q : Bool × Option Bool) :
      (unaryTags.run q bits).length ≤ 2 * bits.length + 2 := by
    induction bits generalizing q with
    | nil => exact unaryTags.length_final_le q
    | cons a rest ih =>
      rw [Transducer.run_cons, List.length_append, List.length_cons]
      have hstep := unaryTags.length_step_le q a
      have hrest := ih (unaryTags.step q a).1
      omega
  have H := hlen unaryTags.q₀
  exact (((unaryTags.computesTidily bits).comp
    (delimitTags.computesTidily (unaryTags.run unaryTags.q₀ bits)) true).mono
    (by dsimp only; omega) (by dsimp only; omega)).computesInTimeAndSpace

/-- A fixed native encoder reads the guessed word from selected work registers. Its output
is the optional-unary payload followed by the canonicality bit. -/
public theorem exists_encodeReadBuffer :
    ∃ scratch factor : ℕ, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
        ∀ {x : List Bool} (c : Cfg K Bool Unit x) (bits : List Bool),
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch bits i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList (encodeReadWord bits)) }
            (2 * factor * (bits.length + 1) + 6)
            ((3 * factor + 2) * (bits.length + 1) + 3 * scratch + 18 + K) := by
  obtain ⟨C, hC⟩ := encodeReadWord_computable
  have h : ComputableInOWithOutput encodeReadWord encBits encBits List.length List.length := by
    refine .of_bounds hC (C + 61) (fun bits => ?_) (fun bits => ?_) (fun bits => ?_)
    · nlinarith
    · nlinarith
    · have hsize := hC.length_le bits
      simp only [encBits_apply] at hsize ⊢
      nlinarith
  obtain ⟨B, ⟨s, State, hState, encoder, hencoder⟩, hsize⟩ := Internal.NormalForm.inO h
  refine ⟨s, B, fun {K} registers => ⟨_, inferInstance,
    (encoder.onWords true).freezeInput.extendTapes registers, ?_⟩⟩
  intro x c bits hwords hheads
  have hr := (hencoder bits).runsBetween_onWords true registers c hwords hheads
  have hlen : (encodeReadWord bits).length ≤ B * (bits.length + 1) := hsize bits
  refine hr.mono ?_ ?_
  · change B * (bits.length + 1) + (encodeReadWord bits).length + 6 ≤ _
    rw [Nat.mul_assoc]
    omega
  · have hspace : K - (s + 3) ≤ K := Nat.sub_le _ _
    change B * (bits.length + 1) + 2 * bits.length + 2 * (encodeReadWord bits).length +
      3 * s + 18 + (K - (s + 3)) ≤ _
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

private def flagT :=
  Internal.WordMachines.lastBitT (fun b => if b = some true then [true] else [])
    (fun b => by split <;> decide)

private def payloadTapes : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩
private def flagTapes : Fin 3 ↪ Fin 4 := ⟨![1, 2, 3], by decide⟩

/-- Write the payload on tape zero and the flag on tape one, using the flagged word on
tape two and a blank scratch register on tape three. -/
public noncomputable def splitReadFlag :=
  (Internal.WordMachines.dropLastT.projectWorkWord true payloadTapes).seq
    (flagT.projectWorkWord true flagTapes)

/-- Separating the payload and flag is linear in their combined word. A blank input gives
an empty payload and a blank flag. A true flag is the one-bit word `[true]`. -/
public theorem splitReadFlag_run (x word : List Bool) (p : ℕ) :
    TransformsWordsAt splitReadFlag x p p ![[], [], word, []]
      ![word.dropLast, if word.getLast? = some true then [true] else [], word, []] []
      (9 * word.length + 29) (6 * word.length + 40) := by
  let initial : Fin 4 → List Bool := ![[], [], word, []]
  let afterPayload : Fin 4 → List Bool := ![word.dropLast, [], word, []]
  have hp := Internal.WordMachines.dropLastT.transformsWordsAt_projectWorkWord true payloadTapes
    x p initial rfl rfl
  dsimp only at hp
  change TransformsWordsAt _ _ _ _ _ (Function.update initial 0
    (Internal.WordMachines.dropLastT.run none word)) _
    (4 * word.length + (Internal.WordMachines.dropLastT.run none word).length + 14)
    (2 * word.length + 2 * (Internal.WordMachines.dropLastT.run none word).length + 19) at hp
  rw [Internal.WordMachines.dropLastT_run] at hp
  have hup : Function.update initial 0 word.dropLast = afterPayload := by
    funext j
    fin_cases j <;> rfl
  rw [hup] at hp
  have hf := flagT.transformsWordsAt_projectWorkWord true flagTapes x p afterPayload rfl rfl
  dsimp only at hf
  change TransformsWordsAt _ _ _ _ _ (Function.update afterPayload 1 (flagT.run flagT.q₀ word)) _
    (4 * word.length + (flagT.run flagT.q₀ word).length + 14)
    (2 * word.length + 2 * (flagT.run flagT.q₀ word).length + 19) at hf
  let flag := if word.getLast? = some true then [true] else []
  rw [show flagT.run flagT.q₀ word = flag from Internal.WordMachines.run_lastBitT _ _ _] at hf
  have hout : Function.update afterPayload 1 flag = ![word.dropLast, flag, word, []] := by
    funext j
    fin_cases j <;> rfl
  rw [hout] at hf
  have hlen : word.dropLast.length ≤ word.length := by simp
  have hflag : flag.length ≤ 1 := by dsimp only [flag]; split <;> decide
  exact (hp.seq hf).mono (by omega) (by omega)

/-- The buffered read translation fills three registers: the decoded key field, the
validity bit, and the original flagged encoding. -/
@[expose] public def preparedReadTapes {K : ℕ} (fields : Fin 4 ↪ Fin K)
    (tapes : Fin K → ℤ → Option Bool) (bits : List Bool) : Fin K → ℤ → Option Bool :=
  let flagged := encodeReadWord bits
  let withFlagged := Function.update tapes (fields 2) (tapeOfList flagged)
  let withPayload := Function.update withFlagged (fields 0) (tapeOfList flagged.dropLast)
  Function.update withPayload (fields 1)
    (tapeOfList (if flagged.getLast? = some true then [true] else []))

/-- Prepare the transition-key read vector and its canonicality flag from the raw guessed word.
The splitter reuses the encoder's output tape. Both the cursor and parked tape heads remain
in place during the computation. -/
public theorem exists_prepareReadFields :
    ∃ scratch factor : ℕ,
      ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K) (fields : Fin 4 ↪ Fin K),
        fields 2 = registers ((Fin.last scratch).castAdd 2) →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
          ∀ {x : List Bool} (c : Cfg K Bool Unit x) (bits : List Bool),
            (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch bits i)) →
            (∀ i, c.workTapePos (registers i) = 0) →
            (∀ i, c.workTapes (fields i) = tapeOfList []) →
            (∀ i, c.workTapePos (fields i) = 0) →
            let flagged := encodeReadWord bits
            let tapes := preparedReadTapes fields c.workTapes bits
            RunsBetween tm c { c with workTapes := tapes }
              (2 * factor * (bits.length + 1) + 9 * flagged.length + 35)
              ((3 * factor + 2) * (bits.length + 1) + 6 * flagged.length +
                3 * scratch + 58 + 2 * K) := by
  obtain ⟨s, B, hexists⟩ := exists_encodeReadBuffer
  refine ⟨s, B, fun {K} registers fields hsource => ?_⟩
  obtain ⟨Q, hQ, encoder, hencoder⟩ := hexists registers
  refine ⟨_, inferInstance, encoder.seq (splitReadFlag.extendTapes fields), ?_⟩
  intro x c bits hwords hheads hblank hfieldHeads flagged tapes
  let valid := if flagged.getLast? = some true then [true] else []
  let mid := { c with workTapes := Function.update c.workTapes (fields 2) (tapeOfList flagged) }
  have he := hencoder c bits hwords hheads
  rw [← hsource] at he
  have hmid (i : Fin 4) : mid.workTapes (fields i) = tapeOfList (![[], [], flagged, []] i) := by
    fin_cases i <;> simp [mid, hblank, fields.injective.eq_iff]
  have hout (i : Fin 4) :
      tapes (fields i) = tapeOfList (![flagged.dropLast, valid, flagged, []] i) := by
    fin_cases i <;> simp [tapes, preparedReadTapes, valid, flagged, hblank, fields.injective.eq_iff]
  have hframe (i : Fin K) (hi : i ∉ Set.range fields) : tapes i = mid.workTapes i := by
    dsimp only [tapes, preparedReadTapes]
    rw [Function.update_of_ne (fun h => hi ⟨1, h.symm⟩),
      Function.update_of_ne (fun h => hi ⟨0, h.symm⟩)]
  obtain ⟨pos, hpos, hs⟩ := (splitReadFlag_run x flagged c.inputPos.val).runsBetween_extendTapes
    fields mid rfl hmid hfieldHeads hout hframe
  obtain rfl : pos = c.inputPos := Fin.ext hpos
  rw [List.append_nil] at hs
  have hspace : K - 4 ≤ K := Nat.sub_le _ _
  exact (he.seq hs).mono (by omega) (by omega)

/-- Put one guessed word and its decoded fields in the controller's registers. -/
@[expose] public def decodedReadCfg {K : ℕ} {input : List Bool} (guess : Fin 3 ↪ Fin K)
    (fields : Fin 4 ↪ Fin K) (c : Cfg K Bool Unit input) (n : ℕ) (bits : List Bool) :
    Cfg K Bool Unit input :=
  let result := embed guess (guessReadReady c.inputPos n bits) c.workTapes c.workTapePos
  { result with workTapes := preparedReadTapes fields result.workTapes bits }

/-- The decoder updates none of the three scanner words or their parked heads. -/
public theorem decodedReadCfg_guess {K : ℕ} {input : List Bool} (guess : Fin 3 ↪ Fin K)
    (fields : Fin 4 ↪ Fin K) (c : Cfg K Bool Unit input) (n : ℕ) (bits : List Bool)
    (hsep : ∀ i, fields i ∉ Set.range guess) (j : Fin 3) :
    (decodedReadCfg guess fields c n bits).workTapes (guess j) =
      (guessReadReady c.inputPos n bits).workTapes j ∧
    (decodedReadCfg guess fields c n bits).workTapePos (guess j) = 0 := by
  have ne (i : Fin 4) : guess j ≠ fields i := fun h => hsep i ⟨j, h⟩
  simp only [decodedReadCfg, preparedReadTapes, Function.update_of_ne (ne 0),
    Function.update_of_ne (ne 1), Function.update_of_ne (ne 2), embed_workTapes_embed,
    embed_workTapePos_embed, guessReadReady, and_self]

/-- The guessed word and its decoder leave other tapes and heads in place. -/
public theorem decodedReadCfg_frame {K : ℕ} {input : List Bool} (guess : Fin 3 ↪ Fin K)
    (fields : Fin 4 ↪ Fin K) (c : Cfg K Bool Unit input) (n : ℕ) (bits : List Bool)
    (i : Fin K) (hGuess : i ∉ Set.range guess) (hFields : i ∉ Set.range fields) :
    (decodedReadCfg guess fields c n bits).workTapes i = c.workTapes i ∧
      (decodedReadCfg guess fields c n bits).workTapePos i = c.workTapePos i := by
  simp only [decodedReadCfg, preparedReadTapes,
    Function.update_of_ne (show i ≠ fields 0 from fun h => hFields ⟨0, h.symm⟩),
    Function.update_of_ne (show i ≠ fields 1 from fun h => hFields ⟨1, h.symm⟩),
    Function.update_of_ne (show i ≠ fields 2 from fun h => hFields ⟨2, h.symm⟩),
    embed, partialInv_eq_none guess hGuess, and_self]

/-- The decoded read flag is nonblank exactly on canonical encodings. -/
public theorem decodedReadCfg_flag {K : ℕ} {input : List Bool} (guess : Fin 3 ↪ Fin K)
    (fields : Fin 4 ↪ Fin K) (c : Cfg K Bool Unit input) (n : ℕ) (bits : List Bool)
    (hsep : fields 1 ∉ Set.range guess) (hhead : c.workTapePos (fields 1) = 0) :
    (decodedReadCfg guess fields c n bits).workTapeSymbols (fields 1) =
      if (encodeReadWord bits).getLast? = some true then some true else none := by
  simp only [Cfg.workTapeSymbols, decodedReadCfg, preparedReadTapes, Function.update_self,
    embed, partialInv_eq_none guess hsep, hhead, tapeOfList_zero]
  split_ifs <;> rfl

/-- A canonical guess puts the usual encoded read vector in its designated key field. -/
public theorem decodedReadCfg_payload {K : ℕ} {input : List Bool} (guess : Fin 3 ↪ Fin K)
    (fields : Fin 4 ↪ Fin K) (c : Cfg K Bool Unit input) (n : ℕ) (reads : List (Option Bool)) :
    (decodedReadCfg guess fields c n (tagCells reads)).workTapes (fields 0) =
      tapeOfList (encList eSym (reads.map (Option.map eBit))) := by
  simp only [decodedReadCfg, preparedReadTapes, Function.update_self, encodeReadWord_tagCells,
    Function.update_of_ne (fields.injective.ne (by decide : (0 : Fin 4) ≠ 1)),
    List.dropLast_append_of_ne_nil (by decide : ([true] : List Bool) ≠ []), List.dropLast_singleton,
    List.append_nil]

open Cslib MultiTapeCTM MultiTapeMachine in
/-- The complete nondeterministic read phase guesses two bits per work tape, returns all
three scanner heads to their origins, and fills the decoded read vector and validity flag.
The decoder adds no counting choices, so each raw word still contributes one occurrence. -/
public theorem exists_guessReadFields :
    ∃ scratch factor : ℕ,
      ∀ {K : ℕ} (guess : Fin 3 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K)
        (fields : Fin 4 ↪ Fin K),
        registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = guess 2 →
        fields 2 = registers ((Fin.last scratch).castAdd 2) →
        (∀ i ≠ Fin.natAdd (scratch + 1) (0 : Fin 2), registers i ∉ Set.range guess) →
        (∀ i, fields i ∉ Set.range guess) →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State), tm.Nonblocking ∧
          ∀ {x : List Bool} (c : Cfg K Bool Unit x) (width : ℕ),
            (∀ i, c.workTapes (registers i) = tapeOfList []) →
            (∀ i, c.workTapePos (registers i) = 0) →
            (∀ i, c.workTapes (fields i) = tapeOfList []) →
            (∀ i, c.workTapePos (fields i) = 0) →
            let n := 2 * width
            let budget := (2 * n + 3) + (2 * factor * (n + 1) + 9 * (20 * n + 41) + 35)
            let start := embed guess (guessReadCfg c.inputPos n (some ()) 0 [])
              c.workTapes c.workTapePos
            tm.HaltsWithin budget (start.withState (some tm.initial)) ∧
              (tm.runList budget (start.withState (some tm.initial))).Perm
                ((BitString.enumList n).map fun bits =>
                  (decodedReadCfg guess fields c n bits).withState none) := by
  obtain ⟨s, B, hexists⟩ := exists_prepareReadFields
  refine ⟨s, B, fun {K} guess registers fields hinput hresult hregs hfields => ?_⟩
  obtain ⟨Q, hQ, decoder, hdecoder⟩ := hexists registers fields hresult
  let first := guessReadWords.extendTapes guess
  have hn := guessReadWords_nonblocking
  refine ⟨_, inferInstance, first.seq (ofDeterministic decoder),
    (hn.extendTapes guess).seq (nonblocking_ofDeterministic decoder), ?_⟩
  intro x c width hblank hheads hfieldBlank hfieldHeads n budget start
  let result := fun bits => embed guess (guessReadReady c.inputPos n bits) c.workTapes c.workTapePos
  let roundCost := 2 * B * (n + 1) + 9 * (20 * n + 41) + 35
  let ready := (guessReadCfg c.inputPos n none 0 []).withState (some guessReadWords.initial)
  let before := embed guess ready c.workTapes c.workTapePos
  let after := fun bits =>
    { result bits with workTapes := preparedReadTapes fields (result bits).workTapes bits }
  have hguess := haltsWithin_runList_guessReadWords c.inputPos n
  have hfirst : MultiTapeCTM.HaltsWithin first (2 * n + 3) before :=
    HaltsWithin.embed hn guess (Config.emptyOracleEquiv.symm ready) _ _ _ hguess.1
  have hlist : (runList first (2 * n + 3) before).Perm
      ((BitString.enumList n).map fun bits => (result bits).withState none) := by
    have h := runList_embed guessReadWords guess (Config.emptyOracleEquiv.symm ready)
      c.workTapes c.workTapePos (2 * n + 3)
    change runList first _ before = _ at h
    rw [h]
    have hm := hguess.2.map (fun q => embed guess q c.workTapes c.workTapePos)
    rw [List.map_map] at hm
    exact hm
  have hdecode (bits : List Bool) (hbits : bits ∈ BitString.enumList n) :
      decoder.runFrom ((result bits).withState (some decoder.q₀)) roundCost =
        (after bits).withState none := by
    have hr (i : Fin (s + 3)) : (result bits).workTapes (registers i) =
        tapeOfList (onWordsRegisters s bits i) := by
      by_cases hi : i = Fin.natAdd (s + 1) (0 : Fin 2)
      · subst i
        rw [hinput]
        exact (embed_workTapes_embed guess (guessReadReady c.inputPos n bits) _ _ 2).trans
          (by simp [onWordsRegisters, guessReadReady, guessReadCfg])
      · simp [result, embed, partialInv_eq_none guess (hregs i hi), onWordsRegisters, hi, hblank]
    have hp (i : Fin (s + 3)) : (result bits).workTapePos (registers i) = 0 := by
      by_cases hi : i = Fin.natAdd (s + 1) (0 : Fin 2)
      · subst i
        rw [hinput]
        exact embed_workTapePos_embed guess (guessReadReady c.inputPos n bits) _ _ 2
      · simp [result, embed, partialInv_eq_none guess (hregs i hi), hheads]
    have hfb (i : Fin 4) : (result bits).workTapes (fields i) = tapeOfList [] := by
      simp [result, embed, partialInv_eq_none guess (hfields i), hfieldBlank]
    have hfh (i : Fin 4) : (result bits).workTapePos (fields i) = 0 := by
      simp [result, embed, partialInv_eq_none guess (hfields i), hfieldHeads]
    have h := hdecoder (result bits) bits hr hp hfb hfh
    obtain ⟨a, ha⟩ := encodeReadWord_computable
    have hlen : (encodeReadWord bits).length ≤ 20 * bits.length + 41 := ha.length_le bits
    have hbitsLen := BitString.length_of_mem_enumList hbits
    have hat : 2 * B * (bits.length + 1) + 9 * (encodeReadWord bits).length + 35 ≤ roundCost := by
      simp only [roundCost, hbitsLen] at hlen ⊢
      omega
    exact (h.mono hat le_rfl).1
  exact haltsWithin_runList_perm_seq_ofDeterministic decoder (Config.emptyOracleEquiv.symm before)
    (hn.extendTapes guess) hfirst hlist after hdecode

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
