/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.StepMachineCompiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Transition lookup for a transcript control pass

The control pass has the current state, a bounded observation from the physical input
cursor, and the guessed work-symbol vector. Its transition request contains only the
description and these local values. In particular it contains neither the input word
nor the work-tape contents accumulated during the run.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open ComputableInOWithOutput

/-- A request contains the framed description followed by the transition key. -/
public abbrev eLookupRequest : Desc × Key ↪ List Bool := encProd eDesc eKey

private theorem lookupRequest_inO :
    ComputableInOWithOutput lookupAction eLookupRequest (encOption eAct)
      (fun r => ((eLookupRequest r).length + 1) ^ 3) (fun r => (eLookupRequest r).length) :=
  lookupAction_inO (ComputableInDegree.fst eDesc eKey).inO_one
    (ComputableInDegree.snd eDesc eKey).inO_one

/-- If the active state and guessed reads fit the description, the packed request length is
bounded by the description alone. The guess count is limited to the declared tape count. -/
public theorem length_lookupRequest_le (d : Desc) (q : ℕ) (inp : Option ℕ)
    (work : List (Option ℕ))
    (hq : q ≤ descLen d) (hi : inp.getD 0 ≤ descLen d + 1)
    (hn : work.length ≤ d.tapes) (hw : ∀ o ∈ work, o.getD 0 ≤ descLen d + 1) :
    (eLookupRequest (d, ⟨q, inp, work⟩)).length + 1 ≤ 8 * (descLen d + 1) ^ 2 := by
  have := length_eSym_le hi
  have := (length_cells_le hw).trans (Nat.mul_le_mul_right _ (hn.trans (tapes_le d)))
  simp only [eLookupRequest, length_encProd, eKey_apply, encUnary_apply,
    List.length_replicate, descLen] at *
  nlinarith

private def bitSymbolWord : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, present => (some present, if present then [true] else [])
    | some present, value => (some present, if present && value then [true] else [])
  final _ := []
  length_step_le := by
    rintro (_ | present) value
    · cases value <;> decide
    · cases present <;> cases value <;> decide
  length_final_le _ := by decide

private theorem bitSymbolWord_run (a : Option Bool) :
    bitSymbolWord.run none (peekWord a) = eSym (a.map eBit) := by
  rcases a with _ | (_ | _) <;> rfl

/-- Read the input bit at the current cursor and prepare its unary optional-symbol code.
Tape one holds a two-cell observation buffer. Tapes zero and two start blank, and tape
zero receives the key field. -/
public noncomputable def sampleLookupBit :=
  (peekInput.extendTapes (tapeEmb (1 : Fin 3))).seq
    (bitSymbolWord.projectWorkWord true (Function.Embedding.refl (Fin 3)))

/-- Preparing the bit field takes constant time, including on both blank input endmarkers.
The input cursor does not move. -/
public theorem sampleLookupBit_run (x : List Bool) (p : Fin (x.length + 2))
    (saved : List Bool) (hs : saved.length = 2) :
    let symbol := Turing.MultiTapeTM.inputSymbolAt x p
    TransformsWordsAt sampleLookupBit x p.val p.val ![[], saved, []]
      ![eSym (symbol.map eBit), peekWord symbol, []] [] 26 30 := by
  intro symbol
  let mid : Fin 3 → List Bool := ![[], peekWord symbol, []]
  have hpeek : TransformsWordsAt peekInput x p.val p.val (fun _ => saved)
      (fun _ => peekWord symbol) [] 2 2 := by
    refine transformsTapesAt_peekInput.wordsAt (fun _ _ => hs.ge) fun q q' _ _ hq ⟨hp, hw, ho⟩ => ?_
    obtain rfl : q = p := Fin.ext hq
    obtain rfl := hp
    exact ⟨rfl, funext fun i => by
      simpa [Fin.fin_one_eq_zero i, symbol, List.drop_eq_nil_of_le hs.le] using hw, ho⟩
  have hpeek' : TransformsWordsAt (peekInput.extendTapes (tapeEmb (1 : Fin 3))) x
      p.val p.val ![[], saved, []] mid [] 2 4 :=
    hpeek.extendTapes (tapeEmb 1) (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ => rfl)
      (fun i hi => by fin_cases i <;> first | rfl | exact (hi ⟨0, rfl⟩).elim)
  have hproject := bitSymbolWord.transformsWordsAt_projectWorkWord true
    (Function.Embedding.refl (Fin 3)) x p.val mid rfl rfl
  simp only [Function.Embedding.refl_apply, mid, Matrix.cons_val_one, Matrix.cons_val_zero,
    show bitSymbolWord.q₀ = none from rfl, bitSymbolWord_run] at hproject
  have hmid : Function.update ![[], peekWord symbol, []] 0 (eSym (symbol.map eBit)) =
      ![eSym (symbol.map eBit), peekWord symbol, []] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hmid] at hproject
  have := length_eSym_le (getD_map_eBit_le symbol)
  have hlen : (peekWord symbol).length = 2 := rfl
  exact (hpeek'.seq hproject).mono (by omega) (by omega)

private def requestTapes (i : Fin 4) : Fin 3 ↪ Fin 6 :=
  threeTapes (Fin.castAdd 2 i) 4 5
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (by decide)

private noncomputable abbrev appendRequestFrame (i : Fin 4) :=
  appendWorkField true (requestTapes i)

/-- Construct the lookup word from six work registers. The first four hold the
encoded description, state, input symbol, and read vector. The last two are blank.
The first three fields are framed, and the encoded read vector ends the word. -/
public noncomputable def prepareLookupRequest :=
  (appendRequestFrame 0).seq ((appendRequestFrame 1).seq
    ((appendRequestFrame 2).seq (appendWorkField false (requestTapes 3))))

/-- Separate local fields of a lookup request, a blank marker tape, and the packed prefix. -/
@[expose] public def requestWords (r : Desc × Key) (packed : List Bool) : Fin 6 → List Bool :=
  ![eDesc r.1, encUnary r.2.state, eSym r.2.input, encList eSym r.2.work, [], packed]

private theorem requestWords_update (r : Desc × Key) (v w : List Bool) :
    Function.update (requestWords r v) 5 w = requestWords r w :=
  funext fun i => by fin_cases i <;> simp [requestWords]

private theorem appendRequestField_run (framed : Bool) (r : Desc × Key) (x v : List Bool)
    (p : ℕ) (i : Fin 4) :
    let w := requestWords r [] (Fin.castAdd 2 i)
    let field := if framed then delimit w else w
    TransformsWordsAt (appendWorkField framed (requestTapes i)) x p p (requestWords r v)
      (requestWords r (v ++ field)) []
      (6 * w.length + 2 * v.length + 16) (6 * w.length + 3 * v.length + 27) := by
  dsimp only
  have he : requestWords r v (requestTapes i 0) = requestWords r [] (Fin.castAdd 2 i) := by
    fin_cases i <;> rfl
  have h := appendWorkField_run framed (requestTapes i) x p (requestWords r v) rfl
  dsimp only at h
  rw [he, show requestTapes i 2 = 5 from rfl, show requestWords r v 5 = v from rfl,
    requestWords_update] at h
  cases framed
  · exact h.mono (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · exact h.mono (by simp only [↓reduceIte]; enc_len) (by simp only [↓reduceIte]; enc_len)

/-- Preparing the request reads only these local fields. The input cursor stays in place
and the packed word is the existing lookup encoding. -/
public theorem prepareLookupRequest_run (r : Desc × Key) (x : List Bool) (p : ℕ) :
    let packed := eLookupRequest r
    TransformsWordsAt prepareLookupRequest x p p (requestWords r []) (requestWords r packed) []
      (100 * (packed.length + 1)) (100 * (packed.length + 1)) := by
  let v₀ := [] ++ delimit (eDesc r.1)
  let v₁ := v₀ ++ delimit (encUnary r.2.state)
  let v₂ := v₁ ++ delimit (eSym r.2.input)
  have hp : v₂ ++ encList eSym r.2.work = eLookupRequest r := by
    simp only [v₂, v₁, v₀, List.nil_append, List.append_assoc]
    rfl
  have h := (appendRequestField_run true r x [] p 0).seq
    ((appendRequestField_run true r x v₀ p 1).seq
      ((appendRequestField_run true r x v₁ p 2).seq
        (appendRequestField_run false r x v₂ p 3)))
  simp only [↓reduceIte, Bool.false_eq_true, show requestWords r [] (Fin.castAdd 2 0) = eDesc r.1
    from rfl, show requestWords r [] (Fin.castAdd 2 1) = encUnary r.2.state from rfl,
    show requestWords r [] (Fin.castAdd 2 2) = eSym r.2.input from rfl,
    show requestWords r [] (Fin.castAdd 2 3) = encList eSym r.2.work from rfl] at h
  rw [hp] at h
  have hlen := congrArg List.length hp
  refine h.mono ?_ ?_ <;> enc_len [v₂, v₁, v₀, -length_encProd] at hlen ⊢

/-- A fixed native lookup works on embedded work registers. The input cursor, work-head
positions and unselected tapes stay where they started. Only the response register changes.
When the read vector is bounded by the description, so are the time and space of the lookup,
regardless of the input word's length or the already accumulated transcript. -/
public theorem exists_lookupAction :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch
            (eLookupRequest (d, ⟨q, inp.map (min (descLen d + 1)), work⟩)) i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (C * (size ^ 3 + size + 1) + 6) ((3 * C + 2) * size + 3 * scratch + 18 + K) := by
  obtain ⟨b, ⟨k, _, _, tm, htm⟩, hsize⟩ := Internal.NormalForm.inO lookupRequest_inO
  refine ⟨k, fun {K} e => ⟨_, inferInstance, ((tm.onWords true).freezeInput).extendTapes e, b, ?_⟩⟩
  intro d q inp work x c hq hn hw hwords hhead
  let r : Desc × Key := (d, ⟨q, inp.map (min (descLen d + 1)), work⟩)
  have heq : encOption eAct (lookupAction r) = encOption eAct (lookupAction (d, ⟨q, inp, work⟩)) :=
    congrArg (encOption eAct) (lookupAction_clip d q inp work)
  have hrun := (htm r).runsBetween_onWords true e c hwords hhead
  rw [heq] at hrun
  have hclip : (inp.map (min (descLen d + 1))).getD 0 ≤ descLen d + 1 := by
    cases inp with
    | none => exact Nat.zero_le _
    | some _ => exact Nat.min_le_left _ _
  have hrequest := length_lookupRequest_le d q _ work hq hclip hn hw
  have hresp : (encOption eAct (lookupAction (d, ⟨q, inp, work⟩))).length ≤
      b * ((eLookupRequest r).length + 1) := heq ▸ hsize r
  have hp := Nat.pow_le_pow_left hrequest 3
  have hsub := Nat.sub_le K (k + 3)
  refine hrun.mono ?_ ?_ <;> nlinarith

/-- Assemble the encoded local fields, then look up the transition using only their work
registers. Both stages preserve the input cursor, all work-head positions, and external output.
The final report charges time and visited cells only in terms of the description and ambient tape
count. The designated packing tape is shared with the lookup subroutine. -/
public theorem exists_lookupFromFields :
    ∃ scratch, ∀ {K : ℕ} (fields : Fin 6 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K),
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → inp.getD 0 ≤ descLen d + 1 → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (fields i) = tapeOfList (requestWords (d, ⟨q, inp, work⟩) [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let packed := eLookupRequest (d, ⟨q, inp, work⟩)
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update (Function.update c.workTapes (fields 5)
                (tapeOfList packed)) (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (100 * size + C * (size ^ 3 + size + 1) + 6)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 18 + 2 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupAction
  refine ⟨s, fun {K} fields registers hsrc => ?_⟩
  obtain ⟨_, _, lookup, C, hlookup⟩ := hs registers
  refine ⟨_, inferInstance, (prepareLookupRequest.extendTapes fields).seq lookup, C, ?_⟩
  intro d q inp work x c hq hi hn hw hfields hheads hblank hregs
  let r : Desc × Key := (d, ⟨q, inp, work⟩)
  let mid := { c with
    workTapes := Function.update c.workTapes (fields 5) (tapeOfList (eLookupRequest r)) }
  have hp := prepareLookupRequest_run r x c.inputPos.val
  dsimp only at hp
  rw [← requestWords_update r [] (eLookupRequest r)] at hp
  have hprep := TransformsWordsAt.runsBetween_update fields c hp hfields hheads
  have hclip : inp.map (min (descLen d + 1)) = inp := by
    cases inp with
    | none => rfl
    | some _ => exact congrArg some (min_eq_right hi)
  have hrun := hlookup d q inp work mid hq hn hw (by
    simpa only [hclip] using onWordsRegisters_update_source registers
      c.workTapes (fields 5) (eLookupRequest r) hsrc hblank)
    hregs
  have := length_lookupRequest_le d q inp work hq hi hn hw
  refine (hprep.seq hrun).mono ?_ ?_ <;> dsimp only [r] <;> omega

/-- Sampled input, packed key and lookup response on their assigned tapes. -/
@[expose] public def lookupResultTapes {K : ℕ} (sample : Fin 3 ↪ Fin K) (packed response : Fin K)
    (tapes : Fin K → ℤ → Option Bool) (symbol : Option Bool) (request : Desc × Key) :
    Fin K → ℤ → Option Bool :=
  let sampled := Function.update (Function.update tapes (sample 0)
    (tapeOfList (eSym request.2.input))) (sample 1) (tapeOfList (peekWord symbol))
  let withKey := Function.update sampled packed (tapeOfList (eLookupRequest request))
  Function.update withKey response (tapeOfList (encOption eAct (lookupAction request)))

/-- Sample the actual input head into the key register, then run lookup with the supplied
state and work reads. The sample and request use the same input-symbol field, and the
input cursor remains in place. -/
public theorem exists_lookupAtCursor :
    ∃ scratch, ∀ {K : ℕ} (sample : Fin 3 ↪ Fin K) (fields : Fin 6 ↪ Fin K)
      (registers : Fin (scratch + 3) ↪ Fin K),
      sample 0 = fields 2 →
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      (∀ i ≠ 2, fields i ∉ Set.range sample) →
      (∀ i, registers i ∉ Set.range sample) →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (work : List (Option ℕ)) (saved : List Bool)
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) → saved.length = 2 →
          let symbol := inputSymbolAt x c.inputPos
          let r : Desc × Key := (d, ⟨q, symbol.map eBit, work⟩)
          (∀ i ≠ 2, c.workTapes (fields i) = tapeOfList (requestWords r [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (sample i) = tapeOfList (![[], saved, []] i)) →
          (∀ i, c.workTapePos (sample i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let tapes := lookupResultTapes sample (fields 5)
            (registers ((Fin.last scratch).castAdd 2)) c.workTapes symbol r
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c { c with workTapes := tapes }
            (100 * size + C * (size ^ 3 + size + 1) + 32)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 48 + 3 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupFromFields
  refine ⟨s, fun {K} sample fields registers hsource hpacked hdisj hscratch => ?_⟩
  obtain ⟨_, _, lookup, C, hlookup⟩ := hs fields registers hpacked
  refine ⟨_, inferInstance, (sampleLookupBit.extendTapes sample).seq lookup, C, ?_⟩
  intro d q work saved x c hq hn hw hsaved symbol r hfields hheads hsample hsampleHeads hblank
    hregs tapes size
  let mid := { c with workTapes := Function.update (Function.update c.workTapes (sample 0)
    (tapeOfList (eSym r.2.input))) (sample 1) (tapeOfList (peekWord symbol)) }
  have hf (i : Fin K) (hi : i ∉ Set.range sample) : mid.workTapes i = c.workTapes i := by
    simp only [mid, Function.update_of_ne (fun h => hi ⟨1, h.symm⟩),
      Function.update_of_ne (fun h => hi ⟨0, h.symm⟩)]
  have hmid (i : Fin 3) : mid.workTapes (sample i) =
      tapeOfList (![eSym r.2.input, peekWord symbol, []] i) := by
    fin_cases i <;> simp [mid, hsample, sample.injective.eq_iff]
  obtain ⟨pos, hpos, hr⟩ := (sampleLookupBit_run x c.inputPos saved hsaved).runsBetween_extendTapes
    sample c rfl hsample hsampleHeads hmid hf
  obtain rfl : pos = c.inputPos := Fin.ext hpos
  rw [List.append_nil] at hr
  have hwords (i : Fin 6) : mid.workTapes (fields i) = tapeOfList (requestWords r [] i) := by
    by_cases hi : i = 2
    · exact hi ▸ hsource ▸ hmid 0
    · exact (hf _ (hdisj i hi)).trans (hfields i hi)
  have hl := hlookup d q (symbol.map eBit) work mid hq
    ((getD_map_eBit_le symbol).trans (Nat.le_add_left 1 (descLen d))) hn hw hwords hheads
    (fun i => (hf _ (hscratch i)).trans (hblank i)) hregs
  refine (hr.seq hl).mono ?_ ?_ <;> dsimp only [size] <;> omega

private theorem responseField_polyTime {α : Type} {enc : α ↪ List Bool} {field : Act → α}
    (fallback : α) (hfield : ComputableInPolyTime field eAct enc) :
    ComputableInPolyTime (fun action : Option Act => action.elim fallback field)
      (encOption eAct) enc := by
  polytime

/-- Read the next-state register from the lookup response. A blank register represents a
terminal state and a present state, including state zero, uses the optional unary code. -/
public theorem responseState_polyTime :
    ComputableInPolyTime (fun action : Option Act => action.elim none Act.state)
      (encOption eAct) eSym :=
  responseField_polyTime none eAct_state_deg.computableInPolyTime

/-- The encoded two-symbol prefix followed by the buffered action. The prefix uses list
framing and the second field keeps the lookup's optional-action code. -/
public abbrev eResponsePrefix : (List ℕ × Option Act) ↪ List Bool :=
  encProd (encList encUnary) (encOption eAct)

/-- Update the first two output symbols from the optional emission in the lookup response.
Two symbols suffice for the simulator's singleton-output test. -/
public theorem responseOutputPrefix_polyTime :
    ComputableInPolyTime (fun r : List ℕ × Option Act =>
      (r.1 ++ (r.2.elim none Act.output).toList).take 2)
      eResponsePrefix (encList encUnary) := by
  have _ := responseField_polyTime none eAct_output_deg.computableInPolyTime
  exact (keepTwo_inO.computableInPolyTime .self .self).comp'
    (g := fun r : List ℕ × Option Act => (r.1, r.2.elim none Act.output)) (by polytime)

/-- Read the input direction from the buffered lookup response and move the physical input
head. In the absence of an action the input head stays parked. The move projection uses
only the response word and leaves the other work registers in place. -/
public theorem exists_moveForResponse :
    ∃ (scratch factor degree : ℕ), ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
        ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act),
          let word := encOption eAct response
          let direction := response.elim 0 Act.inputTape
          let directionTape := registers ((Fin.last scratch).castAdd 2)
          let cost := factor * (word.length + 1) ^ degree
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch word i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with
              inputPos := moveInputPos c.inputPos direction
              workTapes := Function.update c.workTapes directionTape
                (tapeOfList (encSign direction)) }
            (cost + 8) (cost + 2 * word.length + 3 * scratch + 22 + 2 * K) := by
  obtain ⟨s, C, D, hexists⟩ :=
    (responseField_polyTime 0 eAct_inputTape_deg.computableInPolyTime).exists_runsBetween_onWords
      true
  refine ⟨s, C, D, fun {K} registers => ?_⟩
  obtain ⟨_, _, project, hproject⟩ := hexists registers
  let e := tapeEmb (registers ((Fin.last s).castAdd 2))
  refine ⟨_, inferInstance, project.seq (MultiTapeTM.moveInput.extendTapes e), ?_⟩
  intro x c response word direction directionTape cost hwords hheads
  let mid := { c with
    workTapes := Function.update c.workTapes directionTape (tapeOfList (encSign direction)) }
  let final := { mid with inputPos := moveInputPos c.inputPos direction }
  have hsym : (viewCfg e mid).workTapeSymbols 0 = (encSign direction).head? := by
    simp [viewCfg, e, mid, directionTape, Cfg.workTapeSymbols, hheads _, tapeOfList_zero]
  have hm := runFrom_moveInput (viewCfg e mid)
  rw [hsym, moveOfCell_encSign] at hm
  have hr := (RunsBetween.of_runFrom
    (show _ = (viewCfg e final).withState none from hm)).extendTapes e
  rw [show embed e (viewCfg e final) mid.workTapes mid.workTapePos = final from
    embed_viewCfg e final] at hr
  have hlen : (encSign direction).length ≤ 1 := by cases direction <;> decide
  refine ((hproject c response hwords hheads).seq hr).mono ?_ ?_ <;>
    dsimp only [cost, word, direction] at * <;> omega

open Cslib in
/-- Project the next state and move the native input cursor using the same buffered response.
The computation leaves the work tapes alone except for the two projection results. -/
public theorem exists_advanceResponse :
    ∃ (stateScratch moveScratch : ℕ),
      ∀ {K : ℕ} (stateRegs : Fin (stateScratch + 3) ↪ Fin K)
        (moveRegs : Fin (moveScratch + 3) ↪ Fin K),
        stateRegs ((Fin.last stateScratch).castAdd 2) ∉ Set.range moveRegs →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
          (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
          ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act) (size : ℕ),
            let word := encOption eAct response
            let next := eSym (response.elim none Act.state)
            let direction := response.elim 0 Act.inputTape
            let stateTape := stateRegs ((Fin.last stateScratch).castAdd 2)
            let moveTape := moveRegs ((Fin.last moveScratch).castAdd 2)
            word.length ≤ size → next.length ≤ size →
            (∀ i, c.workTapes (stateRegs i) =
              tapeOfList (onWordsRegisters stateScratch word i)) →
            (∀ i, c.workTapePos (stateRegs i) = 0) →
            (∀ i, c.workTapes (moveRegs i) =
              tapeOfList (onWordsRegisters moveScratch word i)) →
            (∀ i, c.workTapePos (moveRegs i) = 0) →
            RunsBetween tm c
              { c with
                inputPos := moveInputPos c.inputPos direction
                workTapes := Function.update (Function.update c.workTapes stateTape
                  (tapeOfList next)) moveTape (tapeOfList (encSign direction)) }
              (time size) (space size) := by
  obtain ⟨s, C, D, hexState⟩ := responseState_polyTime.exists_runsBetween_onWords true
  obtain ⟨m, M, N, hexMove⟩ := exists_moveForResponse
  refine ⟨s, m, fun {K} stateRegs moveRegs hframe => ?_⟩
  obtain ⟨_, _, project, hproject⟩ := hexState stateRegs
  obtain ⟨_, _, move, hmove⟩ := hexMove moveRegs
  let stateCost (n : ℕ) := C * (n + 1) ^ D
  let moveCost (n : ℕ) := M * (n + 1) ^ N
  let time (n : ℕ) := stateCost n + moveCost n + n + 14
  let space (n : ℕ) := stateCost n + moveCost n + 6 * n + 3 * s + 3 * m + 40 + 3 * K
  refine ⟨_, inferInstance, project.seq move, time, space, by fun_prop, by fun_prop, ?_⟩
  intro x c response size word next direction stateTape moveTape hword hnext hstate hstateHead
    hmoves hmoveHead
  let mid := { c with workTapes := Function.update c.workTapes stateTape (tapeOfList next) }
  have hmid (i) : mid.workTapes (moveRegs i) = tapeOfList (onWordsRegisters m word i) :=
    (Function.update_of_ne (fun h => hframe ⟨i, h⟩) _ _).trans (hmoves i)
  have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hword 1) D)
  have := Nat.mul_le_mul_left M (Nat.pow_le_pow_left (Nat.add_le_add_right hword 1) N)
  refine ((hproject c response hstate hstateHead).seq (hmove mid response hmid hmoveHead)).mono
    ?_ ?_ <;> dsimp only [time, space, stateCost, moveCost, word, next] at * <;> omega

private def responsePrefixPacking (i : Bool) : Fin 3 ↪ Fin 4 :=
  if i then ⟨![0, 2, 3], by decide⟩ else ⟨![1, 2, 3], by decide⟩

private noncomputable def prepareResponsePrefix :=
  (appendWorkField true (responsePrefixPacking true)).seq
    (appendWorkField false (responsePrefixPacking false))

/-- The prefix and response fields, packing marker and destination of the output request. -/
@[expose] public def responsePrefixWords (prior : List ℕ) (response : Option Act)
    (packed : List Bool) : Fin 4 → List Bool :=
  ![encList encUnary prior, encOption eAct response, [], packed]

private theorem prepareResponsePrefix_run (prior : List ℕ) (response : Option Act)
    (x : List Bool) (p : ℕ) :
    let packed := eResponsePrefix (prior, response)
    TransformsWordsAt prepareResponsePrefix x p p (responsePrefixWords prior response [])
      (Function.update (responsePrefixWords prior response []) 3 packed) []
      (12 * (packed.length + 1) + 32) (8 * (packed.length + 1) + 46) := by
  intro packed
  let words := responsePrefixWords prior response
  have heq : packed = delimit (encList encUnary prior) ++ encOption eAct response := rfl
  have hu (w : List Bool) : Function.update (words []) 3 w = words w :=
    funext fun j => by fin_cases j <;> simp [words, responsePrefixWords]
  have h₁ := appendWorkField_run true (responsePrefixPacking true) x p (words []) rfl
  have h₂ := appendWorkField_run false (responsePrefixPacking false) x p
    (words (delimit (encList encUnary prior))) rfl
  simp only [↓reduceIte, Bool.false_eq_true, show responsePrefixPacking true 0 = 0 from rfl,
    show responsePrefixPacking true 2 = 3 from rfl, show responsePrefixPacking false 0 = 1 from rfl,
    show responsePrefixPacking false 2 = 3 from rfl,
    show words [] 0 = encList encUnary prior from rfl, show words [] 3 = [] from rfl,
    show words (delimit (encList encUnary prior)) 1 = encOption eAct response from rfl,
    show words (delimit (encList encUnary prior)) 3 = delimit (encList encUnary prior) from rfl,
    List.nil_append] at h₁ h₂
  rw [← hu (delimit _), Function.update_idem, ← heq] at h₂
  refine (h₁.seq h₂).mono ?_ ?_ <;> enc_len [heq]

open Cslib in
/-- Pack the previous output prefix and lookup response into the shared input register.
Append any symbol emitted by the response, retain the first two symbols, and write their encoded
list to the destination register. The input cursor, work heads and all other tapes are preserved.
The time and space bounds are polynomial in a common bound on the packed input and result. -/
public theorem exists_advanceOutputPrefix :
    ∃ scratch, ∀ {K : ℕ} (pack : Fin 4 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K),
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = pack 3 →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
        (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
        ∀ {x : List Bool} (c : Cfg K Bool Unit x) (response : Option Act)
          (prior : List ℕ) (size : ℕ),
          let packed := eResponsePrefix (prior, response)
          let result := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
          let destination := registers ((Fin.last scratch).castAdd 2)
          packed.length ≤ size → result.length ≤ size →
          (∀ i, c.workTapes (pack i) = tapeOfList (responsePrefixWords prior response [] i)) →
          (∀ i, c.workTapePos (pack i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with workTapes := Function.update (Function.update c.workTapes (pack 3)
                (tapeOfList packed)) destination (tapeOfList result) }
            (time size) (space size) := by
  obtain ⟨s, C, D, hex⟩ := responseOutputPrefix_polyTime.exists_runsBetween_onWords true
  refine ⟨s, fun {K} pack registers hsource => ?_⟩
  obtain ⟨_, _, project, hproject⟩ := hex registers
  let cost (n : ℕ) := C * (n + 1) ^ D
  let time (n : ℕ) := cost n + 13 * n + 50
  let space (n : ℕ) := cost n + 12 * n + 3 * s + 72 + 2 * K
  refine ⟨_, inferInstance, (prepareResponsePrefix.extendTapes pack).seq project, time, space,
    by fun_prop, by fun_prop, ?_⟩
  intro x c response prior size packed result destination hpacked hresult hp hh hr hheads
  let mid := { c with workTapes := Function.update c.workTapes (pack 3) (tapeOfList packed) }
  have hpack := TransformsWordsAt.runsBetween_update pack c
    (prepareResponsePrefix_run prior response x c.inputPos.val) hp hh
  have hproj := hproject mid (prior, response)
    (onWordsRegisters_update_source registers c.workTapes (pack 3) packed hsource hr) hheads
  have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hpacked 1) D)
  refine (hpack.seq hproj).mono ?_ ?_ <;>
    dsimp only [time, space, cost, packed, result] at * <;> omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
