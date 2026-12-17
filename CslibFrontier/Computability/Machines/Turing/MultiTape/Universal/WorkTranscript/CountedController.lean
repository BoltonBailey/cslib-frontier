/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Controller
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.EncodeReads
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-!
# The counting prefix of a transcript-controller round

The read scanner chooses the raw tagged word. Invalid guesses halt the prefix without
looking up an action. Each canonical read vector invokes the deterministic lookup and
append machine once. The result retains one endpoint occurrence per raw guess.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine

/-- The read scanner, read decoder, and lookup-and-append stages use a common read field. -/
public structure ReadLookupAppendTapes
    (K readScratch lookupScratch flagScratch rowScratch : ℕ) where
  /-- The deterministic lookup and row writer. -/
  append : LookupAppendTapes K lookupScratch flagScratch rowScratch
  /-- The unary width, virtual left marker and raw tagged word. -/
  guess : Fin 3 ↪ Fin K
  /-- The word encoder for the raw guessed bits. -/
  decoder : Fin (readScratch + 3) ↪ Fin K
  /-- The payload, validity flag, flagged word and splitting scratch. -/
  decoded : Fin 4 ↪ Fin K
  /-- The decoder reads the scanner's output. -/
  decoderSource : decoder (Fin.natAdd (readScratch + 1) (0 : Fin 2)) = guess 2
  /-- The splitter reads the decoder's output. -/
  splitterSource : decoded 2 = decoder ((Fin.last readScratch).castAdd 2)
  /-- The encoder leaves the other scanner tapes alone. -/
  decoderGuessFrame : ∀ i ≠ Fin.natAdd (readScratch + 1) (0 : Fin 2),
    decoder i ∉ Set.range guess
  /-- The raw-word encoder has no lookup or append registers. -/
  decoderAppendFrame : ∀ i, decoder i ∉ append.registers
  /-- The splitter and the scanner occupy disjoint registers. -/
  splitterGuessFrame : ∀ i, decoded i ∉ Set.range guess
  /-- The decoded payload is exactly the lookup's read field. -/
  readTarget : decoded 0 = append.key 3
  /-- Every ready word other than that payload survives the read phase. -/
  readFrame : ∀ i, append.ReadFrame i → i ∉ Set.range guess ∧ i ∉ Set.range decoded

/-- The registers preserved by both the read decoder and the guarded append. -/
@[expose] public def ReadLookupAppendTapes.Preserves {K g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (i : Fin K) : Prop :=
  i ∉ Set.range layout.guess ∧ i ∉ Set.range layout.decoded ∧ i ∉ layout.append.writes

/-- No lookup or append register aliases a scanner tape. -/
public theorem ReadLookupAppendTapes.guess_not_mem_append {K g s f r : ℕ}
    (l : ReadLookupAppendTapes K g s f r) (j : Fin 3) : l.guess j ∉ l.append.registers := by
  intro hi
  have hn : l.guess j ≠ l.append.key 3 := fun he =>
    l.splitterGuessFrame 0 ⟨j, he.trans l.readTarget.symm⟩
  exact (l.readFrame _ (l.append.readFrame_of_mem_registers hi hn)).1 ⟨j, rfl⟩

/-- Put the scanner and encoder in fresh slots and share their decoded payload with the
lookup key and the writer's read field. -/
public def ReadLookupAppendTapes.standard (g s f r : ℕ) :
    ReadLookupAppendTapes ((s + f + r + 18) + (g + 7)) g s f r :=
  let k := s + f + r + 18
  let base := LookupAppendTapes.standard s f r
  let old : Fin k ↪ Fin (k + (g + 7)) := Fin.castAddEmb (g + 7)
  let fresh : Fin (g + 7) ↪ Fin (k + (g + 7)) := Fin.natAddEmb k
  let fixed : Fin 7 ↪ Fin (k + (g + 7)) := (Fin.natAddEmb g).trans fresh
  let scanner : Fin 3 ↪ Fin (k + (g + 7)) := (⟨![3, 4, 1], by decide⟩ : Fin 3 ↪ Fin 7).trans fixed
  let encode : Fin (g + 3) ↪ Fin (k + (g + 7)) :=
    (Fin.castAddEmb (n := g + 3) 4).trans fresh
  let suffix : Fin 3 ↪ Fin (k + (g + 7)) := (⟨![5, 0, 6], by decide⟩ : Fin 3 ↪ Fin 7).trans fixed
  have separate (i : Fin k) (j : Fin (g + 7)) : old i ≠ fresh j := Fin.castAdd_ne_natAdd i j
  let fields : Fin 4 ↪ Fin (k + (g + 7)) :=
    Fin.Embedding.cons suffix (a := old (base.key 3)) fun ⟨_, hi⟩ => separate _ _ hi.symm
  { append := base.extendTapes old
    guess := scanner
    decoder := encode
    decoded := fields
    decoderSource := rfl
    splitterSource := rfl
    decoderGuessFrame := by
      rintro i hi ⟨j, hj⟩
      have hv := congrArg Fin.val (fresh.injective hj)
      have hib := i.isLt
      fin_cases j
      · change g + 3 = i.val at hv
        omega
      · change g + 4 = i.val at hv
        omega
      · exact hi (Fin.ext hv.symm)
    decoderAppendFrame := fun _ hi =>
      let ⟨j, hj⟩ := base.registers_extendTapes old hi
      separate j _ hj
    splitterGuessFrame := by
      rintro i ⟨j, hj⟩
      refine Fin.cases (fun h => separate _ _ h.symm) (fun u h => ?_) i hj
      have hh := fixed.injective h
      fin_cases j <;> fin_cases u <;> exact (by decide : _ ≠ _) hh
    readTarget := rfl
    readFrame := by
      intro i hi
      obtain ⟨i, hprotected, rfl⟩ := base.readFrame_extendTapes old hi
      refine ⟨fun ⟨j, hj⟩ => separate _ _ hj.symm, ?_⟩
      rintro ⟨j, hj⟩
      refine Fin.cases (fun h => ?_) (fun _ h => separate _ _ h.symm) j hj
      rw [← old.injective h] at hprotected
      exact LookupAppendTapes.standard_readFrame s f r hprotected }

/-- Mounting the standard lookup controller preserves its recurring layout. -/
public theorem ReadLookupAppendTapes.standard_repeatSeparate (g s f r : ℕ) :
    (ReadLookupAppendTapes.standard g s f r).append.RepeatSeparate :=
  (LookupAppendTapes.standard_repeatSeparate s f r).extendTapes (Fin.castAddEmb (g + 7))

/-- Mount the read and append stages on a larger machine, preserving their shared slots. -/
@[expose] public def ReadLookupAppendTapes.extendTapes {K K' g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (e : Fin K ↪ Fin K') :
    ReadLookupAppendTapes K' g s f r where
  append := layout.append.extendTapes e
  guess := layout.guess.trans e
  decoder := layout.decoder.trans e
  decoded := layout.decoded.trans e
  decoderSource := congrArg e layout.decoderSource
  splitterSource := congrArg e layout.splitterSource
  decoderGuessFrame := by
    rintro i hi ⟨j, hj⟩
    exact layout.decoderGuessFrame i hi ⟨j, e.injective hj⟩
  decoderAppendFrame := fun i hi => layout.decoderAppendFrame i
    ((layout.append.mem_registers_extendTapes e (layout.decoder i)).mp hi)
  splitterGuessFrame := by
    rintro i ⟨j, hj⟩
    exact layout.splitterGuessFrame i ⟨j, e.injective hj⟩
  readTarget := congrArg e layout.readTarget
  readFrame := by
    intro i hi
    obtain ⟨j, hframe, rfl⟩ := layout.append.readFrame_extendTapes e hi
    exact ⟨fun ⟨p, hp⟩ => (layout.readFrame j hframe).1 ⟨p, e.injective hp⟩,
      fun ⟨p, hp⟩ => (layout.readFrame j hframe).2 ⟨p, e.injective hp⟩⟩

/-- All tapes selected for reading, looking up and writing one row. -/
@[expose] public def ReadLookupAppendTapes.registers {K g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) : Set (Fin K) :=
  Set.range layout.guess ∪ Set.range layout.decoder ∪ Set.range layout.decoded ∪
    layout.append.registers

/-- Mounting the read/append layout does not use any tapes outside the embedding. -/
public theorem ReadLookupAppendTapes.registers_extendTapes {K K' g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (e : Fin K ↪ Fin K') :
    (layout.extendTapes e).registers ⊆ Set.range e := by
  rintro i (((⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩) | hi)
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact layout.append.registers_extendTapes e hi

/-- A tape outside the controller's registers is preserved by all phases. -/
public theorem ReadLookupAppendTapes.preserves_of_not_mem_registers {K g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) {i : Fin K} (h : i ∉ layout.registers) :
    layout.Preserves i :=
  ⟨fun hi => h (Or.inl (Or.inl (Or.inl hi))), fun hi => h (Or.inl (Or.inr hi)),
    fun hi => h (Or.inr (layout.append.writes_subset_registers i hi))⟩

/-- Extending the read and append stages preserves all tapes outside the embedding. -/
public theorem ReadLookupAppendTapes.extendTapes_preserves {K K' g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (e : Fin K ↪ Fin K') {i : Fin K'}
    (hi : i ∉ Set.range e) : (layout.extendTapes e).Preserves i := by
  refine ⟨fun ⟨j, hj⟩ => hi ⟨layout.guess j, hj⟩,
    fun ⟨j, hj⟩ => hi ⟨layout.decoded j, hj⟩, ?_⟩
  change i ∉ layout.append.writes.map e
  rintro h
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h
  exact hi ⟨j, hj⟩

variable {K g s f r : ℕ} {input : List Bool}

private theorem lookupReady_decoded (layout : ReadLookupAppendTapes K g s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (saved : List Bool) (bits : List Bool)
    (ready : LookupAppendReady layout.append d q saved c) :
    LookupAppendReady layout.append d q saved
      (decodedReadCfg layout.guess layout.decoded c (2 * d.tapes) bits) := by
  let after := decodedReadCfg layout.guess layout.decoded c (2 * d.tapes) bits
  have frame (i) (hi : i ∉ Set.range layout.guess ∧ i ∉ Set.range layout.decoded) :=
    decodedReadCfg_frame layout.guess layout.decoded c (2 * d.tapes) bits i hi.1 hi.2
  have hreadHead :
      after.workTapePos (layout.append.key 3) = c.workTapePos (layout.append.key 3) := by
    rw [← layout.readTarget]
    simp only [after, decodedReadCfg, embed, partialInv_eq_none _ (layout.splitterGuessFrame 0)]
  refine {
    stateBound := ready.stateBound
    sampleSize := ready.sampleSize
    key := ?_
    keyHeads := ?_
    sample := ?_
    lookup := ?_
    request := ?_
    requestHeads := ?_
    flag := ?_
    row := ?_ }
  · intro j hj
    exact (frame _ (layout.readFrame _ (Or.inl ⟨j, hj, rfl⟩))).1.trans (ready.key j hj)
  · intro j
    by_cases hj : j = 3
    · subst j
      exact hreadHead.trans (ready.keyHeads 3)
    · exact (frame _ (layout.readFrame _ (Or.inl ⟨j, hj, rfl⟩))).2.trans (ready.keyHeads j)
  · have hs (j) := frame _ (layout.readFrame _ (Or.inr (Or.inl ⟨j, rfl⟩)))
    exact ⟨fun j => (hs j).1.trans (ready.sample.1 j), fun j => (hs j).2.trans (ready.sample.2 j)⟩
  · have hl (j) := frame _ (layout.readFrame _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
    exact ⟨fun j => (hl j).1.trans (ready.lookup.1 j), fun j => (hl j).2.trans (ready.lookup.2 j)⟩
  · intro j hread hresponse
    have hj := frame _ (layout.readFrame _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hread, rfl⟩)))))
    exact hj.1.trans (ready.request j hread hresponse)
  · intro j
    by_cases hj : j = 1
    · subst j
      rw [layout.append.readsShared]
      exact hreadHead.trans (ready.keyHeads 3)
    · have hframe := layout.readFrame _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))
      exact (frame _ hframe).2.trans (ready.requestHeads j)
  · have hf (j) := frame (layout.append.flag j)
      (layout.readFrame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))))
    exact ⟨fun j => (hf j).1.trans (ready.flag.1 j), fun j => (hf j).2.trans (ready.flag.2 j)⟩
  · have hr (j) := frame (layout.append.row j)
      (layout.readFrame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))))
    exact ⟨fun j => (hr j).1.trans (ready.row.1 j), fun j => (hr j).2.trans (ready.row.2 j)⟩

/-- Guess, decode, look up and conditionally append one row, preserving exact multiplicity.
The clock is bounded by a fixed polynomial of the description length. Invalid raw
read guesses skip lookup, and canonical guesses use their decoded work symbols. -/
public theorem exists_countedLookupAndAppend :
    ∃ (readScratch lookupScratch flagScratch rowScratch : ℕ),
      ∀ {K : ℕ} (layout : ReadLookupAppendTapes K readScratch lookupScratch flagScratch rowScratch),
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State)
          (clock : Desc → ℕ) (bound : ℕ → ℕ), tm.Nonblocking ∧ PolynomiallyBounded bound ∧
          (∀ d, clock d ≤ bound (descLen d)) ∧
          ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
            (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)),
            LookupAppendReady layout.append d q saved c →
            HoldsRegisterWords layout.decoder c (fun _ => []) →
            HoldsRegisterWords layout.decoded c (fun _ => []) →
            RowsAt (descLen d + 2) (c.workTapes (layout.append.writer 1)) start rows →
            c.workTapePos (layout.append.writer 1) =
              entryPos (descLen d + 2) 0 (rows.length * d.tapes) start →
            let n := 2 * d.tapes
            let before := embed layout.guess (guessReadCfg c.inputPos n (some ()) 0 [])
              c.workTapes c.workTapePos
            let decoded := decodedReadCfg layout.guess layout.decoded c n
            ∃ finish : List Bool → Cfg K Bool Unit input,
              HaltsWithin tm (clock d) (before.withState (some tm.initial)) ∧
              (runList tm (clock d) (before.withState (some tm.initial))).Perm
                ((BitString.enumList n).map fun bits => (finish bits).withState none) ∧
              (∀ bits ∈ BitString.enumList n, (finish bits).inputPos = c.inputPos ∧
                ∀ i, layout.Preserves i →
                  (finish bits).workTapes i = c.workTapes i ∧
                    (finish bits).workTapePos i = c.workTapePos i) ∧
              (∀ bits, (encodeReadWord bits).getLast? ≠ some true →
                finish bits = decoded bits ∧
                  (finish bits).workTapeSymbols
                    (layout.append.flag ((Fin.last flagScratch).castAdd 2)) = none) ∧
              (∀ reads : Fin d.tapes → Option Bool,
                let bits := tagCells (List.ofFn reads)
                let work := fun i => (reads i).map eBit
                let symbol := inputSymbolAt input c.inputPos
                let response := lookupAction (d, ⟨q, symbol.map eBit, List.ofFn work⟩)
                finish bits = (lookupAppendCfg layout.append (decoded bits) d q work
                  start rows).withState none ∧
                (finish bits).workTapes (layout.append.request 2) =
                  tapeOfList (encOption eAct response) ∧
                (finish bits).workTapePos (layout.append.request 2) = 0 ∧
                (finish bits).workTapeSymbols
                  (layout.append.flag ((Fin.last flagScratch).castAdd 2)) =
                    (if (rowFromResponse work response).isSome then some true else none) ∧
                let nextRows := rows ++ (rowFromResponse work response).toList
                RowsAt (descLen d + 2)
                  ((finish bits).workTapes (layout.append.writer 1)) start nextRows ∧
                (finish bits).workTapePos (layout.append.writer 1) =
                  entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start) := by
  obtain ⟨g, B, hexGuess⟩ := exists_guessReadFields
  obtain ⟨s, f, r, hexAppend⟩ := exists_lookupAndAppend
  refine ⟨g, s, f, r, fun {K} layout => ?_⟩
  obtain ⟨G, hG, guess, hnon, hguess⟩ := hexGuess layout.guess layout.decoder layout.decoded
    layout.decoderSource layout.splitterSource layout.decoderGuessFrame layout.splitterGuessFrame
  obtain ⟨Q, hQ, append, T, S, hT, _, happend⟩ := hexAppend layout.append
  let test := layout.decoded 1
  let guarded := branch test append (nop K Bool)
  let cap (d : Desc) := max (T (descLen d)) 1
  let scan (n : ℕ) := (2 * n + 3) + (2 * B * (n + 1) + 9 * (20 * n + 41) + 35)
  let clock (d : Desc) := scan (2 * d.tapes) + (1 + cap d)
  let bound (n : ℕ) := scan (2 * n) + (T n + 2)
  refine ⟨_, inferInstance, guess.seq (ofDeterministic guarded), clock, bound,
    hnon.seq (nonblocking_ofDeterministic guarded), ?_, ?_, ?_⟩
  · dsimp only [bound, scan]
    fun_prop
  · intro d
    have hd := Nat.mul_le_mul_left 2 (tapes_le d)
    have hb : 2 * B * (2 * d.tapes + 1) ≤ 2 * B * (2 * descLen d + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hd 1)
    dsimp only [clock, bound, scan, cap]
    omega
  intro input c d q saved start rows ready hd hf hrows hpos n before decoded
  have hreadRun := hguess c d.tapes hd.1 hd.2 hf.1 hf.2
  have hflag (bits : List Bool) : (decoded bits).workTapeSymbols test =
      if (encodeReadWord bits).getLast? = some true then some true else none :=
    decodedReadCfg_flag layout.guess layout.decoded c n bits (layout.splitterGuessFrame 1) (hf.2 1)
  let execute := fun (cfg : Cfg K Bool Unit input) =>
    guarded.runFrom (cfg.withState (some guarded.q₀)) (1 + cap d)
  let finish (bits : List Bool) : Cfg K Bool Unit input := (execute (decoded bits)).withState none
  have hinvalid (bits : List Bool) (hv : (encodeReadWord bits).getLast? ≠ some true) :
      execute (decoded bits) = (decoded bits).withState none := by
    have hb : (decoded bits).workTapeSymbols test = none := by rw [hflag, ite_eq_right hv]
    exact runFrom_branch_nop test append (decoded bits) (le_max_right _ _) hb
  have hcanonical (reads : Fin d.tapes → Option Bool) :
      let bits := tagCells (List.ofFn reads)
      execute (decoded bits) = (lookupAppendCfg layout.append (decoded bits) d q
        (fun i => (reads i).map eBit) start rows).withState none ∧
      let work := fun i => (reads i).map eBit
      let response := lookupAction
        (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
      let after := lookupAppendCfg layout.append (decoded bits) d q work start rows
      let nextRows := rows ++ (rowFromResponse work response).toList
      RowsAt (descLen d + 2) (after.workTapes (layout.append.writer 1)) start nextRows ∧
      after.workTapePos (layout.append.writer 1) =
        entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start := by
    intro bits
    let work := fun i => (reads i).map eBit
    have hword : (decoded bits).workTapes (layout.append.key 3) =
        tapeOfList (encList eSym (List.ofFn work)) := by
      rw [← layout.readTarget, decodedReadCfg_payload]
      rw [List.map_ofFn]
      rfl
    have hsmall : ∀ o ∈ List.ofFn work, o.getD 0 ≤ descLen d + 1 := by
      intro o ho
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
      exact (getD_map_eBit_le (reads j)).trans (Nat.le_add_left 1 (descLen d))
    have hframe := layout.readFrame (layout.append.writer 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    have hpreserve := decodedReadCfg_frame layout.guess layout.decoded c n bits _ hframe.1 hframe.2
    have hr := happend (decoded bits) d q work saved start rows
      (lookupReady_decoded layout c d q saved bits ready) hword hsmall
      (hpreserve.1.symm ▸ hrows) (hpreserve.2.trans hpos)
    have hv := (encodeReadWord_valid_iff bits).mpr ⟨List.ofFn reads, rfl⟩
    have hb : (decoded bits).workTapeSymbols test ≠ none := by
      rw [hflag, ite_eq_left hv]
      exact Option.some_ne_none _
    refine ⟨?_, hr.2, lookupAppendCfg_frontier _ _ _ _ _ _ _ (hpreserve.2.trans hpos)⟩
    have hp := hr.1.mono (show T (descLen d) ≤ cap d from le_max_left _ _) le_rfl
    dsimp only [execute, guarded]
    rw [runFrom_branch, ite_eq_right hb, hp.1]
    rfl
  have hendpoint (bits : List Bool) (hb : bits ∈ BitString.enumList n) :
      (execute (decoded bits)).state = none ∧ (finish bits).inputPos = c.inputPos ∧
        ∀ i, layout.Preserves i →
          (finish bits).workTapes i = c.workTapes i ∧
            (finish bits).workTapePos i = c.workTapePos i := by
    dsimp only [finish]
    by_cases hv : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hb)).mp hv
      rw [(hcanonical reads).1]
      refine ⟨rfl, lookupAppendCfg_inputPos _ _ _ _ _ _ _, fun i hi => ?_⟩
      have hfirst := decodedReadCfg_frame layout.guess layout.decoded c n
        (tagCells (List.ofFn reads)) i hi.1 hi.2.1
      have hsecond := lookupAppendCfg_frame layout.append (decoded (tagCells (List.ofFn reads)))
        d q (fun j => (reads j).map eBit) start rows i hi.2.2
      exact ⟨hsecond.1.trans hfirst.1, hsecond.2.trans hfirst.2⟩
    · rw [hinvalid bits hv]
      exact ⟨rfl, rfl, fun i hi =>
        decodedReadCfg_frame layout.guess layout.decoded c n bits i hi.1 hi.2.1⟩
  let source := Config.emptyOracleEquiv.symm (before.withState (some guess.initial))
  have hseq := haltsWithin_runList_perm_seq_ofDeterministic guarded source hnon
    hreadRun.1 hreadRun.2
    finish (fun bits hb => by
      change execute (decoded bits) = (finish bits).withState none
      exact Cfg.ext (hendpoint bits hb).1 rfl rfl rfl rfl)
  refine ⟨finish, hseq.1, hseq.2, ?_, ?_, ?_⟩
  · exact fun bits hb => (hendpoint bits hb).2
  · intro bits hv
    have same : finish bits = decoded bits :=
      congrArg (fun cfg => cfg.withState (none : Option Unit)) (hinvalid bits hv)
    refine ⟨same, ?_⟩
    rw [same]
    have hr := (lookupReady_decoded layout c d q saved bits ready).flag
    rw [Cfg.workTapeSymbols, hr.2, hr.1]
    rfl
  · intro reads bits work symbol response
    have spec := hcanonical reads
    have same : finish bits =
        (lookupAppendCfg layout.append (decoded bits) d q work start rows).withState none :=
      congrArg (fun cfg => cfg.withState (none : Option Unit)) spec.1
    refine ⟨same, ?_⟩
    rw [same]
    have hready := lookupReady_decoded layout c d q saved bits ready
    obtain ⟨htape, hhead, hflag⟩ := lookupAppendCfg_response layout.append (decoded bits)
      d q work start rows (hready.flag.2 _)
    exact ⟨htape, hhead.trans (hready.requestHeads 2), hflag, spec.2⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
