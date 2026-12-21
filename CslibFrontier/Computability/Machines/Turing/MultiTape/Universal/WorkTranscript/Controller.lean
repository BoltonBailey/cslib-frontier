/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Control
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Emit
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Lookup and append a transcript row

The read vector and the lookup response are shared between the local transition lookup and
the guarded transcript writer. Both phases run with the actual input head parked at the
simulated cursor. A missing or malformed action leaves the transcript frontier in place.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding

/-- The selected word registers of a lookup followed by a guarded row append. -/
public structure LookupAppendTapes (K lookupScratch flagScratch rowScratch : ℕ) where
  /-- Native input-symbol sampling. -/
  sample : Fin 3 ↪ Fin K
  /-- Separate key fields, marker and packed request. -/
  key : Fin 6 ↪ Fin K
  /-- The buffered lookup routine. -/
  lookup : Fin (lookupScratch + 3) ↪ Fin K
  /-- Width, reads, response, packing marker and packed row request. -/
  request : Fin 5 ↪ Fin K
  /-- The buffered action-arity check. -/
  flag : Fin (flagScratch + 3) ↪ Fin K
  /-- The tagged row encoder. -/
  row : Fin (rowScratch + 3) ↪ Fin K
  /-- The tagged source and transcript frontier. -/
  writer : Fin 2 ↪ Fin K
  /-- The sampler writes the input-symbol field in place. -/
  sampleTarget : sample 0 = key 2
  /-- Lookup reads the packed key. -/
  lookupSource : lookup (Fin.natAdd (lookupScratch + 1) (0 : Fin 2)) = key 5
  /-- The sampler changes only the input-symbol field of the key. -/
  sampleKeyFrame : ∀ i ≠ 2, key i ∉ Set.range sample
  /-- The sampler leaves the buffered lookup registers alone. -/
  sampleLookupFrame : ∀ i, lookup i ∉ Set.range sample
  /-- The writer uses the reads already present in the lookup key. -/
  readsShared : request 1 = key 3
  /-- The writer reads the response directly from the lookup's output register. -/
  responseShared : request 2 = lookup ((Fin.last lookupScratch).castAdd 2)
  /-- The arity check reads the packed row request. -/
  flagSource : flag (Fin.natAdd (flagScratch + 1) (0 : Fin 2)) = request 4
  /-- The row encoder reads the same packed request. -/
  rowSource : row (Fin.natAdd (rowScratch + 1) (0 : Fin 2)) = request 4
  /-- The row encoder leaves the arity flag alone. -/
  rowFlagFrame : ∀ i, row i ≠ flag ((Fin.last flagScratch).castAdd 2)
  /-- The tape writer reads the encoder's output. -/
  writerSource : writer 0 = row ((Fin.last rowScratch).castAdd 2)
  /-- Packing leaves the transcript alone. -/
  writerPackedFrame : writer 1 ≠ request 4
  /-- Checking arity leaves the transcript alone. -/
  writerFlagFrame : writer 1 ≠ flag ((Fin.last flagScratch).castAdd 2)
  /-- Lookup changes no append register except the shared response. -/
  lookupFrame : ∀ i,
    (∃ j ≠ 2, request j = i) ∨ (∃ j, flag j = i) ∨ (∃ j, row j = i) ∨ i = writer 1 →
    i ∉ [sample 0, sample 1, key 5, lookup ((Fin.last lookupScratch).castAdd 2)]

private def sampleSlots : Fin 3 ↪ Fin 18 := ⟨![2, 6, 7], by decide⟩
private def keySlots : Fin 6 ↪ Fin 18 := Fin.castLEEmb (by decide)
private def requestSlots : Fin 5 ↪ Fin 18 := ⟨![9, 3, 8, 10, 11], by decide⟩
private def writerSlots : Fin 2 ↪ Fin 18 := ⟨![13, 14], by decide⟩
private def lookupSlots : Fin 3 ↪ Fin 18 := ⟨![8, 5, 15], by decide⟩
private def flagSlots : Fin 3 ↪ Fin 18 := ⟨![12, 11, 16], by decide⟩
private def rowSlots : Fin 3 ↪ Fin 18 := ⟨![13, 11, 17], by decide⟩

/-- Allocate distinct scratch blocks for lookup, arity checking and row encoding. The fixed
slots connect the input observation, guessed reads, lookup response and tagged writer. -/
public def LookupAppendTapes.standard (s f r : ℕ) : LookupAppendTapes (s + f + r + 18) s f r :=
  let n := s + f + r
  let fixed := Fin.natAddEmb (m := 18) n
  let L : Fin s ↪ Fin n := Fin.castAddEmb f |>.trans (Fin.castAddEmb r)
  let F : Fin f ↪ Fin n := Fin.natAddEmb s |>.trans (Fin.castAddEmb r)
  let R : Fin r ↪ Fin n := Fin.natAddEmb (s + f)
  { sample := sampleSlots.trans fixed
    key := keySlots.trans fixed
    lookup := onWordsTapes L lookupSlots
    request := requestSlots.trans fixed
    flag := onWordsTapes F flagSlots
    row := onWordsTapes R rowSlots
    writer := writerSlots.trans fixed
    sampleTarget := rfl
    lookupSource := (onWordsTapes_source L lookupSlots).trans rfl
    sampleKeyFrame := fun i hi ⟨j, hj⟩ => by
      have he := fixed.injective hj
      fin_cases i <;> fin_cases j <;> first | exact hi rfl | exact (by decide : _ ≠ _) he
    sampleLookupFrame := fun i ⟨j, hj⟩ =>
      onWordsTapes_avoids L lookupSlots (sampleSlots j) (by fin_cases j <;> decide) i hj.symm
    readsShared := rfl
    responseShared := (onWordsTapes_target L lookupSlots).symm.trans rfl
    flagSource := (onWordsTapes_source F flagSlots).trans rfl
    rowSource := (onWordsTapes_source R rowSlots).trans rfl
    rowFlagFrame := by
      rw [onWordsTapes_target]
      exact onWordsTapes_avoids R rowSlots 12 (by decide)
    writerSource := (onWordsTapes_target R rowSlots).symm.trans rfl
    writerPackedFrame := fun h => (by decide : writerSlots 1 ≠ requestSlots 4) (fixed.injective h)
    writerFlagFrame := by
      rw [onWordsTapes_target]
      exact fun h => (by decide : writerSlots 1 ≠ flagSlots 0) (fixed.injective h)
    lookupFrame := fun i hi hmem => by
      rw [onWordsTapes_target] at hmem
      change i ∈ ([2, 6, 5, 8] : List (Fin 18)).map fixed at hmem
      obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hmem
      rcases hi with ⟨q, hq, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · have he := fixed.injective hj'
        subst j
        fin_cases q <;> first | exact hq rfl | exact (by decide : requestSlots _ ∉ _) hj
      · exact onWordsTapes_avoids F flagSlots j
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl | rfl <;> decide) q hj'.symm
      · exact onWordsTapes_avoids R rowSlots j
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl | rfl <;> decide) q hj'.symm
      · have he := fixed.injective hj'
        subst j
        exact (by decide : writerSlots 1 ∉ ([2, 6, 5, 8] : List (Fin 18))) hj }

/-- The read phase may overwrite the read field without changing the other live registers. -/
@[expose] public def LookupAppendTapes.ReadFrame {K s f r : ℕ}
    (layout : LookupAppendTapes K s f r) (i : Fin K) : Prop :=
  (∃ j ≠ 3, layout.key j = i) ∨ (∃ j, layout.sample j = i) ∨ (∃ j, layout.lookup j = i) ∨
    (∃ j ≠ 1, layout.request j = i) ∨ (∃ j, layout.flag j = i) ∨ (∃ j, layout.row j = i) ∨
    i = layout.writer 1

/-- In the standard layout, the read field is separate from all registers that must survive
the read phase. -/
public theorem LookupAppendTapes.standard_readFrame (s f r : ℕ) :
    ¬ (LookupAppendTapes.standard s f r).ReadFrame ((LookupAppendTapes.standard s f r).key 3) := by
  simp only [ReadFrame, standard, Function.Embedding.trans_apply,
    (Fin.natAddEmb _).injective.eq_iff]
  rintro (h | h | ⟨j, he⟩ | h | ⟨j, he⟩ | ⟨j, he⟩ | h) <;>
    first | exact absurd h (by decide) | exact onWordsTapes_avoids _ _ 3 (by decide) j he

/-- Place the lookup-and-append layout in a larger machine without changing its shared slots. -/
@[expose] public def LookupAppendTapes.extendTapes {K K' s f r : ℕ}
    (layout : LookupAppendTapes K s f r) (e : Fin K ↪ Fin K') : LookupAppendTapes K' s f r where
  sample := layout.sample.trans e
  key := layout.key.trans e
  lookup := layout.lookup.trans e
  request := layout.request.trans e
  flag := layout.flag.trans e
  row := layout.row.trans e
  writer := layout.writer.trans e
  sampleTarget := congrArg e layout.sampleTarget
  lookupSource := congrArg e layout.lookupSource
  sampleKeyFrame := fun i hi ⟨j, hj⟩ => layout.sampleKeyFrame i hi ⟨j, e.injective hj⟩
  sampleLookupFrame := fun i ⟨j, hj⟩ => layout.sampleLookupFrame i ⟨j, e.injective hj⟩
  readsShared := congrArg e layout.readsShared
  responseShared := congrArg e layout.responseShared
  flagSource := congrArg e layout.flagSource
  rowSource := congrArg e layout.rowSource
  rowFlagFrame := fun i h => layout.rowFlagFrame i (e.injective h)
  writerSource := congrArg e layout.writerSource
  writerPackedFrame := fun h => layout.writerPackedFrame (e.injective h)
  writerFlagFrame := fun h => layout.writerFlagFrame (e.injective h)
  lookupFrame := fun i hi hmem => by
    change i ∈ ([layout.sample 0, layout.sample 1, layout.key 5,
      layout.lookup ((Fin.last s).castAdd 2)].map e) at hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    apply layout.lookupFrame j ?_ hj
    rcases hi with ⟨a, ha, he⟩ | ⟨a, he⟩ | ⟨a, he⟩ | he
    · exact Or.inl ⟨a, ha, e.injective he⟩
    · exact Or.inr (Or.inl ⟨a, e.injective he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, e.injective he⟩))
    · exact Or.inr (Or.inr (Or.inr (e.injective he)))

/-- All registers selected for lookup and append, including the immutable inputs. -/
@[expose] public def LookupAppendTapes.registers {K s f r : ℕ}
    (layout : LookupAppendTapes K s f r) : Set (Fin K) :=
  Set.range layout.sample ∪ Set.range layout.key ∪ Set.range layout.lookup ∪
    Set.range layout.request ∪ Set.range layout.flag ∪ Set.range layout.row ∪
    Set.range layout.writer

/-- The only registers updated by sampling, lookup, and conditional row writing. -/
@[expose] public def LookupAppendTapes.writes {K s f r : ℕ}
    (layout : LookupAppendTapes K s f r) : List (Fin K) :=
  [layout.sample 0, layout.sample 1, layout.key 5, layout.request 2, layout.request 4,
    layout.flag ((Fin.last f).castAdd 2), layout.writer 0, layout.writer 1]

/-- The selected registers with blank initial words, including both shared fields. -/
@[expose] public def LookupAppendTapes.blankRegisters {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) : Set (Fin K) :=
  {i | (∃ j ≠ 0, j ≠ 1 ∧ l.key j = i) ∨ (∃ j ≠ 1, l.sample j = i) ∨
    (∃ j ≠ 0, l.request j = i) ∨ i ∈ Set.range l.lookup ∨ i ∈ Set.range l.flag ∨
    i ∈ Set.range l.row}

/-- Blank lookup ports, like the carry ports, belong to the controller's layout. -/
public theorem LookupAppendTapes.blankRegisters_subset_registers {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) {i : Fin K} (hi : i ∈ l.blankRegisters) :
    i ∈ l.registers := by
  simp only [blankRegisters, registers, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range] at hi ⊢
  aesop

/-- The persistent words of lookup and append, including the transcript frontier. -/
@[expose] public def LookupAppendTapes.carryRegisters {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) : List (Fin K) :=
  [l.key 0, l.key 1, l.sample 1, l.request 0, l.writer 1]

/-- Every persistent word belongs to the lookup-and-append register assignment. -/
public theorem LookupAppendTapes.carryRegisters_subset_registers {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) {i : Fin K} (hi : i ∈ l.carryRegisters) :
    i ∈ l.registers := by
  simp only [carryRegisters, registers, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_union, Set.mem_range] at hi ⊢
  aesop

/-- The standard lookup's carry ports are distinct from its blank ports and keep
the immutable words away from the written registers. -/
public structure LookupAppendTapes.RepeatSeparate {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) : Prop where
  /-- Ports that start blank do not alias any of the carried words. -/
  blank : ∀ i ∈ l.blankRegisters, i ∉ l.carryRegisters
  /-- The persistent word slots are pairwise distinct. -/
  carryNodup : l.carryRegisters.Nodup
  /-- Refreshing the state does not touch either writer tape. -/
  stateWriter : ∀ i, l.key 1 ≠ l.writer i
  /-- The encoded description never changes. -/
  description : l.key 0 ∉ l.writes
  /-- The row's unary field width never changes. -/
  width : l.request 0 ∉ l.writes

/-- The shared response is a temporary field. -/
public theorem LookupAppendTapes.RepeatSeparate.response {K s f r : ℕ}
    {l : LookupAppendTapes K s f r} (h : l.RepeatSeparate) : l.request 2 ∉ l.carryRegisters :=
  h.blank _ (Or.inr (Or.inr (Or.inl ⟨2, by decide, rfl⟩)))

/-- Each carried lookup word is inside the read phase's frame. -/
public theorem LookupAppendTapes.readFrame_of_mem_carry {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) {i : Fin K} (hi : i ∈ l.carryRegisters) :
    l.ReadFrame i := by
  simp only [carryRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, by decide, rfl⟩
  · exact Or.inl ⟨1, by decide, rfl⟩
  · exact Or.inr (Or.inl ⟨1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- The standard register assignment separates the fixed words needed across rounds. -/
public theorem LookupAppendTapes.standard_repeatSeparate (s f r : ℕ) :
    (LookupAppendTapes.standard s f r).RepeatSeparate := by
  let fixed := Fin.natAddEmb (m := 18) (s + f + r)
  refine ⟨fun i hb hc => ?_,
    show (([0, 1, 6, 9, 14] : List (Fin 18)).map fixed).Nodup from
      List.Nodup.map fixed.injective (by decide),
    fun i h => (by decide : ∀ i, keySlots 1 ≠ writerSlots i) i (fixed.injective h), ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ :=
      List.mem_map.mp (show i ∈ ([0, 1, 6, 9, 14] : List (Fin 18)).map fixed from hc)
    simp only [blankRegisters, standard, Set.mem_ofPred_eq, Set.mem_range,
      Function.Embedding.trans_apply, fixed, (Fin.natAddEmb _).injective.eq_iff] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hb with h | h | h | hb
    any_goals rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    rcases hb with ⟨k, he⟩ | ⟨k, he⟩ | ⟨k, he⟩ <;>
      exact onWordsTapes_avoids _ _ j
        (by rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide) k he
  all_goals simp [writes, standard, onWordsTapes_target,
    keySlots, sampleSlots, requestSlots, writerSlots, flagSlots]

/-- The separation of recurring registers survives a tape embedding. -/
public theorem LookupAppendTapes.RepeatSeparate.extendTapes {K K' s f r : ℕ}
    {layout : LookupAppendTapes K s f r} (h : layout.RepeatSeparate) (e : Fin K ↪ Fin K') :
    (layout.extendTapes e).RepeatSeparate := by
  refine ⟨fun i hb hc => ?_, h.carryNodup.map e.injective,
    fun i => e.injective.ne (h.stateWriter i),
    fun hi => h.description ((List.mem_map_of_injective e.injective).mp hi),
    fun hi => h.width ((List.mem_map_of_injective e.injective).mp hi)⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show i ∈ layout.carryRegisters.map e from hc)
  exact h.blank j
    (by simpa [blankRegisters, LookupAppendTapes.extendTapes, e.injective.eq_iff] using hb) hj

/-- A mounted lookup uses a selected tape exactly when the original lookup uses it. -/
public theorem LookupAppendTapes.mem_registers_extendTapes {K K' s f r : ℕ}
    (l : LookupAppendTapes K s f r) (e : Fin K ↪ Fin K') (i : Fin K) :
    e i ∈ (l.extendTapes e).registers ↔ i ∈ l.registers := by
  simp only [registers, extendTapes, Set.mem_union, Set.mem_range,
    Function.Embedding.trans_apply, e.injective.eq_iff]

/-- Extending the layout uses only tapes selected by the embedding. -/
public theorem LookupAppendTapes.registers_extendTapes {K K' s f r : ℕ}
    (layout : LookupAppendTapes K s f r) (e : Fin K ↪ Fin K') :
    (layout.extendTapes e).registers ⊆ Set.range e := by
  intro i hi
  simp only [registers, extendTapes, Set.mem_union, Set.mem_range,
    Function.Embedding.trans_apply] at hi
  rcases hi with ((((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;>
    exact ⟨_, h⟩

/-- The read field is the only register omitted from the lookup's read frame. -/
public theorem LookupAppendTapes.readFrame_of_mem_registers {K s f r : ℕ}
    (l : LookupAppendTapes K s f r) {i : Fin K} (hi : i ∈ l.registers)
    (hne : i ≠ l.key 3) : l.ReadFrame i := by
  simp only [registers, ReadFrame, Set.mem_union, Set.mem_range] at hi ⊢
  rcases hi with h | ⟨j, rfl⟩
  · aesop (add unsafe forward l.readsShared)
  · fin_cases j <;> simp [l.writerSource]

/-- Every live read-frame register in an extended layout comes from its original layout. -/
public theorem LookupAppendTapes.readFrame_extendTapes {K K' s f r : ℕ}
    (layout : LookupAppendTapes K s f r) (e : Fin K ↪ Fin K') {i : Fin K'}
    (h : (layout.extendTapes e).ReadFrame i) :
    ∃ j, layout.ReadFrame j ∧ e j = i := by
  simp only [ReadFrame, extendTapes, Function.Embedding.trans_apply] at h ⊢
  aesop

variable {K s f r : ℕ} {input : List Bool}

/-- Selected registers hold their words at their parked heads. Other tapes are arbitrary. -/
@[expose] public def HoldsRegisterWords {n : ℕ} (registers : Fin n ↪ Fin K)
    (c : Cfg K Bool Unit input) (words : Fin n → List Bool) : Prop :=
  (∀ i, c.workTapes (registers i) = tapeOfList (words i)) ∧
    ∀ i, c.workTapePos (registers i) = 0

/-- The control data and blank registers needed before sampling the physical input head. -/
public structure LookupAppendReady (layout : LookupAppendTapes K s f r) (d : Desc) (q : ℕ)
    (saved : List Bool) (c : Cfg K Bool Unit input) : Prop where
  /-- The active state fits in the description. -/
  stateBound : q ≤ descLen d
  /-- The saved physical observation always occupies two cells. -/
  sampleSize : saved.length = 2
  /-- The key's fixed words before the read field is assembled. -/
  key : ∀ i ≠ 3, c.workTapes (layout.key i) =
    tapeOfList (requestWords (d, ⟨q, none, []⟩) [] i)
  /-- The lookup's key heads stay at the origins of their words. -/
  keyHeads : ∀ i, c.workTapePos (layout.key i) = 0
  /-- Only the observation buffer starts nonblank among the sampler tapes. -/
  sample : HoldsRegisterWords layout.sample c ![[], saved, []]
  /-- Packed lookup input, result and scratch start blank. -/
  lookup : HoldsRegisterWords layout.lookup c (fun _ => [])
  /-- The width and packing words. Reads and the response have shared registers. -/
  request : ∀ i ≠ 1, i ≠ 2 → c.workTapes (layout.request i) =
    tapeOfList (rowRequestWords ⟨descLen d + 2, [], none⟩ [] i)
  /-- All request heads start parked. -/
  requestHeads : ∀ i, c.workTapePos (layout.request i) = 0
  /-- The arity check's buffers start blank. -/
  flag : HoldsRegisterWords layout.flag c (fun _ => [])
  /-- The tagged encoder's buffers start blank. -/
  row : HoldsRegisterWords layout.row c (fun _ => [])

/-- The four carried lookup words and blank parked buffers prepare the next lookup. -/
public theorem LookupAppendReady.of_blank (l : LookupAppendTapes K s f r) (d : Desc) (q : ℕ)
    (saved : List Bool) (c : Cfg K Bool Unit input)
    (hq : q ≤ descLen d) (hs : saved.length = 2)
    (hd : c.workTapes (l.key 0) = tapeOfList (eDesc d) ∧ c.workTapePos (l.key 0) = 0)
    (hk : c.workTapes (l.key 1) = tapeOfList (encUnary q) ∧ c.workTapePos (l.key 1) = 0)
    (hsaved : c.workTapes (l.sample 1) = tapeOfList saved ∧ c.workTapePos (l.sample 1) = 0)
    (hwidth : c.workTapes (l.request 0) = tapeOfList (encUnary (descLen d + 2)) ∧
      c.workTapePos (l.request 0) = 0)
    (hb : ∀ i ∈ l.blankRegisters, c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    LookupAppendReady l d q saved c := by
  have holds {n} (e : Fin n ↪ Fin K) (he : ∀ j, e j ∈ l.blankRegisters) :
      HoldsRegisterWords e c (fun _ => []) := ⟨fun j => (hb _ (he j)).1, fun j => (hb _ (he j)).2⟩
  refine ⟨hq, hs, fun j hj => ?_, fun j => ?_, ⟨fun j => ?_, fun j => ?_⟩,
    holds _ (by simp [LookupAppendTapes.blankRegisters]),
    fun j h1 h2 => ?_, fun j => ?_,
    holds _ (by simp [LookupAppendTapes.blankRegisters]),
    holds _ (by simp [LookupAppendTapes.blankRegisters])⟩
  all_goals fin_cases j <;> first
    | exact hd.1 | exact hd.2 | exact hk.1 | exact hk.2
    | exact hsaved.1 | exact hsaved.2 | exact hwidth.1 | exact hwidth.2
    | exact (by contradiction)
    | exact (hb _ (by simp [LookupAppendTapes.blankRegisters])).1
    | exact (hb _ (by simp [LookupAppendTapes.blankRegisters])).2

private theorem lookupResultTapes_frame (layout : LookupAppendTapes K s f r)
    (tapes : Fin K → ℤ → Option Bool) (symbol : Option Bool) (key : Desc × Key) (i : Fin K)
    (hi : i ∉ [layout.sample 0, layout.sample 1, layout.key 5,
      layout.lookup ((Fin.last s).castAdd 2)]) :
    lookupResultTapes layout.sample (layout.key 5) (layout.lookup ((Fin.last s).castAdd 2))
      tapes symbol key i = tapes i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  obtain ⟨h1, h2, h3, h4⟩ := hi
  update_simp [lookupResultTapes]

private theorem LookupAppendTapes.lookup_ne_append (l : LookupAppendTapes K s f r)
    (a : Fin K) (ha : a ∈ [l.sample 0, l.sample 1, l.key 5, l.request 2]) :
    a ≠ l.request 4 ∧ a ≠ l.flag ((Fin.last f).castAdd 2) ∧ a ≠ l.writer 0 ∧ a ≠ l.writer 1 := by
  rw [l.responseShared] at ha
  exact ⟨fun h => l.lookupFrame _ (Or.inl ⟨4, by decide, rfl⟩) (h ▸ ha),
    fun h => l.lookupFrame _ (Or.inr (Or.inl ⟨_, rfl⟩)) (h ▸ ha),
    fun h => l.lookupFrame _ (Or.inr (Or.inr (Or.inl ⟨_, l.writerSource.symm⟩))) (h ▸ ha),
    fun h => l.lookupFrame _ (Or.inr (Or.inr (Or.inr rfl))) (h ▸ ha)⟩

/-- Sample the cursor, look up the action and append its row when valid. -/
@[expose] public def lookupAppendCfg (layout : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) : Cfg K Bool Unit input :=
  let symbol := inputSymbolAt input c.inputPos
  let key : Desc × Key := (d, ⟨q, symbol.map eBit, List.ofFn reads⟩)
  let response := lookupAction key
  let request : RowRequest := ⟨descLen d + 2, List.ofFn reads, response⟩
  let lookedUp := { c with
    workTapes := lookupResultTapes layout.sample (layout.key 5)
      (layout.lookup ((Fin.last s).castAdd 2)) c.workTapes symbol key }
  rowWriteCfg (layout.request 4) (layout.flag ((Fin.last f).castAdd 2)) layout.writer
    lookedUp request start rows (rowFromResponse reads response)

/-- Each named write tape is an input or a result register of the layout. -/
public theorem LookupAppendTapes.writes_subset_registers (layout : LookupAppendTapes K s f r) :
    ∀ i ∈ layout.writes, i ∈ layout.registers := by
  intro i hi
  simp only [writes, registers, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_union, Set.mem_range] at hi ⊢
  aesop

/-- Every work tape outside the updated registers is preserved, including its head position. -/
public theorem lookupAppendCfg_frame (layout : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (i : Fin K) (hi : i ∉ layout.writes) :
    let after := lookupAppendCfg layout c d q reads start rows
    after.workTapes i = c.workTapes i ∧ after.workTapePos i = c.workTapePos i := by
  simp only [LookupAppendTapes.writes, layout.responseShared, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hi
  simp only [lookupAppendCfg, rowWriteCfg]
  split <;> exact ⟨by update_simp [lookupResultTapes], by update_simp⟩

/-- The append keeps the observed input symbol on the sampler's parked saved tape. -/
public theorem lookupAppendCfg_saved (l : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) :
    let after := lookupAppendCfg l c d q reads start rows
    after.workTapes (l.sample 1) = tapeOfList (peekWord (inputSymbolAt input c.inputPos)) ∧
      after.workTapePos (l.sample 1) = c.workTapePos (l.sample 1) := by
  obtain ⟨hp, hf, ht, hw⟩ := l.lookup_ne_append (l.sample 1) (by simp)
  have hkey : l.sample 1 ≠ l.key 5 := fun h => l.sampleKeyFrame 5 (by decide) ⟨1, h⟩
  have hresponse : l.sample 1 ≠ l.lookup ((Fin.last s).castAdd 2) :=
    fun h => l.sampleLookupFrame _ ⟨1, h⟩
  simp only [lookupAppendCfg, rowWriteCfg]
  split <;> exact ⟨by update_simp [lookupResultTapes], by update_simp⟩

/-- The selected row writes only symbols whose encodings fit the native transcript width. -/
public theorem rowFromLookup_write_fits (d : Desc) (key : Key) (reads : Fin d.tapes → Option ℕ)
    (row : WorkTranscriptRow d.tapes)
    (hrow : rowFromResponse reads (lookupAction (d, key)) = some row)
    (i : Fin d.tapes) (v : Option ℕ) (hv : (row.action i).1 = some v) :
    (eSym v).length ≤ descLen d + 2 := by
  obtain ⟨act, hact, _, hwork⟩ := rowFromResponse_some hrow
  obtain ⟨entry, he, rfl⟩ := exists_entry_of_lookupAction hact
  have hb := write_le he (hwork ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (length_eSym_le (by simpa [hv] using hb)).trans (Nat.le_succ _)

/-- Lookup and append preserve the blank sentinel before the first transcript row. -/
public theorem lookupAppendCfg_before (l : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (z : ℤ) (hz : z < c.workTapePos (l.writer 1)) :
    (lookupAppendCfg l c d q reads start rows).workTapes (l.writer 1) z =
      c.workTapes (l.writer 1) z := by
  dsimp only [lookupAppendCfg]
  refine (rowWriteCfg_before _ _ l.writer { c with workTapes := (lookupResultTapes l.sample
      (l.key 5) (l.lookup ((Fin.last s).castAdd 2)) c.workTapes _ _) } _ start rows _
    l.writerPackedFrame l.writerFlagFrame z hz).trans ?_
  exact congrFun (lookupResultTapes_frame l c.workTapes _ _ (l.writer 1)
    (l.lookupFrame _ (Or.inr (Or.inr (Or.inr rfl))))) z

/-- The append uses the physical input cursor without advancing it. -/
public theorem lookupAppendCfg_inputPos (layout : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) :
    (lookupAppendCfg layout c d q reads start rows).inputPos = c.inputPos := by
  simp only [lookupAppendCfg, rowWriteCfg]
  split <;> rfl

/-- The head is parked at the next transcript entry even if the response supplied no row. -/
public theorem lookupAppendCfg_frontier (layout : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (hpos : c.workTapePos (layout.writer 1) =
      entryPos (descLen d + 2) 0 (rows.length * d.tapes) start) :
    let response := lookupAction
      (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn reads⟩)
    let nextRows := rows ++ (rowFromResponse reads response).toList
    (lookupAppendCfg layout c d q reads start rows).workTapePos (layout.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start := by
  cases hr : rowFromResponse reads
      (lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn reads⟩)) with
  | none => simpa [lookupAppendCfg, rowWriteCfg, hr] using hpos
  | some row => simp [lookupAppendCfg, rowWriteCfg, hr]

/-- The guarded append leaves the selected response available and puts the row-validity
flag under its parked head. -/
public theorem lookupAppendCfg_response (layout : LookupAppendTapes K s f r)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (hflag : c.workTapePos (layout.flag ((Fin.last f).castAdd 2)) = 0) :
    let symbol := inputSymbolAt input c.inputPos
    let response := lookupAction (d, ⟨q, symbol.map eBit, List.ofFn reads⟩)
    let after := lookupAppendCfg layout c d q reads start rows
    let signal := layout.flag ((Fin.last f).castAdd 2)
    after.workTapes (layout.request 2) = tapeOfList (encOption eAct response) ∧
      after.workTapePos (layout.request 2) = c.workTapePos (layout.request 2) ∧
      after.workTapeSymbols signal = if (rowFromResponse reads response).isSome then
        some true else none := by
  obtain ⟨hp, hf, ht, hw⟩ := layout.lookup_ne_append (layout.request 2) (by simp)
  have htag : layout.flag ((Fin.last f).castAdd 2) ≠ layout.writer 0 :=
    layout.writerSource.symm ▸ (layout.rowFlagFrame _).symm
  have hfront : layout.flag ((Fin.last f).castAdd 2) ≠ layout.writer 1 :=
    layout.writerFlagFrame.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [lookupAppendCfg, rowWriteCfg, layout.responseShared] at hp hf ht hw ⊢
    split <;> update_simp [lookupResultTapes]
  · simp only [lookupAppendCfg, rowWriteCfg]
    split <;> update_simp
  · simp only [lookupAppendCfg, rowWriteCfg, Cfg.workTapeSymbols]
    cases hr : rowFromResponse reads
        (lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn reads⟩)) <;>
      simp [Function.update_of_ne htag, Function.update_of_ne hfront, hflag,
        flag_rowFromResponse, hr, flagWord, tapeOfList]

/-- Lookup at the current input cell and append the selected work-tape row, using the same
response throughout. Time and space are bounded by polynomials in the description length,
including when the response is absent or has the wrong arity. -/
public theorem exists_lookupAndAppend :
    ∃ (lookupScratch flagScratch rowScratch : ℕ),
      ∀ {K : ℕ} (layout : LookupAppendTapes K lookupScratch flagScratch rowScratch),
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State)
          (time space : ℕ → ℕ), PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
          ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
            (reads : Fin d.tapes → Option ℕ) (saved : List Bool) (start : ℤ)
            (rows : List (WorkTranscriptRow d.tapes)),
            LookupAppendReady layout d q saved c →
            c.workTapes (layout.key 3) = tapeOfList (encList eSym (List.ofFn reads)) →
            (∀ o ∈ List.ofFn reads, o.getD 0 ≤ descLen d + 1) →
            let width := descLen d + 2
            RowsAt width (c.workTapes (layout.writer 1)) start rows →
            c.workTapePos (layout.writer 1) = entryPos width 0 (rows.length * d.tapes) start →
            let symbol := inputSymbolAt input c.inputPos
            let key : Desc × Key := (d, ⟨q, symbol.map eBit, List.ofFn reads⟩)
            let response := lookupAction key
            let next := rowFromResponse reads response
            let after := lookupAppendCfg layout c d q reads start rows
            RunsBetween tm c after (time (descLen d)) (space (descLen d)) ∧
              RowsAt width (after.workTapes (layout.writer 1)) start (rows ++ next.toList) := by
  obtain ⟨s, hlookup⟩ := exists_lookupAtCursor
  obtain ⟨f, r, CF, DF, CR, DR, hwrite⟩ := exists_encodeAndWriteRow
  refine ⟨s, f, r, fun {K} layout => ?_⟩
  obtain ⟨Q, _, lookup, C, hrunLookup⟩ := hlookup layout.sample layout.key layout.lookup
    layout.sampleTarget layout.lookupSource layout.sampleKeyFrame layout.sampleLookupFrame
  obtain ⟨R, _, write, hrunWrite⟩ := hwrite layout.request layout.flag layout.row layout.writer
    layout.flagSource layout.rowSource layout.rowFlagFrame layout.writerSource
    layout.writerPackedFrame layout.writerFlagFrame
  let rowSize (n : ℕ) := 12 * (n + 1) ^ 2
  let cells (n : ℕ) := n * (2 + 2 * (n + 2))
  let time (n : ℕ) := 100 * (8 * (n + 1) ^ 2) +
    C * ((8 * (n + 1) ^ 2) ^ 3 + 8 * (n + 1) ^ 2 + 1) + 32 +
    100 * rowSize n + (CF * rowSize n ^ DF + CR * rowSize n ^ DR) + 4 * cells n + 15
  let space (n : ℕ) := 100 * (8 * (n + 1) ^ 2) + (3 * C + 2) * (8 * (n + 1) ^ 2) + 3 * s + 48 +
    3 * K + 104 * rowSize n + (CF * rowSize n ^ DF + CR * rowSize n ^ DR) + 8 * cells n +
    3 * (f + r) + 42 + 5 * K
  refine ⟨_, inferInstance, lookup.seq write, time, space,
    by dsimp only [time, rowSize, cells]; fun_prop,
    by dsimp only [space, rowSize, cells]; fun_prop, ?_⟩
  intro input c d q reads saved start rows ready hreads hreadBound width hrows hpos symbol key
    response next after
  let request : RowRequest := ⟨width, List.ofFn reads, response⟩
  let lookedUp := { c with
    workTapes := lookupResultTapes layout.sample (layout.key 5)
      (layout.lookup ((Fin.last s).castAdd 2)) c.workTapes symbol key }
  have hfirst := hrunLookup d q (List.ofFn reads) saved c ready.stateBound (by simp) hreadBound
    ready.sampleSize (fun i hi => by
      fin_cases i <;> first | exact (hi rfl).elim | exact hreads | exact ready.key _ (by decide))
    ready.keyHeads ready.sample.1 ready.sample.2 ready.lookup.1 ready.lookup.2
  have hframe {i : Fin K} (hi :
      (∃ j ≠ 2, layout.request j = i) ∨ (∃ j, layout.flag j = i) ∨
        (∃ j, layout.row j = i) ∨ i = layout.writer 1) :
      lookedUp.workTapes i = c.workTapes i :=
    lookupResultTapes_frame layout c.workTapes symbol key i (layout.lookupFrame i hi)
  have hrequest (i : Fin 5) :
      lookedUp.workTapes (layout.request i) = tapeOfList (rowRequestWords request [] i) := by
    rcases eq_or_ne i 2 with rfl | hi
    · simp [lookedUp, layout.responseShared, lookupResultTapes, rowRequestWords, request, response]
    · rw [hframe (Or.inl ⟨i, hi, rfl⟩)]
      fin_cases i <;> first
        | exact (hi rfl).elim
        | exact layout.readsShared.symm ▸ hreads
        | exact ready.request _ (by decide) (by decide)
  have hsecond := hrunWrite lookedUp width start rows reads response hrequest ready.requestHeads
    (fun i => (hframe (Or.inr (Or.inl ⟨i, rfl⟩))).trans (ready.flag.1 i)) ready.flag.2
    (fun i => (hframe (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))).trans (ready.row.1 i)) ready.row.2
    ((hframe (Or.inr (Or.inr (Or.inr rfl)))).symm ▸ hrows) hpos
  have hlen : (eRowRequest request).length + 1 ≤ rowSize (descLen d) :=
    length_rowRequest_le d request le_rfl (by simp [request]) hreadBound
      (fun _ => exists_entry_of_lookupAction)
  have hcells : (next.elim [] (rowCells width)).length ≤ cells (descLen d) := by
    cases next
    · exact Nat.zero_le _
    · simpa [cells, width, length_rowCells] using tapes_le d
  have := Nat.mul_le_mul_left CF (Nat.pow_le_pow_left hlen DF)
  have := Nat.mul_le_mul_left CR (Nat.pow_le_pow_left hlen DR)
  dsimp only [request, next] at *
  refine ⟨(hfirst.seq hsecond.1).mono ?_ ?_, hsecond.2⟩ <;> dsimp only [time, space] <;> omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
