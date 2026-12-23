/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Native replay tape layouts, readiness invariants, and workspace indices

Defines the tape layout (`GateVisitTapes`, `ReplayVisitLayout`), live and entry invariants
(`ReplayLiveRegisters`, `ReplayVisitReady`), readout predicates (`replayWeightWordWidth`,
`replayReadTotal`, `replayReports`), scratch-word bounds (`ReplayScratchWord`,
`ReplayScratchWithin`), and the combined compiler-query workspace (`compiledReplayLayout`),
together with `simp` and `scoped grind` lemmas for tape indices, scratch origins, and register
separation.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA MultiTapeTM Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-- Work tapes shared by the native gate visit and its query phases.
A caller prepares the popped-frame interval before entering the visit. -/
structure GateVisitTapes (k : ℕ) where
  /-- The marked interval into which the popped gate is read. -/
  frame : Fin k
  /-- The reversed frame of the left or sole AND child. -/
  left : Fin k
  /-- The reversed frame of the right AND child. -/
  right : Fin k
  /-- The marked interval in which an OR child word is guessed. -/
  guess : Fin k
  /-- A flag whose false value tells the surrounding replay loop to reject. -/
  status : Fin k
  /-- The first three gate-kind bits at three work heads, in code order. -/
  tagBits : Fin 3 → Fin k

/-- The mutable tape layout of a replay visit. The gate register, guess register, status,
and weight stay live across visits. The scratch tapes return to their specified origins. -/
structure ReplayVisitLayout (k : ℕ) where
  /-- The tapes read by the gate dispatcher and transfer cases. -/
  gate : GateVisitTapes k
  /-- The live seed and weight register. -/
  weight : Fin k
  /-- The finite list of tapes to clear after each visit. -/
  scratch : List (Fin k)
  /-- The coordinate where each scratch word starts. -/
  origin : Fin k → ℤ
  /-- Each scratch tape is cleared once. -/
  scratch_nodup : scratch.Nodup
  /-- The four retained registers have distinct tapes. -/
  registers_nodup : [gate.frame, gate.guess, gate.status, weight].Nodup
  /-- The scratch sweep cannot overwrite retained registers. -/
  scratch_separate : ∀ i ∈ [gate.frame, gate.guess, gate.status, weight], i ∉ scratch
  /-- Every work tape is either a live register or a scratch tape. -/
  cover : ∀ i, i ∈ [gate.frame, gate.guess, gate.status, weight] ∨ i ∈ scratch

section LayoutLemmas

variable (layout : ReplayVisitLayout k)

/-- The frame register is not a scratch tape. -/
@[simp] theorem ReplayVisitLayout.frame_notMem_scratch : layout.gate.frame ∉ layout.scratch :=
  layout.scratch_separate _ (by simp)

/-- The guess register is not a scratch tape. -/
@[simp] theorem ReplayVisitLayout.guess_notMem_scratch : layout.gate.guess ∉ layout.scratch :=
  layout.scratch_separate _ (by simp)

/-- The status register is not a scratch tape. -/
@[simp] theorem ReplayVisitLayout.status_notMem_scratch : layout.gate.status ∉ layout.scratch :=
  layout.scratch_separate _ (by simp)

/-- The weight register is not a scratch tape. -/
@[simp] theorem ReplayVisitLayout.weight_notMem_scratch : layout.weight ∉ layout.scratch :=
  layout.scratch_separate _ (by simp)

/-- The frame register is distinct from the guess register. -/
theorem ReplayVisitLayout.frame_ne_guess : layout.gate.frame ≠ layout.gate.guess :=
  fun h => (List.nodup_cons.mp layout.registers_nodup).1 (by simp [h])

/-- The status register is distinct from the guess register. -/
theorem ReplayVisitLayout.status_ne_guess : layout.gate.status ≠ layout.gate.guess :=
  fun h => (List.nodup_cons.mp (List.nodup_cons.mp layout.registers_nodup).2).1 (by simp [h])

/-- The weight register is distinct from the guess register. -/
theorem ReplayVisitLayout.weight_ne_guess : layout.weight ≠ layout.gate.guess :=
  fun h => (List.nodup_cons.mp (List.nodup_cons.mp layout.registers_nodup).2).1 (by simp [h])

end LayoutLemmas

/-- The live part of a successful visit, before or after the scratch reset. -/
structure ReplayLiveRegisters {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop where
  /-- The native stack holds the pending gates in visit order. -/
  stack_eq : cfg.stack = pendingGateBits pending
  /-- The visit still records success. -/
  success : cfg.tapes.workTapeSymbols layout.gate.status = some true
  /-- The input head is at the left boundary. -/
  input_pos : cfg.tapes.inputPos = 0
  /-- The visit has emitted no verdict. -/
  output_nil : cfg.tapes.output = []
  /-- The gate register still has a complete marked interval for the next pop. -/
  frame_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.frame = tapeOfList word
  /-- The gate register is at its first cell. -/
  frame_pos : cfg.tapes.workTapePos layout.gate.frame = 0
  /-- The encoded seed and total occupy the weight register from cell zero. -/
  weight_word : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight)
  /-- The weight register is at its first cell. -/
  weight_pos : cfg.tapes.workTapePos layout.weight = 0
  /-- The head over the success flag stays at cell zero. -/
  status_pos : cfg.tapes.workTapePos layout.gate.status = 0

/-- The entry invariant for another visit. The guess register is marked, and the scratch
words are empty with their heads at their layout's origins. -/
structure ReplayVisitReady {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop
    extends ReplayLiveRegisters layout cfg pending weight where
  /-- Guessing can overwrite a complete fixed-width marked interval. -/
  guess_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.guess = tapeOfList word
  /-- The guess register is at its first cell. -/
  guess_pos : cfg.tapes.workTapePos layout.gate.guess = 0
  /-- All clearable scratch words are empty. -/
  scratch_blank : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i = fun _ => none
  /-- All scratch heads are back at their initial positions. -/
  scratch_pos : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = layout.origin i

/-- Transport `ReplayLiveRegisters` across an operation preserving frame, weight, and status
head coordinates. -/
theorem ReplayLiveRegisters.of_preserve {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {out : AuxPDA.Cfg k Bool Bool State' input}
    {pending pending' : List (Fin N)} {weight : ReplayWeightState}
    (live : ReplayLiveRegisters layout cfg pending weight)
    (hstack : out.stack = pendingGateBits pending')
    (hstatus : out.tapes.workTapeSymbols layout.gate.status = some true)
    (hin : out.tapes.inputPos = 0) (hout : out.tapes.output = [])
    (hframe : out.tapes.workTapes layout.gate.frame = cfg.tapes.workTapes layout.gate.frame ∧
      out.tapes.workTapePos layout.gate.frame = cfg.tapes.workTapePos layout.gate.frame)
    (hweight : out.tapes.workTapes layout.weight = cfg.tapes.workTapes layout.weight ∧
      out.tapes.workTapePos layout.weight = cfg.tapes.workTapePos layout.weight)
    (hstatusPos : out.tapes.workTapePos layout.gate.status =
      cfg.tapes.workTapePos layout.gate.status) :
    ReplayLiveRegisters layout out pending' weight :=
  let ⟨word, hw, ht⟩ := live.frame_word
  ⟨hstack, hstatus, hin, hout, ⟨word, hw, hframe.1.trans ht⟩, hframe.2.trans live.frame_pos,
    hweight.1.trans live.weight_word, hweight.2.trans live.weight_pos,
    hstatusPos.trans live.status_pos⟩

/-- Replacing the control state preserves `ReplayVisitReady`. -/
theorem ReplayVisitReady.withState {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (state : Option State') :
    ReplayVisitReady layout ⟨cfg.tapes.withState state, cfg.stack⟩ pending weight :=
  let ⟨⟨a, b, c, d, e, f, g, h, i⟩, j, k, l, m⟩ := ready
  ⟨⟨a, b, c, d, e, f, g, h, i⟩, j, k, l, m⟩

/-- The starting head bound of a ready visit comes from the scratch origins and the
zero coordinates of the four live registers. -/
theorem ReplayVisitReady.abs_workTapePos_le {State : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (radius : ℕ)
    (horigin : ∀ i ∈ layout.scratch, |layout.origin i| ≤ (radius : ℤ)) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ) := fun i => by
  rcases layout.cover i with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [ready.frame_pos, ready.guess_pos, ready.status_pos, ready.weight_pos]
  · rw [ready.scratch_pos i hi]
    exact horigin i hi

/-- Width of the seed and total-weight register for a compiled replay. -/
def replayWeightWordWidth (count potential : ℕ) : ℕ :=
  2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1 + potential.size

/-- Unfolding equation for `replayWeightWordWidth`. -/
theorem replayWeightWordWidth_eq (count potential : ℕ) :
    replayWeightWordWidth count potential =
      2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1 + potential.size := by rfl

/-- Any accumulator total within `potential` fits in `replayWeightWordWidth count potential`. -/
theorem length_encReplayWeightState_le {count total potential : ℕ}
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength count 0) → Bool) (h : total ≤ potential) :
    (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤
      replayWeightWordWidth count potential := by
  change (delimit (List.ofFn seed) ++ encNat total).length ≤ _
  simpa only [List.length_append, length_delimit, List.length_ofFn, encNat_apply,
    ← Nat.size_eq_bits_len, replayWeightWordWidth] using
    Nat.add_le_add_left (Nat.size_le_size h) (2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1)

/-- Read the little-endian total from the accumulator after skipping its framed seed.
Only the first `width` cells of the allocated word can contribute to the readout. -/
def replayReadTotal {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (cfg : AuxPDA.Cfg k Bool Bool State input) : ℕ :=
  ofBits (dropDelimited ((List.range width).filterMap fun (i : ℕ) =>
    cfg.tapes.workTapes layout.weight (i : ℤ)))

/-- Mapping the control state leaves `replayReadTotal` unchanged. -/
@[simp] theorem replayReadTotal_mapState {State State' : Type}
    (layout : ReplayVisitLayout k) (width : ℕ) (cfg : AuxPDA.Cfg k Bool Bool State input)
    (f : Option State → Option State') :
    replayReadTotal layout width (cfg.mapState f) = replayReadTotal layout width cfg := by rfl

/-- Reading the weight tape recovers `weight.total` whenever the encoded word fits in `width`. -/
theorem replayReadTotal_of_weightWord {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (weight : ReplayWeightState)
    (ht : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight))
    (hw : (encReplayWeightState weight).length ≤ width) :
    replayReadTotal layout width cfg = weight.total := by
  let bits := encReplayWeightState weight
  have hword : ((List.range width).filterMap fun (i : ℕ) => tapeOfList bits (i : ℤ)) = bits := by
    rw [show (fun i : ℕ => tapeOfList bits (i : ℤ)) = fun i => bits[i]? from
        funext (tapeOfList_ofNat bits),
      show width = bits.length + (width - bits.length) from (Nat.add_sub_of_le hw).symm,
      List.range_add, List.filterMap_append, List.filterMap_range_getElem?,
      List.filterMap_eq_nil_iff.mpr fun i hi =>
        let ⟨_, _, he⟩ := List.mem_map.mp hi
        he ▸ List.getElem?_eq_none_iff.mpr (Nat.le_add_right _ _), List.append_nil]
  rw [replayReadTotal, ht, hword]
  change ofBits (dropDelimited (delimit weight.seed ++ encNat weight.total)) = weight.total
  rw [dropDelimited_delimit_append, ofBits_encNat]

/-- A completed occurrence trace reports the total at a successful replay exit. -/
@[expose] def replayReports {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (machine : CountingAuxPDA k Bool Bool State) (start : AuxPDA.Cfg k Bool Bool State input)
    (target : ℕ) (indices : List ℕ) : Prop :=
  ∃ out, machine.runBranch start indices = some out ∧ out.Halted ∧
    out.tapes.workTapeSymbols layout.gate.status = some true ∧
    replayReadTotal layout width out = target

/-! ### Scratch-word invariants -/

/-- A scratch tape holds one contiguous word at its reset origin. Its head is on the word
or the blank cell immediately after it. -/
@[expose] def ReplayScratchWord (tape : ℤ → Option Bool) (head origin : ℤ) (width : ℕ) : Prop :=
  ∃ (word : List Bool) (offset : ℕ), word.length ≤ width ∧ offset ≤ word.length ∧
    tape = (fun z => tapeOfList word (z - origin)) ∧ head = (offset : ℤ) + origin

/-- Monotonicity of `ReplayScratchWord` in the width bound. -/
theorem ReplayScratchWord.mono {tape : ℤ → Option Bool} {head origin : ℤ} {a b : ℕ}
    (h : ReplayScratchWord tape head origin a) (hle : a ≤ b) :
    ReplayScratchWord tape head origin b :=
  let ⟨w, o, hl, hp, ht, hh⟩ := h
  ⟨w, o, hl.trans hle, hp, ht, hh⟩

/-- A word of length at most `width` placed at its origin satisfies `ReplayScratchWord`. -/
theorem replayScratchWord_atOrigin (word : List Bool) {origin : ℤ} {width : ℕ}
    (hwidth : word.length ≤ width) :
    ReplayScratchWord (fun z => tapeOfList word (z - origin)) origin origin width :=
  ⟨word, 0, hwidth, Nat.zero_le _, rfl, (zero_add _).symm⟩

/-- A blank tape with head at its origin satisfies `ReplayScratchWord`. -/
theorem replayScratchWord_blank (origin : ℤ) (width : ℕ) :
    ReplayScratchWord (fun _ => none) origin origin width := by
  simpa using replayScratchWord_atOrigin (origin := origin) [] (Nat.zero_le width)

/-- Every scratch tape of `layout` holds a contiguous word of length at most `width`. -/
@[expose] def ReplayScratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : Cfg k Bool State input) (width : ℕ) : Prop :=
  ∀ i ∈ layout.scratch, ReplayScratchWord (cfg.workTapes i) (cfg.workTapePos i)
    (layout.origin i) width

/-- Monotonicity of `ReplayScratchWithin` in the width bound. -/
theorem ReplayScratchWithin.mono {State : Type} {layout : ReplayVisitLayout k}
    {cfg : Cfg k Bool State input} {a b : ℕ} (h : ReplayScratchWithin layout cfg a) (hle : a ≤ b) :
    ReplayScratchWithin layout cfg b := fun i hi => (h i hi).mono hle

/-- Pushing a word leaves the head at its right boundary, where the reset sweep can start. -/
theorem ReplayScratchWithin.moveHeadToEnd {State : Type} {layout : ReplayVisitLayout k}
    {cfg : Cfg k Bool State input} {width : ℕ} (h : ReplayScratchWithin layout cfg width)
    (i : Fin k) (word : List Bool) (hlen : word.length ≤ width)
    (ht : cfg.workTapes i = (fun z => tapeOfList word (z - layout.origin i))) :
    ReplayScratchWithin layout
      { cfg with workTapePos := (Function.update cfg.workTapePos i
          ((word.length : ℤ) + layout.origin i)) } width := fun j hj => by
  by_cases he : j = i
  · subst j
    exact ⟨word, word.length, hlen, le_rfl, ht, Function.update_self _ _ _⟩
  · simpa only [Function.update_of_ne he] using h j hj

/-! ### Combined compiler-query workspace -/

/-- Four retained registers, eight local scratch registers, and a separate block for each
callback. Each callback's final tape supplies its stored input prefix. -/
abbrev replayWorkTapes (kw ki ko : ℕ) : ℕ :=
  12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1 + 1)

/-- Embed the 12 fixed registers into the combined workspace. -/
@[expose] def replayRegister (kw ki ko : ℕ) : Fin 12 ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.castLEEmb (by unfold replayWorkTapes; omega)

/-- Embed the weight-query tapes into the combined workspace. -/
@[expose] def replayWeightQuery (kw ki ko : ℕ) :
    Fin (kw + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  ((Fin.natAddEmb 12).trans (Fin.castAddEmb (ki + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

/-- Embed the gate-kind-query tapes into the combined workspace. -/
@[expose] def replayKindQuery (kw ki ko : ℕ) : Fin (ki + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  (Fin.natAddEmb (12 + (kw + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

/-- Embed the OR-child-query tapes into the combined workspace. -/
@[expose] def replayOrQuery (kw ki ko : ℕ) : Fin (ko + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.natAddEmb (12 + (kw + 1 + 1) + (ki + 1 + 1))

/-- Value of a fixed register index in the combined workspace. -/
@[simp, scoped grind =] theorem replayRegister_val {kw ki ko : ℕ} (r : Fin 12) :
    (replayRegister kw ki ko r).val = r.val := rfl

/-- Value of a weight-query tape index in the combined workspace. -/
@[simp, scoped grind =] theorem replayWeightQuery_val {kw ki ko : ℕ}
    (j : Fin (kw + 1 + 1)) : (replayWeightQuery kw ki ko j).val = 12 + j.val := rfl

/-- Value of a gate-kind-query tape index in the combined workspace. -/
@[simp, scoped grind =] theorem replayKindQuery_val {kw ki ko : ℕ}
    (j : Fin (ki + 1 + 1)) :
    (replayKindQuery kw ki ko j).val = 12 + (kw + 1 + 1) + j.val := rfl

/-- Value of an OR-child-query tape index in the combined workspace. -/
@[simp, scoped grind =] theorem replayOrQuery_val {kw ki ko : ℕ}
    (j : Fin (ko + 1 + 1)) :
    (replayOrQuery kw ki ko j).val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val := rfl

/-- Membership characterization for the weight-query block. -/
theorem mem_range_replayWeightQuery_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayWeightQuery kw ki ko) ↔ 12 ≤ i.val ∧ i.val < 12 + (kw + 1 + 1) :=
  ⟨fun ⟨j, hj⟩ => by
      have := congrArg Fin.val hj
      grind,
   fun ⟨_, _⟩ => ⟨⟨i.val - 12, by omega⟩, Fin.ext (by simp; omega)⟩⟩

/-- Membership characterization for the gate-kind-query block. -/
theorem mem_range_replayKindQuery_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayKindQuery kw ki ko) ↔
      12 + (kw + 1 + 1) ≤ i.val ∧ i.val < 12 + (kw + 1 + 1) + (ki + 1 + 1) :=
  ⟨fun ⟨j, hj⟩ => by
      have := congrArg Fin.val hj
      grind,
   fun ⟨_, _⟩ => ⟨⟨i.val - (12 + (kw + 1 + 1)), by omega⟩, Fin.ext (by simp; omega)⟩⟩

/-- Membership characterization for the OR-child-query block. -/
theorem mem_range_replayOrQuery_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayOrQuery kw ki ko) ↔ 12 + (kw + 1 + 1) + (ki + 1 + 1) ≤ i.val :=
  ⟨fun ⟨j, hj⟩ => by
      have := congrArg Fin.val hj
      grind,
   fun _ =>
     ⟨⟨i.val - (12 + (kw + 1 + 1) + (ki + 1 + 1)), by
        have := i.isLt
        unfold replayWorkTapes at this
        omega⟩,
      Fin.ext (by simp; omega)⟩⟩

/-- The concrete tape layout of the compiled replay machine. -/
@[expose] def compiledReplayLayout (kw ki ko : ℕ) :
    ReplayVisitLayout (replayWorkTapes kw ki ko) where
  gate :=
    { frame := replayRegister kw ki ko 0
      guess := replayRegister kw ki ko 1
      status := replayRegister kw ki ko 2
      left := replayOrQuery kw ki ko (Fin.last ko).castSucc
      right := replayRegister kw ki ko 10
      tagBits := fun i => replayRegister kw ki ko ((Fin.natAdd 7 i).castAdd 2) }
  weight := replayRegister kw ki ko 3
  scratch := (List.finRange _).filter fun i => 4 ≤ i.val
  origin := fun i => if i = replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∨
      i = replayKindQuery kw ki ko (Fin.last (ki + 1)) ∨
      i = replayOrQuery kw ki ko (Fin.last (ko + 1)) then 1 else 0
  scratch_nodup := (List.nodup_finRange _).filter _
  registers_nodup := by simp [List.nodup_cons, Fin.ext_iff]
  scratch_separate := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> simp
  cover i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Fin.ext_iff, replayRegister_val]; omega

/-- The frame register of `compiledReplayLayout` is register `0`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_frame (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).gate.frame = replayRegister kw ki ko 0 := rfl

/-- The guess register of `compiledReplayLayout` is register `1`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_guess (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).gate.guess = replayRegister kw ki ko 1 := rfl

/-- The status register of `compiledReplayLayout` is register `2`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_status (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).gate.status = replayRegister kw ki ko 2 := rfl

/-- The left child tape of `compiledReplayLayout` is the OR query's output tape. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_left (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).gate.left = replayOrQuery kw ki ko (Fin.last ko).castSucc := rfl

/-- The right child tape of `compiledReplayLayout` is register `10`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_right (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).gate.right = replayRegister kw ki ko 10 := rfl

/-- The tag-bit tapes of `compiledReplayLayout` are registers `7, 8, 9`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_gate_tagBits (kw ki ko : ℕ)
    (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i =
      replayRegister kw ki ko ((Fin.natAdd 7 i).castAdd 2) := rfl

/-- The weight register of `compiledReplayLayout` is register `3`. -/
@[simp, scoped grind =] theorem compiledReplayLayout_weight (kw ki ko : ℕ) :
    (compiledReplayLayout kw ki ko).weight = replayRegister kw ki ko 3 := rfl

/-- Scratch membership in `compiledReplayLayout` is equivalent to `4 ≤ i.val`. -/
@[simp] theorem mem_compiledReplayLayout_scratch_iff {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko)) :
    i ∈ (compiledReplayLayout kw ki ko).scratch ↔ 4 ≤ i.val := by simp [compiledReplayLayout]

/-- Index-valued formula for the scratch origin of any tape in `compiledReplayLayout`. -/
@[scoped grind =] theorem compiledReplayLayout_origin_apply {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko)) :
    (compiledReplayLayout kw ki ko).origin i =
      if i.val = 12 + (kw + 1) ∨ i.val = 12 + (kw + 1 + 1) + (ki + 1) ∨
        i.val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1) then 1 else 0 := by
  simp [compiledReplayLayout, Fin.ext_iff]

/-- Every tape origin in `compiledReplayLayout` has absolute value at most `1`. -/
theorem compiledReplayLayout_origin_le (kw ki ko : ℕ) (i : Fin (replayWorkTapes kw ki ko)) :
    |(compiledReplayLayout kw ki ko).origin i| ≤ 1 := by
  rw [compiledReplayLayout_origin_apply]
  split <;> decide

/-- Any ready configuration in `compiledReplayLayout` has every work head within radius `1`. -/
theorem compiledReplayLayout_ready_head_bound {kw ki ko count : ℕ} {State : Type}
    {input : List Bool} {c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input}
    {pending : List (Fin count)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) c pending weight) :
    ∀ i, |c.tapes.workTapePos i| ≤ 1 :=
  ready.abs_workTapePos_le 1 fun i _ => compiledReplayLayout_origin_le kw ki ko i

/-- The 4-tape input embedding for the weight callback. -/
@[expose] def replayWeightInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) :=
  ⟨![replayWeightQuery kw ki ko (Fin.last (kw + 1)), replayRegister kw ki ko 0,
     replayRegister kw ki ko 4, replayRegister kw ki ko 3],
   by intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

/-- The 3-tape output-copy embedding for committing the weight callback answer. -/
@[expose] def replayWeightOutput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) :=
  ⟨![replayRegister kw ki ko 3, replayWeightQuery kw ki ko (Fin.last kw).castSucc,
     replayRegister kw ki ko 4],
   by intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

/-- The 3-tape framing embedding for the gate-kind callback. -/
@[expose] def replayKindInput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) :=
  ⟨![replayKindQuery kw ki ko (Fin.last (ki + 1)), replayRegister kw ki ko 0,
     replayRegister kw ki ko 5],
   by intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

/-- The 7-tape decoder embedding for the gate-kind callback. -/
@[expose] def replayKindOutput (kw ki ko : ℕ) : Fin 7 ↪ Fin (replayWorkTapes kw ki ko) :=
  ⟨![replayRegister kw ki ko 7, replayRegister kw ki ko 8, replayRegister kw ki ko 9,
     replayOrQuery kw ki ko (Fin.last ko).castSucc, replayRegister kw ki ko 10,
     replayKindQuery kw ki ko (Fin.last ki).castSucc, replayRegister kw ki ko 11],
   by intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

/-- The 4-tape input embedding for the OR-child callback. -/
@[expose] def replayOrInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) :=
  ⟨![replayOrQuery kw ki ko (Fin.last (ko + 1)), replayRegister kw ki ko 0,
     replayRegister kw ki ko 6, replayRegister kw ki ko 1],
   by intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

/-- Slot evaluation for `replayWeightInput`. -/
@[simp] theorem replayWeightInput_apply (kw ki ko : ℕ) (j : Fin 4) :
    replayWeightInput kw ki ko j =
      ![replayWeightQuery kw ki ko (Fin.last (kw + 1)), replayRegister kw ki ko 0,
        replayRegister kw ki ko 4, replayRegister kw ki ko 3] j := rfl

/-- Slot evaluation for `replayWeightOutput`. -/
@[simp] theorem replayWeightOutput_apply (kw ki ko : ℕ) (j : Fin 3) :
    replayWeightOutput kw ki ko j =
      ![replayRegister kw ki ko 3, replayWeightQuery kw ki ko (Fin.last kw).castSucc,
        replayRegister kw ki ko 4] j := rfl

/-- Slot evaluation for `replayKindInput`. -/
@[simp] theorem replayKindInput_apply (kw ki ko : ℕ) (j : Fin 3) :
    replayKindInput kw ki ko j =
      ![replayKindQuery kw ki ko (Fin.last (ki + 1)), replayRegister kw ki ko 0,
        replayRegister kw ki ko 5] j := rfl

/-- Slot evaluation for `replayKindOutput`. -/
@[simp] theorem replayKindOutput_apply (kw ki ko : ℕ) (j : Fin 7) :
    replayKindOutput kw ki ko j =
      ![replayRegister kw ki ko 7, replayRegister kw ki ko 8, replayRegister kw ki ko 9,
        replayOrQuery kw ki ko (Fin.last ko).castSucc, replayRegister kw ki ko 10,
        replayKindQuery kw ki ko (Fin.last ki).castSucc, replayRegister kw ki ko 11] j := rfl

/-- Slot evaluation for `replayOrInput`. -/
@[simp] theorem replayOrInput_apply (kw ki ko : ℕ) (j : Fin 4) :
    replayOrInput kw ki ko j =
      ![replayOrQuery kw ki ko (Fin.last (ko + 1)), replayRegister kw ki ko 0,
        replayRegister kw ki ko 6, replayRegister kw ki ko 1] j := rfl

/-- Membership characterization for `replayWeightInput`. -/
theorem mem_range_replayWeightInput_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayWeightInput kw ki ko) ↔
      i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 12 + (kw + 1) :=
  ⟨fun ⟨j, hj⟩ => by fin_cases j <;> simp [Fin.ext_iff] at hj <;> omega, by
    rintro (h | h | h | h)
    exacts [⟨1, Fin.ext (by simp [h])⟩, ⟨3, Fin.ext (by simp [h])⟩,
      ⟨2, Fin.ext (by simp [h])⟩, ⟨0, Fin.ext (by simp [h])⟩]⟩

/-- Membership characterization for `replayKindOutput`. -/
theorem mem_range_replayKindOutput_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayKindOutput kw ki ko) ↔
      (7 ≤ i.val ∧ i.val < 12) ∨ i.val = 12 + (kw + 1 + 1) + ki ∨
        i.val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko :=
  ⟨fun ⟨j, hj⟩ => by fin_cases j <;> simp [Fin.ext_iff] at hj <;> omega, by
    rintro (⟨h1, h2⟩ | h | h)
    · have : i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
      rcases this with h | h | h | h | h
      exacts [⟨0, Fin.ext (by simp [h])⟩, ⟨1, Fin.ext (by simp [h])⟩,
        ⟨2, Fin.ext (by simp [h])⟩, ⟨4, Fin.ext (by simp [h])⟩, ⟨6, Fin.ext (by simp [h])⟩]
    · exact ⟨5, Fin.ext (by simp [h])⟩
    · exact ⟨3, Fin.ext (by simp [h])⟩⟩

/-- Membership characterization for `replayOrInput`. -/
theorem mem_range_replayOrInput_iff {kw ki ko : ℕ}
    {i : Fin (replayWorkTapes kw ki ko)} :
    i ∈ Set.range (replayOrInput kw ki ko) ↔
      i.val = 0 ∨ i.val = 1 ∨ i.val = 6 ∨ i.val = 12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1) :=
  ⟨fun ⟨j, hj⟩ => by fin_cases j <;> simp [Fin.ext_iff] at hj <;> omega, by
    rintro (h | h | h | h)
    exacts [⟨1, Fin.ext (by simp [h])⟩, ⟨3, Fin.ext (by simp [h])⟩,
      ⟨2, Fin.ext (by simp [h])⟩, ⟨0, Fin.ext (by simp [h])⟩]⟩

/-- The first three decoder slots match the layout's `tagBits`. -/
theorem replayKindOutput_tagBits (kw ki ko : ℕ) (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i =
      replayKindOutput kw ki ko ((i.castAdd 2).castAdd 2) := by fin_cases i <;> rfl

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
