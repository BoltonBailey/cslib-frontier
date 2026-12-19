/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.VisitMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases

/-!
# Compiled replay visit phases, bounds, and correctness

Instantiates `nativeReplayVisit` on the combined workspace (`compiledReplayLayout`), packages
buffered deterministic callbacks (`ReplayBufferedQuery`), and proves `compiledReplayVisit_correct`
with uniform linear overhead bounds (`replayVisitOverhead`).
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA MultiTapeTM
open MultiTapeTM.ComputableInSpaceWithOutput MultiTapeCTM.GuessMachine Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-! ### Compiled visit machine and buffered callbacks -/

/-- Weight-advance callback bound to the compiled workspace embeddings. -/
private noncomputable abbrev compiledReplayWeightAdvance {kw : ℕ} (ki ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) :=
  advanceNativeReplayWeight tm (replayWeightQuery kw ki ko)
    (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko)

/-- Gate-kind inspection callback bound to the compiled workspace embeddings. -/
private noncomputable abbrev compiledReplayInspection {ki : ℕ} (kw ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) :=
  inspectGateAnswer tm (replayKindQuery kw ki ko)
    (replayKindInput kw ki ko) (replayKindOutput kw ki ko)

/-- Packed OR-child check bound to the compiled workspace embeddings. -/
private noncomputable abbrev compiledReplayOrCheck {ko : ℕ} (kw ki : ℕ) {Q : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q) :=
  packedOrCheck tm (replayOrQuery kw ki ko) (replayOrInput kw ki ko)

/-- The three stored-prefix callbacks share the retained registers of one replay visit.
The OR callback's output tape doubles as the left child tape of the inspection phase. -/
noncomputable def compiledReplayVisit {kw ki ko : ℕ} {Qw Qi Qo : Type}
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :=
  nativeReplayVisit (compiledReplayLayout kw ki ko)
    (compiledReplayWeightAdvance ki ko weight)
    (compiledReplayInspection kw ko kind)
    (compiledReplayOrCheck kw ki orChild)

/-- The compiled visit machine has a finite state space whenever its three callbacks do. -/
theorem compiledReplayVisit_finite {kw ki ko : ℕ} {Qw Qi Qo : Type}
    [Finite Qw] [Finite Qi] [Finite Qo]
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :
    (fun {State : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool State) =>
      Finite State) (compiledReplayVisit weight kind orChild) := by
  let : Finite (GateKind Unit) := Finite.of_equiv _ (GateKind.equivSum Unit).symm
  let {Check : Type} [Finite Check] (tag : GateKind Unit) : Finite (GateCaseState Check tag) := by
    cases tag with
    | leaf | or => infer_instance
    | and inputs => cases inputs <;> infer_instance
  let (scratch : List (Fin (replayWorkTapes kw ki ko))) (packed : Bool) :
      Finite ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) := by
    cases packed <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact inferInstance
  simp only [ite_true]
  change Finite ((_ ⊕ (_ ⊕ Option (Σ tag : GateKind Unit, GateCaseState _ tag))) ⊕ _)
  repeat' first | exact inferInstance | refine @Finite.instSum _ _ ?_ ?_

/-- Workspace budget covering a register word plus the logarithmic physical-input window. -/
def replayQueryBudget {R A : Type} (encR : R ↪ List Bool) (encA : A ↪ List Bool)
    (p : R × A) : ℕ :=
  (encR p.1).length + ((encA p.2).length.log2 + 1)

/-- Lift an in-space query using compiler parameters on the read-only input directly to a
buffered deterministic query machine with polynomial clock and logarithmic workspace. -/
theorem exists_replayBufferedQuery_of_budget {R A B : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) (encB : B ↪ List Bool) (s t : A → ℕ)
    (hs : ComputableInSpaceWithOutput s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpaceWithOutput t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    {f : R × A → B} (widthFactor : ℕ)
    (hf : let budget := replayQueryBudget encR encA
      CoversContext encR encA budget →
      ComputableInSpaceWithOutput (fun p => s p.2) (encProd encR encA) encNat budget →
      (fun p : R × A => s p.2) ≼ budget →
      ComputableInSpaceWithOutput (fun p => t p.2) (encProd encR encA) encNat budget →
      ComputableInSpaceWithOutput f (encProd encR encA) encB budget) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B d W : ℕ),
      ∀ r a, (encR r).length ≤ widthFactor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encR r) (encB (f (r, a)))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let budget := replayQueryBudget encR encA
  have hlog : (fun p : R × A => (encA p.2).length.log2 + 1) ≼ budget :=
    .of_le fun _ => Nat.le_add_left _ _
  have hctx : CoversContext encR encA budget :=
    .of_le fun p => Nat.add_le_add_left (Nat.le_succ _) (encR p.1).length
  obtain ⟨r, hr⟩ := hradius
  obtain ⟨k, Q, hQ, tm, B, d, W, hRun⟩ := exists_prefixQuery_of_inSpace
    (fun p : R × A => (encR p.1).length ≤ widthFactor * ((encA p.2).length.log2 + 1))
    (widthFactor + 1) (hf hctx (budget_ofInput hs hctx hlog) (.trans ⟨r, fun p => hr p.2⟩ hlog)
      (budget_ofInput ht hctx hlog)) hctx fun p hp => by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right hp _
  refine ⟨k, Q, hQ, tm, B, d, W, fun reg a hreq => ⟨fun layout tapes heads stack => ?_⟩⟩
  obtain ⟨t', ht', h⟩ := hRun (reg, a) hreq
  obtain ⟨hs', hres⟩ := h layout tapes heads
  obtain ⟨hc, ⟨trace, ⟨_, htr⟩, _⟩⟩ := hres stack
  exact ⟨2 * t', ht', hc, hs', trace, htr⟩

/-- Uniform linear overhead per visit in terms of workspace tape counts and register widths. -/
@[expose] def replayVisitOverhead (kw ki ko count width : ℕ) : ℕ :=
  (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (count.size + width + 1)

/-- The successful branches of a visit realize exactly the online stack update. For a legal
choice, the resulting pending stack identifies a unique native occurrence trace. -/
structure ReplayVisitCorrect {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState) : Prop where
  /-- Every halting branch with true status implements a legal online `replayGate` step. -/
  sound : ∀ trace out, body.runBranch entry trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
      some next ∧ ReplayVisitReady layout out next weight
  /-- Every legal online `replayGate` step has a unique successful native occurrence trace. -/
  complete : ∀ choice next,
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
    ∃! trace, ∃ out, body.runBranch entry trace = some out ∧ out.Halted ∧
      ReplayVisitReady layout out next weight

/-! ### Private cost, scratch-width, and phase certificates -/

section CompiledPhases

variable {kw ki ko count : ℕ}

private abbrev wtCfg (kw ki ko : ℕ) (S : Type) (input : List Bool) :=
  AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input

private abbrev CfgOf {S : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S)
    (input : List Bool) :=
  wtCfg kw ki ko S input

private abbrev wPrepSteps (gate old : List Bool) : ℕ :=
  6 * gate.length + 15 + ((delimit gate).length + 1 + ((delimit gate).length + 2)) +
    (6 * (encProd encBits encBits (gate, old)).length + 15)

private abbrev wInstSteps (gate old next : List Bool) : ℕ :=
  (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))

private abbrev wRadius (kw ki ko : ℕ) (gate old next : List Bool) (spaceW : ℕ) : ℕ :=
  max (1 + wPrepSteps gate old)
    (max 1 (delimit gate).length + (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))) +
    wInstSteps gate old next

private abbrev iRadius (kw ki ko : ℕ) (gate old next : List Bool) (kind : GateKind (List Bool))
    (spaceW spaceI : ℕ) : ℕ :=
  let rw := wRadius kw ki ko gate old next spaceW
  max (rw + (6 * gate.length + 15))
    (max 1 rw + (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))) +
    (30 * (encGateKind encBits kind).length + 80)

private abbrev gateAnsWidth (kind : GateKind (List Bool)) : ℕ :=
  1 + (encGateKind encBits kind).length + (gateAnswerWord (.inr true) kind).length +
    (gateAnswerWord (.inr false) kind).length

private abbrev orScratchWidth (count width : ℕ) : ℕ :=
  width + (6 * count.size + 3) + (count.size + 1)

private structure VisitBounds where
  scratchWidth : ℕ
  popClock : ℕ
  preludeClock : ℕ
  caseClock : ℕ
  resetClock : ℕ
  caseRadius : ℕ

private abbrev VisitBounds.clock (b : VisitBounds) : ℕ :=
  b.popClock + (b.preludeClock + (b.caseClock + 1)) + b.resetClock

private abbrev VisitBounds.radius (b : VisitBounds) : ℕ :=
  max (1 + b.popClock) b.caseRadius + b.resetClock

private def visitBounds (kw ki ko count : ℕ) (gate oldWord newWord : List Bool)
    (answer : GateKind (List Bool)) (clockW spaceW clockI spaceI clockO spaceO : ℕ) : VisitBounds :=
  let width := (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length +
    (delimit gate).length + gateAnsWidth answer
  let preClock := wPrepSteps gate oldWord + clockW + wInstSteps gate oldWord newWord +
    (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
  let radI := iRadius kw ki ko gate oldWord newWord answer spaceW spaceI
  let queryRad := max 1 (max radI (delimit gate).length) +
    (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
  ⟨width, 2 * count.size + 3, preClock, 31 * count.size + 47 + clockO,
    2 * count.size + 1 +
      ((compiledReplayLayout kw ki ko).scratch.length * (4 * orScratchWidth count width + 5) + 2),
    max (radI + (28 * count.size + 41)) queryRad + (count.size + 3)⟩

private theorem visitBounds_le {width : ℕ} (g : Fin count) (kind : GateKind (Fin count))
    (oldWord newWord : List Bool) (hold : oldWord.length ≤ width) (hnew : newWord.length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    let b := visitBounds kw ki ko count (finWord g) oldWord newWord
      (kind.map fun child => (finWord child).reverse) clockW spaceW clockI spaceI clockO spaceO
    let overhead := replayVisitOverhead kw ki ko count width
    b.clock ≤ clockW + clockI + clockO + overhead ∧
      b.radius ≤ spaceW + spaceI + spaceO + overhead := by
  intro b overhead
  let gate := finWord g
  let answer := kind.map fun child => (finWord child).reverse
  let digits := count.size
  let tapes := replayWorkTapes kw ki ko
  let scratch := (compiledReplayLayout kw ki ko).scratch.length
  let span := digits + width + 1
  have he : overhead = 350 * span + scratch * (75 * span) + tapes * (3 * span) := by
    change (350 + scratch * 75 + tapes * 3) * span = _
    simp only [Nat.add_mul, Nat.mul_assoc]
  have hgate : gate.length = digits := length_finWord g
  have hframe : (delimit gate).length = 2 * digits + 1 := by enc_len [hgate]
  have hpair :
      (encProd encBits encBits (gate, oldWord)).length = 2 * digits + 1 + oldWord.length := by
    enc_len [hgate]
  have hanswer : (encGateKind encBits answer).length ≤ 3 * digits + 4 := by
    cases kind with
    | leaf _ | or =>
      change 2 ≤ _
      omega
    | and xs => cases xs with
      | unary c =>
        change (finWord c).reverse.length + 3 ≤ _
        simp [digits]
        omega
      | binary l r =>
        change (encProd encBits encBits ((finWord l).reverse, (finWord r).reverse)).length + 3 ≤ _
        enc_len [List.length_reverse, length_finWord]
  have hchild (left : Bool) : (gateAnswerWord (.inr left) answer).length ≤ digits := by
    cases kind with
    | leaf _ | or => exact Nat.zero_le _
    | and xs =>
      cases xs <;> cases left <;> simp [answer, GateKind.map, AndInputs.map, gateAnswerWord, digits]
  have hscratch : b.scratchWidth ≤ 11 * digits + 3 * width + 9 := by
    change (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length +
      (delimit gate).length + gateAnsWidth answer ≤ _
    have := hchild true
    have := hchild false
    dsimp only [gateAnsWidth, answer, digits] at *
    enc_len [hpair, hframe]
  have hreset : b.resetClock ≤ 2 * digits + 3 + scratch * (75 * span) := by
    have := Nat.mul_le_mul_left scratch
      (show 4 * orScratchWidth count b.scratchWidth + 5 ≤ 75 * span by
        dsimp only [orScratchWidth, span]; omega)
    dsimp only [b, visitBounds, scratch, digits] at *
    omega
  have hO : b.preludeClock ≤ clockW + clockI + 120 * digits + 12 * width + 273 ∧
      b.caseRadius ≤
        149 * digits + 12 * width + 320 + spaceW + spaceI + spaceO + 3 * tapes := by
    have := Nat.sub_le tapes (kw + 1 + 1)
    have := Nat.sub_le tapes (ki + 1 + 1)
    have := Nat.sub_le tapes (ko + 1 + 1)
    dsimp only [b, visitBounds, iRadius, wRadius, wPrepSteps, wInstSteps,
      gate, answer, digits, tapes] at hgate hframe hpair hanswer ⊢
    rw [hgate, hframe, hpair]
    omega
  have htapes : 3 * tapes ≤ tapes * (3 * span) := by
    simpa only [Nat.mul_comm 3 tapes] using
      Nat.mul_le_mul_left tapes (show 3 ≤ 3 * span by dsimp only [span]; omega)
  rw [he]
  constructor <;> (
    dsimp only [VisitBounds.clock, VisitBounds.radius, b, visitBounds, span, digits] at *
    omega)

private noncomputable abbrev PreMach {Qw Qi : Type} (weightTM : MultiTapeTM (kw + 1) Bool Qw)
    (kindTM : MultiTapeTM (ki + 1) Bool Qi) :=
  (compiledReplayWeightAdvance ki ko weightTM).seq (compiledReplayInspection kw ko kindTM)

private theorem gateKind_map_unit {α β : Type} (f : α → β) (kind : GateKind α) :
    (kind.map f).map (fun _ => ()) = kind.map (fun _ => ()) := by
  cases kind with | leaf _ | or => rfl | and c => cases c <;> rfl

private theorem replayVisitWasOr_of_tags {S T : Type} {layout : ReplayVisitLayout k}
    {c : AuxPDA.Cfg k Bool Bool S input} {d : AuxPDA.Cfg k Bool Bool T input} {tag : GateKind Unit}
    (htag : gateVisitKind layout.gate c.tapes.inputSymbol c.tapes.workTapeSymbols c.topSym = tag)
    (h : ∀ i : Fin 3, d.tapes.workTapes (layout.gate.tagBits i) =
        c.tapes.workTapes (layout.gate.tagBits i) ∧
      d.tapes.workTapePos (layout.gate.tagBits i) = c.tapes.workTapePos (layout.gate.tagBits i)) :
    Dispatch.selected (replayVisitWasOr layout) d = match tag with | .or => true | _ => false := by
  have ht i : d.tapes.workTapeSymbols (layout.gate.tagBits i) =
      c.tapes.workTapeSymbols (layout.gate.tagBits i) := by
    change d.tapes.workTapes _ (d.tapes.workTapePos _) = _
    rw [(h i).1, (h i).2]
    rfl
  have he : gateVisitKind layout.gate d.tapes.inputSymbol d.tapes.workTapeSymbols d.topSym = tag :=
    by simpa only [gateVisitKind, ht 0, ht 1, ht 2] using htag
  change (match gateVisitKind layout.gate d.tapes.inputSymbol d.tapes.workTapeSymbols d.topSym with
    | .or => true | _ => false) = _
  rw [he]
  cases tag <;> rfl

variable {Qw Qi Qo : Type}
  {weightTM : MultiTapeTM (kw + 1) Bool Qw} {kindTM : MultiTapeTM (ki + 1) Bool Qi}
  {orTM : MultiTapeTM (ko + 1) Bool Qo}
  {C : LayeredSemiUnboundedCircuit (Fin count)} [DecidableRel C.orChild]
  {g : Fin count} {pending : List (Fin count)} {old next : ReplayWeightState}
  {clockW spaceW clockI spaceI clockO spaceO : ℕ}
  {cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input}

private structure WeightOut (weightTM : MultiTapeTM (kw + 1) Bool Qw) (g : Fin count)
    (pending : List (Fin count)) (old next : ReplayWeightState) (clockW spaceW : ℕ)
    (cfg : wtCfg kw ki ko Unit input) where
  popTrace : List ℕ
  popped : wtCfg kw ki ko (Unit ⊕ RewindWorkState) input
  weightTrace : List ℕ
  after : CfgOf (compiledReplayWeightAdvance ki ko weightTM) input
  pop : popTrace.length ≤ 2 * count.size + 3 ∧
    (popGateRegister (compiledReplayLayout kw ki ko).gate.frame).runBranch
      (Sequential.left (rewindAuxWorkWord (compiledReplayLayout kw ki ko).gate.frame) cfg)
      popTrace = some popped ∧ popped.Halted
  weight : weightTrace.length ≤ wPrepSteps (finWord g) (encReplayWeightState old) + clockW +
      wInstSteps (finWord g) (encReplayWeightState old) (encReplayWeightState next) ∧
    (compiledReplayWeightAdvance ki ko weightTM).runBranch
      (Sequential.start (compiledReplayWeightAdvance ki ko weightTM) popped) weightTrace =
      some after ∧ after.Halted
  headBound : HeadBound (compiledReplayWeightAdvance ki ko weightTM)
    (Sequential.start (compiledReplayWeightAdvance ki ko weightTM) popped)
    (wRadius kw ki ko (finWord g) (encReplayWeightState old) (encReplayWeightState next) spaceW)
  live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) after pending next
  scratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) after.tapes
    ((delimit (encProd encBits encBits (finWord g, encReplayWeightState old))).length +
      (encReplayWeightState next).length)
  frame : after.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame = tapeOfList (finWord g)
  keep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
    i ∉ Set.range (replayWeightQuery kw ki ko) →
    after.tapes.workTapes i = cfg.tapes.workTapes i ∧
    after.tapes.workTapePos i = cfg.tapes.workTapePos i

private theorem compiledReplayVisit_weight_part
    (hquery : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    Nonempty (WeightOut weightTM g pending old next clockW spaceW cfg) := by
  let layout := compiledReplayLayout kw ki ko
  let query := replayWeightQuery kw ki ko
  let registers := replayWeightInput kw ki ko
  let copy := replayWeightOutput kw ki ko
  let gate := finWord g
  let oldWord := encReplayWeightState old
  let newWord := encReplayWeightState next
  let scratchWidth := (delimit (encProd encBits encBits (gate, oldWord))).length + newWord.length
  obtain ⟨marks, hmarks, hframe⟩ := ready.frame_word
  obtain ⟨hpopClock, ⟨popTrace, hpop, _⟩⟩ := popGateRegister_runBranch layout.gate.frame cfg
    g pending marks hmarks hstate ready.stack_eq hframe ready.frame_pos
  let popped : wtCfg kw ki ko (Unit ⊕ RewindWorkState) input := ⟨{ cfg.tapes.withState none with
    workTapes := Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate) },
    pendingGateBits pending⟩
  let tapes := popped.tapes.workTapes
  let heads := popped.tapes.workTapePos
  have hret i (hi : i ≠ layout.gate.frame) : tapes i = cfg.tapes.workTapes i :=
    Function.update_of_ne hi (tapeOfList gate) cfg.tapes.workTapes
  have hscr (i : Fin (replayWorkTapes kw ki ko)) (hi : 4 ≤ i.val) (z : ℤ)
      (hz : layout.origin i = z) : tapes i = (fun _ => none) ∧ heads i = z :=
    let hm := (mem_compiledReplayLayout_scratch_iff i).mpr hi
    ⟨(hret i fun he => layout.frame_notMem_scratch (he ▸ hm)).trans (ready.scratch_blank i hm),
      (ready.scratch_pos i hm).trans hz⟩
  have hbg (i : Fin (kw + 1)) :=
    hscr (query i.castSucc) (by simp [query]; omega) 0 (by simp [layout, query]; grind)
  have hraw := embed_packedRaw_eq_withState registers popped.tapes gate oldWord
    ready.input_pos ready.output_nil
    (hscr (registers 0) (by simp [registers]; omega) 1 (by simp [layout, registers]; grind))
    ⟨Function.update_self layout.gate.frame (tapeOfList gate) cfg.tapes.workTapes, ready.frame_pos⟩
    (hscr (registers 2) (by simp [registers]) 0 (by simp [layout, registers]; grind))
    ⟨(hret _ (by simp [registers, layout, Fin.ext_iff])).trans ready.weight_word, ready.weight_pos⟩
  obtain ⟨hwClock, ⟨weightTrace, hw⟩, hg, hp, hwork⟩ :=
    advanceNativeReplayWeight_runBranch (input := input) weightTM query registers copy
      (by simp [registers, query])
      (fun i => by
        have := i.isLt
        simp only [registers, query, mem_range_replayWeightInput_iff, replayWeightQuery_val,
          Fin.val_castSucc]
        omega)
      (by simp [copy, registers]) (by simp [copy, query]) (by simp [copy, registers]) gate oldWord
      newWord popped (fun i => (hbg i).1) (fun i => (hbg i).2) hraw
      (compiledReplayLayout_ready_head_bound (c := cfg) ready) hquery
  let packed := packedPrefixQueryReady (input := input) registers gate oldWord tapes heads
  let done := queryReplyCfg (input := input) (Q := Qw) query
    (delimit (encProd encBits encBits (gate, oldWord))) newWord packed.workTapes packed.workTapePos
  have hkeep i (hr : i ∉ Set.range registers) (hq : i ∉ Set.range query) :
      Function.update done.workTapes (copy 0) (tapeOfList newWord) i = cfg.tapes.workTapes i ∧
        Function.update done.workTapePos (copy 0) 0 i = cfg.tapes.workTapePos i :=
    have hnc : i ≠ copy 0 := fun he => hr ⟨3, he.symm⟩
    have hd := packedPrefixQueryReady_preserves (input := input) registers gate oldWord
      tapes heads hr
    ⟨by rw [Function.update_of_ne hnc, embed_workTapes_of_notMem_range _ _ _ _ hq,
          hd.1, hret _ fun he => hr ⟨1, he.symm⟩],
     by
       rw [Function.update_of_ne hnc, embed_workTapePos_of_notMem_range _ _ _ _ hq, hd.2]
       rfl⟩
  have hst := hkeep layout.gate.status
    (by
      simp only [layout, registers, mem_range_replayWeightInput_iff,
        compiledReplayLayout_gate_status, replayRegister_val]
      omega)
    (by
      simp only [layout, query, mem_range_replayWeightQuery_iff,
        compiledReplayLayout_gate_status, replayRegister_val]
      omega)
  have hreplyScratch := replayScratchWithin_packedQueryReply (input := input) (Q := Qw) layout query
    registers (by simp [registers, query]) (by simp [layout, query]; grind)
    (fun j => by simp [layout, query]; grind) layout.frame_notMem_scratch
    layout.weight_notMem_scratch (by simp [layout, registers]; grind) gate oldWord
    (delimit (encProd encBits encBits (gate, oldWord))) newWord (delimit_ne_nil _) tapes heads
    scratchWidth (Nat.le_add_right _ _) (Nat.le_add_left _ _) fun i hi hr _ => by
      rw [hret i (fun he => hr ⟨1, he.symm⟩), ready.scratch_blank i hi,
        show heads i = layout.origin i from ready.scratch_pos i hi]
      exact replayScratchWord_blank (layout.origin i) scratchWidth
  exact ⟨⟨popTrace, popped, weightTrace, _, ⟨hpopClock.length_le hpop, hpop, rfl⟩,
    ⟨(hwClock.length_le hw).trans (by
      dsimp only [gate, oldWord, newWord, wPrepSteps, wInstSteps]; omega), hw, rfl⟩,
    hwork,
    ⟨rfl, by
        change Function.update done.workTapes (copy 0) (tapeOfList newWord) layout.gate.status
          (Function.update done.workTapePos (copy 0) 0 layout.gate.status) = _
        rw [hst.1, hst.2]
        exact ready.success,
      rfl, rfl, ⟨gate, length_finWord g, hg⟩, hp,
      show Function.update done.workTapes (copy 0) (tapeOfList newWord) (copy 0) = _ from
        Function.update_self (copy 0) _ _,
      show Function.update done.workTapePos (copy 0) 0 (copy 0) = 0 from
        Function.update_self (copy 0) 0 _, hst.2.trans ready.status_pos⟩,
    fun i hi => by
      have hcopy : i ≠ copy 0 := fun he => layout.weight_notMem_scratch
        ((show copy 0 = layout.weight from rfl) ▸ he ▸ hi)
      change ReplayScratchWord (Function.update done.workTapes (copy 0) _ i)
        (Function.update done.workTapePos (copy 0) 0 i) (layout.origin i) scratchWidth
      rw [Function.update_of_ne hcopy, Function.update_of_ne hcopy]
      exact hreplyScratch i hi,
    hg, hkeep⟩⟩

private theorem inspection_framing_setup
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (w : WeightOut weightTM g pending old next clockW spaceW cfg) :
    let query := replayKindQuery kw ki ko
    let framing := replayKindInput kw ki ko
    let word := finWord g
    let tapes := w.after.tapes.workTapes
    let heads := w.after.tapes.workTapePos
    let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
    let prepared := embed framing
      ((wordsCfgAt input 0 (some ()) ![delimit word, word, []] []).shift ![1, 0, 0]) tapes heads
    (∀ i : Fin (ki + 1),
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0) ∧
    (∀ j : Fin 7, j ≠ 5 → tapes (replayKindOutput kw ki ko j) = (fun _ => none) ∧
      heads (replayKindOutput kw ki ko j) = 0) ∧
    embed framing raw tapes heads = w.after.tapes.withState raw.state ∧
    (∀ i, i ∉ Set.range query → prepared.workTapes i = tapes i ∧ prepared.workTapePos i = heads i)
    := by
  intro query framing word tapes heads raw prepared
  let layout := compiledReplayLayout kw ki ko
  have hclean (i : Fin (replayWorkTapes kw ki ko)) (hi : 5 ≤ i.val)
      (hfar : i.val < 12 ∨ 12 + (kw + 1 + 1) ≤ i.val) (z : ℤ) (hz : layout.origin i = z) :
      tapes i = (fun _ => none) ∧ heads i = z :=
    let hm := (mem_compiledReplayLayout_scratch_iff i).mpr (by omega)
    let ⟨ht, hp⟩ := w.keep i (by simp only [mem_range_replayWeightInput_iff]; omega)
      (by simp only [mem_range_replayWeightQuery_iff]; omega)
    ⟨ht.trans (ready.scratch_blank i hm), (hp.trans (ready.scratch_pos i hm)).trans hz⟩
  have hpre := hclean (framing 0) (by simp [framing]; omega) (Or.inr (by simp [framing])) 1
    (by simp [layout, framing]; grind)
  have hsw := hclean (framing 2) (by simp [framing]) (Or.inl (by simp [framing])) 0
    (by simp [layout, framing]; grind)
  have hfr : tapes (framing 1) = tapeOfList word ∧ heads (framing 1) = 0 :=
    ⟨w.frame, w.live.frame_pos⟩
  exact ⟨fun i => hclean (query i.castSucc) (by simp [query]; omega) (Or.inr (by simp [query])) 0
      (by simp [layout, query]; grind),
    fun j hj => hclean (replayKindOutput kw ki ko j) (by fin_cases j <;> simp <;> omega)
      (by fin_cases j <;> simp; omega) 0
      (by fin_cases j <;> simp [layout, compiledReplayLayout_origin_apply] <;> omega),
    (embed_eq_of_forall_embed framing raw
      (fun i => by fin_cases i <;> simp [raw, Cfg.shift, wordsCfgAt, hpre.1, hfr.1, hsw.1])
      (fun i => by fin_cases i <;> simp [raw, Cfg.shift, wordsCfgAt, hpre.2, hfr.2, hsw.2])).trans
      (Cfg.ext rfl w.live.input_pos.symm rfl rfl w.live.output_nil.symm),
    fun i hq => by
      by_cases hi : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hi
        fin_cases j
        exacts [(hq ⟨Fin.last (ki + 1), by simp [framing, query]⟩).elim,
          by simpa [prepared, Cfg.shift, wordsCfgAt] using And.intro hfr.1.symm hfr.2.symm,
          by simpa [prepared, Cfg.shift, wordsCfgAt] using And.intro hsw.1.symm hsw.2.symm]
      · simp [prepared, hi]⟩

private structure CompiledDispatched (weightTM : MultiTapeTM (kw + 1) Bool Qw)
    (kindTM : MultiTapeTM (ki + 1) Bool Qi) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (clockW spaceW clockI spaceI : ℕ)
    (cfg : wtCfg kw ki ko Unit input) (kind : GateKind (List Bool)) where
  w : WeightOut weightTM g pending old next clockW spaceW cfg
  preTrace : List ℕ
  inspected : CfgOf (PreMach (ko := ko) weightTM kindTM) input
  pre : preTrace.length ≤ wPrepSteps (finWord g) (encReplayWeightState old) + clockW +
      wInstSteps (finWord g) (encReplayWeightState old) (encReplayWeightState next) +
      (6 * (finWord g).length + 15 + clockI + (30 * (encGateKind encBits kind).length + 80)) ∧
    (PreMach (ko := ko) weightTM kindTM).runBranch
      (Sequential.start (PreMach (ko := ko) weightTM kindTM) w.popped) preTrace = some inspected ∧
    inspected.Halted
  prePos : HeadBound (PreMach (ko := ko) weightTM kindTM)
    (Sequential.start (PreMach (ko := ko) weightTM kindTM) w.popped)
    (iRadius kw ki ko (finWord g) (encReplayWeightState old) (encReplayWeightState next) kind
      spaceW spaceI)
  tag_eq : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
    inspected.tapes.workTapeSymbols inspected.topSym = kind.map (fun _ => ())
  live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next
  scratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes
    ((delimit (encProd encBits encBits (finWord g, encReplayWeightState old))).length +
      (encReplayWeightState next).length + (delimit (finWord g)).length + gateAnsWidth kind)
  frame : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
    tapeOfList (finWord g)
  left : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left =
      tapeOfList (gateAnswerWord (.inr true) kind) ∧
    inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0
  right : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.right =
      tapeOfList (gateAnswerWord (.inr false) kind) ∧
    inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.right = 0
  keep : ∀ i : Fin (replayWorkTapes kw ki ko),
    (i.val = 1 ∨ i.val = 6 ∨ 12 + (kw + 1 + 1) + (ki + 1 + 1) ≤ i.val) →
    i ≠ (compiledReplayLayout kw ki ko).gate.left →
    inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
    inspected.tapes.workTapePos i = cfg.tapes.workTapePos i

private theorem replayScratchWithin_decodedAnswer {S : Type} (kind : GateKind (List Bool))
    (buffered : Cfg (replayWorkTapes kw ki ko) Bool S input) {cap : ℕ}
    (hcap : gateAnsWidth kind ≤ cap)
    (hbuf : ReplayScratchWithin (compiledReplayLayout kw ki ko) buffered cap) :
    ReplayScratchWithin (compiledReplayLayout kw ki ko)
      (embed (replayKindOutput kw ki ko) (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
        (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
          (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
        buffered.workTapes buffered.workTapePos) cap := fun i hi => by
  by_cases hd : i ∈ Set.range (replayKindOutput kw ki ko)
  · obtain ⟨j, rfl⟩ := hd
    have hdecOrig : (compiledReplayLayout kw ki ko).origin (replayKindOutput kw ki ko j) = 0 := by
      fin_cases j <;> simp [compiledReplayLayout_origin_apply] <;> omega
    have hlen : (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
        (Function.update (fun _ => []) 5 (encGateKind encBits kind)) j).length ≤
        gateAnsWidth kind := by
      by_cases hj : j.val < 5
      · rw [show j = Function.Embedding.refl (Fin 7) (Fin.castAdd 2 ⟨j.val, hj⟩) from Fin.ext rfl,
          decodedGateAnswerWords_destination]
        cases gateAnswerPartAt ⟨j.val, hj⟩ with
        | inl i =>
          have : (gateAnswerWord (.inl i) kind).length ≤ 1 := by
            simp only [gateAnswerWord]
            cases (encGateKind encBits kind)[i.val]? <;> simp
          dsimp only [gateAnsWidth]; omega
        | inr left => cases left <;> dsimp only [gateAnsWidth] <;> omega
      · rw [decodedGateAnswerWords_of_outside (Function.Embedding.refl (Fin 7)) kind _
          (fun i he => hj (show j.val < 5 from (congrArg Fin.val he).symm ▸ i.isLt))]
        simp only [Function.update_apply]
        split_ifs <;> simp only [List.length_nil, gateAnsWidth] <;> omega
    rw [embed_workTapes_embed, embed_workTapePos_embed, hdecOrig]
    simpa only [wordsCfgAt, sub_zero] using replayScratchWord_atOrigin (origin := 0) _
      (hlen.trans hcap)
  · rw [embed_workTapes_of_notMem_range _ _ _ _ hd, embed_workTapePos_of_notMem_range _ _ _ _ hd]
    exact hbuf i hi

private theorem compiledReplayVisit_inspect (kind : GateKind (List Bool))
    (hkind : ReplayBufferedQuery kindTM input (finWord g) (encGateKind encBits kind) clockI spaceI)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (w : WeightOut weightTM g pending old next clockW spaceW cfg) :
    Nonempty (CompiledDispatched weightTM kindTM g pending old next clockW spaceW clockI spaceI
      cfg kind) := by
  let layout := compiledReplayLayout kw ki ko
  let inspect := compiledReplayInspection kw ko kindTM
  let query := replayKindQuery kw ki ko
  let framing := replayKindInput kw ki ko
  let decoder := replayKindOutput kw ki ko
  let word := finWord g
  let pre := delimit word
  let tapes := w.after.tapes.workTapes
  let heads := w.after.tapes.workTapePos
  let scratchW := (delimit (encProd encBits encBits (word, encReplayWeightState old))).length +
    (encReplayWeightState next).length + pre.length + gateAnsWidth kind
  obtain ⟨hqClean, hdecBase, hraw, hprepKeep⟩ := inspection_framing_setup ready w
  let prepared := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) tapes heads
  let buffered := queryReplyCfg (input := input) (Q := Qi) query pre (encGateKind encBits kind)
    prepared.workTapes prepared.workTapePos
  have hdecClean (j : Fin 7) (hj : j ≠ 5) :
      buffered.workTapes (decoder j) = (fun _ => none) ∧ buffered.workTapePos (decoder j) = 0 :=
    have hq : decoder j ∉ Set.range query := by
      dsimp only [query]
      rw [mem_range_replayKindQuery_iff]
      fin_cases j <;> simp [decoder] at hj ⊢ <;> omega
    let ⟨ht, hp⟩ := hprepKeep (decoder j) hq
    ⟨(embed_workTapes_of_notMem_range _ _ _ _ hq).trans (ht.trans (hdecBase j hj).1),
     (embed_workTapePos_of_notMem_range _ _ _ _ hq).trans (hp.trans (hdecBase j hj).2)⟩
  obtain ⟨hclock, ⟨insTrace, hout⟩, hkindTag, hl, hr, hwork⟩ :=
    inspectGateAnswer_runBranch (input := input) kindTM query framing decoder layout.gate
      (by simp [framing, query])
      (fun i ⟨j, hj⟩ => by
        have := i.isLt
        fin_cases j <;> simp [framing, query, Fin.ext_iff] at hj <;> omega)
      (by simp [decoder, query]) (replayKindOutput_tagBits kw ki ko)
      (by simp [layout, decoder]) (by simp [layout, decoder]) word kind w.after
      (fun i => (hqClean i).1) (fun i => (hqClean i).2) hraw
      (w.headBound w.weightTrace w.after w.weight.2.1) hkind
      (fun i hi => (hdecClean i hi).1) fun i => if hi : i = 5 then
        hi ▸ replayQuery_outputHead (Q := Qi) query pre _ _ _ (delimit_ne_nil word)
      else (hdecClean i hi).2
  let decoded := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
      (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
    buffered.workTapes buffered.workTapePos
  have hpres i (hqr : i ∉ Set.range query) (hdr : i ∉ Set.range decoder) :
      decoded.workTapes i = tapes i ∧ decoded.workTapePos i = heads i := by
    rw [embed_workTapes_of_notMem_range _ _ _ _ hdr, embed_workTapePos_of_notMem_range _ _ _ _ hdr]
    simpa [buffered, hqr] using hprepKeep i hqr
  have hpers (i : Fin (replayWorkTapes kw ki ko)) (h : i.val < 4) :=
    hpres i (by simp only [query, mem_range_replayKindQuery_iff]; omega)
      (by simp only [decoder, mem_range_replayKindOutput_iff]; omega)
  have hstData := hpers layout.gate.status (by simp [layout])
  have hbufScratch : ReplayScratchWithin layout buffered scratchW :=
    replayScratchWithin_queryReply (Q := Qi) layout query (by simp [layout, query]; grind)
      (fun j => by simp [layout, query]; grind) pre (encGateKind encBits kind) (delimit_ne_nil word)
      prepared.workTapes prepared.workTapePos scratchW
      (by dsimp only [scratchW]; omega) (by dsimp only [scratchW, gateAnsWidth]; omega)
      fun j hj hq => by
        obtain ⟨ht, hp⟩ := hprepKeep j hq
        rw [ht, hp]
        exact (w.scratch j hj).mono (by dsimp only [scratchW, word]; omega)
  have hkeep (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 1 ∨ i.val = 6 ∨ 12 + (kw + 1 + 1) + (ki + 1 + 1) ≤ i.val)
      (hLeft : i ≠ layout.gate.left) :
      decoded.workTapes i = cfg.tapes.workTapes i ∧
        decoded.workTapePos i = cfg.tapes.workTapePos i :=
    have hq : i ∉ Set.range query := by simp only [query, mem_range_replayKindQuery_iff]; omega
    have hd : i ∉ Set.range decoder := by
      simp only [decoder, mem_range_replayKindOutput_iff]
      have : i.val ≠ 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko := fun hv =>
        hLeft (Fin.ext (by simp [layout, hv]))
      omega
    let hw := w.keep i (by simp only [mem_range_replayWeightInput_iff]; omega)
      (by simp only [mem_range_replayWeightQuery_iff]; omega)
    ⟨(hpres i hq hd).1.trans hw.1, (hpres i hq hd).2.trans hw.2⟩
  have hentry : Sequential.left inspect
      (Sequential.start (compiledReplayWeightAdvance ki ko weightTM) w.popped) =
      Sequential.start (PreMach (ko := ko) weightTM kindTM) w.popped := by
    simp only [PreMach, Sequential.left, Sequential.start, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  exact ⟨⟨w, w.weightTrace ++ insTrace, _,
    ⟨by
        rw [List.length_append]
        exact Nat.add_le_add w.weight.1 (hclock.length_le hout),
      hentry ▸ Sequential.runBranch_append _ inspect w.weight.2.1 w.weight.2.2 hout, rfl⟩,
    hentry ▸ seq_det_headBound _ inspect
      (advanceNativeReplayWeight_actions_length_le_one weightTM _ _ _) w.weight.2.1 w.weight.2.2
      w.headBound hwork (by dsimp only [iRadius]; omega), hkindTag,
    w.live.of_preserve w.live.stack_eq
      (by
        change decoded.workTapes layout.gate.status (decoded.workTapePos _) = _
        rw [hstData.1, hstData.2]
        exact w.live.success)
      rfl rfl (hpers layout.gate.frame (by simp [layout])) (hpers layout.weight (by simp [layout]))
      hstData.2,
    replayScratchWithin_decodedAnswer kind buffered (Nat.le_add_left _ _) hbufScratch,
    (hpers layout.gate.frame (by simp [layout])).1.trans w.frame,
    ⟨hl, by
        change decoded.workTapePos layout.gate.left = 0
        rw [show layout.gate.left = decoder 3 by simp [layout, decoder],
          embed_workTapePos_embed]
        rfl⟩,
    ⟨hr, by
        change decoded.workTapePos layout.gate.right = 0
        rw [show layout.gate.right = decoder 4 by simp [layout, decoder],
          embed_workTapePos_embed]
        rfl⟩, hkeep⟩⟩

/-! ### OR-case and non-OR-case correctness -/

/-- Every completed OR branch leaves its scratch tapes within `orScratchWidth` and keeps
the OR tag, allowing the reset sweep to restore readiness on successful branches. -/
private theorem compiledReplayVisit_or_reset {T : Type}
    (guess : List Bool) (hguess : guess.length = count.size)
    (d : CompiledDispatched weightTM kindTM g pending old next clockW spaceW clockI spaceI cfg .or)
    (out : wtCfg kw ki ko T input)
    (hpost : OrBranchPost (Q := Qo) (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
      (compiledReplayLayout kw ki ko).gate C g pending d.inspected.tapes guess out) :
    let layout := compiledReplayLayout kw ki ko
    let child := C.replayOrChild g guess
    let width := (visitBounds kw ki ko count (finWord g) (encReplayWeightState old)
      (encReplayWeightState next) .or clockW spaceW clockI spaceI 0 0).scratchWidth
    ReplayResetSpec layout out
      (2 * count.size + 1 +
        (layout.scratch.length * (4 * orScratchWidth count width + 5) + 2))
      child.isSome (child.toList ++ pending) next := by
  intro layout child width
  obtain ⟨ho, hin, hout⟩ := hpost
  let query := replayOrQuery kw ki ko
  let registers := replayOrInput kw ki ko
  let reply := orQueryReply (input := input) (Q := Qo) query registers C g d.inspected.tapes guess
  let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
    d.inspected.tapes.workTapes d.inspected.tapes.workTapePos
  let pre := delimit (encProd encBits encBits (finWord g, guess))
  let answer := encSilentOption encBits (C.replayOrFrame g guess)
  let cap := orScratchWidth count width
  have hposKeep i (hi : i ≠ layout.gate.left) : out.tapes.workTapePos i = reply.workTapePos i := by
    rw [ho.heads_eq, orTransferHeads]
    cases (C.replayOrChild g guess).isSome
    exacts [rfl, Function.update_of_ne hi _ _]
  have hanswer : answer.length = if child.isSome then count.size + 1 else 0 := by
    cases h : child <;>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = _ from h, hguess]
  have ha : answer.length ≤ cap := by
    rw [hanswer]
    dsimp only [cap, orScratchWidth]
    split <;> omega
  obtain ⟨hpackT, hpackP, _, _, hpackFrameT, hpackFrameP⟩ :=
    packedPrefixQueryReady_registers (input := input) registers (finWord g) guess
      d.inspected.tapes.workTapes d.inspected.tapes.workTapePos
  have hreplyScratch := replayScratchWithin_packedQueryReply (input := input) (Q := Qo) layout
    query registers (by simp [registers, query]) (by simp [layout, query]; grind)
    (fun j => by simp [layout, query]; grind) layout.frame_notMem_scratch
    layout.guess_notMem_scratch (by simp [layout, registers]; grind) (finWord g) guess pre answer
    (delimit_ne_nil _) d.inspected.tapes.workTapes d.inspected.tapes.workTapePos cap
    (by dsimp only [pre, cap, orScratchWidth]; enc_len [length_finWord g, hguess]) ha
    fun i hi _ _ =>
      (d.scratch i hi).mono (by dsimp only [cap, orScratchWidth, width, visitBounds]; omega)
  have hscratch : ReplayScratchWithin layout out.tapes cap := fun i hi => by
    have hst : i ≠ layout.gate.status := fun he => layout.status_notMem_scratch (he ▸ hi)
    by_cases he : i = layout.gate.left
    · subst i
      have houtPos : out.tapes.workTapePos layout.gate.left = (answer.length : ℤ) := by
        have hreplyPos : reply.workTapePos layout.gate.left = 0 :=
          replayQuery_outputHead (Q := Qo) query pre answer _ _ (delimit_ne_nil _)
        rw [ho.heads_eq, hanswer, orTransferHeads]
        cases h : (C.replayOrChild g guess).isSome
        exacts [by simpa [child, h] using hreplyPos, by simp [layout]]
      rw [ho.tapes_eq _ hst, houtPos, compiledReplayLayout_gate_left,
        replayQuery_outputWord (Q := Qo) query pre answer _ _ (delimit_ne_nil _),
        show layout.origin (query (Fin.last ko).castSucc) = 0 by simp [layout, query]; grind]
      exact ⟨answer, answer.length, ha, le_rfl, by simp, by simp⟩
    · rw [ho.tapes_eq i hst, hposKeep i he]
      exact hreplyScratch i hi
  have houtPack (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 12) :
      (i ≠ layout.gate.status → out.tapes.workTapes i = packed.workTapes i) ∧
        out.tapes.workTapePos i = packed.workTapePos i :=
    have hq : i ∉ Set.range query := by simp only [query, mem_range_replayOrQuery_iff]; omega
    ⟨fun hs => (ho.tapes_eq i hs).trans (embed_workTapes_of_notMem_range _ _ _ _ hq),
     (hposKeep i fun h => hq ⟨_, (compiledReplayLayout_gate_left kw ki ko).symm.trans h.symm⟩)
       |>.trans (embed_workTapePos_of_notMem_range _ _ _ _ hq)⟩
  have hretained (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 2 ∨ i.val = 3 ∨ (7 ≤ i.val ∧ i.val < 10)) :
      (i ≠ layout.gate.status → out.tapes.workTapes i = d.inspected.tapes.workTapes i) ∧
        out.tapes.workTapePos i = d.inspected.tapes.workTapePos i :=
    let hp := packedPrefixQueryReady_preserves (input := input) (i := i) registers (finWord g)
      guess d.inspected.tapes.workTapes d.inspected.tapes.workTapePos
      (by simp only [registers, mem_range_replayOrInput_iff]; omega)
    let ⟨ht, hpos⟩ := houtPack i (by omega)
    ⟨fun hs => (ht hs).trans hp.1, hpos.trans hp.2⟩
  have hgP := houtPack layout.gate.guess (by simp [layout])
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out
    (some (finWord g)) (replayVisitWasOr_of_tags d.tag_eq fun i =>
      let ⟨ht, hp⟩ := hretained (layout.gate.tagBits i) (Or.inr (Or.inr (by simp [layout]; omega)))
      ⟨ht (by simp [layout, Fin.ext_iff]; omega), hp⟩)
    guess hguess ((hgP.1 (Ne.symm layout.status_ne_guess)).trans hpackT)
    (hgP.2.trans hpackP) cap hscratch
  have hfP := houtPack layout.gate.frame (by simp [layout])
  obtain ⟨hwt, hwp⟩ := hretained layout.weight (Or.inr (Or.inl (by simp [layout])))
  exact ⟨hreset.mono (by
      change 2 * (finWord g).length + 1 + _ ≤ _
      rw [length_finWord]),
    fun trace cleaned hr hh => (hstatus trace cleaned hr hh).trans ho.status_eq, fun hs =>
      hready (child.toList ++ pending) next
        ⟨ho.stack_eq, ho.status_eq.trans (congrArg some hs), hin, hout,
          ⟨finWord g, length_finWord g, (hfP.1 (by simp [layout, Fin.ext_iff])).trans hpackFrameT⟩,
          hfP.2.trans hpackFrameP, (hwt (by simp [layout, Fin.ext_iff])).trans d.live.weight_word,
          hwp.trans d.live.weight_pos,
          (hretained layout.gate.status (Or.inl (by simp [layout]))).2.trans d.live.status_pos⟩⟩

private theorem compiledReplayVisit_or_correct (hk : C.kind g = .or)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ())
    (d : CompiledDispatched weightTM kindTM g pending old next clockW spaceW clockI spaceI
      cfg .or) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let b := visitBounds kw ki ko count (finWord g)
      (encReplayWeightState old) (encReplayWeightState next) .or
      clockW spaceW clockI spaceI clockO spaceO
    body.HaltsWithin b.clock entry ∧ HeadBound body entry b.radius ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry b
  let query := replayOrQuery kw ki ko
  let registers := replayOrInput kw ki ko
  let check := compiledReplayOrCheck kw ki orTM
  have hscr (i : Fin (replayWorkTapes kw ki ko)) (hi : 4 ≤ i.val)
      (hloc : i.val = 6 ∨ 12 + (kw + 1 + 1) + (ki + 1 + 1) ≤ i.val) (hL : i ≠ layout.gate.left)
      (z : ℤ) (hz : layout.origin i = z) :
      d.inspected.tapes.workTapes i = (fun _ => none) ∧ d.inspected.tapes.workTapePos i = z :=
    let hm := (mem_compiledReplayLayout_scratch_iff i).mpr hi
    let ⟨ht, hp⟩ := d.keep i (Or.inr hloc) hL
    ⟨ht.trans (ready.scratch_blank i hm), (hp.trans (ready.scratch_pos i hm)).trans hz⟩
  obtain ⟨marks, hmarks, hguess⟩ := ready.guess_word
  obtain ⟨hgt, hgp⟩ := d.keep layout.gate.guess (Or.inl (by simp [layout]))
    (by simp [layout, Fin.ext_iff]; omega)
  have hclean (i : Fin (ko + 1)) :
      d.inspected.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
      d.inspected.tapes.workTapePos (query i.castSucc) = 0 :=
    if hi : query i.castSucc = layout.gate.left then
      hi ▸ ⟨by simpa only [gateAnswerWord, tapeOfList_nil] using d.left.1, d.left.2⟩
    else hscr (query i.castSucc) (by simp [query]; omega) (Or.inr (by simp [query])) hi 0
      (by simp [layout, query]; grind)
  obtain ⟨hcase, hguessStep, hclass, hcasePos⟩ :=
    gateVisitCase_or_of_buffered (input := input) orTM query registers layout.gate C g pending
      marks (by simp [registers, query])
      (fun i => by
        have := i.isLt
        simp only [registers, query, mem_range_replayOrInput_iff, replayOrQuery_val,
          Fin.val_castSucc]
        omega)
      (by simp [layout, registers]) (by simp [layout, query]) (by simp [layout, Fin.ext_iff]; omega)
      hmarks clockO spaceO d.inspected (fun i => (hclean i).1) (fun i => (hclean i).2)
      d.live.stack_eq (embed_packedRaw_eq_withState registers d.inspected.tapes (finWord g) marks
        d.live.input_pos d.live.output_nil
        (hscr (registers 0) (by simp [registers]; omega) (Or.inr (by simp [registers]))
          (by simp [registers, layout, Fin.ext_iff]) 1 (by simp [layout, registers]; grind))
        ⟨d.frame, d.live.frame_pos⟩
        (hscr (registers 2) (by simp [registers]) (Or.inl (by simp [registers]))
          (by simp [registers, layout, Fin.ext_iff]; omega) 0 (by simp [layout, registers]; grind))
        ⟨hgt.trans hguess, hgp.trans ready.guess_pos⟩)
      (d.prePos _ _ d.pre.2.1) hor
  obtain ⟨hclock, hspace, hfwd, hbwd⟩ := nativeReplayVisit_spec layout
    (compiledReplayWeightAdvance ki ko weightTM) (compiledReplayInspection kw ko kindTM) check
    (seq_actions_length_le_one _ _ (advanceNativeReplayWeight_actions_length_le_one weightTM _ _ _)
      (inspectGateAnswer_actions_length_le_one kindTM _ _ _))
    cfg d.w.pop.2.1 d.w.pop.2.2 d.pre.2.1 d.pre.2.2 d.tag_eq
    (compiledReplayLayout_ready_head_bound ready) (d.prePos.mono (by omega)) hstate hcase hcasePos
    fun js out hx ho =>
      let ⟨guess, _, hlen, _, hpost⟩ := hclass js out hx ho
      (compiledReplayVisit_or_reset (Qo := Qo) guess hlen d out hpost).halts
  refine ⟨hclock.mono (Nat.add_le_add_right
      (Nat.add_le_add d.w.pop.1 (Nat.add_le_add_right d.pre.1 _)) _),
    hspace.mono (Nat.add_le_add_right (max_le_max (Nat.add_le_add_left d.w.pop.1 1) le_rfl) _),
    ⟨fun tr out hr hh hf => ?_, fun choice carried hstep => ?_⟩⟩
  · obtain ⟨suffix, caseOut, after, final, _, hcaseR, hcH, ha, hf', rfl⟩ := hbwd tr out hr hh
    obtain ⟨guess, _, hlen, _, hpost⟩ := hclass suffix caseOut hcaseR hcH
    have hspec := compiledReplayVisit_or_reset (Qo := Qo) guess hlen d caseOut hpost
    have hv := Option.some.inj ((hspec.status_eq after final ha hf').symm.trans hf)
    cases hch : C.replayOrChild g guess with
    | none => simp [hch] at hv
    | some c =>
      obtain ⟨_, hedge⟩ := (C.replayOrChild_eq_some_iff g c guess).mp hch
      exact ⟨some c, c :: pending, by simp [hk, replayGate, hedge],
        (by simpa only [hch, Option.toList_some, List.singleton_append] using
          hspec.ready_of_runBranch hv ha hf' :
            ReplayVisitReady layout final (c :: pending) next).withState _⟩
  · cases choice with
    | none => simp [hk, replayGate] at hstep
    | some c =>
      obtain ⟨hedge, rfl⟩ : C.orChild g c ∧ c :: pending = carried := by
        simpa [hk, replayGate] using hstep
      have hch : C.replayOrChild g (finWord c) = some c :=
        (C.replayOrChild_eq_some_iff g c _).mpr ⟨(decodeFinWord_eq_some_iff _ _).mpr rfl, hedge⟩
      obtain ⟨tail, caseOut, hcRun, hpost, huniq⟩ := hguessStep (finWord c) (length_finWord c)
      obtain ⟨after, final, ha, hf', hready⟩ :=
        (compiledReplayVisit_or_reset (Qo := Qo) (finWord c) (length_finWord c) d caseOut
          hpost).ready (by simp [hch])
      refine ⟨(d.w.popTrace ++ d.preTrace ++ 0 :: (trace (finWord c) ++ tail)) ++ after,
        ⟨Sequential.right final, hfwd _ caseOut after final hcRun hpost.1.halted ha,
          Option.map_eq_none_iff.mpr hf',
          (by simpa only [hch, Option.toList_some, List.singleton_append] using hready :
            ReplayVisitReady layout final (c :: pending) next).withState _⟩,
        fun other ⟨out', hr', hh', hrdy'⟩ => ?_⟩
      obtain ⟨suffix', caseOut', after', final', rfl, hcR', hcH', ha', hf'', rfl⟩ :=
        hbwd other out' hr' hh'
      obtain ⟨guess', tail', hlen', rfl, hpost'⟩ := hclass suffix' caseOut' hcR' hcH'
      have hspec' := compiledReplayVisit_or_reset (Qo := Qo) guess' hlen' d caseOut' hpost'
      have hfl := (hspec'.status_eq after' final' ha' hf'').symm.trans hrdy'.success
      cases hch' : C.replayOrChild g guess' with
      | none => simp [hch'] at hfl
      | some c' =>
        have hst := pendingGateBits_injective
          ((hspec'.ready_of_runBranch (by simp [hch']) ha' hf'').stack_eq.symm.trans hrdy'.stack_eq)
        rw [hch', Option.toList_some, List.singleton_append] at hst
        obtain rfl : guess' = finWord c := (decodeFinWord_eq_some_iff _ _).mp
          ((C.replayOrChild_eq_some_iff g c _).mp ((List.cons.inj hst).1 ▸ hch')).1
        obtain rfl := huniq tail' caseOut' hcR' hcH'
        obtain rfl := Option.some.inj (hcR'.symm.trans hcRun)
        exact congrArg (_ ++ ·)
          (det_runBranch_eq _ (replayVisitReset_actions_length_le_one layout) ha hf' ha' hf'').1

/-- Reset specification after a deterministic non-OR gate transfer. -/
private theorem compiledReplayVisit_nonOr_reset {S : Type}
    (kind : GateKind (Fin count)) (hne : kind ≠ .or)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (d : CompiledDispatched weightTM kindTM g pending old next clockW spaceW clockI spaceI
      cfg (kind.map fun c => (finWord c).reverse))
    (out : wtCfg kw ki ko S input)
    (ho : TransferOutcome (compiledReplayLayout kw ki ko).gate.status d.inspected.tapes out
      (pendingGateBits ((replayGate kind (fun _ => false) none pending).getD pending))
      (replayGate kind (fun _ => false) none pending).isSome
      (replayNonOrHeads (compiledReplayLayout kw ki ko).gate count.size kind
        d.inspected.tapes.workTapePos)) :
    let layout := compiledReplayLayout kw ki ko
    let b := visitBounds kw ki ko count (finWord g)
      (encReplayWeightState old) (encReplayWeightState next)
      (kind.map fun c => (finWord c).reverse) clockW spaceW clockI spaceI 0 0
    let result := replayGate kind (fun _ => false) none pending
    ReplayResetSpec layout out
      (1 + (layout.scratch.length * (4 * max b.scratchWidth count.size + 5) + 2))
      result.isSome (result.getD pending) next := by
  intro layout b result
  let cap := max b.scratchWidth count.size
  have hhead (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      out.tapes.workTapePos i = d.inspected.tapes.workTapePos i :=
    ho.heads_eq ▸ replayNonOrHeads_apply_of_ne layout.gate count.size kind _ i
      (by simp [layout, Fin.ext_iff]; omega) (by simp [layout, Fin.ext_iff]; omega)
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = false :=
    (replayVisitWasOr_of_tags (gateKind_map_unit _ kind ▸ d.tag_eq) fun i =>
      ⟨ho.tapes_eq _ (by simp [layout, Fin.ext_iff]; omega), hhead _ (by simp [layout]; omega)⟩
      ).trans (by cases kind with | leaf _ | and _ => rfl | or => exact (hne rfl).elim)
  have hscr : ReplayScratchWithin layout out.tapes cap := fun i hi => by
    have moveChild {T : Type} {base : Cfg (replayWorkTapes kw ki ko) Bool T input}
        (hbase : ReplayScratchWithin layout base cap) {j} (hO : layout.origin j = 0)
        {c : Fin count} (ht : base.workTapes j = tapeOfList (finWord c).reverse) :
        ReplayScratchWithin layout
          { base with workTapePos := Function.update base.workTapePos j (count.size : ℤ) } cap := by
      simpa only [List.length_reverse, length_finWord, hO, add_zero] using
        hbase.moveHeadToEnd j (finWord c).reverse
          (by
            rw [List.length_reverse, length_finWord]
            exact le_max_right _ _)
          (by simpa only [hO, sub_zero] using ht)
    have hlO : layout.origin layout.gate.left = 0 := by simp [layout]; grind
    rw [ho.tapes_eq i (fun h => layout.status_notMem_scratch (h ▸ hi)), ho.heads_eq]
    have hs := d.scratch.mono (le_max_left b.scratchWidth count.size)
    cases kind with
    | leaf _ | or => exact hs i hi
    | and children => cases children with
      | unary c => exact moveChild hs hlO d.left.1 i hi
      | binary l r =>
        exact moveChild (moveChild hs (by simp [layout]; grind) d.right.1) hlO d.left.1 i hi
  obtain ⟨guess, hglen, hguess⟩ := ready.guess_word
  obtain ⟨hgw, hgp⟩ := d.keep layout.gate.guess (Or.inl (by simp [layout]))
    (by simp [layout, Fin.ext_iff]; omega)
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out none hmode
    guess hglen ((ho.tapes_eq _ (Ne.symm layout.status_ne_guess)).trans (hgw.trans hguess))
    ((hhead _ (by simp [layout])).trans (hgp.trans ready.guess_pos)) cap hscr
  exact ⟨hreset, fun js cleaned ht hh' => (hstatus js cleaned ht hh').trans ho.status_eq,
    fun htrue => hready (result.getD pending) next (d.live.of_preserve ho.stack_eq
      (ho.status_eq.trans (congrArg some htrue))
      (ho.input_eq.trans d.live.input_pos) (ho.output_eq.trans d.live.output_nil)
      ⟨ho.tapes_eq _ (by simp [Fin.ext_iff]), hhead _ (by simp)⟩
      ⟨ho.tapes_eq _ (by simp [Fin.ext_iff]), hhead _ (by simp)⟩
      (hhead layout.gate.status (by simp [layout])))⟩

private theorem compiledReplayVisit_nonOr_correct (hk : C.kind g ≠ .or)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ())
    (d : CompiledDispatched weightTM kindTM g pending old next clockW spaceW clockI spaceI
      cfg ((C.kind g).map fun child => (finWord child).reverse)) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let b := visitBounds kw ki ko count (finWord g)
      (encReplayWeightState old) (encReplayWeightState next)
      ((C.kind g).map fun child => (finWord child).reverse)
      clockW spaceW clockI spaceI clockO spaceO
    body.HaltsWithin b.clock entry ∧ HeadBound body entry b.radius ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry b
  let tag := (C.kind g).map (fun _ => ())
  let check := compiledReplayOrCheck kw ki orTM
  let caseClock := 2 * (count.size + 1)
  let resetClock := 1 + (layout.scratch.length * (4 * max b.scratchWidth count.size + 5) + 2)
  let result := replayGate (C.kind g) (fun _ => false) none pending
  obtain ⟨suffix, caseOut, hlen, hcRun, ho⟩ :=
    gateVisitCase_nonOr_runBranch layout.gate check d.inspected (C.kind g) pending hk
      d.live.stack_eq d.live.success (by simp [layout, Fin.ext_iff]; omega)
      (by simp [layout, Fin.ext_iff]; omega) (by simp [layout, Fin.ext_iff])
      d.left.2 d.right.2 d.left.1 d.right.1
  have hneTag : tag ≠ .or := by cases h : C.kind g <;> simp [tag, h, GateKind.map] at hk ⊢
  have hd := gateVisitCase_actions_length_le_one (input := input) layout.gate check tag hneTag
  have hcase := (haltsWithin_of_runBranch_of_actions_length_le_one _ hd hcRun ho.halted).mono hlen
  have hspec := compiledReplayVisit_nonOr_reset (C.kind g) hk ready d caseOut ho
  obtain ⟨hclock, hspace, hfwd, hbwd⟩ := nativeReplayVisit_spec layout
    (compiledReplayWeightAdvance ki ko weightTM) (compiledReplayInspection kw ko kindTM) check
    (seq_actions_length_le_one _ _ (advanceNativeReplayWeight_actions_length_le_one weightTM _ _ _)
      (inspectGateAnswer_actions_length_le_one kindTM _ _ _))
    cfg d.w.pop.2.1 d.w.pop.2.2 d.pre.2.1 d.pre.2.2
    (d.tag_eq.trans (gateKind_map_unit _ (C.kind g)))
    (compiledReplayLayout_ready_head_bound ready) (d.prePos.mono (Nat.le_add_right _ _)) hstate
    hcase (HeadBound.of_haltsWithin hcase (d.prePos _ _ d.pre.2.1))
    fun js out hx hc => (det_runBranch_eq _ hd hcRun ho.halted hx hc).2 ▸ hspec.halts
  have hresetLe : resetClock ≤ b.resetClock := by
    have := Nat.mul_le_mul_left layout.scratch.length
      (show 4 * max b.scratchWidth count.size + 5 ≤ 4 * orScratchWidth count b.scratchWidth + 5 by
        dsimp only [orScratchWidth]; omega)
    dsimp only [resetClock, b, visitBounds, layout] at this ⊢; omega
  have hnonOr (choice : Option (Fin count)) :
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
        if choice.isSome then none else result := by
    cases h : C.kind g with
    | or => exact (hk h).elim
    | leaf b => cases b <;> cases choice <;> simp [result, h, replayGate]
    | and c => cases c <;> cases choice <;> simp [result, h, replayGate]
  have := d.w.pop.1
  have := d.pre.1
  refine ⟨hclock.mono (by
      dsimp only [VisitBounds.clock, b, visitBounds, caseClock, resetClock, layout] at *; omega),
    hspace.mono (by
      dsimp only [VisitBounds.radius, b, visitBounds, caseClock, resetClock, layout] at *; omega),
    ⟨fun tr out hr hh hf => ?_, fun choice carried hstep => ?_⟩⟩
  · obtain ⟨js, out', after, final, _, hcR', hcH', ha, hf', rfl⟩ := hbwd tr out hr hh
    obtain ⟨_, rfl⟩ := det_runBranch_eq _ hd hcRun ho.halted hcR' hcH'
    have hv : result.isSome = true :=
      Option.some.inj ((hspec.status_eq after final ha hf').symm.trans hf)
    cases hres : result with
    | none => simp [hres] at hv
    | some carried =>
      exact ⟨none, carried, (hnonOr none).trans hres,
        (by simpa only [result, hres, Option.getD_some] using
          hspec.ready_of_runBranch hv ha hf' :
            ReplayVisitReady layout final carried next).withState _⟩
  · rw [hnonOr] at hstep
    cases choice with
    | some _ => simp at hstep
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨after, final, ha, hf', hready⟩ :=
        hspec.ready (by
          change result.isSome = true
          rw [hstep]
          rfl)
      exact ⟨(d.w.popTrace ++ d.preTrace ++ 0 :: suffix) ++ after,
        ⟨Sequential.right final, hfwd suffix caseOut after final hcRun ho.halted ha,
          Option.map_eq_none_iff.mpr hf',
          (by simpa only [result, hstep, Option.getD_some] using hready :
            ReplayVisitReady layout final carried next).withState _⟩,
        fun other ⟨out', hr', hh', _⟩ => by
          obtain ⟨_, _, after', final', rfl, hcR', hcH', ha', hf'', rfl⟩ := hbwd other out' hr' hh'
          obtain ⟨rfl, rfl⟩ := det_runBranch_eq _ hd hcRun ho.halted hcR' hcH'
          exact congrArg (_ ++ ·)
            (det_runBranch_eq _ (replayVisitReset_actions_length_le_one layout) ha hf' ha' hf'').1⟩

/-- A compiled visit realizes the online stack step for the actual gate kind, with uniform
linear overhead bounds from the accumulator word width. -/
theorem compiledReplayVisit_correct (weightTM : MultiTapeTM (kw + 1) Bool Qw)
    (kindTM : MultiTapeTM (ki + 1) Bool Qi) (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input) {width : ℕ}
    (hold : (encReplayWeightState old).length ≤ width)
    (hnew : (encReplayWeightState next).length ≤ width)
    (hweight : ReplayBufferedQuery weightTM input
      (encProd encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encProd encBits encBits (finWord g, guess))
        (encSilentOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let overhead := replayVisitOverhead kw ki ko count width
    body.HaltsWithin (clockW + clockI + clockO + overhead) entry ∧
      HeadBound body entry (spaceW + spaceI + spaceO + overhead) ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry overhead
  let b := visitBounds kw ki ko count (finWord g) (encReplayWeightState old)
    (encReplayWeightState next) ((C.kind g).map fun child => (finWord child).reverse)
    clockW spaceW clockI spaceI clockO spaceO
  obtain ⟨w⟩ := compiledReplayVisit_weight_part hweight ready hstate
  obtain ⟨d⟩ := compiledReplayVisit_inspect _ hkind ready w
  obtain ⟨hclock, hrad⟩ := visitBounds_le (kw := kw) (ki := ki) (ko := ko)
    g (C.kind g) _ _ hold hnew clockW spaceW clockI spaceI clockO spaceO
  have hvisit := if hk : C.kind g = .or then
      by simpa only [b, hk, GateKind.map] using compiledReplayVisit_or_correct hk hor ready hstate
           (by simpa only [hk, GateKind.map] using d)
    else compiledReplayVisit_nonOr_correct (orTM := orTM) (clockO := clockO) (spaceO := spaceO)
      hk ready hstate d
  exact ⟨hvisit.1.mono hclock, hvisit.2.1.mono hrad, hvisit.2.2⟩

end CompiledPhases

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
