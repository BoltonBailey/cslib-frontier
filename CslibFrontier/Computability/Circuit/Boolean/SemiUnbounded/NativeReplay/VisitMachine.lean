/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.GateCase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import Mathlib.Tactic.FinCases

/-!
# Gate-visit composition, inspection, weight advance, and scratch reset

Composes the gate-visit phases (`inspectGateAnswer`, `advanceNativeReplayWeight`,
`replayVisitReset`, `startReplayStack`, `nativeReplayVisit`) and packages their branch,
head-radius, and readiness-restoration specifications (`ReplayResetSpec`).
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA MultiTapeTM Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-! ### Inspection, dispatch, and full gate-visit composition -/

/-- Control states for popping and rewinding a gate, inspecting it, and dispatching to its case. -/
private abbrev GateVisitState (Inspect Check : Type) :=
  (Unit ⊕ RewindWorkState) ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Pop and rewind the current gate, inspect its register, and dispatch to its gate case. -/
private noncomputable def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popGateRegister tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

/-- Inspect the raw gate register and decode the buffered answer for the native dispatcher. -/
noncomputable def inspectGateAnswer {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N) :=
  ((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)).seq
      (decodeGateAnswerAux decoder)

/-- `inspectGateAnswer` offers at most one transition per configuration. -/
theorem inspectGateAnswer_actions_length_le_one {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((inspectGateAnswer tm query framing decoder).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _
    (seq_actions_length_le_one _ _ (ofDeterministic_actions_length_le_one _)
      (prefixQuery_actions_length_le_one tm query))
    (decodeGateAnswerAux_actions_length_le_one decoder) cfg

/-- A buffered inspection query decodes its output into tag and child words from
`Sequential.start`. -/
theorem inspectGateAnswer_runBranch {Q S : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N)
    (tapes : GateVisitTapes N) (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : decoder 5 = query (Fin.last k).castSucc)
    (htag : ∀ i : Fin 3, tapes.tagBits i = decoder ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = decoder 3) (hright : tapes.right = decoder 4)
    (word : List Bool) (kind : GateKind (List Bool)) {clock space r : ℕ}
    (cfg : AuxPDA.Cfg N Bool Bool S input)
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (query i.castSucc) = 0)
    (hraw : embed framing ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0])
      cfg.tapes.workTapes cfg.tapes.workTapePos = cfg.tapes.withState (some ()))
    (hcfgPos : ∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ))
    (hbuf : ReplayBufferedQuery tm input word (encGateKind encBits kind) clock space) :
    let pre := delimit word
    let packed := embed framing ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift
      ![1, 0, 0]) cfg.tapes.workTapes cfg.tapes.workTapePos
    let buffered := queryReplyCfg (input := input) (Q := Q) query pre (encGateKind encBits kind)
      packed.workTapes packed.workTapePos
    let decoded := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
        (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
      buffered.workTapes buffered.workTapePos
    let machine := inspectGateAnswer tm query framing decoder
    let entry := Sequential.start machine cfg
    (∀ i : Fin 7, i ≠ 5 → buffered.workTapes (decoder i) = fun _ => none) →
    (∀ i : Fin 7, buffered.workTapePos (decoder i) = 0) →
    machine.HaltsWithin
      (6 * word.length + 15 + clock + (30 * (encGateKind encBits kind).length + 80)) entry ∧
      (∃ trace, machine.runBranch entry trace = some (Sequential.right ⟨decoded, cfg.stack⟩)) ∧
      gateVisitKind tapes decoded.inputSymbol decoded.workTapeSymbols cfg.stack.head? =
        kind.map (fun _ => ()) ∧
      decoded.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      decoded.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
      HeadBound machine entry (max (r + (6 * word.length + 15))
        (max 1 r + (space + (N - (k + 1 + 1)))) +
        (30 * (encGateKind encBits kind).length + 80)) := by
  intro pre packed buffered decoded machine entry hspare hheads
  obtain ⟨_, _, hquery, hqueryHead⟩ := hbuf.headBound query packed.workTapes packed.workTapePos
    cfg.stack (r := max 1 r) fun i => by
      by_cases hi : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hi
        rw [show packed.workTapePos (framing j) = _ from embed_workTapePos_embed _ _ _ _ _]
        fin_cases j <;> simp [Cfg.shift, wordsCfgAt]
      · rw [show packed.workTapePos i = cfg.tapes.workTapePos i from
          embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact (hcfgPos i).trans (Int.ofNat_le.mpr (le_max_right _ _))
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr rfl
  obtain ⟨hclock, ⟨_, hrun, _⟩, hquerySpace⟩ :=
    frameWorkWord_prefixQuery_runBranch tm query framing hshared hsep word 0
      cfg.tapes.workTapes cfg.tapes.workTapePos hblank hhead cfg.stack hquery hhalt
  let ws : Fin 7 → List Bool := Function.update (fun _ => []) 5 (encGateKind encBits kind)
  obtain ⟨⟨_, ⟨hdecodeLen, hdec⟩, _⟩, hkind, hl, hr⟩ :=
    decodeGateAnswerAux_runBranch (input := input) tapes decoder htag hleft hright kind
      buffered.workTapes buffered.workTapePos cfg.stack
  have hdata : embed decoder (wordsCfgAt input 0 (some (decodeGateAnswerAux decoder).q₀) ws [])
      buffered.workTapes buffered.workTapePos =
      buffered.withState (some (decodeGateAnswerAux decoder).q₀) :=
    have hio := replayQuery_input_output (input := input) (Q := Q) query pre
      (encGateKind encBits kind) packed.workTapes packed.workTapePos (delimit_ne_nil word)
    (embed_eq_of_forall_embed decoder _ (fun i => by
      by_cases hi : i = 5
      · subst i
        simp [hsource, buffered, embed_workTapes_embed, InputPrefix.config_workTapes,
          ws, wordsCfg, wordsCfgAt]
      · simp [hspare i hi, wordsCfgAt, ws, hi]) hheads).trans
      (Cfg.ext rfl hio.1.symm rfl rfl hio.2.symm)
  rw [show (⟨embed decoder (wordsCfgAt input 0 (some (decodeGateAnswerAux decoder).q₀) ws [])
        buffered.workTapes buffered.workTapePos, cfg.stack⟩ : AuxPDA.Cfg N Bool Bool _ input) =
      Sequential.start (decodeGateAnswerAux decoder) ⟨buffered, cfg.stack⟩ from
    AuxPDA.Cfg.ext hdata rfl] at hdec
  obtain ⟨hbound, hfull, _, hrad⟩ := seq_det_runBranch _ (decodeGateAnswerAux decoder)
    (seq_actions_length_le_one _ _ (ofDeterministic_actions_length_le_one _)
      (prefixQuery_actions_length_le_one tm query))
    (decodeGateAnswerAux_actions_length_le_one decoder) hrun (Option.map_eq_none_iff.mpr hhalt)
    hdec rfl
  have hentry : Sequential.left (decodeGateAnswerAux decoder)
      (Sequential.left (prefixQuery tm query) ⟨(embed framing ((wordsCfgAt input 0 (some ())
          ![[], word, []] []).shift ![1, 0, 0]) cfg.tapes.workTapes cfg.tapes.workTapePos).withState
        (some (ofMultiTapeCTM (StackSym := Bool)
          (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes framing))).q₀),
        cfg.stack⟩) = entry := by
    rw [hraw]
    simp only [Sequential.left, Sequential.start, Cfg.withState, Cfg.mapState, Option.elim_some,
      entry, machine, inspectGateAnswer, seq_q₀]
  rw [hentry] at hbound hfull hrad
  exact ⟨hbound.mono ((Nat.add_le_add (hclock.length_le hrun) hdecodeLen).trans (by omega)),
    ⟨_, hfull⟩, hkind, hl, hr, fun trace out hrun' i =>
      (hrad (hquerySpace (fun j => by simpa only [Cfg.withState, hraw] using hcfgPos j)
        fun js out' hj j => by simpa only [← max_assoc, max_self] using hqueryHead js out' hj j)
        trace out hrun' i).trans (Int.ofNat_le.mpr (Nat.add_le_add_left hdecodeLen _))⟩

/-! ### Weight commit, scratch restoration, and reset combinators -/

/-- Unpack the guess after an OR query, or leave it in place for other gate kinds. -/
private noncomputable def restoreGateGuess (tape : Fin k) (packed : Bool) :
    MultiTapeTM k Bool (if packed then EraseFrameState else Unit) :=
  match packed with
  | true => eraseFrame.freezeInput.extendTapes (tapeEmb tape)
  | false => nop k Bool

/-- Restore the work tapes before the next visit. -/
private noncomputable def restoreGateScratch (tapes : GateVisitTapes k) (scratch : List (Fin k))
    (packed : Bool) : CountingAuxPDA k Bool Bool
      ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((restoreGateGuess tapes.guess packed).seq (clearWorkTapes Bool scratch)))

/-- Tape configuration after restoring scratch tapes and optionally unpacking `guess`. -/
private def restoredGateScratch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool) (guess : List Bool)
    (cfg : Cfg k Bool State input) : Cfg k Bool Unit input :=
  { cfg.withState none with
    workTapes := fun i => if i ∈ scratch then fun _ => none
      else if packed ∧ i = tapes.guess then tapeOfList guess else cfg.workTapes i
    workTapePos := fun i => if i ∈ scratch then origins i
      else if packed ∧ i = tapes.guess then 0 else cfg.workTapePos i }

/-- Tape contents after `restoredGateScratch`. -/
@[local simp] private theorem restoredGateScratch_workTapes {State : Type}
    (tapes : GateVisitTapes k) (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool)
    (guess : List Bool) (cfg : Cfg k Bool State input) (i : Fin k) :
    (restoredGateScratch tapes scratch origins packed guess cfg).workTapes i =
      if i ∈ scratch then fun _ => none
      else if packed ∧ i = tapes.guess then tapeOfList guess else cfg.workTapes i := rfl

/-- Head positions after `restoredGateScratch`. -/
@[local simp] private theorem restoredGateScratch_workTapePos {State : Type}
    (tapes : GateVisitTapes k) (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool)
    (guess : List Bool) (cfg : Cfg k Bool State input) (i : Fin k) :
    (restoredGateScratch tapes scratch origins packed guess cfg).workTapePos i =
      if i ∈ scratch then origins i
      else if packed ∧ i = tapes.guess then 0 else cfg.workTapePos i := rfl

private theorem runsBetween_restoreGateGuess (tape : Fin k) (c : Cfg k Bool Unit input)
    (parent : Option (List Bool)) (guess : List Bool)
    (hpacked : ∀ word, parent = some word →
      c.workTapes tape = (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      c.workTapePos tape = -(delimit word).length) :
    let d : Cfg k Bool Unit input :=
      if parent.isSome then
        { c with workTapes := Function.update c.workTapes tape (tapeOfList guess)
                 workTapePos := Function.update c.workTapePos tape 0 }
      else c
    let cost := parent.elim 1 (fun word => 2 * word.length + 1)
    RunsBetween (restoreGateGuess tape parent.isSome) c d cost (k * (cost + 1)) := by
  cases parent with
  | none => exact RunsBetween.of_runFrom (runFrom_nop_withState c)
  | some word =>
    obtain ⟨hw, hp⟩ := hpacked word rfl
    let o : ℤ := -(delimit word).length
    let start : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => delimit word ++ guess) (fun _ => o) (fun _ => o) c.output
    let stop : Cfg 1 Bool Unit [] := tapesCfg [] (fun _ => guess) (fun _ => 0) (fun _ => 0) c.output
    have hview :
        viewCfg (tapeEmb tape) c = (FreezeInput.atPos c.inputPos start).withState c.state :=
      Cfg.ext rfl rfl (funext fun _ => funext fun z => by
        change c.workTapes tape z = _
        rw [hw]
        simp only [start, FreezeInput.atPos, tapesCfg, Cfg.withState, o, sub_neg_eq_add])
        (funext fun _ => hp) rfl
    have hsmall : RunsBetween eraseFrame.freezeInput (viewCfg (tapeEmb tape) c)
        (FreezeInput.atPos c.inputPos stop) (2 * word.length + 1) (1 * (2 * word.length + 1 + 1)) :=
      RunsBetween.of_runFrom (by
        rw [hview, show ((FreezeInput.atPos c.inputPos start).withState c.state).withState
            (some eraseFrame.freezeInput.q₀) =
            FreezeInput.atPos c.inputPos (start.withState (some eraseFrame.q₀)) from rfl,
          FreezeInput.runFrom_atPos]
        exact congrArg (FreezeInput.atPos c.inputPos) (by
          simpa only [start, stop, show o + (delimit word).length = 0 by simp [o]] using
            (runsBetween_eraseFrame word guess o c.output).1))
    exact RunsBetween.of_runFrom (by
      simp only [Option.isSome_some, Option.elim_some, restoreGateGuess]
      rw [(hsmall.extendTapes (tapeEmb tape) (c := c)).1, embed_tapeEmb]
      exact Cfg.ext rfl rfl (congrArg (Function.update c.workTapes tape)
        (funext fun z => by simp [stop, FreezeInput.atPos])) rfl rfl)

/-- Replace a packed replay register by the buffered query answer. -/
private noncomputable def commitReplayWeight (copy : Fin 3 ↪ Fin k) :=
  (restoreGateGuess (copy 0) true).seq (replaceWorkWord copy true)

/-- Apply the packed weight query and install its answer on the live accumulator tape. -/
noncomputable def advanceNativeReplayWeight {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N) :=
  (packedPrefixQuery tm layout registers Bool).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))

/-- `advanceNativeReplayWeight` offers at most one transition per configuration. -/
theorem advanceNativeReplayWeight_actions_length_le_one {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((advanceNativeReplayWeight tm layout registers copy).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one tm layout registers)
    (ofDeterministic_actions_length_le_one _) cfg

/-- Running a buffered weight query installs its answer on the live accumulator tape. -/
theorem advanceNativeReplayWeight_runBranch {Q S : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N)
    (hshared : registers 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range registers)
    (hstate : copy 0 = registers 3) (hanswer : copy 1 = layout (Fin.last k).castSucc)
    (hscratch : copy 2 = registers 2) (gate old next : List Bool) {clock space : ℕ}
    (popped : AuxPDA.Cfg N Bool Bool S input)
    (hblank : ∀ i : Fin (k + 1), popped.tapes.workTapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), popped.tapes.workTapePos (layout i.castSucc) = 0)
    (hraw : embed registers (FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], gate, [], old] ![1, 0, 0, 0] ![1, 0, 0, 0] []))
      popped.tapes.workTapes popped.tapes.workTapePos = popped.tapes.withState (none : Option Unit))
    (hheads : ∀ i, |popped.tapes.workTapePos i| ≤ (1 : ℤ))
    (hbuf : ReplayBufferedQuery tm input (encProd encBits encBits (gate, old)) next clock space) :
    let word := encProd encBits encBits (gate, old)
    let pre := delimit word
    let ready := packedPrefixQueryReady (input := input) registers gate old
      popped.tapes.workTapes popped.tapes.workTapePos
    let done := queryReplyCfg (input := input) (Q := Q) layout pre next
      ready.workTapes ready.workTapePos
    let machine := advanceNativeReplayWeight tm layout registers copy
    let entry := Sequential.start machine popped
    let packSteps :=
      6 * gate.length + 15 + ((delimit gate).length + 1 + ((delimit gate).length + 2))
    let storeSteps := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    let outData : Cfg N Bool _ input :=
      { state := none, inputPos := 0, output := [],
        workTapes := Function.update done.workTapes (copy 0) (tapeOfList next),
        workTapePos := Function.update done.workTapePos (copy 0) 0 }
    machine.HaltsWithin (packSteps + (6 * word.length + 15 + clock) + storeSteps) entry ∧
      (∃ trace, machine.runBranch entry trace = some (Sequential.right ⟨outData, popped.stack⟩)) ∧
      outData.workTapes (registers 1) = tapeOfList gate ∧
      outData.workTapePos (registers 1) = 0 ∧
      HeadBound machine entry (max (1 + (packSteps + (6 * word.length + 15)))
        (max 1 (delimit gate).length + (space + (N - (k + 1 + 1)))) + storeSteps) := by
  intro word pre ready done machine entry packSteps storeSteps outData
  let tapes := popped.tapes.workTapes
  let heads := popped.tapes.workTapePos
  obtain ⟨_, _, hquery, hqueryHead⟩ := hbuf.headBound layout ready.workTapes ready.workTapePos
    popped.stack (packedPrefixQueryReady_abs_workTapePos_le registers gate old tapes heads hheads)
  have hhalt : done.Halted := (InputPrefix.config_halted_iff pre _).mpr rfl
  obtain ⟨hclock, ⟨_, ⟨buffered, hr, hh, hw, hp, hs, hinput, hout⟩, _⟩, hquerySpace⟩ :=
    packedPrefixQuery_runBranch tm layout registers hshared hsep gate old tapes heads
      hblank hhead popped.stack hquery hhalt
  have houtside {i : Fin 4} (hi : i ≠ 0) : registers i ∉ Set.range layout := by
    rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact hi (registers.injective (hj.symm.trans hshared.symm))
    | cast j => exact hsep j ⟨i, hj.symm⟩
  obtain ⟨hpacked, hpHead, hscratchBlank, hsHead, hgateWord, hgHead⟩ :=
    packedPrefixQueryReady_registers (input := input) registers gate old tapes heads
  let c := buffered.tapes.withState (none : Option Unit)
  let unpacked : Cfg N Bool Unit input := { c with
    workTapes := Function.update c.workTapes (copy 0) (tapeOfList old)
    workTapePos := Function.update c.workTapePos (copy 0) 0 }
  have hbufOut {i : Fin 4} (hi : i ≠ 0) :
      c.workTapes (registers i) = ready.workTapes (registers i) ∧
        c.workTapePos (registers i) = ready.workTapePos (registers i) :=
    ⟨by simpa only [c, Cfg.withState, hw] using
        embed_workTapes_of_notMem_range _ _ _ _ (houtside hi),
     by simpa only [c, Cfg.withState, hp] using
        embed_workTapePos_of_notMem_range _ _ _ _ (houtside hi)⟩
  have hio := replayQuery_input_output (input := input) (Q := Q) layout pre next
    ready.workTapes ready.workTapePos (delimit_ne_nil word)
  have hcommit : RunsBetween (commitReplayWeight copy) c
      { c with workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
               workTapePos := Function.update c.workTapePos (copy 0) 0 }
      storeSteps (N * (storeSteps + 1)) := by
    have hup (i : Fin 3) : unpacked.workTapes (copy i) = tapeOfList (![old, next, []] i) ∧
        unpacked.workTapePos (copy i) = 0 := match i with
      | 0 => by simp [unpacked]
      | 1 => by
        have hne : copy 1 ≠ copy 0 := copy.injective.ne (by decide)
        dsimp only [unpacked]
        rw [Function.update_of_ne hne, Function.update_of_ne hne, hanswer]
        exact ⟨(congrFun hw _).trans (replayQuery_outputWord (Q := Q) layout pre next _ _
            (delimit_ne_nil word)),
          (congrFun hp _).trans (replayQuery_outputHead (Q := Q) layout pre next _ _
            (delimit_ne_nil word))⟩
      | 2 => by
        have hne : copy 2 ≠ copy 0 := copy.injective.ne (by decide)
        dsimp only [unpacked]
        rw [Function.update_of_ne hne, Function.update_of_ne hne, hscratch]
        exact ⟨(hbufOut (by decide)).1.trans hscratchBlank, (hbufOut (by decide)).2.trans hsHead⟩
    have hfull := (runsBetween_restoreGateGuess (copy 0) c (some gate) old fun _ he =>
      Option.some.inj he ▸ by
        rw [hstate]
        exact ⟨(hbufOut (by decide)).1.trans hpacked,
          (hbufOut (by decide)).2.trans hpHead⟩).seq
      (runsBetween_replaceWorkWord copy true unpacked old next (fun i => (hup i).1)
        (fun i => (hup i).2))
    simp only [unpacked, Function.update_idem] at hfull
    exact RunsBetween.of_runFrom hfull.1
  obtain ⟨_, _, ⟨hlen, hstore⟩, _⟩ :=
    ofDeterministic_runBranch_of_runsBetween (commitReplayWeight copy) hcommit buffered.stack
  obtain ⟨hclock', hrun, _, hrad⟩ := seq_det_runBranch
    (packedPrefixQuery tm layout registers Bool) _
    (packedPrefixQuery_actions_length_le_one tm layout registers)
    (ofDeterministic_actions_length_le_one _) hr hh hstore rfl
  have hgate : registers 1 ≠ copy 0 := by
    rw [hstate, registers.injective.ne_iff]
    decide
  have hwStart :
      Sequential.left (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))
        ⟨(embed registers (FreezeInput.atPos (input := input) 0
          (tapesCfg [] ![[], gate, [], old] ![1, 0, 0, 0] ![1, 0, 0, 0] []))
          tapes heads).withState (some (packedPrefixQuery tm layout registers Bool).q₀),
          popped.stack⟩ = entry := by
    rw [hraw]
    simp only [entry, machine, advanceNativeReplayWeight, Sequential.left, Sequential.start,
      seq_q₀, Cfg.withState, Cfg.mapState, Option.elim_some]
  have hfinalEq : ({ c with
      workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
      workTapePos := Function.update c.workTapePos (copy 0) 0 }).withState none = outData :=
    Cfg.ext rfl (hinput.trans hio.1)
      (by exact congrArg (Function.update · (copy 0) (tapeOfList next)) hw)
      (by exact congrArg (Function.update · (copy 0) 0) hp) (hout.trans hio.2)
  rw [hfinalEq, hs, hwStart] at hrun
  rw [hwStart] at hclock' hrad
  exact ⟨hclock'.mono ((Nat.add_le_add (hclock.length_le hr) hlen).trans (by
      dsimp only [packSteps, word]
      omega)), ⟨_, hrun⟩,
    by simpa only [outData, Function.update_of_ne hgate, done,
         embed_workTapes_of_notMem_range _ _ _ _ (houtside (i := 1) (by decide))] using hgateWord,
    by simpa only [outData, Function.update_of_ne hgate, done,
         embed_workTapePos_of_notMem_range _ _ _ _ (houtside (i := 1) (by decide))] using hgHead,
    fun trace out htr i => by
      have hpos' := (hrad (hquerySpace (r := 1) (fun j => by
          dsimp only [tapes, heads]
          simpa only [Cfg.withState, hraw, Nat.cast_one] using hheads j)
        fun js out' hj j => by
          simpa only [← max_assoc, max_self] using hqueryHead js out' hj j)).mono
        (Nat.add_le_add_left hlen _) trace out htr i
      dsimp only [packSteps, word]
      simpa only [Nat.add_assoc] using hpos'⟩

/-- The retained gate tag decides whether the guess on the OR tape must be unpacked. -/
@[expose] def replayVisitWasOr (layout : ReplayVisitLayout k) (inp : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  match gateVisitKind layout.gate inp work top with
  | .or => true
  | _ => false

/-- Select the unpacking sweep for an OR gate and the ordinary sweep for the other cases. -/
noncomputable def replayVisitReset (layout : ReplayVisitLayout k) :
    CountingAuxPDA k Bool Bool (Option (Σ packed : Bool,
      (if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState layout.scratch)) :=
  dispatch (restoreGateScratch layout.gate layout.scratch) (replayVisitWasOr layout)

/-- `replayVisitReset` offers at most one transition per configuration. -/
theorem replayVisitReset_actions_length_le_one (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool _ input) :
    ((replayVisitReset layout).actions cfg).length ≤ 1 :=
  Dispatch.actions_length_le_one _ _ (fun _ => ofDeterministic_actions_length_le_one _) cfg

/-- Uniform reset clock, status preservation, and readiness restoration after a visit case. -/
structure ReplayResetSpec {State : Type} (layout : ReplayVisitLayout k)
    (out : AuxPDA.Cfg k Bool Bool State input) (resetClock : ℕ) (flag : Bool)
    (nextPending : List (Fin N)) (next : ReplayWeightState) : Prop where
  /-- The reset sweep halts within `resetClock`. -/
  halts : (replayVisitReset layout).HaltsWithin resetClock
    (Sequential.start (replayVisitReset layout) out)
  /-- Any halted reset branch preserves the status flag `flag`. -/
  status_eq : ∀ trace cleaned,
    (replayVisitReset layout).runBranch (Sequential.start (replayVisitReset layout) out) trace =
      some cleaned → cleaned.Halted →
    cleaned.tapes.workTapeSymbols layout.gate.status = some flag
  /-- When `flag = true`, the reset produces a ready configuration for `nextPending` and `next`. -/
  ready : flag = true → ∃ trace cleaned,
    (replayVisitReset layout).runBranch (Sequential.start (replayVisitReset layout) out) trace =
      some cleaned ∧ cleaned.Halted ∧ ReplayVisitReady layout cleaned nextPending next

/-- Any halted branch of the deterministic reset inherits `ReplayVisitReady` when `flag = true`. -/
theorem ReplayResetSpec.ready_of_runBranch {State : Type} {layout : ReplayVisitLayout k}
    {out : AuxPDA.Cfg k Bool Bool State input} {resetClock : ℕ} {flag : Bool}
    {nextPending : List (Fin N)} {next : ReplayWeightState}
    (h : ReplayResetSpec layout out resetClock flag nextPending next) (hflag : flag = true)
    {after final}
    (ha : (replayVisitReset layout).runBranch
      (Sequential.start (replayVisitReset layout) out) after = some final)
    (hf : final.Halted) : ReplayVisitReady layout final nextPending next := by
  obtain ⟨_, _, ha', hf', hready⟩ := h.ready hflag
  exact (det_runBranch_eq _ (replayVisitReset_actions_length_le_one layout) ha' hf' ha hf).2 ▸
    hready

/-- A cap on each contiguous scratch word yields a uniform cleanup clock and restores readiness. -/
theorem replayVisitReset_of_scratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(delimit word).length)
    (width : ℕ) (hscratch : ReplayScratchWithin layout cfg.tapes width) :
    let machine := replayVisitReset layout
    let entry := Sequential.start machine cfg
    let fuel := parent.elim 1 (fun word => 2 * word.length + 1) +
      (layout.scratch.length * (4 * width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status =
          cfg.tapes.workTapeSymbols layout.gate.status) ∧
      ∀ (pending : List (Fin N)) (weight : ReplayWeightState),
        ReplayLiveRegisters layout cfg pending weight →
        ∃ trace out, machine.runBranch entry trace = some out ∧
          out.Halted ∧ ReplayVisitReady layout out pending weight := by
  classical
  intro machine entry fuel
  let words (i : Fin k) := if hi : i ∈ layout.scratch then (hscratch i hi).choose else []
  let offsets (i : Fin k) :=
    if hi : i ∈ layout.scratch then (hscratch i hi).choose_spec.choose else 0
  have hspec i (hi : i ∈ layout.scratch) := (hscratch i hi).choose_spec.choose_spec
  let c := cfg.tapes.withState (none : Option Unit)
  let d : Cfg k Bool Unit input := if parent.isSome then { c with
    workTapes := Function.update c.workTapes layout.gate.guess (tapeOfList guess)
    workTapePos := Function.update c.workTapePos layout.gate.guess 0 } else c
  have hd (i : Fin k) :
      d.workTapes i = (if parent.isSome ∧ i = layout.gate.guess then tapeOfList guess else
        cfg.tapes.workTapes i) ∧
      d.workTapePos i = (if parent.isSome ∧ i = layout.gate.guess then 0 else
        cfg.tapes.workTapePos i) := by
    by_cases hp : parent.isSome <;> by_cases hi : i = layout.gate.guess <;>
      simp [d, c, hp, hi, Cfg.withState]
  have hdScr {i : Fin k} (hi : i ∈ layout.scratch) :
      d.workTapes i = cfg.tapes.workTapes i ∧ d.workTapePos i = cfg.tapes.workTapePos i := by
    simpa only [show i ≠ layout.gate.guess from fun he => layout.guess_notMem_scratch (he ▸ hi),
      and_false, ite_false] using hd i
  let data := restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome guess
    cfg.tapes
  obtain ⟨hphaseClock, trace, ⟨_, hphaseRun⟩, _⟩ := ofDeterministic_runBranch_of_runsBetween _
    ((runsBetween_restoreGateGuess layout.gate.guess c parent guess fun word he => by
        subst parent
        exact ⟨hguess, hguessPos⟩).seq
      (runsBetween_clearWorkTapes layout.scratch layout.scratch_nodup d words layout.origin offsets
        (fun i hi => by simpa only [(hdScr hi).1, words, hi, ↓reduceDIte] using (hspec i hi).2.2.1)
        (fun i hi => by
          simpa only [(hdScr hi).2, offsets, hi, ↓reduceDIte] using (hspec i hi).2.2.2)
        (fun i hi => by
          simp only [words, offsets, hi, ↓reduceDIte]
          exact (hspec i hi).2.1)))
    cfg.stack
  have hio : d.state = none ∧ d.inputPos = cfg.tapes.inputPos ∧ d.output = cfg.tapes.output := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState]
  rw [(Cfg.ext hio.1 hio.2.1 (funext fun i => by simp [data, (hd i).1])
    (funext fun i => by simp [data, (hd i).2]) hio.2.2 : ({ d with
      workTapes := fun i => if i ∈ layout.scratch then fun _ => none else d.workTapes i
      workTapePos := fun i => if i ∈ layout.scratch then layout.origin i else d.workTapePos i } :
      Cfg k Bool Unit input) = data)] at hphaseRun
  have hsum : (layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum ≤
      layout.scratch.length * (4 * width + 5) := by
    rw [← List.length_map (f := fun i => offsets i + 2 + 3 * ((words i).length + 1))]
    refine List.sum_le_length_nsmul _ _ fun _ hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have := (hspec i hi).1
    have := (hspec i hi).2.1
    simp only [words, offsets, hi, ↓reduceDIte]
    omega
  let phase := restoreGateScratch layout.gate layout.scratch
  have hcleanup : machine.runBranch entry (0 :: trace) = some (Dispatch.embed
      (State := fun packed => (if packed then EraseFrameState else Unit) ⊕
        ClearWorkTapesState layout.scratch) parent.isSome ⟨data.withState none, cfg.stack⟩) := by
    change (dispatch phase (replayVisitWasOr layout)).runBranch (Dispatch.entry _ cfg) _ = _
    rw [Dispatch.runBranch_entry, hmode]
    exact congrArg (Option.map _) hphaseRun
  have hkeep i (hi : i ∉ layout.scratch) (hne : i ≠ layout.gate.guess) :
      data.workTapes i = cfg.tapes.workTapes i ∧ data.workTapePos i = cfg.tapes.workTapePos i := by
    simp [data, hi, hne]
  have hstatus := hkeep layout.gate.status layout.status_notMem_scratch layout.status_ne_guess
  have hstSym : data.workTapeSymbols layout.gate.status =
      cfg.tapes.workTapeSymbols layout.gate.status := by
    simp only [Cfg.workTapeSymbols, hstatus.1, hstatus.2]
  exact ⟨(Dispatch.haltsWithin_entry phase (replayVisitWasOr layout) cfg _
      (hmode ▸ hphaseClock)).mono (by
        dsimp only [fuel]
        omega),
    fun js out hr hh =>
      (det_runBranch_eq machine (replayVisitReset_actions_length_le_one layout)
        hcleanup rfl hr hh).2 ▸ hstSym,
    fun pending weight live => ⟨0 :: trace, _, hcleanup, rfl,
      ⟨live.of_preserve live.stack_eq (hstSym.trans live.success) live.input_pos live.output_nil
        (hkeep layout.gate.frame layout.frame_notMem_scratch layout.frame_ne_guess)
        (hkeep layout.weight layout.weight_notMem_scratch layout.weight_ne_guess) hstatus.2,
       ⟨guess, hglen, by
          change data.workTapes layout.gate.guess = tapeOfList guess
          cases parent <;> simp [data, hguess]⟩,
       by
         change data.workTapePos layout.gate.guess = 0
         cases parent <;> simp [data, hguessPos],
       fun i hi => by
         change data.workTapes i = _
         simp [data, hi],
       fun i hi => by
         change data.workTapePos i = _
         simp [data, hi]⟩⟩⟩

/-! ### Root stack startup and full visit machine -/

/-- Push the reversed root word onto the stack, then rewind its register for the first pop. -/
@[expose] noncomputable def startReplayStack (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (pushWorkWord tape).seq (rewindAuxWorkWord tape)

/-- `startReplayStack` offers at most one transition per configuration. -/
theorem startReplayStack_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((startReplayStack tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (input := input) (pushWorkWord tape) (rewindAuxWorkWord tape)
    (pushWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape) cfg

/-- Pushing a prepared root word onto an empty stack produces a ready singleton-stack state. -/
theorem startReplayStack_runBranch (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse) :
    let machine := startReplayStack layout.gate.frame
    let entry := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    machine.HaltsWithin (2 * N.size + 3) entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      ReplayVisitReady layout finish [root] weight := by
  intro machine entry finish
  let tape := layout.gate.frame
  have hpush := pushGateFrame_runBranch tape cfg root [] hstate ready.stack_eq fun j _ => by
    rw [show cfg.tapes.workTapePos tape = 0 from ready.frame_pos, hframe, zero_add,
      tapeOfList_ofNat]
  let mid : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{ cfg.tapes with
      state := none
      workTapePos := Function.update cfg.tapes.workTapePos tape
        (cfg.tapes.workTapePos tape + (N.size : ℤ)) }, pendingGateBits [root]⟩
  obtain ⟨after, ⟨ht, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid (finWord root).reverse
    N.size hframe (by simp [mid, tape, ready.frame_pos]) (by simp)
  obtain ⟨hc, hr, huniq, _⟩ := seq_det_runBranch _ _ (pushWorkWord_actions_length_le_one tape)
    (rewindAuxWorkWord_actions_length_le_one tape) hpush rfl hrewind rfl
  exact ⟨hc.mono (by simp only [List.length_replicate]; omega),
    ⟨_, hr.trans (congrArg some (AuxPDA.Cfg.ext (Cfg.ext rfl rfl rfl (by
        simpa only [mid, Function.update_idem] using
          (show cfg.tapes.workTapePos tape = 0 from ready.frame_pos) ▸
            Function.update_eq_self tape cfg.tapes.workTapePos) rfl) rfl)),
      fun _ hu => huniq _ _ hu rfl⟩,
    ⟨ready.toReplayLiveRegisters.of_preserve rfl ready.success ready.input_pos ready.output_nil
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl, ready.guess_word, ready.guess_pos,
      ready.scratch_blank, ready.scratch_pos⟩⟩

/-- One visit of the repeated controller: pop, advance weight, inspect, dispatch, and reset. -/
noncomputable def nativeReplayVisit {Weight Inspect Check : Type}
    (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool
      (((Unit ⊕ RewindWorkState) ⊕
          ((Weight ⊕ Inspect) ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))) ⊕
        Option (Σ packed : Bool,
          (if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState layout.scratch)) :=
  (gateVisit layout.gate (weight.seq inspect) check).seq (replayVisitReset layout)

section VisitSpec

private theorem dispatch_runBranch_cons {Tag : Type} {State : Tag → Type} {S : Type}
    (branch : ∀ t, CountingAuxPDA k Bool Bool (State t))
    (select : Option Bool → (Fin k → Option Bool) → Option Bool → Tag)
    (cfg : AuxPDA.Cfg k Bool Bool S input) {t : Tag}
    (hsel : Dispatch.selected select cfg = t) {j : ℕ} {suffix : List ℕ} {tgt}
    (h : (dispatch branch select).runBranch (Dispatch.entry State cfg) (j :: suffix) = some tgt) :
    j = 0 ∧ ∃ out, (branch t).runBranch (Dispatch.start branch t cfg) suffix = some out ∧
      tgt = Dispatch.embed t out := by
  rw [Dispatch.runBranch_entry, hsel] at h
  cases j with
  | succ _ => simp at h
  | zero =>
    simp only [ite_true, Option.map_eq_some_iff] at h
    obtain ⟨out, ho, rfl⟩ := h
    exact ⟨rfl, out, ho, rfl⟩

/-- Direct trace, halting-clock, and head-radius specification for `nativeReplayVisit`:
every complete visit trace splits uniquely as `(popTrace ++ preTrace ++ 0 :: suffix) ++ after`. -/
theorem nativeReplayVisit_spec {Weight Inspect Check : Type} (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool (Weight ⊕ Inspect) input,
      ((weight.seq inspect).actions c).length ≤ 1)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    {popped : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input}
    {inspected : AuxPDA.Cfg k Bool Bool (Weight ⊕ Inspect) input} {popTrace preTrace : List ℕ}
    (hpop : (popGateRegister layout.gate.frame).runBranch
      (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg) popTrace = some popped)
    (hpopped : popped.Halted)
    (hpre : (weight.seq inspect).runBranch (Sequential.start (weight.seq inspect) popped)
      preTrace = some inspected) (hinspected : inspected.Halted)
    {tag : GateKind Unit}
    (hkind : gateVisitKind layout.gate inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
      inspected.topSym = tag)
    {caseFuel r0 r resetFuel : ℕ}
    (hstart : ∀ i, |cfg.tapes.workTapePos i| ≤ (r0 : ℤ))
    (hprePos : HeadBound (weight.seq inspect) (Sequential.start (weight.seq inspect) popped) r)
    (hstate : cfg.tapes.state = some ()) :
    let cases := gateVisitCase layout.gate check
    let caseStart := Dispatch.start cases tag inspected
    let reset := replayVisitReset layout
    let body := nativeReplayVisit layout weight inspect check
    let entry : AuxPDA.Cfg k Bool Bool _ input := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    (cases tag).HaltsWithin caseFuel caseStart → HeadBound (cases tag) caseStart r →
    (∀ suffix caseOut, (cases tag).runBranch caseStart suffix = some caseOut → caseOut.Halted →
      reset.HaltsWithin resetFuel (Sequential.start reset caseOut)) →
    body.HaltsWithin (popTrace.length + (preTrace.length + (caseFuel + 1)) + resetFuel) entry ∧
      HeadBound body entry (max (r0 + popTrace.length) r + resetFuel) ∧
      (∀ suffix caseOut after final,
        (cases tag).runBranch caseStart suffix = some caseOut → caseOut.Halted →
        reset.runBranch (Sequential.start reset caseOut) after = some final →
        body.runBranch entry ((popTrace ++ preTrace ++ 0 :: suffix) ++ after) =
          some (Sequential.right final)) ∧
      (∀ trace out, body.runBranch entry trace = some out → out.Halted →
        ∃ suffix caseOut after final,
          trace = (popTrace ++ preTrace ++ 0 :: suffix) ++ after ∧
          (cases tag).runBranch caseStart suffix = some caseOut ∧ caseOut.Halted ∧
          reset.runBranch (Sequential.start reset caseOut) after = some final ∧ final.Halted ∧
          out = Sequential.right final) := by
  intro cases caseStart reset body entry hcaseClock hcasePos hreset
  let prelude := weight.seq inspect
  let pop := popGateRegister layout.gate.frame
  let selection := dispatch cases (gateVisitKind layout.gate)
  let afterPop := prelude.seq selection
  let visit := gateVisit layout.gate prelude check
  let visitStart :=
    Sequential.left afterPop (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg)
  have hpopDet := popGateRegister_actions_length_le_one (input := input) layout.gate.frame
  have huPop {js out} := det_runBranch_eq pop hpopDet hpop hpopped (t' := js) (out' := out)
  have huPre {js out} := det_runBranch_eq prelude hdet hpre hinspected (t' := js) (out' := out)
  have haEntry : Sequential.start afterPop popped =
      Sequential.left selection (Sequential.start prelude popped) := by
    simp only [afterPop, Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  have hentry : Sequential.left reset visitStart = entry := by
    simp only [visitStart, entry, body, nativeReplayVisit, gateVisit, popGateRegister,
      Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, hstate, Option.elim_some]
  have hk : Dispatch.selected (gateVisitKind layout.gate) inspected = tag := hkind
  have hvisitClock : visit.HaltsWithin (popTrace.length + (preTrace.length + (caseFuel + 1)))
      visitStart :=
    Sequential.haltsWithin_left pop afterPop
      (haltsWithin_of_runBranch_of_actions_length_le_one pop hpopDet hpop hpopped)
      fun _ _ hr hh => (huPop hr hh).2 ▸ haEntry.symm ▸
        Sequential.haltsWithin_left prelude selection
          (haltsWithin_of_runBranch_of_actions_length_le_one prelude hdet hpre hinspected)
          fun _ _ hr' hh' => (huPre hr' hh').2 ▸
            Dispatch.haltsWithin_entry cases (gateVisitKind layout.gate) inspected caseFuel
              (hk.symm ▸ hcaseClock)
  have hvisitPos : HeadBound visit visitStart (max (r0 + popTrace.length) r) :=
    fun choices out hr => Sequential.abs_workTapePos_le_of_deterministic_first pop afterPop hpopDet
      hpop hpopped le_rfl hstart (fun after final hrun =>
        seq_det_headBound prelude selection hdet hpre hinspected hprePos (fun js tgt ht => by
          cases js with
          | nil => exact Option.some.inj ht ▸ hprePos preTrace inspected hpre
          | cons j suffix =>
            obtain ⟨_, caseOut, hc, rfl⟩ :=
              dispatch_runBranch_cons cases (gateVisitKind layout.gate) inspected hk ht
            exact hcasePos suffix caseOut hc) le_rfl after final (haEntry ▸ hrun)) hr
  have hvisitSplit js mid (hr : visit.runBranch visitStart js = some mid) (hh : mid.Halted) :
      ∃ suffix caseOut, js = popTrace ++ preTrace ++ 0 :: suffix ∧
        (cases tag).runBranch caseStart suffix = some caseOut ∧ caseOut.Halted ∧
        mid = Sequential.right (Sequential.right (Dispatch.embed tag caseOut)) := by
    obtain ⟨_, _, _, _, rfl, hb1, hm1, hrest1, hr1, rfl⟩ :=
      Sequential.exists_runBranch_split pop afterPop hr hh
    obtain ⟨rfl, rfl⟩ := huPop hb1 hm1
    rw [haEntry] at hrest1
    obtain ⟨_, _, rest2, r2, rfl, hb2, hm2, hrest2, hr2, rfl⟩ :=
      Sequential.exists_runBranch_split prelude selection hrest1 hr1
    obtain ⟨rfl, rfl⟩ := huPre hb2 hm2
    cases rest2 with
    | nil =>
      rw [runBranch_nil, Option.some.injEq] at hrest2
      subst r2
      simp [AuxPDA.Cfg.Halted, Cfg.Halted, Sequential.start] at hr2
    | cons j suffix =>
      obtain ⟨rfl, caseOut, hcase, rfl⟩ :=
        dispatch_runBranch_cons cases (gateVisitKind layout.gate) inspected hk hrest2
      exact ⟨suffix, caseOut, (List.append_assoc _ _ _).symm, hcase,
        (Dispatch.embed_halted_iff tag caseOut).mp hr2, rfl⟩
  have hresetVisit js mid (hr : visit.runBranch visitStart js = some mid) (hh : mid.Halted) :
      reset.HaltsWithin resetFuel (Sequential.start reset mid) :=
    let ⟨suffix, caseOut, _, hcase, hcH, he⟩ := hvisitSplit js mid hr hh
    he ▸ hreset suffix caseOut hcase hcH
  rw [← hentry]
  exact ⟨Sequential.haltsWithin_left visit reset hvisitClock hresetVisit,
    fun choices out hr => Sequential.runBranch_workTapePos visit reset visitStart
      (P := fun pos => ∀ i, |pos i| ≤ (max (r0 + popTrace.length) r + resetFuel : ℕ))
      (fun b m hb i => (hvisitPos b m hb i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _)))
      (fun b m hb hm after final hf => abs_workTapePos_le_of_length_le hf (hvisitPos b m hb)
        ((hresetVisit b m hb hm).length_le hf)) hr,
    fun suffix caseOut after final hcase hcH ha =>
      Sequential.runBranch_append visit reset (by
        rw [List.append_assoc]
        exact Sequential.runBranch_append pop afterPop hpop hpopped
          (haEntry.symm ▸ Sequential.runBranch_append prelude selection hpre hinspected (by
            change selection.runBranch (Dispatch.entry _ inspected) (0 :: suffix) = _
            rw [Dispatch.runBranch_entry, hk]
            exact congrArg (Option.map (Dispatch.embed tag)) hcase)))
        (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr
          ((Dispatch.embed_halted_iff tag caseOut).mpr hcH))) ha,
    fun trace out hr hh => by
      obtain ⟨b, m, after, final, rfl, hb, hm, ha, hf, rfl⟩ :=
        Sequential.exists_runBranch_split visit reset hr hh
      obtain ⟨suffix, caseOut, rfl, hcase, hcH, rfl⟩ := hvisitSplit b m hb hm
      exact ⟨suffix, caseOut, after, final, rfl, hcase, hcH, ha, hf, rfl⟩⟩

end VisitSpec

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
