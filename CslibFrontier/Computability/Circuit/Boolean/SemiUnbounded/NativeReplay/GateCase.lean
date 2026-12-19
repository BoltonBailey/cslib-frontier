/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.Layout
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateAnswer
public import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
public import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes.Run
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases

/-!
# Gate-visit transfer primitives, head bounds, and case submachines

Reusable deterministic and head-bound combinators (`HeadBound`, `TransferOutcome`,
`det_runBranch_eq`, `seq_det_runBranch`), stack frame push/pop (`pushGateFrame_runBranch`,
`popGateRegister`), buffered gate-answer decoding (`decodeGateAnswerAux`), and per-gate case
handlers (`gateVisitCase` for leaves, unary/binary ANDs, and packed OR queries).
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA MultiTapeTM Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-! ### Reusable head-radius, transfer-effect, and query-reply combinators -/

/-- Uniform head-position radius bound over all execution prefixes of `M` from `entry`. -/
@[expose] def HeadBound {State : Type} (M : CountingAuxPDA k Bool Bool State)
    (entry : AuxPDA.Cfg k Bool Bool State input) (r : ℕ) : Prop :=
  ∀ trace out, M.runBranch entry trace = some out → ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)

/-- Monotonicity of `HeadBound` in the radius. -/
theorem HeadBound.mono {State : Type} {M : CountingAuxPDA k Bool Bool State}
    {entry : AuxPDA.Cfg k Bool Bool State input} {r r' : ℕ}
    (h : HeadBound M entry r) (hle : r ≤ r') : HeadBound M entry r' :=
  fun js out hr i => (h js out hr i).trans (Int.ofNat_le.mpr hle)

/-- A halted clock bound enlarges the starting head radius by at most the clock. -/
theorem HeadBound.of_haltsWithin {State : Type} {M : CountingAuxPDA k Bool Bool State}
    {entry : AuxPDA.Cfg k Bool Bool State input} {fuel r : ℕ}
    (hclock : M.HaltsWithin fuel entry) (hstart : ∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) :
    HeadBound M entry (r + fuel) :=
  fun _ _ hr i => abs_workTapePos_le_of_length_le hr hstart (hclock.length_le hr) i

/-- A deterministic machine's halted run from `start` determines both the trace and final state. -/
theorem det_runBranch_eq {State : Type} (M : CountingAuxPDA k Bool Bool State)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool State input, (M.actions c).length ≤ 1)
    {start out out' : AuxPDA.Cfg k Bool Bool State input} {t t' : List ℕ}
    (h : M.runBranch start t = some out) (hh : out.Halted)
    (h' : M.runBranch start t' = some out') (hh' : out'.Halted) : t' = t ∧ out = out' := by
  have he := runBranch_unique_of_actions_length_le_one M hdet h' h hh' hh
  exact ⟨he, Option.some.inj (h.symm.trans (he ▸ h'))⟩

/-- Postcondition of a gate-transfer phase relative to a baseline tape configuration. -/
structure TransferOutcome {S S' : Type} (status : Fin k) (base : Cfg k Bool S' input)
    (out : AuxPDA.Cfg k Bool Bool S input) (stack : List Bool) (flag : Bool)
    (heads : Fin k → ℤ) : Prop where
  /-- The configuration has halted. -/
  halted : out.Halted
  /-- The stack equals `stack`. -/
  stack_eq : out.stack = stack
  /-- The status tape holds `some flag`. -/
  status_eq : out.tapes.workTapeSymbols status = some flag
  /-- The work-tape head coordinates equal `heads`. -/
  heads_eq : out.tapes.workTapePos = heads
  /-- The physical input head is preserved. -/
  input_eq : out.tapes.inputPos = base.inputPos
  /-- The output word is preserved. -/
  output_eq : out.tapes.output = base.output
  /-- All work tapes except `status` agree with `base`. -/
  tapes_eq : ∀ i, i ≠ status → out.tapes.workTapes i = base.workTapes i

/-- Lifting a halted configuration via a state map preserves `TransferOutcome`. -/
private theorem TransferOutcome.mapState {S S' T : Type} {status : Fin k}
    {base : Cfg k Bool S' input}
    {out : AuxPDA.Cfg k Bool Bool S input} {stack : List Bool} {flag : Bool} {heads : Fin k → ℤ}
    (h : TransferOutcome status base out stack flag heads) (f : S → T) :
    TransferOutcome status base (out.mapState (Option.map f)) stack flag heads :=
  ⟨Option.map_eq_none_iff.mpr h.halted, h.stack_eq, h.status_eq, h.heads_eq,
    h.input_eq, h.output_eq, h.tapes_eq⟩

/-- Rebase a `TransferOutcome` across an earlier configuration with matching non-status tapes. -/
private theorem TransferOutcome.rebase {S S₁ S₂ : Type} {status : Fin k}
    {mid : Cfg k Bool S₁ input} {base : Cfg k Bool S₂ input}
    {out : AuxPDA.Cfg k Bool Bool S input} {stack : List Bool} {flag : Bool}
    {heads heads' : Fin k → ℤ} (h : TransferOutcome status mid out stack flag heads)
    (hheads : heads = heads') (hin : mid.inputPos = base.inputPos) (hout : mid.output = base.output)
    (htapes : ∀ i, i ≠ status → mid.workTapes i = base.workTapes i) :
    TransferOutcome status base out stack flag heads' :=
  ⟨h.halted, h.stack_eq, h.status_eq, h.heads_eq.trans hheads, h.input_eq.trans hin,
    h.output_eq.trans hout, fun i hi => (h.tapes_eq i hi).trans (htapes i hi)⟩

/-- A `tapeOfList marks` tape at head `0` supplies a marked interval of width `marks.length`. -/
private theorem markedInterval_of_tapeOfList {State : Type} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (marks : List Bool) {width : ℕ}
    (hlen : marks.length = width) (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    (∀ j < width, (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome) ∧
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (width : ℤ)) = none :=
  ⟨fun j hj => by
      rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_getElem (hlen.symm ▸ hj)]
      rfl,
   by rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen]⟩

/-- Lift a deterministic multi-tape `RunsBetween` witness to a unique `CountingAuxPDA` trace. -/
theorem ofDeterministic_runBranch_of_runsBetween {Q : Type}
    (tm : MultiTapeTM k Bool Q) {c d : Cfg k Bool Unit input} {t s : ℕ}
    (h : RunsBetween tm c d t s) (stack : List Bool) :
    let M := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let start : AuxPDA.Cfg k Bool Bool Q input := ⟨c.withState (some tm.q₀), stack⟩
    M.HaltsWithin t start ∧
      ∃! trace, trace.length ≤ t ∧ M.runBranch start trace = some ⟨d.withState none, stack⟩ := by
  have hhalt : (tm.runFrom (c.withState (some tm.q₀)) t).Halted := by
    rw [h.1]
    rfl
  refine ⟨(ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) t _ stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm t _).mpr hhalt), ?_⟩
  simpa only [h.1] using existsUnique_runBranch_ofDeterministic tm
    (⟨c.withState (some tm.q₀), stack⟩ : AuxPDA.Cfg k Bool Bool Q input) t hhalt

/-- Compose two deterministic `CountingAuxPDA` runs with clock, uniqueness, and head radius. -/
theorem seq_det_runBranch {First Second : Type}
    (first : CountingAuxPDA k Bool Bool First) (second : CountingAuxPDA k Bool Bool Second)
    (hdet1 : ∀ c : AuxPDA.Cfg k Bool Bool First input, (first.actions c).length ≤ 1)
    (hdet2 : ∀ c : AuxPDA.Cfg k Bool Bool Second input, (second.actions c).length ≤ 1)
    {start mid : AuxPDA.Cfg k Bool Bool First input}
    {out : AuxPDA.Cfg k Bool Bool Second input} {t1 t2 : List ℕ}
    (h1 : first.runBranch start t1 = some mid) (hh1 : mid.Halted)
    (h2 : second.runBranch (Sequential.start second mid) t2 = some out) (hh2 : out.Halted) :
    let M := first.seq second
    let entry := Sequential.left second start
    M.HaltsWithin (t1.length + t2.length) entry ∧
      M.runBranch entry (t1 ++ t2) = some (Sequential.right out) ∧
      (∀ js target, M.runBranch entry js = some target → target.Halted → js = t1 ++ t2) ∧
      ∀ {r : ℕ}, HeadBound first start r → HeadBound M entry (r + t2.length) := by
  have hfull := Sequential.runBranch_append first second h1 hh1 h2
  have hh : (Sequential.right (First := First) out).Halted := Option.map_eq_none_iff.mpr hh2
  have hdet := seq_actions_length_le_one first second hdet1 hdet2
  refine ⟨by simpa only [List.length_append] using
      haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hh, hfull,
    fun _ _ hr ht => (det_runBranch_eq _ hdet hfull hh hr ht).1,
    fun hpos _ _ hr => Sequential.abs_workTapePos_le_of_short_second first second hdet1 h1 hh1
      hpos (haltsWithin_of_runBranch_of_actions_length_le_one second hdet2 h2 hh2) hr⟩

/-- Combine head bounds across a sequential composition whose first stage is deterministic. -/
theorem seq_det_headBound {First Second : Type}
    (first : CountingAuxPDA k Bool Bool First) (second : CountingAuxPDA k Bool Bool Second)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool First input, (first.actions c).length ≤ 1)
    {start mid : AuxPDA.Cfg k Bool Bool First input} {t1 : List ℕ} {r1 r2 : ℕ}
    (h1 : first.runBranch start t1 = some mid) (hh1 : mid.Halted)
    (hpos1 : HeadBound first start r1)
    (hpos2 : HeadBound second (Sequential.start second mid) r2) (hle : r1 ≤ r2) :
    HeadBound (first.seq second) (Sequential.left second start) r2 :=
  fun _ _ ht => Sequential.runBranch_workTapePos first second start
    (P := fun pos => ∀ j, |pos j| ≤ (r2 : ℤ))
    (fun js m hj j => (hpos1 js m hj j).trans (Int.ofNat_le.mpr hle))
    (fun js m hj hm s tgt ht' => by
      obtain ⟨_, rfl⟩ := det_runBranch_eq first hdet h1 hh1 hj hm
      exact hpos2 s tgt ht') ht

/-- Initial embedded tape configuration for a stored-prefix query on `pre`. -/
abbrev queryEntryCfg {d m : ℕ} {Q : Type} (tm : MultiTapeTM (d + 1) Bool Q)
    (e : Fin (d + 1 + 1) ↪ Fin m) (pre : List Bool) (tapes : Fin m → ℤ → Option Bool)
    (heads : Fin m → ℤ) : Cfg m Bool (InputPrefix.Control Q) input :=
  embed e (InputPrefix.config pre (tm.initCfg (pre ++ input))) tapes heads

section QueryHelpers

variable {d m : ℕ} {Q : Type} (e : Fin (d + 1 + 1) ↪ Fin m) (pre answer : List Bool)
  (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)

/-- Halted embedded tape configuration for a stored-prefix query returning `answer`. -/
abbrev queryReplyCfg : Cfg m Bool (InputPrefix.Control Q) input :=
  embed e (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last d) answer) [])) tapes heads

/-- The output tape head of a normalized prefix query sits at cell `0`. -/
theorem replayQuery_outputHead (hne : pre ≠ []) :
    (queryReplyCfg (input := input) (Q := Q) e pre answer tapes heads).workTapePos
      (e (Fin.last d).castSucc) = 0 := by
  rw [embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  exact Fin.lastCases_castSucc (motive := fun _ : Fin (d + 1 + 1) => ℤ) _

/-- The output tape of a normalized prefix query holds `tapeOfList answer`. -/
theorem replayQuery_outputWord (hne : pre ≠ []) :
    (queryReplyCfg (input := input) (Q := Q) e pre answer tapes heads).workTapes
      (e (Fin.last d).castSucc) = tapeOfList answer := by
  rw [embed_workTapes_embed, InputPrefix.config_wordsCfg pre hne]
  change Fin.lastCases (motive := fun _ : Fin (d + 1 + 1) => ℤ → Option Bool) _ _
    (Fin.last d).castSucc = _
  rw [Fin.lastCases_castSucc, Function.update_self]

/-- A normalized prefix query reply leaves the physical input head at `0` and output empty. -/
theorem replayQuery_input_output (hne : pre ≠ []) :
    let cfg := queryReplyCfg (input := input) (Q := Q) e pre answer tapes heads
    cfg.inputPos = 0 ∧ cfg.output = [] :=
  let h := InputPrefix.config_wordsCfg (input := input) pre hne (none : Option Q)
    (Function.update (fun _ => []) (Fin.last d) answer) []
  ⟨congrArg Cfg.inputPos h, congrArg Cfg.output h⟩

end QueryHelpers

/-- A buffered deterministic callback can run with arbitrary surrounding tapes and stack. -/
structure ReplayBufferedQuery {k : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (input request answer : List Bool) (clock space : ℕ) : Prop where
  /-- Uniform trace and space certificate for any tape embedding and initial stack. -/
  run : ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool),
    let pre := delimit request
    let cfg := queryEntryCfg (input := input) tm layout pre tapes heads
    let query := prefixQuery tm layout (StackSym := Bool)
    ∃ fuel ≤ clock, query.HaltsWithin fuel ⟨cfg, stack⟩ ∧
      (MultiTapeNTM.RunPath.ofDeterministic ((InputPrefix.machine tm).extendTapes layout)
        cfg fuel).space ≤ space + (m - (k + 1 + 1)) ∧
      ∃ trace, query.runBranch ⟨cfg, stack⟩ trace =
        some ⟨queryReplyCfg (Q := Q) layout pre answer tapes heads, stack⟩

/-- Extract a bounded trace and a uniform `HeadBound` from a `ReplayBufferedQuery`. -/
theorem ReplayBufferedQuery.headBound {d m : ℕ} {Q : Type}
    {tm : MultiTapeTM (d + 1) Bool Q} {req ans : List Bool} {clock space : ℕ}
    (hquery : ReplayBufferedQuery tm input req ans clock space)
    (layout : Fin (d + 1 + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (stack : List Bool) {r : ℕ} (hheads : ∀ i, |heads i| ≤ (r : ℤ)) :
    let pre := delimit req
    let cfg := queryEntryCfg (input := input) tm layout pre tapes heads
    ∃ trace, trace.length ≤ clock ∧
      (prefixQuery tm layout).runBranch ⟨cfg, stack⟩ trace =
        some ⟨queryReplyCfg (Q := Q) layout pre ans tapes heads, stack⟩ ∧
      HeadBound (prefixQuery tm layout) ⟨cfg, stack⟩ (max 1 r + (space + (m - (d + 1 + 1)))) := by
  obtain ⟨fuel, hfuel, hclock, hspace, trace, hrun⟩ := hquery.run layout tapes heads stack
  have hinit := prefixQuery_initial_abs_workTapePos_le (input := input) tm (delimit req)
    (delimit_ne_nil req) layout tapes heads hheads
  exact ⟨trace, (hclock.length_le hrun).trans hfuel, hrun, fun _ _ hj i =>
    prefixQuery_abs_workTapePos_le_of_space tm layout hclock hspace hj i (hinit i)⟩

/-- A normalized query reply keeps all scratch tapes within `width`. -/
theorem replayScratchWithin_queryReply {m d : ℕ} {Q : Type}
    (layout : ReplayVisitLayout m) (query : Fin (d + 1 + 1) ↪ Fin m)
    (hp : layout.origin (query (Fin.last (d + 1))) = 1)
    (hw : ∀ j : Fin (d + 1), layout.origin (query j.castSucc) = 0)
    (pre answer : List Bool) (hne : pre ≠ []) (tapes : Fin m → ℤ → Option Bool)
    (heads : Fin m → ℤ) (width : ℕ) (hpre : pre.length ≤ width) (hanswer : answer.length ≤ width)
    (hbase : ∀ i ∈ layout.scratch, i ∉ Set.range query →
      ReplayScratchWord (tapes i) (heads i) (layout.origin i) width) :
    ReplayScratchWithin layout
      (queryReplyCfg (input := input) (Q := Q) query pre answer tapes heads) width := fun i hi => by
  by_cases hq : i ∈ Set.range query
  case neg => simpa [hq] using hbase i hi hq
  obtain ⟨j, rfl⟩ := hq
  simp only [embed_workTapes_embed, embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  cases j using Fin.lastCases with
  | last =>
    rw [hp]
    simpa [Fin.lastCases_last] using replayScratchWord_atOrigin (origin := 1) pre hpre
  | cast j =>
    rw [hw j]
    by_cases hj : j = Fin.last d
    · subst hj
      simpa [Fin.lastCases_castSucc] using replayScratchWord_atOrigin (origin := 0) answer hanswer
    · simpa [Fin.lastCases_castSucc, Function.update_of_ne hj] using replayScratchWord_blank 0 width

/-- Embedding a 4-tape raw view matching `cfg` on `e` agrees with `cfg.withState none`. -/
theorem embed_packedRaw_eq_withState {S : Type} (e : Fin 4 ↪ Fin k)
    (cfg : Cfg k Bool S input) (first second : List Bool)
    (hin : cfg.inputPos = 0) (hout : cfg.output = [])
    (h0 : cfg.workTapes (e 0) = (fun _ => none) ∧ cfg.workTapePos (e 0) = 1)
    (h1 : cfg.workTapes (e 1) = tapeOfList first ∧ cfg.workTapePos (e 1) = 0)
    (h2 : cfg.workTapes (e 2) = (fun _ => none) ∧ cfg.workTapePos (e 2) = 0)
    (h3 : cfg.workTapes (e 3) = tapeOfList second ∧ cfg.workTapePos (e 3) = 0) :
    embed e (FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], first, [], second] ![1, 0, 0, 0] ![1, 0, 0, 0] []))
      cfg.workTapes cfg.workTapePos = cfg.withState (none : Option Unit) :=
  (embed_eq_of_forall_embed e _
    (fun j => by fin_cases j <;> simp [FreezeInput.atPos, tapesCfg, h0.1, h1.1, h2.1, h3.1])
    (fun j => by fin_cases j <;> simp [FreezeInput.atPos, tapesCfg, h0.2, h1.2, h2.2, h3.2])).trans
    (Cfg.ext rfl hin.symm rfl rfl hout.symm)

/-- A packed prefix query reply keeps every scratch tape of `layout` within width `cap`. -/
theorem replayScratchWithin_packedQueryReply {d m : ℕ} {Q : Type}
    (layout : ReplayVisitLayout m) (query : Fin (d + 1 + 1) ↪ Fin m)
    (registers : Fin 4 ↪ Fin m) (hshared : registers 0 = query (Fin.last (d + 1)))
    (hpreOrigin : layout.origin (query (Fin.last (d + 1))) = 1)
    (hqueryOrigin : ∀ j : Fin (d + 1), layout.origin (query j.castSucc) = 0)
    (hreg1 : registers 1 ∉ layout.scratch) (hreg3 : registers 3 ∉ layout.scratch)
    (hreg2Origin : layout.origin (registers 2) = 0)
    (first second pre answer : List Bool) (hne : pre ≠ [])
    (baseTapes : Fin m → ℤ → Option Bool) (baseHeads : Fin m → ℤ) (cap : ℕ)
    (hpre : pre.length ≤ cap) (hanswer : answer.length ≤ cap)
    (hbase : ∀ i ∈ layout.scratch, i ∉ Set.range registers → i ∉ Set.range query →
      ReplayScratchWord (baseTapes i) (baseHeads i) (layout.origin i) cap) :
    let packed := packedPrefixQueryReady (input := input) registers first second baseTapes baseHeads
    ReplayScratchWithin layout
      (queryReplyCfg (input := input) (Q := Q) query pre answer packed.workTapes packed.workTapePos)
      cap :=
  replayScratchWithin_queryReply layout query hpreOrigin hqueryOrigin pre answer hne _ _ cap hpre
    hanswer fun i hi hq => by
  by_cases hr : i ∈ Set.range registers
  · obtain ⟨j, rfl⟩ := hr
    have hj : j = 2 := by
      fin_cases j
      exacts [(hq ⟨Fin.last (d + 1), hshared.symm⟩).elim, (hreg1 hi).elim, rfl, (hreg3 hi).elim]
    obtain ⟨_, _, hblank, hpos, _, _⟩ := packedPrefixQueryReady_registers (input := input)
      registers first second baseTapes baseHeads
    rw [hj, hblank, hpos, hreg2Origin, tapeOfList_nil]
    exact replayScratchWord_blank 0 cap
  · obtain ⟨ht, hp⟩ := packedPrefixQueryReady_preserves (input := input) registers first second
      baseTapes baseHeads hr
    rw [ht, hp]
    exact hbase i hi hr hq

/-! ### Stack frame push and pop -/

/-- A prepared reversed gate frame is pushed by the native machine in one pass. -/
theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) =
      some ⟨{ cfg.tapes with
        state := none
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (N.size : ℤ)) }, pendingGateBits (g :: pending)⟩ := by
  have hlen : (finWord g).reverse.length = N.size := by rw [List.length_reverse, length_finWord]
  simpa only [hlen, List.reverse_reverse, pendingGateBits, List.flatMap_cons, hstack] using
    pushWorkWord_runBranch tape cfg (finWord g).reverse hstate (by simpa only [hlen] using hword)

/-- Pop a gate frame into the marked register and rewind its head for inspection. -/
@[expose] noncomputable def popGateRegister (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (popWorkWord tape).seq (rewindAuxWorkWord tape)

/-- Popping and rewinding a gate offers at most one transition per configuration. -/
theorem popGateRegister_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((popGateRegister tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (popWorkWord tape) (rewindAuxWorkWord tape)
    (popWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape) cfg

/-- Popping and rewinding writes `finWord g` at head `0` in one trace within `2 * N.size + 3`. -/
theorem popGateRegister_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (marks : List Bool)
    (hlen : marks.length = N.size) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    let entry := Sequential.left (rewindAuxWorkWord tape) cfg
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList (finWord g)) },
        pendingGateBits pending⟩
    (popGateRegister tape).HaltsWithin (2 * N.size + 3) entry ∧
      ∃! trace, (popGateRegister tape).runBranch entry trace = some finish := by
  let word := finWord g
  have hw : word.length = N.size := length_finWord g
  let mid : AuxPDA.Cfg k Bool Bool Unit input := ⟨{ cfg.tapes with
    state := none, workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word)
    workTapePos := Function.update cfg.tapes.workTapePos tape (word.length : ℤ) },
    pendingGateBits pending⟩
  obtain ⟨hmarks', hblank⟩ := markedInterval_of_tapeOfList tape cfg marks (hlen.trans hw.symm)
    hmarks hhead
  have hpop : (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) = some mid := by
    simpa only [hmarks, hhead, zero_add, CopyBlock.writeBlock_tapeOfList marks word
      (hlen.trans hw.symm), mid] using popWorkWord_runBranch tape cfg word (pendingGateBits pending)
        hstate (by simpa only [word, pendingGateBits, List.flatMap_cons] using hstack)
        hmarks' hblank
  obtain ⟨_, ⟨htime, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word word.length
    (Function.update_self _ _ _) (Function.update_self _ _ _) le_rfl
  obtain ⟨hc, hfull, huniq, _⟩ := seq_det_runBranch _ _ (popWorkWord_actions_length_le_one tape)
    (rewindAuxWorkWord_actions_length_le_one tape) hpop rfl hrewind rfl
  simp only [mid, Function.update_idem, show Function.update cfg.tapes.workTapePos tape 0 =
      cfg.tapes.workTapePos by rw [← hhead, Function.update_eq_self],
    Sequential.right, Cfg.withState] at hfull
  exact ⟨hc.mono (by simp only [List.length_replicate]; omega), _, hfull,
    fun _ hr => huniq _ _ hr rfl⟩

/-! ### Gate-kind dispatch and buffered answer decoder -/

/-- Read the gate-kind prefix using the tags of `encGateKind`, with payloads omitted. -/
@[expose] def gateVisitKind (tapes : GateVisitTapes k) (_ : Option Bool)
    (work : Fin k → Option Bool) (_ : Option Bool) : GateKind Unit :=
  match work (tapes.tagBits 0), work (tapes.tagBits 1), work (tapes.tagBits 2) with
  | some false, some b, _ => .leaf b
  | some true, some true, _ => .or
  | some true, some false, some false => .and (.unary ())
  | some true, some false, some true => .and (.binary () ())
  | _, _, _ => .leaf false

/-- Read a buffered inspection answer on the controller's selected tag and child tapes. -/
noncomputable def decodeGateAnswerAux (e : Fin 7 ↪ Fin k) :
    CountingAuxPDA k Bool Bool GateAnswerDecoderState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((decodeGateAnswer (Function.Embedding.refl (Fin 7))).extendTapes e))

/-- `decodeGateAnswerAux` offers at most one transition per configuration. -/
theorem decodeGateAnswerAux_actions_length_le_one (e : Fin 7 ↪ Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool GateAnswerDecoderState input) :
    ((decodeGateAnswerAux e).actions cfg).length ≤ 1 :=
  ofDeterministic_actions_length_le_one _ cfg

/-- The decoder installs the gate tag and child payloads in at most `30 * len + 80` steps. -/
theorem decodeGateAnswerAux_runBranch (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (htag : ∀ i : Fin 3, tapes.tagBits i = e ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = e 3) (hright : tapes.right = e 4) (kind : GateKind (List Bool))
    (tapeCells : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (stack : List Bool) :
    let idTapes := Function.Embedding.refl (Fin 7)
    let ws := Function.update (fun _ : Fin 7 => ([] : List Bool)) 5 (encGateKind encBits kind)
    let M := decodeGateAnswerAux e
    let start := embed e (wordsCfgAt input 0 (some M.q₀) ws []) tapeCells heads
    let done := embed e (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords idTapes kind ws) []) tapeCells heads
    (∃! trace, trace.length ≤ 30 * (encGateKind encBits kind).length + 80 ∧
        M.runBranch ⟨start, stack⟩ trace = some ⟨done, stack⟩) ∧
      gateVisitKind tapes done.inputSymbol done.workTapeSymbols stack.head? =
        kind.map (fun _ => ()) ∧
      done.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      done.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) := by
  intro idTapes ws M start done
  let tm := (decodeGateAnswer idTapes).extendTapes e
  obtain ⟨_, _, _, hrun, ⟨_, hp', rfl, rfl⟩, _⟩ :=
    transformsWordsAt_decodeGateAnswer idTapes kind input 0 ws (Function.update_self _ _ _)
      (Function.update_of_ne (by decide) _ _)
      (fun i : Fin 5 => Function.update_of_ne (by simp [idTapes, Fin.ext_iff]; omega) _ _)
      input (0 : Fin (input.length + 2)) ws [] ⟨rfl, rfl, rfl⟩
  rw [Fin.ext (b := (0 : Fin (input.length + 2))) hp', List.append_nil] at hrun
  have he : tm.runFrom start (30 * (encGateKind encBits kind).length + 80) = done :=
    (runFrom_embed (decodeGateAnswer idTapes) e _ _ _ _).trans (congrArg (embed e · _ _) hrun)
  have hdest (j : Fin 5) :
      done.workTapes (e (j.castAdd 2)) = tapeOfList (gateAnswerWord (gateAnswerPartAt j) kind) :=
    (embed_workTapes_embed _ _ _ _ _).trans
      (congrArg tapeOfList (decodedGateAnswerWords_destination idTapes kind ws j))
  exact ⟨he ▸ existsUnique_runBranch_ofDeterministic tm
      (⟨start, stack⟩ : AuxPDA.Cfg k Bool Bool _ input) _ (he ▸ rfl),
    by have htag' (i : Fin 3) :
          done.workTapeSymbols (tapes.tagBits i) = (encGateKind encBits kind)[i.val]? := by
        rw [htag, embed_workTapeSymbols_embed]
        change tapeOfList (decodedGateAnswerWords idTapes kind ws
          (idTapes ((i.castAdd 2).castAdd 2))) 0 = _
        rw [decodedGateAnswerWords_destination idTapes, tapeOfList_zero,
          show gateAnswerPartAt (i.castAdd 2) = .inl i by fin_cases i <;> rfl, gateAnswerWord]
        cases (encGateKind encBits kind)[i.val]? <;> rfl
       rw [gateVisitKind, htag' 0, htag' 1, htag' 2]
       cases kind with | leaf _ | or => rfl | and inputs => cases inputs <;> rfl,
    hleft ▸ hdest 3, hright ▸ hdest 4⟩

/-! ### Leaf, OR-transfer, and gate-case submachines -/

section GateCases

variable (tapes : GateVisitTapes k)

/-- Finish a leaf case, leaving the stack in place and setting the rejection flag if false. -/
private def finishGateLeaf (truth : Bool) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ :=
    [⟨⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩, .stay⟩]

private theorem singleStayStep_runBranch (M : CountingAuxPDA k Bool Bool Unit)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (act : Turing.Action k Bool Unit)
    (hstate : cfg.tapes.state = some ())
    (htr : M.tr () cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym = [⟨act, .stay⟩]) :
    M.runBranch cfg [0] = some ⟨act.apply cfg.tapes, cfg.stack⟩ := by
  simp only [runBranch_cons, step?, actions, hstate, htr, List.getElem?_cons_zero,
    Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
    runBranch_nil]

private theorem finishGateLeaf_runBranch (cfg : AuxPDA.Cfg k Bool Bool Unit input) (truth : Bool)
    (hstate : cfg.tapes.state = some ())
    (hflag : truth = true → cfg.tapes.workTapeSymbols tapes.status = some true) :
    ∃ out, (finishGateLeaf tapes truth).runBranch cfg [0] = some out ∧
      TransferOutcome tapes.status cfg.tapes out cfg.stack truth cfg.tapes.workTapePos := by
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩
  exact ⟨⟨act.apply cfg.tapes, cfg.stack⟩, singleStayStep_runBranch _ cfg act hstate rfl,
    ⟨rfl, rfl, by cases truth
                  · simp [act, Turing.Action.apply, Cfg.workTapeSymbols]
                  · simpa [act, Turing.Action.apply, Cfg.workTapeSymbols] using hflag rfl,
     by
       funext i
       simp [act, Turing.Action.apply],
     moveInputPos_zero _,
     by simp [act, Turing.Action.apply], fun i hi => by
       funext z
       rw [Turing.Action.apply_workTapes_eq_ite]
       simp [act, hi]⟩⟩

/-- Push the prepared child frame only on a true verdict. A blank verdict also rejects. -/
private def orTransfer : CountingAuxPDA k Bool Bool (Option (Σ _ : Bool, Unit)) :=
  dispatch (fun valid => if valid then pushWorkWord tapes.left else finishGateLeaf tapes false)
    (fun _ work _ => (work tapes.status).getD false)

/-- Read the optional OR answer on `tapes.left`, setting `status` and advancing past `true`. -/
private def prepareOrAnswer : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    let valid := work tapes.left == some true
    [⟨⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩, .stay⟩]

/-- Interpret a buffered optional frame at its first cell, then either push it or reject. -/
private def transferOrAnswer : CountingAuxPDA k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) :=
  (prepareOrAnswer tapes).seq (orTransfer tapes)

/-- `transferOrAnswer` is deterministic (at most one action per configuration). -/
private theorem transferOrAnswer_actions_length_le_one
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) input) :
    ((transferOrAnswer tapes).actions cfg).length ≤ 1 := by
  refine seq_actions_length_le_one _ _ (fun c => ?_) (Dispatch.actions_length_le_one _ _ ?_) cfg
  · cases hc : c.tapes.state <;> simp [actions, hc, prepareOrAnswer]
  · intro valid d
    cases valid
    · cases hd : d.tapes.state <;> simp [actions, hd, finishGateLeaf]
    · exact pushWorkWord_actions_length_le_one tapes.left d

/-- Post-transfer head map for an OR gate: advances `tapes.left` by `width + 1` on a valid child. -/
@[expose] def orTransferHeads (width : ℕ) (valid : Bool) (heads : Fin k → ℤ) : Fin k → ℤ :=
  if valid then Function.update heads tapes.left (heads tapes.left + (width : ℤ) + 1) else heads

private theorem transferOrAnswer_runBranch (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (child : Option (Fin N)) (pending : List (Fin N))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encSilentOption encBits (child.map fun g => (finWord g).reverse))[j]?) :
    ∃ out, (transferOrAnswer tapes).runBranch (Sequential.left (orTransfer tapes) cfg)
        (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) = some out ∧
      TransferOutcome tapes.status cfg.tapes out (pendingGateBits (child.toList ++ pending))
        child.isSome (orTransferHeads tapes N.size child.isSome cfg.tapes.workTapePos) := by
  let valid := cfg.tapes.workTapeSymbols tapes.left == some true
  have hv : valid = child.isSome := by
    cases child <;> simpa [valid, Cfg.workTapeSymbols, encBits_apply] using
      congrArg (· == some true) (hword 0)
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩
  let mid : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  have hmStatus : mid.tapes.workTapeSymbols tapes.status = some child.isSome := by
    simp [mid, act, Turing.Action.apply, Cfg.workTapeSymbols, hdisjoint.symm, hv]
  have hmTapes i (hi : i ≠ tapes.status) : mid.tapes.workTapes i = cfg.tapes.workTapes i :=
    funext fun z => by
      rw [Turing.Action.apply_workTapes_eq_ite]
      simp [act, hi]
  let start : AuxPDA.Cfg k Bool Bool Unit input := ⟨mid.tapes.withState (some ()), mid.stack⟩
  have hdisp {b : Bool} {js out} (hb : child.isSome = b)
      (hr : (if b then pushWorkWord tapes.left else finishGateLeaf tapes false).runBranch start js =
        some out) :=
    Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      (singleStayStep_runBranch (prepareOrAnswer tapes) cfg act hstate rfl) rfl (by
        change (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) mid) (0 :: js) =
          _
        rw [orTransfer, Dispatch.runBranch_entry]
        simp only [Dispatch.selected, hmStatus, hb, Option.getD_some, ite_true]
        exact congrArg (Option.map (Dispatch.embed (State := fun _ : Bool => Unit) b)) hr)
  cases child with
  | none =>
    obtain ⟨out, hr, ho⟩ := finishGateLeaf_runBranch tapes start false rfl (fun h => nomatch h)
    exact ⟨_, hdisp rfl hr, (((hstack ▸ ho).rebase (funext fun i => by
        simp [orTransferHeads, start, mid, act, Turing.Action.apply, hv])
      (moveInputPos_zero _) (by simp [start, mid, act, Turing.Action.apply]) hmTapes).mapState
        (fun q => some (⟨false, q⟩ : Σ _ : Bool, Unit))).mapState Sum.inr⟩
  | some g =>
    have hmPos : mid.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
        (cfg.tapes.workTapePos tapes.left + 1) :=
      funext fun i => by
        by_cases hi : i = tapes.left <;> simp [mid, act, Turing.Action.apply, hv, hi]
    have hpush := pushGateFrame_runBranch tapes.left start g pending rfl hstack fun j _ => by
      have hidx : ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) := by
        push_cast
        omega
      simpa only [start, Cfg.withState, hmTapes _ hdisjoint, hmPos, Function.update_self,
        Int.add_assoc, ← hidx, Option.map_some,
        encSilentOption_some, encBits_apply, List.getElem?_cons_succ] using hword (j + 1)
    refine ⟨_, hdisp rfl hpush,
      ⟨rfl, rfl, by
        change mid.tapes.workTapes tapes.status
          (Function.update mid.tapes.workTapePos tapes.left _ tapes.status) = some true
        rw [Function.update_of_ne hdisjoint.symm]
        exact hmStatus,
       by
          change Function.update start.tapes.workTapePos tapes.left _ = _
          dsimp only [start, Cfg.withState]
          rw [hmPos, Function.update_self, Function.update_idem]
          simp [orTransferHeads, add_right_comm],
       moveInputPos_zero _,
      show mid.tapes.output = cfg.tapes.output by simp [mid, act, Turing.Action.apply], hmTapes⟩⟩

/-- The internal states of each gate case. -/
abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ (Check ⊕ (Unit ⊕ Option (Σ _ : Bool, Unit)))

/-- Handle a gate kind after inspection. -/
def gateVisitCase {Check : Type} (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b => finishGateLeaf tapes b
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq (orCheck.seq (transferOrAnswer tapes))

/-- Leaves and AND cases have at most one transition occurrence at each configuration. -/
theorem gateVisitCase_actions_length_le_one {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (kind : GateKind Unit)
    (hne : kind ≠ .or) (cfg : AuxPDA.Cfg k Bool Bool (GateCaseState Check kind) input) :
    ((gateVisitCase tapes orCheck kind).actions cfg).length ≤ 1 := by
  cases kind with
  | leaf b => cases hs : cfg.tapes.state <;> simp [actions, hs, gateVisitCase, finishGateLeaf]
  | or => exact (hne rfl).elim
  | and children =>
    cases children with
    | unary _ => exact pushWorkWord_actions_length_le_one tapes.left cfg
    | binary _ _ =>
      exact seq_actions_length_le_one _ _ (pushWorkWord_actions_length_le_one _)
        (pushWorkWord_actions_length_le_one _) cfg

/-- Work-tape heads after a non-OR gate case (leaf or unary/binary AND). -/
@[expose] def replayNonOrHeads {G : Type} (width : ℕ) (kind : GateKind G)
    (heads : Fin k → ℤ) : Fin k → ℤ :=
  match kind with
  | .and (.unary _) => Function.update heads tapes.left (width : ℤ)
  | .and (.binary _ _) =>
    Function.update (Function.update heads tapes.right (width : ℤ)) tapes.left (width : ℤ)
  | _ => heads

/-- Any tape other than `left` and `right` keeps its head under `replayNonOrHeads`. -/
theorem replayNonOrHeads_apply_of_ne {G : Type} (width : ℕ) (kind : GateKind G)
    (heads : Fin k → ℤ) (i : Fin k) (hl : i ≠ tapes.left) (hr : i ≠ tapes.right) :
    replayNonOrHeads tapes width kind heads i = heads i := by
  cases kind with
  | leaf _ | or => rfl
  | and children =>
    cases children with
    | unary _ => exact Function.update_of_ne hl _ _
    | binary _ _ => simp only [replayNonOrHeads, Function.update_of_ne hl, Function.update_of_ne hr]

/-- A leaf or AND case implements the deterministic online stack update. -/
theorem gateVisitCase_nonOr_runBranch {Check S : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool S input) (kind : GateKind (Fin N)) (pending : List (Fin N))
    (hne : kind ≠ .or) (hstack : cfg.stack = pendingGateBits pending)
    (hflag : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsep : tapes.left ≠ tapes.right) (hsl : tapes.status ≠ tapes.left)
    (hsr : tapes.status ≠ tapes.right)
    (hlp : cfg.tapes.workTapePos tapes.left = 0) (hrp : cfg.tapes.workTapePos tapes.right = 0)
    (hl : cfg.tapes.workTapes tapes.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : cfg.tapes.workTapes tapes.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse))) :
    let tag := kind.map (fun _ => ())
    let result := replayGate kind (fun _ => false) none pending
    ∃ trace out, trace.length ≤ 2 * (N.size + 1) ∧
      (gateVisitCase tapes orCheck tag).runBranch
        (Dispatch.start (gateVisitCase tapes orCheck) tag cfg) trace = some out ∧
      TransferOutcome tapes.status cfg.tapes out (pendingGateBits (result.getD pending))
        result.isSome (replayNonOrHeads tapes N.size kind cfg.tapes.workTapePos) := by
  let base : AuxPDA.Cfg k Bool Bool Unit input := ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  have hread (tape : Fin k) (child : Fin N) (hp : cfg.tapes.workTapePos tape = 0)
      (hw : cfg.tapes.workTapes tape = tapeOfList (finWord child).reverse) (j) (_ : j ≤ N.size) :
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (finWord child).reverse[j]? := by rw [hp, hw, zero_add, tapeOfList_ofNat]
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b =>
    obtain ⟨out, hrun, ho⟩ := finishGateLeaf_runBranch tapes base b rfl (fun _ => hflag)
    exact ⟨[0], out, by
        change 1 ≤ _
        omega,
      hrun,
      ⟨ho.halted, by cases b <;> simpa [replayGate] using ho.stack_eq.trans hstack,
        by cases b <;> exact ho.status_eq, ho.heads_eq, ho.input_eq, ho.output_eq, ho.tapes_eq⟩⟩
  | and children =>
    cases children with
    | unary child =>
      refine ⟨_, _, by simp,
        pushGateFrame_runBranch tapes.left base child pending rfl hstack (hread _ child hlp hl),
        ⟨rfl, rfl, by
          change cfg.tapes.workTapes tapes.status
            (Function.update cfg.tapes.workTapePos tapes.left _ tapes.status) = some true
          rw [Function.update_of_ne hsl]
          exact hflag,
          by simp [replayNonOrHeads, base, Cfg.withState, hlp], rfl, rfl, fun _ _ => rfl⟩⟩
    | binary left right =>
      let mid : AuxPDA.Cfg k Bool Bool Unit input := ⟨{ base.tapes with
        state := none, workTapePos := Function.update base.tapes.workTapePos tapes.right
          (base.tapes.workTapePos tapes.right + (N.size : ℤ)) }, pendingGateBits (right :: pending)⟩
      have hR := pushGateFrame_runBranch tapes.right base right pending rfl hstack
        (hread _ right hrp hr)
      have hL := pushGateFrame_runBranch tapes.left (Sequential.start (pushWorkWord tapes.left) mid)
        left (right :: pending) rfl rfl fun j hj => by
          simpa only [Sequential.start, mid, base, Cfg.withState, Function.update_of_ne hsep] using
            hread tapes.left left hlp hl j hj
      exact ⟨_, _, by simp [Nat.two_mul],
        (show Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg =
            Sequential.left (pushWorkWord tapes.left) base by
          simp only [Dispatch.start, gateVisitCase, seq_q₀, Sequential.left, base, Cfg.withState,
            Cfg.mapState, Option.elim_some]).symm ▸ Sequential.runBranch_append _ _ hR rfl hL,
        ⟨rfl, rfl, by
          change cfg.tapes.workTapes tapes.status
            (Function.update (Function.update cfg.tapes.workTapePos tapes.right _) tapes.left _
              tapes.status) = some true
          rw [Function.update_of_ne hsl, Function.update_of_ne hsr]
          exact hflag,
         by simp [Sequential.right, Sequential.start, AuxPDA.Cfg.mapState, Cfg.mapState, mid,
           replayNonOrHeads, base, Cfg.withState, hlp, hrp, Function.update_of_ne hsep],
         rfl, rfl, fun _ _ => rfl⟩⟩

end GateCases

/-! ### Nondeterministic OR-case controller -/

/-- Rewind the freshly written child word and pass it with the parent to a packed query. -/
noncomputable def packedOrCheck {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) :=
  (rewindAuxWorkWord (e 3)).seq (packedPrefixQuery tm layout e Bool)

/-- Rewinding and running the packed OR query offer at most one transition per configuration. -/
private theorem packedOrCheck_actions_length_le_one {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((packedOrCheck tm layout e).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (rewindAuxWorkWord (e 3)) (packedPrefixQuery tm layout e Bool)
    (rewindAuxWorkWord_actions_length_le_one (e 3))
    (packedPrefixQuery_actions_length_le_one tm layout e) cfg

section OrCase

open MultiTapeCTM.GuessMachine

/-- Raw 4-tape view of the OR-case input registers holding `parent` and a guess/mark word. -/
abbrev orRawCfg {count : ℕ} (parent : Fin count) (word : List Bool) : Cfg 4 Bool Unit input :=
  FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord parent, [], word] ![1, 0, 0, 0] ![1, 0, 0, 0] [])

private abbrev orStartCfg {S : Type} {count : ℕ} (e : Fin 4 ↪ Fin N) (parent : Fin count)
    (pending : List (Fin count)) (marks : List Bool) (base : Cfg N Bool S input) :
    AuxPDA.Cfg N Bool Bool Unit input :=
  ⟨(embed e (orRawCfg (input := input) parent marks) base.workTapes base.workTapePos).withState
    (some ()), pendingGateBits pending⟩

/-- Halted reply tape configuration of the inner prefix query for a guessed word `guess`. -/
abbrev orQueryReply {Q S : Type} {count : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild] (parent : Fin count)
    (base : Cfg N Bool S input) (guess : List Bool) :
    Cfg N Bool (InputPrefix.Control Q) input :=
  let ready := packedPrefixQueryReady (input := input) e (finWord parent) guess
    base.workTapes base.workTapePos
  queryReplyCfg layout (delimit (encProd encBits encBits (finWord parent, guess)))
    (encSilentOption encBits (C.replayOrFrame parent guess)) ready.workTapes ready.workTapePos

/-- Postcondition of a completed OR-gate branch on guessed word `guess`. -/
abbrev OrBranchPost {Q S S' : Type} {count : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin N)
    (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N) (C : LayeredSemiUnboundedCircuit (Fin count))
    [DecidableRel C.orChild] (parent : Fin count) (pending : List (Fin count))
    (base : Cfg N Bool S' input) (guess : List Bool) (out : AuxPDA.Cfg N Bool Bool S input) :
    Prop :=
  let child := C.replayOrChild parent guess
  let reply := orQueryReply (input := input) (Q := Q) layout e C parent base guess
  TransferOutcome tapes.status reply out (pendingGateBits (child.toList ++ pending))
    child.isSome (orTransferHeads tapes count.size child.isSome reply.workTapePos) ∧
    out.tapes.inputPos = 0 ∧ out.tapes.output = []

variable {Q S : Type} (tm : MultiTapeTM (k + 1) Bool Q)
  (layout : Fin (k + 1 + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
  {count : ℕ} (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
  (parent : Fin count) (pending : List (Fin count)) (marks : List Bool)
  (base : Cfg N Bool S input)

private abbrev orGuessedCfg {S : Type} {count : ℕ} (e : Fin 4 ↪ Fin N) (parent : Fin count)
    (pending : List (Fin count)) (base : Cfg N Bool S input) (guess : List Bool) :
    AuxPDA.Cfg N Bool Bool Unit input :=
  let readyCfg := embed e (orRawCfg (input := input) parent guess) base.workTapes base.workTapePos
  ⟨{ readyCfg with workTapePos := Function.update readyCfg.workTapePos (e 3) (guess.length : ℤ) },
    pendingGateBits pending⟩

private theorem guessAndRewind_runBranch (hguess : tapes.guess = e 3)
    (guess : List Bool) (hlen : marks.length = guess.length) :
    let start := orStartCfg (input := input) e parent pending marks base
    let readyCfg := embed e (orRawCfg (input := input) parent guess) base.workTapes base.workTapePos
    let guessed := orGuessedCfg (input := input) e parent pending base guess
    (guessWorkWord tapes.guess).runBranch start (trace guess) = some guessed ∧
      ∃ revTrace, revTrace.length ≤ guess.length + 2 ∧
        (rewindAuxWorkWord (Symbol := Bool) (StackSym := Bool) (e 3)).runBranch
          (Sequential.start (rewindAuxWorkWord (e 3)) guessed) revTrace =
          some ⟨readyCfg.withState none, start.stack⟩ := by
  intro start readyCfg guessed
  let rawE := embed e (orRawCfg (input := input) parent marks) base.workTapes base.workTapePos
  have hhead3 : start.tapes.workTapePos (e 3) = 0 := by
    simp [start, Cfg.withState, orRawCfg, FreezeInput.atPos, tapesCfg]
  have hmarks3 : start.tapes.workTapes (e 3) = tapeOfList marks := by
    simp [start, Cfg.withState, orRawCfg, FreezeInput.atPos, tapesCfg]
  obtain ⟨hm, hb⟩ := markedInterval_of_tapeOfList (e 3) start marks hlen hmarks3 hhead3
  have htapesEq : Function.update rawE.workTapes (e 3) (tapeOfList guess) = readyCfg.workTapes := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      fin_cases j <;> simp [e.injective.eq_iff, rawE, readyCfg, embed_workTapes_embed, orRawCfg,
        FreezeInput.atPos, tapesCfg]
    · simp [Function.update_of_ne (fun h => hi ⟨3, h.symm⟩), rawE, readyCfg, hi]
  have hg : (guessWorkWord tapes.guess).runBranch start (trace guess) = some guessed := by
    rw [hguess]
    have hr := guessWorkWord_runBranch (e 3) start guess rfl hm hb
    rw [hhead3, hmarks3, CopyBlock.writeBlock_tapeOfList marks guess hlen] at hr
    exact hr.trans (congrArg some (AuxPDA.Cfg.ext
      (Cfg.ext rfl rfl htapesEq (by
        change Function.update rawE.workTapePos (e 3) (0 + _) = _
        rw [zero_add]
        rfl) rfl) rfl))
  obtain ⟨revTrace, ⟨hrevLen, hrev⟩, _⟩ := rewindAuxWorkWord_runBranch (e 3) guessed guess
    guess.length (by simp [guessed, embed_workTapes_embed, orRawCfg,
      FreezeInput.atPos, tapesCfg]) (Function.update_self _ _ _) le_rfl
  have hsingle : Function.update guessed.tapes.workTapePos (e 3) 0 = readyCfg.workTapePos := by
    simpa only [guessed, Function.update_idem] using
      (show readyCfg.workTapePos (e 3) = 0 from hhead3) ▸
        Function.update_eq_self (e 3) readyCfg.workTapePos
  exact ⟨hg, revTrace, hrevLen, by simpa only [hsingle, Cfg.withState] using hrev⟩

section OrQuery

variable (hshared : e 0 = layout (Fin.last (k + 1)))
  (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range e)
  (hguess : tapes.guess = e 3) (hleft : tapes.left = layout (Fin.last k).castSucc)
  (hstatus : tapes.left ≠ tapes.status) (hmarks : marks.length = count.size)
  (hblank : ∀ i : Fin (k + 1), base.workTapes (layout i.castSucc) = fun _ => none)
  (hhead : ∀ i : Fin (k + 1), base.workTapePos (layout i.castSucc) = 0)
  (queryClock querySpace : ℕ)

include hshared hsep hguess hleft hstatus hmarks hblank hhead

private theorem gateVisitCase_or_guess_runBranch (guess : List Bool)
    (hlen : guess.length = count.size) {r : ℕ}
    (hstartHeads : ∀ i, |base.workTapePos i| ≤ (r : ℤ))
    (hstartPos : ∀ i, |(orStartCfg (input := input) e parent pending marks
      base).tapes.workTapePos i| ≤ (r : ℤ))
    (hbuf : ReplayBufferedQuery tm input (encProd encBits encBits (finWord parent, guess))
      (encSilentOption encBits (C.replayOrFrame parent guess)) queryClock querySpace) :
    let start := orStartCfg (input := input) e parent pending marks base
    let check := packedOrCheck tm layout e
    let machine := gateVisitCase tapes check .or
    let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
    let qRad := max 1 (max r (delimit (finWord parent)).length) +
      (querySpace + (N - (k + 1 + 1)))
    ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧
      tail.length ≤ 30 * count.size + 46 + queryClock ∧
      OrBranchPost (Q := Q) layout e tapes C parent pending base guess out ∧
      (∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
        target.Halted → js = tail) ∧
      ∀ js out, machine.runBranch entry (trace guess ++ js) = some out → ∀ i,
        |out.tapes.workTapePos i| ≤
          (max (r + (28 * count.size + 41)) qRad + (count.size + 3) : ℕ) := by
  intro start check machine entry qRad
  let parentWord := finWord parent
  let pre := delimit (encProd encBits encBits (parentWord, guess))
  let query := packedPrefixQuery tm layout e Bool
  let rewind := rewindAuxWorkWord (Symbol := Bool) (StackSym := Bool) (e 3)
  let cont := check.seq (transferOrAnswer tapes)
  let child := C.replayOrChild parent guess
  let pk :=
    packedPrefixQueryReady (input := input) e parentWord guess base.workTapes base.workTapePos
  obtain ⟨_, _, hrun, hqSpace⟩ := hbuf.headBound layout pk.workTapes pk.workTapePos
    (pendingGateBits pending)
    (packedPrefixQueryReady_abs_workTapePos_le e parentWord guess base.workTapes base.workTapePos
      hstartHeads)
  obtain ⟨hqc, ⟨queryTrace, ⟨checked, hcheck, hh, htapes, hp, hs, hpos, hout⟩, _⟩, hpackedSpace⟩ :=
    packedPrefixQuery_runBranch (input := input) tm layout e hshared hsep parentWord guess
      base.workTapes base.workTapePos hblank hhead (pendingGateBits pending) hrun
      ((InputPrefix.config_halted_iff pre _).mpr rfl)
  obtain ⟨hg, revTrace, hrevLen, hre⟩ := guessAndRewind_runBranch (input := input) e tapes parent
    pending marks base hguess guess (hmarks.trans hlen.symm)
  obtain ⟨trOut, htrRun, htrO⟩ := transferOrAnswer_runBranch tapes
    ⟨checked.tapes.withState (some ()), checked.stack⟩ child pending rfl hstatus hs fun j => by
      dsimp only [Cfg.withState]
      rw [← C.replayOrFrame_eq_map_child, htapes, hp, hleft,
        replayQuery_outputWord (Q := Q) layout pre _ _ _ (delimit_ne_nil _),
        replayQuery_outputHead (Q := Q) layout pre _ _ _ (delimit_ne_nil _),
        zero_add, tapeOfList_ofNat]
  let transferTrace := 0 :: if child.isSome then 0 :: List.replicate (count.size + 1) 0 else [0, 0]
  obtain ⟨_, hcontFull, hcontUniq, hcontSpace⟩ := seq_det_runBranch check (transferOrAnswer tapes)
    (packedOrCheck_actions_length_le_one tm layout e) (transferOrAnswer_actions_length_le_one tapes)
    (Sequential.runBranch_append rewind query hre rfl hcheck) (Option.map_eq_none_iff.mpr hh)
    (show (transferOrAnswer tapes).runBranch
        (Sequential.start (transferOrAnswer tapes)
          (Sequential.right (First := RewindWorkState) checked)) transferTrace = some trOut by
      simpa only [Sequential.left, Sequential.start, Sequential.right, AuxPDA.Cfg.mapState,
        Cfg.mapState, Cfg.withState, transferOrAnswer, seq_q₀, prepareOrAnswer, Option.elim_some]
        using htrRun) htrO.halted
  let guessed := orGuessedCfg (input := input) e parent pending base guess
  have hstartEq : Sequential.start cont guessed =
      Sequential.left (transferOrAnswer tapes)
        (Sequential.left query (Sequential.start rewind guessed)) := by
    simp only [cont, Sequential.start, Sequential.left, Cfg.mapState, Cfg.withState,
      seq_q₀, Option.elim_some, check, packedOrCheck, rewind]
  have hsplit {js target} (hr : machine.runBranch entry (trace guess ++ js) = some target) :
      ∃ tailOut, cont.runBranch (Sequential.left (transferOrAnswer tapes)
        (Sequential.left query (Sequential.start rewind guessed))) js = some tailOut ∧
        Sequential.right tailOut = target := by
    rw [show machine = (guessWorkWord tapes.guess).seq cont from rfl,
      Sequential.runBranch_suffix _ cont hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact ⟨tailOut, hstartEq ▸ hr, rfl⟩
  have hio := replayQuery_input_output (input := input) (Q := Q) layout pre
    (encSilentOption encBits (C.replayOrFrame parent guess)) pk.workTapes pk.workTapePos
    (delimit_ne_nil _)
  have hparent : parentWord.length = count.size := length_finWord parent
  have hpair : (encProd encBits encBits (parentWord, guess)).length = 3 * count.size + 1 := by
    enc_len [hparent, hlen]
  have hshift : (delimit parentWord).length = 2 * count.size + 1 := by enc_len [hparent]
  have htrLen : transferTrace.length ≤ count.size + 3 := by
    cases h : child <;> simp [transferTrace, h]
  have hrebased := htrO.rebase (congrArg (orTransferHeads tapes count.size child.isSome) hp)
    hpos hout fun i _ => congrFun htapes i
  refine ⟨(revTrace ++ queryTrace) ++ transferTrace, _,
    Sequential.runBranch_append (guessWorkWord tapes.guess) cont hg rfl (hstartEq.symm ▸ hcontFull),
    by
      have := hqc.length_le hcheck
      simp only [List.length_append]
      omega,
    ⟨(hrebased.mapState Sum.inr).mapState Sum.inr,
      hrebased.input_eq.trans hio.1, hrebased.output_eq.trans hio.2⟩,
    fun js target hr ht =>
      let ⟨tailOut, hr', he⟩ := hsplit hr
      hcontUniq js tailOut hr' (Option.map_eq_none_iff.mp (he ▸ ht)),
    fun js target hr i => by
      obtain ⟨tailOut, hr', rfl⟩ := hsplit hr
      have hafterGuess := abs_workTapePos_le_of_length_le hg hstartPos (length_trace guess).le
      have hcheckSpace : HeadBound check (Sequential.left query (Sequential.start rewind guessed))
          (max (r + (28 * count.size + 41)) qRad) := fun _ _ h j => by
        have hb' := Sequential.abs_workTapePos_le_of_deterministic_first rewind query
          (rewindAuxWorkWord_actions_length_le_one (e 3)) hre rfl hrevLen hafterGuess
          (hpackedSpace hstartPos hqSpace) h j
        rw [hpair, hshift, hlen, hparent] at hb'
        exact hb'.trans (Int.ofNat_le.mpr (by
          dsimp only [qRad]
          rw [show (delimit (finWord parent)).length = 2 * count.size + 1 from hshift]
          omega))
      exact ((hcontSpace hcheckSpace).mono (Nat.add_le_add_left htrLen _)) js tailOut hr' i⟩

omit hblank hhead in
/-- Lift a buffered OR-child callback directly to the native OR gate-visit case. -/
theorem gateVisitCase_or_of_buffered (cfg : AuxPDA.Cfg N Bool Bool S input)
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (layout i.castSucc) = 0)
    (hstack : cfg.stack = pendingGateBits pending)
    (hraw : embed e (orRawCfg (input := input) parent marks) cfg.tapes.workTapes
      cfg.tapes.workTapePos = cfg.tapes.withState (none : Option Unit))
    {r : ℕ} (hheads : ∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ))
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery tm input (encProd encBits encBits (finWord parent, guess))
        (encSilentOption encBits (C.replayOrFrame parent guess)) queryClock querySpace) :
    let check := packedOrCheck tm layout e
    let machine := gateVisitCase tapes check .or
    let entry := Dispatch.start (gateVisitCase tapes check) .or cfg
    let qRad := max 1 (max r (delimit (finWord parent)).length) +
      (querySpace + (N - (k + 1 + 1)))
    machine.HaltsWithin (31 * count.size + 47 + queryClock) entry ∧
      (∀ guess : List Bool, guess.length = count.size →
        ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧
          OrBranchPost (Q := Q) layout e tapes C parent pending cfg.tapes guess out ∧
          ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
            target.Halted → js = tail) ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
          OrBranchPost (Q := Q) layout e tapes C parent pending cfg.tapes guess out) ∧
      HeadBound machine entry (max (r + (28 * count.size + 41)) qRad + (count.size + 3)) := by
  intro check machine entry qRad
  let start := orStartCfg (input := input) e parent pending marks cfg.tapes
  let guesser := guessWorkWord (StackSym := Bool) tapes.guess
  let cont := check.seq (transferOrAnswer tapes)
  have hentry : Sequential.left cont start = entry := by
    dsimp only [start, orStartCfg, orRawCfg]
    rw [← hstack, hraw]
    simp only [Sequential.left, Dispatch.start, entry, cont, gateVisitCase, seq_q₀, Cfg.mapState,
      Cfg.withState, Option.elim_some]
  have hstartPos (i : Fin N) : |start.tapes.workTapePos i| ≤ (r : ℤ) := by
    simpa only [start, orStartCfg, Cfg.withState, congrArg (fun c => c.workTapePos i) hraw] using
      hheads i
  have hvisit guess (hlen : guess.length = count.size) :=
    gateVisitCase_or_guess_runBranch (input := input) tm layout e tapes C parent pending marks
      cfg.tapes hshared hsep hguess hleft hstatus hmarks hblank hhead
      queryClock querySpace guess hlen hheads hstartPos (hor guess hlen)
  obtain ⟨hmarked, hend⟩ := markedInterval_of_tapeOfList tapes.guess start marks hmarks
    (by simp [hguess, start, Cfg.withState, orRawCfg, FreezeInput.atPos, tapesCfg])
    (by simp [hguess, start, Cfg.withState, orRawCfg, FreezeInput.atPos, tapesCfg])
  have hguessClock := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
  have hmemGuess {before mid} (hb : guesser.runBranch start before = some mid) (hm : mid.Halted) :=
    (guessWorkWord_mem_branches tapes.guess start count.size rfl hmarked hend before).mp
      ((mem_branches_iff _ _ _ _).mpr ⟨hguessClock.length_le hb, mid, hb, hm⟩)
  rw [← hentry]
  refine ⟨(Sequential.haltsWithin_left guesser cont hguessClock fun before mid hb hm => by
      obtain ⟨guess, hlen, rfl⟩ := hmemGuess hb hm
      obtain ⟨tail, out, hrun, htail, hpost, _⟩ := hvisit guess hlen
      change (guesser.seq cont).runBranch (Sequential.left cont start) (trace guess ++ tail) =
        some out at hrun
      rw [Sequential.runBranch_suffix guesser cont hb hm, Option.map_eq_some_iff] at hrun
      obtain ⟨final, hr, rfl⟩ := hrun
      exact (haltsWithin_of_runBranch_of_actions_length_le_one cont
        (seq_actions_length_le_one _ _ (packedOrCheck_actions_length_le_one tm layout e)
          (transferOrAnswer_actions_length_le_one tapes))
        hr (Option.map_eq_none_iff.mp hpost.1.halted)).mono htail).mono (by omega),
    fun guess hlen => let ⟨tail, out, hr, _, hpost, hu, _⟩ := hvisit guess hlen
      ⟨tail, out, hr, hpost, hu⟩,
    fun indices out hr ho => by
      obtain ⟨before, mid, after, _, rfl, hbefore, hmid, _, _, _⟩ :=
        Sequential.exists_runBranch_split guesser cont hr ho
      obtain ⟨guess, hlen, rfl⟩ := hmemGuess hbefore hmid
      obtain ⟨_, _, hr', _, hpost, hu, _⟩ := hvisit guess hlen
      obtain rfl := hu after out hr ho
      exact ⟨guess, after, hlen, rfl, Option.some.inj (hr'.symm.trans hr) ▸ hpost⟩,
    fun js result hr => Sequential.runBranch_workTapePos guesser cont start
      (P := fun pos => ∀ i, |pos i| ≤ (max (r + (28 * count.size + 41)) qRad + (count.size + 3) :
        ℕ))
      (fun js mid h i =>
        (abs_workTapePos_le_of_length_le h hstartPos (hguessClock.length_le h) i).trans
          (Int.ofNat_le.mpr (by omega)))
      (fun before mid hb hh after final hf =>
        let ⟨guess, hlen, he⟩ := hmemGuess hb hh
        let ⟨_, _, _, _, _, _, hpos⟩ := hvisit guess hlen
        hpos after _ (Sequential.runBranch_append _ _ (he ▸ hb) hh hf)) hr⟩

end OrQuery

end OrCase

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
