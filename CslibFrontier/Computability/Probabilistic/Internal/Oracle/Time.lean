/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-! # Internal machine constructions for explicit oracle time

The quantitative halting contracts `ComputesOracleInTimeOn` and `ComputesOracleInTime` are
re-exported by `Oracle.Time`; their closed/open lifts, buffered sequential machine composition
`oComp`, halting conversions and joint-state proofs stay in this implementation module.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle
open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

/-! ### Private machine-level helpers -/

private abbrev OracleHandler (Operation State : Type) :=
  Operation × List Bool → StateT State PMF (List Bool)

private def HaltsOracle {k : ℕ} {Control Operation State : Type} [DecidableEq Operation]
    (m : MultiTapePTM k Bool Control Operation) (oracle : OracleHandler Operation State)
    (t : ℕ) (x : List Bool) (s : State) : Prop :=
  ∀ final ∈ (ProbOracleComp.runWith oracle (m.runOracleConfigFrom t (m.initialConfig x)) s).support,
    final.1.tapes.state = none

private def RealizesOracleAt {α β : Type} {k : ℕ} {Control Operation State : Type}
    [DecidableEq Operation] (m : MultiTapePTM k Bool Control Operation)
    (input : α ↪ List Bool) (output : β ↪ List Bool) (t : α → ℕ)
    (prog : α → FunctionOracleComp Operation β) (a : α)
    (oracle : OracleHandler Operation State) (s : State) : Prop :=
  ProbOracleComp.runWith oracle (output <$> prog a) s =
      ProbOracleComp.runWith oracle (m.runOracle (t a) (input a)) s ∧
    HaltsOracle m oracle (t a) (input a) s

private def ChannelsMatch {k₁ k₂ : ℕ} {S₁ S₂ Operation State : Type} [DecidableEq Operation]
    (m₁ : MultiTapePTM k₁ Bool S₁ Operation) (m₂ : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : OracleHandler Operation State) (x : List Bool) (t₁ t₂' : ℕ) (s : State) : Prop :=
  ∀ cfg₀ s₁,
    (cfg₀, s₁) ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support →
    (ProbOracleComp.runWith oracle
      (m₂.runOracleConfigFrom t₂'
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).map
      (Prod.map (fun c => (c.tapes.output, c.tapes.state)) id) =
    (ProbOracleComp.runWith oracle
      (m₂.runOracleConfigFrom t₂' (m₂.initialConfig cfg₀.tapes.output)) s₁).map
      (Prod.map (fun c => (c.tapes.output, c.tapes.state)) id)

private theorem of_computesTidily {Operation α β : Type} [DecidableEq Operation]
    [Finite Operation] {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → FunctionOracleComp Operation β} {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Operation)
    (h : ∀ a, machine.ComputesTidily (input a) (t a) (output <$> program a)) :
    ComputesOracleInTimeOn input output t program :=
  ⟨inferInstance, k, Control, inferInstance, machine, fun a _ oracle s =>
    ⟨((h a).runOracle oracle s).symm,
      ((h a) []).halted oracle s (machine.initialConfig (input a))
        (Cfg.init_eq_wordsCfg machine.initial (input a)) (fun _ => rfl)⟩⟩

private theorem runWith_ofClosed_initialConfig {k : ℕ} {State Operation OracleState : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool State)
    (oracle : OracleHandler Operation OracleState) (fuel : ℕ) (x : List Bool) (s : OracleState) :
    ProbOracleComp.runWith oracle
      ((ofClosed (Operation := Operation) machine).runOracleConfigFrom fuel
        ((ofClosed (Operation := Operation) machine).initialConfig x)) s =
      (ProbComp.eval (machine.runClosedConfigFrom fuel (machine.initialConfig x))).map
        fun cfg => ({ tapes := cfg.tapes, channels := fun _ => {} }, s) :=
  runWith_runOracleConfigFrom_ofClosed machine oracle fuel (fun _ => {}) (machine.initialConfig x) s

private theorem ofClosed_support_channels_eq {k : ℕ} {State Operation OracleState : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool State)
    (oracle : OracleHandler Operation OracleState) (fuel : ℕ) (x : List Bool) (s : OracleState)
    {r} (hr : r ∈ (ProbOracleComp.runWith oracle
      ((ofClosed (Operation := Operation) machine).runOracleConfigFrom fuel
        ((ofClosed (Operation := Operation) machine).initialConfig x)) s).support) :
    r.1.channels = fun _ => {} := by
  supp_cases hr [runWith_ofClosed_initialConfig] with ⟨_, _, rfl⟩
  rfl

private theorem ofClosed_spec {k : ℕ} {State Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ} {program : α → ProbComp β}
    (machine : MultiTapePTM k Bool State)
    (hmachine : RealizesInTimeOn machine input output t program)
    (a : α) {OracleState : Type} (oracle : OracleHandler Operation OracleState) (s : OracleState) :
    RealizesOracleAt (ofClosed (Operation := Operation) machine) input output t
      (fun a => ProbOracleComp.sample (program a)) a oracle s := by
  obtain ⟨hout, hhalt⟩ := hmachine a
  refine ⟨?_, fun final hfinal => ?_⟩
  · rw [run_interpret_runOracle_ofClosed, ← hout, ← ProbOracleComp.sample_map,
      ProbOracleComp.runWith_sample, ProbComp.eval_map]
  · supp_cases hfinal [runWith_ofClosed_initialConfig] with ⟨cfg, hcfg, rfl⟩
    exact hhalt cfg hcfg

/-! ### Basic properties of `ComputesOracleInTimeOn` -/

namespace ComputesOracleInTimeOn

variable {Operation α β γ : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
  {t t₁ t₂ : α → ℕ} {program program' : α → FunctionOracleComp Operation γ}

/-- Finiteness of the operation channel type is part of the certificate. -/
theorem finite_operations (h : ComputesOracleInTimeOn input output t program) :
    Finite Operation := h.1

/-- Enlarging the step schedule preserves halting oracle realization unconditionally, without
requiring the larger schedule to be computable. -/
theorem mono (h : ComputesOracleInTimeOn input output t₁ program) (hle : ∀ a, t₁ a ≤ t₂ a) :
    ComputesOracleInTimeOn input output t₂ program := by
  obtain ⟨hops, k, Control, hfinite, machine, hmachine⟩ := h
  refine ⟨hops, k, Control, hfinite, machine, fun a State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmachine a State oracle s
  refine ⟨hlaw.trans (run_interpret_runOracle_eq_of_halted machine oracle (input a) (hle a) s
    hhalt).symm, fun final hfinal => hhalt final ?_⟩
  rwa [run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ (hle a) s hhalt] at hfinal

/-- Equality of the complete joint output/state semantics preserves halting oracle realization. -/
theorem congr (h : ComputesOracleInTimeOn input output t program)
    (heq : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (program a) s =
        ProbOracleComp.runWith oracle (program' a) s) :
    ComputesOracleInTimeOn input output t program' := by
  obtain ⟨hops, k, Control, hfinite, machine, hmachine⟩ := h
  refine ⟨hops, k, Control, hfinite, machine, fun a State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmachine a State oracle s
  exact ⟨by simpa only [ProbOracleComp.runWith_map, heq] using hlaw, hhalt⟩

/-- Every supported encoded output has length at most `t a`, regardless of oracle reply lengths. -/
theorem length_le (h : ComputesOracleInTimeOn input output t program) (a : α)
    {State : Type} (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (s s' : State) {result : γ}
    (hresult : (result, s') ∈ (ProbOracleComp.runWith oracle (program a) s).support) :
    (output result).length ≤ t a := by
  obtain ⟨_, _, _, _, machine, hmachine⟩ := h
  have hmap : (output result, s') ∈
      (ProbOracleComp.runWith oracle (output <$> program a) s).support := by
    rw [ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(result, s'), hresult, rfl⟩
  rw [(hmachine a State oracle s).1] at hmap
  exact machine.length_output_runOracle_le oracle (t a) (input a) (output result) s s' hmap

/-- Instrumenting the private oracle state with a transcript shows that `program a` makes at most
`t a` external queries on every path, each of payload length at most `t a`. -/
theorem query_bounds (h : ComputesOracleInTimeOn input output t program) (a : α) :
    (program a).IsQueryBounded (t a) ∧
      (program a).QueriesSatisfy fun request => request.2.length ≤ t a := by
  obtain ⟨_, _, _, _, machine, hmachine⟩ := h
  obtain ⟨hcalls, hsize⟩ := machine.query_bounds_runOracle (t a) (input a)
  have htr : ∀ {State : Type} (oracle : OracleHandler Operation State)
      {s s' : State} {result : List Bool} {tr},
      (result, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (output <$> program a) (s, [])).support →
      (result, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (machine.runOracle (t a) (input a)) (s, [])).support := fun oracle _ _ _ _ hmem => by
    rwa [(hmachine a _ (OracleComp.withTranscript oracle) _).1] at hmem
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp <|
      ProbOracleComp.isQueryBounded_of_length_transcript_le fun _ oracle _ _ _ _ hmem =>
        hcalls.length_transcript_le oracle (htr oracle hmem),
    (OracleComp.queriesSatisfy_map_iff _ _).mp <|
      ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun _ oracle _ _ _ _ hmem =>
        hsize.forall_mem_transcript oracle (htr oracle hmem)⟩

/-- Every execution path of `program a` makes at most `t a` external queries. -/
theorem isQueryBounded (h : ComputesOracleInTimeOn input output t program) (a : α) :
    (program a).IsQueryBounded (t a) :=
  (h.query_bounds a).1

/-- Every external query issued by `program a` has payload length at most `t a`. -/
theorem queriesSatisfy_length_le (h : ComputesOracleInTimeOn input output t program) (a : α) :
    (program a).QueriesSatisfy fun request => request.2.length ≤ t a :=
  (h.query_bounds a).2

/-- A step-`t` oracle realization automatically satisfies the `(t, t)` time-and-query bound. -/
theorem computesOracleInTimeAndQueriesOn (h : ComputesOracleInTimeOn input output t program) :
    ComputesOracleInTimeAndQueriesOn input output t t program :=
  ⟨h, h.isQueryBounded⟩

/-- Sampling one private fair bit takes `1` step and leaves every external oracle untouched. -/
theorem uniform_bool [Finite Operation] (input : α ↪ List Bool) :
    ComputesOracleInTimeOn (Operation := Operation) input encBool (fun _ => 1)
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
  of_computesTidily coinMachine fun a => (runsWords_coinMachine (input a) []).computesTidily_map

/-- One bounded-prefix external query `(op, q)` reading at most `limit` reply bits runs in
`4 * q.length + 2 * limit + 6` steps. -/
theorem query_take_pair [Finite Operation] (op : Operation) :
    ComputesOracleInTimeOn (encProd encBits encUnary) encBits
      (fun request : List Bool × ℕ => 4 * request.1.length + 2 * request.2 + 6)
      (fun request => List.take request.2 <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
          (op, request.1)) :=
  of_computesTidily (queryTakePTM op) fun request =>
    (runsWords_queryTakePTM op request.1 request.2 []).computesTidily_map.congr fun _ _ _ => by
      simp only [coe_encBits, id_map]

section BufferedComp

variable {k₀ k₁ : ℕ} {State₀ State₁ Operation OracleState : Type} {x : List Bool}

private def oReserve (k₁ : ℕ) (cfg : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀) Bool State₀ Operation x :=
  cfg.embed (Fin.natAddEmb k₁) (fun _ _ => none) (fun _ => 0)

private def oBuffer (k₁ : ℕ) (cfg : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀ + 2) Bool State₀ Operation x :=
  (OutputToTape.config (oReserve k₁ cfg)).embed Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)

private def oSource (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (k₁ : ℕ) :
    MultiTapePTM (k₁ + k₀ + 2) Bool State₀ Operation :=
  ((m₁.extendTapes (Fin.natAddEmb k₁)).outputToTape).extendTapes Fin.castSuccEmb

private def oConsumer (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (k₀ : ℕ) :
    MultiTapePTM (k₁ + k₀ + 2) Bool State₁ Operation :=
  (m₂.extendTapes (Fin.castAddEmb k₀)).inputFromTape

private noncomputable def oContinuation (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (k₀ : ℕ)
    (mark : Bool) : MultiTapePTM (k₁ + k₀ + 2) Bool
      ((MarkWorkState ⊕ RewindWorkState) ⊕ State₁) Operation :=
  (ofDeterministic (prepareInput (k₁ + k₀) mark)).seq (oConsumer m₂ k₀)

/-- Buffered sequential composition of two oracle multitape PTMs: runs `m₁` to write its output
onto a buffer work tape, prepares that buffer with sentinel `mark`, and runs `m₂` on it. -/
private noncomputable def oComp (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (mark : Bool) :
    MultiTapePTM (k₁ + k₀ + 2) Bool
      (State₀ ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ State₁)) Operation :=
  (oSource m₁ k₁).seq (oContinuation m₂ k₀ mark)

private def oConsumerConfig (mark : Bool) (cfg₀ : Config k₀ Bool State₀ Operation x)
    (cfg₁ : Config k₁ Bool State₁ Operation cfg₀.tapes.output) :
    Config (k₁ + k₀ + 2) Bool State₁ Operation x :=
  InputFromTape.config mark
    (cfg₁.embed (Fin.castAddEmb k₀)
      (oReserve k₁ cfg₀).tapes.workTapes (oReserve k₁ cfg₀).tapes.workTapePos)
    x cfg₀.tapes.inputPos

private def oReady (mark : Bool) (k₁ : ℕ) (cfg₀ : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀ + 2) Bool (MarkWorkState ⊕ RewindWorkState) Operation x where
  tapes := ⟨none, cfg₀.tapes.inputPos,
    Fin.append (oReserve k₁ cfg₀).tapes.workTapes
      ![tapeOfList cfg₀.tapes.output, Function.update (fun _ => none) (-1) (some mark)],
    Fin.append (oReserve k₁ cfg₀).tapes.workTapePos (fun _ => 0), []⟩
  channels := cfg₀.channels

private theorem lastCases_two_eq_append {n : ℕ} {α : Type} (f : Fin n → α) (a b : α) :
    Fin.lastCases b (Fin.lastCases a f) = Fin.append f ![a, b] := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun r => ?_) j) i
  · rw [Fin.lastCases_last, show Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) from Fin.ext rfl,
      Fin.append_right]
    rfl
  · rw [Fin.lastCases_castSucc, Fin.lastCases_last,
      show (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) from Fin.ext rfl, Fin.append_right]
    rfl
  · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
      show r.castSucc.castSucc = Fin.castAdd 2 r from Fin.ext rfl, Fin.append_left]

private theorem oBuffer_tapes (k₁ : ℕ) (cfg₀ : Config k₀ Bool State₀ Operation x) :
    (oBuffer k₁ cfg₀).tapes =
      ⟨cfg₀.tapes.state, cfg₀.tapes.inputPos,
        Fin.append (oReserve k₁ cfg₀).tapes.workTapes
          ![tapeOfList cfg₀.tapes.output, fun _ => none],
        Fin.append (oReserve k₁ cfg₀).tapes.workTapePos
          ![(cfg₀.tapes.output.length : ℤ), 0], []⟩ := by
  simp only [oBuffer, Config.embed, OutputToTape.config, MultiTapeTM.embed_castSucc,
    MultiTapeTM.outCfg, lastCases_two_eq_append]
  rfl

private theorem natAdd_zero_ne_one (n : ℕ) : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 :=
  fun h => Nat.zero_ne_one (Nat.add_left_cancel (congrArg Fin.val h))

private theorem runFrom_oPrepare (mark : Bool) (k₁ : ℕ)
    (cfg₀ : Config k₀ Bool State₀ Operation x) :
    (prepareInput (k₁ + k₀) mark).runFrom
        ((oBuffer k₁ cfg₀).tapes.withState
          (some (prepareInput (k₁ + k₀) mark).q₀)) (cfg₀.tapes.output.length + 4) =
      (oReady mark k₁ cfg₀).tapes := by
  rw [MultiTapeTM.runFrom_prepareInput mark _ cfg₀.tapes.output
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_zero])
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_zero])
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]),
    oBuffer_tapes]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    dsimp only [Cfg.withState, oReady]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.update_of_ne (Fin.castAdd_ne_natAdd j 1), Fin.append_left, Fin.append_left]
    · fin_cases j
      · rw [show ((fun i => i) ⟨0, by decide⟩ : Fin 2) = 0 from rfl,
          Function.update_of_ne (natAdd_zero_ne_one (k₁ + k₀)), Fin.append_right, Fin.append_right]
        rfl
      · simp only [tm_step_simps, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · funext i
    dsimp only [Cfg.withState, oReady]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.update_of_ne (Fin.castAdd_ne_natAdd j 0), Fin.append_left, Fin.append_left]
    · fin_cases j
      · simp only [tm_step_simps, Fin.zero_eta]
      · rw [show ((fun i => i) ⟨1, by decide⟩ : Fin 2) = 1 from rfl,
          Function.update_of_ne (natAdd_zero_ne_one (k₁ + k₀)).symm, Fin.append_right,
          Fin.append_right]
        rfl

private theorem start_oReady (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x) :
    Sequential.start (oConsumer m₂ k₀) (oReady mark k₁ cfg₀) =
      oConsumerConfig mark cfg₀
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels } := by
  refine Config.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed_castAdd, oReserve,
          MultiTapeTM.embed_natAdd, Cfg.init, tm_step_simps]
    · fin_cases j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Cfg.init, tm_step_simps, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed_castAdd, oReserve,
          MultiTapeTM.embed_natAdd, Cfg.init, tm_step_simps]
    · fin_cases j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed, Cfg.init, tm_step_simps, Fin.zero_eta,
          Fin.mk_one, Fin.val_one, Nat.cast_one, sub_self]

private theorem runOracleConfigFrom_oSource [DecidableEq Operation]
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (k₁ fuel : ℕ) (x : List Bool) :
    (oSource m₁ k₁).runOracleConfigFrom fuel ((oSource m₁ k₁).initialConfig x) =
      oBuffer k₁ <$> m₁.runOracleConfigFrom fuel (m₁.initialConfig x) := by
  simp only [oSource, runOracleConfigFrom, MultiTapeMachine.initialConfig_extendTapes,
    MultiTapeMachine.initialConfig_outputToTape, MultiTapePTM.runConfigFrom_embed,
    MultiTapePTM.runConfigFrom_outputToTape, Functor.map_map]
  rfl

private theorem runOracleConfigFrom_oConsumer [DecidableEq Operation]
    (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x)
    (cfg₁ : Config k₁ Bool State₁ Operation cfg₀.tapes.output) (fuel : ℕ) :
    (oConsumer m₂ k₀).runOracleConfigFrom fuel (oConsumerConfig mark cfg₀ cfg₁) =
      oConsumerConfig mark cfg₀ <$> m₂.runOracleConfigFrom fuel cfg₁ := by
  simp only [oConsumer, oConsumerConfig, runOracleConfigFrom,
    MultiTapePTM.runConfigFrom_inputFromTape, MultiTapePTM.runConfigFrom_embed, Functor.map_map]
  rfl

private theorem runWith_oContinuation [DecidableEq Operation]
    (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x) (prepareTime runTime : ℕ) (s₁ : OracleState)
    (hprepare : cfg₀.tapes.output.length + 4 ≤ prepareTime)
    (hrun : ∀ final ∈ (ProbOracleComp.runWith oracle
      (m₂.runOracleConfigFrom runTime
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle
      ((oContinuation m₂ k₀ mark).runOracleConfigFrom (prepareTime + runTime)
        (Sequential.start (oContinuation m₂ k₀ mark) (oBuffer k₁ cfg₀))) s₁ =
      (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom runTime
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).map
        (fun (final, s₂) => (Sequential.right (oConsumerConfig mark cfg₀ final), s₂)) := by
  let prep := prepareInput (k₁ + k₀) mark
  let initial := Sequential.start (ofDeterministic prep) (oBuffer k₁ cfg₀)
  have hdet := runFrom_oPrepare mark k₁ cfg₀
  change prep.runFrom initial.tapes (cfg₀.tapes.output.length + 4) = _ at hdet
  have hprep : prep.runFrom initial.tapes prepareTime = (oReady mark k₁ cfg₀).tapes := by
    rw [prep.runFrom_eq_of_halt initial.tapes hprepare (congrArg Cfg.state hdet), hdet]
  have hstate : ProbOracleComp.runWith oracle
      ((ofDeterministic prep).runOracleConfigFrom prepareTime initial) s₁ =
      PMF.pure (oReady mark k₁ cfg₀, s₁) := by
    rw [run_interpret_runOracleConfigFrom_ofDeterministic, hprep]
    rfl
  change ProbOracleComp.runWith oracle
    (((ofDeterministic prep).seq (oConsumer m₂ k₀)).runOracleConfigFrom
      _ (Sequential.left (oConsumer m₂ k₀) initial)) s₁ = _
  rw [run_interpret_runOracleConfigFrom_seq _ _ oracle _ prepareTime runTime s₁
    (by simp only [hstate, PMF.support_pure, Set.mem_singleton_iff, forall_eq, oReady])
    (fun res hresult final hfinal => by
      supp_cases hresult [hstate]
      rw [start_oReady] at hfinal
      supp_cases hfinal [runOracleConfigFrom_oConsumer, runWith_norm] with ⟨⟨res, s₂⟩, hres, rfl⟩
      exact hrun (res, s₂) hres),
    hstate, PMF.pure_bind, start_oReady, runOracleConfigFrom_oConsumer, ProbOracleComp.runWith_map,
    PMF.map_comp]
  rfl

private theorem oComp_runOracle_and_halted [DecidableEq Operation]
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (mark : Bool)
    (x : List Bool) (t₁ t₂ : ℕ) (s : OracleState)
    (hfirst : ∀ final ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support, final.1.tapes.state = none)
    (hsecond : ∀ result ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support,
      ∀ final ∈ (ProbOracleComp.runWith oracle
        (m₂.runOracleConfigFrom t₂
          { tapes := Cfg.init m₂.initial result.1.tapes.output,
            channels := result.1.channels }) result.2).support,
        final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracle (t₁ + (t₁ + 4 + t₂)) x) s =
        (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).bind
          (fun (cfg₀, s₁) =>
            (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom t₂
              { tapes := Cfg.init m₂.initial cfg₀.tapes.output,
                channels := cfg₀.channels }) s₁).map (Prod.map (fun c => c.tapes.output) id)) ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracleConfigFrom
          (t₁ + (t₁ + 4 + t₂)) ((oComp m₂ m₁ mark).initialConfig x)) s).support,
        final.1.tapes.state = none := by
  have hlen {cfg₀ s₁} (hres : (cfg₀, s₁) ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support) :
      cfg₀.tapes.output.length + 4 ≤ t₁ + 4 :=
    Nat.add_le_add_right (by
      simpa only [MultiTapeMachine.initialConfig, Cfg.init, List.length_nil, Nat.zero_add] using
        length_output_le_of_mem_support_runOracleConfigFrom m₁ oracle t₁
          (m₁.initialConfig x) s hres) 4
  have hcomp : ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracleConfigFrom
        (t₁ + (t₁ + 4 + t₂)) ((oComp m₂ m₁ mark).initialConfig x)) s =
      (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).bind
        fun (cfg₀, s₁) =>
          (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom t₂
            { tapes := Cfg.init m₂.initial cfg₀.tapes.output,
              channels := cfg₀.channels }) s₁).map fun (cfg₁, s₂) =>
            (Sequential.right (Sequential.right (oConsumerConfig mark cfg₀ cfg₁)), s₂) := by
    change ProbOracleComp.runWith oracle
      (((oSource m₁ k₁).seq (oContinuation m₂ k₀ mark)).runOracleConfigFrom
        _ (Sequential.left (oContinuation m₂ k₀ mark) ((oSource m₁ k₁).initialConfig x))) s = _
    rw [run_interpret_runOracleConfigFrom_seq _ _ oracle _ t₁ (t₁ + 4 + t₂) s
      (fun _ hr => by
        supp_cases hr [runOracleConfigFrom_oSource, runWith_norm] with ⟨⟨cfg₀, s₁⟩, hcfg₀, rfl⟩
        exact hfirst (cfg₀, s₁) hcfg₀)
      (fun _ hr _ hf => by
        supp_cases hr [runOracleConfigFrom_oSource, runWith_norm] with ⟨⟨cfg₀, s₁⟩, hcfg₀, rfl⟩
        supp_cases hf [Prod.map_apply, id_eq, runWith_oContinuation m₂ oracle mark cfg₀ (t₁ + 4) t₂
          s₁ (hlen hcfg₀) (hsecond (cfg₀, s₁) hcfg₀)] with ⟨⟨cfg₁, s₂⟩, hcfg₁, rfl⟩
        exact congrArg (Option.map Sum.inr) (hsecond (cfg₀, s₁) hcfg₀ (cfg₁, s₂) hcfg₁)),
      runOracleConfigFrom_oSource, ProbOracleComp.runWith_map, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨cfg₀, s₁⟩ hcfg₀ => by
      dsimp only [Function.comp_def, Prod.map_apply, id_eq]
      rw [runWith_oContinuation m₂ oracle mark cfg₀ (t₁ + 4) t₂ s₁
        (hlen hcfg₀) (hsecond (cfg₀, s₁) hcfg₀), PMF.map_comp]
      rfl
  refine ⟨?_, fun final hfinal => ?_⟩
  · rw [runOracle_eq_map, ProbOracleComp.runWith_map, hcomp, PMF.map_bind]
    exact congrArg _ (funext fun ⟨_, _⟩ => PMF.map_comp ..)
  · supp_cases hfinal [hcomp] with ⟨⟨cfg₀, s₁⟩, hcfg₀, ⟨cfg₁, s₂⟩, hcfg₁, rfl⟩
    exact congrArg (Option.map Sum.inr ∘ Option.map Sum.inr)
      (hsecond (cfg₀, s₁) hcfg₀ (cfg₁, s₂) hcfg₁)

end BufferedComp

section OCompProof

variable {k₁ k₂ : ℕ} {State₁ State₂ State : Type}
  {first : α → FunctionOracleComp Operation β} {second : β → FunctionOracleComp Operation γ}
  {t₂ : β → ℕ} {t₂' : α → ℕ}
  (m₁ : MultiTapePTM k₁ Bool State₁ Operation) (m₂ : MultiTapePTM k₂ Bool State₂ Operation)
  (oracle : Operation × List Bool → StateT State PMF (List Bool)) (a : α) (s : State)

private theorem oComp_mem_word {s₁ : State} {cfg₀}
    (hlaw₁ : ProbOracleComp.runWith oracle (middle <$> first a) s =
      ProbOracleComp.runWith oracle (m₁.runOracle (t₁ a) (input a)) s)
    (hcfg₀ : (cfg₀, s₁) ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom (t₁ a) (m₁.initialConfig (input a))) s).support) :
    ∃ b, (b, s₁) ∈ (ProbOracleComp.runWith oracle (first a) s).support ∧
      middle b = cfg₀.tapes.output := by
  have hout : (cfg₀.tapes.output, s₁) ∈
      (ProbOracleComp.runWith oracle (m₁.runOracle (t₁ a) (input a)) s).support := by
    rw [runOracle_eq_map, ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(cfg₀, s₁), hcfg₀, rfl⟩
  rw [← hlaw₁] at hout
  supp_cases hout [runWith_norm] with ⟨⟨b, s₁'⟩, hb, heq⟩
  rcases Prod.mk.inj heq with ⟨hmid, rfl⟩
  exact ⟨b, hb, hmid⟩

private theorem oComp_halt_second
    (hlaw₁ : ProbOracleComp.runWith oracle (middle <$> first a) s =
      ProbOracleComp.runWith oracle (m₁.runOracle (t₁ a) (input a)) s)
    (hm₂ : ∀ b s₁, HaltsOracle m₂ oracle (t₂ b) (middle b) s₁)
    (ht₂ : ∀ s₁ b, (b, s₁) ∈ (ProbOracleComp.runWith oracle (first a) s).support → t₂ b ≤ t₂' a)
    (hchannels : ChannelsMatch m₁ m₂ oracle (input a) (t₁ a) (t₂' a) s) :
    ∀ result ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom (t₁ a) (m₁.initialConfig (input a))) s).support,
      ∀ final ∈ (ProbOracleComp.runWith oracle
        (m₂.runOracleConfigFrom (t₂' a)
          { tapes := Cfg.init m₂.initial result.1.tapes.output,
            channels := result.1.channels }) result.2).support,
        final.1.tapes.state = none := by
  rintro ⟨cfg₀, s₁⟩ hcfg₀ ⟨cfg₁, s₂⟩ hfinal
  obtain ⟨b, hb, hmid⟩ := oComp_mem_word m₁ oracle a s hlaw₁ hcfg₀
  have hmap : ((cfg₁.tapes.output, cfg₁.tapes.state), s₂) ∈ ((ProbOracleComp.runWith oracle
      (m₂.runOracleConfigFrom (t₂' a) (m₂.initialConfig cfg₀.tapes.output)) s₁).map
      (Prod.map (fun c => (c.tapes.output, c.tapes.state)) id)).support := by
    rw [← hchannels cfg₀ s₁ hcfg₀]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(cfg₁, s₂), hfinal, rfl⟩
  supp_cases hmap with ⟨⟨cfg₁', s₂'⟩, hcfg₁', heq⟩
  rw [← (Prod.mk.inj (Prod.mk.inj heq).1).2]
  have hhalt_word : ∀ {w}, middle b = w → HaltsOracle m₂ oracle (t₂' a) w s₁ := by
    rintro _ rfl final hf
    rw [run_interpret_runOracleConfigFrom_eq_of_halted m₂ oracle _ (ht₂ s₁ b hb) s₁
      (hm₂ b s₁)] at hf
    exact hm₂ b s₁ final hf
  exact hhalt_word hmid (cfg₁', s₂') hcfg₁'

private theorem oComp_eval_output
    (hlaw₁ : ProbOracleComp.runWith oracle (middle <$> first a) s =
      ProbOracleComp.runWith oracle (m₁.runOracle (t₁ a) (input a)) s)
    (hm₂ : ∀ b s₁, RealizesOracleAt m₂ middle output t₂ second b oracle s₁)
    (ht₂ : ∀ s₁ b, (b, s₁) ∈ (ProbOracleComp.runWith oracle (first a) s).support → t₂ b ≤ t₂' a)
    (hchannels : ChannelsMatch m₁ m₂ oracle (input a) (t₁ a) (t₂' a) s) :
    ProbOracleComp.runWith oracle (output <$> (first a >>= second)) s =
      (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom (t₁ a) (m₁.initialConfig (input a)))
          s).bind fun (cfg₀, s₁) =>
        (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom (t₂' a)
            { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).map
          (Prod.map (fun c => c.tapes.output) id) := by
  let cont (p : List Bool × State) :=
    Function.extend middle (fun b => ProbOracleComp.runWith oracle (output <$> second b) p.2)
      (fun _ => PMF.pure ([], p.2)) p.1
  have hcont (b : β) (s₁ : State) :
      cont (middle b, s₁) = ProbOracleComp.runWith oracle (output <$> second b) s₁ :=
    middle.injective.extend_apply ..
  calc ProbOracleComp.runWith oracle (output <$> (first a >>= second)) s
      = (ProbOracleComp.runWith oracle (middle <$> first a) s).bind cont := by
          rw [map_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.bind_map]
          exact PMF.bind_congr_on_support _ _ _ fun ⟨b, s₁⟩ _ => (hcont b s₁).symm
    _ = (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom (t₁ a)
          (m₁.initialConfig (input a))) s).bind fun r => cont (r.1.tapes.output, r.2) := by
          rw [hlaw₁, runOracle_eq_map, ProbOracleComp.runWith_map, PMF.bind_map]
          rfl
    _ = _ := PMF.bind_congr_on_support _ _ _ fun ⟨cfg₀, s₁⟩ hcfg₀ => by
          obtain ⟨b, hb, hmid⟩ := oComp_mem_word m₁ oracle a s hlaw₁ hcfg₀
          have hchan := congrArg (PMF.map (Prod.map Prod.fst id)) (hchannels cfg₀ s₁ hcfg₀)
          rw [PMF.map_comp, PMF.map_comp] at hchan
          refine Eq.trans ?_ hchan.symm
          rw [← hmid, hcont b s₁, (hm₂ b s₁).1, runOracle_eq_map, ProbOracleComp.runWith_map,
            run_interpret_runOracleConfigFrom_eq_of_halted m₂ oracle _ (ht₂ s₁ b hb) s₁
              (hm₂ b s₁).2]
          rfl

end OCompProof

-- Unconditional `ComputesOracleInTimeOn.bind` at `2 * t₁ a + t₂' a + 4` does not hold because
-- `ComputesOracleInTimeOn` allows `m₁` to halt with unsubmitted symbols in `queryBuffer`. Whenever
-- `ChannelsMatch` holds, `oComp m₂ m₁ true` composes both phases in `2 * t₁ a + t₂' a + 4` steps.
private theorem oComp_computesOracleInTimeOn [Finite Operation]
    {first : α → FunctionOracleComp Operation β} {second : β → FunctionOracleComp Operation γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ} {k₁ k₂ : ℕ} {State₁ State₂ : Type}
    [Finite State₁] [Finite State₂]
    (m₁ : MultiTapePTM k₁ Bool State₁ Operation) (m₂ : MultiTapePTM k₂ Bool State₂ Operation)
    (hm₁ : ∀ a (State : Type) (oracle : OracleHandler Operation State) s,
      RealizesOracleAt m₁ input middle t₁ first a oracle s)
    (hm₂ : ∀ b (State : Type) (oracle : OracleHandler Operation State) s,
      RealizesOracleAt m₂ middle output t₂ second b oracle s)
    (ht₂ : ∀ a (State : Type) (oracle : OracleHandler Operation State) s s' b,
      (b, s') ∈ (ProbOracleComp.runWith oracle (first a) s).support → t₂ b ≤ t₂' a)
    (hchannels : ∀ a (State : Type) (oracle : OracleHandler Operation State) s,
      ChannelsMatch m₁ m₂ oracle (input a) (t₁ a) (t₂' a) s) :
    ComputesOracleInTimeOn input output (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        second b) := by
  refine ⟨inferInstance, k₂ + k₁ + 2, _, inferInstance, oComp m₂ m₁ true,
    fun a State oracle s => ?_⟩
  obtain ⟨hlaw₁, hhalt₁⟩ := hm₁ a State oracle s
  have hhalt₂ := oComp_halt_second m₁ m₂ oracle a s hlaw₁ (fun b s₁ => (hm₂ b State oracle s₁).2)
    (fun s₁ b => ht₂ a State oracle s s₁ b) (hchannels a State oracle s)
  have hstep : 2 * t₁ a + t₂' a + 4 = t₁ a + (t₁ a + 4 + t₂' a) := by omega
  dsimp only
  rw [hstep]
  obtain ⟨hrun, hhalt⟩ := oComp_runOracle_and_halted m₁ m₂ oracle true (input a) (t₁ a) (t₂' a) s
    hhalt₁ hhalt₂
  exact ⟨(oComp_eval_output m₁ m₂ oracle a s hlaw₁ (fun b s₁ => hm₂ b State oracle s₁)
    (fun s₁ b => ht₂ a State oracle s s₁ b) (hchannels a State oracle s)).trans hrun.symm, hhalt⟩

/-- Sequence a closed halting probabilistic computation `ProbOracleComp.sample (first a)` before
any halting oracle continuation `second`, in `2 * t₁ a + t₂' a + 4` steps. -/
theorem bind_sample_left {first : α → ProbComp β} {second : β → FunctionOracleComp Operation γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesOracleInTimeOn middle output t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ComputesOracleInTimeOn input output (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← ProbOracleComp.sample (first a)
        second b) := by
  obtain ⟨k₁, State₁, _, m₁, hm₁⟩ := hfirst
  obtain ⟨hops, k₂, State₂, _, m₂, hm₂⟩ := hsecond
  refine oComp_computesOracleInTimeOn (ofClosed m₁) m₂ (fun a _ => ofClosed_spec m₁ hm₁ a) hm₂
    (fun a _ oracle s _ b hb => by
      supp_cases hb [runWith_norm] with ⟨b', hb', heq⟩
      exact heq.1 ▸ ht₂ a b' hb')
    (fun a _ oracle s cfg₀ _ hcfg₀ => by
      rw [ofClosed_support_channels_eq m₁ oracle (t₁ a) (input a) s hcfg₀]
      rfl)

/-- Sequence a halting oracle computation `first a` before a closed halting continuation
`ProbOracleComp.sample (second b)`, in `2 * t₁ a + t₂' a + 4` steps. -/
theorem bind_sample_right {first : α → FunctionOracleComp Operation β} {second : β → ProbComp γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesOracleInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn middle output t₂ second)
    (ht₂ : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      s s' b, (b, s') ∈ (ProbOracleComp.runWith oracle (first a) s).support → t₂ b ≤ t₂' a) :
    ComputesOracleInTimeOn input output (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        ProbOracleComp.sample (second b)) := by
  obtain ⟨hops, k₁, State₁, _, m₁, hm₁⟩ := hfirst
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hsecond
  refine oComp_computesOracleInTimeOn m₁ (ofClosed m₂) hm₁ (fun b _ => ofClosed_spec m₂ hm₂ b) ht₂
    fun a _ oracle s cfg₀ s₁ _ => ?_
  refine (congrArg (PMF.map _) (runWith_runOracleConfigFrom_ofClosed m₂ oracle (t₂' a) cfg₀.channels
    (m₂.initialConfig cfg₀.tapes.output) s₁)).trans ?_
  refine Eq.trans ?_ (congrArg (PMF.map _) (runWith_runOracleConfigFrom_ofClosed m₂ oracle (t₂' a)
    (fun _ => {}) (m₂.initialConfig cfg₀.tapes.output) s₁)).symm
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- A polynomially bounded halting oracle schedule gives a strict `IsOraclePPTOn` certificate. -/
theorem isOraclePPTOn (ht : PolyBounded (fun a => (input a).length) t)
    (h : ComputesOracleInTimeOn input output t program) :
    IsOraclePPTOn input output program := by
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨hops, k, Control, hfinite, machine, hmachine⟩ := h.mono hle
  let _ := hops
  let _ := hfinite
  refine IsOraclePPTOn.of_halting_clock machine
    (polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩) fun a State oracle s => ?_
  simpa only [ProbOracleComp.runWith_map] using hmachine a State oracle s

end ComputesOracleInTimeOn

/-- A program returning its declared encoding has the same explicit-time halting oracle
certificates. -/
theorem computesOracleInTimeOn_iff_encoded {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → FunctionOracleComp Operation β} :
    ComputesOracleInTimeOn input output t program ↔
      ComputesOracleInTimeOn input encBits t (fun a => output <$> program a) := by
  simp only [ComputesOracleInTimeOn, coe_encBits, id_map]

/-- Lift a closed halting realization to an open oracle realization via `ProbOracleComp.sample`,
preserving the exact step schedule `t`. -/
theorem ComputesInTimeOn.computesOracleInTimeOn {Operation α β : Type} [DecidableEq Operation]
    [Finite Operation] {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → ProbComp β} (h : ComputesInTimeOn input output t program) :
    ComputesOracleInTimeOn (Operation := Operation) input output t
      (fun a => ProbOracleComp.sample (program a)) := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h
  exact ⟨inferInstance, k, State, hfinite, ofClosed machine,
    fun a _ => ofClosed_spec machine hmachine a⟩

/-- A sampled closed program certified without external channels (`Operation := Empty`) is a closed
halting realization with the exact same step schedule `t`. -/
theorem ComputesOracleInTimeOn.computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → ProbComp β}
    (h : ComputesOracleInTimeOn (Operation := Empty) input output t
      (fun a => ProbOracleComp.sample (program a))) :
    ComputesInTimeOn input output t program := by
  obtain ⟨_, k, Control, hfinite, machine, hmachine⟩ := h
  refine ⟨k, Control, hfinite, machine, fun a => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmachine a Unit (fun q => q.1.elim) ()
  refine ⟨?_, fun final hfinal => ?_⟩
  · have hout := congrArg (PMF.map Prod.fst) hlaw
    rw [← ProbOracleComp.sample_map, runOracle_eq_sample_runClosed] at hout
    simpa only [runWith_norm, pmf_norm, PMF.map_id] using hout
  · apply hhalt (final, ())
    rw [MultiTapePTM.runOracleConfigFrom_empty, ProbOracleComp.runWith_sample]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, hfinal, rfl⟩

end Cslib.Probability

/-- Lift a plain deterministic time-and-space computation to a halting oracle realization with the
exact same step bound `t`. -/
theorem Turing.MultiTapeTM.ComputableInTimeAndSpace.computesOracleInTimeOn
    {Operation α β : Type} [DecidableEq Operation] [Finite Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f input output t s) :
    Cslib.Probability.ComputesOracleInTimeOn (Operation := Operation) input output t
      (fun a => pure (f a)) :=
  (h.computesInTimeOn.computesOracleInTimeOn (Operation := Operation)).congr
    fun _ _ _ _ => by simp only [runWith_norm, pmf_norm]

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- Deterministically prepare the input of a halting oracle program in
`2 * tf a + tp (prepare a) + 4` steps. -/
theorem ComputesOracleInTimeOn.preprocess {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : β → ℕ} {tf sf : α → ℕ} {program : β → FunctionOracleComp Operation γ} {prepare : α → β}
    (hprogram : ComputesOracleInTimeOn middle output tp program)
    (hprepare : ComputableInTimeAndSpace prepare input middle tf sf) :
    ComputesOracleInTimeOn input output (fun a => 2 * tf a + tp (prepare a) + 4)
      (fun a => program (prepare a)) := by
  refine (hprogram.bind_sample_left hprepare.computesInTimeOn ?_).congr
    fun _ _ _ _ => by simp only [runWith_norm, pmf_norm]
  intro a b hb
  supp_cases hb [pmf_norm]
  exact le_rfl

/-- Deterministically postprocess every result of a halting oracle program in
`2 * tp a + tf' a + 4` steps. -/
theorem ComputesOracleInTimeOn.map {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp tf' : α → ℕ} {tf sf : β → ℕ} {program : α → FunctionOracleComp Operation β} {f : β → γ}
    (hprogram : ComputesOracleInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpace f middle output tf sf)
    (htf : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      s s' b, (b, s') ∈ (ProbOracleComp.runWith oracle (program a) s).support → tf b ≤ tf' a) :
    ComputesOracleInTimeOn input output (fun a => 2 * tp a + tf' a + 4)
      (fun a => f <$> program a) :=
  (hprogram.bind_sample_right hf.computesInTimeOn htf).congr fun _ _ _ _ => by
    simp only [runWith_norm, pmf_norm, PMF.map]
    rfl

/-- Postprocess a halting oracle program with a deterministic length-indexed bound under a monotone
step function, using `hprogram.length_le` to bound intermediate encoded words by `tp a`. -/
theorem ComputesOracleInTimeOn.map_ofLength {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : α → ℕ} {tf sf : ℕ → ℕ} {program : α → FunctionOracleComp Operation β} {f : β → γ}
    (hprogram : ComputesOracleInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpaceOfLength f middle output tf sf)
    (hmono : Monotone tf) :
    ComputesOracleInTimeOn input output (fun a => 2 * tp a + tf (tp a) + 4)
      (fun a => f <$> program a) :=
  hprogram.map hf fun a _ oracle s s' _ hb => hmono (hprogram.length_le a oracle s s' hb)

/-- Issue one bounded-prefix external query `(op, request a)` reading at most `limit a` reply bits,
given a plain deterministic computation preparing `(request a, limit a)`. -/
theorem ComputesOracleInTimeOn.query_take {Operation α : Type} [DecidableEq Operation]
    [Finite Operation] (op : Operation) {input : α ↪ List Bool}
    {request : α → List Bool} {limit : α → ℕ} {tf sf : α → ℕ}
    (hprepare : ComputableInTimeAndSpace (fun a => (request a, limit a))
      input (encProd encBits encUnary) tf sf) :
    ComputesOracleInTimeOn input encBits
      (fun a => 2 * tf a + (4 * (request a).length + 2 * limit a + 6) + 4)
      (fun a => List.take (limit a) <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
          (op, request a)) :=
  (ComputesOracleInTimeOn.query_take_pair op).preprocess hprepare

private def boolNotTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    ⟨0, Fin.elim0, some (!(sym.getD false)), none⟩

private theorem computableInTimeAndSpace_boolNot :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
    rw [Turing.Cfg.inputSymbol_eq_inputAt]
    cases b <;> rfl
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    rw [MultiTapeTM.step_of_state rfl, hsym]
    simp only [boolNotTM, MultiTapeTM.tr_ofTr]
    cases b <;>
      refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by rw [h1]
  exact ⟨⟨1, hhalt, by rw [h1]⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalt,
    fun _ => Nat.zero_le _⟩

/-- Branch on a deterministic Boolean guard `cond a` for an explicit-time halting oracle
computation `yes a`, returning `false` when `cond a = false` without issuing external queries. -/
theorem ComputesOracleInTimeOn.condFalse {Operation α : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {cond : α → Bool} {tc sc ty : α → ℕ}
    {yes : α → FunctionOracleComp Operation Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesOracleInTimeOn input encBool ty yes) :
    ComputesOracleInTimeOn input encBool
      (fun a => 4 * tc a + 2 * (input a).length + 4 * ty a + 29)
      (fun a => if cond a then yes a else pure false) := by
  have hnc : ComputesInTimeOn input encBool (fun a => 2 * tc a + 5) (fun a => pure (!cond a)) := by
    simpa only [map_pure] using hcond.computesInTimeOn.map computableInTimeAndSpace_boolNot
      (tf' := fun _ => 1) fun _ _ _ => le_rfl
  obtain ⟨k₁, S₁, _, m₁, hm₁⟩ := hnc
  obtain ⟨hops, k₂, S₂, _, m₂, hm₂⟩ :=
    hyes.map computableInTimeAndSpace_boolNot fun _ _ _ _ _ _ _ => le_rfl
  let first : MultiTapePTM k₁ Bool S₁ Operation := ofClosed (Operation := Operation) m₁
  have hor : ComputesOracleInTimeOn input encBool
      (fun a => (2 * tc a + 5) + ((input a).length + 2 + (2 * ty a + 5)))
      (fun a => if !cond a then pure true else Bool.not <$> yes a) := by
    refine ⟨hops, k₁ + k₂ + 1, _, inferInstance, first.orElse m₂, fun a State oracle s => ?_⟩
    obtain ⟨h1_out, h1_halt⟩ := ofClosed_spec m₁ hm₁ a oracle s
    have hch : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom (2 * tc a + 5) (first.initialConfig (input a))) s).support,
        r.1.tapes.output ≠ [true] → r.1.channels = (m₂.initialConfig (input a)).channels :=
      fun _ hr _ => ofClosed_support_channels_eq m₁ oracle _ _ s hr
    have h2_halt : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom (2 * tc a + 5) (first.initialConfig (input a))) s).support,
        r.1.tapes.output ≠ [true] → HaltsOracle m₂ oracle (2 * ty a + 5) (input a) r.2 :=
      fun r _ _ => (hm₂ a State oracle r.2).2
    refine ⟨?_, orElse_runOracle_halted first m₂ oracle (input a) _ _ s h1_halt hch h2_halt⟩
    rw [eval_runOracle_orElse first m₂ oracle (input a) _ _ s h1_halt hch h2_halt, ← h1_out]
    cases hc : cond a with
    | false => simp only [hc, Bool.not_false, ↓reduceIte, runWith_norm, pmf_norm, encBool_apply]
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
        encBool_apply, List.cons.injEq, and_true, (hm₂ a State oracle s).1]
  refine ((hor.map computableInTimeAndSpace_boolNot (tf' := fun _ => 1)
    fun _ _ _ _ _ _ _ => le_rfl).mono fun _ => by omega).congr fun a _ _ _ => ?_
  cases cond a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, map_pure, Bool.not_true]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Functor.map_map, Bool.not_not,
      id_map']

/-- **Uniform strict oracle PPT is equivalent to halting oracle realization under a polynomially
bounded step schedule.** The forward direction extracts the halting witness directly via
`IsOraclePPTOn.exists_halting_polyClock`; the backward direction pads via
`ComputesOracleInTimeOn.mono`. -/
theorem isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn
    {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} :
    IsOraclePPTOn input output program ↔
      ∃ t, PolyBounded (fun a => (input a).length) t ∧
        ComputesOracleInTimeOn input output t program := by
  constructor
  · intro h
    have hops : Finite Operation := h.finite_operations
    obtain ⟨k, Control, hfinite, machine, c, d, hrun⟩ := h.exists_halting_polyClock
    refine ⟨fun a => c * ((input a).length + 1) ^ d,
      PolyBounded.of_forall_le c d (fun _ => le_rfl),
      hops, k, Control, hfinite, machine, fun a State oracle s => ?_⟩
    simpa only [ProbOracleComp.runWith_map] using hrun a State oracle s
  · rintro ⟨_, ht, hcomp⟩
    exact hcomp.isOraclePPTOn ht

/-! ### Joint `(t, q)` properties and parameterized API -/

namespace ComputesOracleInTimeAndQueriesOn

variable {Operation α β γ : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
  {t t₁ t₂ q q₁ q₂ : α → ℕ} {program program' : α → FunctionOracleComp Operation γ}

/-- Monotonicity in both the step schedule and the query budget. -/
theorem mono (h : ComputesOracleInTimeAndQueriesOn input output t₁ q₁ program)
    (ht : ∀ a, t₁ a ≤ t₂ a) (hq : ∀ a, q₁ a ≤ q₂ a) :
    ComputesOracleInTimeAndQueriesOn input output t₂ q₂ program :=
  ⟨h.1.mono ht, fun a => (h.2 a).mono (hq a)⟩

/-- Deterministic preprocessing updates the step bound while preserving the query budget. -/
theorem preprocess {tp qp : β → ℕ} {tf sf : α → ℕ}
    {program : β → FunctionOracleComp Operation γ} {prepare : α → β}
    (hprogram : ComputesOracleInTimeAndQueriesOn middle output tp qp program)
    (hprepare : ComputableInTimeAndSpace prepare input middle tf sf) :
    ComputesOracleInTimeAndQueriesOn input output
      (fun a => 2 * tf a + tp (prepare a) + 4) (fun a => qp (prepare a))
      (fun a => program (prepare a)) :=
  ⟨hprogram.1.preprocess hprepare, fun a => hprogram.2 (prepare a)⟩

/-- Deterministic postprocessing updates the step bound while preserving the query budget `q a`. -/
theorem map {tp qp tf' : α → ℕ} {tf sf : β → ℕ}
    {program : α → FunctionOracleComp Operation β} {f : β → γ}
    (hprogram : ComputesOracleInTimeAndQueriesOn input middle tp qp program)
    (hf : ComputableInTimeAndSpace f middle output tf sf)
    (htf : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      s s' b, (b, s') ∈ (ProbOracleComp.runWith oracle (program a) s).support → tf b ≤ tf' a) :
    ComputesOracleInTimeAndQueriesOn input output (fun a => 2 * tp a + tf' a + 4) qp
      (fun a => f <$> program a) :=
  ⟨hprogram.1.map hf htf, fun a => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hprogram.2 a)⟩

/-- Closed private sampling followed by an oracle continuation preserves the continuation's query
budget bound `q₂' a`. -/
theorem bind_sample_left {first : α → ProbComp β} {second : β → FunctionOracleComp Operation γ}
    {t₂ q₂ : β → ℕ} {t₂' q₂' : α → ℕ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesOracleInTimeAndQueriesOn middle output t₂ q₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a)
    (hq₂ : ∀ a b, q₂ b ≤ q₂' a) :
    ComputesOracleInTimeAndQueriesOn input output (fun a => 2 * t₁ a + t₂' a + 4) q₂'
      (fun a => do
        let b ← ProbOracleComp.sample (first a)
        second b) := by
  refine ⟨hsecond.1.bind_sample_left hfirst ht₂, fun a => ?_⟩
  simpa only [Nat.zero_add] using (ProbOracleComp.IsQueryBounded.sample (first a)).bind
    fun b => (hsecond.2 b).mono (hq₂ a b)

/-- An oracle computation followed by closed private postprocessing preserves the oracle
computation's query budget `q₁ a`. -/
theorem bind_sample_right {first : α → FunctionOracleComp Operation β} {second : β → ProbComp γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesOracleInTimeAndQueriesOn input middle t₁ q₁ first)
    (hsecond : ComputesInTimeOn middle output t₂ second)
    (ht₂ : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      s s' b, (b, s') ∈ (ProbOracleComp.runWith oracle (first a) s).support → t₂ b ≤ t₂' a) :
    ComputesOracleInTimeAndQueriesOn input output (fun a => 2 * t₁ a + t₂' a + 4) q₁
      (fun a => do
        let b ← first a
        ProbOracleComp.sample (second b)) := by
  refine ⟨hfirst.1.bind_sample_right hsecond ht₂, fun a => ?_⟩
  simpa only [Nat.add_zero] using (hfirst.2 a).bind fun b =>
    ProbOracleComp.IsQueryBounded.sample (second b)

end ComputesOracleInTimeAndQueriesOn

namespace ComputesOracleInTime

variable {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
  {t t₁ t₂ : ℕ → ℕ → ℕ} {program program' : ℕ → List Bool → FunctionOracleComp Operation β}

/-- Expose the underlying `ComputesOracleInTimeOn` certificate on `encProd encUnary encBits`. -/
theorem on (h : ComputesOracleInTime output t program) :
    ComputesOracleInTimeOn (encProd encUnary encBits) output
      (fun input => t input.1 input.2.length) (fun input => program input.1 input.2) := h

/-- Enlarging a parameterized step schedule preserves halting oracle realization unconditionally. -/
theorem mono (h : ComputesOracleInTime output t₁ program) (hle : ∀ n m, t₁ n m ≤ t₂ n m) :
    ComputesOracleInTime output t₂ program :=
  h.on.mono fun input => hle input.1 input.2.length

/-- Equality of the complete joint output/state semantics preserves parameterized halting
realization. -/
theorem congr (h : ComputesOracleInTime output t program)
    (heq : ∀ n aux (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (program n aux) s =
        ProbOracleComp.runWith oracle (program' n aux) s) :
    ComputesOracleInTime output t program' :=
  h.on.congr fun input => heq input.1 input.2

/-- Every execution path of `program n aux` makes at most `t n aux.length` external queries. -/
theorem isQueryBounded (h : ComputesOracleInTime output t program) (n : ℕ) (aux : List Bool) :
    (program n aux).IsQueryBounded (t n aux.length) :=
  h.on.isQueryBounded (n, aux)

/-- Every supported encoded output on `(n, aux)` has length at most `t n aux.length`. -/
theorem length_le (h : ComputesOracleInTime output t program) (n : ℕ) (aux : List Bool)
    {State : Type} (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (s s' : State) {result : β}
    (hresult : (result, s') ∈ (ProbOracleComp.runWith oracle (program n aux) s).support) :
    (output result).length ≤ t n aux.length :=
  h.on.length_le (n, aux) oracle s s' hresult

/-- A polynomially bounded parameterized halting oracle schedule gives `IsOraclePPT`. -/
theorem isOraclePPT (ht : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t))
    (h : ComputesOracleInTime output t program) :
    IsOraclePPT output program :=
  IsOraclePPTOn.isOraclePPT (h.on.isOraclePPTOn (polyBounded_of_param_schedule ht))

end ComputesOracleInTime

/-- **Parameterized uniform strict oracle PPT is equivalent to `ComputesOracleInTime` under a
polynomially bounded schedule in `n + aux.length`.** -/
theorem isOraclePPT_iff_exists_polyBounded_computesOracleInTime
    {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    {program : ℕ → List Bool → FunctionOracleComp Operation β} :
    IsOraclePPT output program ↔
      ∃ t : ℕ → ℕ → ℕ,
        PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
        ComputesOracleInTime output t program :=
  ⟨fun h =>
    let ⟨_, ht₀, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp h.on
    let ⟨t, ht, hle⟩ := exists_param_schedule_of_polyBounded ht₀
    ⟨t, ht, hcomp.mono hle⟩,
   fun ⟨_, ht, hcomp⟩ => hcomp.isOraclePPT ht⟩

/-- **Parameterized uniform strict oracle PPT is equivalent to `ComputesOracleInTimeAndQueries`
under polynomially bounded time and query schedules.** -/
theorem isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries
    {Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    {program : ℕ → List Bool → FunctionOracleComp Operation β} :
    IsOraclePPT output program ↔
      ∃ t q : ℕ → ℕ → ℕ,
        PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
        PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry q) ∧
        ComputesOracleInTimeAndQueries output t q program :=
  ⟨fun h =>
    let ⟨t, ht, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp h
    ⟨t, t, ht, ht, hcomp, hcomp.isQueryBounded⟩,
   fun ⟨_, _, ht, _, hcomp, _⟩ => hcomp.isOraclePPT ht⟩

end Cslib.Probability
