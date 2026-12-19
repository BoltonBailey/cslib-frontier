/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.CertStream
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExpectedTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Closed `MultiTapePTM` stream-output oracle simulator

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH`.
Compiles any `Unit`-oracle `MultiTapePTM` into a closed `(k + 1)`-work-tape `MultiTapePTM`
(`simPTM`) whose coin stream drives source instructions and supplies oracle answer bits while
emitting the injective tagged query log `encodeLog`. Linear-time computability follows directly
from `Turing.MultiTapePTM.computableInDegree_runClosedCoins`.
-/

namespace Cslib.Complexity.NondeterministicSETH

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

public section

/-- Finite control states of the closed oracle-stream simulator `simPTM`. -/
inductive SimState (State : Type) where
  | init
  | run (ms : Option State) (out : OutView) (ans : Option Bool) (sg : SignType)
  | emitBit (b : Bool) (ms : Option State) (out : OutView) (ans : Option Bool) (sg : SignType)
  | readAns (next : State) (out : OutView) (sg : SignType)
  | emitAns (a : Bool) (next : State) (out : OutView) (sg : SignType)
  | rewindAns (next : State) (out : OutView) (ans : Bool) (sg : SignType)
  | finish

instance instFiniteSimState {State : Type} [Finite State] : Finite (SimState State) :=
  Finite.of_injective
    (f := fun
      | .init => ((0 : Fin 7), none, OutView.empty, none, (0 : SignType), false)
      | .run ms o a sg => (1, ms, o, a, sg, false)
      | .emitBit b ms o a sg => (2, ms, o, a, sg, b)
      | .readAns nx o sg => (3, some nx, o, none, sg, false)
      | .emitAns a nx o sg => (4, some nx, o, some a, sg, false)
      | .rewindAns nx o a sg => (5, some nx, o, some a, sg, false)
      | .finish => (6, none, OutView.empty, none, 0, false)) fun x y h => by
    cases x <;> cases y <;> simp_all

/-- Closed `(k + 1)`-work-tape `MultiTapePTM` simulating `machine` against a coin/answer bit
stream and emitting the injective tagged query log `encodeLog`. -/
def simPTM {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    MultiTapePTM (k + 1) Bool (SimState State) Empty where
  initial := .init
  tr st inpSym work _ bit :=
    let lift (a : Turing.Action k Bool State) (anc : Option (Option Bool) × SignType)
        (em : Option Bool) (next : Option (SimState State)) :
        MultiTapeMachine.Action (k + 1) Bool (SimState State) Empty :=
      .step ⟨a.inputTape, Fin.lastCases anc a.workTapes, em, next⟩ Empty.elim Empty.elim
    let idle (anc : Option (Option Bool) × SignType) (em : Option Bool)
        (next : Option (SimState State)) :=
      lift ⟨0, fun _ => (none, 0), none, none⟩ anc em next
    let ancSym := work (Fin.last k)
    match st with
    | .init => idle (some (some true), 0) none (some (.run (some machine.initial) .empty none 0))
    | .run ms out ans sg =>
      match ms with
      | none =>
        if out = .one target then idle (none, 0) (some false) (some .finish)
        else idle (none, 0) none none
      | some s =>
        let aSym := if ancSym = some true then ans else none
        match machine.tr s inpSym (fun i => work i.castSucc) (fun () => aSym) bit with
        | .step action sym move =>
          let sg' := if ancSym = some true then move () else sg
          match sym () with
          | none =>
            lift action (none, move ()) none
              (some (.run action.state (out.push action.output) ans sg'))
          | some b =>
            lift action (none, move ()) (some true)
              (some (.emitBit b action.state (out.push action.output) ans sg'))
        | .query () next => idle (none, 0) (some false) (some (.readAns next out sg))
    | .emitBit b ms out ans sg => idle (none, 0) (some b) (some (.run ms out ans sg))
    | .readAns next out sg => idle (none, 0) (some true) (some (.emitAns bit next out sg))
    | .emitAns a next out sg => idle (none, 0) (some a) (some (.rewindAns next out a sg))
    | .rewindAns next out ans sg =>
      if ancSym = some true then
        idle (none, 0) none (some (.run (some next) out (some ans) 0))
      else
        idle (none, -sg) none (some (.rewindAns next out ans sg))
    | .finish => idle (none, 0) (some false) none

end

section PrivateSim

private def anchorTapeFn (z : ℤ) : Option Bool :=
  if z = 0 then some true else none

private def SignOK (pos : ℤ) (sg : SignType) : Prop :=
  (0 < pos → sg = 1) ∧ (pos < 0 → sg = -1)

private theorem signOK_update (pos : ℤ) (sg d : SignType) (h : SignOK pos sg) :
    SignOK (pos + d) (if pos = 0 then d else sg) := by
  by_cases hp : pos = 0
  · subst hp
    cases d <;> simp [SignOK]
  · simp only [hp, ↓reduceIte]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rw [h.2 hlt]
      cases d <;> simp [SignOK] <;> omega
    · rw [h.1 hgt]
      cases d <;> simp [SignOK] <;> omega

private theorem answerSymbol_eq_ite {ch : Channel Bool} {ans : Option Bool}
    (h : ch.answer = ans.toList) :
    ch.answerSymbol = if ch.answerPos = 0 then ans else none := by
  rcases ch with ⟨_, _, n | _⟩
  · cases n <;> cases ans <;> simp_all [Channel.answerSymbol]
    omega
  · rfl

variable {k : ℕ} {State : Type} {input : List Bool}

private def simCfg (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (aPos : ℤ) (out : List Bool) : Config (k + 1) Bool (SimState State) Empty input where
  tapes :=
    { state := st
      inputPos := cfg.tapes.inputPos
      workTapes := Fin.lastCases anchorTapeFn cfg.tapes.workTapes
      workTapePos := Fin.lastCases aPos cfg.tapes.workTapePos
      output := out }
  channels := Empty.elim

private abbrev simRunCfg (cfg : Config k Bool State Unit input) (ans : Option Bool) (sg : SignType)
    (outPre : List Bool) : Config (k + 1) Bool (SimState State) Empty input :=
  simCfg cfg (some (.run cfg.tapes.state (OutView.ofList cfg.tapes.output) ans sg))
    (cfg.channels ()).answerPos (outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b])

variable {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
  {aPos : ℤ} {out : List Bool}

private theorem simCfg_state : (simCfg cfg st aPos out).tapes.state = st := rfl
private theorem simCfg_inputSymbol :
    (simCfg cfg st aPos out).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
@[local simp] private theorem simCfg_output : (simCfg cfg st aPos out).tapes.output = out := rfl
private theorem simCfg_work_last :
    (simCfg cfg st aPos out).tapes.workTapeSymbols (Fin.last k) = anchorTapeFn aPos := by
  simp [simCfg, Cfg.workTapeSymbols]
private theorem simCfg_work_castSucc :
    (fun i : Fin k => (simCfg cfg st aPos out).tapes.workTapeSymbols i.castSucc) =
      cfg.tapes.workTapeSymbols :=
  funext fun i => by simp [simCfg, Cfg.workTapeSymbols]

@[local simp] private theorem runClosed_nil (m : MultiTapePTM k Bool State Empty)
    (c : Config k Bool State Empty input) : m.runClosedConfigFromCoins [] c = c := rfl
@[local simp] private theorem runClosed_cons (m : MultiTapePTM k Bool State Empty)
    (b : Bool) (bs : List Bool) (c : Config k Bool State Empty input) :
    m.runClosedConfigFromCoins (b :: bs) c =
      m.runClosedConfigFromCoins bs ((m.withCoin b).step c) := rfl

private theorem simCfg_step_idle (cfg : Config k Bool State Unit input)
    (st st' : Option (SimState State)) (aPos : ℤ) (out : List Bool) (d : SignType)
    (em : Option Bool) :
    (simCfg cfg st aPos out).step
      ⟨0, Fin.lastCases (none, d) (fun _ => (none, 0)), em, st'⟩ Empty.elim Empty.elim =
    simCfg cfg st' (aPos + d) (out ++ em.toList) := by
  tm_step [simCfg, Config.step]

private theorem simCfg_step_local (cfg : Config k Bool State Unit input)
    (st st' : Option (SimState State)) (out : List Bool) (action : Turing.Action k Bool State)
    (sym : Unit → Option Bool) (move : Unit → SignType) (em : Option Bool) :
    (simCfg cfg st (cfg.channels ()).answerPos out).step
      ⟨action.inputTape, Fin.lastCases (none, move ()) action.workTapes, em, st'⟩
      Empty.elim Empty.elim =
    simCfg (cfg.step action sym move) st' ((cfg.step action sym move).channels ()).answerPos
      (out ++ em.toList) := by
  tm_step [simCfg, Config.step]

private theorem simCfg_answerSymbols {ans : Option Bool}
    (hans : (cfg.channels ()).answer = ans.toList) :
    (fun () => if anchorTapeFn (cfg.channels ()).answerPos = some true then ans else none) =
      cfg.answerSymbols := by
  funext ⟨⟩
  simp only [anchorTapeFn, Config.answerSymbols, answerSymbol_eq_ite hans]
  split_ifs <;> simp_all

section Steps

variable {machine : MultiTapePTM k Bool State Unit} {target : Bool}

private theorem simPTM_step_init (bit : Bool) :
    ((simPTM machine target).withCoin bit).step ((simPTM machine target).initialConfig input) =
    simRunCfg (machine.initialConfig input) none 0 [] := by
  have hupd : Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) = anchorTapeFn := by
    funext z
    simp [anchorTapeFn, Function.update]
  tm_step [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simPTM, simCfg,
    MultiTapeMachine.initialConfig, Config.step, Cfg.init, Action.apply, hupd]

private theorem simCfg_step_idle0 (st st' : Option (SimState State)) (em : Option Bool) :
    (simCfg cfg st aPos out).step
      ⟨0, Fin.lastCases (none, 0) (fun _ => (none, 0)), em, st'⟩ Empty.elim Empty.elim =
    simCfg cfg st' aPos (out ++ em.toList) := by
  simpa only [SignType.coe_zero, add_zero] using simCfg_step_idle cfg st st' aPos out 0 em

private theorem simPTM_step_emitBit (bit b : Bool) (ms : Option State) (o : OutView)
    (a : Option Bool) (sg : SignType) :
    ((simPTM machine target).withCoin bit).step
      (simCfg cfg (some (.emitBit b ms o a sg)) aPos out) =
    simCfg cfg (some (.run ms o a sg)) aPos (out ++ [b]) :=
  simCfg_step_idle0 _ _ (some b)

private theorem simPTM_step_readAns (bit : Bool) (nx : State) (o : OutView)
    (sg : SignType) :
    ((simPTM machine target).withCoin bit).step (simCfg cfg (some (.readAns nx o sg)) aPos out) =
    simCfg cfg (some (.emitAns bit nx o sg)) aPos (out ++ [true]) :=
  simCfg_step_idle0 _ _ (some true)

private theorem simPTM_step_emitAns (bit a : Bool) (nx : State) (o : OutView)
    (sg : SignType) :
    ((simPTM machine target).withCoin bit).step (simCfg cfg (some (.emitAns a nx o sg)) aPos out) =
    simCfg cfg (some (.rewindAns nx o a sg)) aPos (out ++ [a]) :=
  simCfg_step_idle0 _ _ (some a)

private theorem simPTM_step_finish (bit : Bool) :
    ((simPTM machine target).withCoin bit).step (simCfg cfg (some .finish) aPos out) =
    simCfg cfg none aPos (out ++ [false]) :=
  simCfg_step_idle0 _ _ (some false)

private theorem simPTM_step_run_none (bit : Bool) (ans : Option Bool) (sg : SignType)
    (outPre : List Bool) (hs : cfg.tapes.state = none) :
    ((simPTM machine target).withCoin bit).step (simRunCfg cfg ans sg outPre) =
      if OutView.ofList cfg.tapes.output = .one target then
        simCfg cfg (some .finish) (cfg.channels ()).answerPos
          ((outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) ++ [false])
      else
        simCfg cfg none (cfg.channels ()).answerPos
          (outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) := by
  simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simRunCfg, simCfg_state, hs, simPTM]
  split_ifs
  · exact simCfg_step_idle0 _ _ (some false)
  · simpa only [Option.toList_none, List.append_nil] using simCfg_step_idle0 (cfg := cfg)
      (aPos := (cfg.channels ()).answerPos) _ _ none

private theorem simPTM_step_run_local (bit : Bool) (st : State) (ans : Option Bool) (sg : SignType)
    (outPre : List Bool) (action : Turing.Action k Bool State) (sym : Unit → Option Bool)
    (move : Unit → SignType) (hs : cfg.tapes.state = some st)
    (hans : (cfg.channels ()).answer = ans.toList)
    (ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .step action sym move) :
    let cfg' := cfg.step action sym move
    let sg' := if (cfg.channels ()).answerPos = 0 then move () else sg
    ((simPTM machine target).withCoin bit).step (simRunCfg cfg ans sg outPre) =
      match sym () with
      | none => simRunCfg cfg' ans sg' outPre
      | some b =>
        simCfg cfg' (some (.emitBit b cfg'.tapes.state (OutView.ofList cfg'.tapes.output) ans sg'))
          (cfg'.channels ()).answerPos
          ((outPre ++ (cfg.channels ()).queryBuffer.flatMap fun x => [true, x]) ++ [true]) := by
  dsimp only
  have hsg_eq : (if anchorTapeFn (cfg.channels ()).answerPos = some true then move () else sg) =
      if (cfg.channels ()).answerPos = 0 then move () else sg := by
    simp [anchorTapeFn]
  simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simRunCfg, simCfg_state,
    simCfg_inputSymbol, simCfg_work_castSucc, simCfg_work_last, hs, simPTM,
    simCfg_answerSymbols hans, ht, hsg_eq]
  cases hsym : sym () with
  | none =>
    simpa [Config.step, hsym, OutView.ofList_append_toList] using
      simCfg_step_local cfg _ _ _ action sym move none
  | some b =>
    simpa only [Config.step, Action.apply, hsym, OutView.ofList_append_toList,
      Option.toList_some] using simCfg_step_local cfg _ _ _ action sym move (some true)

private theorem simPTM_step_run_query (bit : Bool) (st next : State) (ans : Option Bool)
    (sg : SignType) (outPre : List Bool) (hs : cfg.tapes.state = some st)
    (hans : (cfg.channels ()).answer = ans.toList)
    (ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .query () next) :
    ((simPTM machine target).withCoin bit).step (simRunCfg cfg ans sg outPre) =
      simCfg cfg (some (.readAns next (OutView.ofList cfg.tapes.output) sg))
        (cfg.channels ()).answerPos
        ((outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) ++ [false]) := by
  simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simRunCfg, simCfg_state,
    simCfg_inputSymbol, simCfg_work_castSucc, simCfg_work_last, hs, simPTM,
    simCfg_answerSymbols hans, ht]
  exact simCfg_step_idle0 _ _ (some false)

private theorem runClosed_rewindAns (next : State) (outV : OutView) (ans : Bool) {sg : SignType}
    (hsg : SignOK aPos sg) (simCoins : List Bool) :
    (simCoins.length ≤ aPos.natAbs →
      ((simPTM machine target).runClosedConfigFromCoins simCoins
        (simCfg cfg (some (.rewindAns next outV ans sg)) aPos out)).tapes.output = out) ∧
    (aPos.natAbs < simCoins.length →
      (simPTM machine target).runClosedConfigFromCoins simCoins
        (simCfg cfg (some (.rewindAns next outV ans sg)) aPos out) =
      (simPTM machine target).runClosedConfigFromCoins (simCoins.drop (aPos.natAbs + 1))
        (simCfg cfg (some (.run (some next) outV (some ans) 0)) 0 out)) := by
  induction hn : aPos.natAbs generalizing aPos simCoins with
  | zero =>
    obtain rfl : aPos = 0 := Int.natAbs_eq_zero.mp hn
    cases simCoins with
    | nil => exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | cons b rest =>
      have hstep : ((simPTM machine target).withCoin b).step
          (simCfg cfg (some (.rewindAns next outV ans sg)) 0 out) =
          simCfg cfg (some (.run (some next) outV (some ans) 0)) 0 out := by
        simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simCfg_state, simPTM,
          simCfg_work_last, anchorTapeFn, ↓reduceIte]
        simpa only [Option.toList_none, List.append_nil] using simCfg_step_idle0 _ _ none
      exact ⟨fun h => by simp at h, fun _ => by simp [hstep]⟩
  | succ m ih =>
    have hne : aPos ≠ 0 := fun h0 => by simp [h0] at hn
    cases simCoins with
    | nil => exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | cons b rest =>
      have hstep : ((simPTM machine target).withCoin b).step
          (simCfg cfg (some (.rewindAns next outV ans sg)) aPos out) =
          simCfg cfg (some (.rewindAns next outV ans sg)) (aPos + (-sg : SignType)) out := by
        simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, simCfg_state, simPTM,
          simCfg_work_last, anchorTapeFn, ite_eq_right hne, reduceCtorEq, ↓reduceIte]
        simpa using simCfg_step_idle cfg _ _ aPos out (-sg) none
      have ⟨habs, hsg'⟩ : (aPos + (-sg : SignType)).natAbs = m ∧
          SignOK (aPos + (-sg : SignType)) sg := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hsg.2 hlt, neg_neg, SignType.coe_one]
          exact ⟨by omega, ⟨fun hp => by omega, fun _ => rfl⟩⟩
        · rw [hsg.1 hgt, SignType.coe_neg, SignType.coe_one]
          exact ⟨by omega, ⟨fun _ => rfl, fun hp => by omega⟩⟩
      obtain ⟨h1, h2⟩ := ih hsg' rest habs
      simp only [runClosed_cons, hstep, List.length_cons, List.drop_succ_cons]
      exact ⟨fun hle => h1 (by omega), fun hlt => h2 (by omega)⟩

private theorem simPTM_finish_halted (ans : Option Bool) (sg : SignType) (outPre : List Bool)
    (hs : cfg.tapes.state = none) (ho : cfg.tapes.output = [target]) :
    ((simPTM machine target).runClosedConfigFromCoins [false, false]
      (simRunCfg cfg ans sg outPre)).tapes.output =
    outPre ++ encodeLog [] (cfg.channels ()).queryBuffer := by
  simp only [runClosed_cons, runClosed_nil, simPTM_step_run_none false ans sg outPre hs,
    OutView.ofList_eq_one_iff.mpr ho, ↓reduceIte, simPTM_step_finish, simCfg_output]
  simp [Cslib.Encoding.delimit, List.append_assoc]

private theorem runClosed_run_complete (g : List Bool → Bool) (coins : List Bool)
    (cfg : Config k Bool State Unit input) (ans : Option Bool) (sg : SignType) (outPre : List Bool)
    (hans : (cfg.channels ()).answer = ans.toList) (hsg : SignOK (cfg.channels ()).answerPos sg)
    (hhalt : (oracleFinalCfg machine g coins cfg).tapes.state = none)
    (hout : (oracleFinalCfg machine g coins cfg).tapes.output = [target]) :
    ∃ simCoins : List Bool,
      simCoins.length ≤ 4 * coins.length + (cfg.channels ()).answerPos.natAbs + 2 ∧
      ((simPTM machine target).runClosedConfigFromCoins simCoins
        (simRunCfg cfg ans sg outPre)).tapes.output =
      outPre ++ encodeLog (oracleQueryLogFrom machine g coins cfg)
        ((oracleFinalCfg machine g coins cfg).channels ()).queryBuffer := by
  induction coins generalizing cfg ans sg outPre with
  | nil =>
    simp only [oracleFinalCfg_nil, oracleQueryLogFrom_nil] at hhalt hout ⊢
    exact ⟨[false, false], by simp, simPTM_finish_halted ans sg outPre hhalt hout⟩
  | cons bit coins ih =>
    rcases hs : cfg.tapes.state with _ | st
    · simp only [oracleFinalCfg_cons_none _ _ hs,
        oracleQueryLogFrom_cons_none _ _ hs] at hhalt hout ⊢
      exact ⟨[false, false], by simp, simPTM_finish_halted ans sg outPre hs hout⟩
    · simp only [oracleFinalCfg, oracleQueryLogFrom, hs] at hhalt hout ⊢
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · simp only [ht] at hhalt hout ⊢
        have hpos_le : ((cfg.step action sym move).channels ()).answerPos.natAbs ≤
            (cfg.channels ()).answerPos.natAbs + 1 := by
          cases hm : move () <;> simp [Config.step, hm] <;> omega
        obtain ⟨sc, hsc_len, hsc_out⟩ := ih (cfg.step action sym move) ans
          (if (cfg.channels ()).answerPos = 0 then move () else sg) outPre hans
          (signOK_update _ sg (move ()) hsg) hhalt hout
        have hstep := simPTM_step_run_local (target := target) bit st ans sg outPre action sym move
          hs hans ht
        cases hsym : sym () with
        | none =>
          rw [hsym] at hstep
          refine ⟨bit :: sc, by
            simp only [List.length_cons]
            omega, by simpa only [runClosed_cons, hstep] using hsc_out⟩
        | some b =>
          rw [hsym] at hstep
          refine ⟨bit :: false :: sc, by
            simp only [List.length_cons]
            omega, ?_⟩
          simp only [runClosed_cons, hstep, simPTM_step_emitBit]
          simpa [simRunCfg, Config.step, hsym, List.append_assoc] using hsc_out
      · simp only [ht, encodeLog_cons] at hhalt hout ⊢
        set a := g (cfg.channels ()).queryBuffer
        let outPre' := outPre ++ delimit (cfg.channels ()).queryBuffer ++ [true, a]
        obtain ⟨sc, hsc_len, hsc_out⟩ := ih (cfg.receive () next [a]) (some a) 0 outPre'
          (by simp [Config.receive]) (by simp [Config.receive, SignOK]) hhalt hout
        simp only [Config.receive, Function.update_self, Int.natAbs_zero] at hsc_len
        refine ⟨bit :: a :: false :: (List.replicate ((cfg.channels ()).answerPos.natAbs + 1)
            false ++ sc), by
          simp only [List.length_cons, List.length_append, List.length_replicate]
          omega, ?_⟩
        simp only [runClosed_cons, simPTM_step_run_query bit st next ans sg outPre hs hans ht,
          simPTM_step_readAns, simPTM_step_emitAns]
        rw [(runClosed_rewindAns next _ a hsg _).2 (by
            simp only [List.length_append, List.length_replicate]
            omega),
          List.drop_left' (List.length_replicate ..)]
        simpa [simRunCfg, Config.receive, simCfg, outPre', Cslib.Encoding.delimit,
          List.append_assoc] using hsc_out

private theorem peel_query_prefix {qbuf rem : List Bool} {a : Bool} {qs : List (List Bool × Bool)}
    (hpre : delimit qbuf ++ [true, a] <+: encodeLog qs rem) :
    ∃ qs', qs = (qbuf, a) :: qs' := by
  obtain ⟨suf, hsuf⟩ := hpre
  rcases qs with _ | ⟨⟨q', a'⟩, qs'⟩
  · rw [encodeLog_nil, List.append_assoc] at hsuf
    exact nomatch (delimit_append_inj hsuf).2
  · rw [encodeLog_cons, List.append_assoc, List.append_assoc] at hsuf
    obtain ⟨hq_eq, hrest⟩ := delimit_append_inj hsuf
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
    obtain ⟨_, ha, _⟩ := hrest
    exact ⟨qs', by rw [hq_eq, ha]⟩

private theorem runClosed_readAns_sound (next : State) (sg : SignType)
    (outPre rest rem : List Bool) (qs : List (List Bool × Bool))
    (hsg : SignOK (cfg.channels ()).answerPos sg)
    (heq : ((simPTM machine target).runClosedConfigFromCoins rest
      (simCfg cfg (some (.readAns next (OutView.ofList cfg.tapes.output) sg))
        (cfg.channels ()).answerPos
        ((outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) ++
          [false]))).tapes.output = outPre ++ encodeLog qs rem) :
    ∃ a remCoins qs', qs = ((cfg.channels ()).queryBuffer, a) :: qs' ∧
      remCoins.length < rest.length ∧
      ((simPTM machine target).runClosedConfigFromCoins remCoins
        (simRunCfg (cfg.receive () next [a]) (some a) 0
          (outPre ++ delimit (cfg.channels ()).queryBuffer ++ [true, a]))).tapes.output =
        (outPre ++ delimit (cfg.channels ()).queryBuffer ++ [true, a]) ++ encodeLog qs' rem := by
  rcases rest with _ | ⟨a, _ | ⟨b', rest3⟩⟩
  · exact (encodeLog_ne_prefix (cfg.channels ()).queryBuffer [false] (Or.inl (by simp)) qs rem
      (List.append_cancel_left (as := outPre) (by simpa [List.append_assoc] using heq))).elim
  · rw [runClosed_cons, simPTM_step_readAns] at heq
    exact (encodeLog_ne_prefix (cfg.channels ()).queryBuffer [false, true] (Or.inr rfl) qs rem
      (List.append_cancel_left (as := outPre) (by simpa [List.append_assoc] using heq))).elim
  · rw [runClosed_cons, simPTM_step_readAns, runClosed_cons, simPTM_step_emitAns] at heq
    let out3 := ((outPre ++ (cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) ++ [false]) ++
      [true] ++ [a]
    have hmono := (simPTM machine target).output_isPrefix_append [] rest3
      (simCfg cfg (some (.rewindAns next (OutView.ofList cfg.tapes.output) a sg))
        (cfg.channels ()).answerPos out3)
    simp only [List.nil_append, runClosed_nil, simCfg_output] at hmono
    rw [heq] at hmono
    obtain ⟨qs', rfl⟩ := peel_query_prefix ((List.prefix_append_right_inj outPre).mp (by
      simpa [out3, Cslib.Encoding.delimit, List.append_assoc] using hmono))
    by_cases hshort : rest3.length ≤ (cfg.channels ()).answerPos.natAbs
    · rw [(runClosed_rewindAns next _ a hsg rest3).1 hshort] at heq
      exact (encodeLog_ne_prefix [] [] (Or.inl (by simp)) qs' rem
        (List.append_cancel_left (as := out3) (by
          simpa [out3, Cslib.Encoding.delimit, encodeLog_cons, List.append_assoc] using heq))).elim
    · rw [(runClosed_rewindAns next _ a hsg rest3).2 (by omega)] at heq
      exact ⟨a, rest3.drop ((cfg.channels ()).answerPos.natAbs + 1), qs', rfl,
        Nat.lt_succ_of_le (Nat.le_succ_of_le (List.length_drop ▸ Nat.sub_le ..)),
        by simpa [simRunCfg, Config.receive, simCfg, out3, Cslib.Encoding.delimit, encodeLog_cons,
          List.append_assoc] using heq⟩

private theorem runClosed_run_sound {β : Type} (encB : β ↪ List Bool) (g : List Bool → Bool)
    (simCoins : List Bool) (cfg : Config k Bool State Unit input) (ans : Option Bool)
    (sg : SignType) (outPre : List Bool) (qs : List (List Bool × Bool)) (rem : List Bool)
    (hans : (cfg.channels ()).answer = ans.toList) (hsg : SignOK (cfg.channels ()).answerPos sg)
    (heq : ((simPTM machine target).runClosedConfigFromCoins simCoins
        (simRunCfg cfg ans sg outPre)).tapes.output = outPre ++ encodeLog qs rem)
    (hvalid : ∀ coins : List Bool,
      ∀ q ∈ (oracleQueryLogFrom machine g coins cfg).map Prod.fst, ∃ y : β, encB y = q)
    (hans_ok : ∀ q a, (q, a) ∈ qs → (∃ y : β, encB y = q) → a = g q) :
    ∃ coins : List Bool,
      let final := oracleFinalCfg machine g coins cfg
      final.tapes.state = none ∧ final.tapes.output = [target] := by
  induction hn : simCoins.length using Nat.strong_induction_on generalizing
      simCoins cfg ans sg outPre qs with
  | _ n ih =>
    have kill {suf : List Bool} (hsuf : suf.length ≤ 1)
        (h : outPre ++ ((cfg.channels ()).queryBuffer.flatMap fun b => [true, b]) ++ suf =
          outPre ++ encodeLog qs rem) : False :=
      encodeLog_ne_prefix _ suf (Or.inl hsuf) qs rem
        (List.append_cancel_left (as := outPre) (by simpa [List.append_assoc] using h))
    cases simCoins with
    | nil => exact (kill (suf := []) (by simp) (by simpa using heq)).elim
    | cons bit rest =>
      rcases hs : cfg.tapes.state with _ | st
      · rw [runClosed_cons, simPTM_step_run_none bit ans sg outPre hs] at heq
        by_cases hok : OutView.ofList cfg.tapes.output = .one target
        · exact ⟨[], hs, OutView.ofList_eq_one_iff.mp hok⟩
        · simp only [hok, ↓reduceIte,
            MultiTapePTM.tapes_runClosedConfigFromCoins_of_halted _ _ _ simCfg_state] at heq
          exact (kill (suf := []) (by simp) (by simpa using heq)).elim
      · rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols bit with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
        · have hstep := simPTM_step_run_local (target := target) bit st ans sg outPre action sym
            move hs hans ht
          have hval' : ∀ cs q,
              q ∈ (oracleQueryLogFrom machine g cs (cfg.step action sym move)).map Prod.fst →
              ∃ y : β, encB y = q := fun cs q hq =>
            hvalid (bit :: cs) q (by simpa [oracleQueryLogFrom, hs, ht] using hq)
          cases hsym : sym () with
          | none =>
            rw [hsym] at hstep
            rw [runClosed_cons, hstep] at heq
            obtain ⟨cs, hcs⟩ := ih rest.length (hn ▸ Nat.lt_succ_self _) rest
              (cfg.step action sym move) ans _ outPre qs hans (signOK_update _ sg (move ()) hsg)
              heq hval' hans_ok rfl
            exact ⟨bit :: cs, by simpa [oracleFinalCfg, hs, ht] using hcs⟩
          | some b =>
            rw [hsym] at hstep
            rw [runClosed_cons, hstep] at heq
            rcases rest with _ | ⟨b', rest2⟩
            · exact (kill (suf := [true]) (by simp) (by simpa using heq)).elim
            · rw [runClosed_cons, simPTM_step_emitBit] at heq
              obtain ⟨cs, hcs⟩ := ih rest2.length
                (hn ▸ Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) rest2
                (cfg.step action sym move) ans _ outPre qs hans (signOK_update _ sg (move ()) hsg)
                (by simpa [simRunCfg, Config.step, hsym, List.append_assoc] using heq)
                hval' hans_ok rfl
              exact ⟨bit :: cs, by simpa [oracleFinalCfg, hs, ht] using hcs⟩
        · rw [runClosed_cons, simPTM_step_run_query bit st next ans sg outPre hs hans ht] at heq
          obtain ⟨a, remCoins, qs', rfl, hlen, heq'⟩ := runClosed_readAns_sound next sg
            outPre rest rem qs hsg heq
          have ha_g : a = g (cfg.channels ()).queryBuffer :=
            hans_ok _ a (List.mem_cons_self ..)
              (hvalid [bit] (cfg.channels ()).queryBuffer (by simp [oracleQueryLogFrom, hs, ht]))
          obtain ⟨cs, hcs⟩ := ih remCoins.length (hn ▸ Nat.lt_succ_of_lt hlen) remCoins
            (cfg.receive () next [a]) (some a) 0 _ qs'
            (by simp [Config.receive]) (by simp [Config.receive, SignOK]) heq'
            (fun cs q hq => hvalid (bit :: cs) q (by
              simp only [oracleQueryLogFrom, hs, ht, ← ha_g, List.map_cons, List.mem_cons]
              exact Or.inr hq))
            (fun q' a' hm hv => hans_ok q' a' (List.mem_cons_of_mem _ hm) hv) rfl
          exact ⟨bit :: cs, by simpa [oracleFinalCfg, hs, ht, ← ha_g] using hcs⟩

end Steps

end PrivateSim

public section

/-- Completeness of `simPTM`: any halting `oracleFinalCfg` outputting `[target]` admits a closed
coin stream of length at most `4 * coins.length + 3` making `simPTM` emit
`encodeLog (oracleQueryLog machine g coins input) finalBuf`. -/
theorem simPTM_complete {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) (target : Bool)
    (coins : List Bool)
    (hhalt : (oracleFinalCfg machine g coins (machine.initialConfig input)).tapes.state = none)
    (hout : (oracleFinalCfg machine g coins (machine.initialConfig input)).tapes.output =
      [target]) :
    ∃ simCoins : List Bool, simCoins.length ≤ 4 * coins.length + 3 ∧
      (simPTM machine target).runClosedCoins simCoins input =
        encodeLog (oracleQueryLog machine g coins input)
          ((oracleFinalCfg machine g coins
            (machine.initialConfig input)).channels ()).queryBuffer := by
  obtain ⟨sc, hsc_len, hsc_out⟩ := runClosed_run_complete (machine := machine) (target := target)
    g coins (machine.initialConfig input) none 0 []
    (by simp [MultiTapeMachine.initialConfig]) (by simp [MultiTapeMachine.initialConfig, SignOK])
    hhalt hout
  simp only [MultiTapeMachine.initialConfig, Int.natAbs_zero, add_zero] at hsc_len
  exact ⟨false :: sc, Nat.succ_le_succ hsc_len, by
    simpa only [oracleQueryLog, MultiTapePTM.runClosedCoins, runClosed_cons,
      simPTM_step_init, List.nil_append] using hsc_out⟩

/-- Soundness of `simPTM`: if `simPTM` emits `encodeLog qs rem` on `simCoins` and every
query answer in `qs` agrees with `g` on valid `encB`-queries, then there exists a coin sequence
on which `oracleFinalCfg` halts and outputs `[target]`. -/
theorem simPTM_sound {k : ℕ} {State β : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (encB : β ↪ List Bool) (g : List Bool → Bool)
    (target : Bool) (simCoins : List Bool) (qs : List (List Bool × Bool)) (rem : List Bool)
    (heq : (simPTM machine target).runClosedCoins simCoins input = encodeLog qs rem)
    (hvalid : ∀ coins : List Bool,
      ∀ q ∈ (oracleQueryLog machine g coins input).map Prod.fst, ∃ y : β, encB y = q)
    (hans : ∀ q a, (q, a) ∈ qs → (∃ y : β, encB y = q) → a = g q) :
    ∃ coins : List Bool,
      let final := oracleFinalCfg machine g coins (machine.initialConfig input)
      final.tapes.state = none ∧ final.tapes.output = [target] := by
  cases simCoins with
  | nil =>
    exact (encodeLog_ne_prefix [] [] (Or.inl (by simp)) qs rem (by
      simpa only [List.flatMap_nil, List.nil_append, MultiTapePTM.runClosedCoins, runClosed_nil,
        MultiTapeMachine.initialConfig, Cfg.init] using heq)).elim
  | cons b rest =>
    rw [MultiTapePTM.runClosedCoins, runClosed_cons, simPTM_step_init] at heq
    exact runClosed_run_sound encB g rest (machine.initialConfig input) none 0 [] qs rem
      (by simp [MultiTapeMachine.initialConfig]) (by simp [MultiTapeMachine.initialConfig, SignOK])
      (by simpa using heq) hvalid hans

end

end Cslib.Complexity.NondeterministicSETH
