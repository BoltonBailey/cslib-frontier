/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkWalk
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Typed Forking Program and Exact `runWithAnswers` Correspondence for Word-Level LSAG

This module defines the typed oracle-replay program (`lsagReplayCore`, `lsagTypedForkStep`,
`lsagTypedVerifyList`, `lsagTypedForkCore`, `lsagTypedForkProg`) and its deterministic evaluator
(`lsagDetRun`, `lsagSeedDetRun`), proves query bounds (`isQueryBounded_lsagTypedForkProg`), and
establishes the exact `runWithAnswers` witness correspondence (`LSAGForkRunWitness`,
`lsagTypedForkProg_runWithAnswers`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagReplayCore`, `lsagTypedSeedCtx`,
  `lsagTypedForkStep`, `lsagTypedVerifyList`, `lsagTypedForkCore`, `lsagTypedForkProg`:
  typed forking-lemma program and helpers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagDetRun`, `lsagSeedDetRun`,
  `LSAGForkRunWitness`: deterministic replay evaluator and successful-run witness bundle.

## Main results

* `isQueryBounded_lsagReplayCore`, `queriesSatisfy_lsagReplayCore`,
  `isQueryBounded_lsagTypedForkProg`: query-count and query-shape bounds.
* `lsagReplayCore_runWithAnswers`, `lsagTypedVerifyList_runWithAnswers`,
  `lsagTypedForkCore_runWithAnswers`, `lsagTypedForkProg_runWithAnswers`: exact `runWithAnswers`
  correspondence between typed oracle execution and deterministic replay.
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encUnary ofBits)

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Typed forking program and exact replay correspondence -/

/-- Guarded saved-coin `OracleComp` adversary core matching `lsagSavedReplay`. -/
@[expose] def lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (ctx.secParam, pub)
  if fullIn.length ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD then
    M.machine.runCoins (fun op word => OracleComp.query (op, word))
      (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn
  else pure []

/-- `lsagSavedReplay` equals `OracleComp.interpret` over `lsagReplayCore`. -/
theorem lsagSavedReplay_eq_interpret_lift (M : LSAGReplayMachine)
    (ctx : WordLSAGForkContext F) (tape : List Bool) :
    F.lsagSavedReplay M.machine M.c M.dm M.pubC M.pubD (ctx, tape) =
      OracleComp.interpret (fun q => ProbOracleComp.query q) (F.lsagReplayCore M ctx tape) := by
  dsimp only [lsagSavedReplay, lsagReplayCore]
  split_ifs with hlen
  · rw [_root_.Turing.MultiTapePTM.interpret_runCoins]
    rfl
  · simp

/-- `lsagReplayCore` makes at most `M.stepBudget ctx.secParam` oracle calls. -/
theorem isQueryBounded_lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) :
    (F.lsagReplayCore M ctx tape).IsQueryBounded (M.stepBudget ctx.secParam) := by
  dsimp only [lsagReplayCore, LSAGReplayMachine.stepBudget]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · have hb : (M.machine.runCoins
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn).IsQueryBounded
        ((tape.take (M.c * (fullIn.length + 1) ^ M.dm)).length * 1) :=
      M.machine.isCostBounded_runCoins (spec := fun _ : Bool × List Bool => List Bool)
        (cost := fun _ => 1)
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        1 (fun op word => OracleComp.IsCostBounded.query (op, word))
        (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn
    have h1 := List.length_take_le (M.c * (fullIn.length + 1) ^ M.dm) tape
    have h2 := Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left
      (by omega : fullIn.length + 1 ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD + 1) M.dm)
    exact hb.mono (by omega)
  · exact OracleComp.IsCostBounded.pure [] _

/-- Every query emitted by `lsagReplayCore` has length bounded by `M.stepBudget ctx.secParam`. -/
theorem queriesSatisfy_lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) :
    (F.lsagReplayCore M ctx tape).QueriesSatisfy
      (fun req => req.2.length ≤ M.stepBudget ctx.secParam) := by
  dsimp only [lsagReplayCore, LSAGReplayMachine.stepBudget]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · unfold _root_.Turing.MultiTapePTM.runCoins _root_.Turing.MultiTapePTM.runFromCoins
    rw [OracleComp.queriesSatisfy_map_iff]
    have hq := _root_.Turing.MultiTapePTM.queriesSatisfy_runConfigFromCoins M.machine
      (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) (M.machine.initialConfig fullIn) 0
      (by simp [_root_.Turing.MultiTapeMachine.initialConfig])
    refine hq.mono fun req hreq => ?_
    have h1 := List.length_take_le (M.c * (fullIn.length + 1) ^ M.dm) tape
    have h2 := Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left
      (by omega : fullIn.length + 1 ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD + 1) M.dm)
    omega
  · exact OracleComp.QueriesSatisfy.pure []

/-- Build the `WordLSAGForkContext` corresponding to a typed seed `s`. -/
@[expose] def lsagTypedSeedCtx {m ringSize Q_adv : ℕ} (n maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) : WordLSAGForkContext F :=
  let hWord := F.encode s.desc (s.beta • F.generator s.desc)
  let pkList := List.ofFn fun i : Fin ringSize =>
    F.encode s.desc (s.sks i • F.generator s.desc)
  ⟨n, s.desc, m, hWord, pkList, s.beta.val, maxVerify, s.kStarGuess, s.qNextGuess⟩

/-- Single typed replay step using an explicit pre-sampled simulation bank `bank`. -/
@[expose] def lsagTypedForkStepWithBank
    (ctx : WordLSAGForkContext F) (bank : WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st =>
  if req.1 then
    match st.table.find? (fun e => e.point == req.2) with
    | some e => pure (e.ans, { st with used := st.used + 1 })
    | none => do
      let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) req.2
      let ans := List.ofFn ansBits
      return (ans, ⟨⟨req.2, ans, st.hashCount + 1⟩ :: st.table,
        st.signedPairs, st.signedHonestKeys, st.simIdx, st.hashCount + 1, st.used + 1⟩)
  else
    let r := decoderWordLSAGSignReq.decode req.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase r.ring r.signerIdx then
      let pk := r.ring.getD r.signerIdx []
      if ctx.pkList.contains pk then
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          r.ring r.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take r.ring.length⟩
        pure (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries st.table, (r.ring, r.msg) :: st.signedPairs,
            pk :: st.signedHonestKeys, st.simIdx + 1, st.hashCount, st.used + 1⟩)
      else pure ([], { st with used := st.used + 1 })
    else pure ([], { st with used := st.used + 1 })

/-- Single typed replay step indexing into `simBanks` at `st.used`. -/
@[expose] def lsagTypedForkStep
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st => F.lsagTypedForkStepWithBank ctx (simBanks.getD st.used ⟨[], []⟩) m req st

/-- Single typed ring-verification step issuing fresh external `Hash` queries on cache misses. -/
@[expose] def lsagTypedVerifyStep (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGVerifyAcc) (t : ℕ) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  match acc.tbl.find? (fun e => e.point == x) with
  | some e => pure { acc with curC := e.ans.take m }
  | none => do
    let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) x
    let ans := List.ofFn ansBits
    return ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩

/-- Verify one forgery in the typed external `Hash` oracle model, updating `LSAGVerifyRes`. -/
@[expose] def lsagTypedVerifyOne (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyRes :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then do
    let acc ← (List.range fg.ring.length).foldlM
      (F.lsagTypedVerifyStep d m hWord fg) ⟨fg.sig.c0, st.table, st.count⟩
    return ⟨st.ok && (acc.curC == fg.sig.c0), acc.tbl, acc.count⟩
  else
    return ⟨false, st.table, st.count⟩

/-- Verify a list of forgeries sequentially in the typed external `Hash` oracle model. -/
@[expose] def lsagTypedVerifyList (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyRes :=
  sigs.foldlM (F.lsagTypedVerifyOne d m hWord) ⟨true, tbl, count⟩

/-- Core typed forking pass returning verification status, argmax tags, and `WordLSAGForkOut`. -/
@[expose] def lsagTypedForkCore (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) LSAGTypedForkCoreOut := do
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  let run ← (OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
    (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩
  let sel := F.lsagSelectTarget isLink ctx run.1 run.2
  if sel.preOk && decide (0 < sel.target.ring.length) &&
      decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify) then
    let ver ← F.lsagTypedVerifyList ctx.desc m ctx.tagBase run.2.table run.2.hashCount
      sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let kStar := lsagArgmaxTag wc.1
    let maxTag := wc.1.getD kStar 0
    let nextIdx := (kStar + 1) % sel.target.ring.length
    let qNextTag := wc.1.getD nextIdx 0
    let out : WordLSAGForkOut :=
      ⟨maxTag, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
        sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩
    return ⟨ver.ok, kStar, maxTag, qNextTag, out⟩
  else
    return ⟨false, 0, 0, 0, ⟨0, [], [], [], []⟩⟩

/-- Typed forking program passed to `OracleComp.forkingAlgorithm`. -/
@[expose] def lsagTypedForkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) (Option ℕ × WordLSAGForkOut) := do
  let res ← F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s
  if res.ok && decide (res.kStar == s.kStarGuess) && decide (0 < res.maxTag) &&
      decide (0 < res.qNextTag) && decide (res.qNextTag - 1 == s.qNextGuess) then
    return (some (res.maxTag - 1), res.out)
  else
    return (none, ⟨0, [], [], [], []⟩)

private theorem isCostBounded_foldlM {ι : Type} {spec : OracleSpec ι} {α σ : Type}
    {cost : ι → ℕ} (w : α → ℕ) (f : σ → α → OracleComp spec σ)
    (hf : ∀ s a, OracleComp.IsCostBounded cost (f s a) (w a))
    (xs : List α) (init : σ) :
    OracleComp.IsCostBounded cost (xs.foldlM f init) (xs.map w).sum := by
  induction xs generalizing init with
  | nil => exact .pure init 0
  | cons a rest ih =>
    simpa only [List.foldlM_cons, List.map_cons, List.sum_cons] using
      (hf init a).bind (fun s => ih s)

/-- Each `lsagTypedForkStep` issues at most `1` external `Hash` query. -/
theorem isQueryBounded_lsagTypedForkStep
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) (st : WordLSAGForkState) :
    ((F.lsagTypedForkStep ctx simBanks m req).run st).IsQueryBounded 1 := by
  dsimp only [lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run]
  split_ifs
  · cases st.table.find? (fun e => e.point == req.2) with
    | some _ => exact .pure _ 1
    | none =>
      exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) req.2).bind
        fun _ => .pure _ 0
  · exact .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

private theorem isQueryBounded_lsagTypedVerifyStep (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ) :
    (F.lsagTypedVerifyStep d m hWord fg acc t).IsQueryBounded 1 := by
  dsimp only [lsagTypedVerifyStep]
  cases acc.tbl.find? _ with
  | some _ => exact .pure _ 1
  | none =>
    exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) _).bind
      fun _ => .pure _ 0

/-- `lsagTypedVerifyList` issues at most `lsagTotalVerifyLen sigs` external `Hash` queries. -/
theorem isQueryBounded_lsagTypedVerifyList (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    (F.lsagTypedVerifyList d m hWord tbl count sigs).IsQueryBounded (lsagTotalVerifyLen sigs) := by
  rw [lsagTotalVerifyLen_eq_sum]
  refine isCostBounded_foldlM (fun fg => fg.ring.length) _ (fun st fg => ?_) sigs _
  dsimp only [lsagTypedVerifyOne]
  split_ifs
  · have hsum : ((List.range fg.ring.length).map fun _ => 1).sum = fg.ring.length := by simp
    refine (hsum ▸ isCostBounded_foldlM (fun _ => 1) _
      (fun acc t => F.isQueryBounded_lsagTypedVerifyStep d m hWord fg acc t)
      (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩).bind fun acc => .pure _ 0
  · exact .pure _ fg.ring.length

/-- `lsagTypedForkProg` issues at most `Q_adv + maxVerify + 1` external `Hash` queries. -/
theorem isQueryBounded_lsagTypedForkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (hadv : M.stepBudget n ≤ Q_adv)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s).IsQueryBounded
      (Q_adv + maxVerify + 1) := by
  unfold lsagTypedForkProg lsagTypedForkCore
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  have hrep : ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
        (F.lsagReplayCore M ctx s.tape)).run
      ⟨[], [], [], 0, 0, 0⟩).IsQueryBounded Q_adv :=
    ((F.isQueryBounded_lsagReplayCore M ctx s.tape).mono hadv).run_interpret
      (fun q st => F.isQueryBounded_lsagTypedForkStep ctx (List.ofFn s.simBanks) m q st)
      ⟨[], [], [], 0, 0, 0⟩
  have hcore : (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s).IsQueryBounded
      (Q_adv + maxVerify) := by
    refine hrep.bind fun run => ?_
    dsimp only
    split_ifs with hguard
    · have hle : lsagTotalVerifyLen
          (F.lsagSelectTarget isLink ctx run.1 run.2).verifySigs ≤ maxVerify := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        exact hguard.2
      exact ((F.isQueryBounded_lsagTypedVerifyList _ m _ run.2.table run.2.hashCount _).mono
        hle).bind fun _ => .pure _ 0
    · exact .pure _ maxVerify
  refine hcore.bind fun res => ?_
  split_ifs <;> exact .pure _ 1

/-- Pure deterministic interpreter of an oracle program against `lsagForkStep`. -/
@[expose] def lsagDetRun (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) {α : Type} :
    OracleComp (fun _ : Bool × List Bool => List Bool) α → WordLSAGForkState →
      α × WordLSAGForkState
  | .pure a, st => (a, st)
  | .liftBind q cont, st =>
    let res := F.lsagForkStep ctx banks q st
    lsagDetRun ctx banks (cont res.1) res.2

/-- Deterministic replay state of `M` on typed seed `s` and answer tape `ans`. -/
@[expose] def lsagSeedDetRun (M : LSAGReplayMachine) {m ringSize Q_adv Q_fork : ℕ}
    (n maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m) :
    List Bool × WordLSAGForkState :=
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
    (F.lsagReplayCore M ctx s.tape) ⟨[], [], [], 0, 0, 0⟩

/-- Evaluating `lsagForkRun` on `ansVec` yields the deterministic point mass `lsagDetRun`. -/
theorem lsagForkRun_eq_pure_lsagDetRun (M : LSAGReplayMachine)
    (input : WordLSAGForkPassInput F) :
    F.lsagForkRun M.machine M.c M.dm M.pubC M.pubD input =
      pure (F.lsagDetRun input.ctx input.banks
        (F.lsagReplayCore M input.ctx input.coins) ⟨[], [], [], 0, 0, 0⟩) := by
  have hgen : ∀ {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
      (st : WordLSAGForkState),
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => pure (F.lsagForkStep input.ctx input.banks req st)))
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)).run st =
        pure (F.lsagDetRun input.ctx input.banks prog st) := by
    intro α prog
    induction prog using OracleComp.induction with
    | pure a => intro st; rfl
    | query_bind q cont ih =>
      intro st
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbOracleComp.query, StateT.run_bind]
      rw [OracleComp.sumHandler_inr]
      dsimp only [StateT.run, lsagDetRun]
      rw [pure_bind]
      exact ih (F.lsagForkStep input.ctx input.banks q st).1
        (F.lsagForkStep input.ctx input.banks q st).2
  unfold lsagForkRun
  rw [F.lsagSavedReplay_eq_interpret_lift M input.ctx input.coins]
  exact hgen _ _

private theorem lsagTableQuerySpec_headD_append {m Q_fork : ℕ}
    {ansVec : Fin Q_fork → BitString m} {queries : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ} (pt : List Bool)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl count)
    (hq : count < Q_fork) :
    ((List.ofFn ansVec).drop queries.length).headD (fun _ => false) =
      ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩ ∧
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
        some (List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩)) ∧
      LSAGTableQuerySpec (queries ++ [pt])
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
        (⟨pt, List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩), count + 1⟩ :: tbl)
        (count + 1) := by
  have hlen : queries.length = count := hspec.1.symm
  have hlt : queries.length < Q_fork := hlen ▸ hq
  have hhead : (((List.ofFn ansVec).drop queries.length).headD (fun _ => false)) =
      ansVec ⟨queries.length, hlt⟩ := by
    rw [List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_zero, List.getElem?_ofFn, dite_eq_left hlt]
    rfl
  have hans : (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
      some (List.ofFn (ansVec ⟨queries.length, hlt⟩)) := by
    simp only [List.getElem?_ofFn, hlen, dite_eq_left hq]
  exact ⟨hhead, hans,
    lsagTableQuerySpec_append_query (pt := pt) hspec (by simpa using Nat.succ_le_of_lt hq) hans⟩

private theorem lsagTypedForkStep_runWithAnswers
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (q : Bool × List Bool) (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let rw := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagForkStep ctx banks q st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.table rw.1.2.hashCount ∧
    rw.1.2.hashCount ≤ st.hashCount + 1 := by
  intro defaultAns answers banks rw
  rcases q with ⟨_ | _, word⟩
  · have hr1 : rw.1 = F.lsagForkStep ctx banks (false, word) st := by
      simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, Bool.false_eq_true,
        ↓reduceIte, lsagForkStep]
      split_ifs <;> rfl
    have hnil : rw.2 = [] := by
      simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨hr1, ?_, ?_⟩
    · rw [hnil, List.append_nil, hr1]
      simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
        F.lsagForkStep_tableSpec ctx banks (false, word) st hspec (fun h => by cases h)
    · rw [hr1]
      simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
  · simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      have hts := F.lsagForkStep_tableSpec ctx banks (true, word) st hspec
        (fun _ hnone => by simp [hlu] at hnone)
      simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagForkStep, hlu, ↓reduceIte,
        Option.isNone_some, Bool.and_false, Bool.false_eq_true] at hts ⊢
      exact ⟨trivial, hts, Nat.le_succ _⟩
    | none =>
      obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append word hspec hq
      dsimp only [rw, defaultAns, banks, answers]
      simp only [hlu, OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
        lsagForkStep, ↓reduceIte]
      rw [hhead, hans]
      exact ⟨rfl, hts, le_rfl⟩

/-- `OracleComp.runWithAnswers` of `lsagReplayCore` under `lsagTypedForkStep` matches `lsagDetRun`
and preserves `LSAGTableQuerySpec`. -/
theorem lsagReplayCore_runWithAnswers
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (rem : ℕ) (hrem : prog.IsQueryBounded rem)
    (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount + rem ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let res := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx simBanks m) prog).run st)
      ((List.ofFn ansVec).drop queries.length)
    let ((out, st'), rwQueries) := res
    (out, st') = F.lsagDetRun ctx banks prog st ∧
    LSAGTableQuerySpec (queries ++ rwQueries) answers st'.table st'.hashCount ∧
    st'.hashCount ≤ st.hashCount + rem := by
  induction hrem generalizing st queries with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.append_nil]
    exact ⟨rfl, hspec, by omega⟩
  | liftBind q cont n hcont ih =>
    intro defaultAns answers banks res
    obtain ⟨hstep1, hstepSpec, hstepHash⟩ :=
      F.lsagTypedForkStep_runWithAnswers ctx simBanks ansVec q st queries hspec (by omega)
    set rwStep := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    set restProg := (OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx simBanks m) (cont rwStep.1.1)).run rwStep.1.2
    set rwRest := OracleComp.runWithAnswers defaultAns restProg
      ((List.ofFn ansVec).drop (queries ++ rwStep.2).length)
    have hrwEq : res = (rwRest.1, rwStep.2 ++ rwRest.2) := by
      dsimp only [res, rwRest, restProg, rwStep]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    obtain ⟨hrest1, hrestSpec, hrestHash⟩ :=
      ih rwStep.1.1 rwStep.1.2 (queries ++ rwStep.2) hstepSpec (by omega)
    rw [hrwEq]
    refine ⟨?_, by rw [← List.append_assoc]; exact hrestSpec,
      by dsimp only [rwRest, restProg, defaultAns]; omega⟩
    change rwRest.1 = F.lsagDetRun ctx banks (cont (F.lsagForkStep ctx banks q st).1)
      (F.lsagForkStep ctx banks q st).2
    rw [← hstep1]
    exact hrest1

private theorem foldlM_runWithAnswers_spec {m Q_fork : ℕ} {α σ : Type}
    (ansVec : Fin Q_fork → BitString m)
    (stepM : σ → α → OracleComp (fun _ : List Bool => BitString m) σ)
    (stepDet : σ → α → σ)
    (tblOf : σ → List WordLSAGForkEntry) (cntOf : σ → ℕ) (weight : α → ℕ)
    (hstep : ∀ s a queries,
      LSAGTableQuerySpec queries (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
        (tblOf s) (cntOf s) →
      cntOf s + weight a ≤ Q_fork →
      let rw := OracleComp.runWithAnswers (fun _ : Fin m => false) (stepM s a)
        ((List.ofFn ansVec).drop queries.length)
      rw.1 = stepDet s a ∧
      LSAGTableQuerySpec (queries ++ rw.2)
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) (tblOf rw.1) (cntOf rw.1) ∧
      cntOf rw.1 ≤ cntOf s + weight a)
    (xs : List α) (s0 : σ) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
      (tblOf s0) (cntOf s0))
    (hq : cntOf s0 + (xs.map weight).sum ≤ Q_fork) :
    let rw := OracleComp.runWithAnswers (fun _ : Fin m => false) (xs.foldlM stepM s0)
      ((List.ofFn ansVec).drop queries.length)
    rw.1 = xs.foldl stepDet s0 ∧
    LSAGTableQuerySpec (queries ++ rw.2) (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
      (tblOf rw.1) (cntOf rw.1) ∧
    cntOf rw.1 ≤ cntOf s0 + (xs.map weight).sum := by
  induction xs generalizing s0 queries with
  | nil =>
    simp only [List.foldlM_nil, OracleComp.runWithAnswers_pure, List.foldl_nil, List.append_nil,
      List.map_nil, List.sum_nil]
    exact ⟨trivial, hspec, by omega⟩
  | cons a rest ih =>
    intro rw
    simp only [List.map_cons, List.sum_cons] at hq ⊢
    obtain ⟨h1, hspec1, hcnt1⟩ := hstep s0 a queries hspec (by omega)
    set r1 := OracleComp.runWithAnswers (fun _ : Fin m => false) (stepM s0 a)
      ((List.ofFn ansVec).drop queries.length)
    set r2 := OracleComp.runWithAnswers (fun _ : Fin m => false) (rest.foldlM stepM r1.1)
      ((List.ofFn ansVec).drop (queries ++ r1.2).length)
    have hrwEq : rw = (r2.1, r1.2 ++ r2.2) := by
      dsimp only [rw, r2, r1]
      rw [List.foldlM_cons, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    obtain ⟨h2, hspec2, hcnt2⟩ := ih r1.1 (queries ++ r1.2) hspec1 (by omega)
    rw [hrwEq]
    exact ⟨by rw [List.foldl_cons, ← h1]; exact h2, by rwa [← List.append_assoc],
      by dsimp only [r2] at hcnt2 ⊢; omega⟩

private theorem lsagTypedVerifyStep_runWithAnswers
    (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (acc : LSAGVerifyAcc) (t : ℕ) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) acc.tbl acc.count)
    (hq : acc.count < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyStep d m hWord fg acc t) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyStepDet d m hWord fg answers acc t ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.tbl rw.1.count ∧
    rw.1.count ≤ acc.count + 1 := by
  intro defaultAns answers rw
  dsimp only [rw, lsagTypedVerifyStep]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun e => e.point == pt) with
  | some e =>
    dsimp only [pt] at hlu
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyStepDet, hlu,
      Option.elim_some]
    exact ⟨trivial, hspec, by omega⟩
  | none =>
    obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append pt hspec hq
    dsimp only [pt] at hlu ⊢
    dsimp only [rw, defaultAns, answers]
    simp only [hlu, Option.elim_none, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, lsagVerifyStepDet]
    rw [hhead, hans]
    exact ⟨rfl, hts, le_rfl⟩

private theorem lsagTypedVerifyOne_runWithAnswers
    (d : F.Desc) (hWord : List Bool) {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.count)
    (hq : st.count + fg.ring.length ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyOne d m hWord st fg) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyOneDet d m hWord answers st fg ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.table rw.1.count ∧
    rw.1.count ≤ st.count + fg.ring.length := by
  intro defaultAns answers rw
  dsimp only [rw, lsagTypedVerifyOne, lsagVerifyOneDet]
  split_ifs
  · rw [OracleComp.runWithAnswers_bind]
    have hsum : ((List.range fg.ring.length).map fun _ => 1).sum = fg.ring.length := by simp
    obtain ⟨hf1, hfSpec, hfCnt⟩ := foldlM_runWithAnswers_spec ansVec
      (F.lsagTypedVerifyStep d m hWord fg) (F.lsagVerifyStepDet d m hWord fg answers)
      LSAGVerifyAcc.tbl LSAGVerifyAcc.count (fun _ => 1)
      (fun acc k q hs hle => F.lsagTypedVerifyStep_runWithAnswers d hWord fg ansVec acc k q hs
        (by omega))
      (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩ queries hspec (hsum.symm ▸ hq)
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyOneAcc]
    rw [hf1] at hfSpec hfCnt ⊢
    exact ⟨rfl, hfSpec, by simpa only [hsum] using hfCnt⟩
  · simp only [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨trivial, hspec, by omega⟩

/-- `OracleComp.runWithAnswers` of `lsagTypedVerifyList` matches `lsagVerifyListDet` and preserves
`LSAGTableQuerySpec`. -/
theorem lsagTypedVerifyList_runWithAnswers
    (d : F.Desc) (hWord : List Bool) {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (sigs : List WordLSAGForge) (st : LSAGVerifyRes) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.count)
    (hq : st.count + lsagTotalVerifyLen sigs ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) st) ((List.ofFn ansVec).drop queries.length)
    rw.1 = sigs.foldl (F.lsagVerifyOneDet d m hWord answers) st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.table rw.1.count ∧
    rw.1.count ≤ st.count + lsagTotalVerifyLen sigs := by
  rw [lsagTotalVerifyLen_eq_sum] at hq ⊢
  exact foldlM_runWithAnswers_spec ansVec (F.lsagTypedVerifyOne d m hWord)
    (F.lsagVerifyOneDet d m hWord _) LSAGVerifyRes.table LSAGVerifyRes.count
    (fun fg => fg.ring.length)
    (fun s fg q hs hle => F.lsagTypedVerifyOne_runWithAnswers d hWord ansVec s fg q hs hle)
    sigs st queries hspec hq

/-- Exact `runWithAnswers` characterization of `lsagTypedForkCore`. -/
theorem lsagTypedForkCore_runWithAnswers (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, answers⟩
      (F.lsagReplayCore M ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
    let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ansVec)
    LSAGTableQuerySpec rw.2 answers
      (if sel.preOk && decide (0 < sel.target.ring.length) &&
          decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify)
        then (F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
          detRun.2.table detRun.2.hashCount sel.verifySigs).table
        else detRun.2.table)
      rw.2.length ∧
    rw.2.length ≤ Q_fork ∧
    if sel.preOk && decide (0 < sel.target.ring.length) &&
        decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify) then
      let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
        detRun.2.table detRun.2.hashCount sel.verifySigs
      let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
      let kStar := lsagArgmaxTag wc.1
      let maxTag := wc.1.getD kStar 0
      let nextIdx := (kStar + 1) % sel.target.ring.length
      let qNextTag := wc.1.getD nextIdx 0
      rw.1 = ⟨ver.ok, kStar, maxTag, qNextTag,
        ⟨maxTag, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
          sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩⟩ ∧
      ver.count = rw.2.length
    else rw.1 = ⟨false, 0, 0, 0, ⟨0, [], [], [], []⟩⟩ := by
  intro defaultAns ctx answers detRun sel rw
  have hspec0 : LSAGTableQuerySpec [] answers [] 0 :=
    ⟨rfl, Nat.zero_le _, fun _ he _ => by cases he⟩
  have hrun := F.lsagReplayCore_runWithAnswers ctx (List.ofFn s.simBanks)
    ansVec (F.lsagReplayCore M ctx s.tape) Q_adv hadv
    ⟨[], [], [], 0, 0, 0⟩ [] hspec0 (by simpa using le_trans (Nat.le_add_right _ _) hq)
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hrun
  dsimp only [rw, lsagTypedForkCore]
  rw [OracleComp.runWithAnswers_bind]
  generalize OracleComp.runWithAnswers defaultAns
    ((OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
      (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩)
    (List.ofFn ansVec) = rwRun at hrun ⊢
  rcases rwRun with ⟨⟨out, st'⟩, rwQ⟩
  obtain ⟨hrun1, hrunSpec, hrunCnt⟩ := hrun
  have hst : st' = detRun.2 := congrArg Prod.snd hrun1
  have hrwRunSpec : LSAGTableQuerySpec rwQ answers detRun.2.table detRun.2.hashCount := by
    rwa [← hst]
  have hcntRun : detRun.2.hashCount ≤ Q_adv := by
    rw [← hst]
    simpa only [Nat.zero_add] using hrunCnt
  rw [congrArg Prod.fst hrun1, hst]
  dsimp only
  split_ifs with hguard
  · have hmv : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.2
    obtain ⟨hver1, hverSpec, hverCnt⟩ := F.lsagTypedVerifyList_runWithAnswers
      ctx.desc ctx.tagBase ansVec sel.verifySigs ⟨true, detRun.2.table, detRun.2.hashCount⟩
      rwQ hrwRunSpec (by dsimp only; omega)
    dsimp only [lsagTypedVerifyList]
    rw [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure, List.append_nil, hver1]
    rw [hver1] at hverSpec hverCnt
    refine ⟨?_, ?_, rfl, hverSpec.1⟩
    · simpa only [lsagVerifyListDet, defaultAns, answers, sel, ctx, ← List.length_append,
        hverSpec.1] using hverSpec
    · rw [← hverSpec.1]
      dsimp only at hverCnt
      omega
  · rw [OracleComp.runWithAnswers_pure, List.append_nil, ← hrwRunSpec.1]
    exact ⟨hrwRunSpec, by omega, rfl⟩

/-- Acceptance characterization of `lsagSelectTarget` in linkability mode (`isLink = true`). -/
theorem lsagSelectTarget_link_spec
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget true ctx rawOut st).preOk = true) :
    let out := decoderWordLSAGLinkOut.decode rawOut
    let usedPks := out.sigs.flatMap WordLSAGForge.ring
    let knownKI :=
      ((out.corruptKeys.filter fun p => usedPks.contains p.1).map fun p =>
        F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      ((st.signedHonestKeys.filter usedPks.contains).map fun pk =>
        F.smul (ctx.desc, ctx.beta, pk))
    ∃ tfg ∈ out.sigs,
      out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = some tfg ∧
      (F.lsagSelectTarget true ctx rawOut st).verifySigs = out.sigs ∧
      (F.lsagSelectTarget true ctx rawOut st).target = tfg ∧
      knownKI.contains tfg.sig.keyImage = false ∧
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys = true ∧
      ∀ fg ∈ out.sigs, ∀ pk ∈ fg.ring,
        pk ∈ ctx.pkList ∨ ∃ skWord, (pk, skWord) ∈ out.corruptKeys := by
  dsimp only [lsagSelectTarget] at hsel ⊢
  simp only [↓reduceIte] at hsel
  set out := decoderWordLSAGLinkOut.decode rawOut
  set usedPks := out.sigs.flatMap WordLSAGForge.ring
  set knownKI :=
    ((out.corruptKeys.filter fun p => usedPks.contains p.1).map fun p =>
      F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
    ((st.signedHonestKeys.filter usedPks.contains).map fun pk =>
      F.smul (ctx.desc, ctx.beta, pk))
  have hselAnd : (rawOut == encWordLSAGLinkOut out &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || (out.corruptKeys.map Prod.fst).contains pk) &&
      (out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage)).elim false (fun _ => true)) =
      true := hsel
  simp only [Bool.and_eq_true] at hselAnd
  obtain ⟨⟨⟨_, hvalid⟩, hallRings⟩, hoptSome⟩ := hselAnd
  cases hopt : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
  | none => simp only [hopt, Option.elim_none, Bool.false_eq_true] at hoptSome
  | some tfg =>
    refine ⟨tfg, List.mem_of_find?_eq_some hopt, rfl, rfl, rfl, ?_, hvalid, ?_⟩
    · simpa [Bool.not_eq_true'] using List.find?_some hopt
    · intro fg hfg pk hpk
      have hall := List.all_eq_true.mp (List.all_eq_true.mp hallRings fg hfg) pk hpk
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at hall
      rcases hall with h1 | ⟨⟨p, sk⟩, hmem, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨sk, hmem⟩

/-- Whenever `sel.preOk = true`, the selected target forgery belongs to `sel.verifySigs`. -/
theorem lsagSelectTarget_mem (isLink : Bool) (ctx : WordLSAGForkContext F) (rawOut : List Bool)
    (st : WordLSAGForkState) (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true) :
    (F.lsagSelectTarget isLink ctx rawOut st).target ∈
      (F.lsagSelectTarget isLink ctx rawOut st).verifySigs := by
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_singleton_self _
  · obtain ⟨tfg, hmem, _, hvs, htg, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    rw [hvs, htg]
    exact hmem

/-- Deterministic replay makes at most `Q_adv` fresh external `Hash` queries. -/
theorem lsag_fork_detRun_hashCnt_le (M : LSAGReplayMachine)
    {m ringSize Q_adv Q_fork : ℕ} (n maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hle : Q_adv ≤ Q_fork) :
    (F.lsagSeedDetRun M n maxVerify s ans).2.hashCount ≤ Q_adv := by
  obtain ⟨hrun1, _, hrunCnt⟩ := F.lsagReplayCore_runWithAnswers (F.lsagTypedSeedCtx n maxVerify s)
    (List.ofFn s.simBanks) ans _ Q_adv hadv ⟨[], [], [], 0, 0, 0⟩ []
    ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩ (by simpa using hle)
  simp only [List.length_nil, List.drop_zero] at hrun1 hrunCnt
  have hst := congrArg Prod.snd hrun1
  dsimp only [lsagSeedDetRun]
  rw [← hst]
  simpa using hrunCnt

/-- Named witness bundle characterizing a successful `some j` output of `lsagTypedForkProg`. -/
structure LSAGForkRunWitness (ctx : WordLSAGForkContext F)
    (answers : List (List Bool)) (sel : LSAGTargetSelection) (ver : LSAGVerifyRes)
    (wc : List ℕ × List (List Bool)) (Q_fork j : ℕ)
    (rwOut : WordLSAGForkOut) (rwQueries : List (List Bool)) : Prop where
  /-- Fork index `j` lies within the emitted query log. -/
  j_lt : j < rwQueries.length
  /-- Total emitted queries stay within the fork budget `Q_fork`. -/
  len_le : rwQueries.length ≤ Q_fork
  /-- Target selection pre-check succeeded. -/
  preOk : sel.preOk = true
  /-- Selected target ring is nonempty. -/
  ring_pos : 0 < sel.target.ring.length
  /-- Total verification steps fit in `ctx.maxVerify`. -/
  totalVerify_le : lsagTotalVerifyLen sel.verifySigs ≤ ctx.maxVerify
  /-- Deterministic verification succeeded. -/
  ver_ok : ver.ok = true
  /-- Maximum-tag index matches `ctx.kStarGuess`. -/
  kStar_eq : lsagArgmaxTag wc.1 = ctx.kStarGuess
  /-- Maximum tag equals `j + 1`. -/
  maxTag_eq : wc.1.getD (lsagArgmaxTag wc.1) 0 = j + 1
  /-- Successor challenge tag at `(k* + 1) % L` is positive. -/
  qNext_pos : 0 < wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0
  /-- Zero-based successor query index matches `ctx.qNextGuess`. -/
  qNext_eq : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 - 1 = ctx.qNextGuess
  /-- Successor challenge tag does not exceed `j + 1`. -/
  qNext_le : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 ≤ j + 1
  /-- Verification table matches the query/answer log. -/
  tableSpec : LSAGTableQuerySpec rwQueries answers ver.table ver.count
  /-- Verification hash count matches the query log length. -/
  ver_count_eq : ver.count = rwQueries.length
  /-- Fork output equals the witness tuple extracted at `nextIdx`. -/
  out_eq :
    let nextIdx := (lsagArgmaxTag wc.1 + 1) % sel.target.ring.length
    rwOut = ⟨j + 1, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
      sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩

/-- Exact `runWithAnswers` witness characterization of `lsagTypedForkProg`. -/
theorem lsagTypedForkProg_runWithAnswers (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagSeedDetRun M n maxVerify s ansVec
    let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
      detRun.2.table detRun.2.hashCount sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let ((idxOpt, forkOut), rwQueries) := OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ansVec)
    (∀ j, idxOpt = some j →
      F.LSAGForkRunWitness ctx answers sel ver wc Q_fork j forkOut rwQueries) ∧
    (idxOpt = none → forkOut = ⟨0, [], [], [], []⟩) := by
  intro ctx answers detRun sel ver wc
  obtain ⟨hspec, hlenLe, hbody⟩ := F.lsagTypedForkCore_runWithAnswers isLink M
    n m ringSize Q_adv maxVerify Q_fork s ansVec hadv hq
  dsimp only [lsagTypedForkProg]
  rw [OracleComp.runWithAnswers_bind]
  generalize OracleComp.runWithAnswers (fun _ : Fin m => false)
    (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ansVec) = coreRw
    at hspec hlenLe hbody ⊢
  split_ifs at hbody with hguard
  · rcases hbody with ⟨hrwCore1, hverCnt⟩
    have hcntRun : detRun.2.hashCount ≤ Q_adv :=
      F.lsag_fork_detRun_hashCnt_le M n maxVerify s ansVec hadv (by omega)
    rw [hrwCore1]
    simp only [hguard, ↓reduceIte] at hspec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hselPre, hringPos⟩, hmv⟩ := hguard
    have hmv' : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := hmv
    split_ifs with hcond
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      dsimp only at hcond ⊢
      obtain ⟨⟨⟨⟨hverOk, hkStar⟩, hmaxPos⟩, hqnPos⟩, hqnEq⟩ := hcond
      refine ⟨fun j hj => ?_, fun hnone => by cases hnone⟩
      have hjEq : j = wc.1.getD (lsagArgmaxTag wc.1) 0 - 1 := (Option.some.inj hj).symm
      obtain ⟨_, hwcLen, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase answers
        sel.verifySigs detRun.2.table detRun.2.hashCount
        (by simp only [answers, List.length_ofFn]; omega)
        hverOk (F.lsagSelectTarget_mem isLink ctx detRun.1 detRun.2 hselPre)
      have hklt : lsagArgmaxTag wc.1 < wc.1.length :=
        lsagArgmaxTag_lt (by rw [hwcLen]; exact hringPos)
      obtain ⟨eMax, heMaxF, heMaxTag, _⟩ := hwalk (lsagArgmaxTag wc.1) (hwcLen ▸ hklt)
      have hverCnt' : ver.count = coreRw.2.length := hverCnt
      have hmaxLe : wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ ver.count := by
        rw [hverCnt', heMaxTag]
        exact (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) (heMaxTag ▸ hmaxPos)).2.1
      have hqnLe : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 ≤
          wc.1.getD (lsagArgmaxTag wc.1) 0 :=
        lsagArgmaxTag_getD_ge _ (by rw [hwcLen]; exact Nat.mod_lt _ hringPos)
      rw [← hverCnt] at hspec
      have hmaxPos' : 0 < wc.1.getD (lsagArgmaxTag wc.1) 0 := hmaxPos
      refine ⟨by omega, hlenLe, hselPre, hringPos, hmv', hverOk, hkStar,
        by omega, hqnPos, hqnEq, by omega, hspec, hverCnt', ?_⟩
      simp only [WordLSAGForkOut.mk.injEq]
      exact ⟨by rw [hjEq]; exact (Nat.sub_add_cancel hmaxPos').symm, rfl, rfl, rfl, rfl⟩
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      exact ⟨(fun _ hj => by cases hj), fun _ => rfl⟩
  · rw [hbody]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨(fun _ hj => by cases hj), fun _ => rfl⟩

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
