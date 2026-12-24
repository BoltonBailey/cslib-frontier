/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Protocol
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# End-to-End Honest Completeness for `voleACTProtocol`

This module defines `VOLEACTConfig.AdmitsHonestRun` and `honestIssueSpendEnv` for the VOLE-ACT
protocol `voleACTProtocol` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean`, and proves
`eval_exec_voleACT_honestIssueSpend`: running `honestIssueSpendEnv` against `voleACTProtocol cfg n`
with `C = ∅` and the dummy adversary outputs `true` with probability `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig.AdmitsHonestRun`: honest-word length
  admissibility for issuance statements/witnesses, spend statements/witnesses, `fanon` spend
  requests (with the empty proof `[]` delivered by `honestIssueSpendEnv`), and certified replies.
* `Cslib.Crypto.Protocols.UC.VOLEACT.honestIssueSpendEnv`: canonical 22-step honest
  issue-then-spend UC environment driving every party, network, `fanon`, and `fnizk` step of
  `voleACTProtocol cfg n` with `C = ∅`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.eval_exec_voleACT_honestIssueSpend`: end-to-end 22-step
  honest issue-then-spend completeness on `exec (voleACTProtocol cfg n)` (`PMF.pure true`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability

/-! ### Length admissibility and canonical 22-step honest environment -/

/-- Length admissibility of `VOLEACTConfig` for an honest issue-then-spend run at security
parameter `κ` with context `ctx`, issuance `amt`, spend `debit`, and refund `ref`: every honestly
generated statement, witness, anonymous spend payload (with the empty proof `[]` delivered by
`honestIssueSpendEnv`), and certified spend reply fits within the configured `fnizk` and `fanon`
length bounds. -/
structure VOLEACTConfig.AdmitsHonestRun (cfg : VOLEACTConfig) (κ : ℕ) (ctx : List Bool)
    (amt debit ref : ℕ) : Prop where
  /-- Application context fits within `ctxBound κ`. -/
  ctx_le : ctx.length ≤ cfg.ctxBound κ
  /-- Issued credit is positive (`(V4)`). -/
  amt_pos : 1 ≤ amt
  /-- Issued credit is strictly below `maxCredit κ`. -/
  amt_lt : amt < cfg.maxCredit κ
  /-- Spend debit does not exceed issued balance. -/
  debit_le : debit ≤ amt
  /-- Granted refund is strictly below `maxCredit κ`. -/
  ref_lt : ref < cfg.maxCredit κ
  /-- Honest issuance statement and witness fit within `stmtBound κ` and `witBound κ`. -/
  issue_bounds : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
    ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
      let c := actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r
      (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩)).length ≤ cfg.stmtBound κ ∧
        (encProofWitness (.issue ⟨nf, r⟩)).length ≤ cfg.witBound κ
  /-- Honest spend statement, witness, `fanon` request, and reply fit within configured bounds. -/
  spend_bounds : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
    ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support →
    ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
    ∀ σ ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
        (actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r) 0))).support,
    ∀ nf' ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r' ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
      let c' := actCom cfg.toVOLEACTRelConfig κ ck nf' ctx (amt - debit) r'
      (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)).length ≤ cfg.stmtBound κ ∧
        (encProofWitness (.spend ⟨amt, r, 0, σ, nf', amt - debit, r'⟩)).length ≤ cfg.witBound κ ∧
        (encSpendReqWire ⟨ctx, nf, debit, c', []⟩).length ≤ cfg.anonReqBound κ ∧
        ∀ σ' ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag c' ref))).support,
          (encSpendRepWire (some (ref, σ'))).length ≤ cfg.anonRepBound κ

/-- Execution oracle specification for `voleACTProtocol cfg n` with the dummy adversary. -/
private abbrev VOLEACTExecSpec (n : ℕ) :=
  execSpec (n + 1) ACTInput (ACTOutput n)
    (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (RoutedNetR (ACTOutput n) (ACTFullNetR n))

/-- Phase 1 (steps 1–10) of `honestIssueSpendEnv`. -/
private def honestIssuePhase (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    ProbOracleComp (VOLEACTExecSpec n) Bool := do
  let rId ← queryParty client (.issueReq ctx amt)
  let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 0 []))))
  let _ ← queryAdv (.inr (.inl (.clientSendIssue 0)))
  let _ ← queryAdv (.inr (.inl (.deliverIssueReq 0)))
  let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 0 none))))
  let _ ← queryAdv (.inr (.inl (.issuerFinishVerifyIssue 0)))
  let pIss ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
  let _ ← queryParty (0 : Fin (n + 1)) (.issueDecide 0 true)
  let _ ← queryAdv (.inr (.inl (.deliverIssueReply 0 0 none)))
  let outIss ← queryParty client (.pollIssue 0)
  return (rId == some (.issueId 0)) &&
    (pIss == some (.pendingIssue 0 client ctx amt)) &&
    (outIss == some (.issueResult (some 0)))

/-- Phase 2 (steps 11–22) of `honestIssueSpendEnv`. -/
private def honestSpendPhase (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool)
    (debit ref : ℕ) : ProbOracleComp (VOLEACTExecSpec n) Bool := do
  let sId ← queryParty client (.spendReq 0 ctx debit)
  let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 1 []))))
  let _ ← queryAdv (.inr (.inl (.clientSendSpend 0)))
  let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReq 0)))))
  let _ ← queryAdv (.inr (.inl .issuerPollSpend))
  let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 1 none))))
  let _ ← queryAdv (.inr (.inl (.issuerFinishVerifySpend 0)))
  let pSp ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
  let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund 0 (some ref))
  let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
  let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
  let outSp ← queryParty client (.pollSpend 0)
  return (sId == some (.spendId 0)) &&
    (pSp == some (.pendingSpend 0 ctx debit)) &&
    (outSp == some (.spendResult (some ⟨1, ref⟩)))

/-- Canonical 22-step honest issue-then-spend UC environment driving every party, network, `fanon`,
and `fnizk` step of `voleACTProtocol cfg n` with `C = ∅`. -/
def honestIssueSpendEnv (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool)
    (amt debit ref : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)) := fun _ _ => do
  let okIss ← honestIssuePhase n client ctx amt
  let okSp ← honestSpendPhase n client ctx debit ref
  return okIss && okSp

/-! ### Closed evaluation of `voleACTProtocol` activations -/

private noncomputable def fnizkPartyOracle (cfg : VOLEACTConfig) (n : ℕ)
    (q : Fin (n + 1) × NIZKInput) (stN : NIZKState n) :
    PMF (Option NIZKOutput × NIZKState n) :=
  PMF.pure (fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
    cfg.proofBound q.1 q.2 stN)

private theorem acceptsProof_nil_of_verifyTable_nil {n : ℕ} (proofBound : ℕ → ℕ)
    (s : NIZKState n) (htbl : s.verifyTable = []) (stmt : List Bool) :
    s.acceptsProof proofBound stmt [] = true := by
  simp only [NIZKState.acceptsProof, htbl, NIZKState.lookupVerify, List.length_nil, Nat.zero_le,
    decide_true]
  rfl

private noncomputable def voleACTExecOracle (cfg : VOLEACTConfig) (n κ : ℕ)
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (st : VOLEACTState n × NIZKState n) :
    PMF (VOLEACTExecSpec n q × (VOLEACTState n × NIZKState n)) :=
  Machine.closeEval (((corruptRouter ∅ (voleACTProtocol cfg n κ ∅)).handle q).run st)

private theorem voleACTExecOracle_party (cfg : VOLEACTConfig) (n κ : ℕ) (i : Fin (n + 1))
    (x : ACTInput) (stP : VOLEACTState n) (stN : NIZKState n) (hsec : stP.secParam = κ) :
    voleACTExecOracle cfg n κ (.inl (i, x)) (stP, stN) =
      (ProbOracleComp.runWith (fnizkPartyOracle cfg n) ((voleACTOnInput cfg i x).run stP) stN).map
        fun ((reply, stP'), stN') => (reply, (stP', stN')) := by
  refine (closeEval_corruptHybrid_inl ∅ (Finset.notMem_empty i) x).trans ?_
  uc_norm [voleACTHybrid, corruptRouter, fnizk, IdealFunctionality.toProtocol, StateT.run,
    Finset.notMem_empty, ↓reduceIte, hsec, fnizkPartyOracle]

private theorem voleACTExecOracle_net (cfg : VOLEACTConfig) (n κ : ℕ) (q : ACTNetQ n)
    (stP : VOLEACTState n) (stN : NIZKState n) (hsec : stP.secParam = κ) :
    voleACTExecOracle cfg n κ (.inr (.inr (.inl q))) (stP, stN) =
      (ProbOracleComp.runWith (fnizkPartyOracle cfg n) ((voleACTOnNet cfg q).run stP) stN).map
        fun ((reply, stP'), stN') => (.inr (.inl reply), (stP', stN')) := by
  refine (closeEval_corruptHybrid_inr_inr_inl ∅ q).trans ?_
  uc_norm [voleACTHybrid, corruptRouter, fnizk, IdealFunctionality.toProtocol, StateT.run,
    Finset.notMem_empty, ↓reduceIte, hsec, fnizkPartyOracle]

private theorem voleACTExecOracle_fnizk (cfg : VOLEACTConfig) (n κ : ℕ) (bq : NIZKBackQ)
    (stP : VOLEACTState n) (stN : NIZKState n) :
    voleACTExecOracle cfg n κ (.inr (.inr (.inr (.inr bq)))) (stP, stN) =
      let res := fnizkOnBackdoor (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound
        cfg.proofBound bq stN
      PMF.pure (.inr (.inr (.inr res.1)), (stP, res.2)) := by
  refine (closeEval_corruptHybrid_inr_inr_inr ∅ (Sum.inr bq)).trans ?_
  uc_norm [corruptRouter, routeNet, fnizk, IdealFunctionality.toProtocol]
  uc_norm [StateT.run]

private theorem runWith_fnizk_query_bind {α : Type} (cfg : VOLEACTConfig) (n : ℕ)
    (q : Fin (n + 1) × NIZKInput)
    (k : Option NIZKOutput → ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α)
    (stN : NIZKState n) :
    ProbOracleComp.runWith (fnizkPartyOracle cfg n)
        (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q >>= k) stN =
      let p := fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
        cfg.proofBound q.1 q.2 stN
      ProbOracleComp.runWith (fnizkPartyOracle cfg n) (k p.1) p.2 := by
  uc_norm [runWith_norm, fnizkPartyOracle]

private theorem runWith_bind_queryParty {α : Type} {cfg : VOLEACTConfig} {n κ : ℕ}
    {i : Fin (n + 1)} {x : ACTInput}
    {k : Option (ACTOutput n) → ProbOracleComp (VOLEACTExecSpec n) α}
    {stP : VOLEACTState n} {stN : NIZKState n} (hsec : stP.secParam = κ) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryParty i x >>= k) (stP, stN) =
      (ProbOracleComp.runWith (fnizkPartyOracle cfg n) ((voleACTOnInput cfg i x).run stP) stN).bind
        fun ((r, stP'), stN') =>
          ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k r) (stP', stN') := by
  uc_norm [queryParty, runWith_norm, voleACTExecOracle_party cfg n κ i x stP stN hsec]

private theorem runWith_bind_net {α : Type} {cfg : VOLEACTConfig} {n κ : ℕ} {q : ACTNetQ n}
    {k : RoutedNetR (ACTOutput n) (ACTFullNetR n) → ProbOracleComp (VOLEACTExecSpec n) α}
    {stP : VOLEACTState n} {stN : NIZKState n} (hsec : stP.secParam = κ) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryAdv (.inr (.inl q)) >>= k)
        (stP, stN) =
      (ProbOracleComp.runWith (fnizkPartyOracle cfg n) ((voleACTOnNet cfg q).run stP) stN).bind
        fun ((r, stP'), stN') =>
          ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k (.inr (.inl r))) (stP', stN') := by
  uc_norm [queryAdv, runWith_norm, voleACTExecOracle_net cfg n κ q stP stN hsec]

private theorem runWith_bind_fnizk {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ) (bq : NIZKBackQ)
    (k : RoutedNetR (ACTOutput n) (ACTFullNetR n) → ProbOracleComp (VOLEACTExecSpec n) α)
    (stP : VOLEACTState n) (stN : NIZKState n) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryAdv (.inr (.inr (.inr bq))) >>= k)
        (stP, stN) =
      let res := fnizkOnBackdoor (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound cfg.proofBound
        bq stN
      ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k (.inr (.inr (.inr res.1))))
        (stP, res.2) := by
  uc_norm [queryAdv, runWith_norm, voleACTExecOracle_fnizk]

/-! ### Shared run context and two-phase symbolic execution -/

private structure HonestSetup where
  cfg : VOLEACTConfig
  n : ℕ
  κ : ℕ
  client : Fin (n + 1)
  hclient : client ≠ 0
  ctx : List Bool
  amt : ℕ
  debit : ℕ
  ref : ℕ
  hadm : cfg.AdmitsHonestRun κ ctx amt debit ref
  ck : List Bool
  pk : List Bool
  sk : List Bool
  hck : ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support
  hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support

private def HonestSetup.st₀ (h : HonestSetup) : VOLEACTState h.n :=
  { secParam := h.κ, corrupt := ∅, ck := h.ck, issuerPK := some h.pk, issuerSK := some h.sk,
    anon := { secParam := h.κ } }

private def HonestSetup.issueNIZK (h : HonestSetup) (nf r : List Bool) : NIZKState h.n :=
  let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
  let stmtW := encActNIZKStmt (h.ck, .issue ⟨h.ctx, c, h.amt⟩)
  { secParam := h.κ
    proveEntries := [{ owner := h.client, phase := .delivered [] }]
    verifyEntries := [{ owner := 0, phase := .settled true }]
    accepted := [([], stmtW)] }

private def HonestSetup.postIssueState (h : HonestSetup) (nf r σ : List Bool) :
    VOLEACTState h.n :=
  let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
  let note₀ : VOLEACTNote :=
    { id := 0, nf, ctx := h.ctx, credit := h.amt, refund := 0, opening := r, com := c, sig := σ }
  { h.st₀ with
    clientIssues := [{ client := h.client, phase := .finalized (some 0) }]
    issuerIssues :=
      [{ clientReqId := some 0, client := h.client, ctx := h.ctx, amt := h.amt, com := c,
         phase := .decided (some σ) }]
    wallets := Function.update (fun _ => []) h.client [note₀] }

private def HonestSetup.spendNIZK (h : HonestSetup) (nf r nf' r' : List Bool) : NIZKState h.n :=
  let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
  let c' := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'
  let stmtIss := encActNIZKStmt (h.ck, .issue ⟨h.ctx, c, h.amt⟩)
  let stmtSp := encActNIZKStmt (h.ck, .spend ⟨h.pk, h.ctx, nf, h.debit, c'⟩)
  { secParam := h.κ
    proveEntries :=
      [{ owner := h.client, phase := .delivered [] },
       { owner := h.client, phase := .delivered [] }]
    verifyEntries :=
      [{ owner := 0, phase := .settled true }, { owner := 0, phase := .settled true }]
    accepted := [([], stmtSp), ([], stmtIss)] }

private def HonestSetup.preRefundState (h : HonestSetup) (nf r σ nf' r' : List Bool) :
    VOLEACTState h.n :=
  let c' := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'
  let reqW := encSpendReqWire ⟨h.ctx, nf, h.debit, c', []⟩
  { h.postIssueState nf r σ with
    anon :=
      { secParam := h.κ
        entries := [{ client := h.client, req := reqW, reqDelivered := true }] }
    clientSpends :=
      [{ client := h.client,
         phase := .awaitReply 0 0 h.ctx h.debit nf' (h.amt - h.debit) r' c' }]
    issuerSpends := [.pending ⟨0, h.ctx, nf, h.debit, c'⟩]
    seenAnonHandles := [0] }

private theorem runWith_honestIssue_mid {α : Type} (h : HonestSetup) (nf r : List Bool)
    (hstmt : (encActNIZKStmt (h.ck,
      .issue ⟨h.ctx, actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r, h.amt⟩)).length ≤
        h.cfg.stmtBound h.κ)
    (k : Option (ACTOutput h.n) → ProbOracleComp (VOLEACTExecSpec h.n) α) :
    let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
    let stmtW := encActNIZKStmt (h.ck, .issue ⟨h.ctx, c, h.amt⟩)
    let stP₁ : VOLEACTState h.n :=
      { h.st₀ with
        secParam := h.κ
        ck := h.ck
        clientIssues := [{ client := h.client, phase := .awaitProof 0 h.ctx h.amt nf r c }] }
    let stN₁ : NIZKState h.n :=
      { secParam := h.κ, proveEntries := [{ owner := h.client, phase := .pending stmtW }] }
    ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ) (do
        let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 0 []))))
        let _ ← queryAdv (.inr (.inl (.clientSendIssue 0)))
        let _ ← queryAdv (.inr (.inl (.deliverIssueReq 0)))
        let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 0 none))))
        let _ ← queryAdv (.inr (.inl (.issuerFinishVerifyIssue 0)))
        let pIss ← queryParty (0 : Fin (h.n + 1)) .pollPendingIssue
        let _ ← queryParty (0 : Fin (h.n + 1)) (.issueDecide 0 true)
        k pIss) (stP₁, stN₁) =
      (h.cfg.sig.sign h.sk (Conservation.wordTag c 0)).eval.bind fun σ =>
        ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ)
          (k (some (.pendingIssue 0 h.client h.ctx h.amt)))
          ({ h.st₀ with
            clientIssues := [{ client := h.client, phase := .deliveredWire h.ctx h.amt nf r c }]
            issuerIssues :=
              [{ clientReqId := some 0, client := h.client, ctx := h.ctx, amt := h.amt, com := c,
                 phase := .decided (some σ) }] }, h.issueNIZK nf r) := by
  intro c stmtW stP₁ stN₁
  have hacc : stN₁.acceptsProof h.cfg.proofBound stmtW [] = true :=
    acceptsProof_nil_of_verifyTable_nil h.cfg.proofBound stN₁ rfl stmtW
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, hacc, ↓reduceIte, stN₁, List.getElem?_cons_zero, List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, stP₁, List.getElem?_cons_zero, runWith_fnizk_query_bind,
    fnizkOnInput, NIZKState.partyProveEntries, List.filter_cons, List.filter_nil,
    beq_self_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, HonestSetup.st₀, Finset.notMem_empty, not_false_eq_true,
    ↓reduceIte, List.getElem?_cons_zero, runWith_fnizk_query_bind, fnizkOnInput,
    NIZKState.partyVerifyEntries, List.filter_nil, c, stmtW, hstmt,
    List.length_nil, Nat.zero_le, decide_true, Bool.and_self, List.nil_append,
    ProbOracleComp.runWith_pure]
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, List.getElem?_cons_zero, NIZKState.verdict, List.any_cons,
    beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte, List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, List.getElem?_cons_zero, runWith_fnizk_query_bind,
    fnizkOnInput, NIZKState.partyVerifyEntries, List.filter_cons, List.filter_nil,
    beq_self_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, List.set_cons_zero]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, ↓reduceIte, VOLEACTState.nextPendingIssue, List.zipIdx_cons,
    List.zipIdx_nil, List.findSome?_cons, ProbOracleComp.runWith_pure]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, ↓reduceIte, List.getElem?_cons_zero,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, List.set_cons_zero,
    HonestSetup.issueNIZK]

private theorem runWith_honestIssuePhase_postDecide (h : HonestSetup) (nf r σ : List Bool)
    (hver : h.cfg.sig.verify h.pk
      (Conservation.wordTag (actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r) 0) σ = true)
    (stN : NIZKState h.n) :
    let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
    let stDec : VOLEACTState h.n :=
      { h.st₀ with
        clientIssues := [{ client := h.client, phase := .deliveredWire h.ctx h.amt nf r c }]
        issuerIssues :=
          [{ clientReqId := some 0, client := h.client, ctx := h.ctx, amt := h.amt, com := c,
             phase := .decided (some σ) }] }
    ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ) (do
        let _ ← queryAdv (.inr (.inl (.deliverIssueReply 0 0 none)))
        let outIss ← queryParty h.client (.pollIssue 0)
        return outIss == some (.issueResult (some 0))) (stDec, stN) =
      PMF.pure (true, (h.postIssueState nf r σ, stN)) := by
  intro c stDec
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, stDec, List.getElem?_cons_zero, Finset.notMem_empty,
    ↓reduceIte, settleClientIssue, HonestSetup.st₀, c, hver, List.set_cons_zero,
    ProbOracleComp.runWith_pure]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, h.hclient, ↓reduceIte, List.getElem?_cons_zero,
    beq_self_eq_true, ProbOracleComp.runWith_pure, HonestSetup.postIssueState, HonestSetup.st₀]

private theorem runWith_honestIssuePhase (h : HonestSetup) :
    ∀ ok st', (ok, st') ∈ (ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ)
        (honestIssuePhase h.n h.client h.ctx h.amt) (h.st₀, { secParam := h.κ })).support →
      ok = true ∧ ∃ nf ∈ (ProbComp.eval (h.cfg.nullifierSample h.κ)).support,
        ∃ r ∈ (ProbComp.eval (h.cfg.com.openSample h.κ)).support,
        ∃ σ ∈ (ProbComp.eval (h.cfg.sig.sign h.sk (Conservation.wordTag
          (actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r) 0))).support,
          st' = (h.postIssueState nf r σ, h.issueNIZK nf r) := by
  intro ok st' hp
  have hsec : h.st₀.secParam = h.κ := rfl
  have hck0 : h.st₀.ck = h.ck := rfl
  have hci : h.st₀.clientIssues = [] := rfl
  dsimp only [honestIssuePhase] at hp
  rw [runWith_bind_queryParty (κ := h.κ) rfl] at hp
  uc_norm [voleACTOnInput, StateT.run, hsec, hck0, hci, h.hclient, h.hadm.ctx_le, h.hadm.amt_pos,
    h.hadm.amt_lt, and_self, decide_true, Bool.and_self, ↓reduceIte,
    ProbOracleComp.runWith_sample_bind] at hp
  supp_cases hp with ⟨nf, hnf, r, hr, ⟨a, st1⟩, ha, hp⟩
  have hbd := h.hadm.issue_bounds h.ck h.hck nf hnf r hr
  have hrel : actNIZKRel h.cfg.toVOLEACTRelConfig h.κ
      (encActNIZKStmt (h.ck,
        .issue ⟨h.ctx, actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r, h.amt⟩))
      (encProofWitness (.issue ⟨nf, r⟩)) = true :=
    (actNIZKRel_issue_iff ..).mpr ⟨h.hadm.amt_pos, h.hadm.amt_lt, rfl⟩
  uc_norm [runWith_fnizk_query_bind, fnizkOnInput, NIZKState.partyProveEntries, List.filter_nil,
    hsec, hck0, hbd.1, hbd.2, hrel, decide_true,
    Bool.and_self, ↓reduceIte, List.length_nil, List.nil_append, ProbOracleComp.runWith_pure] at ha
  supp_cases ha
  rw [runWith_honestIssue_mid h nf r hbd.1] at hp
  simp only [beq_self_eq_true, Bool.true_and] at hp
  supp_cases hp with ⟨σ, hσ, hp⟩
  have hver := h.cfg.sig.verify_sign h.κ h.pk h.sk h.hkeys _ σ hσ
  rw [runWith_honestIssuePhase_postDecide h nf r σ hver, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩
  exact ⟨rfl, nf, hnf, r, hr, σ, hσ, rfl⟩

private theorem runWith_honestSpend_mid {α : Type} (h : HonestSetup) (nf r σ nf' r' : List Bool)
    (hdeb : h.debit < h.cfg.maxCredit h.κ)
    (hstmt : (encActNIZKStmt (h.ck, .spend ⟨h.pk, h.ctx, nf, h.debit,
      actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'⟩)).length ≤
        h.cfg.stmtBound h.κ)
    (hreq : (encSpendReqWire ⟨h.ctx, nf, h.debit,
      actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r', []⟩).length ≤
        h.cfg.anonReqBound h.κ)
    (k : Option (ACTOutput h.n) → ProbOracleComp (VOLEACTExecSpec h.n) α) :
    let c' := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'
    let stmtW := encActNIZKStmt (h.ck, .spend ⟨h.pk, h.ctx, nf, h.debit, c'⟩)
    let stP₂ : VOLEACTState h.n :=
      { h.postIssueState nf r σ with
        secParam := h.κ
        ck := h.ck
        issuerPK := some h.pk
        clientSpends :=
          [{ client := h.client,
             phase := .awaitProof 1 0 h.ctx h.debit nf nf' (h.amt - h.debit) r' c' }] }
    let stN₂ : NIZKState h.n :=
      { h.issueNIZK nf r with
        secParam := h.κ
        proveEntries :=
          (h.issueNIZK nf r).proveEntries ++ [{ owner := h.client, phase := .pending stmtW }] }
    ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ) (do
        let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 1 []))))
        let _ ← queryAdv (.inr (.inl (.clientSendSpend 0)))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReq 0)))))
        let _ ← queryAdv (.inr (.inl .issuerPollSpend))
        let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 1 none))))
        let _ ← queryAdv (.inr (.inl (.issuerFinishVerifySpend 0)))
        let pSp ← queryParty (0 : Fin (h.n + 1)) .pollPendingSpend
        k pSp) (stP₂, stN₂) =
      ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ)
        (k (some (.pendingSpend 0 h.ctx h.debit)))
        (h.preRefundState nf r σ nf' r', h.spendNIZK nf r nf' r') := by
  intro c' stmtW stP₂ stN₂
  have hpe : stN₂.proveEntries[1]? = some { owner := h.client, phase := .pending stmtW } := rfl
  have hacc := acceptsProof_nil_of_verifyTable_nil h.cfg.proofBound stN₂ rfl stmtW
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, hpe, hacc, ↓reduceIte]
  simp only [stN₂, HonestSetup.issueNIZK, List.singleton_append, List.set_cons_succ,
    List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, stP₂, HonestSetup.postIssueState, HonestSetup.st₀,
    List.getElem?_cons_zero, runWith_fnizk_query_bind, fnizkOnInput, NIZKState.partyProveEntries,
    List.filter_cons, List.filter_nil, List.getElem?_cons_succ,
    beq_self_eq_true, ↓reduceIte, fanonOnInput, h.hclient, c', actAnonReqDom, hreq, decide_true,
    List.length_nil, List.nil_append, ProbOracleComp.runWith_pure, List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, routedPure_inr, fanonOnBackdoor, List.getElem?_cons_zero,
    Bool.not_false, ↓reduceIte, List.set_cons_zero, ProbOracleComp.runWith_pure]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, Finset.notMem_empty, not_false_eq_true, ↓reduceIte,
    fanonOnInput, AnonState.nextDeliveredReq, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons,
    Option.isSome_none, Bool.not_false, Bool.and_self, Option.map_some, List.contains_nil,
    Bool.false_eq_true, spendReqWireDecoder.decode_enc, h.hadm.ctx_le, hdeb, and_self, decide_true,
    VOLEACTState.findSpentRecord, List.find?_nil, VOLEACTState.isRejectedSpend, List.any_nil,
    runWith_fnizk_query_bind, fnizkOnInput,
    NIZKState.partyVerifyEntries, List.filter_cons, List.filter_nil, beq_self_eq_true, c',
    stmtW, hstmt, List.length_singleton, List.length_nil, Nat.zero_le, List.nil_append,
    List.singleton_append, ProbOracleComp.runWith_pure]
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, List.getElem?_cons_succ, List.getElem?_cons_zero, NIZKState.verdict,
    List.any_cons, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero]
  rw [runWith_bind_net (κ := h.κ) rfl]
  uc_norm [voleACTOnNet, StateT.run, List.getElem?_cons_zero, runWith_fnizk_query_bind,
    fnizkOnInput, NIZKState.partyVerifyEntries, List.filter_cons, List.filter_nil,
    List.getElem?_cons_succ, beq_self_eq_true, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, VOLEACTState.findSpentRecord, List.find?_nil, VOLEACTState.isRejectedSpend,
    List.any_nil, VOLEACTState.hasPendingNullifier,
    List.any_cons, List.any_nil, List.set_cons_zero, ProbOracleComp.runWith_pure]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, ↓reduceIte, VOLEACTState.nextPendingSpend, List.zipIdx_cons,
    List.zipIdx_nil, List.findSome?_cons, ProbOracleComp.runWith_pure, HonestSetup.preRefundState,
    HonestSetup.spendNIZK, HonestSetup.postIssueState, HonestSetup.st₀, c']

private theorem runWith_honestSpendPhase_postRefund (h : HonestSetup)
    (stBase : VOLEACTState h.n) (hsec : stBase.secParam = h.κ) (hpk : stBase.issuerPK = some h.pk)
    (note₀ : VOLEACTNote) (hwal : stBase.wallets h.client = [note₀])
    (hid : note₀.id = 0) (hctx : note₀.ctx = h.ctx) (reqW nf' r' c' σ' : List Bool)
    (hver' : h.cfg.sig.verify h.pk (Conservation.wordTag c' h.ref) σ' = true)
    (stN : NIZKState h.n) :
    let stRef : VOLEACTState h.n :=
      { stBase with
        anon :=
          { secParam := h.κ
            entries :=
              [{ client := h.client, req := reqW, reqDelivered := true,
                 reply := some (encSpendRepWire (some (h.ref, σ'))) }] }
        clientSpends :=
          [{ client := h.client,
             phase := .awaitReply 0 0 h.ctx h.debit nf' (h.amt - h.debit) r' c' }] }
    (ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ) (do
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
        let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
        let outSp ← queryParty h.client (.pollSpend 0)
        return outSp == some (.spendResult (some ⟨1, h.ref⟩))) (stRef, stN)).map Prod.fst =
      PMF.pure true := by
  intro stRef
  rw [runWith_bind_net (stP := stRef) (κ := h.κ) hsec]
  uc_norm [voleACTOnNet, StateT.run, stRef, routedPure_inr, fanonOnBackdoor,
    List.getElem?_cons_zero, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte,
    List.set_cons_zero, ProbOracleComp.runWith_pure]
  rw [runWith_bind_net (stP := _) (κ := h.κ) (by exact hsec)]
  uc_norm [voleACTOnNet, StateT.run, List.getElem?_cons_zero, fanonOnInput, h.hclient, ↓reduceIte,
    beq_self_eq_true, Bool.and_self, Option.map_some, spendRepWireDecoder.decode_enc,
    settleClientSpend, hpk, hwal, findVOLEACTNoteIdx, List.zipIdx_cons, List.zipIdx_nil,
    List.find?_cons, hid, hctx, hsec, h.hadm.ref_lt, decide_true, hver', List.set_cons_zero,
    ProbOracleComp.runWith_pure]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, h.hclient, ↓reduceIte, List.getElem?_cons_zero,
    beq_self_eq_true, ProbOracleComp.runWith_pure]

private theorem runWith_honestSpendPhase_postMid (h : HonestSetup) (nf r σ nf' r' : List Bool)
    (hrepBd : ∀ σ' ∈ (ProbComp.eval (h.cfg.sig.sign h.sk (Conservation.wordTag
      (actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r') h.ref))).support,
      (encSpendRepWire (some (h.ref, σ'))).length ≤ h.cfg.anonRepBound h.κ) :
    (ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ) (do
        let _ ← queryParty (0 : Fin (h.n + 1)) (.spendRefund 0 (some h.ref))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
        let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
        let outSp ← queryParty h.client (.pollSpend 0)
        return outSp == some (.spendResult (some ⟨1, h.ref⟩)))
      (h.preRefundState nf r σ nf' r', h.spendNIZK nf r nf' r')).map Prod.fst = PMF.pure true := by
  let c' := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'
  let reqW := encSpendReqWire ⟨h.ctx, nf, h.debit, c', []⟩
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, HonestSetup.preRefundState, HonestSetup.postIssueState,
    HonestSetup.st₀, ↓reduceIte, List.getElem?_cons_zero, VOLEACTState.findSpentRecord,
    List.find?_nil, VOLEACTState.isRejectedSpend, List.any_nil, Bool.false_eq_true,
    h.hadm.ref_lt, decide_true, ProbOracleComp.runWith_sample_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun σ' hσ' => ?_
  have hver' := h.cfg.sig.verify_sign h.κ h.pk h.sk h.hkeys _ σ' hσ'
  uc_norm [fanonCanSendReply, actAnonRepDom, hrepBd σ' hσ', decide_true, List.getElem?_cons_zero,
    Option.isSome_none, Bool.not_false, Bool.and_self, ↓reduceIte, fanonOnInput, List.set_cons_zero,
    resolveSpentEntries, IssuerSpendPhase.openData?, ProbOracleComp.runWith_pure]
  let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
  let note₀ : VOLEACTNote :=
    { id := 0, nf, ctx := h.ctx, credit := h.amt, refund := 0, opening := r, com := c, sig := σ }
  let stPost : VOLEACTState h.n :=
    { h.preRefundState nf r σ nf' r' with
      issuerSpends := [.decided (some h.ref)]
      spentLedger :=
        [{ ctx := h.ctx, nf, debit := h.debit, changeCom := c', refund := h.ref, sig := σ' }] }
  exact runWith_honestSpendPhase_postRefund h stPost rfl rfl note₀
    (by simpa only [stPost, HonestSetup.preRefundState, HonestSetup.postIssueState] using
      Function.update_self h.client [note₀] (fun _ => []))
    rfl rfl reqW nf' r' c' σ' hver' (h.spendNIZK nf r nf' r')

private theorem runWith_honestSpendPhase (h : HonestSetup) (nf r σ : List Bool)
    (hnf : nf ∈ (ProbComp.eval (h.cfg.nullifierSample h.κ)).support)
    (hr : r ∈ (ProbComp.eval (h.cfg.com.openSample h.κ)).support)
    (hσ : σ ∈ (ProbComp.eval (h.cfg.sig.sign h.sk (Conservation.wordTag
      (actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r) 0))).support) :
    (ProbOracleComp.runWith (voleACTExecOracle h.cfg h.n h.κ)
        (honestSpendPhase h.n h.client h.ctx h.debit h.ref)
        (h.postIssueState nf r σ, h.issueNIZK nf r)).map Prod.fst = PMF.pure true := by
  let c := actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf h.ctx h.amt r
  let note₀ : VOLEACTNote :=
    { id := 0, nf, ctx := h.ctx, credit := h.amt, refund := 0, opening := r, com := c, sig := σ }
  have hsec : (h.postIssueState nf r σ).secParam = h.κ := rfl
  have hck0 : (h.postIssueState nf r σ).ck = h.ck := rfl
  have hpk : (h.postIssueState nf r σ).issuerPK = some h.pk := rfl
  have hwal : (h.postIssueState nf r σ).wallets h.client = [note₀] := by
    simp only [HonestSetup.postIssueState, note₀, c, Function.update_self]
  have hcs : (h.postIssueState nf r σ).clientSpends = [] := rfl
  have hnsec : (h.issueNIZK nf r).secParam = h.κ := rfl
  have hnpe : ((h.issueNIZK nf r).partyProveEntries h.client).length = 1 := by
    simp [HonestSetup.issueNIZK, NIZKState.partyProveEntries]
  have hcan : note₀.canSpend (h.cfg.maxCredit h.κ) h.debit = true := by
    grind [VOLEACTNote.canSpend, VOLEACTNote.balance, h.hadm.amt_pos, h.hadm.amt_lt,
      h.hadm.debit_le]
  have hdeb : h.debit < h.cfg.maxCredit h.κ := lt_of_le_of_lt h.hadm.debit_le h.hadm.amt_lt
  have hver0 := h.cfg.sig.verify_sign h.κ h.pk h.sk h.hkeys _ σ hσ
  dsimp only [honestSpendPhase]
  rw [runWith_bind_queryParty (κ := h.κ) rfl]
  uc_norm [voleACTOnInput, StateT.run, hsec, hck0, hpk, hwal, hcs, h.hclient, h.hadm.ctx_le,
    decide_true, ↓reduceIte, findVOLEACTNoteIdx, List.zipIdx_cons, List.zipIdx_nil,
    List.find?_cons, beq_self_eq_true, Bool.and_self, hcan, VOLEACTNote.balance, note₀,
    Nat.add_zero, List.length_nil, ProbOracleComp.runWith_sample_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun nf' hnf' =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun r' hr' => ?_
  have hbd := h.hadm.spend_bounds h.ck h.hck h.pk h.sk h.hkeys nf hnf r hr σ hσ nf' hnf' r' hr'
  have hrel : actNIZKRel h.cfg.toVOLEACTRelConfig h.κ
      (encActNIZKStmt (h.ck, .spend ⟨h.pk, h.ctx, nf, h.debit,
        actCom h.cfg.toVOLEACTRelConfig h.κ h.ck nf' h.ctx (h.amt - h.debit) r'⟩))
      (encProofWitness (.spend ⟨h.amt, r, 0, σ, nf', h.amt - h.debit, r'⟩)) = true := by
    grind [h.hadm.amt_pos, h.hadm.amt_lt, h.hadm.debit_le]
  uc_norm [runWith_fnizk_query_bind, fnizkOnInput, hsec, hck0, hnsec, hnpe, hbd.1, hbd.2.1, hrel,
    decide_true, Bool.and_self, ↓reduceIte, List.nil_append, ProbOracleComp.runWith_pure]
  rw [runWith_honestSpend_mid h nf r σ nf' r' hdeb hbd.1 hbd.2.2.1]
  simp only [beq_self_eq_true, Bool.true_and]
  exact runWith_honestSpendPhase_postMid h nf r σ nf' r' hbd.2.2.2

/-- End-to-end 22-step honest issue-then-spend completeness on `exec (voleACTProtocol cfg n)`:
for any length-admissible `VOLEACTConfig` (`cfg.AdmitsHonestRun κ ctx amt debit ref`) and honest
client `client ≠ 0`, running `honestIssueSpendEnv` against `voleACTProtocol cfg n` with `C = ∅`
and the dummy adversary outputs `true` with probability `1`. -/
theorem eval_exec_voleACT_honestIssueSpend (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref) (z : List Bool) :
    (exec (voleACTProtocol cfg n) (dummyAdversary (n + 1) _ _) ∅
      (honestIssueSpendEnv n client ctx amt debit ref) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  have hinit : (corruptRouter ∅ (voleACTProtocol cfg n κ ∅)).init.eval =
      (cfg.com.keyGen κ).eval.bind fun ck => (cfg.sig.keyGen κ).eval.map fun ⟨pk, sk⟩ =>
        (({ secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
            anon := { secParam := κ } } : VOLEACTState n),
         ({ secParam := κ } : NIZKState n)) := by
    uc_norm [corruptRouter, voleACTProtocol, compose, Machine.comp, hybridWrap, voleACTHybrid,
      voleACTInit, fnizk, IdealFunctionality.toProtocol, Finset.notMem_empty, ↓reduceIte, PMF.map]
  rw [hinit]
  uc_norm
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ck hck =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  let h : HonestSetup :=
    { cfg, n, κ, client, hclient, ctx, amt, debit, ref, hadm, ck, pk, sk, hck, hkeys }
  change (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
    (honestIssueSpendEnv n client ctx amt debit ref κ z) (h.st₀, { secParam := κ })).map Prod.fst =
      PMF.pure true
  uc_norm [honestIssueSpendEnv, ProbOracleComp.runWith_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨okI, stP₁, stN₁⟩ hp => ?_
  obtain ⟨rfl, nf, hnf, r, hr, σ, hσ, hst⟩ := runWith_honestIssuePhase h okI (stP₁, stN₁) hp
  rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
  uc_norm [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Bool.true_and]
  exact runWith_honestSpendPhase h nf r σ hnf hr hσ

end Cslib.Crypto.Protocols.UC.VOLEACT
