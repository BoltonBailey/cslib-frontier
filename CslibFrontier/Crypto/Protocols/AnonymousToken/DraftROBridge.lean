/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map

/-!
# Unextracted ROM draft-issuer bridge to `IssuerBridge`

This module models the unextracted random-oracle draft anonymous-token issuer
(`romUnextractedDraftConservationExperiment`) and reduces it straight-line to
`IssuerBridge.extractedDraftConservationExperiment`.

The unextracted ROM issuer exposes three draft queries: out-of-band issuance balance negotiation
(`.agreeIssue`), ticket-redeeming issuance with a `leaf_hash::shake` VOLEitH proof (`.issue`),
and pre-refund spend submission with a VOLEitH proof (`.spend`), where the issuer checks `(V4)`
bounds (`< bound`) and spent-nullifier freshness before choosing a refund via `policy.chooseRefund`
and issuing a blind/fresh credential signature. Via `extractedDraftAdversaryOfROM`,
`OracleComp.withBadFlag`, and `VOLE.ROExtractor.voleithMultiVerifyROM_sound_bound`, overspending in
the unextracted ROM game reduces cleanly to `IssuerBridge.extractedDraftConservationExperiment` and
to EUF-CMA + commitment binding + `voleithKSBound`.

## Scope and model boundaries

* **Concrete query-bounded ROM reductions**: all security bounds in this module are concrete
  query-bounded `ProbComp`/`ProbOracleComp` reductions toward #7068 (#4987), not asymptotic
  PPT/`TimeM` certificates or QROM proofs.
* **Single repetition over a flat `2^d`-leaf commitment (`VOLE.ROExtractor` model)**: inherits
  `VOLE.ROExtractor`'s single-repetition flat `2^d`-leaf commitment model (`VOLEITHSoundnessError`)
  rather than `τ`-fold parallel repetitions.
* **State-dependent `withBadFlag` reduction**: unlike `ROBridge.verifyGatedHandler`, the draft
  issuer maintains server state (`pending`, `consumed`, `policyState`, `accepted`) that gates
  verification on `.issue` (`pending[ticket]`) and mutates across `.agreeIssue` without calling
  VOLEitH verification. Generalizing `VOLE.ROExtractor.verifyGatedHandler` to stateful predicates
  with non-verified branches is not attempted here (#7068); instead,
  this module links a shared parameterized transition `romDraftServerStep` directly to
  `voleithMultiVerifyROM_sound_bound` through `OracleComp.withBadFlag`.
* **Sharp verification-query accounting**: `romDraftVerifyCost` charges `0` to `.agreeIssue` and
  `1` to `.issue`/`.spend` (`m_proof := q_I + q_S`).
  `extractedDraftAdversaryOfROM_verifyCostBounded` preserves `m_proof` exactly under
  `IssuerBridge.draftVerifyCost`, while `extractedDraftAdversaryOfROM_isQueryBounded` preserves
  total `DraftQuery` budgets (`m_all`).

## Main definitions

* `ROMDraftSpendStatement`, `ROMDraftQueryStmt`, `ROMDraftStmt`, `ROMDraftIssueRequest`,
  `ROMDraftSpendRequest`, `ROMDraftQuery`, `romDraftReply`, `ROMDraftConservationSpec`: draft
  unextracted ROM query and statement types.
* `romDraftVerifyCost`, `romDraftAllQueryCost`: verification-only (`q_I + q_S`) and total query
  cost weights on `ROMDraftQuery`.
* `romDraftConservationRel`: unextracted ROM draft-issuer witness relation enforcing commitment
  openings on `.issue` and `(V1)`–`(V4)` (`< bound`) plus balance conservation on `.spend`.
* `runROMUnextractedDraftConservation`, `romUnextractedDraftConservationExperiment`: unextracted ROM
  draft-issuer execution and conservation game.
* `extractedDraftAdversaryOfROM`: straight-line extractor producing an
  `IssuerBridge.DraftAdversary`.

## Main results

* `extractedDraftAdversaryOfROM_verifyCostBounded`: preserves `m_proof` (`q_I + q_S`) under
  `IssuerBridge.draftVerifyCost`.
* `extractedDraftAdversaryOfROM_isQueryBounded`: preserves total `DraftQuery` budgets `m_all`.
* `unextractedDraftConservationExperiment_succProbability_le_extracted`: transfers
  `romUnextractedDraftConservationExperiment` to `IssuerBridge.extractedDraftConservationExperiment`
  with additive knowledge-soundness loss `voleithKSBound`.
* `unextractedDraftConservationExperiment_succProbability_le_prod_mk`: composes the transfer with
  `IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
  overspending by EUF-CMA against `targetForger`, commitment binding, and `voleithKSBound`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20).
* [T. Zhang, C. Patton, S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Protocol Specification.
-/

public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols.VOLE IssuerBridge
open scoped ENNReal NNReal

/-- Public draft-style spend statement proved in zero knowledge (unlike `ROMSpendStatement`, the
refund `x'` is chosen later by `policy.chooseRefund` and is not bound into the client proof). -/
structure ROMDraftSpendStatement (Nullifier Context Commitment : Type) where
  /-- Issuer context bound into both input note and change commitment. -/
  ctx : Context
  /-- Spent input nullifier revealed publicly to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Commitment to the fresh change note `(newNullifier, ctx, newCredit, newOpening)`. -/
  changeCommitment : Commitment
  deriving DecidableEq

/-- Public statement variant (agreed issuance or pre-refund spend) proved in zero knowledge in
the unextracted ROM draft-issuer game. -/
inductive ROMDraftQueryStmt (Nullifier Context Commitment : Type) where
  /-- Agreed issuance commitment opening statement. -/
  | issue (stmt : ROMIssueStatement Context Commitment)
  /-- Pre-refund spend validity statement (`(V1)`–`(V4)`). -/
  | spend (stmt : ROMDraftSpendStatement Nullifier Context Commitment)
  deriving DecidableEq

/-- Public VOLEitH statement binding `publicKey` and `query` in the draft-issuer ROM game. -/
structure ROMDraftStmt (PK Nullifier Context Commitment : Type) where
  /-- Issuer public verification key bound into Fiat–Shamir challenges. -/
  publicKey : PK
  /-- Agreed issuance or pre-refund spend statement proven in zero knowledge. -/
  query : ROMDraftQueryStmt Nullifier Context Commitment
  deriving DecidableEq

/-- Client issuance submission in the unextracted ROM draft-issuer game: pairs an agreed ticket
index and commitment with its VOLEitH proof (without redundant client-supplied `(ctx, amount)`). -/
structure ROMDraftIssueRequest (Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Sequential index of the out-of-band agreement ticket. -/
  ticket : ℕ
  /-- Commitment to `(nullifier, agreed.ctx, agreed.amount, opening)`. -/
  commitment : Commitment
  /-- VOLEitH proof for `⟨pk, .issue ⟨agreed.ctx, agreed.amount, commitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Client spend submission in the unextracted ROM draft-issuer game, pairing public spend fields
with a zero-knowledge VOLEitH proof of `(V1)`–`(V4)` (without `refund`). -/
structure ROMDraftSpendRequest (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Issuer context bound into input and change notes. -/
  ctx : Context
  /-- Spent input nullifier revealed to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Fresh change commitment. -/
  changeCommitment : Commitment
  /-- VOLEitH proof for `⟨pk, .spend ⟨ctx, nullifier, debit, changeCommitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Queries admitted by the unextracted ROM draft-style issuer oracle. -/
inductive ROMDraftQuery (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg IssueHint : Type) where
  /-- Out-of-band issuance balance negotiation under `ctx` with policy hint `hint`. -/
  | agreeIssue (ctx : Context) (hint : IssueHint)
  /-- Agreed-ticket issuance submission with VOLEitH proof. -/
  | issue (req : ROMDraftIssueRequest Commitment d comLen rowLen Seed IV PreMsg)
  /-- Pre-refund spend submission with VOLEitH proof; the issuer chooses any refund `x'`. -/
  | spend (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
  deriving DecidableEq

/-- Reply type of each `ROMDraftQuery`: `Option IssueAgreement` for `.agreeIssue`, `Option Sig`
for `.issue`, and `Option (SpendReply Sig)` for `.spend`. -/
abbrev romDraftReply {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} (Sig : Type) :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → Type
  | .agreeIssue _ _ => Option IssueAgreement
  | .issue _ => Option Sig
  | .spend _ => Option (SpendReply Sig)

/-- Combined oracle specification exposed to an unextracted ROM draft-issuer adversary. -/
abbrev ROMDraftConservationSpec (Nullifier Context Commitment : Type) (d sdLen comLen rowLen : ℕ)
    (PK Seed IV PreMsg Chal Sig IssueHint : Type) :=
  romDraftReply (Nullifier := Nullifier) (Context := Context) (Commitment := Commitment)
      (d := d) (comLen := comLen) (rowLen := rowLen) (Seed := Seed) (IV := IV) (PreMsg := PreMsg)
      (IssueHint := IssueHint) Sig ⊕ₒ
    VOLEITHROSpec d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal

/-- Verification cost charging `0` to `.agreeIssue` and `1` to each proof-carrying `.issue` or
`.spend` call (`q_I + q_S`). -/
@[expose] def romDraftVerifyCost {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 0
  | .issue _ => 1
  | .spend _ => 1

/-- Total draft-issuer query cost (`1` per `.agreeIssue`, `.issue`, or `.spend`). -/
@[expose] def romDraftAllQueryCost {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 1
  | .issue _ => 1
  | .spend _ => 1

/-- Unextracted ROM draft-issuer witness relation, checking commitment opening on `.issue` and
`(V1)`–`(V4)` (`< bound` on `debit, oldCredit, oldRefund, newCredit`) plus balance conservation on
`.spend`. -/
@[expose] def romDraftConservationRel
    {PK SK Nullifier Context Opening Commitment Target Sig : Type}
    [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment) :
    ROMConservationWitness Nullifier Opening Sig → Bool
  | wit =>
    match stmt.query, wit with
    | .issue q, .issue w => decide (com w.nullifier q.ctx q.amount w.opening = q.commitment)
    | .spend q, .spend w =>
      decide (q.debit < bound ∧ w.oldCredit < bound ∧ w.oldRefund < bound ∧ w.newCredit < bound) &&
        S.verify stmt.publicKey
          (Credit.target com tag ⟨q.nullifier, q.ctx, w.oldCredit, w.oldRefund⟩ w.oldOpening)
          w.signature &&
        decide (com w.newNullifier q.ctx w.newCredit w.newOpening = q.changeCommitment) &&
        decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit)
    | _, _ => false

/-- Private server state of the unextracted ROM draft-style issuer: policy state, issued agreement
tickets, consumed ticket indices, and public accepted request log. -/
structure ROMDraftServerState
    (Nullifier Context Commitment PolicyState : Type) where
  /-- Current private state of the issuer policy. -/
  policyState : PolicyState
  /-- Agreed issuance tickets indexed by allocation order. -/
  pending : List (AgreedTicket Context)
  /-- Ticket indices already redeemed by an accepted `.issue` call. -/
  consumed : List ℕ
  /-- Accepted public queries recorded in order. -/
  accepted : List (ROMConservationQuery Nullifier Context Commitment)

private structure ROMDraftShadowState (Nullifier Context Commitment : Type) where
  pending : List (AgreedTicket Context)
  consumed : List ℕ
  accepted : List (ROMConservationQuery Nullifier Context Commitment)

/-- Shared parametric transition step for all unextracted/bad-flag/multi-verify server handlers:
given a monadic `liftSample`, a VOLEitH verification hook `onVerify` returning `(accept, roSt',
stepFail)`, a signing hook `signTarget`, and a raw RO hook `onRO`, executes `.agreeIssue`, `.issue`,
`.spend`, or `.inr qRO` uniformly over `(ROState × ROMDraftServerState)`. -/
@[expose] def romDraftServerStep {m : Type → Type} [Monad m]
    {ROState Nullifier Context Commitment Target Sig PolicyState IssueHint : Type}
    {d sdLen comLen rowLen : ℕ} {PK Seed IV PreMsg Chal : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (tag : Commitment → ℕ → Target)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (pk : PK)
    (liftSample : ∀ {α : Type}, ProbComp α → m α)
    (onVerify : ROState → ROMDraftStmt PK Nullifier Context Commitment →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → m (Bool × ROState × Bool))
    (signTarget : Target → m Sig)
    (onRO : (qRO : LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg) →
      ROState → m (VOLEITHROSpec d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal qRO × ROState)) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      (ROState × ROMDraftServerState Nullifier Context Commitment PolicyState) →
      m (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q ×
        ((ROState × ROMDraftServerState Nullifier Context Commitment PolicyState) × Bool))
  | .inl (.agreeIssue ctx hint), (roSt, srv) => do
      let (amt?, pst') ← liftSample ((policy.agreeIssue ctx hint).run srv.policyState)
      match amt? with
      | none => pure (none, ((roSt, { srv with policyState := pst' }), false))
      | some amt =>
          pure (some ⟨srv.pending.length, amt⟩,
            ((roSt, { srv with
              policyState := pst', pending := srv.pending ++ [⟨ctx, amt⟩] }), false))
  | .inl (.issue req), (roSt, srv) =>
      match srv.pending[req.ticket]? with
      | none => pure (none, ((roSt, srv), false))
      | some agreed =>
          if req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then do
            let stmt : ROMDraftStmt PK Nullifier Context Commitment :=
              ⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩
            let (accept, roSt', stepFail) ← onVerify roSt stmt req.proof
            if accept then do
              let σ ← signTarget (tag req.commitment 0)
              let srv' := { srv with
                consumed := req.ticket :: srv.consumed
                accepted := srv.accepted ++
                  [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }
              pure (some σ, ((roSt', srv'), stepFail))
            else
              pure (none, ((roSt', srv), stepFail))
          else
            pure (none, ((roSt, srv), false))
  | .inl (.spend req), (roSt, srv) =>
      if req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier then do
        let stmt : ROMDraftStmt PK Nullifier Context Commitment :=
          ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
        let (accept, roSt', stepFail) ← onVerify roSt stmt req.proof
        if accept then do
          let (refund?, pst') ← liftSample
            ((policy.chooseRefund req.ctx req.nullifier req.debit
              req.changeCommitment).run srv.policyState)
          let srv₁ := { srv with policyState := pst' }
          match refund? with
          | none => pure (none, ((roSt', srv₁), stepFail))
          | some refund =>
              if refund < bound then do
                let σ ← signTarget (tag req.changeCommitment refund)
                let srv₂ := { srv₁ with
                  accepted := srv₁.accepted ++
                    [.spend ⟨req.ctx, req.nullifier, req.debit, refund, req.changeCommitment⟩] }
                pure (some ⟨refund, σ⟩, ((roSt', srv₂), stepFail))
              else
                pure (none, ((roSt', srv₁), stepFail))
        else
          pure (none, ((roSt', srv), stepFail))
      else
        pure (none, ((roSt, srv), false))
  | .inr qRO, (roSt, srv) => do
      let (ans, roSt') ← onRO qRO roSt
      pure (ans, ((roSt', srv), false))

/-- `ProbComp` oracle handler implementing the unextracted ROM draft-style issuer and lazy
two-channel RO. -/
@[expose] noncomputable def romDraftOracleProg {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftServerState Nullifier Context Commitment PolicyState) ProbComp
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q) :=
  fun q st =>
    Prod.map id Prod.fst <$>
      romDraftServerStep (sdLen := sdLen) (Chal := Chal) tag policy bound keys.1
        (fun p => p)
        (fun roSt stmt proof => do
          let (ok, roSt') ← (ProbOracleComp.runState
            (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt proof)
            voleithMemoizeProg).run roSt
          pure (ok, roSt', false))
        (fun m => S.sign keys.2 m)
        (fun qRO roSt => (voleithMemoizeProg qRO).run roSt)
        q st

/-- Execute an unextracted ROM draft-style credit-conservation adversary against out-of-band
`policy.agreeIssue`, issuer-chosen `policy.chooseRefund`, `1 ≤ T < bound` / `< bound` `(V4)`
checks, VOLEitH verification (`voleithVerifyROM`), and the two-channel ROM. -/
@[expose] noncomputable def runROMUnextractedDraftConservation {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp (ROMConservationExecution PK Nullifier Context Commitment) := do
  let keys ← S.keyGen
  let pst₀ ← policy.init
  let s₀ : VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState :=
    (([], []), ⟨pst₀, [], [], []⟩)
  let ⟨targetCtx, _, finalSrv⟩ ← ((A keys.1).runState
    (romDraftOracleProg expand chalToIdx tag S policy checkRel bound keys)).run s₀
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Unextracted ROM draft-style VOLE-ACT credit-conservation experiment ([VOLEACT2026], Protocol
Specification), composing out-of-band `agreeIssue`, `chooseRefund`, `(V4)` range checks, and
straight-line extractable `leaf_hash::shake` VOLEitH proof verification. Wins if accepted spends in
`run.targetCtx` exceed accepted issuances plus granted refunds. -/
@[expose] noncomputable def romUnextractedDraftConservationExperiment {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) : Experiment :=
  romConservationAccept <$>
    runROMUnextractedDraftConservation expand chalToIdx tag checkRel S policy bound A

private noncomputable def consDraftToExtractedInner {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (pk : PK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT
        (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftShadowState Nullifier Context Commitment)
        (ProbOracleComp (draftReply (Nullifier := Nullifier) (Context := Context)
          (Opening := Opening) (Commitment := Commitment) (IssueHint := IssueHint) Sig))
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q)
  | .inl (.agreeIssue ctx hint), (roSt, sh) => do
      let ans ← ProbOracleComp.query (spec := draftReply (Nullifier := Nullifier)
        (Context := Context) (Opening := Opening) (Commitment := Commitment)
        (IssueHint := IssueHint) Sig) (.agreeIssue ctx hint)
      let sh' := match ans with
        | none => sh
        | some ag => { sh with pending := sh.pending ++ [⟨ctx, ag.amount⟩] }
      pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint (.inl (.agreeIssue ctx hint)) from ans, (roSt, sh'))
  | .inl (.issue req), (roSt, sh) =>
      match sh.pending[req.ticket]? with
      | none =>
          pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
            PK Seed IV PreMsg Chal Sig IssueHint (.inl (.issue req)) from none, (roSt, sh))
      | some agreed =>
          if req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then do
            let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
              (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
                ⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ req.proof)
              voleithMemoizeProg).run roSt)
            if ok then
              match extractWitnessFromTrace expand decWit roSt.1 req.proof with
              | .spend _ => pure (show ROMDraftConservationSpec Nullifier Context Commitment d
                  sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint (.inl (.issue req)) from
                  none, (roSt', sh))
              | .issue w => do
                  let sig? ← ProbOracleComp.query (spec := draftReply (Nullifier := Nullifier)
                    (Context := Context) (Opening := Opening) (Commitment := Commitment)
                    (IssueHint := IssueHint) Sig) (.issue ⟨req.ticket, req.commitment,
                    w.nullifier, w.opening⟩)
                  match sig? with
                  | none => pure (show ROMDraftConservationSpec Nullifier Context Commitment d
                      sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint
                      (.inl (.issue req)) from none, (roSt', sh))
                  | some σ =>
                      let sh' := { sh with
                        consumed := req.ticket :: sh.consumed
                        accepted := sh.accepted ++
                          [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }
                      pure (show ROMDraftConservationSpec Nullifier Context Commitment d
                          sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint
                          (.inl (.issue req)) from some σ, (roSt', sh'))
            else
              pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
                PK Seed IV PreMsg Chal Sig IssueHint (.inl (.issue req)) from none, (roSt', sh))
          else
            pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
              PK Seed IV PreMsg Chal Sig IssueHint (.inl (.issue req)) from none, (roSt, sh))
  | .inl (.spend req), (roSt, sh) =>
      if req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier then do
        let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
          (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
            ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ req.proof)
          voleithMemoizeProg).run roSt)
        if ok then
          match extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | .issue _ => pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen
              comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint (.inl (.spend req)) from none,
              (roSt', sh))
          | .spend w => do
              let rep? ← ProbOracleComp.query (spec := draftReply (Nullifier := Nullifier)
                (Context := Context) (Opening := Opening) (Commitment := Commitment)
                (IssueHint := IssueHint) Sig) (.spend ⟨req.ctx, req.nullifier, req.debit,
                req.changeCommitment, w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                w.newNullifier, w.newCredit, w.newOpening⟩)
              match rep? with
              | none => pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen
                  comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint (.inl (.spend req)) from none,
                  (roSt', sh))
              | some rep =>
                  let sh' := { sh with
                    accepted := sh.accepted ++
                      [.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund,
                        req.changeCommitment⟩] }
                  pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen
                      comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint (.inl (.spend req)) from
                      some rep, (roSt', sh'))
        else
          pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen PK
            Seed IV PreMsg Chal Sig IssueHint (.inl (.spend req)) from none, (roSt', sh))
      else
        pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen PK
          Seed IV PreMsg Chal Sig IssueHint (.inl (.spend req)) from none, (roSt, sh))
  | .inr qRO, (roSt, sh) => do
      let (ans, roSt') ← ProbOracleComp.sample ((voleithMemoizeProg qRO).run roSt)
      pure (show ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen PK
        Seed IV PreMsg Chal Sig IssueHint (.inr qRO) from ans, (roSt', sh))

/-- Straight-line extracted-model `IssuerBridge.DraftAdversary` built from an unextracted ROM
draft-issuer adversary `A`: simulates `VOLEITHROSpec` locally, tracks agreed tickets/consumed
indices/spent nullifiers in sync with `draftIssuerOracle`, and on valid VOLEitH verification
extracts the witness without rewinding and forwards the reconstructed draft query. -/
noncomputable def extractedDraftAdversaryOfROM {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    DraftAdversary Nullifier Context Opening Commitment PK Sig IssueHint := fun pk =>
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (consDraftToExtractedInner expand decWit chalToIdx checkRel bound pk))
    (A pk)).run (([], []), ⟨[], [], []⟩)

private theorem isCostBounded_sample_ite {ι α β : Type} {spec : OracleSpec ι}
    {costOut : ι → ℕ} {p : ProbComp (Bool × α)}
    {onOk : Bool × α → ProbOracleComp spec β} {onFail : Bool × α → β}
    (hOk : ∀ x, IsCostBounded (Sum.elim (fun _ => 0) costOut) (onOk x) 1) :
    IsCostBounded (Sum.elim (fun _ => 0) costOut)
      (do
        let x ← ProbOracleComp.sample p
        if x.1 then onOk x else pure (onFail x)) 1 := by
  rw [← Nat.zero_add 1]
  refine (ProbOracleComp.isCostBounded_sample _ p).bind fun x => ?_
  cases x.1
  · exact OracleComp.IsCostBounded.pure _ 1
  · exact hOk x

private theorem isCostBounded_query_bind_zero {ι : Type} {spec : OracleSpec ι}
    {α : Type} {costOut : ι → ℕ} (q : ι) (cont : spec q → ProbOracleComp spec α)
    (hq : costOut q ≤ 1)
    (hcont : ∀ ans, IsCostBounded (Sum.elim (fun _ => 0) costOut) (cont ans) 0) :
    IsCostBounded (Sum.elim (fun _ => 0) costOut) (ProbOracleComp.query q >>= cont) 1 := by
  change IsCostBounded _ _ (1 + 0)
  exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inr q)).mono hq).bind
    hcont

private theorem extractedDraftAdversaryOfROM_costBounded_general {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    (inCost : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg
      IssueHint → ℕ)
    (outCost : DraftQuery Nullifier Context Opening Commitment Sig IssueHint → ℕ)
    (hAgree : ∀ ctx hint, outCost (.agreeIssue ctx hint) ≤ inCost (.agreeIssue ctx hint))
    (hIssueOne : ∀ req, 1 ≤ inCost (.issue req))
    (hSpendOne : ∀ req, 1 ≤ inCost (.spend req))
    (hOutLe : ∀ q, outCost q ≤ 1)
    {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim inCost (fun _ => 0)))
      (A pk) m) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) outCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m := by
  intro pk
  unfold extractedDraftAdversaryOfROM
  rw [OracleComp.isCostBounded_map_iff]
  refine run_interpret_sumUnif_isCostBounded
    (consDraftToExtractedInner expand decWit chalToIdx checkRel bound pk)
    inCost (fun _ => 0) outCost (fun dq ⟨roSt, sh⟩ => ?_) (fun qRO ⟨roSt, sh⟩ => ?_)
    (A pk) (([], []), ⟨[], [], []⟩) (hm pk)
  · rcases dq with ⟨ctx, hint⟩ | req | req <;>
      simp only [consDraftToExtractedInner, StateT.run]
    · exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
        (Sum.inr (DraftQuery.agreeIssue ctx hint))).mono (hAgree ctx hint)).bind fun ans =>
        OracleComp.IsCostBounded.pure _ 0
    · refine IsCostBounded.mono ?_ (hIssueOne req)
      rcases sh.pending[req.ticket]? with _ | agreed
      · exact OracleComp.IsCostBounded.pure _ 1
      · dsimp only
        split_ifs
        · apply isCostBounded_sample_ite
          intro x
          cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | spend _ => exact OracleComp.IsCostBounded.pure _ 1
          | issue w =>
              exact isCostBounded_query_bind_zero
                (spec := draftReply (Nullifier := Nullifier) (Context := Context)
                  (Opening := Opening) (Commitment := Commitment)
                  (IssueHint := IssueHint) Sig)
                (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩) _ (hOutLe _)
                fun ans => by cases ans <;> exact OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 1
    · refine IsCostBounded.mono ?_ (hSpendOne req)
      split_ifs
      · apply isCostBounded_sample_ite
        intro x
        cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
        | issue _ => exact OracleComp.IsCostBounded.pure _ 1
        | spend w =>
            exact isCostBounded_query_bind_zero
              (spec := draftReply (Nullifier := Nullifier) (Context := Context)
                (Opening := Opening) (Commitment := Commitment)
                (IssueHint := IssueHint) Sig)
              (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
                w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                w.newNullifier, w.newCredit, w.newOpening⟩) _ (hOutLe _)
              fun ans => by cases ans <;> exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
  · simpa only [StateT.run, consDraftToExtractedInner] using
      isCostBounded_sample_bind_pure_zero _ _ _

/-- `extractedDraftAdversaryOfROM` preserves sharp verification query budgets `m_proof`
(`q_I + q_S`, charging `0` to `.agreeIssue` calls) under `IssuerBridge.draftVerifyCost`. -/
theorem extractedDraftAdversaryOfROM_verifyCostBounded {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) draftVerifyCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m_proof :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftVerifyCost draftVerifyCost
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [draftVerifyCost]) hm

/-- `extractedDraftAdversaryOfROM` preserves total draft-issuer query budgets: every
`VOLEITHROSpec` call costs `0` extracted `DraftQuery` calls, and each `ROMDraftQuery` calls
`DraftQuery` at most once. -/
theorem extractedDraftAdversaryOfROM_isQueryBounded {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftAllQueryCost (fun _ => 0))) (A pk) m) :
    ∀ pk, (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A
        pk).IsQueryBounded m :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftAllQueryCost (fun _ => 1)
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hm

private noncomputable def romDraftStepAux {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) (enforceRel : Bool) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftServerState Nullifier Context Commitment PolicyState) →
      PMF (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q ×
        ((VOLEITHTraceState d sdLen comLen rowLen
            (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
            ROMDraftServerState Nullifier Context Commitment PolicyState) × Bool)) :=
  romDraftServerStep (sdLen := sdLen) (Chal := Chal) tag policy bound keys.1
    ProbComp.eval
    (fun roSt stmt proof =>
      (ProbOracleComp.runWith voleithMemoize
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt proof) roSt).bind
        fun (ok, roSt') =>
          if ok then
            let wit := extractWitnessFromTrace expand decWit roSt.1 proof
            let stepFail := !romDraftConservationRel com tag S bound stmt wit
            PMF.pure (!(enforceRel && stepFail), roSt', stepFail)
          else
            PMF.pure (false, roSt', false))
    (fun m => ProbComp.eval (S.sign keys.2 m))
    (fun qRO roSt => voleithMemoize qRO roSt)

private noncomputable def draftToMVInner {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT (ROMDraftServerState Nullifier Context Commitment PolicyState)
        (ProbOracleComp (VOLEITHMultiVerifySpec d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal))
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q)
  | q, srv =>
      (fun (ans, ((_, srv'), _)) => (ans, srv')) <$>
        romDraftServerStep (ROState := Unit) (sdLen := sdLen) (Chal := Chal)
          tag policy bound keys.1
          ProbOracleComp.sample
          (fun _ stmt proof => do
            let ok ← ProbOracleComp.query (spec := VOLEITHMultiVerifySpec d sdLen comLen rowLen
              (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal)
              (.inl (stmt, proof))
            pure (ok, (), false))
          (fun m => ProbOracleComp.sample (S.sign keys.2 m))
          (fun qRO _ => do
            let ans ← ProbOracleComp.query (spec := VOLEITHMultiVerifySpec d sdLen comLen rowLen
              (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal)
              (.inr qRO)
            pure (ans, ()))
          q ((), srv)

private theorem isCostBounded_draftToMVInner {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
    {cOut : (ROMDraftStmt PK Nullifier Context Commitment ×
        VOLEITHProof d comLen rowLen Seed IV PreMsg) ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg) → ℕ}
    {cReq : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg
      IssueHint → ℕ}
    {cRO : LeafQuery d Seed IV ⊕
      FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg → ℕ}
    (hAgree : ∀ ctx hint, 0 ≤ cReq (.agreeIssue ctx hint))
    (hIssue : ∀ req stmt proof, cOut (.inl (stmt, proof)) ≤ cReq (.issue req))
    (hSpend : ∀ req stmt proof, cOut (.inl (stmt, proof)) ≤ cReq (.spend req))
    (hRO : ∀ qRO, cOut (.inr qRO) ≤ cRO qRO)
    (prog : ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    (srv₀ : ROMDraftServerState Nullifier Context Commitment PolicyState) {B : ℕ}
    (hprog : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim cReq cRO)) prog B) :
    IsCostBounded (Sum.elim (fun _ => 0) cOut)
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (draftToMVInner (d := d) (sdLen := sdLen) (Chal := Chal) tag S policy bound keys))
        prog).run srv₀) B := by
  rw [OracleComp.isCostBounded_map_iff]
  refine run_interpret_sumUnif_isCostBounded
    (draftToMVInner (d := d) (sdLen := sdLen) (Chal := Chal) tag S policy bound keys)
    cReq cRO cOut (fun dq srv => ?_) (fun qRO srv => ?_) prog srv₀ hprog
  · have hVerifyBind : ∀ {α : Type} {c : ℕ}
        (x : ROMDraftStmt PK Nullifier Context Commitment ×
          VOLEITHProof d comLen rowLen Seed IV PreMsg)
        (hx : cOut (.inl x) ≤ c)
        (cont : Bool → ProbOracleComp (VOLEITHMultiVerifySpec d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal) α)
        (hcont : ∀ ok, IsCostBounded (Sum.elim (fun _ => 0) cOut) (cont ok) 0),
        IsCostBounded (Sum.elim (fun _ => 0) cOut)
          (ProbOracleComp.query (spec := VOLEITHMultiVerifySpec d sdLen comLen rowLen
            (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal)
            (.inl x) >>= cont) c := by
      intro α c x hx cont hcont
      rw [← Nat.add_zero c]
      exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
        (Sum.inr (Sum.inl x))).mono hx).bind hcont
    rcases dq with ⟨ctx, hint⟩ | req | req <;>
      dsimp only [draftToMVInner, StateT.run] <;>
      rw [OracleComp.isCostBounded_map_iff] <;>
      dsimp only [romDraftServerStep]
    · refine IsCostBounded.mono ?_ (hAgree ctx hint)
      rw [← Nat.zero_add 0]
      refine (ProbOracleComp.isCostBounded_sample _ _).bind fun x => ?_
      cases x.1 <;> exact OracleComp.IsCostBounded.pure _ 0
    · rcases srv.pending[req.ticket]? with _ | agreed
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · dsimp only
        split_ifs
        · exact hVerifyBind _ (hIssue req _ req.proof) _ fun ok => by
            cases ok
            · exact OracleComp.IsCostBounded.pure _ 0
            · exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 0)
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · split_ifs
      · exact hVerifyBind _ (hSpend req _ req.proof) _ fun ok => by
          cases ok
          · exact OracleComp.IsCostBounded.pure _ 0
          · refine ((ProbOracleComp.isCostBounded_sample _ _).bind fun x => by
              dsimp only
              cases x.1
              · exact OracleComp.IsCostBounded.pure _ 0
              · dsimp only
                split_ifs
                · exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun _ =>
                    OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 0)
                · exact OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 0)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · dsimp only [draftToMVInner, StateT.run]
    rw [OracleComp.isCostBounded_map_iff]
    dsimp only [romDraftServerStep]
    rw [← Nat.add_zero (cRO qRO)]
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
      (Sum.inr (Sum.inr qRO))).mono (hRO qRO)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem draftToMV_runWith_bad_le {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com tag S bound) checkRel ε_rel)
    (keys : PK × SK) (pst₀ : PolicyState)
    (prog : ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) prog m_proof)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) prog Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) prog Q_FS) :
    (ProbOracleComp.runWith
        (OracleComp.withBadFlag (romDraftStepAux expand decWit chalToIdx com tag S policy checkRel
          bound keys false))
        prog ((([], []), ⟨pst₀, [], [], []⟩), false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      (voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel :
        ℝ≥0∞) := by
  let srv₀ : ROMDraftServerState Nullifier Context Commitment PolicyState := ⟨pst₀, [], [], []⟩
  let mvProg := Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (draftToMVInner tag S policy bound keys))
    prog).run srv₀
  have hmv_m : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) mvProg m_proof :=
    isCostBounded_draftToMVInner tag S policy bound keys
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      prog srv₀ hm
  have hmv_leaf : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost)) mvProg Q_leaf :=
    isCostBounded_draftToMVInner tag S policy bound keys
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      prog srv₀ hleaf
  have hmv_fs : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) mvProg Q_FS :=
    isCostBounded_draftToMVInner tag S policy bound keys
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      prog srv₀ hfs
  have hmv_bound := voleithMultiVerifyROM_sound_bound expand decWit chalToIdx
    (romDraftConservationRel com tag S bound) checkRel hSound mvProg hmv_m hmv_leaf hmv_fs
  let repState :
      ROMDraftServerState Nullifier Context Commitment PolicyState ×
        (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal × Bool) →
      (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftServerState Nullifier Context Commitment PolicyState) × Bool :=
    fun (srv, (roSt, b)) => ((roSt, srv), b)
  have hrun_mv :
      ((ProbOracleComp.runWith
          (voleithMultiVerifyHandler expand decWit chalToIdx
            (romDraftConservationRel com tag S bound) checkRel)
          mvProg (([], []), false)).map fun x => x.2.2) =
        ((ProbOracleComp.runWith
            (fun q state =>
              PMF.map (fun ⟨⟨a, srv'⟩, mvSt'⟩ => (a, srv', mvSt'))
                (ProbOracleComp.runWith
                  (voleithMultiVerifyHandler expand decWit chalToIdx
                    (romDraftConservationRel com tag S bound) checkRel)
                  ((draftToMVInner tag S policy bound keys q).run state.1) state.2))
            prog (srv₀, (([], []), false))).map
            fun (ctx, state) => state.2.2) := by
    dsimp only [mvProg]
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret]
    simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  have hmap_rom :
      (ProbOracleComp.runWith
          (fun q state =>
            PMF.map (fun ⟨⟨a, srv'⟩, mvSt'⟩ => (a, srv', mvSt'))
              (ProbOracleComp.runWith
                (voleithMultiVerifyHandler expand decWit chalToIdx
                  (romDraftConservationRel com tag S bound) checkRel)
                ((draftToMVInner tag S policy bound keys q).run state.1) state.2))
          prog (srv₀, (([], []), false))).map (Prod.map id repState) =
        ProbOracleComp.runWith
          (OracleComp.withBadFlag (romDraftStepAux expand decWit chalToIdx com tag S policy
            checkRel bound keys false))
          prog ((([], []), srv₀), false) := by
    refine ProbOracleComp.runWith_map_state _ _ repState (fun q ⟨srv, roSt, b⟩ => ?_)
      prog (srv₀, (([], []), false))
    have hbind_eq : ∀ {α β : Type} (m : PMF α) (k : α → PMF β), (m >>= k) = m.bind k :=
      fun _ _ => rfl
    have hpure_eq : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO
    · simp only [draftToMVInner, romDraftServerStep, StateT.run, repState, romDraftStepAux,
        OracleComp.withBadFlag, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, PMF.map, hbind_eq, hpure_eq, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      rcases x with ⟨amt?, pst'⟩
      cases amt? <;> simp [ProbOracleComp.runWith_pure, PMF.pure_bind, Prod.map]
    · rcases hpen : srv.pending[req.ticket]? with _ | agreed
      · simp [draftToMVInner, romDraftServerStep, hpen, StateT.run, repState, romDraftStepAux,
          OracleComp.withBadFlag, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind,
          Function.comp_def, Prod.map, id_eq]
      · simp only [draftToMVInner, romDraftServerStep, hpen, StateT.run, repState, romDraftStepAux,
          OracleComp.withBadFlag]
        by_cases hcond : req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
        · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, voleithMultiVerifyHandler,
            PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
          refine congrArg (PMF.bind _) (funext fun x => ?_)
          rcases x with ⟨ok, roSt'⟩
          cases ok
          · simp [ProbOracleComp.runWith_pure, PMF.pure_bind, Prod.map, Bool.or_false]
          · simp [ProbOracleComp.runWith_sample, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
              Prod.map]
        · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond), ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, PMF.map, hbind_eq, hpure_eq, PMF.pure_bind,
            Function.comp_def, Prod.map, id_eq, Bool.or_false]
    · simp only [draftToMVInner, romDraftServerStep, StateT.run, repState, romDraftStepAux,
        OracleComp.withBadFlag]
      by_cases hcond :
          req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, voleithMultiVerifyHandler,
          PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        rcases x with ⟨ok, roSt'⟩
        cases ok
        · simp [ProbOracleComp.runWith_pure, PMF.pure_bind, Prod.map, Bool.or_false]
        · simp only [ite_true, Bool.false_and, Bool.not_false, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample, PMF.map,
            Function.comp_def, PMF.bind_bind, PMF.pure_bind]
          refine congrArg (PMF.bind _) (funext fun y => ?_)
          rcases y with ⟨refund?, pst'⟩
          cases refund?
          · simp [ProbOracleComp.runWith_pure, PMF.pure_bind, Prod.map, id_eq]
          · dsimp only
            split_ifs <;> simp [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
              PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond), ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_pure, PMF.map, hbind_eq, hpure_eq, PMF.pure_bind,
          Function.comp_def, Prod.map, id_eq, Bool.or_false]
    · simp only [draftToMVInner, romDraftServerStep, StateT.run, repState, romDraftStepAux,
        OracleComp.withBadFlag, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, voleithMultiVerifyHandler,
        PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def, PMF.pure_bind, Prod.map,
        id_eq, Bool.or_false]
  have hbad_eq :
      ((ProbOracleComp.runWith
          (voleithMultiVerifyHandler expand decWit chalToIdx
            (romDraftConservationRel com tag S bound) checkRel)
          mvProg (([], []), false)).map fun x => x.2.2) =
        ((ProbOracleComp.runWith
          (OracleComp.withBadFlag (romDraftStepAux expand decWit chalToIdx com tag S policy
            checkRel bound keys false))
          prog ((([], []), srv₀), false)).map fun x => x.2.2) := by
    rw [hrun_mv, ← hmap_rom, PMF.map_comp]
    rfl
  rw [show {x : Context × ((VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState) × Bool) |
        OracleComp.FlagBad x.2} = (fun x => x.2.2) ⁻¹' {true} from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, ← hbad_eq]
  simpa [PMF.map_comp, Function.comp_def] using hmv_bound

private noncomputable def romDraftUnflaggedStep {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) (enforceRel : Bool)
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg))
    (st : VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftServerState Nullifier Context Commitment PolicyState) :
    PMF (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
        PK Seed IV PreMsg Chal Sig IssueHint q ×
      (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftServerState Nullifier Context Commitment PolicyState)) :=
  (romDraftStepAux expand decWit chalToIdx com tag S policy checkRel bound keys enforceRel
    q st).map (Prod.map id Prod.fst)

private def romDraftAcceptPred {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Commitment Seed IV PreMsg Chal PolicyState : Type}
    [DecidableEq Context] :
    Context × (VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState) → Bool :=
  fun (ctx, (_, srv)) =>
    decide (romIssuedAmount srv.accepted ctx + romGrantedRefund srv.accepted ctx <
      romSpentDebit srv.accepted ctx)

private noncomputable def romDraftKeyPolDist
    {PK SK Target Sig PolicyState Context Nullifier Commitment IssueHint : Type}
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) :
    PMF ((PK × SK) × PolicyState) :=
  (ProbComp.eval S.keyGen).bind fun keys =>
    (ProbComp.eval policy.init).map fun pst₀ => (keys, pst₀)

private theorem romDraftStepAux_eval_rom {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp.eval (romUnextractedDraftConservationExperiment expand chalToIdx tag checkRel S
        policy bound A) =
      (romDraftKeyPolDist S policy).bind fun (keys, pst₀) =>
        (ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys
            false)
          (A keys.1) (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred := by
  simp only [romUnextractedDraftConservationExperiment, runROMUnextractedDraftConservation,
    romDraftKeyPolDist, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  simp only [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun pst₀ => ?_)
  have hstep :
      (fun q st => ProbComp.eval (romDraftOracleProg (comLen := comLen) (Seed := Seed) (IV := IV)
          expand chalToIdx tag S policy checkRel bound keys q st)) =
        romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys
          false := by
    funext q ⟨roSt, srv⟩
    have hbind_eq : ∀ {α β : Type} (m : PMF α) (k : α → PMF β), (m >>= k) = m.bind k :=
      fun _ _ => rfl
    have hpure_eq : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO
    · simp only [romDraftOracleProg, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
        ProbComp.eval_map, ProbComp.eval_bind, PMF.map, hbind_eq, hpure_eq, PMF.bind_bind,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      rcases x with ⟨amt?, pst'⟩
      cases amt? <;> simp [ProbComp.eval_pure, PMF.pure_bind, Prod.map, id_eq]
    · rcases hpen : srv.pending[req.ticket]? with _ | agreed
      · simp [romDraftOracleProg, hpen, romDraftUnflaggedStep, romDraftStepAux,
          romDraftServerStep, ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def,
          Prod.map, id_eq]
      · simp only [romDraftOracleProg, hpen, romDraftUnflaggedStep, romDraftStepAux,
          romDraftServerStep]
        by_cases hcond : req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
        · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbComp.eval_map,
            ProbComp.eval_bind, ProbOracleComp.eval_runState, eval_voleithMemoizeProg,
            PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun x => ?_)
          rcases x with ⟨ok, roSt'⟩
          cases ok
          · simp [ProbComp.eval_pure, PMF.pure_bind, Prod.map, id_eq]
          · simp [ProbComp.eval_pure, PMF.pure_bind, Function.comp_def, Prod.map]
        · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond), ProbComp.eval_map,
            ProbComp.eval_pure, PMF.map, hbind_eq, hpure_eq, PMF.pure_bind, Function.comp_def,
            Prod.map, id_eq]
    · simp only [romDraftOracleProg, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep]
      by_cases hcond : req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbComp.eval_map,
          ProbComp.eval_bind, ProbOracleComp.eval_runState, eval_voleithMemoizeProg,
          PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        rcases x with ⟨ok, roSt'⟩
        cases ok
        · simp [ProbComp.eval_pure, PMF.pure_bind, Prod.map, id_eq]
        · simp only [ite_true, Bool.false_and, Bool.not_false, ProbComp.eval_pure,
            ProbComp.eval_bind, PMF.bind_bind, PMF.pure_bind]
          refine congrArg (PMF.bind _) (funext fun y => ?_)
          rcases y with ⟨refund?, pst'⟩
          cases refund?
          · simp [ProbComp.eval_pure, PMF.pure_bind, Prod.map, id_eq]
          · dsimp only
            split_ifs <;> simp [ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def, Prod.map, id_eq]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond), ProbComp.eval_map,
          ProbComp.eval_pure, PMF.map, hbind_eq, hpure_eq, PMF.pure_bind, Function.comp_def,
          Prod.map, id_eq]
    · simp only [romDraftOracleProg, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
        ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, hbind_eq, hpure_eq]
      erw [eval_voleithMemoizeProg]
  simp only [hstep, PMF.map, Function.comp_def, PMF.pure_bind, romConservationAccept,
    romDraftAcceptPred]

private theorem romDraftStepAux_eval_ext {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp.eval (extractedDraftConservationExperiment com tag S policy bound
        (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)) =
      (romDraftKeyPolDist S policy).bind fun (keys, pst₀) =>
        (ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys
            true)
          (A keys.1) (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred := by
  simp only [extractedDraftConservationExperiment, runExtractedDraftConservation,
    extractedDraftAdversaryOfROM, romDraftKeyPolDist, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, PMF.map_bind, PMF.bind_bind]
  congr 1 with keys : 1
  simp only [PMF.bind_map]
  congr 1 with pst₀ : 1
  let ist₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState := ⟨pst₀, [], [], []⟩
  let sh₀ : ROMDraftShadowState Nullifier Context Commitment := ⟨[], [], []⟩
  let drop :
      (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftShadowState Nullifier Context Commitment) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState →
      VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftServerState Nullifier Context Commitment PolicyState :=
    fun ((roSt, _), ist) =>
      (roSt, ⟨ist.policyState, ist.pending, ist.consumed,
        ist.accepted.map romConservationToPublicQuery⟩)
  let inv :
      (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftShadowState Nullifier Context Commitment) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState → Prop :=
    fun ((_, sh), ist) =>
      sh.pending = ist.pending ∧ sh.consumed = ist.consumed ∧
        sh.accepted = ist.accepted.map romConservationToPublicQuery
  let draftEval : (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint) →
      StateT (IssuerState Nullifier Context Opening Commitment Sig PolicyState) PMF
        (draftReply Sig q) :=
    fun dq ist => ProbComp.eval ((draftIssuerOracle com tag S policy bound keys dq).run ist)
  let jointH := fun q
      (st : (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftShadowState Nullifier Context Commitment) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState) =>
    PMF.map (fun ⟨⟨a, rsh'⟩, ist'⟩ => (a, rsh', ist'))
      (ProbOracleComp.runWith draftEval
        (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1 q st.1)
        st.2)
  have hbind_eq : ∀ {α β : Type} (m : PMF α) (k : α → PMF β), (m >>= k) = m.bind k :=
    fun _ _ => rfl
  have hpure_eq : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
  have hrun := ProbOracleComp.runWith_run_interpret
    (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1)
    draftEval (A keys.1) (([], []), sh₀) ist₀
  have hAgreeStep : ∀ ctx hint roSt (sh : ROMDraftShadowState Nullifier Context Commitment) ist,
      inv ((roSt, sh), ist) →
      (∀ a s', (a, s') ∈ (jointH (.inl (.agreeIssue ctx hint)) ((roSt, sh), ist)).support →
        inv s') ∧
      (jointH (.inl (.agreeIssue ctx hint)) ((roSt, sh), ist)).map (Prod.map id drop) =
        romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true
          (.inl (.agreeIssue ctx hint)) (drop ((roSt, sh), ist)) := by
    rintro ctx hint roSt sh ist ⟨hpen, hcons, hacc⟩
    refine ⟨?_, ?_⟩
    · rintro a ⟨⟨roSt', sh'⟩, ist'⟩ hmem
      simp only [jointH, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨⟨a', _⟩, _⟩, hstep, rfl, rfl, rfl⟩ := hmem
      simp only [consDraftToExtractedInner, draftEval, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hstep
      erw [run_draftIssuerOracle_agreeIssue] at hstep
      simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      obtain ⟨⟨ans, ist_m⟩, ⟨⟨amt?, pst'⟩, _, hopt⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hstep
      cases amt? <;>
        · dsimp only at hopt
          obtain ⟨rfl, rfl⟩ := hopt
          simp [inv, hpen, hcons, hacc]
    · simp only [jointH, drop, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
        consDraftToExtractedInner, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, draftEval, PMF.map, hbind_eq, hpure_eq, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind]
      erw [run_draftIssuerOracle_agreeIssue]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
      cases amt? <;>
        · simp only [ProbComp.eval_pure, PMF.pure_bind]
          simp [← hpen]
  have hIssueStep : ∀ req roSt (sh : ROMDraftShadowState Nullifier Context Commitment) ist,
      inv ((roSt, sh), ist) →
      (∀ a s', (a, s') ∈ (jointH (.inl (.issue req)) ((roSt, sh), ist)).support → inv s') ∧
      (jointH (.inl (.issue req)) ((roSt, sh), ist)).map (Prod.map id drop) =
        romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true
          (.inl (.issue req)) (drop ((roSt, sh), ist)) := by
    rintro req roSt sh ist ⟨hpen, hcons, hacc⟩
    have hinv_fn :
        ∀ a s', (a, s') ∈ (jointH (.inl (.issue req)) ((roSt, sh), ist)).support → inv s' := by
      rintro a ⟨⟨roSt', sh'⟩, ist'⟩ hmem
      simp only [jointH, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨⟨a', _⟩, _⟩, hstep, rfl, rfl, rfl⟩ := hmem
      rcases hsh_pen : sh.pending[req.ticket]? with _ | agreed
      · simp only [consDraftToExtractedInner, hsh_pen, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hstep
        exact ⟨hpen, hcons, hacc⟩
      · by_cases hcond : req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
        · simp only [consDraftToExtractedInner, hsh_pen, hcond, not_false_eq_true, and_true,
            ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep
          obtain ⟨⟨⟨ok, roSt''⟩, _⟩, ⟨⟨ok', roSt_s⟩, _, heq⟩, htail⟩ := hstep
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
          cases ok'
          · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at htail
            obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := htail
            exact ⟨hpen, hcons, hacc⟩
          · simp only [ite_true] at htail
            cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
            | spend _ =>
              simp only [hwit, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at htail
              obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := htail
              exact ⟨hpen, hcons, hacc⟩
            | issue w =>
              simp only [hwit, draftEval, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query] at htail
              erw [run_draftIssuerOracle_issue] at htail
              have hpen_ist : ist.pending[req.ticket]? = some agreed := hpen ▸ hsh_pen
              by_cases hcom :
                  com w.nullifier agreed.ctx agreed.amount w.opening = req.commitment
              · have hacc_req :
                    acceptDraftIssue com bound
                        ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩ ist =
                      some (.issue ⟨agreed.ctx, agreed.amount, req.commitment, w.nullifier,
                        w.opening⟩) := by
                  simp [acceptDraftIssue, hpen_ist, ← hcons, hcond, hcom]
                simp only [hacc_req, ProbComp.eval_bind, ProbComp.eval_pure,
                  PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htail
                obtain ⟨⟨sig?, _⟩, ⟨σ, _, rfl, rfl⟩, hmatch⟩ := htail
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hmatch
                obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hmatch
                simp [inv, hpen, hcons, hacc, romConservationToPublicQuery]
              · have hacc_none :
                    acceptDraftIssue com bound
                        ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩ ist = none := by
                  simp [acceptDraftIssue, hpen_ist, hcom]
                simp only [hacc_none, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at htail
                obtain ⟨⟨sig?, _⟩, ⟨rfl, rfl⟩, hmatch⟩ := htail
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hmatch
                obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hmatch
                exact ⟨hpen, hcons, hacc⟩
        · simp only [consDraftToExtractedInner, hsh_pen, hcond, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
          obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hstep
          exact ⟨hpen, hcons, hacc⟩
    refine ⟨hinv_fn, ?_⟩
    simp only [jointH, drop, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
      consDraftToExtractedInner, ← hpen, ← hcons]
    rcases hsh_pen : sh.pending[req.ticket]? with _ | agreed
    · simp [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind, hpen, hcons]
    · by_cases hcond : req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.eval_runState, eval_voleithMemoizeProg,
          PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨ok, roSt'⟩ => ?_)
        cases ok
        · simp [ProbOracleComp.runWith_pure, PMF.pure_bind, hpen, hcons]
        · dsimp only
          cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | spend wit =>
            have hrel : romDraftConservationRel com tag S bound
                ⟨keys.1, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ (.spend wit) =
                  false :=
              rfl
            simp [hrel, ProbOracleComp.runWith_pure, PMF.pure_bind, hpen, hcons]
          | issue w =>
            simp only [draftEval, ite_true, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query]
            erw [run_draftIssuerOracle_issue]
            have hpen_ist : ist.pending[req.ticket]? = some agreed := hpen ▸ hsh_pen
            by_cases hcom : com w.nullifier agreed.ctx agreed.amount w.opening = req.commitment
            · have hacc_req :
                  acceptDraftIssue com bound
                      ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩ ist =
                    some (.issue ⟨agreed.ctx, agreed.amount, req.commitment, w.nullifier,
                      w.opening⟩) := by
                simp [acceptDraftIssue, hpen_ist, ← hcons, hcond, hcom]
              have hrel : romDraftConservationRel com tag S bound
                  ⟨keys.1, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ (.issue w) = true :=
                decide_eq_true hcom
              simp only [hacc_req, hrel, Bool.not_true, Bool.not_false, Bool.and_false, ↓reduceIte,
                Conservation.Request.signedMessage, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq, ProbOracleComp.runWith_pure]
              refine congrArg (PMF.bind _) (funext fun σ => ?_)
              simp [romConservationToPublicQuery, List.map_append, ← hacc, ← hpen, ← hcons]
            · have hacc_none :
                  acceptDraftIssue com bound
                      ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩ ist = none := by
                simp [acceptDraftIssue, hpen_ist, hcom]
              have hrel : romDraftConservationRel com tag S bound
                  ⟨keys.1, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ (.issue w) =
                    false :=
                decide_eq_false hcom
              simp only [hacc_none, hrel, Bool.not_false, Bool.and_true, ProbComp.eval_pure,
                PMF.pure_bind, ProbOracleComp.runWith_pure]
              simp [PMF.pure_bind, ← hacc, ← hpen, ← hcons]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        simp [PMF.map, PMF.pure_bind, ProbOracleComp.runWith_pure, hpen, hcons, ← hacc]
  have hSpendStep : ∀ req roSt (sh : ROMDraftShadowState Nullifier Context Commitment) ist,
      inv ((roSt, sh), ist) →
      (∀ a s', (a, s') ∈ (jointH (.inl (.spend req)) ((roSt, sh), ist)).support → inv s') ∧
      (jointH (.inl (.spend req)) ((roSt, sh), ist)).map (Prod.map id drop) =
        romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true
          (.inl (.spend req)) (drop ((roSt, sh), ist)) := by
    rintro req roSt sh ist ⟨hpen, hcons, hacc⟩
    have hpre_eq : ∀ w : ROMSpendWitness Nullifier Opening Sig,
        acceptDraftSpendPre com tag S bound keys.1 ist
            ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
              w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
              w.newNullifier, w.newCredit, w.newOpening⟩ =
          ((req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier) &&
            romDraftConservationRel com tag S bound
              ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
              (.spend w)) := by
      intro w
      have hbool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := fun a b h => by
        cases a <;> cases b <;> simp_all
      refine hbool _ _ ?_
      simp only [acceptDraftSpendPre, DraftSpendRequest.withinRange, Conservation.acceptRequest,
        Conservation.acceptLocal, Conservation.SpendRequest.inputNote, romDraftConservationRel,
        hacc, ← romHasSpentNullifier_map]
      dsimp only [DraftSpendRequest.toSpendRequest]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      repeat erw [decide_eq_true_eq]
      tauto
    have hinv_fn :
        ∀ a s', (a, s') ∈ (jointH (.inl (.spend req)) ((roSt, sh), ist)).support → inv s' := by
      rintro a ⟨⟨roSt', sh'⟩, ist'⟩ hmem
      simp only [jointH, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨⟨a', _⟩, _⟩, hstep, rfl, rfl, rfl⟩ := hmem
      by_cases hcond : req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier
      · simp only [consDraftToExtractedInner, hcond, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep
        obtain ⟨⟨⟨ok, roSt''⟩, _⟩, ⟨⟨ok', roSt_s⟩, _, heq⟩, htail⟩ := hstep
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        cases ok'
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at htail
          obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := htail
          exact ⟨hpen, hcons, hacc⟩
        · simp only [ite_true] at htail
          cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | issue _ =>
            simp only [hwit, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at htail
            obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := htail
            exact ⟨hpen, hcons, hacc⟩
          | spend w =>
            simp only [hwit, draftEval, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query] at htail
            erw [run_draftIssuerOracle_spend] at htail
            rw [hpre_eq w, hcond, Bool.true_and] at htail
            cases hrel : romDraftConservationRel com tag S bound
                ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
                (.spend w)
            · simp only [hrel, Bool.false_eq_true, ↓reduceIte] at htail
              erw [ProbComp.eval_pure, PMF.mem_support_bind_iff] at htail
              obtain ⟨⟨rep?, _⟩, h1, hmatch⟩ := htail
              erw [PMF.mem_support_pure_iff] at h1
              injection h1 with h1a h1b
              subst h1a
              subst h1b
              simp only [ProbOracleComp.runWith_pure] at hmatch
              erw [PMF.mem_support_pure_iff] at hmatch
              simp only [Prod.mk.injEq] at hmatch
              obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hmatch
              exact ⟨hpen, hcons, hacc⟩
            · simp only [hrel, ↓reduceIte] at htail
              erw [ProbComp.eval_bind] at htail
              simp only [PMF.mem_support_bind_iff] at htail
              obtain ⟨⟨rep?, _⟩, ⟨⟨refund?, pst'⟩, _, hopt⟩, hpure⟩ := htail
              cases refund? with
              | none =>
                dsimp only at hopt
                erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hopt
                obtain ⟨rfl, rfl⟩ := hopt
                erw [PMF.mem_support_pure_iff] at hpure
                obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hpure
                exact ⟨hpen, hcons, hacc⟩
              | some refund =>
                by_cases href : refund < bound
                · simp only [href, ↓reduceIte] at hopt
                  erw [ProbComp.eval_bind] at hopt
                  simp only [PMF.mem_support_bind_iff] at hopt
                  obtain ⟨σ, _, hoptp⟩ := hopt
                  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hoptp
                  injection hoptp with h1a h1b
                  subst h1a
                  subst h1b
                  erw [PMF.mem_support_pure_iff] at hpure
                  obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hpure
                  simp [inv, hpen, hcons, hacc, romConservationToPublicQuery,
                    DraftSpendRequest.toSpendRequest]
                · simp only [href, ↓reduceIte] at hopt
                  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hopt
                  obtain ⟨rfl, rfl⟩ := hopt
                  erw [PMF.mem_support_pure_iff] at hpure
                  obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hpure
                  exact ⟨hpen, hcons, hacc⟩
      · simp only [consDraftToExtractedInner, hcond, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hstep
        exact ⟨hpen, hcons, hacc⟩
    refine ⟨hinv_fn, ?_⟩
    simp only [jointH, drop, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
      consDraftToExtractedInner, ← hacc]
    by_cases hcond : req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.eval_runState, eval_voleithMemoizeProg,
        PMF.map, hbind_eq, hpure_eq, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨ok, roSt'⟩ => ?_)
      cases ok
      · simp [ProbOracleComp.runWith_pure, PMF.pure_bind, ← hacc]
      · dsimp only
        cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
        | issue wit =>
          have hrel : romDraftConservationRel com tag S bound
              ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
              (.issue wit) = false := rfl
          simp [hrel, ProbOracleComp.runWith_pure, PMF.pure_bind, ← hacc]
        | spend w =>
          simp only [draftEval, ite_true, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query]
          erw [run_draftIssuerOracle_spend]
          rw [hpre_eq w, hcond, Bool.true_and]
          cases hrel : romDraftConservationRel com tag S bound
              ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
              (.spend w)
          · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
            erw [ProbComp.eval_pure, PMF.pure_bind]
            simp [ProbOracleComp.runWith_pure, Prod.map, id_eq, ← hacc]
          · erw [ProbComp.eval_bind]
            simp only [Bool.not_true, Bool.and_false, Bool.not_false, PMF.bind_bind,
              PMF.pure_bind, Prod.map, id_eq]
            simp only [↓reduceIte, PMF.bind_bind]
            refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
            cases refund? with
            | none =>
              erw [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
              simp [← hacc]
            | some refund =>
              by_cases href : refund < bound
              · simp only [href, ↓reduceIte, Conservation.Request.signedMessage,
                  DraftSpendRequest.toSpendRequest, PMF.bind_bind, PMF.pure_bind]
                erw [ProbComp.eval_bind]
                simp only [PMF.bind_bind]
                refine congrArg (PMF.bind _) (funext fun σ => ?_)
                erw [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
                simp [romConservationToPublicQuery, List.map_append, ← hacc, hpen, hcons]
              · simp only [href, ↓reduceIte]
                erw [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
                simp [← hacc]
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      simp [PMF.map, PMF.pure_bind, ProbOracleComp.runWith_pure, ← hacc]
  have hinv_pres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (jointH q s).support → inv s' := by
    rintro q ⟨⟨roSt, sh⟩, ist⟩ hs a s' hmem
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO
    · exact (hAgreeStep ctx hint roSt sh ist hs).1 a s' hmem
    · exact (hIssueStep req roSt sh ist hs).1 a s' hmem
    · exact (hSpendStep req roSt sh ist hs).1 a s' hmem
    · simp only [jointH, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨⟨a', _⟩, _⟩, hstep, rfl, rfl, rfl⟩ := hmem
      simp only [consDraftToExtractedInner, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      obtain ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _, heq⟩, ⟨_, rfl, rfl⟩, rfl⟩ := hstep
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      exact hs
  have hmap_ext :
      (ProbOracleComp.runWith jointH (A keys.1) ((([], []), sh₀), ist₀)).map
          (Prod.map id drop) =
        ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys
            true)
          (A keys.1) (([], []), ⟨pst₀, [], [], []⟩) := by
    refine ProbOracleComp.runWith_map_state_of_invariant _ _ drop inv hinv_pres
      (fun q ⟨⟨roSt, sh⟩, ist⟩ hs => ?_) (A keys.1) ((([], []), sh₀), ist₀) ⟨rfl, rfl, rfl⟩
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO
    · exact (hAgreeStep ctx hint roSt sh ist hs).2
    · exact (hIssueStep req roSt sh ist hs).2
    · exact (hSpendStep req roSt sh ist hs).2
    · simp only [jointH, drop, romDraftUnflaggedStep, romDraftStepAux, romDraftServerStep,
        consDraftToExtractedInner, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.map, hbind_eq, hpure_eq, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind]
      erw [eval_voleithMemoizeProg]
      rfl
  have hrun' :
      ProbOracleComp.runWith draftEval
          (Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1))
            (A keys.1)).run (([], []), sh₀)) ist₀ =
        (ProbOracleComp.runWith jointH (A keys.1) ((([], []), sh₀), ist₀)).map
          fun (ctx, s) => (ctx, s.2) := by
    rw [ProbOracleComp.runWith_map]
    erw [hrun]
    simp only [jointH, StateT.run, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  erw [hrun']
  dsimp only [Function.comp_def]
  rw [PMF.bind_map, ← hmap_ext, PMF.map_comp]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind (ProbOracleComp.runWith jointH (A keys.1) ((([], []), sh₀), ist₀)))
    (funext fun ⟨ctx, ((roSt, sh), ist)⟩ => congrArg PMF.pure ?_)
  dsimp only [Function.comp_def, extractedDraftConservationAccept,
    Conservation.extractedConservationAccept, romDraftAcceptPred, drop]
  simp only [Prod.map, id_eq, List.map_map, Function.comp_def, List.map_id']
  rw [← romIssuedAmount_map, ← romGrantedRefund_map, ← romSpentDebit_map]

private theorem identicalUntilBad_romDraftStep {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (romDraftStepAux (comLen := comLen) (Seed := Seed) (IV := IV)
        expand decWit chalToIdx com tag S policy checkRel bound keys false))
      (OracleComp.withBadFlag (romDraftStepAux (comLen := comLen) (Seed := Seed) (IV := IV)
        expand decWit chalToIdx com tag S policy checkRel bound keys true))
      OracleComp.FlagBad := by
  classical
  have hne : ∀ {α β : Type} {x y : α} {s₁ s₂ : β}, ¬((x, (s₁, false)) = (y, (s₂, true))) :=
    fun h => Bool.false_ne_true (congrArg (fun z => z.2.2) h)
  have hbind_eq : ∀ {α β : Type} (m : PMF α) (k : α → PMF β), (m >>= k) = m.bind k :=
    fun _ _ => rfl
  have hpure_eq : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨roSt, srv⟩ a ⟨roSt', srv'⟩ => ?_
  rcases q with (⟨ctx, hint⟩ | req | req) | qRO
  · rfl
  · change Option Sig at a
    simp only [romDraftStepAux, romDraftServerStep]
    rcases srv.pending[req.ticket]? with _ | agreed
    · rfl
    · dsimp only
      by_cases hcond : req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), hbind_eq, hpure_eq, PMF.bind_bind]
        rw [PMF.bind_apply]
        refine tsum_congr fun ⟨ok, roSt_m⟩ => congrArg (_ * ·) ?_
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
        · cases hrel : romDraftConservationRel com tag S bound
              ⟨keys.1, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩
              (extractWitnessFromTrace expand decWit roSt.1 req.proof)
          · simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
            rw [PMF.bind_apply, PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false hne)]
            exact Eq.trans (tsum_congr fun σ => by
              simp only [PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
              tsum_zero
          · simp only [Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte, PMF.pure_bind]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
  · change Option (SpendReply Sig) at a
    simp only [romDraftStepAux, romDraftServerStep]
    by_cases hcond : req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hcond), hbind_eq, hpure_eq, PMF.bind_bind]
      rw [PMF.bind_apply]
      refine tsum_congr fun ⟨ok, roSt_m⟩ => congrArg (_ * ·) ?_
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      · cases hrel : romDraftConservationRel com tag S bound
            ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩
            (extractWitnessFromTrace expand decWit roSt.1 req.proof)
        · simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          rw [PMF.bind_apply, PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false hne)]
          refine Eq.trans (tsum_congr fun ⟨refund?, pst'⟩ =>
            mul_eq_zero_of_right _ ?_) tsum_zero
          cases refund? with
          | none =>
            exact PMF.pure_apply _ _ ▸ ite_eq_right_of_eq_false _ _ (eq_false hne)
          | some refund =>
            by_cases href : refund < bound
            · simp only [href, ↓reduceIte, PMF.bind_apply]
              exact Eq.trans (tsum_congr fun σ => by
                simp only [PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false hne),
                  mul_zero]) tsum_zero
            · simp only [href, ↓reduceIte]
              exact PMF.pure_apply _ _ ▸ ite_eq_right_of_eq_false _ _ (eq_false hne)
        · simp only [Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte, PMF.pure_bind]
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
  · rfl

private theorem romDraft_perKey_conservation_le {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com tag S bound) checkRel ε_rel)
    (keys : PK × SK) (pst₀ : PolicyState)
    (prog : ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) prog m_proof)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) prog Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) prog Q_FS) :
    ((ProbOracleComp.runWith
        (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys false)
        prog (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred) true ≤
      ((ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true)
          prog (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred) true +
        (voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel :
          ℝ≥0∞) := by
  have hdropRom := ProbOracleComp.runWith_withBadFlag_map_fst
    (romDraftStepAux expand decWit chalToIdx com tag S policy checkRel bound keys false)
    (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys false)
    (fun _ _ => rfl) prog (([], []), ⟨pst₀, [], [], []⟩) false
  have hdropExt := ProbOracleComp.runWith_withBadFlag_map_fst
    (romDraftStepAux expand decWit chalToIdx com tag S policy checkRel bound keys true)
    (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true)
    (fun _ _ => rfl) prog (([], []), ⟨pst₀, [], [], []⟩) false
  have hdiff := (identicalUntilBad_romDraftStep expand decWit chalToIdx com tag S policy checkRel
    bound keys).bind_apply_le prog ((([], []), ⟨pst₀, [], [], []⟩), false)
    (fun x => PMF.pure (romDraftAcceptPred (x.1, x.2.1))) true
  have hbad := draftToMV_runWith_bad_le expand decWit chalToIdx com tag S policy checkRel hSound
    keys pst₀ prog hm hleaf hfs
  have heq₁ :
      ((ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys false)
          prog (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred) true =
        ((ProbOracleComp.runWith
            (OracleComp.withBadFlag (romDraftStepAux expand decWit chalToIdx com tag S policy
              checkRel bound keys false))
            prog ((([], []), ⟨pst₀, [], [], []⟩), false)).bind
          fun x => PMF.pure (romDraftAcceptPred (x.1, x.2.1))) true := by
    rw [← hdropRom, PMF.map_comp]
    rfl
  have heq₂ :
      ((ProbOracleComp.runWith
          (romDraftUnflaggedStep expand decWit chalToIdx com tag S policy checkRel bound keys true)
          prog (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred) true =
        ((ProbOracleComp.runWith
            (OracleComp.withBadFlag (romDraftStepAux expand decWit chalToIdx com tag S policy
              checkRel bound keys true))
            prog ((([], []), ⟨pst₀, [], [], []⟩), false)).bind
          fun x => PMF.pure (romDraftAcceptPred (x.1, x.2.1))) true := by
    rw [← hdropExt, PMF.map_comp]
    rfl
  rw [heq₁]
  refine hdiff.trans ?_
  rw [← heq₂]
  exact add_le_add (le_refl _) hbad

/-- Concrete query-bounded reduction (not an asymptotic PPT certificate; #7068): winning
`romUnextractedDraftConservationExperiment` transfers straight-line via
`extractedDraftAdversaryOfROM` to `IssuerBridge.extractedDraftConservationExperiment` with loss at
most `voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel`, where
`m_proof` counts `.issue` and `.spend` queries (`romDraftVerifyCost`, charging `0` to
`.agreeIssue`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_extracted
    {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com tag S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx tag checkRel S policy bound
        A).succProbability ≤
      (extractedDraftConservationExperiment com tag S policy bound
        (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel :=
  bind_tsum_add_voleithKSBound_toNNReal _ _ (romDraftKeyPolDist S policy) _ _ _
    (fun kp => romDraft_perKey_conservation_le expand decWit chalToIdx com tag S policy checkRel
      hSound kp.1 kp.2 (A kp.1.1) (hm kp.1.1) (hleaf kp.1.1) (hfs kp.1.1))
    (romDraftStepAux_eval_rom expand decWit chalToIdx com tag S policy checkRel bound A)
    (romDraftStepAux_eval_ext expand decWit chalToIdx com tag S policy checkRel bound A)

/-- Concrete query-bounded unextracted ROM draft-issuer credit conservation at `tag = Prod.mk`:
composes `unextractedDraftConservationExperiment_succProbability_le_extracted` with
`IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
overspending by EUF-CMA against `targetForger`, commitment binding for `CS`, and `voleithKSBound`
(charging `m_proof` only on `.issue`/`.spend`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_prod_mk
    {d sdLen comLen rowLen : ℕ}
    {K PK SK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (S : Signature.Scheme PK SK (Commitment × ℕ) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com Prod.mk S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx Prod.mk checkRel S policy bound
        A).succProbability ≤
      (S.eufCmaExperiment
          (targetForger (Credit.target com Prod.mk)
            (Conservation.noteForger com Prod.mk S
              (bridgeAdversary com Prod.mk S policy bound
                (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))
          ).succProbability +
        (CS.bindingExperiment
          (Conservation.commitmentBindingReduction com S
            (bridgeAdversary com Prod.mk S policy bound
              (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
          ).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  refine (unextractedDraftConservationExperiment_succProbability_le_extracted expand decWit
    chalToIdx com Prod.mk S policy checkRel hSound A hm hleaf hfs).trans ?_
  exact add_le_add_left
    (extractedDraftConservationExperiment_succProbability_le_prod_mk com CS hverify S policy bound
      _) _

end Cslib.Crypto.AnonymousToken
