/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind

/-!
# Classical-ROM draft-issuer conservation via UOV hash-and-sign

Reduces the extracted-witness classical-ROM draft-issuer credit-conservation game
(`romDraftExtractedConservationExperiment`, combining `IssuerPolicy` (`agreeIssue`, `chooseRefund`),
`(V4)` range checks `< bound`, and a shared lazy random oracle `ROMSignature.oracle`) to
`UOV.HashAndSign.romExtractedConservationExperiment` via `romDraftBridgeAdversary`, and specializes
to deterministic unsalted `UOV.HashAndSign.detScheme` and salted `UOV.HashAndSign.saltedScheme`
(`INV + PS_1 + PS + birthday/salt + CS.binding`).

## Scope and model boundaries

* **Extracted-witness classical-ROM model**: operates in the extracted-witness draft setting (no
  unextracted VOLEitH leaf extraction or QROM reduction); all bounds are concrete query-bounded
  `PMF`/`ProbOracleComp` inequalities parameterized by request count `q_R` and direct hash queries
  `q_H`, and no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068).
* **Query accounting (`romDraftRequestCost`, `romDraftDirectHashCost`)**: `.agreeIssue` calls
  make no signing or RO query and carry `0` cost, `.issue` checks the extracted commitment and signs
  without invoking `scheme.verify`, and only `.spend` calls execute `scheme.verify` against the RO;
  together `.issue` and `.spend` calls each count `1` toward `q_R` and up to `vQ` RO verification
  queries (`q_H + q_R * vQ`).

## Main definitions

* `ROMDraftExtractedAdversary`, `romDraftRequestCost`, `romDraftDirectHashCost`,
  `ROMDraftExtractedCallBounded`: adaptive adversary and query-budget predicates.
* `romDraftExtractedHandler`, `runROMDraftExtractedConservation`,
  `romDraftExtractedConservationExperiment`: lazy classical-ROM draft-issuer game at
  `tag = Prod.mk`.
* `romDraftBridgeAdversary`: simulation reduction to `UOV.HashAndSign.ROMExtractedAdversary`.

## Main results

* `romDraftBridgeAdversary_callBounded`: maps `ROMDraftExtractedCallBounded A q_R q_H` (with
  verification RO bound `vQ`) to `UOV.HashAndSign.ROMExtractedCallBounded ... q_R (q_H + q_R * vQ)`.
* `eval_romDraftExtractedConservationExperiment_eq`: exact law equality between
  `romDraftExtractedConservationExperiment` and `UOV.HashAndSign.romExtractedConservationExperiment`
  on `romDraftBridgeAdversary`.
* `romDraftExtractedConservation_detScheme_succProbability_le`,
  `romDraftExtractedConservation_saltedScheme_succProbability_le`: concrete classical-ROM
  draft-issuer conservation bounds with loss factor `q_H + 2 * q_R + 1` for
  `UOV.HashAndSign.detScheme` and `saltedScheme`.

## Implementation notes

Both the real lazy-ROM draft handler (`romDraftExtractedHandler`) and the reduction handler
(`romDraftBridgeHandler`) instantiate the shared parametric transition `romDraftStep`. The exact
distribution equivalence (`eval_romDraftExtractedConservationExperiment_eq`) couples the joint
execution (`romDraftJointStep`) to `romDraftExtractedHandler` via
`ProbOracleComp.runWith_map_state_extra_of_redundant`, using
`RandomOracle.mem_support_run_memoize_lookup` for verify-replay idempotence on `.spend` calls and
`runWith_norm`/`pmf_norm` for monadic normalization. Query preservation
(`romDraftBridgeAdversary_callBounded`) unifies request-count and direct-hash bounds through
`draftStepBridgeCost` and `isCostBounded_romDraftBridgeStep`.

## References

* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359][KosugeXagawa2022], Theorem 1 (p. 18; classical-ROM `INV + PS` bound)
  and Figure 4 (p. 10; preimage-sampling game `PS`).
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Issuance, Spending, and Parameters (`(V4)`
  range checks and out-of-band issuance/refund policy).
-/

public section

namespace Cslib.Crypto.AnonymousToken.DraftUOVBridge

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.IssuerBridge
open scoped BigOperators ENNReal NNReal

variable {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest
  IssueHint : Type}

/-! ### Adversary model and query-cost predicates -/

/-- Adaptive adversary against the classical-ROM draft-issuer VOLE-ACT conservation game:
receives `pk` and queries `DraftQuery` and the external random oracle `Query → Digest`. -/
abbrev ROMDraftExtractedAdversary
    (Nullifier Context Opening Commitment PK Sig Query Digest IssueHint : Type) :=
  PK → ProbOracleComp
    ((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint => draftReply Sig q) ⊕ₒ
      (fun _ : Query => Digest))
    Context

/-- Cost function counting draft issuance/spend requests (`.issue`, `.spend`) of a
`ROMDraftExtractedAdversary` (`0` for `.agreeIssue` and direct hash queries), defined via
`IssuerBridge.draftVerifyCost`. -/
@[expose] def romDraftRequestCost :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ :=
  Sum.elim IssuerBridge.draftVerifyCost (fun _ => 0)

/-- Cost function counting direct random-oracle queries (`.inr`) of a
`ROMDraftExtractedAdversary`. -/
@[expose] def romDraftDirectHashCost :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Separate draft-request (`q_R`) and direct random-oracle (`q_H`) call budgets for a
`ROMDraftExtractedAdversary`. -/
structure ROMDraftExtractedCallBounded
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    (q_R q_H : ℕ) : Prop where
  /-- Bound `q_R` on `.issue` and `.spend` draft requests (`.agreeIssue` and direct RO calls cost
  `0`). -/
  requestBounded : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) romDraftRequestCost) (A pk) q_R
  /-- Bound `q_H` on direct random-oracle queries. -/
  directHashBounded : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) romDraftDirectHashCost) (A pk) q_H

/-! ### Draft-issuer transition, lazy-ROM game, and bridge adversary -/

section DraftTransition

variable [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  (com : Nullifier → Context → ℕ → Opening → Commitment)

/-- Admissibility guard checked by the stateful draft-issuer spend endpoint prior to verification
and refund selection. -/
@[expose] def romDraftSpendPreCond (bound : ℕ)
    (req : DraftSpendRequest Nullifier Context Opening Commitment Sig)
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)) : Bool :=
  req.withinRange bound &&
    decide (com req.newNullifier req.ctx req.newCredit req.newOpening = req.changeCommitment) &&
    decide (req.oldCredit + req.oldRefund = req.newCredit + req.debit) &&
    !Conservation.hasSpentNullifier accepted req.ctx req.nullifier

/-- Parametric stateful transition for one draft-issuer or RO query, instantiated by both
`romDraftExtractedHandler` and `romDraftBridgeHandler`. -/
@[expose] def romDraftStep
    {M : Type → Type} [Monad M]
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (mSample : ∀ {α : Type}, ProbComp α → M α)
    (mVerify : Commitment × ℕ → Sig → M Bool)
    (mSign : Conservation.Request Nullifier Context Opening Commitment Sig → M (Option Sig))
    (mHash : Query → M Digest)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (st : IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    M ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState) :=
  match q with
  | .inl (.agreeIssue ctx hint) => do
      let (amt?, pst') ← mSample ((policy.agreeIssue ctx hint).run st.policyState)
      pure (agreeIssueTransition ctx amt? pst' st)
  | .inl (.issue req) =>
      match acceptDraftIssue com bound req st with
      | none => pure (none, st)
      | some creq => do
          let sig? ← mSign creq
          match sig? with
          | none => pure (none, st)
          | some sig => pure (commitDraftIssue req.ticket creq sig st)
  | .inl (.spend req) =>
      if romDraftSpendPreCond com bound req st.accepted then do
        let ok ← mVerify
          (Credit.target com Prod.mk ⟨req.nullifier, req.ctx, req.oldCredit, req.oldRefund⟩
            req.oldOpening)
          req.signature
        if ok then do
          let (refund?, pst') ← mSample
            ((policy.chooseRefund req.ctx req.nullifier req.debit
              req.changeCommitment).run st.policyState)
          let st₁ := { st with policyState := pst' }
          match acceptedSpendRefund bound refund? with
          | none => pure (none, st₁)
          | some refund => do
              let creq : Conservation.Request Nullifier Context Opening Commitment Sig :=
                .spend (req.toSpendRequest refund)
              let sig? ← mSign creq
              match sig? with
              | none => pure (none, st₁)
              | some sig => pure (commitDraftSpend refund creq sig st₁)
        else
          pure (none, st)
      else
        pure (none, st)
  | .inr x => mHash x >>= fun d => pure (d, st)

variable (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (bound : ℕ)

section LazyROM

variable [DecidableEq Query] [Fintype Digest] [Nonempty Digest]

/-- Lazy-ROM draft-issuer handler combining `IssuerPolicy` (`agreeIssue`, `chooseRefund`) and `(V4)`
range checks (`< bound`) with a shared `ROMSignature.Scheme` at `tag = Prod.mk`. -/
@[expose] noncomputable def romDraftExtractedHandler (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (st : List (Query × Digest) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    PMF ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        (List (Query × Digest) ×
          IssuerState Nullifier Context Opening Commitment Sig PolicyState)) :=
  ((romDraftStep (M := StateT (List (Query × Digest)) PMF) com policy bound
      (fun p => StateT.lift (ProbComp.eval p))
      (fun tgt sig =>
        OracleComp.interpret (ROMSignature.oracle Digest) (scheme.verify keys.1 tgt sig))
      (fun creq => do
        let coins ← StateT.lift (scheme.signCoins keys.2 (creq.signedMessage Prod.mk))
        let sig ← OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (creq.signedMessage Prod.mk) coins)
        pure (some sig))
      (fun x => ROMSignature.oracle Digest x) q st.2).run st.1).map
    fun ((reply, ist'), cache') => (reply, (cache', ist'))

/-- Execute `A` in the lazy classical-ROM draft-issuer VOLE-ACT conservation game. -/
@[expose] noncomputable def runROMDraftExtractedConservation
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    PMF (Context × List (Query × Digest) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) := do
  let keys ← scheme.keyGen
  let pst₀ ← ProbComp.eval policy.init
  ProbOracleComp.runWith (romDraftExtractedHandler com scheme policy bound keys) (A keys.1)
    ([], ⟨pst₀, [], [], []⟩)

/-- Classical-ROM draft-issuer VOLE-ACT credit-conservation experiment at `tag = Prod.mk`. -/
@[expose] noncomputable def romDraftExtractedConservationExperiment
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    PMF Bool :=
  (runROMDraftExtractedConservation com scheme policy bound A).map fun (targetCtx, _, ist) =>
    decide (Conservation.issuedAmount ist.accepted targetCtx +
      Conservation.grantedRefund ist.accepted targetCtx <
      Conservation.spentDebit ist.accepted targetCtx)

end LazyROM

private abbrev romDraftBridgeHandler (pk : PK) :
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query) →
      StateT (IssuerState Nullifier Context Opening Commitment Sig PolicyState)
        (ProbOracleComp
          ((fun _ : Conservation.Request Nullifier Context Opening Commitment Sig =>
            Option Sig) ⊕ₒ (fun _ : Query => Digest)))
        (((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
            draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) :=
  romDraftStep com policy bound
    ProbOracleComp.sample
    (fun tgt sig => OracleComp.interpret (fun x => ProbOracleComp.query (Sum.inr x))
      (scheme.verify pk tgt sig))
    (fun creq => ProbOracleComp.query (Sum.inl creq))
    (fun x => ProbOracleComp.query (Sum.inr x))

/-- Explicit reduction from a draft-issuer classical-ROM adversary
`ROMDraftExtractedAdversary` to `UOV.HashAndSign.ROMExtractedAdversary`. Simulates `agreeIssue`,
`chooseRefund`, and `(V4)` range checks locally, pre-evaluates `(V1)` via the shared ROM oracle
before refund selection, and forwards accepted `Conservation.Request` calls to the underlying
`UOV.HashAndSign.romExtractedIssuerHandler`. -/
@[expose] def romDraftBridgeAdversary
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    UOV.HashAndSign.ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query
      Digest := fun pk => do
  let pst₀ ← ProbOracleComp.sample policy.init
  let st₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState := ⟨pst₀, [], [], []⟩
  let (ctx, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (romDraftStep com policy bound
        ProbOracleComp.sample
        (fun tgt sig => OracleComp.interpret (fun x => ProbOracleComp.query (Sum.inr x))
          (scheme.verify pk tgt sig))
        (fun creq => ProbOracleComp.query (Sum.inl creq))
        (fun x => ProbOracleComp.query (Sum.inr x))))
    (A pk)).run st₀
  return ctx

/-! ### Simulation equivalence and query preservation -/

section SimulationProofs

variable [DecidableEq Query] [Fintype Digest] [Nonempty Digest]

private theorem runWith_romExtracted_verify {α : Type} (keys : PK × SK)
    (prog : OracleComp (fun _ : Query => Digest) α)
    (cache : List (Query × Digest))
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig)) :
    ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x)) prog) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest) prog).run cache).map
        fun (res, cache') => (res, (cache', accepted)) := by
  induction prog generalizing cache with
  | pure b => simp [runWith_norm]
  | liftBind x k ih =>
    change ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
        (OracleComp.interpret (fun x => ProbOracleComp.query (.inr x))
          (OracleComp.query x >>= k)) (cache, accepted) =
      ((OracleComp.interpret (ROMSignature.oracle Digest)
          (OracleComp.query x >>= k)).run cache).map fun (res, cache') => (res, (cache', accepted))
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    simp only [UOV.HashAndSign.romExtractedIssuerHandler, pmf_norm, PMF.map]
    refine congrArg (PMF.bind ((ROMSignature.oracle Digest x).run cache)) (funext fun p => ?_)
    rcases p with ⟨d, cache₁⟩
    simpa [StateT.run, PMF.map, Function.comp_def] using ih d cache₁

private noncomputable def romDraftJointStep (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (s : IssuerState Nullifier Context Opening Commitment Sig PolicyState ×
      (List (Query × Digest) ×
        List (Conservation.Request Nullifier Context Opening Commitment Sig))) :
    PMF
      ((((fun q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint =>
          draftReply Sig q) ⊕ₒ
          (fun _ : Query => Digest)) q) ×
        (IssuerState Nullifier Context Opening Commitment Sig PolicyState ×
          (List (Query × Digest) ×
            List (Conservation.Request Nullifier Context Opening Commitment Sig)))) :=
  (ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
    (romDraftBridgeHandler com scheme policy bound keys.1 q s.1) s.2).map
    fun ((a, b), c) => (a, b, c)

/-- One joint step of the bridge and the UOV issuer tracks the extracted handler's state together
with the UOV issuer's copy of the accepted requests. -/
private theorem romDraftJointStep_map_state (keys : PK × SK)
    (q : DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (cache : List (Query × Digest))
    (accepted : List (Conservation.Request Nullifier Context Opening Commitment Sig))
    (hinv : accepted = ist.accepted) :
    (romDraftJointStep com scheme policy bound keys q (ist, cache, accepted)).map
        (fun (a, ist', cache', accepted') => (a, (cache', ist'), accepted')) =
      (romDraftExtractedHandler com scheme policy bound keys q (cache, ist)).map
        (fun (a, t) => (a, t, t.2.accepted)) := by
  subst hinv
  rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
    simp only [romDraftJointStep, romDraftBridgeHandler, romDraftExtractedHandler, romDraftStep] <;>
    dsimp only [OracleSpec.sum, draftReply]
  · -- `.agreeIssue`: both sides sample `policy.agreeIssue` and update `pending`.
    simp only [runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
    cases amt? <;> simp [agreeIssueTransition, runWith_norm, pmf_norm]
  · -- `.issue`: if `acceptDraftIssue` succeeds, the UOV issuer re-checks commitment opening `hir`.
    rcases hacc : acceptDraftIssue com bound req ist with _ | creq
    · simp [runWith_norm, pmf_norm]
    obtain ⟨agreed, -, hir, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
    simp only [runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    simp [UOV.HashAndSign.romExtractedIssuerHandler, hir, commitDraftIssue,
      Conservation.Request.signedMessage, PMF.map]
  · -- `.spend`: pre-verify via shared RO, then replay cached verification inside UOV issuer.
    split_ifs with hpre
    swap
    · simp [runWith_norm, pmf_norm]
    simp only [runWith_norm, pmf_norm, StateT.run_bind]
    rw [runWith_romExtracted_verify]
    simp only [PMF.map, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ok, cache₁⟩ hok => ?_
    cases ok
    · simp [runWith_norm, pmf_norm]
    simp only [↓reduceIte, runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
    refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
    rcases refund? with _ | refund
    · simp [acceptedSpendRefund, runWith_norm, pmf_norm]
    dsimp only [acceptedSpendRefund]
    split_ifs with href
    swap
    · simp [runWith_norm, pmf_norm]
    -- Cached RO verification replays deterministically to `(true, cache₁)`.
    obtain ⟨_, _, _, hreplay⟩ := RandomOracle.mem_support_run_memoize_lookup _ _ hok
    have hreplay' :
        (OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.verify keys.1
            (Credit.target com Prod.mk ⟨req.nullifier, req.ctx, req.oldCredit, req.oldRefund⟩
              req.oldOpening)
            req.signature)).run cache₁ = PMF.pure (true, cache₁) :=
      hreplay cache₁ fun _ _ h => h
    simp only [romDraftSpendPreCond, Bool.and_eq_true] at hpre
    simp only [runWith_norm, pmf_norm, UOV.HashAndSign.romExtractedIssuerHandler,
      DraftSpendRequest.toSpendRequest, Conservation.SpendRequest.inputNote]
    simp [hpre, hreplay', Conservation.Request.signedMessage, commitDraftSpend, PMF.map]
  · -- Direct RO query: forwarded identically to `ROMSignature.oracle`.
    simp [runWith_norm, pmf_norm, UOV.HashAndSign.romExtractedIssuerHandler, PMF.map]

end SimulationProofs

private def draftStepBridgeCost (cReq cHash vCost : ℕ) :
    DraftQuery Nullifier Context Opening Commitment Sig IssueHint ⊕ Query → ℕ
  | .inl (.agreeIssue _ _) => 0
  | .inl (.issue _) => cReq
  | .inl (.spend _) => vCost + cReq
  | .inr _ => cHash

private theorem isCostBounded_romDraftBridgeStep (pk : PK)
    {cTgt : Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ}
    {cReq cHash vCost : ℕ}
    (hcReq : ∀ creq, cTgt (.inl creq) = cReq)
    (hcHash : ∀ x, cTgt (.inr x) = cHash)
    (hVerify : ∀ m sig, IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (OracleComp.interpret (fun x => ProbOracleComp.query
        (spec := (fun _ : Conservation.Request Nullifier Context Opening Commitment Sig =>
          Option Sig) ⊕ₒ (fun _ : Query => Digest)) (.inr x))
        (scheme.verify pk m sig)) vCost)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {Q : ℕ}
    (hA : IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost cReq cHash vCost)) (A pk) Q) :
    IsCostBounded (Sum.elim (fun _ => 0) cTgt)
      (romDraftBridgeAdversary com scheme policy bound A pk)
      Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun pst₀ =>
    (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_) hA
      (⟨pst₀, [], [], []⟩ :
        IssuerState Nullifier Context Opening Commitment Sig PolicyState)).bind_pure
  rcases q with (⟨ctx, hint⟩ | req | req) | x <;>
    simp only [StateT.run, romDraftStep, draftStepBridgeCost]
  · -- `.agreeIssue`: policy sampling only (`0` cost).
    refine ProbOracleComp.isCostBounded_sample_bind fun ⟨amt?, _⟩ => ?_
    cases amt? <;> exact .pure _ 0
  · -- `.issue`: at most one forwarded `Conservation.Request` (`cReq`).
    cases acceptDraftIssue com bound req st with
    | none => exact .pure _ cReq
    | some creq =>
      refine ((ProbOracleComp.isCostBounded_query cTgt (.inl creq)).mono
        (hcReq creq).le).bind_zero_right fun sig? => ?_
      cases sig? <;> exact .pure _ 0
  · -- `.spend`: verification (`vCost`) followed by at most one forwarded spend (`cReq`).
    split_ifs
    · refine (hVerify _ req.signature).bind fun ok => ?_
      split_ifs
      · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨refund?, _⟩ => ?_
        cases refund? with
        | none => exact .pure _ cReq
        | some refund =>
          dsimp only [acceptedSpendRefund]
          split_ifs
          · refine ((ProbOracleComp.isCostBounded_query cTgt
              (.inl (Conservation.Request.spend (req.toSpendRequest refund)))).mono
              (hcReq _).le).bind_zero_right fun sig? => ?_
            cases sig? <;> exact .pure _ 0
          · exact .pure _ cReq
      · exact .pure _ cReq
    · exact .pure _ (vCost + cReq)
  · -- Direct RO query (`cHash`).
    exact ((ProbOracleComp.isCostBounded_query cTgt (.inr x)).mono (hcHash x).le).bind_pure

/-- Query preservation for `romDraftBridgeAdversary`: maps `ROMDraftExtractedCallBounded A q_R q_H`
together with verification RO bound `vQ` to `UOV.HashAndSign.ROMExtractedCallBounded ... q_R
(q_H + q_R * vQ)`. -/
theorem romDraftBridgeAdversary_callBounded
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint)
    {q_R q_H vQ : ℕ}
    (hA : ROMDraftExtractedCallBounded A q_R q_H)
    (hver : ∀ pk m sig, (scheme.verify pk m sig).IsQueryBounded vQ) :
    UOV.HashAndSign.ROMExtractedCallBounded
      (romDraftBridgeAdversary com scheme policy bound A) q_R (q_H + q_R * vQ) := by
  intro pk
  refine ⟨?_, ?_⟩
  · -- Draft request budget `q_R`: verification queries cost `0` toward `romRequestCost`.
    have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 1 0 0)) (A pk) q_R :=
      (hA.requestBounded pk).of_le fun q => by
        rcases q with k | ((⟨_, _⟩ | _ | _) | _) <;>
          simp [romDraftRequestCost, IssuerBridge.draftVerifyCost, draftStepBridgeCost]
    exact isCostBounded_romDraftBridgeStep com scheme policy bound pk
      (fun _ => rfl) (fun _ => rfl)
      (fun m sig => by
        induction (scheme.verify pk m sig) with
        | pure b => exact OracleComp.IsCostBounded.pure b 0
        | liftBind x k ih =>
          exact OracleComp.IsCostBounded.liftBind_iff.mpr
            ⟨by simp [UOV.HashAndSign.romRequestCost], fun d => ih d⟩)
      A hIn
  · -- Direct hash budget `q_H + q_R * vQ`: each `.spend` adds up to `vQ` RO queries.
    have hscale :
        IsCostBounded (fun x => Sum.elim (fun _ => 0) romDraftRequestCost x * vQ) (A pk)
          (q_R * vQ) :=
      (hA.requestBounded pk).mul_of_le fun _ => le_rfl
    have hIn :
        IsCostBounded (Sum.elim (fun _ => 0) (draftStepBridgeCost 0 1 vQ)) (A pk)
          (q_H + q_R * vQ) :=
      ((hA.directHashBounded pk).add hscale).of_le fun q => by
        rcases q with k | ((⟨_, _⟩ | _ | _) | _) <;>
          simp [romDraftDirectHashCost, romDraftRequestCost, IssuerBridge.draftVerifyCost,
            draftStepBridgeCost]
    exact isCostBounded_romDraftBridgeStep com scheme policy bound pk
      (fun _ => rfl) (fun _ => rfl)
      (fun m sig => (hver pk m sig).interpret fun x =>
        ProbOracleComp.isCostBounded_query UOV.HashAndSign.romDirectHashCost (.inr x))
      A hIn

/-- Exact experiment equivalence between `romDraftExtractedConservationExperiment` and
`UOV.HashAndSign.romExtractedConservationExperiment` applied to `romDraftBridgeAdversary`:
relies on `ProbOracleComp.runWith_map_state_extra_of_redundant` and `ROMSignature.oracle`
verify-replay idempotence. -/
theorem eval_romDraftExtractedConservationExperiment_eq
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    romDraftExtractedConservationExperiment com scheme policy bound A =
      UOV.HashAndSign.romExtractedConservationExperiment com scheme
        (romDraftBridgeAdversary com scheme policy bound A) := by
  -- Step 1: couple `(targetCtx, accepted)` traces across both games via `romDraftJointStep`.
  have htrace :
      (runROMDraftExtractedConservation com scheme policy bound A).map
          (fun (ctx, _, ist) => (ctx, ist.accepted)) =
        (UOV.HashAndSign.runROMExtractedConservation com scheme
          (romDraftBridgeAdversary com scheme policy bound A)).map
          (fun (ctx, _, accepted) => (ctx, accepted)) := by
    simp only [runROMDraftExtractedConservation, UOV.HashAndSign.runROMExtractedConservation,
      romDraftBridgeAdversary, pmf_norm, PMF.map_bind]
    refine congrArg (PMF.bind scheme.keyGen) (funext fun keys => ?_)
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind (ProbComp.eval policy.init)) (funext fun pst₀ => ?_)
    let ist₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState :=
      ⟨pst₀, [], [], []⟩
    let joint := ProbOracleComp.runWith
      (romDraftJointStep com scheme policy bound keys) (A keys.1) (ist₀, ([], []))
    -- Left side: drop redundant `accepted` copy using `romDraftJointStep_map_state`.
    have hlhs :
        (ProbOracleComp.runWith (romDraftExtractedHandler com scheme policy bound keys)
            (A keys.1) ([], ist₀)).map (fun (ctx, _, ist) => (ctx, ist.accepted)) =
          joint.map fun (ctx, _, _, accepted) => (ctx, accepted) := by
      have h := congrArg (PMF.map fun (ctx, _, accepted) => (ctx, accepted))
        (ProbOracleComp.runWith_map_state_extra_of_redundant
          (romDraftJointStep com scheme policy bound keys)
          (romDraftExtractedHandler com scheme policy bound keys)
          (fun (ist, cache, _) => (cache, ist))
          (fun (_, _, accepted) => accepted)
          (fun t => t.2.accepted)
          (fun q ⟨ist, cache, accepted⟩ =>
            romDraftJointStep_map_state com scheme policy bound keys q ist cache accepted)
          (A keys.1) (ist₀, ([], [])) rfl)
      rw [PMF.map_comp, PMF.map_comp] at h
      exact h.symm
    -- Right side: collapse nested `runWith` + `run_interpret` into `joint`.
    have hrhs :
        ((ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
            (do
              let (ctx, _) ← (OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (romDraftBridgeHandler com scheme policy bound keys.1))
                (A keys.1)).run ist₀
              pure ctx) ([], [])).map fun (ctx, _, accepted) => (ctx, accepted)) =
          joint.map fun (ctx, _, _, accepted) => (ctx, accepted) := by
      rw [ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_run_interpret
          (romDraftBridgeHandler com scheme policy bound keys.1)
          (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
          (A keys.1) ist₀ ([], [])]
      change (((ProbOracleComp.runWith (romDraftJointStep com scheme policy bound keys)
          (A keys.1) (ist₀, ([], []))).map fun (a, b, c) => ((a, b), c)).bind fun ((ctx, _), s) =>
          ProbOracleComp.runWith (UOV.HashAndSign.romExtractedIssuerHandler com scheme keys)
            (pure ctx) s).map (fun (ctx, _, accepted) => (ctx, accepted)) = _
      simp only [runWith_norm, pmf_norm, PMF.map]
      rfl
    dsimp only [Function.comp_def]
    rw [hlhs, hrhs]
  -- Step 2: apply the conservation win predicate to both equal trace distributions.
  have h1 := congrArg (PMF.map fun (targetCtx, accepted) =>
    decide (Conservation.issuedAmount accepted targetCtx +
      Conservation.grantedRefund accepted targetCtx <
      Conservation.spentDebit accepted targetCtx)) htrace
  simpa only [romDraftExtractedConservationExperiment,
    UOV.HashAndSign.romExtractedConservationExperiment, PMF.map_comp, Function.comp_def] using h1

end DraftTransition

/-! ### UOV hash-and-sign specializations (`detScheme` and `saltedScheme`) -/

section UOVSpecializations

variable {K Target Preimage : Type}
  [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
  [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
  (com : Nullifier → Context → ℕ → Opening → Commitment)
  (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
  (hCS : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
  (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (bound : ℕ)
include hCS

/-- Draft-issuer classical-ROM VOLE-ACT credit conservation for deterministic unsalted
hash-and-sign `UOV.HashAndSign.detScheme sys` over `IssuerPolicy`, `(V4)` range checks `bound`,
and commitment scheme `CS` matching `com` (original to this library): combines
`eval_romDraftExtractedConservationExperiment_eq` and `romDraftBridgeAdversary_callBounded`
(`vQ = 1`) with
`UOV.HashAndSign.romExtractedConservationExperiment_detScheme_succProbability_le`. Here the
target/PS₁ loss factor `q_H + q_R + q_R + 1` is one more than the direct-hash budget of
`UOV.HashAndSign.romTargetForger` run on `romDraftBridgeAdversary`: `q_H` for the adversary's own RO
queries; `q_R` for the bridge's verification of each `.spend` before refund selection
(`romDraftBridgeAdversary_callBounded`, `vQ = 1`); a second `q_R` for the target issuer's
verification of the forwarded spend (`UOV.HashAndSign.romTargetForger_callBounded`), which repeats
the bridge's queries against the cache but is still counted by the call bound; and `1` for the final
verification of the forgery. Signing requests are counted by `q_R` in the `PS` and collision terms,
not in this factor; no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068). -/
theorem romDraftExtractedConservation_detScheme_succProbability_le
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        ((Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.detInverter sys (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  policy bound A)))).succProbability +
          (UOV.HashAndSign.psExperimentReal sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A)))
              ).advantage
            (UOV.HashAndSign.psExperimentSim sys
              (UOV.HashAndSign.detPSOneDistinguisher sys (q_H + q_R + q_R)
                (UOV.HashAndSign.romTargetForger com
                  (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                  (romDraftBridgeAdversary com
                    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A))))) +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.detPSDistinguisher sys
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
              (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
                policy bound A)))) +
      ((q_R + (q_H + q_R + q_R)).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (UOV.HashAndSign.detCommitmentBindingReduction com sys
          (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
            policy bound A))).succProbability := by
  rw [eval_romDraftExtractedConservationExperiment_eq]
  have hcb := romDraftBridgeAdversary_callBounded com
    (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys) policy bound A hA
    (UOV.HashAndSign.detScheme_verify_isQueryBounded sys)
  simpa only [mul_one, Nat.cast_add, add_assoc] using
    UOV.HashAndSign.romExtractedConservationExperiment_detScheme_succProbability_le com CS hCS sys
      (romDraftBridgeAdversary com (UOV.HashAndSign.detScheme (M := Commitment × ℕ) sys)
        policy bound A)
      hcb

/-- Draft-issuer classical-ROM VOLE-ACT credit conservation for salted hash-and-sign
`UOV.HashAndSign.saltedScheme sys Salt` over `IssuerPolicy`, `(V4)` range checks `bound`, and
commitment scheme `CS` matching `com` (original to this library): combines
`eval_romDraftExtractedConservationExperiment_eq` and `romDraftBridgeAdversary_callBounded`
(`vQ = 1`) with
`UOV.HashAndSign.romExtractedConservationExperiment_saltedScheme_succProbability_le`. Here the
target loss factor `q_H + q_R + q_R + 1` is one more than the direct-hash budget of
`UOV.HashAndSign.romTargetForger` run on `romDraftBridgeAdversary`: `q_H` for the adversary's own RO
queries; `q_R` for the bridge's verification of each `.spend` before refund selection
(`romDraftBridgeAdversary_callBounded`, `vQ = 1`); a second `q_R` for the target issuer's
verification of the forwarded spend (`UOV.HashAndSign.romTargetForger_callBounded`), which repeats
the bridge's queries against the cache but is still counted by the call bound; and `1` for the final
verification of the forgery. Signing requests are counted by `q_R` in the `PS` and collision terms,
not in this factor; no runtime certificate is claimed for `romDraftBridgeAdversary` (#7068). -/
theorem romDraftExtractedConservation_saltedScheme_succProbability_le {Salt : Type}
    [DecidableEq Salt] [Fintype Salt] [Inhabited Salt]
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target IssueHint)
    {q_R q_H : ℕ} (hA : ROMDraftExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com
          (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A) ≤
      (q_H + q_R + q_R + 1 : ℝ≥0) *
        (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (UOV.HashAndSign.saltedInverter sys Salt (q_H + q_R + q_R)
              (UOV.HashAndSign.romTargetForger com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
                (romDraftBridgeAdversary com
                  (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                  A)))).succProbability +
      (UOV.HashAndSign.psExperimentReal sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))).advantage
        (UOV.HashAndSign.psExperimentSim sys
          (UOV.HashAndSign.saltedPSDistinguisher sys Salt
            (UOV.HashAndSign.romTargetForger com
              (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt)
              (romDraftBridgeAdversary com
                (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
                A)))) +
      ((q_R * (q_H + q_R + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ +
      (CS.bindingExperiment
        (UOV.HashAndSign.saltedCommitmentBindingReduction com sys
          (romDraftBridgeAdversary com
            (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound
            A))).succProbability := by
  rw [eval_romDraftExtractedConservationExperiment_eq]
  have hcb := romDraftBridgeAdversary_callBounded com
    (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A hA
    (UOV.HashAndSign.saltedScheme_verify_isQueryBounded (Salt := Salt) sys)
  simpa only [mul_one, Nat.cast_add, add_assoc] using
    UOV.HashAndSign.romExtractedConservationExperiment_saltedScheme_succProbability_le com CS hCS
      sys (romDraftBridgeAdversary com
        (UOV.HashAndSign.saltedScheme (M := Commitment × ℕ) sys Salt) policy bound A)
      hcb

end UOVSpecializations

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
