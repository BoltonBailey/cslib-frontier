/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime.Core
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time classical-ROM draft-issuer UOV bridge witnesses

Certifies the classical-ROM draft-issuer simulation reduction
`Cslib.Crypto.AnonymousToken.DraftUOVBridge.romDraftBridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/DraftUOVBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing its reduction-witness gap (#7068):

* `WordROMDraftExtractedAdversary` and `WordROMDraftExtractedAdversary.toTyped`: word-level
  adversary querying encoded `DraftQuery` words (channel `false`) and direct random-oracle words
  (channel `true`), lifted to `ROMDraftExtractedAdversary`.
* `romDraftBridgeHandlerWord`, `romDraftBridgeAdversaryWord`, and
  `isOraclePPT_romDraftBridgeAdversaryWord`: uniform strict oracle-PPT realization of
  `romDraftBridgeAdversary` into `UOV.HashAndSign.WordROMExtractedAdversary`, parameterized by
  signature and digest length bounds (`sigBound`, `digestBound`) and the single-query ROM verifier
  decomposition `(verifyQuery, verifyCheck)`.
* `eval_romDraftBridgeAdversaryWord_eq` and `eval_romDraftExtractedConservationWordGame_eq`:
  exact `PMF` law equalities linking `romDraftBridgeAdversaryWord` to `romDraftBridgeAdversary`
  and `romDraftExtractedConservationWordGame` to `UOV.HashAndSign.romExtractedConservationWordGame`.
* `negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable` and
  `negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`:
  word-level classical-ROM draft-issuer credit conservation for deterministic unsalted and salted
  hash-and-sign trapdoor signatures (`wordDetScheme`, `wordSaltedScheme`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.DraftUOVBridge

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.IssuerBridge
open Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev DraftBridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

private abbrev DraftWordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-! ### Word adversary, word-level bridge handler, and reduction program -/

/-- Word-level adversary against the classical-ROM draft-issuer VOLE-ACT conservation game:
channel `false` submits encoded `DraftQuery` words, channel `true` submits direct random-oracle
word queries, and the adversary outputs a target context bit string. -/
abbrev WordROMDraftExtractedAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Bool (List Bool)

/-- Lift a `WordROMDraftExtractedAdversary` at security parameter `n` and commitment key `ck` to
a typed `ROMDraftExtractedAdversary` over bit-string tokens and RO queries with digest type
`Digest`. -/
@[expose] def WordROMDraftExtractedAdversary.toTyped (A : WordROMDraftExtractedAdversary)
    {Digest : Type} (digestEncoding : Digest ↪ List Bool) (n : ℕ) (ck : List Bool) :
    ROMDraftExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) Digest (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun (op, word) =>
        if op then
          ⇑digestEncoding <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inr word)
        else
          let q := draftQueryDecoder.decode word
          encDraftReplyFor q <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inl q))
      (A n (encWordPair (spk, ck)))

/-- Spend branch of `romDraftBridgeHandlerWord`: check `romDraftSpendPreCond`, pre-verify via the
shared RO channel `true` using `(verifyQuery, verifyCheck)`, sample `policy.chooseRefund`, enforce
`refund < bound n`, and forward accepted spends through `certifyWordQuery false`. -/
private def romDraftSpendBranchWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if romDraftSpendPreCond (com n ck) (bound n) sreq st.accepted then do
    let tgtCom := com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening
    let m₁ := Conservation.wordTag tgtCom sreq.oldRefund
    let qWord := verifyQuery n spk m₁ sreq.signature
    let yWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
    if verifyCheck n spk m₁ sreq.signature yWord then do
      let res ← ProbOracleComp.sample
        (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
          sreq.changeCommitment).run st.policyState)
      let st' := { st with policyState := res.2 }
      match res.1 with
      | none => pure (encSilentOption encSpendReply none, st')
      | some refund =>
          if refund < bound n then
            let creq := Conservation.Request.spend (sreq.toSpendRequest refund)
            certifyWordQuery false sigBound n (Conservation.wordTag sreq.changeCommitment refund)
              creq (encSilentOption encSpendReply none) st' fun sig =>
                (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                  { st' with accepted := st'.accepted ++ [creq] })
          else
            pure (encSilentOption encSpendReply none, st')
    else
      pure (encSilentOption encSpendReply none, st)
  else
    pure (encSilentOption encSpendReply none, st)

/-- Stateful handler for `romDraftBridgeAdversaryWord`: forwards direct RO queries on channel
`true` with `digestBound n` truncation, simulates `policy`, tickets, `(V4)` range checks, and
pre-refund RO verification on channel `false`, and forwards accepted `Conservation.Request` calls
with `1 + sigBound n tgt.length` truncation. -/
private def romDraftBridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Bool × List Bool)
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if req.1 then do
    let yWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, req.2)
    pure (yWord, st)
  else
    let (spk, ck) := wordPairDecoder.decode keys
    match draftQueryDecoder.decode req.2 with
    | .agreeIssue ctx hint =>
        (fun res =>
          match res.1 with
          | none => (encSilentOption encIssueAgreement none, { st with policyState := res.2 })
          | some amt =>
              (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
                { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
          <$> ProbOracleComp.sample (((policy.policy n ck).agreeIssue ctx hint).run st.policyState)
    | .issue ireq =>
        issueBranchHandler false sigBound com Conservation.wordTag bound n ck ireq st
    | .spend sreq =>
        romDraftSpendBranchWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n spk ck sreq st

/-- Verification-only `ROMSignature.Scheme` supplying `(verifyQuery, verifyCheck)` to
`DraftUOVBridge.romDraftBridgeAdversary`, which never invokes `keyGen`, `signCoins`, or `sign`. -/
private noncomputable def wordDraftVerifyScheme
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (n : ℕ) :
    ROMSignature.Scheme (List Bool) Unit (List Bool × ℕ) (List Bool) (List Bool) (List Bool) where
  keyGen := PMF.pure ([], ())
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign _ _ _ := pure []
  verify pk tgt sig := do
    let y ← OracleComp.query (verifyQuery n pk (Conservation.wordTag tgt.1 tgt.2) sig)
    pure (verifyCheck n pk (Conservation.wordTag tgt.1 tgt.2) sig y)

/-- Executable word-level implementation of `romDraftBridgeAdversaryWord` used to certify
`IsOraclePPT`. -/
private def romDraftBridgeAdversaryWordImpl {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) : UOV.HashAndSign.WordROMExtractedAdversary :=
  fun n keys => do
    let ck := (wordPairDecoder.decode keys).2
    let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
    let st₀ :
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState :=
      ⟨pst₀, [], [], []⟩
    let result ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n keys))
      (A n keys)).run st₀
    return result.1

/-- Uniform word realization of `DraftUOVBridge.romDraftBridgeAdversary`: wraps
`DraftUOVBridge.romDraftBridgeAdversary` directly over `wordDraftVerifyScheme` with
`sigBound`/`digestBound` reply truncation on the two word oracle channels. -/
noncomputable def romDraftBridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) : UOV.HashAndSign.WordROMExtractedAdversary :=
  fun n keys =>
    let (spk, ck) := wordPairDecoder.decode keys
    ProbOracleComp.simulate
      (fun q : DraftWordReq ⊕ List Bool =>
        match q with
        | .inl creq =>
            let tgt := Conservation.wordTag (creq.signedMessage Prod.mk).1
              (creq.signedMessage Prod.mk).2
            (Decoder.option Decoder.bits).decode <$>
              (List.take (1 + sigBound n tgt.length) <$>
                ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                  (false, Conservation.encWordRequest creq))
        | .inr qWord =>
            List.take (digestBound n) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord))
      (romDraftBridgeAdversary (com n ck)
        (wordDraftVerifyScheme verifyQuery verifyCheck n)
        (policy.policy n ck) (bound n)
        (fun _ =>
          ProbOracleComp.simulate
            (fun (op, word) =>
              if op then
                ProbOracleComp.query
                  (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
                    (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
                    (fun _ : List Bool => List Bool))
                  (.inr word)
              else
                let q := draftQueryDecoder.decode word
                encDraftReplyFor q <$> ProbOracleComp.query
                  (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
                    (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
                    (fun _ : List Bool => List Bool))
                  (.inl q))
            (A n keys))
        spk)

/-! ### Uniform strict oracle-PPT certificate -/

section PPTProof

attribute [local fun_prop] computableInPolyTime_toSpendRequest computableInPolyTime_requestSpend

private theorem computableInPolyTime_romDraftSpendPreCond {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (bound : ℕ → ℕ)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × DraftBridgeState PolicyState) ×
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        romDraftSpendPreCond (com p.1.1.1.1 p.1.1.1.2) (bound p.1.1.1.1) p.2 p.1.2.accepted)
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest)
      encBool := by
  have hcom' := UOV.HashAndSign.computableInPolyTime_com_prod hcom
  have hspent := Conservation.computableInPolyTime_hasSpentNullifier
  dsimp only [romDraftSpendPreCond, DraftSpendRequest.withinRange]
  realize_ppt

private theorem isOraclePPTOn_romDraftSpendBranchWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨⟨n, ck⟩, spk⟩, st⟩, sreq⟩ =>
        romDraftSpendBranchWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n spk ck sreq st) := by
  have _ := computableInPolyTime_romDraftSpendPreCond (encP := encP) com bound hcom hbound
  have _ := UOV.HashAndSign.computableInPolyTime_com_prod hcom
  have _ := Conservation.computableInPolyTime_wordTag
  have _ := hpolicy.chooseRefund
  dsimp only [UOV.HashAndSign.encVerifyQueryInput, UOV.HashAndSign.encVerifyCheckInput] at hvq hvc
  realize_ppt [romDraftSpendBranchWord, certifyWordQuery]

private theorem isOraclePPTOn_romDraftBridgeHandlerWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput encBool (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
          caller.1 caller.2 req st) := by
  dsimp only [romDraftBridgeHandlerWord, encHandlerCall]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine isOraclePPTOn_draftQueryCases
    (q := fun p : (ℕ × List Bool) × (Bool × List Bool) × DraftBridgeState PolicyState =>
      draftQueryDecoder.decode p.2.1.2) ?_ ?_ ?_ ?_
  · fun_prop
  · have _ := hpolicy.agreeIssue
    realize_ppt
  · have _ := isOraclePPTOn_issueBranchHandler (encP := encP) sigBound com Conservation.wordTag
      bound false hsigBound hcom Conservation.computableInPolyTime_wordTag hbound
    realize_ppt
  · have _ := isOraclePPTOn_romDraftSpendBranchWord (encP := encP) hsigBound hdigestBound hcom
      hvq hvc hpolicy hbound
    realize_ppt

private theorem runWith_romDraftBridgeAdversaryWordImpl_eq {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) (n : ℕ) (keys : List Bool) {State : Type}
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle
        (romDraftBridgeAdversaryWordImpl sigBound digestBound com verifyQuery verifyCheck policy
          bound A n keys) s =
      ProbOracleComp.runWith oracle
        (romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
          bound A n keys) s := by
  simp only [romDraftBridgeAdversaryWordImpl, romDraftBridgeAdversaryWord, romDraftBridgeAdversary,
    ProbOracleComp.runWith_simulate, runWith_norm]
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  refine congrArg (PMF.bind · _) (congrArg (PMF.map _)
    (congrArg (fun f => ProbOracleComp.runWith f _ _) ?_))
  funext ⟨op, word⟩ ⟨ist, ext⟩
  cases op
  · simp only [romDraftBridgeHandlerWord, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, romDraftStep, StateT.run]
    cases draftQueryDecoder.decode word with
    | agreeIssue ctx hint =>
      simp only [draftReply, runWith_norm, pmf_norm, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨amt?, pst'⟩ _ => ?_
      cases amt? <;> simp [agreeIssueTransition, encDraftReplyFor, Prod.map]
    | issue ireq =>
      dsimp only [draftReply, issueBranchHandler]
      cases hacc : acceptDraftIssue (com n (wordPairDecoder.decode keys).2) (bound n) ireq ist with
      | none => simp [encDraftReplyFor, Prod.map, runWith_norm, pmf_norm]
      | some creq =>
        obtain ⟨agreed, -, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
        simp only [certifyWordQuery, Conservation.Request.signedMessage, commitDraftIssue,
          runWith_norm, pmf_norm, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨raw, _⟩ _ => ?_
        cases hdec : (Decoder.option Decoder.bits).decode
          (List.take (1 + sigBound n (Conservation.wordTag ireq.commitment 0).length) raw) <;>
          simp [hdec, encDraftReplyFor, Prod.map]
    | spend sreq =>
      dsimp only [draftReply, romDraftSpendBranchWord]
      split_ifs <;> try solve | simp [encDraftReplyFor, Prod.map, runWith_norm, pmf_norm]
      simp only [wordDraftVerifyScheme, Credit.target, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ext₁⟩ _ => ?_
      split_ifs <;> try solve | simp [encDraftReplyFor, Prod.map, runWith_norm, pmf_norm]
      simp only [runWith_norm, pmf_norm, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨refund?, pst'⟩ _ => ?_
      cases refund? with
      | none => simp [acceptedSpendRefund, encDraftReplyFor, Prod.map, runWith_norm, pmf_norm]
      | some refund =>
        dsimp only [acceptedSpendRefund]
        split_ifs <;> try solve | simp [encDraftReplyFor, Prod.map, runWith_norm, pmf_norm]
        simp only [certifyWordQuery, Conservation.Request.signedMessage,
          DraftSpendRequest.toSpendRequest, commitDraftSpend, runWith_norm, pmf_norm, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨raw, _⟩ _ => ?_
        cases hdec : (Decoder.option Decoder.bits).decode (List.take (1 + sigBound n
          (Conservation.wordTag sreq.changeCommitment refund).length) raw) <;>
          simp [hdec, encDraftReplyFor, Prod.map]
  · simp only [StateT.run, romDraftBridgeHandlerWord, romDraftStep, ↓reduceIte,
      runWith_norm, pmf_norm]

/-- `romDraftBridgeAdversaryWord` is uniform strict oracle PPT whenever `sigBound`, `digestBound`,
`com`, `verifyQuery`, `verifyCheck`, `policy`, `bound`, and `A` are efficient. -/
theorem isOraclePPT_romDraftBridgeAdversaryWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : WordROMDraftExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
        bound A) := by
  refine (isOraclePPT_draftBridge_of_step (encOp := encBool) hpolicy hA
    (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound)
    ?_ ?_).congr fun n keys _ oracle s =>
      runWith_romDraftBridgeAdversaryWordImpl_eq sigBound digestBound com verifyQuery verifyCheck
        policy bound A n keys oracle s
  · have _ := isOraclePPTOn_romDraftBridgeHandlerWord (encP := encP) hsigBound hdigestBound hcom
      hvq hvc hpolicy hbound
    realize_ppt
  · intro C hkeysBound hdecBound n keys pst₀ k req st hk hreqLen ⟨hpstLen, hpendMem⟩ res hres
    let B := C.consts
    have hkeep : B.inv encP ((n, keys), pst₀) (k + 1) st ∧
        (encIssuerState encP st).length ≤
          (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀) :=
      ⟨⟨(hpstLen.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)).trans_eq
          (congrArg ((encP pst₀).length + ·) (Nat.add_one_mul k _).symm), hpendMem⟩,
        Nat.le_add_right _ _⟩
    cases hOp : req.1
    · obtain ⟨hckLen, hqdec⟩ := bridge_keys_query_bounds (encP := encP) B hkeysBound hdecBound
        n keys pst₀ req.2 hreqLen
      cases hq : draftQueryDecoder.decode req.2 <;>
        simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr,
          List.length_cons] at hqdec <;>
        simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq] at hres
      case agreeIssue ctx hint =>
        exact bridge_agreeIssue_support C hpolicy n keys pst₀ k hk st hpstLen hpendMem hckLen
          hqdec hres
      case issue ireq =>
        exact bridge_issueBranch_support false B n keys pst₀ k st hpendMem hkeep hqdec bound hres
      case spend sreq =>
        dsimp only [romDraftSpendBranchWord] at hres
        split_ifs at hres with hpre
        · supp_cases hres [OracleComp.support] with ⟨yWord, -, hres⟩
          rcases hres with ⟨_, polRes, hpolS, hres⟩ | ⟨_, rfl⟩
          · have hpol := (ProbOracleComp.support_sample _).subset hpolS
            obtain ⟨hgrow, hout, hkeep'⟩ := bridge_policyStep B C.hpgBound n keys pst₀ k hk st
              hpstLen hpendMem hckLen encRefundArgs _ polRes
              (by enc_len [encDraftSpendRequest_apply] at hqdec ⊢)
              (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol)
              (C.hrefundLen _ _ _ _ _ _ _ polRes hpol)
            rcases polRes with ⟨_ | refund, pst'⟩
            · supp_cases hres [OracleComp.support]
              exact hkeep'
            · exact bridge_spendSomeStep false B n keys pst₀ k st sreq refund pst' hqdec bound
                hres hgrow hout hkeep'
          · exact hkeep
        · supp_cases hres [OracleComp.support]
          exact hkeep
    · simp only [romDraftBridgeHandlerWord, hOp, ↓reduceIte] at hres
      supp_cases hres [OracleComp.support]
      exact hkeep

end PPTProof

/-! ### Exact PMF law equalities and asymptotic classical-ROM draft-issuer conservation -/

section LawEqualities

private theorem runWith_romExtracted_wordInl {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool) (keys : List Bool × SK)
    (hsigLen : ∀ msg coins, coins ∈ (scheme.signCoins keys.2 msg).support →
      ∀ (dCache : List (List Bool × Digest)) sig dCache',
        (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 msg coins)).run dCache).support →
        sig.length ≤ sigBound n msg.length)
    (creq : DraftWordReq) (s : List (List Bool × Digest) × List DraftWordReq) :
    (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys (.inl creq) s).map
        (fun (sig?, s') =>
          ((Decoder.option Decoder.bits).decode
            (List.take (1 + sigBound n
              (Conservation.wordTag (creq.signedMessage Prod.mk).1
                (creq.signedMessage Prod.mk).2).length)
              (encSilentOption encBits sig?)), s')) =
      UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys (.inl creq) s := by
  refine (PMF.map_congr_on_support _ _ id fun ⟨sig?, a⟩ hmem => ?_).trans (PMF.map_id _)
  dsimp only [id_eq]
  rw [Nat.add_comm 1, take_encSilentOption_of_le encBits fun sig h => ?_,
    (Decoder.option Decoder.bits).decode_enc]
  subst h
  rcases s with ⟨cache, accepted⟩
  cases creq with
  | issue ir =>
    simp only [UOV.HashAndSign.romExtractedIssuerHandler, UOV.HashAndSign.pairROMScheme,
      Conservation.Request.signedMessage, encBits_apply] at hmem ⊢
    split_ifs at hmem
    · supp_cases hmem with ⟨coins, hcoins, ⟨sig', cache'⟩, hsig, ⟨⟨rfl⟩, rfl⟩⟩
      exact hsigLen _ coins hcoins cache sig' cache' hsig
    · simp at hmem
  | spend sr =>
    simp only [UOV.HashAndSign.romExtractedIssuerHandler, UOV.HashAndSign.pairROMScheme,
      Conservation.Request.signedMessage, encBits_apply] at hmem ⊢
    split_ifs at hmem
    · supp_cases hmem with ⟨⟨ok, cache₁⟩, -, hmem⟩
      cases ok
      · simp at hmem
      · rcases hmem with ⟨-, coins, hcoins, ⟨sig', cache₂⟩, hsig, ⟨⟨rfl⟩, rfl⟩⟩ | ⟨hfalse, _⟩
        · exact hsigLen _ coins hcoins cache₁ sig' cache₂ hsig
        · exact False.elim (hfalse rfl)
    · simp at hmem

/-- Exact simulation equality at bit-string word instances: running
`UOV.HashAndSign.romExtractedConservationExperiment` on
`(romDraftBridgeAdversaryWord ... A).toTyped digestEncoding n ck` has the exact same `PMF` law as
running it on `DraftUOVBridge.romDraftBridgeAdversary ... (A.toTyped digestEncoding n ck)`,
whenever `scheme.verify` decomposes via `(verifyQuery, verifyCheck)` and `sigBound`/`digestBound`
upper-bound supported signature and digest word lengths. -/
theorem eval_romDraftBridgeAdversaryWord_eq {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool)
    (hverify : ∀ pk m sig,
      scheme.verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ scheme.keyGen.support →
      ∀ msg coins, coins ∈ (scheme.signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest)) sig dCache',
          (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
            (scheme.sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest, (digestEncoding d).length ≤ digestBound n)
    (A : WordROMDraftExtractedAdversary) :
    UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        ((romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
          bound A).toTyped digestEncoding n ck) =
      UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        (romDraftBridgeAdversary (com n ck)
          (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
          (policy.policy n ck) (bound n) (A.toTyped digestEncoding n ck)) := by
  simp only [UOV.HashAndSign.romExtractedConservationExperiment,
    UOV.HashAndSign.runROMExtractedConservation, UOV.HashAndSign.WordROMExtractedAdversary.toTyped,
    WordROMDraftExtractedAdversary.toTyped, romDraftBridgeAdversaryWord, romDraftBridgeAdversary,
    wordPairDecoder.decode_enc, PMF.map_bind, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [ProbOracleComp.runWith_simulate, runWith_norm, PMF.map_bind, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  refine congrArg (PMF.map _) (congrArg (fun f => ProbOracleComp.runWith f _ _) ?_)
  have hInl (creq : DraftWordReq) (ext : List (List Bool × Digest) × List DraftWordReq) :
      ProbOracleComp.runWith
          (fun q => ProbOracleComp.runWith
            (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
              (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys)
            (if q.1 = true then ⇑digestEncoding <$> ProbOracleComp.query (Sum.inr q.2)
            else ⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode q.2))))
          ((Decoder.option Decoder.bits).decode <$>
            (List.take (1 + sigBound n (Conservation.wordTag
              (creq.signedMessage Prod.mk).1 (creq.signedMessage Prod.mk).2).length) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                (false, Conservation.encWordRequest creq))) ext =
        UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
          (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys (.inl creq) ext := by
    simp only [runWith_norm, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.map_comp,
      Function.comp_def, Prod.map, id_eq]
    rw [Conservation.wordRequestDecoder.decode_enc]
    exact runWith_romExtracted_wordInl scheme com sigBound n ck keys
      (hsigLen keys.1 keys.2 hkeys) creq ext
  funext ⟨op, word⟩ ⟨ist, ext⟩
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, romDraftStep, StateT.run]
    cases draftQueryDecoder.decode word with
    | agreeIssue ctx hint => simp only [draftReply, runWith_norm, pmf_norm]
    | issue ireq =>
      refine congrArg (PMF.map _) (congrArg (PMF.map _) ?_)
      dsimp only [draftReply]
      cases acceptDraftIssue (com n ck) (bound n) ireq ist with
      | none => simp only [runWith_norm, pmf_norm]
      | some creq =>
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, hInl]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨sig?, _⟩ _ => ?_
        cases sig? <;> simp only [ProbOracleComp.runWith_pure]
    | spend sreq =>
      refine congrArg (PMF.map _) (congrArg (PMF.map _) ?_)
      dsimp only [draftReply]
      split_ifs
      · simp only [wordDraftVerifyScheme, UOV.HashAndSign.pairROMScheme, Credit.target, hverify,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          runWith_norm, ↓reduceIte, pmf_norm, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨d, ext₁⟩ _ => ?_
        rw [List.take_of_length_le (hdigestLen d)]
        split_ifs
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨refund?, pst'⟩, ext₂⟩ _ => ?_
          cases acceptedSpendRefund (bound n) refund? with
          | none => simp only [runWith_norm, pmf_norm]
          | some refund =>
            simp only [UOV.HashAndSign.pairROMScheme, hverify] at hInl
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, hInl]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨sig?, _⟩ _ => ?_
            cases sig? <;> simp only [ProbOracleComp.runWith_pure]
        · simp only [runWith_norm, pmf_norm]
      · simp only [runWith_norm, pmf_norm]
  · simp only [↓reduceIte, romDraftStep, StateT.run, runWith_norm, pmf_norm, PMF.map_comp,
      Function.comp_def, Prod.map, id_eq]
    refine PMF.map_congr_on_support _ _ _ fun ⟨d, ext'⟩ _ => ?_
    simp only [List.take_of_length_le (hdigestLen d)]

/-- Word-level classical-ROM draft-issuer VOLE-ACT credit-conservation game: samples commitment
key `ck ← BitString.sampleList n` and runs `romDraftExtractedConservationExperiment` under
`Conservation.wordNoteCom H n ck`, `UOV.HashAndSign.pairROMScheme (scheme n) wordTag`,
`policy.policy n ck`, `bound n`, and `A.toTyped (digestEncoding n) n ck`. -/
@[expose] noncomputable def romDraftExtractedConservationWordGame {SK PolicyState : Type}
    {Digest : ℕ → Type} [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) (n : ℕ) : PMF Bool := do
  let ck ← (BitString.sampleList n).eval
  romDraftExtractedConservationExperiment (Conservation.wordNoteCom H n ck)
    (UOV.HashAndSign.pairROMScheme (scheme n) Conservation.wordTag)
    (policy.policy n ck) (bound n) (A.toTyped (digestEncoding n) n ck)

/-- Exact `PMF` law equality equating `romDraftExtractedConservationWordGame` with
`UOV.HashAndSign.romExtractedConservationWordGame` running `romDraftBridgeAdversaryWord`. -/
theorem eval_romDraftExtractedConservationWordGame_eq {SK PolicyState : Type}
    {Digest : ℕ → Type} [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ)
    (hverify : ∀ pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest n, (digestEncoding n d).length ≤ digestBound n)
    (A : WordROMDraftExtractedAdversary) :
    romDraftExtractedConservationWordGame digestEncoding scheme H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame digestEncoding scheme H
        (romDraftBridgeAdversaryWord sigBound digestBound (Conservation.wordNoteCom H)
          verifyQuery verifyCheck policy bound A) n := by
  simp only [romDraftExtractedConservationWordGame,
    UOV.HashAndSign.romExtractedConservationWordGame, PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_romDraftExtractedConservationExperiment_eq]
  exact (eval_romDraftBridgeAdversaryWord_eq (digestEncoding n) (scheme n)
    (Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound digestBound policy bound n ck
    hverify hsigLen hdigestLen A).symm

/-- Word-level classical-ROM draft-issuer credit conservation for deterministic unsalted
hash-and-sign trapdoor signatures (`UOV.HashAndSign.wordDetScheme sys`): combines
`isOraclePPT_romDraftBridgeAdversaryWord`, `eval_romDraftExtractedConservationWordGame_eq`, and
`UOV.HashAndSign.negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`. -/
theorem negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : UOV.HashAndSign.WordTrapdoorPreimageSystem)
    (hPR : UOV.HashAndSign.WordPreimageResistant sys)
    (hPS : UOV.HashAndSign.WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordROMDraftExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H policy bound A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := UOV.HashAndSign.exists_wordDetScheme_sigBound sys
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    UOV.HashAndSign.computableInPolyTime_detVerifyQuery
    (UOV.HashAndSign.computableInPolyTime_detVerifyCheck sys)
    hpolicy hbound hA
  have hEq : ∀ n,
      romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H
        (romDraftBridgeAdversaryWord sigBound sys.targetLen (Conservation.wordNoteCom H)
          UOV.HashAndSign.detVerifyQuery (UOV.HashAndSign.detVerifyCheck sys) policy bound A) n :=
    fun n => eval_romDraftExtractedConservationWordGame_eq
      (fun n => encBitString (sys.targetLen n)) (UOV.HashAndSign.wordDetScheme sys) H
      UOV.HashAndSign.detVerifyQuery (UOV.HashAndSign.detVerifyCheck sys) sigBound sys.targetLen
      policy bound n (fun _ _ _ => rfl) (hsigLen n) (fun d => by simp [encBitString_apply]) A
  simpa only [hEq] using
    UOV.HashAndSign.negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable
      sys hPR hPS H hHPoly hCR _ hcert

/-- Word-level classical-ROM draft-issuer credit conservation for salted hash-and-sign trapdoor
signatures (`UOV.HashAndSign.wordSaltedScheme sys saltLen`): combines
`isOraclePPT_romDraftBridgeAdversaryWord`, `eval_romDraftExtractedConservationWordGame_eq`, and
`UOV.HashAndSign.negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`.
-/
theorem negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    (sys : UOV.HashAndSign.WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ saltLen n))
    (hPR : UOV.HashAndSign.WordPreimageResistant sys)
    (hPS : UOV.HashAndSign.WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordROMDraftExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H policy bound A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ :=
    UOV.HashAndSign.exists_wordSaltedScheme_sigBound sys hsaltLen
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    (UOV.HashAndSign.computableInPolyTime_saltedVerifyQuery hsaltLen)
    (UOV.HashAndSign.computableInPolyTime_saltedVerifyCheck sys hsaltLen)
    hpolicy hbound hA
  have hEq : ∀ n,
      romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H
        (romDraftBridgeAdversaryWord sigBound sys.targetLen (Conservation.wordNoteCom H)
          (UOV.HashAndSign.saltedVerifyQuery saltLen)
          (UOV.HashAndSign.saltedVerifyCheck sys saltLen) policy bound A) n :=
    fun n => eval_romDraftExtractedConservationWordGame_eq
      (fun n => encBitString (sys.targetLen n)) (UOV.HashAndSign.wordSaltedScheme sys saltLen) H
      (UOV.HashAndSign.saltedVerifyQuery saltLen)
      (UOV.HashAndSign.saltedVerifyCheck sys saltLen) sigBound sys.targetLen
      policy bound n
      (fun pk m sig => by
        dsimp only [UOV.HashAndSign.wordSaltedScheme, UOV.HashAndSign.saltedVerifyQuery,
          UOV.HashAndSign.saltedVerifyCheck, UOV.HashAndSign.decodeSaltedSig]
        rw [encBitString_apply,
          BitString.ofFn_ofList (UOV.HashAndSign.parseSaltedSigWord_length (saltLen n) sig)])
      (hsigLen n) (fun d => by simp [encBitString_apply]) A
  simpa only [hEq] using
    UOV.HashAndSign.negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
      sys saltLen hsaltLen hsaltNeg hPR hPS H hHPoly hCR _ hcert

end LawEqualities

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
