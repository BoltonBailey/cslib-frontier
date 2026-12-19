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
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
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

/-- Uniform word realization of `DraftUOVBridge.romDraftBridgeAdversary`. -/
def romDraftBridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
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
  unfold romDraftBridgeAdversaryWord
  refine isOraclePPT_draftBridge_of_step (encOp := encBool) hpolicy hA
    (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound) ?_ ?_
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
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] at hqdec
      case agreeIssue ctx hint =>
        simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq] at hres
        exact bridge_agreeIssue_support C hpolicy n keys pst₀ k hk st hpstLen hpendMem hckLen
          hqdec hres
      case issue ireq =>
        simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq] at hres
        exact bridge_issueBranch_support false B n keys pst₀ k st hpendMem hkeep hqdec bound hres
      case spend sreq =>
        simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq,
          romDraftSpendBranchWord] at hres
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
            · exact bridge_spendSomeStep false B n keys pst₀ k st sreq refund pst' hqdec bound hres
                hgrow hout hkeep'
          · exact hkeep
        · supp_cases hres [OracleComp.support]
          exact hkeep
    · simp only [romDraftBridgeHandlerWord, hOp, ↓reduceIte] at hres
      supp_cases hres [OracleComp.support]
      exact hkeep

end PPTProof

/-! ### Exact PMF law equalities and asymptotic classical-ROM draft-issuer conservation -/

section LawEqualities

private noncomputable def wordRomExtractedOuter {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (List (List Bool × Digest) × List DraftWordReq) PMF (List Bool) :=
  fun q => ProbOracleComp.runWith
    (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
      (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys)
    (if q.1 = true then ⇑digestEncoding <$> ProbOracleComp.query (Sum.inr q.2)
     else ⇑(encSilentOption encBits) <$>
       ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode q.2)))

private noncomputable def romDraftBridgeWordJoint {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (DraftBridgeState PolicyState × (List (List Bool × Digest) × List DraftWordReq))
        PMF (List Bool) :=
  fun q state =>
    (ProbOracleComp.runWith (wordRomExtractedOuter digestEncoding scheme com n ck keys)
      (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
        n (encWordPair (keys.1, ck)) q state.1)
      state.2).map fun ((a, b), c) => (a, b, c)

private noncomputable def romDraftWordExtractedOracle {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (List (List Bool × Digest) × DraftBridgeState PolicyState) PMF (List Bool) :=
  fun q => ProbOracleComp.runWith
    (romDraftExtractedHandler (com n ck)
      (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
      (policy.policy n ck) (bound n) keys)
    (if q.1 = true then ⇑digestEncoding <$> ProbOracleComp.query (Sum.inr q.2)
     else encDraftReplyFor (draftQueryDecoder.decode q.2) <$>
       ProbOracleComp.query (Sum.inl (draftQueryDecoder.decode q.2)))

private theorem runWith_certifyWordQuery_rom {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {digestEncoding : Digest ↪ List Bool}
    {scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {ck : List Bool} {keys : List Bool × SK}
    (hsigLen : ∀ msg coins, coins ∈ (scheme.signCoins keys.2 msg).support →
      ∀ (dCache : List (List Bool × Digest)) sig dCache',
        (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 msg coins)).run dCache).support →
        sig.length ≤ sigBound n msg.length)
    {creq : DraftWordReq} {noneReply : List Bool} {rejSt : DraftBridgeState PolicyState}
    {commit : List Bool → List Bool × DraftBridgeState PolicyState}
    {cache : List (List Bool × Digest)}
    (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [creq])
    (hstep : UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys (.inl creq)
        (cache, rejSt.accepted) =
      ((scheme.signCoins keys.2
          (Conservation.wordTag (creq.signedMessage Prod.mk).1
            (creq.signedMessage Prod.mk).2)).bind fun coins =>
        ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2
            (Conservation.wordTag (creq.signedMessage Prod.mk).1
              (creq.signedMessage Prod.mk).2) coins)).run cache).map
          fun (sig, cache') => (some sig, cache', rejSt.accepted ++ [creq]))) :
    (ProbOracleComp.runWith (wordRomExtractedOuter digestEncoding scheme com n ck keys)
      (certifyWordQuery false sigBound n
        (Conservation.wordTag (creq.signedMessage Prod.mk).1 (creq.signedMessage Prod.mk).2)
        creq noneReply rejSt commit) (cache, rejSt.accepted)).map
        (fun ((a, st'), cache', acc') => (a, (cache', st'), acc')) =
      ((scheme.signCoins keys.2
          (Conservation.wordTag (creq.signedMessage Prod.mk).1
            (creq.signedMessage Prod.mk).2)).bind fun coins =>
        ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2
            (Conservation.wordTag (creq.signedMessage Prod.mk).1
              (creq.signedMessage Prod.mk).2) coins)).run cache).map
          fun (sig, cache') =>
            ((commit sig).1, (cache', (commit sig).2), (commit sig).2.accepted)) := by
  simp only [certifyWordQuery, wordRomExtractedOuter, Bool.false_eq_true, ↓reduceIte,
    runWith_norm, pmf_norm, PMF.map]
  rw [Conservation.wordRequestDecoder.decode_enc, hstep]
  simp only [pmf_norm, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
    PMF.bind_congr_on_support _ _ _ fun ⟨sig, cache'⟩ hsig => ?_
  have hlen := hsigLen _ coins hcoins cache sig cache' hsig
  rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
    List.take_of_length_le (by simpa [encBits_apply] using hlen),
    ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc, hacc]

private theorem verify_run_of_mem_support_memoize {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (pk m sig : List Bool)
    (hverify : scheme.verify pk m sig = (do
      let d ← OracleComp.query (verifyQuery n pk m sig)
      pure (verifyCheck n pk m sig (digestEncoding d))))
    {cache cache₁ : List (List Bool × Digest)} {d : Digest}
    (hd : (d, cache₁) ∈ ((ROMSignature.oracle Digest (verifyQuery n pk m sig)).run cache).support)
    (hok : verifyCheck n pk m sig (digestEncoding d) = true) :
    (OracleComp.interpret (ROMSignature.oracle Digest)
      (scheme.verify pk m sig)).run cache₁ = PMF.pure (true, cache₁) := by
  have hlk := (@RandomOracle.mem_support_memoize_lookup (List Bool) Digest
    instBEqOfDecidableEq _ (fun _ => PMF.uniformOfFintype Digest) _ _ _ _ hd).1
  simp only [hverify, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, ROMSignature.oracle]
  dsimp only [StateT.run]
  rw [@Cslib.memoize_of_some _ _ _ _ instBEqOfDecidableEq _ _ cache₁ d hlk]
  simp [hok, PMF.pure_bind]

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
  rw [← eval_romDraftExtractedConservationExperiment_eq (com n ck)
    (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
    (policy.policy n ck) (bound n) (A.toTyped digestEncoding n ck)]
  simp only [UOV.HashAndSign.romExtractedConservationExperiment,
    romDraftExtractedConservationExperiment, UOV.HashAndSign.runROMExtractedConservation,
    runROMDraftExtractedConservation, UOV.HashAndSign.WordROMExtractedAdversary.toTyped,
    WordROMDraftExtractedAdversary.toTyped, romDraftBridgeAdversaryWord,
    wordPairDecoder.decode_enc, PMF.map_bind, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
  simp only [PMF.map_bind, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  let ist₀ : DraftBridgeState PolicyState := ⟨pst₀, [], [], []⟩
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_run_interpret]
  have hsim := ProbOracleComp.runWith_map_state_extra_of_redundant
    (romDraftBridgeWordJoint digestEncoding scheme com verifyQuery verifyCheck sigBound
      digestBound policy bound n ck keys)
    (romDraftWordExtractedOracle digestEncoding scheme com policy bound n ck keys)
    (fun (ist, cache, _) => (cache, ist)) (fun (_, _, acc) => acc) (fun t => t.2.accepted)
    (fun q ⟨ist, cache, acc⟩ hstate => ?_) (A n (encWordPair (keys.1, ck))) (ist₀, ([], [])) rfl
  · have hmap := congrArg (PMF.map fun (ctx, _, acc) => decide (Conservation.issuedAmount acc ctx +
      Conservation.grantedRefund acc ctx < Conservation.spentDebit acc ctx)) hsim
    unfold romDraftBridgeWordJoint wordRomExtractedOuter romDraftWordExtractedOracle at hmap
    simpa only [StateT.run, runWith_norm, pmf_norm, PMF.map, Function.comp_def] using hmap
  · dsimp only at hstate
    subst hstate
    rcases q with ⟨_ | _, word⟩
    · dsimp only [romDraftBridgeWordJoint, romDraftWordExtractedOracle]
      simp only [romDraftBridgeHandlerWord, romDraftExtractedHandler, romDraftStep,
        Bool.false_eq_true, ↓reduceIte, wordPairDecoder.decode_enc, runWith_norm, pmf_norm,
        PMF.map_comp, Function.comp_def, Prod.map, id_eq]
      cases hq : draftQueryDecoder.decode word with
      | agreeIssue ctx hint =>
        simp only [draftReply, encDraftReplyFor, runWith_norm, pmf_norm, StateT.run_bind,
          StateT.run_lift, PMF.map]
        refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
        cases amt? <;> simp [agreeIssueTransition, runWith_norm, pmf_norm]
      | issue ireq =>
        dsimp only [draftReply, issueBranchHandler]
        cases hacc : acceptDraftIssue (com n ck) (bound n) ireq ist with
        | none => simp [encDraftReplyFor, runWith_norm, pmf_norm]
        | some creq =>
          obtain ⟨agreed, -, hcomEq, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
          simpa only [encDraftReplyFor, UOV.HashAndSign.pairROMScheme,
            Conservation.Request.signedMessage, commitDraftIssue, runWith_norm, pmf_norm,
            StateT.run_bind, StateT.run_pure, StateT.run_lift, PMF.map, Function.comp_def] using
            runWith_certifyWordQuery_rom (hsigLen keys.1 keys.2 hkeys) (fun _ => rfl)
              (by simp [UOV.HashAndSign.romExtractedIssuerHandler, UOV.HashAndSign.pairROMScheme,
                Conservation.Request.signedMessage, hcomEq, PMF.map, Function.comp_def])
      | spend sreq =>
        dsimp only [draftReply, romDraftSpendBranchWord]
        split_ifs with hpre
        swap
        · simp [encDraftReplyFor, runWith_norm, pmf_norm]
        simp only [UOV.HashAndSign.pairROMScheme, Credit.target, hverify,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, wordRomExtractedOuter, ↓reduceIte,
          UOV.HashAndSign.romExtractedIssuerHandler, runWith_norm, pmf_norm, PMF.map]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨d, cache₁⟩ hd => ?_
        rw [List.take_of_length_le (hdigestLen d)]
        cases hok : verifyCheck n keys.1
            (Conservation.wordTag
              (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening)
              sreq.oldRefund) sreq.signature (digestEncoding d)
        · simp [encDraftReplyFor, runWith_norm, pmf_norm]
        · simp only [↓reduceIte, runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
          refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
          rcases refund? with _ | refund
          · simp [acceptedSpendRefund, encDraftReplyFor, runWith_norm, pmf_norm]
          · dsimp only [acceptedSpendRefund]
            split_ifs with href
            swap
            · simp [encDraftReplyFor, runWith_norm, pmf_norm]
            have hreplay' := verify_run_of_mem_support_memoize digestEncoding scheme verifyQuery
              verifyCheck n keys.1 _ sreq.signature (hverify _ _ _) hd hok
            simp only [romDraftSpendPreCond, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hpre
            simpa only [encDraftReplyFor, UOV.HashAndSign.pairROMScheme,
              Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
              Conservation.SpendRequest.inputNote, commitDraftSpend, runWith_norm, pmf_norm,
              StateT.run_bind, StateT.run_pure, StateT.run_lift, PMF.map, Function.comp_def] using
              runWith_certifyWordQuery_rom (hsigLen keys.1 keys.2 hkeys) (fun _ => rfl)
                (by simp [UOV.HashAndSign.romExtractedIssuerHandler,
                  UOV.HashAndSign.pairROMScheme, Credit.target,
                  Conservation.Request.signedMessage, Conservation.SpendRequest.inputNote,
                  hpre.1.1.2, hpre.1.2, hpre.2, hreplay', PMF.map, Function.comp_def])
    · dsimp only [romDraftBridgeWordJoint, romDraftWordExtractedOracle]
      simp only [romDraftBridgeHandlerWord, romDraftExtractedHandler, romDraftStep,
        wordRomExtractedOuter, UOV.HashAndSign.romExtractedIssuerHandler, ↓reduceIte,
        StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨d, cache'⟩ _ => ?_
      rw [List.take_of_length_le (hdigestLen d)]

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
