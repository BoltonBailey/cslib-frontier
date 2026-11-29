/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time draft-issuer bridge reduction witnesses for VOLE-ACT

This module certifies the stateful draft-issuer simulation reduction
`Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing the reduction-witness gap of `bridgeAdversary` (part of #7068)
without introducing any new hardness assumptions:

* `Cslib.Crypto.AnonymousToken.IssuerBridge.WordDraftAdversary`,
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy`, and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy.IsPPT`: word-level draft-style
  extracted adversaries and stateful probabilistic policies with additive per-call state-growth
  bounds.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversaryWord` and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.isOraclePPT_bridgeAdversaryWord`: uniform strict
  oracle-PPT realization of `IssuerBridge.bridgeAdversary`, using binary `(V4)` range checks
  (`bound` under `encNat`), external reply prefix truncation at `1 + sigBound n tgt.length`, and
  a query-capped state invariant derived from `A.query_bounds` (bounding agreed context lengths
  across subsequent `.issue` calls without capping `bridgeAdversaryWord` itself).
* `Cslib.Crypto.AnonymousToken.IssuerBridge.eval_bridgeAdversaryWord_eq` and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.eval_extractedDraftConservationWordGame_eq`: exact
  `PMF` law equalities linking `bridgeAdversaryWord` to `IssuerBridge.bridgeAdversary` and
  `extractedDraftConservationWordGame` to `Conservation.extractedConservationWordGame`.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.negligible_extractedDraftConservationWordGame`:
  word-level draft-issuer credit conservation derived directly from `S.EUFCMA` and
  `CollisionResistant H` via `Conservation.negligible_extractedConservationWordGame`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.IssuerBridge

open Probability Turing.MultiTapeTM

/-! ### Word encodings and total decoders -/

section Encodings

/-- Binary-amount encoding of `DraftIssueRequest` over bit-string words. -/
enc_structure encDraftIssueRequest :
    DraftIssueRequest (List Bool) (List Bool) (List Bool) where
  ticket : encNat, commitment : encBits, nullifier : encBits, opening : encBits

attribute [fun_prop] encDraftIssueRequest_ticket_polyTime encDraftIssueRequest_commitment_polyTime
  encDraftIssueRequest_nullifier_polyTime encDraftIssueRequest_opening_polyTime
  encDraftIssueRequest_mk_polyTime

/-- Binary-amount encoding of `DraftSpendRequest` over bit-string words. -/
enc_structure encDraftSpendRequest :
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, changeCommitment : encBits,
  oldCredit : encNat, oldOpening : encBits, oldRefund : encNat, signature : encBits,
  newNullifier : encBits, newCredit : encNat, newOpening : encBits

attribute [fun_prop] encDraftSpendRequest_ctx_polyTime encDraftSpendRequest_nullifier_polyTime
  encDraftSpendRequest_debit_polyTime encDraftSpendRequest_changeCommitment_polyTime
  encDraftSpendRequest_oldCredit_polyTime encDraftSpendRequest_oldOpening_polyTime
  encDraftSpendRequest_oldRefund_polyTime encDraftSpendRequest_signature_polyTime
  encDraftSpendRequest_newNullifier_polyTime encDraftSpendRequest_newCredit_polyTime
  encDraftSpendRequest_newOpening_polyTime encDraftSpendRequest_mk_polyTime

/-- Binary encoding of `IssueAgreement` (`ticket` and `amount` in `encNat`). -/
enc_structure encIssueAgreement : IssueAgreement where
  ticket : encNat, amount : encNat

attribute [fun_prop] encIssueAgreement_ticket_polyTime encIssueAgreement_amount_polyTime
  encIssueAgreement_mk_polyTime

/-- Binary-refund encoding of `SpendReply` over bit-string signatures. -/
enc_structure encSpendReply : SpendReply (List Bool) where
  refund : encNat, signature : encBits

attribute [fun_prop] encSpendReply_refund_polyTime encSpendReply_signature_polyTime
  encSpendReply_mk_polyTime

/-- Binary-amount encoding of server-side `AgreedTicket` over bit-string contexts. -/
enc_structure encAgreedTicket : AgreedTicket (List Bool) where
  ctx : encBits, amount : encNat

attribute [fun_prop] encAgreedTicket_ctx_polyTime encAgreedTicket_amount_polyTime
  encAgreedTicket_mk_polyTime

variable {PolicyState : Type}

/-- Encoding of `IssuerState` parameterized by a policy-state encoding `encP`. -/
enc_structure encIssuerState (encP : PolicyState ↪ List Bool) :
    IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState where
  policyState : encP, pending : (encList encAgreedTicket), consumed : (encList encNat),
  accepted : Conservation.encRequestLog

attribute [fun_prop] encIssuerState_policyState_polyTime encIssuerState_pending_polyTime
  encIssuerState_consumed_polyTime encIssuerState_accepted_polyTime encIssuerState_mk_polyTime

end Encodings

/-- Equivalence between `DraftQuery` and a nested sum for encoding and total decoding. -/
@[expose] def draftQueryEquiv :
    DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ≃
      (List Bool × List Bool) ⊕
        (DraftIssueRequest (List Bool) (List Bool) (List Bool) ⊕
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) where
  toFun
    | .agreeIssue ctx hint => .inl (ctx, hint)
    | .issue req => .inr (.inl req)
    | .spend req => .inr (.inr req)
  invFun
    | .inl p => .agreeIssue p.1 p.2
    | .inr (.inl req) => .issue req
    | .inr (.inr req) => .spend req
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with p | req | req <;> rfl

/-- Sum encoding of `DraftQuery` over bit-string words. -/
abbrev encDraftQuery :
    DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ↪
      List Bool :=
  draftQueryEquiv.toEmbedding.trans
    (encSum (encPair encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))

private theorem encDraftQuery_agreeIssue (ctx hint : List Bool) :
    encDraftQuery (.agreeIssue ctx hint) =
      encSum (encPair encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)
        (.inl (ctx, hint)) := rfl

private theorem encDraftQuery_issue (req : DraftIssueRequest (List Bool) (List Bool) (List Bool)) :
    encDraftQuery (.issue req) =
      encSum (encPair encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)
        (.inr (.inl req)) := rfl

private theorem encDraftQuery_spend
    (req : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    encDraftQuery (.spend req) =
      encSum (encPair encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)
        (.inr (.inr req)) := rfl

private theorem encWordRequest_issue
    (req : Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool)) :
    Conservation.encWordRequest (.issue req) =
      encSum Conservation.encIssueRequest Conservation.encSpendRequest (.inl req) := rfl

private theorem encWordRequest_spend
    (req : Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    Conservation.encWordRequest (.spend req) =
      encSum Conservation.encIssueRequest Conservation.encSpendRequest (.inr req) := rfl

private theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool)
    (l : List α) (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  rw [encList_append, encList_cons, encList_nil, List.append_nil]
  enc_len

/-- Total decoder for `encDraftIssueRequest`. -/
@[expose] def draftIssueRequestDecoder : Decoder encDraftIssueRequest :=
  (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))).map
    (fun (t, c, nf, op) => ⟨t, c, nf, op⟩)
    (fun r => (r.ticket, r.commitment, r.nullifier, r.opening))
    (fun _ => rfl)
    (fun (t, c, nf, op) => (encDraftIssueRequest_apply ⟨t, c, nf, op⟩).symm)

/-- Total decoder for `encDraftSpendRequest`. -/
@[expose] def draftSpendRequestDecoder : Decoder encDraftSpendRequest :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
          (Decoder.pair Decoder.nat Decoder.bits)))))))))).map
    (fun (ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no) =>
      ⟨ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no⟩)
    (fun s => (s.ctx, s.nullifier, s.debit, s.changeCommitment, s.oldCredit,
      s.oldOpening, s.oldRefund, s.signature, s.newNullifier, s.newCredit, s.newOpening))
    (fun _ => rfl)
    (fun (ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no) =>
      (encDraftSpendRequest_apply ⟨ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no⟩).symm)

/-- Total decoder for `encDraftQuery`. -/
@[expose] def draftQueryDecoder : Decoder encDraftQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum draftIssueRequestDecoder draftSpendRequestDecoder)).map
    draftQueryEquiv.symm draftQueryEquiv draftQueryEquiv.left_inv
    (fun s => by rcases s with p | req | req <;> rfl)

/-- Encode each dependent `draftReply` variant as an encoded option word. -/
@[expose] def encDraftReplyFor :
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      draftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encOption encIssueAgreement r
  | .issue _, r => encOption encBits r
  | .spend _, r => encOption encSpendReply r

/-! ### Word adversary, word issuer policy, and certified reduction program -/

/-- A word-level extracted draft-style VOLE-ACT adversary querying encoded `DraftQuery` words
and returning a target context bit string. -/
abbrev WordDraftAdversary := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- Interpret `A : WordDraftAdversary` as a typed `DraftAdversary` at `(n, ck)` using the total
decoder `draftQueryDecoder`. -/
@[expose] def WordDraftAdversary.toTyped (A : WordDraftAdversary) (n : ℕ) (ck : List Bool) :
    DraftAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := draftQueryDecoder.decode req.2
        encDraftReplyFor q <$> ProbOracleComp.query q)
      (A n (encWordPair (spk, ck)))

/-- Parameterized family of stateful draft issuer policies over bit-string words. -/
structure WordIssuerPolicy (PolicyState : Type) (encP : PolicyState ↪ List Bool) where
  /-- Policy at security parameter `n` and commitment key `ck`. -/
  policy : ℕ → List Bool →
    IssuerPolicy PolicyState (List Bool) (List Bool) (List Bool) (List Bool)

/-- Uniform strict PPT certificate for a `WordIssuerPolicy`, bundling additive per-call encoded
`PolicyState` growth bounded by `policyGrowth`. Because `policyGrowth n w` does not depend on
`ck` and the state-growth bounds quantify universally over `ck`, policies whose per-call state
growth depends on `ck` (such as copying `ck` into `PolicyState`) are excluded even if efficient.
-/
structure WordIssuerPolicy.IsPPT {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (W : WordIssuerPolicy PolicyState encP) (policyGrowth : ℕ → List Bool → ℕ) : Prop where
  /-- Initial policy state sampler is uniform strict PPT. -/
  init : IsPPTOn encParamInput encP (fun p => (W.policy p.1 p.2).init)
  /-- Initial-balance agreement is uniform strict PPT in `(n, ck, ctx, hint, pst)`. -/
  agreeIssue : IsPPTOn
    (encPair encParamInput (encPair (encPair encBits encBits) encP))
    (encPair (encOption encNat) encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, hint⟩, pst⟩ => ((W.policy n ck).agreeIssue ctx hint).run pst)
  /-- Spend-refund choice is uniform strict PPT in `(n, ck, ctx, nf, debit, cc, pst)`. -/
  chooseRefund : IsPPTOn
    (encPair encParamInput
      (encPair (encPair encBits (encPair encBits (encPair encNat encBits))) encP))
    (encPair (encOption encNat) encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, nf, debit, cc⟩, pst⟩ =>
      ((W.policy n ck).chooseRefund ctx nf debit cc).run pst)
  /-- Per-call encoded `PolicyState` growth allowance is polynomially bounded. -/
  policyGrowth_polyBounded :
    PolyBounded (fun p : ℕ × List Bool => (encParamInput p).length)
      (fun p => policyGrowth p.1 p.2)
  /-- Every `.agreeIssue` outcome grows `encP pst` by at most `policyGrowth n (ctx, hint)`. -/
  agreeIssue_state_le : ∀ n ck ctx hint pst res,
    res ∈ (ProbComp.eval (((W.policy n ck).agreeIssue ctx hint).run pst)).support →
      (encP res.2).length ≤ (encP pst).length +
        policyGrowth n (encPair encBits encBits (ctx, hint))
  /-- Every `.chooseRefund` outcome grows `encP pst` by at most
  `policyGrowth n (ctx, nf, debit, cc)`. -/
  chooseRefund_state_le : ∀ n ck ctx nf debit cc pst res,
    res ∈ (ProbComp.eval (((W.policy n ck).chooseRefund ctx nf debit cc).run pst)).support →
      (encP res.2).length ≤ (encP pst).length +
        policyGrowth n
          (encPair encBits (encPair encBits (encPair encNat encBits)) (ctx, nf, debit, cc))

private def issueBranchHandler {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    WordOracleComp Unit
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encOption encBits none, st)
  | some creq =>
      let tgt := tag ireq.commitment 0
      (fun raw =>
        match (Decoder.option Decoder.bits).decode raw with
        | none => (encOption encBits none, st)
        | some sig =>
            (encOption encBits (some sig),
              { st with
                consumed := ireq.ticket :: st.consumed,
                accepted := st.accepted ++ [creq] }))
        <$> (List.take (1 + sigBound n tgt.length) <$>
          ProbOracleComp.query ((), Conservation.encWordRequest creq))

private def spendBranchHandler {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    WordOracleComp Unit
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if acceptDraftSpendPre (com n ck) Prod.mk (Conservation.pairScheme S tag n) (bound n) spk st sreq
  then do
    let res ← ProbOracleComp.sample
      (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
        sreq.changeCommitment).run st.policyState)
    let st' := { st with policyState := res.2 }
    match res.1 with
    | none => pure (encOption encSpendReply none, st')
    | some refund =>
        if refund < bound n then
          let creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) :=
            .spend (sreq.toSpendRequest refund)
          let tgt := tag sreq.changeCommitment refund
          (fun raw =>
            match (Decoder.option Decoder.bits).decode raw with
            | none => (encOption encSpendReply none, st')
            | some sig =>
                (encOption encSpendReply (some ⟨refund, sig⟩),
                  { st' with accepted := st'.accepted ++ [creq] }))
            <$> (List.take (1 + sigBound n tgt.length) <$>
              ProbOracleComp.query ((), Conservation.encWordRequest creq))
        else
          pure (encOption encSpendReply none, st')
  else
    pure (encOption encSpendReply none, st)

/-- Stateful handler for `bridgeAdversaryWord`: executes policy state, ticket checks, `(V4)`
`< bound n` checks, and forwards accepted `.issue` / `.spend` requests to the external
`Conservation` word oracle with `1 + sigBound n tgt.length` prefix truncation. -/
def bridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    WordOracleComp Unit
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  let (spk, ck) := wordPairDecoder.decode keys
  match draftQueryDecoder.decode req.2 with
  | .agreeIssue ctx hint =>
      (fun res =>
        match res.1 with
        | none => (encOption encIssueAgreement none, { st with policyState := res.2 })
        | some amt =>
            (encOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
              { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
        <$> ProbOracleComp.sample (((policy.policy n ck).agreeIssue ctx hint).run st.policyState)
  | .issue ireq => issueBranchHandler sigBound com tag bound n ck ireq st
  | .spend sreq => spendBranchHandler sigBound com tag S policy bound n spk ck sreq st

/-- Uniform word realization of `IssuerBridge.bridgeAdversary`. -/
def bridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) : Conservation.WordExtractedAdversary := fun n keys => do
  let ck := (wordPairDecoder.decode keys).2
  let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
  let st₀ : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState :=
    ⟨pst₀, [], [], []⟩
  let result ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (bridgeHandlerWord sigBound com tag S policy bound n keys))
    (A n keys)).run st₀
  return result.1

/-! ### Polynomial-time and oracle-PPT certificates -/

private theorem computableInPolyTime_toSpendRequest :
    ComputableInPolyTime
      (fun p : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × ℕ =>
        p.1.toSpendRequest p.2)
      (encPair encDraftSpendRequest encNat) Conservation.encSpendRequest := by
  have h1 := ComputableInPolyTime.fst encDraftSpendRequest encNat
  have h2 := ComputableInPolyTime.snd encDraftSpendRequest encNat
  dsimp only [DraftSpendRequest.toSpendRequest]
  fun_prop

private theorem computableInPolyTime_acceptDraftIssue {PolicyState : Type}
    (encP : PolicyState ↪ List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool) =>
        acceptDraftIssue (com p.1.1.1 p.1.1.2) (bound p.1.1.1) p.2 p.1.2)
      (encPair (encPair encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encOption Conservation.encWordRequest) := by
  let EIn := encPair (encPair encParamInput (encIssuerState encP)) encDraftIssueRequest
  have hparam : ComputableInPolyTime (fun p => p.1.1) EIn encParamInput :=
    (ComputableInPolyTime.fst _ _).fst'
  have hst : ComputableInPolyTime (fun p => p.1.2) EIn (encIssuerState encP) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hireq : ComputableInPolyTime (fun p => p.2) EIn encDraftIssueRequest :=
    ComputableInPolyTime.snd _ _
  have hpend := encIssuerState_pending_polyTime encP hst
  have hlkp : ComputableInPolyTime (fun p => (p.1.2.pending.map some).getD p.2.ticket none)
      EIn (encOption encAgreedTicket) :=
    ComputableInPolyTime.listGetD_binary none
      (ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.optionSome encAgreedTicket).comp
          (ComputableInPolyTime.snd encBool encAgreedTicket))
        (ComputableInPolyTime.const true) hpend)
      (encDraftIssueRequest_ticket_polyTime hireq)
  have heqLkp (p : ((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool)) :
      p.1.2.pending[p.2.ticket]? = (p.1.2.pending.map some).getD p.2.ticket none := by
    by_cases hlt : p.2.ticket < p.1.2.pending.length
    · rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hlt]
      rfl
    · have hge : p.1.2.pending.length ≤ p.2.ticket := Nat.le_of_not_lt hlt
      rw [List.getElem?_eq_none hge, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using hge)]
      rfl
  have hlkp' : ComputableInPolyTime (fun p => p.1.2.pending[p.2.ticket]?)
      EIn (encOption encAgreedTicket) :=
    hlkp.of_enc_eq fun p => congrArg (encOption encAgreedTicket) (heqLkp p)
  let BodyTy :=
    (((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool)) ×
      AgreedTicket (List Bool)
  let EBody := encPair EIn encAgreedTicket
  have houter := ComputableInPolyTime.fst EIn encAgreedTicket
  have hag := ComputableInPolyTime.snd EIn encAgreedTicket
  have hticket : ComputableInPolyTime (fun q : BodyTy => q.1.2.ticket) EBody encNat :=
    encDraftIssueRequest_ticket_polyTime (hireq.comp houter)
  have hcons : ComputableInPolyTime (fun q : BodyTy => q.1.1.2.consumed) EBody (encList encNat) :=
    encIssuerState_consumed_polyTime encP (hst.comp houter)
  have hnotMem : ComputableInPolyTime (fun q : BodyTy => decide (q.1.2.ticket ∉ q.1.1.2.consumed))
      EBody encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hcons hticket)
  have hamt : ComputableInPolyTime (fun q : BodyTy => q.2.amount) EBody encNat :=
    encAgreedTicket_amount_polyTime hag
  have hpos : ComputableInPolyTime (fun q : BodyTy => decide (1 ≤ q.2.amount)) EBody encBool :=
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hamt).of_enc_eq
      fun _ => by simp [Nat.succ_le_iff]
  have hltB : ComputableInPolyTime
      (fun q : BodyTy => decide (q.2.amount < bound q.1.1.1.1)) EBody encBool :=
    ComputableInPolyTime.binary_lt' hamt (hbound.comp (hparam.comp houter).fst')
  have hcomVal : ComputableInPolyTime
      (fun q : BodyTy =>
        com q.1.1.1.1 q.1.1.1.2 q.1.2.nullifier q.2.ctx q.2.amount q.1.2.opening)
      EBody encBits :=
    hcom.comp ((hparam.comp houter).prod (Conservation.encComInput_mk_polyTime
      (encDraftIssueRequest_nullifier_polyTime (hireq.comp houter))
      (encAgreedTicket_ctx_polyTime hag) hamt
      (encDraftIssueRequest_opening_polyTime (hireq.comp houter))))
  have hcomEq : ComputableInPolyTime
      (fun q : BodyTy =>
        decide (com q.1.1.1.1 q.1.1.1.2 q.1.2.nullifier q.2.ctx q.2.amount q.1.2.opening =
          q.1.2.commitment))
      EBody encBool :=
    ComputableInPolyTime.decide_eq' hcomVal
      (encDraftIssueRequest_commitment_polyTime (hireq.comp houter))
  have hcond : ComputableInPolyTime
      (fun q : BodyTy =>
        decide (q.1.2.ticket ∉ q.1.1.2.consumed ∧ 1 ≤ q.2.amount ∧
          q.2.amount < bound q.1.1.1.1 ∧
          com q.1.1.1.1 q.1.1.1.2 q.1.2.nullifier q.2.ctx q.2.amount q.1.2.opening =
            q.1.2.commitment))
      EBody encBool := by
    have h1 := ComputableInPolyTime.bool_and.comp (hnotMem.prod
      (ComputableInPolyTime.bool_and.comp (hpos.prod
        (ComputableInPolyTime.bool_and.comp (hltB.prod hcomEq)))))
    exact h1.of_enc_eq fun q => by simp [Bool.decide_and]
  let bodyFn :
      (((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool)) →
        AgreedTicket (List Bool) →
        Option (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :=
    fun p agreed =>
      if p.2.ticket ∉ p.1.2.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound p.1.1.1 ∧
          com p.1.1.1 p.1.1.2 p.2.nullifier agreed.ctx agreed.amount p.2.opening =
            p.2.commitment then
        some (.issue ⟨agreed.ctx, agreed.amount, p.2.commitment, p.2.nullifier, p.2.opening⟩)
      else
        none
  have his : ComputableInPolyTime
      (fun q : BodyTy =>
        some (Conservation.Request.issue (Nullifier := List Bool) (Context := List Bool)
          (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool)
          ⟨q.2.ctx, q.2.amount, q.1.2.commitment, q.1.2.nullifier, q.1.2.opening⟩))
      EBody (encOption Conservation.encWordRequest) := by
    have hr := Conservation.encIssueRequest_mk_polyTime (encAgreedTicket_ctx_polyTime hag) hamt
      (encDraftIssueRequest_commitment_polyTime (hireq.comp houter))
      (encDraftIssueRequest_nullifier_polyTime (hireq.comp houter))
      (encDraftIssueRequest_opening_polyTime (hireq.comp houter))
    have hsum := (ComputableInPolyTime.sumInl Conservation.encIssueRequest
      Conservation.encSpendRequest).comp hr
    have hreq : ComputableInPolyTime
        (fun q : BodyTy =>
          (Conservation.Request.issue (Nullifier := List Bool) (Context := List Bool)
            (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool)
            ⟨q.2.ctx, q.2.amount, q.1.2.commitment, q.1.2.nullifier, q.1.2.opening⟩))
        EBody Conservation.encWordRequest :=
      (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
        (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp hsum
    exact (ComputableInPolyTime.optionSome Conservation.encWordRequest).comp hreq
  have hbody : ComputableInPolyTime (fun q : BodyTy => bodyFn q.1 q.2)
      EBody (encOption Conservation.encWordRequest) :=
    (ComputableInPolyTime.ite hcond his
      (ComputableInPolyTime.const (encOut := encOption Conservation.encWordRequest) none)).of_enc_eq
      fun q => by
        dsimp only [bodyFn]
        simp only [decide_eq_true_eq]
  exact (ComputableInPolyTime.optionElimWithInput hlkp'
    (ComputableInPolyTime.const (encOut := encOption Conservation.encWordRequest) none)
    hbody).of_enc_eq fun p => by
      dsimp only [acceptDraftIssue, bodyFn]
      cases p.1.2.pending[p.2.ticket]? <;> rfl

private theorem computableInPolyTime_acceptDraftSpendPre {PolicyState : Type}
    (encP : PolicyState ↪ List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) ×
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        acceptDraftSpendPre (com p.1.1.1.1 p.1.1.1.2) Prod.mk
          (Conservation.pairScheme S tag p.1.1.1.1) (bound p.1.1.1.1) p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      encBool := by
  let EIn := encPair (encPair (encPair encParamInput encBits) (encIssuerState encP))
    encDraftSpendRequest
  have hparam : ComputableInPolyTime (fun p => p.1.1.1) EIn encParamInput :=
    ((ComputableInPolyTime.fst _ _).fst').fst'
  have hspk : ComputableInPolyTime (fun p => p.1.1.2) EIn encBits :=
    ((ComputableInPolyTime.fst _ _).fst').snd'
  have hst : ComputableInPolyTime (fun p => p.1.2) EIn (encIssuerState encP) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hsreq : ComputableInPolyTime (fun p => p.2) EIn encDraftSpendRequest :=
    ComputableInPolyTime.snd _ _
  have hbn : ComputableInPolyTime (fun p => bound p.1.1.1.1) EIn encNat :=
    hbound.comp hparam.fst'
  have hwr : ComputableInPolyTime (fun p => p.2.withinRange (bound p.1.1.1.1)) EIn encBool := by
    have hd := ComputableInPolyTime.binary_lt' (encDraftSpendRequest_debit_polyTime hsreq) hbn
    have hoc := ComputableInPolyTime.binary_lt' (encDraftSpendRequest_oldCredit_polyTime hsreq) hbn
    have hor := ComputableInPolyTime.binary_lt' (encDraftSpendRequest_oldRefund_polyTime hsreq) hbn
    have hnc := ComputableInPolyTime.binary_lt' (encDraftSpendRequest_newCredit_polyTime hsreq) hbn
    have h4 := ComputableInPolyTime.bool_and.comp (hd.prod
      (ComputableInPolyTime.bool_and.comp (hoc.prod
        (ComputableInPolyTime.bool_and.comp (hor.prod hnc)))))
    exact h4.of_enc_eq fun p => by simp [DraftSpendRequest.withinRange, Bool.decide_and]
  have hsp : ComputableInPolyTime
      (fun p => Conservation.Request.spend (p.2.toSpendRequest 0))
      EIn Conservation.encWordRequest := by
    have hsr := computableInPolyTime_toSpendRequest.comp
      (hsreq.prod (ComputableInPolyTime.const 0))
    have hsum := (ComputableInPolyTime.sumInr Conservation.encIssueRequest
      Conservation.encSpendRequest).comp hsr
    exact (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
      (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp hsum
  have hacc := (Conservation.computableInPolyTime_acceptRequest com hcom tag htag S).comp
    ((hparam.prod hspk).prod ((encIssuerState_accepted_polyTime encP hst).prod hsp))
  exact (ComputableInPolyTime.bool_and.comp (hwr.prod hacc)).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_optionBranch {Caller α β Operation : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    (dflt : α) (opt : Caller → Option α)
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (onNone : Caller → WordOracleComp Operation β)
    (onSome : Caller → α → WordOracleComp Operation β)
    (hNone : IsOraclePPTOn encIn encOut onNone)
    (hSome : IsOraclePPTOn (encPair encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match opt a with
      | none => onNone a
      | some x => onSome a x := by
  have hisSome : ComputableInPolyTime (fun a => (opt a).isSome) encIn encBool :=
    (ComputableInPolyTime.optionElimWithInput hopt (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)).of_enc_eq fun a => by cases opt a <;> rfl
  have hgetD : ComputableInPolyTime (fun a => (opt a).getD dflt) encIn encA :=
    (ComputableInPolyTime.optionElimWithInput hopt (ComputableInPolyTime.const dflt)
      (ComputableInPolyTime.snd encIn encA)).of_enc_eq fun a => by cases opt a <;> rfl
  have hcond : IsOraclePPTOn encIn encOut fun a =>
      if (opt a).isSome then onSome a ((opt a).getD dflt) else onNone a :=
    IsOraclePPTOn.cond hisSome (hSome.preprocess (ComputableInPolyTime.id'.prod hgetD)) hNone
  refine hcond.congr fun a State oracle s => ?_
  cases h : opt a <;> simp

private theorem isOraclePPTOn_draftQueryCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    (q : Caller →
      DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hq : ComputableInPolyTime q encIn encDraftQuery)
    (onAgree : Caller → List Bool × List Bool → WordOracleComp Unit β)
    (onIssue : Caller → DraftIssueRequest (List Bool) (List Bool) (List Bool) →
      WordOracleComp Unit β)
    (onSpend : Caller →
      DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      WordOracleComp Unit β)
    (hAgree : IsOraclePPTOn (encPair encIn (encPair encBits encBits)) encOut
      fun p => onAgree p.1 p.2)
    (hIssue : IsOraclePPTOn (encPair encIn encDraftIssueRequest) encOut
      fun p => onIssue p.1 p.2)
    (hSpend : IsOraclePPTOn (encPair encIn encDraftSpendRequest) encOut
      fun p => onSpend p.1 p.2) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .agreeIssue ctx hint => onAgree a (ctx, hint)
      | .issue req => onIssue a req
      | .spend req => onSpend a req := by
  have hsum : ComputableInPolyTime (fun a => draftQueryEquiv (q a)) encIn
      (encSum (encPair encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)) :=
    (ComputableInPolyTime.of_eq (f := draftQueryEquiv)
      (encOut := encSum (encPair encBits encBits)
        (encSum encDraftIssueRequest encDraftSpendRequest)) fun _ => rfl).comp hq
  have hisAgree : ComputableInPolyTime (fun a => (draftQueryEquiv (q a)).isLeft) encIn encBool :=
    ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := encPair encBits encBits) (encOut := encBool) true)
      (ComputableInPolyTime.const (encIn := encSum encDraftIssueRequest encDraftSpendRequest)
        (encOut := encBool) false)).comp hsum).of_enc_eq fun a => by
      dsimp only [Function.comp_def]
      cases q a <;> simp [draftQueryEquiv]
  have hisIssue : ComputableInPolyTime
      (fun a => match q a with | .issue _ => true | _ => false) encIn encBool :=
    ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := encPair encBits encBits) (encOut := encBool) false)
      (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := encDraftIssueRequest) (encOut := encBool) true)
        (ComputableInPolyTime.const (encIn := encDraftSpendRequest)
          (encOut := encBool) false))).comp hsum).of_enc_eq
      fun a => by
        dsimp only [Function.comp_def]
        cases h : q a <;> simp [draftQueryEquiv]
  have hgetAg : ComputableInPolyTime
      (fun a => match q a with | .agreeIssue ctx hint => (ctx, hint) | _ => ([], []))
      encIn (encPair encBits encBits) :=
    ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.id' (encIn := encPair encBits encBits))
      (ComputableInPolyTime.const (encIn := encSum encDraftIssueRequest encDraftSpendRequest)
        (encOut := encPair encBits encBits) ([], []))).comp hsum).of_enc_eq
      fun a => by
        dsimp only [Function.comp_def]
        cases h : q a <;> simp [draftQueryEquiv]
  have hgetIs : ComputableInPolyTime
      (fun a => match q a with | .issue r => r | _ => ⟨0, [], [], []⟩)
      encIn encDraftIssueRequest :=
    ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := encPair encBits encBits)
        (encOut := encDraftIssueRequest) ⟨0, [], [], []⟩)
      (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.id' (encIn := encDraftIssueRequest))
        (ComputableInPolyTime.const (encIn := encDraftSpendRequest)
          (encOut := encDraftIssueRequest) ⟨0, [], [], []⟩))).comp hsum).of_enc_eq fun a => by
      dsimp only [Function.comp_def]
      cases h : q a <;> simp [draftQueryEquiv]
  have hgetSp : ComputableInPolyTime
      (fun a => match q a with
        | .spend r => r
        | _ => ⟨[], [], 0, [], 0, [], 0, [], [], 0, []⟩)
      encIn encDraftSpendRequest :=
    ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := encPair encBits encBits)
        (encOut := encDraftSpendRequest) ⟨[], [], 0, [], 0, [], 0, [], [], 0, []⟩)
      (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := encDraftIssueRequest)
          (encOut := encDraftSpendRequest) ⟨[], [], 0, [], 0, [], 0, [], [], 0, []⟩)
        (ComputableInPolyTime.id' (encIn := encDraftSpendRequest)))).comp hsum).of_enc_eq
      fun a => by
        dsimp only [Function.comp_def]
        cases h : q a <;> simp [draftQueryEquiv]
  have hcond := IsOraclePPTOn.cond hisAgree
    (hAgree.preprocess (ComputableInPolyTime.id'.prod hgetAg))
    (IsOraclePPTOn.cond hisIssue
      (hIssue.preprocess (ComputableInPolyTime.id'.prod hgetIs))
      (hSpend.preprocess (ComputableInPolyTime.id'.prod hgetSp)))
  refine hcond.congr fun a State oracle s => ?_
  cases h : q a <;> rfl

private theorem isOraclePPTOn_issueBranchHandler {PolicyState : Type}
    (encP : PolicyState ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encPair (encPair encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encPair encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ => issueBranchHandler sigBound com tag bound n ck ireq st) := by
  let EIn := encPair (encPair encParamInput (encIssuerState encP)) encDraftIssueRequest
  let EOut := encPair encBits (encIssuerState encP)
  have hparam : ComputableInPolyTime (fun p => p.1.1) EIn encParamInput :=
    (ComputableInPolyTime.fst _ _).fst'
  have hst : ComputableInPolyTime (fun p => p.1.2) EIn (encIssuerState encP) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hireq : ComputableInPolyTime (fun p => p.2) EIn encDraftIssueRequest :=
    ComputableInPolyTime.snd _ _
  have hacc := computableInPolyTime_acceptDraftIssue encP com hcom bound hbound
  let dfltReq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    .issue ⟨[], 0, [], [], []⟩
  have hnone : IsOraclePPTOn (Operation := Unit) EIn EOut
      (fun p => pure (encOption encBits none, p.1.2)) :=
    ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
      ((ComputableInPolyTime.const (encOut := encBits) (encOption encBits none)).prod hst)
  let ESome := encPair EIn Conservation.encWordRequest
  have houter := ComputableInPolyTime.fst EIn Conservation.encWordRequest
  have hcreq := ComputableInPolyTime.snd EIn Conservation.encWordRequest
  have hreqWord : ComputableInPolyTime (fun q => Conservation.encWordRequest q.2) ESome encBits :=
    (ComputableInPolyTime.of_eq (f := Conservation.encWordRequest) (encOut := encBits)
      fun _ => rfl).comp hcreq
  have htgt : ComputableInPolyTime (fun q => tag q.1.2.commitment 0) ESome encBits :=
    htag.comp ((encDraftIssueRequest_commitment_polyTime (hireq.comp houter)).prod
      (ComputableInPolyTime.const 0))
  have hlim : ComputableInPolyTime
      (fun q => 1 + sigBound q.1.1.1.1 (tag q.1.2.commitment 0).length) ESome encUnary :=
    ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 1).prod
      (hsigBound.comp ((hparam.comp houter).fst'.prod
        (ComputableInPolyTime.length_bits.comp htgt))))
  have hpost : ComputableInPolyTime
      (fun pair =>
        match (Decoder.option Decoder.bits).decode pair.2 with
        | none => (encOption encBits none, pair.1.1.1.2)
        | some sig =>
            (encOption encBits (some sig),
              { pair.1.1.1.2 with
                consumed := pair.1.1.2.ticket :: pair.1.1.1.2.consumed,
                accepted := pair.1.1.1.2.accepted ++ [pair.1.2] }))
      (encPair ESome encBits) EOut := by
    have hq := ComputableInPolyTime.fst ESome encBits
    have hraw := ComputableInPolyTime.snd ESome encBits
    have hdec := (Decoder.option Decoder.bits).computableInPolyTime.comp hraw
    have hst' := hst.comp (houter.comp hq)
    have hireq' := hireq.comp (houter.comp hq)
    have hcreq' := hcreq.comp hq
    have hno : ComputableInPolyTime
        (fun pair => (encOption encBits none, pair.1.1.1.2))
        (encPair ESome encBits) EOut :=
      (ComputableInPolyTime.const (encOption encBits none)).prod hst'
    have hcons : ComputableInPolyTime
        (fun x => x.1.1.1.2.ticket :: x.1.1.1.1.2.consumed)
        (encPair (encPair ESome encBits) encBits) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((encDraftIssueRequest_ticket_polyTime (hireq'.comp (ComputableInPolyTime.fst _ _))).prod
          (encIssuerState_consumed_polyTime encP (hst'.comp (ComputableInPolyTime.fst _ _))))
    have haccepted : ComputableInPolyTime
        (fun x => x.1.1.1.1.2.accepted ++ [x.1.1.2])
        (encPair (encPair ESome encBits) encBits) Conservation.encRequestLog :=
      (ComputableInPolyTime.listAppend Conservation.encWordRequest).comp
        ((encIssuerState_accepted_polyTime encP
          (hst'.comp (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.cons Conservation.encWordRequest).comp
            ((hcreq'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.const []))))
    let yesFn := fun
        (x : ((((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
            (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool)) ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          List Bool)
        (sig : List Bool) =>
      (encOption encBits (some sig),
        { x.1.1.1.2 with
          consumed := x.1.1.2.ticket :: x.1.1.1.2.consumed,
          accepted := x.1.1.1.2.accepted ++ [x.1.2] })
    have hyes : ComputableInPolyTime (fun x => yesFn x.1 x.2)
        (encPair (encPair ESome encBits) encBits) EOut := by
      have hopt : ComputableInPolyTime
          (fun x : (((((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool)
              (List Bool)) ×
            Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
            List Bool) × List Bool => encOption encBits (some x.2))
          (encPair (encPair ESome encBits) encBits) encBits :=
        (ComputableInPolyTime.of_eq (f := encOption encBits) (encIn := encOption encBits)
          (encOut := encBits) fun _ => rfl).comp ((ComputableInPolyTime.optionSome encBits).comp
            (ComputableInPolyTime.snd (encPair ESome encBits) encBits))
      have hstate := encIssuerState_mk_polyTime encP
        (encIssuerState_policyState_polyTime encP
          (hst'.comp (ComputableInPolyTime.fst (encPair ESome encBits) encBits)))
        (encIssuerState_pending_polyTime encP
          (hst'.comp (ComputableInPolyTime.fst (encPair ESome encBits) encBits)))
        hcons haccepted
      exact hopt.prod hstate
    exact (ComputableInPolyTime.optionElimWithInput hdec hno hyes).of_enc_eq fun pair => by
      dsimp only [yesFn, Function.comp_def]
      cases (Decoder.option Decoder.bits).decode pair.2 <;> simp
  let onSomeIssue :
      (((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool)) →
        Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        WordOracleComp Unit (List Bool ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
    fun p creq =>
      (fun raw =>
        match (Decoder.option Decoder.bits).decode raw with
        | none => (encOption encBits none, p.1.2)
        | some sig =>
            (encOption encBits (some sig),
              { p.1.2 with
                consumed := p.2.ticket :: p.1.2.consumed,
                accepted := p.1.2.accepted ++ [creq] }))
        <$> (List.take (1 + sigBound p.1.1.1 (tag p.2.commitment 0).length) <$>
          ProbOracleComp.query ((), Conservation.encWordRequest creq))
  have hsome : IsOraclePPTOn ESome EOut (fun q => onSomeIssue q.1 q.2) :=
    (IsOraclePPTOn.query_take () hreqWord hlim).map_with hpost
  refine (isOraclePPTOn_optionBranch dfltReq
    (fun p : ((ℕ × List Bool) × IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) PolicyState) × DraftIssueRequest (List Bool) (List Bool) (List Bool) =>
      acceptDraftIssue (com p.1.1.1 p.1.1.2) (bound p.1.1.1) p.2 p.1.2)
    hacc (fun p => pure (encOption encBits none, p.1.2)) onSomeIssue hnone hsome).congr
    fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ State oracle s => by
      dsimp only [issueBranchHandler, onSomeIssue]
      cases acceptDraftIssue (com n ck) (bound n) ireq st <;> rfl

private theorem isOraclePPTOn_spendBranchHandler {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encPair (encPair (encPair encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      (encPair encBits (encIssuerState encP))
      (fun ⟨⟨⟨⟨n, ck⟩, spk⟩, st⟩, sreq⟩ =>
        spendBranchHandler sigBound com tag S policy bound n spk ck sreq st) := by
  let EIn := encPair (encPair (encPair encParamInput encBits) (encIssuerState encP))
    encDraftSpendRequest
  let EOut := encPair encBits (encIssuerState encP)
  have hparam : ComputableInPolyTime (fun p => p.1.1.1) EIn encParamInput :=
    ((ComputableInPolyTime.fst _ _).fst').fst'
  have hst : ComputableInPolyTime (fun p => p.1.2) EIn (encIssuerState encP) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hsreq : ComputableInPolyTime (fun p => p.2) EIn encDraftSpendRequest :=
    ComputableInPolyTime.snd _ _
  have hpre := computableInPolyTime_acceptDraftSpendPre encP com hcom tag htag S bound hbound
  have hchoose : IsOraclePPTOn (Operation := Unit) EIn (encPair (encOption encNat) encP) fun p =>
      ProbOracleComp.sample
        (((policy.policy p.1.1.1.1 p.1.1.1.2).chooseRefund p.2.ctx p.2.nullifier p.2.debit
          p.2.changeCommitment).run p.1.2.policyState) := by
    have hargs : ComputableInPolyTime
        (fun p => ((p.1.1.1.1, p.1.1.1.2),
          (p.2.ctx, p.2.nullifier, p.2.debit, p.2.changeCommitment), p.1.2.policyState))
        EIn (encPair encParamInput
          (encPair (encPair encBits (encPair encBits (encPair encNat encBits))) encP)) := by
      fun_prop
    exact (IsPPTOn.isOraclePPTOn (Operation := Unit) hpolicy.chooseRefund).preprocess hargs
  let EMid := encPair EIn (encPair (encOption encNat) encP)
  have hm_outer := ComputableInPolyTime.fst EIn (encPair (encOption encNat) encP)
  have hm_res := ComputableInPolyTime.snd EIn (encPair (encOption encNat) encP)
  have hm_st' : ComputableInPolyTime
      (fun m => { m.1.1.2 with policyState := m.2.2 })
      EMid (encIssuerState encP) := by
    have hst1 := hst.comp hm_outer
    exact encIssuerState_mk_polyTime encP hm_res.snd'
      (encIssuerState_pending_polyTime encP hst1)
      (encIssuerState_consumed_polyTime encP hst1)
      (encIssuerState_accepted_polyTime encP hst1)
  have hcont : IsOraclePPTOn EMid EOut fun m =>
      let st' := { m.1.1.2 with policyState := m.2.2 }
      match m.2.1 with
      | none => pure (encOption encSpendReply none, st')
      | some refund =>
          if refund < bound m.1.1.1.1.1 then
            let creq := Conservation.Request.spend (m.1.2.toSpendRequest refund)
            let tgt := tag m.1.2.changeCommitment refund
            (fun raw =>
              match (Decoder.option Decoder.bits).decode raw with
              | none => (encOption encSpendReply none, st')
              | some sig =>
                  (encOption encSpendReply (some ⟨refund, sig⟩),
                    { st' with accepted := st'.accepted ++ [creq] }))
              <$> (List.take (1 + sigBound m.1.1.1.1.1 tgt.length) <$>
                ProbOracleComp.query ((), Conservation.encWordRequest creq))
          else
            pure (encOption encSpendReply none, st') := by
    have hm_none : IsOraclePPTOn (Operation := Unit) EMid EOut
        (fun m => pure (encOption encSpendReply none, { m.1.1.2 with policyState := m.2.2 })) :=
      ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
        ((ComputableInPolyTime.const (encOut := encBits)
          (encOption encSpendReply none)).prod hm_st')
    let ERef := encPair EMid encNat
    have hr_outer := ComputableInPolyTime.fst EMid encNat
    have hr_ref := ComputableInPolyTime.snd EMid encNat
    have hr_param := (hparam.comp hm_outer).comp hr_outer
    have hr_sreq := (hsreq.comp hm_outer).comp hr_outer
    have hr_st' := hm_st'.comp hr_outer
    have hlt : ComputableInPolyTime (fun q => decide (q.2 < bound q.1.1.1.1.1.1))
        ERef encBool :=
      ComputableInPolyTime.binary_lt' hr_ref (hbound.comp hr_param.fst')
    have hr_none : IsOraclePPTOn (Operation := Unit) ERef EOut
        (fun q => pure (encOption encSpendReply none, { q.1.1.1.2 with policyState := q.1.2.2 })) :=
      ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
        ((ComputableInPolyTime.const (encOut := encBits)
          (encOption encSpendReply none)).prod hr_st')
    have hcreq : ComputableInPolyTime
        (fun q => Conservation.Request.spend (q.1.1.2.toSpendRequest q.2))
        ERef Conservation.encWordRequest := by
      have hsr := computableInPolyTime_toSpendRequest.comp (hr_sreq.prod hr_ref)
      have hsum := (ComputableInPolyTime.sumInr Conservation.encIssueRequest
        Conservation.encSpendRequest).comp hsr
      exact (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
        (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp hsum
    have hreqWord : ComputableInPolyTime
        (fun q => Conservation.encWordRequest
          (Conservation.Request.spend (q.1.1.2.toSpendRequest q.2)))
        ERef encBits :=
      (ComputableInPolyTime.of_eq (f := Conservation.encWordRequest) (encOut := encBits)
        fun _ => rfl).comp hcreq
    have htgt : ComputableInPolyTime
        (fun q => tag q.1.1.2.changeCommitment q.2) ERef encBits :=
      htag.comp ((encDraftSpendRequest_changeCommitment_polyTime hr_sreq).prod hr_ref)
    have hlim : ComputableInPolyTime
        (fun q => 1 + sigBound q.1.1.1.1.1.1 (tag q.1.1.2.changeCommitment q.2).length)
        ERef encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 1).prod
        (hsigBound.comp (hr_param.fst'.prod (ComputableInPolyTime.length_bits.comp htgt))))
    have hpost : ComputableInPolyTime
        (fun pair =>
          let st' := { pair.1.1.1.1.2 with policyState := pair.1.1.2.2 }
          let creq := Conservation.Request.spend (pair.1.1.1.2.toSpendRequest pair.1.2)
          match (Decoder.option Decoder.bits).decode pair.2 with
          | none => (encOption encSpendReply none, st')
          | some sig =>
              (encOption encSpendReply (some ⟨pair.1.2, sig⟩),
                { st' with accepted := st'.accepted ++ [creq] }))
        (encPair ERef encBits) EOut := by
      have hq := ComputableInPolyTime.fst ERef encBits
      have hraw := ComputableInPolyTime.snd ERef encBits
      have hdec := (Decoder.option Decoder.bits).computableInPolyTime.comp hraw
      have hno : ComputableInPolyTime
          (fun pair => (encOption encSpendReply none,
            { pair.1.1.1.1.2 with policyState := pair.1.1.2.2 }))
          (encPair ERef encBits) EOut :=
        (ComputableInPolyTime.const (encOption encSpendReply none)).prod (hr_st'.comp hq)
      have haccepted : ComputableInPolyTime
          (fun x => ({ x.1.1.1.1.1.2 with policyState := x.1.1.1.2.2 }).accepted ++
            [Conservation.Request.spend (x.1.1.1.1.2.toSpendRequest x.1.1.2)])
          (encPair (encPair ERef encBits) encBits) Conservation.encRequestLog :=
        (ComputableInPolyTime.listAppend Conservation.encWordRequest).comp
          ((encIssuerState_accepted_polyTime encP
            (hr_st'.comp (hq.comp (ComputableInPolyTime.fst _ _)))).prod
            ((ComputableInPolyTime.cons Conservation.encWordRequest).comp
              ((hcreq.comp (hq.comp (ComputableInPolyTime.fst _ _))).prod
                (ComputableInPolyTime.const []))))
      have hst'Outer : ComputableInPolyTime
          (fun x => { x.1.1.1.1.1.2 with policyState := x.1.1.1.2.2 })
          (encPair (encPair ERef encBits) encBits) (encIssuerState encP) :=
        hr_st'.comp (hq.comp (ComputableInPolyTime.fst _ _))
      let yesFn := fun
          (p : ((((((ℕ × List Bool) × List Bool) × IssuerState (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) PolicyState) ×
              DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
            (Option ℕ × PolicyState)) × ℕ) × List Bool)
          (sig : List Bool) =>
        (encOption encSpendReply (some ⟨p.1.2, sig⟩),
          { { p.1.1.1.1.2 with policyState := p.1.1.2.2 } with
            accepted := ({ p.1.1.1.1.2 with policyState := p.1.1.2.2 }).accepted ++
              [Conservation.Request.spend (p.1.1.1.2.toSpendRequest p.1.2)] })
      have hyes : ComputableInPolyTime (fun x => yesFn x.1 x.2)
          (encPair (encPair ERef encBits) encBits) EOut := by
        have hopt := (ComputableInPolyTime.of_eq (f := encOption encSpendReply) (encOut := encBits)
          fun _ => rfl).comp ((ComputableInPolyTime.optionSome encSpendReply).comp
            (encSpendReply_mk_polyTime
              (hr_ref.comp (hq.comp (ComputableInPolyTime.fst _ _)))
              (ComputableInPolyTime.snd _ _)))
        have hstate := encIssuerState_mk_polyTime encP
          (encIssuerState_policyState_polyTime encP hst'Outer)
          (encIssuerState_pending_polyTime encP hst'Outer)
          (encIssuerState_consumed_polyTime encP hst'Outer)
          haccepted
        exact hopt.prod hstate
      exact (ComputableInPolyTime.optionElimWithInput hdec hno hyes).of_enc_eq fun pair => by
        dsimp only [yesFn, Function.comp_def]
        cases (Decoder.option Decoder.bits).decode pair.2 <;> simp
    have hr_yes : IsOraclePPTOn ERef EOut (fun q =>
        let st' := { q.1.1.1.2 with policyState := q.1.2.2 }
        let creq := Conservation.Request.spend (q.1.1.2.toSpendRequest q.2)
        (fun raw =>
          match (Decoder.option Decoder.bits).decode raw with
          | none => (encOption encSpendReply none, st')
          | some sig =>
              (encOption encSpendReply (some ⟨q.2, sig⟩),
                { st' with accepted := st'.accepted ++ [creq] }))
          <$> (List.take (1 + sigBound q.1.1.1.1.1.1 (tag q.1.1.2.changeCommitment q.2).length) <$>
            ProbOracleComp.query ((), Conservation.encWordRequest creq))) :=
      (IsOraclePPTOn.query_take () hreqWord hlim).map_with hpost
    let onSomeSpend :
        ((((ℕ × List Bool) × List Bool) ×
            IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) ×
            DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
            (Option ℕ × PolicyState) →
          ℕ → WordOracleComp Unit (List Bool ×
            IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
      fun m refund =>
        let st' := { m.1.1.2 with policyState := m.2.2 }
        let creq := Conservation.Request.spend (m.1.2.toSpendRequest refund)
        if refund < bound m.1.1.1.1.1 then
          (fun raw =>
            match (Decoder.option Decoder.bits).decode raw with
            | none => (encOption encSpendReply none, st')
            | some sig =>
                (encOption encSpendReply (some ⟨refund, sig⟩),
                  { st' with accepted := st'.accepted ++ [creq] }))
            <$> (List.take (1 + sigBound m.1.1.1.1.1 (tag m.1.2.changeCommitment refund).length) <$>
              ProbOracleComp.query ((), Conservation.encWordRequest creq))
        else
          pure (encOption encSpendReply none, st')
    have hr_cond : IsOraclePPTOn ERef EOut (fun q => onSomeSpend q.1 q.2) :=
      (IsOraclePPTOn.cond hlt hr_yes hr_none).congr fun ⟨m, refund⟩ State oracle s => by
        dsimp only [onSomeSpend]
        by_cases hlt' : refund < bound m.1.1.1.1.1
        · simp only [hlt', decide_true, ↓reduceIte]
        · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (isOraclePPTOn_optionBranch 0
      (fun m : ((((ℕ × List Bool) × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) ×
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          (Option ℕ × PolicyState) => m.2.1)
      hm_res.fst' (fun m => pure (encOption encSpendReply none,
        { m.1.1.2 with policyState := m.2.2 })) onSomeSpend hm_none hr_cond).congr
      fun m State oracle s => by
        dsimp only [onSomeSpend]
        cases m.2.1 <;> rfl
  have hyes : IsOraclePPTOn (Operation := Unit) EIn EOut (fun p => do
      let res ← ProbOracleComp.sample
        (((policy.policy p.1.1.1.1 p.1.1.1.2).chooseRefund p.2.ctx p.2.nullifier p.2.debit
          p.2.changeCommitment).run p.1.2.policyState)
      let st' := { p.1.2 with policyState := res.2 }
      match res.1 with
      | none => pure (encOption encSpendReply none, st')
      | some refund =>
          if refund < bound p.1.1.1.1 then
            let creq := Conservation.Request.spend (p.2.toSpendRequest refund)
            let tgt := tag p.2.changeCommitment refund
            (fun raw =>
              match (Decoder.option Decoder.bits).decode raw with
              | none => (encOption encSpendReply none, st')
              | some sig =>
                  (encOption encSpendReply (some ⟨refund, sig⟩),
                    { st' with accepted := st'.accepted ++ [creq] }))
              <$> (List.take (1 + sigBound p.1.1.1.1 tgt.length) <$>
                ProbOracleComp.query ((), Conservation.encWordRequest creq))
          else
            pure (encOption encSpendReply none, st')) :=
    IsOraclePPTOn.bind_with
      (second := fun p res =>
        let st' := { p.1.2 with policyState := res.2 }
        match res.1 with
        | none => pure (encOption encSpendReply none, st')
        | some refund =>
            if refund < bound p.1.1.1.1 then
              let creq := Conservation.Request.spend (p.2.toSpendRequest refund)
              let tgt := tag p.2.changeCommitment refund
              (fun raw =>
                match (Decoder.option Decoder.bits).decode raw with
                | none => (encOption encSpendReply none, st')
                | some sig =>
                    (encOption encSpendReply (some ⟨refund, sig⟩),
                      { st' with accepted := st'.accepted ++ [creq] }))
                <$> (List.take (1 + sigBound p.1.1.1.1 tgt.length) <$>
                  ProbOracleComp.query ((), Conservation.encWordRequest creq))
            else
              pure (encOption encSpendReply none, st'))
      hchoose hcont
  have hno : IsOraclePPTOn (Operation := Unit) EIn EOut
      (fun p => pure (encOption encSpendReply none, p.1.2)) :=
    ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
      ((ComputableInPolyTime.const (encOut := encBits) (encOption encSpendReply none)).prod hst)
  exact IsOraclePPTOn.cond hpre hyes hno

private theorem isOraclePPTOn_bridgeHandlerWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP))
      (encPair encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        bridgeHandlerWord sigBound com tag S policy bound caller.1 caller.2 req st) := by
  let EIn := encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP)
  let EOut := encPair encBits (encIssuerState encP)
  have hfst := ComputableInPolyTime.fst encParamInput
    (encPair (encPair (encFinEnum Unit) encBits) (encIssuerState encP))
  have hsnd := ComputableInPolyTime.snd encParamInput
    (encPair (encPair (encFinEnum Unit) encBits) (encIssuerState encP))
  have hn := hfst.fst'
  have hkeys := wordPairDecoder.computableInPolyTime.comp hfst.snd'
  have hparam := hn.prod hkeys.snd'
  have hspk := hkeys.fst'
  have hst := hsnd.snd'
  have hdecQ := draftQueryDecoder.computableInPolyTime.comp hsnd.fst'.snd'
  have honAgree : IsOraclePPTOn (Operation := Unit) (encPair EIn (encPair encBits encBits)) EOut
      (fun ⟨p, q⟩ =>
        let ck := (wordPairDecoder.decode p.1.2).2
        (fun res =>
          match res.1 with
          | none => (encOption encIssueAgreement none, { p.2.2 with policyState := res.2 })
          | some amt =>
              (encOption encIssueAgreement (some ⟨p.2.2.pending.length, amt⟩),
                { p.2.2 with policyState := res.2, pending := p.2.2.pending ++ [⟨q.1, amt⟩] }))
          <$> ProbOracleComp.sample
            (((policy.policy p.1.1 ck).agreeIssue q.1 q.2).run p.2.2.policyState)) := by
    let EA := encPair EIn (encPair encBits encBits)
    have ha_outer := ComputableInPolyTime.fst EIn (encPair encBits encBits)
    have ha_q := ComputableInPolyTime.snd EIn (encPair encBits encBits)
    have hsamp : IsOraclePPTOn (Operation := Unit) EA (encPair (encOption encNat) encP) fun x =>
        ProbOracleComp.sample (((policy.policy x.1.1.1
          (wordPairDecoder.decode x.1.1.2).2).agreeIssue x.2.1 x.2.2).run
            x.1.2.2.policyState) := by
      have hargs : ComputableInPolyTime
          (fun x => ((x.1.1.1, (wordPairDecoder.decode x.1.1.2).2),
            (x.2.1, x.2.2), x.1.2.2.policyState))
          EA (encPair encParamInput (encPair (encPair encBits encBits) encP)) :=
        ((hparam.comp ha_outer).prod (ha_q.prod
          (encIssuerState_policyState_polyTime encP (hst.comp ha_outer))))
      exact (IsPPTOn.isOraclePPTOn (Operation := Unit) hpolicy.agreeIssue).preprocess hargs
    have hpost : ComputableInPolyTime
        (fun pair =>
          match pair.2.1 with
          | none => (encOption encIssueAgreement none,
              { pair.1.1.2.2 with policyState := pair.2.2 })
          | some amt =>
              (encOption encIssueAgreement (some ⟨pair.1.1.2.2.pending.length, amt⟩),
                { pair.1.1.2.2 with
                  policyState := pair.2.2,
                  pending := pair.1.1.2.2.pending ++ [⟨pair.1.2.1, amt⟩] }))
        (encPair EA (encPair (encOption encNat) encP)) EOut := by
      have hq := ComputableInPolyTime.fst EA (encPair (encOption encNat) encP)
      have hres := ComputableInPolyTime.snd EA (encPair (encOption encNat) encP)
      have hst1 := (hst.comp ha_outer).comp hq
      have hq1 := ha_q.comp hq
      have hno : ComputableInPolyTime
          (fun pair => (encOption encIssueAgreement none,
            { pair.1.1.2.2 with policyState := pair.2.2 }))
          (encPair EA (encPair (encOption encNat) encP)) EOut :=
        (ComputableInPolyTime.const (encOption encIssueAgreement none)).prod
          (encIssuerState_mk_polyTime encP hres.snd'
            (encIssuerState_pending_polyTime encP hst1)
            (encIssuerState_consumed_polyTime encP hst1)
            (encIssuerState_accepted_polyTime encP hst1))
      have hlen : ComputableInPolyTime
          (fun x => x.1.1.1.2.2.pending.length)
          (encPair (encPair EA (encPair (encOption encNat) encP)) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length encAgreedTicket).comp
            (encIssuerState_pending_polyTime encP (hst1.comp (ComputableInPolyTime.fst _ _))))
      have hpend : ComputableInPolyTime
          (fun x => x.1.1.1.2.2.pending ++ [⟨x.1.1.2.1, x.2⟩])
          (encPair (encPair EA (encPair (encOption encNat) encP)) encNat)
          (encList encAgreedTicket) :=
        (ComputableInPolyTime.listAppend encAgreedTicket).comp
          ((encIssuerState_pending_polyTime encP (hst1.comp (ComputableInPolyTime.fst _ _))).prod
            ((ComputableInPolyTime.cons encAgreedTicket).comp
              ((encAgreedTicket_mk_polyTime
                (hq1.comp (ComputableInPolyTime.fst _ _)).fst'
                (ComputableInPolyTime.snd _ _)).prod (ComputableInPolyTime.const []))))
      have hyes : ComputableInPolyTime
          (fun x =>
            (encOption encIssueAgreement (some ⟨x.1.1.1.2.2.pending.length, x.2⟩),
              { x.1.1.1.2.2 with
                policyState := x.1.2.2,
                pending := x.1.1.1.2.2.pending ++ [⟨x.1.1.2.1, x.2⟩] }))
          (encPair (encPair EA (encPair (encOption encNat) encP)) encNat) EOut :=
        ((ComputableInPolyTime.of_eq (f := encOption encIssueAgreement) (encOut := encBits)
            fun _ => rfl).comp ((ComputableInPolyTime.optionSome encIssueAgreement).comp
              (encIssueAgreement_mk_polyTime hlen (ComputableInPolyTime.snd _ _)))).prod
          (encIssuerState_mk_polyTime encP
            (hres.comp (ComputableInPolyTime.fst _ _)).snd'
            hpend
            (encIssuerState_consumed_polyTime encP (hst1.comp (ComputableInPolyTime.fst _ _)))
            (encIssuerState_accepted_polyTime encP (hst1.comp (ComputableInPolyTime.fst _ _))))
      exact (ComputableInPolyTime.optionElimWithInput hres.fst' hno hyes).of_enc_eq fun pair => by
        cases pair.2.1 <;> rfl
    exact hsamp.map_with hpost
  let onAgreeFn :
      ((ℕ × List Bool) × (Unit × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) →
        List Bool × List Bool →
        WordOracleComp Unit
          (List Bool ×
            IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
    fun p q =>
      let ck := (wordPairDecoder.decode p.1.2).2
      (fun res =>
        match res.1 with
        | none => (encOption encIssueAgreement none, { p.2.2 with policyState := res.2 })
        | some amt =>
            (encOption encIssueAgreement (some ⟨p.2.2.pending.length, amt⟩),
              { p.2.2 with policyState := res.2, pending := p.2.2.pending ++ [⟨q.1, amt⟩] }))
        <$> ProbOracleComp.sample
          (((policy.policy p.1.1 ck).agreeIssue q.1 q.2).run p.2.2.policyState)
  let onIssueFn :
      ((ℕ × List Bool) × (Unit × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) →
        DraftIssueRequest (List Bool) (List Bool) (List Bool) →
        WordOracleComp Unit
          (List Bool ×
            IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
    fun p ireq =>
      let ck := (wordPairDecoder.decode p.1.2).2
      issueBranchHandler sigBound com tag bound p.1.1 ck ireq p.2.2
  let onSpendFn :
      ((ℕ × List Bool) × (Unit × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) →
        DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        WordOracleComp Unit
          (List Bool ×
            IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
    fun p sreq =>
      let (spk, ck) := wordPairDecoder.decode p.1.2
      spendBranchHandler sigBound com tag S policy bound p.1.1 spk ck sreq p.2.2
  have honIssue : IsOraclePPTOn (encPair EIn encDraftIssueRequest) EOut
      (fun x => onIssueFn x.1 x.2) :=
    (isOraclePPTOn_issueBranchHandler encP sigBound hsigBound com hcom tag htag bound
      hbound).preprocess (((hparam.comp (ComputableInPolyTime.fst _ _)).prod
        (hst.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
  have honSpend : IsOraclePPTOn (encPair EIn encDraftSpendRequest) EOut
      (fun x => onSpendFn x.1 x.2) :=
    (isOraclePPTOn_spendBranchHandler sigBound hsigBound com hcom tag htag S policy hpolicy
      bound hbound).preprocess ((((hparam.comp (ComputableInPolyTime.fst _ _)).prod
        (hspk.comp (ComputableInPolyTime.fst _ _))).prod
        (hst.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
  exact (isOraclePPTOn_draftQueryCases
    (fun p : (ℕ × List Bool) × (Unit × List Bool) ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState =>
      draftQueryDecoder.decode p.2.1.2)
    hdecQ onAgreeFn onIssueFn onSpendFn
    (honAgree.congr fun ⟨p, q⟩ State oracle s => rfl) honIssue honSpend).congr
      fun p State oracle s => rfl

private noncomputable def cappedBridgeHandler {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (cap : (ℕ × List Bool) × PolicyState → ℕ)
    (caller : (ℕ × List Bool) × PolicyState) (req : Unit × List Bool)
    (sk : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState ×
      ℕ) :
    WordOracleComp Unit
      (List Bool ×
        (IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState ×
          ℕ)) :=
  if sk.2 < cap caller ∧ req.2.length ≤ cap caller then
    (fun res => (res.1, (res.2, sk.2 + 1))) <$>
      bridgeHandlerWord sigBound com tag S policy bound caller.1.1 caller.1.2 req sk.1
  else
    pure ([], sk)

private theorem runWith_cappedBridgeHandler_eq {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (cap : (ℕ × List Bool) × PolicyState → ℕ)
    (caller : (ℕ × List Bool) × PolicyState)
    {program : WordOracleComp Unit (List Bool)}
    (hq : program.IsQueryBounded (cap caller))
    (hsat : program.QueriesSatisfy fun req => req.2.length ≤ cap caller)
    (init : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    {ExtState : Type}
    (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState) :
    ProbOracleComp.runWith oracle
      ((fun ⟨res, sk⟩ => (res, sk.1)) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (cappedBridgeHandler sigBound com tag S policy bound cap caller))
          program).run (init, 0)) ext =
      ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (bridgeHandlerWord sigBound com tag S policy bound caller.1.1 caller.1.2))
          program).run init) ext := by
  let budHandler : Unit × List Bool →
      StateT (IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState ×
        ℕ) (WordOracleComp Unit) (List Bool) :=
    fun req sk =>
      if sk.2 < cap caller then
        (fun res => (res.1, (res.2, sk.2 + 1))) <$>
          bridgeHandlerWord sigBound com tag S policy bound caller.1.1 caller.1.2 req sk.1
      else
        pure ([], sk)
  have hinterp :
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (cappedBridgeHandler sigBound com tag S policy bound cap caller)) program =
        OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            budHandler) program :=
    OracleComp.QueriesSatisfy.interpret_congr hsat fun r hmem => by
      rcases r with _ | req
      · rfl
      · change req.2.length ≤ cap caller at hmem
        funext ⟨st, k⟩
        simp only [OracleComp.sumHandler, cappedBridgeHandler, budHandler, hmem, and_true]
  rw [ProbOracleComp.runWith_map, hinterp, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret]
  let h₁ : Unit × List Bool →
      StateT ((IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) PolicyState × ℕ) × ExtState) PMF (List Bool) :=
    fun q st => (ProbOracleComp.runWith oracle (budHandler q st.1) st.2).map
      fun ⟨⟨r, sk'⟩, ext'⟩ => (r, (sk', ext'))
  let h₂ : Unit → Unit × List Bool →
      StateT (IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) PolicyState × ExtState) PMF (List Bool) :=
    fun _ q st => (ProbOracleComp.runWith oracle
      (bridgeHandlerWord sigBound com tag S policy bound caller.1.1 caller.1.2 q st.1) st.2).map
        fun ⟨⟨r, s'⟩, ext'⟩ => (r, (s', ext'))
  let rep : (IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) PolicyState × ℕ) × ExtState →
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) PolicyState × ExtState :=
    fun st => (st.1.1, st.2)
  let inv : ℕ → (IssuerState (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) PolicyState × ℕ) × ExtState → Prop :=
    fun rem st => st.1.2 + rem ≤ cap caller
  have hsim := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
    h₁ h₂ (fun _ => PMF.pure ()) rep inv (fun r st h => by dsimp [inv] at h ⊢; omega)
    (fun rem q st hinv => by
      obtain ⟨⟨s, k⟩, ext'⟩ := st
      have hbud : budHandler q (s, k) =
          (fun res => (res.1, (res.2, k + 1))) <$>
            bridgeHandlerWord sigBound com tag S policy bound caller.1.1 caller.1.2 q s :=
        ite_eq_left (by dsimp [inv] at hinv; omega)
      refine ⟨?_, fun ans st' hmem => ?_⟩
      · simp only [h₁, h₂, hbud, ProbOracleComp.runWith_map, PMF.map_comp, PMF.pure_bind,
          PMF.bind_map, PMF.pure_map, Prod.map, Function.comp_def, rep]
        exact PMF.bind_pure_comp _ _
      · simp only [h₁, hbud, ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def,
          Prod.map, PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨⟨r, s''⟩, ext''⟩, -, heq⟩ := hmem
        cases heq
        dsimp only [inv] at hinv ⊢; omega)
    hq (s := ((init, 0), ext)) (by dsimp [inv]; omega)).1
  simp only [PMF.pure_bind, rep] at hsim
  have hmap := congrArg (PMF.map fun ⟨_, res, s', ext'⟩ => ((res, s'), ext')) hsim
  simp only [PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, h₁, h₂] at hmap
  simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  exact (PMF.bind_pure_comp _ _).symm.trans hmap

private abbrev BridgeCaller (PolicyState : Type) := (ℕ × List Bool) × PolicyState

private abbrev BridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

/-- `bridgeAdversaryWord` is uniform strict oracle PPT whenever `sigBound`, `com`, `tag`,
`policy`, `bound`, and `A` are efficient. -/
theorem isOraclePPT_bridgeAdversaryWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (S : WordSignatureScheme)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : WordDraftAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (bridgeAdversaryWord sigBound com tag S policy bound A) := by
  let encCaller : BridgeCaller PolicyState ↪ List Bool := encPair encParamInput encP
  let encSt : BridgeState PolicyState ↪ List Bool := encIssuerState encP
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  let Q (a : BridgeCaller PolicyState) : ℕ := qC * (a.1.1 + a.1.2.length + 2) ^ qD
  have hQ : ComputableInPolyTime Q encCaller encUnary := by
    dsimp only [Q, encCaller, encParamInput]
    fun_prop
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  obtain ⟨rc, rd, hreqEncBound⟩ :=
    (ComputableInPolyTime.of_eq (encIn := Conservation.encWordRequest) (encOut := encBits)
      (f := Conservation.encWordRequest) fun _ => rfl).polyBounded_length.exists_le
  let qDecBound (a : BridgeCaller PolicyState) : ℕ := dc * (Q a + 1) ^ dd
  let pDecBound (a : BridgeCaller PolicyState) : ℕ := pc * ((encCaller a).length + 1) ^ pd
  let pStep (a : BridgeCaller PolicyState) : ℕ :=
    gC * (2 * (encCaller a).length + 2 * qDecBound a + 2) ^ gD
  let maxPst (a : BridgeCaller PolicyState) : ℕ := (encCaller a).length + Q a * pStep a
  let agreeMax (a : BridgeCaller PolicyState) : ℕ :=
    aC * (2 * (encCaller a).length + 2 * pDecBound a + 2 * qDecBound a + 2 * maxPst a + 10) ^ aD
  let ticketMax (a : BridgeCaller PolicyState) : ℕ := 2 * qDecBound a + 2 * agreeMax a + 2
  let refundMax (a : BridgeCaller PolicyState) : ℕ :=
    rC * (2 * (encCaller a).length + 2 * pDecBound a + 2 * qDecBound a + 2 * maxPst a + 10) ^ rD
  let creqMax (a : BridgeCaller PolicyState) : ℕ :=
    rc * (2 * qDecBound a + 2 * ticketMax a + 2 * refundMax a + 10) ^ rd
  let maxOut (a : BridgeCaller PolicyState) : ℕ :=
    2 * pStep a + 4 * ticketMax a + 4 * qDecBound a + 2 * creqMax a + 20
  have hhandler := isOraclePPTOn_bridgeHandlerWord sigBound hsigBound com hcom tag htag S
    policy hpolicy bound hbound
  obtain ⟨hC, hD, hhandlerLen⟩ := hhandler.length_le
  let maxSt (a : BridgeCaller PolicyState) : ℕ := 2 * (encCaller a).length + Q a * maxOut a + 20
  let R (a : BridgeCaller PolicyState) (_ : List Bool) : ℕ :=
    hC * (2 * (encCaller a).length + 4 * Q a + 2 * maxSt a + 20) ^ hD + 4 * maxOut a + 20
  have hR_poly : PolyBounded
      (fun p : BridgeCaller PolicyState × List Bool => (encPair encCaller encBits p).length)
      (fun p => R p.1 p.2) := by
    growth_poly
  have hinitSt (a : BridgeCaller PolicyState) :
      (encSt ⟨a.2, [], [], []⟩).length ≤ 2 * (encCaller a).length + 20 := by
    dsimp only [encSt, encCaller]
    enc_len [encIssuerState_apply]
  have hcapPre : ComputableInPolyTime
      (fun p : BridgeCaller PolicyState × (Unit × List Bool) × (BridgeState PolicyState × ℕ) =>
        (p.1.1, p.2.1, p.2.2.1))
      (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
      (encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP)) := by
    have h1 := (ComputableInPolyTime.fst encCaller
      (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary))).fst'
    have h2 := (ComputableInPolyTime.snd encCaller
      (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary))).fst'
    have h3 := ((ComputableInPolyTime.snd encCaller
      (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary))).snd').fst'
    exact h1.prod (h2.prod h3)
  let hcapped : IsOraclePPTOn
      (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
      (encPair encBits (encPair encSt encUnary))
      (fun ⟨caller, req, sk⟩ =>
        cappedBridgeHandler sigBound com tag S policy bound Q caller req sk) := by
    have hpre := hhandler.preprocess hcapPre
    have hif : ComputableInPolyTime
        (fun p : BridgeCaller PolicyState × (Unit × List Bool) × (BridgeState PolicyState × ℕ) =>
          decide (p.2.2.2 < Q p.1 ∧ p.2.1.2.length ≤ Q p.1))
        (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary)) encBool := by
      have hcnt := ((ComputableInPolyTime.snd encCaller
        (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary))).snd').snd'
      have hlen := ComputableInPolyTime.length_bits.comp
        (((ComputableInPolyTime.snd encCaller
          (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary))).fst').snd')
      have hq := hQ.comp (ComputableInPolyTime.fst encCaller
        (encPair (encPair (encFinEnum Unit) encBits) (encPair encSt encUnary)))
      have h1 := ComputableInPolyTime.unary_lt.comp (hcnt.prod hq)
      have h2 := ComputableInPolyTime.unary_le.comp (hlen.prod hq)
      exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun p => by
        simp [Bool.decide_and]
    have hmapPost : ComputableInPolyTime
        (fun p : (BridgeCaller PolicyState × (Unit × List Bool) × (BridgeState PolicyState × ℕ)) ×
            (List Bool × BridgeState PolicyState) =>
          (p.2.1, (p.2.2, p.1.2.2.2 + 1)))
        (encPair (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
          (encPair encBits encSt))
        (encPair encBits (encPair encSt encUnary)) := by
      have hp := ComputableInPolyTime.fst
        (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
        (encPair encBits encSt)
      have hr := ComputableInPolyTime.snd
        (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
        (encPair encBits encSt)
      have hcnt := (((ComputableInPolyTime.snd encCaller _).comp hp).snd').snd'
      exact hr.fst'.prod (hr.snd'.prod
        (ComputableInPolyTime.unary_add.comp (hcnt.prod (ComputableInPolyTime.const 1))))
    have hnoneC : ComputableInPolyTime
        (fun p : BridgeCaller PolicyState × (Unit × List Bool) × (BridgeState PolicyState × ℕ) =>
          (([] : List Bool), p.2.2))
        (encHandlerCall encCaller (encFinEnum Unit) (encPair encSt encUnary))
        (encPair encBits (encPair encSt encUnary)) :=
      (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
        ((ComputableInPolyTime.snd encCaller _).snd')
    exact IsOraclePPTOn.ite hif (hpre.map_with hmapPost)
      (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) hnoneC)
  have hprepA : ComputableInPolyTime (fun a : BridgeCaller PolicyState => a.1)
      encCaller encParamInput :=
    ComputableInPolyTime.fst encParamInput encP
  have hinitA : ComputableInPolyTime
      (fun a : BridgeCaller PolicyState => ((⟨a.2, [], [], []⟩ : BridgeState PolicyState), 0))
      encCaller (encPair encSt encUnary) := by
    have hpst := ComputableInPolyTime.snd encParamInput encP
    have hst : ComputableInPolyTime
        (fun a : BridgeCaller PolicyState => (⟨a.2, [], [], []⟩ : BridgeState PolicyState))
        encCaller encSt :=
      encIssuerState_mk_polyTime encP hpst (ComputableInPolyTime.const [])
        (ComputableInPolyTime.const []) (ComputableInPolyTime.const [])
    exact hst.prod (ComputableInPolyTime.const 0)
  let inv (a : BridgeCaller PolicyState) (sk : BridgeState PolicyState × ℕ) : Prop :=
    sk.2 ≤ Q a ∧
    (encP sk.1.policyState).length ≤ (encP a.2).length + sk.2 * pStep a ∧
    (∀ t ∈ sk.1.pending, (encAgreedTicket t).length ≤ ticketMax a) ∧
    (encSt sk.1).length ≤ (encSt ⟨a.2, [], [], []⟩).length + sk.2 * maxOut a
  have hsub := hA.on.run_interpret_preprocess_open_of_polyBounded
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encPair encSt encUnary)
    (prepare := fun a : BridgeCaller PolicyState => a.1)
    (initial := fun a : BridgeCaller PolicyState =>
      ((⟨a.2, [], [], []⟩ : BridgeState PolicyState), 0))
    hprepA hcapped hinitA inv
    (fun a => ⟨Nat.zero_le _, (by simp), (fun _ h => by cases h), (by simp)⟩)
    hR_poly
    (fun a req ⟨st, k⟩ ⟨hkQ, hpstLen, hpendMem, hstLen⟩ result hres => by
      dsimp only at hkQ hpstLen hpendMem hstLen
      by_cases hguard : k < Q a ∧ req.2.length ≤ Q a
      · rw [cappedBridgeHandler, ite_eq_left hguard, OracleComp.mem_supportWith_map_iff] at hres
        obtain ⟨res, hresB, rfl⟩ := hres
        obtain ⟨ExtState, oracle, ext, ext', hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hresB
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
        have hlenFull := hhandlerLen (a.1, req, st) ExtState oracle ext ext' res hmem
        have hstBound : (encSt st).length ≤ maxSt a := by
          have := hinitSt a
          have := Nat.mul_le_mul_right (maxOut a) hkQ
          dsimp only [maxSt]
          omega
        have hnBound : a.1.1 ≤ (encCaller a).length := by
          dsimp only [encCaller, encParamInput]; enc_len
        have hkeysIn : a.1.2.length ≤ (encCaller a).length := by
          dsimp only [encCaller, encParamInput]; enc_len
        have hres1Len : res.1.length ≤ R a req.2 := by
          have h1 : res.1.length ≤ (encPair encBits encSt res).length := by enc_len
          have hR1 :
              hC * (2 * (encCaller a).length + 4 * Q a + 2 * maxSt a + 20) ^ hD ≤
                R a req.2 := by
            dsimp only [R]
            omega
          refine h1.trans (hlenFull.trans ?_)
          refine Nat.le_trans (Nat.mul_le_mul_left hC (Nat.pow_le_pow_left ?_ hD)) hR1
          have hunit : (encFinEnum Unit req.1).length < Nat.card Unit :=
            length_encFinEnum_lt (α := Unit) req.1
          simp only [Nat.card_eq_fintype_card, Fintype.card_unit] at hunit
          have hparamIn : (encParamInput a.1).length ≤ (encCaller a).length := by
            dsimp only [encCaller]
            enc_len
          have hstB := hstBound
          dsimp only [encSt] at hstB
          dsimp only [encHandlerCall]
          enc_len at hparamIn ⊢
        have hparamIn : 2 * a.1.1 + 1 + a.1.2.length ≤ (encCaller a).length := by
          dsimp only [encCaller, encParamInput]; enc_len
        have hpstMax : (encP st.policyState).length ≤ maxPst a := by
          have ha2 : (encP a.2).length ≤ (encCaller a).length := by
            dsimp only [encCaller]; enc_len
          exact hpstLen.trans (Nat.add_le_add ha2 (Nat.mul_le_mul_right _ hkQ))
        have hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pDecBound a := by
          have hp := hkeysBound a.1.2
          have hck : (wordPairDecoder.decode a.1.2).2.length ≤
              (encWordPair (wordPairDecoder.decode a.1.2)).length := by
            dsimp only [encWordPair]; enc_len
          exact hck.trans (hp.trans (Nat.mul_le_mul_left pc
            (Nat.pow_le_pow_left (by simp only [encBits_apply]; omega) pd)))
        have hqdec : (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ qDecBound a :=
          (hdecBound req.2).trans (Nat.mul_le_mul_left dc
            (Nat.pow_le_pow_left (by simp [encBits_apply]; omega) dd))
        have hpstSame : (encP st.policyState).length ≤ (encP a.2).length + (k + 1) * pStep a := by
          calc (encP st.policyState).length ≤ (encP a.2).length + k * pStep a := hpstLen
            _ ≤ (encP a.2).length + (k + 1) * pStep a := by nlinarith
        have hstepInv :
            (encP res.2.policyState).length ≤ (encP a.2).length + (k + 1) * pStep a ∧
            (∀ t ∈ res.2.pending, (encAgreedTicket t).length ≤ ticketMax a) ∧
            (encSt res.2).length ≤ (encSt st).length + maxOut a := by
          dsimp only [bridgeHandlerWord] at hresB
          cases hq : draftQueryDecoder.decode req.2 with
          | agreeIssue ctx hint =>
            rw [hq] at hresB
            rw [OracleComp.mem_supportWith_map_iff] at hresB
            obtain ⟨polRes, hpolS, rfl⟩ := hresB
            have hpol := (ProbOracleComp.support_sample _).subset hpolS
            have hctxH : (encPair encBits encBits (ctx, hint)).length ≤ qDecBound a := by
              have hq1 := hqdec
              rw [hq, encDraftQuery_agreeIssue] at hq1
              enc_len at hq1 ⊢
            have hpstStep : (encP polRes.2).length ≤ (encP st.policyState).length + pStep a := by
              refine (hpolicy.agreeIssue_state_le a.1.1 (wordPairDecoder.decode a.1.2).2 ctx hint
                st.policyState polRes hpol).trans (Nat.add_le_add_left ?_ _)
              refine (hpgBound (a.1.1, encPair encBits encBits (ctx, hint))).trans
                (Nat.mul_le_mul_left gC (Nat.pow_le_pow_left ?_ gD))
              have hch := hctxH
              dsimp only [encParamInput]
              enc_len at hch ⊢
            have hpst' : (encP polRes.2).length ≤ (encP a.2).length + (k + 1) * pStep a := by
              calc (encP polRes.2).length ≤ (encP st.policyState).length + pStep a := hpstStep
                _ ≤ (encP a.2).length + k * pStep a + pStep a := Nat.add_le_add_right hpstLen _
                _ = (encP a.2).length + (k + 1) * pStep a := by ring
            have hagLen : (encPair (encOption encNat) encP polRes).length ≤ agreeMax a := by
              refine (hagreeLen ((a.1.1, (wordPairDecoder.decode a.1.2).2), (ctx, hint),
                st.policyState) polRes hpol).trans (Nat.mul_le_mul_left aC
                  (Nat.pow_le_pow_left ?_ aD))
              have hch := hctxH
              dsimp only [encParamInput]
              enc_len at hch ⊢
            rcases polRes with ⟨_ | amt, pst'⟩
            · dsimp only at hpstStep
              refine ⟨hpst', hpendMem, ?_⟩
              dsimp only [encSt, maxOut]
              enc_len [encIssuerState_apply]
            · dsimp only at hpstStep
              have hamtLen : (encNat amt).length ≤ agreeMax a := by
                have h1 : (encNat amt).length ≤
                    (encPair (encOption encNat) encP (some amt, pst')).length := by enc_len
                exact h1.trans hagLen
              have hctxLen : ctx.length ≤ qDecBound a := by
                have h1 : ctx.length ≤ (encPair encBits encBits (ctx, hint)).length := by enc_len
                exact h1.trans hctxH
              have htickLen : (encAgreedTicket ⟨ctx, amt⟩).length ≤ ticketMax a := by
                dsimp only [ticketMax]
                enc_len [encAgreedTicket_apply]
              refine ⟨hpst', fun t ht => ?_, ?_⟩
              · simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hpendMem t ht
                · exact htickLen
              · dsimp only [encSt, maxOut]
                have hpendLen :=
                  length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
                enc_len [encIssuerState_apply]
          | issue ireq =>
            rw [hq] at hresB
            dsimp only [issueBranchHandler] at hresB
            have hireqLen : (encDraftIssueRequest ireq).length ≤ qDecBound a := by
              have hq1 := hqdec
              rw [hq, encDraftQuery_issue] at hq1
              enc_len at hq1 ⊢
            cases hacc : acceptDraftIssue (com a.1.1 (wordPairDecoder.decode a.1.2).2)
                (bound a.1.1) ireq st with
            | none =>
              rw [hacc] at hresB
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresB
              exact ⟨hpstSame, hpendMem, Nat.le_add_right _ _⟩
            | some creq =>
              rw [hacc] at hresB
              rw [OracleComp.mem_supportWith_map_iff] at hresB
              obtain ⟨raw, -, rfl⟩ := hresB
              cases hdec : (Decoder.option Decoder.bits).decode raw with
              | none => exact ⟨hpstSame, hpendMem, Nat.le_add_right _ _⟩
              | some sig =>
                simp only [acceptDraftIssue] at hacc
                rcases hlkp : st.pending[ireq.ticket]? with _ | agreed
                · simp [hlkp] at hacc
                · rw [hlkp] at hacc
                  dsimp only at hacc
                  split_ifs at hacc
                  have hcreqEq : creq = Conservation.Request.issue
                      ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier,
                        ireq.opening⟩ :=
                    (Option.some.inj hacc).symm
                  have hagMem : agreed ∈ st.pending := List.mem_of_getElem? hlkp
                  have htickA : (encAgreedTicket agreed).length ≤ ticketMax a :=
                    hpendMem agreed hagMem
                  have hcreqLen : (Conservation.encWordRequest creq).length ≤ creqMax a := by
                    have hb : (Conservation.encWordRequest creq).length ≤
                        rc * ((Conservation.encWordRequest creq).length + 1) ^ rd := by
                      simpa only [encBits_apply] using hreqEncBound creq
                    refine hb.trans (Nat.mul_le_mul_left rc (Nat.pow_le_pow_left ?_ rd))
                    rw [hcreqEq, encWordRequest_issue]
                    enc_len [Conservation.encIssueRequest_apply,
                      encAgreedTicket_apply, encDraftIssueRequest_apply] at htickA hireqLen ⊢
                  have htickI : (encNat ireq.ticket).length ≤ qDecBound a := by
                    enc_len [encDraftIssueRequest_apply] at hireqLen ⊢
                  refine ⟨hpstSame, hpendMem, ?_⟩
                  dsimp only [encSt, maxOut]
                  have haccLen := length_encList_append_singleton Conservation.encWordRequest
                    st.accepted creq
                  enc_len [encIssuerState_apply, Conservation.encRequestLog]
          | spend sreq =>
            rw [hq] at hresB
            dsimp only [spendBranchHandler] at hresB
            have hsreqLen : (encDraftSpendRequest sreq).length ≤ qDecBound a := by
              have hq1 := hqdec
              rw [hq, encDraftQuery_spend] at hq1
              enc_len at hq1 ⊢
            by_cases hpre : acceptDraftSpendPre (com a.1.1 (wordPairDecoder.decode a.1.2).2) Prod.mk
                (Conservation.pairScheme S tag a.1.1) (bound a.1.1)
                (wordPairDecoder.decode a.1.2).1 st sreq = true
            · rw [ite_eq_left hpre] at hresB
              rw [OracleComp.mem_supportWith_bind_iff] at hresB
              obtain ⟨polRes, hpolS, hresB⟩ := hresB
              have hpol := (ProbOracleComp.support_sample _).subset hpolS
              have hpstStep : (encP polRes.2).length ≤ (encP st.policyState).length + pStep a := by
                refine (hpolicy.chooseRefund_state_le a.1.1 (wordPairDecoder.decode a.1.2).2
                  sreq.ctx sreq.nullifier sreq.debit sreq.changeCommitment st.policyState
                  polRes hpol).trans (Nat.add_le_add_left ?_ _)
                refine (hpgBound (a.1.1, encPair encBits (encPair encBits (encPair encNat encBits))
                  (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment))).trans
                  (Nat.mul_le_mul_left gC (Nat.pow_le_pow_left ?_ gD))
                dsimp only [encParamInput]
                enc_len [encDraftSpendRequest_apply] at hsreqLen ⊢
              have hpst' : (encP polRes.2).length ≤ (encP a.2).length + (k + 1) * pStep a := by
                calc (encP polRes.2).length ≤ (encP st.policyState).length + pStep a := hpstStep
                  _ ≤ (encP a.2).length + k * pStep a + pStep a := Nat.add_le_add_right hpstLen _
                  _ = (encP a.2).length + (k + 1) * pStep a := by ring
              have hrefLen : (encPair (encOption encNat) encP polRes).length ≤ refundMax a := by
                refine (hrefundLen ((a.1.1, (wordPairDecoder.decode a.1.2).2),
                  (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment),
                  st.policyState) polRes hpol).trans (Nat.mul_le_mul_left rC
                    (Nat.pow_le_pow_left ?_ rD))
                dsimp only [encParamInput]
                enc_len [encDraftSpendRequest_apply] at hsreqLen ⊢
              cases hrf : polRes.1 with
              | none =>
                rw [hrf] at hresB
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresB
                refine ⟨hpst', hpendMem, ?_⟩
                dsimp only [encSt, maxOut]
                enc_len [encIssuerState_apply]
              | some refund =>
                rw [hrf] at hresB
                dsimp only at hresB
                by_cases hlt : refund < bound a.1.1
                · rw [ite_eq_left hlt] at hresB
                  rw [OracleComp.mem_supportWith_map_iff] at hresB
                  obtain ⟨raw, -, rfl⟩ := hresB
                  cases (Decoder.option Decoder.bits).decode raw with
                  | none =>
                    refine ⟨hpst', hpendMem, ?_⟩
                    dsimp only [encSt, maxOut]
                    enc_len [encIssuerState_apply]
                  | some sig =>
                    have hnatR : (encNat refund).length ≤ refundMax a := by
                      have h1 : (encNat refund).length ≤
                          (encPair (encOption encNat) encP (polRes.1, polRes.2)).length := by
                        rw [hrf]
                        enc_len
                      exact h1.trans hrefLen
                    have hcreqLen :
                        (Conservation.encWordRequest
                          (Conservation.Request.spend (sreq.toSpendRequest refund))).length ≤
                          creqMax a := by
                      have hb :
                          (Conservation.encWordRequest
                              (Conservation.Request.spend
                                (sreq.toSpendRequest refund))).length ≤
                            rc *
                              ((Conservation.encWordRequest
                                  (Conservation.Request.spend
                                    (sreq.toSpendRequest refund))).length + 1) ^ rd := by
                        simpa only [encBits_apply] using
                          hreqEncBound (Conservation.Request.spend (sreq.toSpendRequest refund))
                      refine hb.trans (Nat.mul_le_mul_left rc (Nat.pow_le_pow_left ?_ rd))
                      rw [encWordRequest_spend]
                      enc_len [Conservation.encSpendRequest_apply,
                        DraftSpendRequest.toSpendRequest,
                        encDraftSpendRequest_apply] at hsreqLen hnatR ⊢
                    refine ⟨hpst', hpendMem, ?_⟩
                    dsimp only [encSt, maxOut]
                    have haccLen := length_encList_append_singleton Conservation.encWordRequest
                      st.accepted (Conservation.Request.spend (sreq.toSpendRequest refund))
                    enc_len [encIssuerState_apply, Conservation.encRequestLog]
                · rw [ite_eq_right hlt] at hresB
                  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresB
                  refine ⟨hpst', hpendMem, ?_⟩
                  dsimp only [encSt, maxOut]
                  enc_len [encIssuerState_apply]
            · rw [ite_eq_right hpre] at hresB
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresB
              exact ⟨hpstSame, hpendMem, Nat.le_add_right _ _⟩
        have hstNext :
            (encSt res.2).length ≤ (encSt ⟨a.2, [], [], []⟩).length + (k + 1) * maxOut a := by
          calc (encSt res.2).length ≤ (encSt st).length + maxOut a := hstepInv.2.2
            _ ≤ (encSt ⟨a.2, [], [], []⟩).length + k * maxOut a + maxOut a :=
              Nat.add_le_add_right hstLen _
            _ = (encSt ⟨a.2, [], [], []⟩).length + (k + 1) * maxOut a := by ring
        have hpairEnc :
            (encPair encSt encUnary (res.2, k + 1)).length ≤
              (encPair encSt encUnary (st, k)).length + R a req.2 := by
          have hs := hstepInv.2.2
          dsimp only [R]
          enc_len
        exact ⟨⟨hguard.1, hstepInv.1, hstepInv.2.1, hstNext⟩, hres1Len, hpairEnc⟩
      · rw [cappedBridgeHandler, ite_eq_right hguard] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨⟨hkQ, hpstLen, hpendMem, hstLen⟩, Nat.zero_le _, Nat.le_add_right _ _⟩)
  have hrun : IsOraclePPTOn encCaller encBits (fun a : BridgeCaller PolicyState =>
      (fun p : List Bool × BridgeState PolicyState => p.1) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (bridgeHandlerWord sigBound com tag S policy bound a.1.1 a.1.2))
          (A a.1.1 a.1.2)).run ⟨a.2, [], [], []⟩) := by
    have hmap := hsub.map (f := fun r : List Bool × (BridgeState PolicyState × ℕ) => (r.1, r.2.1))
      (ComputableInPolyTime.fst encBits (encPair encSt encUnary) |>.prod
        ((ComputableInPolyTime.snd encBits (encPair encSt encUnary)).fst'))
    have hcongr := hmap.congr fun a ExtState oracle ext =>
      runWith_cappedBridgeHandler_eq sigBound com tag S policy bound Q a
        (hqb a.1.1 a.1.2).1 (hqb a.1.1 a.1.2).2 ⟨a.2, [], [], []⟩ oracle ext
    exact hcongr.map (ComputableInPolyTime.fst encBits encSt)
  have hinit : IsOraclePPTOn (Operation := Unit) encParamInput encP fun p =>
      ProbOracleComp.sample ((policy.policy p.1 (wordPairDecoder.decode p.2).2).init) :=
    (IsPPTOn.isOraclePPTOn (Operation := Unit) hpolicy.init).preprocess
      ((ComputableInPolyTime.fst encUnary encBits).prod
        (wordPairDecoder.computableInPolyTime.comp
          (ComputableInPolyTime.snd encUnary encBits)).snd')
  have hcomb := IsOraclePPTOn.bind_with
    (second := fun (p : ℕ × List Bool) (pst₀ : PolicyState) =>
      (fun r : List Bool × BridgeState PolicyState => r.1) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (bridgeHandlerWord sigBound com tag S policy bound p.1 p.2))
          (A p.1 p.2)).run ⟨pst₀, [], [], []⟩)
    hinit hrun
  exact (hcomb.congr fun p State oracle s => by
    simp only [bridgeAdversaryWord, bind_pure_comp]).isOraclePPT

/-! ### Exact PMF law equalities and asymptotic word-level conservation theorem -/

/-- Exact simulation equality at bit-string word instances: running `Conservation`'s extracted
conservation experiment on `(bridgeAdversaryWord ... A).toTyped n ck` produces the exact same
Boolean law as running it on `IssuerBridge.bridgeAdversary ... (A.toTyped n ck)`, covering the
certified word program's single unforgeability/binding world whenever `sigBound` bounds `S.sign`
outputs. -/
theorem eval_bridgeAdversaryWord_eq
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (hsigBound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (Conservation.extractedConservationExperiment (com n ck) Prod.mk
      (Conservation.pairScheme S tag n)
      ((bridgeAdversaryWord sigBound com tag S policy bound A).toTyped n ck)) =
      ProbComp.eval (Conservation.extractedConservationExperiment (com n ck) Prod.mk
        (Conservation.pairScheme S tag n)
        (bridgeAdversary (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (A.toTyped n ck))) := by
  rw [← eval_extractedDraftConservationExperiment_eq (com n ck) Prod.mk
    (Conservation.pairScheme S tag n) (policy.policy n ck) (bound n) (A.toTyped n ck)]
  simp only [Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    extractedDraftConservationExperiment, runExtractedDraftConservation,
    ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [WordDraftAdversary.toTyped, bridgeAdversaryWord,
    Conservation.WordExtractedAdversary.toTyped]
  rw [wordPairDecoder.decode_enc]
  let St := IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState
  let Log := List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) × Option (List Bool))
  let extLogOracle req log := ProbComp.eval
    (ProbOracleComp.logOracle
      (Conservation.extractedIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
        (pk, sk)) req log)
  let wordExtLogOracle (req : Unit × List Bool) (log : Log) : PMF (List Bool × Log) :=
    (extLogOracle (Conservation.wordRequestDecoder.decode req.2) log).map
      (Prod.map (encOption encBits) id)
  let draftOracle : Unit × List Bool → StateT St PMF (List Bool) :=
    fun req st =>
      let q := draftQueryDecoder.decode req.2
      (ProbComp.eval (draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
        (policy.policy n ck) (bound n) (pk, sk) q st)).map
        fun (ans, st') => (encDraftReplyFor q ans, st')
  let joint : Unit × List Bool → StateT (St × Log) PMF (List Bool) :=
    fun q state =>
      (ProbOracleComp.runWith wordExtLogOracle
        (bridgeHandlerWord sigBound com tag S policy bound n (encWordPair (pk, ck)) q state.1)
        state.2).map fun ((a, b), c) => (a, b, c)
  have hlhs :
      ProbComp.eval
          ((ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                encOption encBits <$>
                  ProbOracleComp.query (Conservation.wordRequestDecoder.decode req.2))
              (do
                let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
                let st₀ : St := ⟨pst₀, [], [], []⟩
                let result ←
                  (OracleComp.interpret
                      (OracleComp.sumHandler
                        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                        (bridgeHandlerWord sigBound com tag S policy bound n
                          (encWordPair (pk, ck))))
                      (A n (encWordPair (pk, ck)))).run st₀
                return result.1)).runLogWith
            (Conservation.extractedIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
              (pk, sk))) =
        (ProbComp.eval (policy.policy n ck).init).bind fun pst₀ =>
          (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (⟨pst₀, [], [], []⟩, [])).map
            fun (ctx, _, log) => (ctx, log) := by
    simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
    dsimp only [Function.comp_def]
    have hword :
        (fun req : Unit × List Bool =>
          ProbOracleComp.runWith extLogOracle
            (encOption encBits <$>
              ProbOracleComp.query (Conservation.wordRequestDecoder.decode req.2))) =
          wordExtLogOracle := by
      funext req log
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    rw [ProbOracleComp.runWith_simulate, hword, ProbOracleComp.runWith_run_interpret]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  have hrhs (pst₀ : PolicyState) :
      ProbComp.eval
          (((ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                let q := draftQueryDecoder.decode req.2
                encDraftReplyFor q <$> ProbOracleComp.query q)
              (A n (encWordPair (pk, ck)))).runState
            (draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
              (policy.policy n ck) (bound n) (pk, sk))).run ⟨pst₀, [], [], []⟩) =
        ProbOracleComp.runWith draftOracle (A n (encWordPair (pk, ck))) ⟨pst₀, [], [], []⟩ := by
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
    congr 1
  rw [hlhs]
  simp only [PMF.bind_bind, PMF.bind_map, ProbComp.eval_pure, PMF.pure_map]
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  let st₀ : St := ⟨pst₀, [], [], []⟩
  have htakeSig (tgt sig : List Bool)
      (hsig : sig ∈ (ProbComp.eval (S.sign sk tgt)).support) :
      List.take (1 + sigBound n tgt.length) (encOption encBits (some sig)) =
        encOption encBits (some sig) := by
    have hlen : sig.length ≤ sigBound n tgt.length := hsigBound n (pk, sk) hkeys tgt sig hsig
    rw [encOption_some, Nat.add_comm 1, List.take_succ_cons,
      List.take_of_length_le (by simpa [encBits_apply] using hlen)]
  have hcertify_mem (noneReply : List Bool)
      (creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      (tgt : List Bool)
      (htgt : tgt = tag (creq.signedMessage Prod.mk).1 (creq.signedMessage Prod.mk).2)
      (rejSt : St) (commit : List Bool → List Bool × St) (log : Log)
      (hreq : Conservation.acceptRequest (com n ck) Prod.mk (Conservation.pairScheme S tag n) pk
        (log.map Prod.fst) creq = true)
      (hrej : rejSt.accepted = log.map Prod.fst)
      (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [creq])
      {ans : List Bool} {st' : St} {log' : Log}
      (hmem : ((ans, st'), log') ∈ (ProbOracleComp.runWith wordExtLogOracle
        ((fun raw =>
          match (Decoder.option Decoder.bits).decode raw with
          | none => (noneReply, rejSt)
          | some sig => commit sig) <$>
          (List.take (1 + sigBound n tgt.length) <$>
            ProbOracleComp.query ((), Conservation.encWordRequest creq))) log).support) :
      st'.accepted = log'.map Prod.fst := by
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query] at hmem
    dsimp only [wordExtLogOracle, extLogOracle, ProbOracleComp.logOracle,
      Conservation.extractedIssuerOracle] at hmem
    rw [Conservation.wordRequestDecoder.decode_enc, hreq] at hmem
    simp only [↓reduceIte, Conservation.pairScheme, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def, PMF.mem_support_map_iff, Prod.ext_iff] at hmem
    obtain ⟨sig, hmemSig, hEq⟩ := hmem
    have hsig : sig ∈ (ProbComp.eval (S.sign sk tgt)).support := by
      rw [htgt]
      simpa using hmemSig
    have hdec : (Decoder.option Decoder.bits).decode
        (List.take (1 + sigBound n tgt.length) (encOption encBits (some sig))) = some sig := by
      rw [htakeSig tgt sig hsig, (Decoder.option Decoder.bits).decode_enc]
    simp only [Prod.map, id_eq] at hEq
    obtain ⟨hpair, rfl⟩ := hEq
    rw [hdec] at hpair
    dsimp only at hpair
    obtain ⟨_, rfl⟩ := hpair
    simp [hacc sig, hrej]
  have hcertify_eq (noneReply : List Bool)
      (creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      (tgt : List Bool)
      (htgt : tgt = tag (creq.signedMessage Prod.mk).1 (creq.signedMessage Prod.mk).2)
      (rejSt : St) (commit : List Bool → List Bool × St) (log : Log)
      (hreq : Conservation.acceptRequest (com n ck) Prod.mk (Conservation.pairScheme S tag n) pk
        (log.map Prod.fst) creq = true) :
      ((ProbOracleComp.runWith wordExtLogOracle
        ((fun raw =>
          match (Decoder.option Decoder.bits).decode raw with
          | none => (noneReply, rejSt)
          | some sig => commit sig) <$>
          (List.take (1 + sigBound n tgt.length) <$>
            ProbOracleComp.query ((), Conservation.encWordRequest creq))) log).map
          fun (p, _) => p) =
        (ProbComp.eval (S.sign sk tgt)).bind fun sig => PMF.pure (commit sig) := by
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    dsimp only [wordExtLogOracle, extLogOracle, ProbOracleComp.logOracle,
      Conservation.extractedIssuerOracle]
    rw [Conservation.wordRequestDecoder.decode_enc, hreq]
    simp only [↓reduceIte, Conservation.pairScheme, ProbComp.eval_map, Function.comp_def, PMF.map,
      PMF.bind_bind, PMF.pure_bind]
    rw [← htgt]
    refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    have hmemSig : sig ∈ (ProbComp.eval (S.sign sk tgt)).support := by simpa using hsig
    simp only [htakeSig tgt sig hmemSig, (Decoder.option Decoder.bits).decode_enc, Prod.map, id_eq]
  have hissueTgt (st : St) (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
      (creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      (hacc : acceptDraftIssue (com n ck) (bound n) ireq st = some creq) :
      tag ireq.commitment 0 =
        tag (creq.signedMessage Prod.mk).1 (creq.signedMessage Prod.mk).2 := by
    simp only [acceptDraftIssue] at hacc
    rcases hlkp : st.pending[ireq.ticket]? with _ | agreed
    · simp only [hlkp] at hacc
      nomatch hacc
    · rw [hlkp] at hacc
      dsimp only at hacc
      split_ifs at hacc
      rw [← Option.some.inj hacc]
      rfl
  have hpreserve (q : Unit × List Bool) (state : St × Log)
      (hstate : state.1.accepted = state.2.map Prod.fst) :
      ∀ (ans : List Bool) (next : St × Log),
        (ans, next) ∈ (joint q state).support → next.1.accepted = next.2.map Prod.fst := by
    rcases state with ⟨st, log⟩
    dsimp only at hstate
    intro ans next hnext
    rcases next with ⟨nextSt, nextLog⟩
    simp only [joint, PMF.mem_support_map_iff, Prod.ext_iff] at hnext
    obtain ⟨⟨⟨a, st'⟩, log'⟩, hmem, hmk⟩ := hnext
    obtain ⟨rfl, rfl⟩ := hmk.2
    simp only [bridgeHandlerWord, wordPairDecoder.decode_enc] at hmem
    cases hq : draftQueryDecoder.decode q.2 with
    | agreeIssue ctx hint =>
      rw [hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp,
        PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨amt?, pst'⟩, _, hEq⟩ := hmem
      cases amt? <;> simp only [Function.comp_def, Prod.map, id_eq, Prod.ext_iff] at hEq <;>
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hEq <;> exact hstate
    | issue ireq =>
      rw [hq] at hmem
      dsimp only [issueBranchHandler] at hmem
      cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
      | none =>
        rw [hacc, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.ext_iff] at hmem
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
        exact hstate
      | some creq =>
        rw [hacc] at hmem
        dsimp only at hmem
        exact hcertify_mem (encOption encBits none) creq (tag ireq.commitment 0)
          (hissueTgt st ireq creq hacc) st
          (fun sig => (encOption encBits (some sig),
            { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] }))
          log (hstate ▸ acceptRequest_of_acceptDraftIssue hacc) hstate (fun _ => rfl) hmem
    | spend sreq =>
      rw [hq] at hmem
      dsimp only [spendBranchHandler] at hmem
      split_ifs at hmem with hpre
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          PMF.mem_support_bind_iff] at hmem
        obtain ⟨⟨refund?, pst'⟩, _, hmem⟩ := hmem
        dsimp only [Function.comp_def] at hmem
        cases hrf : refund? with
        | none =>
          rw [hrf, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.ext_iff] at hmem
          obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
          exact hstate
        | some refund =>
          rw [hrf] at hmem
          dsimp only at hmem
          split_ifs at hmem with hlt
          · exact hcertify_mem (encOption encSpendReply none)
              (.spend (sreq.toSpendRequest refund)) (tag sreq.changeCommitment refund) rfl
              { st with policyState := pst' }
              (fun sig => (encOption encSpendReply (some ⟨refund, sig⟩),
                { st with
                  policyState := pst'
                  accepted := st.accepted ++ [.spend (sreq.toSpendRequest refund)] }))
              log (hstate ▸ acceptRequest_of_acceptDraftSpendPre hpre refund) hstate
              (fun _ => rfl) hmem
          · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.ext_iff] at hmem
            obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
            exact hstate
      · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.ext_iff] at hmem
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
        exact hstate
  have hinv := ProbOracleComp.runWith_invariant joint
    (fun p => p.1.accepted = p.2.map Prod.fst) hpreserve
    (A n (encWordPair (pk, ck))) (st₀, []) rfl
  have hproj :
      (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun (ctx, p) => (ctx, p.1)) =
        ProbOracleComp.runWith draftOracle (A n (encWordPair (pk, ck))) st₀ := by
    refine ProbOracleComp.runWith_map_state_of_invariant joint draftOracle Prod.fst
      (fun p => p.1.accepted = p.2.map Prod.fst) hpreserve (fun q ⟨st, log⟩ hstate => ?_)
      (A n (encWordPair (pk, ck))) (st₀, []) rfl
    dsimp only [joint, draftOracle] at hstate ⊢
    simp only [PMF.map_comp, Function.comp_def, bridgeHandlerWord, wordPairDecoder.decode_enc]
    cases hq : draftQueryDecoder.decode q.2 with
    | agreeIssue ctx hint =>
      dsimp only
      rw [show draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.agreeIssue ctx hint) st =
        (draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.agreeIssue ctx hint)).run st from rfl,
        run_draftIssuerOracle_agreeIssue]
      simp only [encDraftReplyFor, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
        Function.comp_def]
      congr 1 with ⟨_ | amt, pst'⟩ : 1 <;> rfl
    | issue ireq =>
      dsimp only [issueBranchHandler, encDraftReplyFor]
      rw [show draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.issue ireq) st =
        (draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.issue ireq)).run st from rfl,
        run_draftIssuerOracle_issue]
      cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
      | none =>
        simp only [ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]
      | some creq =>
        dsimp only
        have hcreqTgt := hissueTgt st ireq creq hacc
        have hce := hcertify_eq (encOption encBits none) creq (tag ireq.commitment 0) hcreqTgt st
          (fun sig => (encOption encBits (some sig),
            { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] }))
          log (hstate ▸ acceptRequest_of_acceptDraftIssue hacc)
        rw [hce, hcreqTgt]
        simp only [Conservation.pairScheme, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map]
    | spend sreq =>
      dsimp only [spendBranchHandler, encDraftReplyFor]
      rw [show draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.spend sreq) st =
        (draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (pk, sk) (.spend sreq)).run st from rfl,
        run_draftIssuerOracle_spend]
      dsimp only [draftReply]
      split_ifs with hpre
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [PMF.bind_map, PMF.map_bind]
        rw [ProbComp.eval_bind, PMF.map_bind]
        congr 1 with ⟨_ | refund, pst'⟩ : 1 <;> dsimp only [Function.comp_def]
        · rw [ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
        · by_cases hlt : refund < bound n
          · simp only [hlt, ↓reduceIte]
            have hce := hcertify_eq (encOption encSpendReply none)
              (.spend (sreq.toSpendRequest refund)) (tag sreq.changeCommitment refund) rfl
              { st with policyState := pst' }
              (fun sig => (encOption encSpendReply (some ⟨refund, sig⟩),
                { st with
                  policyState := pst'
                  accepted := st.accepted ++ [.spend (sreq.toSpendRequest refund)] }))
              log (hstate ▸ acceptRequest_of_acceptDraftSpendPre hpre refund)
            rw [hce]
            simp only [Conservation.pairScheme, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map_bind, PMF.pure_map]
            rfl
          · simp only [hlt, ↓reduceIte]
            rw [ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
      · rw [ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
  have haccMap :
      (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun p => Conservation.extractedConservationAccept
            (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
            (Commitment := List Bool) (PK := List Bool) (Sig := List Bool)
            { publicKey := pk, targetCtx := p.1, log := p.2.2 }) =
        (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun p => Conservation.extractedConservationAccept
            (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
            (Commitment := List Bool) (PK := List Bool) (Sig := List Bool)
            { publicKey := pk, targetCtx := p.1, log := p.2.1.accepted.map (·, none) }) := by
    simp only [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ctx, st', log'⟩ hmem => ?_
    have heq := hinv ctx (st', log') hmem
    dsimp only at heq
    simp only [Conservation.extractedConservationAccept, List.map_map, Function.comp_def,
      List.map_id', heq]
  have hLHS :
      ((ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun (ctx, _, log) => (ctx, log))).bind
          (fun a => PMF.map (Conservation.extractedConservationAccept (Nullifier := List Bool)
            (Context := List Bool) (Opening := List Bool) (Commitment := List Bool)
            (PK := List Bool) (Sig := List Bool))
            (PMF.pure ⟨pk, a.1, a.2⟩)) =
        (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun p => Conservation.extractedConservationAccept
            (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
            (Commitment := List Bool) (PK := List Bool) (Sig := List Bool)
            { publicKey := pk, targetCtx := p.1, log := p.2.2 }) := by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have hRHS :
      (ProbOracleComp.runWith draftOracle (A n (encWordPair (pk, ck))) st₀).bind
          (fun p => PMF.pure (extractedDraftConservationAccept ⟨pk, p.1, p.2.accepted⟩)) =
        (ProbOracleComp.runWith joint (A n (encWordPair (pk, ck))) (st₀, [])).map
          (fun p => Conservation.extractedConservationAccept
            (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
            (Commitment := List Bool) (PK := List Bool) (Sig := List Bool)
            { publicKey := pk, targetCtx := p.1, log := p.2.1.accepted.map (·, none) }) := by
    rw [← hproj, PMF.bind_map]
    simp only [extractedDraftConservationAccept, PMF.map, Function.comp_def]
  simp_rw [hrhs pst₀]
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    hLHS.trans (haccMap.trans hRHS.symm)

/-- Word-level extracted draft-style VOLE-ACT credit-conservation game: sample `ck ← sampleList n`
and execute `extractedDraftConservationExperiment` with `wordNoteCom H n ck`,
`pairScheme S wordTag n`, `policy.policy n ck`, `bound n`, and `A.toTyped n ck`. -/
@[expose] noncomputable def extractedDraftConservationWordGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
    (A.toTyped n ck)

/-- Exact `PMF` law equality equating `extractedDraftConservationWordGame` with
`Conservation.extractedConservationWordGame` running `bridgeAdversaryWord`. -/
theorem eval_extractedDraftConservationWordGame_eq
    (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (hsigBound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) :
    ProbComp.eval (extractedDraftConservationWordGame S H policy bound A n) =
      ProbComp.eval (Conservation.extractedConservationWordGame S H
        (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S policy
          bound A) n) := by
  simp only [extractedDraftConservationWordGame, Conservation.extractedConservationWordGame,
    ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_extractedDraftConservationExperiment_eq]
  exact (eval_bridgeAdversaryWord_eq sigBound (Conservation.wordNoteCom H) Conservation.wordTag S
    hsigBound policy bound A n ck).symm

/-- Word-level draft-issuer credit conservation in `extractedDraftConservationWordGame`, proved
directly from `S.EUFCMA`, `CollisionResistant H`, and the uniform strict PPT certificates for
`H`, `policy`, `bound`, and `A`, introducing no new hardness assumptions. -/
theorem negligible_extractedDraftConservationWordGame
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hH : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordDraftAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (extractedDraftConservationWordGame S H policy bound A n))) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hsigBound
  have hcert := isOraclePPT_bridgeAdversaryWord (hsigBound := hsigPoly)
    (hcom := Conservation.computableInPolyTime_wordNoteCom hHPoly)
    (htag := Conservation.computableInPolyTime_wordTag) S hpolicy hbound hA
  have heq (n : ℕ) :
      Game.succProbability
          (ProbComp.eval (extractedDraftConservationWordGame S H policy bound A n)) =
        Game.succProbability
          (ProbComp.eval (Conservation.extractedConservationWordGame S H
            (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S
              policy bound A) n)) := by
    simp only [Game.succProbability,
      eval_extractedDraftConservationWordGame_eq sigBound S hsigBound H policy bound A n]
  simpa only [heq] using
    Conservation.negligible_extractedConservationWordGame S hS H hHPoly hH
      (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S policy
        bound A) hcert

end Cslib.Crypto.AnonymousToken.IssuerBridge
