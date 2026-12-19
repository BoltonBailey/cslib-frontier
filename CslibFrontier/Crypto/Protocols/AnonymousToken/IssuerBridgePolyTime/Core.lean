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
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Core encodings, handlers, and handler PPT proofs for the draft-issuer bridge

Defines the word encodings and total decoders for draft-issuer requests and replies, the
word-level adversary/policy interface (`WordDraftAdversary`, `WordIssuerPolicy`,
`WordIssuerPolicy.IsPPT`), the stateful handler (`bridgeHandlerWord`) and reduction program
(`bridgeAdversaryWord`), and the handler-level oracle-PPT bound `isOraclePPTOn_bridgeHandlerWord`.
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
    (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))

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

/-- Total decoder for `encIssueAgreement`. -/
@[expose] def issueAgreementDecoder : Decoder encIssueAgreement :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun (t, a) => ⟨t, a⟩) (fun r => (r.ticket, r.amount))
    (fun _ => rfl) (fun (t, a) => (encIssueAgreement_apply ⟨t, a⟩).symm)

/-- Total decoder for `encSpendReply`. -/
@[expose] def spendReplyDecoder : Decoder encSpendReply :=
  (Decoder.pair Decoder.nat Decoder.bits).map
    (fun (r, s) => ⟨r, s⟩) (fun x => (x.refund, x.signature))
    (fun _ => rfl) (fun (r, s) => (encSpendReply_apply ⟨r, s⟩).symm)

/-- Encode each dependent `draftReply` variant as an encoded option word. -/
@[expose] def encDraftReplyFor :
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      draftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encSilentOption encIssueAgreement r
  | .issue _, r => encSilentOption encBits r
  | .spend _, r => encSilentOption encSpendReply r

/-! ### Word adversary, word issuer policy, and certified reduction program -/

/-- A word-level extracted draft-style VOLE-ACT adversary querying encoded `DraftQuery` words
and returning a target context bit string. -/
abbrev WordDraftAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool)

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
    (encProd encParamInput (encProd (encProd encBits encBits) encP))
    (encProd (encSilentOption encNat) encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, hint⟩, pst⟩ => ((W.policy n ck).agreeIssue ctx hint).run pst)
  /-- Spend-refund choice is uniform strict PPT in `(n, ck, ctx, nf, debit, cc, pst)`. -/
  chooseRefund : IsPPTOn
    (encProd encParamInput
      (encProd (encProd encBits (encProd encBits (encProd encNat encBits))) encP))
    (encProd (encSilentOption encNat) encP)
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
        policyGrowth n (encProd encBits encBits (ctx, hint))
  /-- Every `.chooseRefund` outcome grows `encP pst` by at most
  `policyGrowth n (ctx, nf, debit, cc)`. -/
  chooseRefund_state_le : ∀ n ck ctx nf debit cc pst res,
    res ∈ (ProbComp.eval (((W.policy n ck).chooseRefund ctx nf debit cc).run pst)).support →
      (encP res.2).length ≤ (encP pst).length +
        policyGrowth n
          (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc))

/-- Query the external `Conservation` function oracle on channel `op` for `creq` with
`1 + sigBound n tgt.length` reply-prefix truncation, returning `(noneReply, rejSt)` on `none` and
`commit sig` on `some sig`. -/
@[expose] def certifyWordQuery {Operation PolicyState : Type} (op : Operation)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (tgt : List Bool)
    (creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (noneReply : List Bool)
    (rejSt :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (commit : List Bool → List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Operation (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  (fun raw =>
    match (Decoder.option Decoder.bits).decode raw with
    | none => (noneReply, rejSt)
    | some sig => commit sig) <$>
    (List.take (1 + sigBound n tgt.length) <$>
      ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
        (op, Conservation.encWordRequest creq))

/-- Issue branch of stateful draft-issuer bridges: validate `ireq` via `acceptDraftIssue` and
forward accepted requests through `certifyWordQuery op`. -/
@[expose] def issueBranchHandler {Operation PolicyState : Type} (op : Operation)
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Operation (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encSilentOption encBits none, st)
  | some creq =>
      certifyWordQuery op sigBound n (tag ireq.commitment 0) creq (encSilentOption encBits none) st
        fun sig =>
        (encSilentOption encBits (some sig),
          { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] })

/-- Spend branch of `bridgeHandlerWord`: check `acceptDraftSpendPre`, sample `policy.chooseRefund`,
enforce `refund < bound n`, and forward accepted requests through `certifyWordQuery ()`. -/
@[expose] def spendBranchHandler {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Unit (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if acceptDraftSpendPre (com n ck) Prod.mk (Conservation.pairScheme S tag n) (bound n) spk st sreq
  then do
    let res ← ProbOracleComp.sample
      (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
        sreq.changeCommitment).run st.policyState)
    let st' := { st with policyState := res.2 }
    match res.1 with
    | none => pure (encSilentOption encSpendReply none, st')
    | some refund =>
        if refund < bound n then
          let creq := Conservation.Request.spend (sreq.toSpendRequest refund)
          certifyWordQuery () sigBound n (tag sreq.changeCommitment refund) creq
            (encSilentOption encSpendReply none) st' fun sig =>
              (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                { st' with accepted := st'.accepted ++ [creq] })
        else
          pure (encSilentOption encSpendReply none, st')
  else
    pure (encSilentOption encSpendReply none, st)

/-- Stateful handler for `bridgeAdversaryWord`: executes policy state, ticket checks, `(V4)`
`< bound n` checks, and forwards accepted `.issue` / `.spend` requests to the external
`Conservation` function oracle with `1 + sigBound n tgt.length` prefix truncation. -/
@[expose] def bridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Unit
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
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
  | .issue ireq => issueBranchHandler () sigBound com tag bound n ck ireq st
  | .spend sreq => spendBranchHandler sigBound com tag S policy bound n spk ck sreq st

/-- Uniform word realization of `IssuerBridge.bridgeAdversary`. -/
@[expose] def bridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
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

/-! ### Handler polynomial-time and oracle-PPT lemmas -/

private abbrev BridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

/-- Arguments `(((n, ck), st), ireq)` of the `.issue` branch. -/
private abbrev IssueCall (PolicyState : Type) :=
  ((ℕ × List Bool) × BridgeState PolicyState) ×
    DraftIssueRequest (List Bool) (List Bool) (List Bool)

/-- Arguments `((((n, ck), spk), st), sreq)` of the `.spend` branch. -/
private abbrev SpendCall (PolicyState : Type) :=
  (((ℕ × List Bool) × List Bool) × BridgeState PolicyState) ×
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- Arguments `((n, keys), req, st)` of `bridgeHandlerWord`. -/
private abbrev HandlerCall (PolicyState : Type) :=
  (ℕ × List Bool) × (Unit × List Bool) × BridgeState PolicyState

/-- `DraftSpendRequest.toSpendRequest` is computable in polynomial time. -/
theorem computableInPolyTime_toSpendRequest :
    ComputableInPolyTime
      (fun p : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × ℕ =>
        p.1.toSpendRequest p.2)
      (encProd encDraftSpendRequest encNat) Conservation.encSpendRequest := by
  realize_ppt [DraftSpendRequest.toSpendRequest]

private theorem computableInPolyTime_requestIssue :
    ComputableInPolyTime (Conservation.Request.issue (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encIssueRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInl _ _)

/-- `Conservation.Request.spend` is computable in polynomial time. -/
theorem computableInPolyTime_requestSpend :
    ComputableInPolyTime (Conservation.Request.spend (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encSpendRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInr _ _)

attribute [local fun_prop] computableInPolyTime_toSpendRequest computableInPolyTime_requestIssue
  computableInPolyTime_requestSpend

/-- Case split an `IsOraclePPTOn` oracle computation over a polynomial-time `DraftQuery`. -/
theorem isOraclePPTOn_draftQueryCases {Caller β Operation : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller →
      DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encDraftQuery)
    {onAgree : Caller → List Bool → List Bool → FunctionOracleComp Operation β}
    {onIssue : Caller → DraftIssueRequest (List Bool) (List Bool) (List Bool) →
      FunctionOracleComp Operation β}
    {onSpend : Caller →
      DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      FunctionOracleComp Operation β}
    (hAgree : IsOraclePPTOn (encProd encIn (encProd encBits encBits)) encOut
      (fun p => onAgree p.1 p.2.1 p.2.2))
    (hIssue : IsOraclePPTOn (encProd encIn encDraftIssueRequest) encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsOraclePPTOn (encProd encIn encDraftSpendRequest) encOut
      (fun p => onSpend p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .agreeIssue ctx hint => onAgree a ctx hint
      | .issue req => onIssue a req
      | .spend req => onSpend a req := by
  have hsum : ComputableInPolyTime (fun a => draftQueryEquiv (q a)) encIn
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)) :=
    (ComputableInPolyTime.of_eq (f := draftQueryEquiv)
      (encOut := encSum (encProd encBits encBits)
        (encSum encDraftIssueRequest encDraftSpendRequest)) fun _ => rfl).comp hq
  exact (IsOraclePPTOn.sumElim hsum hAgree (IsOraclePPTOn.sumElimSnd hIssue hSpend)).of_eq
    fun a => by cases q a <;> rfl

section HandlerPPT

variable {PolicyState : Type} {encP : PolicyState ↪ List Bool}
  (sigBound : ℕ → ℕ → ℕ)
  (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
  (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
  (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)

private theorem computableInPolyTime_acceptDraftIssue
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) ×
          DraftIssueRequest (List Bool) (List Bool) (List Bool) =>
        acceptDraftIssue (com p.1.1.1 p.1.1.2) (bound p.1.1.1) p.2 p.1.2)
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encSilentOption Conservation.encWordRequest) := by
  let EIn := encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest
  have hlkp : ComputableInPolyTime (fun p : IssueCall PolicyState => p.1.2.pending[p.2.ticket]?)
      EIn (encSilentOption encAgreedTicket) :=
    (ComputableInPolyTime.listGetD_binary none (encIn := EIn)
      (l := fun p : IssueCall PolicyState => p.1.2.pending.map some) (i := fun p => p.2.ticket)
      (.mapWith ((ComputableInPolyTime.optionSome encAgreedTicket).comp
        (.snd encBool encAgreedTicket)) (.const true) (by fun_prop))
      (by fun_prop)).of_enc_eq fun p => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases p.1.2.pending[p.2.ticket]? <;> rfl
  have hcomEq := ComputableInPolyTime.decide_eq'
    (hcom.comp (encIn := encProd EIn encAgreedTicket)
      (g := fun q : IssueCall PolicyState × AgreedTicket (List Bool) =>
        (q.1.1.1, ⟨q.1.2.nullifier, q.2.ctx, q.2.amount, q.1.2.opening⟩)) (by fun_prop))
    (right := fun q => q.1.2.commitment) (by fun_prop)
  realize_ppt [acceptDraftIssue]

private theorem computableInPolyTime_acceptDraftSpendPre
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : SpendCall PolicyState =>
        acceptDraftSpendPre (com p.1.1.1.1 p.1.1.1.2) Prod.mk
          (Conservation.pairScheme S tag p.1.1.1.1) (bound p.1.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      encBool := by
  have hacc := (Conservation.computableInPolyTime_acceptRequest com hcom tag htag S).comp
    (encIn := encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
      encDraftSpendRequest) (g := fun p : SpendCall PolicyState =>
      ((p.1.1.1, p.1.1.2), p.1.2.accepted, .spend (p.2.toSpendRequest 0))) (by fun_prop)
  dsimp only [acceptDraftSpendPre, DraftSpendRequest.withinRange]
  fun_prop

/-- `issueBranchHandler op` is uniform strict oracle PPT over any oracle operation channel `op`. -/
theorem isOraclePPTOn_issueBranchHandler {Operation : Type} [DecidableEq Operation]
    [Finite Operation]
    (op : Operation)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn (Operation := Operation)
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ => issueBranchHandler op sigBound com tag bound n ck ireq st) := by
  have _ := computableInPolyTime_acceptDraftIssue (encP := encP) com bound hcom hbound
  realize_ppt [issueBranchHandler, certifyWordQuery]

private theorem isOraclePPTOn_spendBranchHandler
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨⟨n, ck⟩, spk⟩, st⟩, sreq⟩ =>
        spendBranchHandler sigBound com tag S policy bound n spk ck sreq st) := by
  have _ := computableInPolyTime_acceptDraftSpendPre (encP := encP) com tag S bound
    hcom htag hbound
  have _ := hpolicy.chooseRefund
  realize_ppt [spendBranchHandler, certifyWordQuery]

/-- `bridgeHandlerWord` is uniform strict oracle PPT in its handler arguments whenever `sigBound`,
`com`, `tag`, `policy`, and `bound` are efficient. -/
theorem isOraclePPTOn_bridgeHandlerWord
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        bridgeHandlerWord sigBound com tag S policy bound caller.1 caller.2 req st) := by
  dsimp only [bridgeHandlerWord, encHandlerCall]
  refine isOraclePPTOn_draftQueryCases
    (q := fun p : HandlerCall PolicyState => draftQueryDecoder.decode p.2.1.2) ?_ ?_ ?_ ?_
  · fun_prop
  · have _ := hpolicy.agreeIssue
    realize_ppt
  · have _ := isOraclePPTOn_issueBranchHandler (encP := encP) sigBound com tag bound ()
      hsigBound hcom htag hbound
    realize_ppt
  · have _ := isOraclePPTOn_spendBranchHandler sigBound com tag S policy bound
      hsigBound hcom htag hpolicy hbound
    realize_ppt

end HandlerPPT

/-! ### Shared polynomial-growth invariants for stateful draft-issuer bridges -/

private theorem mem_support_certifyWordQuery {Operation PolicyState : Type} {op : Operation}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool}
    {creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {noneReply : List Bool}
    {rejSt :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    {commit : List Bool → List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    {res : List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    (h : res ∈ OracleComp.support
      (certifyWordQuery op sigBound n tgt creq noneReply rejSt commit)) :
    res = (noneReply, rejSt) ∨ ∃ sig, res = commit sig := by
  supp_cases h [certifyWordQuery, OracleComp.support] with ⟨raw, -, rfl⟩
  cases (Decoder.option Decoder.bits).decode raw with
  | none => exact .inl rfl
  | some sig => exact .inr ⟨sig, rfl⟩

/-- Encoding of `((n, keys), pst₀)` used as the caller input to stateful draft-issuer bridges. -/
abbrev encBridgeCaller {PolicyState : Type} (encP : PolicyState ↪ List Bool) :
    ((ℕ × List Bool) × PolicyState) ↪ List Bool :=
  encProd encParamInput encP

/-- Encoding of policy outputs `(Option ℕ) × PolicyState` under silent option framing. -/
abbrev encPolicyOut {PolicyState : Type} (encP : PolicyState ↪ List Bool) :
    (Option ℕ × PolicyState) ↪ List Bool :=
  encProd (encSilentOption encNat) encP

/-- Encoding of `(ctx, nf, debit, changeCommitment)` passed to `policy.chooseRefund`. -/
abbrev encRefundArgs : (List Bool × List Bool × ℕ × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encNat encBits))

/-- Polynomial-degree and coefficient constants governing state-growth bounds in stateful
draft-issuer bridges (`IssuerBridgePolyTime` and `DraftUOVBridgePolyTime`). -/
structure BridgePolyConsts where
  /-- Query-count polynomial coefficient. -/
  qC : ℕ
  /-- Query-count polynomial degree. -/
  qD : ℕ
  /-- Key-pair decoder length-bound coefficient. -/
  pc : ℕ
  /-- Key-pair decoder length-bound degree. -/
  pd : ℕ
  /-- Draft-query decoder length-bound coefficient. -/
  dc : ℕ
  /-- Draft-query decoder length-bound degree. -/
  dd : ℕ
  /-- Policy-state growth polynomial coefficient. -/
  gC : ℕ
  /-- Policy-state growth polynomial degree. -/
  gD : ℕ
  /-- `agreeIssue` output length-bound coefficient. -/
  aC : ℕ
  /-- `agreeIssue` output length-bound degree. -/
  aD : ℕ
  /-- `chooseRefund` output length-bound coefficient. -/
  rC : ℕ
  /-- `chooseRefund` output length-bound degree. -/
  rD : ℕ

/-- Total query budget polynomial for caller `((n, keys), pst₀)`. -/
abbrev BridgePolyConsts.Q {PolicyState : Type} (B : BridgePolyConsts) :
    (ℕ × List Bool) × PolicyState → ℕ
  | ((n, keys), _) => B.qC * (n + keys.length + 2) ^ B.qD

/-- Decoded draft-query bit-length bound for caller `a`. -/
abbrev BridgePolyConsts.qDecBound {PolicyState : Type} (B : BridgePolyConsts)
    (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  B.dc * (B.Q a + 1) ^ B.dd

/-- Decoded key-pair bit-length bound for caller `a`. -/
abbrev BridgePolyConsts.pDecBound {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  B.pc * ((encBridgeCaller encP a).length + 1) ^ B.pd

/-- Per-query encoded `PolicyState` growth step bound for caller `a`. -/
abbrev BridgePolyConsts.pStep {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  B.gC * (2 * (encBridgeCaller encP a).length + 2 * B.qDecBound a + 2) ^ B.gD

/-- Maximum encoded `PolicyState` length along any `Q`-query execution. -/
abbrev BridgePolyConsts.maxPst {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  (encBridgeCaller encP a).length + B.Q a * B.pStep encP a

/-- Maximum encoded input length to `policy.agreeIssue` or `policy.chooseRefund`. -/
abbrev BridgePolyConsts.polIn {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  2 * (encBridgeCaller encP a).length + 2 * B.pDecBound encP a +
    2 * B.qDecBound a + 2 * B.maxPst encP a + 10

/-- Combined upper bound on encoded outputs of `policy.agreeIssue` and `policy.chooseRefund`. -/
abbrev BridgePolyConsts.polMax {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  B.aC * B.polIn encP a ^ B.aD + B.rC * B.polIn encP a ^ B.rD

/-- Maximum encoded `AgreedTicket` length stored in `st.pending`. -/
abbrev BridgePolyConsts.ticketMax {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  2 * B.qDecBound a + 2 * B.polMax encP a + 2

/-- Per-step encoded `IssuerState` growth bound for stateful draft-issuer handlers. -/
abbrev BridgePolyConsts.maxOut {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) : ℕ :=
  2 * B.pStep encP a + 8 * B.ticketMax encP a + 8 * B.qDecBound a + 4 * B.polMax encP a + 40

private theorem BridgePolyConsts.polyBounded_maxOut {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) :
    PolyBounded (fun a : (ℕ × List Bool) × PolicyState => (encBridgeCaller encP a).length)
      (B.maxOut encP) := by
  change PolyBounded (fun a : (ℕ × List Bool) × PolicyState => (encBridgeCaller encP a).length)
    (fun a => B.maxOut encP a)
  dsimp only [BridgePolyConsts.maxOut, BridgePolyConsts.polMax, BridgePolyConsts.polIn,
    BridgePolyConsts.ticketMax, BridgePolyConsts.maxPst, BridgePolyConsts.pStep,
    BridgePolyConsts.pDecBound, BridgePolyConsts.qDecBound, BridgePolyConsts.Q,
    encBridgeCaller, encParamInput]
  growth_poly

/-- Step-indexed invariant tracking `PolicyState` linear growth and `pending` ticket sizes. -/
abbrev BridgePolyConsts.inv {PolicyState : Type} (B : BridgePolyConsts)
    (encP : PolicyState ↪ List Bool) (a : (ℕ × List Bool) × PolicyState) (k : ℕ)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    Prop :=
  (encP st.policyState).length ≤ (encP a.2).length + k * B.pStep encP a ∧
    ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ B.ticketMax encP a

/-- Bundled polynomial length bounds for a `WordIssuerPolicy`. -/
structure BridgePolicyCerts {PolicyState : Type} (encP : PolicyState ↪ List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (policyGrowth : ℕ → List Bool → ℕ) where
  /-- Shared polynomial constants. -/
  consts : BridgePolyConsts
  /-- Polynomial bound on `policyGrowth`. -/
  hpgBound : ∀ n w, policyGrowth n w ≤
    consts.gC * ((encParamInput (n, w)).length + 1) ^ consts.gD
  /-- Polynomial bound on `policy.agreeIssue` outputs. -/
  hagreeLen : ∀ n ck ctx hint pst res,
    res ∈ (ProbComp.eval (((policy.policy n ck).agreeIssue ctx hint).run pst)).support →
    (encPolicyOut encP res).length ≤
      consts.aC * ((encProd encParamInput (encProd encWordPair encP)
        ((n, ck), (ctx, hint), pst)).length + 1) ^ consts.aD
  /-- Polynomial bound on `policy.chooseRefund` outputs. -/
  hrefundLen : ∀ n ck ctx nf debit cc pst res,
    res ∈ (ProbComp.eval
        (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst)).support →
    (encPolicyOut encP res).length ≤
      consts.rC * ((encProd encParamInput (encProd encRefundArgs encP)
        ((n, ck), (ctx, nf, debit, cc), pst)).length + 1) ^ consts.rD

/-- Single-step policy growth and output-length bound shared across `agreeIssue` and `chooseRefund`
in both `IssuerBridgePolyTime` and `DraftUOVBridgePolyTime`. -/
theorem bridge_policyStep {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : BridgePolyConsts) {policyGrowth : ℕ → List Bool → ℕ}
    (hpgBound : ∀ n w, policyGrowth n w ≤ B.gC * ((encParamInput (n, w)).length + 1) ^ B.gD)
    (n : ℕ) (keys : List Bool) (pst₀ : PolicyState)
    (k : ℕ) (hk : k < B.Q ((n, keys), pst₀))
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (hpstLen : (encP st.policyState).length ≤
      (encP pst₀).length + k * B.pStep encP ((n, keys), pst₀))
    (hpendMem : ∀ t ∈ st.pending,
      (encAgreedTicket t).length ≤ B.ticketMax encP ((n, keys), pst₀))
    (hckLen : (wordPairDecoder.decode keys).2.length ≤ B.pDecBound encP ((n, keys), pst₀))
    {X : Type} (encX : X ↪ List Bool) (x : X) (polRes : Option ℕ × PolicyState)
    {C D : ℕ} (hx : (encX x).length ≤ B.qDecBound ((n, keys), pst₀))
    (hgrow : (encP polRes.2).length ≤ (encP st.policyState).length + policyGrowth n (encX x))
    (hout : (encPolicyOut encP polRes).length ≤
      C * ((encProd encParamInput (encProd encX encP)
        ((n, (wordPairDecoder.decode keys).2), x, st.policyState)).length + 1) ^ D) :
    (encP polRes.2).length ≤ (encP st.policyState).length + B.pStep encP ((n, keys), pst₀) ∧
    (encPolicyOut encP polRes).length ≤ C * B.polIn encP ((n, keys), pst₀) ^ D ∧
    (B.inv encP ((n, keys), pst₀) (k + 1) { st with policyState := polRes.2 } ∧
      (encIssuerState encP { st with policyState := polRes.2 }).length ≤
        (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀)) := by
  have hpstMax : (encP st.policyState).length ≤ B.maxPst encP ((n, keys), pst₀) := by
    have hm := Nat.mul_le_mul_right (B.pStep encP ((n, keys), pst₀)) hk.le
    dsimp only [BridgePolyConsts.maxPst, encBridgeCaller]
    enc_len [encParamInput]
  have hg : policyGrowth n (encX x) ≤ B.pStep encP ((n, keys), pst₀) := by
    refine (hpgBound n (encX x)).trans ?_
    dsimp only [BridgePolyConsts.pStep, encBridgeCaller]
    gcongr B.gC * ?_ ^ B.gD
    enc_len [encParamInput]
  refine ⟨by omega, hout.trans ?_, ⟨?_, hpendMem⟩, ?_⟩
  · dsimp only [BridgePolyConsts.polIn, encBridgeCaller]
    gcongr C * ?_ ^ D
    enc_len [encParamInput]
  · dsimp only
    rw [Nat.succ_mul]
    omega
  · dsimp only [BridgePolyConsts.maxOut]
    enc_len [encIssuerState_apply]

private theorem bridge_certifyAcceptedStep {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {op : Operation} (B : BridgePolyConsts) (a : (ℕ × List Bool) × PolicyState) (k : ℕ)
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool}
    {creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {noneReply : List Bool}
    {st rejSt :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    {reply : List Bool → List Bool} {cons : List ℕ}
    {res : List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    (hres : res ∈ OracleComp.support
      (certifyWordQuery op sigBound n tgt creq noneReply rejSt fun sig =>
        (reply sig, { rejSt with consumed := cons, accepted := rejSt.accepted ++ [creq] })))
    (hrej : B.inv encP a (k + 1) rejSt ∧
      (encIssuerState encP rejSt).length ≤ (encIssuerState encP st).length + B.maxOut encP a)
    (hpst : (encP rejSt.policyState).length ≤ (encP st.policyState).length + B.pStep encP a)
    (hpend : rejSt.pending = st.pending) (hcons0 : rejSt.consumed = st.consumed)
    (hacc0 : rejSt.accepted = st.accepted)
    (hbound : 2 * (encList encNat cons).length + 2 * (Conservation.encWordRequest creq).length ≤
      2 * (encList encNat rejSt.consumed).length + 4 * B.ticketMax encP a +
        4 * B.qDecBound a + 2 * B.polMax encP a + 16) :
    B.inv encP a (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + B.maxOut encP a := by
  rcases mem_support_certifyWordQuery hres with rfl | ⟨sig, rfl⟩
  · exact hrej
  · have hacc := length_encList_append_singleton Conservation.encWordRequest rejSt.accepted creq
    refine ⟨hrej.1, ?_⟩
    dsimp only [BridgePolyConsts.maxOut]
    rw [hcons0] at hbound
    rw [hacc0] at hacc
    rw [hpend, hacc0]
    enc_len [encIssuerState_apply, Conservation.encRequestLog]

private theorem agreeTicket_le_ticketMax {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : BridgePolyConsts) (a : (ℕ × List Bool) × PolicyState) {ctx hint : List Bool} (amt : ℕ)
    {pst' : PolicyState}
    (hqdec : (encWordPair (ctx, hint)).length + 1 ≤ B.qDecBound a)
    (hout : (encPolicyOut encP (some amt, pst')).length ≤ B.aC * B.polIn encP a ^ B.aD) :
    (encAgreedTicket ⟨ctx, amt⟩).length ≤ B.ticketMax encP a := by
  dsimp only [BridgePolyConsts.ticketMax, BridgePolyConsts.polMax]
  enc_len [encAgreedTicket_apply] at hqdec hout ⊢

private theorem spendReq_encWordRequest_le {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : BridgePolyConsts) (a : (ℕ × List Bool) × PolicyState)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (cons : List ℕ) {refund : ℕ} {pst' : PolicyState}
    (hqdec : (encDraftSpendRequest sreq).length + 1 + 1 ≤ B.qDecBound a)
    (hout : (encPolicyOut encP (some refund, pst')).length ≤ B.rC * B.polIn encP a ^ B.rD) :
    2 * (encList encNat cons).length +
        2 * (Conservation.encWordRequest (.spend (sreq.toSpendRequest refund))).length ≤
      2 * (encList encNat cons).length + 4 * B.ticketMax encP a +
        4 * B.qDecBound a + 2 * B.polMax encP a + 16 := by
  dsimp only [BridgePolyConsts.polMax]
  enc_len [Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
    Conservation.encSpendRequest_apply, DraftSpendRequest.toSpendRequest,
    encDraftSpendRequest_apply] at hqdec hout ⊢

/-- Shared decoded key-length and query-length bounds for stateful draft-issuer bridges. -/
theorem bridge_keys_query_bounds {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : BridgePolyConsts)
    (hkeysBound : ∀ w, (encWordPair (wordPairDecoder.decode w)).length ≤
      B.pc * (w.length + 1) ^ B.pd)
    (hdecBound : ∀ w, (encDraftQuery (draftQueryDecoder.decode w)).length ≤
      B.dc * (w.length + 1) ^ B.dd)
    (n : ℕ) (keys : List Bool) (pst₀ : PolicyState) (word : List Bool)
    (hwordLen : word.length ≤ B.Q ((n, keys), pst₀)) :
    (wordPairDecoder.decode keys).2.length ≤ B.pDecBound encP ((n, keys), pst₀) ∧
      (encDraftQuery (draftQueryDecoder.decode word)).length ≤ B.qDecBound ((n, keys), pst₀) := by
  refine ⟨le_trans ?_ ((hkeysBound keys).trans ?_), (hdecBound word).trans ?_⟩
  · dsimp only [encWordPair]
    enc_len
  · dsimp only [BridgePolyConsts.pDecBound, encBridgeCaller, encParamInput]
    gcongr B.pc * ?_ ^ B.pd
    enc_len [encBits_apply]
  · dsimp only [BridgePolyConsts.qDecBound]
    gcongr B.dc * ?_ ^ B.dd
    omega

/-- Shared `.agreeIssue` support-growth step for stateful draft-issuer bridges. -/
theorem bridge_agreeIssue_support {Operation PolicyState : Type} {encP : PolicyState ↪ List Bool}
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (C : BridgePolicyCerts encP policy policyGrowth) (hpolicy : policy.IsPPT policyGrowth)
    (n : ℕ) (keys : List Bool) (pst₀ : PolicyState)
    (k : ℕ) (hk : k < C.consts.Q ((n, keys), pst₀))
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (hpstLen : (encP st.policyState).length ≤
      (encP pst₀).length + k * C.consts.pStep encP ((n, keys), pst₀))
    (hpendMem : ∀ t ∈ st.pending,
      (encAgreedTicket t).length ≤ C.consts.ticketMax encP ((n, keys), pst₀))
    (hckLen : (wordPairDecoder.decode keys).2.length ≤
      C.consts.pDecBound encP ((n, keys), pst₀))
    {ctx hint : List Bool}
    (hqdec : (encWordPair (ctx, hint)).length + 1 ≤ C.consts.qDecBound ((n, keys), pst₀))
    {res : List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    (hres : res ∈ OracleComp.support
      ((fun polRes : Option ℕ × PolicyState =>
        match polRes.1 with
        | none => (encSilentOption encIssueAgreement none, { st with policyState := polRes.2 })
        | some amt =>
            (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
              { st with policyState := polRes.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
        <$> ProbOracleComp.sample (spec := fun _ : Operation × List Bool => List Bool)
          (((policy.policy n (wordPairDecoder.decode keys).2).agreeIssue ctx hint).run
            st.policyState))) :
    C.consts.inv encP ((n, keys), pst₀) (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤
        (encIssuerState encP st).length + C.consts.maxOut encP ((n, keys), pst₀) := by
  supp_cases hres [OracleComp.support] with ⟨polRes, hpolS, rfl⟩
  have hpol := (ProbOracleComp.support_sample _).subset hpolS
  obtain ⟨hgrow, hout, hkeep'⟩ := bridge_policyStep C.consts C.hpgBound n keys pst₀ k hk st hpstLen
    hpendMem hckLen encWordPair (ctx, hint) polRes (by omega)
    (hpolicy.agreeIssue_state_le _ _ ctx hint _ polRes hpol)
    (C.hagreeLen _ _ ctx hint _ polRes hpol)
  rcases polRes with ⟨_ | amt, pst'⟩
  · exact hkeep'
  · dsimp only at hgrow
    have htick := agreeTicket_le_ticketMax C.consts ((n, keys), pst₀) amt hqdec hout
    have := length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
    refine ⟨⟨hkeep'.1.1, fun t ht => (List.mem_append.1 ht).elim (hpendMem t)
      fun h => List.mem_singleton.1 h ▸ htick⟩, ?_⟩
    dsimp only [BridgePolyConsts.maxOut]
    enc_len [encIssuerState_apply]

/-- Shared `.issue` support-growth step across `issueBranchHandler op`. -/
theorem bridge_issueBranch_support {Operation PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (op : Operation) (B : BridgePolyConsts)
    (n : ℕ) (keys : List Bool) (pst₀ : PolicyState) (k : ℕ)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (hpendMem : ∀ t ∈ st.pending,
      (encAgreedTicket t).length ≤ B.ticketMax encP ((n, keys), pst₀))
    (hkeep : B.inv encP ((n, keys), pst₀) (k + 1) st ∧
      (encIssuerState encP st).length ≤
        (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀))
    {ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool)}
    (hqdec : (encDraftIssueRequest ireq).length + 1 + 1 ≤ B.qDecBound ((n, keys), pst₀))
    {sigBound : ℕ → ℕ → ℕ}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {tag : List Bool → ℕ → List Bool} (bound : ℕ → ℕ)
    {res : List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    (hres : res ∈ OracleComp.support
      (issueBranchHandler op sigBound com tag bound n (wordPairDecoder.decode keys).2 ireq st)) :
    B.inv encP ((n, keys), pst₀) (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤
        (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀) := by
  cases hacc : acceptDraftIssue (com n (wordPairDecoder.decode keys).2) (bound n) ireq st with
  | none =>
    supp_cases hres [issueBranchHandler, hacc, OracleComp.support]
    exact hkeep
  | some creq =>
    simp only [issueBranchHandler, hacc] at hres
    obtain ⟨agreed, hagMem, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
    have htickA := hpendMem agreed hagMem
    refine bridge_certifyAcceptedStep B ((n, keys), pst₀) k hres hkeep (Nat.le_add_right _ _)
      rfl rfl rfl ?_
    enc_len [Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
      Conservation.encIssueRequest_apply, encAgreedTicket_apply, encDraftIssueRequest_apply]
      at htickA hqdec ⊢

/-- Shared `.spend` post-refund support-growth step across `certifyWordQuery op`. -/
theorem bridge_spendSomeStep {Operation PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (op : Operation) (B : BridgePolyConsts)
    (n : ℕ) (keys : List Bool) (pst₀ : PolicyState) (k : ℕ)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (refund : ℕ) (pst' : PolicyState)
    (hqdec : (encDraftSpendRequest sreq).length + 1 + 1 ≤ B.qDecBound ((n, keys), pst₀))
    {sigBound : ℕ → ℕ → ℕ} {tag : List Bool → ℕ → List Bool} (bound : ℕ → ℕ)
    {res : List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState}
    (hres : res ∈ OracleComp.support
      (if refund < bound n then
        certifyWordQuery op sigBound n (tag sreq.changeCommitment refund)
          (.spend (sreq.toSpendRequest refund)) (encSilentOption encSpendReply none)
          { st with policyState := pst' } fun sig =>
            (encSilentOption encSpendReply (some ⟨refund, sig⟩),
              { { st with policyState := pst' } with
                accepted := st.accepted ++ [.spend (sreq.toSpendRequest refund)] })
      else pure (encSilentOption encSpendReply none, { st with policyState := pst' })))
    (hgrow : (encP pst').length ≤ (encP st.policyState).length + B.pStep encP ((n, keys), pst₀))
    (hout : (encPolicyOut encP (some refund, pst')).length ≤
      B.rC * B.polIn encP ((n, keys), pst₀) ^ B.rD)
    (hkeep' : B.inv encP ((n, keys), pst₀) (k + 1) { st with policyState := pst' } ∧
      (encIssuerState encP { st with policyState := pst' }).length ≤
        (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀)) :
    B.inv encP ((n, keys), pst₀) (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤
        (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀) := by
  split_ifs at hres with hlt
  · exact bridge_certifyAcceptedStep B ((n, keys), pst₀) k hres hkeep' hgrow rfl rfl rfl
      (spendReq_encWordRequest_le B ((n, keys), pst₀) sreq st.consumed hqdec hout)
  · supp_cases hres [OracleComp.support]
    exact hkeep'

/-- Shared strict oracle-PPT assembly for stateful draft-issuer bridges (`bridgeAdversaryWord` and
`DraftUOVBridge.romDraftBridgeAdversaryWord`): extracts polynomial query, key/query-decoding, and
policy certificates into `BridgePolicyCerts` and dispatches per-step state growth via
`run_interpret_preprocess_open_of_budget`. -/
theorem isOraclePPT_draftBridge_of_step {Operation PolicyState : Type}
    [DecidableEq Operation] [Finite Operation]
    {encP : PolicyState ↪ List Bool}
    (encOp : Operation ↪ List Bool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {A : ℕ → List Bool → FunctionOracleComp Operation (List Bool)} (hA : IsOraclePPT encBits A)
    (handler : ℕ → List Bool → Operation × List Bool →
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState →
      FunctionOracleComp Operation
        (List Bool ×
          IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState))
    (hHandler : IsOraclePPTOn
      (encProd (encBridgeCaller encP)
        (encProd (encProd encOp encBits) (encIssuerState encP)))
      (encProd encBits (encIssuerState encP))
      (fun p => handler p.1.1.1 p.1.1.2 p.2.1 p.2.2))
    (hStep : ∀ (C : BridgePolicyCerts encP policy policyGrowth),
      (∀ w, (encWordPair (wordPairDecoder.decode w)).length ≤
        C.consts.pc * (w.length + 1) ^ C.consts.pd) →
      (∀ w, (encDraftQuery (draftQueryDecoder.decode w)).length ≤
        C.consts.dc * (w.length + 1) ^ C.consts.dd) →
      ∀ n keys pst₀ k (req : Operation × List Bool) st,
        k < C.consts.Q ((n, keys), pst₀) →
        req.2.length ≤ C.consts.Q ((n, keys), pst₀) →
        C.consts.inv encP ((n, keys), pst₀) k st →
        ∀ res ∈ OracleComp.support (handler n keys req st),
          C.consts.inv encP ((n, keys), pst₀) (k + 1) res.2 ∧
            (encIssuerState encP res.2).length ≤
              (encIssuerState encP st).length + C.consts.maxOut encP ((n, keys), pst₀)) :
    IsOraclePPT encBits (fun n keys => do
      let pst₀ ← ProbOracleComp.sample ((policy.policy n (wordPairDecoder.decode keys).2).init)
      let result ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (handler n keys))
        (A n keys)).run ⟨pst₀, [], [], []⟩
      pure result.1) := by
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  let B : BridgePolyConsts := ⟨qC, qD, pc, pd, dc, dd, gC, gD, aC, aD, rC, rD⟩
  let C : BridgePolicyCerts encP policy policyGrowth :=
    ⟨B, fun n w => hpgBound (n, w), fun n ck ctx hint pst res h => hagreeLen _ res h,
      fun n ck ctx nf debit cc pst res h => hrefundLen _ res h⟩
  have hrun : IsOraclePPTOn (encBridgeCaller encP) (encProd encBits (encIssuerState encP))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (handler a.1.1 a.1.2))
        (A a.1.1 a.1.2)).run ⟨a.2, [], [], []⟩) :=
    hA.on.run_interpret_preprocess_open_of_budget (input := encBridgeCaller encP)
      (operationEncoding := encOp) (stateEncoding := encIssuerState encP)
      (handler := fun a => handler a.1.1 a.1.2)
      (prepare := fun a => a.1) (initial := fun a => ⟨a.2, [], [], []⟩) (budget := B.Q)
      (growth := B.maxOut encP) (.fst _ _) hHandler (by realize_ppt)
      (by
        dsimp only [encBridgeCaller, encParamInput]
        fun_prop)
      (fun a => (hqb a.1.1 a.1.2).1) (fun a => (hqb a.1.1 a.1.2).2) (B.inv encP)
      (fun a => ⟨by simp, fun _ h => by cases h⟩) (B.polyBounded_maxOut encP)
      (fun ⟨⟨n, keys⟩, pst₀⟩ k req st hk hreqLen hinv res hres =>
        hStep C hkeysBound hdecBound n keys pst₀ k req st hk hreqLen hinv res hres)
  have _ := hpolicy.init
  rw [IsOraclePPT]
  realize_ppt

end Cslib.Crypto.AnonymousToken.IssuerBridge
