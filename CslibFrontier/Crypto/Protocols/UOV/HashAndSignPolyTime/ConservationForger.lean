/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level target forger for extracted-ROM VOLE-ACT credit conservation

Defines `WordROMExtractedAdversary`, `pairROMScheme`,
`romExtractedConservationWordGame`, `romTargetForgerWord`, and
`sampledRomTargetForgerWord`, proves uniform strict `IsOraclePPT`, and derives
`romTargetForgerWord_eufCma_negligible`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### Section 3: Asymptotic ROM-extracted VOLE-ACT credit conservation -/

/-- Word-level adversary for the extracted-model lazy-ROM VOLE-ACT credit-conservation game:
channel `false` submits encoded `Conservation.Request`s, channel `true` submits direct random-oracle
word queries, and the adversary outputs the target context word. -/
abbrev WordROMExtractedAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Bool (List Bool)

/-- Lift a `WordROMExtractedAdversary` at security parameter `n` and commitment key `ck` to a
typed `ROMExtractedAdversary` over `List Bool` tokens and `List Bool` RO queries with digest type
`Digest`. -/
@[expose] def WordROMExtractedAdversary.toTyped (A : WordROMExtractedAdversary)
    {Digest : Type} (digestEncoding : Digest ↪ List Bool) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) Digest :=
  fun spk =>
    ProbOracleComp.simulate
      (fun (op, word) =>
        if op then
          ⇑digestEncoding <$> ProbOracleComp.query
            (spec := (fun _ : AnonymousToken.Conservation.Request (List Bool) (List Bool)
              (List Bool) (List Bool) (List Bool) => Option (List Bool)) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inr word)
        else
          ⇑(encSilentOption encBits) <$> ProbOracleComp.query
            (spec := (fun _ : AnonymousToken.Conservation.Request (List Bool) (List Bool)
              (List Bool) (List Bool) (List Bool) => Option (List Bool)) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inl (AnonymousToken.Conservation.wordRequestDecoder.decode word)))
      (A n (AnonymousToken.encWordPair (spk, ck)))

/-- Adapt a word-message ROM signature scheme to `(Commitment × ℕ)` messages via an injective
pairing tag `tag : List Bool → ℕ → List Bool`. -/
@[expose] noncomputable def pairROMScheme {SK Query Digest : Type}
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) Query Digest)
    (tag : List Bool → ℕ → List Bool) :
    ROMSignature.Scheme (List Bool) SK (List Bool × ℕ) (List Bool) Query Digest where
  keyGen := scheme.keyGen
  SignCoins := scheme.SignCoins
  signCoins sk p := scheme.signCoins sk (tag p.1 p.2)
  sign sk p coins := scheme.sign sk (tag p.1 p.2) coins
  verify pk p sig := scheme.verify pk (tag p.1 p.2) sig

/-- Word-level extracted-model VOLE-ACT credit-conservation game in the classical lazy ROM:
samples commitment key `ck ← BitString.sampleList n` and runs `romExtractedConservationExperiment`
under the separate standard-model keyed CRHF `H` (not the RO; via `Conservation.wordNoteCom H n ck`)
and `pairROMScheme (scheme n) Conservation.wordTag`. As in `AnonymousToken.Conservation` and
`romExtractedConservationExperiment`, VOLEitH witness-extraction error and `(V4)` range checks are
outside this extracted-model game. -/
@[expose] noncomputable def romExtractedConservationWordGame {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool) (A : WordROMExtractedAdversary) (n : ℕ) :
    PMF Bool := do
  let ck ← (BitString.sampleList n).eval
  romExtractedConservationExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
    (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
    (A.toTyped (digestEncoding n) n ck)

/-- Deterministic word verifier query builder for `wordDetScheme`: queries the RO directly at
message word `m`. -/
@[expose] def detVerifyQuery (_ : ℕ) (_ m _ : List Bool) : List Bool := m

/-- Deterministic word verifier post-check for `wordDetScheme`: verifies `sys.wordCheck` on the
target digest bits `yWord` and decoded preimage `decodePreimageWord sigWord`. -/
@[expose] def detVerifyCheck (sys : WordTrapdoorPreimageSystem)
    (n : ℕ) (pk _ sigWord yWord : List Bool) : Bool :=
  sys.wordCheck n pk yWord (decodePreimageWord sigWord)

/-- Salted word verifier query builder for `wordSaltedScheme`: extracts the salt prefix of length
`saltLen n` from `sigWord` via `parseSaltedSigWord` and forms `encProd encBits encBits (m, r)`. -/
@[expose] def saltedVerifyQuery (saltLen : ℕ → ℕ)
    (n : ℕ) (_ m sigWord : List Bool) : List Bool :=
  encProd encBits encBits (m, (parseSaltedSigWord (saltLen n) sigWord).1)

/-- Salted word verifier post-check for `wordSaltedScheme`: verifies `sys.wordCheck` on the
target digest bits `yWord` and decoded preimage `(parseSaltedSigWord (saltLen n) sigWord).2`. -/
@[expose] def saltedVerifyCheck (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n : ℕ) (pk _ sigWord yWord : List Bool) : Bool :=
  sys.wordCheck n pk yWord (parseSaltedSigWord (saltLen n) sigWord).2

/-- Word-level conservation request type over `List Bool` fields. -/
abbrev WordConservationRequest : Type :=
  AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
/-- Word-level issue request type over `List Bool` fields. -/
abbrev WordIssueReq :=
  AnonymousToken.Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool)
/-- Word-level spend request type over `List Bool` fields. -/
abbrev WordSpendReq :=
  AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool)

/-- Default empty spend request used when projecting malformed or non-spend word requests. -/
@[expose] def defaultWordSpendReq : WordSpendReq :=
  { ctx := [], nullifier := [], debit := 0, refund := 0, changeCommitment := [],
    oldCredit := 0, oldOpening := [], oldRefund := 0, signature := [],
    newNullifier := [], newCredit := 0, newOpening := [] }

/-- Extract the underlying `WordSpendReq`, falling back to `defaultWordSpendReq` on `.issue`. -/
@[expose] def reqToSpendDefault : WordConservationRequest → WordSpendReq
  | .issue _ => defaultWordSpendReq
  | .spend sr => sr

attribute [local fun_prop]
  AnonymousToken.Conservation.computableInPolyTime_findNoteForgery

/-- `reqToSpendDefault` runs in polynomial time. -/
theorem computableInPolyTime_reqToSpendDefault :
    ComputableInPolyTime reqToSpendDefault AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encSpendRequest :=
  AnonymousToken.Conservation.computableInPolyTime_requestElim
    (fun _ _ => defaultWordSpendReq) (fun _ s => s)
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop) fun r => by cases r <;> rfl

/-- Injecting `WordIssueReq` into `WordConservationRequest` runs in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_wordIssueReq :
    ComputableInPolyTime
      (fun i : WordIssueReq => (AnonymousToken.Conservation.Request.issue i :
        WordConservationRequest))
      AnonymousToken.Conservation.encIssueRequest AnonymousToken.Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv.symm)
    (encIn := AnonymousToken.Conservation.encRequestSum)
    (encOut := AnonymousToken.Conservation.encWordRequest)
    fun r => by cases r <;> rfl).comp
    (ComputableInPolyTime.sumInl AnonymousToken.Conservation.encIssueRequest
      AnonymousToken.Conservation.encSpendRequest)

/-- Injecting `WordSpendReq` into `WordConservationRequest` runs in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_wordSpendReq :
    ComputableInPolyTime
      (fun s : WordSpendReq => (AnonymousToken.Conservation.Request.spend s :
        WordConservationRequest))
      AnonymousToken.Conservation.encSpendRequest AnonymousToken.Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv.symm)
    (encIn := AnonymousToken.Conservation.encRequestSum)
    (encOut := AnonymousToken.Conservation.encWordRequest)
    fun r => by cases r <;> rfl).comp
    (ComputableInPolyTime.sumInr AnonymousToken.Conservation.encIssueRequest
      AnonymousToken.Conservation.encSpendRequest)

/-- Uncurried tuple form of a polynomial-time note commitment function over `encComArgs`. -/
theorem computableInPolyTime_com_prod
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool × ℕ × List Bool =>
        com p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits
        (encProd encNat encBits))))) encBits := by
  refine hcom.comp (g := fun p : ℕ × List Bool × List Bool × List Bool × ℕ × List Bool =>
    ((p.1, p.2.1), ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)) ?_
  fun_prop

/-- Compositional polynomial-time rule for `AnonymousToken.Conservation.wordTag`. -/
@[local fun_prop]
theorem computableInPolyTime_wordTag_app {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List Bool} {t : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encBits)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => AnonymousToken.Conservation.wordTag (c x) (t x)) encIn encBits :=
  AnonymousToken.Conservation.computableInPolyTime_wordTag.comp (hc.prod ht)

/-- Compositional polynomial-time rule for `AnonymousToken.Conservation.hasSpentNullifier`. -/
@[local fun_prop]
theorem computableInPolyTime_hasSpentNullifier_app {γ : Type} {encIn : γ ↪ List Bool}
    {reqs : γ → List WordConservationRequest} {ctx nf : γ → List Bool}
    (hreqs : ComputableInPolyTime reqs encIn AnonymousToken.Conservation.encRequestLog)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hnf : ComputableInPolyTime nf encIn encBits) :
    ComputableInPolyTime
      (fun x => AnonymousToken.Conservation.hasSpentNullifier (reqs x) (ctx x) (nf x))
      encIn encBool :=
  AnonymousToken.Conservation.computableInPolyTime_hasSpentNullifier.comp
    (hreqs.prod (hctx.prod hnf))

private theorem isOraclePPTOn_requestCases {Caller β Operation : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {req : Caller → WordConservationRequest}
    (hreq : ComputableInPolyTime req encIn AnonymousToken.Conservation.encWordRequest)
    {onIssue : Caller → WordIssueReq → FunctionOracleComp Operation β}
    {onSpend : Caller → WordSpendReq → FunctionOracleComp Operation β}
    (hIssue : IsOraclePPTOn (encProd encIn AnonymousToken.Conservation.encIssueRequest)
      encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsOraclePPTOn (encProd encIn AnonymousToken.Conservation.encSpendRequest)
      encOut (fun p => onSpend p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match req a with
      | .issue ir => onIssue a ir
      | .spend sr => onSpend a sr := by
  have hsum : ComputableInPolyTime (fun a => AnonymousToken.Conservation.requestEquiv (req a))
      encIn AnonymousToken.Conservation.encRequestSum :=
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv)
      (encOut := AnonymousToken.Conservation.encRequestSum) fun _ => rfl).comp hreq
  exact (IsOraclePPTOn.sumElim hsum hIssue hSpend).of_eq fun a => by cases req a <;> rfl

/-- Stateful word-level handler for `romTargetForgerWord`: answers issuer requests (`false`) and
direct RO queries (`true`) using `FunctionOracleComp Bool` (`false` for signing `(c, x)` via
`Conservation.wordTag`, `true` for ROM queries), bounding oracle outputs with `sigBound` and
`digestBound`. -/
@[expose] def romTargetForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (caller : ℕ × List Bool × List Bool) (req : Bool × List Bool)
    (accepted : List WordConservationRequest) :
    FunctionOracleComp Bool (List Bool × List WordConservationRequest) :=
  let (n, pk, ck) := caller
  let (isHash, reqWord) := req
  if isHash then do
    let yWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, reqWord)
    return (yWord, accepted)
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode reqWord with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
        let sig ← List.take (sigBound n msg.length) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)
        return (encSilentOption encBits (some sig), accepted ++ [.issue ir])
      else
        return (encSilentOption encBits none, accepted)
    | .spend sr =>
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
            sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
          sr.inputNote.credit sr.oldOpening
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
        let qWord := verifyQuery n pk m₁ sr.signature
        let yWord ← List.take (digestBound n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
        if verifyCheck n pk m₁ sr.signature yWord then do
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let sig ← List.take (sigBound n m₂.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)
          return (encSilentOption encBits (some sig), accepted ++ [.spend sr])
        else
          return (encSilentOption encBits none, accepted)
      else
        return (encSilentOption encBits none, accepted)

/-- Word-level target-forgery reduction wrapping `romTargetForger`: instantiates `romTargetForger`
at the verification-only word scheme built from `verifyQuery`/`verifyCheck` and
`A.toTyped (Function.Embedding.refl _)`, translates its signing and random-oracle queries to
bounded word-oracle queries, and encodes the forged `(c, x)` tag via
`AnonymousToken.Conservation.wordTag`. -/
@[expose] noncomputable def romTargetForgerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (keys : List Bool × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  let (pk, ck) := keys
  let verifyScheme :
      ROMSignature.Scheme (List Bool) Unit (List Bool × ℕ) (List Bool) (List Bool) (List Bool) :=
    { keyGen := PMF.pure ([], ())
      SignCoins := Unit
      signCoins := fun _ _ => PMF.pure ()
      sign := fun _ _ _ => pure []
      verify := fun pk p sig => do
        let y ← OracleComp.query
          (verifyQuery n pk (AnonymousToken.Conservation.wordTag p.1 p.2) sig)
        pure (verifyCheck n pk (AnonymousToken.Conservation.wordTag p.1 p.2) sig y) }
  (fun ((c, x), sig) => (AnonymousToken.Conservation.wordTag c x, sig)) <$>
    ProbOracleComp.simulate
      (fun
        | .inl (c, x) =>
          let msg := AnonymousToken.Conservation.wordTag c x
          List.take (sigBound n msg.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)
        | .inr w =>
          List.take (digestBound n) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, w))
      (romTargetForger (com n ck) verifyScheme
        (A.toTyped (Function.Embedding.refl (List Bool)) n ck) pk)

/-- Key-sampling EUF-CMA wrapper around `romTargetForgerWord`: samples commitment key `ck` via
`BitString.sampleList n` and forwards `(pk, ck)` to `romTargetForgerWord`. -/
@[expose] noncomputable def sampledRomTargetForgerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (pk : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let ck ← ProbOracleComp.sample (BitString.sampleList n)
  romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n (pk, ck)

private theorem isOraclePPTOn_romTargetForgerHandlerWord {sigBound : ℕ → ℕ → ℕ}
    {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd AnonymousToken.encParamInput (encProd encBits encBits)) encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd AnonymousToken.encParamInput (encProd encBits encBits)) encBits) encBool) :
    IsOraclePPTOn
      (encHandlerCall AnonymousToken.encPublicInput encBool
        AnonymousToken.Conservation.encRequestLog)
      (encProd encBits AnonymousToken.Conservation.encRequestLog)
      (fun x => romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck
        x.1 x.2.1 x.2.2) := by
  have hcom' := computableInPolyTime_com_prod hcom
  dsimp only [romTargetForgerHandlerWord, encHandlerCall, AnonymousToken.encPublicInput,
    AnonymousToken.encWordPair, AnonymousToken.Conservation.SpendRequest.inputNote]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine isOraclePPTOn_requestCases (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Push `ProbOracleComp.runWith` through `romTargetForger` instantiated at `A.toTyped`. -/
private theorem eval_runWith_romTargetForger_toTyped {SK Digest OuterState : Type}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool × ℕ) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool) (A : WordROMExtractedAdversary)
    (outer : (q : (List Bool × ℕ) ⊕ List Bool) →
      StateT OuterState PMF
        (ROMSignature.ForgerSpec (List Bool × ℕ) (List Bool) (List Bool) Digest q))
    (s₀ : OuterState) :
    ProbOracleComp.runWith outer
        (romTargetForger (com n ck) scheme (A.toTyped digestEncoding n ck) pk) s₀ =
      (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) (st : List WordConservationRequest × OuterState) =>
          if q.1 then
            (outer (.inr q.2) st.2).map fun (d, s') => (digestEncoding d, (st.1, s'))
          else
            match AnonymousToken.Conservation.wordRequestDecoder.decode q.2 with
            | .issue ir =>
              if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
                (outer (.inl (ir.commitment, 0)) st.2).map fun (sig, s') =>
                  (encSilentOption encBits (some sig), (st.1 ++ [.issue ir], s'))
              else
                PMF.pure (encSilentOption encBits none, st)
            | .spend sr =>
              if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                    sr.changeCommitment) &&
                  decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                  !AnonymousToken.Conservation.hasSpentNullifier st.1 sr.ctx sr.nullifier then
                let tgt := AnonymousToken.Credit.target (com n ck) Prod.mk
                  sr.inputNote sr.oldOpening
                (OracleComp.runWith (fun x => outer (.inr x))
                  (scheme.verify pk tgt sr.signature) st.2).bind fun (ok, s₁) =>
                  if ok then
                    (outer (.inl (sr.changeCommitment, sr.refund)) s₁).map fun (sig, s₂) =>
                      (encSilentOption encBits (some sig), (st.1 ++ [.spend sr], s₂))
                  else
                    PMF.pure (encSilentOption encBits none, (st.1, s₁))
              else
                PMF.pure (encSilentOption encBits none, st))
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀)).map fun (_, acc, s') =>
          let out := match AnonymousToken.Conservation.findNoteForgery acc with
            | some tok =>
              (AnonymousToken.Credit.target (com n ck) Prod.mk tok.payload.message
                tok.payload.opening, tok.signature)
            | none => ((default, 0), default)
          (out, s') := by
  dsimp only [romTargetForger, WordROMExtractedAdversary.toTyped]
  simp only [runWith_norm, pmf_norm]
  rw [PMF.map]
  refine congrArg₂ PMF.bind ?_ (funext fun ⟨_, acc, s'⟩ => ?_)
  · congr 1
    funext ⟨isHash, word⟩ ⟨acc, st⟩
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, romTargetForgerHandler]
      cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        dsimp only [StateT.run]
        split_ifs <;> simp only [runWith_norm, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
      | spend sr =>
        dsimp only [StateT.run]
        split_ifs
        · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret,
            show (fun x => ProbOracleComp.runWith outer
              (ProbOracleComp.query
                (spec := ROMSignature.ForgerSpec (List Bool × ℕ) (List Bool) (List Bool) Digest)
                (.inr x))) =
              (fun x => outer (.inr x)) from funext fun x => funext fun s =>
                ProbOracleComp.runWith_query outer (.inr x) s]
          simp only [pmf_norm]
          refine congrArg (PMF.bind _) (funext fun ⟨ok, s₁⟩ => ?_)
          cases ok <;>
            simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
              ← PMF.bind_pure_comp, Function.comp_def]
        · simp only [runWith_norm, pmf_norm]
    · simp only [↓reduceIte, runWith_norm, pmf_norm, StateT.run, romTargetForgerHandler,
        ← PMF.bind_pure_comp, Function.comp_def]
  · cases hfind : AnonymousToken.Conservation.findNoteForgery acc <;>
      simp only [runWith_norm, pmf_norm, Function.comp_def, hfind]

/-- `romTargetForgerWord` is uniform strict oracle PPT on `(n, (pk, ck))` whenever `sigBound`,
`digestBound`, `com`, `verifyQuery`, `verifyCheck`, and `A` are efficient. -/
theorem isOraclePPTOn_romTargetForgerWord {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn AnonymousToken.encPublicInput AnonymousToken.encWordPair
      (fun p =>
        romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A p.1 p.2) := by
  obtain ⟨c, d, hbound⟩ :=
    AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.polyBounded_length.exists_le
  let growth : (ℕ × List Bool × List Bool) → List Bool → ℕ :=
    fun _ w => 2 * (c * (w.length + 1) ^ d) + 1
  have hrun : IsOraclePPTOn AnonymousToken.encPublicInput
      (encProd encBits AnonymousToken.Conservation.encRequestLog)
      (fun p => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck p))
        (A p.1 (AnonymousToken.encWordPair p.2))).run []) := by
    refine IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth
      (input := AnonymousToken.encPublicInput) (output := encBits)
      (operationEncoding := encBool) (stateEncoding := AnonymousToken.Conservation.encRequestLog)
      (program := A)
      (handler := romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck)
      (prepare := fun p => (p.1, AnonymousToken.encWordPair p.2))
      (initial := fun _ => []) (growth := growth)
      hA (by dsimp only [AnonymousToken.encPublicInput, AnonymousToken.encWordPair]; fun_prop)
      (isOraclePPTOn_romTargetForgerHandlerWord hsigBound hdigestBound hcom hvq hvc)
      (ComputableInPolyTime.const []) (fun _ _ => True) (fun _ => trivial)
      (by
        dsimp only [growth, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
        growth_poly) ?_
    intro ⟨n, pk, ck⟩ ⟨isHash, reqWord⟩ st _ res hres
    refine ⟨trivial, ?_⟩
    have happ (r : WordConservationRequest)
        (hr : AnonymousToken.Conservation.wordRequestDecoder.decode reqWord = r) :
        (AnonymousToken.Conservation.encRequestLog (st ++ [r])).length ≤
          (AnonymousToken.Conservation.encRequestLog st).length + growth (n, pk, ck) reqWord := by
      have hlen := Turing.MultiTapeTM.length_encList_append_singleton
        AnonymousToken.Conservation.encWordRequest st r
      have hbd : (AnonymousToken.Conservation.encWordRequest r).length ≤
          c * (reqWord.length + 1) ^ d := by
        simpa only [hr, encBits_apply] using hbound reqWord
      dsimp only [AnonymousToken.Conservation.encRequestLog, growth] at hlen ⊢
      omega
    cases isHash
    · cases hr : AnonymousToken.Conservation.wordRequestDecoder.decode reqWord <;>
      · supp_cases hres [romTargetForgerHandlerWord, hr, OracleComp.support,
          ProbOracleComp.supportWith_query]
        all_goals first | exact Nat.le_add_right _ _ | exact happ _ hr
    · supp_cases hres [romTargetForgerHandlerWord, OracleComp.support,
        ProbOracleComp.supportWith_query]
      exact Nat.le_add_right _ _
  have hcom' := computableInPolyTime_com_prod hcom
  have hImpl : IsOraclePPTOn AnonymousToken.encPublicInput AnonymousToken.encWordPair
      (fun p => do
        let (_, accepted) ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck p))
          (A p.1 (AnonymousToken.encWordPair p.2))).run []
        match AnonymousToken.Conservation.findNoteForgery accepted with
        | some tok =>
          let msg := AnonymousToken.Credit.target (com p.1 p.2.2)
            AnonymousToken.Conservation.wordTag tok.payload.message tok.payload.opening
          return (msg, tok.signature)
        | none =>
          return (AnonymousToken.Conservation.wordTag default 0, default)) := by
    realize_ppt [AnonymousToken.Credit.target]
  refine hImpl.congr fun ⟨n, pk, ck⟩ State oracle s => ?_
  dsimp only [romTargetForgerWord]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
    eval_runWith_romTargetForger_toTyped, PMF.map_comp]
  simp only [runWith_norm, pmf_norm]
  rw [PMF.map]
  refine congrArg₂ PMF.bind ?_ (funext fun ⟨_, acc, s'⟩ => ?_)
  · congr 1
    funext ⟨isHash, word⟩ ⟨acc, st⟩
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, romTargetForgerHandlerWord]
      cases AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        dsimp only
        split_ifs <;> simp only [runWith_norm, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
      | spend sr =>
        dsimp only [AnonymousToken.Credit.target]
        split_ifs
        · simp only [runWith_norm, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun ⟨yWord, s₁⟩ => ?_)
          dsimp only
          split_ifs with hvc_ok <;>
            simp only [hvc_ok, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
              ← PMF.bind_pure_comp, Function.comp_def]
        · simp only [runWith_norm, pmf_norm]
    · simp only [↓reduceIte, StateT.run, romTargetForgerHandlerWord,
        Function.Embedding.refl_apply, runWith_norm, pmf_norm, ← PMF.bind_pure_comp,
        Function.comp_def]
  · cases hfind : AnonymousToken.Conservation.findNoteForgery acc <;>
      simp only [AnonymousToken.Credit.target, runWith_norm, pmf_norm, Function.comp_def, hfind]

/-- `sampledRomTargetForgerWord` is uniform strict oracle PPT in `(n, pk)` whenever `sigBound`,
`digestBound`, `com`, `verifyQuery`, `verifyCheck`, and `A` are efficient. -/
theorem isOraclePPT_sampledRomTargetForgerWord {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT (encProd encBits encBits)
      (sampledRomTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A) := by
  have := isOraclePPTOn_romTargetForgerWord hsigBound hdigestBound hcom hvq hvc hA
  realize_ppt [sampledRomTargetForgerWord]

private theorem runWith_liftVerify_eval {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest) (sk : SK)
    {α : Type} (prog : OracleComp (fun _ : Query => Digest) α)
    (cache : List (Query × Digest)) :
    (ProbOracleComp.runWith
        (OracleComp.sumHandler (ROMSignature.forgerWorldImpl scheme sk)
          (ROMSignature.oracle Digest))
        (ROMSignature.liftVerify prog) cache).map Prod.fst =
      ((interpret (ROMSignature.oracle Digest) prog).run cache).map Prod.fst := by
  rw [ROMSignature.liftVerify, ProbOracleComp.runWith_interpret,
    ← OracleComp.runWith_eq_run_interpret]
  congr 2
  funext q cache'
  exact ProbOracleComp.runWith_query _ _ _

private theorem runWith_liftProver_forgerWorldImpl {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest) (sk : SK) {α : Type}
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) α)
    (cache : List (Query × Digest)) :
    ProbOracleComp.runWith
        (OracleComp.sumHandler (ROMSignature.forgerWorldImpl scheme sk)
          (ROMSignature.oracle Digest))
        (Interactive.liftProver prog) cache =
      ProbOracleComp.runWith (ROMSignature.forgerWorldImpl scheme sk) prog cache := by
  rw [Interactive.liftProver, ProbOracleComp.runWith_interpret]
  congr 1
  funext q state
  rcases q with m | q
  · exact OracleComp.runWith_query _ _ _
  · exact ProbOracleComp.runWith_query _ _ _

private theorem runWith_forgerWorldImpl_runLoggedForger {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest) (sk : SK)
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig))
    (cache : List (Query × Digest)) :
    ProbOracleComp.runWith (ROMSignature.forgerWorldImpl scheme sk)
        (ROMSignature.runLoggedForger prog) cache =
      (ProbOracleComp.runWith
        (OracleComp.sumHandler
          (m := StateT (List (M × Sig) × List (Query × Digest)) PMF)
          (spec₁ := fun _ : M => Sig) (spec₂ := fun _ : Query => Digest)
          (fun m st =>
            (scheme.signCoins sk m).bind fun coins =>
              ((interpret (ROMSignature.oracle Digest)
                (scheme.sign sk m coins)).run st.2).bind fun res =>
                PMF.pure (res.1, ((m, res.1) :: st.1, res.2)))
          (fun x st =>
            ((ROMSignature.oracle Digest x).run st.2).bind fun res =>
              PMF.pure (res.1, (st.1, res.2))))
        prog ([], cache)).map fun (out, prs, c') => ((out, prs), c') := by
  rw [ROMSignature.runLoggedForger, ProbOracleComp.runWith_run_interpret]
  congr 2
  funext q st
  cases q <;>
    simp only [ROMSignature.logSigning, ROMSignature.forgerWorldImpl, runWith_norm, pmf_norm,
      StateT.run]

private noncomputable abbrev romForgerOuter {M SK Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme (List Bool) SK M (List Bool) (List Bool) Digest)
    (sk : SK) :
    (q : M ⊕ List Bool) →
      StateT (List (M × List Bool) × List (List Bool × Digest)) PMF
        (ROMSignature.ForgerSpec M (List Bool) (List Bool) Digest q) :=
  OracleComp.sumHandler
    (m := StateT (List (M × List Bool) × List (List Bool × Digest)) PMF)
    (spec₁ := fun _ : M => List Bool) (spec₂ := fun _ : List Bool => Digest)
    (fun m st =>
      (scheme.signCoins sk m).bind fun coins =>
        ((interpret (ROMSignature.oracle Digest)
          (scheme.sign sk m coins)).run st.2).bind fun res =>
          PMF.pure (res.1, ((m, res.1) :: st.1, res.2)))
    (fun x st =>
      ((ROMSignature.oracle Digest x).run st.2).bind fun res =>
        PMF.pure (res.1, (st.1, res.2)))

private noncomputable def romForgerStep {SK Digest PairKey : Type}
    [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck : List Bool) (sk : SK)
    (hashOut : Digest → List Bool)
    (mkKey : List Bool → ℕ → PairKey)
    (sigOut : List Bool → List Bool → List Bool)
    (verifyStep : List Bool → List Bool → List (List Bool × Digest) →
      PMF (Bool × List (List Bool × Digest))) :
    Bool × List Bool →
      StateT (List WordConservationRequest ×
        (List (PairKey × List Bool) × List (List Bool × Digest))) PMF (List Bool) :=
  fun (isHash, word) (acc, pairs, cache) =>
    if isHash then
      ((ROMSignature.oracle Digest word).run cache).bind fun (d, cache') =>
        PMF.pure (hashOut d, (acc, pairs, cache'))
    else
      match AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | .issue ir =>
        if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
          (scheme.signCoins sk msg).bind fun coins =>
            ((interpret (ROMSignature.oracle Digest)
              (scheme.sign sk msg coins)).run cache).bind fun (sig, cache') =>
              PMF.pure (encSilentOption encBits (some (sigOut msg sig)),
                (acc ++ [.issue ir], (mkKey ir.commitment 0, sig) :: pairs, cache'))
        else
          PMF.pure (encSilentOption encBits none, (acc, pairs, cache))
      | .spend sr =>
        if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !AnonymousToken.Conservation.hasSpentNullifier acc sr.ctx sr.nullifier then
          let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening
          let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
          (verifyStep m₁ sr.signature cache).bind fun (ok, cache₁) =>
            if ok then
              let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
              (scheme.signCoins sk m₂).bind fun coins =>
                ((interpret (ROMSignature.oracle Digest)
                  (scheme.sign sk m₂ coins)).run cache₁).bind fun (sig, cache₂) =>
                  PMF.pure (encSilentOption encBits (some (sigOut m₂ sig)),
                    (acc ++ [.spend sr], (mkKey sr.changeCommitment sr.refund, sig) :: pairs,
                      cache₂))
            else
              PMF.pure (encSilentOption encBits none, (acc, pairs, cache₁))
        else
          PMF.pure (encSilentOption encBits none, (acc, pairs, cache))

private theorem eval_lhs_romTargetForger {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool) (sk : SK) (A : WordROMExtractedAdversary) :
    let lhsOuter := romForgerOuter (pairROMScheme scheme AnonymousToken.Conservation.wordTag) sk
    let lhsStep := romForgerStep scheme com n ck sk digestEncoding Prod.mk (fun _ sig => sig)
      (fun m₁ sig cache => (interpret (ROMSignature.oracle Digest) (scheme.verify pk m₁ sig)).run
        cache)
    ProbOracleComp.runWith lhsOuter
        (romTargetForger (com n ck) (pairROMScheme scheme AnonymousToken.Conservation.wordTag)
          (A.toTyped digestEncoding n ck) pk) ([], []) =
      (ProbOracleComp.runWith lhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
        ([], ([], []))).map fun (_, acc, pairs, cache) =>
          let out := match AnonymousToken.Conservation.findNoteForgery acc with
            | some tok =>
              (AnonymousToken.Credit.target (com n ck) Prod.mk tok.payload.message
                tok.payload.opening, tok.signature)
            | none => ((default, 0), default)
          (out, (pairs, cache)) := by
  intro lhsOuter lhsStep
  rw [eval_runWith_romTargetForger_toTyped]
  congr 2
  funext ⟨isHash, word⟩ ⟨acc, pairs, cache⟩
  cases isHash
  · simp only [Bool.false_eq_true, ↓reduceIte, lhsStep, romForgerStep]
    cases AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | issue ir =>
      dsimp only
      split_ifs <;>
        simp only [lhsOuter, romForgerOuter, pairROMScheme, OracleComp.sumHandler, pmf_norm,
          ← PMF.bind_pure_comp]
    | spend sr =>
      dsimp only [pairROMScheme, AnonymousToken.Credit.target]
      split_ifs
      · rw [OracleComp.runWith_eq_run_interpret,
          ← OracleComp.run_interpret_map_state (ROMSignature.oracle Digest) _
            (fun c => (pairs, c))
            (fun x c => by
              simp only [lhsOuter, romForgerOuter, OracleComp.sumHandler, pmf_norm]
              exact (PMF.bind_pure_comp _ _).symm) _ cache,
          PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun ⟨ok, c₁⟩ => ?_)
        cases ok <;>
          simp only [Bool.false_eq_true, ↓reduceIte, lhsOuter, romForgerOuter, pairROMScheme,
            OracleComp.sumHandler, pmf_norm, ← PMF.bind_pure_comp]
      · rfl
  · simp only [↓reduceIte, lhsOuter, romForgerOuter, lhsStep, romForgerStep, OracleComp.sumHandler,
      pmf_norm, ← PMF.bind_pure_comp]

private theorem eval_rhs_romTargetForgerWord {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) (sk : SK) (A : WordROMExtractedAdversary) :
    let rhsOuter := romForgerOuter scheme sk
    let rhsStep := romForgerStep scheme com n ck sk
      (fun d => (digestEncoding d).take (digestBound n))
      AnonymousToken.Conservation.wordTag
      (fun msg sig => sig.take (sigBound n msg.length))
      (fun m₁ sig cache =>
        ((ROMSignature.oracle Digest (verifyQuery n pk m₁ sig)).run cache).bind fun (d, c₁) =>
          PMF.pure (verifyCheck n pk m₁ sig ((digestEncoding d).take (digestBound n)), c₁))
    ProbOracleComp.runWith rhsOuter
        (ROMSignature.routeWordProgram digestEncoding
          (romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n (pk, ck)))
        ([], []) =
      (ProbOracleComp.runWith rhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
        ([], ([], []))).map fun (_, acc, pairs, cache) =>
          let out := match AnonymousToken.Conservation.findNoteForgery acc with
            | some tok =>
              (AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
                tok.payload.message tok.payload.opening, tok.signature)
            | none => (AnonymousToken.Conservation.wordTag default 0, default)
          (out, (pairs, cache)) := by
  intro rhsOuter rhsStep
  have hro : ∀ (w : List Bool) (pairs : List (List Bool × List Bool))
      (cache : List (List Bool × Digest)),
      interpret rhsOuter (ROMSignature.wordQuery digestEncoding true w) (pairs, cache) =
        ((ROMSignature.oracle Digest w).run cache).map
          fun (d, c') => (digestEncoding d, (pairs, c')) := fun w pairs cache => by
    simp only [ROMSignature.wordQuery, interp_norm]
    simp only [rhsOuter, romForgerOuter, OracleComp.sumHandler, StateT.run, Functor.map,
      StateT.map, PMF.map, pmf_norm]
  rw [ROMSignature.run_interpret_routeWordProgram]
  dsimp only [romTargetForgerWord]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
    eval_runWith_romTargetForger_toTyped, PMF.map_comp]
  refine congrArg₂ PMF.map (funext fun ⟨_, acc, pairs, cache⟩ => ?_)
    (congrArg (fun h => ProbOracleComp.runWith h _ _)
      (funext fun ⟨isHash, word⟩ => funext fun ⟨acc, pairs, cache⟩ => ?_))
  · cases hfind : AnonymousToken.Conservation.findNoteForgery acc <;>
      simp only [AnonymousToken.Credit.target, Function.comp_def, Prod.map, id_eq, hfind]
  · cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte, rhsStep, romForgerStep]
      cases AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        dsimp only
        split_ifs <;>
          simp only [runWith_norm, interp_norm, pmf_norm, ROMSignature.wordQuery, rhsOuter,
            romForgerOuter, OracleComp.sumHandler, StateT.run, ← PMF.bind_pure_comp]
      | spend sr =>
        dsimp only [AnonymousToken.Credit.target]
        split_ifs
        · simp only [runWith_norm, hro, pmf_norm]
          refine congrArg (PMF.bind _) (funext fun ⟨d, c₁⟩ => ?_)
          dsimp only
          cases verifyCheck n pk
              (AnonymousToken.Conservation.wordTag
                (com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit
                  sr.oldOpening) sr.inputNote.refund)
              sr.signature (List.take (digestBound n) (digestEncoding d)) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, interp_norm, pmf_norm,
              ROMSignature.wordQuery, rhsOuter, romForgerOuter, OracleComp.sumHandler, StateT.run,
              ← PMF.bind_pure_comp]
        · rfl
    · simp only [↓reduceIte, Function.Embedding.refl_apply, runWith_norm, hro, pmf_norm,
        rhsStep, romForgerStep, ← PMF.bind_pure_comp]

/-- Exact `PMF` bridge equating the typed `romTargetForger` world game (over `pairROMScheme`) with
the word-level `wordEufCmaGame` of `romTargetForgerWord`. -/
theorem eval_wordEufCmaGame_romTargetForgerWord_eq {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ) (n : ℕ)
    (hdigest : ∀ d : Digest, (digestEncoding d).length ≤ digestBound n)
    (hsig : ∀ pk sk, (pk, sk) ∈ scheme.keyGen.support →
      ∀ msg coins, coins ∈ (scheme.signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle Digest)
            (scheme.sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hverify : ∀ pk msg sig,
      scheme.verify pk msg sig = (do
        let d ← OracleComp.query (verifyQuery n pk msg sig)
        pure (verifyCheck n pk msg sig (digestEncoding d))))
    (A : WordROMExtractedAdversary) (ck : List Bool) :
    ROMSignature.worldGame (pairROMScheme scheme AnonymousToken.Conservation.wordTag)
      (romTargetForger (com n ck) (pairROMScheme scheme AnonymousToken.Conservation.wordTag)
        (A.toTyped digestEncoding n ck))
      eufCmaAccept =
      ROMSignature.wordEufCmaGame digestEncoding scheme
        (fun spk => romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n
          (spk, ck)) := by
  simp only [ROMSignature.wordEufCmaGame, ROMSignature.worldGame]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [ROMSignature.world, Interactive.World.eval, ROMSignature.worldRealize]
  rw [ProbOracleComp.runWith_bind, runWith_liftProver_forgerWorldImpl,
    runWith_forgerWorldImpl_runLoggedForger, ProbOracleComp.runWith_bind,
    runWith_liftProver_forgerWorldImpl, runWith_forgerWorldImpl_runLoggedForger, PMF.map_bind]
  simp only [pmf_norm, Function.comp_def]
  rw [eval_lhs_romTargetForger digestEncoding scheme com n ck pk sk A,
    eval_rhs_romTargetForgerWord digestEncoding scheme com verifyQuery verifyCheck
      sigBound digestBound n ck pk sk A]
  let repPairs : List ((List Bool × ℕ) × List Bool) → List (List Bool × List Bool) :=
    List.map fun e => (AnonymousToken.Conservation.wordTag e.1.1 e.1.2, e.2)
  let repState :
      List WordConservationRequest ×
          (List ((List Bool × ℕ) × List Bool) × List (List Bool × Digest)) →
        List WordConservationRequest ×
          (List (List Bool × List Bool) × List (List Bool × Digest)) :=
    fun (acc, pairs, cache) => (acc, (repPairs pairs, cache))
  have hMap := ProbOracleComp.runWith_map_state
    (romForgerStep scheme com n ck sk digestEncoding Prod.mk (fun _ sig => sig)
      (fun m₁ sig cache => (interpret (ROMSignature.oracle Digest) (scheme.verify pk m₁ sig)).run
        cache))
    (romForgerStep scheme com n ck sk (fun d => (digestEncoding d).take (digestBound n))
      AnonymousToken.Conservation.wordTag (fun msg sig => sig.take (sigBound n msg.length))
      (fun m₁ sig cache =>
        ((ROMSignature.oracle Digest (verifyQuery n pk m₁ sig)).run cache).bind fun (d, c₁) =>
          PMF.pure (verifyCheck n pk m₁ sig ((digestEncoding d).take (digestBound n)), c₁)))
    repState (fun ⟨isHash, word⟩ ⟨acc, pairs, cache⟩ => by
      cases isHash
      · simp only [romForgerStep, Bool.false_eq_true, ↓reduceIte]
        cases AnonymousToken.Conservation.wordRequestDecoder.decode word with
        | issue ir =>
          dsimp only
          split_ifs
          · simp only [pmf_norm]
            refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
              PMF.bind_congr_on_support _ _ _ fun ⟨sig, c'⟩ hsupp => ?_
            have hlen := hsig pk sk hkeys (AnonymousToken.Conservation.wordTag ir.commitment 0)
              coins hcoins cache sig c' hsupp
            simp only [pmf_norm, List.take_of_length_le hlen]
            rfl
          · simp only [pmf_norm]
        | spend sr =>
          dsimp only
          split_ifs
          · rw [hverify pk _ sr.signature]
            simp only [interp_norm]
            simp only [Bind.bind, Pure.pure, pmf_norm]
            refine congrArg (PMF.bind _) (funext fun ⟨d, c₁⟩ => ?_)
            rw [List.take_of_length_le (hdigest d)]
            split_ifs
            · simp only [pmf_norm]
              refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
                PMF.bind_congr_on_support _ _ _ fun ⟨sig, c₂⟩ hsupp => ?_
              have hlen := hsig pk sk hkeys
                (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
                coins hcoins c₁ sig c₂ hsupp
              simp only [pmf_norm, List.take_of_length_le hlen]
              rfl
            · simp only [pmf_norm]
              rfl
          · simp only [pmf_norm]
      · simp only [romForgerStep, ↓reduceIte, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun ⟨d, c'⟩ => ?_)
        simp only [pmf_norm, List.take_of_length_le (hdigest d)]
        rfl)
    (A n (AnonymousToken.encWordPair (pk, ck))) ([], ([], []))
  rw [show repState ([], ([], [])) = ([], ([], [])) from rfl] at hMap
  rw [← hMap]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨_, acc, pairs, cache⟩ => ?_)
  have hcontains : ∀ tgt : List Bool × ℕ,
      (@List.contains (List Bool × ℕ) instBEqOfDecidableEq (List.map Prod.fst pairs) tgt) =
        (List.map Prod.fst (repPairs pairs)).contains
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) := by
    intro tgt
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.contains_iff_mem, repPairs, List.map_map, Function.comp_def, List.mem_map]
    exact ⟨fun ⟨x, hx, hEq⟩ => ⟨x, hx, by simp only [hEq]⟩,
      fun ⟨x, hx, hEq⟩ => ⟨x, hx, AnonymousToken.Conservation.wordTag_injective hEq⟩⟩
  have hfst (p : PMF (Bool × List (List Bool × Digest))) (b : Bool) :
      p.bind (fun a => PMF.pure (a.1 && !b)) = (p.map Prod.fst).map (· && !b) :=
    (PMF.bind_pure_comp _ p).trans (PMF.map_comp Prod.fst p (· && !b)).symm
  dsimp only [repState]
  cases AnonymousToken.Conservation.findNoteForgery acc <;>
  · simp only [runWith_norm, pmf_norm, AnonymousToken.Credit.target, eufCmaAccept]
    rw [hfst, hfst, runWith_liftVerify_eval, runWith_liftVerify_eval]
    simp only [pairROMScheme, hcontains]

/-- Exact `PMF` equality equating the `wordEufCmaGame` of `sampledRomTargetForgerWord` with
drawing `ck ← BitString.sampleList n` and running `romTargetForgerWord` at `ck`. -/
theorem eval_wordEufCmaGame_sampledRomTargetForgerWord_eq {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (A : WordROMExtractedAdversary) (n : ℕ) :
    ROMSignature.wordEufCmaGame digestEncoding scheme
        (sampledRomTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n) =
      (BitString.sampleList n).eval.bind fun ck =>
        ROMSignature.wordEufCmaGame digestEncoding scheme
          (fun spk => romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n
            (spk, ck)) := by
  simp only [ROMSignature.wordEufCmaGame, ROMSignature.worldGame, ROMSignature.world,
    Interactive.World.eval, ROMSignature.worldRealize, ROMSignature.runLoggedForger,
    ROMSignature.routeWordProgram, sampledRomTargetForgerWord, ProbOracleComp.runWith_bind,
    runWith_liftProver_forgerWorldImpl, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_interpret_sumHandler, ProbOracleComp.runWith_sample, pmf_norm]
  pmf_swap

/-- Exact `PMF` bridge equating the sampled `pairROMScheme` world game of `romTargetForger`
over `ck ← BitString.sampleList n` with `wordEufCmaGame` of `sampledRomTargetForgerWord`. -/
theorem eval_wordEufCmaGame_sampledRomTargetForgerWord_eq_worldGame {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ) (n : ℕ)
    (hdigest : ∀ d : Digest, (digestEncoding d).length ≤ digestBound n)
    (hsig : ∀ pk sk, (pk, sk) ∈ scheme.keyGen.support →
      ∀ msg coins, coins ∈ (scheme.signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle Digest)
            (scheme.sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hverify : ∀ pk msg sig,
      scheme.verify pk msg sig = (do
        let d ← OracleComp.query (verifyQuery n pk msg sig)
        pure (verifyCheck n pk msg sig (digestEncoding d))))
    (A : WordROMExtractedAdversary) :
    (BitString.sampleList n).eval.bind (fun ck =>
      ROMSignature.worldGame (pairROMScheme scheme AnonymousToken.Conservation.wordTag)
        (romTargetForger (com n ck) (pairROMScheme scheme AnonymousToken.Conservation.wordTag)
          (A.toTyped digestEncoding n ck))
        eufCmaAccept) =
      ROMSignature.wordEufCmaGame digestEncoding scheme
        (sampledRomTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n) := by
  rw [eval_wordEufCmaGame_sampledRomTargetForgerWord_eq]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  exact eval_wordEufCmaGame_romTargetForgerWord_eq digestEncoding scheme com verifyQuery
    verifyCheck sigBound digestBound n hdigest hsig hverify A ck

/-- Asymptotic EUF-CMA negligibility of `sampledRomTargetForgerWord` against any
`ROMSignature.EUFCMA` scheme when `sigBound`, `digestBound`, `com`, `verifyQuery`, `verifyCheck`,
and `A` are efficient. -/
theorem romTargetForgerWord_eufCma_negligible {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    (hEuf : ROMSignature.EUFCMA digestEncoding scheme)
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
        (sampledRomTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n))) :=
  hEuf.negligible _ (isOraclePPT_sampledRomTargetForgerWord hsigBound hdigestBound hcom hvq hvc hA)

end Cslib.Crypto.UOV.HashAndSign
