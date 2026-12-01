/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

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
  ℕ → List Bool → WordOracleComp Bool (List Bool)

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
          ⇑(encOption encBits) <$> ProbOracleComp.query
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
under `Conservation.wordNoteCom H n ck` and `pairROMScheme (scheme n) Conservation.wordTag`. -/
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
`saltLen n` from `sigWord` via `parseSaltedSigWord` and forms `encPair encBits encBits (m, r)`. -/
@[expose] def saltedVerifyQuery (saltLen : ℕ → ℕ)
    (n : ℕ) (_ m sigWord : List Bool) : List Bool :=
  encPair encBits encBits (m, (parseSaltedSigWord (saltLen n) sigWord).1)

/-- Salted word verifier post-check for `wordSaltedScheme`: verifies `sys.wordCheck` on the
target digest bits `yWord` and decoded preimage `(parseSaltedSigWord (saltLen n) sigWord).2`. -/
@[expose] def saltedVerifyCheck (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n : ℕ) (pk _ sigWord yWord : List Bool) : Bool :=
  sys.wordCheck n pk yWord (parseSaltedSigWord (saltLen n) sigWord).2

/-- Word-level conservation request type over `List Bool` fields. -/
abbrev WordConservationRequest : Type :=
  AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
private abbrev WordIssueReq :=
  AnonymousToken.Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool)
/-- Word-level spend request type over `List Bool` fields. -/
abbrev WordSpendReq :=
  AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool)
private abbrev WordNoteToken :=
  AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)

private def defaultWordIssueReq : WordIssueReq :=
  { ctx := [], amount := 0, commitment := [], nullifier := [], opening := [] }

/-- Default empty spend request used when projecting malformed or non-spend word requests. -/
@[expose] def defaultWordSpendReq : WordSpendReq :=
  { ctx := [], nullifier := [], debit := 0, refund := 0, changeCommitment := [],
    oldCredit := 0, oldOpening := [], oldRefund := 0, signature := [],
    newNullifier := [], newCredit := 0, newOpening := [] }

private def reqIsIssue : WordConservationRequest → Bool
  | .issue _ => true
  | .spend _ => false

private def reqToIssueDefault : WordConservationRequest → WordIssueReq
  | .issue ir => ir
  | .spend _ => defaultWordIssueReq

/-- Extract the underlying `WordSpendReq`, falling back to `defaultWordSpendReq` on `.issue`. -/
@[expose] def reqToSpendDefault : WordConservationRequest → WordSpendReq
  | .issue _ => defaultWordSpendReq
  | .spend sr => sr

private def reqOutputNote :
    WordConservationRequest → AnonymousToken.Credit.Note (List Bool) (List Bool) :=
  fun r => r.outputPayload.message

private theorem computableInPolyTime_reqElim {Out : Type} {encOut : Out ↪ List Bool}
    (fL : WordConservationRequest → WordIssueReq → Out)
    (fR : WordConservationRequest → WordSpendReq → Out)
    (hL : ComputableInPolyTime (fun p : WordConservationRequest × WordIssueReq => fL p.1 p.2)
      (encPair AnonymousToken.Conservation.encWordRequest
        AnonymousToken.Conservation.encIssueRequest) encOut)
    (hR : ComputableInPolyTime (fun p : WordConservationRequest × WordSpendReq => fR p.1 p.2)
      (encPair AnonymousToken.Conservation.encWordRequest
        AnonymousToken.Conservation.encSpendRequest) encOut)
    (g : WordConservationRequest → Out)
    (hg : ∀ r, Sum.elim (fL r) (fR r) (AnonymousToken.Conservation.requestEquiv r) = g r) :
    ComputableInPolyTime g AnonymousToken.Conservation.encWordRequest encOut :=
  (ComputableInPolyTime.sumElimWithInput (left := fL) (right := fR)
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv)
      (encOut := AnonymousToken.Conservation.encRequestSum) fun _ => rfl)
    hL hR).of_enc_eq fun r => congrArg encOut (hg r).symm

@[local fun_prop]
private theorem computableInPolyTime_reqIsIssue :
    ComputableInPolyTime reqIsIssue AnonymousToken.Conservation.encWordRequest encBool :=
  computableInPolyTime_reqElim
    (fun (_ : WordConservationRequest) (_ : WordIssueReq) => true)
    (fun (_ : WordConservationRequest) (_ : WordSpendReq) => false)
    (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
    reqIsIssue (fun r => by cases r <;> rfl)

@[local fun_prop]
private theorem computableInPolyTime_reqToIssueDefault :
    ComputableInPolyTime reqToIssueDefault AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encIssueRequest :=
  computableInPolyTime_reqElim
    (fun (_ : WordConservationRequest) (i : WordIssueReq) => i)
    (fun (_ : WordConservationRequest) (_ : WordSpendReq) => defaultWordIssueReq)
    (ComputableInPolyTime.snd AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encIssueRequest)
    (ComputableInPolyTime.const (encIn := encPair AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encSpendRequest) defaultWordIssueReq)
    reqToIssueDefault (fun r => by cases r <;> rfl)

@[local fun_prop]
private theorem computableInPolyTime_reqToSpendDefault :
    ComputableInPolyTime reqToSpendDefault AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encSpendRequest :=
  computableInPolyTime_reqElim
    (fun (_ : WordConservationRequest) (_ : WordIssueReq) => defaultWordSpendReq)
    (fun (_ : WordConservationRequest) (s : WordSpendReq) => s)
    (ComputableInPolyTime.const (encIn := encPair AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encIssueRequest) defaultWordSpendReq)
    (ComputableInPolyTime.snd AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encSpendRequest)
    reqToSpendDefault (fun r => by cases r <;> rfl)

@[local fun_prop]
private theorem computableInPolyTime_reqOutputNote :
    ComputableInPolyTime reqOutputNote AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encCreditNote := by
  have heq : ComputableInPolyTime (fun r => AnonymousToken.Conservation.requestEquiv r)
      AnonymousToken.Conservation.encWordRequest AnonymousToken.Conservation.encRequestSum :=
    ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv)
      (encOut := AnonymousToken.Conservation.encRequestSum) fun _ => rfl
  have hi : ComputableInPolyTime
      (fun p : WordConservationRequest × WordIssueReq =>
        ({ nullifier := p.2.nullifier, context := p.2.ctx,
           credit := p.2.amount, refund := 0 } :
          AnonymousToken.Credit.Note (List Bool) (List Bool)))
      (encPair AnonymousToken.Conservation.encWordRequest
        AnonymousToken.Conservation.encIssueRequest)
      AnonymousToken.Conservation.encCreditNote := by
    have h2 := ComputableInPolyTime.snd AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encIssueRequest
    exact AnonymousToken.Conservation.encCreditNote_mk_polyTime
      (AnonymousToken.Conservation.encIssueRequest_nullifier_polyTime h2)
      (AnonymousToken.Conservation.encIssueRequest_ctx_polyTime h2)
      (AnonymousToken.Conservation.encIssueRequest_amount_polyTime h2)
      (ComputableInPolyTime.const 0)
  have hs : ComputableInPolyTime
      (fun p : WordConservationRequest × WordSpendReq =>
        ({ nullifier := p.2.newNullifier, context := p.2.ctx,
           credit := p.2.newCredit, refund := p.2.refund } :
          AnonymousToken.Credit.Note (List Bool) (List Bool)))
      (encPair AnonymousToken.Conservation.encWordRequest
        AnonymousToken.Conservation.encSpendRequest)
      AnonymousToken.Conservation.encCreditNote := by
    have h2 := ComputableInPolyTime.snd AnonymousToken.Conservation.encWordRequest
      AnonymousToken.Conservation.encSpendRequest
    exact AnonymousToken.Conservation.encCreditNote_mk_polyTime
      (AnonymousToken.Conservation.encSpendRequest_newNullifier_polyTime h2)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime h2)
      (AnonymousToken.Conservation.encSpendRequest_newCredit_polyTime h2)
      (AnonymousToken.Conservation.encSpendRequest_refund_polyTime h2)
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : WordConservationRequest) (i : WordIssueReq) =>
      ({ nullifier := i.nullifier, context := i.ctx, credit := i.amount, refund := 0 } :
        AnonymousToken.Credit.Note (List Bool) (List Bool)))
    (right := fun (_ : WordConservationRequest) (s : WordSpendReq) =>
      ({ nullifier := s.newNullifier, context := s.ctx,
         credit := s.newCredit, refund := s.refund } :
        AnonymousToken.Credit.Note (List Bool) (List Bool)))
    heq hi hs).of_enc_eq fun r => by
    cases r <;> rfl

private theorem computableInPolyTime_romHasSpentNullifier {γ : Type} {encIn : γ ↪ List Bool}
    {reqs : γ → List WordConservationRequest} {ctx nf : γ → List Bool}
    (hreqs : ComputableInPolyTime reqs encIn AnonymousToken.Conservation.encRequestLog)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hnf : ComputableInPolyTime nf encIn encBits) :
    ComputableInPolyTime
      (fun x => AnonymousToken.Conservation.hasSpentNullifier (reqs x) (ctx x) (nf x))
      encIn encBool := by
  have heq :
      (fun x => AnonymousToken.Conservation.hasSpentNullifier (reqs x) (ctx x) (nf x)) =
      (fun x => (reqs x).any fun r =>
        !reqIsIssue r &&
          decide ((reqToSpendDefault r).ctx = ctx x &&
            (reqToSpendDefault r).nullifier = nf x)) := by
    funext x
    simp only [AnonymousToken.Conservation.hasSpentNullifier]
    congr 1
    funext r
    cases r <;> rfl
  rw [heq]
  have htest : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × WordConservationRequest =>
        !reqIsIssue p.2 &&
          decide ((reqToSpendDefault p.2).ctx = p.1.1 &&
            (reqToSpendDefault p.2).nullifier = p.1.2))
      (encPair (encPair encBits encBits) AnonymousToken.Conservation.encWordRequest) encBool := by
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBits)
      AnonymousToken.Conservation.encWordRequest
    have hp2 := ComputableInPolyTime.snd (encPair encBits encBits)
      AnonymousToken.Conservation.encWordRequest
    have hsp := computableInPolyTime_reqToSpendDefault.comp hp2
    have hc := ComputableInPolyTime.decide_eq'
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hsp) hp1.fst'
    have hn := ComputableInPolyTime.decide_eq'
      (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hsp) hp1.snd'
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp (computableInPolyTime_reqIsIssue.comp hp2)).prod
        (ComputableInPolyTime.bool_and.comp (hc.prod hn)))
  exact ComputableInPolyTime.anyWith htest (hctx.prod hnf) hreqs

private theorem spends_eq_filter_map (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.spends reqs =
      (reqs.filter (fun r => !reqIsIssue r)).map reqToSpendDefault := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    cases r with
    | issue ir =>
      rw [List.filter_cons]
      simp only [reqIsIssue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | spend sr =>
      rw [List.filter_cons]
      simp only [reqIsIssue, Bool.not_false, ↓reduceIte, List.map_cons, reqToSpendDefault]
      exact congrArg (sr :: ·) ih

private theorem findNoteForgery_eq_head? (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.findNoteForgery reqs =
      ((AnonymousToken.Conservation.spends reqs).filter
          (fun s => !(reqs.map reqOutputNote).contains s.inputNote)).head?.map
        (fun s =>
          ({ payload := s.inputPayload, signature := s.signature } : WordNoteToken)) := by
  dsimp only [AnonymousToken.Conservation.findNoteForgery]
  rw [show reqOutputNote = fun r => r.outputPayload.message from rfl]
  induction AnonymousToken.Conservation.spends reqs with
  | nil => rfl
  | cons s tl ih =>
    by_cases hmem : s.inputNote ∈ List.map (fun r => r.outputPayload.message) reqs
    · have hc :
          (List.map (fun r => r.outputPayload.message) reqs).contains s.inputNote = true :=
        List.contains_iff_mem.mpr hmem
      simp only [List.findSome?_cons, hmem, ↓reduceIte, List.filter_cons, hc, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ih]
    · have hc :
          (List.map (fun r => r.outputPayload.message) reqs).contains s.inputNote = false :=
        Bool.eq_false_iff.mpr fun h => hmem (List.contains_iff_mem.mp h)
      simp only [List.findSome?_cons, hmem, ↓reduceIte, List.filter_cons, hc, Bool.not_false,
        ↓reduceIte, List.head?_cons, Option.map_some]

private theorem computableInPolyTime_romFindNoteForgery :
    ComputableInPolyTime
      (fun reqs : List WordConservationRequest =>
        AnonymousToken.Conservation.findNoteForgery reqs)
      AnonymousToken.Conservation.encRequestLog
      (encOption (AnonymousToken.encTokenOf AnonymousToken.Conservation.encCreditNote)) := by
  have heq :
      (fun reqs : List WordConservationRequest =>
        AnonymousToken.Conservation.findNoteForgery reqs) =
      (fun reqs : List WordConservationRequest =>
        (((reqs.filter (fun r => !reqIsIssue r)).map reqToSpendDefault).filter
            (fun s => !(reqs.map reqOutputNote).contains s.inputNote)).head?.map
          (fun s =>
            ({ payload := s.inputPayload, signature := s.signature } : WordNoteToken))) := by
    funext reqs
    rw [findNoteForgery_eq_head?, spends_eq_filter_map]
  rw [heq]
  have hspends : ComputableInPolyTime
      (fun reqs : List WordConservationRequest =>
        (reqs.filter (fun r => !reqIsIssue r)).map reqToSpendDefault)
      AnonymousToken.Conservation.encRequestLog
      (encList AnonymousToken.Conservation.encSpendRequest) := by
    have hfilt := ComputableInPolyTime.filterWith
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_reqIsIssue.comp
          (ComputableInPolyTime.snd encUnit AnonymousToken.Conservation.encWordRequest)))
      (ComputableInPolyTime.const ())
      (ComputableInPolyTime.id' (encIn := AnonymousToken.Conservation.encRequestLog))
    exact ComputableInPolyTime.mapWith
      (computableInPolyTime_reqToSpendDefault.comp
        (ComputableInPolyTime.snd encUnit AnonymousToken.Conservation.encWordRequest))
      (ComputableInPolyTime.const ()) hfilt
  have hcert : ComputableInPolyTime
      (fun reqs : List WordConservationRequest => reqs.map reqOutputNote)
      AnonymousToken.Conservation.encRequestLog
      (encList AnonymousToken.Conservation.encCreditNote) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_reqOutputNote.comp
        (ComputableInPolyTime.snd encUnit AnonymousToken.Conservation.encWordRequest))
      (ComputableInPolyTime.const ())
      (ComputableInPolyTime.id' (encIn := AnonymousToken.Conservation.encRequestLog))
  have hinputNote : ComputableInPolyTime
      (fun s : WordSpendReq => s.inputNote)
      AnonymousToken.Conservation.encSpendRequest AnonymousToken.Conservation.encCreditNote := by
    have hid := ComputableInPolyTime.id' (encIn := AnonymousToken.Conservation.encSpendRequest)
    exact AnonymousToken.Conservation.encCreditNote_mk_polyTime
      (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hid)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hid)
      (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hid)
      (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hid)
  have hpred : ComputableInPolyTime
      (fun p : List (AnonymousToken.Credit.Note (List Bool) (List Bool)) × WordSpendReq =>
        !p.1.contains p.2.inputNote)
      (encPair (encList AnonymousToken.Conservation.encCreditNote)
        AnonymousToken.Conservation.encSpendRequest)
      encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst (encList AnonymousToken.Conservation.encCreditNote)
          AnonymousToken.Conservation.encSpendRequest)
        (hinputNote.comp (ComputableInPolyTime.snd
          (encList AnonymousToken.Conservation.encCreditNote)
          AnonymousToken.Conservation.encSpendRequest)))
  have hrem := ComputableInPolyTime.filterWith hpred hcert hspends
  have hhead := (ComputableInPolyTime.head? AnonymousToken.Conservation.encSpendRequest
    (encL := encList AnonymousToken.Conservation.encSpendRequest)).comp hrem
  have htok : ComputableInPolyTime
      (fun p : List WordConservationRequest × WordSpendReq =>
        ({ payload := p.2.inputPayload, signature := p.2.signature } : WordNoteToken))
      (encPair AnonymousToken.Conservation.encRequestLog
        AnonymousToken.Conservation.encSpendRequest)
      (AnonymousToken.encTokenOf AnonymousToken.Conservation.encCreditNote) := by
    have hp2 := ComputableInPolyTime.snd AnonymousToken.Conservation.encRequestLog
      AnonymousToken.Conservation.encSpendRequest
    have hnote : ComputableInPolyTime
        (fun s : WordSpendReq => s.inputNote)
        AnonymousToken.Conservation.encSpendRequest
        AnonymousToken.Conservation.encCreditNote := hinputNote
    have hpay := AnonymousToken.encPayloadOf_mk_polyTime AnonymousToken.Conservation.encCreditNote
      (hnote.comp hp2) (AnonymousToken.Conservation.encSpendRequest_oldOpening_polyTime hp2)
    exact AnonymousToken.encTokenOf_mk_polyTime AnonymousToken.Conservation.encCreditNote
      hpay (AnonymousToken.Conservation.encSpendRequest_signature_polyTime hp2)
  exact ComputableInPolyTime.optionMapWithInput hhead htok

/-- Stateful word-level handler for `romTargetForgerWord`: answers issuer requests (`false`) and
direct RO queries (`true`) using `WordOracleComp Bool` (`false` for signing `(c, x)` via
`Conservation.wordTag`, `true` for ROM queries), bounding oracle outputs with `sigBound` and
`digestBound`. -/
@[expose] def romTargetForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (caller : ℕ × List Bool × List Bool) (req : Bool × List Bool)
    (accepted : List WordConservationRequest) :
    WordOracleComp Bool (List Bool × List WordConservationRequest) :=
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
        return (encOption encBits (some sig), accepted ++ [.issue ir])
      else
        return (encOption encBits none, accepted)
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
          return (encOption encBits (some sig), accepted ++ [.spend sr])
        else
          return (encOption encBits none, accepted)
      else
        return (encOption encBits none, accepted)

/-- Word-level target-forgery reduction corresponding to `romTargetForger`: executes `A` on
`encWordPair (pk, ck)` under `romTargetForgerHandlerWord` and emits either the uncertified spend
`(wordTag tgtCom refund, sig)` or `(wordTag default 0, default)`. -/
@[expose] def romTargetForgerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (keys : List Bool × List Bool) :
    WordOracleComp Bool (List Bool × List Bool) :=
  let (pk, ck) := keys
  do
    let (_, accepted) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck (n, pk, ck)))
      (A n (AnonymousToken.encWordPair (pk, ck)))).run []
    match AnonymousToken.Conservation.findNoteForgery accepted with
    | some tok =>
      let msg := AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
        tok.payload.message tok.payload.opening
      return (msg, tok.signature)
    | none =>
      return (AnonymousToken.Conservation.wordTag default 0, default)

/-- Key-sampling EUF-CMA wrapper around `romTargetForgerWord`: samples commitment key `ck` via
`BitString.sampleList n` and forwards `(pk, ck)` to `romTargetForgerWord`. -/
@[expose] noncomputable def sampledRomTargetForgerWord (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (pk : List Bool) :
    WordOracleComp Bool (List Bool × List Bool) := do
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
      (encPair AnonymousToken.encParamInput (encPair encBits encBits)) encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair AnonymousToken.encParamInput (encPair encBits encBits)) encBits) encBool) :
    IsOraclePPTOn
      (encHandlerCall AnonymousToken.encPublicInput encBool
        AnonymousToken.Conservation.encRequestLog)
      (encPair encBits AnonymousToken.Conservation.encRequestLog)
      (fun x => romTargetForgerHandlerWord sigBound digestBound com verifyQuery verifyCheck
        x.1 x.2.1 x.2.2) := by
  let encH := encHandlerCall AnonymousToken.encPublicInput encBool
    AnonymousToken.Conservation.encRequestLog
  let encS := encPair encBits AnonymousToken.Conservation.encRequestLog
  let X := (ℕ × List Bool × List Bool) × (Bool × List Bool) × List WordConservationRequest
  have hn : ComputableInPolyTime (fun x : X => x.1.1) encH encUnary := by
    dsimp only [encH, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
    fun_prop
  have hpk : ComputableInPolyTime (fun x : X => x.1.2.1) encH encBits := by
    dsimp only [encH, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
    fun_prop
  have hck : ComputableInPolyTime (fun x : X => x.1.2.2) encH encBits := by
    dsimp only [encH, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
    fun_prop
  have hreqWord : ComputableInPolyTime (fun x : X => x.2.1.2) encH encBits := by
    dsimp only [encH]
    fun_prop
  have hacc : ComputableInPolyTime (fun x : X => x.2.2)
      encH AnonymousToken.Conservation.encRequestLog := by
    dsimp only [encH]
    fun_prop
  have hdec : ComputableInPolyTime
      (fun x : X => AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
      encH AnonymousToken.Conservation.encWordRequest :=
    AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.comp hreqWord
  have htrue : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x => do
        let yWord ← List.take (digestBound x.1.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, x.2.1.2)
        return (yWord, x.2.2)) := by
    have hq : IsOraclePPTOn (Operation := Bool) encH encBits
        (fun x => List.take (digestBound x.1.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, x.2.1.2)) :=
      IsOraclePPTOn.query_take true hreqWord (hdigestBound.comp hn)
    have hret : ComputableInPolyTime (fun p : X × List Bool => (p.2, p.1.2.2))
        (encPair encH encBits) encS :=
      (ComputableInPolyTime.snd encH encBits).prod
        (hacc.comp (ComputableInPolyTime.fst encH encBits))
    exact IsOraclePPTOn.bind_with hq (ComputableInPolyTime.isOraclePPTOn hret)
  have hir : ComputableInPolyTime
      (fun x : X =>
        reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
      encH AnonymousToken.Conservation.encIssueRequest :=
    computableInPolyTime_reqToIssueDefault.comp hdec
  have hsr : ComputableInPolyTime
      (fun x : X =>
        reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
      encH AnonymousToken.Conservation.encSpendRequest :=
    computableInPolyTime_reqToSpendDefault.comp hdec
  have hisGuard : ComputableInPolyTime
      (fun x : X =>
        let ir := reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        decide (com x.1.1 x.1.2.2 ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment))
      encH encBool := by
    have hc := hcom.comp ((hn.prod hck).prod (AnonymousToken.Conservation.encComInput_mk_polyTime
      (AnonymousToken.Conservation.encIssueRequest_nullifier_polyTime hir)
      (AnonymousToken.Conservation.encIssueRequest_ctx_polyTime hir)
      (AnonymousToken.Conservation.encIssueRequest_amount_polyTime hir)
      (AnonymousToken.Conservation.encIssueRequest_opening_polyTime hir)))
    exact ComputableInPolyTime.decide_eq' hc
      (AnonymousToken.Conservation.encIssueRequest_commitment_polyTime hir)
  have hisYes : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x =>
        let ir := reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        do
          let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
          let sig ← List.take (sigBound x.1.1 msg.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)
          return (encOption encBits (some sig), x.2.2 ++ [.issue ir])) := by
    have hmsg : ComputableInPolyTime
        (fun x : X =>
          let ir :=
            reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          AnonymousToken.Conservation.wordTag ir.commitment 0)
        encH encBits :=
      AnonymousToken.Conservation.computableInPolyTime_wordTag.comp
        ((AnonymousToken.Conservation.encIssueRequest_commitment_polyTime hir).prod
          (ComputableInPolyTime.const 0))
    have hq : IsOraclePPTOn (Operation := Bool) encH encBits
        (fun x =>
          let msg := AnonymousToken.Conservation.wordTag
            (reqToIssueDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)).commitment 0
          List.take (sigBound x.1.1 msg.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)) :=
      IsOraclePPTOn.query_take false hmsg
        (hsigBound.comp (hn.prod ((ComputableInPolyTime.length encBool).comp hmsg)))
    have hret : ComputableInPolyTime
        (fun p : X × List Bool =>
          (encOption encBits (some p.2),
            p.1.2.2 ++ [.issue (reqToIssueDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2))]))
        (encPair encH encBits) encS := by
      have hp1 := ComputableInPolyTime.fst encH encBits
      have hp2 := ComputableInPolyTime.snd encH encBits
      have hout : ComputableInPolyTime
          (fun p : X × List Bool => encOption encBits (some p.2))
          (encPair encH encBits) encBits :=
        ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.optionSome encBits).comp hp2)
      have hreqIssue : ComputableInPolyTime
          (fun p : X × List Bool =>
            (AnonymousToken.Conservation.Request.issue (Sig := List Bool) (Commitment := List Bool)
              (reqToIssueDefault
                (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2))))
          (encPair encH encBits) AnonymousToken.Conservation.encWordRequest := by
        have hsum : ComputableInPolyTime
            (fun i : WordIssueReq => (Sum.inl i : WordIssueReq ⊕ WordSpendReq))
            AnonymousToken.Conservation.encIssueRequest AnonymousToken.Conservation.encRequestSum :=
          ComputableInPolyTime.sumInl _ _
        exact (hsum.comp (hir.comp hp1)).of_enc_eq fun _ => rfl
      have htail : ComputableInPolyTime
          (fun p : X × List Bool =>
            [AnonymousToken.Conservation.Request.issue (Sig := List Bool) (Commitment := List Bool)
              (reqToIssueDefault
                (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2))])
          (encPair encH encBits) AnonymousToken.Conservation.encRequestLog :=
        (ComputableInPolyTime.cons AnonymousToken.Conservation.encWordRequest).comp
          (hreqIssue.prod (ComputableInPolyTime.const []))
      exact hout.prod ((ComputableInPolyTime.listAppend
        AnonymousToken.Conservation.encWordRequest).comp ((hacc.comp hp1).prod htail))
    exact IsOraclePPTOn.bind_with hq (ComputableInPolyTime.isOraclePPTOn hret)
  have hfail : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x => return (encOption encBits none, x.2.2)) :=
    ComputableInPolyTime.isOraclePPTOn
      ((ComputableInPolyTime.const (encOption encBits none)).prod hacc)
  have hisBranch : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x =>
        let ir := reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        if decide (com x.1.1 x.1.2.2 ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          do
            let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
            let sig ← List.take (sigBound x.1.1 msg.length) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)
            return (encOption encBits (some sig), x.2.2 ++ [.issue ir])
        else
          return (encOption encBits none, x.2.2)) :=
    IsOraclePPTOn.ite hisGuard hisYes hfail
  have hspGuard : ComputableInPolyTime
      (fun x : X =>
        let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        decide (com x.1.1 x.1.2.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
            sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier x.2.2 sr.ctx sr.nullifier)
      encH encBool := by
    have hc := hcom.comp ((hn.prod hck).prod (AnonymousToken.Conservation.encComInput_mk_polyTime
      (AnonymousToken.Conservation.encSpendRequest_newNullifier_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_newCredit_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_newOpening_polyTime hsr)))
    have hcEq := ComputableInPolyTime.decide_eq' hc
      (AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime hsr)
    have hbal := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_add'
        (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hsr)
        (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hsr))
      (ComputableInPolyTime.binary_add'
        (AnonymousToken.Conservation.encSpendRequest_newCredit_polyTime hsr)
        (AnonymousToken.Conservation.encSpendRequest_debit_polyTime hsr))
    have hnf := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_romHasSpentNullifier hacc
        (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hsr)
        (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hsr))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hcEq.prod hbal)).prod hnf)
  have hm1 : ComputableInPolyTime
      (fun x : X =>
        let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        AnonymousToken.Conservation.wordTag
          (com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening)
          sr.inputNote.refund)
      encH encBits := by
    have htgt := hcom.comp ((hn.prod hck).prod (AnonymousToken.Conservation.encComInput_mk_polyTime
      (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hsr)
      (AnonymousToken.Conservation.encSpendRequest_oldOpening_polyTime hsr)))
    exact AnonymousToken.Conservation.computableInPolyTime_wordTag.comp
      (htgt.prod (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hsr))
  have hspYes : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x =>
        let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        do
          let tgtCom := com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening
          let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
          let qWord := verifyQuery x.1.1 x.1.2.1 m₁ sr.signature
          let yWord ← List.take (digestBound x.1.1) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
          if verifyCheck x.1.1 x.1.2.1 m₁ sr.signature yWord then do
            let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
            let sig ← List.take (sigBound x.1.1 m₂.length) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)
            return (encOption encBits (some sig), x.2.2 ++ [.spend sr])
          else
            return (encOption encBits none, x.2.2)) := by
    have hvQuery : ComputableInPolyTime
        (fun x : X =>
          let sr :=
            reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          let m₁ := AnonymousToken.Conservation.wordTag
            (com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
              sr.inputNote.credit sr.oldOpening)
            sr.inputNote.refund
          verifyQuery x.1.1 x.1.2.1 m₁ sr.signature)
        encH encBits :=
      hvq.comp ((hn.prod hpk).prod
        (hm1.prod (AnonymousToken.Conservation.encSpendRequest_signature_polyTime hsr)))
    have hqY : IsOraclePPTOn (Operation := Bool) encH encBits
        (fun x =>
          let sr :=
            reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          let tgtCom := com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening
          let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
          List.take (digestBound x.1.1) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
              (true, verifyQuery x.1.1 x.1.2.1 m₁ sr.signature)) :=
      IsOraclePPTOn.query_take true hvQuery (hdigestBound.comp hn)
    have hp1 := ComputableInPolyTime.fst encH encBits
    have hp2 := ComputableInPolyTime.snd encH encBits
    have hchk : ComputableInPolyTime
        (fun p : X × List Bool =>
          let x := p.1
          let sr :=
            reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          let m₁ := AnonymousToken.Conservation.wordTag
            (com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
              sr.inputNote.credit sr.oldOpening)
            sr.inputNote.refund
          verifyCheck x.1.1 x.1.2.1 m₁ sr.signature p.2)
        (encPair encH encBits) encBool :=
      hvc.comp ((((hn.comp hp1).prod (hpk.comp hp1)).prod
        ((hm1.comp hp1).prod
          ((AnonymousToken.Conservation.encSpendRequest_signature_polyTime hsr).comp hp1))).prod
        hp2)
    have hm2 : ComputableInPolyTime
        (fun p : X × List Bool =>
          let sr :=
            reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2)
          AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
        (encPair encH encBits) encBits :=
      AnonymousToken.Conservation.computableInPolyTime_wordTag.comp
        (((AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime hsr).comp hp1).prod
          ((AnonymousToken.Conservation.encSpendRequest_refund_polyTime hsr).comp hp1))
    have hqSig : IsOraclePPTOn (Operation := Bool) (encPair encH encBits) encBits
        (fun p =>
          let sr :=
            reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2)
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          List.take (sigBound p.1.1.1 m₂.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)) :=
      IsOraclePPTOn.query_take false hm2
        (hsigBound.comp ((hn.comp hp1).prod ((ComputableInPolyTime.length encBool).comp hm2)))
    have hsigRet : ComputableInPolyTime
        (fun q : (X × List Bool) × List Bool =>
          (encOption encBits (some q.2),
            q.1.1.2.2 ++ [.spend (reqToSpendDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode q.1.1.2.1.2))]))
        (encPair (encPair encH encBits) encBits) encS := by
      have hq1 := ComputableInPolyTime.fst (encPair encH encBits) encBits
      have hq2 := ComputableInPolyTime.snd (encPair encH encBits) encBits
      have hout : ComputableInPolyTime
          (fun q : (X × List Bool) × List Bool => encOption encBits (some q.2))
          (encPair (encPair encH encBits) encBits) encBits :=
        ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.optionSome encBits).comp hq2)
      have hreqSpend : ComputableInPolyTime
          (fun q : (X × List Bool) × List Bool =>
            AnonymousToken.Conservation.Request.spend (Commitment := List Bool)
              (reqToSpendDefault
                (AnonymousToken.Conservation.wordRequestDecoder.decode q.1.1.2.1.2)))
          (encPair (encPair encH encBits) encBits)
          AnonymousToken.Conservation.encWordRequest := by
        have hsum : ComputableInPolyTime
            (fun s : WordSpendReq => (Sum.inr s : WordIssueReq ⊕ WordSpendReq))
            AnonymousToken.Conservation.encSpendRequest AnonymousToken.Conservation.encRequestSum :=
          ComputableInPolyTime.sumInr _ _
        exact (hsum.comp (hsr.comp (hp1.comp hq1))).of_enc_eq fun _ => rfl
      have htail : ComputableInPolyTime
          (fun q : (X × List Bool) × List Bool =>
            [AnonymousToken.Conservation.Request.spend (Commitment := List Bool)
              (reqToSpendDefault
                (AnonymousToken.Conservation.wordRequestDecoder.decode q.1.1.2.1.2))])
          (encPair (encPair encH encBits) encBits)
          AnonymousToken.Conservation.encRequestLog :=
        (ComputableInPolyTime.cons AnonymousToken.Conservation.encWordRequest).comp
          (hreqSpend.prod (ComputableInPolyTime.const []))
      exact hout.prod ((ComputableInPolyTime.listAppend
        AnonymousToken.Conservation.encWordRequest).comp
        (((hacc.comp hp1).comp hq1).prod htail))
    have hchkYes : IsOraclePPTOn (Operation := Bool) (encPair encH encBits) encS
        (fun p => do
          let sr := reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode p.1.2.1.2)
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let sig ← List.take (sigBound p.1.1.1 m₂.length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)
          return (encOption encBits (some sig), p.1.2.2 ++ [.spend sr])) :=
      IsOraclePPTOn.bind_with hqSig (ComputableInPolyTime.isOraclePPTOn hsigRet)
    have hchkNo : IsOraclePPTOn (Operation := Bool) (encPair encH encBits) encS
        (fun p => return (encOption encBits none, p.1.2.2)) :=
      ComputableInPolyTime.isOraclePPTOn
        ((ComputableInPolyTime.const (encOption encBits none)).prod (hacc.comp hp1))
    exact IsOraclePPTOn.bind_with hqY (IsOraclePPTOn.ite hchk hchkYes hchkNo)
  have hspBranch : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x =>
        let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        if decide (com x.1.1 x.1.2.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !AnonymousToken.Conservation.hasSpentNullifier x.2.2 sr.ctx sr.nullifier then do
          let tgtCom := com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening
          let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
          let qWord := verifyQuery x.1.1 x.1.2.1 m₁ sr.signature
          let yWord ← List.take (digestBound x.1.1) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
          if verifyCheck x.1.1 x.1.2.1 m₁ sr.signature yWord then do
            let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
            let sig ← List.take (sigBound x.1.1 m₂.length) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)
            return (encOption encBits (some sig), x.2.2 ++ [.spend sr])
          else
            return (encOption encBits none, x.2.2)
        else
          return (encOption encBits none, x.2.2)) :=
    IsOraclePPTOn.ite hspGuard hspYes hfail
  have hfalse : IsOraclePPTOn (Operation := Bool) encH encS
      (fun x =>
        if reqIsIssue (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2) then
          let ir := reqToIssueDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          if decide (com x.1.1 x.1.2.2 ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment)
          then do
            let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
            let sig ← List.take (sigBound x.1.1 msg.length) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)
            return (encOption encBits (some sig), x.2.2 ++ [.issue ir])
          else
            return (encOption encBits none, x.2.2)
        else
          let sr := reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          if decide (com x.1.1 x.1.2.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier x.2.2 sr.ctx sr.nullifier then do
            let tgtCom := com x.1.1 x.1.2.2 sr.inputNote.nullifier sr.inputNote.context
              sr.inputNote.credit sr.oldOpening
            let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
            let qWord := verifyQuery x.1.1 x.1.2.1 m₁ sr.signature
            let yWord ← List.take (digestBound x.1.1) <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
            if verifyCheck x.1.1 x.1.2.1 m₁ sr.signature yWord then do
              let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
              let sig ← List.take (sigBound x.1.1 m₂.length) <$>
                ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, m₂)
              return (encOption encBits (some sig), x.2.2 ++ [.spend sr])
            else
              return (encOption encBits none, x.2.2)
          else
            return (encOption encBits none, x.2.2)) :=
    IsOraclePPTOn.ite (computableInPolyTime_reqIsIssue.comp hdec) hisBranch hspBranch
  have hcond : ComputableInPolyTime (fun x : X => decide (x.2.1.1 = true)) encH encBool := by
    have hb : ComputableInPolyTime (fun x : X => x.2.1.1) encH encBool := by
      dsimp only [encH]
      fun_prop
    exact hb.of_enc_eq fun x => by cases x.2.1.1 <;> rfl
  refine (IsOraclePPTOn.ite (condition := fun x : X => x.2.1.1 = true) hcond htrue hfalse).congr
    ?_
  intro x State oracle s
  rcases x with ⟨⟨n, pk, ck⟩, ⟨isHash, reqWord⟩, acc⟩
  congr 1
  cases isHash
  · simp only [romTargetForgerHandlerWord, Bool.false_eq_true, ↓reduceIte]
    cases AnonymousToken.Conservation.wordRequestDecoder.decode reqWord <;> rfl
  · rfl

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
  have hdecLen := ((ComputableInPolyTime.cons AnonymousToken.Conservation.encWordRequest).comp
    (AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.prod
      (ComputableInPolyTime.const []))).polyBounded_length
  rcases hdecLen.exists_le with ⟨c, d, hbound⟩
  dsimp only [Function.comp_def] at hbound
  let growth : (ℕ × List Bool × List Bool) → List Bool → ℕ :=
    fun _ w => c * (w.length + 1) ^ d
  have hgrowth : PolyBounded
      (fun pair : (ℕ × List Bool × List Bool) × List Bool =>
        (encPair AnonymousToken.encPublicInput encBits pair).length)
      (fun pair => growth pair.1 pair.2) := by
    refine PolyBounded.of_forall_le c d fun pair => ?_
    have hw : pair.2.length ≤ (encPair AnonymousToken.encPublicInput encBits pair).length := by
      dsimp only [AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
      enc_len
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hrun : IsOraclePPTOn AnonymousToken.encPublicInput
      (encPair encBits AnonymousToken.Conservation.encRequestLog)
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
      hA ?_
      (isOraclePPTOn_romTargetForgerHandlerWord hsigBound hdigestBound hcom hvq hvc)
      (ComputableInPolyTime.const []) (fun _ _ => True) (fun _ => trivial) hgrowth ?_
    · dsimp only [AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
      fun_prop
    · intro ⟨n, pk, ck⟩ ⟨isHash, reqWord⟩ st _ res hres
      refine ⟨trivial, ?_⟩
      simp only [romTargetForgerHandlerWord] at hres
      split_ifs at hres with hIs
      · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
          OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
        rcases hres with ⟨_, ⟨y, -, rfl⟩, rfl⟩
        exact Nat.le_add_right _ _
      · cases hr : AnonymousToken.Conservation.wordRequestDecoder.decode reqWord with
        | issue ir =>
          rw [hr] at hres
          dsimp only at hres
          split_ifs at hres with hEq
          · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
              OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
              OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
            rcases hres with ⟨_, ⟨sig, -, rfl⟩, rfl⟩
            change (AnonymousToken.Conservation.encRequestLog (st ++ [.issue ir])).length ≤
              (AnonymousToken.Conservation.encRequestLog st).length + c * (reqWord.length + 1) ^ d
            simpa only [AnonymousToken.Conservation.encRequestLog, encList_append,
              List.length_append, ← hr, encBits_apply] using
              Nat.add_le_add_left (hbound reqWord) _
          · simp only [OracleComp.support, OracleComp.supportWith_pure,
              Set.mem_singleton_iff] at hres
            subst hres
            exact Nat.le_add_right _ _
        | spend sr =>
          rw [hr] at hres
          dsimp only at hres
          split_ifs at hres with hCheck
          · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
              OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query] at hres
            rcases hres with ⟨_, ⟨y, -, rfl⟩, hif⟩
            split_ifs at hif with hok
            · simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff,
                ProbOracleComp.supportWith_query, OracleComp.supportWith_pure,
                Set.mem_singleton_iff] at hif
              rcases hif with ⟨_, ⟨sig, -, rfl⟩, rfl⟩
              change (AnonymousToken.Conservation.encRequestLog (st ++ [.spend sr])).length ≤
                (AnonymousToken.Conservation.encRequestLog st).length +
                  c * (reqWord.length + 1) ^ d
              simpa only [AnonymousToken.Conservation.encRequestLog, encList_append,
                List.length_append, ← hr, encBits_apply] using
                Nat.add_le_add_left (hbound reqWord) _
            · simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hif
              subst hif
              exact Nat.le_add_right _ _
          · simp only [OracleComp.support, OracleComp.supportWith_pure,
              Set.mem_singleton_iff] at hres
            subst hres
            exact Nat.le_add_right _ _
  let postFn : (ℕ × List Bool × List Bool) → List Bool × List WordConservationRequest →
      List Bool × List Bool :=
    fun caller res =>
      match AnonymousToken.Conservation.findNoteForgery res.2 with
      | some tok =>
        (AnonymousToken.Credit.target (com caller.1 caller.2.2)
          AnonymousToken.Conservation.wordTag tok.payload.message tok.payload.opening,
          tok.signature)
      | none => (AnonymousToken.Conservation.wordTag default 0, default)
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest =>
        postFn q.1 q.2)
      (encPair AnonymousToken.encPublicInput
        (encPair encBits AnonymousToken.Conservation.encRequestLog))
      AnonymousToken.encWordPair := by
    have hq2 := ComputableInPolyTime.snd AnonymousToken.encPublicInput
      (encPair encBits AnonymousToken.Conservation.encRequestLog)
    have hforg : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest =>
          AnonymousToken.Conservation.findNoteForgery q.2.2)
        (encPair AnonymousToken.encPublicInput
          (encPair encBits AnonymousToken.Conservation.encRequestLog))
        (encOption (AnonymousToken.encTokenOf AnonymousToken.Conservation.encCreditNote)) :=
      computableInPolyTime_romFindNoteForgery.comp hq2.snd'
    have hnone : ComputableInPolyTime
        (fun _ : (ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest =>
          (AnonymousToken.Conservation.wordTag default 0, (default : List Bool)))
        (encPair AnonymousToken.encPublicInput
          (encPair encBits AnonymousToken.Conservation.encRequestLog))
        AnonymousToken.encWordPair :=
      ComputableInPolyTime.const _
    let encPairIn := encPair
      (encPair AnonymousToken.encPublicInput
        (encPair encBits AnonymousToken.Conservation.encRequestLog))
      (AnonymousToken.encTokenOf AnonymousToken.Conservation.encCreditNote)
    have hsome : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest) ×
            WordNoteToken =>
          (AnonymousToken.Credit.target (com p.1.1.1 p.1.1.2.2) AnonymousToken.Conservation.wordTag
            p.2.payload.message p.2.payload.opening, p.2.signature))
        encPairIn AnonymousToken.encWordPair := by
      have hp2 := ComputableInPolyTime.snd
        (encPair AnonymousToken.encPublicInput
          (encPair encBits AnonymousToken.Conservation.encRequestLog))
        (AnonymousToken.encTokenOf AnonymousToken.Conservation.encCreditNote)
      have hpay := AnonymousToken.encTokenOf_payload_polyTime
        AnonymousToken.Conservation.encCreditNote hp2
      have hnote := AnonymousToken.encPayloadOf_message_polyTime
        AnonymousToken.Conservation.encCreditNote hpay
      have hopen := AnonymousToken.encPayloadOf_opening_polyTime
        AnonymousToken.Conservation.encCreditNote hpay
      have hn' : ComputableInPolyTime
          (fun p : ((ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest) ×
              WordNoteToken => p.1.1.1)
          encPairIn encUnary := by
        dsimp only [encPairIn, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
        fun_prop
      have hck' : ComputableInPolyTime
          (fun p : ((ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest) ×
              WordNoteToken => p.1.1.2.2)
          encPairIn encBits := by
        dsimp only [encPairIn, AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
        fun_prop
      have hcomVal := hcom.comp ((hn'.prod hck').prod
        (AnonymousToken.Conservation.encComInput_mk_polyTime
          (AnonymousToken.Conservation.encCreditNote_nullifier_polyTime hnote)
          (AnonymousToken.Conservation.encCreditNote_context_polyTime hnote)
          (AnonymousToken.Conservation.encCreditNote_credit_polyTime hnote)
          hopen))
      have htag := AnonymousToken.Conservation.computableInPolyTime_wordTag.comp
        (hcomVal.prod (AnonymousToken.Conservation.encCreditNote_refund_polyTime hnote))
      exact htag.prod
        (AnonymousToken.encTokenOf_signature_polyTime
          AnonymousToken.Conservation.encCreditNote hp2)
    have helim := ComputableInPolyTime.optionElimWithInput
      (fallback := fun _ => (AnonymousToken.Conservation.wordTag default 0, (default : List Bool)))
      (body := fun (q : (ℕ × List Bool × List Bool) × List Bool × List WordConservationRequest)
          (tok : WordNoteToken) =>
        (AnonymousToken.Credit.target (com q.1.1 q.1.2.2) AnonymousToken.Conservation.wordTag
          tok.payload.message tok.payload.opening, tok.signature))
      hforg hnone hsome
    convert helim using 1
    funext q
    dsimp only [postFn]
    cases AnonymousToken.Conservation.findNoteForgery q.2.2 <;> rfl
  exact (hrun.map_with (f := postFn) hpost).congr fun p State oracle s => by
    rcases p with ⟨n, pk, ck⟩
    dsimp only [romTargetForgerWord, postFn]
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    dsimp only [Function.comp_def, Prod.map, id]
    cases AnonymousToken.Conservation.findNoteForgery x.1.2 <;>
      · dsimp only
        rw [ProbOracleComp.runWith_pure]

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
    IsOraclePPT (encPair encBits encBits)
      (sampledRomTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A) := by
  have hforger := isOraclePPTOn_romTargetForgerWord hsigBound hdigestBound hcom hvq hvc hA
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => (q.1.1, (q.1.2, q.2)))
      (encPair (encPair encUnary encBits) encBits) AnonymousToken.encPublicInput := by
    dsimp only [AnonymousToken.encPublicInput, AnonymousToken.encWordPair]
    fun_prop
  exact (((isPPTOn_sampleList.preprocess
    (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn).bind_with
      (hforger.preprocess hprep)).isOraclePPT

private theorem run_interpret_eq_oracleComp_runWith {ι : Type} {spec : OracleSpec ι}
    {σ α : Type} (oracle : (q : ι) → StateT σ PMF (spec q))
    (prog : OracleComp spec α) (s : σ) :
    (interpret oracle prog).run s = OracleComp.runWith oracle prog s := by
  induction prog generalizing s with
  | pure a => rfl
  | liftBind q k ih =>
    change (do let a ← oracle q s; ((interpret oracle (k a.1)).run a.2)) =
      (oracle q s).bind fun result => OracleComp.runWith oracle (k result.1) result.2
    exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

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
    run_interpret_eq_oracleComp_runWith]
  congr 1
  congr 1
  funext q cache'
  rw [ProbOracleComp.runWith_query]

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
  change OracleComp.runWith _ prog cache = OracleComp.runWith _ prog cache
  congr 1
  funext q
  rcases q with m | q
  · funext state
    rw [ProbOracleComp.runWith, OracleComp.runWith_query]
  · funext state
    rw [ProbOracleComp.runWith_query]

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
  congr 1
  congr 1
  funext q st
  cases q with
  | inl m =>
    simp only [ROMSignature.logSigning, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ROMSignature.forgerWorldImpl,
      OracleComp.sumHandler, StateT.run, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_bind _ _ _
  | inr x =>
    simp only [ROMSignature.logSigning, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ROMSignature.forgerWorldImpl,
      OracleComp.sumHandler, StateT.run, PMF.map_bind, PMF.pure_map]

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
  simp only [PMF.bind_map, Function.comp_def]
  let lhsOuter : (q : (List Bool × ℕ) ⊕ List Bool) →
      StateT (List ((List Bool × ℕ) × List Bool) × List (List Bool × Digest)) PMF
        (ROMSignature.ForgerSpec (List Bool × ℕ) (List Bool) (List Bool) Digest q) :=
    OracleComp.sumHandler
      (m := StateT (List ((List Bool × ℕ) × List Bool) × List (List Bool × Digest)) PMF)
      (spec₁ := fun _ : List Bool × ℕ => List Bool) (spec₂ := fun _ : List Bool => Digest)
      (fun m st =>
        ((pairROMScheme scheme AnonymousToken.Conservation.wordTag).signCoins sk m).bind
          fun coins =>
            ((interpret (ROMSignature.oracle Digest)
              ((pairROMScheme scheme AnonymousToken.Conservation.wordTag).sign sk m
                coins)).run st.2).bind fun res =>
              PMF.pure (res.1, ((m, res.1) :: st.1, res.2)))
      (fun x st =>
        ((ROMSignature.oracle Digest x).run st.2).bind fun res =>
          PMF.pure (res.1, (st.1, res.2)))
  let lhsStep : (Bool × List Bool) →
      StateT (List WordConservationRequest ×
        (List ((List Bool × ℕ) × List Bool) × List (List Bool × Digest))) PMF (List Bool) :=
    fun (isHash, word) (acc, pairs, cache) =>
      if isHash then
        ((ROMSignature.oracle Digest word).run cache).bind fun (d, cache') =>
          PMF.pure (digestEncoding d, (acc, pairs, cache'))
      else
        match AnonymousToken.Conservation.wordRequestDecoder.decode word with
        | .issue ir =>
          if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
            let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
            (scheme.signCoins sk msg).bind fun coins =>
              ((interpret (ROMSignature.oracle Digest)
                (scheme.sign sk msg coins)).run cache).bind fun (sig, cache') =>
                PMF.pure (encOption encBits (some sig),
                  (acc ++ [.issue ir], ((ir.commitment, 0), sig) :: pairs, cache'))
          else
            PMF.pure (encOption encBits none, (acc, pairs, cache))
        | .spend sr =>
          if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier acc sr.ctx sr.nullifier then
            let m₁ := AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
              sr.inputNote sr.oldOpening
            ((interpret (ROMSignature.oracle Digest)
              (scheme.verify pk m₁ sr.signature)).run cache).bind fun (ok, cache₁) =>
              if ok then
                let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
                (scheme.signCoins sk m₂).bind fun coins =>
                  ((interpret (ROMSignature.oracle Digest)
                    (scheme.sign sk m₂ coins)).run cache₁).bind fun (sig, cache₂) =>
                    PMF.pure (encOption encBits (some sig),
                      (acc ++ [.spend sr], ((sr.changeCommitment, sr.refund), sig) :: pairs,
                        cache₂))
              else
                PMF.pure (encOption encBits none, (acc, pairs, cache₁))
          else
            PMF.pure (encOption encBits none, (acc, pairs, cache))
  let rhsStep : (Bool × List Bool) →
      StateT (List WordConservationRequest ×
        (List (List Bool × List Bool) × List (List Bool × Digest))) PMF (List Bool) :=
    fun (isHash, word) (acc, pairs, cache) =>
      if isHash then
        ((ROMSignature.oracle Digest word).run cache).bind fun (d, cache') =>
          PMF.pure ((digestEncoding d).take (digestBound n), (acc, pairs, cache'))
      else
        match AnonymousToken.Conservation.wordRequestDecoder.decode word with
        | .issue ir =>
          if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
            let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
            (scheme.signCoins sk msg).bind fun coins =>
              ((interpret (ROMSignature.oracle Digest)
                (scheme.sign sk msg coins)).run cache).bind fun (sig, cache') =>
                PMF.pure (encOption encBits (some (sig.take (sigBound n msg.length))),
                  (acc ++ [.issue ir], (msg, sig) :: pairs, cache'))
          else
            PMF.pure (encOption encBits none, (acc, pairs, cache))
        | .spend sr =>
          if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier acc sr.ctx sr.nullifier then
            let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
              sr.inputNote.credit sr.oldOpening
            let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
            let qWord := verifyQuery n pk m₁ sr.signature
            ((ROMSignature.oracle Digest qWord).run cache).bind fun (d, cache₁) =>
              if verifyCheck n pk m₁ sr.signature ((digestEncoding d).take (digestBound n)) then
                let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
                (scheme.signCoins sk m₂).bind fun coins =>
                  ((interpret (ROMSignature.oracle Digest)
                    (scheme.sign sk m₂ coins)).run cache₁).bind fun (sig, cache₂) =>
                    PMF.pure (encOption encBits (some (sig.take (sigBound n m₂.length))),
                      (acc ++ [.spend sr], (m₂, sig) :: pairs, cache₂))
              else
                PMF.pure (encOption encBits none, (acc, pairs, cache₁))
          else
            PMF.pure (encOption encBits none, (acc, pairs, cache))
  have hLHS_run :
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
    dsimp only [romTargetForger, WordROMExtractedAdversary.toTyped]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
      ProbOracleComp.runWith_simulate, PMF.bind_map]
    have hstep :
        ProbOracleComp.runWith
            (fun q state => PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith lhsOuter
                (StateT.run (romTargetForgerHandler (com n ck)
                  (pairROMScheme scheme AnonymousToken.Conservation.wordTag) pk q) state.1)
                state.2))
            (ProbOracleComp.simulate
              (fun (op, word) =>
                if op then
                  ⇑digestEncoding <$> ProbOracleComp.query
                    (spec := ((fun _ : WordConservationRequest => Option (List Bool)) ⊕ₒ
                      (fun _ : List Bool => Digest)))
                    (Sum.inr word)
                else
                  ⇑(encOption encBits) <$> ProbOracleComp.query
                    (spec := ((fun _ : WordConservationRequest => Option (List Bool)) ⊕ₒ
                      (fun _ : List Bool => Digest)))
                    (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode word)))
              (A n (AnonymousToken.encWordPair (pk, ck)))) ([], ([], [])) =
          ProbOracleComp.runWith lhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
            ([], ([], [])) := by
      rw [ProbOracleComp.runWith_simulate]
      congr 1
      funext ⟨isHash, word⟩ ⟨acc, pairs, cache⟩
      cases isHash
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, romTargetForgerHandler]
        cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode word with
        | issue ir =>
          dsimp only [StateT.run, pairROMScheme]
          split_ifs with hCond
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
              Prod.map_apply, id_eq, lhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond,
              lhsOuter, OracleComp.sumHandler, pairROMScheme, StateT.run, PMF.bind_bind]
          · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq,
              lhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
        | spend sr =>
          dsimp only [StateT.run, pairROMScheme]
          split_ifs with hCond
          · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret]
            have horacle : ∀ x st,
                ProbOracleComp.runWith lhsOuter (ProbOracleComp.query (Sum.inr x)) st =
                  ((ROMSignature.oracle Digest x).run st.2).map
                    fun (a, c') => (a, (st.1, c')) := fun x st => by
              rw [ProbOracleComp.runWith_query]
              simp only [lhsOuter, OracleComp.sumHandler]
              exact PMF.bind_pure_comp _ _
            have hrunV : ∀ {α : Type} (p : OracleComp (fun _ : List Bool => Digest) α)
                (prs : List ((List Bool × ℕ) × List Bool)) (c₀ : List (List Bool × Digest)),
                OracleComp.runWith (fun x st => ProbOracleComp.runWith lhsOuter
                  (ProbOracleComp.query (Sum.inr x)) st) p (prs, c₀) =
                  ((interpret (ROMSignature.oracle Digest) p).run c₀).map
                    fun (a, c') => (a, (prs, c')) := by
              intro α p prs c₀
              induction p generalizing c₀ with
              | pure a =>
                change OracleComp.runWith _ (pure a) _ =
                  ((interpret (ROMSignature.oracle Digest) (pure a)).run c₀).map _
                rw [OracleComp.runWith_pure, OracleComp.interpret_pure, StateT.run_pure]
                exact (PMF.pure_map (fun x : α × List (List Bool × Digest) => (x.1, prs, x.2))
                  (a, c₀)).symm
              | liftBind q k ih =>
                change OracleComp.runWith (fun x st => ProbOracleComp.runWith lhsOuter
                  (ProbOracleComp.query (Sum.inr x)) st) (OracleComp.query q >>= k) (prs, c₀) =
                  ((interpret (ROMSignature.oracle Digest)
                    (OracleComp.query q >>= k)).run c₀).map fun (a, c') => (a, (prs, c'))
                rw [OracleComp.runWith_bind, OracleComp.runWith_query, horacle, PMF.bind_map,
                  OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
                dsimp only [Bind.bind]
                rw [PMF.map_bind]
                exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
            rw [hrunV]
            simp only [PMF.map_bind, PMF.bind_map, Function.comp_def, lhsStep, Bool.false_eq_true,
              ↓reduceIte, hdec, hCond, AnonymousToken.Credit.target]
            refine congrArg (PMF.bind _) (funext fun ⟨ok, c₁⟩ => ?_)
            cases ok
            · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map, Prod.map_apply, id_eq]
            · simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
                Prod.map_apply, id_eq, lhsOuter, OracleComp.sumHandler, pairROMScheme,
                StateT.run, PMF.bind_bind]
          · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq,
              lhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
      · simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, StateT.run,
          romTargetForgerHandler, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
          Prod.map_apply, id_eq, lhsOuter, OracleComp.sumHandler, lhsStep, PMF.bind_bind]
    rw [ProbOracleComp.runWith_simulate] at hstep
    rw [hstep]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨_, acc, prs, c'⟩ => ?_)
    cases hfind : AnonymousToken.Conservation.findNoteForgery acc <;>
      simp only [ProbOracleComp.runWith_pure, Function.comp_def, hfind]
  let rhsOuter : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × Digest)) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool) Digest q) :=
    OracleComp.sumHandler
      (m := StateT (List (List Bool × List Bool) × List (List Bool × Digest)) PMF)
      (spec₁ := fun _ : List Bool => List Bool) (spec₂ := fun _ : List Bool => Digest)
      (fun m st =>
        (scheme.signCoins sk m).bind fun coins =>
          ((interpret (ROMSignature.oracle Digest)
            (scheme.sign sk m coins)).run st.2).bind fun res =>
            PMF.pure (res.1, ((m, res.1) :: st.1, res.2)))
      (fun x st =>
        ((ROMSignature.oracle Digest x).run st.2).bind fun res =>
          PMF.pure (res.1, (st.1, res.2)))
  have hRHS_run :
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
    dsimp only [ROMSignature.routeWordProgram, romTargetForgerWord]
    rw [ProbOracleComp.runWith_interpret_sumHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_run_interpret, PMF.bind_map]
    have hstep :
        ProbOracleComp.runWith
            (fun q state => PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith
                (fun q => ProbOracleComp.runWith rhsOuter
                  (ROMSignature.liftOracleForger (ROMSignature.wordQuery digestEncoding q.1 q.2)))
                (StateT.run (romTargetForgerHandlerWord sigBound digestBound com verifyQuery
                  verifyCheck (n, pk, ck) q) state.1)
                state.2))
            (A n (AnonymousToken.encWordPair (pk, ck))) ([], ([], [])) =
          ProbOracleComp.runWith rhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
            ([], ([], [])) := by
      congr 1
      funext ⟨isHash, word⟩ ⟨acc, pairs, cache⟩
      cases isHash
      · simp only [StateT.run, romTargetForgerHandlerWord, Bool.false_eq_true, ↓reduceIte]
        cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode word with
        | issue ir =>
          dsimp only
          split_ifs with hCond
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              ROMSignature.liftOracleForger, ProbOracleComp.runWith_interpret,
              ROMSignature.wordQuery, OracleComp.runWith_query,
              PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind,
              Prod.map_apply, id_eq, rhsOuter, OracleComp.sumHandler, StateT.run,
              rhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
          · simp only [ProbOracleComp.runWith_pure, PMF.pure_map,
              rhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
        | spend sr =>
          dsimp only
          split_ifs with hCond
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ROMSignature.liftOracleForger,
              ProbOracleComp.runWith_interpret, ROMSignature.wordQuery, OracleComp.runWith_map,
              OracleComp.runWith_query, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
              PMF.bind_bind, Prod.map_apply, id_eq, rhsOuter, OracleComp.sumHandler, StateT.run,
              rhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
            refine congrArg (PMF.bind _) (funext fun ⟨d, c₁⟩ => ?_)
            split_ifs with hChk
            · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
                ProbOracleComp.runWith_interpret, OracleComp.runWith_query,
                PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind,
                Prod.map_apply, id_eq]
            · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          · simp only [ProbOracleComp.runWith_pure, PMF.pure_map,
              rhsStep, Bool.false_eq_true, ↓reduceIte, hdec, hCond]
      · simp only [StateT.run, romTargetForgerHandlerWord, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, ROMSignature.liftOracleForger,
          ProbOracleComp.runWith_interpret, ROMSignature.wordQuery, OracleComp.runWith_map,
          OracleComp.runWith_query, PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind,
          Prod.map_apply, id_eq, rhsOuter, OracleComp.sumHandler, rhsStep]
    rw [hstep]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨_, acc, prs, c'⟩ => ?_)
    cases hfind : AnonymousToken.Conservation.findNoteForgery acc <;>
      simp only [ProbOracleComp.runWith_pure, Function.comp_def, hfind]
  rw [hLHS_run, hRHS_run]
  let repPairs : List ((List Bool × ℕ) × List Bool) → List (List Bool × List Bool) :=
    List.map fun e => (AnonymousToken.Conservation.wordTag e.1.1 e.1.2, e.2)
  let repState :
      List WordConservationRequest ×
          (List ((List Bool × ℕ) × List Bool) × List (List Bool × Digest)) →
        List WordConservationRequest ×
          (List (List Bool × List Bool) × List (List Bool × Digest)) :=
    fun (acc, pairs, cache) => (acc, (repPairs pairs, cache))
  have hMap :
      (ProbOracleComp.runWith lhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
          ([], ([], []))).map (fun (a, s') => (a, repState s')) =
        ProbOracleComp.runWith rhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
          ([], ([], [])) := by
    refine ProbOracleComp.runWith_map_state lhsStep rhsStep repState (fun q st => ?_)
      (A n (AnonymousToken.encWordPair (pk, ck))) ([], ([], []))
    rcases q with ⟨isHash, word⟩
    rcases st with ⟨acc, pairs, cache⟩
    cases isHash
    · simp only [lhsStep, rhsStep, Bool.false_eq_true, ↓reduceIte]
      cases AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        dsimp only
        split_ifs
        · simp only [PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
          refine PMF.bind_congr_on_support _ _ _ fun ⟨sig, c'⟩ hsupp => ?_
          have hlen := hsig pk sk hkeys (AnonymousToken.Conservation.wordTag ir.commitment 0)
            coins hcoins cache sig c' hsupp
          simp only [PMF.pure_map, List.take_of_length_le hlen]
          rfl
        · simp only [PMF.pure_map]
      | spend sr =>
        dsimp only
        split_ifs
        · rw [hverify pk _ sr.signature]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
          simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨d, c₁⟩ => ?_)
          have hd : (digestEncoding d).take (digestBound n) = digestEncoding d :=
            List.take_of_length_le (hdigest d)
          dsimp only [AnonymousToken.Credit.target]
          rw [hd]
          by_cases hChk : verifyCheck n pk
              (AnonymousToken.Conservation.wordTag
                (com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit
                  sr.oldOpening)
                sr.inputNote.refund)
              sr.signature (digestEncoding d) = true
          · simp only [hChk, ↓reduceIte, PMF.map_bind]
            refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
            refine PMF.bind_congr_on_support _ _ _ fun ⟨sig, c₂⟩ hsupp => ?_
            have hlen := hsig pk sk hkeys
              (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
              coins hcoins c₁ sig c₂ hsupp
            simp only [PMF.pure_map, List.take_of_length_le hlen]
            rfl
          · simp only [hChk, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
            rfl
        · simp only [PMF.pure_map]
    · simp only [lhsStep, rhsStep, ↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨d, c'⟩ => ?_)
      simp only [PMF.pure_map, List.take_of_length_le (hdigest d)]
      rfl
  rw [← hMap]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨_, acc, pairs, cache⟩ => ?_)
  dsimp only [repState]
  have hfst : ∀ (p : PMF (Bool × List (List Bool × Digest))) (f : Bool → Bool),
      p.bind (fun a => PMF.pure (f a.1)) = (p.map Prod.fst).bind (fun b => PMF.pure (f b)) :=
    fun p f => (PMF.bind_map (f := Prod.fst) p (fun b => PMF.pure (f b))).symm
  have hcontains : ∀ tgt : List Bool × ℕ,
      (@List.contains (List Bool × ℕ) instBEqOfDecidableEq (List.map Prod.fst pairs) tgt) =
        (List.map Prod.fst (repPairs pairs)).contains
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) := by
    intro tgt
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.contains_iff_mem, repPairs, List.map_map, Function.comp_def, List.mem_map]
    refine ⟨fun ⟨x, hx, hEq⟩ => ⟨x, hx, by simp only [hEq]⟩,
      fun ⟨x, hx, hEq⟩ => ⟨x, hx, AnonymousToken.Conservation.wordTag_injective hEq⟩⟩
  cases AnonymousToken.Conservation.findNoteForgery acc with
  | none =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
      PMF.pure_map]
    rw [hfst _ (fun verified => eufCmaAccept verified ((default, 0), default) pairs),
      hfst _ (fun verified => verified && !(List.map Prod.fst (repPairs pairs)).contains
        (AnonymousToken.Conservation.wordTag default 0)),
      runWith_liftVerify_eval, runWith_liftVerify_eval]
    simp only [pairROMScheme, eufCmaAccept]
    refine congrArg (PMF.bind _) (funext fun verified => ?_)
    exact congrArg (fun b => PMF.pure (verified && !b)) (hcontains (default, 0))
  | some tok =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
      PMF.pure_map]
    rw [hfst _ (fun verified => eufCmaAccept verified
        (AnonymousToken.Credit.target (com n ck) Prod.mk tok.payload.message
          tok.payload.opening, tok.signature)
        pairs),
      hfst _ (fun verified => verified && !(List.map Prod.fst (repPairs pairs)).contains
        (AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
          tok.payload.message tok.payload.opening)),
      runWith_liftVerify_eval, runWith_liftVerify_eval]
    simp only [pairROMScheme, eufCmaAccept]
    refine congrArg (PMF.bind _) (funext fun verified => ?_)
    exact congrArg (fun b => PMF.pure (verified && !b))
      (hcontains (AnonymousToken.Credit.target (com n ck) Prod.mk tok.payload.message
        tok.payload.opening))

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
    ROMSignature.routeWordProgram, sampledRomTargetForgerWord]
  have hinner : ∀ pk sk,
      PMF.map Prod.fst (ProbOracleComp.runWith
          (OracleComp.sumHandler (ROMSignature.forgerWorldImpl scheme sk)
            (ROMSignature.oracle Digest))
          (do
            let out ← Interactive.liftProver ((interpret
              (OracleComp.sumHandler
                (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                ROMSignature.logSigning)
              (interpret (OracleComp.sumHandler
                (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
                fun req => ROMSignature.liftOracleForger
                  (ROMSignature.wordQuery digestEncoding req.1 req.2))
                (do
                  let ck ← ProbOracleComp.sample (BitString.sampleList n)
                  romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n
                    (pk, ck)))).run [])
            let verified ← ROMSignature.liftVerify (scheme.verify pk out.1.1 out.1.2)
            pure (verified && !(List.map Prod.fst out.2).contains out.1.1)) []) =
        (BitString.sampleList n).eval.bind fun ck =>
          PMF.map Prod.fst (ProbOracleComp.runWith
            (OracleComp.sumHandler (ROMSignature.forgerWorldImpl scheme sk)
              (ROMSignature.oracle Digest))
            (do
              let out ← Interactive.liftProver ((interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  ROMSignature.logSigning)
                (interpret (OracleComp.sumHandler
                  (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
                  fun req => ROMSignature.liftOracleForger
                    (ROMSignature.wordQuery digestEncoding req.1 req.2))
                  (romTargetForgerWord sigBound digestBound com verifyQuery verifyCheck A n
                    (pk, ck)))).run [])
              let verified ← ROMSignature.liftVerify (scheme.verify pk out.1.1 out.1.2)
              pure (verified && !(List.map Prod.fst out.2).contains out.1.1)) []) := by
    intro pk sk
    rw [ProbOracleComp.runWith_bind, runWith_liftProver_forgerWorldImpl,
      ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_interpret_sumHandler,
      ProbOracleComp.runWith_sample_bind]
    simp only [PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ck => ?_)
    rw [ProbOracleComp.runWith_bind, runWith_liftProver_forgerWorldImpl,
      ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_interpret_sumHandler]
    simp only [PMF.map_bind]
  simp only [hinner]
  exact PMF.bind_comm _ _ _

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
