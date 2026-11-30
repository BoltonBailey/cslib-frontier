/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
-- Reads unexposed target-sampling and binding-reduction bodies (`lookupOrSampleTarget`,
-- `detCommitmentBindingReduction`, `saltedCommitmentBindingReduction`, `romFindBindingCollision`)
-- from the unmodified typed `HashAndSign.lean` module.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSign
-- Reads internal `Basic.lean` bounded-word, cache-splitting, and length-bound helpers.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `ConservationForger.lean` request extractors (`reqIsIssue`, `reqToIssueDefault`,
-- `reqOutputNote`) and private polytime certificates (`computableInPolyTime_req*`,
-- `computableInPolyTime_romFindNoteForgery`, `computableInPolyTime_romHasSpentNullifier`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.LookupBEq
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
# Verify predicates, tag parsers, and commitment-binding word reductions

Certifies deterministic and salted verification query/check algorithms, strict tag
parsers (`parseWordTag?`, `parseSaltedTagQuery?`), the PPT commitment-binding word
reductions `detCommitmentBindingReductionWord` and
`saltedCommitmentBindingReductionWord`, and shared adversary-lifting and
cache-splitting lemmas used by `Conservation`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### Verify-query / check certificates, tag parsing, and commitment-binding reductions -/

@[fun_prop]
theorem computableInPolyTime_detVerifyQuery :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        detVerifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits := by
  unfold detVerifyQuery
  fun_prop

@[fun_prop]
theorem computableInPolyTime_detVerifyCheck (sys : WordTrapdoorPreimageSystem) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        detVerifyCheck sys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput
      encBool := by
  have hInner :
      ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
          ((p.1.1.1, p.1.1.2, p.2), decodePreimageWord p.1.2.2))
        encVerifyCheckInput
        (encPair encTrapdoorInput (encOption encBits)) := by
    simp only [encVerifyCheckInput, encVerifyQueryInput, encTrapdoorInput,
      AnonymousToken.encParamInput]
    fun_prop
  have h1 := (WordTrapdoorPreimageSystem.computableInPolyTime_wordCheck sys).comp hInner
  have heq :
      ((fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
          match p with
          | ((n, pk, y), xOpt) => sys.wordCheck n pk y xOpt) ∘
        fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
          ((p.1.1.1, p.1.1.2, p.2), decodePreimageWord p.1.2.2)) =
      fun p => detVerifyCheck sys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
    funext p
    rfl
  rw [← heq]
  exact h1

@[fun_prop]
theorem computableInPolyTime_saltedVerifyQuery {saltLen : ℕ → ℕ}
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        saltedVerifyQuery saltLen p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits := by
  unfold saltedVerifyQuery
  simp only [encVerifyQueryInput, AnonymousToken.encParamInput]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_saltedVerifyCheck (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        saltedVerifyCheck sys saltLen p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput
      encBool := by
  have hInner :
      ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
          ((p.1.1.1, p.1.1.2, p.2), (parseSaltedSigWord (saltLen p.1.1.1) p.1.2.2).2))
        encVerifyCheckInput
        (encPair encTrapdoorInput (encOption encBits)) := by
    simp only [encVerifyCheckInput, encVerifyQueryInput, encTrapdoorInput,
      AnonymousToken.encParamInput]
    fun_prop
  have h1 := (WordTrapdoorPreimageSystem.computableInPolyTime_wordCheck sys).comp hInner
  have heq :
      ((fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
          match p with
          | ((n, pk, y), xOpt) => sys.wordCheck n pk y xOpt) ∘
        fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
          ((p.1.1.1, p.1.1.2, p.2), (parseSaltedSigWord (saltLen p.1.1.1) p.1.2.2).2)) =
      fun p => saltedVerifyCheck sys saltLen p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
    funext p
    rfl
  rw [← heq]
  exact h1

/-- Keyless word-level commitment scheme evaluating `AnonymousToken.Conservation.wordNoteCom H`. -/
@[expose] def wordNoteComScheme (H : List Bool → List Bool → List Bool) (n : ℕ) (ck : List Bool) :
    Crypto.Commitment.Scheme Unit (List Bool × List Bool × ℕ) (List Bool) (List Bool) where
  keyGen := pure ()
  commit _ m :=
    let (nf, ctx, cr) := m
    (pure (AnonymousToken.Conservation.wordNoteCom H n ck nf ctx cr [], []) :
      ProbComp (List Bool × List Bool))
  verify _ m c o :=
    let (nf, ctx, cr) := m
    decide (AnonymousToken.Conservation.wordNoteCom H n ck nf ctx cr o = c)

private theorem isCollision_noteCollisionToPair (H : List Bool → List Bool → List Bool)
    (n : ℕ) (ck : List Bool)
    (col : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool))
    (hbind : (wordNoteComScheme H n ck).isBindingCollision () col = true) :
    Crypto.isCollision H (fun _ _ => true) n ck
      (AnonymousToken.Conservation.noteCollisionToPair col).1
      (AnonymousToken.Conservation.noteCollisionToPair col).2 = true := by
  simp only [wordNoteComScheme, Crypto.Commitment.Scheme.isBindingCollision,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  rcases hbind with ⟨⟨hne, hc0⟩, hc1⟩
  simp only [Crypto.isCollision, AnonymousToken.Conservation.noteCollisionToPair,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨fun heq => hne ?_, hc0.trans hc1.symm⟩
  have hinj := AnonymousToken.Conservation.encComInput.injective heq
  exact Prod.ext (congrArg AnonymousToken.Conservation.ComInput.nullifier hinj)
    (Prod.ext (congrArg AnonymousToken.Conservation.ComInput.context hinj)
      (congrArg AnonymousToken.Conservation.ComInput.credit hinj))

/-- Checked parser for `AnonymousToken.Conservation.wordTag` words (`encPair encBits encNat`). -/
@[expose] def parseWordTag? (w : List Bool) : Option (List Bool × ℕ) :=
  if isValidWordPair w &&
      decide (encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w) then
    some (undelimit w, Decoder.nat.decode (dropDelimited w))
  else none

@[fun_prop]
theorem computableInPolyTime_parseWordTag? :
    ComputableInPolyTime parseWordTag? encBits (encOption (encPair encBits encNat)) := by
  unfold parseWordTag?
  have hdec : ComputableInPolyTime Decoder.nat.decode encBits encNat :=
    Decoder.computableInPolyTime Decoder.nat
  have henc : ComputableInPolyTime encNat encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  fun_prop

theorem parseWordTag?_wordTag (c : List Bool) (x : ℕ) :
    parseWordTag? (AnonymousToken.Conservation.wordTag c x) = some (c, x) := by
  have hw :
      AnonymousToken.Conservation.wordTag c x =
        encPair encBits encBits (c, encNat x) := rfl
  rw [hw]
  have hvp : isValidWordPair (encPair encBits encBits (c, encNat x)) = true :=
    isValidWordPair_encPair c (encNat x)
  have huf : undelimit (encPair encBits encBits (c, encNat x)) = c := by
    simp [encPair_apply, encBits_apply, undelimit_delimit_append]
  have hdf : dropDelimited (encPair encBits encBits (c, encNat x)) = encNat x := by
    simp [encPair_apply, encBits_apply, dropDelimited_delimit_append]
  simp only [parseWordTag?, hvp, Bool.true_and, huf, hdf, Decoder.nat.decode_enc,
    decide_true, ↓reduceIte]

theorem parseWordTag?_eq_some_iff (w c : List Bool) (x : ℕ) :
    parseWordTag? w = some (c, x) ↔ w = AnonymousToken.Conservation.wordTag c x := by
  constructor
  · intro h
    cases hv :
        isValidWordPair w &&
          decide (encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w) with
    | false =>
      simp only [parseWordTag?, hv, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    | true =>
      simp only [parseWordTag?, hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hvp, hnat⟩
      unfold isValidWordPair at hvp
      have hvp' : w = encPair encBits encBits (undelimit w, dropDelimited w) :=
        (of_decide_eq_true hvp).symm
      have hnat' : encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w :=
        of_decide_eq_true hnat
      calc
        w = encPair encBits encBits (undelimit w, dropDelimited w) := hvp'
        _ = encPair encBits encBits
              (undelimit w, encNat (Decoder.nat.decode (dropDelimited w))) := by rw [hnat']
        _ = AnonymousToken.Conservation.wordTag (undelimit w)
              (Decoder.nat.decode (dropDelimited w)) := rfl
  · rintro rfl
    exact parseWordTag?_wordTag c x

/-- Checked parser for salted tag random-oracle queries `((c, t), r)` encoded as
`encPair encBits encBits (wordTag c t, encBitString sLen r)`. -/
@[expose] def parseSaltedTagQuery? (sLen : ℕ) (w : List Bool) :
    Option ((List Bool × ℕ) × BitString sLen) :=
  match parseSaltedQuery? sLen w with
  | none => none
  | some (m, r) => (parseWordTag? m).map fun tag => (tag, r)

theorem parseSaltedTagQuery?_eq_some_iff (sLen : ℕ) (w c : List Bool) (t : ℕ)
    (r : BitString sLen) :
    parseSaltedTagQuery? sLen w = some ((c, t), r) ↔
      w = encPair encBits encBits
        (AnonymousToken.Conservation.wordTag c t, encBitString sLen r) := by
  constructor
  · intro h
    dsimp only [parseSaltedTagQuery?] at h
    cases hq : parseSaltedQuery? sLen w with
    | none => simp [hq] at h
    | some mr =>
      simp only [hq, Option.map_eq_some_iff] at h
      rcases h with ⟨tag, htag, hpair⟩
      have heq : mr = (AnonymousToken.Conservation.wordTag c t, r) := by
        cases hpair
        simp only [parseWordTag?_eq_some_iff] at htag
        exact Prod.ext htag rfl
      rw [heq] at hq
      exact (parseSaltedQuery?_eq_some_iff sLen w _ r).mp hq
  · rintro rfl
    dsimp only [parseSaltedTagQuery?]
    rw [parseSaltedQuery?_encPair]
    dsimp only
    rw [parseWordTag?_wordTag]
    rfl

private def filterGoodWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (Q × BitString tLen) :=
  filterGoodCache parse (BitString.ofList tLen) cache

private def filterBadWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (List Bool × BitString tLen) :=
  filterBadCache parse (BitString.ofList tLen) cache

private theorem lookup_filterGoodWordCache {Q : Type} [DecidableEq Q]
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (tLen : ℕ) (cache : List (List Bool × List Bool)) (q : Q) :
    (filterGoodWordCache parse tLen cache).lookup q =
      (cache.lookup (encodeQ q)).map (BitString.ofList tLen) :=
  lookup_filterGoodCache parse encodeQ hparse (BitString.ofList tLen) cache q

private theorem lookup_filterBadWordCache {Q : Type}
    (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) {w : List Bool} (hw : parse w = none) :
    (filterBadWordCache parse tLen cache).lookup w =
      (cache.lookup w).map (BitString.ofList tLen) :=
  lookup_filterBadCache parse (BitString.ofList tLen) cache hw

/-- Word-level lazy random oracle step returning `tLen`-bit digests from `BitString.sampleList`. -/
@[expose] noncomputable def lookupOrSampleWord (tLen : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  let yOpt := cache.lookup q
  if yOpt.isSome then pure (yOpt.getD [], cache)
  else do
    let y ← BitString.sampleList tLen
    return (y, (q, y) :: cache)

private theorem isPPTOn_lookupOrSampleWord :
    IsPPTOn
      (encPair encUnary (encPair encBits (encList (encPair encBits encBits))))
      (encPair encBits (encList (encPair encBits encBits)))
      (fun x => lookupOrSampleWord x.1 x.2.1 x.2.2) := by
  have hlu :
      ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool × List Bool) => x.2.2.lookup x.2.1)
        (encPair encUnary (encPair encBits (encList (encPair encBits encBits))))
        (encOption encBits) :=
    computableInPolyTime_listLookup_with encBits encBits (by fun_prop) (by fun_prop)
  have hsmp := Probability.isPPTOn_sampleList
  unfold lookupOrSampleWord
  ppt

/-- Lazy memoized `sys.invert` step for deterministic word-level commitment binding. -/
@[expose] noncomputable def lazyInvertWord (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sk y : List Bool) (invCache : List (List Bool × Option (List Bool))) :
    ProbComp (Option (List Bool) × List (List Bool × Option (List Bool))) :=
  let xOpt := invCache.lookup y
  if xOpt.isSome then pure (xOpt.getD none, invCache)
  else do
    let x ← sys.invert n sk y
    return (x, (y, x) :: invCache)

private theorem isPPTOn_lazyInvertWord (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn
      (encPair (encPair encUnary (encPair encBits encBits))
        (encList (encPair encBits (encOption encBits))))
      (encPair (encOption encBits) (encList (encPair encBits (encOption encBits))))
      (fun x => lazyInvertWord sys x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hlu :
      ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List (List Bool × Option (List Bool)) =>
          x.2.lookup x.1.2.2)
        (encPair (encPair encUnary (encPair encBits encBits))
          (encList (encPair encBits (encOption encBits))))
        (encOption (encOption encBits)) :=
    computableInPolyTime_listLookup_with encBits (encOption encBits) (by fun_prop) (by fun_prop)
  have hinv := sys.invert_ppt
  unfold lazyInvertWord
  ppt

private def reqSignedMsgWord (r : WordConservationRequest) : List Bool × ℕ :=
  if reqIsIssue r then ((reqToIssueDefault r).commitment, 0)
  else ((reqToSpendDefault r).changeCommitment, (reqToSpendDefault r).refund)

private theorem reqSignedMsgWord_eq (r : WordConservationRequest) :
    reqSignedMsgWord r = AnonymousToken.Conservation.Request.signedMessage Prod.mk r := by
  cases r <;> rfl

private def reqOutputPayloadWord (r : WordConservationRequest) :
    AnonymousToken.Payload (AnonymousToken.Credit.Note (List Bool) (List Bool)) (List Bool) :=
  ⟨reqOutputNote r,
    if reqIsIssue r then (reqToIssueDefault r).opening else (reqToSpendDefault r).newOpening⟩

private theorem reqOutputPayloadWord_eq (r : WordConservationRequest) :
    reqOutputPayloadWord r = r.outputPayload := by
  cases r <;> rfl

private theorem computableInPolyTime_romFindBindingCollision
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List WordConservationRequest =>
        romFindBindingCollision (com x.1.1 x.1.2) x.2)
      (encPair AnonymousToken.encParamInput (encList AnonymousToken.Conservation.encWordRequest))
      AnonymousToken.Conservation.encWordBindingCollision := by
  let NotePayload :=
    AnonymousToken.Payload (AnonymousToken.Credit.Note (List Bool) (List Bool)) (List Bool)
  let eIn :=
    encPair AnonymousToken.encParamInput (encList AnonymousToken.Conservation.encWordRequest)
  let eOut := encPair AnonymousToken.Conservation.encNotePayload
    AnonymousToken.Conservation.encNotePayload
  have hReqIs :
      ComputableInPolyTime reqIsIssue AnonymousToken.Conservation.encWordRequest encBool :=
    computableInPolyTime_reqIsIssue
  have hToIss :
      ComputableInPolyTime reqToIssueDefault
        AnonymousToken.Conservation.encWordRequest AnonymousToken.Conservation.encIssueRequest :=
    computableInPolyTime_reqToIssueDefault
  have hToSpd :
      ComputableInPolyTime reqToSpendDefault
        AnonymousToken.Conservation.encWordRequest AnonymousToken.Conservation.encSpendRequest :=
    computableInPolyTime_reqToSpendDefault
  have hOutNote :
      ComputableInPolyTime reqOutputNote
        AnonymousToken.Conservation.encWordRequest AnonymousToken.Conservation.encCreditNote :=
    computableInPolyTime_reqOutputNote
  have hSigned :
      ComputableInPolyTime reqSignedMsgWord
        AnonymousToken.Conservation.encWordRequest (encPair encBits encNat) := by
    unfold reqSignedMsgWord
    fun_prop
  have hPay :
      ComputableInPolyTime reqOutputPayloadWord
        AnonymousToken.Conservation.encWordRequest AnonymousToken.Conservation.encNotePayload := by
    unfold reqOutputPayloadWord
    have hOp :
        ComputableInPolyTime
          (fun r : WordConservationRequest =>
            if reqIsIssue r then (reqToIssueDefault r).opening
            else (reqToSpendDefault r).newOpening)
          AnonymousToken.Conservation.encWordRequest encBits := by
      fun_prop
    exact AnonymousToken.encPayloadOf_mk_polyTime AnonymousToken.Conservation.encCreditNote
      hOutNote hOp
  let pair? : (ℕ × List Bool) × List WordConservationRequest →
      Option (NotePayload × NotePayload) :=
    fun x =>
      (AnonymousToken.Conservation.findNoteForgery x.2).elim none fun tok =>
        let note := tok.payload.message
        let tgt : List Bool × ℕ :=
          (com x.1.1 x.1.2 note.nullifier note.context note.credit tok.payload.opening, note.refund)
        Option.map (fun r => (tok.payload, reqOutputPayloadWord r))
          (x.2.find? fun r => decide (reqSignedMsgWord r = tgt))
  have hPair : ComputableInPolyTime pair? eIn (encOption eOut) := by
    dsimp only [pair?]
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_romFindNoteForgery.comp
        (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
      (ComputableInPolyTime.const none) ?_
    let eMid := encPair eIn AnonymousToken.Conservation.encNoteToken
    have hIn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List WordConservationRequest) ×
        AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
          (List Bool) (List Bool) => p.1) eMid eIn := by fun_prop
    have hTok : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List WordConservationRequest) ×
        AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
          (List Bool) (List Bool) => p.2) eMid AnonymousToken.Conservation.encNoteToken := by
      fun_prop
    have hPayload :
        ComputableInPolyTime (fun p => p.2.payload)
          eMid AnonymousToken.Conservation.encNotePayload :=
      AnonymousToken.encTokenOf_payload_polyTime AnonymousToken.Conservation.encCreditNote hTok
    have hNote :
        ComputableInPolyTime (fun p => p.2.payload.message)
          eMid AnonymousToken.Conservation.encCreditNote :=
      AnonymousToken.encPayloadOf_message_polyTime
        AnonymousToken.Conservation.encCreditNote hPayload
    have hOp : ComputableInPolyTime (fun p => p.2.payload.opening) eMid encBits :=
      AnonymousToken.encPayloadOf_opening_polyTime
        AnonymousToken.Conservation.encCreditNote hPayload
    have hParam : ComputableInPolyTime (fun p => p.1.1) eMid AnonymousToken.encParamInput := by
      fun_prop
    have hComTgt :
        ComputableInPolyTime
          (fun p => com p.1.1.1 p.1.1.2 p.2.payload.message.nullifier
            p.2.payload.message.context p.2.payload.message.credit p.2.payload.opening)
          eMid encBits := by
      have harg :
          ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List WordConservationRequest) ×
                AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
                  (List Bool) (List Bool) =>
              (p.1.1,
                ({ nullifier := p.2.payload.message.nullifier
                   context := p.2.payload.message.context
                   credit := p.2.payload.message.credit
                   opening := p.2.payload.opening } : AnonymousToken.Conservation.ComInput)))
            eMid AnonymousToken.Conservation.encComArgs := by
        refine hParam.prod (AnonymousToken.Conservation.encComInput_mk_polyTime ?_ ?_ ?_ hOp)
        · exact AnonymousToken.Conservation.encCreditNote_nullifier_polyTime hNote
        · exact AnonymousToken.Conservation.encCreditNote_context_polyTime hNote
        · exact AnonymousToken.Conservation.encCreditNote_credit_polyTime hNote
      exact hcom.comp harg
    have hTgt :
        ComputableInPolyTime
          (fun p => (com p.1.1.1 p.1.1.2 p.2.payload.message.nullifier
            p.2.payload.message.context p.2.payload.message.credit p.2.payload.opening,
            p.2.payload.message.refund))
          eMid (encPair encBits encNat) :=
      hComTgt.prod (AnonymousToken.Conservation.encCreditNote_refund_polyTime hNote)
    let eStep := encPair eMid AnonymousToken.Conservation.encWordRequest
    have hFind :
        ComputableInPolyTime
          (fun p => p.1.2.find? fun r =>
            decide (reqSignedMsgWord r =
              (com p.1.1.1 p.1.1.2 p.2.payload.message.nullifier
                p.2.payload.message.context p.2.payload.message.credit p.2.payload.opening,
                p.2.payload.message.refund)))
          eMid (encOption AnonymousToken.Conservation.encWordRequest) := by
      refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
      have hs :=
        hSigned.comp (ComputableInPolyTime.snd' (ComputableInPolyTime.id' (encIn := eStep)))
      have ht :=
        hTgt.comp (ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := eStep)))
      exact ComputableInPolyTime.decide_eq' hs ht
    refine ComputableInPolyTime.optionMapWithInput hFind ?_
    exact (hPayload.comp
        (ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := eStep)))).prod
      (hPay.comp (ComputableInPolyTime.snd' (ComputableInPolyTime.id' (encIn := eStep))))
  let toCol : ((ℕ × List Bool) × List WordConservationRequest) ×
      Option (NotePayload × NotePayload) →
      Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool) :=
    fun q => q.2.elim
      { commitment := com q.1.1.1 q.1.1.2 default default 0 default
        msg₀ := (default, default, 0)
        opening₀ := default
        msg₁ := (default, default, 0)
        opening₁ := default }
      fun p =>
        { commitment := com q.1.1.1 q.1.1.2 p.1.message.nullifier p.1.message.context
            p.1.message.credit p.1.opening
          msg₀ := (p.1.message.nullifier, p.1.message.context, p.1.message.credit)
          opening₀ := p.1.opening
          msg₁ := (p.2.message.nullifier, p.2.message.context, p.2.message.credit)
          opening₁ := p.2.opening }
  let eFull := encPair eIn (encOption eOut)
  let defCom : AnonymousToken.Conservation.ComInput :=
    { nullifier := default, context := default, credit := 0, opening := default }
  have hToCol : ComputableInPolyTime toCol eFull
      AnonymousToken.Conservation.encWordBindingCollision := by
    dsimp only [toCol]
    refine ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.snd' (ComputableInPolyTime.id' (encIn := eFull)))
      ?_ ?_
    · have hcom0 :
          ComputableInPolyTime
            (fun q : ((ℕ × List Bool) × List WordConservationRequest) ×
                Option (NotePayload × NotePayload) =>
              com q.1.1.1 q.1.1.2 default default 0 default)
            eFull encBits :=
        hcom.comp ((ComputableInPolyTime.fst'
            (ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := eFull)))).prod
          (ComputableInPolyTime.const defCom))
      exact AnonymousToken.Conservation.encWordBindingCollision_mk_polyTime
        hcom0 (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
        (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
    · let eColIn := encPair eFull eOut
      have hp1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            p.2.1.message)
          eColIn AnonymousToken.Conservation.encCreditNote :=
        AnonymousToken.encPayloadOf_message_polyTime AnonymousToken.Conservation.encCreditNote
          (by fun_prop)
      have hop1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            p.2.1.opening)
          eColIn encBits :=
        AnonymousToken.encPayloadOf_opening_polyTime AnonymousToken.Conservation.encCreditNote
          (by fun_prop)
      have hp2 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            p.2.2.message)
          eColIn AnonymousToken.Conservation.encCreditNote :=
        AnonymousToken.encPayloadOf_message_polyTime AnonymousToken.Conservation.encCreditNote
          (by fun_prop)
      have hop2 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            p.2.2.opening)
          eColIn encBits :=
        AnonymousToken.encPayloadOf_opening_polyTime AnonymousToken.Conservation.encCreditNote
          (by fun_prop)
      have hParam1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            p.1.1.1)
          eColIn AnonymousToken.encParamInput :=
        ComputableInPolyTime.fst'
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
            (ComputableInPolyTime.id' (encIn := eColIn))))
      have hcom1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            com p.1.1.1.1 p.1.1.1.2 p.2.1.message.nullifier p.2.1.message.context
              p.2.1.message.credit p.2.1.opening)
          eColIn encBits :=
        hcom.comp (hParam1.prod
          (AnonymousToken.Conservation.encComInput_mk_polyTime
            (AnonymousToken.Conservation.encCreditNote_nullifier_polyTime hp1)
            (AnonymousToken.Conservation.encCreditNote_context_polyTime hp1)
            (AnonymousToken.Conservation.encCreditNote_credit_polyTime hp1) hop1))
      have hm0 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            (p.2.1.message.nullifier, p.2.1.message.context, p.2.1.message.credit))
          eColIn AnonymousToken.Conservation.encWordComMessage :=
        (AnonymousToken.Conservation.encCreditNote_nullifier_polyTime hp1).prod
          ((AnonymousToken.Conservation.encCreditNote_context_polyTime hp1).prod
            (AnonymousToken.Conservation.encCreditNote_credit_polyTime hp1))
      have hm1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List WordConservationRequest) ×
              Option (NotePayload × NotePayload)) × NotePayload × NotePayload =>
            (p.2.2.message.nullifier, p.2.2.message.context, p.2.2.message.credit))
          eColIn AnonymousToken.Conservation.encWordComMessage :=
        (AnonymousToken.Conservation.encCreditNote_nullifier_polyTime hp2).prod
          ((AnonymousToken.Conservation.encCreditNote_context_polyTime hp2).prod
            (AnonymousToken.Conservation.encCreditNote_credit_polyTime hp2))
      exact AnonymousToken.Conservation.encWordBindingCollision_mk_polyTime hcom1 hm0 hop1 hm1 hop2
  have hcomp := hToCol.comp ((ComputableInPolyTime.id' (encIn := eIn)).prod hPair)
  have hEq :
      (fun x : (ℕ × List Bool) × List WordConservationRequest => toCol (x, pair? x)) =
        fun x => romFindBindingCollision (com x.1.1 x.1.2) x.2 := by
    funext x
    unfold romFindBindingCollision
    dsimp only [toCol, pair?, AnonymousToken.Conservation.noteBindingCollisionOrTrivial,
      AnonymousToken.Conservation.noteBindingCollision, AnonymousToken.Credit.target]
    cases hfind : AnonymousToken.Conservation.findNoteForgery x.2 with
    | none => simp
    | some tok =>
      simp only [Option.elim_some, Option.bind_some]
      have hfeq :
          (x.2.find? fun r => decide (reqSignedMsgWord r =
            (com x.1.1 x.1.2 tok.payload.message.nullifier tok.payload.message.context
              tok.payload.message.credit tok.payload.opening, tok.payload.message.refund))) =
          x.2.find? fun r => decide (AnonymousToken.Conservation.Request.signedMessage Prod.mk r =
            (com x.1.1 x.1.2 tok.payload.message.nullifier tok.payload.message.context
              tok.payload.message.credit tok.payload.opening, tok.payload.message.refund)) := by
        congr 1; funext r; simp only [reqSignedMsgWord_eq]
      rw [hfeq]
      cases hfd : x.2.find? fun r =>
          decide (AnonymousToken.Conservation.Request.signedMessage Prod.mk r =
            (com x.1.1 x.1.2 tok.payload.message.nullifier tok.payload.message.context
              tok.payload.message.credit tok.payload.opening, tok.payload.message.refund)) with
      | none => simp
      | some r => simp [reqOutputPayloadWord_eq]
  rw [← hEq]
  exact hcomp

/-- Word-level stateful handler for `detCommitmentBindingReductionWord`. -/
@[expose] noncomputable def detBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest) :
    ProbComp (List Bool ×
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let ((roCache, invCache), accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (y, ((roCache', invCache), accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
        let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) msg roCache
        let (xOpt, invCache') ← lazyInvertWord sys n sk y invCache
        return (encOption encBits (some (encOption encBits xOpt)),
          ((roCache', invCache'), accepted ++ [.issue ir]))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))
    | .spend sr =>
      let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
        sr.inputNote.credit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
        let (y₁, roCache₁) ← lookupOrSampleWord (sys.targetLen n) m₁ roCache
        if sys.wordCheck n pk y₁ (decodePreimageWord sr.signature) then do
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let (y₂, roCache₂) ← lookupOrSampleWord (sys.targetLen n) m₂ roCache₁
          let (xOpt, invCache') ← lazyInvertWord sys n sk y₂ invCache
          return (encOption encBits (some (encOption encBits xOpt)),
            ((roCache₂, invCache'), accepted ++ [.spend sr]))
        else
          return (encOption encBits none, ((roCache₁, invCache), accepted))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))

/-- Word-level PPT commitment-binding reduction corresponding to
`HashAndSign.detCommitmentBindingReduction`. -/
noncomputable def detCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) := do
  let keys ← sys.keyGen n
  let (_, _, accepted) ←
    (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
      (detBindingHandlerWord sys com ((n, ck), keys)) (([], []), [])
  return romFindBindingCollision (com n ck) accepted


private theorem cacheLookupOrSample_support {V : Type} (comp : ProbComp V)
    (cache : List (List Bool × V)) (k : List Bool) (d : V)
    {v : V} {cache' : List (List Bool × V)}
    (hsupp : (v, cache') ∈
      (do
        let opt := cache.lookup k
        if opt.isSome then return (opt.getD d, cache)
        else do
          let v₀ ← comp
          return (v₀, (k, v₀) :: cache)).eval.support) :
    (cache.lookup k = some v ∧ cache' = cache) ∨
      (cache.lookup k = none ∧ v ∈ comp.eval.support ∧ cache' = (k, v) :: cache) := by
  cases hlu : cache.lookup k with
  | some v₀ =>
    simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨v₀, hv₀, rfl, rfl⟩
    exact Or.inr ⟨rfl, hv₀, rfl⟩

private theorem lookupOrSampleWord_support {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)}
    (hinv : ∀ e ∈ cache, e.2.length ≤ tLen)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length ≤ tLen ∧ (∀ e ∈ cache', e.2.length ≤ tLen) ∧
      (encList (encPair encBits encBits) cache').length ≤
        (encList (encPair encBits encBits) cache).length +
          (2 * (2 * q.length + 1 + tLen) + 1) := by
  dsimp only [lookupOrSampleWord] at hsupp
  rcases cacheLookupOrSample_support (BitString.sampleList tLen) cache q [] hsupp with
    ⟨hlu, rfl⟩ | ⟨-, hy₀, rfl⟩
  · exact ⟨hinv _ (list_mem_of_lookup_eq_some hlu), hinv, by omega⟩
  · have hlen : y.length = tLen := support_sampleList_length hy₀
    refine ⟨by omega, fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact hlen.le
      · exact hinv e he
    · rw [length_encList_cons_eq, length_encPair]
      simp only [encBits_apply, hlen]
      omega

private theorem lazyInvertWord_support {sys : WordTrapdoorPreimageSystem} {n invB : ℕ}
    {sk y : List Bool} {invCache : List (List Bool × Option (List Bool))}
    (hInvMax : ∀ xOpt ∈ (sys.invert n sk y).eval.support,
      (encOption encBits xOpt).length ≤ invB)
    {xOpt : Option (List Bool)} {invCache' : List (List Bool × Option (List Bool))}
    (hsupp : (xOpt, invCache') ∈ (lazyInvertWord sys n sk y invCache).eval.support) :
    (encList (encPair encBits (encOption encBits)) invCache').length ≤
      (encList (encPair encBits (encOption encBits)) invCache).length +
        (2 * (2 * y.length + 1 + invB) + 1) := by
  dsimp only [lazyInvertWord] at hsupp
  rcases cacheLookupOrSample_support (sys.invert n sk y) invCache y none hsupp with
    ⟨-, rfl⟩ | ⟨-, hx₀, rfl⟩
  · omega
  · rw [length_encList_cons_eq, length_encPair]
    simp only [encBits_apply]
    have hlen := hInvMax xOpt hx₀
    omega

private def wordTagZero (c : List Bool) : List Bool :=
  AnonymousToken.Conservation.wordTag c 0

@[local fun_prop]
private theorem computableInPolyTime_wordTagZero :
    ComputableInPolyTime wordTagZero encBits encBits := by
  unfold wordTagZero AnonymousToken.Conservation.wordTag
  have hZero : ComputableInPolyTime (fun _ : List Bool => (0 : ℕ)) encBits encNat :=
    ComputableInPolyTime.const (encOut := encNat) 0
  have hPair : ComputableInPolyTime (fun c : List Bool => (c, (0 : ℕ)))
      encBits (encPair encBits encNat) :=
    ComputableInPolyTime.id'.prod hZero
  exact (ComputableInPolyTime.encoding_comp hPair)

@[local fun_prop]
private theorem computableInPolyTime_spendInputNote {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → WordSpendReq}
    (hg : ComputableInPolyTime g encIn AnonymousToken.Conservation.encSpendRequest) :
    ComputableInPolyTime (fun x => (g x).inputNote) encIn
      AnonymousToken.Conservation.encCreditNote :=
  AnonymousToken.Conservation.encCreditNote_mk_polyTime
    (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hg)
    (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hg)
    (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hg)
    (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hg)

private theorem computableInPolyTime_com6 {γ : Type} {encIn : γ ↪ List Bool}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {n : γ → ℕ} {ck nf ctx : γ → List Bool} {cr : γ → ℕ} {op : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hnf : ComputableInPolyTime nf encIn encBits)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hcr : ComputableInPolyTime cr encIn encNat)
    (hop : ComputableInPolyTime op encIn encBits) :
    ComputableInPolyTime
      (fun x => com (n x) (ck x) (nf x) (ctx x) (cr x) (op x)) encIn encBits :=
  hcom.comp ((hn.prod hck).prod
    (AnonymousToken.Conservation.encComInput_mk_polyTime hnf hctx hcr hop))

@[local fun_prop]
private theorem computableInPolyTime_wordCheckApp (sys : WordTrapdoorPreimageSystem) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
        sys.wordCheck p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encBits encBits)) (encOption encBits)) encBool := by
  have heq :
      (fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
        match p with
        | ((n, pk, y), xOpt) => sys.wordCheck n pk y xOpt) =
      fun p => sys.wordCheck p.1.1 p.1.2.1 p.1.2.2 p.2 := by
    funext ⟨⟨n, pk, y⟩, xOpt⟩
    rfl
  rw [← heq]
  exact sys.computableInPolyTime_wordCheck

private theorem computableInPolyTime_appendWordIssue :
    ComputableInPolyTime
      (fun p : List WordConservationRequest × WordIssueReq => p.1 ++ [.issue p.2])
      (encPair AnonymousToken.Conservation.encRequestLog
        AnonymousToken.Conservation.encIssueRequest)
      AnonymousToken.Conservation.encRequestLog := by
  have hElem :
      ComputableInPolyTime (fun p : List WordConservationRequest × WordIssueReq =>
          AnonymousToken.Conservation.Request.issue p.2)
        (encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encIssueRequest)
        AnonymousToken.Conservation.encWordRequest :=
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv.symm)
      (encIn := AnonymousToken.Conservation.encRequestSum)
      (encOut := AnonymousToken.Conservation.encWordRequest)
      fun r => by cases r <;> rfl).comp
      ((ComputableInPolyTime.sumInl AnonymousToken.Conservation.encIssueRequest
        AnonymousToken.Conservation.encSpendRequest).comp (by fun_prop))
  have hSing :
      ComputableInPolyTime
        (fun p : List WordConservationRequest × WordIssueReq =>
          [(.issue p.2 : WordConservationRequest)])
        (encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encIssueRequest)
        AnonymousToken.Conservation.encRequestLog :=
    (ComputableInPolyTime.cons AnonymousToken.Conservation.encWordRequest).comp
      (hElem.prod (ComputableInPolyTime.const (encOut := AnonymousToken.Conservation.encRequestLog)
        []))
  exact (ComputableInPolyTime.listAppend AnonymousToken.Conservation.encWordRequest).comp
    ((ComputableInPolyTime.fst'
      (ComputableInPolyTime.id'
        (encIn := encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encIssueRequest))).prod hSing)

private theorem computableInPolyTime_appendWordSpend :
    ComputableInPolyTime
      (fun p : List WordConservationRequest × WordSpendReq => p.1 ++ [.spend p.2])
      (encPair AnonymousToken.Conservation.encRequestLog
        AnonymousToken.Conservation.encSpendRequest)
      AnonymousToken.Conservation.encRequestLog := by
  have hElem :
      ComputableInPolyTime (fun p : List WordConservationRequest × WordSpendReq =>
          AnonymousToken.Conservation.Request.spend p.2)
        (encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encSpendRequest)
        AnonymousToken.Conservation.encWordRequest :=
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv.symm)
      (encIn := AnonymousToken.Conservation.encRequestSum)
      (encOut := AnonymousToken.Conservation.encWordRequest)
      fun r => by cases r <;> rfl).comp
      ((ComputableInPolyTime.sumInr AnonymousToken.Conservation.encIssueRequest
        AnonymousToken.Conservation.encSpendRequest).comp (by fun_prop))
  have hSing :
      ComputableInPolyTime
        (fun p : List WordConservationRequest × WordSpendReq =>
          [(.spend p.2 : WordConservationRequest)])
        (encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encSpendRequest)
        AnonymousToken.Conservation.encRequestLog :=
    (ComputableInPolyTime.cons AnonymousToken.Conservation.encWordRequest).comp
      (hElem.prod (ComputableInPolyTime.const (encOut := AnonymousToken.Conservation.encRequestLog)
        []))
  exact (ComputableInPolyTime.listAppend AnonymousToken.Conservation.encWordRequest).comp
    ((ComputableInPolyTime.fst'
      (ComputableInPolyTime.id'
        (encIn := encPair AnonymousToken.Conservation.encRequestLog
          AnonymousToken.Conservation.encSpendRequest))).prod hSing)

private theorem computableInPolyTime_encOptWordSome {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => encOption encBits (some (encA x))) encA encBits :=
  ComputableInPolyTime.encoding_comp
    ((ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encA))))

private noncomputable def detBindingHandlerWordIte (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest) :
    ProbComp (List Bool ×
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let ((roCache, invCache), accepted) := st
  let (isHash, word) := q
  if isHash then do
    let roRes ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (roRes.1, ((roRes.2, invCache), accepted))
  else
    let req := AnonymousToken.Conservation.wordRequestDecoder.decode word
    if reqIsIssue req then
      let ir := reqToIssueDefault req
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let msg := wordTagZero ir.commitment
        let roRes ← lookupOrSampleWord (sys.targetLen n) msg roCache
        let invRes ← lazyInvertWord sys n sk roRes.1 invCache
        return (encOption encBits (some (encOption encBits invRes.1)),
          ((roRes.2, invRes.2), accepted ++ [.issue ir]))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))
    else
      let sr := reqToSpendDefault req
      let tgtCom := com n ck sr.nullifier sr.ctx sr.oldCredit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.oldRefund
        let roRes₁ ← lookupOrSampleWord (sys.targetLen n) m₁ roCache
        if sys.wordCheck n pk roRes₁.1 (decodePreimageWord sr.signature) then do
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let roRes₂ ← lookupOrSampleWord (sys.targetLen n) m₂ roRes₁.2
          let invRes ← lazyInvertWord sys n sk roRes₂.1 invCache
          return (encOption encBits (some (encOption encBits invRes.1)),
            ((roRes₂.2, invRes.2), accepted ++ [.spend sr]))
        else
          return (encOption encBits none, ((roRes₁.2, invCache), accepted))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))

private theorem detBindingHandlerWord_eq_ite (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool)) (q : Bool × List Bool)
    (st : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest) :
    detBindingHandlerWord sys com caller q st = detBindingHandlerWordIte sys com caller q st := by
  rcases q with ⟨isHash, word⟩
  cases isHash
  · dsimp only [detBindingHandlerWord, detBindingHandlerWordIte]
    cases AnonymousToken.Conservation.wordRequestDecoder.decode word <;> rfl
  · rfl

private abbrev BindingCaller := (ℕ × List Bool) × (List Bool × List Bool)

private abbrev bindingCallerEnc : BindingCaller ↪ List Bool :=
  encPair AnonymousToken.encParamInput (encPair encBits encBits)

private structure BindingHandlerPolyFacts (Cache : Type) (cacheEnc : Cache ↪ List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool) where
  hn : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.1.1.1)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encUnary
  hck : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.1.1.2)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBits
  hpk : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.1.2.1)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBits
  hsk : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.1.2.2)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBits
  hCache0 : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.2.2.1)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) cacheEnc
  hacc0 : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.2.2.2)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
    AnonymousToken.Conservation.encRequestLog
  hWord0 : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => x.2.1.2)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBits
  hIsHash : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) => decide (x.2.1.1 = true))
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBool
  hIsIss : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      decide (reqIsIssue (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2) = true))
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBool
  hIssReq0 : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
    AnonymousToken.Conservation.encIssueRequest
  hSpdReq0 : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
    AnonymousToken.Conservation.encSpendRequest
  hIssCond : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      let ir := reqToIssueDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
      decide (com x.1.1.1 x.1.1.2 ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment))
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBool
  hSpdCond : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
      (decide (com x.1.1.1 x.1.1.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
        sr.changeCommitment) &&
      decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit)) &&
      !AnonymousToken.Conservation.hasSpentNullifier x.2.2.2 sr.ctx sr.nullifier)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBool
  hSpdTgtCom : ComputableInPolyTime (fun x : BindingCaller × ((Bool × List Bool) ×
      (Cache × List WordConservationRequest)) =>
      let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
      com x.1.1.1 x.1.1.2 sr.nullifier sr.ctx sr.oldCredit sr.oldOpening)
    (encHandlerCall bindingCallerEnc encBool
      (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))) encBits
  hTag : ComputableInPolyTime (fun p : List Bool × ℕ => AnonymousToken.Conservation.wordTag p.1 p.2)
    (encPair encBits encNat) encBits

private theorem mkBindingHandlerPolyFacts {Cache : Type} (cacheEnc : Cache ↪ List Bool)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    BindingHandlerPolyFacts Cache cacheEnc com := by
  let eH := encHandlerCall bindingCallerEnc encBool
    (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest))
  have hn : ComputableInPolyTime (fun x => x.1.1.1) eH encUnary := by
    dsimp only [eH, bindingCallerEnc, AnonymousToken.encParamInput]; fun_prop
  have hck : ComputableInPolyTime (fun x => x.1.1.2) eH encBits := by
    dsimp only [eH, bindingCallerEnc, AnonymousToken.encParamInput]; fun_prop
  have hpk : ComputableInPolyTime (fun x => x.1.2.1) eH encBits := by
    dsimp only [eH]; fun_prop
  have hsk : ComputableInPolyTime (fun x => x.1.2.2) eH encBits := by
    dsimp only [eH]; fun_prop
  have hCache0 : ComputableInPolyTime (fun x => x.2.2.1) eH cacheEnc := by
    dsimp only [eH]; fun_prop
  have hacc0 :
      ComputableInPolyTime (fun x => x.2.2.2) eH AnonymousToken.Conservation.encRequestLog := by
    dsimp only [eH]; fun_prop
  have hWord0 : ComputableInPolyTime (fun x => x.2.1.2) eH encBits := by
    dsimp only [eH]; fun_prop
  have hIsHash : ComputableInPolyTime (fun x => decide (x.2.1.1 = true)) eH encBool := by
    dsimp only [eH]; fun_prop
  have hWordDec0 :
      ComputableInPolyTime
        (fun x => AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
        eH AnonymousToken.Conservation.encWordRequest := by
    dsimp only [eH]; fun_prop
  have hIsIss :
      ComputableInPolyTime
        (fun x => decide (reqIsIssue
          (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2) = true)) eH encBool :=
    ComputableInPolyTime.decide_eq' (computableInPolyTime_reqIsIssue.comp hWordDec0)
      (ComputableInPolyTime.const true)
  have hIssReq0 :
      ComputableInPolyTime
        (fun x => reqToIssueDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
        eH AnonymousToken.Conservation.encIssueRequest :=
    computableInPolyTime_reqToIssueDefault.comp hWordDec0
  have hSpdReq0 :
      ComputableInPolyTime
        (fun x => reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2))
        eH AnonymousToken.Conservation.encSpendRequest :=
    computableInPolyTime_reqToSpendDefault.comp hWordDec0
  have hIssCom :
      ComputableInPolyTime
        (fun x =>
          let ir := reqToIssueDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          com x.1.1.1 x.1.1.2 ir.nullifier ir.ctx ir.amount ir.opening)
        eH encBits :=
    computableInPolyTime_com6 hcom hn hck
      (AnonymousToken.Conservation.encIssueRequest_nullifier_polyTime hIssReq0)
      (AnonymousToken.Conservation.encIssueRequest_ctx_polyTime hIssReq0)
      (AnonymousToken.Conservation.encIssueRequest_amount_polyTime hIssReq0)
      (AnonymousToken.Conservation.encIssueRequest_opening_polyTime hIssReq0)
  have hIssCond :
      ComputableInPolyTime
        (fun x => decide (
          let ir := reqToIssueDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          com x.1.1.1 x.1.1.2 ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment))
        eH encBool :=
    ComputableInPolyTime.decide_eq' hIssCom
      (AnonymousToken.Conservation.encIssueRequest_commitment_polyTime hIssReq0)
  have hSpdNewCom :
      ComputableInPolyTime
        (fun x =>
          let sr := reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          com x.1.1.1 x.1.1.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening)
        eH encBits :=
    computableInPolyTime_com6 hcom hn hck
      (AnonymousToken.Conservation.encSpendRequest_newNullifier_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_newCredit_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_newOpening_polyTime hSpdReq0)
  have hHasSpent :
      ComputableInPolyTime
        (fun x : BindingCaller × ((Bool × List Bool) × (Cache × List WordConservationRequest)) =>
          AnonymousToken.Conservation.hasSpentNullifier x.2.2.2
            (reqToSpendDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)).ctx
            (reqToSpendDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)).nullifier)
        eH encBool := by
    dsimp only [eH, bindingCallerEnc]
    exact computableInPolyTime_romHasSpentNullifier (by fun_prop) (by fun_prop) (by fun_prop)
  have hSpdCond :
      ComputableInPolyTime
        (fun x =>
          let sr := reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          (decide (com x.1.1.1 x.1.1.2 sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
            sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit)) &&
          !AnonymousToken.Conservation.hasSpentNullifier x.2.2.2 sr.ctx sr.nullifier)
        eH encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hSpdNewCom
          (AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime hSpdReq0)).prod
          (ComputableInPolyTime.decide_eq'
            ((AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hSpdReq0).binary_add'
              (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hSpdReq0))
            ((AnonymousToken.Conservation.encSpendRequest_newCredit_polyTime hSpdReq0).binary_add'
              (AnonymousToken.Conservation.encSpendRequest_debit_polyTime hSpdReq0))))).prod
        (ComputableInPolyTime.bool_not.comp hHasSpent))
  have hSpdTgtCom :
      ComputableInPolyTime
        (fun x =>
          let sr := reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)
          com x.1.1.1 x.1.1.2 sr.nullifier sr.ctx sr.oldCredit sr.oldOpening)
        eH encBits :=
    computableInPolyTime_com6 hcom hn hck
      (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hSpdReq0)
      (AnonymousToken.Conservation.encSpendRequest_oldOpening_polyTime hSpdReq0)
  have hTag :
      ComputableInPolyTime
        (fun p : List Bool × ℕ => AnonymousToken.Conservation.wordTag p.1 p.2)
        (encPair encBits encNat) encBits := by
    unfold AnonymousToken.Conservation.wordTag
    fun_prop
  exact ⟨hn, hck, hpk, hsk, hCache0, hacc0, hWord0, hIsHash, hIsIss, hIssReq0, hSpdReq0, hIssCond,
    hSpdCond, hSpdTgtCom, hTag⟩

private def bindingIssWord (w : List Bool) : List Bool :=
  AnonymousToken.Conservation.encWordRequest
    (.issue (reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)))

private def bindingSpdWord (w : List Bool) : List Bool :=
  AnonymousToken.Conservation.encWordRequest
    (.spend (reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)))

private def bindingIssMsg (w : List Bool) : List Bool :=
  AnonymousToken.Conservation.wordTag
    (reqToIssueDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)).commitment 0

private def bindingSpdM1 (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (x : BindingCaller × List Bool) : List Bool :=
  let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2)
  AnonymousToken.Conservation.wordTag
    (com x.1.1.1 x.1.1.2 sr.nullifier sr.ctx sr.oldCredit sr.oldOpening) sr.oldRefund

private def bindingSpdM2 (w : List Bool) : List Bool :=
  let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)
  AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund

private structure BindingQueryPolyFacts
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool) where
  hCallerN : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.1.1.1)
    (encPair bindingCallerEnc encBits) encUnary
  hCallerSk : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.1.2.2)
    (encPair bindingCallerEnc encBits) encBits
  hCallerWord : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.2)
    (encPair bindingCallerEnc encBits) encBits
  hIssWordPoly : ComputableInPolyTime
    (fun x : BindingCaller × List Bool => (bindingIssWord x.2).length)
    (encPair bindingCallerEnc encBits) encUnary
  hSpdWordPoly : ComputableInPolyTime
    (fun x : BindingCaller × List Bool => (bindingSpdWord x.2).length)
    (encPair bindingCallerEnc encBits) encUnary
  hIssMsgPoly : ComputableInPolyTime
    (fun x : BindingCaller × List Bool => (bindingIssMsg x.2).length)
    (encPair bindingCallerEnc encBits) encUnary
  hSpdM1Poly : ComputableInPolyTime
    (fun x : BindingCaller × List Bool => (bindingSpdM1 com x).length)
    (encPair bindingCallerEnc encBits) encUnary
  hSpdM2Poly : ComputableInPolyTime
    (fun x : BindingCaller × List Bool => (bindingSpdM2 x.2).length)
    (encPair bindingCallerEnc encBits) encUnary

private theorem mkBindingQueryPolyFacts
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    BindingQueryPolyFacts com := by
  let eQuery := encPair bindingCallerEnc encBits
  have hCallerN : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.1.1.1)
      eQuery encUnary := by
    dsimp only [eQuery, bindingCallerEnc, AnonymousToken.encParamInput]; fun_prop
  have hCallerCk : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.1.1.2)
      eQuery encBits := by
    dsimp only [eQuery, bindingCallerEnc, AnonymousToken.encParamInput]; fun_prop
  have hCallerSk : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.1.2.2)
      eQuery encBits := by
    dsimp only [eQuery, bindingCallerEnc]; fun_prop
  have hCallerWord : ComputableInPolyTime (fun x : BindingCaller × List Bool => x.2)
      eQuery encBits := by
    dsimp only [eQuery, bindingCallerEnc]; fun_prop
  have hCallerReq :
      ComputableInPolyTime
        (fun x : BindingCaller × List Bool =>
          AnonymousToken.Conservation.wordRequestDecoder.decode x.2)
        eQuery AnonymousToken.Conservation.encWordRequest := by
    dsimp only [eQuery, bindingCallerEnc]; fun_prop
  have hTag :
      ComputableInPolyTime
        (fun p : List Bool × ℕ => AnonymousToken.Conservation.wordTag p.1 p.2)
        (encPair encBits encNat) encBits := by
    unfold AnonymousToken.Conservation.wordTag
    fun_prop
  have hIssWordPoly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (bindingIssWord x.2).length)
        eQuery encUnary := by
    have heq :
        (fun x : BindingCaller × List Bool => (AnonymousToken.Conservation.encRequestSum
          (.inl (reqToIssueDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2)))).length) =
        fun x : BindingCaller × List Bool => (bindingIssWord x.2).length := rfl
    rw [← heq]
    exact ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp
      ((ComputableInPolyTime.sumInl AnonymousToken.Conservation.encIssueRequest
        AnonymousToken.Conservation.encSpendRequest).comp
        (computableInPolyTime_reqToIssueDefault.comp hCallerReq)))
  have hSpdWordPoly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (bindingSpdWord x.2).length)
        eQuery encUnary := by
    have heq :
        (fun x : BindingCaller × List Bool => (AnonymousToken.Conservation.encRequestSum
          (.inr (reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode x.2)))).length) =
        fun x : BindingCaller × List Bool => (bindingSpdWord x.2).length := rfl
    rw [← heq]
    exact ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp
      ((ComputableInPolyTime.sumInr AnonymousToken.Conservation.encIssueRequest
        AnonymousToken.Conservation.encSpendRequest).comp
        (computableInPolyTime_reqToSpendDefault.comp hCallerReq)))
  have hIssMsgPoly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (bindingIssMsg x.2).length)
        eQuery encUnary := by
    have hIssReq := computableInPolyTime_reqToIssueDefault.comp hCallerReq
    have hMsg :
        ComputableInPolyTime (fun x : BindingCaller × List Bool => bindingIssMsg x.2)
          eQuery encBits :=
      hTag.comp ((AnonymousToken.Conservation.encIssueRequest_commitment_polyTime hIssReq).prod
        (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.length_bits.comp hMsg
  have hSpdM1Poly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (bindingSpdM1 com x).length)
        eQuery encUnary := by
    have hSpdReq := computableInPolyTime_reqToSpendDefault.comp hCallerReq
    have hComM1 :
        ComputableInPolyTime
          (fun x : BindingCaller × List Bool =>
            let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2)
            com x.1.1.1 x.1.1.2 sr.nullifier sr.ctx sr.oldCredit sr.oldOpening)
          eQuery encBits :=
      computableInPolyTime_com6 hcom hCallerN hCallerCk
        (AnonymousToken.Conservation.encSpendRequest_nullifier_polyTime hSpdReq)
        (AnonymousToken.Conservation.encSpendRequest_ctx_polyTime hSpdReq)
        (AnonymousToken.Conservation.encSpendRequest_oldCredit_polyTime hSpdReq)
        (AnonymousToken.Conservation.encSpendRequest_oldOpening_polyTime hSpdReq)
    exact ComputableInPolyTime.length_bits.comp
      (hTag.comp (hComM1.prod
        (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hSpdReq)))
  have hSpdM2Poly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (bindingSpdM2 x.2).length)
        eQuery encUnary := by
    have hSpdReq := computableInPolyTime_reqToSpendDefault.comp hCallerReq
    have hM2 :
        ComputableInPolyTime (fun x : BindingCaller × List Bool => bindingSpdM2 x.2)
          eQuery encBits :=
      hTag.comp
        ((AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime hSpdReq).prod
          (AnonymousToken.Conservation.encSpendRequest_refund_polyTime hSpdReq))
    exact ComputableInPolyTime.length_bits.comp hM2
  exact ⟨hCallerN, hCallerSk, hCallerWord, hIssWordPoly, hSpdWordPoly, hIssMsgPoly, hSpdM1Poly,
    hSpdM2Poly⟩

private theorem computableInPolyTime_bindingPrep :
    ComputableInPolyTime
      (fun a : BindingCaller => (a.1.1, AnonymousToken.encWordPair (a.2.1, a.1.2)))
      bindingCallerEnc AnonymousToken.encParamInput := by
  dsimp only [bindingCallerEnc]
  have hPair : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × List Bool => (a.2.1, a.1.2))
      (encPair AnonymousToken.encParamInput (encPair encBits encBits))
      AnonymousToken.encWordPair := by
    dsimp only [AnonymousToken.encWordPair]
    fun_prop
  have hN : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool × List Bool => a.1.1)
      (encPair AnonymousToken.encParamInput (encPair encBits encBits)) encUnary := by
    dsimp only [AnonymousToken.encParamInput]
    fun_prop
  exact hN.prod (ComputableInPolyTime.encoding_comp hPair)

private theorem isPPTOn_bindingReduction_of_run {Cache : Type} (cacheEnc : Cache ↪ List Bool)
    (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    (A : WordROMExtractedAdversary) (initCache : Cache)
    (handler : BindingCaller → Bool × List Bool → Cache × List WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (reduction : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hRun :
      IsPPTOn bindingCallerEnc
        (encPair encBits (encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
        fun a =>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (handler a))
            (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run (initCache, []))
    (hred : ∀ n ck, reduction n ck = do
      let keys ← sys.keyGen n
      let (_, _, accepted) ←
        (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
          (handler ((n, ck), keys)) (initCache, [])
      return romFindBindingCollision (com n ck) accepted) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => reduction p.1 p.2) := by
  let stateEnc := encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  have hFind : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (List Bool × (Cache × List WordConservationRequest)) =>
        romFindBindingCollision (com x.1.1 x.1.2) x.2.2.2)
      (encPair AnonymousToken.encParamInput (encPair encBits stateEnc))
      AnonymousToken.Conservation.encWordBindingCollision :=
    (computableInPolyTime_romFindBindingCollision hcom).comp
      ((ComputableInPolyTime.fst' ComputableInPolyTime.id').prod
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
          (ComputableInPolyTime.snd' ComputableInPolyTime.id'))))
  have hBody :
      IsPPTOn AnonymousToken.encParamInput
        (encPair encBits stateEnc) (fun p => do
          let keys ← sys.keyGen p.1
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (handler (p, keys)))
            (A p.1 (AnonymousToken.encWordPair (keys.1, p.2)))).run (initCache, [])) :=
    (sys.keyGen_ppt.preprocess (ComputableInPolyTime.fst' ComputableInPolyTime.id')).bind_with hRun
  have hOut := hBody.map_with
    (f := fun p out => romFindBindingCollision (com p.1 p.2) out.2.2) hFind
  refine IsPPTOn.congr hOut ?_
  intro p
  simp only [hred, ProbOracleComp.runState, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure]
  rw [PMF.map_bind]
  rfl

/-- Uniform strict PPT certificate for `detCommitmentBindingReductionWord`. -/
@[program_certificate]
theorem isPPT_detCommitmentBindingReductionWord (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => detCommitmentBindingReductionWord sys com A p.1 p.2) := by
  let Cache := List (List Bool × List Bool) × List (List Bool × Option (List Bool))
  let cacheEnc : Cache ↪ List Bool :=
    encPair (encList (encPair encBits encBits)) (encList (encPair encBits (encOption encBits)))
  let stateEnc := encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  have hLookup := isPPTOn_lookupOrSampleWord
  have hInvert := isPPTOn_lazyInvertWord sys
  have htLen := sys.targetLen_poly
  have hHandler : IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
      (encPair encBits stateEnc) (fun x => detBindingHandlerWord sys com x.1 x.2.1 x.2.2) := by
    have hIte : IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
        (encPair encBits stateEnc)
        (fun x => detBindingHandlerWordIte sys com x.1 x.2.1 x.2.2) := by
      unfold detBindingHandlerWordIte
      let eH := encHandlerCall bindingCallerEnc encBool stateEnc
      have bf := mkBindingHandlerPolyFacts cacheEnc hcom
      have hn := bf.hn; have hpk := bf.hpk; have hsk := bf.hsk
      have hCache0 := bf.hCache0; have hacc0 := bf.hacc0; have hWord0 := bf.hWord0
      have hIsHash := bf.hIsHash; have hIsIss := bf.hIsIss
      have hIssReq0 := bf.hIssReq0; have hSpdReq0 := bf.hSpdReq0
      have hIssCond := bf.hIssCond; have hSpdCond := bf.hSpdCond
      have hSpdTgtCom := bf.hSpdTgtCom; have hTag := bf.hTag
      have hro0 :
          ComputableInPolyTime (fun x => x.2.2.1.1) eH (encList (encPair encBits encBits)) :=
        ComputableInPolyTime.fst' hCache0
      have hinv0 :
          ComputableInPolyTime (fun x => x.2.2.1.2)
            eH (encList (encPair encBits (encOption encBits))) :=
        ComputableInPolyTime.snd' hCache0
      have hNoneOut :
          ∀ {γ : Type} {eG : γ ↪ List Bool},
            ComputableInPolyTime (fun _ : γ => encOption encBits none) eG encBits :=
        fun {_ _} => ComputableInPolyTime.const (encOut := encBits) (encOption encBits none)
      let eRoOut := encPair encBits (encList (encPair encBits encBits))
      apply IsPPTOn.ite hIsHash
      · refine (hLookup.preprocess ((htLen.comp hn).prod (hWord0.prod hro0))).bind_with ?_
        have hp1 := ComputableInPolyTime.fst'
          (ComputableInPolyTime.id' (encIn := encPair eH eRoOut))
        exact ComputableInPolyTime.isPPTOn
          ((ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
            (ComputableInPolyTime.id' (encIn := encPair eH eRoOut)))).prod
            (((ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
              (ComputableInPolyTime.id' (encIn := encPair eH eRoOut)))).prod
              (hinv0.comp hp1)).prod (hacc0.comp hp1)))
      · apply IsPPTOn.ite hIsIss
        · refine IsPPTOn.ite hIssCond ?_ ?_
          · refine (hLookup.preprocess ((htLen.comp hn).prod
              ((computableInPolyTime_wordTagZero.comp
                (AnonymousToken.Conservation.encIssueRequest_commitment_polyTime hIssReq0)).prod
                hro0))).bind_with ?_
            have hp1 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id'
                (encIn := encPair eH (encPair encBits (encList (encPair encBits encBits)))))
            refine (hInvert.preprocess
              ((((hn.comp hp1)).prod ((hsk.comp hp1).prod
                (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id'
                    (encIn := encPair eH
                      (encPair encBits (encList (encPair encBits encBits))))))))).prod
                (hinv0.comp hp1))).bind_with ?_
            have hp2 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id'
                (encIn := encPair
                  (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                  (encPair (encOption encBits)
                    (encList (encPair encBits (encOption encBits))))))
            have hx2 := hp1.comp hp2
            refine ComputableInPolyTime.isPPTOn ?_
            refine ComputableInPolyTime.prod
              ((computableInPolyTime_encOptWordSome (encOption encBits)).comp
                (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id'
                    (encIn := encPair
                      (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                      (encPair (encOption encBits)
                        (encList (encPair encBits (encOption encBits)))))))))
              (((ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hp2)).prod
                (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id'
                    (encIn := encPair
                      (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                      (encPair (encOption encBits)
                        (encList (encPair encBits (encOption encBits))))))))).prod
                (computableInPolyTime_appendWordIssue.comp
                  ((hacc0.comp hx2).prod (hIssReq0.comp hx2))))
          · exact ComputableInPolyTime.isPPTOn
              ((hNoneOut (eG := eH)).prod
                (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id' (encIn := eH)))))
        · refine IsPPTOn.ite hSpdCond ?_ ?_
          · refine (hLookup.preprocess
              ((htLen.comp hn).prod ((hTag.comp (hSpdTgtCom.prod
                (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hSpdReq0))).prod
                hro0))).bind_with ?_
            have hp1 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id'
                (encIn := encPair eH (encPair encBits (encList (encPair encBits encBits)))))
            have hChk :
                ComputableInPolyTime
                  (fun p => decide (sys.wordCheck p.1.1.1.1 p.1.1.2.1 p.2.1
                    (decodePreimageWord
                      (reqToSpendDefault
                        (AnonymousToken.Conservation.wordRequestDecoder.decode
                          p.1.2.1.2)).signature) = true))
                  (encPair eH (encPair encBits (encList (encPair encBits encBits)))) encBool :=
              ComputableInPolyTime.decide_eq'
                ((computableInPolyTime_wordCheckApp sys).comp
                  (((hn.comp hp1).prod ((hpk.comp hp1).prod (by fun_prop))).prod
                    (computableInPolyTime_decodePreimageWord.comp
                      (AnonymousToken.Conservation.encSpendRequest_signature_polyTime
                        (hSpdReq0.comp hp1)))))
                (ComputableInPolyTime.const true)
            · apply IsPPTOn.ite hChk
              · refine (hLookup.preprocess
                  ((htLen.comp (hn.comp hp1)).prod
                    ((hTag.comp
                      ((AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime
                        (hSpdReq0.comp hp1)).prod
                        (AnonymousToken.Conservation.encSpendRequest_refund_polyTime
                          (hSpdReq0.comp hp1)))).prod
                      (by fun_prop)))).bind_with ?_
                have hp2 := ComputableInPolyTime.fst'
                  (ComputableInPolyTime.id'
                    (encIn := encPair
                      (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                      (encPair encBits (encList (encPair encBits encBits)))))
                have hx2 := hp1.comp hp2
                refine (hInvert.preprocess
                  ((((hn.comp hx2)).prod ((hsk.comp hx2).prod
                    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
                      (ComputableInPolyTime.id'
                        (encIn := encPair
                          (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                          (encPair encBits (encList (encPair encBits encBits))))))))).prod
                    (hinv0.comp hx2))).bind_with ?_
                have hp3 := ComputableInPolyTime.fst'
                  (ComputableInPolyTime.id'
                    (encIn := encPair
                      (encPair
                        (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                        (encPair encBits (encList (encPair encBits encBits))))
                      (encPair (encOption encBits)
                        (encList (encPair encBits (encOption encBits))))))
                have hx3 := hx2.comp hp3
                refine ComputableInPolyTime.isPPTOn ?_
                refine ComputableInPolyTime.prod
                  ((computableInPolyTime_encOptWordSome (encOption encBits)).comp
                    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
                      (ComputableInPolyTime.id'
                        (encIn := encPair
                          (encPair
                            (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                            (encPair encBits (encList (encPair encBits encBits))))
                          (encPair (encOption encBits)
                            (encList (encPair encBits (encOption encBits)))))))))
                  (((ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hp3)).prod
                    (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                      (ComputableInPolyTime.id'
                        (encIn := encPair
                          (encPair
                            (encPair eH (encPair encBits (encList (encPair encBits encBits))))
                            (encPair encBits (encList (encPair encBits encBits))))
                          (encPair (encOption encBits)
                            (encList (encPair encBits (encOption encBits))))))))).prod
                    (computableInPolyTime_appendWordSpend.comp
                      ((hacc0.comp hx3).prod (hSpdReq0.comp hx3))))
              · exact ComputableInPolyTime.isPPTOn
                  ((ComputableInPolyTime.const (encOut := encBits) (encOption encBits none)).prod
                    (((ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                      (ComputableInPolyTime.id'
                        (encIn := encPair eH
                          (encPair encBits (encList (encPair encBits encBits))))))).prod
                      (hinv0.comp hp1)).prod (hacc0.comp hp1)))
          · exact ComputableInPolyTime.isPPTOn
              ((hNoneOut (eG := eH)).prod
                (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id' (encIn := eH)))))
    exact hIte.congr (fun x => by rw [detBindingHandlerWord_eq_ite])
  obtain ⟨cInv, dInv, hInvLen⟩ := sys.invert_ppt.length_le
  let invMax (a : BindingCaller) : ℕ :=
    cInv * (2 * (2 * a.1.1 + 1 + 1 + (2 * a.2.2.length + 1 + sys.targetLen a.1.1)) + 3) ^ dInv
  have hInvMono :
      ∀ (a : BindingCaller) (y : List Bool), y.length ≤ sys.targetLen a.1.1 →
        ∀ xOpt ∈ (sys.invert a.1.1 a.2.2 y).eval.support,
          (encOption encBits xOpt).length ≤ invMax a := by
    intro a y hy xOpt hx
    have hlen := hInvLen (a.1.1, a.2.2, y) xOpt hx
    refine hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  let eQuery := encPair bindingCallerEnc encBits
  have qf := mkBindingQueryPolyFacts hcom
  let growth (a : BindingCaller) (w : List Bool) : ℕ :=
    64 * (w.length + (bindingIssWord w).length + (bindingSpdWord w).length +
      (bindingIssMsg w).length + (bindingSpdM1 com (a, w)).length +
      (bindingSpdM2 w).length + sys.targetLen a.1.1 + invMax a + 16)
  have hGrowth' :
      PolyBounded (fun pair : BindingCaller × List Bool => (eQuery pair).length)
        (fun x => growth x.1 x.2) := by
    dsimp only [growth]
    have ht : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => sys.targetLen x.1.1.1) :=
      ComputableInPolyTime.polyBounded (htLen.comp qf.hCallerN)
    have hw : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => x.2.length) :=
      ComputableInPolyTime.polyBounded (ComputableInPolyTime.length_bits.comp qf.hCallerWord)
    have hn : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => x.1.1.1) :=
      ComputableInPolyTime.polyBounded qf.hCallerN
    have hsk : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => x.1.2.2.length) :=
      ComputableInPolyTime.polyBounded (ComputableInPolyTime.length_bits.comp qf.hCallerSk)
    have hInvB : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => invMax x.1) := by
      dsimp only [invMax]
      exact PolyBounded.mul (.const _) (.pow (.add (.mul (.const _) (.add (.add (.add
        (.mul (.const _) hn) (.const _)) (.const _)) (.add (.add (.mul (.const _) hsk)
        (.const _)) ht))) (.const _)) dInv)
    exact PolyBounded.mul (.const _) (.add (.add (.add (.add (.add (.add (.add (.add hw
      qf.hIssWordPoly.polyBounded) qf.hSpdWordPoly.polyBounded) qf.hIssMsgPoly.polyBounded)
      qf.hSpdM1Poly.polyBounded) qf.hSpdM2Poly.polyBounded) ht) hInvB) (.const _))
  have hRun :
      IsPPTOn bindingCallerEnc (encPair encBits stateEnc) fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (detBindingHandlerWord sys com a))
          (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run (([], []), []) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth
      (input := bindingCallerEnc) (output := encBits) (operationEncoding := encBool)
      (stateEncoding := stateEnc) (growth := growth) hA computableInPolyTime_bindingPrep hHandler
      (ComputableInPolyTime.const _)
      (fun a st => ∀ e ∈ st.1.1, e.2.length ≤ sys.targetLen a.1.1)
      (fun _ e he => by cases he) ?_ ?_
    · obtain ⟨b, hbPoly, hb⟩ := hGrowth'
      exact ⟨b, hbPoly, fun ⟨a, w⟩ => hb (a, w)⟩
    intro a ⟨isHash, word⟩ ⟨⟨roCache, invCache⟩, accepted⟩ hinv ⟨out, ⟨⟨ro', inv'⟩, acc'⟩⟩ hsupp
    rcases a with ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩
    rw [detBindingHandlerWord_eq_ite] at hsupp
    dsimp only [detBindingHandlerWordIte] at hsupp
    dsimp only at hinv
    have hPairGrowth :
        ∀ (r₀ i₀ r₁ i₁ : _) (a₀ a₁ : _) (Δr Δi Δa : ℕ),
          (encList (encPair encBits encBits) r₁).length ≤
            (encList (encPair encBits encBits) r₀).length + Δr →
          (encList (encPair encBits (encOption encBits)) i₁).length ≤
            (encList (encPair encBits (encOption encBits)) i₀).length + Δi →
          (encList AnonymousToken.Conservation.encWordRequest a₁).length ≤
            (encList AnonymousToken.Conservation.encWordRequest a₀).length + Δa →
          (stateEnc ((r₁, i₁), a₁)).length ≤
            (stateEnc ((r₀, i₀), a₀)).length + (4 * Δr + 2 * Δi + Δa) := by
      intro r₀ i₀ r₁ i₁ a₀ a₁ Δr Δi Δa hr hi ha
      change (encPair (encPair (encList (encPair encBits encBits))
        (encList (encPair encBits (encOption encBits))))
        (encList AnonymousToken.Conservation.encWordRequest) ((r₁, i₁), a₁)).length ≤
        (encPair (encPair (encList (encPair encBits encBits))
          (encList (encPair encBits (encOption encBits))))
          (encList AnonymousToken.Conservation.encWordRequest) ((r₀, i₀), a₀)).length +
          (4 * Δr + 2 * Δi + Δa)
      rw [length_encPair, length_encPair, length_encPair, length_encPair]
      dsimp only
      omega
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsupp
      by_cases hIs : reqIsIssue (AnonymousToken.Conservation.wordRequestDecoder.decode word)
      · simp only [hIs, ↓reduceIte] at hsupp
        split_ifs at hsupp with hCond
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hsupp
          rcases hsupp with ⟨⟨y, ro₁⟩, hy_supp, ⟨xOpt, inv₁⟩, hx_supp, hEq⟩
          dsimp only at hx_supp hEq
          rcases Prod.mk.inj hEq with ⟨_, hstEq⟩
          rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
          rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
          rw [hro, hinv1, hacc]
          rcases lookupOrSampleWord_support hinv hy_supp with ⟨hy_len, hro_inv, hro_len⟩
          have hinv_len := lazyInvertWord_support (hInvMono ((n, ck), (pk, sk)) y hy_len) hx_supp
          have hacc_len :
              (encList AnonymousToken.Conservation.encWordRequest
                  (accepted ++ [.issue (reqToIssueDefault
                    (AnonymousToken.Conservation.wordRequestDecoder.decode word))])).length =
                (encList AnonymousToken.Conservation.encWordRequest accepted).length +
                  (2 * (bindingIssWord word).length + 1) :=
            AnonymousToken.length_encList_append_singleton _ _ _
          refine ⟨hro_inv, ?_⟩
          have hStep := hPairGrowth roCache invCache ro₁ inv₁ accepted
            (accepted ++ [.issue (reqToIssueDefault
              (AnonymousToken.Conservation.wordRequestDecoder.decode word))])
            _ _ _ hro_len hinv_len (le_of_eq hacc_len)
          refine hStep.trans ?_
          dsimp only [growth, bindingIssMsg, wordTagZero] at hy_len hro_len hinv_len hStep ⊢
          omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp
          rcases Prod.mk.inj hsupp with ⟨_, hstEq⟩
          rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
          rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
          rw [hro, hinv1, hacc]
          exact ⟨hinv, Nat.le_add_right _ _⟩
      · simp only [hIs, Bool.false_eq_true, ↓reduceIte] at hsupp
        split_ifs at hsupp with hCond
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
          rcases hsupp with ⟨⟨y₁, ro₁⟩, hy₁_supp, hrest⟩
          dsimp only at hrest
          rcases lookupOrSampleWord_support hinv hy₁_supp with ⟨hy₁_len, hro₁_inv, hro₁_len⟩
          split_ifs at hrest with hChk
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hrest
            rcases hrest with ⟨⟨y₂, ro₂⟩, hy₂_supp, ⟨xOpt, inv₁⟩, hx_supp, hEq⟩
            dsimp only at hx_supp hy₂_supp hEq
            rcases Prod.mk.inj hEq with ⟨_, hstEq⟩
            rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
            rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
            rw [hro, hinv1, hacc]
            rcases lookupOrSampleWord_support hro₁_inv hy₂_supp with ⟨hy₂_len, hro₂_inv, hro₂_len⟩
            have hinv_len := lazyInvertWord_support (hInvMono ((n, ck), (pk, sk)) y₂ hy₂_len)
              hx_supp
            have hacc_len :
                (encList AnonymousToken.Conservation.encWordRequest
                    (accepted ++ [.spend (reqToSpendDefault
                      (AnonymousToken.Conservation.wordRequestDecoder.decode word))])).length =
                  (encList AnonymousToken.Conservation.encWordRequest accepted).length +
                    (2 * (bindingSpdWord word).length + 1) :=
              AnonymousToken.length_encList_append_singleton _ _ _
            refine ⟨hro₂_inv, ?_⟩
            have hro_tot :
                (encList (encPair encBits encBits) ro₂).length ≤
                  (encList (encPair encBits encBits) roCache).length +
                    ((2 * (2 * (bindingSpdM1 com (((n, ck), (pk, sk)), word)).length + 1 +
                        sys.targetLen n) + 1) +
                      (2 * (2 * (bindingSpdM2 word).length + 1 + sys.targetLen n) + 1)) := by
              dsimp only [bindingSpdM1, bindingSpdM2] at hro₁_len hro₂_len ⊢
              omega
            have hStep := hPairGrowth roCache invCache ro₂ inv₁ accepted
              (accepted ++ [.spend (reqToSpendDefault
                (AnonymousToken.Conservation.wordRequestDecoder.decode word))])
              _ _ _ hro_tot hinv_len (le_of_eq hacc_len)
            refine hStep.trans ?_
            dsimp only [growth] at hy₁_len hy₂_len hinv_len hStep ⊢
            omega
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrest
            rcases Prod.mk.inj hrest with ⟨_, hstEq⟩
            rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
            rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
            rw [hro, hinv1, hacc]
            refine ⟨hro₁_inv, ?_⟩
            have hStep := hPairGrowth roCache invCache ro₁ invCache accepted accepted
              _ 0 0 hro₁_len (le_refl _) (le_refl _)
            refine hStep.trans ?_
            dsimp only [growth, bindingSpdM1] at hro₁_len hStep ⊢
            omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp
          rcases Prod.mk.inj hsupp with ⟨_, hstEq⟩
          rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
          rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
          rw [hro, hinv1, hacc]
          exact ⟨hinv, Nat.le_add_right _ _⟩
    · simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hsupp
      rcases hsupp with ⟨⟨y, ro₁⟩, hy_supp, hEq⟩
      rcases Prod.mk.inj hEq with ⟨_, hstEq⟩
      rcases Prod.mk.inj hstEq with ⟨hpairEq, hacc⟩
      rcases Prod.mk.inj hpairEq with ⟨hro, hinv1⟩
      rw [hro, hinv1, hacc]
      rcases lookupOrSampleWord_support hinv hy_supp with ⟨_, hro_inv, hro_len⟩
      refine ⟨hro_inv, ?_⟩
      have hStep := hPairGrowth roCache invCache ro₁ invCache accepted accepted
        _ 0 0 hro_len (le_refl _) (le_refl _)
      refine hStep.trans ?_
      dsimp only [growth] at hro_len hStep ⊢
      omega
  exact isPPTOn_bindingReduction_of_run cacheEnc sys hcom A ([], [])
    (detBindingHandlerWord sys com) (detCommitmentBindingReductionWord sys com A) hRun
    (fun _ _ => rfl)

private noncomputable def saltedBindingHandlerWordIte (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : List (List Bool × List Bool) × List WordConservationRequest) :
    ProbComp (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let (roCache, accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (y, (roCache', accepted))
  else
    let req := AnonymousToken.Conservation.wordRequestDecoder.decode word
    if reqIsIssue req then
      let ir := reqToIssueDefault req
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let r ← BitString.sampleList (saltLen n)
        let msg := wordTagZero ir.commitment
        let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (msg, r))
          roCache
        let xOpt ← sys.invert n sk y
        return (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
          (roCache', accepted ++ [.issue ir]))
      else
        return (encOption encBits none, (roCache, accepted))
    else
      let sr := reqToSpendDefault req
      let tgtCom := com n ck sr.nullifier sr.ctx sr.oldCredit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let sigPair := parseSaltedSigWord (saltLen n) sr.signature
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.oldRefund
        let (y₁, roCache₁) ←
          lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (m₁, sigPair.1)) roCache
        if sys.wordCheck n pk y₁ sigPair.2 then do
          let r ← BitString.sampleList (saltLen n)
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let (y₂, roCache₂) ←
            lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (m₂, r)) roCache₁
          let xOpt ← sys.invert n sk y₂
          return (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
            (roCache₂, accepted ++ [.spend sr]))
        else
          return (encOption encBits none, (roCache₁, accepted))
      else
        return (encOption encBits none, (roCache, accepted))

/-- Word-level stateful handler for `saltedCommitmentBindingReductionWord`. -/
@[expose] noncomputable def saltedBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : List (List Bool × List Bool) × List WordConservationRequest) :
    ProbComp (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let (roCache, accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (y, (roCache', accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let r ← BitString.sampleList (saltLen n)
        let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
        let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (msg, r))
          roCache
        let xOpt ← sys.invert n sk y
        return (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
          (roCache', accepted ++ [.issue ir]))
      else
        return (encOption encBits none, (roCache, accepted))
    | .spend sr =>
      let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
        sr.inputNote.credit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let sigPair := parseSaltedSigWord (saltLen n) sr.signature
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
        let (y₁, roCache₁) ←
          lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (m₁, sigPair.1)) roCache
        if sys.wordCheck n pk y₁ sigPair.2 then do
          let r ← BitString.sampleList (saltLen n)
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let (y₂, roCache₂) ←
            lookupOrSampleWord (sys.targetLen n) (encPair encBits encBits (m₂, r)) roCache₁
          let xOpt ← sys.invert n sk y₂
          return (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
            (roCache₂, accepted ++ [.spend sr]))
        else
          return (encOption encBits none, (roCache₁, accepted))
      else
        return (encOption encBits none, (roCache, accepted))

private theorem saltedBindingHandlerWord_eq_ite (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : List (List Bool × List Bool) × List WordConservationRequest) :
    saltedBindingHandlerWord sys saltLen com caller q st =
      saltedBindingHandlerWordIte sys saltLen com caller q st := by
  rcases q with ⟨isHash, word⟩
  cases isHash
  · dsimp only [saltedBindingHandlerWord, saltedBindingHandlerWordIte]
    cases AnonymousToken.Conservation.wordRequestDecoder.decode word <;> rfl
  · rfl

/-- Word-level PPT commitment-binding reduction corresponding to
`HashAndSign.saltedCommitmentBindingReduction`. -/
noncomputable def saltedCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) := do
  let keys ← sys.keyGen n
  let (_, _, accepted) ←
    (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
      (saltedBindingHandlerWord sys saltLen com ((n, ck), keys)) ([], [])
  return romFindBindingCollision (com n ck) accepted

/-- Uniform strict PPT certificate for `saltedCommitmentBindingReductionWord`. -/
@[program_certificate]
theorem isPPT_saltedCommitmentBindingReductionWord (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => saltedCommitmentBindingReductionWord sys saltLen com A p.1 p.2) := by
  let Cache := List (List Bool × List Bool)
  let cacheEnc : Cache ↪ List Bool := encList (encPair encBits encBits)
  let stateEnc := encPair cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  have hLookup := isPPTOn_lookupOrSampleWord
  have hsmpSalt := Probability.isPPTOn_sampleList
  have hInv := sys.invert_ppt
  have htLen := sys.targetLen_poly
  have hHandler : IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
      (encPair encBits stateEnc)
      (fun x => saltedBindingHandlerWord sys saltLen com x.1 x.2.1 x.2.2) := by
    have hIte : IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
        (encPair encBits stateEnc)
        (fun x => saltedBindingHandlerWordIte sys saltLen com x.1 x.2.1 x.2.2) := by
      unfold saltedBindingHandlerWordIte
      let eH := encHandlerCall bindingCallerEnc encBool stateEnc
      have bf := mkBindingHandlerPolyFacts cacheEnc hcom
      have hn := bf.hn; have hpk := bf.hpk; have hsk := bf.hsk
      have hro0 := bf.hCache0; have hacc0 := bf.hacc0; have hWord0 := bf.hWord0
      have hIsHash := bf.hIsHash; have hIsIss := bf.hIsIss
      have hIssReq0 := bf.hIssReq0; have hSpdReq0 := bf.hSpdReq0
      have hIssCond := bf.hIssCond; have hSpdCond := bf.hSpdCond
      have hSpdTgtCom := bf.hSpdTgtCom; have hTag := bf.hTag
      have hNoneOut :
          ∀ {γ : Type} {eG : γ ↪ List Bool},
            ComputableInPolyTime (fun _ : γ => encOption encBits none) eG encBits :=
        fun {_ _} => ComputableInPolyTime.const (encOut := encBits) (encOption encBits none)
      let eRoOut := encPair encBits (encList (encPair encBits encBits))
      apply IsPPTOn.ite hIsHash
      · refine (hLookup.preprocess ((htLen.comp hn).prod (hWord0.prod hro0))).bind_with ?_
        have hp1 := ComputableInPolyTime.fst'
          (ComputableInPolyTime.id' (encIn := encPair eH eRoOut))
        exact ComputableInPolyTime.isPPTOn
          ((ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
            (ComputableInPolyTime.id' (encIn := encPair eH eRoOut)))).prod
            ((ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
              (ComputableInPolyTime.id' (encIn := encPair eH eRoOut)))).prod
              (hacc0.comp hp1)))
      · apply IsPPTOn.ite hIsIss
        · refine IsPPTOn.ite hIssCond ?_ ?_
          · refine (hsmpSalt.preprocess (hsaltLen.comp hn)).bind_with ?_
            have hp1 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id' (encIn := encPair eH encBits))
            refine (hLookup.preprocess
              ((htLen.comp (hn.comp hp1)).prod
                ((ComputableInPolyTime.encoding_comp
                  ((computableInPolyTime_wordTagZero.comp
                    (AnonymousToken.Conservation.encIssueRequest_commitment_polyTime
                      (hIssReq0.comp hp1))).prod (by fun_prop))).prod
                  (hro0.comp hp1)))).bind_with ?_
            have hp2 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id' (encIn := encPair (encPair eH encBits) eRoOut))
            have hx2 := hp1.comp hp2
            refine (hInv.preprocess
              ((hn.comp hx2).prod ((hsk.comp hx2).prod (by fun_prop)))).bind_with ?_
            have hp3 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id'
                (encIn := encPair (encPair (encPair eH encBits) eRoOut) (encOption encBits)))
            have hx3 := hx2.comp hp3
            refine ComputableInPolyTime.isPPTOn ?_
            refine ComputableInPolyTime.prod
              ((computableInPolyTime_encOptWordSome (encPair encBits (encOption encBits))).comp
                ((ComputableInPolyTime.snd' (hp2.comp hp3)).prod (by fun_prop)))
              ((ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hp3)).prod
                (computableInPolyTime_appendWordIssue.comp
                  ((hacc0.comp hx3).prod (hIssReq0.comp hx3))))
          · exact ComputableInPolyTime.isPPTOn
              ((hNoneOut (eG := eH)).prod
                (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id' (encIn := eH)))))
        · refine IsPPTOn.ite hSpdCond ?_ ?_
          · have hSigPair0 :
                ComputableInPolyTime
                  (fun x => parseSaltedSigWord (saltLen x.1.1.1)
                    (reqToSpendDefault
                      (AnonymousToken.Conservation.wordRequestDecoder.decode x.2.1.2)).signature)
                  eH (encPair encBits (encOption encBits)) := by
              have hS := AnonymousToken.Conservation.encSpendRequest_signature_polyTime hSpdReq0
              have hSL := hsaltLen.comp hn
              exact computableInPolyTime_parseSaltedSigWord.comp (hSL.prod hS)
            refine (hLookup.preprocess
              ((htLen.comp hn).prod
                ((ComputableInPolyTime.encoding_comp
                  ((hTag.comp (hSpdTgtCom.prod
                    (AnonymousToken.Conservation.encSpendRequest_oldRefund_polyTime hSpdReq0))).prod
                    (ComputableInPolyTime.fst' hSigPair0))).prod hro0))).bind_with ?_
            have hp1 := ComputableInPolyTime.fst'
              (ComputableInPolyTime.id' (encIn := encPair eH eRoOut))
            have hChk :
                ComputableInPolyTime
                  (fun p => decide (sys.wordCheck p.1.1.1.1 p.1.1.2.1 p.2.1
                    (parseSaltedSigWord (saltLen p.1.1.1.1)
                      (reqToSpendDefault
                        (AnonymousToken.Conservation.wordRequestDecoder.decode
                          p.1.2.1.2)).signature).2 = true))
                  (encPair eH eRoOut) encBool :=
              ComputableInPolyTime.decide_eq'
                ((computableInPolyTime_wordCheckApp sys).comp
                  (((hn.comp hp1).prod ((hpk.comp hp1).prod (by fun_prop))).prod
                    (ComputableInPolyTime.snd' (hSigPair0.comp hp1))))
                (ComputableInPolyTime.const true)
            · apply IsPPTOn.ite hChk
              · refine (hsmpSalt.preprocess (hsaltLen.comp (hn.comp hp1))).bind_with ?_
                have hp2 := ComputableInPolyTime.fst'
                  (ComputableInPolyTime.id' (encIn := encPair (encPair eH eRoOut) encBits))
                have hx2 := hp1.comp hp2
                refine (hLookup.preprocess
                  ((htLen.comp (hn.comp hx2)).prod
                    ((ComputableInPolyTime.encoding_comp
                      ((hTag.comp
                        ((AnonymousToken.Conservation.encSpendRequest_changeCommitment_polyTime
                          (hSpdReq0.comp hx2)).prod
                          (AnonymousToken.Conservation.encSpendRequest_refund_polyTime
                            (hSpdReq0.comp hx2)))).prod
                        (ComputableInPolyTime.snd' (ComputableInPolyTime.id'
                          (encIn := encPair (encPair eH eRoOut) encBits))))).prod
                      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hp2))))).bind_with ?_
                have hp3 := ComputableInPolyTime.fst'
                  (ComputableInPolyTime.id'
                    (encIn := encPair (encPair (encPair eH eRoOut) encBits) eRoOut))
                have hx3 := hx2.comp hp3
                refine (hInv.preprocess
                  ((hn.comp hx3).prod ((hsk.comp hx3).prod (by fun_prop)))).bind_with ?_
                have hp4 := ComputableInPolyTime.fst'
                  (ComputableInPolyTime.id'
                    (encIn := encPair
                      (encPair (encPair (encPair eH eRoOut) encBits) eRoOut) (encOption encBits)))
                have hx4 := hx3.comp hp4
                refine ComputableInPolyTime.isPPTOn ?_
                refine ComputableInPolyTime.prod
                  ((computableInPolyTime_encOptWordSome (encPair encBits (encOption encBits))).comp
                    ((ComputableInPolyTime.snd' (hp3.comp hp4)).prod (by fun_prop)))
                  ((ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hp4)).prod
                    (computableInPolyTime_appendWordSpend.comp
                      ((hacc0.comp hx4).prod (hSpdReq0.comp hx4))))
              · exact ComputableInPolyTime.isPPTOn
                  ((ComputableInPolyTime.const (encOut := encBits) (encOption encBits none)).prod
                    ((ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                      (ComputableInPolyTime.id' (encIn := encPair eH eRoOut)))).prod
                      (hacc0.comp hp1)))
          · exact ComputableInPolyTime.isPPTOn
              ((hNoneOut (eG := eH)).prod
                (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
                  (ComputableInPolyTime.id' (encIn := eH)))))
    exact hIte.congr (fun x => by rw [saltedBindingHandlerWord_eq_ite])
  let eQuery := encPair bindingCallerEnc encBits
  have qf := mkBindingQueryPolyFacts hcom
  let spdSigSalt (x : BindingCaller × List Bool) : List Bool :=
    let sr := reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode x.2)
    (parseSaltedSigWord (saltLen x.1.1.1) sr.signature).1
  have hSpdSigSaltPoly :
      ComputableInPolyTime (fun x : BindingCaller × List Bool => (spdSigSalt x).length)
        eQuery encUnary := by
    have hCallerReq :
        ComputableInPolyTime
          (fun x : BindingCaller × List Bool =>
            AnonymousToken.Conservation.wordRequestDecoder.decode x.2)
          eQuery AnonymousToken.Conservation.encWordRequest := by
      dsimp only [eQuery, bindingCallerEnc]; fun_prop
    have hSpdReq := computableInPolyTime_reqToSpendDefault.comp hCallerReq
    have hSigSalt :
        ComputableInPolyTime spdSigSalt eQuery encBits :=
      ComputableInPolyTime.fst'
        (computableInPolyTime_parseSaltedSigWord.comp
          ((hsaltLen.comp qf.hCallerN).prod
            (AnonymousToken.Conservation.encSpendRequest_signature_polyTime hSpdReq)))
    exact ComputableInPolyTime.length_bits.comp hSigSalt
  let growth (a : BindingCaller) (w : List Bool) : ℕ :=
    64 * (w.length + (bindingIssWord w).length + (bindingSpdWord w).length +
      (bindingIssMsg w).length + (bindingSpdM1 com (a, w)).length +
      (spdSigSalt (a, w)).length + (bindingSpdM2 w).length +
      saltLen a.1.1 + sys.targetLen a.1.1 + 16)
  have hGrowth' :
      PolyBounded (fun pair : BindingCaller × List Bool => (eQuery pair).length)
        (fun x => growth x.1 x.2) := by
    dsimp only [growth]
    have ht : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => sys.targetLen x.1.1.1) :=
      ComputableInPolyTime.polyBounded (htLen.comp qf.hCallerN)
    have hsl : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => saltLen x.1.1.1) :=
      ComputableInPolyTime.polyBounded (hsaltLen.comp qf.hCallerN)
    have hw : PolyBounded (fun p : BindingCaller × List Bool => (eQuery p).length)
        (fun x => x.2.length) :=
      ComputableInPolyTime.polyBounded (ComputableInPolyTime.length_bits.comp qf.hCallerWord)
    exact PolyBounded.mul (.const _) (.add (.add (.add (.add (.add (.add (.add (.add (.add hw
      qf.hIssWordPoly.polyBounded) qf.hSpdWordPoly.polyBounded) qf.hIssMsgPoly.polyBounded)
      qf.hSpdM1Poly.polyBounded) hSpdSigSaltPoly.polyBounded) qf.hSpdM2Poly.polyBounded) hsl) ht)
      (.const _))
  have hRun :
      IsPPTOn bindingCallerEnc (encPair encBits stateEnc) fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (saltedBindingHandlerWord sys saltLen com a))
          (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run ([], []) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth
      (input := bindingCallerEnc) (output := encBits) (operationEncoding := encBool)
      (stateEncoding := stateEnc) (growth := growth) hA computableInPolyTime_bindingPrep hHandler
      (ComputableInPolyTime.const _)
      (fun a st => ∀ e ∈ st.1, e.2.length ≤ sys.targetLen a.1.1)
      (fun _ e he => by cases he) ?_ ?_
    · obtain ⟨b, hbPoly, hb⟩ := hGrowth'
      exact ⟨b, hbPoly, fun ⟨a, w⟩ => hb (a, w)⟩
    intro a ⟨isHash, word⟩ ⟨roCache, accepted⟩ hinv ⟨out, ⟨ro', acc'⟩⟩ hsupp
    rcases a with ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩
    rw [saltedBindingHandlerWord_eq_ite] at hsupp
    dsimp only [saltedBindingHandlerWordIte] at hsupp
    dsimp only at hinv
    have hPairGrowth :
        ∀ (r₀ r₁ : _) (a₀ a₁ : _) (Δr Δa : ℕ),
          (encList (encPair encBits encBits) r₁).length ≤
            (encList (encPair encBits encBits) r₀).length + Δr →
          (encList AnonymousToken.Conservation.encWordRequest a₁).length ≤
            (encList AnonymousToken.Conservation.encWordRequest a₀).length + Δa →
          (stateEnc (r₁, a₁)).length ≤ (stateEnc (r₀, a₀)).length + (2 * Δr + Δa) := by
      intro r₀ r₁ a₀ a₁ Δr Δa hr ha
      change (encPair (encList (encPair encBits encBits))
        (encList AnonymousToken.Conservation.encWordRequest) (r₁, a₁)).length ≤
        (encPair (encList (encPair encBits encBits))
          (encList AnonymousToken.Conservation.encWordRequest) (r₀, a₀)).length + (2 * Δr + Δa)
      rw [length_encPair, length_encPair]
      dsimp only
      omega
    have hStepAppend :
        ∀ (req : WordConservationRequest) (ro₁ : List (List Bool × List Bool)) (Δr : ℕ),
          (∀ e ∈ ro₁, e.2.length ≤ sys.targetLen n) →
          (encList (encPair encBits encBits) ro₁).length ≤
            (encList (encPair encBits encBits) roCache).length + Δr →
          2 * Δr + (2 * (AnonymousToken.Conservation.encWordRequest req).length + 1) ≤
            growth ((n, ck), (pk, sk)) word →
          (∀ e ∈ ro₁, e.2.length ≤ sys.targetLen n) ∧
            (stateEnc (ro₁, accepted ++ [req])).length ≤
              (stateEnc (roCache, accepted)).length + growth ((n, ck), (pk, sk)) word := by
      intro req ro₁ Δr hro_inv hro_len hΔ
      have hacc_len := AnonymousToken.length_encList_append_singleton
        AnonymousToken.Conservation.encWordRequest accepted req
      exact ⟨hro_inv, (hPairGrowth roCache ro₁ accepted (accepted ++ [req]) _ _ hro_len
        (le_of_eq hacc_len)).trans (Nat.add_le_add_left hΔ _)⟩
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsupp
      by_cases hIs : reqIsIssue (AnonymousToken.Conservation.wordRequestDecoder.decode word)
      · simp only [hIs, ↓reduceIte] at hsupp
        split_ifs at hsupp with hCond
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨r, hr_supp, ⟨y, ro₁⟩, hy_supp, xOpt, _, _, hro, hacc⟩
          dsimp only at hro hacc
          subst ro' acc'
          have hrlen : r.length = saltLen n := support_sampleList_length hr_supp
          rcases lookupOrSampleWord_support hinv hy_supp with ⟨_, hro_inv, hro_len⟩
          have hqLen :
              (encPair encBits encBits (bindingIssMsg word, r)).length =
                2 * (bindingIssMsg word).length + 1 + saltLen n := by
            rw [length_encPair]; simp [encBits_apply, hrlen]
          refine hStepAppend _ ro₁ _ hro_inv hro_len ?_
          dsimp only [growth, bindingIssMsg, bindingIssWord, wordTagZero] at *
          omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, hro, hacc⟩
          subst ro' acc'
          exact ⟨hinv, Nat.le_add_right _ _⟩
      · simp only [hIs, Bool.false_eq_true, ↓reduceIte] at hsupp
        split_ifs at hsupp with hCond
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
          rcases hsupp with ⟨⟨y₁, ro₁⟩, hy₁_supp, hrest⟩
          dsimp only at hrest
          rcases lookupOrSampleWord_support hinv hy₁_supp with ⟨_, hro₁_inv, hro₁_len⟩
          have hq1Len :
              (encPair encBits encBits (bindingSpdM1 com (((n, ck), (pk, sk)), word),
                spdSigSalt (((n, ck), (pk, sk)), word))).length =
                2 * (bindingSpdM1 com (((n, ck), (pk, sk)), word)).length + 1 +
                  (spdSigSalt (((n, ck), (pk, sk)), word)).length := by
            rw [length_encPair]; simp [encBits_apply]
          split_ifs at hrest with hChk
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨r, hr_supp, ⟨y₂, ro₂⟩, hy₂_supp, xOpt, _, _, hro, hacc⟩
            dsimp only at hro hacc
            subst ro' acc'
            have hrlen : r.length = saltLen n := support_sampleList_length hr_supp
            rcases lookupOrSampleWord_support hro₁_inv hy₂_supp with ⟨_, hro₂_inv, hro₂_len⟩
            have hq2Len :
                (encPair encBits encBits (bindingSpdM2 word, r)).length =
                  2 * (bindingSpdM2 word).length + 1 + saltLen n := by
              rw [length_encPair]; simp [encBits_apply, hrlen]
            have hro_tot :
                (encList (encPair encBits encBits) ro₂).length ≤
                  (encList (encPair encBits encBits) roCache).length +
                    ((2 * (2 * (2 * (bindingSpdM1 com (((n, ck), (pk, sk)), word)).length + 1 +
                        (spdSigSalt (((n, ck), (pk, sk)), word)).length) + 1 +
                        sys.targetLen n) + 1) +
                      (2 * (2 * (2 * (bindingSpdM2 word).length + 1 + saltLen n) + 1 +
                        sys.targetLen n) + 1)) := by
              dsimp only [bindingSpdM1, spdSigSalt,
                bindingSpdM2] at hro₁_len hro₂_len hq1Len hq2Len ⊢
              omega
            refine hStepAppend _ ro₂ _ hro₂_inv hro_tot ?_
            dsimp only [growth, bindingSpdWord]
            omega
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨_, hro, hacc⟩
            subst ro' acc'
            refine ⟨hro₁_inv, ?_⟩
            have hStep := hPairGrowth roCache ro₁ accepted accepted _ 0 hro₁_len (le_refl _)
            refine hStep.trans ?_
            dsimp only [growth, bindingSpdM1, spdSigSalt] at hro₁_len hq1Len hStep ⊢
            omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, hro, hacc⟩
          subst ro' acc'
          exact ⟨hinv, Nat.le_add_right _ _⟩
    · simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨⟨y, ro₁⟩, hy_supp, _, hro, hacc⟩
      dsimp only at hro
      subst ro' acc'
      rcases lookupOrSampleWord_support hinv hy_supp with ⟨_, hro_inv, hro_len⟩
      refine ⟨hro_inv, ?_⟩
      have hStep := hPairGrowth roCache ro₁ accepted accepted _ 0 hro_len (le_refl _)
      refine hStep.trans ?_
      dsimp only [growth] at hro_len hStep ⊢
      omega
  exact isPPTOn_bindingReduction_of_run cacheEnc sys hcom A []
    (saltedBindingHandlerWord sys saltLen com)
    (saltedCommitmentBindingReductionWord sys saltLen com A) hRun (fun _ _ => rfl)

/-! ### Shared cache-splitting and adversary-lifting helpers -/

private def mapWordRequestSig {Sig : Type} (f : List Bool → Sig) :
    WordConservationRequest →
      AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) Sig
  | .issue ir => .issue ir
  | .spend sr => .spend
      { ctx := sr.ctx
        nullifier := sr.nullifier
        debit := sr.debit
        refund := sr.refund
        changeCommitment := sr.changeCommitment
        oldCredit := sr.oldCredit
        oldOpening := sr.oldOpening
        oldRefund := sr.oldRefund
        signature := f sr.signature
        newNullifier := sr.newNullifier
        newCredit := sr.newCredit
        newOpening := sr.newOpening }

private theorem mapWordRequestSig_outputPayload {Sig : Type} (f : List Bool → Sig)
    (r : WordConservationRequest) :
    (mapWordRequestSig f r).outputPayload = r.outputPayload := by
  cases r <;> rfl

private theorem mapWordRequestSig_signedMessage {Sig Target : Type} (f : List Bool → Sig)
    (tag : List Bool → ℕ → Target) (r : WordConservationRequest) :
    (mapWordRequestSig f r).signedMessage tag = r.signedMessage tag := by
  cases r <;> rfl

private theorem hasSpentNullifier_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) (ctx nf : List Bool) :
    AnonymousToken.Conservation.hasSpentNullifier (reqs.map (mapWordRequestSig f)) ctx nf =
      AnonymousToken.Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [AnonymousToken.Conservation.hasSpentNullifier, List.any_map, Function.comp_def]
  congr 1
  funext r
  cases r <;> rfl

private theorem spends_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.spends (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.spends reqs).map (fun s =>
        { ctx := s.ctx
          nullifier := s.nullifier
          debit := s.debit
          refund := s.refund
          changeCommitment := s.changeCommitment
          oldCredit := s.oldCredit
          oldOpening := s.oldOpening
          oldRefund := s.oldRefund
          signature := f s.signature
          newNullifier := s.newNullifier
          newCredit := s.newCredit
          newOpening := s.newOpening }) := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    cases r with
    | issue ir =>
      change AnonymousToken.Conservation.spends (tl.map (mapWordRequestSig f)) =
        (AnonymousToken.Conservation.spends tl).map _
      rw [ih]
    | spend sr =>
      change _ :: AnonymousToken.Conservation.spends (tl.map (mapWordRequestSig f)) =
        _ :: (AnonymousToken.Conservation.spends tl).map _
      rw [ih]

private theorem findSome_spends_map {Sig : Type} (f : List Bool → Sig)
    (cert : List (AnonymousToken.Credit.Note (List Bool) (List Bool)))
    (xs : List (AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool))) :
    List.findSome?
        (fun s : AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
            (List Bool) (List Bool) Sig =>
          if s.inputNote ∈ cert then none
          else some ({ payload := s.inputPayload, signature := s.signature } :
            AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
              (List Bool) Sig))
        (xs.map fun s =>
          ({ ctx := s.ctx
             nullifier := s.nullifier
             debit := s.debit
             refund := s.refund
             changeCommitment := s.changeCommitment
             oldCredit := s.oldCredit
             oldOpening := s.oldOpening
             oldRefund := s.oldRefund
             signature := f s.signature
             newNullifier := s.newNullifier
             newCredit := s.newCredit
             newOpening := s.newOpening } :
            AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
              (List Bool) (List Bool) Sig)) =
      (List.findSome?
        (fun s =>
          if s.inputNote ∈ cert then none
          else some ({ payload := s.inputPayload, signature := s.signature } :
            AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
              (List Bool) (List Bool)))
        xs).map (fun tok => { tok with signature := f tok.signature }) := by
  induction xs with
  | nil => rfl
  | cons s tl ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons]
    dsimp only
    have hsIn :
        ({ ctx := s.ctx
           nullifier := s.nullifier
           debit := s.debit
           refund := s.refund
           changeCommitment := s.changeCommitment
           oldCredit := s.oldCredit
           oldOpening := s.oldOpening
           oldRefund := s.oldRefund
           signature := f s.signature
           newNullifier := s.newNullifier
           newCredit := s.newCredit
           newOpening := s.newOpening } :
          AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool)
            (List Bool) Sig).inputNote = s.inputNote := rfl
    have hsPay :
        ({ ctx := s.ctx
           nullifier := s.nullifier
           debit := s.debit
           refund := s.refund
           changeCommitment := s.changeCommitment
           oldCredit := s.oldCredit
           oldOpening := s.oldOpening
           oldRefund := s.oldRefund
           signature := f s.signature
           newNullifier := s.newNullifier
           newCredit := s.newCredit
           newOpening := s.newOpening } :
          AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool)
            (List Bool) Sig).inputPayload = s.inputPayload := rfl
    rw [hsIn, hsPay]
    by_cases hmem : s.inputNote ∈ cert
    · simp only [hmem, ↓reduceIte]
      exact ih
    · simp only [hmem, ↓reduceIte, Option.map_some]

private theorem findNoteForgery_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.findNoteForgery (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.findNoteForgery reqs).map
        (fun tok => { tok with signature := f tok.signature }) := by
  unfold AnonymousToken.Conservation.findNoteForgery
  have hcert :
      List.map (fun r => r.outputPayload.message) (reqs.map (mapWordRequestSig f)) =
        List.map (fun r => r.outputPayload.message) reqs := by
    simp [List.map_map, Function.comp_def, mapWordRequestSig_outputPayload]
  dsimp only
  rw [hcert, spends_map_mapWordRequestSig]
  exact findSome_spends_map f _ (AnonymousToken.Conservation.spends reqs)

private theorem list_find_mapWordRequestSig {Sig Target : Type} (f : List Bool → Sig)
    (tag : List Bool → ℕ → Target) (tgt : Target) [DecidableEq Target]
    (reqs : List WordConservationRequest) :
    List.find? (fun r => decide (r.signedMessage tag = tgt)) (reqs.map (mapWordRequestSig f)) =
      (List.find? (fun r => decide (r.signedMessage tag = tgt)) reqs).map
        (mapWordRequestSig f) := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.find?_cons, mapWordRequestSig_signedMessage]
    by_cases hdec : decide (r.signedMessage tag = tgt) = true
    · simp [hdec]
    · simp [hdec, ih]

private theorem romFindBindingCollision_map_mapWordRequestSig {Sig : Type}
    (f : List Bool → Sig) (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (reqs : List WordConservationRequest) :
    romFindBindingCollision com (reqs.map (mapWordRequestSig f)) =
      romFindBindingCollision com reqs := by
  unfold romFindBindingCollision
  rw [findNoteForgery_map_mapWordRequestSig]
  cases h : AnonymousToken.Conservation.findNoteForgery reqs with
  | none => rfl
  | some tok =>
    simp only [Option.map_some, Option.bind_some]
    rw [list_find_mapWordRequestSig f Prod.mk
      (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening) reqs]
    cases List.find? _ reqs with
    | none => rfl
    | some r => simp [mapWordRequestSig_outputPayload]

private theorem eval_sampleList_map_ofList (n : ℕ) :
    (ProbComp.eval (BitString.sampleList n)).map (BitString.ofList n) =
      Probability.PMF.uniformOfFintype (BitString n) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  convert PMF.map_id _
  funext b
  exact BitString.ofList_ofFn b

private theorem lookupOrSampleWord_map_ofList {Q : Type} [DecidableEq Q]
    (tLen : ℕ) (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (roCache : List (List Bool × List Bool)) (w : List Bool) :
    match parse w with
    | some q =>
      (ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
        (fun yr => (BitString.ofList tLen yr.1,
          (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) q
        (filterGoodWordCache parse tLen roCache))).map
        (fun yg => (yg.1, (yg.2, filterBadWordCache parse tLen roCache)))
    | none =>
      (ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
        (fun yr => (BitString.ofList tLen yr.1,
          (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))) =
      (match (filterBadWordCache parse tLen roCache).lookup w with
       | some y => PMF.pure (y, (filterGoodWordCache parse tLen roCache,
           filterBadWordCache parse tLen roCache))
       | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
           (y, (filterGoodWordCache parse tLen roCache,
             (w, y) :: filterBadWordCache parse tLen roCache))) := by
  cases hp : parse w with
  | some q =>
    dsimp only
    rw [lookupOrSampleWord, lookupOrSampleTarget,
      lookup_filterGoodWordCache parse embed hiff tLen]
    rw [← (hiff w q).mp hp]
    cases hlu : List.lookup w roCache with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      dsimp only
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.map_bind, PMF.pure_map]
      simp only [filterGoodWordCache, filterBadWordCache, filterGoodCache, filterBadCache,
        List.filterMap_cons, hp, Option.map_some, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      rw [← eval_sampleList_map_ofList tLen, PMF.bind_map]
      rfl
  | none =>
    dsimp only
    rw [lookupOrSampleWord, lookup_filterBadWordCache parse tLen roCache hp]
    cases hlu : List.lookup w roCache with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      dsimp only
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        filterGoodWordCache, filterBadWordCache, filterGoodCache, filterBadCache,
        List.filterMap_cons, hp, Option.map_none, Option.isNone_none, ↓reduceIte]
      rw [← eval_sampleList_map_ofList tLen, PMF.map_comp]
      rfl

private noncomputable def wordAdversaryToTyped {Sig Q : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      Sig Q (BitString tLen) :=
  fun pk => do
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (fun (q : Bool × List Bool)
            (badCache : List (List Bool × BitString tLen)) =>
          match q with
          | (true, w) =>
            match parse w with
            | some mr => do
              let y ← ProbOracleComp.query
                (spec := (fun _ : AnonymousToken.Conservation.Request (List Bool) (List Bool)
                    (List Bool) (List Bool) Sig => Option Sig) ⊕ₒ
                  fun _ : Q => BitString tLen)
                (Sum.inr mr)
              pure (encBitString tLen y, badCache)
            | none =>
              match badCache.lookup w with
              | some y => pure (encBitString tLen y, badCache)
              | none => do
                let y ← ProbOracleComp.sample (ProbComp.uniform (BitString tLen))
                pure (encBitString tLen y, (w, y) :: badCache)
          | (false, w) => do
            let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
            let sig? ← ProbOracleComp.query (Sum.inl (mapWordRequestSig wordToSig req))
            pure (encOption encBits (sig?.map sigToWord), badCache)))
      (A n (AnonymousToken.encWordPair (pk, ck)))).run []
    pure res.1

private noncomputable def detTypedAdversary (sys : WordTrapdoorPreimageSystem) (bound : ℕ)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Option (BoundedWord bound)) (List Bool × ℕ) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) parseWordTag?
    (fun xOpt => encOption encBits (xOpt.map Subtype.val))
    (fun sigWord => clipPreimageWord bound (decodePreimageWord sigWord)) A n ck

private noncomputable def saltedTypedAdversary (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (bound : ℕ) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (saltLen n) × Option (BoundedWord bound))
      ((List Bool × ℕ) × BitString (saltLen n)) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) (parseSaltedTagQuery? (saltLen n))
    (fun sx => encPair encBits (encOption encBits)
      (encBitString (saltLen n) sx.1, sx.2.map Subtype.val))
    (fun sigWord =>
      let d := decodeSaltedSig (saltLen n) sigWord
      (d.1, clipPreimageWord bound d.2))
    A n ck

private theorem runWith_interpret_word {Query : Type} {spec : Query → Type}
    {State₁ State₂ α : Type}
    (inner : Bool × List Bool → StateT State₁ (ProbOracleComp spec) (List Bool))
    (outer : (q : Query) → State₂ → PMF (spec q × State₂))
    (prog : WordOracleComp Bool α) (s₁ : State₁) (s₂ : State₂) :
    ProbOracleComp.runWith outer
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          inner) prog).run s₁) s₂ =
    (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (st : State₁ × State₂) =>
        (ProbOracleComp.runWith outer (inner q st.1) st.2).map
          fun p => (p.1.1, (p.1.2, p.2)))
      prog (s₁, s₂)).map (fun p => ((p.1, p.2.1), p.2.2)) := by
  induction prog using PFunctor.FreeM.induction generalizing s₁ s₂ with
  | pure a =>
    simp [ProbOracleComp.runWith]
  | lift_bind q cont ih =>
    change ProbOracleComp.runWith outer
        (StateT.run (OracleComp.interpret (m := StateT State₁ (ProbOracleComp spec))
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            inner)
          (OracleComp.query q >>= cont)) s₁) s₂ =
      (ProbOracleComp.runWith _ (OracleComp.query q >>= cont) (s₁, s₂)).map _
    cases q with
    | inl m =>
      have hlhs :
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) inner
            (Sum.inl m)).run s₁ =
            OracleComp.query (Sum.inl m) >>= fun a => pure (a, s₁) := by
        rw [OracleComp.sumHandler_inl, ProbOracleComp.sample, ProbComp.unifFin,
          OracleComp.substitute_query]
        rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, hlhs,
        ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ih a s₁ s₂)
    | inr wq =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        PMF.bind_map, PMF.map_bind, Function.comp_def]
      congr 1
      funext p
      exact ih p.1.1 p.1.2 p.2

private theorem eval_runWith_wordAdversaryToTyped {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig) (A : WordROMExtractedAdversary) (n : ℕ) (ck pk : List Bool)
    (outer :
      ((q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          Sig ⊕ Q) →
        State → PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State)))
    (s₀ : State) :
    ProbOracleComp.runWith outer
      (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) s₀ =
    (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (st : List (List Bool × BitString tLen) × State) =>
        match q with
        | (true, w) =>
          match parse w with
          | some mr =>
            (outer (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
          | none =>
            match st.1.lookup w with
            | some y => PMF.pure (encBitString tLen y, st)
            | none =>
              (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
                (encBitString tLen y, ((w, y) :: st.1, st.2))
        | (false, w) =>
          let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
          (outer (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
            (encOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
      (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀)).map
      (fun rst => (rst.1, rst.2.2)) := by
  dsimp only [wordAdversaryToTyped]
  rw [ProbOracleComp.runWith, OracleComp.runWith_bind]
  have hrun := runWith_interpret_word
    (fun (q : Bool × List Bool) (badCache : List (List Bool × BitString tLen)) =>
      match q with
      | (true, w) =>
        match parse w with
        | some mr => do
          let y ← ProbOracleComp.query (Sum.inr mr)
          pure (encBitString tLen y, badCache)
        | none =>
          match badCache.lookup w with
          | some y => pure (encBitString tLen y, badCache)
          | none => do
            let y ← ProbOracleComp.sample (ProbComp.uniform (BitString tLen))
            pure (encBitString tLen y, (w, y) :: badCache)
      | (false, w) => do
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        let sig? ← ProbOracleComp.query (Sum.inl (mapWordRequestSig wordToSig req))
        pure (encOption encBits (sig?.map sigToWord), badCache))
    outer (A n (AnonymousToken.encWordPair (pk, ck))) [] s₀
  rw [ProbOracleComp.runWith] at hrun
  rw [hrun, PMF.bind_map]
  simp only [Function.comp_def, OracleComp.runWith_pure]
  refine congrArg
    (PMF.map (fun rst : List Bool × (List (List Bool × BitString tLen) × State) =>
      (rst.1, rst.2.2)))
    (congrArg (fun h => ProbOracleComp.runWith h
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀))
      (funext fun q => funext fun st => ?_))
  rcases q with ⟨isHash, w⟩
  cases isHash
  · dsimp only [ProbOracleComp.runWith]
    simp only [ProbOracleComp.query, OracleComp.runWith_bind, OracleComp.runWith_query,
      OracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · dsimp only
    cases hp : parse w with
    | some mr =>
      dsimp only [ProbOracleComp.runWith]
      simp only [ProbOracleComp.query, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | none =>
      dsimp only
      cases hlu : st.1.lookup w with
      | some y =>
        dsimp only [ProbOracleComp.runWith]
        simp only [OracleComp.runWith_pure, PMF.pure_map]
      | none =>
        dsimp only [ProbOracleComp.runWith]
        rw [OracleComp.runWith_bind, ProbOracleComp.sample_eq_liftLeft,
          OracleComp.runWith_sumHandler_liftLeft, OracleComp.runWith_memoryless,
          ← ProbComp.eval_eq_evalWith, ProbComp.eval_uniform]
        simp only [OracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, Function.comp_def,
          PMF.pure_map]
        rfl

private theorem exists_wordAdv_spendSig_bound (sys : WordTrapdoorPreimageSystem)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) (n : ℕ) (ck : List Bool) :
    ∃ bound : ℕ, sysInvBound sys n ≤ bound ∧
      ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
        (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
          (reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
            bound := by
  obtain ⟨cA, dA, hqA⟩ := IsOraclePPTOn.query_bounds hA
  obtain ⟨keyC, keyD, hkey⟩ := invTable_len_of_keyGen (sys := sys)
  have hSig :
      ComputableInPolyTime
        (fun w =>
          (reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)).signature)
        encBits encBits :=
    AnonymousToken.Conservation.encSpendRequest_signature_polyTime
      (computableInPolyTime_reqToSpendDefault.comp
        AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime)
  obtain ⟨sigBoundFn, hSigPoly, hSigLe⟩ := hSig.polyBounded_length
  obtain ⟨cs, ds, hSigLen⟩ := polynomiallyBounded_iff_le.mp hSigPoly
  let qBound : ℕ :=
    cA * (2 * n + 1 + (2 * (keyC * (n + 1) ^ keyD) + 1 + ck.length) + 1) ^ dA
  refine ⟨max (sysInvBound sys n) (cs * (qBound + 1) ^ ds), le_max_left _ _, fun pk sk hkeys => ?_⟩
  refine ProbOracleComp.QueriesSatisfy.mono (hqA (n, AnonymousToken.encWordPair (pk, ck))).2 ?_
  intro q hq
  have hpk : pk.length ≤ keyC * (n + 1) ^ keyD := hkey n (pk, sk) hkeys
  have hinLen :
      (encPair encUnary encBits (n, AnonymousToken.encWordPair (pk, ck))).length ≤
        2 * n + 1 + (2 * (keyC * (n + 1) ^ keyD) + 1 + ck.length) := by
    simp only [length_encPair, encUnary_apply, List.length_replicate,
      AnonymousToken.encWordPair, encBits_apply]
    omega
  have hqLen : q.2.length ≤ qBound :=
    hq.trans (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right hinLen 1) dA))
  have hs := (hSigLe q.2).trans (hSigLen _)
  simp only [encBits_apply] at hs
  have hsBound :
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
        cs * (qBound + 1) ^ ds :=
    hs.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hqLen 1) ds))
  exact hsBound.trans (le_max_right _ _)

private theorem runWith_map_of_queriesSatisfy {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type}
    (h₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (h₂ : (q : Query) → S₂ → PMF (spec q × S₂))
    (Inv : S₁ → Prop) (f : S₁ → S₂) (QPred : Query → Prop)
    (hstep : ∀ q s₁, QPred q → Inv s₁ →
      (h₁ q s₁).map (fun p => (p.1, f p.2)) = h₂ q (f s₁) ∧
      ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → Inv s₁')
    {prog : ProbOracleComp spec α}
    (hQ : prog.QueriesSatisfy QPred)
    {s₁ : S₁} (hs₁ : Inv s₁) :
    (ProbOracleComp.runWith h₁ prog s₁).map (fun p => (p.1, f p.2)) =
      ProbOracleComp.runWith h₂ prog (f s₁) := by
  induction prog using OracleComp.induction generalizing s₁ with
  | pure a =>
    simp [ProbOracleComp.runWith, PMF.pure_map]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hQ' :
          OracleComp.QueriesSatisfy (spec := probOracleSpec spec)
            (Sum.elim (fun _ => True) QPred)
            (PFunctor.FreeM.liftBind (Sum.inl m) cont) := hQ
      rw [OracleComp.QueriesSatisfy.liftBind_iff] at hQ'
      have hcont := hQ'.2
      change (ProbOracleComp.runWith h₁
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) s₁).map
          (fun p => (p.1, f p.2)) =
        ProbOracleComp.runWith h₂
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) (f s₁)
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inl]
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inl]
      simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ?_)
      exact ih a (hcont a) hs₁
    | inr wq =>
      have hQ' :
          OracleComp.QueriesSatisfy (spec := probOracleSpec spec)
            (Sum.elim (fun _ => True) QPred)
            (PFunctor.FreeM.liftBind (Sum.inr wq) cont) := hQ
      rw [OracleComp.QueriesSatisfy.liftBind_iff] at hQ'
      rcases hQ' with ⟨hQwq, hcont⟩
      obtain ⟨hmap, hinv⟩ := hstep wq s₁ hQwq hs₁
      change (ProbOracleComp.runWith h₁
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr wq)) cont) s₁).map
          (fun p => (p.1, f p.2)) =
        ProbOracleComp.runWith h₂
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr wq)) cont) (f s₁)
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inr, PMF.map_bind]
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inr, ← hmap, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      exact ih x.1 (hcont x.1) (hinv x.1 x.2 hx)

private def filterGoodBitCache {Q : Type} {tLen : ℕ} (parse : List Bool → Option Q)
    (cache : List (List Bool × BitString tLen)) : List (Q × BitString tLen) :=
  filterGoodCache parse id cache

private def filterBadBitCache {Q : Type} {tLen : ℕ} (parse : List Bool → Option Q)
    (cache : List (List Bool × BitString tLen)) : List (List Bool × BitString tLen) :=
  filterBadCache parse id cache

private theorem lookup_filterGoodBitCache {Q : Type} [DecidableEq Q] {tLen : ℕ}
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (cache : List (List Bool × BitString tLen)) (q : Q) :
    (filterGoodBitCache parse cache).lookup q = cache.lookup (encodeQ q) := by
  simpa [filterGoodBitCache] using lookup_filterGoodCache parse encodeQ hparse id cache q

private theorem lookup_filterBadBitCache {Q : Type} {tLen : ℕ}
    (parse : List Bool → Option Q) (cache : List (List Bool × BitString tLen))
    {w : List Bool} (hw : parse w = none) :
    (filterBadBitCache parse cache).lookup w = cache.lookup w := by
  simpa [filterBadBitCache] using lookup_filterBadCache parse id cache hw

private theorem lookupOrSampleTarget_map_split {Q : Type} [DecidableEq Q] (tLen : ℕ)
    (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (roCache : List (List Bool × BitString tLen)) (w : List Bool) :
    match parse w with
    | some q =>
      (ProbComp.eval (lookupOrSampleTarget w roCache)).map
        (fun yr => (yr.1, (filterGoodBitCache parse yr.2, filterBadBitCache parse yr.2))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) q
        (filterGoodBitCache parse roCache))).map
        (fun yg => (yg.1, (yg.2, filterBadBitCache parse roCache)))
    | none =>
      (ProbComp.eval (lookupOrSampleTarget w roCache)).map
        (fun yr => (yr.1, (filterGoodBitCache parse yr.2, filterBadBitCache parse yr.2))) =
      (match (filterBadBitCache parse roCache).lookup w with
       | some y => PMF.pure (y, (filterGoodBitCache parse roCache,
           filterBadBitCache parse roCache))
       | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
           (y, (filterGoodBitCache parse roCache,
             (w, y) :: filterBadBitCache parse roCache))) := by
  have hluEq :
      @List.lookup _ _ (@instBEqOfDecidableEq _ inferInstance) w roCache = roCache.lookup w :=
    List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
      List.instBEq w roCache
  cases hp : parse w with
  | some q =>
    dsimp only
    rw [lookupOrSampleTarget, lookupOrSampleTarget, hluEq,
      lookup_filterGoodBitCache parse embed hiff]
    rw [← (hiff w q).mp hp]
    cases hlu : roCache.lookup w with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, filterGoodBitCache, filterBadBitCache,
        filterGoodCache, filterBadCache, List.filterMap_cons, hp, Option.map_some,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte, id_eq]
  | none =>
    dsimp only
    rw [lookupOrSampleTarget, hluEq, lookup_filterBadBitCache parse roCache hp]
    cases hlu : roCache.lookup w with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, filterGoodBitCache, filterBadBitCache,
        filterGoodCache, filterBadCache, List.filterMap_cons, hp, Option.map_none,
        Option.isNone_none, ↓reduceIte]
      rfl

private def WordRoCacheInv (tLen : ℕ) (roCache : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ roCache, e.2.length = tLen

private theorem lookupOrSampleWord_support_eq {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} (hinv : WordRoCacheInv tLen cache)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length = tLen ∧ WordRoCacheInv tLen cache' := by
  dsimp only [lookupOrSampleWord] at hsupp
  rcases cacheLookupOrSample_support (BitString.sampleList tLen) cache q [] hsupp with
    ⟨hlu, rfl⟩ | ⟨-, hy₀, rfl⟩
  · exact ⟨hinv _ (list_mem_of_lookup_eq_some hlu), hinv⟩
  · have hlen : y.length = tLen := support_sampleList_length hy₀
    exact ⟨hlen, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hlen) (hinv e)⟩

private def WordInvCacheInv (tLen bound : ℕ)
    (invCache : List (List Bool × Option (List Bool))) : Prop :=
  ∀ e ∈ invCache, e.1.length = tLen ∧ ∀ x, e.2 = some x → x.length ≤ bound

private theorem lookup_map_bitStringInvCache (tLen bound : ℕ)
    (invCache : List (List Bool × Option (List Bool))) {yWord : List Bool}
    (hy : yWord.length = tLen) (hInv : WordInvCacheInv tLen bound invCache) :
    (invCache.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)).lookup
        (BitString.ofList tLen yWord) =
      (invCache.lookup yWord).map (clipPreimageWord bound) := by
  induction invCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hkLen : k.length = tLen := (hInv (k, v) List.mem_cons_self).1
    have htl : WordInvCacheInv tLen bound tl :=
      fun e he => hInv e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.lookup_cons]
    by_cases heq : k = yWord
    · subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · have h1 : (yWord == k) = false := beq_false_of_ne (Ne.symm heq)
      have h2 : (BitString.ofList tLen yWord == BitString.ofList tLen k) = false := by
        rw [beq_eq_false_iff_ne]
        intro hof
        have hfn := congrArg List.ofFn hof
        rw [BitString.ofFn_ofList hy, BitString.ofFn_ofList hkLen] at hfn
        exact heq hfn.symm
      rw [h1, h2]
      exact ih htl

private theorem eval_runWith_toTyped {Digest State : Type}
    (digestEncoding : Digest ↪ List Bool) (A : WordROMExtractedAdversary) (n : ℕ)
    (ck pk : List Bool)
    (outer :
      (q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool) (List Bool) ⊕ List Bool) →
        State → PMF (((fun _ => Option (List Bool)) ⊕ₒ fun _ => Digest) q × State))
    (s₀ : State) :
    ProbOracleComp.runWith outer (A.toTyped digestEncoding n ck pk) s₀ =
      ProbOracleComp.runWith
        (fun q st =>
          match q with
          | (true, w) => (outer (Sum.inr w) st).map fun yd => (digestEncoding yd.1, yd.2)
          | (false, w) =>
            (outer (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st).map
              fun rs => (encOption encBits rs.1, rs.2))
        (A n (AnonymousToken.encWordPair (pk, ck))) s₀ := by
  dsimp only [WordROMExtractedAdversary.toTyped]
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨isHash, w⟩ st
  cases isHash <;> rfl

end Cslib.Crypto.UOV.HashAndSign
