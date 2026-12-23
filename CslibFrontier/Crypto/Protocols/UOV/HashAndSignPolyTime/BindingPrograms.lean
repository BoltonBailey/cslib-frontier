/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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

attribute [local fun_prop]
  AnonymousToken.Conservation.computableInPolyTime_findNoteForgery
  AnonymousToken.Conservation.computableInPolyTime_requestOutputPayload
  computableInPolyTime_wordCheck_comp
  computableInPolyTime_wordIssueReq
  computableInPolyTime_wordSpendReq
  computableInPolyTime_wordTag_app
  computableInPolyTime_hasSpentNullifier_app

private theorem computableInPolyTime_decide_eq_nat {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  ComputableInPolyTime.decide_eq' hf hg

attribute [local aesop safe apply (rule_sets := [PolyTime])] ComputableInPolyTime.bool_and'
attribute [local aesop unsafe 90% apply (rule_sets := [PolyTime])]
  computableInPolyTime_decide_eq_nat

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
  dsimp only [detVerifyCheck, encVerifyCheckInput, encVerifyQueryInput,
    AnonymousToken.encParamInput]
  fun_prop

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
  dsimp only [saltedVerifyCheck, encVerifyCheckInput, encVerifyQueryInput,
    AnonymousToken.encParamInput]
  fun_prop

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
  nontrivial_msg := ⟨([], [], 0), ([], [], 1), by decide⟩

/-- Checked parser for `AnonymousToken.Conservation.wordTag` words (`encProd encBits encNat`). -/
@[expose] def parseWordTag? (w : List Bool) : Option (List Bool × ℕ) :=
  if isValidWordPair w &&
      decide (encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w) then
    some (undelimit w, Decoder.nat.decode (dropDelimited w))
  else none

@[fun_prop]
theorem computableInPolyTime_parseWordTag? :
    ComputableInPolyTime parseWordTag? encBits (encSilentOption (encProd encBits encNat)) := by
  unfold parseWordTag?
  have hdec : ComputableInPolyTime Decoder.nat.decode encBits encNat :=
    Decoder.computableInPolyTime Decoder.nat
  have henc : ComputableInPolyTime encNat encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  fun_prop

@[scoped grind =]
theorem parseWordTag?_wordTag (c : List Bool) (x : ℕ) :
    parseWordTag? (AnonymousToken.Conservation.wordTag c x) = some (c, x) := by
  change parseWordTag? (encProd encBits encBits (c, encNat x)) = some (c, x)
  rw [parseWordTag?, isValidWordPair_encProd]
  simp only [Bool.true_and, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, Decoder.nat.decode_enc, decide_true, ↓reduceIte]

theorem parseWordTag?_eq_some_iff (w c : List Bool) (x : ℕ) :
    parseWordTag? w = some (c, x) ↔ w = AnonymousToken.Conservation.wordTag c x := by
  refine ⟨fun h => ?_, fun h => h ▸ parseWordTag?_wordTag c x⟩
  dsimp only [parseWordTag?] at h
  split_ifs at h with hv
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  simp only [isValidWordPair, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases h with ⟨rfl, rfl⟩
  exact hv.1.symm.trans (congrArg (fun b => encProd encBits encBits (undelimit w, b)) hv.2.symm)

/-- Checked parser for salted tag random-oracle queries `((c, t), r)` encoded as
`encProd encBits encBits (wordTag c t, encBitString sLen r)`. -/
@[expose] def parseSaltedTagQuery? (sLen : ℕ) (w : List Bool) :
    Option ((List Bool × ℕ) × BitString sLen) :=
  match parseSaltedQuery? sLen w with
  | none => none
  | some (m, r) => (parseWordTag? m).map fun tag => (tag, r)

theorem parseSaltedTagQuery?_eq_some_iff (sLen : ℕ) (w c : List Bool) (t : ℕ)
    (r : BitString sLen) :
    parseSaltedTagQuery? sLen w = some ((c, t), r) ↔
      w = encProd encBits encBits
        (AnonymousToken.Conservation.wordTag c t, encBitString sLen r) := by
  refine ⟨fun h => ?_, fun h => by
    subst h
    simp only [parseSaltedTagQuery?, parseSaltedQuery?_encProd, parseWordTag?_wordTag,
      Option.map_some]⟩
  dsimp only [parseSaltedTagQuery?] at h
  cases hq : parseSaltedQuery? sLen w with
  | none => simp [hq] at h
  | some mr =>
    rcases mr with ⟨m, r'⟩
    simp only [hq, Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨tag, htag, rfl, rfl⟩
    rw [(parseWordTag?_eq_some_iff _ _ _).mp htag] at hq
    exact (parseSaltedQuery?_eq_some_iff sLen w _ r').mp hq

/-- Filter a word-level random-oracle cache to well-formed queries parsed by `parse`, projecting
stored digest words to `BitString tLen`. -/
@[expose] def filterGoodWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (Q × BitString tLen) :=
  filterGoodCache parse (BitString.ofList tLen) cache

/-- Filter a word-level random-oracle cache to malformed queries rejected by `parse`, projecting
stored digest words to `BitString tLen`. -/
@[expose] def filterBadWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (List Bool × BitString tLen) :=
  filterBadCache parse (BitString.ofList tLen) cache

/-- Word-level lazy random oracle step returning `tLen`-bit digests from `BitString.sampleList`. -/
@[expose] noncomputable def lookupOrSampleWord (tLen : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  memoize (fun _ => BitString.sampleList tLen) q cache

private theorem isPPTOn_lookupOrSampleWord :
    IsPPTOn
      (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun x => lookupOrSampleWord x.1 x.2.1 x.2.2) := by
  unfold lookupOrSampleWord
  let eRest := encProd encBits (encMemoCache encBits encBits)
  have hparams := ComputableInPolyTime.snd encUnary eRest
  exact IsPPTOn.memoize
    (compute := fun (x : ℕ × List Bool × List (List Bool × List Bool)) _ =>
      BitString.sampleList x.1)
    (Probability.isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst encUnary eRest))
    hparams.fst' hparams.snd'

/-- Lazy memoized `sys.invert` step for deterministic word-level commitment binding. -/
@[expose] noncomputable def lazyInvertWord (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sk y : List Bool) (invCache : List (List Bool × Option (List Bool))) :
    ProbComp (Option (List Bool) × List (List Bool × Option (List Bool))) :=
  memoize (sys.invert n sk) y invCache

private theorem isPPTOn_lazyInvertWord (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn
      (encProd (encProd encUnary (encProd encBits encBits))
        (encList (encProd encBits (encSilentOption encBits))))
      (encProd (encSilentOption encBits) (encList (encProd encBits (encSilentOption encBits))))
      (fun x => lazyInvertWord sys x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  unfold lazyInvertWord
  let eCache := encMemoCache encBits (encSilentOption encBits)
  have hinput := ComputableInPolyTime.fst encTrapdoorInput eCache
  exact IsPPTOn.memoize
    (compute := fun (x : (ℕ × List Bool × List Bool) × List (List Bool × Option (List Bool))) y =>
      sys.invert x.1.1 x.1.2.1 y)
    (sys.invert_ppt.preprocess hinput) hinput.snd'.snd'
    (ComputableInPolyTime.snd encTrapdoorInput eCache)

@[local fun_prop]
private theorem computableInPolyTime_requestSignedMessage :
    ComputableInPolyTime
      (fun r : WordConservationRequest => r.signedMessage Prod.mk)
      AnonymousToken.Conservation.encWordRequest (encProd encBits encNat) :=
  AnonymousToken.Conservation.computableInPolyTime_requestElim
    (fun _ i => (i.commitment, 0)) (fun _ s => (s.changeCommitment, s.refund))
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop) fun r => by cases r <;> rfl

private theorem computableInPolyTime_romFindBindingCollision
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List WordConservationRequest =>
        romFindBindingCollision (com x.1.1 x.1.2) x.2)
      (encProd AnonymousToken.encParamInput (encList AnonymousToken.Conservation.encWordRequest))
      AnonymousToken.Conservation.encWordBindingCollision := by
  have hcom' := computableInPolyTime_com_prod hcom
  dsimp only [romFindBindingCollision, AnonymousToken.Conservation.noteBindingCollisionOrTrivial,
    AnonymousToken.Conservation.noteBindingCollision, AnonymousToken.Credit.target,
    AnonymousToken.encParamInput, AnonymousToken.Conservation.encWordComMessage]
  option_match_to_elim
  polytime

/-- Caller context `((n, ck), (pk, sk))` threaded through commitment-binding word handlers. -/
abbrev BindingCaller := (ℕ × List Bool) × (List Bool × List Bool)

private abbrev bindingCallerEnc : BindingCaller ↪ List Bool :=
  encProd AnonymousToken.encParamInput (encProd encBits encBits)

/-- Parameterized word-level stateful handler shared by `detBindingHandlerWord` and
`saltedBindingHandlerWord`. -/
@[expose] noncomputable def bindingHandlerWordOf {Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (caller : BindingCaller) (q : Bool × List Bool)
    (st : Cache × List WordConservationRequest) :
    ProbComp (List Bool × (Cache × List WordConservationRequest)) :=
  let ((n, ck), (pk, _)) := caller
  let (cache, accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word (getRo cache)
    return (y, (setRo cache roCache', accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
        signWord caller cache accepted (.issue ir)
      else
        return (encSilentOption encBits none, (cache, accepted))
    | .spend sr =>
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let m₁ := AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
          sr.inputNote sr.oldOpening
        let (y₁, roCache₁) ← lookupOrSampleWord (sys.targetLen n)
          (verifyQuery n pk m₁ sr.signature) (getRo cache)
        if verifyCheck n pk m₁ sr.signature y₁ then
          signWord caller (setRo cache roCache₁) accepted (.spend sr)
        else
          return (encSilentOption encBits none, (setRo cache roCache₁, accepted))
      else
        return (encSilentOption encBits none, (cache, accepted))

/-- Process an accepted request by signing its target and appending it to the transcript. -/
@[expose] noncomputable def detBindingSignWord (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sk : List Bool) (roCache : List (List Bool × List Bool))
    (invCache : List (List Bool × Option (List Bool))) (accepted : List WordConservationRequest)
    (req : WordConservationRequest) : ProbComp (List Bool ×
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest)) := do
  let target := req.signedMessage Prod.mk
  let (y, roCache') ← lookupOrSampleWord (sys.targetLen n)
    (AnonymousToken.Conservation.wordTag target.1 target.2) roCache
  let (x, invCache') ← lazyInvertWord sys n sk y invCache
  return (encSilentOption encBits (some (encSilentOption encBits x)),
    ((roCache', invCache'), accepted ++ [req]))

/-- Word-level stateful handler for `detCommitmentBindingReductionWord`. -/
@[expose] noncomputable def detBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool)) :
    (q : Bool × List Bool) →
    (st : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest) →
    ProbComp (List Bool ×
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest)) :=
  bindingHandlerWordOf sys com Prod.fst (fun c ro => (ro, c.2)) detVerifyQuery (detVerifyCheck sys)
    (fun ((n, _), (_, sk)) (roCache, invCache) acc req =>
      detBindingSignWord sys n sk roCache invCache acc req)
    caller

/-- Map the signature field of a `WordConservationRequest` along `f : List Bool → Sig`. -/
@[expose] def mapWordRequestSig {Sig : Type} (f : List Bool → Sig) :
    WordConservationRequest →
      AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) Sig
  | .issue ir => .issue ir
  | .spend sr => .spend
      { ctx := sr.ctx, nullifier := sr.nullifier, debit := sr.debit, refund := sr.refund,
        changeCommitment := sr.changeCommitment, oldCredit := sr.oldCredit,
        oldOpening := sr.oldOpening, oldRefund := sr.oldRefund, signature := f sr.signature,
        newNullifier := sr.newNullifier, newCredit := sr.newCredit, newOpening := sr.newOpening }

/-- Lift a `WordROMExtractedAdversary` to a typed `ROMExtractedAdversary` over query domain `Q` and
signature type `Sig`, answering malformed RO queries locally via a lazy cache. -/
@[expose] noncomputable def wordAdversaryToTyped {Sig Q : Type} (tLen : ℕ)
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
            pure (encSilentOption encBits (sig?.map sigToWord), badCache)))
      (A n (AnonymousToken.encWordPair (pk, ck)))).run []
    pure res.1

/-- Unbounded typed adversary view of `A` for deterministic UOV conservation (`sys.toTyped n`). -/
@[expose] noncomputable def detWordAdversary (sys : WordTrapdoorPreimageSystem)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Option (List Bool)) (List Bool × ℕ) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) parseWordTag?
    (encSilentOption encBits) decodePreimageWord A n ck

/-- Unbounded typed adversary view of `A` for salted UOV conservation (`sys.toTyped n`). -/
@[expose] noncomputable def saltedWordAdversary (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (saltLen n) × Option (List Bool))
      ((List Bool × ℕ) × BitString (saltLen n)) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) (parseSaltedTagQuery? (saltLen n))
    (fun sx => encProd encBits (encSilentOption encBits) (encBitString (saltLen n) sx.1, sx.2))
    (decodeSaltedSig (saltLen n)) A n ck

/-- Word-level PPT commitment-binding reduction wrapping
`HashAndSign.detCommitmentBindingReduction`. -/
@[expose] noncomputable def detCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) :=
  detCommitmentBindingReduction (com n ck) (sys.toTyped n) (detWordAdversary sys A n ck) ()


private theorem lookupOrSampleWord_support {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)}
    (hinv : ∀ e ∈ cache, e.2.length ≤ tLen)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length ≤ tLen ∧ (∀ e ∈ cache', e.2.length ≤ tLen) ∧
      (encList (encProd encBits encBits) cache').length ≤
        (encList (encProd encBits encBits) cache).length +
          (2 * (2 * q.length + 1 + tLen) + 1) := by
  rw [lookupOrSampleWord, ProbComp.eval_memoize] at hsupp
  have hvalues : ∀ value ∈ (ProbComp.eval (BitString.sampleList tLen)).support,
      (encBits value).length ≤ tLen :=
    fun _ hv => (BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hv)).le
  obtain ⟨hy, hinv', hsize⟩ :=
    memoize_call_size_le encBits encBits _ q cache tLen hinv hvalues (y, cache') hsupp
  refine ⟨hy, hinv', ?_⟩
  simp only [encMemoCache, encBits_apply] at hsize
  omega

private theorem lazyInvertWord_support {sys : WordTrapdoorPreimageSystem} {n invB : ℕ}
    {sk y : List Bool} {invCache : List (List Bool × Option (List Bool))}
    (hInvMax : ∀ xOpt ∈ (sys.invert n sk y).eval.support,
      (encSilentOption encBits xOpt).length ≤ invB)
    {xOpt : Option (List Bool)} {invCache' : List (List Bool × Option (List Bool))}
    (hsupp : (xOpt, invCache') ∈ (lazyInvertWord sys n sk y invCache).eval.support) :
    (encList (encProd encBits (encSilentOption encBits)) invCache').length ≤
      (encList (encProd encBits (encSilentOption encBits)) invCache).length +
        (2 * (2 * y.length + 1 + invB) + 1) := by
  rw [lazyInvertWord, ProbComp.eval_memoize] at hsupp
  have hsize := memoize_cache_growth_le encBits (encSilentOption encBits) _ y invCache invB
    hInvMax (xOpt, invCache') hsupp
  simp only [encMemoCache, encBits_apply] at hsize
  omega

private theorem isPPTOn_requestCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {req : Caller → WordConservationRequest}
    (hreq : ComputableInPolyTime req encIn AnonymousToken.Conservation.encWordRequest)
    {onIssue : Caller → WordIssueReq → ProbComp β}
    {onSpend : Caller → WordSpendReq → ProbComp β}
    (hIssue : IsPPTOn (encProd encIn AnonymousToken.Conservation.encIssueRequest)
      encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsPPTOn (encProd encIn AnonymousToken.Conservation.encSpendRequest)
      encOut (fun p => onSpend p.1 p.2)) :
    IsPPTOn encIn encOut fun a => match req a with
      | .issue ir => onIssue a ir
      | .spend sr => onSpend a sr := by
  have hsum : ComputableInPolyTime (fun a => AnonymousToken.Conservation.requestEquiv (req a))
      encIn AnonymousToken.Conservation.encRequestSum :=
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv)
      (encOut := AnonymousToken.Conservation.encRequestSum) fun _ => rfl).comp hreq
  refine (IsPPTOn.cond
    (condition := fun a => (AnonymousToken.Conservation.requestEquiv (req a)).getLeft?.isSome)
    (by fun_prop)
    (hIssue.preprocess
      (prepare := fun a => (a, ((AnonymousToken.Conservation.requestEquiv (req a)).getLeft?).getD
        ⟨[], 0, [], [], []⟩)) (by fun_prop))
    (hSpend.preprocess
      (prepare := fun a => (a, ((AnonymousToken.Conservation.requestEquiv (req a)).getRight?).getD
        defaultWordSpendReq)) (by fun_prop))).congr fun a => ?_
  cases req a <;> rfl

private theorem wordTag_signedMessage_len_le (req : WordConservationRequest) :
    (AnonymousToken.Conservation.wordTag (req.signedMessage Prod.mk).1
      (req.signedMessage Prod.mk).2).length ≤
      2 * (AnonymousToken.Conservation.encWordRequest req).length + 1 := by
  cases req with
  | issue ir =>
    have h0 : (encNat 0).length = 0 := rfl
    change _ ≤ 2 * (encSum AnonymousToken.Conservation.encIssueRequest
      AnonymousToken.Conservation.encSpendRequest (.inl ir)).length + 1
    enc_len [AnonymousToken.Conservation.Request.signedMessage,
      AnonymousToken.Conservation.encIssueRequest_apply,
      AnonymousToken.Conservation.wordTag, AnonymousToken.Conservation.encTagPair, length_encProd]
  | spend sr =>
    change _ ≤ 2 * (encSum AnonymousToken.Conservation.encIssueRequest
      AnonymousToken.Conservation.encSpendRequest (.inr sr)).length + 1
    enc_len [AnonymousToken.Conservation.Request.signedMessage,
      AnonymousToken.Conservation.encSpendRequest_apply,
      AnonymousToken.Conservation.wordTag, AnonymousToken.Conservation.encTagPair, length_encProd]

private theorem bindingSpend_verifyQuery_len_le
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {cCom dCom cVQ dVQ L decB n : ℕ} {ck pk : List Bool} {sr : WordSpendReq}
    (hn : n ≤ L) (hck : ck.length ≤ L) (hpk : pk.length ≤ L)
    (hDec : (AnonymousToken.Conservation.encWordRequest (.spend sr)).length ≤ decB)
    (hComB : ∀ a : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput,
      (encBits (com a.1.1 a.1.2 a.2.nullifier a.2.context a.2.credit a.2.opening)).length ≤
        cCom * ((AnonymousToken.Conservation.encComArgs a).length + 1) ^ dCom)
    (hVQB : ∀ p : (ℕ × List Bool) × List Bool × List Bool,
      (encBits (verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)).length ≤
        cVQ * ((encVerifyQueryInput p).length + 1) ^ dVQ) :
    (verifyQuery n pk
      (AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
        sr.inputNote sr.oldOpening) sr.signature).length ≤
      cVQ * (8 * L + 8 * (cCom * (8 * L + 8 * decB + 20) ^ dCom) + 8 * decB + 20) ^ dVQ := by
  change (encSum AnonymousToken.Conservation.encIssueRequest
    AnonymousToken.Conservation.encSpendRequest (.inr sr)).length ≤ decB at hDec
  have hsr : sr.nullifier.length + sr.ctx.length + (encNat sr.oldCredit).length +
      sr.oldOpening.length + (encNat sr.oldRefund).length + sr.signature.length ≤ decB := by
    enc_len [AnonymousToken.Conservation.encSpendRequest_apply, length_encProd] at hDec ⊢
  have hcomT : (com n ck sr.nullifier sr.ctx sr.oldCredit sr.oldOpening).length ≤
      cCom * (8 * L + 8 * decB + 20) ^ dCom := by
    have h := hComB ((n, ck), ⟨sr.nullifier, sr.ctx, sr.oldCredit, sr.oldOpening⟩)
    simp only [encBits_apply] at h
    refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    enc_len [AnonymousToken.Conservation.encComArgs, AnonymousToken.encParamInput,
      AnonymousToken.Conservation.encComInput_apply, length_encProd]
  have hm1L : (AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
      sr.inputNote sr.oldOpening).length ≤
      2 * (cCom * (8 * L + 8 * decB + 20) ^ dCom) + 1 + decB := by
    enc_len [AnonymousToken.Credit.target, AnonymousToken.Conservation.wordTag,
      AnonymousToken.Conservation.encTagPair, AnonymousToken.Conservation.SpendRequest.inputNote]
  have h := hVQB ((n, pk), (AnonymousToken.Credit.target (com n ck)
    AnonymousToken.Conservation.wordTag sr.inputNote sr.oldOpening, sr.signature))
  simp only [encBits_apply] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  dsimp only [encVerifyQueryInput, AnonymousToken.encParamInput]
  enc_len

private theorem bindingCaller_step_bounds {sys : WordTrapdoorPreimageSystem}
    {cT dT cDec dDec : ℕ} (n : ℕ) (ck pk sk word : List Bool)
    (hTB : ∀ m, (encUnary (sys.targetLen m)).length ≤ cT * ((encUnary m).length + 1) ^ dT)
    (hDecB : ∀ w, (AnonymousToken.Conservation.encWordRequest
        (AnonymousToken.Conservation.wordRequestDecoder.decode w)).length ≤
      cDec * ((encBits w).length + 1) ^ dDec) :
    let L := (encProd bindingCallerEnc encBits (((n, ck), (pk, sk)), word)).length
    (n ≤ L ∧ ck.length ≤ L ∧ pk.length ≤ L ∧ word.length ≤ L ∧
        2 * (bindingCallerEnc ((n, ck), (pk, sk))).length + 1 ≤ L) ∧
      sys.targetLen n ≤ cT * (L + 1) ^ dT ∧
      (AnonymousToken.Conservation.encWordRequest
        (AnonymousToken.Conservation.wordRequestDecoder.decode word)).length ≤
        cDec * (L + 1) ^ dDec := by
  intro L
  have hL : n ≤ L ∧ ck.length ≤ L ∧ pk.length ≤ L ∧ word.length ≤ L ∧
      2 * (bindingCallerEnc ((n, ck), (pk, sk))).length + 1 ≤ L := by
    have hOuter : 2 * (bindingCallerEnc ((n, ck), (pk, sk))).length + 1 ≤ L := by
      dsimp only [L]
      enc_len
    refine ⟨?_, ?_, ?_, ?_, hOuter⟩ <;>
      · dsimp only [L, bindingCallerEnc, AnonymousToken.encParamInput]
        enc_len
  refine ⟨hL, ?_, ?_⟩
  · have h := hTB n
    simp only [encUnary_apply, List.length_replicate] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · have h := hDecB word
    simp only [encBits_apply] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

section
attribute [-simp] Cslib.Encoding.encProd_apply

private theorem isPPTOn_bindingHandlerWordOf {Cache : Type}
    (cacheEnc : Cache ↪ List Bool)
    (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (hGetRo : ComputableInPolyTime getRo cacheEnc (encList (encProd encBits encBits)))
    (hSetRo : ComputableInPolyTime
      (fun p : Cache × List (List Bool × List Bool) => setRo p.1 p.2)
      (encProd cacheEnc (encList (encProd encBits encBits))) cacheEnc)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (hVerifyQuery : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (hVerifyCheck : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (hSignWord : IsPPTOn
      (encProd bindingCallerEnc (encProd cacheEnc
        (encProd (encList AnonymousToken.Conservation.encWordRequest)
          AnonymousToken.Conservation.encWordRequest)))
      (encProd encBits (encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
      (fun p => signWord p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
    IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
      (encProd encBits stateEnc)
      (fun x => bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
        x.1 x.2.1 x.2.2) := by
  intro stateEnc
  have hcom' := computableInPolyTime_com_prod hcom
  have hro := isPPTOn_lookupOrSampleWord
  dsimp only [encVerifyQueryInput, encVerifyCheckInput, AnonymousToken.encParamInput]
    at hVerifyQuery hVerifyCheck
  dsimp only [bindingCallerEnc, AnonymousToken.encParamInput] at hSignWord
  dsimp only [bindingHandlerWordOf, AnonymousToken.Credit.target,
    encHandlerCall, bindingCallerEnc, AnonymousToken.encParamInput,
    AnonymousToken.Conservation.SpendRequest.inputNote]
  refine IsPPTOn.cond (by fun_prop) (by ppt) ?_
  refine isPPTOn_requestCases (by fun_prop) ?_ ?_
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine hSignWord.preprocess
      (prepare := fun p : (BindingCaller × (Bool × List Bool) ×
          (Cache × List WordConservationRequest)) × WordIssueReq =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2, .issue p.2)) ?_
    fun_prop
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine hSignWord.preprocess
      (prepare := fun p : ((BindingCaller × (Bool × List Bool) ×
          (Cache × List WordConservationRequest)) × WordSpendReq) ×
          (List Bool × List (List Bool × List Bool)) =>
        (p.1.1.1, setRo p.1.1.2.2.1 p.2.2, p.1.1.2.2.2, .spend p.1.2)) ?_
    refine ComputableInPolyTime.prod ?_
      (ComputableInPolyTime.prod
        (hSetRo.comp
          (g := fun p : ((BindingCaller × (Bool × List Bool) ×
              (Cache × List WordConservationRequest)) × WordSpendReq) ×
              (List Bool × List (List Bool × List Bool)) => (p.1.1.2.2.1, p.2.2)) ?_) ?_)
    · fun_prop
    · fun_prop
    · fun_prop

end

private theorem isPPT_bindingReductionWordOf {Cache : Type}
    (cacheEnc : Cache ↪ List Bool)
    (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A)
    (initCache : Cache)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (hInitRo : ∀ n e, e ∈ getRo initCache → e.2.length ≤ sys.targetLen n)
    (hGetRo : ComputableInPolyTime getRo cacheEnc (encList (encProd encBits encBits)))
    (hSetRo : ComputableInPolyTime
      (fun p : Cache × List (List Bool × List Bool) => setRo p.1 p.2)
      (encProd cacheEnc (encList (encProd encBits encBits))) cacheEnc)
    (hGetSetRo : ∀ c r, getRo (setRo c r) = r)
    (kRo : ℕ)
    (hSetRoLen : ∀ c r Δr,
      (encList (encProd encBits encBits) r).length ≤
        (encList (encProd encBits encBits) (getRo c)).length + Δr →
      (cacheEnc (setRo c r)).length ≤ (cacheEnc c).length + kRo * Δr)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (hVerifyQuery : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (hVerifyCheck : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (hSignWord : IsPPTOn
      (encProd bindingCallerEnc (encProd cacheEnc
        (encProd (encList AnonymousToken.Conservation.encWordRequest)
          AnonymousToken.Conservation.encWordRequest)))
      (encProd encBits (encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
      (fun p => signWord p.1 p.2.1 p.2.2.1 p.2.2.2))
    (signBound : ℕ → ℕ)
    (hSignPoly : PolynomiallyBounded signBound)
    (hSignStep : ∀ caller cache accepted req out cache' acc',
      (∀ e ∈ getRo cache, e.2.length ≤ sys.targetLen caller.1.1) →
      (out, (cache', acc')) ∈ (signWord caller cache accepted req).eval.support →
      (∀ e ∈ getRo cache', e.2.length ≤ sys.targetLen caller.1.1) ∧
      (cacheEnc cache').length ≤ (cacheEnc cache).length +
        signBound ((encProd bindingCallerEnc AnonymousToken.Conservation.encWordRequest
          (caller, req)).length + sys.targetLen caller.1.1) ∧
      acc' = accepted ++ [req])
    (reduction : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hred : ∀ n ck, ProbComp.eval (reduction n ck) = ProbComp.eval (do
      let keys ← sys.keyGen n
      let (_, _, accepted) ←
        (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
          (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
            ((n, ck), keys))
          (initCache, [])
      return romFindBindingCollision (com n ck) accepted)) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => reduction p.1 p.2) := by
  let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  let handler := bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
  obtain ⟨cDec, dDec, hDecB⟩ :=
    AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cCom, dCom, hComB⟩ := hcom.polyBounded_length.exists_le
  obtain ⟨cT, dT, hTB⟩ := sys.targetLen_poly.polyBounded_length.exists_le
  obtain ⟨cVQ, dVQ, hVQB⟩ := hVerifyQuery.polyBounded_length.exists_le
  obtain ⟨cSign, dSign, hSignB⟩ := polynomiallyBounded_iff_le.mp hSignPoly
  let decB (L : ℕ) := cDec * (L + 1) ^ dDec
  let tB (L : ℕ) := cT * (L + 1) ^ dT
  let vqB (L : ℕ) :=
    cVQ * (8 * L + 8 * (cCom * (8 * L + 8 * decB L + 20) ^ dCom) + 8 * decB L + 20) ^ dVQ
  let signB (L : ℕ) := cSign * (L + decB L + tB L + 1) ^ dSign
  let roB (L : ℕ) := kRo * (4 * (L + vqB L) + 2 * tB L + 3)
  let growth (a : BindingCaller) (w : List Bool) : ℕ :=
    let L := (encProd bindingCallerEnc encBits (a, w)).length
    2 * roB L + 2 * signB L + 2 * decB L + 1
  let runA (a : BindingCaller) :=
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (handler a))
      (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run (initCache, [])
  have hRun : IsPPTOn bindingCallerEnc (encProd encBits stateEnc) (fun p => runA (p.1, p.2)) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth (growth := growth)
      (prepare := fun a : BindingCaller => (a.1.1, encWordPair (a.2.1, a.1.2)))
      (initial := fun _ => (initCache, [])) hA (by fun_prop)
      (isPPTOn_bindingHandlerWordOf cacheEnc sys hcom getRo setRo hGetRo hSetRo
        verifyQuery hVerifyQuery verifyCheck hVerifyCheck signWord hSignWord)
      (ComputableInPolyTime.const _)
      (fun a st => ∀ e ∈ getRo st.1, e.2.length ≤ sys.targetLen a.1.1)
      (fun a _ h => hInitRo a.1.1 _ h) (by growth_poly) ?_
    rintro ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩ ⟨isHash, word⟩ ⟨cache, accepted⟩ hinv ⟨out, ⟨cache', acc'⟩⟩ hsupp
    obtain ⟨hL, htLen, hDec⟩ := bindingCaller_step_bounds n ck pk sk word hTB hDecB
    set L := (encProd bindingCallerEnc encBits (((n, ck), (pk, sk)), word)).length
    have hState {c₁ a₁} (hc : (cacheEnc c₁).length ≤ (cacheEnc cache).length + (roB L + signB L))
        (ha : (encList Conservation.encWordRequest a₁).length ≤
          (encList Conservation.encWordRequest accepted).length + (2 * decB L + 1)) :
        (stateEnc (c₁, a₁)).length ≤
          (stateEnc (cache, accepted)).length + growth ((n, ck), (pk, sk)) word := by
      change _ ≤ _ + (2 * roB L + 2 * signB L + 2 * decB L + 1)
      enc_len [stateEnc, length_encProd]
    have hRoStep {q y ro'}
        (hqs : (y, ro') ∈ (lookupOrSampleWord (sys.targetLen n) q (getRo cache)).eval.support)
        (hqL : q.length ≤ L + vqB L) :
        (∀ e ∈ getRo (setRo cache ro'), e.2.length ≤ sys.targetLen n) ∧
        (cacheEnc (setRo cache ro')).length ≤ (cacheEnc cache).length + roB L := by
      rcases lookupOrSampleWord_support hinv hqs with ⟨_, hroInv, hroL⟩
      refine ⟨by simpa only [hGetSetRo] using hroInv, hSetRoLen cache ro' _ (hroL.trans ?_)⟩
      dsimp only [tB]
      omega
    have hSignStep' {c₁ c₂ a₂ req o} (hinv₁ : ∀ e ∈ getRo c₁, e.2.length ≤ sys.targetLen n)
        (hc₁ : (cacheEnc c₁).length ≤ (cacheEnc cache).length + roB L)
        (hreqL : (Conservation.encWordRequest req).length ≤ decB L)
        (hs : (o, (c₂, a₂)) ∈ (signWord ((n, ck), (pk, sk)) c₁ accepted req).eval.support) :
        (∀ e ∈ getRo c₂, e.2.length ≤ sys.targetLen n) ∧
        (stateEnc (c₂, a₂)).length ≤
          (stateEnc (cache, accepted)).length + growth ((n, ck), (pk, sk)) word := by
      obtain ⟨hinv₂, hc₂, rfl⟩ := hSignStep _ c₁ accepted req o c₂ a₂ hinv₁ hs
      dsimp only at hc₂
      have hK : (encProd bindingCallerEnc Conservation.encWordRequest
            (((n, ck), (pk, sk)), req)).length + sys.targetLen n ≤ L + decB L + tB L := by
        rw [length_encProd]
        dsimp only [decB, tB] at hreqL ⊢
        omega
      have hsb : signBound _ ≤ signB L :=
        (hSignB _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hK 1) _))
      have hacc := length_encList_append_singleton Conservation.encWordRequest accepted req
      exact ⟨hinv₂, hState (by omega) (by omega)⟩
    cases isHash
    · cases hreq : Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        rw [hreq] at hDec
        supp_cases hsupp [handler, bindingHandlerWordOf, hreq, apply_ite ProbComp.eval,
          Bool.false_eq_true, Prod.exists]
        · exact hSignStep' hinv (Nat.le_add_right _ _) hDec ‹_›
        · exact ⟨hinv, Nat.le_add_right _ _⟩
      | spend sr =>
        rw [hreq] at hDec
        have hvq : _ ≤ vqB L := bindingSpend_verifyQuery_len_le hL.1 hL.2.1 hL.2.2.1 hDec hComB hVQB
        supp_cases hsupp [handler, bindingHandlerWordOf, hreq, apply_ite ProbComp.eval,
          Bool.false_eq_true, Prod.exists]
        · obtain ⟨hinv₁, hc₁⟩ := hRoStep ‹_› (by omega)
          exact hSignStep' hinv₁ hc₁ hDec ‹_›
        · obtain ⟨hinv₁, hc₁⟩ := hRoStep ‹_› (by omega)
          exact ⟨hinv₁, hState (by omega) (Nat.le_add_right _ _)⟩
        · exact ⟨hinv, Nat.le_add_right _ _⟩
    · supp_cases hsupp [handler, bindingHandlerWordOf, apply_ite ProbComp.eval, Prod.exists]
      obtain ⟨hinv₁, hc₁⟩ := hRoStep ‹_› (by omega)
      exact ⟨hinv₁, hState (by omega) (Nat.le_add_right _ _)⟩
  refine (((sys.keyGen_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with
      (second := fun p keys => runA (p, keys)) hRun).map_with
    (f := fun p out => romFindBindingCollision (com p.1 p.2) out.2.2) ?_).congr fun p => ?_
  · refine (computableInPolyTime_romFindBindingCollision hcom).comp
      (g := fun x : (ℕ × List Bool) × (List Bool × (Cache × List WordConservationRequest)) =>
        (x.1, x.2.2.2)) ?_
    fun_prop
  · simp only [hred, runA, handler, ProbOracleComp.runState, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map_bind]
    rfl

/-- Salt and sign the target of an accepted request and append the request to the transcript. -/
@[expose] noncomputable def saltedBindingSignWord (sys : WordTrapdoorPreimageSystem) (sLen n : ℕ)
    (sk : List Bool) (roCache : List (List Bool × List Bool))
    (accepted : List WordConservationRequest)
    (req : WordConservationRequest) :
    ProbComp (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) := do
  let r ← BitString.sampleList sLen
  let target := req.signedMessage Prod.mk
  let msg := AnonymousToken.Conservation.wordTag target.1 target.2
  let (y, roCache') ←
    lookupOrSampleWord (sys.targetLen n) (encProd encBits encBits (msg, r)) roCache
  let x ← sys.invert n sk y
  return (encSilentOption encBits (some (encProd encBits (encSilentOption encBits) (r, x))),
    (roCache', accepted ++ [req]))

/-- Word-level stateful handler for `saltedCommitmentBindingReductionWord`. -/
@[expose] noncomputable def saltedBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool)) :
    (q : Bool × List Bool) →
    (st : List (List Bool × List Bool) × List WordConservationRequest) →
    ProbComp (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
  bindingHandlerWordOf sys com id (fun _ ro => ro) (saltedVerifyQuery saltLen)
    (saltedVerifyCheck sys saltLen)
    (fun ((n, _), (_, sk)) ro acc req =>
      saltedBindingSignWord sys (saltLen n) n sk ro acc req)
    caller

/-- Word-level PPT commitment-binding reduction wrapping
`HashAndSign.saltedCommitmentBindingReduction`. -/
@[expose] noncomputable def saltedCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) :=
  saltedCommitmentBindingReduction (Salt := BitString (saltLen n))
    (com n ck) (sys.toTyped n) (saltedWordAdversary sys saltLen A n ck) ()

/-! ### Shared cache-splitting and adversary-lifting helpers -/

private theorem mapWordRequestSig_outputPayload {Sig : Type} (f : List Bool → Sig)
    (r : WordConservationRequest) :
    (mapWordRequestSig f r).outputPayload = r.outputPayload := by
  cases r <;> rfl

/-- `hasSpentNullifier` is invariant under mapping spend signatures via `mapWordRequestSig`. -/
theorem hasSpentNullifier_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) (ctx nf : List Bool) :
    AnonymousToken.Conservation.hasSpentNullifier (reqs.map (mapWordRequestSig f)) ctx nf =
      AnonymousToken.Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [AnonymousToken.Conservation.hasSpentNullifier, List.any_map, Function.comp_def]
  congr 1
  funext r
  cases r <;> rfl

private abbrev mapWordSpendSig {Sig : Type} (f : List Bool → Sig) (sr : WordSpendReq) :
    AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) Sig :=
  { ctx := sr.ctx, nullifier := sr.nullifier, debit := sr.debit, refund := sr.refund,
    changeCommitment := sr.changeCommitment, oldCredit := sr.oldCredit,
    oldOpening := sr.oldOpening, oldRefund := sr.oldRefund, signature := f sr.signature,
    newNullifier := sr.newNullifier, newCredit := sr.newCredit, newOpening := sr.newOpening }

private theorem spends_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.spends (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.spends reqs).map (mapWordSpendSig f) := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    cases r with
    | issue _ => exact ih
    | spend _ => exact congrArg (List.cons _) ih

private theorem findNoteForgery_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.findNoteForgery (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.findNoteForgery reqs).map
        (fun tok => { tok with signature := f tok.signature }) := by
  unfold AnonymousToken.Conservation.findNoteForgery
  have hcert : List.map (fun r => r.outputPayload.message) (reqs.map (mapWordRequestSig f)) =
      List.map (fun r => r.outputPayload.message) reqs := by
    simp [List.map_map, Function.comp_def, mapWordRequestSig_outputPayload]
  dsimp only
  rw [hcert, spends_map_mapWordRequestSig]
  set cert := List.map (fun r => r.outputPayload.message) reqs
  induction AnonymousToken.Conservation.spends reqs with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, List.findSome?_cons]
    have h1 : (mapWordSpendSig f s).inputNote = s.inputNote := rfl
    have h2 : (mapWordSpendSig f s).inputPayload = s.inputPayload := rfl
    rw [h1, h2]
    by_cases hmem : s.inputNote ∈ cert <;> simp [hmem, ih]

/-- `romFindBindingCollision` is invariant under mapping spend signatures via
`mapWordRequestSig`. -/
theorem romFindBindingCollision_map_mapWordRequestSig {Sig : Type}
    (f : List Bool → Sig) (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (reqs : List WordConservationRequest) :
    romFindBindingCollision com (reqs.map (mapWordRequestSig f)) =
      romFindBindingCollision com reqs := by
  unfold romFindBindingCollision
  rw [findNoteForgery_map_mapWordRequestSig]
  cases AnonymousToken.Conservation.findNoteForgery reqs with
  | none => rfl
  | some tok =>
    simp only [Option.map_some, Option.bind_some, List.find?_map, Function.comp_def]
    rw [show (fun r : WordConservationRequest => decide ((mapWordRequestSig f r).signedMessage
        Prod.mk = _)) = fun r => decide (r.signedMessage Prod.mk = _) from
      funext fun r => by cases r <;> rfl]
    cases List.find? _ reqs with
    | none => rfl
    | some r => simp [mapWordRequestSig_outputPayload]

/-- Split a `lookupOrSampleWord` transition into well-formed (`lookupOrSampleTarget`) and malformed
word caches under `BitString.ofList tLen`. -/
theorem lookupOrSampleWord_map_ofList {Q : Type} [DecidableEq Q]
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
  have hSample : (ProbComp.eval (BitString.sampleList tLen)).map (BitString.ofList tLen) =
      Probability.PMF.uniformOfFintype (BitString tLen) := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
      show BitString.ofList tLen ∘ List.ofFn = id from funext BitString.ofList_ofFn, PMF.map_id]
  dsimp only [lookupOrSampleWord, filterGoodWordCache, filterBadWordCache]
  cases hp : parse w with
  | some q =>
    dsimp only
    rw [memoize, lookupOrSampleTarget, lookup_filterGoodCache parse embed hiff
      (BitString.ofList tLen), ← (hiff w q).mp hp]
    cases hlu : List.lookup w roCache with
    | some y => simp [pmf_norm]
    | none =>
      simp only [Option.map_none, pmf_norm, ProbComp.eval_uniform, filterGoodCache,
        filterBadCache, List.filterMap_cons, hp, Option.map_some, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte]
      rw [← hSample, PMF.bind_map]
      rfl
  | none =>
    dsimp only
    rw [memoize, lookup_filterBadCache parse (BitString.ofList tLen) roCache hp]
    cases hlu : List.lookup w roCache with
    | some y => simp [pmf_norm]
    | none =>
      simp only [Option.map_none, pmf_norm, filterGoodCache, filterBadCache, List.filterMap_cons,
        hp, Option.map_none, Option.isNone_none, ↓reduceIte]
      rw [← hSample, PMF.map_comp]
      rfl

/-- Typed adversary view of `A` for deterministic UOV conservation (`detScheme`). -/
@[expose] noncomputable def detTypedAdversary (sys : WordTrapdoorPreimageSystem) (bound : ℕ)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Option (BoundedWord bound)) (List Bool × ℕ) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) parseWordTag?
    (fun xOpt => encSilentOption encBits (xOpt.map Subtype.val))
    (fun sigWord => clipPreimageWord bound (decodePreimageWord sigWord)) A n ck

/-- Typed adversary view of `A` for salted UOV conservation (`saltedScheme`). -/
@[expose] noncomputable def saltedTypedAdversary (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (bound : ℕ) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (saltLen n) × Option (BoundedWord bound))
      ((List Bool × ℕ) × BitString (saltLen n)) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) (parseSaltedTagQuery? (saltLen n))
    (fun sx => encProd encBits (encSilentOption encBits)
      (encBitString (saltLen n) sx.1, sx.2.map Subtype.val))
    (fun sigWord =>
      let d := decodeSaltedSig (saltLen n) sigWord
      (d.1, clipPreimageWord bound d.2))
    A n ck

/-- Push `ProbOracleComp.runWith` through `wordAdversaryToTyped`, exposing the local bad-query
cache explicitly. -/
theorem eval_runWith_wordAdversaryToTyped {Sig Q State : Type} (tLen : ℕ)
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
            (encSilentOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
      (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀)).map
      (fun (out, _, s) => (out, s)) := by
  dsimp only [wordAdversaryToTyped]
  simp only [runWith_norm, pmf_norm, Function.comp_def]
  refine congrArg
    (PMF.map (α := List Bool × (List (List Bool × BitString tLen) × State))
      fun (out, _, s) => (out, s))
    (congrArg (fun h => ProbOracleComp.runWith h
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀))
      (funext fun ⟨isHash, w⟩ => funext fun st => ?_))
  cases isHash
  · simp only [StateT.run, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]
  · cases hp : parse w with
    | some mr => simp only [hp, StateT.run, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]
    | none =>
      cases hlu : st.1.lookup w with
      | some y => simp only [hp, hlu, StateT.run, runWith_norm, pmf_norm]
      | none =>
        simp only [hp, hlu, StateT.run, runWith_norm, pmf_norm, ProbComp.eval_uniform,
          ← PMF.bind_pure_comp]

/-- Every oracle-PPT `WordROMExtractedAdversary` admits a uniform length bound covering both
`sysInvBound sys n` and all spend-request signatures it queries at `(n, ck)`. -/
theorem exists_wordAdv_spendSig_bound (sys : WordTrapdoorPreimageSystem)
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
      (encProd encUnary encBits (n, AnonymousToken.encWordPair (pk, ck))).length ≤
        2 * n + 1 + (2 * (keyC * (n + 1) ^ keyD) + 1 + ck.length) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate,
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

/-- Invariant asserting that every cached RO word digest has exact length `tLen`. -/
@[expose] def WordRoCacheInv (tLen : ℕ) (roCache : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ roCache, e.2.length = tLen

/-- Support length preservation for `lookupOrSampleWord` under `WordRoCacheInv`. -/
theorem lookupOrSampleWord_support_eq {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} (hinv : WordRoCacheInv tLen cache)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length = tLen ∧ WordRoCacheInv tLen cache' := by
  rw [lookupOrSampleWord, ProbComp.eval_memoize] at hsupp
  exact RandomOracle.memoize_invariant _ (fun _ (value : List Bool) => value.length = tLen)
    q cache hinv
    (fun _ hv => BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hv))
    (y, cache') hsupp

private theorem lookup_map_bitStringCache {V V' : Type} (tLen : ℕ) (g : V → V')
    (invCache : List (List Bool × V)) {yWord : List Bool}
    (hy : yWord.length = tLen) (hInv : ∀ e ∈ invCache, e.1.length = tLen) :
    (invCache.map fun p => (BitString.ofList tLen p.1, g p.2)).lookup
        (BitString.ofList tLen yWord) =
      (invCache.lookup yWord).map g := by
  induction invCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hkLen : k.length = tLen := hInv (k, v) List.mem_cons_self
    have htl : ∀ e ∈ tl, e.1.length = tLen :=
      fun e he => hInv e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.lookup_cons]
    by_cases heq : k = yWord
    · subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · have h1 : (yWord == k) = false := beq_false_of_ne (Ne.symm heq)
      have h2 : (BitString.ofList tLen yWord == BitString.ofList tLen k) = false := by
        rw [beq_eq_false_iff_ne]
        intro hof
        have hfn := BitString.ofList_injOn tLen hy hkLen hof
        exact heq hfn.symm
      rw [h1, h2]
      exact ih htl

/-- Push `ProbOracleComp.runWith` through `WordROMExtractedAdversary.toTyped`. -/
theorem eval_runWith_toTyped {Digest State : Type}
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
              fun rs => (encSilentOption encBits rs.1, rs.2))
        (A n (AnonymousToken.encWordPair (pk, ck))) s₀ := by
  dsimp only [WordROMExtractedAdversary.toTyped]
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨isHash, w⟩ st
  cases isHash <;> rfl

/-! ### Shared commitment-binding bisimulation and PPT certificates -/

private theorem bind_congr_of_cache_projection {α Y Good Bad Out : Type}
    {μ : PMF α} {ν : PMF (Y × Good)}
    {projY : α → Y} {projGood : α → Good} {projBad : α → Bad} {bad : Bad}
    (h : μ.map (fun a => (projY a, (projGood a, projBad a))) =
      ν.map (fun yg => (yg.1, (yg.2, bad))))
    {wordStep : α → PMF Out} {typedStep : Y × Good → PMF Out}
    (hstep : ∀ a ∈ μ.support, projBad a = bad →
      wordStep a = typedStep (projY a, projGood a)) :
    μ.bind wordStep = ν.bind typedStep := by
  apply PMF.bind_congr_of_map_eq_map h (fun p => (p.1, p.2.1)) (fun _ => rfl)
  exact fun a ha he => hstep a ha (congrArg (fun p => p.2.2) he)

/-- Compare a word-level `lookupOrSampleWord` bind against its parsed `lookupOrSampleTarget`
counterpart while preserving the malformed-query cache. -/
private theorem bind_lookupOrSampleWord_congr_of_parse {Q Out : Type} [DecidableEq Q]
    {tLen : ℕ} {parse : List Bool → Option Q} {ro0 : List (List Bool × List Bool)}
    {qL : List Bool} {qR : Q} (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q) (hq : parse qL = some qR)
    (hro0 : WordRoCacheInv tLen ro0)
    {wordStep : List Bool × List (List Bool × List Bool) → PMF Out}
    {typedStep : BitString tLen × List (Q × BitString tLen) → PMF Out}
    (hstep : ∀ y ro', (y, ro') ∈ (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).support →
      y.length = tLen → WordRoCacheInv tLen ro' →
      filterBadCache parse (BitString.ofList tLen) ro' =
        filterBadCache parse (BitString.ofList tLen) ro0 →
      wordStep (y, ro') = typedStep (BitString.ofList tLen y,
        filterGoodWordCache parse tLen ro')) :
    (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).bind wordStep =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) qR
        (filterGoodWordCache parse tLen ro0))).bind typedStep := by
  have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff ro0 qL
  simp only [hq] at hRo
  refine bind_congr_of_cache_projection hRo fun ⟨y, ro'⟩ hy hbad => ?_
  obtain ⟨hyLen, hro'⟩ := lookupOrSampleWord_support_eq hro0 hy
  exact hstep y ro' hy hyLen hro' hbad

/-- Shared word-level commitment-binding reduction bisimulation equating
`bindingHandlerWordOf` with its typed `wordAdversaryToTyped` counterpart. -/
private theorem bindingReductionWord_bisim
    {Q Sig Cache Extra₂ S₂ : Type} [DecidableEq Q]
    {sys : WordTrapdoorPreimageSystem}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {n : ℕ} {ck pk sk : List Bool}
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {getRo : Cache → List (List Bool × List Bool)}
    {setRo : Cache → List (List Bool × List Bool) → Cache}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest))}
    {A : WordROMExtractedAdversary} {c₀ : Cache}
    {rhsOuter :
      (q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          Sig ⊕ Q) → S₂ →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString (sys.targetLen n)) q × S₂)}
    {s₂₀ : S₂}
    {getAcc₂ : S₂ →
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        Sig)}
    {QPred : Bool × List Bool → Prop}
    (embed : Q ↪ List Bool) (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (repExtra : Cache → Extra₂)
    (mkS₂ : List (Q × BitString (sys.targetLen n)) →
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        Sig) → Extra₂ → S₂)
    (hs₂₀ : s₂₀ = mkS₂ [] [] (repExtra c₀)) (CacheInv : Cache → Prop)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hRepExtraSet : ∀ c ro, repExtra (setRo c ro) = repExtra c)
    (hGetAcc : ∀ good acc e, getAcc₂ (mkS₂ good acc e) = acc)
    (hCacheRo : ∀ c, CacheInv c → WordRoCacheInv (sys.targetLen n) (getRo c))
    (hSetInv : ∀ c ro, CacheInv c → WordRoCacheInv (sys.targetLen n) ro → CacheInv (setRo c ro))
    (hQ : (A n (encWordPair (pk, ck))).QueriesSatisfy QPred)
    (hc₀Ro : getRo c₀ = []) (hc₀Inv : CacheInv c₀)
    (vqR : WordSpendReq → Q) (checkR : BitString (sys.targetLen n) → Sig → Bool)
    (signR : List (Q × BitString (sys.targetLen n)) →
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        Sig) → Extra₂ → WordConservationRequest → PMF (Option Sig × S₂))
    (hHashR : ∀ mr good acc' e,
      rhsOuter (Sum.inr mr) (mkS₂ good acc' e) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n)) mr good)).map
          fun yg => (yg.1, mkS₂ yg.2 acc' e))
    (hIssueR : ∀ ir good acc' e,
      rhsOuter (Sum.inl (.issue ir)) (mkS₂ good acc' e) =
        if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          signR good acc' e (.issue ir)
        else PMF.pure (none, mkS₂ good acc' e))
    (hSpendR : ∀ sr good acc' e,
      rhsOuter (Sum.inl (mapWordRequestSig wordToSig (.spend sr))) (mkS₂ good acc' e) =
        if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc' sr.ctx sr.nullifier then
          (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n))
              (vqR sr) good)).bind fun yg =>
            if checkR yg.1 (wordToSig sr.signature) then signR yg.2 acc' e (.spend sr)
            else PMF.pure (none, mkS₂ yg.2 acc' e)
        else PMF.pure (none, mkS₂ good acc' e))
    (hvq : ∀ sr, parse (verifyQuery n pk
      (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature) =
      some (vqR sr))
    (hCheck : ∀ (sr : WordSpendReq) (w y : List Bool),
      Conservation.wordRequestDecoder.decode w = .spend sr → QPred (false, w) →
      y.length = sys.targetLen n →
      verifyCheck n pk
        (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature y =
        checkR (BitString.ofList (sys.targetLen n) y) (wordToSig sr.signature))
    (hSign : ∀ c acc req, CacheInv c →
      (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).map (fun (out, (c', acc')) => (out,
          (filterBadWordCache parse (sys.targetLen n) (getRo c'),
            mkS₂ (filterGoodWordCache parse (sys.targetLen n) (getRo c'))
              (acc'.map (mapWordRequestSig wordToSig)) (repExtra c')))) =
        (signR (filterGoodWordCache parse (sys.targetLen n) (getRo c))
            (acc.map (mapWordRequestSig wordToSig)) (repExtra c) req).map
          (fun rs => (encSilentOption encBits (rs.1.map sigToWord),
            (filterBadWordCache parse (sys.targetLen n) (getRo c), rs.2))) ∧
      ∀ a s', (a, s') ∈ (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).support →
        CacheInv s'.1) :
    (ProbComp.eval ((A n (encWordPair (pk, ck))).runState
        (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
          ((n, ck), (pk, sk))) (c₀, []))).bind
        (fun (_, (_, acc)) => PMF.pure (romFindBindingCollision (com n ck) acc)) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped (sys.targetLen n) parse sigToWord wordToSig A n ck pk) s₂₀).bind
        (fun (_, st) => PMF.pure (romFindBindingCollision (com n ck) (getAcc₂ st))) := by
  subst hs₂₀
  let tLen := sys.targetLen n
  let repState (st : Cache × List WordConservationRequest) :=
    (filterBadWordCache parse tLen (getRo st.1), mkS₂ (filterGoodWordCache parse tLen (getRo st.1))
      (st.2.map (mapWordRequestSig wordToSig)) (repExtra st.1))
  set lhsH := bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
    ((n, ck), (pk, sk))
  have hsim : ∀ (oracle' : (q : Bool × List Bool) →
        StateT (List (List Bool × BitString tLen) × S₂) PMF ((fun _ => List Bool) q)),
      (∀ q st, QPred q → CacheInv st.1 →
        (ProbComp.eval (lhsH q st)).map (fun p => (p.1, repState p.2)) = oracle' q (repState st) ∧
        ∀ a st', (a, st') ∈ (ProbComp.eval (lhsH q st)).support → CacheInv st'.1) →
      (ProbOracleComp.runWith (fun q st => ProbComp.eval (lhsH q st))
          (A n (encWordPair (pk, ck))) (c₀, [])).map (fun p => (p.1, repState p.2)) =
        ProbOracleComp.runWith oracle' (A n (encWordPair (pk, ck))) (repState (c₀, [])) :=
    fun oracle' hstep => by
      simpa only [PMF.pure_map, PMF.pure_bind, PMF.map, Function.comp_def] using
        ProbOracleComp.runWith_simulation_of_queries
          (fun q st => ProbComp.eval (lhsH q st)) oracle' (fun st => PMF.pure (repState st))
          QPred (fun st => CacheInv st.1)
          (fun q st hq hInv => (hstep q st hq hInv).2)
          (fun q st hq hInv => by
            simpa only [PMF.pure_map, PMF.pure_bind, PMF.map, Function.comp_def] using
              (hstep q st hq hInv).1)
          (A n (encWordPair (pk, ck))) (c₀, []) hQ hc₀Inv
  rw [show ProbComp.eval ((A n (encWordPair (pk, ck))).runState lhsH (c₀, [])) =
      _ from ProbOracleComp.eval_runState _ _ _,
    eval_runWith_wordAdversaryToTyped, PMF.bind_map,
    show ([], mkS₂ [] [] (repExtra c₀)) = repState (c₀, []) from by
      simp only [repState, hc₀Ro, filterBadWordCache, filterGoodWordCache, filterBadCache,
        filterGoodCache, List.map_nil, List.filterMap_nil],
    ← hsim, PMF.bind_map]
  · exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _, acc⟩ _ => by
      simp only [Function.comp_def, repState, hGetAcc,
        romFindBindingCollision_map_mapWordRequestSig]
  · intro ⟨isHash, w⟩ ⟨c, acc⟩ hq hInv
    have hRoInv : WordRoCacheInv tLen (getRo c) := hCacheRo c hInv
    cases isHash
    · simp only [lhsH, bindingHandlerWordOf, Bool.false_eq_true, ↓reduceIte]
      cases hdec : Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        simp only [repState, mapWordRequestSig, hIssueR ir]
        split_ifs
        · exact hSign c acc (.issue ir) hInv
        · simp [pmf_norm, hInv]
      | spend sr =>
        simp only [repState, hSpendR sr, hasSpentNullifier_map_mapWordRequestSig]
        split_ifs
        · simp only [pmf_norm]
          refine ⟨bind_lookupOrSampleWord_congr_of_parse embed hiff (hvq sr) hRoInv
            fun y₁ ro₁ _ hy₁Len hro₁Inv hbad => ?_, fun _ _ hs' => by
            supp_cases hs' with ⟨⟨_, ro₁⟩, hy₁, h⟩
            have hro₁ := hSetInv c ro₁ hInv (lookupOrSampleWord_support_eq hRoInv hy₁).2
            split_ifs at h
            · exact (hSign _ _ _ hro₁).2 _ _ h
            · supp_cases h with ⟨_, rfl⟩
              exact hro₁⟩
          rw [hCheck sr w y₁ hdec hq hy₁Len]
          split_ifs
          · simpa only [tLen, hGetSet, hRepExtraSet, filterBadWordCache, hbad] using
              (hSign (setRo c ro₁) acc (.spend sr) (hSetInv c ro₁ hInv hro₁Inv)).1
          · simp [pmf_norm, hGetSet, hRepExtraSet, filterBadWordCache, hbad]
        · simp [pmf_norm, hInv]
    · simp only [lhsH, bindingHandlerWordOf, ↓reduceIte, pmf_norm, ← PMF.bind_pure_comp]
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' with ⟨⟨_, ro'⟩, hsupp, _, rfl⟩
        exact hSetInv c ro' hInv (lookupOrSampleWord_support_eq hRoInv hsupp).2⟩
      have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff (getRo c) w
      trans (((ProbComp.eval (lookupOrSampleWord tLen w (getRo c))).map fun yr =>
          (BitString.ofList tLen yr.1,
            (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))).map fun b =>
          (encBitString tLen b.1,
            (b.2.2, mkS₂ b.2.1 (acc.map (mapWordRequestSig wordToSig)) (repExtra c))))
      · rw [PMF.map_comp, ← PMF.bind_pure_comp]
        exact PMF.map_congr_on_support _ _ _ fun ⟨y, ro'⟩ hsupp => by
          simp only [Function.comp_def, repState, hGetSet, hRepExtraSet, encBitString_apply,
            BitString.ofFn_ofList (lookupOrSampleWord_support_eq hRoInv hsupp).1]
      · dsimp only [repState]
        cases hp : parse w <;> simp only [hp] at hRo <;> rw [hRo]
        · cases (filterBadWordCache parse tLen (getRo c)).lookup w <;>
            simp [pmf_norm, ← PMF.bind_pure_comp, tLen]
        · simp [hHashR, pmf_norm, ← PMF.bind_pure_comp, tLen]

/-- Embedding of `(commitment, tag)` pairs into `List Bool` via `wordTag`. -/
private def wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
  ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
    AnonymousToken.Conservation.wordTag_injective⟩

/-- `parseWordTag?` characterizes the image of `wordTagEmbed`. -/
private theorem parseWordTag?_iff_wordTagEmbed (w : List Bool) (q : List Bool × ℕ) :
    parseWordTag? w = some q ↔ w = wordTagEmbed q :=
  parseWordTag?_eq_some_iff w q.1 q.2

/-- Embedding of salted tag queries `((commitment, tag), salt)` into `List Bool`. -/
private def saltedWordTagEmbed (sLen : ℕ) : ((List Bool × ℕ) × BitString sLen) ↪ List Bool :=
  ⟨fun ((c, tag), salt) => encProd encBits encBits
      (AnonymousToken.Conservation.wordTag c tag, encBitString sLen salt),
    fun _ _ h => by
      rcases Prod.ext_iff.mp ((encProd encBits encBits).injective h) with ⟨hTag, hSalt⟩
      exact Prod.ext (AnonymousToken.Conservation.wordTag_injective hTag)
        ((encBitString sLen).injective hSalt)⟩

/-- `parseSaltedTagQuery?` characterizes the image of `saltedWordTagEmbed`. -/
private theorem parseSaltedTagQuery?_iff_saltedWordTagEmbed (sLen : ℕ) (w : List Bool)
    (q : (List Bool × ℕ) × BitString sLen) :
    parseSaltedTagQuery? sLen w = some q ↔ w = saltedWordTagEmbed sLen q :=
  parseSaltedTagQuery?_eq_some_iff sLen w q.1.1 q.1.2 q.2

/-- Parsing a well-formed salted `wordTag` query recovers `((c, r), s)`. -/
private theorem parseSaltedTagQuery?_wordTag_encBitString (sLen : ℕ) (c : List Bool) (r : ℕ)
    (s : BitString sLen) :
    parseSaltedTagQuery? sLen
      (encProd encBits encBits (AnonymousToken.Conservation.wordTag c r, encBitString sLen s)) =
      some ((c, r), s) :=
  (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen _ _).mpr rfl

/-- Re-encoding the salt extracted by `decodeSaltedSig` recovers `(parseSaltedSigWord sLen sig).1`.
-/
private theorem encBitString_decodeSaltedSig_fst (sLen : ℕ) (sig : List Bool) :
    encBitString sLen (decodeSaltedSig sLen sig).1 = (parseSaltedSigWord sLen sig).1 := by
  rw [decodeSaltedSig_eq_parse]
  simpa only [encBitString_apply] using BitString.ofFn_ofList (parseSaltedSigWord_length sLen sig)

/-- Lazy memoized inversion oracle for a typed `TrapdoorPreimageSystem` on `BitString tLen`. -/
private noncomputable def detOuterInv {tLen : ℕ} {Preimage : Type}
    (sysT : TrapdoorPreimageSystem (List Bool) (List Bool) (BitString tLen) Preimage)
    (sk : List Bool) :
    BitString tLen → StateT (List (BitString tLen × Option Preimage)) PMF (Option Preimage) :=
  fun y invCache =>
    match invCache.lookup y with
    | some x => PMF.pure (x, invCache)
    | none => (ProbComp.eval (sysT.invert sk y)).map fun x => (x, (y, x) :: invCache)

/-- Relate `lazyInvertWord` to `detOuterInv sysT` along a preimage encoding map `mapPre`
preserving a cache-value invariant `PreInv`. -/
private theorem lazyInvertWord_map_detOuterInv {Preimage : Type}
    (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sysT : TrapdoorPreimageSystem (List Bool) (List Bool) (BitString (sys.targetLen n)) Preimage)
    (mapPre : Option (List Bool) → Option Preimage) (PreInv : Option (List Bool) → Prop)
    (sk : List Bool)
    (hInvert : ∀ y : BitString (sys.targetLen n),
      ProbComp.eval (sysT.invert sk y) =
        (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).map mapPre)
    (hPreSup : ∀ (y : BitString (sys.targetLen n)) (xOpt : Option (List Bool)),
      xOpt ∈ (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).support →
        PreInv xOpt)
    (invCache : List (List Bool × Option (List Bool)))
    (hInv : ∀ e ∈ invCache, e.1.length = sys.targetLen n ∧ PreInv e.2)
    {yWord : List Bool} (hyLen : yWord.length = sys.targetLen n) :
    ((ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).map fun p =>
        (mapPre p.1, p.2.map fun q => (BitString.ofList (sys.targetLen n) q.1, mapPre q.2))) =
      detOuterInv sysT sk (BitString.ofList (sys.targetLen n) yWord)
        (invCache.map fun q => (BitString.ofList (sys.targetLen n) q.1, mapPre q.2)) ∧
    ∀ xOpt inv',
      (xOpt, inv') ∈ (ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).support →
      PreInv xOpt ∧ ∀ e ∈ inv', e.1.length = sys.targetLen n ∧ PreInv e.2 := by
  let tLen := sys.targetLen n
  dsimp only [lazyInvertWord, memoize, detOuterInv]
  rw [lookup_map_bitStringCache tLen mapPre invCache hyLen fun e he => (hInv e he).1]
  cases hlu : invCache.lookup yWord with
  | some xOpt =>
    simp only [Option.map_some, pmf_norm]
    refine ⟨trivial, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨(hInv (yWord, xOpt') (List.mem_of_lookup_eq_some hlu)).2, hInv⟩
  | none =>
    simp only [Option.map_none, pmf_norm]
    have henc : encBitString tLen (BitString.ofList tLen yWord) = yWord := by
      rw [encBitString_apply, BitString.ofFn_ofList hyLen]
    have hInvEq := hInvert (BitString.ofList tLen yWord)
    rw [henc] at hInvEq
    rw [hInvEq, PMF.map_comp, ← PMF.bind_pure_comp]
    refine ⟨rfl, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨xOpt, hx, rfl, rfl⟩
    have hxP : PreInv xOpt' := hPreSup (BitString.ofList tLen yWord) xOpt' (by rwa [henc])
    refine ⟨hxP, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | heTl
    · exact ⟨hyLen, hxP⟩
    · exact hInv e heTl

private theorem eval_detCommitmentBindingReduction_eq_detOuterInv {tLen : ℕ} {Preimage : Type}
    (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (sysT : TrapdoorPreimageSystem (List Bool) (List Bool) (BitString tLen) Preimage)
    (A : ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Option Preimage) (List Bool × ℕ) (BitString tLen)) :
    ProbComp.eval (detCommitmentBindingReduction com sysT A ()) =
      (ProbComp.eval sysT.keyGen).bind fun ⟨pk, sk⟩ =>
        (ProbOracleComp.runWith (detOuterInv sysT sk)
          (detBindingProg com sysT pk A) []).bind fun a =>
          PMF.pure (romFindBindingCollision com a.1) := by
  simp only [detCommitmentBindingReduction, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [ProbOracleComp.eval_runState]
  refine congr (congrArg PMF.bind (congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl)) rfl
  funext y c
  cases hlu : c.lookup y <;> simp only [detOuterInv, hlu, pmf_norm, ← PMF.bind_pure_comp]

/-- Parametric handler-to-typed bisimulation equating the word-level stateful
`detBindingHandlerWord` run with `HashAndSign.detCommitmentBindingReduction` at any compatible
typed `TrapdoorPreimageSystem`. -/
theorem eval_detCommitmentBindingReduction_eq_handler {Preimage : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool)
    (sysT : TrapdoorPreimageSystem (List Bool) (List Bool) (BitString (sys.targetLen n)) Preimage)
    (hkeyGen : sysT.keyGen = sys.keyGen n)
    (mapPre : Option (List Bool) → Option Preimage)
    (unmapPre : Option Preimage → Option (List Bool))
    (QPred : Bool × List Bool → Prop) (PreInv : Option (List Bool) → Prop)
    (hQ : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy QPred)
    (hCheck : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (sr : WordSpendReq) (w y : List Bool),
        Conservation.wordRequestDecoder.decode w = .spend sr → QPred (false, w) →
        y.length = sys.targetLen n →
        sys.wordCheck n pk y (decodePreimageWord sr.signature) =
          sysT.check pk (BitString.ofList (sys.targetLen n) y)
            (mapPre (decodePreimageWord sr.signature)))
    (hInvert : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ y : BitString (sys.targetLen n),
        ProbComp.eval (sysT.invert sk y) =
          (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).map mapPre)
    (hPreSup : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (y : BitString (sys.targetLen n)) (xOpt : Option (List Bool)),
        xOpt ∈ (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).support →
          PreInv xOpt)
    (hRound : ∀ xOpt, PreInv xOpt → unmapPre (mapPre xOpt) = xOpt) :
    ProbComp.eval (do
        let keys ← sys.keyGen n
        let (_, _, accepted) ←
          (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
            (detBindingHandlerWord sys com ((n, ck), keys)) (([], []), [])
        return romFindBindingCollision (com n ck) accepted) =
      ProbComp.eval (detCommitmentBindingReduction (com n ck) sysT
        (wordAdversaryToTyped (sys.targetLen n) parseWordTag?
          (fun xOpt => encSilentOption encBits (unmapPre xOpt))
          (fun sigWord => mapPre (decodePreimageWord sigWord)) A n ck) ()) := by
  let tLen := sys.targetLen n
  let repInv := List.map fun p : List Bool × Option (List Bool) =>
    (BitString.ofList tLen p.1, mapPre p.2)
  rw [eval_detCommitmentBindingReduction_eq_detOuterInv, hkeyGen]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [detBindingProg, detBindingHandlerWord, runWith_norm, pmf_norm]
  let midStep q (st : (_ × _) × _) := PMF.map (fun p => (p.1.1, p.1.2, p.2))
    (ProbOracleComp.runWith (detOuterInv sysT sk)
      ((detBindingProgHandler (com n ck) sysT pk q).run st.1) st.2)
  refine bindingReductionWord_bisim (rhsOuter := midStep) (getAcc₂ := fun s => s.1.2)
    wordTagEmbed parseWordTag?_iff_wordTagEmbed (fun c => repInv c.2)
    (fun good acc e => ((good, acc), e)) rfl
    (fun c => WordRoCacheInv tLen c.1 ∧ ∀ e ∈ c.2, e.1.length = tLen ∧ PreInv e.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h.1)
    (fun _ _ hc hro => ⟨hro, hc.2⟩) (hQ pk sk hkeys) rfl
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    (fun sr => Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening) (sysT.check pk)
    (fun good acc' inv req =>
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
          (req.signedMessage Prod.mk) good)).bind fun yg =>
        (detOuterInv sysT sk yg.1 inv).map fun xi =>
          (some xi.1, ((yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
            mapPre (decodePreimageWord sigWord)) req]), xi.2)))
    (fun _ _ _ _ => by simp only [midStep, detBindingProgHandler, StateT.run, runWith_norm,
      pmf_norm, ← PMF.bind_pure_comp])
    (fun _ _ _ _ => by
      dsimp only [midStep, detBindingProgHandler, StateT.run]
      split_ifs <;> simp [runWith_norm, pmf_norm, mapWordRequestSig,
        Conservation.Request.signedMessage, ← PMF.bind_pure_comp, tLen])
    (fun _ _ _ _ => by
      dsimp only [midStep, detBindingProgHandler, StateT.run, mapWordRequestSig]
      split_ifs
      · simp only [runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => ?_
        split_ifs <;> simp [runWith_norm, pmf_norm, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, tLen]
      · simp [runWith_norm, pmf_norm])
    (fun sr => by simp only [detVerifyQuery, Credit.target]; grind) (hCheck pk sk hkeys)
    (fun ⟨ro0, inv0⟩ acc0 req ⟨hro0, hinv0⟩ => by
      have hStepOf {yW : List Bool} (hyLen : yW.length = tLen) := lazyInvertWord_map_detOuterInv
        sys n sysT mapPre PreInv sk (hInvert pk sk hkeys) (hPreSup pk sk hkeys) inv0 hinv0 hyLen
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [detBindingSignWord] with ⟨⟨yW, ro'⟩, hroS, ⟨xOpt, inv'⟩, hinvS, _, rfl⟩
        rcases lookupOrSampleWord_support_eq hro0 hroS with ⟨hyW, hroInv'⟩
        exact ⟨hroInv', ((hStepOf hyW).2 xOpt inv' hinvS).2⟩⟩
      simp only [detBindingSignWord, pmf_norm]
      refine bind_lookupOrSampleWord_congr_of_parse wordTagEmbed parseWordTag?_iff_wordTagEmbed
        (parseWordTag?_wordTag _ _) hro0 fun yW ro' _ hyLen _ hbad => ?_
      rw [← (hStepOf hyLen).1, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvS => ?_
      simp only [Function.comp_def, Option.map_some, hRound xOpt ((hStepOf hyLen).2 _ _ hinvS).1,
        filterBadWordCache, hbad, filterGoodWordCache, repInv, tLen, List.map_append,
        List.map_cons, List.map_nil])

/-- Exact `PMF` correspondence between `detCommitmentBindingReductionWord` (wrapping
`HashAndSign.detCommitmentBindingReduction`) and its word-level stateful `detBindingHandlerWord`
realization. -/
theorem eval_detCommitmentBindingReductionWord_eq_handler
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (detCommitmentBindingReductionWord sys com A n ck) =
      ProbComp.eval (do
        let keys ← sys.keyGen n
        let (_, _, accepted) ←
          (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
            (detBindingHandlerWord sys com ((n, ck), keys)) (([], []), [])
        return romFindBindingCollision (com n ck) accepted) :=
  (eval_detCommitmentBindingReduction_eq_handler sys com A n ck (sys.toTyped n) rfl id id
    (fun _ => True) (fun _ => True)
    (fun _ _ _ => ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)
    (fun pk _ _ _ _ y _ _ hy => by
      rw [sys.toTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy]
      rfl)
    (fun _ _ _ _ => by simp only [WordTrapdoorPreimageSystem.toTyped, PMF.map_id])
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => rfl)).symm

/-- Parametric handler-to-typed bisimulation equating the word-level stateful
`saltedBindingHandlerWord` run with `HashAndSign.saltedCommitmentBindingReduction` at any compatible
typed `TrapdoorPreimageSystem`. -/
theorem eval_saltedCommitmentBindingReduction_eq_handler {Preimage : Type}
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool)
    (sysT : TrapdoorPreimageSystem (List Bool) (List Bool) (BitString (sys.targetLen n)) Preimage)
    (hkeyGen : sysT.keyGen = sys.keyGen n)
    (mapPre : Option (List Bool) → Option Preimage)
    (unmapPre : Option Preimage → Option (List Bool))
    (QPred : Bool × List Bool → Prop)
    (hQ : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy QPred)
    (hCheck : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (sr : WordSpendReq) (w y : List Bool),
        Conservation.wordRequestDecoder.decode w = .spend sr → QPred (false, w) →
        y.length = sys.targetLen n →
        sys.wordCheck n pk y (parseSaltedSigWord (saltLen n) sr.signature).2 =
          sysT.check pk (BitString.ofList (sys.targetLen n) y)
            (mapPre (decodeSaltedSig (saltLen n) sr.signature).2))
    (hInvert : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ y : BitString (sys.targetLen n),
        ProbComp.eval (sysT.invert sk y) =
          (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).map mapPre)
    (hRoundSup : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (y : BitString (sys.targetLen n)) (xOpt : Option (List Bool)),
        xOpt ∈ (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).support →
          unmapPre (mapPre xOpt) = xOpt) :
    ProbComp.eval (do
        let keys ← sys.keyGen n
        let (_, _, accepted) ←
          (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
            (saltedBindingHandlerWord sys saltLen com ((n, ck), keys)) ([], [])
        return romFindBindingCollision (com n ck) accepted) =
      ProbComp.eval (saltedCommitmentBindingReduction (Salt := BitString (saltLen n)) (com n ck)
        sysT
        (wordAdversaryToTyped (sys.targetLen n) (parseSaltedTagQuery? (saltLen n))
          (fun sx => encProd encBits (encSilentOption encBits)
            (encBitString (saltLen n) sx.1, unmapPre sx.2))
          (fun sigWord =>
            let d := decodeSaltedSig (saltLen n) sigWord
            (d.1, mapPre d.2)) A n ck) ()) := by
  let tLen := sys.targetLen n
  let sLen := saltLen n
  simp only [saltedCommitmentBindingReduction, hkeyGen, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbOracleComp.eval_runState, saltedBindingHandlerWord]
  refine bindingReductionWord_bisim (getAcc₂ := Prod.snd) (saltedWordTagEmbed sLen)
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) (fun _ => ())
    (fun good acc _ => (good, acc)) rfl (WordRoCacheInv tLen) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ h => h) (hQ pk sk hkeys) rfl
    (fun _ h => by cases h)
    (fun sr => (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening,
      (decodeSaltedSig sLen sr.signature).1))
    (fun y sig => sysT.check pk y sig.2)
    (fun good acc' _ req =>
      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
        (ProbComp.eval (lookupOrSampleTarget (req.signedMessage Prod.mk, s) good)).bind fun yg =>
          (ProbComp.eval (sysT.invert sk yg.1)).map fun xOpt =>
            (some (s, xOpt), (yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
              let d := decodeSaltedSig sLen sigWord
              (d.1, mapPre d.2)) req])))
    (fun _ _ _ _ => by simp only [saltedBindingHandler, pmf_norm, ← PMF.bind_pure_comp])
    (fun _ _ _ _ => by
      dsimp only [saltedBindingHandler]
      split_ifs <;>
        simp [pmf_norm, ProbComp.eval_uniform, mapWordRequestSig,
          Conservation.Request.signedMessage, ← PMF.bind_pure_comp, sLen])
    (fun _ _ _ _ => by
      dsimp only [saltedBindingHandler, mapWordRequestSig]
      split_ifs
      · simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => ?_
        split_ifs <;> simp [pmf_norm, ProbComp.eval_uniform, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, sLen]
      · simp [pmf_norm])
    (fun sr => by
      dsimp only [saltedVerifyQuery, Credit.target]
      rw [← encBitString_decodeSaltedSig_fst sLen sr.signature,
        parseSaltedTagQuery?_wordTag_encBitString])
    (fun sr w y hdec hq hy => hCheck pk sk hkeys sr w y hdec hq hy)
    (fun ro0 acc0 req hro0 => by
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [saltedBindingSignWord] with ⟨r, _, ⟨y, ro'⟩, hy, xOpt, _, _, rfl⟩
        exact (lookupOrSampleWord_support_eq hro0 hy).2⟩
      simp only [saltedBindingSignWord, pmf_norm, BitString.eval_sampleList, BitString.uniformList]
      refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      refine bind_lookupOrSampleWord_congr_of_parse (saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_wordTag_encBitString sLen
          (req.signedMessage Prod.mk).1 (req.signedMessage Prod.mk).2 s)
        hro0 fun y ro' _ hyLen _ hbad => ?_
      have hyEq : encBitString (sys.targetLen n) (BitString.ofList tLen y) = y := by
        simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
      simp only [hInvert pk sk hkeys (BitString.ofList tLen y), pmf_norm, hyEq,
        ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
      have hR := hRoundSup pk sk hkeys (BitString.ofList tLen y) xOpt (by rwa [hyEq])
      simp only [id_eq, Option.map_some, encBitString_apply, hR, filterBadWordCache, hbad,
        filterGoodWordCache, sLen, tLen, List.map_append, List.map_cons, List.map_nil])

/-- Exact `PMF` correspondence between `saltedCommitmentBindingReductionWord` (wrapping
`HashAndSign.saltedCommitmentBindingReduction`) and its word-level stateful
`saltedBindingHandlerWord` realization. -/
theorem eval_saltedCommitmentBindingReductionWord_eq_handler
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (saltedCommitmentBindingReductionWord sys saltLen com A n ck) =
      ProbComp.eval (do
        let keys ← sys.keyGen n
        let (_, _, accepted) ←
          (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
            (saltedBindingHandlerWord sys saltLen com ((n, ck), keys)) ([], [])
        return romFindBindingCollision (com n ck) accepted) :=
  (eval_saltedCommitmentBindingReduction_eq_handler sys saltLen com A n ck (sys.toTyped n) rfl id
    id (fun _ => True)
    (fun _ _ _ => ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)
    (fun pk _ _ _ _ y _ _ hy => by
      rw [sys.toTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy]
      rfl)
    (fun _ _ _ _ => by simp only [WordTrapdoorPreimageSystem.toTyped, PMF.map_id])
    (fun _ _ _ _ _ _ => rfl)).symm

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
  let cacheEnc :
      (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ↪ List Bool :=
    encProd (encList (encProd encBits encBits)) (encList (encProd encBits
      (encSilentOption encBits)))
  obtain ⟨cInv, dInv, hInvB⟩ := sys.invert_ppt.length_le
  let signBound (K : ℕ) : ℕ := 32 * (K + cInv * (6 * K + 10) ^ dInv + 8)
  refine isPPT_bindingReductionWordOf cacheEnc sys hcom A hA ([], []) Prod.fst (fun c r => (r, c.2))
    (fun _ _ h => by cases h) (by fun_prop) (by fun_prop) (fun _ _ => rfl) 2
    (fun c r Δr h => by
      dsimp only [cacheEnc]
      rw [length_encProd, length_encProd]
      dsimp only
      omega)
    detVerifyQuery computableInPolyTime_detVerifyQuery
    (detVerifyCheck sys) (computableInPolyTime_detVerifyCheck sys)
    (fun caller c acc req => detBindingSignWord sys caller.1.1 caller.2.2 c.1 c.2 acc req)
    ?_ signBound (by growth_poly) ?_
    (detCommitmentBindingReductionWord sys com A)
    (eval_detCommitmentBindingReductionWord_eq_handler sys com A)
  · have hro := isPPTOn_lookupOrSampleWord
    have hinv := isPPTOn_lazyInvertWord sys
    dsimp only [detBindingSignWord, bindingCallerEnc, AnonymousToken.encParamInput]
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) (by ppt)
  · rintro ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩ ⟨roCache, invCache⟩ accepted req out ⟨ro', inv'⟩ acc' hinv hsupp
    dsimp only at hinv
    set K := (encProd bindingCallerEnc AnonymousToken.Conservation.encWordRequest
      (((n, ck), (pk, sk)), req)).length + sys.targetLen n
    have hK : n ≤ K ∧ sk.length ≤ K ∧
        (AnonymousToken.Conservation.encWordRequest req).length ≤ K ∧ sys.targetLen n ≤ K := by
      dsimp only [K, bindingCallerEnc, AnonymousToken.encParamInput]
      enc_len
    have htag := (wordTag_signedMessage_len_le req).trans (by omega : _ ≤ 2 * K + 1)
    have hInvOf : ∀ y : List Bool, y.length ≤ sys.targetLen n →
        ∀ xOpt ∈ (sys.invert n sk y).eval.support,
          (encSilentOption encBits xOpt).length ≤ cInv * (6 * K + 10) ^ dInv :=
      fun y hy xOpt hx => (hInvB (n, sk, y) xOpt hx).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))
    supp_cases hsupp [detBindingSignWord, Prod.exists]
    rcases lookupOrSampleWord_support hinv ‹_› with ⟨hyL, hroInv, hroL⟩
    have hinvL := lazyInvertWord_support (hInvOf _ hyL) ‹_›
    refine ⟨hroInv, ?_, rfl⟩
    dsimp only [cacheEnc, signBound]
    rw [length_encProd, length_encProd]
    dsimp only
    omega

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
  let cacheEnc : List (List Bool × List Bool) ↪ List Bool := encList (encProd encBits encBits)
  obtain ⟨cS, dS, hSB⟩ := hsaltLen.polyBounded_length.exists_le
  let signBound (K : ℕ) : ℕ := 32 * (K + cS * (K + 1) ^ dS + 8)
  refine isPPT_bindingReductionWordOf cacheEnc sys hcom A hA [] id (fun _ r => r)
    (fun _ _ h => by cases h) (by fun_prop) (by fun_prop) (fun _ _ => rfl) 1
    (fun _ _ _ h => by
      dsimp only [cacheEnc, id] at h ⊢
      simpa only [one_mul] using h)
    (saltedVerifyQuery saltLen) (computableInPolyTime_saltedVerifyQuery hsaltLen)
    (saltedVerifyCheck sys saltLen) (computableInPolyTime_saltedVerifyCheck sys hsaltLen)
    (fun caller ro acc req =>
      saltedBindingSignWord sys (saltLen caller.1.1) caller.1.1 caller.2.2 ro acc req)
    ?_ signBound (by growth_poly) ?_
    (saltedCommitmentBindingReductionWord sys saltLen com A)
    (eval_saltedCommitmentBindingReductionWord_eq_handler sys saltLen com A)
  · have hro := isPPTOn_lookupOrSampleWord
    dsimp only [bindingCallerEnc, AnonymousToken.encParamInput]
    realize_ppt [saltedBindingSignWord]
  · rintro ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩ roCache accepted req out ro' acc' hinv hsupp
    dsimp only [id] at hinv
    set K := (encProd bindingCallerEnc AnonymousToken.Conservation.encWordRequest
      (((n, ck), (pk, sk)), req)).length + sys.targetLen n
    have hK : n ≤ K ∧ (AnonymousToken.Conservation.encWordRequest req).length ≤ K ∧
        sys.targetLen n ≤ K := by
      dsimp only [K, bindingCallerEnc, AnonymousToken.encParamInput]
      enc_len
    have hsLen : saltLen n ≤ cS * (K + 1) ^ dS := by
      have h := hSB n
      simp only [encUnary_apply, List.length_replicate] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have htag := (wordTag_signedMessage_len_le req).trans (by omega : _ ≤ 2 * K + 1)
    supp_cases hsupp [saltedBindingSignWord, Prod.exists, BitString.eval_sampleList,
      BitString.mem_support_uniformList_iff]
    rcases lookupOrSampleWord_support hinv ‹_› with ⟨_, hroInv, hroL⟩
    refine ⟨hroInv, ?_, rfl⟩
    rw [length_encProd] at hroL
    dsimp only [cacheEnc, signBound, encBits_apply, id] at hroL ⊢
    omega

end Cslib.Crypto.UOV.HashAndSign
