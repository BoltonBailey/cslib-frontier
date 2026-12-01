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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
-- `import all`: reads unexposed `ACTMQ.clawReduction` and private `clawReductionHandler` /
-- `stepValidClaim` in exact `PMF` law equality proofs (`eval_clawReductionRunWord_eq`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time reduction witnesses for VOLE-ACT-MQ credit conservation

This module certifies the reduction components of
`Cslib.Crypto.AnonymousToken.ACTMQ` (`CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`) in
the uniform strict-PPT / oracle-PPT word calculus (tracked under #7068):

* `Cslib.Crypto.AnonymousToken.ACTMQ.rangeBoundedAdversaryWord` (`ACTMQ.rangeBoundedAdversary`):
  enforces `(V4)` range checks `requestInRange (bound n)` with binary `encNat` bounds and
  truncated oracle replies `List.take (replyBound n (keys.length + req.2.length) + 1)`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.clawReductionWord` (`ACTMQ.clawReduction`): uniform strict
  oracle-PPT structured-target one-more claw reduction outputting encoded `WordClawClaim` lists.
* `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionReductionWord` (`ACTMQ.gCollisionReduction`) and
  `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionFinderWord`: uniform strict-PPT `G`-collision
  extractor targeting `CollisionResistantFor`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.WordActMQOps.actNoteForgerWord`: uniform strict oracle-PPT
  ACT-MQ instantiation of `Conservation.noteForger` with `isOraclePPTOn_actNoteForgerWord` and
  `WordActMQOps.eval_runExtracted_actNoteForgerWord_eq`.

As in `PolyTime` and `RandomTargetPolyTime`, word-level adversaries emit arbitrary bit strings
processed by total decoders (`WordClawAdversary.toTyped` via `wordPairDecoder`,
`wordClawClaimListDecoder`, and `decMsg`; `toActTyped` via `Conservation.wordRequestDecoder` and
`Decoder.pair decMsg decTail`), rather than rejecting non-codeword syntax under a `PartialDecoder`.
Combining the novel word-level assumption `WordStructuredClawUnforgeable` with standard
setup-parameterized `CollisionResistantFor` (`CollisionResistant.lean`, `[BonehShoup2023]`
Section 8.1.1) via `WordActMQOps.actMQConservationWordGame_succProbability_le` yields asymptotic
`(V4)` range-bounded VOLE-ACT-MQ credit conservation in
`negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable` (built over
`ACTMQ.actMQConservation_succProbability_le` while preserving finite-field `Set.InjOn` support
without global `Function.Injective`).
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

@[expose] public section

/-! ### Encodings, total decoders, and word claw game -/

section Encodings

/-- Word-level structured claw claim `(message, opening, preimage)`. -/
structure WordClawClaim where
  /-- Encoded semantic message bit string. -/
  message : List Bool
  /-- Commitment opening bit string. -/
  opening : List Bool
  /-- Candidate signature / preimage bit string. -/
  preimage : List Bool
  deriving DecidableEq

/-- Encode a `WordClawClaim` with bit-string fields (same layout as
`encPair encBits (encPair encBits encBits)`). -/
enc_structure encWordClawClaim : WordClawClaim where
  message : encBits, opening : encBits, preimage : encBits

attribute [fun_prop] encWordClawClaim_message_polyTime encWordClawClaim_opening_polyTime
  encWordClawClaim_preimage_polyTime encWordClawClaim_mk_polyTime

/-- Encode a list of word-level claw claims. -/
abbrev encWordClawClaimList : List WordClawClaim ↪ List Bool :=
  encList encWordClawClaim

/-- Encoding of a triple of bit strings `(w₀, w₁, w₂)`. -/
abbrev encWordTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

end Encodings

/-- Total decoder for `encWordClawClaim`. -/
def wordClawClaimDecoder : Decoder encWordClawClaim :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (m, r, sig) => ⟨m, r, sig⟩)
    (fun c => (c.message, c.opening, c.preimage))
    (fun _ => rfl)
    (fun (m, r, sig) => (encWordClawClaim_apply ⟨m, r, sig⟩).symm)

/-- Total decoder for `encWordClawClaimList`, parsing any bit string via `Decoder.list`. -/
def wordClawClaimListDecoder : Decoder encWordClawClaimList :=
  Decoder.list wordClawClaimDecoder

/-- Lift a `WordSignatureScheme` at parameter `n` along `encT : Target → List Bool` to a typed
`Signature.Scheme` signing encoded targets. -/
def targetScheme (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) Target (List Bool) where
  keyGen := S.keyGen n
  sign sk tgt := S.sign sk (encT tgt)
  verify pk tgt sig := S.verify pk (encT tgt) sig

@[simp] theorem targetScheme_keyGen (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).keyGen = S.keyGen n := rfl

@[simp] theorem targetScheme_sign (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).sign = fun sk tgt => S.sign sk (encT tgt) := rfl

@[simp] theorem targetScheme_verify (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).verify = fun pk tgt sig => S.verify pk (encT tgt) sig := rfl

/-- Any `targetScheme` lifted from a `WordSignatureScheme` satisfies `Signature.Scheme.Correct`. -/
theorem targetScheme_correct (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).Correct :=
  fun ⟨pk, sk⟩ hkeys tgt sig hsig => S.verify_sign n pk sk hkeys (encT tgt) sig hsig

/-- A word-level adversary in the structured-target one-more claw game: given
`encWordPair (spk, paramWord)`, queries `encWordPair (mWord, opening)` and returns an encoded
`encWordClawClaimList`. -/
abbrev WordClawAdversary := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- Interpret a word-level claw adversary as a typed `ACTMQ.ClawAdversary` at `(n, paramWord)` by
processing every query through `wordPairDecoder` and `decM` and every output through
`wordClawClaimListDecoder` and `decM` (total decoding rather than rejecting non-codewords under
a `PartialDecoder`). -/
def WordClawAdversary.toTyped {Message : Type} {encM : Message ↪ List Bool}
    (decM : Decoder encM) (C : WordClawAdversary) (n : ℕ) (paramWord : List Bool) :
    ClawAdversary (List Bool) Message (List Bool) (List Bool) :=
  fun pk =>
    (fun out => (wordClawClaimListDecoder.decode out).map fun c =>
      (⟨decM.decode c.message, c.opening, c.preimage⟩ :
        ClawClaim Message (List Bool) (List Bool))) <$>
      ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          let q := wordPairDecoder.decode req.2
          ProbOracleComp.query (decM.decode q.1, q.2))
        (C n (encWordPair (pk, paramWord)))

/-- Word-level structured-target one-more claw game under parameter setup `setup`, target encoding
`encPair (encMsg d) (encTail d)`, and total decoders `decMsg d` and `wordClawClaimListDecoder`. -/
noncomputable def clawWordGame {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (S : WordSignatureScheme)
    (Message Tail : Param → Type)
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (encMsg : ∀ d, Message d ↪ List Bool) (decMsg : ∀ d, Decoder (encMsg d))
    (encTail : ∀ d, Tail d ↪ List Bool)
    (J : ∀ d, Message d → List Bool → Message d × Tail d)
    (C : WordClawAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    clawExperiment
      (targetScheme S (encPair (encMsg d) (encTail d)) n)
      (J d)
      (C.toTyped (decMsg d) n (encParam d))

/-- Word-level structured-target one-more claw-freeness (novel to this library; closest sources
[BouillaguetEtAl2025], Appendix A, Definition 12, p. 38, and [VOLEACT2026], `#proof-status` and
`#mq-zero-opening-forgery`). Differs from Definition 12 in six respects:
1. the oracle answers only structured `(m, r)` queries on `J d m r` rather than arbitrary targets
   (a weaker adversary);
2. the budget counts distinct `J`-targets queried (`queriedTargets.dedup.length < claims.length`),
   stronger under randomized signers and required by `clawReduction`;
3. output distinctness requires pairwise distinct `J`-targets (`claimTargets.Nodup`);
4. adversaries run in the uniform strict oracle-PPT class `IsOraclePPT encBits` over public
   inputs `encWordPair (spk, encParam d)` rather than non-uniform PPT;
5. queries and claim lists are processed by the total decoders `wordPairDecoder`,
   `wordClawClaimListDecoder`, and `decMsg d` rather than rejecting non-codewords under a
   `PartialDecoder`; and
6. `setup : ℕ → PMF Param` is an arbitrary `PMF Param` family rather than an efficiently samplable
   parameter generator.

Plausibility: in any accepting `ACTMQ.clawAccept` run, `claimTargets` are pairwise distinct and
satisfy `queriedTargets.dedup.length < claims.length = claimTargets.length`, so at least one
verified claim target was never queried to the signing oracle (an ordinary EUF-CMA forgery). Hence
`WordStructuredClawUnforgeable` follows from `EUF-CMA` of `S` on encoded targets whenever `setup`
is efficiently samplable and `J` is word-computable; it is stated separately because raw MQ
trapdoor signers (such as UOV without hashing/salting) are not `EUF-CMA` on raw targets.

No implication to or from [BouillaguetEtAl2025] Definition 12 is established here. It is falsified
on the word-level game by echo signing
(`AnonymousTokenACTMQPolyTime.not_wordStructuredClawUnforgeable_echoSigScheme`); for the typed
`clawExperiment` (without a running-time certificate), `ACTMQ.zeroOpeningClawAttack` constructs an
attack whenever `F 0 = 0`, the verifier accepts homogeneously quadratic-rescaled signatures, and two
scalars with distinct squares exist. -/
def WordStructuredClawUnforgeable {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (S : WordSignatureScheme)
    (Message Tail : Param → Type)
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (encMsg : ∀ d, Message d ↪ List Bool) (decMsg : ∀ d, Decoder (encMsg d))
    (encTail : ∀ d, Tail d ↪ List Bool)
    (J : ∀ d, Message d → List Bool → Message d × Tail d) : Prop :=
  Game.Indistinguishable
    (clawWordGame encParam setup S Message Tail encMsg decMsg encTail J)
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

/-- Map the commitment field (`issue.commitment` / `spend.changeCommitment`) of a conservation
request. -/
def requestMapCommitment {Nullifier Context Opening C₁ C₂ Sig : Type}
    (f : C₁ → C₂) :
    Conservation.Request Nullifier Context Opening C₁ Sig →
      Conservation.Request Nullifier Context Opening C₂ Sig
  | .issue req => .issue ⟨req.ctx, req.amount, f req.commitment, req.nullifier, req.opening⟩
  | .spend req => .spend
      ⟨req.ctx, req.nullifier, req.debit, req.refund, f req.changeCommitment,
        req.oldCredit, req.oldOpening, req.oldRefund, req.signature,
        req.newNullifier, req.newCredit, req.newOpening⟩

@[simp] theorem requestMapCommitment_requestInRange {Nullifier Context Opening C₁ C₂ Sig : Type}
    (f : C₁ → C₂) (bound : ℕ)
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    requestInRange bound (requestMapCommitment f req) = requestInRange bound req := by
  cases req <;> rfl

/-- Interpret a `Conservation.WordExtractedAdversary` with typed `(Message × Tail)` commitments at
`(n, paramWord)` by processing requests through `Conservation.wordRequestDecoder` and
`Decoder.pair decM decT` (total decoding rather than rejecting non-codewords under a
`PartialDecoder`). -/
def toActTyped {Message Tail : Type}
    {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    (decM : Decoder encM) (decT : Decoder encT)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (paramWord : List Bool) :
    Conservation.ExtractedAdversary (List Bool) (List Bool) (List Bool) (Message × Tail)
      (List Bool) (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        encOption encBits <$> ProbOracleComp.query
          (requestMapCommitment (Decoder.pair decM decT).decode
            (Conservation.wordRequestDecoder.decode req.2)))
      (A n (encWordPair (spk, paramWord)))

/-! ### Reduction 1: `rangeBoundedAdversaryWord` -/

/-- Uniform word-level realization of `ACTMQ.rangeBoundedAdversary`: decodes each `Request` word
via `Conservation.wordRequestDecoder`, checks `requestInRange (bound n)` against binary `bound n`,
returns `encOption encBits none` immediately when out of range, and otherwise forwards the query
with reply truncation `replyBound n (keys.length + req.2.length) + 1`. -/
def rangeBoundedAdversaryWord (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) : Conservation.WordExtractedAdversary :=
  fun n keys =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        if requestInRange (bound n) (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound n (keys.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encOption encBits none))
      (A n keys)

private theorem computableInPolyTime_requestInRange :
    ComputableInPolyTime
      (fun p : ℕ × Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) =>
        requestInRange p.1 p.2)
      (encPair encNat Conservation.encWordRequest) encBool := by
  let encE := encPair encNat Conservation.encWordRequest
  let ETy := ℕ × Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
  have hfst := ComputableInPolyTime.fst encNat Conservation.encWordRequest
  have hsnd := ComputableInPolyTime.snd encNat Conservation.encWordRequest
  have hi : ComputableInPolyTime
      (fun q : ETy × Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        decide (q.2.amount < q.1.1 ∧ 0 < q.1.1))
      (encPair encE Conservation.encIssueRequest) encBool := by
    have hq1 := ComputableInPolyTime.fst encE Conservation.encIssueRequest
    have hq2 := ComputableInPolyTime.snd encE Conservation.encIssueRequest
    have hb := hfst.comp hq1
    have h1 := ComputableInPolyTime.binary_lt' (Conservation.encIssueRequest_amount_polyTime hq2) hb
    have h2 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hb
    exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun q =>
      congrArg encBool (Bool.decide_and _ _).symm
  have hs : ComputableInPolyTime
      (fun q : ETy × Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) =>
        decide (q.2.oldCredit < q.1.1 ∧ q.2.oldRefund < q.1.1 ∧
          q.2.newCredit < q.1.1 ∧ q.2.refund < q.1.1 ∧ q.2.debit < q.1.1))
      (encPair encE Conservation.encSpendRequest) encBool := by
    have hq1 := ComputableInPolyTime.fst encE Conservation.encSpendRequest
    have hq2 := ComputableInPolyTime.snd encE Conservation.encSpendRequest
    have hb := hfst.comp hq1
    have h1 := ComputableInPolyTime.binary_lt'
      (Conservation.encSpendRequest_oldCredit_polyTime hq2) hb
    have h2 := ComputableInPolyTime.binary_lt'
      (Conservation.encSpendRequest_oldRefund_polyTime hq2) hb
    have h3 := ComputableInPolyTime.binary_lt'
      (Conservation.encSpendRequest_newCredit_polyTime hq2) hb
    have h4 := ComputableInPolyTime.binary_lt'
      (Conservation.encSpendRequest_refund_polyTime hq2) hb
    have h5 := ComputableInPolyTime.binary_lt'
      (Conservation.encSpendRequest_debit_polyTime hq2) hb
    have hand45 := ComputableInPolyTime.bool_and.comp (h4.prod h5)
    have hand345 := ComputableInPolyTime.bool_and.comp (h3.prod hand45)
    have hand2345 := ComputableInPolyTime.bool_and.comp (h2.prod hand345)
    have hand12345 := ComputableInPolyTime.bool_and.comp (h1.prod hand2345)
    exact hand12345.of_enc_eq fun q => by
      simp only [Bool.decide_and]
      rfl
  exact Conservation.computableInPolyTime_requestElim
    (fun p i => decide (i.amount < p.1 ∧ 0 < p.1))
    (fun p s => decide (s.oldCredit < p.1 ∧ s.oldRefund < p.1 ∧
      s.newCredit < p.1 ∧ s.refund < p.1 ∧ s.debit < p.1))
    hsnd hi hs fun p => by cases p.2 <;> rfl

/-- `rangeBoundedAdversaryWord` is uniform strict oracle PPT whenever `replyBound` (unary), binary
`bound` (`encNat`), and `A` are polynomial-time. -/
theorem isOraclePPT_rangeBoundedAdversaryWord
    {replyBound : ℕ → ℕ → ℕ}
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (rangeBoundedAdversaryWord replyBound bound A) := by
  let encP := encPair encUnary encBits
  let encReq := encPair (encFinEnum Unit) encBits
  let encH := encPair encP encReq
  have hp := ComputableInPolyTime.fst encP encReq
  have hq := ComputableInPolyTime.snd encP encReq
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (Unit × List Bool) =>
        requestInRange (bound x.1.1) (Conservation.wordRequestDecoder.decode x.2.2))
      encH encBool :=
    computableInPolyTime_requestInRange.comp
      ((hbound.comp hp.fst').prod
        (Conservation.wordRequestDecoder.computableInPolyTime.comp hq.snd'))
  have hlim : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (Unit × List Bool) =>
        replyBound x.1.1 (x.1.2.length + x.2.2.length) + 1)
      encH encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hreplyBound.comp (hp.fst'.prod (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hp.snd').prod
          (ComputableInPolyTime.length_bits.comp hq.snd'))))).prod
        (ComputableInPolyTime.const 1))
  have hqt : IsOraclePPTOn encH encBits
      (fun x : (ℕ × List Bool) × (Unit × List Bool) =>
        List.take (replyBound x.1.1 (x.1.2.length + x.2.2.length) + 1) <$>
          ProbOracleComp.query x.2) := by
    have h := IsOraclePPTOn.query_take (input := encH) () hq.snd' hlim
    convert h using 1
  have hhandler : IsOraclePPTOn encH encBits
      (fun x : (ℕ × List Bool) × (Unit × List Bool) =>
        if requestInRange (bound x.1.1) (Conservation.wordRequestDecoder.decode x.2.2) then
          List.take (replyBound x.1.1 (x.1.2.length + x.2.2.length) + 1) <$>
            ProbOracleComp.query x.2
        else
          pure (encOption encBits none)) :=
    IsOraclePPTOn.cond hcond hqt
      (ComputableInPolyTime.const (encOption encBits none)).isOraclePPTOn
  have hres : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => replyBound p.1.1 (p.1.2.length + p.2.length) + 1)
      (encPair encP encBits) encUnary :=
    hlim.comp ((ComputableInPolyTime.fst encP encBits).prod
      ((ComputableInPolyTime.const ()).prod (ComputableInPolyTime.snd encP encBits)))
  have hinterp := hA.on.interpret_preprocess_open'
    (operationEncoding := encFinEnum Unit)
    (handler := fun (p : ℕ × List Bool) (req : Unit × List Bool) =>
      if requestInRange (bound p.1) (Conservation.wordRequestDecoder.decode req.2) then
        List.take (replyBound p.1 (p.2.length + req.2.length) + 1) <$> ProbOracleComp.query req
      else
        pure (encOption encBits none))
    (prepare := fun p => p)
    (resources := fun p w => replyBound p.1 (p.2.length + w.length) + 1)
    ComputableInPolyTime.id' hhandler hres fun p req reply hreply => by
      split_ifs at hreply
      · obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        exact List.length_take_le _ _
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hreply
        have hlen0 : (encOption encBits none).length ≤ 1 := by simp [encOption]
        exact hlen0.trans (Nat.le_add_left _ _)
  refine (hinterp.congr fun a State oracle s => ?_).isOraclePPT
  simp only [rangeBoundedAdversaryWord, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]

end

public section

/-! ### Reduction 2: `clawReductionWord` -/

/-- Accumulated list of verified word-level structured claw claims. -/
private abbrev ClawStateAcc := List WordClawClaim

private abbrev encClawCall :
    (ℕ × List Bool) × (Unit × List Bool) × ClawStateAcc ↪ List Bool :=
  encHandlerCall encParamInput (encFinEnum Unit) encWordClawClaimList

private abbrev encClawReply : (List Bool × ClawStateAcc) ↪ List Bool :=
  encPair encBits encWordClawClaimList

/-- Stateful query handler of `clawReductionWord`: decodes each `Payload M' (List Bool)` request,
embeds `payload.message` via `embedWord`, queries the claw oracle at `(mWord, payload.opening)` with
`sigBound`-truncation, and records verified distinct-target `WordClawClaim`s. -/
private def clawReductionHandlerWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool) (acc : ClawStateAcc) :
    WordOracleComp Unit (List Bool × ClawStateAcc) :=
  let (spk, paramWord) := wordPairDecoder.decode keys
  let payload := (payloadDecoderOf D).decode req.2
  let mWord := embedWord paramWord payload.message
  let y := targetWord paramWord mWord payload.opening
  do
    let sig ← List.take (sigBound n y.length) <$>
      ProbOracleComp.query ((), encWordPair (mWord, payload.opening))
    let acc' :=
      if S.verify spk y sig &&
          !(acc.map fun c => targetWord paramWord c.message c.opening).contains y then
        acc ++ [⟨mWord, payload.opening, sig⟩]
      else
        acc
    return (sig, acc')

/-- Execution phase of `clawReductionWord`, running `B` under `clawReductionHandlerWord`. -/
private def clawReductionRunWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (B : WordExtractedForgerOf M') (n : ℕ) (keys : List Bool) :
    WordOracleComp Unit (Token M' (List Bool) (List Bool) × ClawStateAcc) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (clawReductionHandlerWord D S sigBound targetWord embedWord n keys))
    (B n keys)).run []

/-- Uniform word-level realization of `ACTMQ.clawReduction`: executes `B` against the claw oracle
and prepends the final output token as a `WordClawClaim` when it verifies on an unlogged `J`-target,
returning `encWordClawClaimList []` otherwise. -/
def clawReductionWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (B : WordExtractedForgerOf M') : WordClawAdversary :=
  fun n keys =>
    (fun (tok, logged) =>
      let (spk, paramWord) := wordPairDecoder.decode keys
      let mOut := embedWord paramWord tok.payload.message
      let yOut := targetWord paramWord mOut tok.payload.opening
      if S.verify spk yOut tok.signature &&
          !(logged.map fun c => targetWord paramWord c.message c.opening).contains yOut then
        encWordClawClaimList (⟨mOut, tok.payload.opening, tok.signature⟩ :: logged)
      else
        encWordClawClaimList []) <$>
      clawReductionRunWord D S sigBound targetWord embedWord B n keys

end

@[expose] public section

private theorem match_triple_assoc_eq {α β γ : Type} :
    (fun x : α × β × γ => match x with | (a, b, c) => ((a, b), c)) =
      fun x => ((x.1, x.2.1), x.2.2) :=
  funext fun ⟨_, _, _⟩ => rfl

private theorem match_pair_assoc_eq {α β γ : Type} :
    (fun x : (α × β) × γ => match x with | ((a, b), c) => (a, b, c)) =
      fun x => (x.1.1, x.1.2, x.2) :=
  funext fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem computableInPolyTime_targetContains {α : Type} {encα : α ↪ List Bool}
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {param : α → List Bool} (hparam : ComputableInPolyTime param encα encBits)
    {acc : α → List WordClawClaim}
    (hacc : ComputableInPolyTime acc encα encWordClawClaimList)
    {y : α → List Bool} (hy : ComputableInPolyTime y encα encBits) :
    ComputableInPolyTime
      (fun q : α =>
        (acc q |>.map fun c => targetWord (param q) c.message c.opening).contains (y q))
      encα encBool := by
  have ha := ComputableInPolyTime.fst encBits encWordClawClaim
  have hc := ComputableInPolyTime.snd encBits encWordClawClaim
  have hbody := htarget.comp
    (ha.prod ((encWordClawClaim_message_polyTime hc).prod
      (encWordClawClaim_opening_polyTime hc)))
  have hmap := ComputableInPolyTime.mapWith hbody hparam hacc
  exact (ComputableInPolyTime.decide_mem hmap hy).of_enc_eq fun q => by simp

private theorem isOraclePPTOn_clawReductionHandlerWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encPair encBits encM') encBits) :
    IsOraclePPTOn encClawCall encClawReply
      (fun ⟨caller, req, acc⟩ =>
        clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2 req acc) := by
  let CallTy := (ℕ × List Bool) × (Unit × List Bool) × ClawStateAcc
  have hfst := ComputableInPolyTime.fst encParamInput
    (encPair (encPair (encFinEnum Unit) encBits) encWordClawClaimList)
  have hsnd := ComputableInPolyTime.snd encParamInput
    (encPair (encPair (encFinEnum Unit) encBits) encWordClawClaimList)
  have hn := hfst.fst'
  have hkeys := wordPairDecoder.computableInPolyTime.comp hfst.snd'
  have hspk := hkeys.fst'
  have hparam := hkeys.snd'
  have hpay := (payloadDecoderOf D).computableInPolyTime.comp hsnd.fst'.snd'
  have hm := hembed.comp (hparam.prod (encPayloadOf_message_polyTime encM' hpay))
  have ho := encPayloadOf_opening_polyTime encM' hpay
  have hy := htarget.comp (hparam.prod (hm.prod ho))
  have hqWord := ComputableInPolyTime.encoding_comp (hm.prod ho)
  have hlim := hsigBound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hy))
  have hquery := IsOraclePPTOn.query_take () hqWord hlim
  have hq1 := ComputableInPolyTime.fst encClawCall encBits
  have hsig := ComputableInPolyTime.snd encClawCall encBits
  have hparam1 := hparam.comp hq1
  have hy1 := hy.comp hq1
  have hacc1 := hsnd.snd'.comp hq1
  have hver := S.computableInPolyTime_verify_comp (hspk.comp hq1) hy1 hsig
  have hmem := computableInPolyTime_targetContains htarget hparam1 hacc1 hy1
  have hcond :=
    ComputableInPolyTime.bool_and.comp (hver.prod (ComputableInPolyTime.bool_not.comp hmem))
  have hnewAcc : ComputableInPolyTime
      (fun q : CallTy × List Bool =>
        let acc := q.1.2.2
        let mWord := embedWord (wordPairDecoder.decode q.1.1.2).2
          ((payloadDecoderOf D).decode q.1.2.1.2).message
        let openW := ((payloadDecoderOf D).decode q.1.2.1.2).opening
        acc ++ [⟨mWord, openW, q.2⟩])
      (encPair encClawCall encBits) encWordClawClaimList :=
    (ComputableInPolyTime.listAppend encWordClawClaim).comp
      (hacc1.prod ((ComputableInPolyTime.cons encWordClawClaim).comp
        ((encWordClawClaim_mk_polyTime (hm.comp hq1) (ho.comp hq1) hsig).prod
          (ComputableInPolyTime.const []))))
  have haccOut := ComputableInPolyTime.ite hcond hnewAcc hacc1
  have hpost : ComputableInPolyTime
      (fun q : CallTy × List Bool =>
        let (spk, paramWord) := wordPairDecoder.decode q.1.1.2
        let payload := (payloadDecoderOf D).decode q.1.2.1.2
        let mWord := embedWord paramWord payload.message
        let y := targetWord paramWord mWord payload.opening
        let acc' :=
          if S.verify spk y q.2 &&
              !(q.1.2.2.map fun c => targetWord paramWord c.message c.opening).contains y then
            q.1.2.2 ++ [⟨mWord, payload.opening, q.2⟩]
          else
            q.1.2.2
        (q.2, acc'))
      (encPair encClawCall encBits) encClawReply :=
    hsig.prod haccOut
  simpa only [clawReductionHandlerWord, bind_pure_comp, Function.comp_def] using
    hquery.map_with hpost

private theorem mem_support_clawReductionHandlerWord_length_le
    {M' : Type} {encM' : M' ↪ List Bool} (D : Decoder encM') (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ}
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    {embedWord : List Bool → M' → List Bool}
    {kc kd pc pd dc dd mc md tc td sc sd : ℕ}
    (hk : ∀ w : List Bool, (wordPairDecoder.decode w).2.length ≤ kc * (w.length + 1) ^ kd)
    (hp : ∀ w : List Bool, ((payloadDecoderOf D).decode w).opening.length ≤
      pc * (w.length + 1) ^ pd)
    (hd : ∀ w : List Bool, (encM' ((payloadDecoderOf D).decode w).message).length ≤
      dc * (w.length + 1) ^ dd)
    (hm : ∀ q : List Bool × M', (embedWord q.1 q.2).length ≤
      mc * ((encPair encBits encM' q).length + 1) ^ md)
    (ht : ∀ q : List Bool × List Bool × List Bool, (targetWord q.1 q.2.1 q.2.2).length ≤
      tc * ((encPair encBits (encPair encBits encBits) q).length + 1) ^ td)
    (hs : ∀ q : ℕ × ℕ, sigBound q.1 q.2 ≤ sc * (2 * q.1 + q.2 + 3) ^ sd)
    (caller : ℕ × List Bool) (req : Unit × List Bool) (acc : ClawStateAcc)
    (res : List Bool × ClawStateAcc)
    (hres : res ∈ (clawReductionHandlerWord D S sigBound targetWord embedWord
      caller.1 caller.2 req acc).support) :
    (encWordClawClaimList res.2).length ≤
      (encWordClawClaimList acc).length +
        let B := (encPair encParamInput encBits (caller, req.2)).length
        let pkB := kc * (B + 1) ^ kd
        let opB := pc * (B + 1) ^ pd
        let m'B := dc * (B + 1) ^ dd
        let mB := mc * (2 * pkB + m'B + 2) ^ md
        let yB := tc * (2 * pkB + 2 * mB + opB + 4) ^ td
        let sigB := sc * (2 * B + yB + 3) ^ sd
        2 * (2 * mB + 2 * opB + sigB + 2) + 2 := by
  dsimp only [clawReductionHandlerWord] at hres
  simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hres
  obtain ⟨sig, hsig, rfl⟩ := by
    simpa only [OracleComp.supportWith_pure, Set.mem_singleton_iff] using hres
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
  let B := (encPair encParamInput encBits (caller, req.2)).length
  have hBn : caller.1 ≤ B := by dsimp only [B, encParamInput]; enc_len
  have hBkeys : caller.2.length ≤ B := by dsimp only [B, encParamInput]; enc_len
  have hBreq : req.2.length ≤ B := by dsimp only [B]; enc_len
  set p := wordPairDecoder.decode caller.2
  set payload := (payloadDecoderOf D).decode req.2
  have hpLen : p.2.length ≤ kc * (B + 1) ^ kd :=
    (hk caller.2).trans
      (Nat.mul_le_mul_left kc (Nat.pow_le_pow_left (Nat.add_le_add_right hBkeys 1) kd))
  have hoLen : payload.opening.length ≤ pc * (B + 1) ^ pd :=
    (hp req.2).trans
      (Nat.mul_le_mul_left pc (Nat.pow_le_pow_left (Nat.add_le_add_right hBreq 1) pd))
  have hm'Len : (encM' payload.message).length ≤ dc * (B + 1) ^ dd :=
    (hd req.2).trans
      (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (Nat.add_le_add_right hBreq 1) dd))
  have hmLen : (embedWord p.2 payload.message).length ≤
      mc * (2 * (kc * (B + 1) ^ kd) + dc * (B + 1) ^ dd + 2) ^ md := by
    have h1 := hm (p.2, payload.message)
    refine h1.trans (Nat.mul_le_mul_left mc (Nat.pow_le_pow_left ?_ md))
    enc_len
  have hyLen : (targetWord p.2 (embedWord p.2 payload.message) payload.opening).length ≤
      tc * (2 * (kc * (B + 1) ^ kd) +
        2 * (mc * (2 * (kc * (B + 1) ^ kd) + dc * (B + 1) ^ dd + 2) ^ md) +
        pc * (B + 1) ^ pd + 4) ^ td := by
    have h1 := ht (p.2, embedWord p.2 payload.message, payload.opening)
    refine h1.trans (Nat.mul_le_mul_left tc (Nat.pow_le_pow_left ?_ td))
    enc_len
  have hsigLen : (List.take (sigBound caller.1
        (targetWord p.2 (embedWord p.2 payload.message) payload.opening).length) raw).length ≤
      sc * (2 * B + tc * (2 * (kc * (B + 1) ^ kd) +
        2 * (mc * (2 * (kc * (B + 1) ^ kd) + dc * (B + 1) ^ dd + 2) ^ md) +
        pc * (B + 1) ^ pd + 4) ^ td + 3) ^ sd := by
    have h1 := (List.length_take_le _ raw).trans (hs (caller.1,
      (targetWord p.2 (embedWord p.2 payload.message) payload.opening).length))
    refine h1.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd))
    omega
  dsimp only
  split_ifs
  · dsimp only [encWordClawClaimList]
    rw [length_encList_append_singleton]
    have hlen : (encWordClawClaim ⟨embedWord p.2 payload.message, payload.opening,
          List.take (sigBound caller.1
            (targetWord p.2 (embedWord p.2 payload.message) payload.opening).length)
            raw⟩).length ≤
        2 * (mc * (2 * (kc * (B + 1) ^ kd) + dc * (B + 1) ^ dd + 2) ^ md) +
          2 * (pc * (B + 1) ^ pd) +
          sc * (2 * B + tc * (2 * (kc * (B + 1) ^ kd) +
            2 * (mc * (2 * (kc * (B + 1) ^ kd) + dc * (B + 1) ^ dd + 2) ^ md) +
            pc * (B + 1) ^ pd + 4) ^ td + 3) ^ sd + 2 := by
      enc_len [encWordClawClaim_apply]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 2 hlen) (by omega)) _
  · exact Nat.le_add_right _ _

private theorem isOraclePPTOn_clawReductionRunWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encPair encBits encM') encBits)
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPTOn encParamInput (encPair (encTokenOf encM') encWordClawClaimList)
      (fun p => clawReductionRunWord D S sigBound targetWord embedWord B p.1 p.2) := by
  have hhandler := isOraclePPTOn_clawReductionHandlerWord D S hsigBound htarget hembed
  obtain ⟨kc, kd, hkb⟩ :=
    (wordPairDecoder.computableInPolyTime.snd').polyBounded_length.exists_le
  have hpayD := (payloadDecoderOf D).computableInPolyTime
  obtain ⟨pc, pd, hpb⟩ := (encPayloadOf_opening_polyTime encM' hpayD).polyBounded_length.exists_le
  obtain ⟨dc, dd, hdb⟩ := (encPayloadOf_message_polyTime encM' hpayD).polyBounded_length.exists_le
  obtain ⟨mc, md, hmb⟩ := hembed.polyBounded_length.exists_le
  obtain ⟨tc, td, htb⟩ := htarget.polyBounded_length.exists_le
  obtain ⟨sc, sd, hsb⟩ := by
    have h := hsigBound.polyBounded_length.exists_le
    simpa only [encUnary_apply, List.length_replicate] using h
  have hsb' (q : ℕ × ℕ) : sigBound q.1 q.2 ≤ sc * (2 * q.1 + q.2 + 3) ^ sd := by
    refine (hsb q).trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd))
    rw [encNatPair, length_encPair, encUnary_apply, encUnary_apply,
      List.length_replicate, List.length_replicate]
    omega
  let polyG (L : ℕ) : ℕ :=
    let pkB := kc * (L + 1) ^ kd
    let opB := pc * (L + 1) ^ pd
    let m'B := dc * (L + 1) ^ dd
    let mB := mc * (2 * pkB + m'B + 2) ^ md
    let yB := tc * (2 * pkB + 2 * mB + opB + 4) ^ td
    let sigB := sc * (2 * L + yB + 3) ^ sd
    2 * (2 * mB + 2 * opB + sigB + 2) + 2
  let growth (caller : ℕ × List Bool) (w : List Bool) : ℕ :=
    polyG (encPair encParamInput encBits (caller, w)).length
  have hgrowth : PolyBounded
      (fun pair : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits pair).length)
      (fun ⟨c, w⟩ => growth c w) := by
    dsimp only [growth, polyG]
    growth_poly
  exact hB.run_interpret_preprocess_open_of_bounded_growth
    (input := encParamInput) (stateEncoding := encWordClawClaimList)
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller =>
      clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2)
    (prepare := fun p => p) (initial := fun _ => []) (growth := growth)
    ComputableInPolyTime.id' hhandler (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial) hgrowth
    fun caller req acc _ res hres =>
      ⟨trivial, mem_support_clawReductionHandlerWord_length_le D S
        (fun w => by simpa only [encBits_apply] using hkb w)
        (fun w => by simpa only [encBits_apply] using hpb w)
        (fun w => by simpa only [encBits_apply] using hdb w)
        hmb htb hsb' caller req acc res hres⟩

/-- `clawReductionWord` is uniform strict oracle PPT whenever `sigBound`, `targetWord`, `embedWord`,
and `B` are efficient. -/
theorem isOraclePPT_clawReductionWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encPair encBits encM') encBits)
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPT encBits (clawReductionWord D S sigBound targetWord embedWord B) := by
  let encOut := encPair (encTokenOf encM') encWordClawClaimList
  let ETy := (ℕ × List Bool) × (Token M' (List Bool) (List Bool) × ClawStateAcc)
  have h1 := ComputableInPolyTime.fst encParamInput encOut
  have h2 := ComputableInPolyTime.snd encParamInput encOut
  have hkeys := wordPairDecoder.computableInPolyTime.comp h1.snd'
  have hspk := hkeys.fst'
  have hparam := hkeys.snd'
  have htok := h2.fst'
  have hlog := h2.snd'
  have hpay := encTokenOf_payload_polyTime encM' htok
  have hm := hembed.comp (hparam.prod (encPayloadOf_message_polyTime encM' hpay))
  have ho := encPayloadOf_opening_polyTime encM' hpay
  have hy := htarget.comp (hparam.prod (hm.prod ho))
  have hsig := encTokenOf_signature_polyTime encM' htok
  have hver := S.computableInPolyTime_verify_comp hspk hy hsig
  have hmem := computableInPolyTime_targetContains htarget hparam hlog hy
  have hcond :=
    ComputableInPolyTime.bool_and.comp (hver.prod (ComputableInPolyTime.bool_not.comp hmem))
  have hcons := (ComputableInPolyTime.cons encWordClawClaim).comp
    ((encWordClawClaim_mk_polyTime hm ho hsig).prod hlog)
  have hite := ComputableInPolyTime.ite hcond hcons (ComputableInPolyTime.const [])
  have hpost : ComputableInPolyTime
      (fun q : ETy =>
        let (spk, paramWord) := wordPairDecoder.decode q.1.2
        let mOut := embedWord paramWord q.2.1.payload.message
        let yOut := targetWord paramWord mOut q.2.1.payload.opening
        if S.verify spk yOut q.2.1.signature &&
            !(q.2.2.map fun c => targetWord paramWord c.message c.opening).contains yOut then
          encWordClawClaimList (⟨mOut, q.2.1.payload.opening, q.2.1.signature⟩ :: q.2.2)
        else
          encWordClawClaimList [])
      (encPair encParamInput encOut) encBits :=
    (ComputableInPolyTime.encoding_comp hite).of_enc_eq fun q => by
      dsimp only [Function.comp_def, encWordClawClaimList]
      split_ifs <;> rfl
  exact ((isOraclePPTOn_clawReductionRunWord D S hsigBound htarget hembed hB).map_with
    hpost).isOraclePPT

private theorem ite_bool_congr {α : Type} {b₁ b₂ : Bool} [Decidable (b₁ = true)]
    [Decidable (b₂ = true)] {t₁ t₂ e₁ e₂ : α} (hb : b₁ = true ↔ b₂ = true)
    (ht : b₂ = true → t₁ = t₂) (he : ¬ b₂ = true → e₁ = e₂) :
    (if b₁ = true then t₁ else e₁) = (if b₂ = true then t₂ else e₂) := by
  by_cases h2 : b₂ = true
  · simp only [hb.mpr h2, h2, ↓reduceIte, ht h2]
  · simp only [mt hb.mp h2, h2, Bool.false_eq_true, ↓reduceIte, he h2]

private theorem eval_clawReductionRunWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord pk sk : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encPair encM encT (J (decM.decode w) r))
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q log =>
          (fun sig =>
            (sig, log ++ [((decM.decode (wordPairDecoder.decode q.2).1,
              (wordPairDecoder.decode q.2).2), sig)])) <$>
            S.sign sk (encPair encM encT
              (J (decM.decode (wordPairDecoder.decode q.2).1)
                (wordPairDecoder.decode q.2).2))))
      (clawReductionRunWord D S sigBound targetWord embedWord B n
        (encWordPair (pk, paramWord)))).run [])).map
      (fun ⟨⟨tok, logged⟩, log⟩ =>
        (⟨tok, logged.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
          ClawClaim Message (List Bool) (List Bool))⟩, log)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q log =>
          (fun r => (r, log ++ [(q, r)])) <$> S.sign sk (encPair encM encT (J q.1 q.2))))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (clawReductionHandler (targetScheme S (encPair encM encT) n) J embed pk))
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n pk)).run [])).run []) := by
  let extOracle :
      (Message × List Bool) →
        StateT (List ((Message × List Bool) × List Bool)) PMF (List Bool) :=
    fun q log => (ProbComp.eval (S.sign sk (encPair encM encT (J q.1 q.2)))).map fun sig =>
      (sig, log ++ [(q, sig)])
  let wordClawOracle :
      Unit × List Bool → StateT (List ((Message × List Bool) × List Bool)) PMF (List Bool) :=
    fun q log =>
      let decQ := wordPairDecoder.decode q.2
      extOracle (decM.decode decQ.1, decQ.2) log
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  dsimp only [clawReductionRunWord, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ProbOracleComp.runWith_interpret_sumHandler]
  simp_rw [match_triple_assoc_eq, match_pair_assoc_eq]
  conv_rhs =>
    arg 2; arg 1; ext q st
    rw [ProbOracleComp.runWith_query]
  dsimp only [StateT.run]
  simp only [ProbComp.eval_map]
  have hsim := ProbOracleComp.runWith_map_state
    (fun (req : Unit × List Bool)
        (st : ClawStateAcc × List ((Message × List Bool) × List Bool)) =>
      (ProbOracleComp.runWith wordClawOracle
        (clawReductionHandlerWord D S sigBound targetWord embedWord n
          (encWordPair (pk, paramWord)) req st.1) st.2).map
        fun p => (p.1.1, p.1.2, p.2))
    (fun (req : Unit × List Bool)
        (st : List (ClawClaim Message (List Bool) (List Bool)) ×
          List ((Message × List Bool) × List Bool)) =>
      (ProbOracleComp.runWith extOracle
        (clawReductionHandler (targetScheme S (encPair encM encT) n) J embed pk
          ((payloadDecoderOf D).decode req.2) st.1) st.2).map
        fun p => (p.1.1, p.1.2, p.2))
    (fun st => (st.1.map fun c =>
      (⟨decM.decode c.message, c.opening, c.preimage⟩ :
        ClawClaim Message (List Bool) (List Bool)), st.2))
    (fun req ⟨acc, ext⟩ => by
      unfold clawReductionHandlerWord clawReductionHandler
      rw [wordPairDecoder.decode_enc]
      dsimp only
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, wordClawOracle, extOracle,
        wordPairDecoder.decode_enc, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_map,
        Function.comp_def, Prod.map, id_eq]
      conv_lhs =>
        arg 1
        simp only [hembedEq, decM.decode_enc]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      have hlen : sig.length ≤ sigBound n (targetWord paramWord
          (embedWord paramWord ((payloadDecoderOf D).decode req.2).message)
          ((payloadDecoderOf D).decode req.2).opening).length := by
        rw [htargetEq, hembedEq, decM.decode_enc]
        exact hbound _ sig hsig
      rw [List.take_of_length_le hlen]
      simp only [stepValidClaim]
      have hmem :
          encPair encM encT (J (embed ((payloadDecoderOf D).decode req.2).message)
              ((payloadDecoderOf D).decode req.2).opening) ∈
            (acc.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
              ClawClaim Message (List Bool) (List Bool))).map
                (fun c => encPair encM encT (J c.message c.opening)) ↔
          J (embed ((payloadDecoderOf D).decode req.2).message)
              ((payloadDecoderOf D).decode req.2).opening ∈
            (acc.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
              ClawClaim Message (List Bool) (List Bool))).map
                fun c => J c.message c.opening := by
        simpa [List.map_map, Function.comp_def] using
          List.mem_map_of_injective (f := encPair encM encT) (encPair encM encT).injective
            (l := (acc.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
              ClawClaim Message (List Bool) (List Bool))).map fun c => J c.message c.opening)
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
      · dsimp only
        rw [apply_ite (List.map fun c : WordClawClaim =>
          ({ message := decM.decode c.message, opening := c.opening, preimage := c.preimage } :
            ClawClaim Message (List Bool) (List Bool)))]
        refine ite_bool_congr ?_ ?_ ?_
        · simp only [htargetEq, hembedEq, decM.decode_enc, targetScheme_verify,
            Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          refine and_congr Iff.rfl (not_congr ?_)
          simpa [List.map_map, Function.comp_def] using hmem
        · intro _
          simp only [List.map_append, List.map_singleton, hembedEq, decM.decode_enc]
        · intro _; rfl
      · simp only [hembedEq, decM.decode_enc])
    (B n (encWordPair (pk, paramWord))) ([], [])
  have hmap := congrArg
    (PMF.map fun p : Token M' (List Bool) (List Bool) ×
        List (ClawClaim Message (List Bool) (List Bool)) ×
        List ((Message × List Bool) × List Bool) =>
      ((p.1, p.2.1), p.2.2))
    hsim
  dsimp only [wordClawOracle, extOracle] at hmap
  simpa only [PMF.map_comp, Function.comp_def, List.map_nil] using hmap

/-- At every `(n, paramWord)`, `(clawReductionWord ... B).toTyped decM n paramWord` has the exact
`PMF` law of `ACTMQ.clawReduction` inside `ACTMQ.runClaw` on `targetScheme S (encPair encM encT) n`
and `WordExtractedForgerOf.toTyped D (B.atKey paramWord) n`. -/
theorem eval_runClaw_clawReductionWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encPair encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (runClaw (targetScheme S (encPair encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (runClaw (targetScheme S (encPair encM encT) n) J
        (clawReduction (targetScheme S (encPair encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [runClaw, targetScheme_keyGen, targetScheme_sign, WordClawAdversary.toTyped,
    clawReductionWord, clawReduction, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbOracleComp.runLog, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_map, ProbOracleComp.runState_map, ProbOracleComp.runState_bind,
    StateT.run_map, StateT.run_bind, ProbComp.eval_map, ProbComp.eval_bind,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_interpret_sumHandler,
    wordPairDecoder.decode_enc]
  have hwordOracle :
      (fun q : Unit × List Bool =>
        ProbOracleComp.runWith
          (fun q state =>
            PMF.map (fun r => (r, state ++ [(q, r)]))
              (ProbComp.eval (S.sign sk (encPair encM encT (J q.1 q.2)))))
          (ProbOracleComp.query
            (decM.decode (wordPairDecoder.decode q.2).1, (wordPairDecoder.decode q.2).2))) =
      (fun q state =>
        PMF.map
          (fun sig =>
            (sig, state ++ [((decM.decode (wordPairDecoder.decode q.2).1,
              (wordPairDecoder.decode q.2).2), sig)]))
          (ProbComp.eval (S.sign sk (encPair encM encT
            (J (decM.decode (wordPairDecoder.decode q.2).1)
              (wordPairDecoder.decode q.2).2))))) :=
    funext fun q => funext fun state => ProbOracleComp.runWith_query _ _ state
  rw [hwordOracle]
  have hrun := eval_clawReductionRunWord_eq D decM S sigBound targetWord embedWord J embed
    n paramWord pk sk hembedEq htargetEq (hbound pk sk hkeys) B
  rw [ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_run_interpret_eq_runWith] at hrun
  simp only [ProbComp.eval_map] at hrun
  rw [← hrun, PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun res _ => ?_
  rcases res with ⟨⟨tok, logged⟩, log⟩
  dsimp only [Function.comp_def, Prod.map, id_eq]
  have hmap_tgt :
      ((logged.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
          ClawClaim Message (List Bool) (List Bool))).map
          (fun c => encPair encM encT (J c.message c.opening))) =
        logged.map fun c => targetWord paramWord c.message c.opening := by
    simp only [List.map_map, Function.comp_def, htargetEq]
  have hmem :
      targetWord paramWord (embedWord paramWord tok.payload.message) tok.payload.opening ∈
          logged.map (fun c => targetWord paramWord c.message c.opening) ↔
        J (embed tok.payload.message) tok.payload.opening ∈
          (logged.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
            ClawClaim Message (List Bool) (List Bool))).map
              fun c => J c.message c.opening := by
    rw [← hmap_tgt, htargetEq, hembedEq, decM.decode_enc]
    simpa [List.map_map, Function.comp_def] using
      List.mem_map_of_injective (f := encPair encM encT) (encPair encM encT).injective
        (l := (logged.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
          ClawClaim Message (List Bool) (List Bool))).map fun c => J c.message c.opening)
  have hrun_ite :
      ∀ (c : Prop) [Decidable c]
        (O : (Message × List Bool) →
          List ((Message × List Bool) × List Bool) →
          PMF (List Bool × List ((Message × List Bool) × List Bool)))
        (t e : ProbOracleComp (fun _ : Message × List Bool => List Bool)
          (List (ClawClaim Message (List Bool) (List Bool))))
        (s : List ((Message × List Bool) × List Bool)),
      ProbOracleComp.runWith O (if c then t else e) s =
        if c then ProbOracleComp.runWith O t s else ProbOracleComp.runWith O e s := by
    intro c _ O t e s; split_ifs <;> rfl
  have hbind_ite :
      ∀ (c : Prop) [Decidable c]
        (d1 d2 : PMF (List (ClawClaim Message (List Bool) (List Bool)) ×
          List ((Message × List Bool) × List Bool)))
        (k : List (ClawClaim Message (List Bool) (List Bool)) ×
            List ((Message × List Bool) × List Bool) →
          PMF (ClawExecution (List Bool) Message (List Bool) (List Bool))),
      (if c then d1 else d2).bind k = if c then d1.bind k else d2.bind k := by
    intro c _ d1 d2 k; split_ifs <;> rfl
  conv_lhs =>
    rw [apply_ite wordClawClaimListDecoder.decode,
      wordClawClaimListDecoder.decode_enc, wordClawClaimListDecoder.decode_enc,
      apply_ite (List.map fun c : WordClawClaim =>
        ({ message := decM.decode c.message, opening := c.opening, preimage := c.preimage } :
          ClawClaim Message (List Bool) (List Bool))),
      List.map_cons, List.map_nil,
      apply_ite (fun cs => PMF.pure ({ publicKey := pk, claims := cs, log := log } :
        ClawExecution (List Bool) Message (List Bool) (List Bool)))]
  conv_rhs =>
    rw [hrun_ite, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure,
      hbind_ite, PMF.pure_bind, PMF.pure_bind]
  refine ite_bool_congr ?_ ?_ ?_
  · simp only [htargetEq, hembedEq, decM.decode_enc, targetScheme_verify,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine and_congr Iff.rfl (not_congr ?_)
    simpa [htargetEq, hembedEq, decM.decode_enc, List.map_map, Function.comp_def] using hmem
  · intro _
    simp only [hembedEq, decM.decode_enc]
  · intro _; rfl

/-- Exact `clawExperiment` `PMF` law equality between `clawReductionWord` and `ACTMQ.clawReduction`.
-/
theorem eval_clawExperiment_clawReductionWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encPair encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (clawExperiment (targetScheme S (encPair encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (clawExperiment (targetScheme S (encPair encM encT) n) J
        (clawReduction (targetScheme S (encPair encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [clawExperiment, ProbComp.eval_map,
    eval_runClaw_clawReductionWord_eq D decM S sigBound targetWord embedWord J embed n paramWord
      hembedEq htargetEq hbound B]

/-! ### Reduction 3: `gCollisionReductionWord` and `CollisionResistantFor` bridge -/

/-- Uniform word-level realization of `ACTMQ.gCollisionReduction`: runs `bindingReductionWord` on
`targetWord` and extracts the opening pair `(w.first.opening, w.second.opening)`. -/
def gCollisionReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) (n : ℕ) (paramWord : List Bool) :
    ProbComp (Option (List Bool × List Bool)) :=
  (fun opt => opt.map fun w => (w.first.opening, w.second.opening)) <$>
    bindingReductionWord S targetWord D B n paramWord

/-- `gCollisionReductionWord` is uniform strict PPT in `(n, paramWord)` whenever `targetWord`
and `B` are efficient. -/
@[program_certificate]
theorem isPPTOn_gCollisionReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn encParamInput (encOption encWordPair)
      (fun p => gCollisionReductionWord S targetWord D B p.1 p.2) := by
  let encOpt := encOption (encBindingWitnessOf encM)
  have h2 := ComputableInPolyTime.snd encParamInput encOpt
  have hw := ComputableInPolyTime.snd (encPair encParamInput encOpt) (encBindingWitnessOf encM)
  have hsome : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Option (BindingWitness Message (List Bool))) ×
          BindingWitness Message (List Bool) =>
        (some (p.2.first.opening, p.2.second.opening) : Option (List Bool × List Bool)))
      (encPair (encPair encParamInput encOpt) (encBindingWitnessOf encM)) (encOption encWordPair) :=
    (ComputableInPolyTime.optionSome encWordPair).comp
      ((encPayloadOf_opening_polyTime encM (encBindingWitnessOf_first_polyTime encM hw)).prod
        (encPayloadOf_opening_polyTime encM (encBindingWitnessOf_second_polyTime encM hw)))
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (ℕ × List Bool) × Option (BindingWitness Message (List Bool)))
        (w : BindingWitness Message (List Bool)) =>
      (some (w.first.opening, w.second.opening) : Option (List Bool × List Bool)))
    h2 (ComputableInPolyTime.const (encOut := encOption encWordPair) none) hsome
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Option (BindingWitness Message (List Bool)) =>
        p.2.map fun w => (w.first.opening, w.second.opening))
      (encPair encParamInput encOpt) (encOption encWordPair) :=
    helim.of_enc_eq fun p => by cases p.2 <;> rfl
  simpa only [gCollisionReductionWord] using
    (isPPTOn_bindingReductionWord S htarget D hB).map_with hmap

private theorem findBindingWitness_encTarget_eq {Message Target : Type} [DecidableEq Target]
    (encT : Target ↪ List Bool) (target : Message → List Bool → Target)
    (payload : Payload Message (List Bool))
    (log : List (Payload Message (List Bool) × List Bool)) :
    findBindingWitness (fun m r => encT (target m r)) payload log =
      findBindingWitness target payload log := by
  simp only [findBindingWitness]
  congr 2
  funext entry
  exact decide_eq_decide.mpr encT.injective.eq_iff

/-- Exact `PMF` law equality between `gCollisionReductionWord` and `ACTMQ.gCollisionReduction` on
`targetScheme S encT n`. -/
theorem eval_gCollisionReductionWord_eq {Message Target : Type} {encM : Message ↪ List Bool}
    [DecidableEq Target]
    (S : WordSignatureScheme) (encT : Target ↪ List Bool)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionReductionWord S targetWord D B n paramWord) =
      ProbComp.eval (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
  simp only [gCollisionReductionWord, gCollisionReduction, bindingReductionWord, bindingReduction,
    ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  rw [show targetWord n paramWord = fun m r => encT (target m r) from
    funext fun m => funext (htargetEq m)]
  simp_rw [findBindingWitness_encTarget_eq encT target]
  have hrun :
      ProbComp.eval (runExtractedWord S targetWord D B n paramWord) =
        ProbComp.eval (runExtracted (targetScheme S encT n) target
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
    simp only [runExtractedWord, runExtracted, targetScheme_keyGen, targetScheme_sign,
      WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.runWith_interpret_sumHandler]
    congr 2
    funext req acc
    rw [ProbOracleComp.runWith_query]
    simp only [htargetEq]
  exact congrArg (PMF.map _) hrun

/-- Exact `gCollisionExperiment` `PMF` law equality for `gCollisionReductionWord`. -/
theorem eval_gCollisionExperiment_gCollisionReductionWord_eq {Message Tail Target : Type}
    {encM : Message ↪ List Bool} [DecidableEq Tail] [DecidableEq Target]
    (S : WordSignatureScheme) (encT : Target ↪ List Bool)
    (G : List Bool → Tail)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionExperiment G (gCollisionReductionWord S targetWord D B n paramWord)) =
      ProbComp.eval (gCollisionExperiment G (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [gCollisionExperiment, ProbComp.eval_map,
    eval_gCollisionReductionWord_eq S encT targetWord D target n paramWord htargetEq B]

/-- Parameterized `CollisionFinderFor` adapter built from `gCollisionReductionWord` by mapping
`none` to `([], [])`. -/
def gCollisionFinderWord {Param : Type} (encParam : Param ↪ List Bool)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) : CollisionFinderFor Param :=
  fun n d => (fun opt => opt.getD ([], [])) <$>
    gCollisionReductionWord S targetWord D B n (encParam d)

/-- `gCollisionFinderWord` is uniform strict PPT in `(n, encParam d)`. -/
@[program_certificate]
theorem isPPTOn_gCollisionFinderWord {Param : Type} {encParam : Param ↪ List Bool}
    (hencParam : ComputableInPolyTime encParam encParam encBits)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn (encPair encUnary encParam) (encPair encBits encBits)
      (fun p => gCollisionFinderWord encParam S targetWord D B p.1 p.2) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × Param => (p.1, encParam p.2))
      (encPair encUnary encParam) encParamInput :=
    (ComputableInPolyTime.fst encUnary encParam).prod
      (hencParam.comp (ComputableInPolyTime.snd encUnary encParam))
  have hgetD : ComputableInPolyTime
      (fun opt : Option (List Bool × List Bool) => opt.getD ([], []))
      (encOption encWordPair) encWordPair :=
    (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option (List Bool × List Bool)) (p : List Bool × List Bool) => p)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const ([], [])) (ComputableInPolyTime.snd _ _)).of_enc_eq
      fun opt => by cases opt <;> rfl
  exact ((isPPTOn_gCollisionReductionWord S htarget D hB).preprocess hprep).map hgetD

/-! ### Section 5: Word-level ACT-MQ primitives, `actNoteForgerWord`, and conservation -/

/-- Word-level computational implementation of VOLE-ACT-MQ cryptographic primitives
`(F, G, encodeState, refundEmbed)` relative to parameter encoding `encParam`, message decoders
`decMsg`, and tail decoders `decTail`. -/
structure WordActMQOps {Param : Type} (encParam : Param ↪ List Bool)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d) where
  /-- Word-level canonicalizer `w ↦ encMsg d ((decMsg d).decode w)`. -/
  canonMsgWord : List Bool → List Bool → List Bool
  /-- Word-level canonicalizer `w ↦ encTail d ((decTail d).decode w)`. -/
  canonTailWord : List Bool → List Bool → List Bool
  /-- Word-level addition `(w₁, w₂) ↦ encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)`. -/
  addMsgWord : List Bool → List Bool → List Bool → List Bool
  /-- Word-level public map `F`: `(paramWord, r) ↦ encMsg d (F d r)`. -/
  fWord : List Bool → List Bool → List Bool
  /-- Word-level binding hash `G`: `(paramWord, r) ↦ encTail d (G d r)`. -/
  gWord : List Bool → List Bool → List Bool
  /-- Word-level state encoder `(paramWord, nf, ctx, t) ↦ encMsg d (encodeState d nf ctx t)`. -/
  encodeStateWord : List Bool → List Bool → List Bool → ℕ → List Bool
  /-- Word-level refund encoder `(paramWord, x) ↦ encMsg d (refundEmbed d x)`. -/
  refundEmbedWord : List Bool → ℕ → List Bool
  canonMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonMsgWord p.1 p.2) (encPair encBits encBits) encBits
  canonTailWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonTailWord p.1 p.2) (encPair encBits encBits) encBits
  addMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => addMsgWord p.1 p.2.1 p.2.2)
    encWordTriple encBits
  fWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => fWord p.1 p.2) (encPair encBits encBits) encBits
  gWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => gWord p.1 p.2) (encPair encBits encBits) encBits
  encodeStateWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × Conservation.ComInput =>
      encodeStateWord p.1 p.2.nullifier p.2.context p.2.credit)
    (encPair encBits Conservation.encComInput) encBits
  refundEmbedWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × ℕ => refundEmbedWord p.1 p.2) (encPair encBits encNat) encBits
  canonMsgWord_eq : ∀ d w,
    canonMsgWord (encParam d) w = encMsg d ((decMsg d).decode w)
  canonTailWord_eq : ∀ d w,
    canonTailWord (encParam d) w = encTail d ((decTail d).decode w)
  addMsgWord_eq : ∀ d w₁ w₂,
    addMsgWord (encParam d) w₁ w₂ = encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)
  fWord_eq : ∀ d r, fWord (encParam d) r = encMsg d (F d r)
  gWord_eq : ∀ d r, gWord (encParam d) r = encTail d (G d r)
  encodeStateWord_eq : ∀ d nf ctx t,
    encodeStateWord (encParam d) nf ctx t = encMsg d (encodeState d nf ctx t)
  refundEmbedWord_eq : ∀ d x,
    refundEmbedWord (encParam d) x = encMsg d (refundEmbed d x)

namespace WordActMQOps

section
variable {Param : Type} {encParam : Param ↪ List Bool}
  {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)

/-- Word-level canonicalizer for `encPair (encMsg d) (encTail d)` commitments decoded via
`Decoder.pair (decMsg d) (decTail d)`. -/
private def canonCommitWord (paramWord cWord : List Bool) : List Bool :=
  let (wM, wT) := wordPairDecoder.decode cWord
  encWordPair (ops.canonMsgWord paramWord wM, ops.canonTailWord paramWord wT)

private theorem canonCommitWord_eq (d : Param) (cWord : List Bool) :
    ops.canonCommitWord (encParam d) cWord =
      encPair (encMsg d) (encTail d) ((Decoder.pair (decMsg d) (decTail d)).decode cWord) := by
  dsimp only [canonCommitWord, wordPairDecoder, Decoder.pair, encWordPair]
  simp only [Decoder.bits, encPair_apply, encBits_apply, ops.canonMsgWord_eq,
    ops.canonTailWord_eq]
  rfl

private theorem canonCommitWord_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => ops.canonCommitWord p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hp := ComputableInPolyTime.fst encBits encBits
  have hw := wordPairDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits)
  have hm := ops.canonMsgWord_polyTime.comp (hp.prod hw.fst')
  have ht := ops.canonTailWord_polyTime.comp (hp.prod hw.snd')
  exact ((ComputableInPolyTime.of_eq (f := encWordPair) (encOut := encBits) fun _ => rfl).comp
    (hm.prod ht)).of_enc_eq fun p => by
      dsimp only [canonCommitWord]
      rfl

/-- Word-level realization of `ACTMQ.actCom`. -/
def comWord (paramWord nf ctx : List Bool) (credit : ℕ) (opening : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord opening)
      (ops.encodeStateWord paramWord nf ctx credit),
     ops.gWord paramWord opening)

theorem comWord_eq (d : Param) (nf ctx : List Bool) (credit : ℕ) (opening : List Bool) :
    ops.comWord (encParam d) nf ctx credit opening =
      encPair (encMsg d) (encTail d)
        (actCom (F d) (G d) (encodeState d) nf ctx credit opening) := by
  simp only [comWord, actCom, encWordPair, encPair_apply, encBits_apply,
    ops.fWord_eq, ops.encodeStateWord_eq, ops.addMsgWord_eq, ops.gWord_eq,
    (decMsg d).decode_enc]

theorem comWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Conservation.ComInput =>
        ops.comWord p.1 p.2.nullifier p.2.context p.2.credit p.2.opening)
      (encPair encBits Conservation.encComInput) encBits := by
  have h1 := ComputableInPolyTime.fst encBits Conservation.encComInput
  have h2 := ComputableInPolyTime.snd encBits Conservation.encComInput
  have hf := ops.fWord_polyTime.comp (h1.prod (Conservation.encComInput_opening_polyTime h2))
  have hs := ops.encodeStateWord_polyTime.comp (h1.prod h2)
  have hadd := ops.addMsgWord_polyTime.comp (h1.prod (hf.prod hs))
  have hg := ops.gWord_polyTime.comp (h1.prod (Conservation.encComInput_opening_polyTime h2))
  exact (ComputableInPolyTime.of_eq (f := encWordPair) (encOut := encBits) fun _ => rfl).comp
    (hadd.prod hg)

/-- Word-level realization of `ACTMQ.actEmbed`. -/
def embedWord (paramWord : List Bool) (note : Credit.Note (List Bool) (List Bool)) : List Bool :=
  ops.addMsgWord paramWord
    (ops.encodeStateWord paramWord note.nullifier note.context note.credit)
    (ops.refundEmbedWord paramWord note.refund)

theorem embedWord_eq (d : Param) (note : Credit.Note (List Bool) (List Bool)) :
    ops.embedWord (encParam d) note =
      encMsg d (actEmbed (encodeState d) (refundEmbed d) note) := by
  simp only [embedWord, actEmbed, ops.encodeStateWord_eq, ops.refundEmbedWord_eq,
    ops.addMsgWord_eq, (decMsg d).decode_enc]

theorem embedWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Credit.Note (List Bool) (List Bool) => ops.embedWord p.1 p.2)
      (encPair encBits Conservation.encCreditNote) encBits := by
  have h1 := ComputableInPolyTime.fst encBits Conservation.encCreditNote
  have h2 := ComputableInPolyTime.snd encBits Conservation.encCreditNote
  have hc := Conservation.encComInput_mk_polyTime
    (Conservation.encCreditNote_nullifier_polyTime h2)
    (Conservation.encCreditNote_context_polyTime h2)
    (Conservation.encCreditNote_credit_polyTime h2)
    (ComputableInPolyTime.const [])
  have hs := ops.encodeStateWord_polyTime.comp (h1.prod hc)
  have hr := ops.refundEmbedWord_polyTime.comp
    (h1.prod (Conservation.encCreditNote_refund_polyTime h2))
  exact ops.addMsgWord_polyTime.comp (h1.prod (hs.prod hr))

/-- Word-level realization of `UOV.structuredTarget F G`. -/
def targetWord (paramWord mWord r : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord r) (ops.canonMsgWord paramWord mWord),
     ops.gWord paramWord r)

theorem targetWord_eq (d : Param) (w r : List Bool) :
    ops.targetWord (encParam d) w r =
      encPair (encMsg d) (encTail d)
        (UOV.structuredTarget (F d) (G d) ((decMsg d).decode w) r) := by
  simp only [targetWord, UOV.structuredTarget, encWordPair, encPair_apply, encBits_apply,
    ops.fWord_eq, ops.canonMsgWord_eq, ops.addMsgWord_eq, ops.gWord_eq,
    (decMsg d).decode_enc]

theorem targetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => ops.targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits := by
  have h1 := ComputableInPolyTime.fst encBits (encPair encBits encBits)
  have h2 := ComputableInPolyTime.snd encBits (encPair encBits encBits)
  have hf := ops.fWord_polyTime.comp (h1.prod h2.snd')
  have hm := ops.canonMsgWord_polyTime.comp (h1.prod h2.fst')
  have hadd := ops.addMsgWord_polyTime.comp (h1.prod (hf.prod hm))
  have hg := ops.gWord_polyTime.comp (h1.prod h2.snd')
  exact (ComputableInPolyTime.of_eq (f := encWordPair) (encOut := encBits) fun _ => rfl).comp
    (hadd.prod hg)

/-- Word-level realization of `ACTMQ.actTag`. -/
private def tagWord (paramWord cWord : List Bool) (refund : ℕ) : List Bool :=
  let (wM, wT) := wordPairDecoder.decode cWord
  encWordPair
    (ops.addMsgWord paramWord
      (ops.canonMsgWord paramWord wM) (ops.refundEmbedWord paramWord refund),
     ops.canonTailWord paramWord wT)

private theorem tagWord_eq (d : Param) (cWord : List Bool) (refund : ℕ) :
    ops.tagWord (encParam d) cWord refund =
      encPair (encMsg d) (encTail d)
        (actTag (refundEmbed d) ((Decoder.pair (decMsg d) (decTail d)).decode cWord) refund) := by
  dsimp only [tagWord, actTag, wordPairDecoder, Decoder.pair, encWordPair]
  simp only [Decoder.bits, encPair_apply, encBits_apply, ops.canonMsgWord_eq,
    ops.refundEmbedWord_eq, ops.addMsgWord_eq, ops.canonTailWord_eq, (decMsg d).decode_enc]
  rfl

private theorem tagWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × ℕ => ops.tagWord p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encNat)) encBits := by
  have h1 := ComputableInPolyTime.fst encBits (encPair encBits encNat)
  have h2 := ComputableInPolyTime.snd encBits (encPair encBits encNat)
  have hw := wordPairDecoder.computableInPolyTime.comp h2.fst'
  have hm := ops.canonMsgWord_polyTime.comp (h1.prod hw.fst')
  have hr := ops.refundEmbedWord_polyTime.comp (h1.prod h2.snd')
  have hadd := ops.addMsgWord_polyTime.comp (h1.prod (hm.prod hr))
  have ht := ops.canonTailWord_polyTime.comp (h1.prod hw.snd')
  exact ((ComputableInPolyTime.of_eq (f := encWordPair) (encOut := encBits) fun _ => rfl).comp
    (hadd.prod ht)).of_enc_eq fun p => by
      dsimp only [tagWord]
      rfl

/-- Word-level `Conservation.acceptLocal` check for VOLE-ACT-MQ over `WordActMQOps` and `S`. -/
private def actAcceptLocalWord (S : WordSignatureScheme) (paramWord spk : List Bool) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req =>
      decide (ops.comWord paramWord req.nullifier req.ctx req.amount req.opening =
        ops.canonCommitWord paramWord req.commitment)
  | .spend req =>
      S.verify spk (ops.targetWord paramWord (ops.embedWord paramWord req.inputNote) req.oldOpening)
          req.signature &&
        decide (ops.comWord paramWord req.newNullifier req.ctx req.newCredit req.newOpening =
          ops.canonCommitWord paramWord req.changeCommitment) &&
        decide (req.oldCredit + req.oldRefund = req.newCredit + req.debit)

end

end WordActMQOps

end

public section

namespace WordActMQOps

section
variable {Param : Type} {encParam : Param ↪ List Bool}
  {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)

/-- Word-level `Conservation.acceptRequest` check for VOLE-ACT-MQ over `WordActMQOps` and `S`. -/
def actAcceptRequestWord (S : WordSignatureScheme) (paramWord spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req => ops.actAcceptLocalWord S paramWord spk (.issue req)
  | .spend req =>
      ops.actAcceptLocalWord S paramWord spk (.spend req) &&
        !Conservation.hasSpentNullifier accepted req.ctx req.nullifier

private theorem hasSpentNullifier_map_requestMapCommitment
    {Nullifier Context Opening C₁ C₂ Sig : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (f : C₁ → C₂)
    (reqs : List (Conservation.Request Nullifier Context Opening C₁ Sig))
    (ctx : Context) (nf : Nullifier) :
    Conservation.hasSpentNullifier (reqs.map (requestMapCommitment f)) ctx nf =
      Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [Conservation.hasSpentNullifier, List.any_map]
  congr 1
  funext r
  cases r <;> rfl

theorem actAcceptRequestWord_eq (S : WordSignatureScheme) (n : ℕ) (d : Param)
    [DecidableEq (Message d)] [DecidableEq (Tail d)] (spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool)))
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.actAcceptRequestWord S (encParam d) spk accepted req =
      Conservation.acceptRequest (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (targetScheme S (encPair (encMsg d) (encTail d)) n) spk
        (accepted.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode))
        (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode req) := by
  cases req with
  | issue ir =>
    simp only [actAcceptRequestWord, actAcceptLocalWord, Conservation.acceptRequest,
      Conservation.acceptLocal, requestMapCommitment, ops.comWord_eq, ops.canonCommitWord_eq,
      (encPair (encMsg d) (encTail d)).injective.eq_iff]
  | spend sr =>
    simp only [actAcceptRequestWord, actAcceptLocalWord, Conservation.acceptRequest,
      Conservation.acceptLocal, requestMapCommitment, targetScheme_verify,
      Conservation.SpendRequest.inputNote, credit_target_actCom_actTag,
      ops.targetWord_eq, ops.embedWord_eq, ops.comWord_eq, ops.canonCommitWord_eq,
      (decMsg d).decode_enc, (encPair (encMsg d) (encTail d)).injective.eq_iff,
      hasSpentNullifier_map_requestMapCommitment]

private theorem computableInPolyTime_actAcceptRequestWord (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) ×
          List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.actAcceptRequestWord S p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encWordPair (encPair Conservation.encRequestLog Conservation.encWordRequest))
      encBool := by
  let encP := encWordPair
  let encE := encPair encP (encPair Conservation.encRequestLog Conservation.encWordRequest)
  let ETy := (List Bool × List Bool) ×
    List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
  have hparam : ComputableInPolyTime (fun p : ETy => p.1.1) encE encBits :=
    (ComputableInPolyTime.fst _ _).fst'
  have hspk : ComputableInPolyTime (fun p : ETy => p.1.2) encE encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hlog : ComputableInPolyTime (fun p : ETy => p.2.1) encE Conservation.encRequestLog :=
    (ComputableInPolyTime.snd _ _).fst'
  have hreq : ComputableInPolyTime (fun p : ETy => p.2.2) encE Conservation.encWordRequest :=
    (ComputableInPolyTime.snd _ _).snd'
  have hi : ComputableInPolyTime
      (fun q : ETy × Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.actAcceptLocalWord S q.1.1.1 q.1.1.2 (.issue q.2))
      (encPair encE Conservation.encIssueRequest) encBool := by
    have hq1 := ComputableInPolyTime.fst encE Conservation.encIssueRequest
    have hq2 := ComputableInPolyTime.snd encE Conservation.encIssueRequest
    have hc := ops.comWord_polyTime.comp
      ((hparam.comp hq1).prod (Conservation.encComInput_mk_polyTime
        (Conservation.encIssueRequest_nullifier_polyTime hq2)
        (Conservation.encIssueRequest_ctx_polyTime hq2)
        (Conservation.encIssueRequest_amount_polyTime hq2)
        (Conservation.encIssueRequest_opening_polyTime hq2)))
    have hcc := ops.canonCommitWord_polyTime.comp
      ((hparam.comp hq1).prod (Conservation.encIssueRequest_commitment_polyTime hq2))
    exact ComputableInPolyTime.decide_eq' hc hcc
  have hs : ComputableInPolyTime
      (fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.actAcceptLocalWord S q.1.1.1 q.1.1.2 (.spend q.2) &&
          !Conservation.hasSpentNullifier q.1.2.1 q.2.ctx q.2.nullifier)
      (encPair encE Conservation.encSpendRequest) encBool := by
    have hq1 := ComputableInPolyTime.fst encE Conservation.encSpendRequest
    have hq2 := ComputableInPolyTime.snd encE Conservation.encSpendRequest
    have hnote : ComputableInPolyTime
        (fun q : ETy × Conservation.SpendRequest (List Bool) (List Bool) (List Bool)
            (List Bool) (List Bool) => q.2.inputNote)
        (encPair encE Conservation.encSpendRequest) Conservation.encCreditNote := by
      dsimp only [Conservation.SpendRequest.inputNote]
      exact Conservation.encCreditNote_mk_polyTime
        (Conservation.encSpendRequest_nullifier_polyTime hq2)
        (Conservation.encSpendRequest_ctx_polyTime hq2)
        (Conservation.encSpendRequest_oldCredit_polyTime hq2)
        (Conservation.encSpendRequest_oldRefund_polyTime hq2)
    have htgt := ops.targetWord_polyTime.comp
      ((hparam.comp hq1).prod
        ((ops.embedWord_polyTime.comp ((hparam.comp hq1).prod hnote)).prod
          (Conservation.encSpendRequest_oldOpening_polyTime hq2)))
    have hv := S.computableInPolyTime_verify_comp (hspk.comp hq1) htgt
      (Conservation.encSpendRequest_signature_polyTime hq2)
    have hcom2 := ops.comWord_polyTime.comp
      ((hparam.comp hq1).prod (Conservation.encComInput_mk_polyTime
        (Conservation.encSpendRequest_newNullifier_polyTime hq2)
        (Conservation.encSpendRequest_ctx_polyTime hq2)
        (Conservation.encSpendRequest_newCredit_polyTime hq2)
        (Conservation.encSpendRequest_newOpening_polyTime hq2)))
    have hcc2 := ops.canonCommitWord_polyTime.comp
      ((hparam.comp hq1).prod (Conservation.encSpendRequest_changeCommitment_polyTime hq2))
    have hc2 := ComputableInPolyTime.decide_eq' hcom2 hcc2
    have hadd1 := ComputableInPolyTime.binary_add'
      (Conservation.encSpendRequest_oldCredit_polyTime hq2)
      (Conservation.encSpendRequest_oldRefund_polyTime hq2)
    have hadd2 := ComputableInPolyTime.binary_add'
      (Conservation.encSpendRequest_newCredit_polyTime hq2)
      (Conservation.encSpendRequest_debit_polyTime hq2)
    have hbal := ComputableInPolyTime.decide_eq' hadd1 hadd2
    have hloc := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hv.prod hc2)).prod hbal)
    have hspent := Conservation.computableInPolyTime_hasSpentNullifier.comp
      ((hlog.comp hq1).prod
        ((Conservation.encSpendRequest_ctx_polyTime hq2).prod
          (Conservation.encSpendRequest_nullifier_polyTime hq2)))
    exact ComputableInPolyTime.bool_and.comp
      (hloc.prod (ComputableInPolyTime.bool_not.comp hspent))
  exact Conservation.computableInPolyTime_requestElim _ _ hreq hi hs
    fun p => by cases p.2.2 <;> rfl

/-- Stateful handler used by `actNoteForgerWord`: instantiates
`Conservation.noteForgerHandlerWordOf` with `actAcceptRequestWord` and `targetWord`. -/
private def actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    WordOracleComp Unit
      (List Bool ×
        List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  Conservation.noteForgerHandlerWordOf sigBound
    (fun _ keys accepted decReq =>
      let (spk, paramWord) := wordPairDecoder.decode keys
      ops.actAcceptRequestWord S paramWord spk accepted decReq)
    (fun _ keys out =>
      let (_, paramWord) := wordPairDecoder.decode keys
      ops.targetWord paramWord (ops.embedWord paramWord out.message) out.opening)
    n keys req accepted

private theorem isOraclePPTOn_actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme) :
    IsOraclePPTOn Conservation.encRequestCall Conservation.encRequestReply
      (fun ⟨caller, req, accepted⟩ =>
        ops.actNoteForgerHandlerWord sigBound S caller.1 caller.2 req accepted) := by
  have haccept : ComputableInPolyTime
      (fun p : (ℕ × List Bool) ×
          List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        let (spk, paramWord) := wordPairDecoder.decode p.1.2
        ops.actAcceptRequestWord S paramWord spk p.2.1 p.2.2)
      (encPair encParamInput
        (encPair Conservation.encRequestLog Conservation.encWordRequest)) encBool := by
    have hfst := ComputableInPolyTime.fst encParamInput
      (encPair Conservation.encRequestLog Conservation.encWordRequest)
    have hsnd := ComputableInPolyTime.snd encParamInput
      (encPair Conservation.encRequestLog Conservation.encWordRequest)
    have hkeys := wordPairDecoder.computableInPolyTime.comp hfst.snd'
    exact (ops.computableInPolyTime_actAcceptRequestWord S).comp
      ((hkeys.snd'.prod hkeys.fst').prod hsnd)
  have htarget : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Payload (Credit.Note (List Bool) (List Bool)) (List Bool) =>
        let (_, paramWord) := wordPairDecoder.decode p.1.2
        ops.targetWord paramWord (ops.embedWord paramWord p.2.message) p.2.opening)
      (encPair encParamInput Conservation.encNotePayload) encBits := by
    have hfst := ComputableInPolyTime.fst encParamInput Conservation.encNotePayload
    have hout := ComputableInPolyTime.snd encParamInput Conservation.encNotePayload
    have hkeys := wordPairDecoder.computableInPolyTime.comp hfst.snd'
    exact ops.targetWord_polyTime.comp
      (hkeys.snd'.prod
        ((ops.embedWord_polyTime.comp
          (hkeys.snd'.prod (encPayloadOf_message_polyTime _ hout))).prod
          (encPayloadOf_opening_polyTime _ hout)))
  exact Conservation.isOraclePPTOn_noteForgerHandlerWordOf hsigBound haccept htarget

/-- Word-level semantic note-forgery reduction corresponding to `Conservation.noteForger` on
VOLE-ACT-MQ: instantiates `Conservation.noteForgerWordOf` with `actNoteForgerHandlerWord`. -/
def actNoteForgerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (A : Conservation.WordExtractedAdversary) :
    WordExtractedForgerOf (Credit.Note (List Bool) (List Bool)) :=
  Conservation.noteForgerWordOf (ops.actNoteForgerHandlerWord sigBound S) A

/-- `actNoteForgerWord` is uniform strict oracle PPT whenever `sigBound`, `ops`, and `A` are
efficient. -/
theorem isOraclePPTOn_actNoteForgerWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput Conservation.encNoteToken
      (fun p => ops.actNoteForgerWord sigBound S A p.1 p.2) :=
  Conservation.isOraclePPTOn_noteForgerWordOf
    (ops.isOraclePPTOn_actNoteForgerHandlerWord sigBound hsigBound S)
    (fun caller req accepted res hres =>
      Conservation.mem_support_noteForgerHandlerWordOf_length_le caller req accepted res hres)
    hA

private theorem findNoteForgery_map_requestMapCommitment
    {Nullifier Context Opening C₁ C₂ Sig : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (f : C₁ → C₂)
    (reqs : List (Conservation.Request Nullifier Context Opening C₁ Sig)) :
    Conservation.findNoteForgery (reqs.map (requestMapCommitment f)) =
      Conservation.findNoteForgery reqs := by
  have hsp :
      Conservation.spends (reqs.map (requestMapCommitment f)) =
        (Conservation.spends reqs).map fun s =>
          { s with changeCommitment := f s.changeCommitment } := by
    induction reqs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | issue _ => exact ih
      | spend _ =>
        simp only [List.map_cons, Conservation.spends, requestMapCommitment, List.filterMap_cons]
        exact congrArg (_ :: ·) ih
  have hout :
      (reqs.map (requestMapCommitment f)).map (fun r => r.outputPayload.message) =
        reqs.map fun r => r.outputPayload.message := by
    rw [List.map_map]
    congr 1
    funext r
    cases r <;> rfl
  dsimp only [Conservation.findNoteForgery]
  rw [hout, hsp, List.findSome?_map]
  congr 1

private theorem requestMapCommitment_outputPayload
    {Nullifier Context Opening C₁ C₂ Sig : Type} (f : C₁ → C₂)
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    (requestMapCommitment f req).outputPayload = req.outputPayload := by
  cases req <;> rfl

private theorem runWith_actNoteForgerWord_eq {State : Type}
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (O : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) (pk : List Bool) (s₀ : State)
    (hreply : ∀ p s, ∀ r ∈ (O p s).support,
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length) :
    ProbOracleComp.runWith
        (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s)
        (ops.actNoteForgerWord sigBound S B n (encWordPair (pk, encParam d))) s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)) pk) s₀ := by
  simp only [actNoteForgerWord, Conservation.noteForgerWordOf, Conservation.noteForgerRunOf,
    Conservation.noteForger, toActTyped, ProbOracleComp.runWith_map]
  have hinner :
      PMF.map
          (fun x => ((x.1.1,
            x.1.2.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode)), x.2))
          (ProbOracleComp.runWith
            (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s)
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (ops.actNoteForgerHandlerWord sigBound S n (encWordPair (pk, encParam d))))
              (B n (encWordPair (pk, encParam d)))).run []) s₀) =
        ProbOracleComp.runWith O
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
                (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n) pk))
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                encOption encBits <$> ProbOracleComp.query
                  (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                    (Conservation.wordRequestDecoder.decode req.2)))
              (B n (encWordPair (pk, encParam d))))).run []) s₀ := by
    rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.runWith_interpret_sumHandler]
    have hq :
        (fun (req : Unit × List Bool)
            (st : List (Conservation.Request (List Bool) (List Bool) (List Bool)
                (Message d × Tail d) (List Bool)) × State) =>
          ProbOracleComp.runWith
            (fun (q : Conservation.Request (List Bool) (List Bool) (List Bool)
                (Message d × Tail d) (List Bool))
                (s : List (Conservation.Request (List Bool) (List Bool) (List Bool)
                  (Message d × Tail d) (List Bool)) × State) =>
              (ProbOracleComp.runWith O
                ((Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
                  (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n)
                  pk q).run s.1) s.2).map fun p => (p.1.1, p.1.2, p.2))
            (encOption encBits <$> ProbOracleComp.query
              (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                (Conservation.wordRequestDecoder.decode req.2)))
            st) =
        fun req st =>
          (ProbOracleComp.runWith O
            ((Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
              (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n) pk
              (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                (Conservation.wordRequestDecoder.decode req.2))).run st.1)
            st.2).map fun p => (encOption encBits p.1.1, p.1.2, p.2) := by
      funext req st
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp]
      rfl
    simp_rw [match_triple_assoc_eq, match_pair_assoc_eq]
    rw [hq]
    dsimp only [StateT.run]
    have hsim := ProbOracleComp.runWith_map_state
      (fun (req : Unit × List Bool)
          (st : List (Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool)) × State) =>
        (ProbOracleComp.runWith
            (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s)
            (ops.actNoteForgerHandlerWord sigBound S n (encWordPair (pk, encParam d)) req st.1)
            st.2).map fun p => (p.1.1, p.1.2, p.2))
      (fun (req : Unit × List Bool)
          (st : List (Conservation.Request (List Bool) (List Bool) (List Bool)
              (Message d × Tail d) (List Bool)) × State) =>
        (ProbOracleComp.runWith O
            (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
              (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n) pk
              (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                (Conservation.wordRequestDecoder.decode req.2)) st.1)
            st.2).map fun p => (encOption encBits p.1.1, p.1.2, p.2))
      (fun st => (st.1.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode),
        st.2))
      (fun req ⟨acc, ext⟩ => by
        unfold actNoteForgerHandlerWord Conservation.noteForgerHandlerWordOf
          Conservation.noteForgerHandler
        simp only [wordPairDecoder.decode_enc]
        rw [← ops.actAcceptRequestWord_eq S n d pk acc]
        split_ifs
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            Conservation.notePayloadDecoder.decode_enc, requestMapCommitment_outputPayload,
            PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def,
            Prod.map, id_eq]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
          have hlen := hreply _ ext r hr
          simp only [List.take_of_length_le hlen, List.map_append, List.map_singleton]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map])
      (B n (encWordPair (pk, encParam d))) ([], s₀)
    rw [List.map_nil] at hsim
    have hmap := congrArg
      (PMF.map fun p : List Bool ×
          List (Conservation.Request (List Bool) (List Bool) (List Bool)
            (Message d × Tail d) (List Bool)) × State =>
        ((p.1, p.2.1), p.2.2))
      hsim
    rw [PMF.map_comp] at hmap
    rw [PMF.map_comp]
    exact hmap
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have houter := congrArg (PMF.map fun x : (List Bool ×
      List (Conservation.Request (List Bool) (List Bool) (List Bool)
        (Message d × Tail d) (List Bool))) × State =>
    ((Conservation.findNoteForgery x.1.2).getD ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩,
      x.2)) hinner
  rw [PMF.map_comp, ← PMF.bind_pure_comp] at houter
  simpa only [Function.comp_def, Prod.map, id_eq, findNoteForgery_map_requestMapCommitment,
    ← PMF.bind_pure_comp] using houter

private theorem runWith_noteForger_rangeBoundedAdversaryWord_eq {State : Type}
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (O : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) (pk : List Bool) (s₀ : State)
    (hreply : ∀ (req : Unit × List Bool) s,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O p s).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length)) :
    ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) (rangeBoundedAdversaryWord replyBound bound A) n
            (encParam d)) pk) s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))) pk) s₀ := by
  simp only [Conservation.noteForger, toActTyped, rangeBoundedAdversaryWord, rangeBoundedAdversary]
  have hinner :
      ProbOracleComp.runWith O
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
                (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n) pk))
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                encOption encBits <$> ProbOracleComp.query
                  (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                    (Conservation.wordRequestDecoder.decode req.2)))
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  if requestInRange (bound n) (Conservation.wordRequestDecoder.decode req.2) then
                    List.take (replyBound n ((encWordPair (pk, encParam d)).length +
                      req.2.length) + 1) <$> ProbOracleComp.query req
                  else
                    pure (encOption encBits none))
                (A n (encWordPair (pk, encParam d)))))).run []) s₀ =
        ProbOracleComp.runWith O
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
                (actTag (refundEmbed d)) (targetScheme S (encPair (encMsg d) (encTail d)) n) pk))
            (ProbOracleComp.simulate
              (fun req =>
                if requestInRange (bound n) req then ProbOracleComp.query req else pure none)
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  encOption encBits <$> ProbOracleComp.query
                    (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
                      (Conservation.wordRequestDecoder.decode req.2)))
                (A n (encWordPair (pk, encParam d)))))).run []) s₀ := by
    rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.runWith_interpret_sumHandler, ProbOracleComp.runWith_interpret_sumHandler,
      ProbOracleComp.runWith_interpret_sumHandler, ProbOracleComp.runWith_interpret_sumHandler]
    congr 2
    funext req ⟨acc, ext⟩
    conv_rhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    dsimp only [StateT.run]
    rw [requestMapCommitment_requestInRange]
    split_ifs with hrange
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
        Function.comp_def, Prod.map, id_eq]
      dsimp only [Conservation.noteForgerHandler]
      split_ifs
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hlen : (encOption encBits (some r.1)).length ≤
            replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
          simp only [encOption, encBits_apply]
          exact Nat.add_le_add_right (hreply req ext r hr) 1
        simp only [List.take_of_length_le hlen]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        have hlen0 : (encOption encBits (none : Option (List Bool))).length ≤
            replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
          simp [encOption]
        simp only [List.take_of_length_le hlen0]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  exact congrArg (fun p => p.bind fun x =>
    PMF.pure ((Conservation.findNoteForgery x.1.2).getD
      ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩, x.2)) hinner

private noncomputable def targetSignLogOracle (S : WordSignatureScheme)
    (d : Param) (sk : List Bool)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :
    PMF (List Bool ×
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :=
  (ProbComp.eval (S.sign sk (encPair (encMsg d) (encTail d)
    (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      p.message p.opening)))).map fun sig => (sig, log ++ [(p, sig)])

private theorem mem_support_targetSignLogOracle_length_le (S : WordSignatureScheme)
    (sk : List Bool) (d : Param)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool))
    {boundVal : ℕ}
    (hb : ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ boundVal)
    {r : List Bool ×
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)}
    (hr : r ∈ (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
      (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed)
      S d sk p log).support) :
    r.1.length ≤ boundVal := by
  simp only [targetSignLogOracle, PMF.mem_support_map_iff] at hr
  obtain ⟨sig, hsig, rfl⟩ := hr
  have hmsg : encPair (encMsg d) (encTail d)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        p.message p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [credit_target_actCom_actTag, ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

private theorem sign_length_le_replyBound
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (n : ℕ) (d : Param)
    (pk sk : List Bool)
    (hreplyBound : ∀ (d : Param) (req : Unit × List Bool) sig,
      let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
      sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening))).support →
      sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (req : Unit × List Bool) :
    let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
      (Conservation.wordRequestDecoder.decode req.2)).outputPayload
    ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
      sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) := by
  intro p sig hsig'
  dsimp only [p] at hsig'
  rw [requestMapCommitment_outputPayload] at hsig'
  exact hreplyBound d req sig hsig'

/-- Exact `runExtracted` `PMF` law equality between `actNoteForgerWord` and
`Conservation.noteForger` on `targetScheme` at `(actCom, actTag)`. -/
theorem eval_runExtracted_actNoteForgerWord_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (runExtractedWord S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder (ops.actNoteForgerWord sigBound S B) n (encParam d)) =
      ProbComp.eval (runExtracted (targetScheme S (encPair (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)))) := by
  simp only [runExtractedWord, runExtracted, targetScheme_keyGen, targetScheme_sign,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hOeqL :
      (fun (req : Unit × List Bool)
          (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) =>
        ProbComp.eval (let payload := (payloadDecoderOf Conservation.creditNoteDecoder).decode req.2
          let msg := ops.targetWord (encParam d) (ops.embedWord (encParam d) payload.message)
            payload.opening
          (fun sig => (sig, log ++ [(payload, sig)])) <$> S.sign sk msg)) =
        fun req log => O (Conservation.notePayloadDecoder.decode req.2) log := by
    funext req log
    dsimp only [O, targetSignLogOracle]
    rw [ProbComp.eval_map, ops.embedWord_eq d, ops.targetWord_eq d, (decMsg d).decode_enc,
      ← credit_target_actCom_actTag]
  have hOeqR :
      (fun (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool)) log =>
        ProbComp.eval
          ((fun sig => (sig, log ++ [(p, sig)])) <$> S.sign sk (encPair (encMsg d) (encTail d)
            (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
              p.message p.opening)))) = O := by
    funext p log
    exact ProbComp.eval_map _ _
  rw [hOeqL, hOeqR]
  have hrep : ∀ p log r, r ∈ (O p log).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log (hbound n pk sk hkeys _) hr
  exact congrArg (fun p => p.bind fun x =>
      PMF.pure ({ publicKey := pk, output := x.1, log := x.2 } :
        Execution (List Bool) (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)))
    (ops.runWith_actNoteForgerWord_eq O S sigBound B n d pk [] hrep)

private theorem eval_runExtracted_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (runExtracted (targetScheme S (encPair (encMsg d) (encTail d)) n)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
      (WordExtractedForgerOf.toTyped Conservation.creditNoteDecoder
        ((ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A)).atKey (encParam d)) n)) =
      ProbComp.eval (runExtracted (targetScheme S (encPair (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))))) := by
  simp only [runExtracted, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    targetScheme_keyGen, targetScheme_sign, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runLog, ProbOracleComp.runState]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ProbOracleComp.runWith_interpret_sumHandler]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hOeq :
      (fun (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool)) log =>
        ProbComp.eval
          ((fun sig => (sig, log ++ [(p, sig)])) <$> S.sign sk (encPair (encMsg d) (encTail d)
            (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
              p.message p.opening)))) = O := by
    funext p log
    exact ProbComp.eval_map _ _
  have hsim :
      (fun (req : Unit × List Bool)
          (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) =>
        ProbOracleComp.runWith O
          (ProbOracleComp.query ((payloadDecoderOf Conservation.creditNoteDecoder).decode req.2))
          log) =
        fun req log => O (Conservation.notePayloadDecoder.decode req.2) log := by
    funext req log
    rw [ProbOracleComp.runWith_query]
  rw [hOeq, hsim]
  have hsig : ∀ p log r, r ∈ (O p log).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log (hbound n pk sk hkeys _) hr
  have hrep : ∀ (req : Unit × List Bool) log,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O p log).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) :=
    fun req log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d _ log
        (ops.sign_length_le_replyBound S replyBound n d pk sk (hreplyBound n pk sk hkeys) req) hr
  congr 1
  exact (ops.runWith_actNoteForgerWord_eq O S sigBound
      (rangeBoundedAdversaryWord replyBound bound A) n d pk [] hsig).trans
    (runWith_noteForger_rangeBoundedAdversaryWord_eq O S replyBound bound A n d pk [] hrep)

private theorem mem_support_clawLogOracle_length_le
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)] (S : WordSignatureScheme)
    (n : ℕ) (d : Param) (pk sk : List Bool)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (st : List (ClawClaim (Message d) (List Bool) (List Bool)) ×
      List ((Message d × List Bool) × List Bool))
    {boundVal : ℕ}
    (hb : ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ boundVal)
    {r : List Bool ×
      List (ClawClaim (Message d) (List Bool) (List Bool)) ×
      List ((Message d × List Bool) × List Bool)}
    (hr : r ∈ ((ProbOracleComp.runWith
      (fun (q : Message d × List Bool) log =>
        (ProbComp.eval (S.sign sk (encPair (encMsg d) (encTail d)
          (UOV.structuredTarget (F d) (G d) q.1 q.2)))).map fun sig =>
          (sig, log ++ [(q, sig)]))
      (clawReductionHandler (targetScheme S (encPair (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
        pk p st.1) st.2).map fun x => (x.1.1, x.1.2, x.2)).support) :
    r.1.length ≤ boundVal := by
  dsimp only [clawReductionHandler] at hr
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨sig, hsig, rfl⟩ := hr
  have hmsg : encPair (encMsg d) (encTail d)
      (UOV.structuredTarget (F d) (G d) (actEmbed (encodeState d) (refundEmbed d) p.message)
        p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

/-- Under `clawExperiment`, running `clawReductionWord` on `ops.actNoteForgerWord` and
`rangeBoundedAdversaryWord` matches `ACTMQ.clawReduction` on `Conservation.noteForger` and
`ACTMQ.rangeBoundedAdversary`. -/
theorem eval_clawExperiment_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (clawExperiment (targetScheme S (encPair (encMsg d) (encTail d)) n)
      (UOV.structuredTarget (F d) (G d))
      ((clawReductionWord Conservation.creditNoteDecoder S sigBound
        ops.targetWord ops.embedWord
        (ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A))).toTyped (decMsg d) n (encParam d))) =
      ProbComp.eval (clawExperiment (targetScheme S (encPair (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d))
        (clawReduction (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encPair (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  rw [eval_clawExperiment_clawReductionWord_eq Conservation.creditNoteDecoder (decMsg d) S
    sigBound ops.targetWord ops.embedWord (UOV.structuredTarget (F d) (G d))
    (actEmbed (encodeState d) (refundEmbed d)) n (encParam d)
    (ops.embedWord_eq d) (ops.targetWord_eq d) (hbound n)]
  simp only [clawExperiment, ProbComp.eval_map, runClaw, clawReduction, targetScheme_keyGen,
    targetScheme_sign, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState,
    PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  congr 1
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
  congr 1
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ProbOracleComp.runWith_interpret_sumHandler]
  let outerO : (Message d × List Bool) → List ((Message d × List Bool) × List Bool) →
      PMF (List Bool × List ((Message d × List Bool) × List Bool)) :=
    fun q log =>
      (ProbComp.eval (S.sign sk (encPair (encMsg d) (encTail d)
        (UOV.structuredTarget (F d) (G d) q.1 q.2)))).map fun sig => (sig, log ++ [(q, sig)])
  let O_claw : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
      List (ClawClaim (Message d) (List Bool) (List Bool)) ×
        List ((Message d × List Bool) × List Bool) →
      PMF (List Bool ×
        List (ClawClaim (Message d) (List Bool) (List Bool)) ×
        List ((Message d × List Bool) × List Bool)) :=
    fun p st =>
      (ProbOracleComp.runWith outerO
        (clawReductionHandler (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          pk p st.1) st.2).map fun x => (x.1.1, x.1.2, x.2)
  have houter :
      (fun (q : Message d × List Bool) log =>
        ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$>
          S.sign sk (encPair (encMsg d) (encTail d)
            (UOV.structuredTarget (F d) (G d) q.1 q.2)))) = outerO := by
    funext q log
    rw [ProbComp.eval_map]
  simp_rw [match_triple_assoc_eq, match_pair_assoc_eq]
  rw [houter]
  conv_lhs =>
    arg 2; arg 1; ext req st
    rw [ProbOracleComp.runWith_query]
  have hsig : ∀ p st r, r ∈ (O_claw p st).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p st r hr =>
      ops.mem_support_clawLogOracle_length_le S n d pk sk p st (hbound n pk sk hkeys _) hr
  have hrep : ∀ (req : Unit × List Bool) st,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O_claw p st).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) :=
    fun req st r hr =>
      ops.mem_support_clawLogOracle_length_le S n d pk sk _ st
        (ops.sign_length_le_replyBound S replyBound n d pk sk (hreplyBound n pk sk hkeys) req) hr
  congr 1
  exact (ops.runWith_actNoteForgerWord_eq O_claw S sigBound
      (rangeBoundedAdversaryWord replyBound bound A) n d pk ([], []) hsig).trans
    (runWith_noteForger_rangeBoundedAdversaryWord_eq O_claw S replyBound bound A n d pk
      ([], []) hrep)

/-- Under `collisionExperiment` (`CollisionResistantFor`), running `gCollisionFinderWord` on
`ops.actNoteForgerWord` and `rangeBoundedAdversaryWord` matches `ACTMQ.gCollisionExperiment` on
`ACTMQ.gCollisionReduction` applied to `Conservation.noteForger` and `rangeBoundedAdversary`. -/
theorem eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
      (gCollisionFinderWord encParam S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder
        (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
      n d) =
      ProbComp.eval (gCollisionExperiment (G d)
        (gCollisionReduction (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encPair (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  have hcol :
      ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
        (gCollisionFinderWord encParam S
          (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
          Conservation.creditNoteDecoder
          (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
        n d) =
        ProbComp.eval (gCollisionExperiment (G d)
          (gCollisionReductionWord S
            (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
            Conservation.creditNoteDecoder
            (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
            n (encParam d))) := by
    simp only [collisionExperiment, gCollisionFinderWord, gCollisionExperiment,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    congr 1
    funext opt
    cases opt with
    | none => simp [isCollisionFor, gCollisionAccept]
    | some p =>
      dsimp only [Function.comp_def, Option.getD_some]
      refine congrArg PMF.pure ?_
      rw [Bool.eq_iff_iff]
      simp [isCollisionFor_eq_true_iff, gCollisionAccept]
  rw [hcol]
  rw [eval_gCollisionExperiment_gCollisionReductionWord_eq S (encPair (encMsg d) (encTail d))
    (G d) (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
    Conservation.creditNoteDecoder
    (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))) n (encParam d)
    (fun note r => by
      rw [ops.embedWord_eq d note, ops.targetWord_eq d, (decMsg d).decode_enc,
        credit_target_actCom_actTag])]
  simp only [gCollisionExperiment, gCollisionReduction, bindingReduction, ProbComp.eval_map]
  rw [ops.eval_runExtracted_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound hbound
    hreplyBound A n d]

private def reqSignedWord (paramWord : List Bool) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      List Bool
  | .issue ir => ops.tagWord paramWord ir.commitment 0
  | .spend sr => ops.tagWord paramWord sr.changeCommitment sr.refund

private theorem reqSignedWord_eq (d : Param)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.reqSignedWord (encParam d) req =
      encPair (encMsg d) (encTail d)
        ((requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode req).signedMessage
          (actTag (refundEmbed d))) := by
  cases req <;>
    simp [reqSignedWord, requestMapCommitment, Conservation.Request.signedMessage, ops.tagWord_eq]

private theorem reqSignedWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.reqSignedWord p.1 p.2)
      (encPair encBits Conservation.encWordRequest) encBits := by
  let encE := encPair encBits Conservation.encWordRequest
  have h1 := ComputableInPolyTime.fst encBits Conservation.encWordRequest
  have h2 := ComputableInPolyTime.snd encBits Conservation.encWordRequest
  have hi : ComputableInPolyTime
      (fun q : (List Bool ×
            Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.tagWord q.1.1 q.2.commitment 0)
      (encPair encE Conservation.encIssueRequest) encBits :=
    ops.tagWord_polyTime.comp
      ((h1.comp (ComputableInPolyTime.fst _ _)).prod
        ((Conservation.encIssueRequest_commitment_polyTime (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.const 0)))
  have hs : ComputableInPolyTime
      (fun q : (List Bool ×
            Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.tagWord q.1.1 q.2.changeCommitment q.2.refund)
      (encPair encE Conservation.encSpendRequest) encBits :=
    ops.tagWord_polyTime.comp
      ((h1.comp (ComputableInPolyTime.fst _ _)).prod
        ((Conservation.encSpendRequest_changeCommitment_polyTime
            (ComputableInPolyTime.snd _ _)).prod
          (Conservation.encSpendRequest_refund_polyTime (ComputableInPolyTime.snd _ _))))
  exact Conservation.computableInPolyTime_requestElim _ _ h2 hi hs
    fun p => by cases p.2 <;> rfl

private def reqOutTargetWord (paramWord : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool :=
  let p := req.outputPayload
  ops.targetWord paramWord (ops.embedWord paramWord p.message) p.opening

private theorem reqOutTargetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.reqOutTargetWord p.1 p.2)
      (encPair encBits Conservation.encWordRequest) encBits := by
  have h1 := ComputableInPolyTime.fst encBits Conservation.encWordRequest
  have h2 := ComputableInPolyTime.snd encBits Conservation.encWordRequest
  have hout := Conservation.computableInPolyTime_requestOutputPayload.comp h2
  have hm := ops.embedWord_polyTime.comp
    (h1.prod (encPayloadOf_message_polyTime Conservation.encCreditNote hout))
  have ho := encPayloadOf_opening_polyTime Conservation.encCreditNote hout
  exact ops.targetWord_polyTime.comp (h1.prod (hm.prod ho))

end

end WordActMQOps

end

@[expose] public section

/-- Word-level `(V4)` range-bounded extracted credit-conservation game for VOLE-ACT-MQ over
parameter setup `setup`, range bound `bound`, domain maps `(F, G, encodeState, refundEmbed)`,
and word signature scheme `S`. -/
noncomputable def actMQConservationWordGame {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (S : WordSignatureScheme) (A : Conservation.WordExtractedAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    actMQConservationExperiment (bound n)
      (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      (targetScheme S (encPair (encMsg d) (encTail d)) n)
      (toActTyped (decMsg d) (decTail d) A n (encParam d))

/-- Concrete single-parameter advantage reduction from `actMQConservationWordGame` to
`clawWordGame` and `collisionGameFor`. -/
theorem WordActMQOps.actMQConservationWordGame_succProbability_le
    {Param : Type} {encParam : Param ↪ List Bool}
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)
    (hembed : ∀ n d, d ∈ (setup n).support →
      Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange (bound n) note})
    (S : WordSignatureScheme)
    (sigBound replyBound : ℕ → ℕ → ℕ)
    (hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (hbound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) :
    Game.succProbability
        (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState
          refundEmbed S A n) ≤
      Game.succProbability
          (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d))
            (clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord
              ops.embedWord (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) +
        Game.succProbability
          (collisionGameFor setup G (fun _ _ _ => true)
            (gCollisionFinderWord encParam S
              (fun _ paramWord note r =>
                ops.targetWord paramWord (ops.embedWord paramWord note) r)
              Conservation.creditNoteDecoder
              (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) := by
  let C : WordClawAdversary :=
    clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord ops.embedWord
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  let F_col : CollisionFinderFor Param :=
    gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hle_enn :
      (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState refundEmbed
          S A n) true ≤
        (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d)) C n) true +
          (collisionGameFor setup G (fun _ _ _ => true) F_col n) true := by
    simp only [actMQConservationWordGame, clawWordGame, collisionGameFor, Game.withSetup]
    refine Cslib.Probability.PMF.bind_apply_le_add_on_support (setup n) true fun d hd => ?_
    have hsplit := ENNReal.coe_le_coe.mpr
      (actMQConservation_succProbability_le (bound n) (F d) (G d) (encodeState d) (refundEmbed d)
        (hembed n d hd) (targetScheme S (encPair (encMsg d) (encTail d)) n)
        (toActTyped (decMsg d) (decTail d) A n (encParam d)))
    have hinv : Experiment.succProbability
        (invalidReplyExperiment (targetScheme S (encPair (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encPair (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d))))) = 0 :=
      invalidReplyExperiment_eq_zero_of_correct (targetScheme_correct S _ n) _ _
    rw [hinv, add_zero] at hsplit
    simp only [Experiment.succProbability, Game.succProbability] at hsplit
    rw [← ops.eval_clawExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound
      (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d] at hsplit
    rw [← ops.eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound
      bound (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d] at hsplit
    simpa only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hsplit
  have hle_nn :
      Game.succProbability
          (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState
            refundEmbed S A n) ≤
        ((clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d)) C n) true +
          (collisionGameFor setup G (fun _ _ _ => true) F_col n) true).toNNReal :=
    ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      hle_enn
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hle_nn
  exact hle_nn

/-- Asymptotic credit conservation for VOLE-ACT-MQ in the extracted model (`#7068`): assuming
`WordStructuredClawUnforgeable` on `UOV.structuredTarget F G`, `CollisionResistantFor` on `G`,
efficient `encParam`, binary-encoded range bound `bound`, efficient domain ops `ops`, and
`(V4)`-range injectivity `hembed` on supported setup parameters, every oracle-PPT adversary `A` has
negligible winning probability in `actMQConservationWordGame`. Because
`WordStructuredClawUnforgeable` fails when zero-opening rescaling applies, this bound is
informative only for `(F, G, S)` instantiations where zero-opening rescaling is blocked. -/
theorem negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    {Param : Type} {encParam : Param ↪ List Bool}
    (hencParam : ComputableInPolyTime encParam encParam encBits)
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    (hboundPoly : ComputableInPolyTime bound encUnary encNat)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)
    (hembed : ∀ n d, d ∈ (setup n).support →
      Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange (bound n) note})
    (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable encParam setup S Message Tail encMsg decMsg encTail
      (fun d => UOV.structuredTarget (F d) (G d)))
    (hG : CollisionResistantFor encParam setup G)
    (A : Conservation.WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible
      (fun n => Game.succProbability
        (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState refundEmbed
          S A n)) := by
  obtain ⟨sigBound, hsigPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hbound
  obtain ⟨sc, sd, hsc⟩ := hsigPoly.polyBounded_length.exists_le
  have hdecWrap : ∀ {f : List Bool →
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        List Bool},
      ComputableInPolyTime (fun p : List Bool ×
        Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
          f p.1 p.2)
        (encPair encBits Conservation.encWordRequest) encBits →
      ComputableInPolyTime (fun p : List Bool × List Bool =>
          f p.1 (Conservation.wordRequestDecoder.decode p.2))
        (encPair encBits encBits) encBits := fun hf =>
    hf.comp ((ComputableInPolyTime.fst encBits encBits).prod
      (Conservation.wordRequestDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd encBits encBits)))
  have hs1 := hdecWrap ops.reqSignedWord_polyTime
  have hs2 := hdecWrap ops.reqOutTargetWord_polyTime
  obtain ⟨c₁, d₁, hc₁⟩ := hs1.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := hs2.polyBounded_length.exists_le
  let replyBound : ℕ → ℕ → ℕ :=
    fun n L => sc * (2 * n + c₁ * (3 * L + 3) ^ d₁ + c₂ * (3 * L + 3) ^ d₂ + 3) ^ sd
  have hreplyPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary := by
    dsimp only [replyBound]
    fun_prop
  have hsigBound_le : ∀ n (msg : List Bool), sigBound n msg.length ≤
      sc * (2 * n + msg.length + 3) ^ sd := by
    intro n msg
    have h := hsc (n, msg.length)
    dsimp only [encNatPair] at h
    rw [length_encPair] at h
    simp only [encUnary_apply, List.length_replicate] at h
    exact h.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))
  have hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) := by
    intro n pk sk hkeys d req sig p hsig
    have h1 := hbound n (pk, sk) hkeys _ sig hsig
    have h2 := hsigBound_le n
      (ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening)
    have hlen :
        (ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening).length ≤
          c₂ * (3 * ((encWordPair (pk, encParam d)).length + req.2.length) + 3) ^ d₂ := by
      change (ops.reqOutTargetWord (encParam d)
        (Conservation.wordRequestDecoder.decode req.2)).length ≤ _
      have hm := hc₂ (encParam d, req.2)
      have hpair : ((encPair encBits encBits) (encParam d, req.2)).length + 1 ≤
          3 * ((encWordPair (pk, encParam d)).length + req.2.length) + 3 := by
        simp only [encWordPair, encBits_apply, length_encPair]
        omega
      simpa only [encBits_apply] using
        hm.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair d₂))
    exact h1.trans (h2.trans (Nat.mul_le_mul_left sc
      (Nat.pow_le_pow_left (by omega) sd)))
  have htargetPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
        ops.targetWord p.2.1 (ops.embedWord p.2.1 p.2.2.1) p.2.2.2)
      (encTargetArgsOf Conservation.encCreditNote) encBits := by
    have h2 := ComputableInPolyTime.snd encUnary
      (encPair encBits (encPair Conservation.encCreditNote encBits))
    exact ops.targetWord_polyTime.comp
      (h2.fst'.prod ((ops.embedWord_polyTime.comp (h2.fst'.prod h2.snd'.fst')).prod h2.snd'.snd'))
  have hForgePPT : IsOraclePPT Conservation.encNoteToken
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)) :=
    (ops.isOraclePPTOn_actNoteForgerWord hsigPoly S
      (isOraclePPT_rangeBoundedAdversaryWord hreplyPoly hboundPoly hA)).isOraclePPT
  let C : WordClawAdversary :=
    clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord ops.embedWord
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hC : IsOraclePPT encBits C :=
    isOraclePPT_clawReductionWord Conservation.creditNoteDecoder S hsigPoly ops.targetWord_polyTime
      ops.embedWord_polyTime hForgePPT
  let F_col : CollisionFinderFor Param :=
    gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hF_col : IsPPTOn (encPair encUnary encParam) (encPair encBits encBits)
      (fun p => F_col p.1 p.2) :=
    isPPTOn_gCollisionFinderWord hencParam S htargetPoly Conservation.creditNoteDecoder hForgePPT
  have hClawNeg : Negligible (fun n => Game.succProbability
      (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
        (fun d => UOV.structuredTarget (F d) (G d)) C n)) :=
    Game.Indistinguishable.negligible_succProbability hClaw C hC
  have hColNeg : Negligible (fun n => Game.succProbability
      (collisionGameFor setup G (fun _ _ _ => true) F_col n)) :=
    hG.negligible F_col hF_col
  exact negligible_of_le (hClawNeg.add hColNeg) fun n =>
    ops.actMQConservationWordGame_succProbability_le setup bound decMsg decTail F G encodeState
      refundEmbed hembed S sigBound replyBound hreplyOut hbound A n

end

end Cslib.Crypto.AnonymousToken.ACTMQ
