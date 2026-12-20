/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Encodings, word claw game, and range-bounded adversary for VOLE-ACT-MQ

Defines the shared word-level vocabulary for certifying `Cslib.Crypto.AnonymousToken.ACTMQ`
reductions in uniform strict PPT / oracle-PPT (`#7068`):

## Main results

* `Cslib.Crypto.AnonymousToken.ACTMQ.WordClawClaim`, `encWordClawClaim`, `wordClawClaimDecoder`,
  and `wordClawClaimListDecoder`: bit-string claw claims and their total decoders.
* `Cslib.Crypto.AnonymousToken.ACTMQ.targetScheme` and `targetScheme_correct`: lifts a
  `WordSignatureScheme` along a target encoder `encT : Target → List Bool`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.clawWordGame` and `WordStructuredClawUnforgeable`: word-level
  structured-target one-more claw game and assumption.
* `Cslib.Crypto.AnonymousToken.ACTMQ.requestMapCommitment` and `toActTyped`: total decoding bridge
  from word-level extracted adversaries to typed `(Message × Tail)` commitments.
* `Cslib.Crypto.AnonymousToken.ACTMQ.rangeBoundedAdversaryWord` and
  `isOraclePPT_rangeBoundedAdversaryWord`: uniform strict oracle-PPT realization of
  `ACTMQ.rangeBoundedAdversary`.

## Implementation notes

Word-level adversaries emit arbitrary bit strings processed by total decoders
(`wordPairDecoder`, `wordClawClaimListDecoder`, `Conservation.wordRequestDecoder`, and
`Decoder.pair decM decT`) rather than rejecting non-codewords under a `PartialDecoder`.
The `@[simp]` interface lemmas for `targetScheme` and `requestMapCommitment` normalize lifted
scheme operations and commitment-mapped conservation requests in downstream `PMF` law proofs.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

@[expose] public section

/-! ### Encodings and total decoders -/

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
`encProd encBits (encProd encBits encBits)`). -/
dec_structure encWordClawClaim wordClawClaimDecoder : WordClawClaim where
  message : Decoder.bits, opening : Decoder.bits, preimage : Decoder.bits

attribute [fun_prop] encWordClawClaim_message_polyTime encWordClawClaim_opening_polyTime
  encWordClawClaim_preimage_polyTime encWordClawClaim_mk_polyTime

/-- Encode a list of word-level claw claims. -/
abbrev encWordClawClaimList : List WordClawClaim ↪ List Bool :=
  encList encWordClawClaim

/-- Encoding of a triple of bit strings `(w₀, w₁, w₂)`. -/
abbrev encWordTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Total decoder for `encWordClawClaimList`, parsing any bit string via `Decoder.list`. -/
def wordClawClaimListDecoder : Decoder encWordClawClaimList :=
  Decoder.list wordClawClaimDecoder

end Encodings

/-! ### Lifted target signature scheme -/

section TargetScheme

variable (S : WordSignatureScheme) {Target : Type} (encT : Target → List Bool) (n : ℕ)

/-- Lift a `WordSignatureScheme` at parameter `n` along `encT : Target → List Bool` to a typed
`Signature.Scheme` signing encoded targets. -/
def targetScheme : Signature.Scheme (List Bool) (List Bool) Target (List Bool) where
  keyGen := S.keyGen n
  sign sk tgt := S.sign sk (encT tgt)
  verify pk tgt sig := S.verify pk (encT tgt) sig

@[simp] theorem targetScheme_keyGen : (targetScheme S encT n).keyGen = S.keyGen n := rfl

@[simp] theorem targetScheme_sign :
    (targetScheme S encT n).sign = fun sk tgt => S.sign sk (encT tgt) := rfl

@[simp] theorem targetScheme_verify :
    (targetScheme S encT n).verify = fun pk tgt sig => S.verify pk (encT tgt) sig := rfl

/-- Any `targetScheme` lifted from a `WordSignatureScheme` satisfies `Signature.Scheme.Correct`. -/
theorem targetScheme_correct : (targetScheme S encT n).Correct :=
  fun ⟨pk, sk⟩ hkeys tgt sig hsig => S.verify_sign n pk sk hkeys (encT tgt) sig hsig

end TargetScheme

/-! ### Word claw adversary, game, and assumption -/

/-- A word-level adversary in the structured-target one-more claw game: given
`encWordPair (spk, paramWord)`, queries `encWordPair (mWord, opening)` and returns an encoded
`encWordClawClaimList`. -/
abbrev WordClawAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool)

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

section ClawGame

variable {Param : Type} (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
  (S : WordSignatureScheme) (Message Tail : Param → Type)
  [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
  (encMsg : ∀ d, Message d ↪ List Bool) (decMsg : ∀ d, Decoder (encMsg d))
  (encTail : ∀ d, Tail d ↪ List Bool)
  (J : ∀ d, Message d → List Bool → Message d × Tail d)

/-- Word-level structured-target one-more claw game under parameter setup `setup`, target encoding
`encProd (encMsg d) (encTail d)`, and total decoders `decMsg d` and `wordClawClaimListDecoder`. -/
noncomputable def clawWordGame (C : WordClawAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    clawExperiment
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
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
def WordStructuredClawUnforgeable : Prop :=
  Game.Indistinguishable
    (clawWordGame encParam setup S Message Tail encMsg decMsg encTail J)
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

end ClawGame

/-! ### Commitment mapping and typed adversary lift -/

section RequestMap

variable {Nullifier Context Opening C₁ C₂ Sig : Type} (f : C₁ → C₂)

/-- Map the commitment field (`issue.commitment` / `spend.changeCommitment`) of a conservation
request. -/
def requestMapCommitment :
    Conservation.Request Nullifier Context Opening C₁ Sig →
      Conservation.Request Nullifier Context Opening C₂ Sig
  | .issue req => .issue ⟨req.ctx, req.amount, f req.commitment, req.nullifier, req.opening⟩
  | .spend req => .spend
      ⟨req.ctx, req.nullifier, req.debit, req.refund, f req.changeCommitment,
        req.oldCredit, req.oldOpening, req.oldRefund, req.signature,
        req.newNullifier, req.newCredit, req.newOpening⟩

@[simp] theorem requestMapCommitment_requestInRange (bound : ℕ)
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    requestInRange bound (requestMapCommitment f req) = requestInRange bound req := by
  cases req <;> rfl

@[simp] theorem requestMapCommitment_outputPayload
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    (requestMapCommitment f req).outputPayload = req.outputPayload := by
  cases req <;> rfl

@[simp] theorem hasSpentNullifier_map_requestMapCommitment
    [DecidableEq Nullifier] [DecidableEq Context]
    (reqs : List (Conservation.Request Nullifier Context Opening C₁ Sig))
    (ctx : Context) (nf : Nullifier) :
    Conservation.hasSpentNullifier (reqs.map (requestMapCommitment f)) ctx nf =
      Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [Conservation.hasSpentNullifier, List.any_map]
  congr 1
  funext r
  cases r <;> rfl

@[simp] theorem findNoteForgery_map_requestMapCommitment
    [DecidableEq Nullifier] [DecidableEq Context]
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

end RequestMap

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
        encSilentOption encBits <$> ProbOracleComp.query
          (requestMapCommitment (Decoder.pair decM decT).decode
            (Conservation.wordRequestDecoder.decode req.2)))
      (A n (encWordPair (spk, paramWord)))

/-! ### Reduction 1: `rangeBoundedAdversaryWord` -/

private def rangeBoundedAdversaryWordImpl (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) : Conservation.WordExtractedAdversary :=
  fun n keys =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        if requestInRange (bound n) (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound n (keys.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encSilentOption encBits none))
      (A n keys)

/-- Uniform word-level realization of `ACTMQ.rangeBoundedAdversary`: wraps
`ACTMQ.rangeBoundedAdversary (bound n)` directly by tagging each decoded `Request` with its raw
query word, returning `encSilentOption encBits none` when out of range and forwarding in-range
queries with reply truncation `replyBound n (keys.length + req.2.length) + 1`. -/
def rangeBoundedAdversaryWord (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) : Conservation.WordExtractedAdversary :=
  fun n keys =>
    ProbOracleComp.simulate
      (fun req : Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool × List Bool) (List Bool) =>
        let raw := match req with
          | .issue r => r.commitment.2
          | .spend r => r.changeCommitment.2
        some <$> (List.take (replyBound n (keys.length + raw.length) + 1) <$>
          ProbOracleComp.query ((), raw)))
      (rangeBoundedAdversary (bound n)
        (fun _ : Unit =>
          ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              (fun opt => opt.getD (encSilentOption encBits none)) <$>
                ProbOracleComp.query
                  (requestMapCommitment (·, req.2)
                    (Conservation.wordRequestDecoder.decode req.2)))
            (A n keys))
        ())

private theorem runWith_rangeBoundedAdversaryWordImpl_eq (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (keys : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (rangeBoundedAdversaryWordImpl replyBound bound A n keys) s =
      ProbOracleComp.runWith oracle (rangeBoundedAdversaryWord replyBound bound A n keys) s := by
  dsimp only [rangeBoundedAdversaryWordImpl, rangeBoundedAdversaryWord, rangeBoundedAdversary]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨⟨⟩, raw⟩ st
  simp only [requestMapCommitment_requestInRange, runWith_norm]
  split_ifs
  · cases Conservation.wordRequestDecoder.decode raw <;>
      simp only [requestMapCommitment, runWith_norm, pmf_norm, Function.comp_def] <;>
      exact congrArg (PMF.map · _) (funext fun ⟨_, _⟩ => rfl)
  · simp [runWith_norm, pmf_norm]

private theorem computableInPolyTime_requestInRange :
    ComputableInPolyTime
      (fun p : ℕ × Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) =>
        requestInRange p.1 p.2)
      (encProd encNat Conservation.encWordRequest) encBool :=
  Conservation.computableInPolyTime_requestElim
    (fun p i => decide (i.amount < p.1 ∧ 0 < p.1))
    (fun p s => decide (s.oldCredit < p.1 ∧ s.oldRefund < p.1 ∧
      s.newCredit < p.1 ∧ s.refund < p.1 ∧ s.debit < p.1))
    (ComputableInPolyTime.snd _ _) (by realize_ppt) (by realize_ppt) fun p => by
      cases p.2 <;> rfl

/-- `rangeBoundedAdversaryWord` is uniform strict oracle PPT whenever `replyBound` (unary), binary
`bound` (`encNat`), and `A` are polynomial-time. -/
theorem isOraclePPT_rangeBoundedAdversaryWord
    {replyBound : ℕ → ℕ → ℕ}
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (rangeBoundedAdversaryWord replyBound bound A) := by
  have := computableInPolyTime_requestInRange
  have himpl : IsOraclePPT encBits (rangeBoundedAdversaryWordImpl replyBound bound A) :=
    (hA.on.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
      (handler := fun (p : ℕ × List Bool) (req : Unit × List Bool) =>
        if requestInRange (bound p.1) (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound p.1 (p.2.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encSilentOption encBits none))
      (prepare := id) ComputableInPolyTime.id' (by realize_ppt)).isOraclePPT
  exact himpl.congr fun n keys _ oracle s =>
    runWith_rangeBoundedAdversaryWordImpl_eq replyBound bound A n keys oracle s

end

end Cslib.Crypto.AnonymousToken.ACTMQ
