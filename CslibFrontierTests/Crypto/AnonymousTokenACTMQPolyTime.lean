/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for polynomial-time VOLE-ACT-MQ reduction witnesses (`ACTMQPolyTime`)

Exercises `Cslib.Crypto.AnonymousToken.ACTMQ` word-level definitions, `WordActMQOps` realizations,
PPT reduction certificates, `PMF` law equalities, `(V4)` range checks, non-vacuity checks, and
the headline conservation theorem via a `module` client with ordinary imports:
* `wordClawClaimDecoder` and `wordClawClaimListDecoder` round-trips and explicit non-codeword
  total decoding behavior;
* a concrete `WordActMQOps` instance `intWordOps` over `Param := Unit`, `Message _ := ℤ`
  (`encIntBin` / `Decoder.intBin`), and `Tail _ := List Bool` (`id` binding block), with an
  explicit `(V4)` `Set.InjOn` witness on `NoteInRange 2` and an out-of-range collision example
  showing why `(V4)` range bounds are necessary;
* `actAcceptRequestWord_eq` concrete issue/spend checks, `isOraclePPT_rangeBoundedAdversaryWord`,
  `isOraclePPT_clawReductionWord`, `isPPTOn_gCollisionFinderWord`, and
  `isOraclePPTOn_actNoteForgerWord` plus `eval_*` `PMF` law equalities;
* concrete `clawWordGame` non-vacuity (`¬ WordStructuredClawUnforgeable` on `echoSigScheme` with
  probability `1` forgery), concrete `actMQConservationWordGame` evaluations (probability `0`
  on honest issue, probability `0` when an out-of-range request is dropped by `(V4)`, and
  probability `1` overspend when `echoSigScheme` is used without claw-unforgeability), unconditional
  `CollisionResistantFor` on `G _ r := r`, and an instantiation of
  `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenACTMQPolyTime

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.ACTMQ
open Cslib.Crypto.AnonymousToken.Conservation Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Total decoders for `WordClawClaim` and `List WordClawClaim` -/

private def sampleClawClaim : WordClawClaim :=
  { message := [true, false], opening := [false], preimage := [true, true] }

example : wordClawClaimDecoder.decode (encWordClawClaim sampleClawClaim) = sampleClawClaim :=
  wordClawClaimDecoder.decode_enc _

example :
    wordClawClaimListDecoder.decode (encWordClawClaimList [sampleClawClaim]) =
      [sampleClawClaim] :=
  wordClawClaimListDecoder.decode_enc _

-- Malformed word `[false]` is outside the range of `encWordClawClaimList` yet decodes cleanly to
-- `[⟨[], [], []⟩]` under the total decoder `wordClawClaimListDecoder`.
example :
    (∀ claims : List WordClawClaim, encWordClawClaimList claims ≠ [false]) ∧
      wordClawClaimListDecoder.decode [false] = [⟨[], [], []⟩] := by
  refine ⟨?_, ?_⟩
  · intro claims h
    cases claims with
    | nil => cases h
    | cons c cs =>
      have hc : 1 ≤ (encWordClawClaim c).length := by
        change 1 ≤ (encPair encBits (encPair encBits encBits) _).length
        enc_len
      have hlen : 2 ≤ (encWordClawClaimList (c :: cs)).length := by
        change 2 ≤ (encList encWordClawClaim (c :: cs)).length
        enc_len
      have h1 : (encWordClawClaimList (c :: cs)).length = 1 := congrArg List.length h
      omega
  · have hf : frames [false] = [[]] := by
      rw [frames_of_ne_nil (by decide)]
      simp [undelimit, dropDelimited]
    simp [wordClawClaimListDecoder, Decoder.list, hf, wordClawClaimDecoder, Decoder.map,
      Decoder.pair, Decoder.bits, undelimit, dropDelimited]

/-! ### 2. Concrete signature scheme, `Unit` parameter, and `ℤ`-valued `WordActMQOps` -/

private def echoSigScheme : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ msg sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

private def idSigBound (_ k : ℕ) : ℕ := k

private theorem computableInPolyTime_idSigBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => idSigBound p.1 p.2) encNatPair encUnary :=
  ComputableInPolyTime.snd encUnary encUnary

private theorem idSigBound_holds (n : ℕ) (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoSigScheme.keyGen n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (echoSigScheme.sign keys.2 msg)).support) :
    sig.length ≤ idSigBound n msg.length := by
  simp only [echoSigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact le_rfl

private def testBound (_ : ℕ) : ℕ := 2

private theorem computableInPolyTime_testBound :
    ComputableInPolyTime testBound encUnary encNat := by
  unfold testBound
  polytime

private def unitParamEnc : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private theorem computableInPolyTime_unitParamEnc :
    ComputableInPolyTime unitParamEnc unitParamEnc encBits :=
  ComputableInPolyTime.const []

private def intMsgEnc (_ : Unit) : ℤ ↪ List Bool := encIntBin
private def intMsgDec (d : Unit) : Decoder (intMsgEnc d) := Decoder.intBin
private def bitsTailEnc (_ : Unit) : List Bool ↪ List Bool := encBits
private def bitsTailDec (d : Unit) : Decoder (bitsTailEnc d) := Decoder.bits

private def fMap (_ : Unit) (r : List Bool) : ℤ := Decoder.intBin.decode r
private def gMap (_ : Unit) (r : List Bool) : List Bool := r

private def comPrefixWord (nf ctx : List Bool) (t : ℕ) : List Bool :=
  encPair encBits (encPair encBits encNat) (nf, ctx, t)

private theorem comPrefixWord_injective :
    Function.Injective (fun p : List Bool × List Bool × ℕ =>
      comPrefixWord p.1 p.2.1 p.2.2) := by
  intro ⟨nf₁, ctx₁, t₁⟩ ⟨nf₂, ctx₂, t₂⟩ h
  have hinj := (encPair encBits (encPair encBits encNat)).injective h
  simpa using hinj

private theorem binaryValue_true_cons (word : List Bool) :
    Cslib.BitString.binaryValue (true :: word) =
      2 ^ word.length + Cslib.BitString.binaryValue word := by
  induction word using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton w b ih =>
    have hcons : true :: (w ++ [b]) = (true :: w) ++ [b] := rfl
    rw [hcons, Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc, ih,
      List.length_append, List.length_singleton, Nat.pow_succ]
    omega

private theorem binaryValue_true_cons_injective :
    Function.Injective (fun word : List Bool => Cslib.BitString.binaryValue (true :: word)) := by
  intro w₁ w₂ h
  have hb₁ : 2 ^ w₁.length ≤ Cslib.BitString.binaryValue (true :: w₁) := by
    rw [binaryValue_true_cons]; omega
  have hb₂ : 2 ^ w₂.length ≤ Cslib.BitString.binaryValue (true :: w₂) := by
    rw [binaryValue_true_cons]; omega
  have hu₁ : Cslib.BitString.binaryValue (true :: w₁) < 2 ^ (w₁.length + 1) := by
    have hl := Cslib.BitString.binaryValue_lt_two_pow w₁
    rw [binaryValue_true_cons, Nat.pow_succ]
    omega
  have hu₂ : Cslib.BitString.binaryValue (true :: w₂) < 2 ^ (w₂.length + 1) := by
    have hl := Cslib.BitString.binaryValue_lt_two_pow w₂
    rw [binaryValue_true_cons, Nat.pow_succ]
    omega
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length :=
        Nat.pow_le_pow_right (by decide) hlt
      exact absurd h (Nat.ne_of_lt (lt_of_lt_of_le hu₁ (hpow.trans hb₂)))
    · have hpow : 2 ^ (w₂.length + 1) ≤ 2 ^ w₁.length :=
        Nat.pow_le_pow_right (by decide) hgt
      exact absurd h.symm (Nat.ne_of_lt (lt_of_lt_of_le hu₂ (hpow.trans hb₁)))
  have hlen' : (true :: w₁).length = (true :: w₂).length := by simp [hlen]
  exact (List.cons.inj (Cslib.BitString.binaryValue_injective_of_length_eq hlen' h)).2

private def encodeStateZ (_ : Unit) (nf ctx : List Bool) (t : ℕ) : ℤ :=
  2 * (Cslib.BitString.binaryValue (true :: comPrefixWord nf ctx t) : ℤ)

private def refundEmbedZ (_ : Unit) (x : ℕ) : ℤ := (x : ℤ)

private theorem actEmbed_injOn_two :
    Set.InjOn (actEmbed (encodeStateZ ()) (refundEmbedZ ()))
      {note : Credit.Note (List Bool) (List Bool) | NoteInRange 2 note} := by
  intro n₁ hn₁ n₂ hn₂ heq
  rcases hn₁ with ⟨_, hr₁⟩
  rcases hn₂ with ⟨_, hr₂⟩
  dsimp only [actEmbed, encodeStateZ, refundEmbedZ] at heq
  have hmod : n₁.refund = n₂.refund := by omega
  have hnat :
      Cslib.BitString.binaryValue (true :: comPrefixWord n₁.nullifier n₁.context n₁.credit) =
        Cslib.BitString.binaryValue
          (true :: comPrefixWord n₂.nullifier n₂.context n₂.credit) := by
    omega
  have hpref : comPrefixWord n₁.nullifier n₁.context n₁.credit =
      comPrefixWord n₂.nullifier n₂.context n₂.credit :=
    binaryValue_true_cons_injective hnat
  have hfields :=
    comPrefixWord_injective (a₁ := (n₁.nullifier, n₁.context, n₁.credit))
      (a₂ := (n₂.nullifier, n₂.context, n₂.credit)) hpref
  rcases n₁ with ⟨nf₁, ctx₁, cr₁, rf₁⟩
  rcases n₂ with ⟨nf₂, ctx₂, cr₂, rf₂⟩
  simp only [Prod.mk.injEq] at hfields
  rcases hfields with ⟨rfl, rfl, rfl⟩
  subst hmod
  rfl

-- Negative `(V4)` boundary example: dropping `refund < 2` breaks injectivity of `actEmbed`.
example :
    ∃ n₁ n₂ : Credit.Note (List Bool) (List Bool),
      n₁ ≠ n₂ ∧
        actEmbed (encodeStateZ ()) (refundEmbedZ ()) n₁ =
          actEmbed (encodeStateZ ()) (refundEmbedZ ()) n₂ := by
  let base : ℤ := encodeStateZ () [] [] 0
  have hdiff : encodeStateZ () [] [] 0 ≤ encodeStateZ () [true] [] 0 := by
    have h1 : Cslib.BitString.binaryValue (true :: comPrefixWord [] [] 0) <
        2 ^ ((comPrefixWord [] [] 0).length + 1) := by
      have := Cslib.BitString.binaryValue_lt_two_pow (comPrefixWord [] [] 0)
      rw [binaryValue_true_cons, Nat.pow_succ]; omega
    have h2 : 2 ^ (comPrefixWord [true] [] 0).length ≤
        Cslib.BitString.binaryValue (true :: comPrefixWord [true] [] 0) := by
      rw [binaryValue_true_cons]; omega
    have hlen : (comPrefixWord [] [] 0).length + 1 ≤ (comPrefixWord [true] [] 0).length := by
      simp [comPrefixWord, encPair_apply, encBits_apply]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
    dsimp only [encodeStateZ]
    omega
  let delta : ℕ := (encodeStateZ () [true] [] 0 - base).toNat
  refine ⟨⟨[], [], 0, delta⟩, ⟨[true], [], 0, 0⟩, by decide, ?_⟩
  simp only [actEmbed, refundEmbedZ]
  omega

private def intWordOps :
    WordActMQOps unitParamEnc intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ where
  canonMsgWord _ w := encIntBin (Decoder.intBin.decode w)
  canonTailWord _ w := w
  addMsgWord _ w₁ w₂ := encIntBin (Decoder.intBin.decode w₁ + Decoder.intBin.decode w₂)
  fWord _ r := encIntBin (Decoder.intBin.decode r)
  gWord _ r := r
  encodeStateWord _ nf ctx t := encIntBin (encodeStateZ () nf ctx t)
  refundEmbedWord _ x := encIntBin (refundEmbedZ () x)
  canonMsgWord_polyTime := by
    have hs := ComputableInPolyTime.snd encBits encBits
    have hd := computableInPolyTime_decodeIntBin.comp hs
    exact hd.of_enc_eq fun _ => rfl
  canonTailWord_polyTime := ComputableInPolyTime.snd encBits encBits
  addMsgWord_polyTime := by
    have hrest := ComputableInPolyTime.snd encBits (encPair encBits encBits)
    have h1 := computableInPolyTime_decodeIntBin.comp hrest.fst'
    have h2 := computableInPolyTime_decodeIntBin.comp hrest.snd'
    exact (ComputableInPolyTime.intBin_add.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  fWord_polyTime :=
    (computableInPolyTime_decodeIntBin.comp (ComputableInPolyTime.snd encBits encBits)).of_enc_eq
      fun _ => rfl
  gWord_polyTime := ComputableInPolyTime.snd encBits encBits
  encodeStateWord_polyTime := by
    have h2 := ComputableInPolyTime.snd encBits Conservation.encComInput
    have hnf := encComInput_nullifier_polyTime h2
    have hctx := encComInput_context_polyTime h2
    have ht := encComInput_credit_polyTime h2
    have hpref : ComputableInPolyTime
        (fun p : List Bool × ComInput => comPrefixWord p.2.nullifier p.2.context p.2.credit)
        (encPair encBits encComInput) encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits (encPair encBits encNat))
        (encOut := encBits) fun _ => rfl).comp (hnf.prod (hctx.prod ht))
    have hcons := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hpref
    have hbv := ComputableInPolyTime.bitsBinaryValue.comp hcons
    have hcast := ComputableInPolyTime.intBin_natCast.comp hbv
    have hmul := ComputableInPolyTime.intBin_mul.comp
      ((ComputableInPolyTime.const (2 : ℤ)).prod hcast)
    exact hmul.of_enc_eq fun _ => rfl
  refundEmbedWord_polyTime :=
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encBits encNat)).of_enc_eq
      fun _ => rfl
  canonMsgWord_eq := fun () _ => rfl
  canonTailWord_eq := fun () _ => rfl
  addMsgWord_eq := fun () _ _ => rfl
  fWord_eq := fun () _ => rfl
  gWord_eq := fun () _ => rfl
  encodeStateWord_eq := fun () _ _ _ => rfl
  refundEmbedWord_eq := fun () _ => rfl

private theorem collisionResistant_gMap :
    CollisionResistantFor unitParamEnc (fun _ => PMF.pure ()) gMap := by
  refine CollisionResistantForOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n d m₁ m₂, isCollisionFor gMap (fun _ _ _ => true) n d m₁ m₂ = false := by
    intro n d m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollisionFor_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (collisionGameFor (fun _ => PMF.pure ()) gMap (fun _ _ _ => true) adv n)) =
      fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGameFor, Game.withSetup, collisionExperiment,
      hfalse, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

/-! ### 3. Concrete adversaries, certificates, `eval` laws, and non-vacuity checks -/

private def sampleNote : Credit.Note (List Bool) (List Bool) :=
  { nullifier := [false], context := [true], credit := 1, refund := 0 }

private def sampleIssueReq : IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    amount := 1
    commitment := intWordOps.comWord [] [false] [true] 1 []
    nullifier := [false]
    opening := [] }

private def sampleOutOfRangeIssueReq :
    IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    amount := 2
    commitment := intWordOps.comWord [] [false] [true] 2 []
    nullifier := [false]
    opening := [] }

private def sampleSpendForgedReq :
    SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    nullifier := [false]
    debit := 1
    refund := 0
    changeCommitment := intWordOps.comWord [] [true] [true] 0 []
    oldCredit := 1
    oldOpening := []
    oldRefund := 0
    signature := intWordOps.targetWord [] (intWordOps.embedWord [] sampleNote) []
    newNullifier := [true]
    newCredit := 0
    newOpening := [] }

-- Concrete `actAcceptRequestWord_eq` check on an honest issuance request and forged spend request.
example (n : ℕ) (spk : List Bool) :
    intWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) spk []
        (.issue sampleIssueReq) =
      Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
        (actTag (refundEmbedZ ())) (targetScheme echoSigScheme (encPair (intMsgEnc ())
          (bitsTailEnc ())) n) spk []
        (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
          (.issue sampleIssueReq)) :=
  intWordOps.actAcceptRequestWord_eq echoSigScheme n () spk [] (.issue sampleIssueReq)

example (n : ℕ) (spk : List Bool) :
    intWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) spk []
        (.spend sampleSpendForgedReq) =
      Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
        (actTag (refundEmbedZ ())) (targetScheme echoSigScheme (encPair (intMsgEnc ())
          (bitsTailEnc ())) n) spk []
        (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
          (.spend sampleSpendForgedReq)) :=
  intWordOps.actAcceptRequestWord_eq echoSigScheme n () spk [] (.spend sampleSpendForgedReq)

private def honestIssueAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue sampleIssueReq))
  return [true]

private theorem isOraclePPT_honestIssueAdversary : IsOraclePPT encBits honestIssueAdversary := by
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.issue sampleIssueReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [honestIssueAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

private def outOfRangeIssueAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue sampleOutOfRangeIssueReq))
  return [true]

private theorem isOraclePPT_outOfRangeIssueAdversary :
    IsOraclePPT encBits outOfRangeIssueAdversary := by
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.issue sampleOutOfRangeIssueReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [outOfRangeIssueAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

private def forgingSpendAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.spend sampleSpendForgedReq))
  return [true]

private theorem isOraclePPT_forgingSpendAdversary :
    IsOraclePPT encBits forgingSpendAdversary := by
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.spend sampleSpendForgedReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [forgingSpendAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

-- Concrete PPT reduction certificates and exact `PMF` law checks on `intWordOps`.
example :
    IsOraclePPT encBits
      (clawReductionWord Conservation.creditNoteDecoder echoSigScheme idSigBound
        intWordOps.targetWord intWordOps.embedWord
        (intWordOps.actNoteForgerWord idSigBound echoSigScheme
          (rangeBoundedAdversaryWord idSigBound testBound honestIssueAdversary))) :=
  isOraclePPT_clawReductionWord Conservation.creditNoteDecoder echoSigScheme
    computableInPolyTime_idSigBound intWordOps.targetWord_polyTime intWordOps.embedWord_polyTime
    (intWordOps.isOraclePPTOn_actNoteForgerWord computableInPolyTime_idSigBound echoSigScheme
      (isOraclePPT_rangeBoundedAdversaryWord computableInPolyTime_idSigBound
        computableInPolyTime_testBound isOraclePPT_honestIssueAdversary)).isOraclePPT

example :
    IsPPTOn (encPair encUnary unitParamEnc) (encPair encBits encBits)
      (fun p =>
        gCollisionFinderWord unitParamEnc echoSigScheme
          (fun _ paramWord note r => intWordOps.targetWord paramWord
            (intWordOps.embedWord paramWord note) r)
          Conservation.creditNoteDecoder
          (intWordOps.actNoteForgerWord idSigBound echoSigScheme honestIssueAdversary)
            p.1 p.2) := by
  have h2 := ComputableInPolyTime.snd encUnary
    (encPair encBits (encPair Conservation.encCreditNote encBits))
  have hembed :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
          intWordOps.embedWord p.2.1 p.2.2.1)
        (encPair encUnary (encPair encBits (encPair Conservation.encCreditNote encBits)))
        encBits :=
    (intWordOps.embedWord_polyTime.comp (h2.fst'.prod h2.snd'.fst')).of_enc_eq fun p => by
      dsimp only [Function.comp_def]
  have htargetPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
        intWordOps.targetWord p.2.1 (intWordOps.embedWord p.2.1 p.2.2.1) p.2.2.2)
      (encTargetArgsOf Conservation.encCreditNote) encBits :=
    (intWordOps.targetWord_polyTime.comp (h2.fst'.prod (hembed.prod h2.snd'.snd'))).of_enc_eq
      fun p => by
        dsimp only [Function.comp_def]
  exact isPPTOn_gCollisionFinderWord computableInPolyTime_unitParamEnc echoSigScheme
    (targetWord := fun _ paramWord note r =>
      intWordOps.targetWord paramWord (intWordOps.embedWord paramWord note) r)
    htargetPoly Conservation.creditNoteDecoder
    (intWordOps.isOraclePPTOn_actNoteForgerWord computableInPolyTime_idSigBound echoSigScheme
      isOraclePPT_honestIssueAdversary).isOraclePPT

example (n : ℕ) :
    ProbComp.eval (runExtractedWord echoSigScheme
      (fun _ paramWord note r => intWordOps.targetWord paramWord
        (intWordOps.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (intWordOps.actNoteForgerWord idSigBound echoSigScheme honestIssueAdversary) n
      (unitParamEnc ())) =
      ProbComp.eval (runExtracted (targetScheme echoSigScheme (encPair (intMsgEnc ())
          (bitsTailEnc ())) n)
        (Credit.target (actCom (fMap ()) (gMap ()) (encodeStateZ ())) (actTag (refundEmbedZ ())))
        (Conservation.noteForger (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
          (actTag (refundEmbedZ ()))
          (targetScheme echoSigScheme (encPair (intMsgEnc ()) (bitsTailEnc ())) n)
          (toActTyped (intMsgDec ()) (bitsTailDec ()) honestIssueAdversary n
            (unitParamEnc ())))) :=
  intWordOps.eval_runExtracted_actNoteForgerWord_eq echoSigScheme idSigBound
    (fun m pk sk hkeys => idSigBound_holds m (pk, sk) hkeys) honestIssueAdversary n ()

-- Non-vacuity of `WordStructuredClawUnforgeable`: a zero-query PPT claw forger breaks
-- `echoSigScheme` with probability `1`.
private def echoClawClaim : WordClawClaim :=
  { message := encIntBin 0, opening := [], preimage := encPair encIntBin encBits (0, []) }

private def echoClawForger : WordClawAdversary := fun _ _ =>
  pure (encWordClawClaimList [echoClawClaim])

private theorem isOraclePPT_echoClawForger : IsOraclePPT encBits echoClawForger := by
  unfold echoClawForger
  ppt

private theorem not_wordStructuredClawUnforgeable_echoSigScheme :
    ¬ WordStructuredClawUnforgeable unitParamEnc (fun _ => PMF.pure ()) echoSigScheme
        (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
        (fun d => UOV.structuredTarget (fMap d) (gMap d)) := by
  intro hClaw
  have hneg := Game.Indistinguishable.negligible_succProbability hClaw echoClawForger
    isOraclePPT_echoClawForger
  have hprob : ∀ n : ℕ,
      Game.succProbability
        (clawWordGame unitParamEnc (fun _ => PMF.pure ()) echoSigScheme
          (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
          (fun d => UOV.structuredTarget (fMap d) (gMap d)) echoClawForger n) = 1 := by
    intro n
    have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
    simp only [Game.succProbability, clawWordGame, Game.withSetup_pure, clawExperiment, runClaw,
      WordClawAdversary.toTyped, echoClawForger, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
      ProbOracleComp.runLog, ProbOracleComp.runState, ProbOracleComp.simulate_pure,
      map_pure, wordClawClaimListDecoder.decode_enc, OracleComp.interpret_pure,
      StateT.run_pure, PMF.pure_map]
    have hmsg0 : (intMsgDec ()).decode echoClawClaim.message = 0 := Decoder.intBin.decode_enc 0
    have h0 : Decoder.intBin.decode [] = 0 := by
      simp [Decoder.intBin, decodeIntBin, Decoder.nat, ofBits]
    have hacc : clawAccept (targetScheme echoSigScheme (encPair (intMsgEnc ()) (bitsTailEnc ())) n)
        (UOV.structuredTarget (fMap ()) (gMap ()))
        { publicKey := []
          claims := ([echoClawClaim]).map
            fun c => ⟨(intMsgDec ()).decode c.message, c.opening, c.preimage⟩
          log := [] } = true := by
      rw [List.map_cons, List.map_nil, hmsg0]
      simp [clawAccept, echoClawClaim, targetScheme, echoSigScheme, UOV.structuredTarget,
        fMap, gMap, intMsgEnc, bitsTailEnc, h0]
    rw [hacc]
    simp
  exact not_negligible_const one_ne_zero (by simpa [hprob] using hneg)

-- Concrete `actMQConservationWordGame` evaluations:
-- 1) honest in-range issuance has win probability `0`;
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme honestIssueAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode (encWordRequest (.issue sampleIssueReq)) =
      .issue sampleIssueReq := Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, honestIssueAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            ((.issue sampleIssueReq :
              Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
                (List Bool)))) = true := by
    simp [requestInRange, testBound, requestMapCommitment, sampleIssueReq]
  simp only [hbound, ↓reduceIte, ProbOracleComp.runLogWith, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_map, ProbOracleComp.logOracle_run,
    Conservation.extractedIssuerOracle, List.map_nil]
  have hc :
      intWordOps.comWord [] [false] [true] 1 [] =
        encPair (intMsgEnc ()) (bitsTailEnc ())
          (actCom (fMap ()) (gMap ()) (encodeStateZ ()) [false] [true] 1 []) :=
    intWordOps.comWord_eq () [false] [true] 1 []
  have hacc : Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
      (actTag (refundEmbedZ ()))
      (targetScheme echoSigScheme (encPair (intMsgEnc ()) (bitsTailEnc ())) n) [] []
      (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
        (.issue sampleIssueReq)) = true := by
    simp only [requestMapCommitment, sampleIssueReq]
    rw [hc, (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode_enc]
    simp [Conservation.acceptRequest, Conservation.acceptLocal]
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [hacc, ↓reduceIte, targetScheme_sign, hsign, map_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn, Conservation.spends,
    requestMapCommitment, sampleIssueReq]

-- 2) `(V4)` out-of-range issuance (`amount = 2`) is rejected by `rangeBoundedAdversary`
-- (`prob = 0`);
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme outOfRangeIssueAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.issue sampleOutOfRangeIssueReq)) = .issue sampleOutOfRangeIssueReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, outOfRangeIssueAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            ((.issue sampleOutOfRangeIssueReq :
              Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
                (List Bool)))) = false := by
    simp [requestInRange, testBound, requestMapCommitment, sampleOutOfRangeIssueReq]
  simp only [hbound, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_map, ProbOracleComp.runState_pure, StateT.run_map, StateT.run_pure]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn, Conservation.spends]

-- 3) uncertified spend against `echoSigScheme` succeeds in violating conservation (`prob = 1`).
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme forgingSpendAdversary n true = 1 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.spend sampleSpendForgedReq)) = .spend sampleSpendForgedReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, forgingSpendAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            (.spend sampleSpendForgedReq)) = true := by
    simp [requestInRange, testBound, requestMapCommitment, sampleSpendForgedReq]
  simp only [hbound, ↓reduceIte, ProbOracleComp.runLogWith, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_map, ProbOracleComp.logOracle_run,
    Conservation.extractedIssuerOracle, List.map_nil]
  have hc2 :
      intWordOps.comWord [] [true] [true] 0 [] =
        encPair (intMsgEnc ()) (bitsTailEnc ())
          (actCom (fMap ()) (gMap ()) (encodeStateZ ()) [true] [true] 0 []) :=
    intWordOps.comWord_eq () [true] [true] 0 []
  have he :
      intWordOps.embedWord [] sampleNote =
        intMsgEnc () (actEmbed (encodeStateZ ()) (refundEmbedZ ()) sampleNote) :=
    intWordOps.embedWord_eq () sampleNote
  have ht :
      intWordOps.targetWord [] (intWordOps.embedWord [] sampleNote) [] =
        encPair (intMsgEnc ()) (bitsTailEnc ())
          (UOV.structuredTarget (fMap ()) (gMap ())
            ((intMsgDec ()).decode (intWordOps.embedWord [] sampleNote)) []) :=
    intWordOps.targetWord_eq () (intWordOps.embedWord [] sampleNote) []
  have hacc : Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
      (actTag (refundEmbedZ ()))
      (targetScheme echoSigScheme (encPair (intMsgEnc ()) (bitsTailEnc ())) n) [] []
      (requestMapCommitment (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
        (.spend sampleSpendForgedReq)) = true := by
    simp only [requestMapCommitment, sampleSpendForgedReq]
    rw [hc2, ht, he, (intMsgDec ()).decode_enc,
      (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode_enc]
    simp [Conservation.acceptRequest, Conservation.acceptLocal, Conservation.hasSpentNullifier,
      Conservation.SpendRequest.inputNote, targetScheme_verify, echoSigScheme,
      credit_target_actCom_actTag, sampleNote]
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [hacc, ↓reduceIte, targetScheme_sign, hsign, map_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn,
    Conservation.spends, requestMapCommitment, sampleSpendForgedReq]

-- Headline theorem instantiation on `intWordOps` and `gMap` (`CollisionResistantFor` proved
-- above): assuming `WordStructuredClawUnforgeable` on `S`, any PPT adversary such as
-- `forgingSpendAdversary` has negligible winning probability in `actMQConservationWordGame`.
example (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable unitParamEnc (fun _ => PMF.pure ()) S
      (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
      (fun d => UOV.structuredTarget (fMap d) (gMap d))) :
    Negligible (fun n => Game.succProbability
      (actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
        intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
        S forgingSpendAdversary n)) :=
  negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    computableInPolyTime_unitParamEnc (fun _ => PMF.pure ()) testBound
    computableInPolyTime_testBound intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
    intWordOps (fun _ _ _ => actEmbed_injOn_two) S hClaw collisionResistant_gMap
    forgingSpendAdversary isOraclePPT_forgingSpendAdversary

end CslibFrontierTests.Crypto.AnonymousTokenACTMQPolyTime
