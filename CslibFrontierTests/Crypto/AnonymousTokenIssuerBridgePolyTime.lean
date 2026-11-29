/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for polynomial-time draft-issuer bridge witnesses (`IssuerBridgePolyTime`)

Exercises `Cslib.Crypto.AnonymousToken.IssuerBridge` word-level definitions, PPT certificates,
`PMF` law equalities, and headline conservation bounds via a `module` client with ordinary imports:
* `rfl` word-layout checks for `encDraftIssueRequest`, `encDraftSpendRequest`, `encIssueAgreement`,
  `encSpendReply`, `encAgreedTicket`, and `encIssuerState`;
* total-decoder round-trips (`draftIssueRequestDecoder`, `draftSpendRequestDecoder`,
  `draftQueryDecoder`) and explicit non-codeword behavior for `draftQueryDecoder`;
* both a stateless (`constPolicy`) and a genuinely stateful (`histPolicy`, tracking cumulative
  context length in `ℕ` under `encUnary` and sampling its initial state via `ProbComp.uniform Bool`)
  `WordIssuerPolicy` certified via `WordIssuerPolicy.IsPPT`;
* concrete `WordDraftAdversary` fixtures (`simpleDraftAdversary`, `collidingDraftAdversary`)
  exercising `isOraclePPT_bridgeAdversaryWord`, `eval_bridgeAdversaryWord_eq`, and
  `eval_extractedDraftConservationWordGame_eq`;
* concrete `extractedDraftConservationWordGame` evaluations (probability-`1` overspend under
  `constHash` and probability-`0` honest run under `histPolicy`), plus concrete `idHash`/adversary
  instantiations of `negligible_extractedDraftConservationWordGame` from `S.EUFCMA`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenIssuerBridgePolyTime

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.IssuerBridge
open Cslib.Crypto.AnonymousToken.Conservation Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Word-layout equalities, total decoding, and malformed input behavior -/

example (r : DraftIssueRequest (List Bool) (List Bool) (List Bool)) :
    encDraftIssueRequest r =
      (encPair encNat (encPair encBits (encPair encBits encBits)))
        (r.ticket, r.commitment, r.nullifier, r.opening) :=
  rfl

example (s : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    encDraftSpendRequest s =
      (encPair encBits (encPair encBits (encPair encNat
        (encPair encBits (encPair encNat (encPair encBits
          (encPair encNat (encPair encBits (encPair encBits
            (encPair encNat encBits))))))))))
        (s.ctx, s.nullifier, s.debit, s.changeCommitment, s.oldCredit,
          s.oldOpening, s.oldRefund, s.signature, s.newNullifier, s.newCredit, s.newOpening) :=
  rfl

example (a : IssueAgreement) :
    encIssueAgreement a = encPair encNat encNat (a.ticket, a.amount) :=
  rfl

example (r : SpendReply (List Bool)) :
    encSpendReply r = encPair encNat encBits (r.refund, r.signature) :=
  rfl

example (t : AgreedTicket (List Bool)) :
    encAgreedTicket t = encPair encBits encNat (t.ctx, t.amount) :=
  rfl

example (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ℕ) :
    encIssuerState encUnary st =
      (encPair encUnary (encPair (encList encAgreedTicket)
        (encPair (encList encNat) encRequestLog)))
        (st.policyState, st.pending, st.consumed, st.accepted) :=
  rfl

private def sampleIssueDraftReq : DraftIssueRequest (List Bool) (List Bool) (List Bool) :=
  { ticket := 0, commitment := [], nullifier := [false], opening := [] }

private def sampleSpendDraftReq :
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    nullifier := [false]
    debit := 10
    changeCommitment := []
    oldCredit := 10
    oldOpening := []
    oldRefund := 0
    signature := wordTag [] 0
    newNullifier := [true]
    newCredit := 0
    newOpening := [] }

example :
    draftIssueRequestDecoder.decode (encDraftIssueRequest sampleIssueDraftReq) =
      sampleIssueDraftReq :=
  draftIssueRequestDecoder.decode_enc _

example :
    draftSpendRequestDecoder.decode (encDraftSpendRequest sampleSpendDraftReq) =
      sampleSpendDraftReq :=
  draftSpendRequestDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.agreeIssue [true] [false])) =
      .agreeIssue [true] [false] :=
  draftQueryDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.issue sampleIssueDraftReq)) =
      .issue sampleIssueDraftReq :=
  draftQueryDecoder.decode_enc _

example :
    draftQueryDecoder.decode (encDraftQuery (.spend sampleSpendDraftReq)) =
      .spend sampleSpendDraftReq :=
  draftQueryDecoder.decode_enc _

-- Truncated non-codeword `[false]` is outside the range of `encDraftQuery` yet total decoding maps
-- it cleanly to `.agreeIssue [] []`.
example :
    (∀ ctx hint, encDraftQuery (.agreeIssue ctx hint) ≠ [false]) ∧
      draftQueryDecoder.decode [false] = .agreeIssue [] [] := by
  refine ⟨?_, ?_⟩
  · intro ctx hint h
    have hlen : 2 ≤ (encDraftQuery (.agreeIssue ctx hint)).length := by
      change 2 ≤ (encSum (encPair encBits encBits)
        (encSum encDraftIssueRequest encDraftSpendRequest) (.inl (ctx, hint))).length
      enc_len
    have : (encDraftQuery (.agreeIssue ctx hint)).length = 1 := congrArg List.length h
    omega
  · simp [draftQueryDecoder, Decoder.map, Decoder.sum, Decoder.pair, Decoder.bits,
      unframe, dropFrame]
    rfl

/-! ### 2. Concrete signature schemes, hashes, stateless & stateful policies, and adversaries -/

private def identitySigScheme : WordSignatureScheme where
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
    (_ : keys ∈ (ProbComp.eval (identitySigScheme.keyGen n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (identitySigScheme.sign keys.2 msg)).support) :
    sig.length ≤ idSigBound n msg.length := by
  simp only [identitySigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact le_rfl

private def constHash (_ _ : List Bool) : List Bool := []

private theorem computableInPolyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encPair encBits encBits) encBits := by
  unfold constHash
  polytime

private def idHash (_ m : List Bool) : List Bool := m

private theorem computableInPolyTime_idHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => idHash p.1 p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.snd _ _

private theorem collisionResistant_idHash : CollisionResistant idHash := by
  refine CollisionResistantOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n k m₁ m₂, isCollision idHash (fun _ _ => true) n k m₁ m₂ = false := by
    intro n k m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollision_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (ProbComp.eval (collisionGame idHash (fun _ _ => true) adv n))) = fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGame, hfalse, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

/-- Stateless issuer policy agreeing to initial balance `1` and refund `0`. -/
private def constPolicy : WordIssuerPolicy Bool encBool where
  policy _ _ :=
    { init := pure false
      agreeIssue := fun _ _ pst => pure (some 1, pst)
      chooseRefund := fun _ _ _ _ pst => pure (some 0, pst) }

private theorem constPolicy_isPPT : constPolicy.IsPPT (fun _ _ => 0) where
  init := by
    unfold constPolicy
    ppt
  agreeIssue := by
    unfold constPolicy
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × Bool =>
          ((some 1, p.2.2) : Option ℕ × Bool))
        (encPair encParamInput (encPair (encPair encBits encBits) encBool))
        (encPair (encOption encNat) encBool) :=
      (ComputableInPolyTime.const (encOut := encOption encNat) (some 1)).prod
        ((ComputableInPolyTime.snd _ _).snd')
    exact hf.isPPTOn
  chooseRefund := by
    unfold constPolicy
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × Bool =>
          ((some 0, p.2.2) : Option ℕ × Bool))
        (encPair encParamInput (encPair (encPair encBits (encPair encBits (encPair encNat encBits)))
          encBool))
        (encPair (encOption encNat) encBool) :=
      (ComputableInPolyTime.const (encOut := encOption encNat) (some 0)).prod
        ((ComputableInPolyTime.snd _ _).snd')
    exact hf.isPPTOn
  policyGrowth_polyBounded :=
    (ComputableInPolyTime.const (encIn := encParamInput) (encOut := encUnary) 0).polyBounded_length
  agreeIssue_state_le := by
    intro n ck ctx hint pst res hres
    simp only [constPolicy, StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    simp
  chooseRefund_state_le := by
    intro n ck ctx nf debit cc pst res hres
    simp only [constPolicy, StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    simp

/-- Stateful probabilistic issuer policy sampling initial state in `Fin 2` (`0` or `1`), tracking
cumulative encoded context length across queries, and returning refund `0` or `1` from state. -/
private noncomputable def histPolicy : WordIssuerPolicy ℕ encUnary where
  policy _ _ :=
    { init := do
        let b ← ProbComp.uniform Bool
        return (if b then 1 else 0 : ℕ)
      agreeIssue := fun ctx _ pst => pure (some 2, pst + ctx.length)
      chooseRefund := fun ctx _ _ _ pst =>
        pure (if pst < 1 then some 0 else some 1, pst + ctx.length) }

private theorem histPolicy_isPPT : histPolicy.IsPPT (fun _ x => x.length) where
  init := by
    unfold histPolicy
    have hpost : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Bool => (if p.2 then 1 else 0 : ℕ))
        (encPair encParamInput encBool) encUnary :=
      (ComputableInPolyTime.ite (ComputableInPolyTime.snd encParamInput encBool)
        (ComputableInPolyTime.const (encOut := encUnary) 1)
        (ComputableInPolyTime.const (encOut := encUnary) 0)).of_enc_eq fun p => by
        cases p.2 <;> rfl
    simpa only [bind_pure_comp] using (isPPTOn_uniform_bool encParamInput).map_with hpost
  agreeIssue := by
    unfold histPolicy
    let E := encPair encParamInput (encPair (encPair encBits encBits) encUnary)
    have hctx : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × ℕ => p.2.1.1.length)
        E encUnary :=
      ComputableInPolyTime.length_bits.comp
        (((ComputableInPolyTime.snd encParamInput
          (encPair (encPair encBits encBits) encUnary)).fst').fst')
    have hpst : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × ℕ => p.2.2)
        E encUnary :=
      (ComputableInPolyTime.snd _ _).snd'
    have hsum : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) × ℕ => p.2.2 + p.2.1.1.length)
        E encUnary :=
      ComputableInPolyTime.unary_add.comp (hpst.prod hctx)
    exact ((ComputableInPolyTime.const (encOut := encOption encNat) (some 2)).prod hsum).isPPTOn
  chooseRefund := by
    unfold histPolicy
    let E := encPair encParamInput
      (encPair (encPair encBits (encPair encBits (encPair encNat encBits))) encUnary)
    have hctx : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × ℕ => p.2.1.1.length)
        E encUnary :=
      ComputableInPolyTime.length_bits.comp
        (((ComputableInPolyTime.snd encParamInput
          (encPair (encPair encBits (encPair encBits (encPair encNat encBits)))
            encUnary)).fst').fst')
    have hpst : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × ℕ => p.2.2)
        E encUnary :=
      (ComputableInPolyTime.snd _ _).snd'
    have hlt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × ℕ =>
          decide (p.2.2 < 1))
        E encBool :=
      ComputableInPolyTime.unary_lt.comp (hpst.prod (ComputableInPolyTime.const 1))
    have href : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × ℕ =>
          if p.2.2 < 1 then some 0 else some 1)
        E (encOption encNat) :=
      (ComputableInPolyTime.ite hlt
        (ComputableInPolyTime.const (encOut := encOption encNat) (some 0))
        (ComputableInPolyTime.const (encOut := encOption encNat) (some 1))).of_enc_eq
        fun p => by by_cases h : p.2.2 < 1 <;> simp [h]
    have hsum : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × ℕ =>
          p.2.2 + p.2.1.1.length)
        E encUnary :=
      ComputableInPolyTime.unary_add.comp (hpst.prod hctx)
    exact (href.prod hsum).isPPTOn
  policyGrowth_polyBounded := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.snd encUnary encBits)).polyBounded_length
  agreeIssue_state_le := by
    intro n ck ctx hint pst res hres
    simp only [histPolicy, StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    dsimp only
    enc_len
  chooseRefund_state_le := by
    intro n ck ctx nf debit cc pst res hres
    simp only [histPolicy, StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    dsimp only
    enc_len

private def rangeBound (_ : ℕ) : ℕ := 20

private theorem computableInPolyTime_rangeBound :
    ComputableInPolyTime rangeBound encUnary encNat := by
  unfold rangeBound
  polytime

/-- Honest draft adversary agreeing and issuing one note under `[true]`, with no spends. -/
private def simpleDraftAdversary : WordDraftAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encDraftQuery (.agreeIssue [true] []))
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encDraftQuery (.issue sampleIssueDraftReq))
  return [true]

private theorem isOraclePPT_simpleDraftAdversary : IsOraclePPT encBits simpleDraftAdversary := by
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.agreeIssue [true] []))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun _ : (ℕ × List Bool) × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.issue sampleIssueDraftReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [simpleDraftAdversary, bind_pure_comp, bind_assoc] using
    (hq1.bind_with (hq2.map hret)).isOraclePPT

/-- Colliding draft adversary agreeing `[true]`, issuing `1` unit under `constHash`, and then
spending a forged `10`-unit note under the colliding commitment `[]`. -/
private def collidingDraftAdversary : WordDraftAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encDraftQuery (.agreeIssue [true] []))
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encDraftQuery (.issue sampleIssueDraftReq))
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encDraftQuery (.spend sampleSpendDraftReq))
  return [true]

private theorem isOraclePPT_collidingDraftAdversary :
    IsOraclePPT encBits collidingDraftAdversary := by
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.agreeIssue [true] []))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun _ : (ℕ × List Bool) × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.issue sampleIssueDraftReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hq3 : IsOraclePPTOn (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits
      (fun _ : ((ℕ × List Bool) × List Bool) × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.spend sampleSpendDraftReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [collidingDraftAdversary, bind_pure_comp, bind_assoc] using
    (hq1.bind_with (hq2.bind_with (hq3.map hret))).isOraclePPT

/-! ### 3. Certified PPT witnesses and exact `PMF` law equalities -/

example :
    IsOraclePPT encBits
      (bridgeAdversaryWord idSigBound (wordNoteCom constHash) wordTag identitySigScheme
        constPolicy rangeBound collidingDraftAdversary) :=
  isOraclePPT_bridgeAdversaryWord computableInPolyTime_idSigBound
    (computableInPolyTime_wordNoteCom computableInPolyTime_constHash)
    computableInPolyTime_wordTag identitySigScheme constPolicy_isPPT
    computableInPolyTime_rangeBound isOraclePPT_collidingDraftAdversary

example :
    IsOraclePPT encBits
      (bridgeAdversaryWord idSigBound (wordNoteCom idHash) wordTag identitySigScheme
        histPolicy rangeBound simpleDraftAdversary) :=
  isOraclePPT_bridgeAdversaryWord computableInPolyTime_idSigBound
    (computableInPolyTime_wordNoteCom computableInPolyTime_idHash)
    computableInPolyTime_wordTag identitySigScheme histPolicy_isPPT
    computableInPolyTime_rangeBound isOraclePPT_simpleDraftAdversary

example (n : ℕ) (ck : List Bool) :
    ProbComp.eval (extractedConservationExperiment (wordNoteCom constHash n ck) Prod.mk
      (pairScheme identitySigScheme wordTag n)
      ((bridgeAdversaryWord idSigBound (wordNoteCom constHash) wordTag identitySigScheme
        histPolicy rangeBound collidingDraftAdversary).toTyped n ck)) =
      ProbComp.eval (extractedConservationExperiment (wordNoteCom constHash n ck) Prod.mk
        (pairScheme identitySigScheme wordTag n)
        (bridgeAdversary (wordNoteCom constHash n ck) Prod.mk
          (pairScheme identitySigScheme wordTag n) (histPolicy.policy n ck) (rangeBound n)
          (collidingDraftAdversary.toTyped n ck))) :=
  eval_bridgeAdversaryWord_eq idSigBound (wordNoteCom constHash) wordTag identitySigScheme
    idSigBound_holds histPolicy rangeBound collidingDraftAdversary n ck

example (n : ℕ) :
    ProbComp.eval (extractedDraftConservationWordGame identitySigScheme constHash
        histPolicy rangeBound collidingDraftAdversary n) =
      ProbComp.eval (extractedConservationWordGame identitySigScheme constHash
        (bridgeAdversaryWord idSigBound (wordNoteCom constHash) wordTag identitySigScheme
          histPolicy rangeBound collidingDraftAdversary) n) :=
  eval_extractedDraftConservationWordGame_eq idSigBound identitySigScheme idSigBound_holds
    constHash histPolicy rangeBound collidingDraftAdversary n

/-! ### 4. Concrete word-game evaluations and headline instantiations -/

-- Under `constHash` and `constPolicy`, `collidingDraftAdversary` overspends `10 > 1` and wins
-- `extractedDraftConservationWordGame` with probability `1`.
example (n : ℕ) :
    ProbComp.eval (extractedDraftConservationWordGame identitySigScheme constHash
      constPolicy rangeBound collidingDraftAdversary n) true = 1 := by
  simp only [extractedDraftConservationWordGame, extractedDraftConservationExperiment,
    runExtractedDraftConservation, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun ck => ?_
  rw [show (pairScheme identitySigScheme wordTag n).keyGen = pure ([], []) from rfl,
    show (constPolicy.policy n ck).init = pure false from rfl]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  have hdec : ∀ q, draftQueryDecoder.decode (encDraftQuery q) = q :=
    fun q => draftQueryDecoder.decode_enc q
  simp only [WordDraftAdversary.toTyped, collidingDraftAdversary, bind_pure_comp,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec (.agreeIssue [true] []), hdec (.issue sampleIssueDraftReq),
    hdec (.spend sampleSpendDraftReq)]
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_bind, StateT.run_map, ProbComp.eval_bind,
    PMF.bind_bind]
  rw [run_draftIssuerOracle_agreeIssue]
  rw [show ((constPolicy.policy n ck).agreeIssue [true] []).run false =
      pure (some 1, false) from rfl]
  simp only [List.nil_append, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_map, PMF.pure_bind]
  rw [run_draftIssuerOracle_issue]
  have hacc : acceptDraftIssue (wordNoteCom constHash n ck) (rangeBound n) sampleIssueDraftReq
      (⟨false, [⟨[true], 1⟩], [], []⟩ :
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Bool) =
      some (Request.issue (Sig := List Bool) ⟨[true], 1, [], [false], []⟩) := by
    simp [acceptDraftIssue, rangeBound, sampleIssueDraftReq, wordNoteCom, constHash]
  rw [hacc]
  simp only [pairScheme, identitySigScheme, List.nil_append, sampleIssueDraftReq,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  rw [run_draftIssuerOracle_spend]
  dsimp only [encDraftReplyFor, draftReply]
  have hpre : acceptDraftSpendPre (wordNoteCom constHash n ck) Prod.mk
      ({ keyGen := pure ([], []), sign := fun _ p => pure (wordTag p.1 p.2),
         verify := fun _ p sig => decide (wordTag p.1 p.2 = sig) } :
          Signature.Scheme (List Bool) (List Bool) (List Bool × ℕ) (List Bool))
      (rangeBound n) []
      (⟨false, [⟨[true], 1⟩], [0], [Request.issue ⟨[true], 1, [], [false], []⟩]⟩ :
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Bool)
      sampleSpendDraftReq = true := by
    simp [acceptDraftSpendPre, DraftSpendRequest.withinRange, DraftSpendRequest.toSpendRequest,
      acceptRequest, acceptLocal, hasSpentNullifier, sampleSpendDraftReq, rangeBound,
      Credit.target, SpendRequest.inputNote, wordNoteCom, constHash]
  rw [ite_eq_left hpre]
  rw [show ((constPolicy.policy n ck).chooseRefund sampleSpendDraftReq.ctx
      sampleSpendDraftReq.nullifier sampleSpendDraftReq.debit
      sampleSpendDraftReq.changeCommitment).run false = pure (some 0, false) from rfl]
  simp [DraftSpendRequest.toSpendRequest, rangeBound, sampleSpendDraftReq,
    extractedDraftConservationAccept, extractedConservationAccept, issuedAmount, issuesIn,
    grantedRefund, spentDebit, spendsIn, spends]

-- Issuing one note without spends under stateful `histPolicy` never violates conservation (`0`
-- win probability).
example (n : ℕ) :
    ProbComp.eval (extractedDraftConservationWordGame identitySigScheme constHash
      histPolicy rangeBound simpleDraftAdversary n) true = 0 := by
  simp only [extractedDraftConservationWordGame, extractedDraftConservationExperiment,
    runExtractedDraftConservation, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun ck => ?_
  rw [show (pairScheme identitySigScheme wordTag n).keyGen = pure ([], []) from rfl]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [show (histPolicy.policy n ck).init =
      ProbComp.uniform Bool >>= fun b => pure (if b then 1 else 0 : ℕ) from rfl]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun b => ?_
  have hdec : ∀ q, draftQueryDecoder.decode (encDraftQuery q) = q :=
    fun q => draftQueryDecoder.decode_enc q
  simp only [WordDraftAdversary.toTyped, simpleDraftAdversary, bind_pure_comp,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec (.agreeIssue [true] []), hdec (.issue sampleIssueDraftReq)]
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_bind, StateT.run_map, ProbComp.eval_bind,
    PMF.bind_bind]
  rw [run_draftIssuerOracle_agreeIssue]
  rw [show ((histPolicy.policy n ck).agreeIssue [true] []).run (if b then 1 else 0) =
      pure (some 2, (if b then 1 else 0) + ([true] : List Bool).length) from rfl]
  simp only [List.nil_append, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_map, PMF.pure_bind]
  rw [run_draftIssuerOracle_issue]
  have hacc : acceptDraftIssue (wordNoteCom constHash n ck) (rangeBound n) sampleIssueDraftReq
      (⟨(if b then 1 else 0) + ([true] : List Bool).length, [⟨[true], 2⟩], [], []⟩ :
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ℕ) =
      some (Request.issue (Sig := List Bool) ⟨[true], 2, [], [false], []⟩) := by
    simp [acceptDraftIssue, rangeBound, sampleIssueDraftReq, wordNoteCom, constHash]
  rw [hacc]
  simp [pairScheme, identitySigScheme, extractedDraftConservationAccept,
    extractedConservationAccept, issuedAmount, issuesIn, grantedRefund, spentDebit, spendsIn,
    spends]

-- Concrete client instantiation of the headline conservation theorem with `idHash`, stateful
-- `histPolicy`, and `collidingDraftAdversary`, assuming only `S.EUFCMA`.
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (extractedDraftConservationWordGame S idHash histPolicy rangeBound
        collidingDraftAdversary n))) :=
  negligible_extractedDraftConservationWordGame S hS idHash computableInPolyTime_idHash
    collisionResistant_idHash histPolicy histPolicy_isPPT rangeBound
    computableInPolyTime_rangeBound collidingDraftAdversary isOraclePPT_collidingDraftAdversary

end CslibFrontierTests.Crypto.AnonymousTokenIssuerBridgePolyTime
