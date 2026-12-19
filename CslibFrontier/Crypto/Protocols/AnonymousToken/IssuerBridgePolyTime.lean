/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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
  bounds (from `CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime.Core`).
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

private abbrev BridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

private abbrev WordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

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
  unfold bridgeAdversaryWord
  refine isOraclePPT_draftBridge_of_step (encOp := encFinEnum Unit) hpolicy hA
    (bridgeHandlerWord sigBound com tag S policy bound) ?_ ?_
  · have _ := isOraclePPTOn_bridgeHandlerWord sigBound com tag S policy bound hsigBound hcom
      htag hpolicy hbound
    realize_ppt
  · intro C hkeysBound hdecBound n keys pst₀ k req st hk hreqLen ⟨hpstLen, hpendMem⟩ res hres
    let B := C.consts
    obtain ⟨hckLen, hqdec⟩ := bridge_keys_query_bounds (encP := encP) B hkeysBound hdecBound
      n keys pst₀ req.2 hreqLen
    have hkeep : B.inv encP ((n, keys), pst₀) (k + 1) st ∧
        (encIssuerState encP st).length ≤
          (encIssuerState encP st).length + B.maxOut encP ((n, keys), pst₀) :=
      ⟨⟨(hpstLen.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)).trans_eq
          (congrArg ((encP pst₀).length + ·) (Nat.add_one_mul k _).symm), hpendMem⟩,
        Nat.le_add_right _ _⟩
    cases hq : draftQueryDecoder.decode req.2 <;>
      simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] at hqdec
    case agreeIssue ctx hint =>
      simp only [bridgeHandlerWord, hq] at hres
      exact bridge_agreeIssue_support C hpolicy n keys pst₀ k hk st hpstLen hpendMem hckLen hqdec
        hres
    case issue ireq =>
      simp only [bridgeHandlerWord, hq] at hres
      exact bridge_issueBranch_support () B n keys pst₀ k st hpendMem hkeep hqdec bound hres
    case spend sreq =>
      supp_cases hres [bridgeHandlerWord, hq, spendBranchHandler, OracleComp.support] with
        ⟨_, polRes, hpolS, hres⟩ | ⟨_, rfl⟩
      · have hpol := (ProbOracleComp.support_sample _).subset hpolS
        obtain ⟨hgrow, hout, hkeep'⟩ := bridge_policyStep B C.hpgBound n keys pst₀ k hk st hpstLen
          hpendMem hckLen encRefundArgs _ polRes
          (by enc_len [encDraftSpendRequest_apply] at hqdec ⊢)
          (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol)
          (C.hrefundLen _ _ _ _ _ _ _ polRes hpol)
        rcases polRes with ⟨_ | refund, pst'⟩
        · supp_cases hres [OracleComp.support]
          exact hkeep'
        · exact bridge_spendSomeStep () B n keys pst₀ k st sreq refund pst' hqdec bound hres hgrow
            hout hkeep'
      · exact hkeep

/-! ### Exact PMF law equalities and asymptotic word-level conservation theorem -/

private noncomputable def wordExtLogOracle
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (n : ℕ) (ck pk sk : List Bool) :
    Unit × List Bool → StateT (List (WordReq × Option (List Bool))) PMF (List Bool) :=
  fun req log =>
    (ProbComp.eval (ProbOracleComp.logOracle
      (Conservation.extractedIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
        (pk, sk)) (Conservation.wordRequestDecoder.decode req.2) log)).map
      (Prod.map (encSilentOption encBits) id)

private noncomputable def bridgeJointOracle {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck pk sk : List Bool) :
    Unit × List Bool →
      StateT (BridgeState PolicyState × List (WordReq × Option (List Bool))) PMF (List Bool) :=
  fun q state =>
    (ProbOracleComp.runWith (wordExtLogOracle com tag S n ck pk sk)
      (bridgeHandlerWord sigBound com tag S policy bound n (encWordPair (pk, ck)) q state.1)
      state.2).map fun ((a, b), c) => (a, b, c)

private noncomputable def bridgeDraftOracle {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck pk sk : List Bool) :
    Unit × List Bool → StateT (BridgeState PolicyState) PMF (List Bool) :=
  fun req st =>
    let q := draftQueryDecoder.decode req.2
    (ProbComp.eval ((draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
      (policy.policy n ck) (bound n) (pk, sk) q).run st)).map (Prod.map (encDraftReplyFor q) id)

private theorem runWith_wordExtLogOracle_certifyWordQuery {PolicyState : Type}
    {sigBound : ℕ → ℕ → ℕ}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {tag : List Bool → ℕ → List Bool} {S : WordSignatureScheme}
    {n : ℕ} {ck pk sk : List Bool}
    (hsigBound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    {noneReply : List Bool} (creq : WordReq) (rejSt : BridgeState PolicyState)
    (commit : List Bool → List Bool × BridgeState PolicyState)
    (log : List (WordReq × Option (List Bool)))
    (hreq : Conservation.acceptRequest (com n ck) Prod.mk (Conservation.pairScheme S tag n) pk
      (log.map Prod.fst) creq = true)
    (hrej : log.map Prod.fst = rejSt.accepted)
    (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [creq]) :
    (ProbOracleComp.runWith (wordExtLogOracle com tag S n ck pk sk)
      (certifyWordQuery () sigBound n (tag (creq.signedMessage Prod.mk).1
        (creq.signedMessage Prod.mk).2) creq noneReply rejSt commit) log).map
        (fun ((a, st'), log') => (a, st', log'.map Prod.fst)) =
    (ProbComp.eval (S.sign sk (tag (creq.signedMessage Prod.mk).1
        (creq.signedMessage Prod.mk).2))).map fun sig =>
      ((commit sig).1, (commit sig).2, (commit sig).2.accepted) := by
  simp only [certifyWordQuery, wordExtLogOracle, ProbOracleComp.logOracle,
    Conservation.extractedIssuerOracle, runWith_norm, pmf_norm]
  rw [Conservation.wordRequestDecoder.decode_enc, hreq]
  simp only [↓reduceIte, Conservation.pairScheme, pmf_norm, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
    List.take_of_length_le (by simpa [encBits_apply] using hsigBound _ sig hsig),
    ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc]
  simp only [hacc, hrej, List.map_append, List.map_cons, List.map_nil]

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
    Conservation.WordExtractedAdversary.toTyped, WordDraftAdversary.toTyped, bridgeAdversaryWord,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, wordPairDecoder.decode_enc,
    runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  have hsim := ProbOracleComp.runWith_map_state_extra_of_redundant
    (bridgeJointOracle sigBound com tag S policy bound n ck pk sk)
    (bridgeDraftOracle com tag S policy bound n ck pk sk) Prod.fst
    (fun p => p.2.map Prod.fst) IssuerState.accepted (fun q ⟨st, log⟩ hstate => ?_)
    (A n (encWordPair (pk, ck))) (⟨pst₀, [], [], []⟩, []) rfl
  · have hsim' := congrArg (PMF.map fun p =>
      Conservation.extractedConservationAccept ⟨pk, p.1, p.2.2.map (·, none)⟩) hsim
    unfold bridgeJointOracle bridgeDraftOracle wordExtLogOracle at hsim'
    simpa only [StateT.run, Conservation.extractedConservationAccept,
      extractedDraftConservationAccept, PMF.map, PMF.bind_bind, PMF.pure_bind,
      List.map_map, Function.comp_def] using hsim'
  · dsimp only [bridgeJointOracle, bridgeDraftOracle] at hstate ⊢
    simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, bridgeHandlerWord,
      wordPairDecoder.decode_enc]
    cases draftQueryDecoder.decode q.2 with
    | agreeIssue ctx hint =>
      dsimp only
      rw [run_draftIssuerOracle_agreeIssue]
      simp only [encDraftReplyFor, runWith_norm, pmf_norm, PMF.map]
      congr 1 with ⟨_ | amt, pst'⟩ : 1 <;> simp [hstate]
    | issue ireq =>
      dsimp only [issueBranchHandler]
      rw [run_draftIssuerOracle_issue]
      cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
      | none => simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
      | some creq =>
        obtain ⟨agreed, -, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
        simpa only [encDraftReplyFor, Conservation.pairScheme, Conservation.Request.signedMessage,
          runWith_norm, pmf_norm, PMF.map] using
          runWith_wordExtLogOracle_certifyWordQuery (hsigBound n (pk, sk) hkeys) _ st _ log
            (hstate.symm ▸ acceptRequest_of_acceptDraftIssue hacc) hstate fun _ => rfl
    | spend sreq =>
      dsimp only [spendBranchHandler]
      rw [run_draftIssuerOracle_spend]
      dsimp only [draftReply]
      split_ifs with hpre
      · simp only [runWith_norm, pmf_norm]
        congr 1 with ⟨_ | refund, pst'⟩ : 1
        · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
        · dsimp only
          split_ifs with hlt
          · simpa only [encDraftReplyFor, Conservation.pairScheme,
              Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
              runWith_norm, pmf_norm, PMF.map] using
              runWith_wordExtLogOracle_certifyWordQuery (hsigBound n (pk, sk) hkeys)
                (.spend (sreq.toSpendRequest refund)) { st with policyState := pst' } _ log
                (hstate.symm ▸ acceptRequest_of_acceptDraftSpendPre hpre refund) hstate fun _ => rfl
          · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
      · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]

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
      (encProd encBits encBits) encBits)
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
  simpa only [Game.succProbability,
    eval_extractedDraftConservationWordGame_eq sigBound S hsigBound H policy bound A] using
    Conservation.negligible_extractedConservationWordGame S hS H hHPoly hH
      (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S policy
        bound A) hcert

/-- For any efficient word signature scheme `S`, efficient `WordIssuerPolicy`, and polynomially
bounded query-count and decoded-argument caps `Q` and `argDecBound`, there exist a polynomial
policy-state step `pStep` and a unary polynomial-time reply-length cap `replyBound` covering all
supported `draftIssuerOracle` replies across `.agreeIssue`, `.issue`, and `.spend` queries along
keys from `S.keyGen n` and commitment keys `ck` with `ck.length ≤ n`. -/
theorem draftIssuerOracle_reply_polyBound (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (Q argDecBound : ℕ → ℕ)
    (hQ : PolyBounded (fun n : ℕ => n) Q) (hArg : PolyBounded (fun n : ℕ => n) argDecBound) :
    ∃ (pStep replyBound : ℕ → ℕ),
      ComputableInPolyTime replyBound encUnary encUnary ∧
      (∀ n pk sk ck pst₀, (pk, sk) ∈ (S.keyGen n).eval.support → ck.length ≤ n →
        pst₀ ∈ (policy.policy n ck).init.eval.support →
        ∀ k (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
            PolicyState),
          k < Q n →
          (encP ist.policyState).length ≤ (encP pst₀).length + k * pStep n →
          ist.pending.length ≤ k →
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) ctx hint ans ist',
            (encProd encBits encBits (ctx, hint)).length ≤ argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.agreeIssue ctx hint)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encIssueAgreement ans).length ≤ replyBound n) ∧
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) ireq ans ist',
            ireq.commitment.length ≤ argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.issue ireq)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encBits ans).length ≤ replyBound n) ∧
          (∀ (com : List Bool → List Bool → ℕ → List Bool → List Bool) (b : ℕ) sreq ans ist',
            (encProd encBits (encProd encBits (encProd encNat encBits))
              (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤
              argDecBound n →
            (ans, ist') ∈ (((draftIssuerOracle com Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) b
              (pk, sk) (.spend sreq)).run ist).eval).support →
            ((encP ist'.policyState).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
              ist'.pending.length ≤ k + 1) ∧
            (encSilentOption encSpendReply ans).length ≤ replyBound n)) := by
  obtain ⟨kC, kD, hkeyLen⟩ := S.keyGen_ppt.length_le
  obtain ⟨sC, sD, hsigLen⟩ := S.sign_ppt.length_le
  obtain ⟨iC, iD, hinitLen⟩ := hpolicy.init.length_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  obtain ⟨tC, tD, htagLen⟩ := Conservation.computableInPolyTime_wordTag.polyBounded_length.exists_le
  let pStep (n : ℕ) := gC * (2 * n + 2 * argDecBound n + 3) ^ gD
  let polInMax (n : ℕ) :=
    8 * n + 4 * argDecBound n + 4 * (iC * (4 * n + 3) ^ iD + Q n * pStep n) + 11
  let polOutMax (n : ℕ) := aC * polInMax n ^ aD + rC * polInMax n ^ rD
  let tagOutMax (n : ℕ) := tC * (2 * argDecBound n + 2 * polOutMax n + 5) ^ tD
  let sigOutMax (n : ℕ) := sC * (2 * (kC * (n + 1) ^ kD) + tagOutMax n + 2) ^ sD
  let rawReply (n : ℕ) := 2 * (Q n + 2) + 2 * polOutMax n + 2 * sigOutMax n + 16
  obtain ⟨RB_C, RB_D, hRB⟩ := (show PolyBounded (fun n : ℕ => n) rawReply by
    dsimp only [rawReply, sigOutMax, tagOutMax, polOutMax, polInMax, pStep]
    growth_poly).exists_le
  let replyBound (n : ℕ) := RB_C * (n + 1) ^ RB_D
  have hnatLen : ∀ m : ℕ, (encNat m).length ≤ m := fun m => by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨pStep, replyBound, by fun_prop,
    fun n pk sk ck pst₀ hkeys hckL hpst₀ k ist hk hpstK hpenK => ?_⟩
  have hsk : sk.length ≤ kC * (n + 1) ^ kD :=
    (by enc_len : sk.length ≤ (encProd encBits encBits (pk, sk)).length).trans
      (by simpa only [encUnary_apply, List.length_replicate] using hkeyLen n (pk, sk) hkeys)
  have hpstBound : (encP ist.policyState).length ≤ iC * (4 * n + 3) ^ iD + Q n * pStep n :=
    hpstK.trans (Nat.add_le_add ((hinitLen (n, ck) pst₀ hpst₀).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by enc_len [encParamInput, encUnary_apply]) _)))
      (Nat.mul_le_mul_right _ hk.le))
  have hpend1 : ist.pending.length ≤ k + 1 := Nat.le_succ_of_le hpenK
  have hkeep := And.intro
    (hpstK.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _)) hpend1
  have hpolStep {X} (encX : X ↪ List Bool) x (polRes : Option ℕ × PolicyState) {C D}
      (hx : (encX x).length ≤ argDecBound n)
      (hg : (encP polRes.2).length ≤ (encP ist.policyState).length + policyGrowth n (encX x))
      (hout : (encProd (encSilentOption encNat) encP polRes).length ≤ C *
        ((encProd encParamInput (encProd encX encP) ((n, ck), x, ist.policyState)).length + 1) ^ D)
      : (encP polRes.2).length ≤ (encP pst₀).length + (k + 1) * pStep n ∧
        (encProd (encSilentOption encNat) encP polRes).length ≤ C * polInMax n ^ D := by
    have hpg : policyGrowth n (encX x) ≤ pStep n := (hpgBound (n, encX x)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encUnary_apply]) _))
    exact ⟨by nlinarith [Nat.succ_mul k (pStep n)], hout.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by enc_len [polInMax, encParamInput, encUnary_apply]) _))⟩
  have hnoneLe {α} (enc : α ↪ List Bool) : (encSilentOption enc none).length ≤ replyBound n :=
    Nat.le_trans (by simp [encSilentOption, rawReply]) (hRB n)
  have hsigOut c r sig (hc : c.length ≤ argDecBound n) (hr : (encNat r).length ≤ polOutMax n + 1)
      (hsm : sig ∈ (S.sign sk (Conservation.wordTag c r)).eval.support) :
      sig.length ≤ sigOutMax n := by
    have htg : (Conservation.wordTag c r).length ≤ tagOutMax n := (htagLen (c, r)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [Conservation.encTagPair]) _))
    exact (hsigLen (sk, Conservation.wordTag c r) sig hsm).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encBits_apply]) _))
  refine ⟨?_, ?_, ?_⟩
  · intro com b ctx hint ans ist' hch hmem
    rw [run_draftIssuerOracle_agreeIssue] at hmem
    supp_cases hmem with ⟨polRes, hpol, hfin⟩
    obtain ⟨hp', houtLe⟩ := hpolStep (encProd encBits encBits) _ polRes hch
      (hpolicy.agreeIssue_state_le _ _ _ _ _ polRes hpol) (hagreeLen _ polRes hpol)
    rcases polRes with ⟨_ | amt, pst'⟩ <;> cases hfin
    · exact ⟨⟨hp', hpend1⟩, hnoneLe encIssueAgreement⟩
    · have hlenTick : (encNat ist.pending.length).length ≤ Q n + 1 := (hnatLen _).trans (by omega)
      refine ⟨⟨hp', by simpa only [List.length_append, List.length_singleton] using
        Nat.succ_le_succ hpenK⟩, le_trans ?_ (hRB n)⟩
      enc_len [rawReply, agreeIssueTransition, polOutMax, encIssueAgreement_apply] at houtLe ⊢
  · intro com b ireq ans ist' hcomL hmem
    rw [run_draftIssuerOracle_issue] at hmem
    rcases hacc : acceptDraftIssue com b ireq ist with _ | creq <;> rw [hacc] at hmem
    · supp_cases hmem
      exact ⟨hkeep, hnoneLe encBits⟩
    · obtain ⟨agreed, -, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
      supp_cases hmem [Conservation.pairScheme, Conservation.Request.signedMessage,
        commitDraftIssue] with ⟨sig, hsigM, hfin⟩
      cases hfin
      have hso := hsigOut ireq.commitment 0 sig hcomL ((hnatLen 0).trans (Nat.zero_le _)) hsigM
      refine ⟨hkeep, le_trans ?_ (hRB n)⟩
      enc_len [rawReply, encBits_apply]
  · intro com b sreq ans ist' hspL hmem
    rw [run_draftIssuerOracle_spend] at hmem
    dsimp only [draftReply] at hmem
    split_ifs at hmem with hpre
    · supp_cases hmem with ⟨polRes, hpol, hfin⟩
      obtain ⟨hp', houtLe⟩ := hpolStep _ _ polRes hspL
        (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol) (hrefundLen _ polRes hpol)
      rcases polRes with ⟨_ | ref, pst'⟩
      · supp_cases hfin
        exact ⟨⟨hp', hpend1⟩, hnoneLe encSpendReply⟩
      · dsimp only at hfin
        split_ifs at hfin with hlt
        · supp_cases hfin [Conservation.pairScheme, Conservation.Request.signedMessage,
            DraftSpendRequest.toSpendRequest, commitDraftSpend] with ⟨sig, hsigM, hEq⟩
          cases hEq
          have hso := hsigOut sreq.changeCommitment ref sig
            (by enc_len at hspL ⊢) (by enc_len [polOutMax] at houtLe ⊢) hsigM
          refine ⟨⟨hp', hpend1⟩, le_trans ?_ (hRB n)⟩
          enc_len [rawReply, polOutMax, encSpendReply_apply, encBits_apply] at houtLe ⊢
        · supp_cases hfin
          exact ⟨⟨hp', hpend1⟩, hnoneLe encSpendReply⟩
    · supp_cases hmem
      exact ⟨hkeep, hnoneLe encSpendReply⟩

end Cslib.Crypto.AnonymousToken.IssuerBridge
