/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.DraftCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.DraftROBridge`

Defines the word-level unextracted draft-issuer ROM game
(`romUnextractedDraftConservationWordGame`), proves exact `PMF` equivalence between
`extractedDraftAdversaryWordOfROM` and `DraftROBridge.extractedDraftAdversaryOfROM`
(`eval_runWith_romDraftToExtracted_eq`), and derives the conditional single-repetition transfer
bound `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`
(not the cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at
constant `d`, any statement with a non-witness in the image of `decWit` is accepted with
probability at most `2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open
under #7068).

## Main definitions

* `romUnextractedDraftConservationHandlerWord`, `runROMUnextractedDraftConservationWord`,
  `romUnextractedDraftConservationWordGame`: word-level unextracted ROM draft-issuer game.

## Main results

* `eval_runWith_romDraftToExtracted_eq`: exact `PMF` law equality equating
  `(extractedDraftAdversaryWordOfROM ... A).toTyped` with `extractedDraftAdversaryOfROM` on any
  external draft-issuer oracle whose supported replies fit within `replyBound n`.
* `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`:
  conditional single-repetition transfer bound from
  `IssuerBridge.negligible_extractedDraftConservationWordGame` into
  `neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n`.
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

public section

/-! ### 1. Word-level unextracted ROM draft-issuer game -/

/-- Word-level random-oracle and draft-issuer handler for the unextracted anonymous-token
draft-issuer conservation experiment. -/
@[expose] noncomputable def romUnextractedDraftConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState))) :=
  verifyGatedHandlerWord wordROMDraftStmtDecoder
    (Resp := romDraftReply (List Bool))
    d sdLen comLen rowLen chalLen expand chalToIdx checkRel
    (fun arg => wordROMDraftQueryToTyped d (comLen n) (rowLen n)
      (wordROMDraftQueryDecoder.decode arg))
    encROMDraftReplyFor
    (fun arg srv =>
      let qWord := wordROMDraftQueryDecoder.decode arg
      match romDraftGate (bound n) keys.1
          (wordROMDraftQueryToTyped d (comLen n) (rowLen n) qWord) srv with
      | none => none
      | some (stmt, _) =>
        some (stmt, match qWord with
          | .agreeIssue _ _ => ⟨[], [], [], [], []⟩
          | .issue r => r.proof
          | .spend r => r.proof))
    (romDraftBypass (Sig := List Bool) (policy.policy n ck))
    romDraftReject
    (romDraftAcceptReal Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
      (policy.policy n ck) (bound n) keys)
    n ck

/-- Execute a word-level draft-issuer ROM adversary `A` against
`romUnextractedDraftConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
@[expose] noncomputable def runROMUnextractedDraftConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let pst₀ ← (policy.policy n ck).init
  let ⟨targetCtx, _, finalSrv⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys)).run (([], []), ⟨pst₀, [], [], []⟩)
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Word-level unextracted anonymous-token draft-issuer conservation game in the random oracle
model: samples commitment key `ck ← BitString.sampleList n`, runs
`runROMUnextractedDraftConservationWord`, and checks `romConservationAccept`. -/
@[expose] noncomputable def romUnextractedDraftConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S policy bound A n ck
  pure (romConservationAccept run)

/-! ### 2. Exact PMF correspondences and conditional single-repetition transfer bound -/

private theorem eval_runROMUnextractedDraftConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      S policy bound A n ck).eval =
    (runROMUnextractedDraftConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
      (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedDraftConservationWord runROMUnextractedDraftConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  refine PMF.bind_congr_on_support ((policy.policy n ck).init).eval _ _ fun pst₀ _ => ?_
  simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte, romDraftAdversaryToTyped,
    romDraftOracleProg, WordROMDraftConservationAdversary.atKey]
  unfold romDraftWordToTypedHandler
  have hBisim := eval_runState_verifyGatedHandlerWord_eq wordROMDraftStmtDecoder
    (Resp := romDraftReply (List Bool))
    d sdLen comLen rowLen chalLen expand chalToIdx checkRel
    (fun arg => wordROMDraftQueryToTyped d (comLen n) (rowLen n)
      (wordROMDraftQueryDecoder.decode arg))
    encROMDraftReplyFor n ck
    (fun arg srv =>
      let qWord := wordROMDraftQueryDecoder.decode arg
      match romDraftGate (bound n) keys.1
          (wordROMDraftQueryToTyped d (comLen n) (rowLen n) qWord) srv with
      | none => none
      | some (stmt, _) =>
        some (stmt, match qWord with
          | .agreeIssue _ _ => ⟨[], [], [], [], []⟩
          | .issue r => r.proof
          | .spend r => r.proof))
    (romDraftGate (bound n) keys.1)
    (fun arg srv => by
      dsimp only
      set qWord := wordROMDraftQueryDecoder.decode arg
      cases hgate : romDraftGate (bound n) keys.1
          (wordROMDraftQueryToTyped d (comLen n) (rowLen n) qWord) srv with
      | none => rfl
      | some sp =>
        simp only [Option.map_some, Option.some.injEq, Prod.map, id_eq]
        refine Prod.ext rfl ?_
        cases hq : qWord with
        | agreeIssue _ _ =>
          simp only [hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
          cases hgate
        | issue r =>
          simp only [hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
          cases hpen : srv.pending[r.ticket]? with
          | none => simp [hpen] at hgate
          | some ag =>
            rw [hpen] at hgate
            dsimp only at hgate
            split_ifs at hgate
            simpa only [hq] using congrArg Prod.snd (Option.some.inj hgate)
        | spend r =>
          simp only [hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
          split_ifs at hgate
          simpa only [hq] using congrArg Prod.snd (Option.some.inj hgate))
    (romDraftBypass (Sig := List Bool) (policy.policy n ck))
    romDraftReject
    (romDraftAcceptReal Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
      (policy.policy n ck) (bound n) keys)
    (A n (encWordPair (keys.1, ck))) ⟨pst₀, [], [], []⟩
  have hmap := congrArg
    (PMF.map fun x : List Bool × _ × _ =>
      ({ publicKey := keys.1, targetCtx := x.1, acceptedQueries := x.2.2.accepted } :
        ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  rw [PMF.map_comp] at hmap
  simpa only [romUnextractedDraftConservationHandlerWord, StateT.run, ProbComp.eval_pure,
    PMF.map, Function.comp_def, Prod.map, id_eq] using hmap

/-- Exact simulation equality at bit-string word instances: for any query-bounded
`WordROMDraftConservationAdversary` `A` and any external `DraftQuery` oracle whose supported
replies along invariant states fit within `replyBound n`, running
`(extractedDraftAdversaryWordOfROM ... A).toTyped n ck pk` against `oracle` has the exact same
joint `PMF` law as running `DraftROBridge.extractedDraftAdversaryOfROM ...` against `oracle`. -/
theorem eval_runWith_romDraftToExtracted_eq {State : Type}
    {d : ℕ} {sdLen comLen rowLen chalLen pkBound : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound replyBound : ℕ → ℕ}
    {A : WordROMDraftConservationAdversary} {n : ℕ} {ck pk : List Bool}
    (hpkLen : pk.length ≤ pkBound n)
    {Q argDecBound : ℕ}
    (hAqb : (A n (encWordPair (pk, ck))).IsQueryBounded Q)
    (hAql : (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q))
    (hArgDec : ∀ w : List Bool, w.length ≤ Q →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode w)).length ≤ argDecBound)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop) (extSt : State)
    (hExtInit : extInv 0 extSt)
    (hExtAgree : ∀ k ctx hint s ans s', k < Q → extInv k s →
      (encProd encBits encBits (ctx, hint)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.agreeIssue ctx hint) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encIssueAgreement ans).length ≤ replyBound n)
    (hExtIssue : ∀ k ireq s ans s', k < Q → extInv k s →
      ireq.commitment.length ≤ argDecBound →
      (ans, s') ∈ (oracle (.issue ireq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encBits ans).length ≤ replyBound n)
    (hExtSpend : ∀ k sreq s ans s', k < Q → extInv k s →
      (encProd encBits (encProd encBits (encProd encNat encBits))
        (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.spend sreq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encSpendReply ans).length ≤ replyBound n) :
    ProbOracleComp.runWith oracle
      ((extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      extSt := by
  let Atyped : List Bool → ProbOracleComp _ (List Bool) :=
    fun _ => romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  let inner := extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
    (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
    (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n) Atyped pk
  let truncOracle : (q : DraftQuery _ _ _ _ _ _) → StateT State PMF (draftReply (List Bool) q) :=
    fun q s => (oracle q s).map (Prod.map
      (fun ans => decodeDraftReply q (List.take (replyBound n) (encDraftReplyFor q ans))) id)
  trans ProbOracleComp.runWith truncOracle inner extSt
  · simp only [WordDraftAdversary.toTyped, extractedDraftAdversaryWordOfROM,
      wordPairDecoder.decode_enc, runWith_norm]
    refine congrArg (fun o => ProbOracleComp.runWith o inner extSt) (funext fun q => funext fun s =>
      by
        simp only [truncOracle, runWith_norm, pmf_norm, PMF.map_comp, Function.comp_def, Prod.map,
          id_eq]
        have hq := draftQueryDecoder.decode_enc q
        generalize draftQueryDecoder.decode (encDraftQuery q) = q' at hq ⊢
        exact hq ▸ rfl)
  suffices hEq : ProbOracleComp.runWith truncOracle inner extSt =
      ProbOracleComp.runWith oracle inner extSt by
    simpa only [inner, Atyped, extractedDraftAdversaryOfROM, romDraftAdversaryToTypedBounded,
      hpkLen, ↓reduceIte] using hEq
  have hQB : inner.IsQueryBounded Q :=
    extractedDraftAdversaryOfROM_isQueryBounded _ _ _ _ _ Atyped
      (fun _ => (hAqb.simulate fun ⟨op, _⟩ => by
        cases op <;> simp only [romDraftWordToTypedHandler, romWordToTypedHandler_sign,
          romWordToTypedHandler_leaf, romWordToTypedHandler_fs] <;>
          exact (ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind fun _ => .pure _ 0).of_le
        fun q => by rcases q with _ | (q | _) <;>
          first | (cases q <;> simp [romDraftAllQueryCost]) | simp) pk
  let qOk : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      Prop
    | .agreeIssue ctx hint => (encProd encBits encBits (ctx, hint)).length ≤ argDecBound
    | .issue ireq => ireq.commitment.length ≤ argDecBound
    | .spend sreq => (encProd encBits (encProd encBits (encProd encNat encBits))
        (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argDecBound
  let pSign : ROMDraftQuery (List Bool) (List Bool) (List Bool) d (comLen n) (rowLen n)
      (List Bool) (List Bool) (List Bool) (List Bool) → Prop
    | .agreeIssue c h => qOk (.agreeIssue c h)
    | .issue r => qOk (.issue ⟨0, r.commitment, [], []⟩)
    | .spend r => qOk (.spend ⟨r.ctx, r.nullifier, r.debit, r.changeCommitment,
        0, [], 0, [], [], 0, []⟩)
  have hAtypedSat : (Atyped pk).QueriesSatisfy (Sum.elim pSign (fun _ => True)) :=
    hAql.simulate fun ⟨op, arg⟩ hlen => by
      cases op with
      | sign =>
        have hqdec := hArgDec arg hlen
        simp only [romDraftWordToTypedHandler, romWordToTypedHandler_sign]
        refine (ProbOracleComp.QueriesSatisfy.query ?_).bind fun _ => .pure _
        cases hq : wordROMDraftQueryDecoder.decode arg <;>
          simp only [hq, wordROMDraftQueryToTyped, Sum.elim_inl, pSign, qOk,
            length_encWordROMDraftQuery_agreeIssue, length_encWordROMDraftQuery_issue,
            length_encWordROMDraftQuery_spend] at hqdec ⊢ <;>
          enc_len [encWordROMDraftIssueRequest_apply, encWordROMDraftSpendRequest_apply] at hqdec ⊢
      | leaf | fs =>
        simp only [romDraftWordToTypedHandler, romWordToTypedHandler_leaf,
          romWordToTypedHandler_fs]
        exact (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _
  have hQL : inner.QueriesSatisfy qOk := by
    dsimp only [inner, extractedDraftAdversaryOfROM]
    rw [← bind_pure_comp]
    refine (ProbOracleComp.QueriesSatisfy.simulateState hAtypedSat
      (consDraftToExtractedInner _ _ _ _ _ pk) (fun q hq ⟨roSt, sh⟩ => ?_)
      (([], []), ⟨[], [], []⟩)).bind fun x => .pure x.1
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO <;>
      simp only [consDraftToExtractedInner, StateT.run]
    · exact (ProbOracleComp.QueriesSatisfy.query (p := qOk) hq).bind
        fun | none => .pure _ | some _ => .pure _
    on_goal 3 => exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
    on_goal 1 =>
      rcases sh.pending[req.ticket]? with _ | agreed <;> try exact .pure _
      dsimp only
    all_goals
      split_ifs <;> try exact .pure _
      refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun ⟨ok, _⟩ => ?_
      cases ok <;> try exact .pure _
      cases Protocols.VOLE.extractWitnessFromTrace _ _ roSt.1 req.proof <;>
        first
          | exact .pure _
          | exact (ProbOracleComp.QueriesSatisfy.query (p := qOk) hq).bind
              fun | none => .pure _ | some _ => .pure _
  simpa only [Prod.map_id, PMF.map_id, id_eq] using
    (ProbOracleComp.runWith_map_state_of_budget_invariant oracle truncOracle id extInv qOk Q
      (fun k q s hk hq hs => by
        have hStep : ∀ ans s', (ans, s') ∈ (oracle q s).support →
            extInv (k + 1) s' ∧ (encDraftReplyFor q ans).length ≤ replyBound n :=
          fun ans s' => match q with
          | .agreeIssue ctx hint => hExtAgree k ctx hint s ans s' hk hs hq
          | .issue ireq => hExtIssue k ireq s ans s' hk hs hq
          | .spend sreq => hExtSpend k sreq s ans s' hk hs hq
        refine ⟨?_, fun ans s' hm => (hStep ans s' hm).1⟩
        simp only [truncOracle, PMF.map, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hm => ?_
        simp only [Prod.map, id_eq, List.take_of_length_le (hStep ans s' hm).2,
          decodeDraftReply_encDraftReplyFor])
      hQB hQL (Nat.zero_add Q).le hExtInit).symm

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, `policy` and `bound` are
efficient, the VOLE parameters are poly-time with negligible `2 ^ (-comLen n)`, the
single-repetition check has `VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level
draft-issuer ROM adversary `A` makes at most `m_proof n` proof-carrying queries (`.issue`/`.spend`,
charging `0` to `.agreeIssue`) and `Q_FS n` Fiat–Shamir queries (with leaf-query and polynomial
total-query caps derived uniformly from `hA` and `S.keyGen_ppt`), then
`romUnextractedDraftConservationWordGame` advantage is bounded by
`neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible fun n => (2 ^ comLen n)⁻¹)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck,
      Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (romDraftConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (bound n))
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
        (ε_rel n))
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A)
    (m_proof Q_FS : ℕ → ℕ)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romDraftWordVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedDraftConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S policy bound A n).eval ≤
        neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨dc, dd, hdecBound⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  let pkBound (n : ℕ) := cpk * (n + 1) ^ dpk
  let Q (n : ℕ) := qC * (n + (2 * pkBound n + 2 * n + 2) + 2) ^ qD
  let argDecBound (n : ℕ) := dc * (Q n + 1) ^ dd
  have hQPolyB : PolyBounded (fun n : ℕ => n) Q := by
    dsimp only [Q, pkBound]
    growth_poly
  obtain ⟨pStep, replyBound, hreplyPoly, hStepAll⟩ :=
    IssuerBridge.draftIssuerOracle_reply_polyBound S policy hpolicy Q argDecBound hQPolyB
      (by dsimp only [argDecBound, Q, pkBound]; growth_poly)
  have hQPoly : PolynomiallyBounded Q := polynomiallyBounded_iff_le.mpr hQPolyB.exists_le
  have hpkBound n pk sk (hm : (pk, sk) ∈ (S.keyGen n).eval.support) : pk.length ≤ pkBound n :=
    (by enc_len : pk.length ≤ (encProd encBits encBits (pk, sk)).length).trans
      (by simpa only [encUnary_apply, List.length_replicate] using hpkRaw n (pk, sk) hm)
  let m' (n : ℕ) := min (m_proof n) (Q n)
  let qFS' (n : ℕ) := min (Q_FS n) (Q n)
  have hMinPoly (f : ℕ → ℕ) : PolynomiallyBounded (fun n => min (f n) (Q n)) := by
    obtain ⟨c, e, hQle⟩ := polynomiallyBounded_iff_le.mp hQPoly
    exact polynomiallyBounded_iff_le.mpr ⟨c, e, fun n => (Nat.min_le_right _ _).trans (hQle n)⟩
  let Aext := extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit
    chalToIdx checkRel bound replyBound A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
      hbound replyBound hreplyPoly A hA
  refine ⟨fun n =>
      Game.succProbability (extractedDraftConservationWordGame S H policy bound Aext n).eval +
        voleithComSlack d comLen Q qFS' m' n,
    (negligible_extractedDraftConservationWordGame S hS H hH hHCR policy hpolicy bound hbound
      Aext hAext).add_fun
      (negligible_voleithComSlack d hcomNeg (hMinPoly m_proof) hQPoly (hMinPoly Q_FS)),
    fun n => ?_⟩
  refine (succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) (a := _)
    (b := ((qFS' n + m' n : ℕ) : ℝ≥0) * ε_rel n) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _))) zero_le))
  dsimp only [voleithComSlack]
  rw [← voleithKSBound_eq_slack_add d (comLen n) (Q n) (qFS' n) (m' n) (ε_rel n)]
  dsimp only [romUnextractedDraftConservationWordGame, extractedDraftConservationWordGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun ck hckMem => ?_
  let com := Conservation.wordNoteCom H n ck
  let Spair := Conservation.pairScheme S Conservation.wordTag n
  let pol := policy.policy n ck
  let Atyped := romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck
  have hckLen : ck.length ≤ n :=
    (BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList _ ▸ hckMem)).le
  have hAQ pk (hpkL : pk.length ≤ pkBound n) :
      (A n (encWordPair (pk, ck))).IsQueryBounded (Q n) ∧
        (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q n) :=
    have hQle : qC * (n + (encWordPair (pk, ck)).length + 2) ^ qD ≤ Q n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encWordPair]) _)
    ⟨(hqb n _).1.mono hQle, (hqb n _).2.mono fun _ h => h.trans hQle⟩
  have hcb := isCostBounded_romDraftAdversaryToTypedBounded_of_queryBounded d sdLen comLen rowLen
    chalLen pkBound (A := A) (Q := Q) (m_proof := m_proof) (Q_FS := Q_FS) n ck
    (fun pk hpkL => (hAQ pk hpkL).1) (fun pk _ => hm n pk ck) (fun pk _ => hfs n pk ck)
  have hMain := unextractedDraftConservationExperiment_succProbability_le_extracted
    (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
    (wordChalToIdxBit d chalLen chalToIdx n) com Prod.mk Spair pol
    (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
    (bound := bound n) (hSound n ck) Atyped (m_proof := m' n) (Q_leaf := Q n) (Q_FS := qFS' n)
    (fun pk => (hcb pk).1) (fun pk => (hcb pk).2.1) (fun pk => (hcb pk).2.2)
  have hLhsEq := congrArg (fun p => (PMF.map romConservationAccept p) true)
    (eval_runROMUnextractedDraftConservation_eq d sdLen comLen rowLen chalLen pkBound
      expand chalToIdx checkRel S policy bound A n ck (hpkBound n))
  have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
  simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    romUnextractedDraftConservationExperiment, ProbComp.eval_map] at hBoundEnn
  rw [← hLhsEq] at hBoundEnn
  refine hBoundEnn.trans_eq (congrArg (· + _) (congrArg (fun p : PMF Bool => p true) ?_))
  unfold extractedDraftConservationExperiment runExtractedDraftConservation
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState]
  refine congrArg (PMF.map extractedDraftConservationAccept)
    (PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      PMF.bind_congr_on_support _ _ _ fun pst₀ hpst₀ => ?_)
  have hpkL := hpkBound n keys.1 keys.2 hkeys
  obtain ⟨hAqb, hAql⟩ := hAQ keys.1 hpkL
  let hS := hStepAll n keys.1 keys.2 ck pst₀ hkeys hckLen hpst₀
  congr 1
  exact (eval_runWith_romDraftToExtracted_eq hpkL hAqb hAql
    (fun w _ => (hdecBound w).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encBits_apply]) _)))
    (fun q st => ((draftIssuerOracle com Prod.mk Spair pol (bound n) keys q).run st).eval)
    (fun k ist => (encP ist.policyState).length ≤ (encP pst₀).length + k * pStep n ∧
      ist.pending.length ≤ k)
    ⟨pst₀, [], [], []⟩ ⟨by simp, by simp⟩
    (fun k _ _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).1 _ _ _ _ _ _)
    (fun k _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).2.1 _ _ _ _ _)
    (fun k _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).2.2 _ _ _ _ _)).symm

end

end Cslib.Crypto.AnonymousToken
