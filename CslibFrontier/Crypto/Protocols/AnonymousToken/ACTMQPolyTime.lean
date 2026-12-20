/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.Basic
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.ClawReduction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.CollisionReduction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.WordOps
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time reduction witnesses for VOLE-ACT-MQ credit conservation

Umbrella module and asymptotic credit-conservation theorem for `Cslib.Crypto.AnonymousToken.ACTMQ`
in the uniform strict-PPT / oracle-PPT word calculus (`#7068`), combining the component submodules:

* `ACTMQPolyTime.Basic`: `WordClawClaim` encodings/total decoders, `targetScheme`, `clawWordGame`,
  `WordStructuredClawUnforgeable`, `requestMapCommitment` / `toActTyped`, and
  `rangeBoundedAdversaryWord`.
* `ACTMQPolyTime.ClawReduction`: uniform strict oracle-PPT `clawReductionWord` and its `runClaw`
  `PMF` law equivalence (`eval_runClaw_clawReductionWord_eq`).
* `ACTMQPolyTime.CollisionReduction`: uniform strict-PPT `gCollisionReductionWord` and
  `gCollisionFinderWord` with their `PMF` law bridges into `CollisionResistantFor`.
* `ACTMQPolyTime.WordOps`: `WordActMQOps` primitive bundle and certified word-level commitment,
  embedding, target, and request-acceptance operations.

## Main results

* `Cslib.Crypto.AnonymousToken.ACTMQ.eval_clawExperiment_clawReductionWord_eq`: exact
  `clawExperiment` `PMF` law equality between `clawReductionWord` and `ACTMQ.clawReduction`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.WordActMQOps.actNoteForgerWord`,
  `isOraclePPTOn_actNoteForgerWord`, and `eval_runExtracted_actNoteForgerWord_eq`: uniform strict
  oracle-PPT ACT-MQ instantiation of `Conservation.noteForger` and its `runExtracted` `PMF` law.
* `WordActMQOps.eval_clawExperiment_actNoteForgerWord_rangeBounded_eq` and
  `WordActMQOps.eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq`: end-to-end experiment
  `PMF` law bridges for range-bounded adversaries.
* `Cslib.Crypto.AnonymousToken.ACTMQ.WordActMQOps.actMQConservationWordGame_succProbability_le`
  and `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`: concrete and
  asymptotic `(V4)` range-bounded VOLE-ACT-MQ credit conservation from
  `WordStructuredClawUnforgeable` and `CollisionResistantFor` (`[BonehShoup2023]` Section 8.1.1)
  while preserving finite-field `Set.InjOn` support without global `Function.Injective`.

## Implementation notes

The experiment-level `PMF` law bridges (`eval_clawExperiment_clawReductionWord_eq`,
`eval_clawExperiment_actNoteForgerWord_rangeBounded_eq`, and
`eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq`) live here alongside the headline
conservation theorem so the stateful `Conservation.noteForger` simulation lemmas stay `private` to
this module. In `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`, the
signature and reply truncation bounds `sigBound` and `replyBound` are derived uniformly from
`S.toSignatureScheme.exists_sign_length_bound` and `ops.decodedRequestTargetWord_polyTime`.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

public section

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
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
        (clawReduction (targetScheme S (encProd encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [clawExperiment, ProbComp.eval_map,
    eval_runClaw_clawReductionWord_eq D decM S sigBound targetWord embedWord J embed n paramWord
      hembedEq htargetEq hbound B]

end

/-! ### Note-forgery instantiation `actNoteForgerWord` and `PMF` law bridges -/

private theorem runWith_interpret_map_state_simulate
    {Q₁ Q₂ Q₃ Q₄ α S₁ S₂ Ext : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type} {spec₄ : Q₄ → Type}
    (O₁ : (q : Q₁) → StateT Ext PMF (spec₁ q)) (O₂ : (q : Q₂) → StateT Ext PMF (spec₂ q))
    (h₁ : (q : Q₃) → StateT S₁ (ProbOracleComp spec₁) (spec₃ q))
    (h₂ : (q : Q₄) → StateT S₂ (ProbOracleComp spec₂) (spec₄ q))
    (adapter : (q : Q₃) → ProbOracleComp spec₄ (spec₃ q)) (rep : S₁ → S₂)
    (hstep : ∀ q s₁ ext,
      (ProbOracleComp.runWith O₁ (h₁ q s₁) ext).map (fun ⟨⟨r, s₁'⟩, ext'⟩ => (r, rep s₁', ext')) =
        ProbOracleComp.runWith
          (fun q₄ (st : S₂ × Ext) =>
            (ProbOracleComp.runWith O₂ (h₂ q₄ st.1) st.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
              (r, s₂', ext'))
          (adapter q) (rep s₁, ext))
    (prog : ProbOracleComp spec₃ α) (s₁ : S₁) (ext : Ext) :
    (ProbOracleComp.runWith O₁
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₁)
        prog).run s₁) ext).map (fun ⟨⟨a, s₁'⟩, ext'⟩ => ((a, rep s₁'), ext')) =
      ProbOracleComp.runWith O₂
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₂)
          (ProbOracleComp.simulate adapter prog)).run (rep s₁)) ext := by
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (fun q (st : S₁ × Ext) =>
      (ProbOracleComp.runWith O₁ (h₁ q st.1) st.2).map fun ⟨⟨r, s₁'⟩, ext'⟩ => (r, s₁', ext'))
    (fun q (st : S₂ × Ext) =>
      ProbOracleComp.runWith (fun q₄ (st' : S₂ × Ext) =>
        (ProbOracleComp.runWith O₂ (h₂ q₄ st'.1) st'.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
          (r, s₂', ext'))
        (adapter q) st)
    (fun st : S₁ × Ext => (rep st.1, st.2))
    (fun q ⟨s, e⟩ => by
      rw [PMF.map_comp]
      exact (congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)).trans (hstep q s e))
    prog (s₁, ext)
  have h := congrArg (PMF.map fun ⟨a, s₂', ext'⟩ => ((a, s₂'), ext')) hsim
  rw [PMF.map_comp] at h
  dsimp only [StateT.run]
  refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ h)
  exact congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)

public section

namespace WordActMQOps

section NoteForger

variable {Param : Type} {encParam : Param ↪ List Bool}
  {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)

/-- Stateful handler used by `actNoteForgerWord`: instantiates
`Conservation.noteForgerHandlerWordOf` with `actAcceptRequestWord` and `targetWord`. -/
private def actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    FunctionOracleComp Unit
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
  have := ops.actAcceptRequestWord_polyTime S
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  exact Conservation.isOraclePPTOn_noteForgerHandlerWordOf hsigBound
    (by realize_ppt) (by realize_ppt)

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
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)) pk) s₀ := by
  unfold actNoteForgerWord Conservation.noteForgerWordOf Conservation.noteForgerRunOf
    Conservation.noteForger toActTyped
  rw [ProbOracleComp.runWith_map]
  -- Push the request-commitment decoding map `rep` across the stateful handler run.
  let rep : List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (Message d × Tail d) (List Bool)) :=
    List.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode)
  have hinner := runWith_interpret_map_state_simulate
    (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s) O
    (ops.actNoteForgerHandlerWord sigBound S n (encWordPair (pk, encParam d)))
    (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
      (actTag (refundEmbed d)) (targetScheme S (encProd (encMsg d) (encTail d)) n) pk)
    (fun req : Unit × List Bool => encSilentOption encBits <$> ProbOracleComp.query
      (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2))) rep
    (fun req acc ext => by
      unfold actNoteForgerHandlerWord Conservation.noteForgerHandlerWordOf
        Conservation.noteForgerHandler
      simp only [wordPairDecoder.decode_enc, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, rep]
      rw [← ops.actAcceptRequestWord_eq S n d pk acc]
      split_ifs
      · simp only [Conservation.notePayloadDecoder.decode_enc,
          requestMapCommitment_outputPayload, runWith_norm, pmf_norm]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        rw [List.take_of_length_le (hreply _ ext r hr)]
        simp only [List.map_append, List.map_singleton]
      · simp only [runWith_norm, pmf_norm])
    (B n (encWordPair (pk, encParam d))) [] s₀
  dsimp only [rep] at hinner
  rw [List.map_nil] at hinner
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have houter := congrArg (PMF.map fun x : (List Bool ×
      List (Conservation.Request (List Bool) (List Bool) (List Bool)
        (Message d × Tail d) (List Bool))) × State =>
    ((Conservation.findNoteForgery x.1.2).getD ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩,
      x.2)) hinner
  rw [PMF.map_comp, ← PMF.bind_pure_comp] at houter
  simpa [Function.comp_def, Prod.map, rep, ← PMF.bind_pure_comp] using houter

private theorem runWith_noteForger_rangeBoundedAdversaryWord_eq {State : Type}
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (O : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) (pk : List Bool) (s₀ : State)
    (hreply : ∀ (req : Unit × List Bool) s,
      ∀ r ∈ (O (Conservation.wordRequestDecoder.decode req.2).outputPayload s).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length)) :
    ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) (rangeBoundedAdversaryWord replyBound bound A) n
            (encParam d)) pk) s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))) pk) s₀ := by
  unfold Conservation.noteForger toActTyped rangeBoundedAdversaryWord rangeBoundedAdversary
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  refine congrArg (PMF.bind · _) ?_
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  congr 1
  congr 1
  funext req ⟨acc, ext⟩
  dsimp only
  conv_rhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  simp only [requestMapCommitment_requestInRange, runWith_norm]
  split_ifs with hrange
  · cases hdec : Conservation.wordRequestDecoder.decode req.2
    all_goals
      dsimp only [requestMapCommitment]
      simp only [StateT.run, Conservation.noteForgerHandler, hdec, runWith_norm, pmf_norm,
        Option.getD_some]
      split_ifs
      · simp only [runWith_norm, pmf_norm]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hlen : (encSilentOption encBits (some r.1)).length ≤
            replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
          simp only [encSilentOption, encBits_apply]
          exact Nat.add_le_add_right (hreply req ext r (by rwa [hdec])) 1
        simp only [List.take_of_length_le hlen]
      · simp only [runWith_norm, pmf_norm]
        have hlen0 : (encSilentOption encBits (none : Option (List Bool))).length ≤
            replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
          simp [encSilentOption]
        simp only [List.take_of_length_le hlen0]
  · simp only [runWith_norm, pmf_norm, Option.getD_none]

private noncomputable def targetSignLogOracle (S : WordSignatureScheme)
    (d : Param) (sk : List Bool)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :
    PMF (List Bool ×
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :=
  (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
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
  supp_cases hr [targetSignLogOracle] with ⟨sig, hsig, rfl⟩
  have hmsg : encProd (encMsg d) (encTail d)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        p.message p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [credit_target_actCom_actTag, ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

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
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)))) := by
  unfold runExtractedWord runExtracted ProbOracleComp.runLog ProbOracleComp.runState
  simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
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
          ((fun sig => (sig, log ++ [(p, sig)])) <$> S.sign sk (encProd (encMsg d) (encTail d)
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
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
      (WordExtractedForgerOf.toTyped Conservation.creditNoteDecoder
        ((ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A)).atKey (encParam d)) n)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))))) := by
  unfold runExtracted WordExtractedForgerOf.toTyped WordExtractedForgerOf.atKey
    ProbOracleComp.runLog ProbOracleComp.runState
  simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [runWith_norm, pmf_norm]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hsig : ∀ p log r, r ∈ (O p log).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log (hbound n pk sk hkeys _) hr
  have hrep : ∀ (req : Unit × List Bool) log r,
      r ∈ (O (Conservation.wordRequestDecoder.decode req.2).outputPayload log).support →
      r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) :=
    fun req log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d _ log
        (hreplyBound n pk sk hkeys d req) hr
  congr 1
  exact (ops.runWith_actNoteForgerWord_eq O S sigBound
      (rangeBoundedAdversaryWord replyBound bound A) n d pk [] hsig).trans
    (runWith_noteForger_rangeBoundedAdversaryWord_eq O S replyBound bound A n d pk [] hrep)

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
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (UOV.structuredTarget (F d) (G d))
      ((clawReductionWord Conservation.creditNoteDecoder S sigBound
        ops.targetWord ops.embedWord
        (ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A))).toTyped (decMsg d) n (encParam d))) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d))
        (clawReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  rw [eval_clawExperiment_clawReductionWord_eq Conservation.creditNoteDecoder (decMsg d) S
    sigBound ops.targetWord ops.embedWord (UOV.structuredTarget (F d) (G d))
    (actEmbed (encodeState d) (refundEmbed d)) n (encParam d)
    (ops.embedWord_eq d) (ops.targetWord_eq d) (hbound n)]
  simp only [clawExperiment, ProbComp.eval_map]
  rw [eval_runClaw_clawReduction_eq _ _ _
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (credit_target_actCom_actTag (F d) (G d) (encodeState d) (refundEmbed d)),
      eval_runClaw_clawReduction_eq _ _ _
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (credit_target_actCom_actTag (F d) (G d) (encodeState d) (refundEmbed d)),
      ops.eval_runExtracted_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound hbound
        hreplyBound A n d]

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
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
      (gCollisionFinderWord encParam S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder
        (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
      n d) =
      ProbComp.eval (gCollisionExperiment (G d)
        (gCollisionReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  rw [eval_collisionExperiment_gCollisionFinderWord_eq,
    eval_gCollisionExperiment_gCollisionReductionWord_eq S (encProd (encMsg d) (encTail d))
      (G d) (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))) n (encParam d)
      (fun note r => by
        rw [ops.embedWord_eq d note, ops.targetWord_eq d, (decMsg d).decode_enc,
          credit_target_actCom_actTag])]
  simp only [gCollisionExperiment, gCollisionReduction, bindingReduction, ProbComp.eval_map]
  rw [ops.eval_runExtracted_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound hbound
    hreplyBound A n d]

end NoteForger

end WordActMQOps

end

@[expose] public section

/-! ### Word-level conservation game and headline theorem -/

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
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (toActTyped (decMsg d) (decTail d) A n (encParam d))

/-- Concrete single-parameter advantage reduction from `actMQConservationWordGame` to
`clawWordGame` and `collisionGameFor`. -/
theorem WordActMQOps.actMQConservationWordGame_succProbability_le
    {Param : Type} {encParam : Param ↪ List Bool}
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
    {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
    {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
    {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
    {refundEmbed : ∀ d, ℕ → Message d}
    (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)
    (hembed : ∀ n d, d ∈ (setup n).support →
      Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange (bound n) note})
    (S : WordSignatureScheme)
    (sigBound replyBound : ℕ → ℕ → ℕ)
    (hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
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
  simp only [actMQConservationWordGame, clawWordGame, collisionGameFor, Game.withSetup]
  refine Game.succProbability_bind_le_add_on_support (setup n) fun d hd => ?_
  have hsplit :=
    actMQConservation_succProbability_le (bound n) (F d) (G d) (encodeState d) (refundEmbed d)
      (hembed n d hd) (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (toActTyped (decMsg d) (decTail d) A n (encParam d))
  have hinv : Experiment.succProbability
      (invalidReplyExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))))) = 0 :=
    invalidReplyExperiment_eq_zero_of_correct (targetScheme_correct S _ n) _ _
  rw [hinv, add_zero] at hsplit
  simp only [Experiment.succProbability] at hsplit
  rw [← ops.eval_clawExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound
    (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d,
    ← ops.eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound
      bound (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d] at hsplit
  exact hsplit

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
  -- Derive polynomial-time signature and reply-truncation bounds from `S` and `ops`.
  obtain ⟨sigBound, hsigPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hbound
  obtain ⟨sc, sd, hsc⟩ := hsigPoly.polyBounded_length.exists_le
  obtain ⟨c, d, hc⟩ := ops.decodedRequestTargetWord_polyTime.polyBounded_length.exists_le
  let replyBound : ℕ → ℕ → ℕ := fun n L => sc * (2 * n + c * (3 * L + 3) ^ d + 3) ^ sd
  have hreplyPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary := by
    dsimp only [replyBound]
    fun_prop
  have hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (dParam : Param) (req : Unit × List Bool) sig,
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam dParam)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam dParam)).length + req.2.length) := by
    intro n pk sk hkeys dParam req sig hsig
    set msg := ops.requestTargetWord (encParam dParam)
      (Conservation.wordRequestDecoder.decode req.2)
    have hsigLen : sigBound n msg.length ≤ sc * (2 * n + msg.length + 3) ^ sd := by
      have hpair : (encNatPair (n, msg.length)).length + 1 ≤ 2 * n + msg.length + 3 := by
        enc_len [encNatPair]
      simpa only [encUnary_apply, List.length_replicate] using
        (hsc (n, msg.length)).trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left hpair sd))
    have hmsgLen : msg.length ≤
        c * (3 * ((encWordPair (pk, encParam dParam)).length + req.2.length) + 3) ^ d := by
      simpa only [encBits_apply] using (hc (encParam dParam, req.2)).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [encWordPair]) d))
    exact (hbound n (pk, sk) hkeys msg sig hsig).trans
      (hsigLen.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd)))
  -- Certify the claw and `G`-collision reductions and combine both negligible bounds.
  have hForgePPT : IsOraclePPT Conservation.encNoteToken
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)) :=
    (ops.isOraclePPTOn_actNoteForgerWord hsigPoly S
      (isOraclePPT_rangeBoundedAdversaryWord hreplyPoly hboundPoly hA)).isOraclePPT
  have hClawNeg := Game.Indistinguishable.negligible_succProbability hClaw _
    (isOraclePPT_clawReductionWord Conservation.creditNoteDecoder S hsigPoly
      ops.targetWord_polyTime ops.embedWord_polyTime hForgePPT)
  have hColNeg := hG.negligible
    (gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
    (isPPTOn_gCollisionFinderWord hencParam S
      (targetWord := fun _ paramWord note r =>
        ops.targetWord paramWord (ops.embedWord paramWord note) r)
      ops.noteTargetWord_polyTime Conservation.creditNoteDecoder hForgePPT)
  exact negligible_of_le (hClawNeg.add hColNeg) fun n =>
    ops.actMQConservationWordGame_succProbability_le setup bound hembed S sigBound replyBound
      hreplyOut hbound A n

end

end Cslib.Crypto.AnonymousToken.ACTMQ
