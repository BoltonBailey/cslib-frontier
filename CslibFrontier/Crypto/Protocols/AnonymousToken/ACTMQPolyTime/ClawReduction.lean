/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time structured-target one-more claw reduction for VOLE-ACT-MQ

Certifies the uniform strict oracle-PPT word realization `clawReductionWord` of
`ACTMQ.clawReduction` (`#7068`) and establishes its exact `PMF` law correspondence inside
`ACTMQ.runClaw`.

## Main results

* `Cslib.Crypto.AnonymousToken.ACTMQ.clawReductionWord`: stateful word-level reduction executing a
  `WordExtractedForgerOf M'` against the claw oracle and collecting verified distinct-target
  `WordClawClaim`s.
* `Cslib.Crypto.AnonymousToken.ACTMQ.isOraclePPT_clawReductionWord`: uniform strict oracle-PPT
  certificate via bounded per-query state growth.
* `Cslib.Crypto.AnonymousToken.ACTMQ.eval_runClaw_clawReductionWord_eq`: exact `runClaw` `PMF` law
  equality between `clawReductionWord` and `ACTMQ.clawReduction`.

## Implementation notes

The stateful handler `clawReductionHandlerWord` truncates each oracle reply to
`sigBound n y.length` so every appended `WordClawClaim` grows the encoded claim log by at most a
polynomial-time-computable bound `growth`, allowing
`IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth` to certify `clawReductionRunWord`.
`clawReductionWord` directly wraps `ACTMQ.clawReduction`, with `runWith_clawReductionWordImpl_eq`
and `eval_runClaw_clawReductionWord_eq` transferring both PPT admissibility and exact `runClaw`
`PMF` law equality via `ProbOracleComp.runWith_map_state`.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

public section

/-! ### Reduction 2: `clawReductionWord` -/

/-- Accumulated list of verified word-level structured claw claims. -/
private abbrev ClawStateAcc := List WordClawClaim

private abbrev encClawCall :
    (ℕ × List Bool) × (Unit × List Bool) × ClawStateAcc ↪ List Bool :=
  encHandlerCall encParamInput (encFinEnum Unit) encWordClawClaimList

private abbrev encClawReply : (List Bool × ClawStateAcc) ↪ List Bool :=
  encProd encBits encWordClawClaimList

section Definition

variable {M' : Type} {encM' : M' ↪ List Bool} (D : Decoder encM') (S : WordSignatureScheme)
  (sigBound : ℕ → ℕ → ℕ)
  (targetWord : List Bool → List Bool → List Bool → List Bool)
  (embedWord : List Bool → M' → List Bool)

/-- Stateful query handler of `clawReductionWord`: decodes each `Payload M' (List Bool)` request,
embeds `payload.message` via `embedWord`, queries the claw oracle at `(mWord, payload.opening)` with
`sigBound`-truncation, and records verified distinct-target `WordClawClaim`s. -/
private def clawReductionHandlerWord (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (acc : ClawStateAcc) : FunctionOracleComp Unit (List Bool × ClawStateAcc) :=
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
private def clawReductionRunWord (B : WordExtractedForgerOf M') (n : ℕ) (keys : List Bool) :
    FunctionOracleComp Unit (Token M' (List Bool) (List Bool) × ClawStateAcc) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (clawReductionHandlerWord D S sigBound targetWord embedWord n keys))
    (B n keys)).run []

/-- Executable word-level implementation of `clawReductionWord` used to certify `IsOraclePPT`. -/
private def clawReductionWordImpl (B : WordExtractedForgerOf M') : WordClawAdversary :=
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

/-- Uniform word-level realization of `ACTMQ.clawReduction`: wraps `ACTMQ.clawReduction` on
`targetScheme S id n`, `targetWord paramWord`, and `embedWord paramWord`, truncating each external
claw-oracle signature reply to `sigBound n y.length` bits and encoding the returned claims via
`encWordClawClaimList`. -/
def clawReductionWord (B : WordExtractedForgerOf M') : WordClawAdversary :=
  fun n keys =>
    let (spk, paramWord) := wordPairDecoder.decode keys
    (fun claims =>
      encWordClawClaimList (claims.map fun c => ⟨c.message, c.opening, c.preimage⟩)) <$>
      ProbOracleComp.simulate
        (fun q : List Bool × List Bool =>
          List.take (sigBound n (targetWord paramWord q.1 q.2).length) <$>
            ProbOracleComp.query ((), encWordPair q))
        (clawReduction (targetScheme S id n) (targetWord paramWord) (embedWord paramWord)
          (fun _ =>
            ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                ProbOracleComp.query ((payloadDecoderOf D).decode req.2))
              (B n keys))
          spk)

end Definition

private theorem runWith_clawReductionWordImpl_eq {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (B : WordExtractedForgerOf M') (n : ℕ) (keys : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle
        (clawReductionWordImpl D S sigBound targetWord embedWord B n keys) s =
      ProbOracleComp.runWith oracle
        (clawReductionWord D S sigBound targetWord embedWord B n keys) s := by
  let toWord : ClawClaim (List Bool) (List Bool) (List Bool) → WordClawClaim :=
    fun c => ⟨c.message, c.opening, c.preimage⟩
  have hcontains (l : List (List Bool)) (x : List Bool) :
      @List.contains _ instBEqOfDecidableEq l x = l.contains x := by
    rw [Bool.eq_iff_iff, @List.contains_iff_mem _ instBEqOfDecidableEq _, List.contains_iff_mem]
  dsimp only [clawReductionWordImpl, clawReductionWord, clawReductionRunWord, clawReduction]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  simp only [StateT.run, PMF.map_comp, PMF.map_bind, PMF.bind_map]
  rw [show ([], s) = (([] : List (ClawClaim (List Bool) (List Bool) (List Bool))).map toWord, s)
      from rfl,
    ← ProbOracleComp.runWith_map_state (represent := fun st => (st.1.map toWord, st.2))
      (step := ?_) (program := B n keys) (s := ([], s)), PMF.map_comp, ← PMF.bind_pure_comp]
  · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨tok, acc, ext⟩ _ => ?_
    simp only [Function.comp_def, Prod.map, id_eq, targetScheme_verify, toWord, List.map_map,
      hcontains]
    split_ifs
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq, List.map_cons]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq, List.map_nil]
  · intro req ⟨acc, ext⟩
    simp only [clawReductionHandlerWord, stepValidClaim, targetScheme_verify, id_eq,
      toWord, List.map_map, Function.comp_def, hcontains, runWith_norm, pmf_norm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨raw, ext'⟩ _ => ?_
    dsimp only
    split_ifs
    · simp only [List.map_append, List.map_cons, List.map_nil]
    · rfl

end

public section

/-! ### Uniform strict oracle-PPT certificates -/

section Certificates

variable {M' : Type} {encM' : M' ↪ List Bool} (D : Decoder encM') (S : WordSignatureScheme)
  {sigBound : ℕ → ℕ → ℕ}
  (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
  {targetWord : List Bool → List Bool → List Bool → List Bool}
  (htarget : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
    encWordTriple encBits)
  {embedWord : List Bool → M' → List Bool}
  (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
    (encProd encBits encM') encBits)

include hsigBound htarget hembed

private theorem isOraclePPTOn_clawReductionHandlerWord :
    IsOraclePPTOn encClawCall encClawReply
      (fun ⟨caller, req, acc⟩ =>
        clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2 req acc) := by
  realize_ppt [clawReductionHandlerWord]

private theorem isOraclePPTOn_clawReductionRunWord
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPTOn encParamInput (encProd (encTokenOf encM') encWordClawClaimList)
      (fun p => clawReductionRunWord D S sigBound targetWord embedWord B p.1 p.2) := by
  -- Bound the encoded claim-list growth per oracle query.
  let growth (caller : ℕ × List Bool) (w : List Bool) : ℕ :=
    let paramWord := (wordPairDecoder.decode caller.2).2
    let payload := (payloadDecoderOf D).decode w
    let mWord := embedWord paramWord payload.message
    let y := targetWord paramWord mWord payload.opening
    2 * (2 * mWord.length + 2 * payload.opening.length + sigBound caller.1 y.length + 2) + 2
  have hgrowth : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => growth p.1 p.2)
      (encProd encParamInput encBits) encUnary := by
    dsimp only [growth]
    realize_ppt
  have hhandler := isOraclePPTOn_clawReductionHandlerWord D S hsigBound htarget hembed
  refine hB.run_interpret_preprocess_open_of_bounded_growth
    (input := encParamInput) (stateEncoding := encWordClawClaimList)
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller =>
      clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2)
    (prepare := fun p => p) (initial := fun _ => []) (growth := growth)
    ComputableInPolyTime.id' hhandler (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial)
    (by simpa only [encUnary_apply, List.length_replicate] using hgrowth.polyBounded_length) ?_
  -- Verify the per-step growth bound on every supported handler reply.
  intro caller req acc _ res hres
  supp_cases hres [clawReductionHandlerWord] with ⟨sig, ⟨raw, -, rfl⟩, rfl⟩
  refine ⟨trivial, ?_⟩
  dsimp only [growth]
  set p := wordPairDecoder.decode caller.2
  set payload := (payloadDecoderOf D).decode req.2
  set mWord := embedWord p.2 payload.message
  set y := targetWord p.2 mWord payload.opening
  split_ifs
  · dsimp only [encWordClawClaimList]
    rw [length_encList_append_singleton]
    have htake := List.length_take_le (sigBound caller.1 y.length) raw
    have hlen : (encWordClawClaim ⟨mWord, payload.opening,
          List.take (sigBound caller.1 y.length) raw⟩).length ≤
        2 * mWord.length + 2 * payload.opening.length + sigBound caller.1 y.length + 2 := by
      enc_len [encWordClawClaim_apply]
    omega
  · exact Nat.le_add_right _ _

/-- `clawReductionWord` is uniform strict oracle PPT whenever `sigBound`, `targetWord`, `embedWord`,
and `B` are efficient. -/
theorem isOraclePPT_clawReductionWord
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPT encBits (clawReductionWord D S sigBound targetWord embedWord B) := by
  have himpl : IsOraclePPT encBits (clawReductionWordImpl D S sigBound targetWord embedWord B) := by
    have := isOraclePPTOn_clawReductionRunWord D S hsigBound htarget hembed hB
    realize_ppt [clawReductionWordImpl]
  exact himpl.congr fun n keys _ oracle s =>
    runWith_clawReductionWordImpl_eq D S sigBound targetWord embedWord B n keys oracle s

end Certificates

/-! ### Exact `runClaw` `PMF` law equivalence -/

section LawEquivalence

private theorem contains_map_targetWord_eq {Message Tail : Type}
    {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (decM : Decoder encM) (targetWord : List Bool → List Bool → List Bool → List Bool)
    (J : Message → List Bool → Message × Tail) (paramWord : List Bool)
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (acc : List (ClawClaim (List Bool) (List Bool) (List Bool))) (m : Message) (r : List Bool) :
    (@List.contains _ instBEqOfDecidableEq
        (acc.map fun c => targetWord paramWord c.message c.opening)
        (targetWord paramWord (encM m) r)) =
      (acc.map fun c => J (decM.decode c.message) c.opening).contains (J m r) := by
  rw [Bool.eq_iff_iff, @List.contains_iff_mem _ instBEqOfDecidableEq _, List.contains_iff_mem]
  simp only [htargetEq, decM.decode_enc]
  simpa only [List.map_map, Function.comp_def] using
    List.mem_map_of_injective (f := encProd encM encT) (encProd encM encT).injective
      (l := acc.map fun c => J (decM.decode c.message) c.opening)

/-- At every `(n, paramWord)`, `(clawReductionWord ... B).toTyped decM n paramWord` has the exact
`PMF` law of `ACTMQ.clawReduction` inside `ACTMQ.runClaw` on `targetScheme S (encProd encM encT) n`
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
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (runClaw (targetScheme S (encProd encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (runClaw (targetScheme S (encProd encM encT) n) J
        (clawReduction (targetScheme S (encProd encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  let decClaim : ClawClaim (List Bool) (List Bool) (List Bool) →
      ClawClaim Message (List Bool) (List Bool) :=
    fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩
  unfold runClaw WordClawAdversary.toTyped clawReductionWord clawReduction
    WordExtractedForgerOf.toTyped WordExtractedForgerOf.atKey
    ProbOracleComp.runLog ProbOracleComp.runState
  simp only [targetScheme_keyGen, targetScheme_sign, wordPairDecoder.decode_enc, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  simp only [StateT.run, PMF.map_comp, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind · _) ?_
  rw [show ([], []) = (([] : List (ClawClaim (List Bool) (List Bool) (List Bool))).map decClaim, [])
      from rfl,
    ← ProbOracleComp.runWith_map_state (represent := fun st => (st.1.map decClaim, st.2))
      (step := ?_) (program := B n (encWordPair (pk, paramWord))) (s := ([], [])), PMF.bind_map]
  · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨tok, acc, log⟩ _ => ?_
    simp only [Function.comp_def, Prod.map, id_eq, targetScheme_verify, hembedEq, decClaim,
      List.map_map]
    rw [contains_map_targetWord_eq decM targetWord J paramWord htargetEq]
    simp only [htargetEq, decM.decode_enc]
    split_ifs
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, wordClawClaimListDecoder.decode_enc,
        List.map_cons, List.map_map, Function.comp_def, decM.decode_enc]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, wordClawClaimListDecoder.decode_enc,
        List.map_nil]
  · intro req ⟨acc, log⟩
    simp only [hembedEq, runWith_norm, pmf_norm, wordPairDecoder.decode_enc, decM.decode_enc]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    have hlen : sig.length ≤ sigBound n (targetWord paramWord
        (encM (embed ((payloadDecoderOf D).decode req.2).message))
        ((payloadDecoderOf D).decode req.2).opening).length := by
      rw [htargetEq, decM.decode_enc]
      exact hbound pk sk hkeys _ sig hsig
    rw [List.take_of_length_le hlen]
    simp only [stepValidClaim, targetScheme_verify, id_eq, hembedEq, decClaim, List.map_map,
      Function.comp_def]
    rw [contains_map_targetWord_eq decM targetWord J paramWord htargetEq]
    simp only [htargetEq, decM.decode_enc]
    split_ifs
    · simp only [List.map_append, List.map_cons, List.map_nil, decM.decode_enc]
    · rfl

end LawEquivalence

end

end Cslib.Crypto.AnonymousToken.ACTMQ
