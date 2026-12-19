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
In `eval_runClaw_clawReductionWord_eq`, `ProbOracleComp.runWith_map_state` relates the stateful
word execution to a pure `List.foldl` of `stepValidClaimWord` over the extracted signing log, which
then commutes with decoding via `map_foldl_stepValidClaimWord`.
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

/-- Uniform word-level realization of `ACTMQ.clawReduction`: executes `B` against the claw oracle
and prepends the final output token as a `WordClawClaim` when it verifies on an unlogged `J`-target,
returning `encWordClawClaimList []` otherwise. -/
def clawReductionWord (B : WordExtractedForgerOf M') : WordClawAdversary :=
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

end Definition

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
  have := isOraclePPTOn_clawReductionRunWord D S hsigBound htarget hembed hB
  realize_ppt [clawReductionWord]

end Certificates

/-! ### Exact `runClaw` `PMF` law equivalence -/

section LawEquivalence

private def stepValidClaimWord {M' : Type} (S : WordSignatureScheme)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool) (paramWord pk : List Bool)
    (acc : List WordClawClaim) (entry : Payload M' (List Bool) × List Bool) :
    List WordClawClaim :=
  let mWord := embedWord paramWord entry.1.message
  let y := targetWord paramWord mWord entry.1.opening
  if S.verify pk y entry.2 &&
      !(acc.map fun c => targetWord paramWord c.message c.opening).contains y then
    acc ++ [⟨mWord, entry.1.opening, entry.2⟩]
  else
    acc

private theorem contains_map_targetWord_eq {Message Tail : Type}
    {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (decM : Decoder encM) (targetWord : List Bool → List Bool → List Bool → List Bool)
    (J : Message → List Bool → Message × Tail) (paramWord : List Bool)
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (acc : List WordClawClaim) (m : Message) (r : List Bool) :
    (acc.map fun c => targetWord paramWord c.message c.opening).contains
        (targetWord paramWord (encM m) r) =
      (acc.map fun c => J (decM.decode c.message) c.opening).contains (J m r) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [htargetEq, decM.decode_enc]
  simpa only [List.map_map, Function.comp_def] using
    List.mem_map_of_injective (f := encProd encM encT) (encProd encM encT).injective
      (l := acc.map fun c => J (decM.decode c.message) c.opening)

private theorem map_foldl_stepValidClaimWord {M' Message Tail : Type}
    {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (decM : Decoder encM) (S : WordSignatureScheme)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail) (embed : M' → Message)
    (n : ℕ) (paramWord pk : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (extLog : List (Payload M' (List Bool) × List Bool)) (acc : List WordClawClaim) :
    (extLog.foldl (stepValidClaimWord S targetWord embedWord paramWord pk) acc).map
        (fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
          ClawClaim Message (List Bool) (List Bool))) =
      extLog.foldl (stepValidClaim (targetScheme S (encProd encM encT) n) J embed pk)
        (acc.map fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩) := by
  let decClaim : WordClawClaim → ClawClaim Message (List Bool) (List Bool) :=
    fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩
  induction extLog generalizing acc with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    simp only [stepValidClaimWord, stepValidClaim]
    rw [apply_ite (List.map decClaim)]
    refine ite_congr ?_ (fun _ => by simp [decClaim, hembedEq, decM.decode_enc]) (fun _ => rfl)
    simp only [hembedEq, contains_map_targetWord_eq decM targetWord J paramWord htargetEq]
    simp [htargetEq, decM.decode_enc, Function.comp_def]

private theorem eval_clawReductionRunWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord pk sk : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbOracleComp.runWith
      (fun q log =>
        (ProbComp.eval (S.sign sk (encProd encM encT
          (J (decM.decode (wordPairDecoder.decode q.2).1)
            (wordPairDecoder.decode q.2).2)))).map fun sig =>
          (sig, log ++ [((decM.decode (wordPairDecoder.decode q.2).1,
            (wordPairDecoder.decode q.2).2), sig)]))
      (clawReductionRunWord D S sigBound targetWord embedWord B n
        (encWordPair (pk, paramWord))) [] =
    (ProbOracleComp.runWith
      (fun p log =>
        (ProbComp.eval (S.sign sk (encProd encM encT (J (embed p.message) p.opening)))).map
          fun sig => (sig, log ++ [(p, sig)]))
      (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n pk) []).map
      (fun ⟨tok, extLog⟩ =>
        ((tok, extLog.foldl (stepValidClaimWord S targetWord embedWord paramWord pk) []),
          extLog.map fun (p, sig) => ((embed p.message, p.opening), sig))) := by
  dsimp only [clawReductionRunWord, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  let rep : List (Payload M' (List Bool) × List Bool) →
      ClawStateAcc × List ((Message × List Bool) × List Bool) :=
    fun extLog =>
      (extLog.foldl (stepValidClaimWord S targetWord embedWord paramWord pk) [],
        extLog.map fun (p, sig) => ((embed p.message, p.opening), sig))
  symm
  change PMF.map
    ((fun x : Token M' (List Bool) (List Bool) ×
        ClawStateAcc × List ((Message × List Bool) × List Bool) => ((x.1, x.2.1), x.2.2)) ∘
      Prod.map id rep) _ = _
  rw [← PMF.map_comp]
  refine congrArg (PMF.map _) (ProbOracleComp.runWith_map_state _ _ rep (fun req extLog => ?_)
    (B n (encWordPair (pk, paramWord))) [])
  -- Match one simulated query step using `sigBound` to eliminate `List.take`.
  unfold clawReductionHandlerWord
  rw [wordPairDecoder.decode_enc]
  simp only [StateT.run, hembedEq, runWith_norm, pmf_norm]
  simp only [wordPairDecoder.decode_enc, decM.decode_enc]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  have hlen : sig.length ≤ sigBound n (targetWord paramWord
      (encM (embed ((payloadDecoderOf D).decode req.2).message))
      ((payloadDecoderOf D).decode req.2).opening).length := by
    rw [htargetEq, decM.decode_enc]
    exact hbound _ sig hsig
  rw [List.take_of_length_le hlen]
  simp [rep, stepValidClaimWord, hembedEq]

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
  rw [eval_runClaw_clawReduction_eq _ _ _ (fun m r => J (embed m) r) (fun _ _ => rfl)]
  unfold runClaw runExtracted WordClawAdversary.toTyped clawReductionWord
  simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  -- Relate the stateful oracle run to the extracted log fold, then decode the final claim list.
  let decClaim : WordClawClaim → ClawClaim Message (List Bool) (List Bool) :=
    fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩
  have hrun := eval_clawReductionRunWord_eq D decM S sigBound targetWord embedWord J embed
    n paramWord pk sk hembedEq htargetEq (hbound pk sk hkeys) B
  unfold ProbOracleComp.runLog ProbOracleComp.runState
  rw [ProbOracleComp.simulate_map]
  simp only [runWith_norm, pmf_norm, wordPairDecoder.decode_enc]
  rw [hrun]
  simp only [pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨tok, extLog⟩ _ => ?_
  dsimp only [Function.comp_def, Prod.map, id_eq]
  have hlogged := map_foldl_stepValidClaimWord decM S targetWord embedWord J embed n paramWord pk
    hembedEq htargetEq extLog []
  simp only [List.map_nil] at hlogged
  apply congrArg PMF.pure
  dsimp only [clawExecutionOfExtracted]
  congr 1
  rw [apply_ite wordClawClaimListDecoder.decode, wordClawClaimListDecoder.decode_enc,
    wordClawClaimListDecoder.decode_enc, apply_ite (List.map decClaim), List.map_cons,
    List.map_nil, ← hlogged]
  refine ite_congr ?_ (fun _ => by simp [decClaim, hembedEq, decM.decode_enc]) (fun _ => rfl)
  simp only [hembedEq, contains_map_targetWord_eq decM targetWord J paramWord htargetEq]
  simp [htargetEq, decM.decode_enc, Function.comp_def]

end LawEquivalence

end

end Cslib.Crypto.AnonymousToken.ACTMQ
