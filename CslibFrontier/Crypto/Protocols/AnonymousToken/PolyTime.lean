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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time reduction witnesses for anonymous tokens and VOLE-ACT

This module provides uniform strict-PPT / oracle-PPT word-level realizations and runtime
certificates for the extracted-model reductions in `CslibFrontier.Crypto.Protocols.AnonymousToken`
(tracked under #7068):

* `Cslib.Crypto.AnonymousToken.targetForgerWord` (`Basic.targetForger`),
* `Cslib.Crypto.AnonymousToken.bindingReductionWord` (`Basic.bindingReduction`),
* `Cslib.Crypto.AnonymousToken.Conservation.noteForgerWord` (`Conservation.noteForger`), and
* `Cslib.Crypto.AnonymousToken.Conservation.commitmentBindingReductionWord`
  (`Conservation.commitmentBindingReduction`).

Each reduction is certified directly against `IsPPTOn` / `IsOraclePPTOn` / `IsPPT` / `IsOraclePPT`
with truncated adaptive oracle replies (`IsOraclePPTOn.query_take`) and proved equal in `PMF` law
to its typed extracted-model counterpart when instantiated on a `WordSignatureScheme` and a
polynomial-time target / commitment function. Combining `WordSignatureScheme.EUFCMA` and
`CollisionResistant` yields asymptotic word-level unforgeability and extracted credit conservation
without introducing any new hardness assumptions or leaking `ComputableTidily` / `IsTidy`.

This module stays within the extracted-witness asymptotic word model; the single-issuer draft
bridge (including issuer V4 range and policy enforcement) lives in `IssuerBridgePolyTime`,
while VOLEitH witness extraction, zero-knowledge, and `RandomTarget.reduceRedemptions` remain
separate (#7068).

Because word-level adversaries (`WordExtractedForgerOf`, `WordExtractedAdversary`) emit arbitrary
bit strings `w : List Bool` as oracle queries, both reductions (`targetForgerWordOf`,
`noteForgerHandlerWord`) and their corresponding word games (`extractedTokenWordGame`,
`extractedConservationWordGame`, via `.toTyped`) process every query as the typed value returned
by its total `Decoder` (`payloadDecoderOf D`, `wordRequestDecoder`), rather than rejecting
malformed query words as parse errors under a `PartialDecoder`. Because these total decoders
still parse pieces of the input (e.g., pair components or the leading tag bit selecting issue
vs. spend before decoding the tail), the resulting typed value can depend on the malformed input.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken

open Probability Turing.MultiTapeTM

/-! ### Encodings and total decoders -/

section Encodings

variable {Message : Type}

/-- Encode a semantic payload `(message, opening)` with bit-string opening randomness. -/
enc_structure encPayloadOf (encM : Message ↪ List Bool) : Payload Message (List Bool) where
  message : encM, opening : encBits

attribute [fun_prop] encPayloadOf_message_polyTime encPayloadOf_opening_polyTime
  encPayloadOf_mk_polyTime

/-- Encode a certified token `(payload, signature)` with bit-string signature. -/
enc_structure encTokenOf (encM : Message ↪ List Bool) :
    Token Message (List Bool) (List Bool) where
  payload : (encPayloadOf encM), signature : encBits

attribute [fun_prop] encTokenOf_payload_polyTime encTokenOf_signature_polyTime
  encTokenOf_mk_polyTime

/-- Encode a binding witness `(first, second)` over `Payload Message (List Bool)`. -/
enc_structure encBindingWitnessOf (encM : Message ↪ List Bool) :
    BindingWitness Message (List Bool) where
  first : (encPayloadOf encM), second : (encPayloadOf encM)

attribute [fun_prop] encBindingWitnessOf_first_polyTime encBindingWitnessOf_second_polyTime
  encBindingWitnessOf_mk_polyTime

end Encodings

/-- Encoding of one `(payload, signature)` entry in an extracted transcript. -/
abbrev encPayloadLogEntryOf {Message : Type} (encM : Message ↪ List Bool) :
    (Payload Message (List Bool) × List Bool) ↪ List Bool :=
  encProd (encPayloadOf encM) encBits

/-- Encoding of an extracted transcript `log`. -/
abbrev encPayloadLogOf {Message : Type} (encM : Message ↪ List Bool) :
    List (Payload Message (List Bool) × List Bool) ↪ List Bool :=
  encList (encPayloadLogEntryOf encM)

section ExecutionEncoding

variable {Message : Type}

/-- Encode an extracted execution `(publicKey, output, log)`. -/
enc_structure encExecutionOf (encM : Message ↪ List Bool) :
    Execution (List Bool) Message (List Bool) (List Bool) where
  publicKey : encBits, output : (encTokenOf encM), log : (encPayloadLogOf encM)

attribute [fun_prop] encExecutionOf_publicKey_polyTime encExecutionOf_output_polyTime
  encExecutionOf_log_polyTime encExecutionOf_mk_polyTime

end ExecutionEncoding

/-- Encoding of a bit-string payload `(msg, opening)`. -/
abbrev encWordPayload : Payload (List Bool) (List Bool) ↪ List Bool := encPayloadOf encBits

/-- Encoding of a bit-string token `(payload, signature)`. -/
abbrev encWordToken : Token (List Bool) (List Bool) (List Bool) ↪ List Bool := encTokenOf encBits

/-- Encoding of a bit-string binding witness. -/
abbrev encWordBindingWitness : BindingWitness (List Bool) (List Bool) ↪ List Bool :=
  encBindingWitnessOf encBits

/-- Encoding of an optional bit-string binding witness. -/
abbrev encOptionWordBindingWitness :
    Option (BindingWitness (List Bool) (List Bool)) ↪ List Bool :=
  encSilentOption encWordBindingWitness

/-- Encoding of a public word pair `(spk, ck)` or `(msg, sig)`. -/
abbrev encWordPair : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- Encoding of `(n, ck)` passed to parameterized collision and binding reductions. -/
abbrev encParamInput : (ℕ × List Bool) ↪ List Bool := encProd encUnary encBits

/-- Encoding of `(n, (spk, ck))` supplied to parameterized anonymous-token reductions. -/
abbrev encPublicInput : (ℕ × (List Bool × List Bool)) ↪ List Bool :=
  encProd encUnary encWordPair

/-- Encoding of `((n, ck), (pk, sk))` during logged execution against a word signature scheme. -/
abbrev encExtractedCaller : ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd encParamInput encWordPair

/-- Encoding of `(n, L)` supplied to signature-length bounds. -/
abbrev encNatPair : (ℕ × ℕ) ↪ List Bool := encProd encUnary encUnary

/-- Encoding of `(ck, (msg, opening))` supplied to keyed target encoders. -/
abbrev encKeyedWordPair : (List Bool × (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits encWordPair

/-- Encoding of `(n, (ck, (msg, opening)))` supplied to keyed target encoders. -/
abbrev encTargetArgsOf {Message : Type} (encM : Message ↪ List Bool) :
    (ℕ × (List Bool × (Message × List Bool))) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encM encBits))

/-- Encoding of `(n, (ck, (msg, opening)))` supplied to keyed bit-string target encoders. -/
abbrev encTargetArgs : (ℕ × (List Bool × (List Bool × List Bool))) ↪ List Bool :=
  encTargetArgsOf encBits

/-- Total decoder for `encWordPair`. -/
def wordPairDecoder : Decoder encWordPair :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Total decoder for `encPayloadOf encM` given a total decoder for `encM`. -/
def payloadDecoderOf {Message : Type} {encM : Message ↪ List Bool}
    (D : Decoder encM) : Decoder (encPayloadOf encM) :=
  (Decoder.pair D Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun p => (p.message, p.opening))
    (fun _ => rfl) (fun p => (encPayloadOf_apply encM ⟨p.1, p.2⟩).symm)

/-- Total decoder for `encWordPayload`. -/
abbrev wordPayloadDecoder : Decoder encWordPayload := payloadDecoderOf Decoder.bits

/-! ### Word-level extracted forgers and `targetForgerWord` -/

/-- A word-level extracted forger receives `(n, pkParam)` and queries the word payload channel
`((), encPayloadOf encM payload)` for bit-string signatures, returning a `Token`. -/
abbrev WordExtractedForgerOf (Message : Type) :=
  ℕ → List Bool → FunctionOracleComp Unit (Token Message (List Bool) (List Bool))

/-- Restrict a word-level extracted forger at verification key `spk` and auxiliary parameter `ck`
encoded via `encWordPair (spk, ck)`. -/
def WordExtractedForgerOf.atKey {Message : Type}
    (A : WordExtractedForgerOf Message) (ck : List Bool) : WordExtractedForgerOf Message :=
  fun n spk => A n (encWordPair (spk, ck))

/-- Interpret a word-level extracted forger as a typed `ExtractedForger` by processing every
query as the `Payload` returned by the total decoder `payloadDecoderOf D`, rather than rejecting
malformed query words (`PartialDecoder`), matching the oracle view simulated inside
`targetForgerWordOf`. -/
def WordExtractedForgerOf.toTyped {Message : Type} {encM : Message ↪ List Bool}
    (D : Decoder encM) (A : WordExtractedForgerOf Message) (n : ℕ) :
    ExtractedForger (List Bool) Message (List Bool) (List Bool) := fun pk =>
  ProbOracleComp.simulate
    (fun req : Unit × List Bool => ProbOracleComp.query ((payloadDecoderOf D).decode req.2))
    (A n pk)

/-- Generic word-level target-forgery reduction wrapping `targetForger`: runs
`targetForger (target n ck) (WordExtractedForgerOf.toTyped D (A.atKey ck) n) spk` and forwards
each target signing query to the word oracle with `sigBound` reply truncation. -/
def targetForgerWordOf {Message : Type} {encM : Message ↪ List Bool} (D : Decoder encM)
    (sigBound : ℕ → ℕ → ℕ)
    (target : ℕ → List Bool → Message → List Bool → List Bool)
    (A : WordExtractedForgerOf Message)
    (n : ℕ) (keys : List Bool × List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  let (spk, ck) := keys
  ProbOracleComp.simulate
    (fun msg : List Bool =>
      List.take (sigBound n msg.length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg))
    (targetForger (target n ck) (WordExtractedForgerOf.toTyped D (A.atKey ck) n) spk)

/-- `targetForgerWordOf` is uniform strict oracle PPT on `(n, (spk, ck))` whenever `A`,
`sigBound`, and `target` are polynomial-time. -/
theorem isOraclePPTOn_targetForgerWordOf {Message : Type} {encM : Message ↪ List Bool}
    (D : Decoder encM) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {target : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    {A : WordExtractedForgerOf Message} (hA : IsOraclePPT (encTokenOf encM) A) :
    IsOraclePPTOn encPublicInput encWordPair
      (fun p => targetForgerWordOf D sigBound target A p.1 p.2) := by
  have hinterp := hA.on.interpret_preprocess_open'
    (input := encPublicInput) (operationEncoding := encFinEnum Unit)
    (prepare := fun p : ℕ × List Bool × List Bool => (p.1, encWordPair p.2))
    (handler := fun (p : ℕ × List Bool × List Bool) (request : Unit × List Bool) =>
      let payload := (payloadDecoderOf D).decode request.2
      let msg := target p.1 p.2.2 payload.message payload.opening
      List.take (sigBound p.1 msg.length) <$> ProbOracleComp.query ((), msg))
    (resources := fun p w =>
      let payload := (payloadDecoderOf D).decode w
      sigBound p.1 (target p.1 p.2.2 payload.message payload.opening).length)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) fun p request reply hreply => by
      supp_cases hreply [OracleComp.support]
      exact List.length_take_le _ _
  let wordProg : (ℕ × List Bool × List Bool) → FunctionOracleComp Unit (List Bool × List Bool) :=
    fun p => do
      let tok ← OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (fun request : Unit × List Bool =>
            let payload := (payloadDecoderOf D).decode request.2
            let msg := target p.1 p.2.2 payload.message payload.opening
            List.take (sigBound p.1 msg.length) <$> ProbOracleComp.query ((), msg)))
        (A p.1 (encWordPair p.2))
      return (target p.1 p.2.2 tok.payload.message tok.payload.opening, tok.signature)
  have hword : IsOraclePPTOn encPublicInput encWordPair wordProg := by realize_ppt [wordProg]
  refine hword.congr fun ⟨n, spk, ck⟩ State oracle s => ?_
  simp only [wordProg, targetForgerWordOf, targetForger, WordExtractedForgerOf.toTyped,
    WordExtractedForgerOf.atKey, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
  rfl

/-- Running `targetForger` with `sigBound`-truncated word signing against
`SignatureScheme.signingOracleOf` along an encoding `tag : Target → List Bool` preserves the joint
law of `(output, targetLog)` against `runState`. -/
private theorem eval_signingOracle_take_targetForger_eq
    {Message Target : Type}
    (S : WordSignatureScheme) (sk : List Bool)
    (target : Message → List Bool → Target) (tag : Target → List Bool)
    (sigBound : ℕ → ℕ)
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound msg.length)
    (A : ExtractedForger (List Bool) Message (List Bool) (List Bool)) (pk : List Bool) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (S.signingOracle sk))
      (ProbOracleComp.simulate
        (fun msg : List Bool =>
          List.take (sigBound msg.length) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg))
        (targetForger (fun m o => tag (target m o)) A pk))).run []) =
      (ProbComp.eval ((targetForger target A pk).runState
        (fun msg acc => (fun sig => (sig, acc ++ [(msg, sig)])) <$> S.sign sk (tag msg)) |>.run
          [])).map
        fun ⟨res, acc⟩ => ((tag res.1, res.2), (acc.map (fun e => tag e.1)).reverse) := by
  simp only [targetForger, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
  have hsim := ProbOracleComp.runWith_map_state
    (fun payload acc =>
      PMF.map (fun sig => (sig, acc ++ [(target payload.message payload.opening, sig)]))
        (S.sign sk (tag (target payload.message payload.opening))).eval)
    (fun payload state =>
      PMF.map (Prod.map (List.take (sigBound (tag (target payload.message payload.opening)).length))
        id) (S.signingOracle sk ((), tag (target payload.message payload.opening)) state).eval)
    (fun acc : List (Target × List Bool) => (acc.map (fun e => tag e.1)).reverse)
    (fun payload acc => by
      change _ = PMF.map _ (SignatureScheme.signingOracleOf S.sign sk _ _).eval
      simp only [SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
        runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      simp [List.take_of_length_le (hbound _ sig hsig), List.map_append, List.reverse_append])
    (A pk) []
  simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, List.map_nil, List.reverse_nil]
    using (congrArg (PMF.map (Prod.map
      (fun token : Token Message (List Bool) (List Bool) =>
        (tag (target token.payload.message token.payload.opening), token.signature)) id)) hsim).symm

/-- Generic word-level target-forgery law equality: at every security parameter `n` and public
parameter `ck`, `targetForgerWordOf D sigBound (fun n' ck' m o => tag (target n' ck' m o))`
matches `eufCmaExperiment` of `Basic.targetForger` on the `tag`-wrapped `WordSignatureScheme`
whenever `tag` is injective and `sigBound` bounds supported signature lengths of `S`. -/
theorem eval_eufCmaGame_targetForgerWordOf_eq {Message Target : Type} [DecidableEq Target]
    {encM : Message ↪ List Bool} (D : Decoder encM) (S : WordSignatureScheme)
    (target : ℕ → List Bool → Message → List Bool → Target)
    (tag : Target → List Bool) (htag : Function.Injective tag)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (A : WordExtractedForgerOf Message) (ck : List Bool) :
    ProbComp.eval (S.eufCmaGame
      (fun m spk => targetForgerWordOf D sigBound
        (fun n' ck' m' o' => tag (target n' ck' m' o')) A m (spk, ck)) n) =
      ProbComp.eval
        ((Signature.Scheme.mk (S.keyGen n) (fun sk t => S.sign sk (tag t))
          (fun pk t sig => S.verify pk (tag t) sig)).eufCmaExperiment
        (targetForger (target n ck)
          (WordExtractedForgerOf.toTyped D (A.atKey ck) n))) := by
  simp only [WordSignatureScheme.eufCmaGame, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [targetForgerWordOf]
  rw [funext fun l => funext (Signer.ofSign_apply (fun sk t => S.sign sk (tag t)) sk l),
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog,
    eval_signingOracle_take_targetForger_eq S sk (target n ck) tag (sigBound n)
      (hbound pk sk hkeys) (WordExtractedForgerOf.toTyped D (A.atKey ck) n) pk]
  simp only [PMF.bind_map, Function.comp_def, freshMessage, List.contains_reverse]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨t, sig⟩, log⟩ _ => ?_
  have hcontains : tag t ∈ (log.map Prod.fst).map tag ↔ t ∈ log.map Prod.fst :=
    List.mem_map_of_injective htag
  simp only [List.map_map, Function.comp_def] at hcontains
  simp [decide_eq_decide.mpr hcontains, Bool.and_comm]

/-- Word-level target-forgery reduction corresponding to `targetForger`: specializes
`targetForgerWordOf Decoder.bits`. -/
def targetForgerWord (sigBound : ℕ → ℕ → ℕ)
    (target : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool))
    (n : ℕ) (keys : List Bool × List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
  targetForgerWordOf Decoder.bits sigBound target A n keys

/-- `targetForgerWord` is uniform strict oracle PPT on `(n, (spk, ck))` whenever `A`, `sigBound`,
and `target` are polynomial-time. -/
theorem isOraclePPTOn_targetForgerWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {target : ℕ → List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encBits)
    {A : WordExtractedForgerOf (List Bool)} (hA : IsOraclePPT encWordToken A) :
    IsOraclePPTOn encPublicInput encWordPair
      (fun p => targetForgerWord sigBound target A p.1 p.2) :=
  isOraclePPTOn_targetForgerWordOf Decoder.bits hsigBound htarget hA

/-- At every security parameter `n` and public parameter `ck`, `targetForgerWord` matches the typed
`Basic.targetForger` reduction inside `EUFCMA`, provided `sigBound` bounds supported signature
lengths of `S`. -/
theorem eval_eufCmaGame_targetForgerWord_eq (S : WordSignatureScheme)
    (target : ℕ → List Bool → List Bool → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (A : WordExtractedForgerOf (List Bool)) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (S.eufCmaGame (fun m spk => targetForgerWord sigBound target A m (spk, ck)) n) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment
        (targetForger (target n ck)
          (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n))) :=
  eval_eufCmaGame_targetForgerWordOf_eq Decoder.bits S target id Function.injective_id sigBound
    n (hbound n) A ck

/-! ### `bindingReductionWord` and asymptotic extracted-token security -/

/-- Word-level logged execution corresponding to `runExtracted`: generates `keys ← S.keyGen n`,
runs `A` on `encWordPair (keys.1, ck)` against `S.sign keys.2` after decoding each request with
`payloadDecoderOf D`, and records every semantic payload query and reply. -/
def runExtractedWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    (target : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM)
    (A : WordExtractedForgerOf Message)
    (n : ℕ) (ck : List Bool) :
    ProbComp (Execution (List Bool) Message (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let (output, log) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        (fun (req : Unit × List Bool)
             (acc : List (Payload Message (List Bool) × List Bool)) =>
          let payload := (payloadDecoderOf D).decode req.2
          let msg := target n ck payload.message payload.opening
          (fun sig => (sig, acc ++ [(payload, sig)])) <$> S.sign keys.2 msg))
      (A n (encWordPair (keys.1, ck)))).run []
  return ⟨keys.1, output, log⟩

private theorem isPPTOn_runExtractedHandler {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {target : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) :
    IsPPTOn (encHandlerCall encExtractedCaller (encFinEnum Unit) (encPayloadLogOf encM))
      (encProd encBits (encPayloadLogOf encM))
      (fun ⟨caller, req, acc⟩ =>
        let payload := (payloadDecoderOf D).decode req.2
        let msg := target caller.1.1 caller.1.2 payload.message payload.opening
        (fun sig => (sig, acc ++ [(payload, sig)])) <$> S.sign caller.2.2 msg) := by
  realize_ppt

/-- `runExtractedWord` is uniform strict PPT in `(n, ck)` whenever `target` and `A` are
efficient. -/
theorem isPPTOn_runExtractedWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {target : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM)
    {A : WordExtractedForgerOf Message} (hA : IsOraclePPT (encTokenOf encM) A) :
    IsPPTOn encParamInput (encExecutionOf encM)
      (fun p => runExtractedWord S target D A p.1 p.2) := by
  obtain ⟨dc, dd, hdecBound⟩ :=
    (payloadDecoderOf D).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨tc, td, htBound⟩ := htarget.polyBounded_length.exists_le
  obtain ⟨sc, sd, hsBound⟩ := S.sign_ppt.length_le
  let polyB (B : ℕ) : ℕ :=
    let decL := dc * (B + 1) ^ dd
    let msgL := tc * (4 * B + 2 * decL + 10) ^ td
    let sigL := sc * (2 * B + msgL + 2) ^ sd
    2 * (2 * decL + 2 * sigL + 4) + 2
  let growth (c : (ℕ × List Bool) × (List Bool × List Bool)) (w : List Bool) : ℕ :=
    polyB (encProd encExtractedCaller encBits (c, w)).length
  have hrun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encExtractedCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encPayloadLogOf encM)
    (prepare := fun c : (ℕ × List Bool) × (List Bool × List Bool) =>
      (c.1.1, encWordPair (c.2.1, c.1.2)))
    (handler := fun caller req acc =>
      let payload := (payloadDecoderOf D).decode req.2
      let msg := target caller.1.1 caller.1.2 payload.message payload.opening
      (fun sig => (sig, acc ++ [(payload, sig)])) <$> S.sign caller.2.2 msg)
    (by realize_ppt) (isPPTOn_runExtractedHandler S htarget D) (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial) (growth := growth)
    (by dsimp only [growth, polyB]; growth_poly)
    (fun caller req acc _ res hres => by
      supp_cases hres with ⟨sig, hsig, rfl⟩
      refine ⟨trivial, ?_⟩
      let B := (encProd encExtractedCaller encBits (caller, req.2)).length
      obtain ⟨hB_w, hB_n, hB_ck, hB_sk⟩ :
          req.2.length ≤ B ∧ caller.1.1 ≤ B ∧ caller.1.2.length ≤ B ∧ caller.2.2.length ≤ B := by
        dsimp only [B, encExtractedCaller, encParamInput, encWordPair]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> enc_len
      let payload := (payloadDecoderOf D).decode req.2
      let msg := target caller.1.1 caller.1.2 payload.message payload.opening
      have hplen : (encPayloadOf encM payload).length ≤ dc * (B + 1) ^ dd :=
        le_trans (by simpa only [encBits_apply] using hdecBound req.2)
          (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have hmlen : msg.length ≤ tc * (4 * B + 2 * (dc * (B + 1) ^ dd) + 10) ^ td := by
        have hm := htBound (caller.1.1, caller.1.2, payload.message, payload.opening)
        have hpenc := congrArg List.length (encPayloadOf_apply encM payload)
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
          at hm hpenc
        exact hm.trans (Nat.mul_le_mul_left tc (Nat.pow_le_pow_left (by omega) td))
      have hslen : sig.length ≤
          sc * (2 * B + tc * (4 * B + 2 * (dc * (B + 1) ^ dd) + 10) ^ td + 2) ^ sd := by
        have hs := hsBound (caller.2.2, msg) sig hsig
        simp only [length_encProd, encBits_apply] at hs
        exact hs.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))
      change (encPayloadLogOf encM (acc ++ [(payload, sig)])).length ≤
        (encPayloadLogOf encM acc).length + growth caller req.2
      simp only [encPayloadLogOf, length_encList_append_singleton, encPayloadLogEntryOf,
        length_encProd, encBits_apply, growth, polyB, B] at hplen hslen ⊢
      omega)
  have _ := S.keyGen_ppt
  realize_ppt [runExtractedWord]

/-- `runExtractedWord` agrees in `PMF` law with `Basic.runExtracted` on `S.toScheme n` and
`WordExtractedForgerOf.toTyped`. -/
theorem eval_runExtractedWord_eq {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    (target : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (A : WordExtractedForgerOf Message) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (runExtractedWord S target D A n ck) =
      ProbComp.eval (runExtracted (S.toScheme n) (target n ck)
        (WordExtractedForgerOf.toTyped D (A.atKey ck) n)) := by
  simp only [runExtractedWord, runExtracted, WordSignatureScheme.toScheme_keyGen,
    WordSignatureScheme.toScheme_sign, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    ProbOracleComp.runLog, ProbOracleComp.runState, runWith_norm, pmf_norm]

/-- Finding a binding witness in a transcript runs in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_findBindingWitness {Message : Type} {encM : Message ↪ List Bool}
    {target : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Payload Message (List Bool) ×
          List (Payload Message (List Bool) × List Bool) =>
        findBindingWitness (target p.1.1 p.1.2) p.2.1 p.2.2)
      (encProd encParamInput (encProd (encPayloadOf encM) (encPayloadLogOf encM)))
      (encSilentOption (encBindingWitnessOf encM)) :=
  ComputableInPolyTime.optionMapWithInput
    (ComputableInPolyTime.findWithInput (by fun_prop) (by realize_ppt)) (by fun_prop)

/-- Word-level binding reduction corresponding to `Basic.bindingReduction`: executes
`runExtractedWord` and searches the transcript for a target collision with the output payload. -/
def bindingReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    (target : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (A : WordExtractedForgerOf Message)
    (n : ℕ) (ck : List Bool) : ProbComp (Option (BindingWitness Message (List Bool))) :=
  (fun run => findBindingWitness (target n ck) run.output.payload run.log) <$>
    runExtractedWord S target D A n ck

/-- `bindingReductionWord` is uniform strict PPT in `(n, ck)`. -/
@[program_certificate]
theorem isPPTOn_bindingReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {target : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => target p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {A : WordExtractedForgerOf Message} (hA : IsOraclePPT (encTokenOf encM) A) :
    IsPPTOn encParamInput (encSilentOption (encBindingWitnessOf encM))
      (fun p => bindingReductionWord S target D A p.1 p.2) := by
  have _ := isPPTOn_runExtractedWord S htarget D hA
  have _ := computableInPolyTime_findBindingWitness htarget
  realize_ppt [bindingReductionWord]

/-- `bindingReductionWord` has the exact `PMF` law of `Basic.bindingReduction` on `S.toScheme n`
and `WordExtractedForgerOf.toTyped`. -/
theorem eval_bindingReductionWord_eq {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    (target : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (A : WordExtractedForgerOf Message) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (bindingReductionWord S target D A n ck) =
      ProbComp.eval (bindingReduction (S.toScheme n) (target n ck)
        (WordExtractedForgerOf.toTyped D (A.atKey ck) n)) := by
  simp only [bindingReductionWord, bindingReduction, ProbComp.eval_map, eval_runExtractedWord_eq]

/-- Keyed word-level target function applying a collision-resistant hash `H` under key `ck` to
the framed payload `encWordPayload ⟨msg, opening⟩`. -/
def wordPayloadTarget (H : List Bool → List Bool → List Bool)
    (_ : ℕ) (ck msg opening : List Bool) : List Bool :=
  H ck (encWordPayload ⟨msg, opening⟩)

private theorem computableInPolyTime_wordPayloadTarget
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        wordPayloadTarget H p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encBits := by
  realize_ppt [wordPayloadTarget]

private theorem isOraclePPT_sampleList_bind
    {B : ℕ → List Bool × List Bool → FunctionOracleComp Unit (List Bool × List Bool)}
    (hB : IsOraclePPTOn encPublicInput encWordPair (fun p => B p.1 p.2)) :
    IsOraclePPT (encProd encBits encBits) (fun n pk => do
      let ck ← ProbOracleComp.sample (BitString.sampleList n)
      B n (pk, ck)) := by
  realize_ppt

private theorem eval_eufCmaGame_sampleList_bind_eq (S : WordSignatureScheme)
    (B : ℕ → List Bool × List Bool → FunctionOracleComp Unit (List Bool × List Bool)) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame (fun m pk => do
        let ck ← ProbOracleComp.sample (BitString.sampleList m)
        B m (pk, ck)) n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval (S.eufCmaGame (fun m spk => B m (spk, ck)) n) := by
  simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
  exact PMF.bind_comm _ _ _

/-- Key-sampling EUF-CMA wrapper around `targetForgerWord` for `wordPayloadTarget H`. -/
noncomputable def sampledTargetForger (sigBound : ℕ → ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) : Forger :=
  fun n pk => do
    let ck ← ProbOracleComp.sample (BitString.sampleList n)
    targetForgerWord sigBound (wordPayloadTarget H) A n (pk, ck)

/-- `sampledTargetForger` is uniform strict oracle PPT whenever `sigBound`, `H`, and `A` are
efficient. -/
theorem isOraclePPT_sampledTargetForger {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : WordExtractedForgerOf (List Bool)} (hA : IsOraclePPT encWordToken A) :
    IsOraclePPT (encProd encBits encBits) (sampledTargetForger sigBound H A) :=
  isOraclePPT_sampleList_bind
    (isOraclePPTOn_targetForgerWord hsigBound (computableInPolyTime_wordPayloadTarget hH) hA)

/-- Disintegrate `S.eufCmaGame (sampledTargetForger sigBound H A) n` over the commitment key `ck`
sampled from `BitString.sampleList n`. -/
theorem eval_eufCmaGame_sampledTargetForger_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame (sampledTargetForger sigBound H A) n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval (S.eufCmaGame
          (fun m spk => targetForgerWord sigBound (wordPayloadTarget H) A m (spk, ck)) n) :=
  eval_eufCmaGame_sampleList_bind_eq S _ n

/-- Collision finder extracted from `bindingReductionWord` by mapping `some w` to its two distinct
encoded payloads `(encWordPayload w.first, encWordPayload w.second)`. -/
def targetCollisionFinder (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) : CollisionFinder :=
  fun n ck =>
    (fun witness =>
      witness.elim ([], []) fun w => (encWordPayload w.first, encWordPayload w.second)) <$>
        bindingReductionWord S (wordPayloadTarget H) Decoder.bits A n ck

/-- `targetCollisionFinder` is uniform strict PPT whenever `H` and `A` are efficient. -/
@[program_certificate]
theorem isPPT_targetCollisionFinder (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : WordExtractedForgerOf (List Bool)} (hA : IsOraclePPT encWordToken A) :
    IsPPT (encProd encBits encBits) (targetCollisionFinder S H A) := by
  have _ := isPPTOn_bindingReductionWord S (computableInPolyTime_wordPayloadTarget hH)
    Decoder.bits hA
  realize_ppt [targetCollisionFinder]

/-- Pointwise reduction from `bindingExperiment` at key `ck` to a hash collision produced by
`targetCollisionFinder`. -/
theorem bindingExperiment_le_collision (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) (n : ℕ) (ck : List Bool) :
    (ProbComp.eval (bindingExperiment (S.toScheme n) (wordPayloadTarget H n ck)
      (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n))) true ≤
      (ProbComp.eval (do
        let pair ← targetCollisionFinder S H A n ck
        return isCollision H (fun _ _ => true) n ck pair.1 pair.2)) true := by
  simp only [bindingExperiment, targetCollisionFinder, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, eval_bindingReductionWord_eq, PMF.bind_map, Function.comp_def]
  refine Cslib.Probability.PMF.map_true_mono _ fun w _ hw => ?_
  rcases w with _ | w
  · simp at hw
  · simp only [Option.any_some, checkBindingWitness, decide_eq_true_eq] at hw
    simp only [Option.elim_some, isCollision_eq_true_iff, ne_eq, true_and]
    exact ⟨fun heq => hw.1 (congrArg Payload.message (encWordPayload.injective heq)), hw.2⟩

private theorem negligible_sampleList_add_bound (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (game : ℕ → ProbComp Bool) (perKeyGame : ℕ → List Bool → ProbComp Bool)
    (forger : Forger) (perKeyForger : ℕ → List Bool → Forger)
    (collFinder : CollisionFinder)
    (hforgeNeg : Negligible
      (fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame forger n))))
    (hcollNeg : Negligible
      (fun n =>
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true) collFinder n))))
    (hgame : ∀ n, ProbComp.eval (game n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck => ProbComp.eval (perKeyGame n ck))
    (hforge : ∀ n, ProbComp.eval (S.eufCmaGame forger n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval (S.eufCmaGame (perKeyForger n ck) n))
    (hpt : ∀ n ck,
      (ProbComp.eval (perKeyGame n ck)) true ≤
        (ProbComp.eval (S.eufCmaGame (perKeyForger n ck) n)) true +
          (ProbComp.eval (do
            let pair ← collFinder n ck
            return isCollision H (fun _ _ => true) n ck pair.1 pair.2)) true) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (game n))) := by
  refine negligible_of_le (hforgeNeg.add_fun hcollNeg) fun n => ?_
  have hbind : (ProbComp.eval (game n)) true ≤
      (ProbComp.eval (S.eufCmaGame forger n)) true +
        (ProbComp.eval (collisionGame H (fun _ _ => true) collFinder n)) true := by
    rw [hgame n, hforge n, collisionGame, ProbComp.eval_bind]
    exact Cslib.Probability.PMF.bind_apply_le_add_on_support _ true fun ck _ => hpt n ck
  simpa only [Game.succProbability, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)] using ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hbind

/-- Word-level extracted anonymous-token game: sample `ck ← BitString.sampleList n`, run
`runExtractedWord` with `wordPayloadTarget H`, and accept when `extractedAccept` holds. Every
bit-string oracle query from `A` is processed as the `Payload` returned by the total decoder
`payloadDecoderOf Decoder.bits` (`WordExtractedForgerOf.toTyped Decoder.bits`), rather than
rejecting malformed query words (`PartialDecoder`). -/
noncomputable def extractedTokenWordGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runExtractedWord S (wordPayloadTarget H) Decoder.bits A n ck
  return extractedAccept (S.toScheme n) (wordPayloadTarget H n ck) run

/-- `extractedTokenWordGame` has the exact `PMF` law of sampling `ck ← BitString.sampleList n`
and running `extractedExperiment` on `(A.atKey ck).toTyped Decoder.bits n`. -/
theorem eval_extractedTokenWordGame_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedForgerOf (List Bool)) (n : ℕ) :
    ProbComp.eval (extractedTokenWordGame S H A n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval (extractedExperiment (S.toScheme n) (wordPayloadTarget H n ck)
          (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n)) := by
  simp only [extractedTokenWordGame, extractedExperiment, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, eval_runExtractedWord_eq]
  rfl

/-- Word-level unforgeability of extracted anonymous tokens: assuming only `S.EUFCMA`,
`CollisionResistant H`, and efficient `H` and `A` (with the signature length bound obtained
internally from `S.toSignatureScheme.exists_sign_length_bound`), any oracle-PPT adversary has
negligible winning probability in `extractedTokenWordGame`. -/
theorem negligible_extractedTokenWordGame (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hH : CollisionResistant H)
    (A : WordExtractedForgerOf (List Bool)) (hA : IsOraclePPT encWordToken A) :
    Negligible
      (fun n => Game.succProbability (ProbComp.eval (extractedTokenWordGame S H A n))) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hsigBound
  have hforgeNeg := hS.negligible (sampledTargetForger sigBound H A)
    (isOraclePPT_sampledTargetForger hsigPoly hHPoly hA)
  have hcollNeg := hH.negligible (targetCollisionFinder S H A)
    (isPPT_targetCollisionFinder S hHPoly hA)
  refine negligible_sampleList_add_bound S H
    (extractedTokenWordGame S H A)
    (fun n ck => extractedExperiment (S.toScheme n) (wordPayloadTarget H n ck)
      (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n))
    (sampledTargetForger sigBound H A)
    (fun _ ck m spk => targetForgerWord sigBound (wordPayloadTarget H) A m (spk, ck))
    (targetCollisionFinder S H A)
    hforgeNeg hcollNeg
    (eval_extractedTokenWordGame_eq S H A)
    (eval_eufCmaGame_sampledTargetForger_eq S sigBound H A) ?_
  intro n ck
  have hle_enn := ENNReal.coe_le_coe.mpr (extracted_succProbability_le (S.toScheme n)
    (wordPayloadTarget H n ck) (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n))
  simp only [Experiment.succProbability, Game.succProbability, ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle_enn
  have hforgEq :
      ProbComp.eval (S.eufCmaGame (fun m spk => targetForgerWordOf Decoder.bits sigBound
          (wordPayloadTarget H) A m (spk, ck)) n) =
        ProbComp.eval ((S.toScheme n).eufCmaExperiment
          (targetForger (wordPayloadTarget H n ck)
            (WordExtractedForgerOf.toTyped Decoder.bits (A.atKey ck) n))) :=
    eval_eufCmaGame_targetForgerWordOf_eq Decoder.bits S (wordPayloadTarget H) id
      Function.injective_id sigBound n
      (fun pk sk hkeys msg sig hsig => hsigBound n (pk, sk) hkeys msg sig hsig) A ck
  rw [← hforgEq] at hle_enn
  exact hle_enn.trans (add_le_add le_rfl (bindingExperiment_le_collision S H A n ck))

/-! ### Extracted VOLE-ACT conservation: `noteForgerWord` -/

namespace Conservation

section ConservationEncodings

/-- Binary-credit encoding of semantic `Credit.Note`s with bit-string nullifiers and contexts. -/
enc_structure encCreditNote : Credit.Note (List Bool) (List Bool) where
  nullifier : encBits, context : encBits, credit : encNat, refund : encNat

attribute [fun_prop] encCreditNote_nullifier_polyTime encCreditNote_context_polyTime
  encCreditNote_credit_polyTime encCreditNote_refund_polyTime encCreditNote_mk_polyTime

/-- Encoding of extracted issuance requests with binary credit amount. -/
enc_structure encIssueRequest :
    IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) where
  ctx : encBits, amount : encNat, commitment : encBits, nullifier : encBits, opening : encBits

attribute [fun_prop] encIssueRequest_ctx_polyTime encIssueRequest_amount_polyTime
  encIssueRequest_commitment_polyTime encIssueRequest_nullifier_polyTime
  encIssueRequest_opening_polyTime encIssueRequest_mk_polyTime

/-- Encoding of extracted spend requests with binary credit, debit, and refund fields. -/
enc_structure encSpendRequest :
    SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, refund : encNat,
  changeCommitment : encBits, oldCredit : encNat, oldOpening : encBits, oldRefund : encNat,
  signature : encBits, newNullifier : encBits, newCredit : encNat, newOpening : encBits

attribute [fun_prop] encSpendRequest_ctx_polyTime encSpendRequest_nullifier_polyTime
  encSpendRequest_debit_polyTime encSpendRequest_refund_polyTime
  encSpendRequest_changeCommitment_polyTime encSpendRequest_oldCredit_polyTime
  encSpendRequest_oldOpening_polyTime encSpendRequest_oldRefund_polyTime
  encSpendRequest_signature_polyTime encSpendRequest_newNullifier_polyTime
  encSpendRequest_newCredit_polyTime encSpendRequest_newOpening_polyTime
  encSpendRequest_mk_polyTime

end ConservationEncodings

/-- Equivalence between `Request` and the sum `IssueRequest ⊕ SpendRequest`. -/
def requestEquiv :
    Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ≃
      IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) ⊕
        SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue req => .inl req
    | .spend req => .inr req
  invFun
    | .inl req => .issue req
    | .inr req => .spend req
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r <;> rfl

/-- Sum encoding of `IssueRequest ⊕ SpendRequest`. -/
abbrev encRequestSum :
    IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) ⊕
      SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  encSum encIssueRequest encSpendRequest

/-- Tagged sum encoding of an extracted issuance/spend `Request`. -/
abbrev encWordRequest :
    Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  requestEquiv.toEmbedding.trans encRequestSum

/-- Encoding of a semantic note payload `(note, opening)`. -/
abbrev encNotePayload : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) ↪ List Bool :=
  encPayloadOf encCreditNote

/-- Encoding of a semantic note token `(payload, signature)`. -/
abbrev encNoteToken :
    Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool) ↪ List Bool :=
  encTokenOf encCreditNote

/-- Encoding of a list of accepted `Request` records. -/
abbrev encRequestLog :
    List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encList encWordRequest

/-- Inputs `(nullifier, context, credit, opening)` supplied to note commitment functions. -/
structure ComInput where
  /-- Nullifier of the note being committed. -/
  nullifier : List Bool
  /-- Issuance context of the note being committed. -/
  context : List Bool
  /-- Credit balance committed in the note. -/
  credit : ℕ
  /-- Opening randomness of the commitment. -/
  opening : List Bool
  deriving DecidableEq

/-- Framed layout encoding of `ComInput`, keeping the nested layout
`encProd encBits (encProd encBits (encProd encNat encBits))`. -/
enc_structure encComInput : ComInput where
  nullifier : encBits, context : encBits, credit : encNat, opening : encBits

attribute [fun_prop] encComInput_nullifier_polyTime encComInput_context_polyTime
  encComInput_credit_polyTime encComInput_opening_polyTime encComInput_mk_polyTime

/-- Encoding of `((n, ck), comInput)` supplied to keyed note commitments. -/
abbrev encComArgs : ((ℕ × List Bool) × ComInput) ↪ List Bool :=
  encProd encParamInput encComInput

private theorem computableInPolyTime_com_uncurry
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool × ℕ × List Bool =>
        com p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd encBits (encProd encNat encBits))))
      encBits :=
  hcom.comp (show ComputableInPolyTime
    (fun p : (ℕ × List Bool) × List Bool × List Bool × ℕ × List Bool =>
      (p.1, (⟨p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : ComInput))) _ encComArgs by realize_ppt)

/-- Encoding of `(commitment, refund)` passed to commitment-refund taggers. -/
abbrev encTagPair : (List Bool × ℕ) ↪ List Bool :=
  encProd encBits encNat

/-- Encoding of a handler invocation `(caller, req, accepted)` in `noteForgerWord`. -/
abbrev encRequestCall :
    (ℕ × List Bool) × (Unit × List Bool) ×
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encHandlerCall encParamInput (encFinEnum Unit) encRequestLog

/-- Encoding of a handler result `(replyWord, accepted)` in `noteForgerWord`. -/
abbrev encRequestReply :
    (List Bool × List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) ↪
      List Bool :=
  encProd encBits encRequestLog

/-- Total decoder for `encCreditNote`. -/
def creditNoteDecoder : Decoder encCreditNote :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.nat))).map
    (fun (nf, ctx, cr, rf) => ⟨nf, ctx, cr, rf⟩)
    (fun n => (n.nullifier, n.context, n.credit, n.refund))
    (fun _ => rfl)
    (fun (nf, ctx, cr, rf) => (encCreditNote_apply ⟨nf, ctx, cr, rf⟩).symm)

/-- Total decoder for `encIssueRequest`. -/
def issueRequestDecoder : Decoder encIssueRequest :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun (ctx, amt, c, nf, op) => ⟨ctx, amt, c, nf, op⟩)
    (fun r => (r.ctx, r.amount, r.commitment, r.nullifier, r.opening))
    (fun _ => rfl)
    (fun (ctx, amt, c, nf, op) => (encIssueRequest_apply ⟨ctx, amt, c, nf, op⟩).symm)

/-- Total decoder for `encSpendRequest`. -/
def spendRequestDecoder : Decoder encSpendRequest :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
          (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits))))))))))).map
    (fun (ctx, nf, deb, ref, cc, oc, oo, oref, sig, nnf, nc, no) =>
      ⟨ctx, nf, deb, ref, cc, oc, oo, oref, sig, nnf, nc, no⟩)
    (fun s => (s.ctx, s.nullifier, s.debit, s.refund, s.changeCommitment, s.oldCredit,
      s.oldOpening, s.oldRefund, s.signature, s.newNullifier, s.newCredit, s.newOpening))
    (fun _ => rfl)
    (fun (ctx, nf, deb, ref, cc, oc, oo, oref, sig, nnf, nc, no) =>
      (encSpendRequest_apply ⟨ctx, nf, deb, ref, cc, oc, oo, oref, sig, nnf, nc, no⟩).symm)

/-- Total decoder for `encWordRequest`. -/
def wordRequestDecoder : Decoder encWordRequest :=
  (Decoder.sum issueRequestDecoder spendRequestDecoder).map
    requestEquiv.symm requestEquiv requestEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Total decoder for `encNotePayload`. -/
abbrev notePayloadDecoder : Decoder encNotePayload :=
  payloadDecoderOf creditNoteDecoder

/-- Canonical injective word tag pairing a commitment word and binary refund natural number. -/
def wordTag (c : List Bool) (x : ℕ) : List Bool :=
  encTagPair (c, x)

/-- `wordTag` is injective as a function of `(commitment, refund)`. -/
theorem wordTag_injective : Function.Injective (fun p : List Bool × ℕ => wordTag p.1 p.2) :=
  encTagPair.injective

/-- `wordTag` is computable in polynomial time under `encTagPair`. -/
theorem computableInPolyTime_wordTag :
    ComputableInPolyTime (fun p : List Bool × ℕ => wordTag p.1 p.2) encTagPair encBits :=
  ComputableInPolyTime.of_eq (f := encTagPair) (encOut := encBits) fun _ => rfl

/-- Lift a `WordSignatureScheme` at security parameter `n` via `tag` to a typed scheme signing
`(commitment, refund)` pairs. -/
def pairScheme (S : WordSignatureScheme) (tag : List Bool → ℕ → List Bool) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (List Bool × ℕ) (List Bool) where
  keyGen := S.keyGen n
  sign sk p := S.sign sk (tag p.1 p.2)
  verify pk p sig := S.verify pk (tag p.1 p.2) sig

/-- A word-level extracted VOLE-ACT adversary querying encoded `Request`s for encoded `Option Sig`
replies and outputting a context `ctx : List Bool`. -/
abbrev WordExtractedAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool)

/-- Interpret a word-level conservation adversary as a typed `ExtractedAdversary` at `(n, ck)`
by processing every word query as the `Request` returned by the total decoder `wordRequestDecoder`,
rather than rejecting malformed query words (`PartialDecoder`), matching the oracle view simulated
inside `noteForgerHandlerWord`. -/
def WordExtractedAdversary.toTyped (A : WordExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        encSilentOption encBits <$> ProbOracleComp.query (wordRequestDecoder.decode req.2))
      (A n (encWordPair (spk, ck)))

/-- Extracting `Request.outputPayload` from a bit-string `Request` is computable in plain
polynomial time. -/
theorem computableInPolyTime_requestOutputPayload :
    ComputableInPolyTime
      (Request.outputPayload :
        Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
          Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
      encWordRequest encNotePayload := by
  have heq : ComputableInPolyTime requestEquiv encWordRequest encRequestSum :=
    ComputableInPolyTime.of_eq (f := requestEquiv) (encOut := encRequestSum) fun _ => rfl
  have his : ComputableInPolyTime
      (fun r : IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨⟨r.nullifier, r.ctx, r.amount, 0⟩, r.opening⟩ :
          Payload (Credit.Note (List Bool) (List Bool)) (List Bool)))
      encIssueRequest encNotePayload := by fun_prop
  have hsp : ComputableInPolyTime
      (fun s : SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨⟨s.newNullifier, s.ctx, s.newCredit, s.refund⟩, s.newOpening⟩ :
          Payload (Credit.Note (List Bool) (List Bool)) (List Bool)))
      encSpendRequest encNotePayload := by
    fun_prop
  exact ((ComputableInPolyTime.sumElim his hsp).comp heq).of_enc_eq fun r => by cases r <;> rfl

/-- Dependent case elimination on a computed `Request` runs in plain polynomial time whenever both
the `.issue` and `.spend` branches do. -/
theorem computableInPolyTime_requestElim {γ δ : Type}
    {encG : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {req : γ → Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {f : γ → δ}
    (onIssue : γ → IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) → δ)
    (onSpend : γ → SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → δ)
    (hreq : ComputableInPolyTime req encG encWordRequest)
    (hi : ComputableInPolyTime
      (fun p : γ × IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        onIssue p.1 p.2)
      (encProd encG encIssueRequest) encD)
    (hs : ComputableInPolyTime
      (fun p : γ × SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        onSpend p.1 p.2)
      (encProd encG encSpendRequest) encD)
    (hf : ∀ g, f g = (requestEquiv (req g)).elim (onIssue g) (onSpend g)) :
    ComputableInPolyTime f encG encD := by
  have heq : ComputableInPolyTime (fun g => requestEquiv (req g)) encG encRequestSum :=
    (ComputableInPolyTime.of_eq (f := requestEquiv) (encOut := encRequestSum) fun _ => rfl).comp
      hreq
  exact (ComputableInPolyTime.sumElimWithInput heq hi hs).of_enc_eq fun g =>
    congrArg encD (hf g)

private theorem computableInPolyTime_acceptLocal
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits)
    (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) ×
          Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        acceptLocal (com p.1.1.1 p.1.1.2) Prod.mk (pairScheme S tag p.1.1.1) p.1.2 p.2)
      (encProd (encProd encParamInput encBits) encWordRequest) encBool := by
  have hcom' := computableInPolyTime_com_uncurry hcom
  have hverify : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => S.verify p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := S.verify_polyTime
  exact computableInPolyTime_requestElim
    (fun q i => decide (com q.1.1.1 q.1.1.2 i.nullifier i.ctx i.amount i.opening = i.commitment))
    (fun q s =>
      S.verify q.1.2 (tag (com q.1.1.1 q.1.1.2 s.nullifier s.ctx s.oldCredit s.oldOpening)
          s.oldRefund) s.signature &&
        decide (com q.1.1.1 q.1.1.2 s.newNullifier s.ctx s.newCredit s.newOpening =
          s.changeCommitment) &&
        decide (s.oldCredit + s.oldRefund = s.newCredit + s.debit))
    (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.decide_eq' (by realize_ppt) (by fun_prop))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (by realize_ppt)
        (ComputableInPolyTime.decide_eq' (by realize_ppt) (by fun_prop)))
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop))))
    fun p => by
      cases p.2 <;>
        simp [acceptLocal, Credit.target, SpendRequest.inputNote, pairScheme, requestEquiv]

/-- `Conservation.hasSpentNullifier` on bit-string logs and `(ctx, nf)` pairs runs in plain
polynomial time. -/
theorem computableInPolyTime_hasSpentNullifier :
    ComputableInPolyTime
      (fun p : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          (List Bool × List Bool) =>
        hasSpentNullifier p.1 p.2.1 p.2.2)
      (encProd encRequestLog encWordPair) encBool := by
  let ETy := List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
    (List Bool × List Bool)
  let testNull : ETy → Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool :=
    fun q r => match r with
      | .issue _ => false
      | .spend s => decide (s.ctx = q.2.1 ∧ s.nullifier = q.2.2)
  have htest : ComputableInPolyTime (fun q : ETy × _ => testNull q.1 q.2)
      (encProd (encProd encRequestLog encWordPair) encWordRequest) encBool :=
    computableInPolyTime_requestElim
      (fun _ _ => false)
      (fun q s => decide (s.ctx = q.1.2.1 ∧ s.nullifier = q.1.2.2))
      (ComputableInPolyTime.snd (encProd encRequestLog encWordPair) encWordRequest)
      (ComputableInPolyTime.const false) (by realize_ppt)
      fun q => by cases q.2 <;> rfl
  exact (ComputableInPolyTime.anyWithInput (encA := encWordRequest)
    (ComputableInPolyTime.fst _ _) htest).of_enc_eq
    fun ⟨reqs, _⟩ => congrArg (fun f => encBool (reqs.any f)) (funext fun r => by cases r <;> rfl)

/-- `Conservation.acceptRequest` over bit-string parameters, request log, and decoded request
is computable in plain polynomial time. -/
theorem computableInPolyTime_acceptRequest
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits)
    (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        acceptRequest (com p.1.1.1 p.1.1.2) Prod.mk (pairScheme S tag p.1.1.1) p.1.2 p.2.1 p.2.2)
      (encProd (encProd encParamInput encBits) (encProd encRequestLog encWordRequest)) encBool := by
  have _ := computableInPolyTime_acceptLocal com hcom tag htag S
  have _ := computableInPolyTime_hasSpentNullifier
  have hsymm : ComputableInPolyTime requestEquiv.symm encRequestSum encWordRequest :=
    ComputableInPolyTime.of_eq (f := requestEquiv.symm) (encOut := encWordRequest)
      fun s => by cases s <;> rfl
  have _ : ComputableInPolyTime
      (Request.issue (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
        (Commitment := List Bool) (Sig := List Bool))
      encIssueRequest encWordRequest :=
    hsymm.comp (ComputableInPolyTime.sumInl encIssueRequest encSpendRequest)
  have _ : ComputableInPolyTime
      (Request.spend (Nullifier := List Bool) (Context := List Bool) (Opening := List Bool)
        (Commitment := List Bool) (Sig := List Bool))
      encSpendRequest encWordRequest :=
    hsymm.comp (ComputableInPolyTime.sumInr encIssueRequest encSpendRequest)
  exact computableInPolyTime_requestElim
    (fun q i => acceptLocal (com q.1.1.1 q.1.1.2) Prod.mk (pairScheme S tag q.1.1.1) q.1.2
      (.issue i))
    (fun q s => acceptLocal (com q.1.1.1 q.1.1.2) Prod.mk (pairScheme S tag q.1.1.1) q.1.2
      (.spend s) && !hasSpentNullifier q.2.1 s.ctx s.nullifier)
    ((ComputableInPolyTime.snd _ _).snd') (by realize_ppt) (by realize_ppt)
    fun p => by cases p.2.2 <;> rfl

private theorem findNoteForgery_eq_find
    (reqs : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
    (certified : List (Credit.Note (List Bool) (List Bool))) :
    ((spends reqs).findSome? fun s =>
        if s.inputNote ∈ certified then none
        else some (⟨s.inputPayload, s.signature⟩ :
          Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool))) =
      ((reqs.find? fun
          | .issue _ => false
          | .spend s => !decide (s.inputNote ∈ certified)).elim none fun
          | .issue _ => none
          | .spend s => some (⟨s.inputPayload, s.signature⟩ :
              Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool))) := by
  induction reqs with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | issue ir =>
      simpa [spends] using ih
    | spend sr =>
      by_cases h : sr.inputNote ∈ certified
      · simpa [spends, h] using ih
      · simp [spends, h]

/-- `Conservation.findNoteForgery` on bit-string accepted request logs runs in plain
polynomial time. -/
theorem computableInPolyTime_findNoteForgery :
    ComputableInPolyTime
      (findNoteForgery :
        List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
          Option (Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)))
      encRequestLog (encSilentOption encNoteToken) := by
  have _ := computableInPolyTime_requestOutputPayload
  have hcert : ComputableInPolyTime
      (fun reqs : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) =>
        reqs.map fun r => r.outputPayload.message)
      encRequestLog (encList encCreditNote) :=
    ComputableInPolyTime.mapWith
      (encP := encBool) (encA := encWordRequest) (encB := encCreditNote)
      (f := fun p : Bool × Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        p.2.outputPayload.message)
      (by realize_ppt) (ComputableInPolyTime.const true) ComputableInPolyTime.id'
  let testForged :
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool :=
    fun reqs r => match r with
      | .issue _ => false
      | .spend s => !decide (s.inputNote ∈ reqs.map fun x => x.outputPayload.message)
  have htest : ComputableInPolyTime (fun p : _ × _ => testForged p.1 p.2)
      (encProd encRequestLog encWordRequest) encBool :=
    computableInPolyTime_requestElim
      (fun _ _ => false)
      (fun p s => !decide (s.inputNote ∈ p.1.map fun r => r.outputPayload.message))
      (ComputableInPolyTime.snd encRequestLog encWordRequest) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem
        (hcert.comp (ComputableInPolyTime.fst _ _).fst')
        (by dsimp only [SpendRequest.inputNote]; fun_prop)))
      fun p => by cases p.2 <;> rfl
  let bodyForged :
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      Option (Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)) :=
    fun _ r => match r with
      | .issue _ => none
      | .spend s => some (⟨s.inputPayload, s.signature⟩ :
          Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool))
  have hbody : ComputableInPolyTime (fun q : _ × _ => bodyForged q.1 q.2)
      (encProd encRequestLog encWordRequest) (encSilentOption encNoteToken) :=
    computableInPolyTime_requestElim
      (fun _ _ =>
        (none : Option (Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool))))
      (fun _ s => some (⟨s.inputPayload, s.signature⟩ :
        Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)))
      (ComputableInPolyTime.snd encRequestLog encWordRequest) (ComputableInPolyTime.const none)
      (by realize_ppt [SpendRequest.inputPayload, SpendRequest.inputNote])
      fun q => by cases q.2 <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput (body := bodyForged)
    (ComputableInPolyTime.findWithInput (encA := encWordRequest) ComputableInPolyTime.id' htest)
    (ComputableInPolyTime.const none) hbody).of_enc_eq fun reqs =>
      congrArg (encSilentOption encNoteToken) (findNoteForgery_eq_find reqs _)

/-- Parameterized stateful handler for word-level note-forgery reductions: decodes each
`Request`, checks `accept`, queries the external note signing oracle with `sigBound`-truncation on
computed target length, and records accepted requests. -/
def noteForgerHandlerWordOf (sigBound : ℕ → ℕ → ℕ)
    (accept : ℕ → List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool)
    (target : ℕ → List Bool → Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
      List Bool)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (accepted : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :
    FunctionOracleComp Unit
      (List Bool ×
        List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  let decReq := wordRequestDecoder.decode req.2
  if accept n keys accepted decReq then do
    let out := decReq.outputPayload
    let tgt := target n keys out
    let sig ← List.take (sigBound n tgt.length) <$> ProbOracleComp.query ((), encNotePayload out)
    return (encSilentOption encBits (some sig), accepted ++ [decReq])
  else
    return (encSilentOption encBits none, accepted)

/-- `noteForgerHandlerWordOf` is uniform strict oracle PPT whenever `sigBound`, `accept`, and
`target` are computable in polynomial time. -/
theorem isOraclePPTOn_noteForgerHandlerWordOf {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {accept : ℕ → List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool}
    (haccept : ComputableInPolyTime
      (fun p : (ℕ × List Bool) ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        accept p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encParamInput (encProd encRequestLog encWordRequest)) encBool)
    {target : ℕ → List Bool → Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
      List Bool}
    (htarget : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Payload (Credit.Note (List Bool) (List Bool)) (List Bool) =>
        target p.1.1 p.1.2 p.2)
      (encProd encParamInput encNotePayload) encBits) :
    IsOraclePPTOn encRequestCall encRequestReply
      (fun ⟨caller, req, accepted⟩ =>
        noteForgerHandlerWordOf sigBound accept target caller.1 caller.2 req accepted) := by
  have _ := computableInPolyTime_requestOutputPayload
  realize_ppt [noteForgerHandlerWordOf]

/-- Every transition of `noteForgerHandlerWordOf` increases `encRequestLog` by at most one decoded
request plus framing overhead. -/
theorem mem_support_noteForgerHandlerWordOf_length_le {sigBound : ℕ → ℕ → ℕ}
    {accept : ℕ → List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool}
    {target : ℕ → List Bool → Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
      List Bool}
    (caller : ℕ × List Bool) (req : Unit × List Bool)
    (accepted : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
    (res : List Bool ×
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
    (hres : res ∈
      (noteForgerHandlerWordOf sigBound accept target caller.1 caller.2 req accepted).support) :
    (encRequestLog res.2).length ≤
      (encRequestLog accepted).length +
        2 * (encWordRequest (wordRequestDecoder.decode req.2)).length + 2 := by
  supp_cases hres [noteForgerHandlerWordOf, OracleComp.support] <;>
    simp only [encRequestLog, length_encList_append_singleton] <;> omega

/-- Generic execution phase for word-level note-forgery reductions, running `A n keys` under
`handler n keys`. -/
def noteForgerRunOf
    (handler : ℕ → List Bool → Unit × List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      FunctionOracleComp Unit
        (List Bool ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))))
    (A : WordExtractedAdversary) (n : ℕ) (keys : List Bool) :
    FunctionOracleComp Unit
      (List Bool ×
        List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (handler n keys))
    (A n keys)).run []

/-- Generic word-level note-forgery reduction extracting the first uncertified spend note after
`noteForgerRunOf handler A`. -/
def noteForgerWordOf
    (handler : ℕ → List Bool → Unit × List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      FunctionOracleComp Unit
        (List Bool ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))))
    (A : WordExtractedAdversary) :
    WordExtractedForgerOf (Credit.Note (List Bool) (List Bool)) :=
  fun n keys =>
    (fun st : List Bool ×
        List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) =>
      (findNoteForgery st.2).getD ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩) <$>
      noteForgerRunOf handler A n keys

private theorem isOraclePPTOn_noteForgerRunOf
    {handler : ℕ → List Bool → Unit × List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      FunctionOracleComp Unit
        (List Bool ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))}
    (hhandler : IsOraclePPTOn encRequestCall encRequestReply
      (fun ⟨caller, req, accepted⟩ => handler caller.1 caller.2 req accepted))
    (hstep : ∀ (caller : ℕ × List Bool) (req : Unit × List Bool) accepted res,
      res ∈ (handler caller.1 caller.2 req accepted).support →
        (encRequestLog res.2).length ≤
          (encRequestLog accepted).length +
            2 * (encWordRequest (wordRequestDecoder.decode req.2)).length + 2)
    {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput (encProd encBits encRequestLog)
      (fun p => noteForgerRunOf handler A p.1 p.2) := by
  obtain ⟨dc, dd, hdecBound⟩ := wordRequestDecoder.computableInPolyTime.polyBounded_length.exists_le
  dsimp only [noteForgerRunOf]
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encParamInput) (stateEncoding := encRequestLog)
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller => handler caller.1 caller.2)
    (prepare := fun p : ℕ × List Bool => (p.1, p.2))
    (initial := fun _ => [])
    (growth := fun c w =>
      2 * (dc * ((encProd encParamInput encBits (c, w)).length + 1) ^ dd) + 2)
    (by fun_prop) hhandler (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    fun caller req accepted _ res hres => ⟨trivial, by
      have hBw : req.2.length ≤ (encProd encParamInput encBits (caller, req.2)).length := by
        enc_len
      have hd' : (encWordRequest (wordRequestDecoder.decode req.2)).length ≤
          dc * ((encProd encParamInput encBits (caller, req.2)).length + 1) ^ dd :=
        (by simpa only [encBits_apply] using hdecBound req.2 :
            (encWordRequest (wordRequestDecoder.decode req.2)).length ≤
              dc * (req.2.length + 1) ^ dd).trans
          (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (Nat.add_le_add_right hBw 1) dd))
      have hs := hstep caller req accepted res hres
      omega⟩

/-- `noteForgerWordOf handler` is uniform strict oracle PPT whenever `handler` is uniform strict
oracle PPT with linear request-log growth per call. -/
theorem isOraclePPTOn_noteForgerWordOf
    {handler : ℕ → List Bool → Unit × List Bool →
      List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      FunctionOracleComp Unit
        (List Bool ×
          List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))}
    (hhandler : IsOraclePPTOn encRequestCall encRequestReply
      (fun ⟨caller, req, accepted⟩ => handler caller.1 caller.2 req accepted))
    (hstep : ∀ (caller : ℕ × List Bool) (req : Unit × List Bool) accepted res,
      res ∈ (handler caller.1 caller.2 req accepted).support →
        (encRequestLog res.2).length ≤
          (encRequestLog accepted).length +
            2 * (encWordRequest (wordRequestDecoder.decode req.2)).length + 2)
    {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput encNoteToken
      (fun p => noteForgerWordOf handler A p.1 p.2) := by
  have _ := isOraclePPTOn_noteForgerRunOf hhandler hstep hA
  have _ := computableInPolyTime_findNoteForgery
  realize_ppt [noteForgerWordOf]

/-- Stateful handler used by `noteForgerWord`: decodes each `Request`, checks `acceptRequest`
against `pairScheme S tag`, queries the external note signing oracle with `sigBound`-truncation on
accepted requests, and records accepted requests. -/
def noteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (n : ℕ) (keys : List Bool)
    (req : Unit × List Bool)
    (accepted : List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :
    FunctionOracleComp Unit
      (List Bool ×
        List (Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  noteForgerHandlerWordOf sigBound
    (fun n keys accepted decReq =>
      let (spk, ck) := wordPairDecoder.decode keys
      acceptRequest (com n ck) Prod.mk (pairScheme S tag n) spk accepted decReq)
    (fun n keys out =>
      let (_, ck) := wordPairDecoder.decode keys
      tag (com n ck out.message.nullifier out.message.context out.message.credit out.opening)
        out.message.refund)
    n keys req accepted

private theorem isOraclePPTOn_noteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    (tag : List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits)
    (S : WordSignatureScheme) :
    IsOraclePPTOn encRequestCall encRequestReply
      (fun ⟨caller, req, accepted⟩ =>
        noteForgerHandlerWord sigBound com tag S caller.1 caller.2 req accepted) := by
  have _ := computableInPolyTime_acceptRequest com hcom tag htag S
  have hcom' := computableInPolyTime_com_uncurry hcom
  exact isOraclePPTOn_noteForgerHandlerWordOf hsigBound (by realize_ppt) (by realize_ppt)

/-- Word-level semantic note-forgery reduction wrapping `Conservation.noteForger`: decodes
`(spk, ck)` via `wordPairDecoder`, lifts `A n keys` via `wordRequestDecoder`, runs
`Conservation.noteForger (com n ck) Prod.mk (pairScheme S tag n)` at `spk`, and forwards each
note-payload query with `sigBound` reply truncation. -/
def noteForgerWord (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (A : WordExtractedAdversary) :
    WordExtractedForgerOf (Credit.Note (List Bool) (List Bool)) :=
  fun n keys =>
    let (spk, ck) := wordPairDecoder.decode keys
    let Atyped : ExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) :=
      fun _ => ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          encSilentOption encBits <$> ProbOracleComp.query (wordRequestDecoder.decode req.2))
        (A n keys)
    ProbOracleComp.simulate
      (fun out : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) =>
        let tgt := tag (com n ck out.message.nullifier out.message.context out.message.credit
          out.opening) out.message.refund
        List.take (sigBound n tgt.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encNotePayload out))
      (noteForger (com n ck) Prod.mk (pairScheme S tag n) Atyped spk)

/-- `noteForgerWord` is uniform strict oracle PPT whenever `sigBound`, `com`, `tag`, and `A` are
efficient. -/
theorem isOraclePPTOn_noteForgerWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits)
    (S : WordSignatureScheme)
    {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput encNoteToken
      (fun p => noteForgerWord sigBound com tag S A p.1 p.2) := by
  refine (isOraclePPTOn_noteForgerWordOf (isOraclePPTOn_noteForgerHandlerWord sigBound hsigBound
    com hcom tag htag S) (fun caller req accepted res hres =>
      mem_support_noteForgerHandlerWordOf_length_le caller req accepted res hres) hA).congr
    fun ⟨n, keys⟩ State oracle s => ?_
  simp only [noteForgerWordOf, noteForgerRunOf, noteForgerWord, noteForger, runWith_norm, pmf_norm]
  congr 2
  funext req ⟨accepted, st⟩
  dsimp only [StateT.run, noteForgerHandlerWord, noteForgerHandlerWordOf, noteForgerHandler]
  split_ifs <;> simp only [runWith_norm, pmf_norm, Function.comp_def, PMF.map]

private theorem eval_noteForgerWord_runState_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (A : WordExtractedAdversary) (n : ℕ) (ck pk sk : List Bool)
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    {State : Type}
    (step : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → List Bool → State → State)
    (log₀ : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun req acc =>
          let payload := notePayloadDecoder.decode req.2
          let msg := tag (com n ck payload.message.nullifier payload.message.context
            payload.message.credit payload.opening) payload.message.refund
          (fun sig => (sig, step payload sig acc)) <$> S.sign sk msg))
      (noteForgerWord sigBound com tag S A n (encWordPair (pk, ck)))).run log₀) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun msg acc =>
            (fun sig => (sig, step msg sig acc)) <$>
              (pairScheme S tag n).sign sk (Credit.target (com n ck) Prod.mk msg.message
                msg.opening)))
        (noteForger (com n ck) Prod.mk (pairScheme S tag n) (A.toTyped n ck) pk)).run log₀) := by
  simp only [noteForgerWord, wordPairDecoder.decode_enc, runWith_norm, pmf_norm]
  congr 1
  funext payload acc
  simp only [notePayloadDecoder, payloadDecoderOf, Decoder.decode_enc, pairScheme, Credit.target,
    runWith_norm, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  dsimp only [Function.comp_def]
  rw [List.take_of_length_le (hbound _ sig hsig)]

/-- Under `runExtractedWord`, `noteForgerWord` agrees in `PMF` law with `Conservation.noteForger`
on `pairScheme S tag n` and `WordExtractedAdversary.toTyped`, provided `sigBound` bounds supported
signature lengths of `S` at parameter `n`. -/
theorem eval_runExtracted_noteForgerWord_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (A : WordExtractedAdversary) (ck : List Bool) :
    ProbComp.eval (runExtractedWord S
      (fun m c note opening =>
        tag (com m c note.nullifier note.context note.credit opening) note.refund)
      creditNoteDecoder (noteForgerWord sigBound com tag S A) n ck) =
      ProbComp.eval (runExtracted (pairScheme S tag n) (Credit.target (com n ck) Prod.mk)
        (noteForger (com n ck) Prod.mk (pairScheme S tag n) (A.toTyped n ck))) := by
  simp only [runExtractedWord, runExtracted, pairScheme, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  congr 1
  exact eval_noteForgerWord_runState_eq S sigBound com tag A n ck pk sk
    (hbound pk sk hkeys) (fun msg sig acc => acc ++ [(msg, sig)]) []

/-! ### Extracted VOLE-ACT conservation: `commitmentBindingReductionWord` and headline -/

/-- Binary encoding of `(nullifier, context, credit)` message triples committed by `wordNoteCom`. -/
abbrev encWordComMessage : (List Bool × List Bool × ℕ) ↪ List Bool :=
  encProd encBits (encProd encBits encNat)

/-- Encoding of a commitment binding collision over `(nullifier, context, credit)` triples. -/
enc_structure encWordBindingCollision :
    Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool) where
  commitment : encBits, msg₀ : encWordComMessage, opening₀ : encBits,
  msg₁ : encWordComMessage, opening₁ : encBits

attribute [fun_prop] encWordBindingCollision_commitment_polyTime
  encWordBindingCollision_msg₀_polyTime encWordBindingCollision_opening₀_polyTime
  encWordBindingCollision_msg₁_polyTime encWordBindingCollision_opening₁_polyTime
  encWordBindingCollision_mk_polyTime

/-- Two-stage target mapping a semantic `Credit.Note` and opening via `com` and `tag`. -/
def noteTarget (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (m : ℕ) (c : List Bool)
    (note : Credit.Note (List Bool) (List Bool)) (opening : List Bool) : List Bool :=
  tag (com m c note.nullifier note.context note.credit opening) note.refund

private theorem computableInPolyTime_noteTarget
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
        noteTarget com tag p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encCreditNote) encBits := by
  have hcom' := computableInPolyTime_com_uncurry hcom
  realize_ppt [noteTarget]

private theorem computableInPolyTime_noteBindingCollisionOrTrivial
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits) :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) ×
          Option (BindingWitness (Credit.Note (List Bool) (List Bool)) (List Bool)) =>
        Conservation.noteBindingCollisionOrTrivial (com q.1.1 q.1.2) q.2)
      (encProd encParamInput (encSilentOption (encBindingWitnessOf encCreditNote)))
      encWordBindingCollision := by
  have hcom' := computableInPolyTime_com_uncurry hcom
  realize_ppt [Conservation.noteBindingCollisionOrTrivial, Conservation.noteBindingCollision]

private theorem findBindingWitness_noteTarget_eq
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (htag : Function.Injective (fun p : List Bool × ℕ => tag p.1 p.2))
    (n : ℕ) (ck : List Bool)
    (payload : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :
    findBindingWitness (noteTarget com tag n ck) payload log =
      findBindingWitness (Credit.target (com n ck) Prod.mk) payload log := by
  simp only [findBindingWitness]
  congr 2
  funext entry
  exact decide_eq_decide.mpr (htag.eq_iff (a := (_, _)) (b := (_, _)))

/-- Word-level commitment-binding reduction wrapping `Conservation.commitmentBindingReduction`:
invokes `Conservation.commitmentBindingReduction (com n ck)` on `A.toTyped n ck` against
`pairScheme S tag n` with `sigBound`-truncated signing replies. -/
def commitmentBindingReductionWord (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (A : WordExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp
      (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool)) :=
  Conservation.commitmentBindingReduction (com n ck)
    { keyGen := S.keyGen n
      sign := fun sk p =>
        let msg := tag p.1 p.2
        List.take (sigBound n msg.length) <$> S.sign sk msg
      verify := fun pk p sig => S.verify pk (tag p.1 p.2) sig }
    (A.toTyped n ck) ()

/-- `commitmentBindingReductionWord` is uniform strict PPT in `(n, ck)` whenever `sigBound`,
`com`, `tag`, and `A` are efficient. -/
@[program_certificate]
theorem isPPTOn_commitmentBindingReductionWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2) encTagPair encBits)
    (S : WordSignatureScheme)
    {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn encParamInput encWordBindingCollision
      (fun p => commitmentBindingReductionWord sigBound com tag S A p.1 p.2) := by
  have _ := isPPTOn_runExtractedWord S (computableInPolyTime_noteTarget hcom htag)
    creditNoteDecoder (isOraclePPTOn_noteForgerWord hsigBound hcom htag S hA).isOraclePPT
  have _ := computableInPolyTime_findBindingWitness
    (computableInPolyTime_noteTarget hcom computableInPolyTime_wordTag)
  have _ := computableInPolyTime_noteBindingCollisionOrTrivial hcom
  let wordProg (p : ℕ × List Bool) :
      ProbComp
        (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool)) :=
    (fun run => Conservation.noteBindingCollisionOrTrivial (com p.1 p.2)
        (findBindingWitness (noteTarget com wordTag p.1 p.2) run.output.payload run.log)) <$>
      runExtractedWord S (noteTarget com tag) creditNoteDecoder
        (noteForgerWord sigBound com tag S A) p.1 p.2
  have hword : IsPPTOn encParamInput encWordBindingCollision wordProg := by
    realize_ppt [wordProg]
  refine hword.congr fun ⟨n, ck⟩ => ?_
  simp only [wordProg, commitmentBindingReductionWord, Conservation.commitmentBindingReduction_eq,
    bindingReduction, runExtractedWord, runExtracted, noteForgerWord, wordPairDecoder.decode_enc,
    findBindingWitness_noteTarget_eq com wordTag wordTag_injective n ck,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    ProbOracleComp.runLog, ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  let truncLog :
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool) →
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool) :=
    List.map fun e =>
      (e.1, List.take (sigBound n (noteTarget com tag n ck e.1.message e.1.opening).length) e.2)
  have hfind : ∀ pay log,
      findBindingWitness (Credit.target (com n ck) Prod.mk) pay (truncLog log) =
        findBindingWitness (Credit.target (com n ck) Prod.mk) pay log := fun pay log => by
    simp only [findBindingWitness, truncLog, List.find?_map, Option.map_map]
    rfl
  have hsim := ProbOracleComp.runWith_map_state
    (fun payload acc =>
      (S.sign sk (noteTarget com tag n ck payload.message payload.opening)).eval.map fun sig =>
        (List.take (sigBound n (noteTarget com tag n ck payload.message
          payload.opening).length) sig, acc ++ [(payload, sig)]))
    (fun payload acc =>
      (S.sign sk (noteTarget com tag n ck payload.message payload.opening)).eval.map fun sig =>
        let t := List.take (sigBound n (noteTarget com tag n ck payload.message
          payload.opening).length) sig
        (t, acc ++ [(payload, t)]))
    truncLog
    (fun payload acc => by
      simp only [truncLog, pmf_norm, PMF.map, Function.comp_def, List.map_append, List.map_cons,
        List.map_nil])
    (noteForger (com n ck) Prod.mk (pairScheme S tag n) (A.toTyped n ck) pk) []
  simp only [payloadDecoderOf, Decoder.decode_enc]
  have hmap := congrArg (PMF.map fun x => Conservation.noteBindingCollisionOrTrivial (com n ck)
    (findBindingWitness (Credit.target (com n ck) Prod.mk) x.1.payload x.2)) hsim
  rw [PMF.map_comp] at hmap
  simp only [Function.comp_def, hfind] at hmap
  simp only [noteTarget, Credit.target, truncLog, List.map_nil, PMF.map,
    Function.comp_def] at hmap ⊢
  exact hmap

/-- `commitmentBindingReductionWord` has the exact `PMF` law of
`Conservation.commitmentBindingReduction` at `(com n ck)` and `pairScheme S tag n`, provided
`sigBound` bounds signature lengths of `S` at parameter `n`. -/
theorem eval_commitmentBindingReductionWord_eq {K : Type} (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (A : WordExtractedAdversary) (ck : List Bool) (k : K) :
    ProbComp.eval (commitmentBindingReductionWord sigBound com tag S A n ck) =
      ProbComp.eval (Conservation.commitmentBindingReduction (com n ck)
        (pairScheme S tag n) (A.toTyped n ck) k) := by
  simp only [commitmentBindingReductionWord, Conservation.commitmentBindingReduction_eq,
    bindingReduction, runExtracted, pairScheme, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  refine congrArg (PMF.map _) (congrArg (PMF.map _)
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_))
  refine congrArg (PMF.map _) ?_
  congr 1
  funext payload acc
  simp only [pmf_norm, PMF.map, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  rw [List.take_of_length_le (hbound pk sk hkeys _ sig hsig)]

private theorem eval_targetForger_noteForgerWord_runState_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (A : WordExtractedAdversary) (n : ℕ) (ck pk sk : List Bool)
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length) :
    ProbComp.eval ((targetForger (Credit.target (com n ck) Prod.mk)
        (WordExtractedForgerOf.toTyped creditNoteDecoder
          ((noteForgerWord sigBound com tag S A).atKey ck) n) pk).runState
      (fun msg acc =>
        (fun sig => (sig, acc ++ [(msg, sig)])) <$> S.sign sk (tag msg.1 msg.2)) |>.run []) =
      ProbComp.eval ((targetForger (Credit.target (com n ck) Prod.mk)
        (noteForger (com n ck) Prod.mk (pairScheme S tag n) (A.toTyped n ck)) pk).runState
        (fun msg acc =>
          (fun sig => (sig, acc ++ [(msg, sig)])) <$> S.sign sk (tag msg.1 msg.2))
        |>.run []) := by
  have h := eval_noteForgerWord_runState_eq S sigBound com tag A n ck pk sk hbound
    (fun msg sig acc => acc ++ [(Credit.target (com n ck) Prod.mk msg.message msg.opening, sig)]) []
  simpa only [targetForger, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    ProbOracleComp.eval_runState, pairScheme, Credit.target, runWith_norm] using
    congrArg (PMF.map (Prod.map (fun token : Token (Credit.Note (List Bool) (List Bool))
      (List Bool) (List Bool) =>
      (Credit.target (com n ck) Prod.mk token.payload.message token.payload.opening,
        token.signature)) id)) h

/-- At every security parameter `n` and public parameter `ck`, wrapping `noteForgerWord` inside
`targetForgerWordOf creditNoteDecoder sigBound (noteTarget com tag)` matches `S.eufCmaExperiment`
of `Basic.targetForger` on `Conservation.noteForger`, provided `sigBound` bounds signature lengths
of `S` at parameter `n` and `tag` is injective. -/
theorem eval_eufCmaGame_noteForgerWord_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (htag : Function.Injective (fun p : List Bool × ℕ => tag p.1 p.2))
    (A : WordExtractedAdversary) (ck : List Bool) :
    ProbComp.eval (S.eufCmaGame
      (fun m spk => targetForgerWordOf creditNoteDecoder sigBound (noteTarget com tag)
        (noteForgerWord sigBound com tag S A) m (spk, ck)) n) =
      ProbComp.eval ((pairScheme S tag n).eufCmaExperiment
        (targetForger (Credit.target (com n ck) Prod.mk)
          (noteForger (com n ck) Prod.mk (pairScheme S tag n) (A.toTyped n ck)))) := by
  simp only [WordSignatureScheme.eufCmaGame, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [targetForgerWordOf]
  rw [funext fun l => funext (Signer.ofSign_apply (pairScheme S tag n).sign sk l),
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog]
  have hrun' := (eval_signingOracle_take_targetForger_eq S sk
    (Credit.target (com n ck) Prod.mk) (fun p : List Bool × ℕ => tag p.1 p.2)
    (sigBound n) (hbound pk sk hkeys)
    (WordExtractedForgerOf.toTyped creditNoteDecoder
      ((noteForgerWord sigBound com tag S A).atKey ck) n) pk).trans
    (congrArg (PMF.map _) (eval_targetForger_noteForgerWord_runState_eq S sigBound com tag A n ck
      pk sk (hbound pk sk hkeys)))
  have hnt : noteTarget com tag n ck =
      fun m o => tag (Credit.target (com n ck) Prod.mk m o).1
        (Credit.target (com n ck) Prod.mk m o).2 := rfl
  rw [hnt, hrun']
  simp only [PMF.bind_map, Function.comp_def, freshMessage, List.contains_reverse, pairScheme]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨t, sig⟩, acc⟩ _ => ?_
  have hcontains : tag t.1 t.2 ∈ (acc.map Prod.fst).map (fun p => tag p.1 p.2) ↔
      t ∈ acc.map Prod.fst :=
    List.mem_map_of_injective htag
  simp only [List.map_map, Function.comp_def] at hcontains
  simp [decide_eq_decide.mpr hcontains, Bool.and_comm]

/-- Keyed hash-based note commitment applying `H ck` to the framed `ComInput` word
`encComInput ⟨nullifier, ctx, credit, opening⟩`. -/
def wordNoteCom (H : List Bool → List Bool → List Bool)
    (_ : ℕ) (ck nullifier ctx : List Bool) (credit : ℕ) (opening : List Bool) : List Bool :=
  H ck (encComInput ⟨nullifier, ctx, credit, opening⟩)

/-- `wordNoteCom H` is computable in plain polynomial time whenever `H` is. -/
theorem computableInPolyTime_wordNoteCom
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ComInput =>
        wordNoteCom H p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits := by
  realize_ppt [wordNoteCom]

/-- Key-sampling EUF-CMA wrapper around `noteForgerWord` using `wordNoteCom H` and `wordTag`. -/
noncomputable def sampledConservationForger (sigBound : ℕ → ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (S : WordSignatureScheme) (A : WordExtractedAdversary) : Forger :=
  fun n pk => do
    let ck ← ProbOracleComp.sample (BitString.sampleList n)
    targetForgerWordOf creditNoteDecoder sigBound (noteTarget (wordNoteCom H) wordTag)
      (noteForgerWord sigBound (wordNoteCom H) wordTag S A) n (pk, ck)

/-- `sampledConservationForger` is uniform strict oracle PPT whenever `sigBound`, `H`, and `A` are
efficient. -/
theorem isOraclePPT_sampledConservationForger {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (S : WordSignatureScheme) {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT (encProd encBits encBits) (sampledConservationForger sigBound H S A) := by
  have hcom := computableInPolyTime_wordNoteCom hH
  have hnf :=
    (isOraclePPTOn_noteForgerWord hsigBound hcom computableInPolyTime_wordTag S hA).isOraclePPT
  exact isOraclePPT_sampleList_bind
    (isOraclePPTOn_targetForgerWordOf creditNoteDecoder hsigBound
      (computableInPolyTime_noteTarget hcom computableInPolyTime_wordTag) hnf)

private theorem eval_eufCmaGame_sampledConservationForger_eq (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (H : List Bool → List Bool → List Bool)
    (A : WordExtractedAdversary) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame (sampledConservationForger sigBound H S A) n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval (S.eufCmaGame
          (fun m spk => targetForgerWordOf creditNoteDecoder sigBound
            (noteTarget (wordNoteCom H) wordTag)
            (noteForgerWord sigBound (wordNoteCom H) wordTag S A) m (spk, ck)) n) :=
  eval_eufCmaGame_sampleList_bind_eq S _ n

/-- Maps a commitment binding collision `(m₀, r₀, m₁, r₁)` to the framed `ComInput` word pair
`(encComInput ..., encComInput ...)` for `wordNoteCom`. -/
def noteCollisionToPair
    (col : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool)) :
    List Bool × List Bool :=
  let (nf₀, ctx₀, cr₀) := col.msg₀
  let (nf₁, ctx₁, cr₁) := col.msg₁
  (encComInput ⟨nf₀, ctx₀, cr₀, col.opening₀⟩,
    encComInput ⟨nf₁, ctx₁, cr₁, col.opening₁⟩)

/-- `noteCollisionToPair` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_noteCollisionToPair :
    ComputableInPolyTime noteCollisionToPair
      encWordBindingCollision (encProd encBits encBits) := by
  realize_ppt [noteCollisionToPair]

/-- Collision finder extracted from `commitmentBindingReductionWord` by mapping each commitment
binding collision `(c, m₀, r₀, m₁, r₁)` via `noteCollisionToPair`. -/
def noteCollisionFinder (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (A : WordExtractedAdversary) : CollisionFinder :=
  fun n ck =>
    noteCollisionToPair <$>
      commitmentBindingReductionWord sigBound (wordNoteCom H) wordTag S A n ck

/-- `noteCollisionFinder` is uniform strict PPT whenever `sigBound`, `H`, and `A` are
efficient. -/
@[program_certificate]
theorem isPPT_noteCollisionFinder {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPT (encProd encBits encBits) (noteCollisionFinder sigBound S H A) := by
  have hbr := isPPTOn_commitmentBindingReductionWord hsigBound
    (computableInPolyTime_wordNoteCom hH) computableInPolyTime_wordTag S hA
  exact (hbr.map computableInPolyTime_noteCollisionToPair).isPPT

private noncomputable def wordNoteCommitmentScheme
    (H : List Bool → List Bool → List Bool) (n : ℕ) (ck : List Bool) :
    Crypto.Commitment.Scheme (List Bool) (List Bool × List Bool × ℕ) (List Bool) (List Bool) where
  keyGen := pure ck
  commit _ _ := pure ([], [])
  verify _ msg c r :=
    let (nf, ctx, cr) := msg
    decide (wordNoteCom H n ck nf ctx cr r = c)
  nontrivial_msg := ⟨([], [], 0), ([], [], 1), by decide⟩

/-- Word-level extracted VOLE-ACT credit-conservation game: sample `ck ← BitString.sampleList n`
and run `Conservation.extractedConservationExperiment` with `wordNoteCom H n ck`,
`pairScheme S wordTag n`, and `A.toTyped n ck`. Every bit-string oracle query from `A` is
processed as the `Request` returned by the total decoder `wordRequestDecoder`
(`WordExtractedAdversary.toTyped`), rather than rejecting malformed words (`PartialDecoder`). -/
noncomputable def extractedConservationWordGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (A : WordExtractedAdversary) (n : ℕ) :
    ProbComp Bool := do
  let ck ← BitString.sampleList n
  extractedConservationExperiment (wordNoteCom H n ck) Prod.mk (pairScheme S wordTag n)
    (A.toTyped n ck)

/-- Concrete finite-`n` word-level credit conservation bound in `extractedConservationWordGame`:
for any `sigBound` upper-bounding supported signature lengths of `S`, overspending probability is
bounded by the EUF-CMA success of `sampledConservationForger` plus the collision success of
`noteCollisionFinder`. -/
theorem extractedConservationWordGame_succProbability_le
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    (A : WordExtractedAdversary) :
    Game.succProbability (ProbComp.eval (extractedConservationWordGame S H A n)) ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame (sampledConservationForger sigBound H S A) n)) +
      Game.succProbability
        (ProbComp.eval
          (collisionGame H (fun _ _ => true) (noteCollisionFinder sigBound S H A) n)) := by
  have hbind : (ProbComp.eval (extractedConservationWordGame S H A n)) true ≤
      (ProbComp.eval (S.eufCmaGame (sampledConservationForger sigBound H S A) n)) true +
        (ProbComp.eval
          (collisionGame H (fun _ _ => true) (noteCollisionFinder sigBound S H A) n)) true := by
    rw [show ProbComp.eval (extractedConservationWordGame S H A n) =
        (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          ProbComp.eval (extractedConservationExperiment (wordNoteCom H n ck) Prod.mk
            (pairScheme S wordTag n) (A.toTyped n ck)) from by
        simp only [extractedConservationWordGame, ProbComp.eval_bind],
      eval_eufCmaGame_sampledConservationForger_eq S sigBound H A n,
      collisionGame, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_apply_le_add_on_support _ true fun ck _ => ?_
    have hle_enn := ENNReal.coe_le_coe.mpr
      (extractedConservationExperiment_succProbability_le_prod_mk (wordNoteCom H n ck)
        (wordNoteCommitmentScheme H n ck) (fun _ _ _ _ _ _ => rfl) (pairScheme S wordTag n)
        (A.toTyped n ck))
    simp only [Experiment.succProbability, Game.succProbability, ENNReal.coe_add,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle_enn
    rw [← eval_eufCmaGame_noteForgerWord_eq S sigBound n hbound (wordNoteCom H) wordTag
      wordTag_injective A ck] at hle_enn
    refine hle_enn.trans (add_le_add le_rfl ?_)
    simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteCommitmentScheme,
      noteCollisionFinder, noteCollisionToPair, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, ← eval_commitmentBindingReductionWord_eq S sigBound
        n hbound (wordNoteCom H) wordTag A ck ck, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.map_true_mono _ fun col _ hcol => ?_
    simp only [Crypto.Commitment.Scheme.isBindingCollision, Bool.and_eq_true, decide_eq_true_eq]
      at hcol
    rcases hcol with ⟨⟨hne, hc0⟩, hc1⟩
    simp only [isCollision_eq_true_iff, ne_eq, true_and]
    refine ⟨fun heq => hne ?_, hc0.trans hc1.symm⟩
    have hinj := encComInput.injective heq
    exact Prod.ext (congrArg ComInput.nullifier hinj)
      (Prod.ext (congrArg ComInput.context hinj) (congrArg ComInput.credit hinj))
  ennreal_to_nnreal [Game.succProbability] using hbind

/-- Word-level credit conservation in the extracted VOLE-ACT model: assuming only `S.EUFCMA`,
`CollisionResistant H`, and efficient `H` and `A` (with the signature length bound obtained
internally from `S.toSignatureScheme.exists_sign_length_bound`), any oracle-PPT adversary has
negligible probability of violating credit conservation in `extractedConservationWordGame`. -/
theorem negligible_extractedConservationWordGame (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hH : CollisionResistant H)
    (A : WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible
      (fun n => Game.succProbability (ProbComp.eval (extractedConservationWordGame S H A n))) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hsigBound
  have hcom := computableInPolyTime_wordNoteCom hHPoly
  have hforgePPT : IsOraclePPT (encProd encBits encBits)
      (sampledConservationForger sigBound H S A) :=
    isOraclePPT_sampleList_bind
      (isOraclePPTOn_targetForgerWordOf creditNoteDecoder hsigPoly
        (computableInPolyTime_noteTarget hcom computableInPolyTime_wordTag)
        (isOraclePPTOn_noteForgerWord hsigPoly hcom computableInPolyTime_wordTag S hA).isOraclePPT)
  have hcollPPT : IsPPT (encProd encBits encBits) (noteCollisionFinder sigBound S H A) :=
    ((isPPTOn_commitmentBindingReductionWord hsigPoly hcom computableInPolyTime_wordTag S hA).map
      computableInPolyTime_noteCollisionToPair).isPPT
  have hforgeNeg := hS.negligible (sampledConservationForger sigBound H S A) hforgePPT
  have hcollNeg := hH.negligible (noteCollisionFinder sigBound S H A) hcollPPT
  negligible using fun n => extractedConservationWordGame_succProbability_le S sigBound n
    (fun pk sk hkeys msg sig hsig => hsigBound n (pk, sk) hkeys msg sig hsig) H A

end Conservation

end Cslib.Crypto.AnonymousToken
