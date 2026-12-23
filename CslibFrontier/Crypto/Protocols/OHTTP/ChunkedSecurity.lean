/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Chunked OHTTP: Single-Stream AEAD-Layer Integrity, Truncation Immunity, and Counterexample

This module builds on `CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA` (re-exported via
`public import`, which formalizes word-level framing and single-stream AEAD-layer left-or-right CPA
confidentiality) to prove asymptotic single-stream finalized ciphertext integrity,
prefix/final-chunk truncation immunity, combined `NonceCipher.AEAD` single-stream CPA +
finalized-stream CI security, and a word-level PPT truncation counterexample when `"final"` AAD is
omitted for **Chunked Oblivious HTTP Messages** (T. Pauly and M. Thomson,
`draft-ietf-ohai-chunked-ohttp`, locator not verified; OAE2-style framing after
Hoang-Reyhanitabar-Rogaway-Vizár, CRYPTO 2015, locator not verified):

1. **Single-stream finalized ciphertext integrity & prefix/final-chunk truncation immunity
   (`ohttpChunkedCIGame`, `ohttpChunkedTruncationGame`, `ohttpChunkedCIRed`,
   `ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
   `ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`,
   `ohttpChunked_singleStream_cpa_ci_of_aead`):**
   * Explicit stateful reduction `ohttpChunkedCIRed` with strict oracle-PPT certificate
     `isOraclePPT_ohttpChunkedCIRed` logs emitted `(ct, ad, nonce)` triples and extracts the first
     fresh chunk triple via `List.find?`, proving `succProbability_ohttpChunkedCIGame_le_ciGame`,
     `ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
     `ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`, and the combined
     `ohttpChunked_singleStream_cpa_ci_of_aead` directly from `NonceCipher.AEAD`.
2. **Word-level defensive truncation counterexample (`ohttpChunkedNoFinalAADTruncationGame`,
   `ohttpChunkedNoFinalAADTruncAdv`, `ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
   `not_ohttpChunkedNoFinalAAD_truncation_negligible`):**
   * Replacing `chunkAADWord` with constant `[]` (dropping `"final"` AAD while retaining the
     counter-XOR nonce schedule) allows an explicit 2-chunk oracle-PPT adversary
     `ohttpChunkedNoFinalAADTruncAdv` (`isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`) to truncate
     a 2-chunk stream to its first chunk and win with exact probability `1`, proving
     `¬ Negligible` for every correct cipher with `1 ≤ nonceLen n`.

## Scope and model boundaries

`ohttpChunkedCIGame`, `ohttpChunkedTruncationGame`, and `ohttpChunked_singleStream_cpa_ci_of_aead`
model the **AEAD layer of a single Chunked OHTTP message stream** (OAE2-style, after HRRV15), NOT
full HRRV15 OAE2 and NOT end-to-end Chunked OHTTP:

1. **AEAD-layer only:** omits the Chunked OHTTP HPKE/KEM/KDF/header/response-key derivation layer
   (present only at the specification level in `CslibFrontier.Crypto.Protocols.OHTTP.Chunked`).
2. **Single-stream with secret uniform `baseNonce`:** uses a single secret uniform `nonceLen`-bit
   `baseNonce` (not an adversary-chosen public nonce and not multi-stream).
3. **Left-or-right `IND-CPA` (not `IND$`):** `ohttpChunkedCPAGame` distinguishes `msg₀` vs `msg₁`
   without a decryption oracle or caller-supplied per-chunk AD (only `[]` vs `"final"`).
4. **Single-shot finalized-stream `INT-CTXT`:** `ohttpChunkedCIGame` grants no interactive online
   decryption oracle and verifies a complete finalized stream (`chunkAADWord true` on the last
   element of `cts`), so it does not capture online release of unfinalized forged prefixes before a
   final chunk arrives.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPChunkEncQuery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkEncCodec`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedStreamDecrypts`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCIGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedTruncationGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCIRed`: word-level single-stream finalized integrity /
  truncation games and explicit reduction to `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAADTruncationGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAADTruncAdv`: weakened no-`"final"`-AAD
  truncation game and explicit 2-chunk PPT truncation adversary.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedCIRed`,
  `Cslib.Crypto.Protocols.OHTTP.succProbability_ohttpChunkedCIGame_le_ciGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunked_singleStream_cpa_ci_of_aead`: single-stream AEAD-layer
  (OAE2-style) confidentiality, finalized-stream integrity, and truncation immunity from
  `NonceCipher.CiphertextIntegrity` / `NonceCipher.AEAD`.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
  `Cslib.Crypto.Protocols.OHTTP.not_ohttpChunkedNoFinalAAD_truncation_negligible`: word-level
  probability-1 PPT truncation counterexample when `"final"` AAD is omitted.

## References

* T. Pauly and M. Thomson, *Chunked Oblivious HTTP Messages*, IETF Internet-Draft
  `draft-ietf-ohai-chunked-ohttp` (locator not verified).
* V. T. Hoang, R. Reyhanitabar, P. Rogaway, and D. Vizár, *Online Authenticated-Encryption and its
  Nonce-Reuse Misuse-Resistance*, CRYPTO 2015 (OAE2-style streaming framing; locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5 (Definitions 9.7–9.9, printed pp. 378–379).
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 3. Word-level Single-Stream Finalized Ciphertext Integrity & Truncation Immunity -/

/-- A streaming Chunked OHTTP encryption query: chunk plaintext `msg` and finality flag `isFinal`.
-/
structure OHTTPChunkEncQuery where
  /-- Chunk plaintext word. -/
  msg : List Bool
  /-- Whether this chunk terminates the stream (`true` selects `"final"` AAD). -/
  isFinal : Bool
  deriving DecidableEq

/-- Canonical framed encoding and total decoder for `OHTTPChunkEncQuery`. -/
dec_structure encOHTTPChunkEncQuery decOHTTPChunkEncQuery : OHTTPChunkEncQuery where
  msg : Decoder.bits, isFinal : Decoder.bool

/-- Strict partial decoder for `encOHTTPChunkEncQuery` built via `PartialDecoder.ofDecoder`. -/
@[expose] def ohttpChunkEncQueryDecoder : PartialDecoder encOHTTPChunkEncQuery :=
  PartialDecoder.ofDecoder decOHTTPChunkEncQuery

/-- Total decoder for `encOHTTPChunkEncQuery`. -/
abbrev decodeOHTTPChunkEncQuery (word : List Bool) : Option OHTTPChunkEncQuery :=
  ohttpChunkEncQueryDecoder.decode word

/-- `decodeOHTTPChunkEncQuery word = some q` iff `encOHTTPChunkEncQuery q = word`. -/
@[simp, scoped grind =] theorem decodeOHTTPChunkEncQuery_eq_some_iff (word : List Bool)
    (q : OHTTPChunkEncQuery) :
    decodeOHTTPChunkEncQuery word = some q ↔ encOHTTPChunkEncQuery q = word :=
  ohttpChunkEncQueryDecoder.decode_eq_some_iff word q

/-- Canonical word codec for streaming Chunked OHTTP encryption queries. -/
@[expose] def ohttpChunkEncCodec :
    OracleCodec Unit OHTTPChunkEncQuery (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encOHTTPChunkEncQuery q)
  decodeQuery req := decodeOHTTPChunkEncQuery req.2
  decodeQuery_eq_some_iff := fun ⟨u, w⟩ q => by
    cases u
    simp [decodeOHTTPChunkEncQuery_eq_some_iff]
  encodeReply _ := encSilentOption encBits

/-- Challenger state for the word-level Chunked OHTTP streaming integrity and truncation games. -/
structure OHTTPChunkCIState where
  /-- Whether every encryption query so far was admissible (pre-final, valid, in nonce range). -/
  ok : Bool
  /-- Number of encrypted chunks emitted so far. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has been emitted. -/
  finished : Bool
  /-- Ciphertexts emitted so far in reverse order (`revStream.reverse` is chunk-index order). -/
  revStream : List (List Bool)
  deriving DecidableEq

/-- Stateful streaming encryption oracle for Chunked OHTTP integrity games. -/
@[expose] def ohttpChunkedEncOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (validMsg : List Bool → Bool) (k baseNonce : List Bool)
    (q : OHTTPChunkEncQuery) : StateT OHTTPChunkCIState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && validMsg q.msg && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k q.msg (chunkAADWord q.isFinal)
        (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished, st.revStream⟩)

/-- Checks whether a candidate Chunked OHTTP ciphertext stream `cts` is non-empty and every chunk
`cts[i]` decrypts under `E` with counter-XOR nonce `chunkNonceWord nonceLen baseNonce i` and
finality AAD `chunkAADWord (i + 1 == cts.length)`. -/
@[expose] def ohttpChunkedStreamDecrypts
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) : Bool :=
  !cts.isEmpty &&
    cts.zipIdx.all fun (ct, i) =>
      (E.decrypt k ct (chunkAADWord (i + 1 == cts.length))
        (chunkNonceWord nonceLen baseNonce i)).isSome

/-- Exact characterization of `ohttpChunkedStreamDecrypts = true`. -/
theorem ohttpChunkedStreamDecrypts_eq_true_iff
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) :
    ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts = true ↔
      cts ≠ [] ∧ ∀ i (hi : i < cts.length),
        (E.decrypt k cts[i] (chunkAADWord (i + 1 == cts.length))
          (chunkNonceWord nonceLen baseNonce i)).isSome = true := by
  simp only [ohttpChunkedStreamDecrypts, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨by simpa [List.isEmpty_iff] using hne, fun i hi => ?_⟩
    exact hall cts[i] i (by simp [List.getElem?_eq_getElem hi])
  · rintro ⟨hne, hall⟩
    refine ⟨by simpa [List.isEmpty_iff] using hne, fun ct i hget => ?_⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
    exact hall i hi

/-- Winning predicate for single-shot finalized-stream ciphertext integrity (`ohttpChunkedCIGame`):
accepts any non-empty decrypting finalized stream `cts` within the nonce cap that is not a verbatim
replay of a completed (`finished = true`) honest stream. -/
@[expose] def ohttpChunkedCIWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ nonceLen) &&
      !(st.finished && cts == st.revStream.reverse) &&
      ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts

/-- Winning predicate for streaming prefix/final-chunk truncation (`ohttpChunkedTruncationGame`):
accepts any non-empty proper prefix `cts = stream.take m` (`0 < m < stream.length`) of the emitted
ciphertext stream that passes `ohttpChunkedStreamDecrypts`. -/
@[expose] def ohttpChunkedTruncationWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length < st.revStream.length) &&
      (cts == st.revStream.reverse.take cts.length) &&
      ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts

/-- Typed single-stream finalized-stream ciphertext-integrity experiment for Chunked OHTTP
(OAE2-style AEAD layer; secret uniform `baseNonce`, no interactive online decryption oracle). -/
@[expose] noncomputable def ohttpChunkedCIExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce))
      adversary).run ⟨true, 0, false, []⟩
  return ohttpChunkedCIWins E nonceLen k baseNonce out st

/-- Word-level single-stream finalized-stream ciphertext-integrity game for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedCIGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool :=
  ohttpChunkedCIExperiment E sampleKey nonceLen validMsg (ohttpChunkEncCodec.adapt adversary)

/-- Typed streaming prefix/final-chunk truncation integrity experiment for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedTruncationExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce))
      adversary).run ⟨true, 0, false, []⟩
  return ohttpChunkedTruncationWins E nonceLen k baseNonce out st

/-- Word-level streaming prefix/final-chunk truncation integrity game for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedTruncationGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool :=
  ohttpChunkedTruncationExperiment E sampleKey nonceLen validMsg (ohttpChunkEncCodec.adapt adversary)

/-- Local state of the Chunked OHTTP streaming-integrity reduction `ohttpChunkedCIRed`. -/
structure OHTTPChunkCIRedState where
  /-- Whether all streaming queries so far were admissible. -/
  ok : Bool
  /-- Next chunk sequence number `ctr`. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has been emitted. -/
  finished : Bool
  /-- Logged `(ct, ad, nonce)` triples emitted so far (newest at head). -/
  log : List (Forgery (List Bool) (List Bool) (List Bool))
  deriving DecidableEq

/-- Framed list encoding of logged `NonceCipher.Forgery` triples. -/
abbrev encOHTTPForgeryLog :
    List (Forgery (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encList (encForgery encBits encBits encBits)

/-- Canonical encoding of `OHTTPChunkCIRedState`. -/
enc_structure encOHTTPChunkCIRedState : OHTTPChunkCIRedState where
  ok : encBool, ctr : encUnary, finished : encBool, log : encOHTTPForgeryLog

/-- Stateful handler forwarding admissible streaming chunk encryption queries to `encQueryCodec`
and logging the resulting `(ct, ad, nonce)` triple. -/
@[expose] noncomputable def ohttpChunkedCIRedHandler
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCIRedState) :
    FunctionOracleComp Unit (List Bool × OHTTPChunkCIRedState) :=
  match decodeOHTTPChunkEncQuery req.2 with
  | none => pure ([], st)
  | some q =>
    if st.ok && !st.finished && validMsg n q.msg && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let qWord := encEncQuery encBits encBits encBits ⟨q.msg, ad, nonce⟩
      (fun r => (r, ⟨true, st.ctr + 1, q.isFinal, ⟨r.tail, ad, nonce⟩ :: st.log⟩)) <$>
        (List.take (ctBound n q.msg.length + 1) <$> ProbOracleComp.query ((), qWord))
    else
      pure ([], ⟨false, st.ctr, st.finished, st.log⟩)

/-- Extract the first candidate chunk triple `(cts[i], chunkAADWord (i + 1 == cts.length),
chunkNonceWord w baseNonce i)` not present in `log`. -/
@[expose] def ohttpChunkedExtractForgery (w : ℕ) (baseNonce : List Bool)
    (st : OHTTPChunkCIRedState) (opt : Option (List (List Bool))) :
    Option (Forgery (List Bool) (List Bool) (List Bool)) :=
  match opt with
  | none => none
  | some cts =>
    if st.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ w) then
      let cands := cts.zipIdx.map fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)
      cands.find? fun f => !(st.log.any fun g => g == f)
    else
      none

/-- Explicit reduction from Chunked OHTTP streaming integrity (`ohttpChunkedCIGame` /
`ohttpChunkedTruncationGame`) to single-forgery `NonceCipher.ciGame`. -/
@[expose] noncomputable def ohttpChunkedCIRed
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let baseNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let (out, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce))
        (adversary n [])).run ⟨true, 0, false, []⟩
    return ohttpChunkedExtractForgery (nonceLen n) baseNonce st out

private theorem computableInPolyTime_ohttpChunkedExtractForgery
    {nonceLen : ℕ → ℕ} (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool)) =>
        ohttpChunkedExtractForgery (nonceLen p.1.1) p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits)
        (encProd encOHTTPChunkCIRedState (encSilentOption (encList encBits))))
      (encSilentOption (encForgery encBits encBits encBits)) := by
  let encIn := encProd (encProd encUnary encBits)
    (encProd encOHTTPChunkCIRedState (encSilentOption (encList encBits)))
  let innerEnc := encProd encIn (encList encBits)
  have hle : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool))) ×
          List (List Bool) => decide (p.2.length ≤ 2 ^ nonceLen p.1.1.1)) innerEnc encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [innerEnc, encIn]))
      (ComputableInPolyTime.binary_two_pow.comp (by realize_ppt [innerEnc, encIn]))
  have hMap : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool))) ×
          List (List Bool) =>
        p.2.zipIdx.map fun q =>
          Forgery.mk q.1 (chunkAADWord (q.2 + 1 == p.2.length))
            (chunkNonceWord (nonceLen p.1.1.1) p.1.1.2 q.2))
      innerEnc (encList (encForgery encBits encBits encBits)) := by
    let elemEnc := encProd innerEnc (encProd encBits encUnary)
    have had := computableInPolyTime_chunkAADWord
      (f := fun x : _ × (List Bool × ℕ) => x.2.2 + 1 == x.1.2.length)
      (enc := elemEnc) (by realize_ppt [elemEnc, innerEnc, encIn])
    have hnonce := computableInPolyTime_chunkNonceWord
      (w := fun x : _ × (List Bool × ℕ) => nonceLen x.1.1.1.1)
      (base := fun x => x.1.1.1.2) (idx := fun x => x.2.2) (enc := elemEnc)
      (by realize_ppt [elemEnc, innerEnc, encIn]) (by realize_ppt [elemEnc, innerEnc, encIn])
      (by realize_ppt [elemEnc, innerEnc, encIn])
    exact ComputableInPolyTime.mapWithInput
      (by realize_ppt [innerEnc, encIn]) (by realize_ppt [innerEnc, encIn])
  unfold ohttpChunkedExtractForgery
  realize_ppt

/-- Encoding for an optional list of chunk ciphertexts (`Option (List (List Bool))`) output by a
Chunked OHTTP integrity or truncation adversary. -/
abbrev encOHTTPChunkStreamOpt : Option (List (List Bool)) ↪ List Bool :=
  encSilentOption (encList encBits)

private theorem isOraclePPTOn_ohttpChunkedCIRedHandler
    {nonceLen : ℕ → ℕ} {validMsg : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsg : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBits) (encFinEnum Unit)
        encOHTTPChunkCIRedState)
      (encProd encBits encOHTTPChunkCIRedState)
      (fun ⟨caller, req, st⟩ =>
        ohttpChunkedCIRedHandler nonceLen validMsg ctBound caller.1.1 caller.2 req st) := by
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  let hEnc := encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState
  let bEnc := encProd hEnc encOHTTPChunkEncQuery
  have hDec := ohttpChunkEncQueryDecoder.computable.comp
    (g := fun x => x.2.1.2) (encIn := hEnc) (by realize_ppt [hEnc, encHandlerCall, callerEnc])
  have hlt : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState) ×
          OHTTPChunkEncQuery => decide (x.1.2.2.ctr < 2 ^ nonceLen x.1.1.1.1)) bEnc encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc]))
      (ComputableInPolyTime.binary_two_pow.comp
        (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc]))
  have had := computableInPolyTime_chunkAADWord
    (f := fun x : _ × OHTTPChunkEncQuery => x.2.isFinal)
    (enc := bEnc) (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
  have hnonce := computableInPolyTime_chunkNonceWord
    (w := fun x : _ × OHTTPChunkEncQuery => nonceLen x.1.1.1.1)
    (base := fun x => x.1.1.2) (idx := fun x => x.1.2.2.ctr) (enc := bEnc)
    (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
    (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
    (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
  have hqWord := (ComputableInPolyTime.of_eq (f := encEncQuery encBits encBits encBits)
    (encOut := encBits) fun _ => rfl).comp
    (g := fun x : _ × OHTTPChunkEncQuery =>
      ⟨x.2.msg, chunkAADWord x.2.isFinal,
        chunkNonceWord (nonceLen x.1.1.1.1) x.1.1.2 x.1.2.2.ctr⟩)
    (encIn := bEnc) (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
  have had' := had.comp (ComputableInPolyTime.fst bEnc encBits)
  have hnonce' := hnonce.comp (ComputableInPolyTime.fst bEnc encBits)
  unfold ohttpChunkedCIRedHandler decodeOHTTPChunkEncQuery
  realize_ppt [encHandlerCall]

/-- `ohttpChunkedCIRed` is a uniform strict oracle-PPT reduction
(`IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))`). -/
theorem isOraclePPT_ohttpChunkedCIRed
    {nonceLen : ℕ → ℕ} {validMsg : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsg : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))}
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpChunkedCIRed nonceLen validMsg ctBound adversary) := by
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hhandler := isOraclePPTOn_ohttpChunkedCIRedHandler hNonceLen hValidMsg hCtBound
  obtain ⟨cCt, dCt, hCtPoly⟩ := hCtBound.polyBounded_length.exists_le
  let growth (caller : (ℕ × List Bool) × List Bool) (reqWord : List Bool) : ℕ :=
    2 + (2 * (2 * (cCt * (2 * caller.1.1 + reqWord.length + 2) ^ dCt) + 1 +
      2 * 40 + 1 + caller.2.length) + 1)
  have hrun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encOHTTPChunkCIRedState)
    (handler := fun caller => ohttpChunkedCIRedHandler nonceLen validMsg ctBound caller.1.1 caller.2)
    (prepare := fun caller => (caller.1.1, ([] : List Bool)))
    (initial := fun _ => ⟨true, 0, false, []⟩)
    (by realize_ppt [callerEnc]) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (growth := growth)
    (by
      dsimp only [growth, callerEnc]
      growth_poly)
    (fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [ohttpChunkedCIRedHandler] at hres
      cases hdec : decodeOHTTPChunkEncQuery req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        enc_len [encOHTTPChunkCIRedState_apply]
      | some q =>
        simp only [hdec] at hres
        split_ifs at hres with hcond
        · supp_cases hres with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          have hqLen : q.msg.length ≤ req.2.length := by
            rw [← (decodeOHTTPChunkEncQuery_eq_some_iff req.2 q).mp hdec]
            enc_len [encOHTTPChunkEncQuery_apply]
          have hctB := hCtPoly (caller.1.1, q.msg.length)
          simp only [length_encProd, encUnary_apply, List.length_replicate] at hctB
          have hctLe : ctBound caller.1.1 q.msg.length ≤
              cCt * (2 * caller.1.1 + req.2.length + 2) ^ dCt :=
            hctB.trans (Nat.mul_le_mul_left cCt (Nat.pow_le_pow_left (by omega) dCt))
          have htailLe : (List.take (ctBound caller.1.1 q.msg.length + 1) raw).tail.length ≤
              ctBound caller.1.1 q.msg.length := by
            rw [List.length_tail]
            have := List.length_take_le (ctBound caller.1.1 q.msg.length + 1) raw
            omega
          have hadLe := length_chunkAADWord_le q.isFinal
          have hnonceLe := length_chunkNonceWord_le (nonceLen caller.1.1) caller.2 st.ctr
          enc_len [encOHTTPChunkCIRedState_apply, encForgery_apply, encOHTTPForgeryLog, growth]
        · supp_cases hres
          enc_len [encOHTTPChunkCIRedState_apply])
  have hExt := computableInPolyTime_ohttpChunkedExtractForgery hNonceLen
  realize_ppt [ohttpChunkedCIRed]

/-- Combinatorial forgery-extraction core: any non-empty candidate stream `cts` of length at most
`2 ^ w` that is not a verbatim replay of a completed honest stream `(finished = true, cts = stream)`
contains at least one chunk triple `(cts[i], chunkAADWord (i + 1 == cts.length),
chunkNonceWord w baseNonce i)` absent from the logged transcript `log`. -/
theorem ohttpChunked_exists_fresh_forgery
    {w ctr : ℕ} {baseNonce : List Bool} {finished : Bool} {stream cts : List (List Bool)}
    {log : List (Forgery (List Bool) (List Bool) (List Bool))}
    (hBase : baseNonce.length = w) (hCtrLe : ctr ≤ 2 ^ w) (hStreamLen : stream.length = ctr)
    (hLog : ∀ f ∈ log, ∃ (j : ℕ) (hj : j < ctr),
      f = Forgery.mk (stream[j]'(hStreamLen ▸ hj))
        (chunkAADWord (finished && decide (j + 1 = ctr)))
        (chunkNonceWord w baseNonce j))
    (hNonEmpty : cts ≠ []) (hCtsLe : cts.length ≤ 2 ^ w)
    (hFresh : ¬ (finished = true ∧ cts = stream)) :
    ∃ f ∈ cts.zipIdx.map (fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)),
      f ∉ log := by
  by_contra hall
  push Not at hall
  have hPos : 0 < cts.length := List.length_pos_of_ne_nil hNonEmpty
  let m := cts.length
  have hm1 : m - 1 < cts.length := Nat.sub_lt hPos Nat.one_pos
  have hLastMem : Forgery.mk cts[m - 1] (chunkAADWord true)
      (chunkNonceWord w baseNonce (m - 1)) ∈
      cts.zipIdx.map (fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)) := by
    refine List.mem_map.mpr ⟨(cts[m - 1], m - 1), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hm1]
    · have : (m - 1 + 1 == m) = true := beq_iff_eq.mpr (Nat.sub_add_cancel hPos)
      simp [m, this]
  obtain ⟨j, hj, hLastEq⟩ := hLog _ (hall _ hLastMem)
  have hNonceEq : chunkNonceWord w baseNonce (m - 1) = chunkNonceWord w baseNonce j :=
    congrArg Forgery.nonce hLastEq
  have hjEq : m - 1 = j :=
    chunkNonceWord_injective hBase (hm1.trans_le hCtsLe) (hj.trans_le hCtrLe) hNonceEq
  have hAADEq : chunkAADWord true = chunkAADWord (finished && decide (j + 1 = ctr)) :=
    congrArg Forgery.ad hLastEq
  have hFinEq : finished && decide (j + 1 = ctr) = true := (chunkAADWord_injective hAADEq).symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFinEq
  have hmEqCtr : cts.length = ctr := by omega
  have hCtsEqStream : cts = stream := by
    apply List.ext_getElem (hmEqCtr.trans hStreamLen.symm)
    intro i hi _
    have hiMem : Forgery.mk cts[i] (chunkAADWord (i + 1 == cts.length))
        (chunkNonceWord w baseNonce i) ∈
        cts.zipIdx.map (fun (ct, idx) =>
          Forgery.mk ct (chunkAADWord (idx + 1 == cts.length)) (chunkNonceWord w baseNonce idx)) :=
      List.mem_map.mpr ⟨(cts[i], i),
        (List.mem_zipIdx_iff_getElem?).mpr (by simp [List.getElem?_eq_getElem hi]), rfl⟩
    obtain ⟨j', hj', hiEq⟩ := hLog _ (hall _ hiMem)
    have hj'Eq : i = j' :=
      chunkNonceWord_injective hBase (hi.trans_le hCtsLe) (hj'.trans_le hCtrLe)
        (congrArg Forgery.nonce hiEq)
    have hctEq := congrArg Forgery.ct hiEq
    subst hj'Eq
    exact hctEq
  exact hFresh ⟨hFinEq.1, hCtsEqStream⟩

private def ChunkCIInv (w : ℕ) (baseNonce : List Bool)
    (st : OHTTPChunkCIState) (redSt : OHTTPChunkCIRedState)
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)) : Prop :=
  redSt.ok = st.ok ∧
  redSt.ctr = st.ctr ∧
  redSt.finished = st.finished ∧
  ciSt.ok = true ∧
  ciSt.log = redSt.log ∧
  st.ctr ≤ 2 ^ w ∧
  st.revStream.length = st.ctr ∧
  (∀ x ∈ ciSt.seen, ∃ i < st.ctr, x = chunkNonceWord w baseNonce i) ∧
  (∀ f ∈ redSt.log, ∃ (j : ℕ) (hj : j < st.revStream.reverse.length),
    f = Forgery.mk st.revStream.reverse[j]
      (chunkAADWord (st.finished && decide (j + 1 = st.ctr)))
      (chunkNonceWord w baseNonce j))

private noncomputable def ohttpChunkedJointOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (n : ℕ) (k baseNonce : List Bool)
    (req : Unit × List Bool)
    (p : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :
    PMF (List Bool × OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :=
  match decodeOHTTPChunkEncQuery req.2 with
  | none => PMF.pure ([], p)
  | some q =>
    let (st, redSt, ciSt) := p
    if st.ok && !st.finished && validMsg n q.msg && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let ct := E.encrypt k q.msg ad nonce
      PMF.pure (encSilentOption encBits (some ct),
        ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩,
        ⟨true, st.ctr + 1, q.isFinal, ⟨ct, ad, nonce⟩ :: redSt.log⟩,
        ⟨true, nonce :: ciSt.seen, ⟨ct, ad, nonce⟩ :: ciSt.log⟩)
    else
      PMF.pure ([], ⟨false, st.ctr, st.finished, st.revStream⟩,
        ⟨false, st.ctr, st.finished, redSt.log⟩, ciSt)

private theorem chunkCIInv_joint_step
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k baseNonce : List Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ m d nonce, validMsg n m = true → validNonce n nonce = true →
      (E.encrypt k m d nonce).length ≤ ctBound n m.length)
    (hBase : baseNonce.length = nonceLen n)
    (req : Unit × List Bool)
    (p : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool))
    (hinv : ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2) :
    let oOuter : Unit × List Bool →
        StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
      encQueryCodec.functionOracle (fun q st =>
        ProbComp.eval (E.intCtxtOracle (validMsg n) (validNonce n) k q st))
    let oTarget : Unit × List Bool → StateT OHTTPChunkCIState PMF (List Bool) :=
      ohttpChunkEncCodec.functionOracle (fun q st =>
        ProbComp.eval (ohttpChunkedEncOracle E (nonceLen n) (validMsg n) k baseNonce q st))
    let oJoint := ohttpChunkedJointOracle E nonceLen validMsg n k baseNonce
    ((oJoint req p).map (fun (a, q) => (a, q.1)) = oTarget req p.1 ∧
     (oJoint req p).map (fun (a, q) => (a, q.2)) =
       (ProbOracleComp.runWith oOuter
         (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req p.2.1) p.2.2).map
           fun ((a, s'), e') => (a, s', e')) ∧
    ∀ res ∈ (oJoint req p).support,
      ChunkCIInv (nonceLen n) baseNonce res.2.1 res.2.2.1 res.2.2.2 := by
  rcases p with ⟨st, redSt, ciSt⟩
  dsimp only at hinv
  rcases hinv with ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩
  dsimp only [ohttpChunkedJointOracle, ohttpChunkedCIRedHandler]
  cases hdec : decodeOHTTPChunkEncQuery req.2 with
  | none =>
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_none _ hdec]
    simp only [runWith_norm, pmf_norm]
    refine ⟨⟨trivial, trivial⟩, fun res hres => ?_⟩
    supp_cases hres
    exact ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩
  | some q =>
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hdec]
    dsimp only [ohttpChunkedEncOracle]
    rw [hOk, hCtr, hFin]
    split_ifs with hcond
    · have hcond' := hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond'
      rcases hcond' with ⟨⟨⟨hstOk, hnotFin⟩, hval⟩, hlt⟩
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let ct := E.encrypt k q.msg ad nonce
      have hnonceVal : validNonce n nonce = true :=
        hNonceValid nonce (length_chunkNonceWord hBase hlt)
      have hfresh : nonce ∉ ciSt.seen := fun hmem => by
        obtain ⟨i, hi, heq⟩ := hSeen nonce hmem
        have := chunkNonceWord_injective hBase hlt (hi.trans hlt) heq
        omega
      let outerQ : EncQuery (List Bool) (List Bool) (List Bool) := ⟨q.msg, ad, nonce⟩
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [encQueryCodec.functionOracle_stateT_of_some _
        ((encQueryCodec.decodeQuery_eq_some_iff
          ((), encEncQuery encBits encBits encBits outerQ) outerQ).mpr rfl)]
      have htake := take_encSilentOption_some_of_le (hCt q.msg ad nonce hval hnonceVal)
      simp only [NonceCipher.intCtxtOracle, outerQ, hCiOk, hval, hnonceVal, Bool.true_and,
        Bool.and_true, decide_eq_true_eq, hfresh, not_false_eq_true, ↓reduceIte, pmf_norm,
        Prod.map, id_eq, encQueryCodec_encodeReply, ohttpChunkEncCodec]
      refine ⟨⟨trivial, by rw [htake]; rfl⟩, fun res hres => ?_⟩
      supp_cases hres
      refine ⟨rfl, rfl, rfl, rfl, congrArg (List.cons _) hCiLog, Nat.succ_le_of_lt hlt,
        by simp [hRevLen], fun x hx => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨st.ctr, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := hSeen x hx
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨st.ctr, by simp [hRevLen], by simp [List.reverse_cons, hRevLen]⟩
        · obtain ⟨j, hj, rfl⟩ := hLog f hf
          have hjCtr : j < st.ctr := by simpa [hRevLen] using hj
          exact ⟨j, by simp [hRevLen]; omega, by
            simp [List.reverse_cons, List.getElem_append_left hj, hnotFin, Nat.ne_of_lt hjCtr]⟩
    · simp only [runWith_norm, pmf_norm, ohttpChunkEncCodec]
      refine ⟨⟨rfl, trivial⟩, fun res hres => ?_⟩
      supp_cases hres
      exact ⟨rfl, rfl, rfl, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩

private theorem ohttpChunkedCIWins_imp_intCtxtWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (w : ℕ) (validNonce : List Bool → Bool) (k baseNonce : List Bool)
    (hNonceValid : ∀ x, x.length = w → validNonce x = true)
    (hBase : baseNonce.length = w)
    (out : Option (List (List Bool)))
    (st : OHTTPChunkCIState) (redSt : OHTTPChunkCIRedState)
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hinv : ChunkCIInv w baseNonce st redSt ciSt)
    (hwin : ohttpChunkedCIWins E w k baseNonce out st = true) :
    E.intCtxtWins validNonce k (ohttpChunkedExtractForgery w baseNonce redSt out) ciSt = true := by
  rcases hinv with ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, _, hLog⟩
  cases out with
  | none => simp [ohttpChunkedCIWins] at hwin
  | some cts =>
    simp only [ohttpChunkedCIWins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hwin
    rcases hwin with ⟨⟨⟨⟨hstOk, hnotEmpty⟩, hctsLe⟩, hfresh⟩, hdec⟩
    have hFreshProp : ¬ (st.finished = true ∧ cts = st.revStream.reverse) := by
      rintro ⟨hf, rfl⟩
      rcases hfresh with hf' | hne
      · exact Bool.false_ne_true (hf'.symm.trans hf)
      · exact hne rfl
    obtain ⟨f₀, hf₀Mem, hf₀NotLog⟩ := ohttpChunked_exists_fresh_forgery hBase hCtrLe
      (by simp [hRevLen]) (fun f hf => by
        obtain ⟨j, hj, rfl⟩ := hLog f hf
        exact ⟨j, by simpa [hRevLen] using hj, rfl⟩)
      (by simpa [List.isEmpty_iff] using hnotEmpty) hctsLe hFreshProp
    have hex : ∃ f ∈ cts.zipIdx.map (fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)),
        (!(redSt.log.any fun g => g == f)) = true :=
      ⟨f₀, hf₀Mem, by
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        exact fun g hg heq => hf₀NotLog (heq ▸ hg)⟩
    obtain ⟨f, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hfNotLog : f ∉ ciSt.log := by
      have hfPred := List.find?_some hfind
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hfPred
      exact fun hmem => hfPred f (hCiLog ▸ hmem) rfl
    have hextract : ohttpChunkedExtractForgery w baseNonce redSt (some cts) = some f := by
      simpa [ohttpChunkedExtractForgery, hOk, hstOk, hnotEmpty, hctsLe] using hfind
    rw [hextract, NonceCipher.intCtxtWins_some]
    obtain ⟨⟨ct, i⟩, hzi, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
    obtain ⟨hi, hctEq⟩ := List.getElem?_eq_some_iff.mp (by
      simpa [List.mem_zipIdx_iff_getElem?] using hzi)
    have hdecAll := ((ohttpChunkedStreamDecrypts_eq_true_iff E w k baseNonce cts).mp hdec).2 i hi
    rw [hctEq] at hdecAll
    simp [hCiOk, hNonceValid _ (length_chunkNonceWord hBase (hi.trans_le hctsLe)),
      hfNotLog, hdecAll]

/-- Concrete 1-to-1 winning-probability bound reducing Chunked OHTTP streaming integrity
(`ohttpChunkedCIGame`) to single-forgery `NonceCipher.ciGame` via `ohttpChunkedCIRed`. -/
theorem succProbability_ohttpChunkedCIGame_le_ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ → ℕ)
    (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))) (n : ℕ)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hCt : E.CiphertextLengthLE sampleKey (validMsg n) (validNonce n) (ctBound n)) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame E sampleKey (nonceLen n) (validMsg n) (adversary n []))) ≤
    Game.succProbability (ProbComp.eval
      (E.ciGame sampleKey (validMsg n) (validNonce n)
        (ohttpChunkedCIRed nonceLen validMsg ctBound adversary n []))) := by
  apply Game.succProbability_mono
  simp only [ohttpChunkedCIGame, ohttpChunkedCIExperiment, NonceCipher.ciGame,
    NonceCipher.eval_intCtxtExperiment, ohttpChunkedCIRed, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k hk => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun baseNonce hBase => ?_
  have hBaseLen : baseNonce.length = nonceLen n :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkEncCodec.runWith_adapt]
  let oOuter : Unit × List Bool →
      StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    encQueryCodec.functionOracle (fun q st =>
      ProbComp.eval (E.intCtxtOracle (validMsg n) (validNonce n) k q st))
  let oTarget : Unit × List Bool → StateT OHTTPChunkCIState PMF (List Bool) :=
    ohttpChunkEncCodec.functionOracle (fun q st =>
      ProbComp.eval (ohttpChunkedEncOracle E (nonceLen n) (validMsg n) k baseNonce q st))
  let oJoint := ohttpChunkedJointOracle E nonceLen validMsg n k baseNonce
  let oRed := fun req
      (p : OHTTPChunkCIRedState × IntCtxtState (List Bool) (List Bool) (List Bool)) =>
    (ProbOracleComp.runWith oOuter
      (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req p.1) p.2).map
        fun ((a, s'), e') => (a, s', e')
  let initJoint : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool) :=
    (⟨true, 0, false, []⟩, ⟨true, 0, false, []⟩, ⟨true, [], []⟩)
  let inv := fun p : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool) =>
    ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2
  have hInit : inv initJoint :=
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, by simp [initJoint], by simp [initJoint]⟩
  have hStep := chunkCIInv_joint_step E nonceLen validMsg validNonce ctBound n k baseNonce
    hNonceValid (hCt k hk) hBaseLen
  have hPreserve : ∀ req p, inv p → ∀ a p', (a, p') ∈ (oJoint req p).support → inv p' :=
    fun req p hinv a p' hres => (hStep req p hinv).2 (a, p') hres
  have hSimL := ProbOracleComp.runWith_map_state_of_invariant oJoint oTarget Prod.fst inv
    hPreserve (fun req p hinv => (hStep req p hinv).1.1) (adversary n []) initJoint hInit
  have hSimR := ProbOracleComp.runWith_map_state_of_invariant oJoint oRed Prod.snd inv
    hPreserve (fun req p hinv => (hStep req p hinv).1.2) (adversary n []) initJoint hInit
  have hInvRun := ProbOracleComp.runWith_invariant oJoint inv hPreserve
    (adversary n []) initJoint hInit
  have hL :
      ((ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false, []⟩).bind
        fun (out, st) => PMF.pure (ohttpChunkedCIWins E (nonceLen n) k baseNonce out st)) =
      (ProbOracleComp.runWith oJoint (adversary n []) initJoint).map
        fun (out, p) => ohttpChunkedCIWins E (nonceLen n) k baseNonce out p.1 := by
    change (ProbOracleComp.runWith oTarget (adversary n []) _).map _ = _
    rw [← hSimL, PMF.map_comp]
    rfl
  have hR :
      ((ProbOracleComp.runWith oOuter
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce))
          (adversary n [])).run ⟨true, 0, false, []⟩) ⟨true, [], []⟩).bind
        fun ((out, redSt), ciSt) =>
          (ProbOracleComp.runWith oOuter
            (pure (ohttpChunkedExtractForgery (nonceLen n) baseNonce redSt out)) ciSt).map
              fun (cand, ciSt') => E.intCtxtWins (validNonce n) k cand ciSt') =
      (ProbOracleComp.runWith oJoint (adversary n []) initJoint).map
        fun (out, p) => E.intCtxtWins (validNonce n) k
          (ohttpChunkedExtractForgery (nonceLen n) baseNonce p.2.1 out) p.2.2 := by
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    change (ProbOracleComp.runWith oOuter _ ⟨true, [], []⟩).map _ = _
    rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    change (ProbOracleComp.runWith oRed (adversary n []) initJoint.2).map _ = _
    rw [← hSimR, PMF.map_comp]
    rfl
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, hL, hR]
  exact Probability.PMF.map_true_mono _ fun ⟨out, st, redSt, ciSt⟩ hmem hwin =>
    ohttpChunkedCIWins_imp_intCtxtWins E (nonceLen n) (validNonce n) k baseNonce hNonceValid
      hBaseLen out st redSt ciSt (hInvRun out (st, redSt, ciSt) hmem) hwin

/-- Every proper prefix truncation win in `ohttpChunkedTruncationGame` is also a win in
`ohttpChunkedCIGame`. -/
theorem succProbability_ohttpChunkedTruncationGame_le_ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame E sampleKey nonceLen validMsg adversary)) ≤
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame E sampleKey nonceLen validMsg adversary)) := by
  apply Game.succProbability_mono
  simp only [ohttpChunkedTruncationGame, ohttpChunkedTruncationExperiment, ohttpChunkedCIGame,
    ohttpChunkedCIExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun baseNonce _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  let o := fun q st => ProbComp.eval (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce q st)
  have hInv : ∀ out st, (out, st) ∈ (ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).support →
      st.ctr ≤ 2 ^ nonceLen ∧ st.revStream.length = st.ctr :=
    ProbOracleComp.runWith_invariant o
      (fun st : OHTTPChunkCIState => st.ctr ≤ 2 ^ nonceLen ∧ st.revStream.length = st.ctr)
      (fun q st ⟨hctr, hlen⟩ a st' hres => by
        dsimp only [o, ohttpChunkedEncOracle] at hres
        split_ifs at hres with hcond
        · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
          cases hres
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact ⟨by dsimp only; omega, by simp [hlen]⟩
        · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
          cases hres
          exact ⟨hctr, hlen⟩)
      (ohttpChunkEncCodec.adapt adversary) ⟨true, 0, false, []⟩ ⟨Nat.zero_le _, rfl⟩
  change ((ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).map
      fun (out, st) => ohttpChunkedTruncationWins E nonceLen k baseNonce out st) true ≤
    ((ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).map
      fun (out, st) => ohttpChunkedCIWins E nonceLen k baseNonce out st) true
  refine Probability.PMF.map_true_mono _ fun ⟨out, st⟩ hmem hwin => ?_
  obtain ⟨hctrLe, hlenEq⟩ := hInv out st hmem
  cases out with
  | none => simp [ohttpChunkedTruncationWins] at hwin
  | some cts =>
    simp only [ohttpChunkedTruncationWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
    rcases hwin with ⟨⟨⟨⟨hok, hne⟩, hlt⟩, _⟩, hdec⟩
    have hlenNe : cts ≠ st.revStream.reverse := fun heq => by
      have := congrArg List.length heq
      simp only [List.length_reverse] at this
      omega
    have hnotReplay : (!(st.finished && cts == st.revStream.reverse)) = true := by
      simp [beq_eq_false_iff_ne.mpr hlenNe]
    simp only [ohttpChunkedCIWins, hok, hne, hnotReplay, hdec, decide_eq_true (by omega :
      cts.length ≤ 2 ^ nonceLen), Bool.and_true]

/-- Word-level Chunked OHTTP single-stream finalized ciphertext integrity (AEAD layer; secret
uniform `baseNonce`, single-shot finalized forgery without an interactive online decryption oracle):
`NonceCipher.CiphertextIntegrity` implies negligible forging probability in `ohttpChunkedCIGame`
against all uniform strict `IsOraclePPT encOHTTPChunkStreamOpt` adversaries. -/
theorem ohttpChunkedCI_negligible_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey validMsg validNonce)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))))
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n [])))) := by
  have hRed := hCI.negligible (ohttpChunkedCIRed nonceLen validMsg ctBound adversary)
    (isOraclePPT_ohttpChunkedCIRed hNonceLen hValidMsgPoly hCtPoly hAdv)
  have hBound : ∀ n, Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n)
        (ohttpChunkedCIRed nonceLen validMsg ctBound adversary n []))) :=
    fun n => succProbability_ohttpChunkedCIGame_le_ciGame (E n) (sampleKey n) nonceLen validMsg
      validNonce ctBound adversary n (hNonceValid n) (hCt n)
  negligible using hBound

/-- Word-level Chunked OHTTP streaming prefix/final-chunk truncation immunity:
`NonceCipher.CiphertextIntegrity` implies negligible truncation probability in
`ohttpChunkedTruncationGame`. -/
theorem ohttpChunkedTruncation_negligible_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey validMsg validNonce)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))))
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (adversary n [])))) := by
  have hNeg := ohttpChunkedCI_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly hCtPoly
    hNonceValid hCt hCI adversary hAdv
  have hBound : ∀ n, Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval
        (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) :=
    fun n => succProbability_ohttpChunkedTruncationGame_le_ciGame (E n) (sampleKey n) (nonceLen n)
      (validMsg n) (adversary n [])
  negligible using hBound

/-- Single-stream AEAD-layer Chunked OHTTP confidentiality, finalized-stream ciphertext integrity,
and prefix/final-chunk truncation immunity (OAE2-style, after Hoang-Reyhanitabar-Rogaway-Vizár,
CRYPTO 2015; not full HRRV15 OAE2 or end-to-end Chunked OHTTP: AEAD-layer only with no
HPKE/KEM/KDF/header/response-key layer, single-stream, secret uniform `baseNonce`, left-or-right
`IND-CPA` rather than `IND$`, no caller-supplied AD, and single-shot finalized-stream `INT-CTXT`
without an interactive online decryption oracle): `NonceCipher.AEAD` (joint `INDCPAAD` and
`CiphertextIntegrity`) implies all three single-stream properties. -/
theorem ohttpChunked_singleStream_cpa_ci_of_aead
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {valid : ℕ → List Bool → List Bool → Bool} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ n m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hAEAD : NonceCipher.AEAD E sampleKey valid validMsg validNonce) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) true))
      (IsOraclePPT encBool) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (A n []))))) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (A n []))))) :=
  ⟨ohttpChunkedCPA_indistinguishable_of_indcpaAD hNonceLen hValidPoly hCtPoly hNonceValid
    hValidMsg hCt hAEAD.1,
   fun A hA => ohttpChunkedCI_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly hCtPoly
    hNonceValid hCt hAEAD.2 A hA,
   fun A hA => ohttpChunkedTruncation_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly
    hCtPoly hNonceValid hCt hAEAD.2 A hA⟩

/-! ### 4. Word-level Defensive Truncation Counterexample (Omitting `"final"` AAD) -/

/-- Weakened Chunked OHTTP streaming encryption oracle omitting the `"final"` AAD check (always
authenticating empty AAD `[]` while keeping the counter-XOR nonce schedule `chunkNonceWord`
intact). -/
@[expose] def ohttpChunkedNoFinalAADOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (validMsg : List Bool → Bool) (k baseNonce : List Bool)
    (q : OHTTPChunkEncQuery) : StateT OHTTPChunkCIState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && validMsg q.msg && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k q.msg [] (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished, st.revStream⟩)

/-- Weakened stream decryption check omitting the `"final"` AAD tag (authenticating `[]` on every
chunk, including the last). -/
@[expose] def ohttpChunkedNoFinalAADStreamDecrypts
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) : Bool :=
  !cts.isEmpty &&
    cts.zipIdx.all fun (ct, i) =>
      (E.decrypt k ct [] (chunkNonceWord nonceLen baseNonce i)).isSome

/-- Truncation winning predicate for the weakened no-`"final"`-AAD scheme. -/
@[expose] def ohttpChunkedNoFinalAADTruncationWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length < st.revStream.length) &&
      (cts == st.revStream.reverse.take cts.length) &&
      ohttpChunkedNoFinalAADStreamDecrypts E nonceLen k baseNonce cts

/-- Weakened word-level Chunked OHTTP truncation game omitting the `"final"` AAD tag. -/
@[expose] noncomputable def ohttpChunkedNoFinalAADTruncationGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedNoFinalAADOracle E nonceLen validMsg k baseNonce))
      (ohttpChunkEncCodec.adapt adversary)).run ⟨true, 0, false, []⟩
  return ohttpChunkedNoFinalAADTruncationWins E nonceLen k baseNonce out st

/-- Explicit minimal 2-chunk oracle-PPT truncation adversary against
`ohttpChunkedNoFinalAADTruncationGame`: requests encryption of non-final chunk `m₀ n` and final
chunk `m₁ n`, then outputs the 1-chunk truncated prefix `some [ct₀]`. -/
@[expose] noncomputable def ohttpChunkedNoFinalAADTruncAdv
    (m₀ m₁ : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) :
    ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))) :=
  fun n _ => do
    let r₀ ← List.take (ctBound n (m₀ n).length + 1) <$>
      ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨m₀ n, false⟩)
    let _ ← List.take (ctBound n (m₁ n).length + 1) <$>
      ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨m₁ n, true⟩)
    return some [r₀.tail]

/-- `ohttpChunkedNoFinalAADTruncAdv` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_ohttpChunkedNoFinalAADTruncAdv
    {m₀ m₁ : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encOHTTPChunkStreamOpt
      (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound) := by
  realize_ppt [ohttpChunkedNoFinalAADTruncAdv]

/-- Word-level defensive truncation counterexample: when the `"final"` AAD tag is omitted,
`ohttpChunkedNoFinalAADTruncAdv` truncates a 2-chunk stream to its 1-chunk prefix and wins with
exact probability `1` for every correct cipher with `1 ≤ nonceLen n`. -/
theorem ohttpChunkedNoFinalAAD_truncation_succProb_eq_one
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ) (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hNonceLen : 1 ≤ nonceLen)
    (hNonceValid : ∀ x, x.length = nonceLen → validNonce x = true)
    (hm₀ : validMsg (m₀ n) = true) (hm₁ : validMsg (m₁ n) = true)
    (hCt : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n))
    (hCorr : E.Correct) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame E sampleKey nonceLen validMsg
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n []))) = 1 := by
  have h1lt : 1 < 2 ^ nonceLen := by
    have : 2 ^ 1 ≤ 2 ^ nonceLen := Nat.pow_le_pow_right (by omega) hNonceLen
    omega
  have h0lt : 0 < 2 ^ nonceLen := by omega
  have heval : ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame E sampleKey nonceLen validMsg
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])) = PMF.pure true := by
    simp only [ohttpChunkedNoFinalAADTruncationGame, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun baseNonce hBase => ?_
    have hBaseLen : baseNonce.length = nonceLen :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkEncCodec.runWith_adapt]
    dsimp only [ohttpChunkedNoFinalAADTruncAdv]
    have hq₀ : ohttpChunkEncCodec.decodeQuery ((), encOHTTPChunkEncQuery ⟨m₀ n, false⟩) =
        some ⟨m₀ n, false⟩ := (ohttpChunkEncCodec.decodeQuery_eq_some_iff _ _).mpr rfl
    have hq₁ : ohttpChunkEncCodec.decodeQuery ((), encOHTTPChunkEncQuery ⟨m₁ n, true⟩) =
        some ⟨m₁ n, true⟩ := (ohttpChunkEncCodec.decodeQuery_eq_some_iff _ _).mpr rfl
    simp only [runWith_norm, pmf_norm]
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hq₀]
    simp only [ohttpChunkedNoFinalAADOracle, hm₀, h0lt, Bool.not_false, Bool.and_true,
      decide_true, ↓reduceIte, pmf_norm]
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hq₁]
    simp only [hm₁, h1lt, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte, pmf_norm,
      ohttpChunkEncCodec]
    have hnv₀ : validNonce (chunkNonceWord nonceLen baseNonce 0) = true :=
      hNonceValid _ (length_chunkNonceWord hBaseLen h0lt)
    have htake₀ : List.take (ctBound n (m₀ n).length + 1)
        (encSilentOption encBits
          (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0)))) =
        encSilentOption encBits
          (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0))) :=
      take_encSilentOption_some_of_le (hCt k hk (m₀ n) [] _ hm₀ hnv₀)
    rw [htake₀]
    have htail₀ : (encSilentOption encBits
        (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0)))).tail =
        E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0) := rfl
    rw [htail₀]
    simp only [ohttpChunkedNoFinalAADTruncationWins, ohttpChunkedNoFinalAADStreamDecrypts,
      List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons, List.length_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.take_succ_cons,
      List.take_zero, beq_self_eq_true, List.zipIdx_cons, List.zipIdx_nil, List.all_cons,
      List.all_nil, Bool.and_true]
    rw [hCorr _ _ _ _]
    rfl
  simp [heval, Game.succProbability]

/-- Asymptotic consequence: omitting the `"final"` AAD check breaks streaming truncation immunity
(`¬ Negligible`) against the explicit uniform strict oracle-PPT adversary
`ohttpChunkedNoFinalAADTruncAdv`. -/
theorem not_ohttpChunkedNoFinalAAD_truncation_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    {m₀ m₁ : ℕ → List Bool}
    (hNonceLen : ∀ n, 1 ≤ nonceLen n)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hm₀ : ∀ n, validMsg n (m₀ n) = true) (hm₁ : ∀ n, validMsg n (m₁ n) = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCorr : ∀ n, (E n).Correct) :
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) := by
  have heq : (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) = fun _ => (1 : ℝ≥0) :=
    funext fun n => ohttpChunkedNoFinalAAD_truncation_succProb_eq_one (E n) (sampleKey n)
      (nonceLen n) (validMsg n) (validNonce n) ctBound m₀ m₁ n (hNonceLen n) (hNonceValid n)
      (hm₀ n) (hm₁ n) (hCt n) (hCorr n)
  rw [heq]
  exact not_negligible_const one_ne_zero

end Cslib.Crypto.Protocols.OHTTP

