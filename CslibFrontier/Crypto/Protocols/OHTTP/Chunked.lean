/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.Chunked
public import CslibFrontier.Crypto.Protocols.OHTTP.Spec
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Chunked Oblivious HTTP (`draft-ietf-ohai-chunked-ohttp`): Streaming Spec & Truncation Counterexample

This module formalizes **Chunked Oblivious HTTP Messages** (T. Pauly and M. Thomson,
`draft-ietf-ohai-chunked-ohttp`, locator not verified) by instantiating the Layer-A streaming AEAD
engine of `CslibFrontier.Crypto.Protocols.AEAD.Chunked` on top of
`CslibFrontier.Crypto.Protocols.OHTTP.Spec`:

1. **Counter-XOR nonce and finality-AAD framing (`chunkNonceTotal`, `chunkAAD`,
   `chunkedOHTTPConfig`):**
   * Chunk `i` (`0 ≤ i < 2 ^ (8 * Nn) - 1`) uses nonce `aead_nonce ⊕ I2OSP(i, Nn)` (reusing
     `HPKE.computeNonce`), non-final AAD `""`, and final-chunk AAD `"final"`.
   * Proves strict per-chunk nonce injectivity (`chunkNonceTotal_injective`), finality AAD
     injectivity (`chunkAAD_injective`), `AEAD.ChunkConfig.FramingInjective`
     (`chunkedOHTTPConfig_framingInjective`), and cross-message single-stream nonce injectivity
     (`chunkedOHTTPConfig_crossMsgNonceInjective`).
2. **Exact Chunked OHTTP request and response encapsulation/decapsulation:**
   * `encapsulateChunkedRequest` / `decapsulateChunkedRequest` using
     `chunkedRequestInfo hdr.toBytes = "message/bhttp chunked request\0" || hdr` and HPKE Base
     context encryption, together with `sealHPKEChunks_eq_chunkEncrypt` proving exact byte-for-byte
     agreement between sequential `HPKEContext.seal` calls and `AEAD.chunkEncrypt` under
     `chunkedOHTTPConfig`.
   * `encapsulateChunkedResponse` / `decapsulateChunkedResponse` deriving `(aead_key, aead_nonce)`
     via `deriveResponseKeys` under `"message/bhttp chunked response"` and encrypting/decrypting
     chunks via `AEAD.chunkEncrypt` / `AEAD.chunkDecrypt`.
   * Full honest-run round-trip correctness (`chunkedOHTTP_request_roundTrip`,
     `chunkedOHTTP_response_roundTrip`, `chunkedOHTTP_roundTrip`).
3. **Positive single-stream AEAD-layer truncation & integrity bounds (OAE2-style):**
   * `chunkedOHTTP_forged_last_chunk_of_truncation`: any proper non-empty prefix
     `(chunkEncrypt ...).take m` (`0 < m < chunks.length`) that decrypts under `chunkedOHTTPConfig`
     yields an explicit fresh single-chunk AEAD forgery at index `m - 1` under AAD `"final"`.
   * `succProbability_chunkCIExperiment_chunkedOHTTP_le` and
     `eval_chunkCPAExperiment_chunkedOHTTP_eq`: 1-to-1 concrete single-stream INT-CTXT and IND-CPA
     reductions directly via `CslibFrontier.Crypto.Protocols.AEAD.Chunked`.
4. **Explicit minimal defensive truncation counterexample (`chunkedOHTTPConfigNoFinalAAD`):**
   * `noFinalAAD_truncation_decrypts`: dropping the `"final"` AAD tag (setting `ad := fun _ _ => []`
     while keeping the counter-XOR nonce schedule `aead_nonce ⊕ I2OSP(i, Nn)` intact) allows an
     active network adversary to truncate ANY valid multi-chunk ciphertext stream at ANY proper
     non-empty prefix `0 < m < chunks.length` and deterministically pass decryption, recovering
     `some (chunks.take m)` for every correct `NonceCipher`.
   * `truncationPrefixAdversary` and `succProbability_chunkCIExperiment_noFinalAAD_eq_one`: an
     explicit 1-query active truncation adversary wins `AEAD.chunkCIExperiment` with exact
     probability `1` when the `"final"` AAD check is omitted.

Word-level asymptotic single-stream AEAD-layer (OAE2-style) confidentiality and finalized-stream
truncation-integrity theorems with `IsOraclePPT` certificates live in
`CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceTotal`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAAD`, `Cslib.Crypto.Protocols.OHTTP.chunkMaxChunks`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTPConfig`: Chunked OHTTP streaming AEAD framing.
* `Cslib.Crypto.Protocols.OHTTP.EncapsulatedChunkedRequest`,
  `Cslib.Crypto.Protocols.OHTTP.EncapsulatedChunkedResponse`,
  `Cslib.Crypto.Protocols.OHTTP.sealHPKEChunks`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateChunkedRequest`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateChunkedRequest`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateChunkedResponse`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateChunkedResponse`: Chunked OHTTP request/response APIs.
* `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTPConfigNoFinalAAD`,
  `Cslib.Crypto.Protocols.OHTTP.truncationPrefixAdversary`: weakened no-`"final"`-AAD framing and
  explicit 1-query truncation counterexample adversary.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceTotal_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAAD_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTPConfig_framingInjective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTPConfig_crossMsgNonceInjective`:
  counter-XOR nonce injectivity and finality-AAD framing separation.
* `Cslib.Crypto.Protocols.OHTTP.sealHPKEChunks_eq_chunkEncrypt`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTP_request_roundTrip`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTP_response_roundTrip`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTP_roundTrip`:
  sequential HPKE-context equivalence and Chunked OHTTP round-trip correctness.
* `Cslib.Crypto.Protocols.OHTTP.chunkedOHTTP_forged_last_chunk_of_truncation`,
  `Cslib.Crypto.Protocols.OHTTP.succProbability_chunkCIExperiment_chunkedOHTTP_le`,
  `Cslib.Crypto.Protocols.OHTTP.eval_chunkCPAExperiment_chunkedOHTTP_eq`:
  positive streaming truncation forgery extraction and concrete single-stream INT-CTXT / IND-CPA
  reductions.
* `Cslib.Crypto.Protocols.OHTTP.noFinalAAD_truncation_decrypts`,
  `Cslib.Crypto.Protocols.OHTTP.succProbability_chunkCIExperiment_noFinalAAD_eq_one`:
  defensive truncation counterexample proving probability-1 prefix truncation when `"final"` AAD
  is omitted.

## References

* T. Pauly and M. Thomson, *Chunked Oblivious HTTP Messages*, IETF Internet-Draft
  `draft-ietf-ohai-chunked-ohttp` (locator not verified).
* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.3–4.4
  (locator not verified).
* V. T. Hoang, R. Reyhanitabar, P. Rogaway, and D. Vizár, *Online Authenticated-Encryption and its
  Nonce-Reuse Misuse-Resistance*, CRYPTO 2015 (OAE2-style streaming framing; locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.5 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.AEAD
open Cslib.Crypto.NonceCipher (Forgery)

/-! ### 1. Chunked OHTTP counter-XOR nonce and `"final"` AAD framing -/

/-- Totalized per-chunk nonce `aead_nonce ⊕ I2OSP(i, Nn)` (`draft-ietf-ohai-chunked-ohttp`,
locator not verified) for `AEAD.ChunkConfig`, delegating directly to RFC 9180 `HPKE.computeNonce`
and returning `[]` outside `idx < 2 ^ (8 * nN)`. -/
@[expose] def chunkNonceTotal (nN : ℕ) (baseNonce : List Byte) (idx : ℕ) : List Byte :=
  (computeNonce nN baseNonce idx).getD []

/-- Chunked OHTTP per-chunk AAD (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
`""` (`[]`) for non-final chunks and `"final"` (`chunkFinalAAD`) for the final chunk. -/
@[expose] def chunkAAD (isFinal : Bool) : List Byte :=
  if isFinal then chunkFinalAAD else []

/-- Maximum number of chunks allowed in one Chunked OHTTP stream (`2 ^ (8 * Nn) - 1`, matching
the RFC 9180 HPKE sequence limit). -/
@[expose] def chunkMaxChunks (nN : ℕ) : ℕ :=
  2 ^ (8 * nN) - 1

/-- Non-final chunks use empty AAD `[]`. -/
@[simp, scoped grind =] theorem chunkAAD_false : chunkAAD false = [] := rfl

/-- Final chunks use AAD `"final"`. -/
@[simp, scoped grind =] theorem chunkAAD_true : chunkAAD true = chunkFinalAAD := rfl

/-- `chunkAAD` is injective (`"" ≠ "final"`). -/
theorem chunkAAD_injective : Function.Injective chunkAAD := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · simp [chunkAAD, chunkFinalAAD, asciiBytes] at h
  · simp [chunkAAD, chunkFinalAAD, asciiBytes] at h
  · rfl

/-- Whenever `idx < 2 ^ (8 * nN)`, `computeNonce nN baseNonce idx` equals
`some (chunkNonceTotal nN baseNonce idx)`. -/
theorem computeNonce_eq_some_chunkNonceTotal {nN : ℕ} {baseNonce : List Byte} {idx : ℕ}
    (h : idx < 2 ^ (8 * nN)) :
    computeNonce nN baseNonce idx = some (chunkNonceTotal nN baseNonce idx) := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
    ((computeNonce_isSome_iff (nN := nN) (baseNonce := baseNonce)).mpr h)
  simp [chunkNonceTotal, hbs]

/-- At chunk `0`, `chunkNonceTotal nN baseNonce 0 = baseNonce` whenever `baseNonce.length ≤ nN`. -/
@[scoped grind =] theorem chunkNonceTotal_zero {nN : ℕ} {baseNonce : List Byte}
    (hlen : baseNonce.length ≤ nN) :
    chunkNonceTotal nN baseNonce 0 = baseNonce := by
  simp [chunkNonceTotal, computeNonce_zero hlen]

/-- Every in-range `chunkNonceTotal` has exact length `nN` whenever `baseNonce.length = nN`. -/
@[scoped grind =] theorem length_chunkNonceTotal {nN : ℕ} {baseNonce : List Byte} {idx : ℕ}
    (hlen : baseNonce.length = nN) (hidx : idx < 2 ^ (8 * nN)) :
    (chunkNonceTotal nN baseNonce idx).length = nN := by
  have his : (i2osp nN idx).isSome := by
    rw [i2osp_isSome_iff, show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]]
    exact hidx
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his
  simp [chunkNonceTotal, computeNonce, hb, hlen, i2osp_length hb]

/-- Strict injectivity of `chunkNonceTotal` on `idx < 2 ^ (8 * nN)` whenever
`nN ≤ baseNonce.length`. -/
theorem chunkNonceTotal_injective {nN : ℕ} {baseNonce : List Byte} (hlen : nN ≤ baseNonce.length)
    {i₁ i₂ : ℕ} (h₁ : i₁ < 2 ^ (8 * nN)) (h₂ : i₂ < 2 ^ (8 * nN))
    (heq : chunkNonceTotal nN baseNonce i₁ = chunkNonceTotal nN baseNonce i₂) :
    i₁ = i₂ := by
  apply computeNonce_injective hlen h₁ h₂
  rw [computeNonce_eq_some_chunkNonceTotal h₁, computeNonce_eq_some_chunkNonceTotal h₂, heq]

/-- Layer-A `AEAD.ChunkConfig` for Chunked OHTTP (`draft-ietf-ohai-chunked-ohttp`, locator not
verified): counter-XOR nonces `aead_nonce ⊕ I2OSP(i, Nn)`, non-final AAD `""`, final AAD `"final"`,
and stream length cap `2 ^ (8 * nN) - 1`. -/
@[expose] def chunkedOHTTPConfig (nN : ℕ) (baseNonce : List Byte) :
    ChunkConfig (List Byte) (List Byte) (List Byte) where
  nonce i _ := chunkNonceTotal nN baseNonce i
  ad _ isFinal := chunkAAD isFinal
  validChunk _ _ _ := true
  maxChunks := chunkMaxChunks nN

/-- **Chunked OHTTP framing separation:** whenever `nN ≤ baseNonce.length`,
`(i, isFinal) ↦ (aead_nonce ⊕ I2OSP(i, Nn), chunkAAD isFinal)` is `FramingInjective`. -/
theorem chunkedOHTTPConfig_framingInjective {nN : ℕ} {baseNonce : List Byte}
    (hlen : nN ≤ baseNonce.length) :
    (chunkedOHTTPConfig nN baseNonce).FramingInjective := by
  intro i₁ i₂ b₁ b₂ hi₁ hi₂ hn ha
  have hlt₁ : i₁ < 2 ^ (8 * nN) := lt_of_lt_of_le hi₁ (Nat.sub_le _ _)
  have hlt₂ : i₂ < 2 ^ (8 * nN) := lt_of_lt_of_le hi₂ (Nat.sub_le _ _)
  exact ⟨chunkNonceTotal_injective hlen hlt₁ hlt₂ hn, chunkAAD_injective ha⟩

/-- Single-stream Chunked OHTTP satisfies `MultiChunkConfig.CrossMsgNonceInjective` whenever
`nN ≤ baseNonce.length`. -/
theorem chunkedOHTTPConfig_crossMsgNonceInjective {nN : ℕ} {baseNonce : List Byte}
    (hlen : nN ≤ baseNonce.length) :
    (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce)).CrossMsgNonceInjective := by
  refine MultiChunkConfig.single_crossMsgNonceInjective fun i₁ i₂ _ _ hi₁ hi₂ hn => ?_
  exact chunkNonceTotal_injective hlen
    (lt_of_lt_of_le hi₁ (Nat.sub_le _ _)) (lt_of_lt_of_le hi₂ (Nat.sub_le _ _)) hn

/-! ### 2. Chunked OHTTP request and response encapsulation/decapsulation -/

/-- Encapsulated Chunked OHTTP request record (`header`, `enc`, and encrypted `chunks`). -/
structure EncapsulatedChunkedRequest where
  /-- 7-byte OHTTP header `hdr`. -/
  header : List Byte
  /-- Ephemeral HPKE KEM encapsulated key `enc`. -/
  enc : List Byte
  /-- Sequence of AEAD-encrypted request chunks (final chunk authenticated with AAD `"final"`). -/
  chunks : List (List Byte)
  deriving DecidableEq

/-- Encapsulated Chunked OHTTP response record (`responseNonce` and encrypted `chunks`). -/
structure EncapsulatedChunkedResponse where
  /-- Random gateway `response_nonce` of length `max(Nk, Nn)`. -/
  responseNonce : List Byte
  /-- Sequence of AEAD-encrypted response chunks (final chunk authenticated with AAD `"final"`). -/
  chunks : List (List Byte)
  deriving DecidableEq

/-- Seal a non-empty chunk list sequentially through `HPKEContext.seal`, tagging only the final
chunk with AAD `"final"` (`draft-ietf-ohai-chunked-ohttp`, locator not verified). -/
@[expose] def sealHPKEChunks (suite : HPKESuiteParams) :
    HPKEContext → List (List Byte) → Option (List (List Byte) × HPKEContext)
  | _, [] => none
  | ctx, [m] => do
    let (ct, ctx') ← ctx.seal suite (chunkAAD true) m
    return ([ct], ctx')
  | ctx, m :: m' :: rest => do
    let (ct, ctx₁) ← ctx.seal suite (chunkAAD false) m
    let (cts, ctxFinal) ← sealHPKEChunks suite ctx₁ (m' :: rest)
    return (ct :: cts, ctxFinal)

private theorem sealHPKEChunks_eq_mapIdx (suite : HPKESuiteParams)
    (chunks : List (List Byte)) (ctx : HPKEContext) (hne : chunks ≠ [])
    (hbound : ctx.seq + chunks.length ≤ chunkMaxChunks suite.nN) :
    sealHPKEChunks suite ctx chunks =
      some (chunks.mapIdx fun i m =>
          suite.aead.encrypt ctx.key m (chunkAAD (i + 1 == chunks.length))
            (chunkNonceTotal suite.nN ctx.baseNonce (ctx.seq + i)),
        { ctx with seq := ctx.seq + chunks.length }) := by
  induction chunks generalizing ctx with
  | nil => exact absurd rfl hne
  | cons m tl ih =>
    cases tl with
    | nil =>
      have hseq : ctx.seq < 2 ^ (8 * suite.nN) - 1 := by
        dsimp only [chunkMaxChunks] at hbound; simp at hbound; omega
      have hlt : ctx.seq < 2 ^ (8 * suite.nN) := lt_of_lt_of_le hseq (Nat.sub_le _ _)
      simp only [sealHPKEChunks, HPKEContext.seal, hseq, ↓reduceIte,
        computeNonce_eq_some_chunkNonceTotal hlt, Option.map_some, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some, List.mapIdx_cons, List.mapIdx_nil, Nat.add_zero,
        List.length_singleton, beq_self_eq_true]
    | cons m' rest =>
      have hseq : ctx.seq < 2 ^ (8 * suite.nN) - 1 := by
        dsimp only [chunkMaxChunks] at hbound; simp at hbound; omega
      have hlt : ctx.seq < 2 ^ (8 * suite.nN) := lt_of_lt_of_le hseq (Nat.sub_le _ _)
      have hbound' : ctx.seq + 1 + (m' :: rest).length ≤ chunkMaxChunks suite.nN := by
        simp at hbound ⊢; omega
      have hrec := ih { ctx with seq := ctx.seq + 1 } (by simp) hbound'
      simp only [sealHPKEChunks, HPKEContext.seal, hseq, ↓reduceIte,
        computeNonce_eq_some_chunkNonceTotal hlt, Option.map_some, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some, hrec, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · refine List.ext_getElem (by simp) fun i hi _ => ?_
        cases i with
        | zero =>
          simp [List.length_cons]
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_mapIdx, List.length_cons,
            Nat.add_assoc, Nat.add_comm 1 j]
          have hfin : (j + 1 == rest.length + 1) = (j + 1 + 1 == rest.length + 1 + 1) := by
            by_cases h : j + 1 = rest.length + 1 <;> simp [h]
          simp [hfin]
      · simp [Nat.add_assoc, Nat.add_comm 1]

/-- **Sequential `HPKEContext.seal` equals `AEAD.chunkEncrypt`:** starting from a fresh HPKE context
(`ctx.seq = 0`), sealing a non-empty chunk list of length `≤ chunkMaxChunks suite.nN` produces the
exact ciphertext list `AEAD.chunkEncrypt suite.aead (chunkedOHTTPConfig suite.nN ctx.baseNonce)
ctx.key chunks` while preserving `ctx.exporterSecret`. -/
theorem sealHPKEChunks_eq_chunkEncrypt (suite : HPKESuiteParams) (ctx : HPKEContext)
    (chunks : List (List Byte)) (hseq : ctx.seq = 0) (hne : chunks ≠ [])
    (hle : chunks.length ≤ chunkMaxChunks suite.nN) :
    sealHPKEChunks suite ctx chunks =
      some (chunkEncrypt suite.aead (chunkedOHTTPConfig suite.nN ctx.baseNonce) ctx.key chunks,
        { ctx with seq := chunks.length }) := by
  have haux := sealHPKEChunks_eq_mapIdx suite chunks ctx hne (by simpa [hseq] using hle)
  simpa only [hseq, Nat.zero_add, chunkEncrypt, chunkedOHTTPConfig] using haux

/-- Chunked OHTTP request encapsulation (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
derives the HPKE Base sender context under `chunkedRequestInfo hdr.toBytes`, checks non-emptiness
and the `chunkMaxChunks` limit, and seals all chunks via `sealHPKEChunks`. -/
@[expose] def encapsulateChunkedRequest {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (hdr : OHTTPHeader)
    (pkR : List Byte) (chunks : List (List Byte)) (skE : (ZMod q)ˣ) :
    Option (EncapsulatedChunkedRequest × HPKEContext) := do
  let hdrBytes := hdr.toBytes
  let (enc, ctx) ← setupBaseS dhkem suite pkR (chunkedRequestInfo hdrBytes) skE
  let (cts, ctx') ← sealHPKEChunks suite ctx chunks
  return (⟨hdrBytes, enc, cts⟩, ctx')

/-- Chunked OHTTP request decapsulation (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
verifies `req.header`, sets up the HPKE Base receiver context under `chunkedRequestInfo`, and
decrypts the ciphertext chunk list via `AEAD.chunkDecrypt` under `chunkedOHTTPConfig`. -/
@[expose] def decapsulateChunkedRequest {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (expectedHdr : OHTTPHeader)
    (skR : (ZMod q)ˣ) (req : EncapsulatedChunkedRequest) :
    Option (List (List Byte) × HPKEContext) :=
  if req.header == expectedHdr.toBytes then do
    let ctx ← setupBaseR dhkem suite req.enc skR (chunkedRequestInfo req.header)
    let pts ← chunkDecrypt suite.aead (chunkedOHTTPConfig suite.nN ctx.baseNonce) ctx.key req.chunks
    return (pts, { ctx with seq := req.chunks.length })
  else
    none

/-- Chunked OHTTP response encapsulation (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
derives `(aead_key, aead_nonce)` under `chunkedResponseLabel` and encrypts a valid chunk list via
`AEAD.chunkEncrypt` under `chunkedOHTTPConfig`. -/
@[expose] def encapsulateChunkedResponse (suite : HPKESuiteParams) (ctx : HPKEContext)
    (enc responseNonce : List Byte) (chunks : List (List Byte)) :
    Option EncapsulatedChunkedResponse := do
  let keys ← deriveResponseKeys suite ctx enc responseNonce chunkedResponseLabel
  let cfg := chunkedOHTTPConfig suite.nN keys.aeadNonce
  if cfg.validChunks chunks then
    return ⟨responseNonce, chunkEncrypt suite.aead cfg keys.aeadKey chunks⟩
  else
    none

/-- Chunked OHTTP response decapsulation (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
derives `(aead_key, aead_nonce)` under `chunkedResponseLabel` and decrypts `resp.chunks` via
`AEAD.chunkDecrypt` under `chunkedOHTTPConfig`. -/
@[expose] def decapsulateChunkedResponse (suite : HPKESuiteParams) (ctx : HPKEContext)
    (enc : List Byte) (resp : EncapsulatedChunkedResponse) : Option (List (List Byte)) := do
  let keys ← deriveResponseKeys suite ctx enc resp.responseNonce chunkedResponseLabel
  chunkDecrypt suite.aead (chunkedOHTTPConfig suite.nN keys.aeadNonce) keys.aeadKey resp.chunks

/-- **Chunked OHTTP request round-trip correctness:** for any non-empty chunk list within
`chunkMaxChunks suite.nN`, `encapsulateChunkedRequest` succeeds and `decapsulateChunkedRequest`
recovers both the exact plaintext chunks and the identical HPKE context (with identical
`exporterSecret`). -/
theorem chunkedOHTTP_request_roundTrip {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct)
    (hdr : OHTTPHeader) (skR skE : (ZMod q)ˣ) (chunks : List (List Byte))
    (hne : chunks ≠ []) (hle : chunks.length ≤ chunkMaxChunks suite.nN) :
    ∃ req ctx,
      encapsulateChunkedRequest dhkem suite hdr (dhkem.pkOfSk skR) chunks skE = some (req, ctx) ∧
        decapsulateChunkedRequest dhkem suite hdr skR req = some (chunks, ctx) := by
  obtain ⟨out, henc, hdec⟩ := dhkem_decap_encap dhkem hg skR skE
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
    (show (keySchedule suite .modeBase out.sharedSecret
        (chunkedRequestInfo hdr.toBytes) [] []).isSome
      by simp [keySchedule, verifyPSKInputs])
  let ctx0 := HPKEContext.ofKeySchedule ks
  have hseal := sealHPKEChunks_eq_chunkEncrypt suite ctx0 chunks rfl hne hle
  have hvalid : (chunkedOHTTPConfig suite.nN ctx0.baseNonce).validChunks chunks = true := by
    rw [ChunkConfig.validChunks_eq_true]
    exact ⟨hne, hle, fun _ _ => rfl⟩
  have hopen := chunkDecrypt_chunkEncrypt hAead (chunkedOHTTPConfig suite.nN ctx0.baseNonce)
    ctx0.key hvalid
  refine ⟨⟨hdr.toBytes, out.enc,
      chunkEncrypt suite.aead (chunkedOHTTPConfig suite.nN ctx0.baseNonce) ctx0.key chunks⟩,
    { ctx0 with seq := chunks.length }, ?_, ?_⟩
  · simp only [encapsulateChunkedRequest, setupBaseS, Option.bind_eq_bind, Option.pure_def,
      henc, hks, hseal, ctx0, Option.bind_some]
  · simp only [decapsulateChunkedRequest, beq_self_eq_true, ↓reduceIte, setupBaseR,
      Option.bind_eq_bind, Option.pure_def, hdec, hks, ctx0, hopen, length_chunkEncrypt,
      Option.bind_some]

/-- **Chunked OHTTP response round-trip correctness:** whenever `suite.aead.Correct`,
`responseNonce.length = max(Nk, Nn)`, and `chunks` is non-empty with length `≤ chunkMaxChunks`,
`encapsulateChunkedResponse` succeeds and `decapsulateChunkedResponse` recovers `some chunks`. -/
theorem chunkedOHTTP_response_roundTrip (suite : HPKESuiteParams) (hAead : suite.aead.Correct)
    (ctx : HPKEContext) (enc responseNonce : List Byte) (chunks : List (List Byte))
    (hrn : responseNonce.length = responseSecretLen suite)
    (hne : chunks ≠ []) (hle : chunks.length ≤ chunkMaxChunks suite.nN) :
    ∃ resp,
      encapsulateChunkedResponse suite ctx enc responseNonce chunks = some resp ∧
        decapsulateChunkedResponse suite ctx enc resp = some chunks := by
  obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.mp
    ((deriveResponseKeys_isSome_iff suite ctx enc responseNonce chunkedResponseLabel).mpr hrn)
  have hvalid : (chunkedOHTTPConfig suite.nN keys.aeadNonce).validChunks chunks = true := by
    rw [ChunkConfig.validChunks_eq_true]
    exact ⟨hne, hle, fun _ _ => rfl⟩
  refine ⟨⟨responseNonce,
      chunkEncrypt suite.aead (chunkedOHTTPConfig suite.nN keys.aeadNonce) keys.aeadKey chunks⟩,
    ?_, ?_⟩
  · simp only [encapsulateChunkedResponse, Option.bind_eq_bind, Option.pure_def, hkeys, hvalid,
      ↓reduceIte, Option.bind_some]
  · simp only [decapsulateChunkedResponse, Option.bind_eq_bind, hkeys, Option.bind_some,
      chunkDecrypt_chunkEncrypt hAead (chunkedOHTTPConfig suite.nN keys.aeadNonce)
        keys.aeadKey hvalid]

/-- **End-to-end Chunked OHTTP Client–Gateway round-trip correctness.** -/
theorem chunkedOHTTP_roundTrip {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct)
    (hdr : OHTTPHeader) (skR skE : (ZMod q)ˣ)
    (reqChunks : List (List Byte)) (responseNonce : List Byte) (respChunks : List (List Byte))
    (hReqNe : reqChunks ≠ []) (hReqLe : reqChunks.length ≤ chunkMaxChunks suite.nN)
    (hrn : responseNonce.length = responseSecretLen suite)
    (hRespNe : respChunks ≠ []) (hRespLe : respChunks.length ≤ chunkMaxChunks suite.nN) :
    ∃ req ctx resp,
      encapsulateChunkedRequest dhkem suite hdr (dhkem.pkOfSk skR) reqChunks skE = some (req, ctx) ∧
        decapsulateChunkedRequest dhkem suite hdr skR req = some (reqChunks, ctx) ∧
        encapsulateChunkedResponse suite ctx req.enc responseNonce respChunks = some resp ∧
        decapsulateChunkedResponse suite ctx req.enc resp = some respChunks := by
  obtain ⟨req, ctx, hEncReq, hDecReq⟩ :=
    chunkedOHTTP_request_roundTrip dhkem suite hg hAead hdr skR skE reqChunks hReqNe hReqLe
  obtain ⟨resp, hEncResp, hDecResp⟩ :=
    chunkedOHTTP_response_roundTrip suite hAead ctx req.enc responseNonce respChunks hrn
      hRespNe hRespLe
  exact ⟨req, ctx, resp, hEncReq, hDecReq, hEncResp, hDecResp⟩

/-! ### 3. Positive Chunked OHTTP truncation forgery & single-stream concrete reductions -/

/-- **Chunked OHTTP final-chunk truncation forgery:** if an active network adversary truncates an
honest Chunked OHTTP ciphertext stream to any proper non-empty prefix `0 < m < chunks.length` and
the truncated stream passes `chunkDecrypt` under `chunkedOHTTPConfig`, then chunk `m - 1` under
AAD `"final"` is strictly absent from the honest encryption records and decrypts under `E` (a fresh
single-chunk AEAD forgery). -/
theorem chunkedOHTTP_forged_last_chunk_of_truncation
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    {nN : ℕ} {baseNonce : List Byte} (hlen : nN ≤ baseNonce.length)
    {k : List Byte} {chunks : List (List Byte)} (hchunks : chunks.length ≤ chunkMaxChunks nN)
    {m : ℕ} (hm0 : 0 < m) (hmlt : m < chunks.length) {ms' : List (List Byte)}
    (hdec : chunkDecrypt E (chunkedOHTTPConfig nN baseNonce) k
      ((chunkEncrypt E (chunkedOHTTPConfig nN baseNonce) k chunks).take m) = some ms') :
    let cfg := chunkedOHTTPConfig nN baseNonce
    let cs := chunkEncrypt E cfg k chunks
    (⟨cs[m - 1]'(by rw [length_chunkEncrypt]; omega), chunkFinalAAD,
        chunkNonceTotal nN baseNonce (m - 1)⟩ : Forgery (List Byte) (List Byte) (List Byte)) ∉
        chunkRecords E cfg k chunks ∧
      E.decrypt k (cs[m - 1]'(by rw [length_chunkEncrypt]; omega))
        chunkFinalAAD (chunkNonceTotal nN baseNonce (m - 1)) = ms'[m - 1]? :=
  forged_last_chunk_of_truncation (chunkedOHTTPConfig_framingInjective hlen) hchunks hm0 hmlt hdec

/-- **Concrete single-stream Chunked OHTTP INT-CTXT reduction (reordering, duplication, extension,
and prefix truncation):** for any fixed `baseNonce` of length `nN`, the forgery probability of any
adversary in `AEAD.chunkCIExperiment` under `chunkedOHTTPConfig` is bounded 1-to-1 by the
single-chunk forgery probability of `AEAD.chunkCIToSingleCI` in `E.intCtxtExperiment`. -/
theorem succProbability_chunkCIExperiment_chunkedOHTTP_le
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (sampleKey : ProbComp (List Byte)) {nN : ℕ} {baseNonce : List Byte}
    (hlen : baseNonce.length = nN)
    (adversary : ProbOracleComp
      (fun _ : ChunkCIQuery Unit (List Byte) => Option (List (List Byte)))
      (Option (ChunkCiphertext Unit (List Byte)))) :
    Game.succProbability (ProbComp.eval (chunkCIExperiment E sampleKey
        (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce)) adversary)) ≤
      Game.succProbability (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true)
        (fun n => decide (n.length = nN))
        (chunkCIToSingleCI (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce))
          adversary))) :=
  Game.succProbability_mono <|
    eval_chunkCIExperiment_true_le_of_framingInjective
      (chunkedOHTTPConfig_crossMsgNonceInjective hlen.symm.le)
      (fun _ _ => chunkedOHTTPConfig_framingInjective hlen.symm.le)
      (fun _ _ _ hi _ => decide_eq_true (length_chunkNonceTotal hlen
        (lt_of_lt_of_le hi (Nat.sub_le _ _))))
      adversary

/-- **Concrete single-stream Chunked OHTTP IND-CPA reduction:** exact distribution identity
reducing Chunked OHTTP left-or-right streaming IND-CPA to `NonceCipher.cpaExperiment`. -/
theorem eval_chunkCPAExperiment_chunkedOHTTP_eq
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (sampleKey : ProbComp (List Byte)) {nN : ℕ} {baseNonce : List Byte}
    (hlen : baseNonce.length = nN) (valid : List Byte → List Byte → Bool)
    (adversary : ProbOracleComp
      (fun _ : ChunkCPAQuery Unit (List Byte) => Option (List (List Byte))) Bool)
    (b : Bool) :
    ProbComp.eval (chunkCPAExperiment E sampleKey
        (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce)) valid adversary b) =
      ProbComp.eval (E.cpaExperiment sampleKey valid (fun n => decide (n.length = nN))
        (chunkCPAToSingleCPA (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce))
          valid adversary) b) :=
  eval_chunkCPAExperiment_eq_cpaExperiment E sampleKey
    (MultiChunkConfig.single (chunkedOHTTPConfig nN baseNonce)) valid
    (fun n => decide (n.length = nN))
    (chunkedOHTTPConfig_crossMsgNonceInjective hlen.symm.le)
    (fun _ _ _ hi _ => decide_eq_true (length_chunkNonceTotal hlen
      (lt_of_lt_of_le hi (Nat.sub_le _ _))))
    adversary b

/-! ### 4. Defensive truncation counterexample when `"final"` AAD is omitted -/

/-- Weakened Chunked OHTTP framing that keeps the counter-XOR nonce schedule
`aead_nonce ⊕ I2OSP(i, Nn)` intact but **omits the `"final"` AAD tag** (`ad := fun _ _ => []`). -/
@[expose] def chunkedOHTTPConfigNoFinalAAD (nN : ℕ) (baseNonce : List Byte) :
    ChunkConfig (List Byte) (List Byte) (List Byte) where
  nonce i _ := chunkNonceTotal nN baseNonce i
  ad _ _ := []
  validChunk _ _ _ := true
  maxChunks := chunkMaxChunks nN

/-- **Defensive truncation counterexample (deterministic):** omitting the `"final"` AAD tag allows
an active network adversary to truncate ANY honestly encrypted multi-chunk stream `chunks` at ANY
proper non-empty prefix `0 < m < chunks.length` and deterministically pass `chunkDecrypt`,
silently delivering the truncated plaintext `chunks.take m` for EVERY correct AEAD cipher `E`. -/
theorem noFinalAAD_truncation_decrypts
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (hE : E.Correct) (nN : ℕ) (baseNonce k : List Byte) (chunks : List (List Byte))
    (hle : chunks.length ≤ chunkMaxChunks nN) {m : ℕ} (hm0 : 0 < m) (hmlt : m < chunks.length) :
    let cfg := chunkedOHTTPConfigNoFinalAAD nN baseNonce
    chunkDecrypt E cfg k ((chunkEncrypt E cfg k chunks).take m) = some (chunks.take m) := by
  intro cfg
  have htakeLen : ((chunkEncrypt E cfg k chunks).take m).length = m := by
    simp [List.length_take, Nat.min_eq_left hmlt.le]
  rw [chunkDecrypt_eq_some_iff]
  refine ⟨fun hnil => by
      have h0 := congrArg List.length hnil
      rw [htakeLen, List.length_nil] at h0; omega,
    by rw [htakeLen]; exact le_trans hmlt.le hle,
    by rw [htakeLen, List.length_take, Nat.min_eq_left hmlt.le],
    fun i hi => ?_⟩
  have him : i < m := htakeLen ▸ hi
  have hich : i < chunks.length := lt_trans him hmlt
  rw [List.getElem?_eq_getElem (by rw [List.length_take, Nat.min_eq_left hmlt.le]; exact him),
    List.getElem_take, List.getElem_take, getElem_chunkEncrypt, chunkDecryptAt_eq_some_iff]
  refine ⟨lt_of_lt_of_le hich hle, ?_, rfl⟩
  simpa only [cfg, chunkedOHTTPConfigNoFinalAAD] using
    hE k chunks[i] [] (chunkNonceTotal nN baseNonce i)

/-- Explicit 1-query active network truncation adversary against `chunkCIExperiment`: queries a
2-chunk stream `[m₀, m₁]` and outputs its 1-chunk truncated prefix `[c₀]`. -/
@[expose] def truncationPrefixAdversary (m₀ m₁ : List Byte) :
    ProbOracleComp (fun _ : ChunkCIQuery Unit (List Byte) => Option (List (List Byte)))
      (Option (ChunkCiphertext Unit (List Byte))) := do
  match ← ProbOracleComp.query ⟨[m₀, m₁], ()⟩ with
  | some cs => return some ⟨(), cs.take 1⟩
  | none => return none

/-- **Defensive truncation counterexample (game-level, probability `1`):** whenever `E.Correct` and
`1 ≤ nN` (so `2 ≤ chunkMaxChunks nN`), `truncationPrefixAdversary` wins the chunked integrity game
`AEAD.chunkCIExperiment` against `chunkedOHTTPConfigNoFinalAAD` with **exact probability `1`**. -/
theorem succProbability_chunkCIExperiment_noFinalAAD_eq_one
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (hE : E.Correct) (sampleKey : ProbComp (List Byte)) {nN : ℕ} (hnN : 1 ≤ nN)
    (baseNonce m₀ m₁ : List Byte) :
    Game.succProbability (ProbComp.eval (chunkCIExperiment E sampleKey
      (MultiChunkConfig.single (chunkedOHTTPConfigNoFinalAAD nN baseNonce))
      (truncationPrefixAdversary m₀ m₁))) = 1 := by
  have hmax : 2 ≤ chunkMaxChunks nN := by
    have hpow : 256 ≤ 2 ^ (8 * nN) := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ (8 * nN) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [chunkMaxChunks]
    omega
  have hvalid : (chunkedOHTTPConfigNoFinalAAD nN baseNonce).validChunks [m₀, m₁] = true := by
    rw [ChunkConfig.validChunks_eq_true]
    exact ⟨by simp, by simpa [chunkedOHTTPConfigNoFinalAAD] using hmax, fun _ _ => rfl⟩
  have hstep : ∀ k : List Byte,
      ProbComp.eval (chunkCIOracle E
        (MultiChunkConfig.single (chunkedOHTTPConfigNoFinalAAD nN baseNonce)) k
        ⟨[m₀, m₁], ()⟩ ⟨true, [], []⟩) =
      PMF.pure
        (some (chunkEncrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k [m₀, m₁]),
          ⟨true, [()],
            [⟨(), chunkEncrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k [m₀, m₁]⟩]⟩) := by
    intro k
    simp [chunkCIOracle, MultiChunkConfig.single, hvalid]
  have hneTake : ∀ k : List Byte,
      (⟨(), (chunkEncrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k [m₀, m₁]).take 1⟩ :
        ChunkCiphertext Unit (List Byte)) ≠
      ⟨(), chunkEncrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k [m₀, m₁]⟩ := by
    intro k h
    have hlen := congrArg (fun x : ChunkCiphertext Unit (List Byte) => x.chunks.length) h
    simp [List.length_take] at hlen
  have hdecTake : ∀ k : List Byte,
      (chunkDecrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k
        ((chunkEncrypt E (chunkedOHTTPConfigNoFinalAAD nN baseNonce) k [m₀, m₁]).take 1)).isSome =
      true := by
    intro k
    rw [noFinalAAD_truncation_decrypts E hE nN baseNonce k [m₀, m₁] (by simpa using hmax)
      (by omega) (by simp)]
    rfl
  have hEq :
      ProbComp.eval (chunkCIExperiment E sampleKey
        (MultiChunkConfig.single (chunkedOHTTPConfigNoFinalAAD nN baseNonce))
        (truncationPrefixAdversary m₀ m₁)) = PMF.pure true := by
    simp only [chunkCIExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    trans ((ProbComp.eval sampleKey).bind fun _ => PMF.pure true)
    · refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
      rw [ProbOracleComp.eval_run_interpret_eq_runWith]
      dsimp only [truncationPrefixAdversary]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep k, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_bind]
      simp only [MultiChunkConfig.single, List.mem_singleton, hneTake k, not_false_eq_true,
        decide_true, hdecTake k, Bool.and_self]
    · exact PMF.bind_const _ _
  rw [hEq]
  simp [Game.succProbability]

end Cslib.Crypto.Protocols.OHTTP
