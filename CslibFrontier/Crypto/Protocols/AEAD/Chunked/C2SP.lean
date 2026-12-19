/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.AEAD.Chunked
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete C2SP chunked AEAD instantiations (`age`, Cobblestone, and FLOE)

This module instantiates the Layer-A online / chunked streaming and random-access AEAD engine of
`CslibFrontier.Crypto.Protocols.AEAD.Chunked` with the three C2SP streaming encryption
specifications:

1. **`c2sp.org/age` STREAM payload & header MAC ([C2SPAge], §§Header and Payload):**
   12-byte ChaCha20-Poly1305 chunk nonces (`ageStreamNonce`: 11-byte big-endian chunk counter
   `i < 2^88` followed by `0x00`/`0x01`), the empty-final-chunk rule (`ageStreamChunkValid`),
   exact nonce injectivity (`ageStreamNonce_injective`), concrete single-key chunked INT-CTXT and
   IND-CPA reductions (`eval_chunkCIExperiment_ageStream_true_le`,
   `eval_chunkCPAExperiment_ageStream_eq_cpaExperiment`), canonical ABNF header-body serialization
   (`encodeAgeHeaderBody`, `encodeAgeHeaderBody_injective`), a typed `forgeExperiment` reduction
   (`eval_ageHeaderForgeExperiment_true_le`), and a certified `IsOraclePPT` fixed-total-length
   prefix/suffix word-framing reduction from `MACScheme.EUFCMA`
   (`ageHeaderWordUnforgeable_of_eufCma`).
2. **`c2sp.org/chunked-encryption` (Cobblestone, [C2SPChunkedEncryption], §§Key derivation,
   Message chunking, AEAD usage, Security analysis):** 96-bit XOR counter nonces
   (`cobblestoneNonce`, `cobblestoneNonce_injective`, `cobblestoneNonce_prefix_invariant`),
   16 KiB chunking with strictly short final chunks (`cobblestoneConfig`, `cobblestoneChunk`,
   `cobblestoneChunk_unique`), concrete single-key chunked INT-CTXT and IND-CPA reductions
   (`eval_chunkCIExperiment_cobblestone_true_le`,
   `eval_chunkCPAExperiment_cobblestone_eq_cpaExperiment`), unconditional rejection of unmodified
   truncated prefixes, and injective HKDF-Expand `info` framing (`cobblestoneHKDFInfo_injective`).
3. **`c2sp.org/FLOE` ([C2SPFLOE], §Implementation):** 9-byte segment AAD (`floeAAD`: 8-byte
   big-endian segment position followed by `0x00`/`0x01`), exact injectivity (`floeAAD_injective`),
   and single-epoch framing-injective `floeConfig` (modeling segment AAD, plaintext-length bounds,
   and the `2^40` segment cap; omitting `FLOE_HEADER`, `FLOE_KDF` / per-`2^20`-segment key
   rotation, 4-byte length headers, and randomized per-segment `aead_iv = RND(12)`).

Inline `private example` witnesses at the bottom check concrete nonce/AAD/header wire-byte layouts,
negative `AgeStanza.valid` rejections, empty-payload vs. empty-final-chunk boundaries, and
truncation and reordering rejection.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.ageChunkSize`, `Cslib.Crypto.Protocols.AEAD.ageMaxChunks`,
  `Cslib.Crypto.Protocols.AEAD.ageStreamNonce`,
  `Cslib.Crypto.Protocols.AEAD.ageStreamChunkValid`,
  `Cslib.Crypto.Protocols.AEAD.ageStreamConfig`: `c2sp.org/age` STREAM payload parameters, 12-byte
  nonce schedule, empty-last-chunk policy, and Layer-A configuration.
* `Cslib.Crypto.Protocols.AEAD.AgeStanza`, `Cslib.Crypto.Protocols.AEAD.AgeStanza.isVChar`,
  `Cslib.Crypto.Protocols.AEAD.AgeStanza.isBase64Char`,
  `Cslib.Crypto.Protocols.AEAD.AgeStanza.valid`,
  `Cslib.Crypto.Protocols.AEAD.AgeHeaderBody`, `Cslib.Crypto.Protocols.AEAD.AgeHeaderBody.valid`,
  `Cslib.Crypto.Protocols.AEAD.encodeAgeStanza`,
  `Cslib.Crypto.Protocols.AEAD.encodeAgeHeaderBody`,
  `Cslib.Crypto.Protocols.AEAD.ageHeaderForgeExperiment`,
  `Cslib.Crypto.Protocols.AEAD.ageHeaderToTypedMACForger`,
  `Cslib.Crypto.Protocols.AEAD.frameHeaderWord`,
  `Cslib.Crypto.Protocols.AEAD.ageHeaderWordGame`,
  `Cslib.Crypto.Protocols.AEAD.ageHeaderToMACForger`: `c2sp.org/age` v1 header ABNF serialization
  and typed plus fixed-length word-framing header-MAC unforgeability games and reductions.
* `Cslib.Crypto.Protocols.AEAD.cobblestoneChunkSize`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneMaxChunks`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneNonce`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneChunkValid`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneConfig`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneChunk`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFPrefix`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo`: `c2sp.org/chunked-encryption` (Cobblestone)
  XOR nonce schedule, canonical 16 KiB chunking, and HKDF-Expand info framing.
* `Cslib.Crypto.Protocols.AEAD.floeMaxSegments`, `Cslib.Crypto.Protocols.AEAD.floeAAD`,
  `Cslib.Crypto.Protocols.AEAD.floeConfig`: `c2sp.org/FLOE` 9-byte segment AAD schedule and
  single-epoch Layer-A configuration.

## Main results

* `Cslib.Crypto.Protocols.AEAD.ageStreamNonce_injective`,
  `Cslib.Crypto.Protocols.AEAD.ageStreamConfig_framingInjective`,
  `Cslib.Crypto.Protocols.AEAD.ageStreamConfig_validChunks_nonempty_last`,
  `Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_ageStream_true_le`,
  `Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_ageStream_eq_cpaExperiment`: `age` STREAM
  nonce injectivity, framing separation, multi-chunk non-empty final chunk invariant, and concrete
  single-key chunked INT-CTXT and IND-CPA reductions.
* `Cslib.Crypto.Protocols.AEAD.encodeAgeHeaderBody_injective`,
  `Cslib.Crypto.Protocols.AEAD.eval_ageHeaderForgeExperiment_true_le`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPT_ageHeaderToMACForger`,
  `Cslib.Crypto.Protocols.AEAD.eval_ageHeaderWordGame_eq_eufCmaGame`,
  `Cslib.Crypto.Protocols.AEAD.ageHeaderWordUnforgeable_of_eufCma`: `age` header ABNF
  injectivity, typed MAC forgery binding, and certified fixed-length word-framing `EUFCMA`
  integrity binding.
* `Cslib.Crypto.Protocols.AEAD.cobblestoneNonce_injective`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneNonce_prefix_invariant`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneConfig_indexInjective`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneConfig_finalityDisjoint`,
  `Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_cobblestone_true_le`,
  `Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_cobblestone_eq_cpaExperiment`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneChunk_flatten`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneChunk_validChunks`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneChunk_unique`,
  `Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo_injective`: Cobblestone nonce injectivity,
  7-byte prefix invariance, concrete single-key chunked INT-CTXT and IND-CPA reductions, unique
  canonical 16 KiB chunking, and HKDF-Expand info injectivity.
* `Cslib.Crypto.Protocols.AEAD.floeAAD_injective`,
  `Cslib.Crypto.Protocols.AEAD.floeConfig_framingInjective`: FLOE segment AAD injectivity and
  framing separation.

## References

* [F. Valsorda and C2SP Contributors, *age: File Encryption Format*][C2SPAge],
  Sections "Header" and "Payload".
* [F. Valsorda and C2SP Contributors, *Chunked Encryption*][C2SPChunkedEncryption],
  Sections "Key derivation", "Message chunking", "AEAD usage", and "Security analysis".
* [Snowflake and C2SP Contributors, *Fast Lightweight Online Encryption (FLOE)*][C2SPFLOE],
  Sections "Parameters", "FLOE Ciphertext Layout", and "Implementation".
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed p. 202), Section 6.1 (Attack Game 6.1 and Definition 6.2,
  printed pp. 218–219), and Section 9.5 (Attack Game 9.3, printed p. 379).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete instantiation 1: `c2sp.org/age` STREAM payload and header MAC -/

/-- `age` STREAM chunk size in bytes: 64 KiB (`65536` bytes, [C2SPAge], §Payload). -/
abbrev ageChunkSize : ℕ := 65536

/-- Maximum number of `age` STREAM chunks (`2 ^ 88 = 256 ^ 11`, 11-byte counter). -/
abbrev ageMaxChunks : ℕ := 2 ^ 88

/-- 12-byte ChaCha20-Poly1305 chunk nonce for `c2sp.org/age` STREAM ([C2SPAge], §Payload):
bytes `0..10` encode `chunkIndex` as an 11-byte big-endian unsigned integer, and byte `11` is
`0x01` for the final chunk and `0x00` for all preceding chunks. -/
@[expose]
def ageStreamNonce (chunkIndex : ℕ) (isFinal : Bool) : FixedBytes 12 := fun j =>
  if h : j.val < 11 then
    natToFixedBytesBE 11 chunkIndex ⟨j.val, h⟩
  else
    if isFinal then 0x01 else 0x00

/-- Byte `11` of `ageStreamNonce` is `0x01` for final chunks and `0x00` for non-final chunks. -/
@[simp, scoped grind =]
theorem ageStreamNonce_last (chunkIndex : ℕ) (isFinal : Bool) :
    ageStreamNonce chunkIndex isFinal ⟨11, by decide⟩ = if isFinal then 0x01 else 0x00 := rfl

/-- Exact injectivity of `ageStreamNonce` on all valid chunk indices `< 2 ^ 88` and finality flags
([C2SPAge], §Payload). -/
theorem ageStreamNonce_injective {i₁ i₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : i₁ < ageMaxChunks) (h₂ : i₂ < ageMaxChunks)
    (heq : ageStreamNonce i₁ b₁ = ageStreamNonce i₂ b₂) :
    i₁ = i₂ ∧ b₁ = b₂ := by
  have hlast := congrFun heq ⟨11, by decide⟩
  simp only [ageStreamNonce_last] at hlast
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  have hpref : natToFixedBytesBE 11 i₁ = natToFixedBytesBE 11 i₂ := by
    funext j
    have hj := congrFun heq ⟨j.val, by omega⟩
    simpa [ageStreamNonce, j.isLt] using hj
  have hos := congrArg (fun x : FixedBytes 11 => os2ip x.toList) hpref
  simp only [os2ip_natToFixedBytesBE] at hos
  have hpow : (256 : ℕ) ^ 11 = ageMaxChunks := by decide
  rw [hpow, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hos
  exact ⟨hos, hb⟩

/-- Plaintext chunk validity rule for `c2sp.org/age` STREAM ([C2SPAge], §Payload): non-final chunks
are full 64 KiB; the final chunk is at most 64 KiB and MUST NOT be empty unless the whole payload
is empty (`chunkIndex = 0`). -/
@[expose]
def ageStreamChunkValid (chunkIndex : ℕ) (isFinal : Bool) (m : List Byte) : Bool :=
  if isFinal then
    decide (m.length ≤ ageChunkSize) && (decide (chunkIndex = 0) || !m.isEmpty)
  else
    m.length == ageChunkSize

/-- Layer-A `ChunkConfig` for the `c2sp.org/age` STREAM payload ([C2SPAge], §Payload). -/
@[expose]
def ageStreamConfig : ChunkConfig (List Byte) Unit (FixedBytes 12) where
  nonce := ageStreamNonce
  ad _ _ := ()
  validChunk := ageStreamChunkValid
  maxChunks := ageMaxChunks

/-- `ageStreamConfig` is `FramingInjective`, directly discharging deterministic forgery extraction
for truncation, reordering, duplication, and extension, and the per-message framing hypothesis of
`eval_chunkCIExperiment_true_le_of_framingInjective`. -/
theorem ageStreamConfig_framingInjective : ageStreamConfig.FramingInjective :=
  fun _ _ _ _ h₁ h₂ hn _ => ageStreamNonce_injective h₁ h₂ hn

/-- Any valid multi-chunk `age` STREAM plaintext has a non-empty final chunk
([C2SPAge], §Payload). -/
theorem ageStreamConfig_validChunks_nonempty_last {chunks : List (List Byte)}
    (hvalid : ageStreamConfig.validChunks chunks = true) (hgt : 1 < chunks.length) :
    chunks[chunks.length - 1]'(by omega) ≠ [] := by
  obtain ⟨_, _, hall⟩ := (ageStreamConfig.validChunks_eq_true chunks).mp hvalid
  have hlast := hall (chunks.length - 1) (by omega)
  have hfin : (chunks.length - 1 + 1 == chunks.length) = true := by
    simp [Nat.sub_add_cancel (show 1 ≤ chunks.length by omega)]
  have hne0 : chunks.length - 1 ≠ 0 := by omega
  simp only [ageStreamConfig, ageStreamChunkValid, hfin, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, hne0, false_or, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hlast
  exact hlast.2

/-- **Single-key `c2sp.org/age` STREAM ciphertext-integrity reduction ([C2SPAge], §Payload):** for
any `NonceCipher` over 12-byte nonces (such as ChaCha20-Poly1305) whose `validNonce` accepts every
`ageStreamNonce`, any chunked INT-CTXT adversary's forgery probability under
`MultiChunkConfig.single ageStreamConfig` is bounded 1-to-1 by the single-chunk forgery probability
of `chunkCIToSingleCI (MultiChunkConfig.single ageStreamConfig) adversary` in
`E.intCtxtExperiment`. -/
theorem eval_chunkCIExperiment_ageStream_true_le {K C : Type} [DecidableEq C]
    {E : NonceCipher K (List Byte) Unit C (FixedBytes 12)} {sampleKey : ProbComp K}
    {validNonce : FixedBytes 12 → Bool}
    (hValidN : ∀ i < ageMaxChunks, ∀ b, validNonce (ageStreamNonce i b) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery Unit (List Byte) => Option (List C))
      (Option (ChunkCiphertext Unit C))) :
    (ProbComp.eval (chunkCIExperiment E sampleKey (MultiChunkConfig.single ageStreamConfig)
        adversary)) true ≤
      (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true) validNonce
        (chunkCIToSingleCI (MultiChunkConfig.single ageStreamConfig) adversary))) true :=
  eval_chunkCIExperiment_true_le_of_framingInjective
    (MultiChunkConfig.single_crossMsgNonceInjective fun _ _ _ _ h₁ h₂ hn =>
      (ageStreamNonce_injective h₁ h₂ hn).1)
    (fun _ _ => ageStreamConfig_framingInjective)
    (fun _ _ => hValidN) adversary

/-- **Single-key `c2sp.org/age` STREAM chosen-plaintext reduction ([C2SPAge], §Payload):** under
`MultiChunkConfig.single ageStreamConfig`, `chunkCPAExperiment` has the exact same output
distribution as `E.cpaExperiment` run on
`chunkCPAToSingleCPA (MultiChunkConfig.single ageStreamConfig) valid adversary` for both challenge
bits `b = false` and `b = true`. -/
theorem eval_chunkCPAExperiment_ageStream_eq_cpaExperiment {K C : Type}
    (E : NonceCipher K (List Byte) Unit C (FixedBytes 12)) (sampleKey : ProbComp K)
    (valid : List Byte → List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (hValidN : ∀ i < ageMaxChunks, ∀ b, validNonce (ageStreamNonce i b) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCPAQuery Unit (List Byte) => Option (List C)) Bool)
    (b : Bool) :
    ProbComp.eval (chunkCPAExperiment E sampleKey (MultiChunkConfig.single ageStreamConfig)
        valid adversary b) =
      ProbComp.eval (E.cpaExperiment sampleKey valid validNonce
        (chunkCPAToSingleCPA (MultiChunkConfig.single ageStreamConfig) valid adversary) b) :=
  eval_chunkCPAExperiment_eq_cpaExperiment E sampleKey
    (MultiChunkConfig.single ageStreamConfig) valid validNonce
    (MultiChunkConfig.single_crossMsgNonceInjective fun _ _ _ _ h₁ h₂ hn =>
      (ageStreamNonce_injective h₁ h₂ hn).1)
    (fun _ _ => hValidN) adversary b

/-! #### `c2sp.org/age` ABNF header serialization and header-MAC EUF-CMA binding -/

/-- A parsed `c2sp.org/age` v1 recipient stanza ([C2SPAge], §Header ABNF): space-separated
arguments, zero or more 64-byte base64 body lines, and a final body line shorter than 64 bytes. -/
structure AgeStanza where
  /-- Space-separated stanza arguments (`1*VCHAR` each, non-empty list). -/
  args : List (List Byte)
  /-- Full 64-character base64 body lines (`*full-line`). -/
  fullLines : List (List Byte)
  /-- Final body line shorter than 64 characters (`final-line`, may be empty). -/
  finalLine : List Byte
  deriving DecidableEq

/-- RFC 5234 Appendix B.1 visible ASCII character (`VCHAR = %x21-7E`, [C2SPAge], §Header ABNF). -/
@[expose]
def AgeStanza.isVChar (b : Byte) : Bool :=
  decide (0x21 ≤ b.val ∧ b.val ≤ 0x7E)

/-- `[C2SPAge]` §Header ABNF base64 character (`base64char = ALPHA / DIGIT / "+" / "/"`). -/
@[expose]
def AgeStanza.isBase64Char (b : Byte) : Bool :=
  decide ((0x41 ≤ b.val ∧ b.val ≤ 0x5A) ∨ (0x61 ≤ b.val ∧ b.val ≤ 0x7A) ∨
    (0x30 ≤ b.val ∧ b.val ≤ 0x39) ∨ b.val = 0x2B ∨ b.val = 0x2F)

/-- Well-formedness of an `AgeStanza` under the [C2SPAge] §Header ABNF production rules: non-empty
`args` of `1*VCHAR` (`%x21-7E`), 64-character `base64char` full body lines, and a `< 64`-character
`base64char` final body line. Canonical RFC 4648 §3.5 unpadded base64 trailing-bit checks sit
outside the ABNF production rules. -/
@[expose]
def AgeStanza.valid (s : AgeStanza) : Bool :=
  !s.args.isEmpty &&
  s.args.all (fun a => !a.isEmpty && a.all AgeStanza.isVChar) &&
  s.fullLines.all (fun l => l.length == 64 && l.all AgeStanza.isBase64Char) &&
  decide (s.finalLine.length < 64) && s.finalLine.all AgeStanza.isBase64Char

/-- Propositional unfolding of `AgeStanza.valid`. -/
@[simp, scoped grind =]
theorem AgeStanza.valid_eq_true (s : AgeStanza) :
    s.valid = true ↔
      s.args ≠ [] ∧
      (∀ a ∈ s.args, a ≠ [] ∧ ∀ b ∈ a, AgeStanza.isVChar b = true) ∧
      (∀ l ∈ s.fullLines, l.length = 64 ∧ ∀ b ∈ l, AgeStanza.isBase64Char b = true) ∧
      s.finalLine.length < 64 ∧ ∀ b ∈ s.finalLine, AgeStanza.isBase64Char b = true := by
  simp only [AgeStanza.valid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private theorem not_mem_sp_of_all_isVChar {a : List Byte}
    (h : ∀ b ∈ a, AgeStanza.isVChar b = true) : (0x20 : Byte) ∉ a :=
  fun hm => absurd (h _ hm) (by decide)

private theorem not_mem_lf_of_all_isVChar {a : List Byte}
    (h : ∀ b ∈ a, AgeStanza.isVChar b = true) : (0x0A : Byte) ∉ a :=
  fun hm => absurd (h _ hm) (by decide)

private theorem not_mem_lf_of_all_isBase64Char {l : List Byte}
    (h : ∀ b ∈ l, AgeStanza.isBase64Char b = true) : (0x0A : Byte) ∉ l :=
  fun hm => absurd (h _ hm) (by decide)

/-- The authenticated body of a `c2sp.org/age` v1 header ([C2SPAge], §Header): version line
`age-encryption.org/v1\n`, one or more recipient stanzas, and the footer prefix `---`. -/
structure AgeHeaderBody where
  /-- Non-empty sequence of recipient stanzas wrapping the file key. -/
  stanzas : List AgeStanza
  deriving DecidableEq

/-- Well-formedness of an `AgeHeaderBody` (`1*stanza` of valid stanzas). -/
@[expose]
def AgeHeaderBody.valid (h : AgeHeaderBody) : Bool :=
  !h.stanzas.isEmpty && h.stanzas.all AgeStanza.valid

/-- Propositional unfolding of `AgeHeaderBody.valid`. -/
@[simp, scoped grind =]
theorem AgeHeaderBody.valid_eq_true (h : AgeHeaderBody) :
    h.valid = true ↔ h.stanzas ≠ [] ∧ ∀ s ∈ h.stanzas, s.valid = true := by
  simp only [AgeHeaderBody.valid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]

private theorem lf_not_mem_intercalate_sp {xs : List (List Byte)}
    (h : ∀ a ∈ xs, (0x0A : Byte) ∉ a) : (0x0A : Byte) ∉ List.intercalate [(0x20 : Byte)] xs := by
  match xs with
  | [] => simp
  | [a] => simpa using h a List.mem_cons_self
  | a :: b :: rest =>
    have hrec := lf_not_mem_intercalate_sp fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.intercalate, List.intersperse_cons_cons, List.flatten_cons, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨h a List.mem_cons_self, by decide, hrec⟩

private theorem intercalate_sp_inj {xs ys : List (List Byte)}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (hx : ∀ a ∈ xs, (0x20 : Byte) ∉ a) (hy : ∀ b ∈ ys, (0x20 : Byte) ∉ b)
    (heq : List.intercalate [(0x20 : Byte)] xs = List.intercalate [(0x20 : Byte)] ys) :
    xs = ys := by
  match xs, ys with
  | [], _ => exact absurd rfl hxs
  | _, [] => exact absurd rfl hys
  | [a], [b] => simpa using heq
  | [a], b :: c :: rest =>
    exfalso
    have hmem : (0x20 : Byte) ∈ List.intercalate [(0x20 : Byte)] [a] :=
      heq ▸ by simp [List.intercalate]
    exact hx a List.mem_cons_self (by simpa using hmem)
  | a :: c :: rest, [b] =>
    exfalso
    have hmem : (0x20 : Byte) ∈ List.intercalate [(0x20 : Byte)] [b] :=
      heq.symm ▸ by simp [List.intercalate]
    exact hy b List.mem_cons_self (by simpa using hmem)
  | a :: c :: r₁, b :: d :: r₂ =>
    simp only [List.intercalate, List.intersperse_cons_cons, List.flatten_cons,
      List.singleton_append] at heq
    obtain ⟨rfl, htail⟩ :=
      (List.append_cons_inj_of_notMem_prefix (hx a List.mem_cons_self)
        (hy b List.mem_cons_self)).mp heq
    have hrec := intercalate_sp_inj (List.cons_ne_nil c r₁) (List.cons_ne_nil d r₂)
      (fun x h => hx x (List.mem_cons_of_mem _ h))
      (fun y h => hy y (List.mem_cons_of_mem _ h)) htail
    exact congrArg (a :: ·) hrec

/-- Serialize one `AgeStanza` to its exact wire bytes (`"-> " || args || "\n" || body`). -/
@[expose]
def encodeAgeStanza (s : AgeStanza) : List Byte :=
  ([0x2D, 0x3E, 0x20] : List Byte) ++ List.intercalate [0x20] s.args ++ [0x0A] ++
    (s.fullLines.flatMap fun l => l ++ [0x0A]) ++ s.finalLine ++ [0x0A]

/-- Serialize an `AgeHeaderBody` to the exact byte prefix authenticated by the `age` header MAC:
`"age-encryption.org/v1\n"` followed by every stanza and `"---"` ([C2SPAge], §Header MAC). Its
canonical injectivity is proved by `encodeAgeHeaderBody_injective`. -/
@[expose]
def encodeAgeHeaderBody (h : AgeHeaderBody) : List Byte :=
  ("age-encryption.org/v1\n".toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩) ++
    (h.stanzas.flatMap encodeAgeStanza) ++ ([0x2D, 0x2D, 0x2D] : List Byte)

private theorem encodeBodyLines_append_inj {f₁ f₂ : List (List Byte)} {fin₁ fin₂ r₁ r₂ : List Byte}
    (hf₁ : ∀ l ∈ f₁, l.length = 64 ∧ (0x0A : Byte) ∉ l)
    (hf₂ : ∀ l ∈ f₂, l.length = 64 ∧ (0x0A : Byte) ∉ l)
    (hfin₁ : fin₁.length < 64 ∧ (0x0A : Byte) ∉ fin₁)
    (hfin₂ : fin₂.length < 64 ∧ (0x0A : Byte) ∉ fin₂)
    (heq : (f₁.flatMap fun l => l ++ [0x0A]) ++ fin₁ ++ (0x0A : Byte) :: r₁ =
      (f₂.flatMap fun l => l ++ [0x0A]) ++ fin₂ ++ (0x0A : Byte) :: r₂) :
    f₁ = f₂ ∧ fin₁ = fin₂ ∧ r₁ = r₂ := by
  induction f₁ generalizing f₂ with
  | nil =>
    cases f₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append] at heq
      obtain ⟨rfl, rfl⟩ := (List.append_cons_inj_of_notMem_prefix hfin₁.2 hfin₂.2).mp heq
      exact ⟨rfl, rfl, rfl⟩
    | cons l ls =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc,
        List.singleton_append] at heq
      obtain ⟨hl, _⟩ :=
        (List.append_cons_inj_of_notMem_prefix hfin₁.2 (hf₂ l List.mem_cons_self).2).mp heq
      have hlen1 : fin₁.length < 64 := hfin₁.1
      have hlen2 : l.length = 64 := (hf₂ l List.mem_cons_self).1
      rw [hl] at hlen1; omega
  | cons l₁ ls₁ ih =>
    cases f₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc,
        List.singleton_append] at heq
      obtain ⟨hl, _⟩ :=
        (List.append_cons_inj_of_notMem_prefix (hf₁ l₁ List.mem_cons_self).2 hfin₂.2).mp heq
      have hlen1 : l₁.length = 64 := (hf₁ l₁ List.mem_cons_self).1
      have hlen2 : fin₂.length < 64 := hfin₂.1
      rw [hl] at hlen1; omega
    | cons l₂ ls₂ =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at heq
      obtain ⟨rfl, htail⟩ := (List.append_cons_inj_of_notMem_prefix (hf₁ l₁ List.mem_cons_self).2
        (hf₂ l₂ List.mem_cons_self).2).mp heq
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun l h => hf₁ l (List.mem_cons_of_mem _ h))
        (fun l h => hf₂ l (List.mem_cons_of_mem _ h)) (by simpa [List.append_assoc] using htail)
      exact ⟨rfl, rfl, rfl⟩

private theorem encodeAgeStanzas_inj {ss₁ ss₂ : List AgeStanza}
    (h₁ : ∀ s ∈ ss₁, s.valid = true) (h₂ : ∀ s ∈ ss₂, s.valid = true)
    (heq : ss₁.flatMap encodeAgeStanza ++ ([0x2D, 0x2D, 0x2D] : List Byte) =
      ss₂.flatMap encodeAgeStanza ++ ([0x2D, 0x2D, 0x2D] : List Byte)) : ss₁ = ss₂ := by
  induction ss₁ generalizing ss₂ with
  | nil =>
    cases ss₂ with
    | nil => rfl
    | cons s₂ _ =>
      have h1 := congrArg (fun l => l[1]?) heq
      simp [encodeAgeStanza] at h1
  | cons s₁ rest₁ ih =>
    cases ss₂ with
    | nil =>
      have h1 := congrArg (fun l => l[1]?) heq
      simp [encodeAgeStanza] at h1
    | cons s₂ rest₂ =>
      have hv₁ := (AgeStanza.valid_eq_true s₁).mp (h₁ s₁ List.mem_cons_self)
      have hv₂ := (AgeStanza.valid_eq_true s₂).mp (h₂ s₂ List.mem_cons_self)
      simp only [List.flatMap_cons, encodeAgeStanza, List.append_assoc] at heq
      have hstrip := List.append_cancel_left heq
      simp only [List.singleton_append] at hstrip
      obtain ⟨hargsEq, hbody⟩ := (List.append_cons_inj_of_notMem_prefix
        (lf_not_mem_intercalate_sp fun a h => not_mem_lf_of_all_isVChar (hv₁.2.1 a h).2)
        (lf_not_mem_intercalate_sp fun a h => not_mem_lf_of_all_isVChar (hv₂.2.1 a h).2)).mp hstrip
      have hargs : s₁.args = s₂.args := intercalate_sp_inj hv₁.1 hv₂.1
        (fun a h => not_mem_sp_of_all_isVChar (hv₁.2.1 a h).2)
        (fun a h => not_mem_sp_of_all_isVChar (hv₂.2.1 a h).2) hargsEq
      obtain ⟨hfull, hfin, hrest⟩ := encodeBodyLines_append_inj
        (fun l hl => ⟨(hv₁.2.2.1 l hl).1, not_mem_lf_of_all_isBase64Char (hv₁.2.2.1 l hl).2⟩)
        (fun l hl => ⟨(hv₂.2.2.1 l hl).1, not_mem_lf_of_all_isBase64Char (hv₂.2.2.1 l hl).2⟩)
        ⟨hv₁.2.2.2.1, not_mem_lf_of_all_isBase64Char hv₁.2.2.2.2⟩
        ⟨hv₂.2.2.2.1, not_mem_lf_of_all_isBase64Char hv₂.2.2.2.2⟩
        (by simpa [List.append_assoc] using hbody)
      have hsEq : s₁ = s₂ := by cases s₁; cases s₂; simp_all
      subst hsEq
      exact congrArg (s₁ :: ·) (ih (fun s h => h₁ s (List.mem_cons_of_mem _ h))
        (fun s h => h₂ s (List.mem_cons_of_mem _ h)) hrest)

/-- **Injectivity of `c2sp.org/age` v1 header ABNF serialization ([C2SPAge], §Header):** distinct
well-formed `AgeHeaderBody` values serialize to distinct MAC inputs. -/
theorem encodeAgeHeaderBody_injective {h₁ h₂ : AgeHeaderBody}
    (hv₁ : h₁.valid = true) (hv₂ : h₂.valid = true)
    (heq : encodeAgeHeaderBody h₁ = encodeAgeHeaderBody h₂) : h₁ = h₂ := by
  have hv₁' := (AgeHeaderBody.valid_eq_true h₁).mp hv₁
  have hv₂' := (AgeHeaderBody.valid_eq_true h₂).mp hv₂
  cases h₁; cases h₂
  simp only [encodeAgeHeaderBody, List.append_assoc] at heq
  exact congrArg AgeHeaderBody.mk (encodeAgeStanzas_inj hv₁'.2 hv₂'.2 (List.append_cancel_left heq))

/-- Typed `age` header-MAC forgery experiment over an arbitrary byte-level MAC `(keyGen, sign,
verify)`: the adversary queries well-formed `AgeHeaderBody` values to be tagged (invalid headers
receive `default` without being signed or logged) and wins by outputting a fresh well-formed
`(hdr, tag)` whose header body verifies. -/
@[expose]
def ageHeaderForgeExperiment {SK Tag : Type} [Inhabited Tag]
    (keyGen : ProbComp (Unit × SK)) (sign : SK → List Byte → ProbComp Tag)
    (verify : SK → List Byte → Tag → Bool)
    (adversary : ProbOracleComp (fun _ : AgeHeaderBody => Tag) (AgeHeaderBody × Tag)) :
    Experiment :=
  forgeExperiment keyGen
    (Signer.restrict (Signer.ofSign fun sk hdr => sign sk (encodeAgeHeaderBody hdr))
      AgeHeaderBody.valid)
    (fun _ sk hdr tag => hdr.valid && verify sk (encodeAgeHeaderBody hdr) tag)
    freshMessage
    (fun _ => adversary)

/-- Typed 1-to-1 reduction from an `age` header-MAC forger to a raw byte-string MAC forger via
`encodeAgeHeaderBody`. -/
@[expose]
def ageHeaderToTypedMACForger {Tag : Type} [Inhabited Tag]
    (adversary : ProbOracleComp (fun _ : AgeHeaderBody => Tag) (AgeHeaderBody × Tag)) :
    Unit → ProbOracleComp (fun _ : List Byte => Tag) (List Byte × Tag) :=
  fun _ => do
    let (hdr, tag) ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (fun hdr => if hdr.valid then ProbOracleComp.query (encodeAgeHeaderBody hdr)
          else pure default))
      adversary
    return (encodeAgeHeaderBody hdr, tag)

private theorem ageHeaderForge_step {SK Tag : Type} [Inhabited Tag]
    (sign : SK → List Byte → ProbComp Tag) (sk : SK) (hdr : AgeHeaderBody)
    (log : List (AgeHeaderBody × Tag)) (hlog : ∀ p ∈ log, p.1.valid = true) :
    let encLog (l : List (AgeHeaderBody × Tag)) : List (List Byte × Tag) :=
      l.map fun p => (encodeAgeHeaderBody p.1, p.2)
    (∀ t log', (t, log') ∈ (ProbComp.eval (ProbOracleComp.logOracle
        (Signer.restrict (Signer.ofSign fun sk h => sign sk (encodeAgeHeaderBody h))
          AgeHeaderBody.valid sk) hdr log)).support → ∀ p ∈ log', p.1.valid = true) ∧
    (ProbComp.eval (ProbOracleComp.logOracle
        (Signer.restrict (Signer.ofSign fun sk h => sign sk (encodeAgeHeaderBody h))
          AgeHeaderBody.valid sk) hdr log)).map (fun (t, log') => (t, encLog log')) =
      ProbOracleComp.runWith
        (fun m s => ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign sign sk) m s))
        (if hdr.valid then ProbOracleComp.query (encodeAgeHeaderBody hdr) else pure default)
        (encLog log) := by
  dsimp only
  cases hv : hdr.valid
  · simp only [ProbOracleComp.logOracle, Signer.restrict_apply, hv, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq, PMF.pure_map,
      ProbOracleComp.runWith_pure]
    exact ⟨fun _ _ h => h.2 ▸ hlog, trivial⟩
  · simp only [ProbOracleComp.logOracle, Signer.restrict_apply, Signer.ofSign_apply, hv,
      ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff, ProbOracleComp.runWith_query,
      PMF.map_comp, Function.comp_def]
    refine ⟨?_, by simp [List.map_append]⟩
    rintro t log' ⟨t', _, hpair⟩ p hp
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rcases List.mem_append.mp hp with hold | hnew
    · exact hlog p hold
    · exact (List.mem_singleton.mp hnew) ▸ hv

/-- **Typed `age` header-MAC integrity binding:** any adversary forging a fresh well-formed
`AgeHeaderBody` under a byte-level MAC (such as HMAC-SHA-256 with the HKDF-derived header key)
forges the underlying MAC in `forgeExperiment` with at least the same probability. -/
theorem eval_ageHeaderForgeExperiment_true_le {SK Tag : Type} [Inhabited Tag]
    (keyGen : ProbComp (Unit × SK)) (sign : SK → List Byte → ProbComp Tag)
    (verify : SK → List Byte → Tag → Bool)
    (adversary : ProbOracleComp (fun _ : AgeHeaderBody => Tag) (AgeHeaderBody × Tag)) :
    (ProbComp.eval (ageHeaderForgeExperiment keyGen sign verify adversary)) true ≤
      (ProbComp.eval (forgeExperiment keyGen (Signer.ofSign sign)
        (fun _ sk m t => verify sk m t) freshMessage
        (ageHeaderToTypedMACForger adversary))) true := by
  simp only [ageHeaderForgeExperiment, eval_forgeExperiment_eq, ageHeaderToTypedMACForger,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨_, sk⟩ _ => ?_
  dsimp only
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret_sumHandler]
  let encLog (log : List (AgeHeaderBody × Tag)) : List (List Byte × Tag) :=
    log.map fun p => (encodeAgeHeaderBody p.1, p.2)
  have hMap := ProbOracleComp.runWith_map_state_of_invariant _ _ encLog
    (fun log => ∀ p ∈ log, p.1.valid = true)
    (fun q s hs a s' h => (ageHeaderForge_step sign sk q s hs).1 a s' h)
    (fun q s hs => (ageHeaderForge_step sign sk q s hs).2) adversary [] (by simp)
  simp only [encLog, List.map_nil] at hMap
  rw [← hMap, PMF.map]
  simp only [PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_pure, PMF.pure_map,
    Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨⟨hdr, tag⟩, log⟩ hmem => ?_
  have hLogValid := ProbOracleComp.runWith_invariant _ (fun log => ∀ p ∈ log, p.1.valid = true)
    (fun q s hs a s' h => (ageHeaderForge_step sign sk q s hs).1 a s' h)
    adversary [] (by simp) (hdr, tag) log hmem
  dsimp only
  cases hv : hdr.valid
  · simp
  · simp only [Bool.true_and, freshMessage, PMF.pure_apply]
    by_cases hwin :
        (verify sk (encodeAgeHeaderBody hdr) tag && decide (hdr ∉ log.map Prod.fst)) = true
    · simp only [hwin, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      have hfresh : encodeAgeHeaderBody hdr ∉
          List.map Prod.fst (List.map (fun p : AgeHeaderBody × Tag =>
            (encodeAgeHeaderBody p.1, p.2)) log) := by
        intro hmemE
        rw [List.map_map] at hmemE
        obtain ⟨⟨h', t'⟩, hp, heq⟩ := List.mem_map.mp hmemE
        have hheq := encodeAgeHeaderBody_injective (hLogValid _ hp) hv heq
        exact hwin.2 (hheq ▸ List.mem_map_of_mem (f := Prod.fst) hp)
      split_ifs with h
      · exact le_refl _
      · exfalso
        apply h
        symm
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hwin.1, hfresh⟩
    · have hwinF := Bool.eq_false_iff.mpr hwin
      simp only [hwinF, reduceCtorEq, ↓reduceIte, zero_le]

/-- Word-level `age` header framing: prepends a fixed header prefix (such as the version line) and
appends a fixed footer prefix (such as `"---"`) to a recipient-stanza word. -/
@[expose]
def frameHeaderWord (hdrPrefix hdrSuffix : ℕ → List Bool) (n : ℕ) (body : List Bool) : List Bool :=
  hdrPrefix n ++ body ++ hdrSuffix n

/-- Fixed-total-length (`M.msgLen n`) prefix/suffix word-framing unforgeability game over a
`MACScheme`: the forger queries stanza-body bit words `body` framed via
`frameHeaderWord hdrPrefix hdrSuffix n` and wins by outputting a fresh `(body, tag)` whose framed
word has length `M.msgLen n` and verifies under `M.verify`. Non-vacuous when
`(hdrPrefix n).length + (hdrSuffix n).length ≤ M.msgLen n`; this models fixed-length prefix/suffix
word framing rather than variable-length ABNF parsing or HKDF key derivation. -/
@[expose]
def ageHeaderWordGame (M : MACScheme) (hdrPrefix hdrSuffix : ℕ → List Bool)
    (adversary : Forger) (n : ℕ) : Experiment := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun (req : Unit × List Bool) (log : List (List Bool)) =>
        let framed := frameHeaderWord hdrPrefix hdrSuffix n req.2
        if framed.length == M.msgLen n then do
          let tag ← M.sign sk framed
          return (tag, req.2 :: log)
        else return ([], log)))
    (adversary n [])).run []
  let (body, tag) := out.1
  let framed := frameHeaderWord hdrPrefix hdrSuffix n body
  return (framed.length == M.msgLen n) && !out.2.contains body && M.verify sk framed tag

/-- Certified word-level reduction turning an `ageHeaderWordGame` forger into a `MACScheme` `Forger`
by framing every tagging query and the final candidate body with `frameHeaderWord`, capping each
oracle tag reply to `tagBound n` bits for strict oracle-PPT certification. -/
@[expose]
def ageHeaderToMACForger (hdrPrefix hdrSuffix : ℕ → List Bool) (tagBound : ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n aux =>
    (fun out => (frameHeaderWord hdrPrefix hdrSuffix n out.1, out.2)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (fun req => List.take (tagBound n) <$>
            ProbOracleComp.query ((), frameHeaderWord hdrPrefix hdrSuffix n req.2)))
        (adversary n aux)

/-- Strict oracle-PPT certificate for `ageHeaderToMACForger`. -/
theorem isOraclePPT_ageHeaderToMACForger {hdrPrefix hdrSuffix : ℕ → List Bool}
    {tagBound : ℕ → ℕ}
    (hpre : ComputableInPolyTime hdrPrefix encUnary encBits)
    (hsuf : ComputableInPolyTime hdrSuffix encUnary encBits)
    (htag : ComputableInPolyTime tagBound encUnary encUnary)
    {adversary : Forger} (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (ageHeaderToMACForger hdrPrefix hdrSuffix tagBound adversary) := by
  have hinner : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => OracleComp.interpret
        (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (fun req : Unit × List Bool => List.take (tagBound p.1) <$>
            ProbOracleComp.query ((), frameHeaderWord hdrPrefix hdrSuffix p.1 req.2)))
        (adversary p.1 p.2)) :=
    hadv.on.interpret_preprocess_open (operationEncoding := encUnit) (by realize_ppt)
      (by realize_ppt [frameHeaderWord])
  exact (hinner.map_with (f := fun p out => (frameHeaderWord hdrPrefix hdrSuffix p.1 out.1, out.2))
    (by realize_ppt [frameHeaderWord])).isOraclePPT

/-- Exact game equality between `ageHeaderWordGame` and `M.eufCmaGame` on `ageHeaderToMACForger`
whenever `tagBound n` bounds the length of tags produced by `M.sign` on `M.msgLen n`-bit inputs. -/
theorem eval_ageHeaderWordGame_eq_eufCmaGame (M : MACScheme)
    (hdrPrefix hdrSuffix : ℕ → List Bool) (tagBound : ℕ → ℕ) (adversary : Forger) (n : ℕ)
    (htag : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    ProbComp.eval (ageHeaderWordGame M hdrPrefix hdrSuffix adversary n) =
      ProbComp.eval (M.eufCmaGame
        (ageHeaderToMACForger hdrPrefix hdrSuffix tagBound adversary) n) := by
  simp only [ageHeaderWordGame, MACScheme.eufCmaGame, ageHeaderToMACForger, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_interpret_sumHandler]
  have hMap := ProbOracleComp.runWith_map_state
    (fun (req : Unit × List Bool) (log : List (List Bool)) =>
      ProbComp.eval (if (frameHeaderWord hdrPrefix hdrSuffix n req.2).length == M.msgLen n then do
          let tag ← M.sign sk (frameHeaderWord hdrPrefix hdrSuffix n req.2)
          return (tag, req.2 :: log)
        else return ([], log)))
    (fun (req : Unit × List Bool) =>
      ProbOracleComp.runWith (fun q s => ProbComp.eval (M.signingOracle n sk q s))
        (List.take (tagBound n) <$>
          ProbOracleComp.query ((), frameHeaderWord hdrPrefix hdrSuffix n req.2)))
    (List.map (frameHeaderWord hdrPrefix hdrSuffix n))
    (fun req log => by
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        MACScheme.signingOracle, SignatureScheme.signingOracleOn]
      split_ifs with hlen
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun tag htagSup => ?_
        have hle := htag sk hsk _ (beq_iff_eq.mp hlen) tag htagSup
        simp [List.take_of_length_le hle]
      · simp [pmf_norm])
    (adversary n []) []
  simp only [List.map_nil] at hMap
  rw [← hMap, PMF.map_comp, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨body, tag⟩, log⟩ _ => ?_
  have hmem : (log.map (frameHeaderWord hdrPrefix hdrSuffix n)).contains
      (frameHeaderWord hdrPrefix hdrSuffix n body) = log.contains body := by
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨b, hb, heq⟩ =>
        (List.append_cancel_right (List.append_cancel_left
          (by simpa only [frameHeaderWord, List.append_assoc] using heq))) ▸ hb,
      fun h => ⟨body, h, rfl⟩⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq, hmem]

/-- **Certified fixed-total-length prefix/suffix word-framing EUF-CMA binding:** under
`MACScheme.EUFCMA` and polynomial-time header/footer framing, every strict oracle-PPT adversary has
negligible forgery probability in `ageHeaderWordGame` (which authenticates framed words of exact
length `M.msgLen n`, rather than variable-length ABNF parsing or HKDF header-key derivation). -/
theorem ageHeaderWordUnforgeable_of_eufCma {M : MACScheme} (hMAC : M.EUFCMA)
    {hdrPrefix hdrSuffix : ℕ → List Bool}
    (hpre : ComputableInPolyTime hdrPrefix encUnary encBits)
    (hsuf : ComputableInPolyTime hdrSuffix encUnary encBits) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (ageHeaderWordGame M hdrPrefix hdrSuffix adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT (encProd encBits encBits)) := by
  obtain ⟨tagBound, htagPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine Game.Indistinguishable.of_succProbability_reduction hMAC
    (ageHeaderToMACForger hdrPrefix hdrSuffix tagBound)
    (fun _ hadv => isOraclePPT_ageHeaderToMACForger hpre hsuf htagPoly hadv)
    fun adversary _ n => ?_
  rw [eval_ageHeaderWordGame_eq_eufCmaGame M hdrPrefix hdrSuffix tagBound adversary n
    (htagBound n)]

/-! ### Concrete instantiation 2: `c2sp.org/chunked-encryption` (Cobblestone) -/

/-- Cobblestone chunk size in bytes: 16 KiB (`16384` bytes, [C2SPChunkedEncryption],
§Message chunking). -/
abbrev cobblestoneChunkSize : ℕ := 16384

/-- Maximum Cobblestone chunk count (`2 ^ 38`, [C2SPChunkedEncryption], §Message chunking). -/
abbrev cobblestoneMaxChunks : ℕ := 2 ^ 38

/-- 96-bit Cobblestone chunk nonce ([C2SPChunkedEncryption], §AEAD usage): the XOR of `baseNonce`
with `chunkIndex` encoded as a 12-byte big-endian unsigned integer. -/
@[expose]
def cobblestoneNonce (baseNonce : FixedBytes 12) (chunkIndex : ℕ) : FixedBytes 12 := fun j =>
  let ctr := natToFixedBytesBE 12 chunkIndex j
  ⟨(baseNonce j).val ^^^ ctr.val, Nat.xor_lt_two_pow (baseNonce j).isLt ctr.isLt⟩

/-- Exact injectivity of `cobblestoneNonce baseNonce` across all 96-bit chunk indices (and hence
all valid Cobblestone indices `< 2 ^ 38`, [C2SPChunkedEncryption], §AEAD usage). -/
theorem cobblestoneNonce_injective (baseNonce : FixedBytes 12) {i₁ i₂ : ℕ}
    (h₁ : i₁ < 2 ^ 96) (h₂ : i₂ < 2 ^ 96)
    (heq : cobblestoneNonce baseNonce i₁ = cobblestoneNonce baseNonce i₂) :
    i₁ = i₂ := by
  have hbe : natToFixedBytesBE 12 i₁ = natToFixedBytesBE 12 i₂ := by
    funext j
    have hj := congrArg Fin.val (congrFun heq j)
    simp only [cobblestoneNonce] at hj
    apply Fin.ext
    simpa [← Nat.xor_assoc] using congrArg ((baseNonce j).val ^^^ ·) hj
  have hos := congrArg (fun x : FixedBytes 12 => os2ip x.toList) hbe
  simp only [os2ip_natToFixedBytesBE] at hos
  have hpow : (256 : ℕ) ^ 12 = 2 ^ 96 := by decide
  rw [hpow, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hos
  exact hos

private theorem os2ip_replicate_zero (k : ℕ) : os2ip (List.replicate k (0 : Byte)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- **7-byte base-nonce prefix invariance ([C2SPChunkedEncryption], §§AEAD usage and Security
analysis):** for every chunk index `i < 2 ^ 40` (in particular every valid Cobblestone index
`i < cobblestoneMaxChunks = 2 ^ 38`), the high 7 bytes of `cobblestoneNonce baseNonce i` agree with
`baseNonce` (so only the final 5 bytes are XOR'd with the counter). -/
theorem cobblestoneNonce_prefix_invariant (baseNonce : FixedBytes 12) {i : ℕ}
    (hi : i < 2 ^ 40) (j : Fin 12) (hj : j.val < 7) :
    cobblestoneNonce baseNonce i j = baseNonce j := by
  let bs := (natToFixedBytesBE 12 i).toList
  have hlen : bs.length = 12 := FixedBytes.length_toList _
  have hsplit : bs.take 7 ++ bs.drop 7 = bs := List.take_append_drop 7 bs
  have hos : os2ip bs = i := by
    rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hi (by decide))]
  have hdropLen : (bs.drop 7).length = 5 := by simp [List.length_drop, hlen]
  have happ := os2ip_append (bs.take 7) (bs.drop 7)
  rw [hsplit, hos, hdropLen] at happ
  have hlt5 : i < 256 ^ 5 := by simpa only [show (256 : ℕ) ^ 5 = 2 ^ 40 by decide] using hi
  have htake0 : os2ip (bs.take 7) = 0 := by
    by_contra hne
    have hpos : 1 ≤ os2ip (bs.take 7) := Nat.pos_of_ne_zero hne
    have hmul : 1 * 256 ^ 5 ≤ os2ip (bs.take 7) * 256 ^ 5 := Nat.mul_le_mul_right _ hpos
    rw [one_mul] at hmul
    omega
  have htakeEq : bs.take 7 = List.replicate 7 (0 : Byte) :=
    os2ip_injective_of_length_eq (by simp [List.length_take, hlen])
      (htake0.trans (os2ip_replicate_zero 7).symm)
  have hbyte0 : natToFixedBytesBE 12 i j = 0 := by
    have hget := congrArg (fun l => l[j.val]?) htakeEq
    have hlt7 : j.val < (bs.take 7).length := by simp [List.length_take, hlen]; omega
    simp only [List.getElem?_take_of_lt hj, bs, FixedBytes.toList, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, List.getElem?_replicate, hj, ↓reduceIte, Option.some.injEq] at hget
    exact hget
  apply Fin.ext
  simp [cobblestoneNonce, hbyte0]

/-- Plaintext chunk validity rule for Cobblestone ([C2SPChunkedEncryption], §Message chunking):
non-final chunks have exact length `16384` (16 KiB), and the final chunk has strictly shorter
length `< 16384` (and may be empty). -/
@[expose]
def cobblestoneChunkValid (_ : ℕ) (isFinal : Bool) (m : List Byte) : Bool :=
  if isFinal then decide (m.length < cobblestoneChunkSize) else m.length == cobblestoneChunkSize

/-- Layer-A `ChunkConfig` for Cobblestone (`c2sp.org/chunked-encryption`) at a given 96-bit
`baseNonce`. -/
@[expose]
def cobblestoneConfig (baseNonce : FixedBytes 12) :
    ChunkConfig (List Byte) Unit (FixedBytes 12) where
  nonce i _ := cobblestoneNonce baseNonce i
  ad _ _ := ()
  validChunk := cobblestoneChunkValid
  maxChunks := cobblestoneMaxChunks

/-- `cobblestoneConfig baseNonce` is `IndexInjective`. -/
theorem cobblestoneConfig_indexInjective (baseNonce : FixedBytes 12) :
    (cobblestoneConfig baseNonce).IndexInjective :=
  fun _ _ _ _ h₁ h₂ hn _ =>
    cobblestoneNonce_injective baseNonce
      (lt_of_lt_of_le h₁ (by decide : cobblestoneMaxChunks ≤ 2 ^ 96))
      (lt_of_lt_of_le h₂ (by decide : cobblestoneMaxChunks ≤ 2 ^ 96)) hn

/-- `cobblestoneConfig baseNonce` is `FinalityDisjoint` (no chunk has length both `= 16384` and
`< 16384`). -/
theorem cobblestoneConfig_finalityDisjoint (baseNonce : FixedBytes 12) :
    (cobblestoneConfig baseNonce).FinalityDisjoint := by
  intro _ m ⟨hfalse, htrue⟩
  simp only [cobblestoneConfig, cobblestoneChunkValid, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    decide_eq_true_eq] at hfalse htrue
  omega

/-- **Single-key Cobblestone (`c2sp.org/chunked-encryption`) ciphertext-integrity reduction
([C2SPChunkedEncryption], §§Message chunking and AEAD usage):** for any correct `NonceCipher` over
12-byte nonces whose `validNonce` accepts every Cobblestone chunk nonce, any chunked INT-CTXT
adversary's forgery probability under `MultiChunkConfig.single (cobblestoneConfig baseNonce)` is
bounded 1-to-1 by
`chunkCIToSingleCI (MultiChunkConfig.single (cobblestoneConfig baseNonce)) adversary` in
`E.intCtxtExperiment`. -/
theorem eval_chunkCIExperiment_cobblestone_true_le {K C : Type} [DecidableEq C]
    {E : NonceCipher K (List Byte) Unit C (FixedBytes 12)} (hE : E.Correct)
    {sampleKey : ProbComp K} {validNonce : FixedBytes 12 → Bool}
    (baseNonce : FixedBytes 12)
    (hValidN : ∀ i < cobblestoneMaxChunks, validNonce (cobblestoneNonce baseNonce i) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery Unit (List Byte) => Option (List C))
      (Option (ChunkCiphertext Unit C))) :
    (ProbComp.eval (chunkCIExperiment E sampleKey
        (MultiChunkConfig.single (cobblestoneConfig baseNonce)) adversary)) true ≤
      (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true) validNonce
        (chunkCIToSingleCI (MultiChunkConfig.single (cobblestoneConfig baseNonce))
          adversary))) true :=
  eval_chunkCIExperiment_true_le_of_indexInjective_finalityDisjoint hE
    (MultiChunkConfig.single_crossMsgNonceInjective fun _ _ _ _ h₁ h₂ hn =>
      cobblestoneConfig_indexInjective baseNonce h₁ h₂ hn rfl)
    (fun _ _ => cobblestoneConfig_finalityDisjoint baseNonce)
    (fun _ _ i hi _ => hValidN i hi) adversary

/-- **Single-key Cobblestone (`c2sp.org/chunked-encryption`) chosen-plaintext reduction
([C2SPChunkedEncryption], §AEAD usage):** under
`MultiChunkConfig.single (cobblestoneConfig baseNonce)`, `chunkCPAExperiment` has the exact same
output distribution as `E.cpaExperiment` run on
`chunkCPAToSingleCPA (MultiChunkConfig.single (cobblestoneConfig baseNonce)) valid adversary` for
both challenge bits `b = false` and `b = true`. -/
theorem eval_chunkCPAExperiment_cobblestone_eq_cpaExperiment {K C : Type}
    (E : NonceCipher K (List Byte) Unit C (FixedBytes 12)) (sampleKey : ProbComp K)
    (valid : List Byte → List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    (baseNonce : FixedBytes 12)
    (hValidN : ∀ i < cobblestoneMaxChunks, validNonce (cobblestoneNonce baseNonce i) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCPAQuery Unit (List Byte) => Option (List C)) Bool)
    (b : Bool) :
    ProbComp.eval (chunkCPAExperiment E sampleKey
        (MultiChunkConfig.single (cobblestoneConfig baseNonce)) valid adversary b) =
      ProbComp.eval (E.cpaExperiment sampleKey valid validNonce
        (chunkCPAToSingleCPA (MultiChunkConfig.single (cobblestoneConfig baseNonce))
          valid adversary) b) :=
  eval_chunkCPAExperiment_eq_cpaExperiment E sampleKey
    (MultiChunkConfig.single (cobblestoneConfig baseNonce)) valid validNonce
    (MultiChunkConfig.single_crossMsgNonceInjective fun _ _ _ _ h₁ h₂ hn =>
      cobblestoneConfig_indexInjective baseNonce h₁ h₂ hn rfl)
    (fun _ _ i hi _ => hValidN i hi) adversary b

/-- Canonical Cobblestone 16 KiB chunking ([C2SPChunkedEncryption], §Message chunking): splits
`msg` into full `16384`-byte chunks followed by a single strictly shorter (`< 16384`, possibly
empty) final chunk. -/
@[expose]
def cobblestoneChunk (msg : List Byte) : List (List Byte) :=
  if _ : msg.length < cobblestoneChunkSize then
    [msg]
  else
    msg.take cobblestoneChunkSize :: cobblestoneChunk (msg.drop cobblestoneChunkSize)
termination_by msg.length
decreasing_by
  simp only [List.length_drop]
  have : 0 < cobblestoneChunkSize := by decide
  omega

/-- Flattening `cobblestoneChunk msg` recovers `msg` identically. -/
@[simp, scoped grind =]
theorem cobblestoneChunk_flatten (msg : List Byte) :
    (cobblestoneChunk msg).flatten = msg := by
  fun_induction cobblestoneChunk msg with
  | case1 msg hlt => simp
  | case2 msg hge ih => simp [ih]

/-- Exact chunk count of `cobblestoneChunk msg`: `msg.length / 16384 + 1`. -/
@[simp, scoped grind =]
theorem length_cobblestoneChunk (msg : List Byte) :
    (cobblestoneChunk msg).length = msg.length / cobblestoneChunkSize + 1 := by
  fun_induction cobblestoneChunk msg with
  | case1 msg hlt => simp [Nat.div_eq_of_lt hlt]
  | case2 msg hge ih =>
    have hle : cobblestoneChunkSize ≤ msg.length := Nat.le_of_not_lt hge
    have hpos : 0 < cobblestoneChunkSize := by decide
    have hdiv : msg.length / cobblestoneChunkSize =
        (msg.length - cobblestoneChunkSize) / cobblestoneChunkSize + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hle]
      rw [Nat.add_div_right _ hpos]
    simp only [List.length_cons, ih, List.length_drop, hdiv]

/-- `cobblestoneChunk msg` produces a valid Cobblestone chunk list whenever
`msg.length / 16384 < 2 ^ 38`. -/
theorem cobblestoneChunk_validChunks (baseNonce : FixedBytes 12) (msg : List Byte)
    (hlen : msg.length / cobblestoneChunkSize < cobblestoneMaxChunks) :
    (cobblestoneConfig baseNonce).validChunks (cobblestoneChunk msg) = true := by
  rw [ChunkConfig.validChunks_eq_true]
  refine ⟨fun hnil => by have := congrArg List.length hnil; simp at this,
    by simp [cobblestoneConfig]; omega, ?_⟩
  clear hlen
  fun_induction cobblestoneChunk msg with
  | case1 msg hlt =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [cobblestoneConfig, cobblestoneChunkValid, hlt]
  | case2 msg hge ih =>
    intro i hi
    cases i with
    | zero =>
      have hlenPos : 0 < (cobblestoneChunk (msg.drop cobblestoneChunkSize)).length := by simp
      have hnotFin : (0 + 1 == (cobblestoneChunk (msg.drop cobblestoneChunkSize)).length + 1) =
          false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.length_cons, hnotFin, List.getElem_cons_zero, cobblestoneConfig,
        cobblestoneChunkValid, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, List.length_take]
      have : cobblestoneChunkSize ≤ msg.length := Nat.le_of_not_lt hge
      omega
    | succ i =>
      have hi' : i < (cobblestoneChunk (msg.drop cobblestoneChunkSize)).length := by
        simpa using hi
      simpa [cobblestoneConfig, cobblestoneChunkValid] using ih i hi'

/-- **Uniqueness of Cobblestone chunking ([C2SPChunkedEncryption], §Message chunking):**
`cobblestoneChunk` is the unique valid Cobblestone chunking of any byte string `msg`. -/
theorem cobblestoneChunk_unique (baseNonce : FixedBytes 12) {chunks : List (List Byte)}
    (hvalid : (cobblestoneConfig baseNonce).validChunks chunks = true) :
    chunks = cobblestoneChunk chunks.flatten := by
  obtain ⟨hne, hle, hall⟩ := (ChunkConfig.validChunks_eq_true _ _).mp hvalid
  clear hvalid hle
  induction chunks with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    cases rest with
    | nil =>
      have h0 := hall 0 (by simp)
      simp only [List.length_singleton, Nat.reduceAdd, beq_self_eq_true, List.getElem_cons_zero,
        cobblestoneConfig, cobblestoneChunkValid, ↓reduceIte, decide_eq_true_eq] at h0
      simp [cobblestoneChunk, h0]
    | cons c' rest' =>
      have h0 := hall 0 (by simp)
      have hnotFin : (0 + 1 == (c :: c' :: rest').length) = false := by
        simp only [List.length_cons, beq_eq_false_iff_ne]; omega
      simp only [hnotFin, List.getElem_cons_zero, cobblestoneConfig, cobblestoneChunkValid,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h0
      have hge : ¬ ((c ++ (c' :: rest').flatten).length < cobblestoneChunkSize) := by
        simp [h0]
      have hrec := ih (List.cons_ne_nil _ _) fun i hi => by
        simpa [cobblestoneConfig, cobblestoneChunkValid] using hall (i + 1) (Nat.succ_lt_succ hi)
      rw [List.flatten_cons, cobblestoneChunk]
      simp only [hge, ↓reduceDIte]
      rw [List.take_left' h0, List.drop_left' h0]
      exact congrArg (c :: ·) hrec

/-- Fixed HKDF-Expand domain-separation prefix for Cobblestone ([C2SPChunkedEncryption],
§Key derivation): `"c2sp.org/chunked-encryption@v1+"`. -/
@[expose]
def cobblestoneHKDFPrefix : List Byte :=
  "c2sp.org/chunked-encryption@v1+".toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- Cobblestone HKDF-Expand `info` parameter ([C2SPChunkedEncryption], §Key derivation):
`"c2sp.org/chunked-encryption@v1+" || aead || 0x00 || salt || context` (where Cobblestone uses a
fixed 24-byte `salt`). -/
@[expose]
def cobblestoneHKDFInfo (aead salt context : List Byte) : List Byte :=
  cobblestoneHKDFPrefix ++ aead ++ [0x00] ++ salt ++ context

/-- **Injectivity of Cobblestone HKDF-Expand `info` framing ([C2SPChunkedEncryption],
§Security analysis):** for null-free IANA AEAD names and equal-length salts (in particular
Cobblestone's fixed 24-byte salts), `cobblestoneHKDFInfo` uniquely determines
`(aead, salt, context)`. -/
theorem cobblestoneHKDFInfo_injective {aead₁ aead₂ salt₁ salt₂ ctx₁ ctx₂ : List Byte}
    (ha₁ : (0x00 : Byte) ∉ aead₁) (ha₂ : (0x00 : Byte) ∉ aead₂)
    (hs : salt₁.length = salt₂.length)
    (heq : cobblestoneHKDFInfo aead₁ salt₁ ctx₁ = cobblestoneHKDFInfo aead₂ salt₂ ctx₂) :
    aead₁ = aead₂ ∧ salt₁ = salt₂ ∧ ctx₁ = ctx₂ := by
  simp only [cobblestoneHKDFInfo, List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  simp only [List.singleton_append] at h1
  obtain ⟨rfl, hrest⟩ := (List.append_cons_inj_of_notMem_prefix ha₁ ha₂).mp h1
  obtain ⟨rfl, rfl⟩ := List.append_inj hrest hs
  exact ⟨rfl, rfl, rfl⟩

/-! ### Concrete instantiation 3: `c2sp.org/FLOE` segment AAD framing -/

/-- Maximum number of segments in FLOE with AES-GCM-256 (`2 ^ 40`, [C2SPFLOE], §Parameters). -/
abbrev floeMaxSegments : ℕ := 2 ^ 40

/-- 9-byte segment AAD for `c2sp.org/FLOE` ([C2SPFLOE], §Implementation `encryptSegment`):
8-byte big-endian segment position `I2BE(position, 8)` followed by `0x01` (final) or `0x00`
(non-final). -/
@[expose]
def floeAAD (position : ℕ) (isFinal : Bool) : FixedBytes 9 := fun j =>
  if h : j.val < 8 then
    natToFixedBytesBE 8 position ⟨j.val, h⟩
  else
    if isFinal then 0x01 else 0x00

/-- Exact injectivity of `floeAAD` across all 64-bit positions (and hence all valid FLOE segment
positions `< 2 ^ 40`, [C2SPFLOE], §Implementation). -/
theorem floeAAD_injective {p₁ p₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : p₁ < 2 ^ 64) (h₂ : p₂ < 2 ^ 64)
    (heq : floeAAD p₁ b₁ = floeAAD p₂ b₂) :
    p₁ = p₂ ∧ b₁ = b₂ := by
  have hlast := congrFun heq ⟨8, by decide⟩
  have hb : b₁ = b₂ := by
    simp only [floeAAD, show ¬ (8 < 8) by decide, ↓reduceDIte] at hlast
    cases b₁ <;> cases b₂ <;> simp_all
  have hpref : natToFixedBytesBE 8 p₁ = natToFixedBytesBE 8 p₂ := by
    funext j
    have hj := congrFun heq ⟨j.val, by omega⟩
    simpa [floeAAD, j.isLt] using hj
  have hos := congrArg (fun x : FixedBytes 8 => os2ip x.toList) hpref
  simp only [os2ip_natToFixedBytesBE] at hos
  have hpow : (256 : ℕ) ^ 8 = 2 ^ 64 := by decide
  rw [hpow, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hos
  exact ⟨hos, hb⟩

/-- Single-epoch Layer-A `ChunkConfig` for `c2sp.org/FLOE` parameterized by segment plaintext
capacity `segPlaintextLen` and per-segment nonce schedule `nonce`. This models FLOE's 9-byte
segment AAD (`floeAAD`), segment plaintext-length bounds, and `2 ^ 40` segment cap over a
single-epoch deterministic `NonceCipher` — omitting `FLOE_HEADER`, `FLOE_KDF` / per-`2 ^ 20`-segment
key rotation, 4-byte segment length headers, and randomized per-segment `aead_iv = RND(12)`. -/
@[expose]
def floeConfig {N : Type} (segPlaintextLen : ℕ) (nonce : ℕ → Bool → N) :
    ChunkConfig (List Byte) (FixedBytes 9) N where
  nonce := nonce
  ad := floeAAD
  validChunk _ isFinal m :=
    if isFinal then decide (m.length ≤ segPlaintextLen) else m.length == segPlaintextLen
  maxChunks := floeMaxSegments

/-- `floeConfig` is `FramingInjective` for every segment nonce schedule `nonce`, because `floeAAD`
alone separates `(position, isFinal)`. -/
theorem floeConfig_framingInjective {N : Type} (segPlaintextLen : ℕ) (nonce : ℕ → Bool → N) :
    (floeConfig segPlaintextLen nonce).FramingInjective :=
  fun _ _ _ _ h₁ h₂ _ ha =>
    floeAAD_injective
      (lt_of_lt_of_le h₁ (by decide : floeMaxSegments ≤ 2 ^ 64))
      (lt_of_lt_of_le h₂ (by decide : floeMaxSegments ≤ 2 ^ 64)) ha

/-! ### Concrete checked non-vacuity and boundary witnesses -/

/-- Minimal nonce-authenticating `NonceCipher` witness over `FixedBytes 12`: tags each plaintext
with its nonce and accepts decryption only under the exact same nonce. -/
private def witnessNonceCipher :
    NonceCipher Unit (List Byte) Unit (List Byte × FixedBytes 12) (FixedBytes 12) where
  encrypt _ m _ n := (m, n)
  decrypt _ c _ n := if c.2 == n then some c.1 else none

private theorem witnessNonceCipher_correct : witnessNonceCipher.Correct := by
  intro _ m _ n; simp [witnessNonceCipher]

private def witnessBaseNonce : FixedBytes 12 :=
  natToFixedBytesBE 12 0x0102030405060708090a0b0c

-- `age` STREAM nonce injectivity and exact byte layout at concrete boundaries.
private example :
    ageStreamNonce 0 false ≠ ageStreamNonce 0 true ∧
    ageStreamNonce 0 true ≠ ageStreamNonce 1 false ∧
    (ageStreamNonce 256 true).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] := by
  refine ⟨fun h => Bool.noConfusion (ageStreamNonce_injective (by decide) (by decide) h).2,
    fun h => Bool.noConfusion (ageStreamNonce_injective (by decide) (by decide) h).2, ?_⟩
  have h11 : (natToFixedBytesBE 11 256).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  refine List.ext_getElem (by simp [FixedBytes.length_toList]) fun i hi _ => ?_
  have hi12 : i < 12 := by simpa using hi
  by_cases h11i : i < 11
  · have hget := congrArg (fun l => l[i]?) h11
    simp only [FixedBytes.toList, List.getElem?_ofFn, h11i, ↓reduceDIte] at hget
    have hget' : (ageStreamNonce 256 true).toList[i]? = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :
        List Byte)[i]? := by
      simp only [FixedBytes.toList, List.getElem?_ofFn, hi12, ↓reduceDIte, ageStreamNonce, h11i]
      rw [hget]
      interval_cases i <;> decide
    exact Option.some.inj (by simpa [hi12] using hget')
  · have hiEq : i = 11 := by omega
    subst hiEq; rfl

-- Cobblestone XOR nonce: concrete 12-byte big-endian XOR output and 7-byte prefix invariance.
private example :
    (cobblestoneNonce witnessBaseNonce 0x0102).toList =
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0a, 0x0e] ∧
    cobblestoneNonce witnessBaseNonce 0 ≠ cobblestoneNonce witnessBaseNonce 1 := by
  refine ⟨?_, fun h => by
    have := cobblestoneNonce_injective witnessBaseNonce (by decide) (by decide) h; omega⟩
  have hbase : witnessBaseNonce.toList =
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  have hctr : (natToFixedBytesBE 12 0x0102).toList =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x02] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  refine List.ext_getElem (by simp [FixedBytes.length_toList]) fun i hi _ => ?_
  have hi12 : i < 12 := by simpa using hi
  have hb := congrArg (fun l => l[i]?) hbase
  have hc := congrArg (fun l => l[i]?) hctr
  simp only [FixedBytes.toList, List.getElem?_ofFn, hi12, ↓reduceDIte] at hb hc
  have hget : (cobblestoneNonce witnessBaseNonce 0x0102).toList[i]? =
      ([0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0a, 0x0e] :
        List Byte)[i]? := by
    simp only [FixedBytes.toList, List.getElem?_ofFn, hi12, ↓reduceDIte, cobblestoneNonce]
    interval_cases i <;> simp_all
  exact Option.some.inj (by simpa [hi12] using hget)

-- FLOE 9-byte segment AAD: concrete big-endian position + finality byte layout.
private example :
    (floeAAD 0x0102 true).toList = [0, 0, 0, 0, 0, 0, 1, 2, 1] ∧
    (floeAAD 0x0102 false).toList = [0, 0, 0, 0, 0, 0, 1, 2, 0] := by
  have h8 : (natToFixedBytesBE 8 0x0102).toList = [0, 0, 0, 0, 0, 0, 1, 2] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  have hfloe (b : Bool) : (floeAAD 0x0102 b).toList =
      [0, 0, 0, 0, 0, 0, 1, 2, if b then 1 else 0] := by
    refine List.ext_getElem (by simp [FixedBytes.length_toList]) fun i hi _ => ?_
    have hi9 : i < 9 := by simpa using hi
    by_cases h8i : i < 8
    · have hget := congrArg (fun l => l[i]?) h8
      simp only [FixedBytes.toList, List.getElem?_ofFn, h8i, ↓reduceDIte] at hget
      have hget' : (floeAAD 0x0102 b).toList[i]? =
          ([0, 0, 0, 0, 0, 0, 1, 2, if b then 1 else 0] : List Byte)[i]? := by
        simp only [FixedBytes.toList, List.getElem?_ofFn, hi9, ↓reduceDIte, floeAAD, h8i]
        rw [hget]
        interval_cases i <;> rfl
      exact Option.some.inj (by simpa [hi9] using hget')
    · have hiEq : i = 8 := by omega
      subst hiEq; cases b <;> rfl
  exact ⟨hfloe true, hfloe false⟩

-- Empty-payload vs. empty-final-chunk boundary contrast between `age` STREAM and Cobblestone.
private example :
    ageStreamConfig.validChunks [[]] = true ∧
    ageStreamConfig.validChunks [List.replicate ageChunkSize 0x41, []] = false ∧
    (cobblestoneConfig witnessBaseNonce).validChunks [[]] = true ∧
    (cobblestoneConfig witnessBaseNonce).validChunks
      [List.replicate cobblestoneChunkSize 0x41, []] = true := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp [ChunkConfig.validChunks, ageStreamConfig, ageStreamChunkValid]
  · simp only [ChunkConfig.validChunks, cobblestoneConfig, cobblestoneChunkValid]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, by decide⟩, ?_⟩
    simp

-- Concrete truncation and reordering rejection on `age` STREAM.
private example :
    let fullAge := List.replicate ageChunkSize (0x41 : Byte)
    let tailAge : List Byte := [0x42]
    let csAge := chunkEncrypt witnessNonceCipher ageStreamConfig () [fullAge, tailAge]
    chunkDecrypt witnessNonceCipher ageStreamConfig () csAge = some [fullAge, tailAge] ∧
    chunkDecrypt witnessNonceCipher ageStreamConfig () (csAge.take 1) = none ∧
    chunkDecrypt witnessNonceCipher ageStreamConfig ()
      [csAge[1]'(by simp [csAge]), csAge[0]'(by simp [csAge])] = none := by
  intro fullAge tailAge csAge
  have hvalid : ageStreamConfig.validChunks [fullAge, tailAge] = true := by
    rw [ChunkConfig.validChunks_eq_true]
    refine ⟨by simp, by decide, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [ageStreamConfig, ageStreamChunkValid, fullAge, tailAge]
  refine ⟨chunkDecrypt_chunkEncrypt witnessNonceCipher_correct ageStreamConfig () hvalid, ?_, ?_⟩
  · have hneq : ageStreamNonce 0 false ≠ ageStreamNonce 0 true :=
      fun h => by cases (ageStreamNonce_injective (by decide) (by decide) h).2
    simp [csAge, chunkEncrypt, chunkDecrypt, chunkDecryptAt, ageStreamConfig, witnessNonceCipher,
      hneq]
  · have hneq : ageStreamNonce 1 true ≠ ageStreamNonce 0 false :=
      fun h => by cases (ageStreamNonce_injective (by decide) (by decide) h).2
    simp [csAge, chunkEncrypt, chunkDecrypt, chunkDecryptAt, ageStreamConfig, witnessNonceCipher,
      hneq]

-- Concrete truncation and reordering rejection on Cobblestone.
private example :
    let fullCob := List.replicate cobblestoneChunkSize (0x41 : Byte)
    let tailCob : List Byte := [0x42]
    let cfg := cobblestoneConfig witnessBaseNonce
    let csCob := chunkEncrypt witnessNonceCipher cfg () [fullCob, tailCob]
    chunkDecrypt witnessNonceCipher cfg () csCob = some [fullCob, tailCob] ∧
    chunkDecrypt witnessNonceCipher cfg () (csCob.take 1) = none ∧
    chunkDecrypt witnessNonceCipher cfg ()
      [csCob[1]'(by simp [csCob]), csCob[0]'(by simp [csCob])] = none := by
  intro fullCob tailCob cfg csCob
  have hvalid : cfg.validChunks [fullCob, tailCob] = true := by
    rw [ChunkConfig.validChunks_eq_true]
    refine ⟨by simp, by decide, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [cfg, cobblestoneConfig, cobblestoneChunkValid, fullCob, tailCob]
  refine ⟨chunkDecrypt_chunkEncrypt witnessNonceCipher_correct cfg () hvalid,
    chunkDecrypt_take_eq_none_of_finalityDisjoint witnessNonceCipher_correct
      (cobblestoneConfig_finalityDisjoint witnessBaseNonce)
      (fun _ _ => ⟨rfl, rfl⟩) hvalid (by decide), ?_⟩
  have hneq : cobblestoneNonce witnessBaseNonce 1 ≠ cobblestoneNonce witnessBaseNonce 0 :=
    fun h => by have := cobblestoneNonce_injective witnessBaseNonce (by decide) (by decide) h; omega
  simp [csCob, chunkEncrypt, chunkDecrypt, chunkDecryptAt, cfg, cobblestoneConfig,
    witnessNonceCipher, hneq]

private def witnessAscii (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

-- Concrete `AgeHeaderBody` ABNF wire-byte serialization and negative `AgeStanza.valid` rejections.
private example :
    let s₁ : AgeStanza := ⟨[witnessAscii "X25519", witnessAscii "abc"], [], witnessAscii "body1"⟩
    let s₂ : AgeStanza := ⟨[witnessAscii "X25519", witnessAscii "abd"], [], witnessAscii "body1"⟩
    encodeAgeHeaderBody ⟨[s₁]⟩ =
      witnessAscii "age-encryption.org/v1\n-> X25519 abc\nbody1\n---" ∧
    encodeAgeHeaderBody ⟨[s₁]⟩ ≠ encodeAgeHeaderBody ⟨[s₂]⟩ ∧
    AgeHeaderBody.valid ⟨[s₁]⟩ = true ∧
    (AgeStanza.mk [witnessAscii "bad arg"] [] []).valid = false ∧
    (AgeStanza.mk [witnessAscii "bad\narg"] [] []).valid = false ∧
    (AgeStanza.mk [[0x7F]] [] []).valid = false ∧
    (AgeStanza.mk [witnessAscii "X25519"] [] (witnessAscii "bad=")).valid = false := by
  decide

end Cslib.Crypto.Protocols.AEAD
