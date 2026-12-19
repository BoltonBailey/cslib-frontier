/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.Sigma

/-!
# Online, chunked streaming, and random-access AEAD

This module formalizes a reusable Layer-A engine for online / chunked streaming and random-access
authenticated encryption (`STREAM` / `OAE2` style) over `Cslib.Crypto.NonceCipher`. Concrete C2SP
instantiations (`c2sp.org/age` STREAM, `c2sp.org/chunked-encryption` Cobblestone, and
`c2sp.org/FLOE`) live in `CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP`.

## Layer-A chunked AEAD engine

Given an underlying deterministic nonce-based AEAD cipher `E : NonceCipher K M D C N` and a
per-message `ChunkConfig M D N` specifying a chunk nonce schedule `nonce : ℕ → Bool → N`, an
associated-data schedule `ad : ℕ → Bool → D`, a chunk plaintext policy
`validChunk : ℕ → Bool → M → Bool`, and a chunk-count bound `maxChunks`:

* `chunkEncrypt` encrypts a chunk list `[m₀, …, m_{ℓ-1}]` under key `k`, tagging only the last
  chunk (`i + 1 == ℓ`) with `isFinal = true`.
* `chunkDecryptAt` performs authenticated random-access decryption of a single chunk `(i, isFinal)`
  within `i < maxChunks`, enforcing `validChunk i isFinal`.
* `chunkDecrypt` performs authenticated streaming decryption of a full ciphertext chunk list,
  rejecting empty streams, streams exceeding `maxChunks`, and any chunk decryption or validity
  failure.

Two complementary mechanisms prevent truncation, suffix extension, chunk reordering, duplication,
insertion, and deletion:

1. **Framing-separated schedules (`ChunkConfig.FramingInjective`):** `(i, isFinal) ↦ (nonce, ad)`
   is injective on `i < maxChunks` (realized via the nonce finality byte in [C2SPAge] §Payload and
   via the AAD finality byte in [C2SPFLOE] §Implementation).
2. **Index-injective, finality-disjoint schedules (`ChunkConfig.IndexInjective` and
   `ChunkConfig.FinalityDisjoint`):** `(nonce, ad)` determines `i < maxChunks` while non-final and
   final plaintexts satisfy disjoint validity predicates (realized in [C2SPChunkedEncryption]
   §§Message chunking and AEAD usage, where the nonce carries only the XOR'd counter and final
   chunks are strictly shorter than 16 KiB).

Under either mechanism, any forged ciphertext stream `cs' ≠ chunkEncrypt E cfg k chunks` that
decrypts deterministically yields a concrete fresh single-chunk AEAD forgery via `findForgedChunk`.
At the game level, `chunkCIToSingleCI` reduces multi-message chunked ciphertext integrity
(`chunkCIExperiment`) 1-to-1 to single-chunk nonce-based ciphertext integrity
(`NonceCipher.intCtxtExperiment`, following [BonehShoup2023], Section 9.5, Attack Game 9.3, printed
p. 379), and `chunkCPAToSingleCPA` gives an exact distribution identity between multi-message
chunked left-or-right IND-CPA (`chunkCPAExperiment`) and `NonceCipher.cpaExperiment`
([BonehShoup2023], Section 5.5, Attack Game 5.3, printed p. 202).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.ChunkConfig`, `Cslib.Crypto.Protocols.AEAD.ChunkConfig.validChunks`,
  `Cslib.Crypto.Protocols.AEAD.ChunkConfig.FramingInjective`,
  `Cslib.Crypto.Protocols.AEAD.ChunkConfig.IndexInjective`,
  `Cslib.Crypto.Protocols.AEAD.ChunkConfig.FinalityDisjoint`: single-message chunked AEAD framing
  configuration, chunk-list validity, and separation properties.
* `Cslib.Crypto.Protocols.AEAD.chunkEncrypt`, `Cslib.Crypto.Protocols.AEAD.chunkDecryptAt`,
  `Cslib.Crypto.Protocols.AEAD.chunkDecrypt`, `Cslib.Crypto.Protocols.AEAD.chunkRecords`,
  `Cslib.Crypto.Protocols.AEAD.findForgedChunk`: streaming encryption, random-access and streaming
  decryption, honest record log, and computable single-chunk forgery extractor.
* `Cslib.Crypto.Protocols.AEAD.MultiChunkConfig`,
  `Cslib.Crypto.Protocols.AEAD.MultiChunkConfig.single`,
  `Cslib.Crypto.Protocols.AEAD.MultiChunkConfig.CrossMsgNonceInjective`: multi-message chunk
  schedule and cross-message nonce injectivity predicate.
* `Cslib.Crypto.Protocols.AEAD.ChunkCIQuery`, `Cslib.Crypto.Protocols.AEAD.ChunkCiphertext`,
  `Cslib.Crypto.Protocols.AEAD.ChunkCIState`, `Cslib.Crypto.Protocols.AEAD.chunkCIOracle`,
  `Cslib.Crypto.Protocols.AEAD.chunkCIExperiment`,
  `Cslib.Crypto.Protocols.AEAD.chunkCIToSingleCI`: multi-message chunked INT-CTXT experiment and
  1-to-1 forgery reduction to `NonceCipher.intCtxtExperiment`.
* `Cslib.Crypto.Protocols.AEAD.ChunkCPAQuery`, `Cslib.Crypto.Protocols.AEAD.validChunkPair`,
  `Cslib.Crypto.Protocols.AEAD.chunkCPAOracle`, `Cslib.Crypto.Protocols.AEAD.chunkCPAExperiment`,
  `Cslib.Crypto.Protocols.AEAD.chunkCPAToSingleCPA`: chunked left-or-right IND-CPA experiment and
  exact reduction to `NonceCipher.cpaExperiment`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.chunkDecryptAt_chunkEncrypt`,
  `Cslib.Crypto.Protocols.AEAD.chunkDecrypt_chunkEncrypt`: random-access and streaming decryption
  correctness for every `NonceCipher.Correct` cipher.
* `Cslib.Crypto.Protocols.AEAD.forged_chunk_at_mismatch`,
  `Cslib.Crypto.Protocols.AEAD.forged_last_chunk_of_truncation`,
  `Cslib.Crypto.Protocols.AEAD.chunkDecrypt_take_eq_none_of_finalityDisjoint`,
  `Cslib.Crypto.Protocols.AEAD.exists_forged_chunk_of_framingInjective`,
  `Cslib.Crypto.Protocols.AEAD.exists_forged_chunk_of_indexInjective_finalityDisjoint`,
  `Cslib.Crypto.Protocols.AEAD.findForgedChunk_of_framingInjective`,
  `Cslib.Crypto.Protocols.AEAD.findForgedChunk_of_indexInjective_finalityDisjoint`: concrete
  forgery extraction for reordering, duplication, deletion, suffix extension, and truncation.
* `Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_true_le_of_framingInjective`,
  `Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_true_le_of_indexInjective_finalityDisjoint`:
  exact 1-to-1 chunked-to-single-chunk INT-CTXT forgery reductions.
* `Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_eq_cpaExperiment`: exact distribution
  equality reducing chunked left-or-right IND-CPA to `NonceCipher.cpaExperiment`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed p. 202) and Section 9.5 (Attack Game 9.3, printed
  pp. 378–379).
* [F. Valsorda and C2SP Contributors, *age: File Encryption Format*][C2SPAge], Section "Payload".
* [F. Valsorda and C2SP Contributors, *Chunked Encryption*][C2SPChunkedEncryption], Sections
  "Message chunking" and "AEAD usage".
* [Snowflake and C2SP Contributors, *Fast Lightweight Online Encryption (FLOE)*][C2SPFLOE],
  Section "Implementation".
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Cslib Probability
open Cslib.Crypto.NonceCipher (EncQuery Forgery IntCtxtState)

/-! ### Layer-A chunked streaming and random-access AEAD engine -/

/-- Per-message framing configuration for a chunked streaming and random-access AEAD cipher over
chunk plaintexts `M`, associated data `D`, and nonces `N`. -/
structure ChunkConfig (M D N : Type) where
  /-- AEAD nonce assigned to chunk index `i` (`0`-indexed) and finality flag `isFinal`. -/
  nonce : ℕ → Bool → N
  /-- AEAD associated data assigned to chunk index `i` and finality flag `isFinal`. -/
  ad : ℕ → Bool → D
  /-- Plaintext validity predicate for chunk index `i` and finality flag `isFinal`. -/
  validChunk : ℕ → Bool → M → Bool := fun _ _ _ => true
  /-- Inclusive upper bound on the number of chunks in a single message (strict upper bound on
  0-based chunk indices `i < maxChunks`). -/
  maxChunks : ℕ

section LayerA

variable {K M D C N : Type}

/-- A plaintext chunk list is valid under `cfg` when it is non-empty, has at most `cfg.maxChunks`
chunks, and every chunk `i` satisfies `cfg.validChunk i (i + 1 == chunks.length)`. -/
@[expose]
def ChunkConfig.validChunks (cfg : ChunkConfig M D N) (chunks : List M) : Bool :=
  !chunks.isEmpty && decide (chunks.length ≤ cfg.maxChunks) &&
    chunks.zipIdx.all fun p => cfg.validChunk p.2 (p.2 + 1 == chunks.length) p.1

/-- Characterization of `ChunkConfig.validChunks`. -/
@[simp, scoped grind =]
theorem ChunkConfig.validChunks_eq_true (cfg : ChunkConfig M D N) (chunks : List M) :
    cfg.validChunks chunks = true ↔
      chunks ≠ [] ∧ chunks.length ≤ cfg.maxChunks ∧
        ∀ (i : ℕ) (hi : i < chunks.length),
          cfg.validChunk i (i + 1 == chunks.length) chunks[i] = true := by
  simp only [ChunkConfig.validChunks, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨hne, hle⟩, hall⟩
    refine ⟨hne, hle, fun i hi => hall (chunks[i], i) ?_⟩
    simp [hi]
  · rintro ⟨hne, hle, hall⟩
    refine ⟨⟨hne, hle⟩, fun ⟨m, i⟩ hget => ?_⟩
    have hi : i < chunks.length := (List.getElem?_eq_some_iff.mp hget).1
    have hm : chunks[i] = m := (List.getElem?_eq_some_iff.mp hget).2
    simpa only [hm] using hall i hi

/-- Online streaming encryption of a chunk list under key `k` and framing configuration `cfg`:
chunk `i` (`0 ≤ i < chunks.length`) is encrypted with `isFinal = (i + 1 == chunks.length)`. -/
@[expose]
def chunkEncrypt (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) : List C :=
  chunks.mapIdx fun i m =>
    let isFinal := i + 1 == chunks.length
    E.encrypt k m (cfg.ad i isFinal) (cfg.nonce i isFinal)

/-- Encrypting the empty list yields the empty list. -/
@[simp, scoped grind =]
theorem chunkEncrypt_nil (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N) (k : K) :
    chunkEncrypt E cfg k [] = [] := rfl

/-- `chunkEncrypt` preserves chunk count. -/
@[simp, scoped grind =]
theorem length_chunkEncrypt (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) :
    (chunkEncrypt E cfg k chunks).length = chunks.length := by
  simp [chunkEncrypt]

/-- Indexing into `chunkEncrypt` yields the `i`-th encrypted chunk with `isFinal = (i + 1 == ℓ)`. -/
@[simp, scoped grind =]
theorem getElem_chunkEncrypt (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) (i : ℕ) (hi : i < (chunkEncrypt E cfg k chunks).length) :
    (chunkEncrypt E cfg k chunks)[i] =
      E.encrypt k (chunks[i]'(by simpa using hi))
        (cfg.ad i (i + 1 == chunks.length)) (cfg.nonce i (i + 1 == chunks.length)) := by
  simp [chunkEncrypt]

/-- Authenticated random-access decryption of a single ciphertext chunk `c` at index `i` with
finality flag `isFinal`: checks `i < cfg.maxChunks`, decrypts via `E.decrypt`, and enforces
`cfg.validChunk i isFinal`. -/
@[expose]
def chunkDecryptAt (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (i : ℕ) (isFinal : Bool) (c : C) : Option M :=
  if i < cfg.maxChunks then
    match E.decrypt k c (cfg.ad i isFinal) (cfg.nonce i isFinal) with
    | some m => if cfg.validChunk i isFinal m then some m else none
    | none => none
  else
    none

/-- Exact specification of `chunkDecryptAt`. -/
@[simp, scoped grind =]
theorem chunkDecryptAt_eq_some_iff (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (i : ℕ) (isFinal : Bool) (c : C) (m : M) :
    chunkDecryptAt E cfg k i isFinal c = some m ↔
      i < cfg.maxChunks ∧
      E.decrypt k c (cfg.ad i isFinal) (cfg.nonce i isFinal) = some m ∧
      cfg.validChunk i isFinal m = true := by
  unfold chunkDecryptAt
  by_cases hi : i < cfg.maxChunks
  · simp only [hi, ↓reduceIte, true_and]
    cases hdec : E.decrypt k c (cfg.ad i isFinal) (cfg.nonce i isFinal) with
    | none => simp
    | some m' =>
      by_cases hv : cfg.validChunk i isFinal m' = true
      · simp only [hv, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => ⟨h, h ▸ hv⟩, fun h => h.1⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff,
          not_and]
        rintro rfl
        exact hv
  · simp [hi]

/-- Authenticated streaming decryption of a ciphertext chunk list `cs`: rejects empty lists and
lists exceeding `cfg.maxChunks`, and decrypts every chunk `i` via `chunkDecryptAt` with
`isFinal = (i + 1 == cs.length)`. -/
@[expose]
def chunkDecrypt (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (cs : List C) : Option (List M) :=
  if cs.isEmpty || decide (cfg.maxChunks < cs.length) then none
  else cs.zipIdx.mapM fun p =>
    chunkDecryptAt E cfg k p.2 (p.2 + 1 == cs.length) p.1

/-- An empty ciphertext stream always fails decryption. -/
@[simp, scoped grind =]
theorem chunkDecrypt_nil (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N) (k : K) :
    chunkDecrypt E cfg k [] = none := rfl

/-- A ciphertext stream exceeding `cfg.maxChunks` chunks always fails decryption. -/
theorem chunkDecrypt_eq_none_of_maxChunks_lt (E : NonceCipher K M D C N)
    (cfg : ChunkConfig M D N) (k : K) {cs : List C} (h : cfg.maxChunks < cs.length) :
    chunkDecrypt E cfg k cs = none := by
  unfold chunkDecrypt
  have hcond : (cs.isEmpty || decide (cfg.maxChunks < cs.length)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr h
  simp only [hcond, ↓reduceIte]

/-- Exact characterization of `chunkDecrypt E cfg k cs = some ms`. -/
theorem chunkDecrypt_eq_some_iff (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (cs : List C) (ms : List M) :
    chunkDecrypt E cfg k cs = some ms ↔
      cs ≠ [] ∧ cs.length ≤ cfg.maxChunks ∧ ms.length = cs.length ∧
      ∀ (i : ℕ) (hi : i < cs.length),
        chunkDecryptAt E cfg k i (i + 1 == cs.length) cs[i] = ms[i]? := by
  unfold chunkDecrypt
  by_cases hbad : (cs.isEmpty || decide (cfg.maxChunks < cs.length)) = true
  · simp only [hbad, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hne hle
    simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hbad
    rcases hbad with rfl | hgt
    · exact absurd rfl hne
    · omega
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, List.mapM_eq_some_iff_forall₂,
      List.forall₂_iff_get, List.length_zipIdx]
    simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or, not_lt] at hbad
    constructor
    · rintro ⟨hlen, hall⟩
      refine ⟨hbad.1, hbad.2, hlen.symm, fun i hi => ?_⟩
      rw [List.getElem?_eq_getElem (hlen ▸ hi)]
      simpa using hall i (by simpa using hi) (hlen ▸ hi)
    · rintro ⟨_, _, hlen, hall⟩
      refine ⟨hlen.symm, fun i hi hi' => ?_⟩
      simpa [List.getElem?_eq_getElem hi'] using hall i (by simpa using hi)

/-- Single-chunk random-access decryption inverts single-chunk encryption. -/
theorem chunkDecryptAt_encrypt {E : NonceCipher K M D C N} (hE : E.Correct)
    (cfg : ChunkConfig M D N) (k : K) {i : ℕ} (hi : i < cfg.maxChunks) (isFinal : Bool)
    {m : M} (hm : cfg.validChunk i isFinal m = true) :
    chunkDecryptAt E cfg k i isFinal (E.encrypt k m (cfg.ad i isFinal) (cfg.nonce i isFinal)) =
      some m := by
  rw [chunkDecryptAt_eq_some_iff]
  exact ⟨hi, hE k m (cfg.ad i isFinal) (cfg.nonce i isFinal), hm⟩

/-- **Random-access correctness:** `chunkDecryptAt` recovers the `i`-th plaintext chunk directly
from the `i`-th ciphertext chunk of `chunkEncrypt E cfg k chunks`. -/
theorem chunkDecryptAt_chunkEncrypt {E : NonceCipher K M D C N} (hE : E.Correct)
    (cfg : ChunkConfig M D N) (k : K) {chunks : List M} (hvalid : cfg.validChunks chunks = true)
    (i : ℕ) (hi : i < chunks.length) :
    chunkDecryptAt E cfg k i (i + 1 == chunks.length)
      ((chunkEncrypt E cfg k chunks)[i]'(by simp [hi])) = some chunks[i] := by
  obtain ⟨_, hle, hall⟩ := (cfg.validChunks_eq_true chunks).mp hvalid
  simpa using chunkDecryptAt_encrypt hE cfg k (lt_of_lt_of_le hi hle)
    (i + 1 == chunks.length) (hall i hi)

/-- **Streaming correctness:** `chunkDecrypt` recovers every valid plaintext chunk list encrypted
by `chunkEncrypt`. -/
theorem chunkDecrypt_chunkEncrypt {E : NonceCipher K M D C N} (hE : E.Correct)
    (cfg : ChunkConfig M D N) (k : K) {chunks : List M} (hvalid : cfg.validChunks chunks = true) :
    chunkDecrypt E cfg k (chunkEncrypt E cfg k chunks) = some chunks := by
  obtain ⟨hne, hle, _⟩ := (cfg.validChunks_eq_true chunks).mp hvalid
  rw [chunkDecrypt_eq_some_iff]
  refine ⟨fun hnil => hne (List.eq_nil_of_length_eq_zero (by
      simpa using congrArg List.length hnil)),
    by simpa using hle, by simp, fun i hi => ?_⟩
  have hi' : i < chunks.length := by simpa using hi
  simpa [hi'] using chunkDecryptAt_chunkEncrypt hE cfg k hvalid i hi'

/-! ### Structural integrity and deterministic single-chunk forgery extraction -/

/-- `(chunkIndex, isFinal) ↦ (nonce, ad)` is injective on valid chunk indices `< maxChunks`
(satisfied by `age` STREAM via the nonce finality byte and by `FLOE` via the AAD finality byte). -/
@[expose]
def ChunkConfig.FramingInjective (cfg : ChunkConfig M D N) : Prop :=
  ∀ ⦃i₁ i₂ : ℕ⦄ ⦃b₁ b₂ : Bool⦄, i₁ < cfg.maxChunks → i₂ < cfg.maxChunks →
    cfg.nonce i₁ b₁ = cfg.nonce i₂ b₂ → cfg.ad i₁ b₁ = cfg.ad i₂ b₂ →
    i₁ = i₂ ∧ b₁ = b₂

/-- `(nonce, ad)` uniquely determines `chunkIndex` on `< maxChunks` (satisfied by framing-injective
schedules as well as Cobblestone's XOR counter without a finality flag). -/
@[expose]
def ChunkConfig.IndexInjective (cfg : ChunkConfig M D N) : Prop :=
  ∀ ⦃i₁ i₂ : ℕ⦄ ⦃b₁ b₂ : Bool⦄, i₁ < cfg.maxChunks → i₂ < cfg.maxChunks →
    cfg.nonce i₁ b₁ = cfg.nonce i₂ b₂ → cfg.ad i₁ b₁ = cfg.ad i₂ b₂ →
    i₁ = i₂

/-- Framing injectivity implies index injectivity. -/
theorem ChunkConfig.FramingInjective.indexInjective {cfg : ChunkConfig M D N}
    (h : cfg.FramingInjective) : cfg.IndexInjective :=
  fun _ _ _ _ hi₁ hi₂ hn ha => (h hi₁ hi₂ hn ha).1

/-- Non-final and final plaintext validity predicates are mutually exclusive (satisfied by
Cobblestone, where non-final chunks have length `16384` and final chunks have length `< 16384`). -/
@[expose]
def ChunkConfig.FinalityDisjoint (cfg : ChunkConfig M D N) : Prop :=
  ∀ i m, ¬ (cfg.validChunk i false m = true ∧ cfg.validChunk i true m = true)

/-- The honest list of single-chunk `Forgery` records emitted by `chunkEncrypt E cfg k chunks`. -/
@[expose]
def chunkRecords (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) : List (Forgery C D N) :=
  chunks.mapIdx fun i m =>
    let isFinal := i + 1 == chunks.length
    ⟨E.encrypt k m (cfg.ad i isFinal) (cfg.nonce i isFinal), cfg.ad i isFinal, cfg.nonce i isFinal⟩

/-- `chunkRecords` has one record per plaintext chunk. -/
@[simp, scoped grind =]
theorem length_chunkRecords (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) :
    (chunkRecords E cfg k chunks).length = chunks.length := by
  simp [chunkRecords]

/-- Membership characterization for `chunkRecords`. -/
theorem mem_chunkRecords_iff (E : NonceCipher K M D C N) (cfg : ChunkConfig M D N)
    (k : K) (chunks : List M) (r : Forgery C D N) :
    r ∈ chunkRecords E cfg k chunks ↔
      ∃ (j : ℕ) (hj : j < chunks.length),
        let isFinal := j + 1 == chunks.length
        r = ⟨E.encrypt k chunks[j] (cfg.ad j isFinal) (cfg.nonce j isFinal),
          cfg.ad j isFinal, cfg.nonce j isFinal⟩ := by
  simp only [chunkRecords, List.mem_iff_getElem, List.length_mapIdx, List.getElem_mapIdx]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Computable single-chunk forgery extractor: scans a ciphertext chunk list `cs'` under `cfg` and
returns the first `(ct, ad, nonce)` forgery record absent from the honest single-chunk `log`. -/
@[expose]
def findForgedChunk [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (cfg : ChunkConfig M D N) (log : List (Forgery C D N)) (cs' : List C) :
    Option (Forgery C D N) :=
  (cs'.zipIdx.map fun p =>
    let isFinal := p.2 + 1 == cs'.length
    Forgery.mk p.1 (cfg.ad p.2 isFinal) (cfg.nonce p.2 isFinal)).find?
      (fun r => decide (r ∉ log))

/-- Every record returned by `findForgedChunk` on a decrypting stream `cs'` is absent from `log`,
originates from a concrete chunk index `i < cs'.length`, and decrypts under `E`. -/
theorem findForgedChunk_spec [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {cfg : ChunkConfig M D N} {k : K}
    {log : List (Forgery C D N)} {cs' : List C} {ms' : List M} {r : Forgery C D N}
    (hdec : chunkDecrypt E cfg k cs' = some ms')
    (hfind : findForgedChunk cfg log cs' = some r) :
    r ∉ log ∧ (E.decrypt k r.ct r.ad r.nonce).isSome = true ∧
      ∃ (i : ℕ) (hi : i < cs'.length),
        let isFinal := i + 1 == cs'.length
        r = ⟨cs'[i], cfg.ad i isFinal, cfg.nonce i isFinal⟩ := by
  obtain ⟨_, _, hmsLen, hall⟩ := (chunkDecrypt_eq_some_iff E cfg k cs' ms').mp hdec
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [decide_eq_true_eq] at hpred
  simp only [List.mem_map, List.mem_zipIdx_iff_getElem?] at hmem
  rcases hmem with ⟨⟨c, i⟩, hget, rfl⟩
  have hi : i < cs'.length := (List.getElem?_eq_some_iff.mp hget).1
  have hc : cs'[i] = c := (List.getElem?_eq_some_iff.mp hget).2
  have hgetMs : ms'[i]? = some (ms'[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hci := (chunkDecryptAt_eq_some_iff ..).mp ((hall i hi).trans hgetMs)
  refine ⟨hpred, ?_, i, hi, by simp [hc]⟩
  simp [← hc, hci.2.1]

/-- `findForgedChunk` returns `some` whenever some chunk index `i < cs'.length` is absent from
`log`. -/
theorem findForgedChunk_isSome_of_exists [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {cfg : ChunkConfig M D N} {log : List (Forgery C D N)} {cs' : List C}
    {i : ℕ} (hi : i < cs'.length)
    (hnot : (⟨cs'[i], cfg.ad i (i + 1 == cs'.length), cfg.nonce i (i + 1 == cs'.length)⟩ :
      Forgery C D N) ∉ log) :
    (findForgedChunk cfg log cs').isSome = true := by
  rw [findForgedChunk, List.find?_isSome]
  refine ⟨⟨cs'[i], cfg.ad i (i + 1 == cs'.length), cfg.nonce i (i + 1 == cs'.length)⟩, ?_,
    by simpa⟩
  refine List.mem_map.mpr ⟨(cs'[i], i), ?_, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simp [hi]

/-- **Structural forgery at any mismatching position (reordering, duplication, insertion, deletion,
suffix extension, or ciphertext modification):** under `cfg.IndexInjective`, if a decrypting stream
`cs'` either extends past `chunks.length` at position `i` or differs from
`(chunkEncrypt E cfg k chunks)[i]` at position `i`, then chunk `i` itself is a fresh single-chunk
AEAD forgery absent from `chunkRecords E cfg k chunks`. -/
theorem forged_chunk_at_mismatch {E : NonceCipher K M D C N} {cfg : ChunkConfig M D N}
    (hinj : cfg.IndexInjective) {k : K} {chunks : List M} (hchunks : chunks.length ≤ cfg.maxChunks)
    {cs' : List C} {ms' : List M} (hdec : chunkDecrypt E cfg k cs' = some ms')
    {i : ℕ} (hi : i < cs'.length)
    (hmis : ∀ (hlt : i < chunks.length),
      cs'[i] ≠ (chunkEncrypt E cfg k chunks)[i]'(by simpa using hlt)) :
    let isFinal := i + 1 == cs'.length
    (⟨cs'[i], cfg.ad i isFinal, cfg.nonce i isFinal⟩ : Forgery C D N) ∉
        chunkRecords E cfg k chunks ∧
      E.decrypt k cs'[i] (cfg.ad i isFinal) (cfg.nonce i isFinal) = ms'[i]? := by
  obtain ⟨_, hcsLe, hmsLen, hall⟩ := (chunkDecrypt_eq_some_iff E cfg k cs' ms').mp hdec
  have hgetMs : ms'[i]? = some (ms'[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hci := (chunkDecryptAt_eq_some_iff ..).mp ((hall i hi).trans hgetMs)
  refine ⟨fun hmem => ?_, hgetMs ▸ hci.2.1⟩
  obtain ⟨j, hj, heq⟩ := (mem_chunkRecords_iff E cfg k chunks _).mp hmem
  simp only [Forgery.mk.injEq] at heq
  have hij : i = j := hinj (lt_of_lt_of_le hi hcsLe) (lt_of_lt_of_le hj hchunks) heq.2.2 heq.2.1
  subst hij
  exact hmis hj (by simpa using heq.1)

private theorem chunkDecrypt_take_last {E : NonceCipher K M D C N} {cfg : ChunkConfig M D N}
    {k : K} {chunks : List M} {m : ℕ} (hm0 : 0 < m) (hmlt : m < chunks.length)
    {ms' : List M}
    (hdec : chunkDecrypt E cfg k ((chunkEncrypt E cfg k chunks).take m) = some ms') :
    ms'.length = m ∧
      (m - 1 < cfg.maxChunks ∧
       E.decrypt k ((chunkEncrypt E cfg k chunks)[m - 1]'(by rw [length_chunkEncrypt]; omega))
         (cfg.ad (m - 1) true) (cfg.nonce (m - 1) true) = ms'[m - 1]? ∧
       ∀ (hm : m - 1 < ms'.length), cfg.validChunk (m - 1) true ms'[m - 1] = true) := by
  obtain ⟨_, _, hmsLen, hall⟩ := (chunkDecrypt_eq_some_iff E cfg k _ ms').mp hdec
  have htakeLen : ((chunkEncrypt E cfg k chunks).take m).length = m := by
    simp [List.length_take, Nat.min_eq_left hmlt.le]
  have hi : m - 1 < ((chunkEncrypt E cfg k chunks).take m).length := by omega
  have hgetMs : ms'[m - 1]? = some (ms'[m - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hci := (chunkDecryptAt_eq_some_iff ..).mp ((hall (m - 1) hi).trans hgetMs)
  have hfin : (m - 1 + 1 == ((chunkEncrypt E cfg k chunks).take m).length) = true := by
    rw [htakeLen]; simp [Nat.sub_add_cancel hm0]
  simp only [hfin, List.getElem_take] at hci
  exact ⟨htakeLen ▸ hmsLen, hci.1, hgetMs ▸ hci.2.1, fun _ => hci.2.2⟩

/-- **Truncation forgery under framing-separated schedules (`age` STREAM, `FLOE`):** if a proper
non-empty prefix `(chunkEncrypt E cfg k chunks).take m` (`0 < m < chunks.length`) decrypts, then
the new final chunk `m - 1` is specifically a fresh single-chunk AEAD forgery. -/
theorem forged_last_chunk_of_truncation {E : NonceCipher K M D C N} {cfg : ChunkConfig M D N}
    (hframe : cfg.FramingInjective) {k : K} {chunks : List M}
    (hchunks : chunks.length ≤ cfg.maxChunks) {m : ℕ} (hm0 : 0 < m) (hmlt : m < chunks.length)
    {ms' : List M}
    (hdec : chunkDecrypt E cfg k ((chunkEncrypt E cfg k chunks).take m) = some ms') :
    let cs := chunkEncrypt E cfg k chunks
    (⟨cs[m - 1]'(by rw [length_chunkEncrypt]; omega), cfg.ad (m - 1) true,
        cfg.nonce (m - 1) true⟩ :
        Forgery C D N) ∉ chunkRecords E cfg k chunks ∧
      E.decrypt k (cs[m - 1]'(by rw [length_chunkEncrypt]; omega))
        (cfg.ad (m - 1) true) (cfg.nonce (m - 1) true) = ms'[m - 1]? := by
  obtain ⟨_, _, hdecLast, _⟩ := chunkDecrypt_take_last hm0 hmlt hdec
  refine ⟨fun hmem => ?_, hdecLast⟩
  obtain ⟨j, hj, heq⟩ := (mem_chunkRecords_iff E cfg k chunks _).mp hmem
  simp only [Forgery.mk.injEq] at heq
  obtain ⟨hij, hbf⟩ := hframe (lt_of_lt_of_le (by omega) hchunks)
    (lt_of_lt_of_le hj hchunks) heq.2.2 heq.2.1
  have hfalse : (j + 1 == chunks.length) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  rw [hfalse] at hbf
  exact Bool.noConfusion hbf

/-- **Unconditional rejection of unmodified truncated prefixes under finality-disjoint schedules
(Cobblestone):** when `(nonce, ad)` is finality-independent and `cfg.FinalityDisjoint` holds, any
proper prefix `(chunkEncrypt E cfg k chunks).take m` (`m < chunks.length`, including `m = 0`) of a
valid ciphertext is deterministically rejected whenever `E.Correct` holds. -/
theorem chunkDecrypt_take_eq_none_of_finalityDisjoint {E : NonceCipher K M D C N}
    (hE : E.Correct) {cfg : ChunkConfig M D N} (hdisj : cfg.FinalityDisjoint)
    (hconst : ∀ i < cfg.maxChunks, cfg.nonce i true = cfg.nonce i false ∧
      cfg.ad i true = cfg.ad i false)
    {k : K} {chunks : List M} (hvalid : cfg.validChunks chunks = true)
    {m : ℕ} (hmlt : m < chunks.length) :
    chunkDecrypt E cfg k ((chunkEncrypt E cfg k chunks).take m) = none := by
  by_cases hm0 : 0 < m
  · by_contra hne
    obtain ⟨ms', hdec⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨_, hle, hall⟩ := (cfg.validChunks_eq_true chunks).mp hvalid
    obtain ⟨hmsLen, _, hdecLast, hvalLast⟩ := chunkDecrypt_take_last hm0 hmlt hdec
    have hfinFalse : (m - 1 + 1 == chunks.length) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    obtain ⟨hnEq, haEq⟩ := hconst (m - 1) (by omega)
    have hdec' := hE k chunks[m - 1] (cfg.ad (m - 1) false) (cfg.nonce (m - 1) false)
    have hgetMs : ms'[m - 1]? = some (ms'[m - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [getElem_chunkEncrypt, hfinFalse, hnEq, haEq, hdec', hgetMs,
      Option.some.injEq] at hdecLast
    have horig := hall (m - 1) (by omega)
    simp only [hfinFalse] at horig
    exact hdisj (m - 1) chunks[m - 1] ⟨horig, hdecLast ▸ hvalLast (by omega)⟩
  · simp [Nat.eq_zero_of_not_pos hm0]

private theorem exists_mismatch_or_proper_prefix {E : NonceCipher K M D C N}
    {cfg : ChunkConfig M D N} {k : K} {chunks : List M} {cs' : List C}
    (hne : cs' ≠ []) (hdiff : cs' ≠ chunkEncrypt E cfg k chunks) :
    (∃ (i : ℕ) (hi : i < cs'.length),
      ∀ (hlt : i < chunks.length), cs'[i] ≠ (chunkEncrypt E cfg k chunks)[i]'(by simpa using hlt)) ∨
    (0 < cs'.length ∧ cs'.length < chunks.length ∧
      cs' = (chunkEncrypt E cfg k chunks).take cs'.length) := by
  by_cases hex : ∃ (i : ℕ) (hi : i < cs'.length),
      ∀ (hlt : i < chunks.length), cs'[i] ≠ (chunkEncrypt E cfg k chunks)[i]'(by simpa using hlt)
  · exact Or.inl hex
  · right
    push Not at hex
    have hpos : 0 < cs'.length := List.length_pos_of_ne_nil hne
    have hlt : cs'.length < chunks.length := by
      rcases lt_trichotomy cs'.length chunks.length with hlt | heq | hgt
      · exact hlt
      · exfalso
        exact hdiff (List.ext_getElem (by simpa using heq) fun i hi _ => (hex i hi).2)
      · exfalso; have ⟨hlt', _⟩ := hex (cs'.length - 1) (by omega); omega
    refine ⟨hpos, hlt, List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hlt.le])
      fun i hi _ => ?_⟩
    rw [List.getElem_take]
    exact (hex i hi).2

/-- Any decrypting ciphertext stream `cs' ≠ chunkEncrypt E cfg k chunks` under a framing-injective
configuration contains a fresh single-chunk forgery. -/
theorem exists_forged_chunk_of_framingInjective {E : NonceCipher K M D C N}
    {cfg : ChunkConfig M D N} (hframe : cfg.FramingInjective)
    {k : K} {chunks : List M} (hchunks : chunks.length ≤ cfg.maxChunks)
    {cs' : List C} {ms' : List M} (hdiff : cs' ≠ chunkEncrypt E cfg k chunks)
    (hdec : chunkDecrypt E cfg k cs' = some ms') :
    ∃ (i : ℕ) (hi : i < cs'.length),
      let isFinal := i + 1 == cs'.length
      (⟨cs'[i], cfg.ad i isFinal, cfg.nonce i isFinal⟩ : Forgery C D N) ∉
        chunkRecords E cfg k chunks ∧
      E.decrypt k cs'[i] (cfg.ad i isFinal) (cfg.nonce i isFinal) = ms'[i]? := by
  obtain ⟨hne, _, _, _⟩ := (chunkDecrypt_eq_some_iff E cfg k cs' ms').mp hdec
  rcases exists_mismatch_or_proper_prefix hne hdiff with ⟨i, hi, hmis⟩ | ⟨hpos, hlt, htake⟩
  · exact ⟨i, hi, forged_chunk_at_mismatch hframe.indexInjective hchunks hdec hi hmis⟩
  · have htrunc := forged_last_chunk_of_truncation hframe hchunks hpos hlt (htake ▸ hdec)
    refine ⟨cs'.length - 1, by omega, ?_⟩
    have hfin : (cs'.length - 1 + 1 == cs'.length) = true := by simp [Nat.sub_add_cancel hpos]
    have hget : cs'[cs'.length - 1]'(by omega) =
        (chunkEncrypt E cfg k chunks)[cs'.length - 1]'(by rw [length_chunkEncrypt]; omega) := by
      have hget' := congrArg (fun l : List C => l[cs'.length - 1]?) htake
      have h1 : cs'.length - 1 < cs'.length := by omega
      have h2 : cs'.length - 1 < (chunkEncrypt E cfg k chunks).length := by
        rw [length_chunkEncrypt]; omega
      simpa only [List.getElem?_eq_getElem h1, List.getElem?_take_of_lt h1,
        List.getElem?_eq_getElem h2, Option.some.injEq] using hget'
    simpa only [hfin, hget] using htrunc

/-- Any decrypting ciphertext stream `cs' ≠ chunkEncrypt E cfg k chunks` under an index-injective,
finality-disjoint configuration (such as Cobblestone) contains a fresh single-chunk forgery. -/
theorem exists_forged_chunk_of_indexInjective_finalityDisjoint {E : NonceCipher K M D C N}
    (hE : E.Correct) {cfg : ChunkConfig M D N} (hinj : cfg.IndexInjective)
    (hdisj : cfg.FinalityDisjoint) {k : K} {chunks : List M}
    (hvalid : cfg.validChunks chunks = true) {cs' : List C} {ms' : List M}
    (hdiff : cs' ≠ chunkEncrypt E cfg k chunks) (hdec : chunkDecrypt E cfg k cs' = some ms') :
    ∃ (i : ℕ) (hi : i < cs'.length),
      let isFinal := i + 1 == cs'.length
      (⟨cs'[i], cfg.ad i isFinal, cfg.nonce i isFinal⟩ : Forgery C D N) ∉
        chunkRecords E cfg k chunks ∧
      E.decrypt k cs'[i] (cfg.ad i isFinal) (cfg.nonce i isFinal) = ms'[i]? := by
  obtain ⟨_, hchunks, hallValid⟩ := (cfg.validChunks_eq_true chunks).mp hvalid
  obtain ⟨hne, hcsLe, hmsLen, hallDec⟩ := (chunkDecrypt_eq_some_iff E cfg k cs' ms').mp hdec
  rcases exists_mismatch_or_proper_prefix hne hdiff with ⟨i, hi, hmis⟩ | ⟨hpos, hlt, _⟩
  · exact ⟨i, hi, forged_chunk_at_mismatch hinj hchunks hdec hi hmis⟩
  · refine ⟨cs'.length - 1, by omega, ?_⟩
    have hgetMs : ms'[cs'.length - 1]? = some (ms'[cs'.length - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hci := (chunkDecryptAt_eq_some_iff ..).mp
      ((hallDec (cs'.length - 1) (by omega)).trans hgetMs)
    have hfinTrue : (cs'.length - 1 + 1 == cs'.length) = true := by simp [Nat.sub_add_cancel hpos]
    simp only [hfinTrue] at hci ⊢
    refine ⟨fun hmem => ?_, hgetMs ▸ hci.2.1⟩
    obtain ⟨j, hj, heq⟩ := (mem_chunkRecords_iff E cfg k chunks _).mp hmem
    simp only [Forgery.mk.injEq] at heq
    have hij : cs'.length - 1 = j :=
      hinj (lt_of_lt_of_le (by omega) hcsLe) (lt_of_lt_of_le hj hchunks) heq.2.2 heq.2.1
    subst hij
    have hfinFalse : (cs'.length - 1 + 1 == chunks.length) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hfinFalse] at heq
    have hdecOrig : E.decrypt k (cs'[cs'.length - 1]'(by omega))
        (cfg.ad (cs'.length - 1) true) (cfg.nonce (cs'.length - 1) true) =
        some chunks[cs'.length - 1] := by
      rw [heq.1, heq.2.1, heq.2.2, hE]
    have hmsEq : ms'[cs'.length - 1]'(by omega) = chunks[cs'.length - 1] :=
      Option.some.inj (hci.2.1.symm.trans hdecOrig)
    have horigValid := hallValid (cs'.length - 1) (by omega)
    simp only [hfinFalse] at horigValid
    exact hdisj (cs'.length - 1) chunks[cs'.length - 1] ⟨horigValid, hmsEq ▸ hci.2.2⟩

/-- `findForgedChunk` deterministically extracts a fresh valid single-chunk forgery under any
framing-injective schedule. -/
theorem findForgedChunk_of_framingInjective [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {cfg : ChunkConfig M D N} (hframe : cfg.FramingInjective)
    {k : K} {chunks : List M} (hchunks : chunks.length ≤ cfg.maxChunks)
    {cs' : List C} {ms' : List M} (hdiff : cs' ≠ chunkEncrypt E cfg k chunks)
    (hdec : chunkDecrypt E cfg k cs' = some ms') :
    ∃ r, findForgedChunk cfg (chunkRecords E cfg k chunks) cs' = some r ∧
      r ∉ chunkRecords E cfg k chunks ∧ (E.decrypt k r.ct r.ad r.nonce).isSome = true := by
  obtain ⟨i, hi, hnot, _⟩ := exists_forged_chunk_of_framingInjective hframe hchunks hdiff hdec
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (findForgedChunk_isSome_of_exists hi hnot)
  obtain ⟨hmem, hvalid, _⟩ := findForgedChunk_spec hdec hr
  exact ⟨r, hr, hmem, hvalid⟩

/-- `findForgedChunk` deterministically extracts a fresh valid single-chunk forgery under any
index-injective, finality-disjoint schedule (such as Cobblestone). -/
theorem findForgedChunk_of_indexInjective_finalityDisjoint
    [DecidableEq N] [DecidableEq D] [DecidableEq C] {E : NonceCipher K M D C N} (hE : E.Correct)
    {cfg : ChunkConfig M D N} (hinj : cfg.IndexInjective) (hdisj : cfg.FinalityDisjoint)
    {k : K} {chunks : List M} (hvalid : cfg.validChunks chunks = true)
    {cs' : List C} {ms' : List M} (hdiff : cs' ≠ chunkEncrypt E cfg k chunks)
    (hdec : chunkDecrypt E cfg k cs' = some ms') :
    ∃ r, findForgedChunk cfg (chunkRecords E cfg k chunks) cs' = some r ∧
      r ∉ chunkRecords E cfg k chunks ∧ (E.decrypt k r.ct r.ad r.nonce).isSome = true := by
  obtain ⟨i, hi, hnot, _⟩ :=
    exists_forged_chunk_of_indexInjective_finalityDisjoint hE hinj hdisj hvalid hdiff hdec
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (findForgedChunk_isSome_of_exists hi hnot)
  obtain ⟨hmem, hok, _⟩ := findForgedChunk_spec hdec hr
  exact ⟨r, hr, hmem, hok⟩

end LayerA

/-! ### Multi-message chunked INT-CTXT and IND-CPA reductions -/

/-- Multi-message chunked AEAD configuration indexing a `ChunkConfig M D N` by each message nonce
`msgNonce : MsgN`. Setting `MsgN = Unit` specializes to per-message-key protocols (`age`,
Cobblestone). -/
structure MultiChunkConfig (MsgN M D N : Type) where
  /-- Per-message chunk configuration at message nonce `msgNonce`. -/
  atMsg : MsgN → ChunkConfig M D N
  /-- Admissible message-nonce predicate. -/
  validMsgNonce : MsgN → Bool := fun _ => true

/-- Lift a single-message `ChunkConfig` to a single-message (`MsgN = Unit`) `MultiChunkConfig`. -/
@[expose]
def MultiChunkConfig.single {M D N : Type} (cfg : ChunkConfig M D N) :
    MultiChunkConfig Unit M D N where
  atMsg _ := cfg
  validMsgNonce _ := true

/-- Cross-message nonce injectivity: valid `(msgNonce, chunkIndex)` pairs determine distinct
single-chunk AEAD nonces across all messages (sufficient for multi-message chunked IND-CPA and,
together with per-message framing or finality separation, multi-message chunked INT-CTXT). -/
@[expose]
def MultiChunkConfig.CrossMsgNonceInjective {MsgN M D N : Type}
    (mcfg : MultiChunkConfig MsgN M D N) : Prop :=
  ∀ ⦃m₁ m₂ : MsgN⦄ ⦃i₁ i₂ : ℕ⦄ ⦃b₁ b₂ : Bool⦄,
    mcfg.validMsgNonce m₁ = true → mcfg.validMsgNonce m₂ = true →
    i₁ < (mcfg.atMsg m₁).maxChunks → i₂ < (mcfg.atMsg m₂).maxChunks →
    (mcfg.atMsg m₁).nonce i₁ b₁ = (mcfg.atMsg m₂).nonce i₂ b₂ →
    m₁ = m₂ ∧ i₁ = i₂

/-- A single-message configuration whose `nonce` alone determines `chunkIndex` lifts to a
cross-message nonce-injective `MultiChunkConfig.single`. -/
theorem MultiChunkConfig.single_crossMsgNonceInjective {M D N : Type}
    {cfg : ChunkConfig M D N}
    (h : ∀ ⦃i₁ i₂ : ℕ⦄ ⦃b₁ b₂ : Bool⦄, i₁ < cfg.maxChunks → i₂ < cfg.maxChunks →
      cfg.nonce i₁ b₁ = cfg.nonce i₂ b₂ → i₁ = i₂) :
    (MultiChunkConfig.single cfg).CrossMsgNonceInjective := by
  intro m₁ m₂ i₁ i₂ b₁ b₂ _ _ hi₁ hi₂ hn
  cases m₁; cases m₂; exact ⟨rfl, h hi₁ hi₂ hn⟩

section Games

variable {K MsgN M D C N : Type}

/-! #### Multi-message chunked INT-CTXT reduction to `NonceCipher.intCtxtExperiment` -/

/-- Query submitted to the chunked INT-CTXT encryption oracle. -/
structure ChunkCIQuery (MsgN M : Type) where
  /-- Plaintext chunks to encrypt as one streaming message. -/
  chunks : List M
  /-- Message nonce (must be fresh and admissible). -/
  msgNonce : MsgN

/-- A chunked ciphertext tagged with its message nonce. -/
structure ChunkCiphertext (MsgN C : Type) where
  /-- Message nonce identifying the chunk schedule. -/
  msgNonce : MsgN
  /-- Ciphertext chunks in stream order. -/
  chunks : List C
  deriving DecidableEq

/-- Challenger state for the chunked INT-CTXT experiment. -/
structure ChunkCIState (MsgN C : Type) where
  /-- Whether all chunked encryption queries respected validity and message-nonce uniqueness. -/
  ok : Bool
  /-- Message nonces already queried. -/
  seenMsgNonces : List MsgN
  /-- Honest chunked ciphertexts returned by the encryption oracle. -/
  sent : List (ChunkCiphertext MsgN C)

/-- Stateful encryption oracle for multi-message chunked INT-CTXT. -/
@[expose]
def chunkCIOracle [DecidableEq MsgN] (E : NonceCipher K M D C N)
    (mcfg : MultiChunkConfig MsgN M D N) (k : K) (q : ChunkCIQuery MsgN M) :
    StateT (ChunkCIState MsgN C) ProbComp (Option (List C))
  | st =>
    let cfg := mcfg.atMsg q.msgNonce
    if st.ok && cfg.validChunks q.chunks && mcfg.validMsgNonce q.msgNonce &&
        decide (q.msgNonce ∉ st.seenMsgNonces) then
      let cs := chunkEncrypt E cfg k q.chunks
      pure (some cs, ⟨true, q.msgNonce :: st.seenMsgNonces, ⟨q.msgNonce, cs⟩ :: st.sent⟩)
    else
      pure (none, ⟨false, st.seenMsgNonces, st.sent⟩)

/-- Multi-message chunked ciphertext-integrity experiment: the adversary queries `chunkCIOracle`
with distinct valid message nonces and outputs an optional forged `ChunkCiphertext`, winning when
it never violated query rules and outputs a fresh `(msgNonce, cs)` that decrypts under
`chunkDecrypt`. -/
@[expose]
def chunkCIExperiment [DecidableEq MsgN] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (mcfg : MultiChunkConfig MsgN M D N)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery MsgN M => Option (List C))
      (Option (ChunkCiphertext MsgN C))) : Experiment := do
  let k ← sampleKey
  let (forge?, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (chunkCIOracle E mcfg k))
      adversary).run ⟨true, [], []⟩
  return st.ok && match forge? with
    | none => false
    | some ct => mcfg.validMsgNonce ct.msgNonce && decide (ct ∉ st.sent) &&
        (chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks).isSome

/-- Internal reduction state tracked by `chunkCIHandler` and `chunkCIToSingleCI`. -/
structure ChunkCIRedState (MsgN N D C : Type) where
  /-- Whether all adversary queries so far satisfied the chunked INT-CTXT rules. -/
  ok : Bool
  /-- Message nonces queried so far (used to enforce message-nonce freshness). -/
  seenMsgNonces : List MsgN
  /-- Single-chunk `(ct, ad, nonce)` records emitted by the underlying encryption oracle. -/
  records : List (Forgery C D N)

/-- Sequentially forwards each indexed plaintext chunk in a message to the single-chunk encryption
oracle, accumulating the ciphertext list and single-chunk forgery records. -/
@[expose]
def queryChunkListCI (cfg : ChunkConfig M D N) (total : ℕ) :
    List (M × ℕ) → List (Forgery C D N) →
    ProbOracleComp (fun _ : EncQuery M D N => Option C)
      (Option (List C) × List (Forgery C D N))
  | [], recs => pure (some [], recs)
  | (m, i) :: rest, recs => do
    let isFinal := i + 1 == total
    let n := cfg.nonce i isFinal
    let d := cfg.ad i isFinal
    match ← ProbOracleComp.query ⟨m, d, n⟩ with
    | none => pure (none, recs)
    | some c =>
      let (cs?, recs') ← queryChunkListCI cfg total rest (⟨c, d, n⟩ :: recs)
      return (cs?.map (c :: ·), recs')

/-- Stateful oracle handler implementing the chunked INT-CTXT encryption oracle via single-chunk
`NonceCipher` encryption queries. -/
@[expose]
def chunkCIHandler [DecidableEq MsgN] (mcfg : MultiChunkConfig MsgN M D N)
    (q : ChunkCIQuery MsgN M) :
    StateT (ChunkCIRedState MsgN N D C)
      (ProbOracleComp (fun _ : EncQuery M D N => Option C)) (Option (List C))
  | st =>
    let cfg := mcfg.atMsg q.msgNonce
    if st.ok && cfg.validChunks q.chunks && mcfg.validMsgNonce q.msgNonce &&
        decide (q.msgNonce ∉ st.seenMsgNonces) then do
      let (cs?, recs') ← queryChunkListCI cfg q.chunks.length q.chunks.zipIdx st.records
      match cs? with
      | some cs => pure (some cs, ⟨true, q.msgNonce :: st.seenMsgNonces, recs'⟩)
      | none => pure (none, ⟨false, st.seenMsgNonces, recs'⟩)
    else
      pure (none, ⟨false, st.seenMsgNonces, st.records⟩)

/-- Explicit 1-to-1 query reduction turning any chunked INT-CTXT adversary into a single-chunk
`NonceCipher.intCtxtExperiment` adversary by forwarding chunks sequentially and extracting the
forged chunk via `findForgedChunk`. Its behavioral specification is given by
`eval_chunkCIExperiment_true_le_of_framingInjective` and
`eval_chunkCIExperiment_true_le_of_indexInjective_finalityDisjoint`. -/
@[expose]
def chunkCIToSingleCI [DecidableEq MsgN] [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (mcfg : MultiChunkConfig MsgN M D N)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery MsgN M => Option (List C))
      (Option (ChunkCiphertext MsgN C))) :
    ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N)) := do
  let (forge?, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (chunkCIHandler mcfg))
      adversary).run ⟨true, [], []⟩
  return match forge? with
    | none => none
    | some ct => findForgedChunk (mcfg.atMsg ct.msgNonce) st.records ct.chunks

private theorem eval_intCtxtOracle_ok [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K)
    (q : EncQuery M D N) (st : IntCtxtState C D N)
    (hok : st.ok = true) (hv : validNonce q.nonce = true) (hf : q.nonce ∉ st.seen) :
    ProbComp.eval (E.intCtxtOracle (fun _ => true) validNonce k q st) =
      PMF.pure (some (E.encrypt k q.msg q.ad q.nonce),
        ⟨true, q.nonce :: st.seen,
          ⟨E.encrypt k q.msg q.ad q.nonce, q.ad, q.nonce⟩ :: st.log⟩) := by
  simp [NonceCipher.intCtxtOracle, hok, hv, hf]

private theorem runWith_queryChunkListCI [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (cfg : ChunkConfig M D N)
    (total : ℕ) (hTotal : total ≤ cfg.maxChunks)
    (hValidN : ∀ i < cfg.maxChunks, ∀ b, validNonce (cfg.nonce i b) = true)
    (hNonceInj : ∀ i₁ < cfg.maxChunks, ∀ i₂ < cfg.maxChunks, ∀ b₁ b₂,
      cfg.nonce i₁ b₁ = cfg.nonce i₂ b₂ → i₁ = i₂)
    (items : List (M × ℕ)) (st : IntCtxtState C D N) (recs : List (Forgery C D N))
    (hok : st.ok = true)
    (hitems : ∀ p ∈ items, p.2 < total)
    (hnodup : (items.map Prod.snd).Nodup)
    (hfresh : ∀ p ∈ items, cfg.nonce p.2 (p.2 + 1 == total) ∉ st.seen) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval (E.intCtxtOracle (fun _ => true) validNonce k q s))
      (queryChunkListCI cfg total items recs) st =
    PMF.pure
      ((some (items.map fun p =>
          E.encrypt k p.1 (cfg.ad p.2 (p.2 + 1 == total)) (cfg.nonce p.2 (p.2 + 1 == total))),
        (items.map fun p =>
          Forgery.mk
            (E.encrypt k p.1 (cfg.ad p.2 (p.2 + 1 == total))
              (cfg.nonce p.2 (p.2 + 1 == total)))
            (cfg.ad p.2 (p.2 + 1 == total)) (cfg.nonce p.2 (p.2 + 1 == total))).reverse ++ recs),
       ⟨true,
        (items.map fun p => cfg.nonce p.2 (p.2 + 1 == total)).reverse ++ st.seen,
        (items.map fun p =>
          Forgery.mk
            (E.encrypt k p.1 (cfg.ad p.2 (p.2 + 1 == total))
              (cfg.nonce p.2 (p.2 + 1 == total)))
            (cfg.ad p.2 (p.2 + 1 == total))
            (cfg.nonce p.2 (p.2 + 1 == total))).reverse ++ st.log⟩) := by
  induction items generalizing st recs with
  | nil =>
    cases st; simp only at hok; subst hok; simp [queryChunkListCI, runWith_norm]
  | cons p rest ih =>
    rcases p with ⟨m, i⟩
    have hi : i < total := hitems (m, i) List.mem_cons_self
    have hv : validNonce (cfg.nonce i (i + 1 == total)) = true :=
      hValidN i (lt_of_lt_of_le hi hTotal) _
    have hf : cfg.nonce i (i + 1 == total) ∉ st.seen := hfresh (m, i) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hhead : ProbComp.eval (E.intCtxtOracle (fun _ => true) validNonce k
        ⟨m, cfg.ad i (i + 1 == total), cfg.nonce i (i + 1 == total)⟩ st) =
      PMF.pure (some (E.encrypt k m (cfg.ad i (i + 1 == total)) (cfg.nonce i (i + 1 == total))),
        ⟨true, cfg.nonce i (i + 1 == total) :: st.seen,
          ⟨E.encrypt k m (cfg.ad i (i + 1 == total)) (cfg.nonce i (i + 1 == total)),
            cfg.ad i (i + 1 == total), cfg.nonce i (i + 1 == total)⟩ ::
              st.log⟩) := eval_intCtxtOracle_ok E validNonce k _ st hok hv hf
    simp only [queryChunkListCI, runWith_norm, hhead, pmf_norm]
    rw [ih _ _ rfl (fun q hq => hitems q (List.mem_cons_of_mem _ hq)) hnodup.2]
    · simp [List.reverse_cons, List.append_assoc]
    · intro q hq hmem
      rcases List.mem_cons.mp hmem with heq | hold
      · have hqlt := hitems q (List.mem_cons_of_mem _ hq)
        have hidx := hNonceInj q.2 (lt_of_lt_of_le hqlt hTotal) i (lt_of_lt_of_le hi hTotal) _ _ heq
        exact hnodup.1 (hidx ▸ List.mem_map_of_mem hq)
      · exact hfresh q (List.mem_cons_of_mem _ hq) hold

private theorem chunkRecords_eq_zipIdx_map (E : NonceCipher K M D C N)
    (cfg : ChunkConfig M D N) (k : K) (chunks : List M) :
    chunkRecords E cfg k chunks =
      chunks.zipIdx.map fun p =>
        let isFinal := p.2 + 1 == chunks.length
        ⟨E.encrypt k p.1 (cfg.ad p.2 isFinal) (cfg.nonce p.2 isFinal),
          cfg.ad p.2 isFinal, cfg.nonce p.2 isFinal⟩ := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [chunkRecords]

private theorem chunkEncrypt_eq_zipIdx_map (E : NonceCipher K M D C N)
    (cfg : ChunkConfig M D N) (k : K) (chunks : List M) :
    chunkEncrypt E cfg k chunks =
      chunks.zipIdx.map fun p =>
        let isFinal := p.2 + 1 == chunks.length
        E.encrypt k p.1 (cfg.ad p.2 isFinal) (cfg.nonce p.2 isFinal) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [chunkEncrypt]

private structure ChunkCIInv (E : NonceCipher K M D C N) (mcfg : MultiChunkConfig MsgN M D N)
    (k : K) (st : ChunkCIRedState MsgN N D C) (ext : IntCtxtState C D N)
    (queried : List (MsgN × List M)) : Prop where
  extOk : ext.ok = true
  recordsEq : st.records = ext.log
  seenEq : st.seenMsgNonces = queried.map Prod.fst
  nodup : (queried.map Prod.fst).Nodup
  queriedValid : ∀ p ∈ queried, mcfg.validMsgNonce p.1 = true ∧
    (mcfg.atMsg p.1).validChunks p.2 = true
  seenNoncesBound : ∀ n ∈ ext.seen,
    ∃ p ∈ queried, ∃ i < (mcfg.atMsg p.1).maxChunks, ∃ b, n = (mcfg.atMsg p.1).nonce i b
  recordsOrigin : ∀ r ∈ ext.log,
    ∃ p ∈ queried, r ∈ chunkRecords E (mcfg.atMsg p.1) k p.2

private theorem mem_queried_unique {MsgN M : Type} {queried : List (MsgN × List M)}
    (hnodup : (queried.map Prod.fst).Nodup) {m : MsgN} {c₁ c₂ : List M}
    (h₁ : (m, c₁) ∈ queried) (h₂ : (m, c₂) ∈ queried) : c₁ = c₂ := by
  induction queried with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with hEq | h₂'
    · exact (Prod.mk.inj hEq).2.symm
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) h₂') hnodup.1
    · exact absurd (by simpa [← hEq] using List.mem_map_of_mem (f := Prod.fst) h₁') hnodup.1
    · exact ih hnodup.2 h₁' h₂'

private theorem chunkCI_step [DecidableEq MsgN] [DecidableEq N]
    {E : NonceCipher K M D C N} {validNonce : N → Bool} {mcfg : MultiChunkConfig MsgN M D N}
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ b, validNonce ((mcfg.atMsg m).nonce i b) = true)
    (k : K) (q : ChunkCIQuery MsgN M)
    (s : (ChunkCIRedState MsgN N D C × IntCtxtState C D N) × List (MsgN × List M))
    (hinv : ChunkCIInv E mcfg k s.1.1 s.1.2 s.2) :
    let aug := ((ProbOracleComp.runWith
        (fun q' s' => ProbComp.eval (E.intCtxtOracle (fun _ => true) validNonce k q' s'))
        ((chunkCIHandler mcfg q).run s.1.1) s.1.2).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)).map
      fun ⟨a, s₁'⟩ => (a, s₁', match a with | some _ => (q.msgNonce, q.chunks) :: s.2 | none => s.2)
    (∀ a s', (a, s') ∈ aug.support → ChunkCIInv E mcfg k s'.1.1 s'.1.2 s'.2) ∧
    aug.map (fun (a, s') =>
        (a, ChunkCIState.mk s'.1.1.ok s'.1.1.seenMsgNonces
          (s'.2.map fun p => ⟨p.1, chunkEncrypt E (mcfg.atMsg p.1) k p.2⟩))) =
      ProbComp.eval (chunkCIOracle E mcfg k q
        ⟨s.1.1.ok, s.1.1.seenMsgNonces,
          s.2.map fun p => ⟨p.1, chunkEncrypt E (mcfg.atMsg p.1) k p.2⟩⟩) := by
  rcases s with ⟨⟨st, ext⟩, queried⟩
  dsimp only at hinv
  dsimp only [chunkCIHandler, chunkCIOracle, StateT.run]
  by_cases hcond : (st.ok && (mcfg.atMsg q.msgNonce).validChunks q.chunks &&
      mcfg.validMsgNonce q.msgNonce && decide (q.msgNonce ∉ st.seenMsgNonces)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨_, hvalidC⟩, hvalidM⟩, hnotSeen⟩
    obtain ⟨_, hlenLe, _⟩ := ((mcfg.atMsg q.msgNonce).validChunks_eq_true q.chunks).mp hvalidC
    have hrun := runWith_queryChunkListCI E validNonce k (mcfg.atMsg q.msgNonce) q.chunks.length
      hlenLe (hValidN q.msgNonce hvalidM)
      (fun i₁ hi₁ i₂ hi₂ b₁ b₂ hn => (hNonceInj hvalidM hvalidM hi₁ hi₂ hn).2)
      q.chunks.zipIdx ext st.records hinv.extOk
      (fun p hp => (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1)
      (List.nodup_zipIdx_map_snd q.chunks)
      (fun p hp hmem => by
        have hplt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
        obtain ⟨q', hq', j, hj, b', hneq⟩ := hinv.seenNoncesBound _ hmem
        have hmEq := (hNonceInj hvalidM (hinv.queriedValid q' hq').1
          (lt_of_lt_of_le hplt hlenLe) hj hneq).1
        exact hnotSeen (hinv.seenEq ▸ hmEq ▸ List.mem_map_of_mem hq'))
    simp only [ProbOracleComp.runWith_bind, hrun, PMF.pure_bind, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq, ← chunkEncrypt_eq_zipIdx_map,
      ← chunkRecords_eq_zipIdx_map, ProbComp.eval_pure]
    refine ⟨?_, rfl⟩
    rintro a s' ⟨rfl, rfl⟩
    refine ⟨rfl, by simp [hinv.recordsEq], by simp [hinv.seenEq],
      by rw [hinv.seenEq] at hnotSeen; exact List.nodup_cons.mpr ⟨hnotSeen, hinv.nodup⟩,
      fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hvalidM, hvalidC⟩) (hinv.queriedValid p),
      fun n hn => (List.mem_append.mp hn).elim (fun hnew => by
        rw [List.mem_reverse, List.mem_map] at hnew
        rcases hnew with ⟨p, hp, rfl⟩
        exact ⟨(q.msgNonce, q.chunks), List.mem_cons_self, p.2,
          lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
            hlenLe, _, rfl⟩) (fun hold => by
        obtain ⟨p, hp, j, hj, b', hneq⟩ := hinv.seenNoncesBound n hold
        exact ⟨p, List.mem_cons_of_mem _ hp, j, hj, b', hneq⟩),
      fun r hr => (List.mem_append.mp hr).elim (fun hnew => by
        rw [List.mem_reverse] at hnew
        exact ⟨(q.msgNonce, q.chunks), List.mem_cons_self, hnew⟩) (fun hold => by
        obtain ⟨p, hp, hrec⟩ := hinv.recordsOrigin r hold
        exact ⟨p, List.mem_cons_of_mem _ hp, hrec⟩)⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff, Prod.mk.injEq, ProbComp.eval_pure]
    refine ⟨?_, trivial⟩
    rintro a s' ⟨rfl, rfl⟩
    exact ⟨hinv.extOk, hinv.recordsEq, hinv.seenEq, hinv.nodup, hinv.queriedValid,
      hinv.seenNoncesBound, hinv.recordsOrigin⟩

private theorem chunkCI_win_le_single
    [DecidableEq MsgN] [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {validNonce : N → Bool}
    {mcfg : MultiChunkConfig MsgN M D N} {k : K}
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ b, validNonce ((mcfg.atMsg m).nonce i b) = true)
    (hExtract : ∀ (ct : ChunkCiphertext MsgN C) (ms' : List M) (recs : List (Forgery C D N))
        (queried : List (MsgN × List M)),
      mcfg.validMsgNonce ct.msgNonce = true →
      ct ∉ queried.map (fun p => ChunkCiphertext.mk p.1 (chunkEncrypt E (mcfg.atMsg p.1) k p.2)) →
      chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks = some ms' →
      (queried.map Prod.fst).Nodup →
      (∀ p ∈ queried, mcfg.validMsgNonce p.1 = true ∧ (mcfg.atMsg p.1).validChunks p.2 = true) →
      (∀ r ∈ recs, ∃ p ∈ queried, r ∈ chunkRecords E (mcfg.atMsg p.1) k p.2) →
      (findForgedChunk (mcfg.atMsg ct.msgNonce) recs ct.chunks).isSome = true)
    (forge? : Option (ChunkCiphertext MsgN C))
    (st : ChunkCIRedState MsgN N D C) (ext : IntCtxtState C D N)
    (queried : List (MsgN × List M)) (hInv : ChunkCIInv E mcfg k st ext queried) :
    (PMF.pure
      (st.ok && match forge? with
        | none => false
        | some ct =>
          mcfg.validMsgNonce ct.msgNonce &&
            decide (ct ∉ queried.map fun p =>
              ChunkCiphertext.mk p.1 (chunkEncrypt E (mcfg.atMsg p.1) k p.2)) &&
            (chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks).isSome)) true ≤
    (PMF.pure
      (E.intCtxtWins validNonce k
        (match forge? with
          | none => none
          | some ct => findForgedChunk (mcfg.atMsg ct.msgNonce) st.records ct.chunks)
        ext)) true := by
  simp only [PMF.pure_apply]
  cases hok : st.ok
  · simp
  · cases forge? with
    | none => simp
    | some ct =>
      by_cases hwin : (mcfg.validMsgNonce ct.msgNonce &&
          decide (ct ∉ queried.map fun p =>
            ChunkCiphertext.mk p.1 (chunkEncrypt E (mcfg.atMsg p.1) k p.2)) &&
          (chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks).isSome) = true
      · simp only [hwin, Bool.true_and, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hwin
        rcases hwin with ⟨⟨hvM, hnotSent⟩, ms', hdec⟩
        have hsome := hExtract ct ms' st.records queried hvM hnotSent hdec hInv.nodup
          hInv.queriedValid (hInv.recordsEq ▸ hInv.recordsOrigin)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hnotRec, hdecR, i, hi, rfl⟩ := findForgedChunk_spec hdec hr
        obtain ⟨_, hcsLe, _, _⟩ := (chunkDecrypt_eq_some_iff ..).mp hdec
        have hvR := hValidN ct.msgNonce hvM i (lt_of_lt_of_le hi hcsLe) (i + 1 == ct.chunks.length)
        have hnotExt : (⟨ct.chunks[i], (mcfg.atMsg ct.msgNonce).ad i (i + 1 == ct.chunks.length),
            (mcfg.atMsg ct.msgNonce).nonce i (i + 1 == ct.chunks.length)⟩ :
            Forgery C D N) ∉ ext.log := hInv.recordsEq ▸ hnotRec
        simp [hr, hInv.extOk, hvR, hnotExt, hdecR]
      · have hwinF := Bool.eq_false_iff.mpr hwin
        simp only [hwinF, Bool.and_false, reduceCtorEq, ↓reduceIte, zero_le]

private theorem eval_chunkCIExperiment_true_le_core
    [DecidableEq MsgN] [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {sampleKey : ProbComp K} {validNonce : N → Bool}
    {mcfg : MultiChunkConfig MsgN M D N}
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ b, validNonce ((mcfg.atMsg m).nonce i b) = true)
    (hExtract : ∀ k (ct : ChunkCiphertext MsgN C) (ms' : List M) (recs : List (Forgery C D N))
        (queried : List (MsgN × List M)),
      mcfg.validMsgNonce ct.msgNonce = true →
      ct ∉ queried.map (fun p => ChunkCiphertext.mk p.1 (chunkEncrypt E (mcfg.atMsg p.1) k p.2)) →
      chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks = some ms' →
      (queried.map Prod.fst).Nodup →
      (∀ p ∈ queried, mcfg.validMsgNonce p.1 = true ∧ (mcfg.atMsg p.1).validChunks p.2 = true) →
      (∀ r ∈ recs, ∃ p ∈ queried, r ∈ chunkRecords E (mcfg.atMsg p.1) k p.2) →
      (findForgedChunk (mcfg.atMsg ct.msgNonce) recs ct.chunks).isSome = true)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery MsgN M => Option (List C))
      (Option (ChunkCiphertext MsgN C))) :
    (ProbComp.eval (chunkCIExperiment E sampleKey mcfg adversary)) true ≤
      (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true) validNonce
        (chunkCIToSingleCI mcfg adversary))) true := by
  simp only [chunkCIExperiment, NonceCipher.intCtxtExperiment, chunkCIToSingleCI,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  let jointOracle : ChunkCIQuery MsgN M →
      StateT (ChunkCIRedState MsgN N D C × IntCtxtState C D N) PMF (Option (List C)) :=
    fun q s =>
      (ProbOracleComp.runWith
        (fun q' s' => ProbComp.eval (E.intCtxtOracle (fun _ => true) validNonce k q' s'))
        ((chunkCIHandler mcfg q).run s.1) s.2).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
  let augOracle : ChunkCIQuery MsgN M →
      StateT ((ChunkCIRedState MsgN N D C × IntCtxtState C D N) × List (MsgN × List M))
        PMF (Option (List C)) :=
    fun q s =>
      (jointOracle q s.1).map fun ⟨a, s₁'⟩ =>
        (a, s₁', match a with | some _ => (q.msgNonce, q.chunks) :: s.2 | none => s.2)
  let toSent (queried : List (MsgN × List M)) : List (ChunkCiphertext MsgN C) :=
    queried.map fun p => ⟨p.1, chunkEncrypt E (mcfg.atMsg p.1) k p.2⟩
  let inv : (ChunkCIRedState MsgN N D C × IntCtxtState C D N) × List (MsgN × List M) → Prop :=
    fun s => ChunkCIInv E mcfg k s.1.1 s.1.2 s.2
  have hInit : inv ((⟨true, [], []⟩, ⟨true, [], []⟩), []) :=
    ⟨rfl, rfl, rfl, List.nodup_nil, by simp, by simp, by simp⟩
  have hMapChunk := ProbOracleComp.runWith_map_state_of_invariant augOracle
    (fun q s => ProbComp.eval (chunkCIOracle E mcfg k q s))
    (fun s => ChunkCIState.mk s.1.1.ok s.1.1.seenMsgNonces (toSent s.2)) inv
    (fun q s hs a s' h => (chunkCI_step hNonceInj hValidN k q s hs).1 a s' h)
    (fun q s hs => (chunkCI_step hNonceInj hValidN k q s hs).2)
    adversary ((⟨true, [], []⟩, ⟨true, [], []⟩), []) hInit
  simp only [toSent, List.map_nil] at hMapChunk
  have hMapSingle : (ProbOracleComp.runWith augOracle adversary
      ((⟨true, [], []⟩, ⟨true, [], []⟩), [])).map (fun p => (p.1, p.2.1)) =
      ProbOracleComp.runWith jointOracle adversary (⟨true, [], []⟩, ⟨true, [], []⟩) :=
    ProbOracleComp.runWith_map_state augOracle jointOracle Prod.fst
      (fun q s => by
        simp only [augOracle, PMF.map_comp, Function.comp_def]
        exact PMF.map_id _)
      adversary ((⟨true, [], []⟩, ⟨true, [], []⟩), [])
  rw [← hMapChunk, ← hMapSingle]
  simp only [pmf_norm, ProbOracleComp.runWith_pure, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun res hres => ?_
  have hInvEnd := ProbOracleComp.runWith_invariant augOracle inv
    (fun q s hs a s' h => (chunkCI_step hNonceInj hValidN k q s hs).1 a s' h)
    adversary _ hInit res.1 res.2 hres
  rcases res with ⟨forge?, ⟨⟨st, ext⟩, queried⟩⟩
  exact chunkCI_win_le_single hValidN (hExtract k) forge? st ext queried hInvEnd

private theorem findForgedChunk_isSome_multi
    [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {mcfg : MultiChunkConfig MsgN M D N} {k : K}
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hSingle : ∀ {m : MsgN} {chunks : List M} {cs' : List C} {ms' : List M},
      mcfg.validMsgNonce m = true → (mcfg.atMsg m).validChunks chunks = true →
      cs' ≠ chunkEncrypt E (mcfg.atMsg m) k chunks →
      chunkDecrypt E (mcfg.atMsg m) k cs' = some ms' →
      ∃ (i : ℕ) (hi : i < cs'.length),
        let isFinal := i + 1 == cs'.length
        (⟨cs'[i], (mcfg.atMsg m).ad i isFinal, (mcfg.atMsg m).nonce i isFinal⟩ :
          Forgery C D N) ∉ chunkRecords E (mcfg.atMsg m) k chunks)
    {ct : ChunkCiphertext MsgN C} {ms' : List M} {recs : List (Forgery C D N)}
    {queried : List (MsgN × List M)}
    (hvM : mcfg.validMsgNonce ct.msgNonce = true)
    (hnotSent : ct ∉ queried.map fun p =>
      ChunkCiphertext.mk p.1 (chunkEncrypt E (mcfg.atMsg p.1) k p.2))
    (hdec : chunkDecrypt E (mcfg.atMsg ct.msgNonce) k ct.chunks = some ms')
    (hnodup : (queried.map Prod.fst).Nodup)
    (hQValid : ∀ p ∈ queried, mcfg.validMsgNonce p.1 = true ∧
      (mcfg.atMsg p.1).validChunks p.2 = true)
    (hOrig : ∀ r ∈ recs, ∃ p ∈ queried, r ∈ chunkRecords E (mcfg.atMsg p.1) k p.2) :
    (findForgedChunk (mcfg.atMsg ct.msgNonce) recs ct.chunks).isSome = true := by
  obtain ⟨hne, hcsLe, _, _⟩ := (chunkDecrypt_eq_some_iff ..).mp hdec
  have hSameMsg : ∀ {i : ℕ} (hi : i < ct.chunks.length),
      (⟨ct.chunks[i], (mcfg.atMsg ct.msgNonce).ad i (i + 1 == ct.chunks.length),
        (mcfg.atMsg ct.msgNonce).nonce i (i + 1 == ct.chunks.length)⟩ :
        Forgery C D N) ∈ recs →
      ∃ ch', (ct.msgNonce, ch') ∈ queried ∧
        (⟨ct.chunks[i], (mcfg.atMsg ct.msgNonce).ad i (i + 1 == ct.chunks.length),
          (mcfg.atMsg ct.msgNonce).nonce i (i + 1 == ct.chunks.length)⟩ :
          Forgery C D N) ∈ chunkRecords E (mcfg.atMsg ct.msgNonce) k ch' := by
    intro i hi hmemRec
    obtain ⟨⟨m', ch'⟩, hq', hrec'⟩ := hOrig _ hmemRec
    obtain ⟨_, hch'Le, _⟩ := ((mcfg.atMsg m').validChunks_eq_true ch').mp (hQValid _ hq').2
    obtain ⟨j, hj, heq⟩ := (mem_chunkRecords_iff ..).mp hrec'
    simp only [Forgery.mk.injEq] at heq
    have hmEq := (hNonceInj hvM (hQValid _ hq').1 (lt_of_lt_of_le hi hcsLe)
      (lt_of_lt_of_le hj hch'Le) heq.2.2).1
    subst hmEq
    exact ⟨ch', hq', hrec'⟩
  by_cases hex : ∃ chunks, (ct.msgNonce, chunks) ∈ queried
  · obtain ⟨chunks, hmemQ⟩ := hex
    have hdiff : ct.chunks ≠ chunkEncrypt E (mcfg.atMsg ct.msgNonce) k chunks := by
      intro heq; apply hnotSent
      refine List.mem_map.mpr ⟨(ct.msgNonce, chunks), hmemQ, ?_⟩
      cases ct; simp only at heq ⊢; simp [heq]
    obtain ⟨i, hi, hnotChunk⟩ := hSingle hvM (hQValid _ hmemQ).2 hdiff hdec
    refine findForgedChunk_isSome_of_exists hi fun hmemRec => ?_
    obtain ⟨ch', hq', hrec'⟩ := hSameMsg hi hmemRec
    exact hnotChunk (mem_queried_unique hnodup hq' hmemQ ▸ hrec')
  · push Not at hex
    refine findForgedChunk_isSome_of_exists (List.length_pos_of_ne_nil hne) fun hmemRec => ?_
    obtain ⟨ch', hq', _⟩ := hSameMsg (List.length_pos_of_ne_nil hne) hmemRec
    exact hex ch' hq'

/-- **Multi-message chunked INT-CTXT reduction (framing-separated schedules: `age` STREAM,
`FLOE`):** when nonces uniquely determine `(msgNonce, chunkIndex)` across valid messages and each
message configuration is `FramingInjective`, any adversary's chunked forgery probability is bounded
1-to-1 by the single-chunk forgery probability of `chunkCIToSingleCI mcfg adversary` in
`E.intCtxtExperiment`. -/
theorem eval_chunkCIExperiment_true_le_of_framingInjective
    [DecidableEq MsgN] [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} {sampleKey : ProbComp K} {validNonce : N → Bool}
    {mcfg : MultiChunkConfig MsgN M D N}
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hFrame : ∀ m, mcfg.validMsgNonce m = true → (mcfg.atMsg m).FramingInjective)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ b, validNonce ((mcfg.atMsg m).nonce i b) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery MsgN M => Option (List C))
      (Option (ChunkCiphertext MsgN C))) :
    (ProbComp.eval (chunkCIExperiment E sampleKey mcfg adversary)) true ≤
      (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true) validNonce
        (chunkCIToSingleCI mcfg adversary))) true :=
  eval_chunkCIExperiment_true_le_core hNonceInj hValidN (fun _ _ _ _ _ hvM hnot hdec hn hQ hO =>
    findForgedChunk_isSome_multi hNonceInj
      (fun hvM' hvc hdiff hdec' => by
        obtain ⟨_, hchLe, _⟩ := ((mcfg.atMsg _).validChunks_eq_true _).mp hvc
        obtain ⟨i, hi, hnotChunk, _⟩ :=
          exists_forged_chunk_of_framingInjective (hFrame _ hvM') hchLe hdiff hdec'
        exact ⟨i, hi, hnotChunk⟩)
      hvM hnot hdec hn hQ hO) adversary

/-- **Multi-message chunked INT-CTXT reduction (nonce-injective, finality-disjoint schedules:
Cobblestone):** when nonces uniquely determine `(msgNonce, chunkIndex)` across valid messages,
each message configuration is `FinalityDisjoint`, and `E.Correct` holds, any adversary's chunked
forgery probability is bounded 1-to-1 by `chunkCIToSingleCI mcfg adversary` in
`E.intCtxtExperiment`. -/
theorem eval_chunkCIExperiment_true_le_of_indexInjective_finalityDisjoint
    [DecidableEq MsgN] [DecidableEq N] [DecidableEq D] [DecidableEq C]
    {E : NonceCipher K M D C N} (hE : E.Correct) {sampleKey : ProbComp K} {validNonce : N → Bool}
    {mcfg : MultiChunkConfig MsgN M D N}
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hDisj : ∀ m, mcfg.validMsgNonce m = true → (mcfg.atMsg m).FinalityDisjoint)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ b, validNonce ((mcfg.atMsg m).nonce i b) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCIQuery MsgN M => Option (List C))
      (Option (ChunkCiphertext MsgN C))) :
    (ProbComp.eval (chunkCIExperiment E sampleKey mcfg adversary)) true ≤
      (ProbComp.eval (E.intCtxtExperiment sampleKey (fun _ => true) validNonce
        (chunkCIToSingleCI mcfg adversary))) true :=
  eval_chunkCIExperiment_true_le_core hNonceInj hValidN (fun _ _ _ _ _ hvM hnot hdec hn hQ hO =>
    findForgedChunk_isSome_multi hNonceInj
      (fun hvM' hvc hdiff hdec' => by
        have hidx1 : (mcfg.atMsg _).IndexInjective :=
          fun _ _ _ _ hi₁ hi₂ hn _ => (hNonceInj hvM' hvM' hi₁ hi₂ hn).2
        obtain ⟨i, hi, hnotChunk, _⟩ :=
          exists_forged_chunk_of_indexInjective_finalityDisjoint hE hidx1 (hDisj _ hvM')
            hvc hdiff hdec'
        exact ⟨i, hi, hnotChunk⟩)
      hvM hnot hdec hn hQ hO) adversary

/-! #### Multi-message chunked IND-CPA experiment and reduction to `NonceCipher.cpaExperiment` -/

/-- Query submitted to the chunked left-or-right IND-CPA oracle. -/
structure ChunkCPAQuery (MsgN M : Type) where
  /-- Left and right plaintext chunk lists. -/
  pair : MessagePair (List M)
  /-- Message nonce (must be fresh and admissible). -/
  msgNonce : MsgN

/-- Admissibility check for a pair of chunk lists under single-chunk pair predicate `valid` and
chunk-count bound `maxChunks`: non-empty, equal length `≤ maxChunks`, and pairwise `valid`. -/
@[expose]
def validChunkPair (valid : M → M → Bool) (maxChunks : ℕ) (ms₀ ms₁ : List M) : Bool :=
  !ms₀.isEmpty && (ms₀.length == ms₁.length) && decide (ms₀.length ≤ maxChunks) &&
    (ms₀.zip ms₁).all fun p => valid p.1 p.2

/-- Stateful left-or-right challenge oracle for multi-message chunked IND-CPA. -/
@[expose]
def chunkCPAOracle [DecidableEq MsgN] (E : NonceCipher K M D C N)
    (mcfg : MultiChunkConfig MsgN M D N) (valid : M → M → Bool) (k : K) (b : Bool)
    (q : ChunkCPAQuery MsgN M) : StateT (Bool × List MsgN) ProbComp (Option (List C))
  | (ok, seen) =>
    let cfg := mcfg.atMsg q.msgNonce
    if ok && validChunkPair valid cfg.maxChunks q.pair.msg₀ q.pair.msg₁ &&
        mcfg.validMsgNonce q.msgNonce && decide (q.msgNonce ∉ seen) then
      pure (some (chunkEncrypt E cfg k (q.pair.select b)), (true, q.msgNonce :: seen))
    else
      pure (none, (false, seen))

/-- Multi-message chunked left-or-right IND-CPA experiment: samples `k ← sampleKey`, runs
`adversary` against `chunkCPAOracle`, and returns `ok && guess`. -/
@[expose]
def chunkCPAExperiment [DecidableEq MsgN] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (mcfg : MultiChunkConfig MsgN M D N) (valid : M → M → Bool)
    (adversary : ProbOracleComp (fun _ : ChunkCPAQuery MsgN M => Option (List C)) Bool)
    (b : Bool) : Experiment := do
  let k ← sampleKey
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (chunkCPAOracle E mcfg valid k b))
      adversary).run (true, [])
  return ok && guess

private def queryChunkListCPA (cfg : ChunkConfig M D N) (total : ℕ) :
    List ((M × M) × ℕ) →
    ProbOracleComp (fun _ : MessagePair M × D × N => Option C) (Option (List C))
  | [] => pure (some [])
  | ((m₀, m₁), i) :: rest => do
    let isFinal := i + 1 == total
    match ← ProbOracleComp.query (⟨m₀, m₁⟩, cfg.ad i isFinal, cfg.nonce i isFinal) with
    | none => pure none
    | some c => (Option.map (c :: ·)) <$> queryChunkListCPA cfg total rest

private def chunkCPAHandler [DecidableEq MsgN] (mcfg : MultiChunkConfig MsgN M D N)
    (valid : M → M → Bool) (q : ChunkCPAQuery MsgN M) :
    StateT (Bool × List MsgN)
      (ProbOracleComp (fun _ : MessagePair M × D × N => Option C)) (Option (List C))
  | (ok, seen) =>
    let cfg := mcfg.atMsg q.msgNonce
    if ok && validChunkPair valid cfg.maxChunks q.pair.msg₀ q.pair.msg₁ &&
        mcfg.validMsgNonce q.msgNonce && decide (q.msgNonce ∉ seen) then do
      match ← queryChunkListCPA cfg q.pair.msg₀.length (q.pair.msg₀.zip q.pair.msg₁).zipIdx with
      | some cs => pure (some cs, (true, q.msgNonce :: seen))
      | none => pure (none, (false, seen))
    else
      pure (none, (false, seen))

/-- Explicit 1-to-1 query reduction translating a chunked IND-CPA adversary into a single-chunk
`NonceCipher.cpaExperiment` adversary. Its exact distribution specification is
`eval_chunkCPAExperiment_eq_cpaExperiment`. -/
def chunkCPAToSingleCPA [DecidableEq MsgN] (mcfg : MultiChunkConfig MsgN M D N)
    (valid : M → M → Bool)
    (adversary : ProbOracleComp (fun _ : ChunkCPAQuery MsgN M => Option (List C)) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool := do
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (chunkCPAHandler mcfg valid))
      adversary).run (true, [])
  return ok && guess

private theorem eval_cpaOracle_ok [DecidableEq N] (E : NonceCipher K M D C N)
    (valid : M → M → Bool) (validNonce : N → Bool) (k : K) (b : Bool)
    (pair : MessagePair M) (d : D) (n : N) (seen : List N)
    (hvp : valid pair.msg₀ pair.msg₁ = true) (hvn : validNonce n = true) (hf : n ∉ seen) :
    ProbComp.eval (E.cpaOracle valid validNonce k b (pair, d, n) (true, seen)) =
      PMF.pure (some (E.encrypt k (pair.select b) d n), (true, n :: seen)) := by
  simp [NonceCipher.cpaOracle, hvp, hvn, hf]

private theorem runWith_queryChunkListCPA [DecidableEq N]
    (E : NonceCipher K M D C N) (valid : M → M → Bool) (validNonce : N → Bool)
    (k : K) (b : Bool) (cfg : ChunkConfig M D N) (total : ℕ) (hTotal : total ≤ cfg.maxChunks)
    (hValidN : ∀ i < cfg.maxChunks, ∀ f, validNonce (cfg.nonce i f) = true)
    (hNonceInj : ∀ i₁ < cfg.maxChunks, ∀ i₂ < cfg.maxChunks, ∀ f₁ f₂,
      cfg.nonce i₁ f₁ = cfg.nonce i₂ f₂ → i₁ = i₂)
    (items : List ((M × M) × ℕ)) (seen : List N)
    (hitems : ∀ p ∈ items, p.2 < total ∧ valid p.1.1 p.1.2 = true)
    (hnodup : (items.map Prod.snd).Nodup)
    (hfresh : ∀ p ∈ items, cfg.nonce p.2 (p.2 + 1 == total) ∉ seen) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval (E.cpaOracle valid validNonce k b q s))
      (queryChunkListCPA cfg total items) (true, seen) =
    PMF.pure
      (some (items.map fun p =>
          E.encrypt k ((MessagePair.mk p.1.1 p.1.2).select b)
            (cfg.ad p.2 (p.2 + 1 == total)) (cfg.nonce p.2 (p.2 + 1 == total))),
       (true, (items.map fun p => cfg.nonce p.2 (p.2 + 1 == total)).reverse ++ seen)) := by
  induction items generalizing seen with
  | nil => simp [queryChunkListCPA, runWith_norm]
  | cons p rest ih =>
    rcases p with ⟨⟨m₀, m₁⟩, i⟩
    obtain ⟨hi, hvp⟩ := hitems ((m₀, m₁), i) List.mem_cons_self
    have hv : validNonce (cfg.nonce i (i + 1 == total)) = true :=
      hValidN i (lt_of_lt_of_le hi hTotal) _
    have hf : cfg.nonce i (i + 1 == total) ∉ seen := hfresh ((m₀, m₁), i) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hhead := eval_cpaOracle_ok E valid validNonce k b ⟨m₀, m₁⟩
      (cfg.ad i (i + 1 == total)) (cfg.nonce i (i + 1 == total)) seen hvp hv hf
    simp only [queryChunkListCPA, runWith_norm, hhead, pmf_norm]
    rw [ih _ (fun q hq => hitems q (List.mem_cons_of_mem _ hq)) hnodup.2]
    · simp [List.reverse_cons, List.append_assoc]
    · intro q hq hmem
      rcases List.mem_cons.mp hmem with heq | hold
      · have hqlt := (hitems q (List.mem_cons_of_mem _ hq)).1
        have hidx := hNonceInj q.2 (lt_of_lt_of_le hqlt hTotal) i (lt_of_lt_of_le hi hTotal) _ _ heq
        exact hnodup.1 (hidx ▸ List.mem_map_of_mem hq)
      · exact hfresh q (List.mem_cons_of_mem _ hq) hold

private theorem chunkEncrypt_select_eq_zip_map (E : NonceCipher K M D C N)
    (cfg : ChunkConfig M D N) (k : K) (b : Bool) (pair : MessagePair (List M))
    (hlen : pair.msg₀.length = pair.msg₁.length) :
    chunkEncrypt E cfg k (pair.select b) =
      (pair.msg₀.zip pair.msg₁).zipIdx.map fun p =>
        E.encrypt k ((MessagePair.mk p.1.1 p.1.2).select b)
          (cfg.ad p.2 (p.2 + 1 == pair.msg₀.length))
          (cfg.nonce p.2 (p.2 + 1 == pair.msg₀.length)) := by
  have hselLen : (pair.select b).length = pair.msg₀.length := by
    cases b <;> simp [MessagePair.select, hlen]
  refine List.ext_getElem (by simp [hselLen, hlen]) fun i hi _ => ?_
  have hi₀ : i < pair.msg₀.length := by rw [length_chunkEncrypt, hselLen] at hi; exact hi
  have hi₁ : i < pair.msg₁.length := hlen ▸ hi₀
  cases b <;> simp [MessagePair.select, chunkEncrypt, hlen]

private theorem chunkCPA_step [DecidableEq MsgN] [DecidableEq N]
    (E : NonceCipher K M D C N) (mcfg : MultiChunkConfig MsgN M D N) (valid : M → M → Bool)
    (validNonce : N → Bool) (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ f, validNonce ((mcfg.atMsg m).nonce i f) = true)
    (k : K) (b : Bool) (q : ChunkCPAQuery MsgN M)
    (s : (Bool × List MsgN) × (Bool × List N))
    (hinv : s.2.1 = true ∧ (∀ m ∈ s.1.2, mcfg.validMsgNonce m = true) ∧
      ∀ n ∈ s.2.2, ∃ m ∈ s.1.2, ∃ i < (mcfg.atMsg m).maxChunks, ∃ f,
        n = (mcfg.atMsg m).nonce i f) :
    let joint := (ProbOracleComp.runWith
        (fun q' s' => ProbComp.eval (E.cpaOracle valid validNonce k b q' s'))
        ((chunkCPAHandler mcfg valid q).run s.1) s.2).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ joint.support →
      s'.2.1 = true ∧ (∀ m ∈ s'.1.2, mcfg.validMsgNonce m = true) ∧
        ∀ n ∈ s'.2.2, ∃ m ∈ s'.1.2, ∃ i < (mcfg.atMsg m).maxChunks, ∃ f,
          n = (mcfg.atMsg m).nonce i f) ∧
    joint.map (fun (a, s') => (a, s'.1)) =
      ProbComp.eval (chunkCPAOracle E mcfg valid k b q s.1) := by
  rcases s with ⟨⟨ok, seen⟩, ⟨extOk, extSeen⟩⟩
  rcases hinv with ⟨hextOk, hseenV, hbound⟩
  dsimp only at hextOk hseenV hbound; subst hextOk
  dsimp only [chunkCPAHandler, chunkCPAOracle, StateT.run]
  by_cases hcond : (ok && validChunkPair valid (mcfg.atMsg q.msgNonce).maxChunks
      q.pair.msg₀ q.pair.msg₁ && mcfg.validMsgNonce q.msgNonce &&
      decide (q.msgNonce ∉ seen)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, validChunkPair, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at hcond
    rcases hcond with ⟨⟨⟨_, ⟨⟨_, hlenEq⟩, hlenLe⟩, hallP⟩, hvalidM⟩, hnotSeen⟩
    have hzipLen : (q.pair.msg₀.zip q.pair.msg₁).length = q.pair.msg₀.length := by
      simp [List.length_zip, hlenEq]
    have hrun := runWith_queryChunkListCPA E valid validNonce k b (mcfg.atMsg q.msgNonce)
      q.pair.msg₀.length hlenLe (hValidN q.msgNonce hvalidM)
      (fun i₁ hi₁ i₂ hi₂ f₁ f₂ hn => (hNonceInj hvalidM hvalidM hi₁ hi₂ hn).2)
      (q.pair.msg₀.zip q.pair.msg₁).zipIdx extSeen
      (fun p hp => by
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
        exact ⟨hzipLen ▸ hlt, hallP p.1 (hget ▸ List.getElem_mem hlt)⟩)
      (List.nodup_zipIdx_map_snd _)
      (fun p hp hmem => by
        have hplt : p.2 < q.pair.msg₀.length :=
          hzipLen ▸ (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
        obtain ⟨m', hm', j, hj, f', hneq⟩ := hbound _ hmem
        have hmEq := (hNonceInj hvalidM (hseenV m' hm') (lt_of_lt_of_le hplt hlenLe) hj hneq).1
        exact hnotSeen (hmEq ▸ hm'))
    simp only [ProbOracleComp.runWith_bind, hrun, PMF.pure_bind, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq,
      ← chunkEncrypt_select_eq_zip_map E _ k b q.pair hlenEq, ProbComp.eval_pure]
    refine ⟨?_, trivial⟩
    rintro a s' ⟨rfl, rfl⟩
    refine ⟨rfl, fun m hm => (List.mem_cons.mp hm).elim (· ▸ hvalidM) (hseenV m),
      fun n hn => (List.mem_append.mp hn).elim (fun hnew => by
        rw [List.mem_reverse, List.mem_map] at hnew
        rcases hnew with ⟨p, hp, rfl⟩
        exact ⟨q.msgNonce, List.mem_cons_self, p.2,
          lt_of_lt_of_le (hzipLen ▸ (List.getElem?_eq_some_iff.mp
            (List.mem_zipIdx_iff_getElem?.mp hp)).1) hlenLe, _, rfl⟩)
        (fun hold => by
          obtain ⟨m', hm', j, hj, f', hneq⟩ := hbound n hold
          exact ⟨m', List.mem_cons_of_mem _ hm', j, hj, f', hneq⟩)⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff, Prod.mk.injEq, ProbComp.eval_pure]
    refine ⟨?_, trivial⟩
    rintro a s' ⟨rfl, rfl⟩
    exact ⟨rfl, hseenV, hbound⟩

/-- **Exact chunked IND-CPA reduction to `NonceCipher.cpaExperiment`:** under cross-message nonce
injectivity and nonce-domain preservation, `chunkCPAExperiment` has the exact same output
distribution as `E.cpaExperiment` run on `chunkCPAToSingleCPA mcfg valid adversary` for both
challenge bits `b = false` and `b = true`. -/
theorem eval_chunkCPAExperiment_eq_cpaExperiment [DecidableEq MsgN] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (mcfg : MultiChunkConfig MsgN M D N) (valid : M → M → Bool) (validNonce : N → Bool)
    (hNonceInj : mcfg.CrossMsgNonceInjective)
    (hValidN : ∀ m, mcfg.validMsgNonce m = true →
      ∀ i < (mcfg.atMsg m).maxChunks, ∀ f, validNonce ((mcfg.atMsg m).nonce i f) = true)
    (adversary : ProbOracleComp (fun _ : ChunkCPAQuery MsgN M => Option (List C)) Bool)
    (b : Bool) :
    ProbComp.eval (chunkCPAExperiment E sampleKey mcfg valid adversary b) =
      ProbComp.eval (E.cpaExperiment sampleKey valid validNonce
        (chunkCPAToSingleCPA mcfg valid adversary) b) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp only [chunkCPAExperiment, chunkCPAToSingleCPA, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_run_interpret]
  let jointOracle : ChunkCPAQuery MsgN M →
      StateT ((Bool × List MsgN) × (Bool × List N)) PMF (Option (List C)) :=
    fun q s =>
      (ProbOracleComp.runWith (fun q' s' => ProbComp.eval (E.cpaOracle valid validNonce k b q' s'))
        ((chunkCPAHandler mcfg valid q).run s.1) s.2).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
  let inv : (Bool × List MsgN) × (Bool × List N) → Prop :=
    fun s => s.2.1 = true ∧ (∀ m ∈ s.1.2, mcfg.validMsgNonce m = true) ∧
      ∀ n ∈ s.2.2, ∃ m ∈ s.1.2, ∃ i < (mcfg.atMsg m).maxChunks, ∃ f, n = (mcfg.atMsg m).nonce i f
  have hInit : inv ((true, []), (true, [])) := ⟨rfl, by simp, by simp⟩
  have hSim := ProbOracleComp.runWith_map_state_of_invariant jointOracle
    (fun q s => ProbComp.eval (chunkCPAOracle E mcfg valid k b q s)) Prod.fst inv
    (fun q s hs a s' h =>
      (chunkCPA_step E mcfg valid validNonce hNonceInj hValidN k b q s hs).1 a s' h)
    (fun q s hs =>
      (chunkCPA_step E mcfg valid validNonce hNonceInj hValidN k b q s hs).2)
    adversary ((true, []), (true, [])) hInit
  rw [← hSim]
  simp only [PMF.bind_map, PMF.map_bind, ProbOracleComp.runWith_pure, PMF.pure_map,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun res hres => ?_
  have hInvEnd := ProbOracleComp.runWith_invariant jointOracle inv
    (fun q s hs a s' h =>
      (chunkCPA_step E mcfg valid validNonce hNonceInj hValidN k b q s hs).1 a s' h)
    adversary _ hInit res.1 res.2 hres
  simp [hInvEnd.1]

end Games

end Cslib.Crypto.Protocols.AEAD
