/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.KDF.ByteInterface
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# HKDF (RFC 5869) byte specification and single-session Extract-then-Expand security step

This module has two clearly separated parts:

1. **Part A — Canonical byte-level RFC 5869 specification (`hkdfExtractWith`, `hkdfExpandWith`,
   `hkdfWith`, and SHA-256 / SHA-512 instantiations):**
   Transcribes Sections 2.2 and 2.3 of [RFC 5869][RFC5869] directly on top of
   `Cslib.Crypto.HMAC.hmacSHA256Bytes` / `hmacSHA512Bytes` (provably identical to
   `(HMAC.hmacSHA256 _ _).toList` and `(HMAC.hmacSHA512 _ _).toList`).
   * `HKDF-Extract(salt, IKM) = HMAC(effectiveSalt, IKM)`, where an empty salt defaults to
     `HashLen` zero bytes.
   * `HKDF-Expand(PRK, info, L)` enforces the RFC 5869 Section 2.3 domain bound
     `ValidHKDFExpandLen hashLen L` (`L ≤ 255 * HashLen`, so `N = L ⌈/⌉ HashLen ≤ 255` and each
     counter byte `1, ..., N` is distinct and nonzero without wrap-around): it returns `none` when
     `L > 255 * HashLen`, and otherwise iterates `T(0) = []`,
     `T(i) = HMAC(PRK, T(i - 1) || info || [i])` for `i = 1, ..., N` and returns `some` of the
     first `L` bytes of `T(1) || ... || T(N)`.
   All byte-level definitions are `@[expose]` so official RFC 5869 Appendix A test vectors reduce
   directly in the Lean kernel (`decide +kernel`) on the single canonical definition. As a
   deliberate model boundary, Part A is an executable transcription: it does not prove agreement
   with an independent model of RFC 5869, is not formally bridged to Part B's bitstring model, and
   does not claim that SHA-256 or SHA-512 is a cryptographic extractor or PRF.

2. **Part B — Single-session, fixed-length Extract-then-Expand security step (intermediate step):**
   Provides an intermediate single-session, fixed-length, non-adaptive hybrid reduction step toward
   [Krawczyk2010], Section 5 (Theorem 2), and [RFC5869], Section 1, over abstract bitstrings
   (`List Bool`) using `Cslib.Crypto.KeyDerivation` and `Cslib.Crypto.PseudorandomFunctionOn`.
   This is an intermediate step, not the full multi-session adaptive cited theorem (which remains
   open and unregistered; see `#5293`):
   * `ctxOf (sideInfo s)` and `outBits n` are fixed functions of `sideInfo s` and `n` rather than
     adversary-chosen `info`/`L` or multi-key queries under a single `PRK`.
   * The reduction operates over the abstract bitstring construction `hkdfExpandBits`, not bridged
     to Part A's byte-level HMAC-SHA-2 specification.
   * Conditionally from two registered standard assumptions—`KeyDerivation.SecureAgainstTarget`
     for extraction and `PseudorandomFunctionOn valid outLen prf` for counter-feedback
     expansion—Step 1 replaces `extract s` with a uniform `n`-bit `PRK` via `extractorReduction`
     (`isPPT_extractorReduction`), and Step 2 replaces `prf prk` with the lazy random function of
     `prfIdealGameOn` via `expandPRFReduction` (`isOraclePPT_expandPRFReduction`). Because each
     feedback query `T(i - 1) || info || counterByteBits i` ends with a distinct 8-bit counter byte
     `i ∈ {1, ..., N}` (`N ≤ 255`), every query is a guaranteed cache miss in the ideal PRF game,
     yielding independent uniform `outLen n`-bit blocks whose `outBits n`-bit prefix is exact
     `BitString.uniformList (outBits n)`.

## Main definitions

* `Cslib.Crypto.HKDF.ValidHKDFExpandLen`: RFC 5869 §2.3 output-length domain `L ≤ 255 * HashLen`.
* `Cslib.Crypto.HKDF.hkdfExtractWith`, `hkdfExpandWith`, `hkdfWith`: generic byte-level RFC 5869
  Extract, Expand, and combined HKDF.
* `Cslib.Crypto.HKDF.hkdfExtractSHA256`, `hkdfExpandSHA256`, `hkdfSHA256`,
  `hkdfExtractSHA512`, `hkdfExpandSHA512`, `hkdfSHA512`, `byteKDFSHA256`: canonical SHA-256 and
  SHA-512 instantiations built directly on `Cslib.Crypto.HMAC`.
* `Cslib.Crypto.HKDF.counterByteBits`, `ExpandLoopState`, `expandBitsStep`, `hkdfExpandBits`,
  `hkdfDerive`: word-level RFC 5869 counter-feedback Expand and Extract-then-Expand derivation.
* `Cslib.Crypto.HKDF.hkdfRealGame`, `hkdfHybridGame`, `hkdfIdealGame`: single-session real,
  hybrid, and ideal key-derivation experiments for Extract-then-Expand.
* `Cslib.Crypto.HKDF.extractorReduction`, `expandPRFReduction`: explicit PPT and oracle-PPT
  reductions for the Extract and Expand game hops.

## Main results

* `Cslib.Crypto.HKDF.length_hkdfExtractSHA256`, `length_hkdfExpandSHA256`, `length_hkdfSHA256`,
  `length_hkdfExtractSHA512`, `length_hkdfExpandSHA512`, `length_hkdfSHA512`: exact output lengths.
* `Cslib.Crypto.HKDF.hkdfExtractSHA256_nil`, `hkdfExtractSHA512_nil`: empty-salt zero-fill rule.
* `Cslib.Crypto.HKDF.take_hkdfExpandWith`, `take_hkdfExpandSHA256`, `take_hkdfExpandSHA512`:
  prefix consistency of HKDF-Expand.
* `Cslib.Crypto.HKDF.isPPT_extractorReduction`, `isOraclePPT_expandPRFReduction`: uniform strict
  PPT and oracle-PPT efficiency certificates for both reductions.
* `Cslib.Crypto.HKDF.advantage_hkdf_singleSession_le`: single-session, fixed-length concrete `ℝ≥0`
  hybrid `Game.advantage` step toward [Krawczyk2010], Section 5, Theorem 2.
* `Cslib.Crypto.HKDF.hkdf_singleSession_secure`: single-session, fixed-length asymptotic
  Extract-then-Expand `Game.Indistinguishable` security step toward [Krawczyk2010], Section 5,
  Theorem 2.

## References

* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3 and Appendix A.
* [H. Krawczyk, *Cryptographic Extraction and Key Derivation: The HKDF Scheme*, CRYPTO 2010,
  LNCS 6223, pp. 631--648][Krawczyk2010], Section 5.
-/

namespace Cslib.Crypto.HKDF

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ## Part A: Canonical byte-level RFC 5869 specification -/

@[expose] public section ByteLevel

/-- The RFC 5869 Section 2.3 output-length domain for `HKDF-Expand`: `L ≤ 255 * HashLen`, so the
block count `N = ⌈L / HashLen⌉` fits in one unsigned nonzero counter byte `1..255`. -/
def ValidHKDFExpandLen (hashLen L : ℕ) : Prop :=
  L ≤ 255 * hashLen

instance (hashLen L : ℕ) : Decidable (ValidHKDFExpandLen hashLen L) := by
  unfold ValidHKDFExpandLen
  infer_instance

/-- Within `ValidHKDFExpandLen hashLen L`, the RFC 5869 block count `N = ⌈L / HashLen⌉` is at
most `255`, so every counter byte `1..N` is distinct and nonzero without wrap-around. -/
theorem ceilDiv_le_255_of_validHKDFExpandLen {hashLen L : ℕ}
    (h : ValidHKDFExpandLen hashLen L) : L ⌈/⌉ hashLen ≤ 255 := by
  rcases Nat.eq_zero_or_pos hashLen with rfl | hpos
  · simp
  · exact (Nat.ceilDiv_le_iff hpos).2 h

/-- RFC 5869 Section 2.2 `HKDF-Extract(salt, IKM)` parameterized by a byte-list MAC and its
digest length `hashLen`. When `salt` is empty, it defaults to `hashLen` zero bytes. -/
def hkdfExtractWith (mac : List Byte → List Byte → List Byte) (hashLen : ℕ)
    (salt ikm : List Byte) : List Byte :=
  let effectiveSalt := if salt.isEmpty then List.replicate hashLen 0 else salt
  mac effectiveSalt ikm

/-- Empty salt in `hkdfExtractWith` uses `hashLen` zero bytes. -/
@[simp, scoped grind =] theorem hkdfExtractWith_nil
    (mac : List Byte → List Byte → List Byte) (hashLen : ℕ) (ikm : List Byte) :
    hkdfExtractWith mac hashLen [] ikm = mac (List.replicate hashLen 0) ikm := rfl

/-- Empty salt agrees with an explicit `hashLen`-byte all-zero salt. -/
theorem hkdfExtractWith_nil_eq_zeros (mac : List Byte → List Byte → List Byte)
    (hashLen : ℕ) (ikm : List Byte) :
    hkdfExtractWith mac hashLen [] ikm =
      hkdfExtractWith mac hashLen (List.replicate hashLen 0) ikm := by
  cases hashLen with
  | zero => rfl
  | succ _ => rfl

/-- `hkdfExtractWith` returns `hashLen` bytes whenever the underlying MAC does. -/
@[scoped grind =] theorem length_hkdfExtractWith {mac : List Byte → List Byte → List Byte}
    {hashLen : ℕ} (hmac : ∀ k m, (mac k m).length = hashLen) (salt ikm : List Byte) :
    (hkdfExtractWith mac hashLen salt ikm).length = hashLen :=
  hmac _ _

/-- RFC 5869 Section 2.3 Expand recurrence computing `(T(n), T(1) || ... || T(n))` with
`T(0) = []` and `T(i + 1) = mac prk (T(i) || info || [(i + 1) mod 256])`. -/
def hkdfExpandStep (mac : List Byte → List Byte → List Byte) (prk info : List Byte) :
    ℕ → List Byte × List Byte
  | 0 => ([], [])
  | n + 1 =>
    let (prev, acc) := hkdfExpandStep mac prk info n
    let next := mac prk (prev ++ info ++ [⟨(n + 1) % 256, Nat.mod_lt _ (by decide)⟩])
    (next, acc ++ next)

/-- Zero steps of `hkdfExpandStep` produce the empty state `([], [])`. -/
@[simp, scoped grind =] theorem hkdfExpandStep_zero
    (mac : List Byte → List Byte → List Byte) (prk info : List Byte) :
    hkdfExpandStep mac prk info 0 = ([], []) := rfl

/-- The accumulated output of `n` steps of `hkdfExpandStep` has length `n * hashLen`. -/
theorem length_hkdfExpandStep_snd
    {mac : List Byte → List Byte → List Byte} {hashLen : ℕ}
    (hmac : ∀ k m, (mac k m).length = hashLen) (prk info : List Byte) (n : ℕ) :
    (hkdfExpandStep mac prk info n).2.length = n * hashLen := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [hkdfExpandStep, List.length_append, ih, hmac, Nat.add_mul, Nat.one_mul]

/-- Running more Expand steps strictly extends the accumulated byte stream on the right. -/
theorem hkdfExpandStep_snd_prefix (mac : List Byte → List Byte → List Byte)
    (prk info : List Byte) {m n : ℕ} (h : m ≤ n) :
    ∃ rest, (hkdfExpandStep mac prk info n).2 = (hkdfExpandStep mac prk info m).2 ++ rest := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨rest, hrest⟩ := ih
    rw [← Nat.add_assoc, hkdfExpandStep]
    dsimp only
    rw [hrest, List.append_assoc]
    exact ⟨_, rfl⟩

/-- RFC 5869 Section 2.3 `HKDF-Expand(PRK, info, L)` parameterized by a byte-list MAC and its
digest length `hashLen`. Returns `none` when `L > 255 * hashLen` (violating
`ValidHKDFExpandLen hashLen L`, where the 1-byte RFC 5869 counter would overflow `255` and wrap
to `0x00`), and `some` of the first `L` bytes of `T(1) || ... || T(⌈L / hashLen⌉)` otherwise. -/
def hkdfExpandWith (mac : List Byte → List Byte → List Byte) (hashLen : ℕ)
    (prk info : List Byte) (L : ℕ) : Option (List Byte) :=
  if ValidHKDFExpandLen hashLen L then
    some (((hkdfExpandStep mac prk info (L ⌈/⌉ hashLen)).2).take L)
  else
    none

/-- `hkdfExpandWith` succeeds if and only if `ValidHKDFExpandLen hashLen L` (`L ≤ 255 * hashLen`).
-/
@[simp] theorem hkdfExpandWith_isSome_iff
    (mac : List Byte → List Byte → List Byte) (hashLen : ℕ) (prk info : List Byte) (L : ℕ) :
    (hkdfExpandWith mac hashLen prk info L).isSome ↔ ValidHKDFExpandLen hashLen L := by
  simp [hkdfExpandWith]

/-- `hkdfExpandWith` returns `none` if and only if `L > 255 * hashLen`. -/
@[simp] theorem hkdfExpandWith_eq_none_iff
    (mac : List Byte → List Byte → List Byte) (hashLen : ℕ) (prk info : List Byte) (L : ℕ) :
    hkdfExpandWith mac hashLen prk info L = none ↔ ¬ ValidHKDFExpandLen hashLen L := by
  simp [hkdfExpandWith]

/-- Requesting zero bytes from `hkdfExpandWith` produces `some []`. -/
@[simp, scoped grind =] theorem hkdfExpandWith_zero
    (mac : List Byte → List Byte → List Byte) (hashLen : ℕ) (prk info : List Byte) :
    hkdfExpandWith mac hashLen prk info 0 = some [] := by
  simp [hkdfExpandWith, ValidHKDFExpandLen]

/-- `hkdfExpandWith` returns `some` of length `L` within `ValidHKDFExpandLen hashLen L` (and
`none` above `255 * hashLen`) whenever the MAC returns `hashLen` bytes. -/
@[scoped grind =] theorem length_hkdfExpandWith {mac : List Byte → List Byte → List Byte}
    {hashLen : ℕ} (hmac : ∀ k m, (mac k m).length = hashLen)
    (prk info : List Byte) (L : ℕ) :
    (hkdfExpandWith mac hashLen prk info L).map List.length =
      if L ≤ 255 * hashLen then some L else none := by
  unfold hkdfExpandWith ValidHKDFExpandLen
  split_ifs with h
  · rcases Nat.eq_zero_or_pos hashLen with rfl | hpos
    · obtain rfl : L = 0 := Nat.eq_zero_of_le_zero h
      simp
    · simp only [Option.map_some, List.length_take, length_hkdfExpandStep_snd hmac,
        Nat.min_eq_left (Nat.le_ceilDiv_mul hpos)]
  · rfl

/-- Any successful output of `hkdfExpandWith` has exact length `L` whenever the MAC returns
`hashLen` bytes. -/
theorem length_of_hkdfExpandWith_eq_some {mac : List Byte → List Byte → List Byte}
    {hashLen : ℕ} (hmac : ∀ k m, (mac k m).length = hashLen)
    {prk info okm : List Byte} {L : ℕ}
    (h : hkdfExpandWith mac hashLen prk info L = some okm) :
    okm.length = L :=
  KDF.length_of_expand_eq_some_of_length (length_hkdfExpandWith hmac) h

/-- Prefix consistency of `hkdfExpandWith`: requesting `L₂` bytes within
`ValidHKDFExpandLen hashLen L₂` and taking the first `L₁ ≤ L₂` bytes yields the exact same output
as requesting `L₁` bytes directly. -/
theorem take_hkdfExpandWith {mac : List Byte → List Byte → List Byte} {hashLen : ℕ}
    (hmac : ∀ k m, (mac k m).length = hashLen)
    (prk info : List Byte) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (h₂ : ValidHKDFExpandLen hashLen L₂) :
    (hkdfExpandWith mac hashLen prk info L₂).map (List.take L₁) =
      hkdfExpandWith mac hashLen prk info L₁ := by
  rcases Nat.eq_zero_or_pos hashLen with rfl | hpos
  · obtain rfl : L₂ = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : L₁ = 0 := Nat.eq_zero_of_le_zero h
    simp
  · have h₁ : ValidHKDFExpandLen hashLen L₁ := le_trans h h₂
    have hblocks : L₁ ⌈/⌉ hashLen ≤ L₂ ⌈/⌉ hashLen :=
      (Nat.ceilDiv_le_iff hpos).2 (h.trans (Nat.le_ceilDiv_mul hpos))
    obtain ⟨rest, hrest⟩ := hkdfExpandStep_snd_prefix mac prk info hblocks
    have hlen : L₁ ≤ (hkdfExpandStep mac prk info (L₁ ⌈/⌉ hashLen)).2.length := by
      rw [length_hkdfExpandStep_snd hmac]
      exact Nat.le_ceilDiv_mul hpos
    simp only [hkdfExpandWith, h₁, h₂, ↓reduceIte, Option.map_some, List.take_take,
      Nat.min_eq_left h, hrest, List.take_append_of_le_length hlen]

/-- Combined RFC 5869 `HKDF(salt, IKM, info, L) = HKDF-Expand(HKDF-Extract(salt, IKM), info, L)`
parameterized by a byte-list MAC and `hashLen`, returning `none` when `L > 255 * hashLen`. -/
def hkdfWith (mac : List Byte → List Byte → List Byte) (hashLen : ℕ)
    (salt ikm info : List Byte) (L : ℕ) : Option (List Byte) :=
  hkdfExpandWith mac hashLen (hkdfExtractWith mac hashLen salt ikm) info L

/-- `hkdfWith` succeeds if and only if `ValidHKDFExpandLen hashLen L` (`L ≤ 255 * hashLen`). -/
@[simp] theorem hkdfWith_isSome_iff (mac : List Byte → List Byte → List Byte)
    (hashLen : ℕ) (salt ikm info : List Byte) (L : ℕ) :
    (hkdfWith mac hashLen salt ikm info L).isSome ↔ ValidHKDFExpandLen hashLen L :=
  hkdfExpandWith_isSome_iff mac hashLen _ info L

/-- `hkdfWith` returns `none` if and only if `L > 255 * hashLen`. -/
@[simp] theorem hkdfWith_eq_none_iff (mac : List Byte → List Byte → List Byte)
    (hashLen : ℕ) (salt ikm info : List Byte) (L : ℕ) :
    hkdfWith mac hashLen salt ikm info L = none ↔ ¬ ValidHKDFExpandLen hashLen L :=
  hkdfExpandWith_eq_none_iff mac hashLen _ info L

/-- Requesting zero bytes from `hkdfWith` produces `some []`. -/
@[simp, scoped grind =] theorem hkdfWith_zero (mac : List Byte → List Byte → List Byte)
    (hashLen : ℕ) (salt ikm info : List Byte) :
    hkdfWith mac hashLen salt ikm info 0 = some [] :=
  hkdfExpandWith_zero mac hashLen _ info

/-- `hkdfWith` returns `some` of length `L` within `ValidHKDFExpandLen hashLen L` (and `none`
above `255 * hashLen`) whenever the MAC returns `hashLen` bytes. -/
@[scoped grind =] theorem length_hkdfWith {mac : List Byte → List Byte → List Byte}
    {hashLen : ℕ} (hmac : ∀ k m, (mac k m).length = hashLen)
    (salt ikm info : List Byte) (L : ℕ) :
    (hkdfWith mac hashLen salt ikm info L).map List.length =
      if L ≤ 255 * hashLen then some L else none :=
  length_hkdfExpandWith hmac _ info L

/-- Canonical RFC 5869 `HKDF-Extract` with HMAC-SHA-256 (`HashLen = 32`). -/
def hkdfExtractSHA256 (salt ikm : List Byte) : List Byte :=
  hkdfExtractWith HMAC.hmacSHA256Bytes 32 salt ikm

/-- Canonical RFC 5869 `HKDF-Expand` with HMAC-SHA-256 (`HashLen = 32`), returning `none` when
`L > 255 * 32`. -/
def hkdfExpandSHA256 (prk info : List Byte) (L : ℕ) : Option (List Byte) :=
  hkdfExpandWith HMAC.hmacSHA256Bytes 32 prk info L

/-- Canonical RFC 5869 combined `HKDF` with HMAC-SHA-256 (`HashLen = 32`), returning `none` when
`L > 255 * 32`. -/
def hkdfSHA256 (salt ikm info : List Byte) (L : ℕ) : Option (List Byte) :=
  hkdfWith HMAC.hmacSHA256Bytes 32 salt ikm info L

/-- Canonical RFC 5869 `HKDF-Extract` with HMAC-SHA-512 (`HashLen = 64`). -/
def hkdfExtractSHA512 (salt ikm : List Byte) : List Byte :=
  hkdfExtractWith HMAC.hmacSHA512Bytes 64 salt ikm

/-- Canonical RFC 5869 `HKDF-Expand` with HMAC-SHA-512 (`HashLen = 64`), returning `none` when
`L > 255 * 64`. -/
def hkdfExpandSHA512 (prk info : List Byte) (L : ℕ) : Option (List Byte) :=
  hkdfExpandWith HMAC.hmacSHA512Bytes 64 prk info L

/-- Canonical RFC 5869 combined `HKDF` with HMAC-SHA-512 (`HashLen = 64`), returning `none` when
`L > 255 * 64`. -/
def hkdfSHA512 (salt ikm info : List Byte) (L : ℕ) : Option (List Byte) :=
  hkdfWith HMAC.hmacSHA512Bytes 64 salt ikm info L

/-- `hkdfExtractSHA256` equals `(HMAC.hmacSHA256 effectiveSalt ikm).toList`. -/
theorem hkdfExtractSHA256_eq_hmacSHA256 (salt ikm : List Byte) :
    hkdfExtractSHA256 salt ikm =
      (HMAC.hmacSHA256 (if salt.isEmpty then List.replicate 32 0 else salt) ikm).toList :=
  HMAC.hmacSHA256Bytes_eq_toList _ ikm

/-- `hkdfExtractSHA512` equals `(HMAC.hmacSHA512 effectiveSalt ikm).toList`. -/
theorem hkdfExtractSHA512_eq_hmacSHA512 (salt ikm : List Byte) :
    hkdfExtractSHA512 salt ikm =
      (HMAC.hmacSHA512 (if salt.isEmpty then List.replicate 64 0 else salt) ikm).toList :=
  HMAC.hmacSHA512Bytes_eq_toList _ ikm

/-- `hkdfExtractSHA256` always returns 32 bytes. -/
@[simp, scoped grind =] theorem length_hkdfExtractSHA256 (salt ikm : List Byte) :
    (hkdfExtractSHA256 salt ikm).length = 32 :=
  length_hkdfExtractWith HMAC.length_hmacSHA256Bytes salt ikm

/-- `hkdfExtractSHA512` always returns 64 bytes. -/
@[simp, scoped grind =] theorem length_hkdfExtractSHA512 (salt ikm : List Byte) :
    (hkdfExtractSHA512 salt ikm).length = 64 :=
  length_hkdfExtractWith HMAC.length_hmacSHA512Bytes salt ikm

/-- `hkdfExpandSHA256` succeeds if and only if `ValidHKDFExpandLen 32 L` (`L ≤ 255 * 32`). -/
@[simp] theorem hkdfExpandSHA256_isSome_iff (prk info : List Byte) (L : ℕ) :
    (hkdfExpandSHA256 prk info L).isSome ↔ ValidHKDFExpandLen 32 L :=
  hkdfExpandWith_isSome_iff HMAC.hmacSHA256Bytes 32 prk info L

/-- `hkdfExpandSHA512` succeeds if and only if `ValidHKDFExpandLen 64 L` (`L ≤ 255 * 64`). -/
@[simp] theorem hkdfExpandSHA512_isSome_iff (prk info : List Byte) (L : ℕ) :
    (hkdfExpandSHA512 prk info L).isSome ↔ ValidHKDFExpandLen 64 L :=
  hkdfExpandWith_isSome_iff HMAC.hmacSHA512Bytes 64 prk info L

/-- `hkdfSHA256` succeeds if and only if `ValidHKDFExpandLen 32 L` (`L ≤ 255 * 32`). -/
@[simp] theorem hkdfSHA256_isSome_iff (salt ikm info : List Byte) (L : ℕ) :
    (hkdfSHA256 salt ikm info L).isSome ↔ ValidHKDFExpandLen 32 L :=
  hkdfWith_isSome_iff HMAC.hmacSHA256Bytes 32 salt ikm info L

/-- `hkdfSHA512` succeeds if and only if `ValidHKDFExpandLen 64 L` (`L ≤ 255 * 64`). -/
@[simp] theorem hkdfSHA512_isSome_iff (salt ikm info : List Byte) (L : ℕ) :
    (hkdfSHA512 salt ikm info L).isSome ↔ ValidHKDFExpandLen 64 L :=
  hkdfWith_isSome_iff HMAC.hmacSHA512Bytes 64 salt ikm info L

/-- `hkdfExpandSHA256` returns `some` of length `L` when `L ≤ 255 * 32`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hkdfExpandSHA256 (prk info : List Byte) (L : ℕ) :
    (hkdfExpandSHA256 prk info L).map List.length = if L ≤ 255 * 32 then some L else none :=
  length_hkdfExpandWith HMAC.length_hmacSHA256Bytes prk info L

/-- `hkdfExpandSHA512` returns `some` of length `L` when `L ≤ 255 * 64`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hkdfExpandSHA512 (prk info : List Byte) (L : ℕ) :
    (hkdfExpandSHA512 prk info L).map List.length = if L ≤ 255 * 64 then some L else none :=
  length_hkdfExpandWith HMAC.length_hmacSHA512Bytes prk info L

/-- `hkdfSHA256` returns `some` of length `L` when `L ≤ 255 * 32`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hkdfSHA256 (salt ikm info : List Byte) (L : ℕ) :
    (hkdfSHA256 salt ikm info L).map List.length = if L ≤ 255 * 32 then some L else none :=
  length_hkdfWith HMAC.length_hmacSHA256Bytes salt ikm info L

/-- `hkdfSHA512` returns `some` of length `L` when `L ≤ 255 * 64`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hkdfSHA512 (salt ikm info : List Byte) (L : ℕ) :
    (hkdfSHA512 salt ikm info L).map List.length = if L ≤ 255 * 64 then some L else none :=
  length_hkdfWith HMAC.length_hmacSHA512Bytes salt ikm info L

/-- Any successful output of `hkdfExpandSHA256` has exact length `L`. -/
theorem length_of_hkdfExpandSHA256_eq_some {prk info okm : List Byte} {L : ℕ}
    (h : hkdfExpandSHA256 prk info L = some okm) : okm.length = L :=
  length_of_hkdfExpandWith_eq_some HMAC.length_hmacSHA256Bytes h

/-- Any successful output of `hkdfExpandSHA512` has exact length `L`. -/
theorem length_of_hkdfExpandSHA512_eq_some {prk info okm : List Byte} {L : ℕ}
    (h : hkdfExpandSHA512 prk info L = some okm) : okm.length = L :=
  length_of_hkdfExpandWith_eq_some HMAC.length_hmacSHA512Bytes h

/-- Any successful output of `hkdfSHA256` has exact length `L`. -/
theorem length_of_hkdfSHA256_eq_some {salt ikm info okm : List Byte} {L : ℕ}
    (h : hkdfSHA256 salt ikm info L = some okm) : okm.length = L :=
  length_of_hkdfExpandWith_eq_some HMAC.length_hmacSHA256Bytes h

/-- Any successful output of `hkdfSHA512` has exact length `L`. -/
theorem length_of_hkdfSHA512_eq_some {salt ikm info okm : List Byte} {L : ℕ}
    (h : hkdfSHA512 salt ikm info L = some okm) : okm.length = L :=
  length_of_hkdfExpandWith_eq_some HMAC.length_hmacSHA512Bytes h

/-- Empty salt in `hkdfExtractSHA256` matches an explicit 32-byte all-zero salt. -/
theorem hkdfExtractSHA256_nil (ikm : List Byte) :
    hkdfExtractSHA256 [] ikm = hkdfExtractSHA256 (List.replicate 32 0) ikm :=
  hkdfExtractWith_nil_eq_zeros HMAC.hmacSHA256Bytes 32 ikm

/-- Empty salt in `hkdfExtractSHA512` matches an explicit 64-byte all-zero salt. -/
theorem hkdfExtractSHA512_nil (ikm : List Byte) :
    hkdfExtractSHA512 [] ikm = hkdfExtractSHA512 (List.replicate 64 0) ikm :=
  hkdfExtractWith_nil_eq_zeros HMAC.hmacSHA512Bytes 64 ikm

/-- Prefix consistency of `hkdfExpandSHA256` within `ValidHKDFExpandLen 32 L₂`. -/
theorem take_hkdfExpandSHA256 (prk info : List Byte) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (h₂ : ValidHKDFExpandLen 32 L₂) :
    (hkdfExpandSHA256 prk info L₂).map (List.take L₁) = hkdfExpandSHA256 prk info L₁ :=
  take_hkdfExpandWith HMAC.length_hmacSHA256Bytes prk info h h₂

/-- Prefix consistency of `hkdfExpandSHA512` within `ValidHKDFExpandLen 64 L₂`. -/
theorem take_hkdfExpandSHA512 (prk info : List Byte) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (h₂ : ValidHKDFExpandLen 64 L₂) :
    (hkdfExpandSHA512 prk info L₂).map (List.take L₁) = hkdfExpandSHA512 prk info L₁ :=
  take_hkdfExpandWith HMAC.length_hmacSHA512Bytes prk info h h₂

/-- Prefix consistency of `hkdfSHA256` within `ValidHKDFExpandLen 32 L₂`. -/
theorem take_hkdfSHA256 (salt ikm info : List Byte) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (h₂ : ValidHKDFExpandLen 32 L₂) :
    (hkdfSHA256 salt ikm info L₂).map (List.take L₁) = hkdfSHA256 salt ikm info L₁ :=
  take_hkdfExpandSHA256 _ info h h₂

/-- Prefix consistency of `hkdfSHA512` within `ValidHKDFExpandLen 64 L₂`. -/
theorem take_hkdfSHA512 (salt ikm info : List Byte) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (h₂ : ValidHKDFExpandLen 64 L₂) :
    (hkdfSHA512 salt ikm info L₂).map (List.take L₁) = hkdfSHA512 salt ikm info L₁ :=
  take_hkdfExpandSHA512 _ info h h₂

/-- Canonical RFC 5869 `HKDF-SHA-256` packaged as a `KDF.ByteKDF` (`digestLen = 32`,
`maxExpandLen = 255 * 32`). -/
def byteKDFSHA256 : KDF.ByteKDF where
  digestLen := 32
  extract := hkdfExtractSHA256
  expand := hkdfExpandSHA256
  extract_length := length_hkdfExtractSHA256
  expand_length := length_hkdfExpandSHA256

end ByteLevel

/-! ## Part B: Single-session, fixed-length Extract-then-Expand security step -/

public section Security

/-- Eight-bit big-endian encoding of the low byte of a block counter `c` (RFC 5869, Section 2.3).
For `c < 256`, this coincides with `byteBitsBE ⟨c, _⟩`. -/
@[expose] def counterByteBits (c : ℕ) : List Bool :=
  [(c / 128) % 2 == 1, (c / 64) % 2 == 1, (c / 32) % 2 == 1, (c / 16) % 2 == 1,
    (c / 8) % 2 == 1, (c / 4) % 2 == 1, (c / 2) % 2 == 1, c % 2 == 1]

/-- `counterByteBits` always emits exactly eight bits. -/
@[simp, scoped grind =] theorem length_counterByteBits (c : ℕ) :
    (counterByteBits c).length = 8 := rfl

/-- Distinct byte counters below `256` have distinct eight-bit encodings. -/
theorem counterByteBits_injective {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : counterByteBits a = counterByteBits b) : a = b := by
  have hbit : ∀ x y : ℕ, ((x % 2 == 1) = (y % 2 == 1)) → x % 2 = y % 2 := by
    intro x y hxy
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp_all
  simp only [counterByteBits, List.cons.injEq, and_true] at h
  rcases h with ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩
  have := hbit (a / 128) (b / 128) h7
  have := hbit (a / 64) (b / 64) h6
  have := hbit (a / 32) (b / 32) h5
  have := hbit (a / 16) (b / 16) h4
  have := hbit (a / 8) (b / 8) h3
  have := hbit (a / 4) (b / 4) h2
  have := hbit (a / 2) (b / 2) h1
  have := hbit a b h0
  omega

/-- Queries ending with distinct counter bytes below `256` are pairwise distinct regardless of
their prefixes (including the RFC 5869 length change between `T(0) = []` and `T(1)`). -/
theorem append_counterByteBits_ne {u v : List Bool} {i j : ℕ}
    (hi : i < 256) (hj : j < 256) (hne : i ≠ j) :
    u ++ counterByteBits i ≠ v ++ counterByteBits j := by
  intro heq
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append] at hrev
  have hlen : (counterByteBits i).reverse.length = (counterByteBits j).reverse.length := by simp
  have hcb := List.reverse_injective (List.append_inj_left hrev hlen)
  exact hne (counterByteBits_injective hi hj hcb)

/-- `counterByteBits` is deterministic polynomial time on unary counters. -/
@[fun_prop]
theorem computableInPolyTime_counterByteBits :
    ComputableInPolyTime counterByteBits encUnary encBits := by
  have hbit (k : ℕ) : ComputableInPolyTime (fun c : ℕ => (c / k) % 2 == 1) encUnary encBool := by
    polytime
  unfold counterByteBits
  have h0 := hbit 1
  have h1 := hbit 2
  have h2 := hbit 4
  have h3 := hbit 8
  have h4 := hbit 16
  have h5 := hbit 32
  have h6 := hbit 64
  have h7 := hbit 128
  polytime

/-- State of the word-level RFC 5869 Expand counter-feedback loop: completed block count `ctr`,
previous block `prev = T(ctr)`, and accumulated output `acc = T(1) || ... || T(ctr)`. -/
structure ExpandLoopState where
  /-- Number of output blocks generated so far (`0 ≤ ctr ≤ N`). -/
  ctr : ℕ
  /-- Previous PRF output block `T(ctr)` (`[]` when `ctr = 0`). -/
  prev : List Bool
  /-- Concatenated output blocks `T(1) || ... || T(ctr)`. -/
  acc : List Bool

/-- Framed encoding of `ExpandLoopState`: unary `ctr` and `prev` framed, followed by `acc`. -/
private enc_structure encExpandLoopState : ExpandLoopState where
  ctr : encUnary, prev : encBits, acc : encBits

/-- One deterministic step of the word-level RFC 5869 Expand feedback chain:
`T(ctr + 1) = (prf prk (T(ctr) || info || counterByteBits (ctr + 1))).take blockBits`. -/
@[expose] def expandBitsStep (prf : List Bool → List Bool → List Bool) (prk info : List Bool)
    (blockBits : ℕ) (st : ExpandLoopState) : ExpandLoopState :=
  let ctr' := st.ctr + 1
  let next := (prf prk (st.prev ++ info ++ counterByteBits ctr')).take blockBits
  ⟨ctr', next, st.acc ++ next⟩

/-- Word-level RFC 5869 Expand: run `blocks` counter-feedback iterations starting from `T(0) = []`
and return the first `outBits` bits of `T(1) || ... || T(blocks)`. -/
@[expose] def hkdfExpandBits (prf : List Bool → List Bool → List Bool)
    (prk info : List Bool) (blocks blockBits outBits : ℕ) : List Bool :=
  ((expandBitsStep prf prk info blockBits)^[blocks] ⟨0, [], []⟩).acc.take outBits

/-- Combined word-level Extract-then-Expand derivation: run `extract` on the secret `s`, then
expand under context `ctxOf (sideInfo s)` for `blocks` blocks of `outLen` bits truncated to
`outBits` bits. -/
@[expose] def hkdfDerive {S X : Type} (sideInfo : S → X) (extract : S → List Bool)
    (prf : List Bool → List Bool → List Bool) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ) (s : S) : List Bool :=
  hkdfExpandBits prf (extract s) (ctxOf (sideInfo s)) blocks outLen outBits

/-- Real single-session Extract-then-Expand key-derivation game at security parameter `n`: sample
`s ← source n`, derive `OKM = hkdfDerive ... s`, and run `D n (sideInfo s) OKM`. -/
@[expose] noncomputable def hkdfRealGame {S X : Type} (source : ℕ → PMF S) (sideInfo : S → X)
    (extract : S → List Bool) (prf : List Bool → List Bool → List Bool)
    (ctxOf : X → List Bool) (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ) : Game :=
  KeyDerivation.realGame source sideInfo
    (fun s => hkdfDerive sideInfo extract prf ctxOf (blocks n) (outLen n) (outBits n) s) D n

/-- Hybrid single-session Extract-then-Expand game at security parameter `n`: replace `extract s`
by an independent uniform `n`-bit pseudorandom key `prk ← BitString.uniformList n`, then run
`hkdfExpandBits prf prk (ctxOf (sideInfo s))`. -/
@[expose] noncomputable def hkdfHybridGame {S X : Type} (source : ℕ → PMF S) (sideInfo : S → X)
    (prf : List Bool → List Bool → List Bool) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ) : Game :=
  (source n).bind fun s =>
    (BitString.uniformList n).bind fun prk =>
      ProbComp.eval (D n (sideInfo s)
        (hkdfExpandBits prf prk (ctxOf (sideInfo s)) (blocks n) (outLen n) (outBits n)))

/-- Ideal single-session Extract-then-Expand key-derivation game at security parameter `n`: sample
`s ← source n` and an independent uniform `outBits n`-bit key
`okm ← BitString.uniformList (outBits n)`. -/
@[expose] noncomputable def hkdfIdealGame {S X : Type} (source : ℕ → PMF S) (sideInfo : S → X)
    (outBits : ℕ → ℕ) (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ) : Game :=
  KeyDerivation.idealGame source sideInfo (fun m => BitString.uniformList (outBits m)) D n

/-- Explicit Step-1 (Extract hop) distinguisher: given `(n, x, prk)`, expands `prk` with `prf`
under context `ctxOf x` and forwards `(x, okm)` to `D`. -/
def extractorReduction {X : Type} (prf : List Bool → List Bool → List Bool)
    (ctxOf : X → List Bool) (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) :
    KeyDerivation.Distinguisher X (List Bool) :=
  fun n x prk =>
    D n x (hkdfExpandBits prf prk (ctxOf x) (blocks n) (outLen n) (outBits n))

/-- One oracle step of the RFC 5869 Expand counter-feedback chain against a function oracle on the
unit word channel: query `prev || info || counterByteBits (ctr + 1)` and cap the reply to
`blockBits` bits. -/
private def expandOracleStep (info : List Bool) (blockBits : ℕ) (st : ExpandLoopState) :
    FunctionOracleComp Unit ExpandLoopState := do
  let ctr' := st.ctr + 1
  let next ← List.take blockBits <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), st.prev ++ info ++ counterByteBits ctr')
  pure ⟨ctr', next, st.acc ++ next⟩

/-- Oracle prefix computing `blocks` iterations of `expandOracleStep` and truncating to `outBits`
bits. -/
private def expandOraclePrefix (info : List Bool) (blocks blockBits outBits : ℕ) :
    FunctionOracleComp Unit (List Bool) := do
  let final ← OracleComp.iterate blocks (expandOracleStep info blockBits) ⟨0, [], []⟩
  pure (final.acc.take outBits)

/-- Explicit Step-2 (Expand hop) PRF distinguisher: samples public side information
`x ← sampleInfo n`, evaluates the RFC 5869 Expand feedback chain via the external function oracle,
and forwards `(x, okm)` to `D n`. -/
def expandPRFReduction {X : Type} (sampleInfo : ℕ → ProbComp X) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ → ℕ) (D : KeyDerivation.Distinguisher X (List Bool)) :
    OracleDistinguisher :=
  fun n _ => do
    let x ← ProbOracleComp.sample (sampleInfo n)
    let okm ← expandOraclePrefix (ctxOf x) (blocks n) (outLen n) (outBits n)
    ProbOracleComp.sample (D n x okm)

/-! ### Efficiency certificates for both reductions -/

private structure ExpandParams where
  prk : List Bool
  info : List Bool
  blockBits : ℕ

private enc_structure encExpandParams : ExpandParams where
  prk : encBits, info : encBits, blockBits : encUnary

private structure ExtractorInput (X : Type) where
  secParam : ℕ
  side : X
  prk : List Bool

private enc_structure encExtractorInput (X : Type) (encX : X ↪ List Bool) : ExtractorInput X where
  secParam : encUnary, side : encX, prk : encBits

/-- `hkdfExpandBits` is computable in deterministic polynomial time when `prf` and the length
schedules are. -/
theorem computableInPolyTime_hkdfExpandBits {X : Type} {encX : X ↪ List Bool}
    {prf : List Bool → List Bool → List Bool} {ctxOf : X → List Bool}
    {blocks outLen outBits : ℕ → ℕ}
    (hprf : ComputableInPolyTime (fun p : List Bool × List Bool => prf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxOf encX encBits)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    ComputableInPolyTime
      (fun inp : ℕ × X × List Bool =>
        let (secParam, side, prk) := inp
        hkdfExpandBits prf prk (ctxOf side) (blocks secParam) (outLen secParam) (outBits secParam))
      (encProd encUnary (encProd encX encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : ExpandParams × ExpandLoopState =>
        expandBitsStep prf p.1.prk p.1.info p.1.blockBits p.2)
      (encProd encExpandParams encExpandLoopState) encExpandLoopState := by
    unfold expandBitsStep
    realize_ppt
  have hgrowthPoly :
      PolyBounded (fun inp : ExtractorInput X => (encExtractorInput X encX inp).length)
        (fun inp : ExtractorInput X => 3 * outLen inp.secParam + 4) := by
    have h1 : ComputableInPolyTime (fun inp : ExtractorInput X => 3 * outLen inp.secParam + 4)
        (encExtractorInput X encX) encUnary := by polytime
    simpa only [encUnary_apply, List.length_replicate] using h1.polyBounded_length
  have hiter : ComputableInPolyTime
      (fun inp : ExtractorInput X =>
        (expandBitsStep prf inp.prk (ctxOf inp.side) (outLen inp.secParam))^[blocks inp.secParam]
          ⟨0, [], []⟩)
      (encExtractorInput X encX) encExpandLoopState := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth
      (encPar := encExpandParams)
      (par := fun inp : ExtractorInput X =>
        (⟨inp.prk, ctxOf inp.side, outLen inp.secParam⟩ : ExpandParams))
      (count := fun inp : ExtractorInput X => blocks inp.secParam)
      (init := fun _ : ExtractorInput X => (⟨0, [], []⟩ : ExpandLoopState))
      (step := fun (par : ExpandParams) (st : ExpandLoopState) =>
        expandBitsStep prf par.prk par.info par.blockBits st)
      (by polytime) (by polytime) (by polytime) hstep hgrowthPoly ?_
    intro inp st
    have htake : ((prf inp.prk (st.prev ++ ctxOf inp.side ++
        counterByteBits (st.ctr + 1))).take (outLen inp.secParam)).length ≤
        outLen inp.secParam :=
      List.length_take_le _ _
    unfold expandBitsStep
    enc_len [encExpandLoopState_apply]
  have hmain : ComputableInPolyTime
      (fun inp : ExtractorInput X =>
        hkdfExpandBits prf inp.prk (ctxOf inp.side) (blocks inp.secParam) (outLen inp.secParam)
          (outBits inp.secParam))
      (encExtractorInput X encX) encBits := by
    unfold hkdfExpandBits
    realize_ppt
  exact hmain.comp
    (ComputableInPolyTime.of_eq (encIn := encProd encUnary (encProd encX encBits))
      (f := fun p : ℕ × X × List Bool =>
        let (secParam, side, prk) := p
        (⟨secParam, side, prk⟩ : ExtractorInput X))
      fun _ => rfl)

/-- **Efficiency of the Step-1 extractor reduction.** Whenever `prf`, `ctxOf`, and the length
schedules are deterministic polynomial time and `D` is uniform strict PPT, `extractorReduction` is
uniform strict PPT. -/
theorem isPPT_extractorReduction {X : Type} {encX : X ↪ List Bool}
    {prf : List Bool → List Bool → List Bool} {ctxOf : X → List Bool}
    {blocks outLen outBits : ℕ → ℕ} {D : KeyDerivation.Distinguisher X (List Bool)}
    (hprf : ComputableInPolyTime (fun p : List Bool × List Bool => prf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxOf encX encBits)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (hD : D.IsPPT encX encBits) :
    (extractorReduction prf ctxOf blocks outLen outBits D).IsPPT encX encBits := by
  unfold KeyDerivation.Distinguisher.IsPPT at hD ⊢
  unfold extractorReduction
  have hexp := computableInPolyTime_hkdfExpandBits hprf hctx hblocks houtLen houtBits
  realize_ppt

private theorem isOraclePPTOn_expandOraclePrefix {X : Type} {encX : X ↪ List Bool}
    {ctxOf : X → List Bool} {blocks outLen outBits : ℕ → ℕ}
    (hctx : ComputableInPolyTime ctxOf encX encBits)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encX) encBits
      (fun p : ℕ × X =>
        expandOraclePrefix (ctxOf p.2) (blocks p.1) (outLen p.1) (outBits p.1)) := by
  have hstep : IsOraclePPTOn (encProd (encProd encUnary encX) encExpandLoopState)
      encExpandLoopState
      (fun p : (ℕ × X) × ExpandLoopState =>
        expandOracleStep (ctxOf p.1.2) (outLen p.1.1) p.2) := by
    unfold expandOracleStep
    realize_ppt
  have hgrowthPoly : PolyBounded (fun p : ℕ × X => (encProd encUnary encX p).length)
      (fun p : ℕ × X => 3 * outLen p.1 + 4) := by
    have h1 : ComputableInPolyTime (fun p : ℕ × X => 3 * outLen p.1 + 4)
        (encProd encUnary encX) encUnary := by polytime
    simpa only [encUnary_apply, List.length_replicate] using h1.polyBounded_length
  have hiter : IsOraclePPTOn (encProd encUnary encX) encExpandLoopState
      (fun p : ℕ × X =>
        OracleComp.iterate (blocks p.1)
          (expandOracleStep (ctxOf p.2) (outLen p.1)) ⟨0, [], []⟩) := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth (by polytime) (by polytime) hstep
      hgrowthPoly ?_
    intro p st next hnext
    simp only [expandOracleStep, bind_pure_comp, OracleComp.mem_supportWith_map_iff] at hnext
    obtain ⟨reply, ⟨raw, -, rfl⟩, rfl⟩ := hnext
    have htake : (raw.take (outLen p.1)).length ≤ outLen p.1 := List.length_take_le _ _
    enc_len [encExpandLoopState_apply]
  unfold expandOraclePrefix
  realize_ppt

/-- **Efficiency of the Step-2 Expand PRF reduction.** Whenever `sampleInfo` is uniform strict
PPT, `ctxOf` and the length schedules are deterministic polynomial time, and `D` is uniform strict
PPT, `expandPRFReduction` is uniform strict oracle PPT. -/
theorem isOraclePPT_expandPRFReduction {X : Type} {encX : X ↪ List Bool}
    {sampleInfo : ℕ → ProbComp X} {ctxOf : X → List Bool}
    {blocks outLen outBits : ℕ → ℕ} {D : KeyDerivation.Distinguisher X (List Bool)}
    (hsample : IsPPTOn encUnary encX sampleInfo)
    (hctx : ComputableInPolyTime ctxOf encX encBits)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (hD : D.IsPPT encX encBits) :
    IsOraclePPT encBool (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D) := by
  unfold KeyDerivation.Distinguisher.IsPPT at hD
  have hpref := isOraclePPTOn_expandOraclePrefix hctx hblocks houtLen houtBits
  unfold expandPRFReduction
  realize_ppt

/-! ### Exact game equalities and hybrid security theorem -/

/-- Step 1 (real world): `hkdfRealGame` equals `KeyDerivation.realGame` for `extract` against
`extractorReduction`. -/
theorem hkdfRealGame_eq_extractReal {S X : Type} (source : ℕ → PMF S) (sideInfo : S → X)
    (extract : S → List Bool) (prf : List Bool → List Bool → List Bool)
    (ctxOf : X → List Bool) (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ) :
    hkdfRealGame source sideInfo extract prf ctxOf blocks outLen outBits D n =
      KeyDerivation.realGame source sideInfo extract
        (extractorReduction prf ctxOf blocks outLen outBits D) n := by
  rfl

/-- Step 1 (ideal world): `hkdfHybridGame` equals `KeyDerivation.idealGame` for `extract` against
`extractorReduction`. -/
theorem hkdfHybridGame_eq_extractIdeal {S X : Type} (source : ℕ → PMF S) (sideInfo : S → X)
    (prf : List Bool → List Bool → List Bool) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ) :
    hkdfHybridGame source sideInfo prf ctxOf blocks outLen outBits D n =
      KeyDerivation.idealGame source sideInfo (fun m => BitString.uniformList m)
        (extractorReduction prf ctxOf blocks outLen outBits D) n := by
  rfl

private theorem run_iterate_expandOracleStep {valid : List Bool → Bool}
    {prf : List Bool → List Bool → List Bool} {prk info : List Bool} {blockBits : ℕ}
    (hlen : ∀ q, valid q = true → (prf prk q).length = blockBits)
    (m : ℕ) (st : ExpandLoopState)
    (hprev : st.ctr = 0 ∧ st.prev = [] ∨ 0 < st.ctr ∧ st.prev.length = blockBits)
    (hvalid : ∀ prev ctr, (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = blockBits) →
      st.ctr ≤ ctr → ctr < st.ctr + m →
      valid (prev ++ info ++ counterByteBits (ctr + 1)) = true) :
    ProbOracleComp.run
      (OracleComp.iterate m (expandOracleStep info blockBits) st)
      (fun req => pure (prfOracleOn valid prf prk req.2)) =
    pure ((expandBitsStep prf prk info blockBits)^[m] st) := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    have hv0 : valid (st.prev ++ info ++ counterByteBits (st.ctr + 1)) = true :=
      hvalid st.prev st.ctr hprev le_rfl (by omega)
    have hlenNext : ((prf prk (st.prev ++ info ++ counterByteBits (st.ctr + 1))).take
        blockBits).length = blockBits := by
      rw [List.length_take, hlen _ hv0, Nat.min_self]
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.run_bind]
    have hstep :
        ProbOracleComp.run (expandOracleStep info blockBits st)
          (fun req => pure (prfOracleOn valid prf prk req.2)) =
        pure (expandBitsStep prf prk info blockBits st) := by
      simp only [expandOracleStep, expandBitsStep, prfOracleOn, ProbOracleComp.run_bind,
        ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
        pure_bind, ite_eq_left hv0]
    rw [hstep, pure_bind, Function.iterate_succ_apply]
    refine ih (expandBitsStep prf prk info blockBits st)
      (Or.inr ⟨Nat.succ_pos _, hlenNext⟩) fun prev ctr hp hlo hhi => ?_
    change st.ctr + 1 ≤ ctr at hlo
    change ctr < st.ctr + 1 + m at hhi
    exact hvalid prev ctr hp (by omega) (by omega)

/-- Step 2 (real PRF world): whenever `sampleInfo` matches `(source n).map sideInfo` and every
counter-feedback query is valid, `hkdfHybridGame` equals `prfRealGameOn` on `expandPRFReduction`. -/
theorem eval_prfRealGameOn_expandPRFReduction {S X : Type}
    (source : ℕ → PMF S) (sideInfo : S → X) (sampleInfo : ℕ → ProbComp X)
    (valid : ℕ → List Bool → Bool) (prf : List Bool → List Bool → List Bool)
    (ctxOf : X → List Bool) (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ)
    (hsample : ProbComp.eval (sampleInfo n) = (source n).map sideInfo)
    (hlength : ∀ key query, valid key.length query = true →
      (prf key query).length = outLen key.length)
    (hvalid : ∀ x ∈ (ProbComp.eval (sampleInfo n)).support, ∀ prev ctr,
      (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = outLen n) → ctr < blocks n →
      valid n (prev ++ ctxOf x ++ counterByteBits (ctr + 1)) = true) :
    ProbComp.eval
      (prfRealGameOn valid prf (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D) n) =
      hkdfHybridGame source sideInfo prf ctxOf blocks outLen outBits D n := by
  simp only [prfRealGameOn, expandPRFReduction, hkdfHybridGame, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  rw [PMF.bind_comm (source n)]
  apply PMF.bind_congr_on_support
  intro prk hprk
  have hprkLen : prk.length = n := BitString.length_of_mem_support_uniformList hprk
  simp only [hsample, PMF.bind_map, Function.comp_def]
  apply PMF.bind_congr_on_support
  intro s hs
  have hx : sideInfo s ∈ (ProbComp.eval (sampleInfo n)).support := by
    rw [hsample, PMF.mem_support_map_iff]
    exact ⟨s, hs, rfl⟩
  have hrun := run_iterate_expandOracleStep
    (valid := valid n) (prf := prf) (prk := prk) (info := ctxOf (sideInfo s))
    (blockBits := outLen n)
    (fun q hq => by simpa [hprkLen] using hlength prk q (by simpa [hprkLen] using hq))
    (blocks n) ⟨0, [], []⟩ (Or.inl ⟨rfl, rfl⟩)
    (fun prev ctr hp _ hhi => hvalid (sideInfo s) hx prev ctr hp (by simpa using hhi))
  simp [expandOraclePrefix, hkdfExpandBits, hrun]

private theorem eval_runState_iterate_expandOracleStep_ideal
    (valid : List Bool → Bool) (info : List Bool) (blockBits : ℕ)
    (m : ℕ) (st : ExpandLoopState) (cache : List (List Bool × List Bool))
    (hm : st.ctr + m ≤ 255)
    (hprev : st.ctr = 0 ∧ st.prev = [] ∨ 0 < st.ctr ∧ st.prev.length = blockBits)
    (hvalid : ∀ prev ctr, (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = blockBits) →
      st.ctr ≤ ctr → ctr < st.ctr + m →
      valid (prev ++ info ++ counterByteBits (ctr + 1)) = true)
    (hcache : ∀ entry ∈ cache, ∀ c, st.ctr < c → c ≤ st.ctr + m → ∀ u,
      entry.1 ≠ u ++ counterByteBits c) :
    (ProbComp.eval ((ProbOracleComp.runState
      (OracleComp.iterate m (expandOracleStep info blockBits) st)
      (fun req => cachedRandomFunctionOracle valid blockBits req.2)).run cache)).map
        (fun res => res.1.acc) =
    (BitString.uniformList (m * blockBits)).map (st.acc ++ ·) := by
  induction m generalizing st cache with
  | zero => simp [ProbOracleComp.runState_pure]
  | succ m ih =>
    let q := st.prev ++ info ++ counterByteBits (st.ctr + 1)
    have hv0 : valid (st.prev ++ info ++ counterByteBits (st.ctr + 1)) = true :=
      hvalid st.prev st.ctr hprev le_rfl (by omega)
    have hmiss : cache.lookup (st.prev ++ info ++ counterByteBits (st.ctr + 1)) = none :=
      List.lookup_eq_none_iff.2 fun entry hentry =>
        bne_iff_ne.2 (hcache entry hentry (st.ctr + 1) (Nat.lt_succ_self _) (by omega)
          (st.prev ++ info)).symm
    simp only [OracleComp.iterate_succ_bind, expandOracleStep, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_map, StateT.run_pure, cachedRandomFunctionOracle, pmf_norm]
    simp only [StateT.run, cachedSamplerOracle, ite_eq_left hv0, Cslib.memoize, hmiss,
      BitString.eval_sampleList, pmf_norm]
    rw [show (m + 1) * blockBits = blockBits + m * blockBits by rw [Nat.add_mul, Nat.one_mul,
      Nat.add_comm], BitString.uniformList_add, PMF.map_bind]
    apply PMF.bind_congr_on_support
    intro next hnext
    have hlen : next.length = blockBits := BitString.length_of_mem_support_uniformList hnext
    have hrec := ih ⟨st.ctr + 1, next, st.acc ++ next⟩ ((q, next) :: cache)
      (by dsimp only; omega) (Or.inr ⟨Nat.succ_pos _, hlen⟩)
      (fun prev ctr hp hlo hhi => by
        dsimp only at hlo hhi
        exact hvalid prev ctr hp (by omega) (by omega))
      fun entry hentry c hc1 hc2 u => by
        dsimp only at hc1 hc2
        rcases List.mem_cons.mp hentry with rfl | hmem
        · exact append_counterByteBits_ne (by omega) (by omega) (by omega)
        · exact hcache entry hmem c (by omega) (by omega) u
    simpa only [q, StateT.run, List.take_of_length_le hlen.le, pmf_norm, List.append_assoc]
      using hrec

/-- Step 2 (ideal PRF world): because the RFC 5869 counter bytes `1..blocks n` (`blocks n ≤ 255`)
make all feedback queries pairwise distinct, `prfIdealGameOn` on `expandPRFReduction` equals
`hkdfIdealGame`. -/
theorem eval_prfIdealGameOn_expandPRFReduction {S X : Type}
    (source : ℕ → PMF S) (sideInfo : S → X) (sampleInfo : ℕ → ProbComp X)
    (valid : ℕ → List Bool → Bool) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ)
    (hsample : ProbComp.eval (sampleInfo n) = (source n).map sideInfo)
    (hblocks : blocks n ≤ 255)
    (houtBits : outBits n ≤ blocks n * outLen n)
    (hvalid : ∀ x ∈ (ProbComp.eval (sampleInfo n)).support, ∀ prev ctr,
      (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = outLen n) → ctr < blocks n →
      valid n (prev ++ ctxOf x ++ counterByteBits (ctr + 1)) = true) :
    ProbComp.eval
      (prfIdealGameOn valid outLen
        (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D) n) =
      hkdfIdealGame source sideInfo outBits D n := by
  have hlift {α : Type} (m : ProbComp α) (s : List (List Bool × List Bool)) :
      ProbComp.eval ((StateT.lift m).run s) = (ProbComp.eval m).map (·, s) := by
    simp [StateT.lift, StateT.run, PMF.map]
  have hmapId {α : Type} (p : PMF α) : p.map (fun x => x) = p := PMF.map_id p
  rw [prfIdealGameOn, ← ProbOracleComp.runState]
  simp only [expandPRFReduction, expandOraclePrefix, hkdfIdealGame,
    KeyDerivation.idealGame, KeyDerivation.idealOutput, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    hlift, hsample, pmf_norm, hmapId]
  apply PMF.bind_congr_on_support
  intro s hs
  have hx : sideInfo s ∈ (ProbComp.eval (sampleInfo n)).support := by
    rw [hsample, PMF.mem_support_map_iff]
    exact ⟨s, hs, rfl⟩
  have hiter := eval_runState_iterate_expandOracleStep_ideal (valid n) (ctxOf (sideInfo s))
    (outLen n) (blocks n) ⟨0, [], []⟩ [] (by simpa using hblocks) (Or.inl ⟨rfl, rfl⟩)
    (fun prev ctr hp _ hhi => hvalid (sideInfo s) hx prev ctr hp (by simpa using hhi))
    (fun _ h => nomatch h)
  have hcongr :=
    congrArg (·.bind fun acc => ProbComp.eval (D n (sideInfo s) (acc.take (outBits n)))) hiter
  rw [← BitString.uniformList_take houtBits]
  simpa only [List.nil_append, PMF.bind_map, Function.comp_def] using hcongr

/-- Single-session, fixed-length, non-adaptive hybrid `ℝ≥0` advantage step toward
[Krawczyk2010], Section 5, Theorem 2 (not the full multi-session adaptive cited theorem, which
remains open and unregistered; see `#5293`): at each security parameter `n`, for fixed
`ctxOf (sideInfo s)` and `outBits n` over abstract bitstrings (`hkdfExpandBits`), the
distinguishing advantage of `D` between `hkdfRealGame` and `hkdfIdealGame` is at most the sum of
the Extract distinguishing advantage of `extractorReduction` and the PRF distinguishing advantage
of `expandPRFReduction`. -/
theorem advantage_hkdf_singleSession_le {S X : Type}
    (source : ℕ → PMF S) (sideInfo : S → X) (sampleInfo : ℕ → ProbComp X)
    (extract : S → List Bool) (valid : ℕ → List Bool → Bool)
    (prf : List Bool → List Bool → List Bool) (ctxOf : X → List Bool)
    (blocks outLen outBits : ℕ → ℕ)
    (D : KeyDerivation.Distinguisher X (List Bool)) (n : ℕ)
    (hsample : ProbComp.eval (sampleInfo n) = (source n).map sideInfo)
    (hblocks : blocks n ≤ 255)
    (houtBits : outBits n ≤ blocks n * outLen n)
    (hlength : ∀ key query, valid key.length query = true →
      (prf key query).length = outLen key.length)
    (hvalid : ∀ x ∈ (ProbComp.eval (sampleInfo n)).support, ∀ prev ctr,
      (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = outLen n) → ctr < blocks n →
      valid n (prev ++ ctxOf x ++ counterByteBits (ctr + 1)) = true) :
    Game.advantage
        (hkdfRealGame source sideInfo extract prf ctxOf blocks outLen outBits D n)
        (hkdfIdealGame source sideInfo outBits D n) ≤
      Game.advantage
        (KeyDerivation.realGame source sideInfo extract
          (extractorReduction prf ctxOf blocks outLen outBits D) n)
        (KeyDerivation.idealGame source sideInfo (fun m => BitString.uniformList m)
          (extractorReduction prf ctxOf blocks outLen outBits D) n) +
      Game.advantage
        (ProbComp.eval
          (prfRealGameOn valid prf (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D) n))
        (ProbComp.eval
          (prfIdealGameOn valid outLen
            (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D) n)) := by
  have htri := Game.advantage_triangle
    (hkdfRealGame source sideInfo extract prf ctxOf blocks outLen outBits D n)
    (hkdfHybridGame source sideInfo prf ctxOf blocks outLen outBits D n)
    (hkdfIdealGame source sideInfo outBits D n)
  rw [hkdfRealGame_eq_extractReal, hkdfHybridGame_eq_extractIdeal] at htri
  rw [eval_prfRealGameOn_expandPRFReduction source sideInfo sampleInfo valid prf ctxOf blocks
      outLen outBits D n hsample hlength hvalid,
    eval_prfIdealGameOn_expandPRFReduction source sideInfo sampleInfo valid ctxOf blocks
      outLen outBits D n hsample hblocks houtBits hvalid]
  exact htri

/-- Single-session, fixed-length, non-adaptive Extract-then-Expand security step toward
[Krawczyk2010], Section 5, Theorem 2, and [RFC5869], Section 1 (not the full multi-session
adaptive cited theorem, which remains open and unregistered; see `#5293`): for fixed context
`ctxOf (sideInfo s)` and fixed output schedule `outBits n` over abstract bitstrings
(`hkdfExpandBits`, not formally bridged to Part A's byte-level HMAC-SHA-2 specification), if
`extract` is a secure key extractor (`KeyDerivation.SecureAgainstTarget` outputting pseudorandom
`n`-bit keys given `sideInfo`), `prf` is a `PseudorandomFunctionOn valid outLen` covering the
RFC 5869 counter-feedback queries, and the public side-information marginal
`(source n).map sideInfo` and length schedules are efficiently computable with `blocks n ≤ 255` and
`outBits n ≤ blocks n * outLen n`, then `hkdfRealGame` and `hkdfIdealGame` are computationally
indistinguishable (`Game.Indistinguishable`) against all uniform strict-PPT key-derivation
distinguishers. -/
theorem hkdf_singleSession_secure {S X : Type} {encX : X ↪ List Bool}
    {source : ℕ → PMF S} {sideInfo : S → X} {sampleInfo : ℕ → ProbComp X}
    {extract : S → List Bool} {valid : ℕ → List Bool → Bool}
    {prf : List Bool → List Bool → List Bool} {ctxOf : X → List Bool}
    {blocks outLen outBits : ℕ → ℕ}
    (hextract : KeyDerivation.SecureAgainstTarget encX encBits source sideInfo extract
      (fun n => BitString.uniformList n))
    (hprf : PseudorandomFunctionOn valid outLen prf)
    (hsamplePPT : IsPPTOn encUnary encX sampleInfo)
    (hsample : ∀ n, ProbComp.eval (sampleInfo n) = (source n).map sideInfo)
    (hctx : ComputableInPolyTime ctxOf encX encBits)
    (hblocksPT : ComputableInPolyTime blocks encUnary encUnary)
    (houtLenPT : ComputableInPolyTime outLen encUnary encUnary)
    (houtBitsPT : ComputableInPolyTime outBits encUnary encUnary)
    (hblocks : ∀ n, blocks n ≤ 255)
    (houtBits : ∀ n, outBits n ≤ blocks n * outLen n)
    (hvalid : ∀ n, ∀ x ∈ (ProbComp.eval (sampleInfo n)).support, ∀ prev ctr,
      (ctr = 0 ∧ prev = [] ∨ 0 < ctr ∧ prev.length = outLen n) → ctr < blocks n →
      valid n (prev ++ ctxOf x ++ counterByteBits (ctr + 1)) = true) :
    Game.Indistinguishable
      (hkdfRealGame source sideInfo extract prf ctxOf blocks outLen outBits)
      (hkdfIdealGame source sideInfo outBits)
      (KeyDerivation.Distinguisher.IsPPT encX encBits) := by
  intro D hD
  have h1 := hextract (extractorReduction prf ctxOf blocks outLen outBits D)
    (isPPT_extractorReduction hprf.polyTime hctx hblocksPT houtLenPT houtBitsPT hD)
  have h2 := hprf.secure (expandPRFReduction sampleInfo ctxOf blocks outLen outBits D)
    (isOraclePPT_expandPRFReduction hsamplePPT hctx hblocksPT houtLenPT houtBitsPT hD)
  have hle (n : ℕ) := advantage_hkdf_singleSession_le source sideInfo sampleInfo extract valid prf
    ctxOf blocks outLen outBits D n (hsample n) (hblocks n) (houtBits n) hprf.length_eq (hvalid n)
  negligible using hle

end Security

end Cslib.Crypto.HKDF
