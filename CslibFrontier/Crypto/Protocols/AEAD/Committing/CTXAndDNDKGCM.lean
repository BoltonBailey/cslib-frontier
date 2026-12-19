/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Hierarchy
public import CslibFrontier.Init
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# `CTX` and `DNDK-GCM` Committing AEAD Constructions and `CMT-4` Security Reductions

This module formalizes two flagship committing AEAD constructions and proves their `CMT-4`
(and hence `CMT-3` and `CMT-1`) security reductions from collision-resistant hashing:

1. **Chan–Rogaway `CTX` generic committing AEAD wrapper** (`SplitTagAEAD`, `CtxInput`, `ctxCipher`,
   `ctxWordCipher`):
   Given a base split-tag AEAD `E` (`encBody`, `decBody`, `computeTag`) and a hash function `H`,
   `CTX` replaces the base tag `t = E.computeTag k n d c` with the context-bound tag
   `t* = H(k, n, d, t)`.
   * Exact decryption correctness (`correct_ctxCipher`, `correct_ctxWordCipher`) and tidiness
     (`tidy_ctxCipher`, `tidy_ctxWordCipher`).
   * Exact `1:1` collision extraction (`ctxCMT4ToCollisionFinder`) with an explicit uniform
     strict-PPT efficiency certificate (`isPPTOn_ctxCMT4ToCollisionFinder`) and tight concrete
     winning-probability bound (`succProbability_cmt4_ctxWordCipher_le_collisionGameFor`).
   * Asymptotic `CMT-4` / `CMT-3` security under standard `CollisionResistantForOn`
     (`negligible_cmt4_ctxWordCipher_of_collisionResistantForOn`,
     `cmt4_ctxWordCipher_of_collisionResistantForOn`,
     `cmt3_ctxWordCipher_of_collisionResistantForOn`).
   * Missing-check defensive counterexample (`not_cmt3_ctxOmitAD`): omitting associated data `d`
     from the `CTX` hash breaks `CMT-3`/`CMT-4` with probability `1` even when `H` is injective.

2. **Gueron–Ristenpart `DNDK-GCM` derived-nonce derived-key committing AEAD** (`dndkDeriveBlock`,
   `dndkDerive`, `dndkAes256Derive`, `dndkCipher`, `dndkWordCipher`):
   Given a 32-byte root key `K` and a 24-byte extended nonce `(N₀, N₁) : FixedBytes 12 ×
   FixedBytes 12`, `dndkDerive` evaluates four domain-separated counter blocks
   `B_i(N₀) = le32(i) ‖ N₀` (`i ∈ {0, 1, 2, 3}`) through a 256-bit-key block cipher `E`
   (instantiated concretely via `Cslib.Crypto.AES.aes256Encrypt`) with Davies–Meyer XOR feedforward
   `E_K(B_i) ⊕ B_i` to derive a 32-byte per-message encryption key `DK` and a 32-byte key
   commitment `KC`. Standard AES-256 `DNDK-GCM` achieves `CMT-1` from `KC` alone
   (`dndkKeyCommit_collision_of_cmt1`). To obtain full `CMT-4` context commitment, `dndkCipher` and
   its word-level counterpart `dndkWordCipher` bind the inner 12-byte-nonce AEAD with `KC` and a
   context-binding tag `H(KC, N₁, A, T)` (hashing the derived `KC`, never the raw root key `K`).
   * Exact counter-block injectivity (`dndkDeriveBlock_injective`), correctness
     (`correct_dndkCipher`, `correct_dndkWordCipher`), and tidiness (`tidy_dndkCipher`,
     `tidy_dndkWordCipher`).
   * Exact typed collision dichotomy (`dndkCipher_cmt4_dichotomy`): every `CMT-4` collision yields
     either a collision in `(K, N₀) ↦ KC` or a collision in `H(KC, N₁, A, T)`.
   * Genuine two-assumption word-level `CMT-4`/`CMT-3` reduction for `dndkWordCipher`
     requiring collision resistance of *both* the key-commitment derivation `deriveKC` and the
     context-binding hash `H`, with two explicit strict-PPT collision finders
     (`isPPTOn_dndkCMT4ToKCCollisionFinder`, `isPPTOn_dndkCMT4ToHashCollisionFinder`,
     `cmt4_dndkWordCipher_of_collisionResistantForOn`), plus a standalone `CMT-1` reduction
     (`cmt1_dndkWordCipher_of_collisionResistantForOn`) from collision resistance of `deriveKC`
     alone.
   * Missing-check defensive counterexample (`not_cmt1_dndkWordCipher_constDerive`): replacing
     `(deriveDK, deriveKC)` by constant functions breaks `CMT-1` (and `CMT-3`/`CMT-4`) with
     probability `1` even when `H = id` is injective.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.SplitTagAEAD`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CtxInput`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCtxInput`: split-tag AEAD interface and framed `CTX`
  hash input.
* `Cslib.Crypto.Protocols.AEAD.Committing.ctxCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ctxWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ctxCMT4ToCollisionFinder`: typed and word-level `CTX`
  committing ciphers and explicit collision-finding reduction.
* `Cslib.Crypto.Protocols.AEAD.Committing.DNDKDerivedKey`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkDeriveBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkDerive`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkAes256Derive`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkCMT4ToKCCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkCMT4ToHashCollisionFinder`: `DNDK-GCM` key/commitment
  derivation, typed and word-level ciphers, and explicit two-branch collision-finding reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.correct_ctxCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_ctxCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_ctxWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_ctxCMT4ToCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_cmt4_ctxWordCipher_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.AEAD.Committing.negligible_cmt4_ctxWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4_ctxWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt3_ctxWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt3_ctxOmitAD`: `CTX` correctness, certified
  `CMT-4`/`3` reductions, and missing-AD counterexample.
* `Cslib.Crypto.Protocols.AEAD.Committing.dndkDeriveBlock_injective`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_dndkCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_dndkCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkKeyCommit_collision_of_cmt1`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkCipher_cmt4_dichotomy`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_dndkWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_dndkWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_dndkCMT4ToKCCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_dndkCMT4ToHashCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4_dndkWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt1_dndkWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt1_dndkWordCipher_constDerive`:
  `DNDK-GCM` correctness, key-commitment, certified two-branch `CMT-4`/`3` and standalone `CMT-1`
  reductions, and constant-derivation counterexample.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.1 (Definition 8.2 and Fig. 8.3, collision resistance, printed pp. 290–291).
* [National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS PUB
  197, updated May 2023][NIST2023FIPS197], Section 5.1 (AES-256).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Split-tag AEAD interface and typed `CTX` construction -/

section TypedCTX

variable {K M D CBody Tag CTag N : Type}

/-- A deterministic nonce-based AEAD separated into body encryption/decryption and deterministic
tag computation (capturing AES-GCM, ChaCha20-Poly1305, AES-GCM-SIV, and Encrypt-then-MAC). -/
structure SplitTagAEAD (K M D CBody Tag N : Type) where
  /-- Encrypt plaintext `m` into the ciphertext body under key `k` and nonce `n`. -/
  encBody : K → N → M → CBody
  /-- Decrypt ciphertext body `c` back into plaintext under key `k` and nonce `n`. -/
  decBody : K → N → CBody → M
  /-- Deterministically compute the base authentication tag on `(k, n, d, c)`. -/
  computeTag : K → N → D → CBody → Tag
  /-- Body decryption recovers every honestly encrypted plaintext. -/
  decBody_encBody : ∀ k n m, decBody k n (encBody k n m) = m

/-- Structured input `(key, nonce, ad, tag)` fed into the Chan–Rogaway `CTX` commitment hash. -/
structure CtxInput (K N D Tag : Type) where
  /-- AEAD secret key. -/
  key : K
  /-- Nonce bound to the ciphertext. -/
  nonce : N
  /-- Associated data bound to the ciphertext. -/
  ad : D
  /-- Base AEAD authentication tag. -/
  tag : Tag
deriving DecidableEq

/-- Typed Chan–Rogaway `CTX` committing AEAD wrapper: replaces the base tag `t` with
`H ⟨k, n, d, t⟩` while keeping ciphertext body `c` unchanged. -/
@[expose]
def ctxCipher [DecidableEq CTag] (E : SplitTagAEAD K M D CBody Tag N)
    (H : CtxInput K N D Tag → CTag) : NonceCipher K M D (CBody × CTag) N where
  encrypt k m d n :=
    let c := E.encBody k n m
    (c, H ⟨k, n, d, E.computeTag k n d c⟩)
  decrypt k ct d n :=
    if H ⟨k, n, d, E.computeTag k n d ct.1⟩ = ct.2 then
      some (E.decBody k n ct.1)
    else
      none

/-- `ctxCipher` satisfies perfect decryption correctness. -/
theorem correct_ctxCipher [DecidableEq CTag] (E : SplitTagAEAD K M D CBody Tag N)
    (H : CtxInput K N D Tag → CTag) : (ctxCipher E H).Correct := by
  intro k m d n
  simp [ctxCipher, E.decBody_encBody]

/-- `ctxCipher` is tidy whenever `E.encBody` inverts `E.decBody` on ciphertext bodies. -/
theorem tidy_ctxCipher [DecidableEq CTag] (E : SplitTagAEAD K M D CBody Tag N)
    (hBodyTidy : ∀ k n c, E.encBody k n (E.decBody k n c) = c)
    (H : CtxInput K N D Tag → CTag) : (ctxCipher E H).Tidy := by
  intro k ct d n m h
  rcases ct with ⟨c, tstar⟩
  simp only [ctxCipher] at h ⊢
  split_ifs at h with ht
  · have hm : E.decBody k n c = m := Option.some.inj h
    have hc : E.encBody k n m = c := by rw [← hm, hBodyTidy]
    exact Prod.ext hc (by rw [hc, ht])

/-- Deterministic collision extraction from any `CMT-4` (or `CMT-3`) collision of `ctxCipher E H`:
the two `CtxInput` tuples are distinct and collide under `H`. -/
theorem ctx_hash_collision_of_isCMT4Collision [DecidableEq CTag]
    (E : SplitTagAEAD K M D CBody Tag N) (H : CtxInput K N D Tag → CTag)
    {validKey : K → Bool} {validNonce : N → Bool}
    {col : CMTCollision K D N (CBody × CTag)}
    (hcol : (ctxCipher E H).IsCMT4Collision validKey validNonce col) :
    let x₁ : CtxInput K N D Tag :=
      ⟨col.lhs.key, col.lhs.nonce, col.lhs.ad,
        E.computeTag col.lhs.key col.lhs.nonce col.lhs.ad col.ct.1⟩
    let x₂ : CtxInput K N D Tag :=
      ⟨col.rhs.key, col.rhs.nonce, col.rhs.ad,
        E.computeTag col.rhs.key col.rhs.nonce col.rhs.ad col.ct.1⟩
    x₁ ≠ x₂ ∧ H x₁ = H x₂ := by
  intro x₁ x₂
  have h3 := isCMT3Collision_of_isCMT4Collision hcol
  rcases h3 with ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [ctxCipher] at hd₁ hd₂
  split_ifs at hd₁ with h₁
  · split_ifs at hd₂ with h₂
    · refine ⟨?_, h₁.trans h₂.symm⟩
      intro heq
      apply hne
      have hk := congrArg CtxInput.key heq
      have hn := congrArg CtxInput.nonce heq
      have ha := congrArg CtxInput.ad heq
      exact Prod.ext hk (Prod.ext hn ha)
    · simp at hd₂
  · simp at hd₁

end TypedCTX

/-! ### 2. Word-level `CTX` family and certified `CMT-4` reduction -/

section WordCTX

/-- Canonical word encoding of `CtxInput (List Bool) (List Bool) (List Bool) (List Bool)`:
framed `key`, framed `nonce`, framed `ad`, then raw `tag`. -/
enc_structure encCtxInput :
    CtxInput (List Bool) (List Bool) (List Bool) (List Bool) where
  key : encBits,
  nonce : encBits,
  ad : encBits,
  tag : encBits

/-- Input bundle for polynomial-time evaluation of `E.computeTag` at security parameter `n`. -/
structure TagEvalInput where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Key word. -/
  key : List Bool
  /-- Nonce word. -/
  nonce : List Bool
  /-- Associated-data word. -/
  ad : List Bool
  /-- Ciphertext-body word. -/
  ctBody : List Bool

/-- Canonical word encoding of `TagEvalInput`: framed unary `secParam`, framed `key`, framed
`nonce`, framed `ad`, then raw `ctBody`. -/
enc_structure encTagEvalInput : TagEvalInput where
  secParam : encUnary,
  key : encBits,
  nonce : encBits,
  ad : encBits,
  ctBody : encBits

/-- Word-level Chan–Rogaway `CTX` committing AEAD cipher using framed ciphertexts
`delimit cBody ++ cTag` and a hash function `H : List Bool → List Bool` applied to
`encCtxInput ⟨k, n, d, E.computeTag k n d cBody⟩`. -/
@[expose]
def ctxWordCipher
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m d n :=
    let c := E.encBody k n m
    let tstar := H (encCtxInput ⟨k, n, d, E.computeTag k n d c⟩)
    delimit c ++ tstar
  decrypt k ct d n :=
    let c := undelimit ct
    let tstar := dropDelimited ct
    if delimit c ++ tstar == ct &&
        H (encCtxInput ⟨k, n, d, E.computeTag k n d c⟩) == tstar then
      some (E.decBody k n c)
    else
      none

/-- `ctxWordCipher` satisfies perfect decryption correctness. -/
theorem correct_ctxWordCipher
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) : (ctxWordCipher E H).Correct := by
  intro k m d n
  simp [ctxWordCipher, undelimit_delimit_append, dropDelimited_delimit_append, E.decBody_encBody]

/-- `ctxWordCipher` is tidy whenever `E.encBody` inverts `E.decBody`. -/
theorem tidy_ctxWordCipher
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hBodyTidy : ∀ k n c, E.encBody k n (E.decBody k n c) = c)
    (H : List Bool → List Bool) : (ctxWordCipher E H).Tidy := by
  intro k ct d n m h
  simp only [ctxWordCipher] at h ⊢
  split_ifs at h with hchk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hm : E.decBody k n (undelimit ct) = m := Option.some.inj h
    have hc : E.encBody k n m = undelimit ct := by rw [← hm, hBodyTidy]
    rw [hc, hchk.2, hchk.1]

/-- Deterministic collision-pair extractor from a `CMTCollision` against `ctxWordCipher`. -/
@[expose]
def ctxExtractPair
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool × List Bool :=
  let c := undelimit col.ct
  let t₁ := E.computeTag col.lhs.key col.lhs.nonce col.lhs.ad c
  let t₂ := E.computeTag col.rhs.key col.rhs.nonce col.rhs.ad c
  (encCtxInput ⟨col.lhs.key, col.lhs.nonce, col.lhs.ad, t₁⟩,
    encCtxInput ⟨col.rhs.key, col.rhs.nonce, col.rhs.ad, t₂⟩)

/-- Explicit uniform collision-finder reduction from `CMT-4` of `ctxWordCipher` to collision
resistance of `H`: runs `adversary n []` and applies `ctxExtractPair (E n)`. -/
@[expose]
def ctxCMT4ToCollisionFinder {Param : Type}
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adversary : CMTAdversary) : CollisionFinderFor Param :=
  fun n _ => ctxExtractPair (E n) <$> adversary n []

/-- Explicit uniform strict-PPT efficiency certificate for `ctxCMT4ToCollisionFinder`. -/
theorem isPPTOn_ctxCMT4ToCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    {adversary : CMTAdversary} (hA : IsPPT encCMTCollision adversary) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctxCMT4ToCollisionFinder (Param := Param) E adversary p.1 p.2) := by
  have hprepA : ComputableInPolyTime (fun p : ℕ × Param => (p.1, ([] : List Bool)))
      (encProd encUnary encParam) (encProd encUnary encBits) := by
    realize_ppt
  have hrunA : IsPPTOn (encProd encUnary encParam) encCMTCollision
      (fun p : ℕ × Param => adversary p.1 []) :=
    IsPPTOn.preprocess hA hprepA
  have hprep₁ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.lhs.key, q.2.lhs.nonce, q.2.lhs.ad, undelimit q.2.ct⟩ : TagEvalInput))
      (encProd (encProd encUnary encParam) encCMTCollision) encTagEvalInput := by
    realize_ppt
  have hprep₂ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.rhs.key, q.2.rhs.nonce, q.2.rhs.ad, undelimit q.2.ct⟩ : TagEvalInput))
      (encProd (encProd encUnary encParam) encCMTCollision) encTagEvalInput := by
    realize_ppt
  have ht₁ := hTag.comp hprep₁
  have ht₂ := hTag.comp hprep₂
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        ctxExtractPair (E q.1.1) q.2)
      (encProd (encProd encUnary encParam) encCMTCollision) (encProd encBits encBits) := by
    unfold ctxExtractPair
    realize_ppt
  exact hrunA.map_with hpost

/-- Pointwise soundness of `ctxExtractPair`: every `CMT-4` collision of `ctxWordCipher (E n) (H d)`
extracts a valid collision `(m₁, m₂)` of `H d`. -/
theorem isCollisionFor_ctxExtractPair {Param : Type}
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool)
    (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : List Bool → Bool) (n : ℕ) (d : Param)
    (hValid : ∀ k nv ad t, validKey k = true → validNonce nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, t⟩) = true)
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))
    (hcol : (ctxWordCipher E (H d)).IsCMT4Collision validKey validNonce col) :
    isCollisionFor H validHash n d (ctxExtractPair E col).1 (ctxExtractPair E col).2 = true := by
  have h3 := isCMT3Collision_of_isCMT4Collision hcol
  rcases h3 with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  simp only [ctxWordCipher] at hd₁ hd₂
  split_ifs at hd₁ with h₁
  · split_ifs at hd₂ with h₂
    · simp only [Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      rw [isCollisionFor_eq_true_iff]
      refine ⟨hValid _ _ _ _ hk₁ hn₁, hValid _ _ _ _ hk₂ hn₂, ?_, h₁.2.trans h₂.2.symm⟩
      intro heq
      have hctx := encCtxInput.injective heq
      apply hne
      exact Prod.ext (congrArg CtxInput.key hctx)
        (Prod.ext (congrArg CtxInput.nonce hctx) (congrArg CtxInput.ad hctx))
    · simp at hd₂
  · simp at hd₁

/-- Pointwise mass bound at `true` for `ctxWordCipher` at every fixed setup parameter `d`. -/
private theorem eval_cmt4_ctxWordCipher_true_le_collisionExperiment {Param : Type}
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool) (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ) (d : Param)
    (hValid : ∀ k nv ad t, validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, t⟩) = true)
    (adversary : CMTAdversary) :
    ProbComp.eval
        ((ctxWordCipher (E n) (H d)).cmt4Experiment (validKey n) (validNonce n) (adversary n []))
        true ≤
      ProbComp.eval
        (collisionExperiment H validHash (ctxCMT4ToCollisionFinder E adversary) n d) true := by
  simp only [cmt4Experiment, collisionExperiment, ctxCMT4ToCollisionFinder,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  change ((ProbComp.eval (adversary n [])).map _) true ≤
    ((ProbComp.eval (adversary n [])).map _) true
  refine Probability.PMF.map_true_mono _ fun col _ hcol => ?_
  rw [isCMT4CollisionBool_eq_true_iff] at hcol
  exact isCollisionFor_ctxExtractPair (E n) H validHash (validKey n) (validNonce n) n d
    hValid col hcol

/-- Tight `1:1` concrete `CMT-4` reduction bound for `ctxWordCipher` at every fixed setup parameter
`d`: the `CMT-4` winning probability against `ctxWordCipher (E n) (H d)` is at most the collision-
finding probability of `ctxCMT4ToCollisionFinder E adversary` against `H d`. -/
theorem succProbability_cmt4_ctxWordCipher_le_collisionExperiment {Param : Type}
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool) (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ) (d : Param)
    (hValid : ∀ k nv ad t, validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, t⟩) = true)
    (adversary : CMTAdversary) :
    Game.succProbability (ProbComp.eval
        ((ctxWordCipher (E n) (H d)).cmt4Experiment (validKey n) (validNonce n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval
        (collisionExperiment H validHash (ctxCMT4ToCollisionFinder E adversary) n d)) :=
  Game.succProbability_mono
    (eval_cmt4_ctxWordCipher_true_le_collisionExperiment E H validHash validKey validNonce n d
      hValid adversary)

/-- Setup-averaged concrete `CMT-4` bound for `ctxWordCipher` under `Game.withSetup`: for any
public hash setup distribution `setup n`, the setup-averaged `CMT-4` winning probability is at most
the `collisionGameFor` success probability of `ctxCMT4ToCollisionFinder E adversary`. -/
theorem succProbability_cmt4_ctxWordCipher_le_collisionGameFor {Param : Type}
    (setup : ℕ → PMF Param)
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool) (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ)
    (hValid : ∀ d ∈ (setup n).support, ∀ k nv ad t,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, t⟩) = true)
    (adversary : CMTAdversary) :
    Game.succProbability (Game.withSetup (setup n) fun d =>
        (ctxWordCipher (E n) (H d)).cmt4Experiment (validKey n) (validNonce n) (adversary n [])) ≤
      Game.succProbability
        (collisionGameFor setup H validHash (ctxCMT4ToCollisionFinder E adversary) n) := by
  refine Game.succProbability_mono ?_
  simp only [Game.withSetup, collisionGameFor, PMF.bind_apply]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : (setup n) d = 0
  · simp [hd]
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact eval_cmt4_ctxWordCipher_true_le_collisionExperiment E H validHash validKey validNonce
      n d (hValid d ((PMF.mem_support_iff _ _).mpr hd)) adversary

/-- **Asymptotic setup-averaged `CMT-4` security of `ctxWordCipher`** under standard
`CollisionResistantForOn` ([BonehShoup2023], Definition 8.2): whenever `H` is collision resistant
under `setup` and `E.computeTag` is polynomial-time computable, every uniform strict-PPT
committing adversary has negligible setup-averaged `CMT-4` winning probability. -/
theorem negligible_cmt4_ctxWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Param → List Bool → List Bool} {validHash : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H validHash)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValid : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv ad t,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, t⟩) = true)
    (adversary : CMTAdversary) (hA : IsPPT encCMTCollision adversary) :
    Negligible (fun n => Game.succProbability (Game.withSetup (setup n) fun d =>
      (ctxWordCipher (E n) (H d)).cmt4Experiment
        (validKey n) (validNonce n) (adversary n []))) := by
  have hneg := hCR.negligible (ctxCMT4ToCollisionFinder E adversary)
    (isPPTOn_ctxCMT4ToCollisionFinder hTag hA)
  negligible using fun n =>
    succProbability_cmt4_ctxWordCipher_le_collisionGameFor setup E H validHash validKey validNonce
      n (hValid n) adversary

/-- **Asymptotic `CMT-4` security of `ctxWordCipher`** for a fixed-parameter (`Param = Unit`)
collision-resistant hash family `CollisionResistantForOn`: directly establishes `NonceCipher.CMT4`.
-/
theorem cmt4_ctxWordCipher_of_collisionResistantForOn
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Unit → List Bool → List Bool} {validHash : ℕ → Unit → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR : CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValid : ∀ n k nv ad t, validKey n k = true → validNonce n nv = true →
      validHash n () (encCtxInput ⟨k, nv, ad, t⟩) = true) :
    CMT4 (fun n => ctxWordCipher (E n) (H ())) validKey validNonce := by
  apply CMT4.of_negligible
  intro A hA
  have hneg := negligible_cmt4_ctxWordCipher_of_collisionResistantForOn hCR hTag
    (fun n _ _ k nv ad t hk hn => hValid n k nv ad t hk hn) A hA
  have heq : ∀ n, Game.succProbability (Game.withSetup (PMF.pure ()) fun d =>
      (ctxWordCipher (E n) (H d)).cmt4Experiment (validKey n) (validNonce n) (A n [])) =
      Game.succProbability (ProbComp.eval
        ((ctxWordCipher (E n) (H ())).cmt4Experiment (validKey n) (validNonce n) (A n []))) := by
    intro n
    simp [Game.withSetup]
  exact hneg.congr heq

/-- Corollary: `ctxWordCipher` achieves `CMT3` under standard `CollisionResistantForOn`. -/
theorem cmt3_ctxWordCipher_of_collisionResistantForOn
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Unit → List Bool → List Bool} {validHash : ℕ → Unit → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR : CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValid : ∀ n k nv ad t, validKey n k = true → validNonce n nv = true →
      validHash n () (encCtxInput ⟨k, nv, ad, t⟩) = true) :
    CMT3 (fun n => ctxWordCipher (E n) (H ())) validKey validNonce :=
  CMT4.cmt3 (cmt4_ctxWordCipher_of_collisionResistantForOn hCR hTag hValid)

/-- **Missing-check counterexample for `CTX` (omitting associated data from `H`)**: if `CTX` hashes
only `(k, n, t)` while omitting `ad`, then even with an injective hash `H = id` and a base cipher
whose tag does not bind `ad`, `CMT-3` (and `CMT-4`) fails with probability `1`. -/
@[expose]
def ctxOmitADCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ n := delimit m ++ (delimit k ++ n)
  decrypt k ct _ n :=
    if delimit (undelimit ct) ++ (delimit k ++ n) == ct then some (undelimit ct) else none

private def ctxOmitADAdversary : CMTAdversary :=
  fun _ _ => pure ⟨delimit [] ++ (delimit [] ++ []), ⟨[], [], []⟩, ⟨[], [true], []⟩⟩

private theorem isPPT_ctxOmitADAdversary : IsPPT encCMTCollision ctxOmitADAdversary := by
  realize_ppt [ctxOmitADAdversary]

/-- Omitting associated data from the `CTX` hash refutes `CMT3` (and `CMT4`) even when the hash is
injective (`H = id`). -/
theorem not_cmt3_ctxOmitAD :
    ¬ CMT3 (fun _ => ctxOmitADCipher) (fun _ _ => true) (fun _ _ => true) := by
  intro h3
  have hneg := h3.negligible ctxOmitADAdversary isPPT_ctxOmitADAdversary
  have hone : ∀ n, Game.succProbability (ProbComp.eval
      (cmt3Experiment ctxOmitADCipher (fun _ => true) (fun _ => true)
        (ctxOmitADAdversary n []))) = 1 := by
    intro n
    have hcol : isCMT3CollisionBool ctxOmitADCipher (fun _ => true) (fun _ => true)
        ⟨delimit [] ++ (delimit [] ++ []), ⟨[], [], []⟩, ⟨[], [true], []⟩⟩ = true := by
      rw [isCMT3CollisionBool_eq_true_iff]
      refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩ <;> simp [ctxOmitADCipher]
    rw [cmt3Experiment, ctxOmitADAdversary, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      hcol]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hone)

end WordCTX

/-! ### 3. `DNDK-GCM` derived-nonce derived-key committing AEAD -/

section DNDKGCM

/-- Per-message derived key material for `DNDK-GCM`: a 32-byte derived encryption key `derivedKey`
and a 32-byte key-commitment block `keyCommitment`. -/
structure DNDKDerivedKey where
  /-- 32-byte derived encryption key `DK` passed to the inner AEAD. -/
  derivedKey : FixedBytes 32
  /-- 32-byte key-commitment value `KC` committing to `(K, N₀)`. -/
  keyCommitment : FixedBytes 32
deriving DecidableEq

/-- Domain-separated 16-byte KDF input block `B_i(n₀) = le32(i) ‖ n₀` (`i ∈ {0, 1, 2, 3}`) for
`DNDK-GCM` key and commitment derivation. -/
@[expose]
def dndkDeriveBlock (n₀ : FixedBytes 12) (i : Fin 4) : FixedBytes 16 :=
  Fin.append (natToFixedBytesLE 4 i.val) n₀

/-- All four `DNDK-GCM` KDF input blocks are pairwise distinct across both counter index `i` and
12-byte nonce prefix `n₀`. -/
theorem dndkDeriveBlock_injective :
    Function.Injective (fun p : FixedBytes 12 × Fin 4 => dndkDeriveBlock p.1 p.2) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  have hi : natToFixedBytesLE 4 i₁.val = natToFixedBytesLE 4 i₂.val :=
    funext fun j => by simpa [dndkDeriveBlock] using congrFun h (Fin.castAdd 12 j)
  have hn : n₁ = n₂ :=
    funext fun j => by simpa [dndkDeriveBlock] using congrFun h (Fin.natAdd 4 j)
  exact Prod.ext hn (Fin.ext (natToFixedBytesLE_injOn 4
    (lt_trans i₁.isLt (by decide)) (lt_trans i₂.isLt (by decide)) hi))

/-- Davies–Meyer XOR-feedforward block evaluation `E k blk ⊕ blk` used by `dndkDerive`. -/
@[expose]
def dndkFeedforward (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 32) (blk : FixedBytes 16) : FixedBytes 16 :=
  xorFixedBytes (E k blk) blk

/-- Derive the 32-byte encryption key `DK` (blocks `0, 1`) and 32-byte key-commitment value `KC`
(blocks `2, 3`) from a 32-byte root key `k` and 12-byte nonce prefix `n₀` using Davies–Meyer
feedforward `E k (B_i(n₀)) ⊕ B_i(n₀)`. -/
@[expose]
def dndkDerive (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 32) (n₀ : FixedBytes 12) : DNDKDerivedKey where
  derivedKey :=
    Fin.append
      (dndkFeedforward E k (dndkDeriveBlock n₀ 0))
      (dndkFeedforward E k (dndkDeriveBlock n₀ 1))
  keyCommitment :=
    Fin.append
      (dndkFeedforward E k (dndkDeriveBlock n₀ 2))
      (dndkFeedforward E k (dndkDeriveBlock n₀ 3))

/-- Concrete AES-256 `DNDK-GCM` key and commitment derivation using
`Cslib.Crypto.AES.aes256Encrypt`. -/
@[expose]
def dndkAes256Derive (k : FixedBytes 32) (n₀ : FixedBytes 12) : DNDKDerivedKey :=
  dndkDerive AES.aes256Encrypt k n₀

/-- Typed `DNDK-GCM` committing ciphertext bundling the 32-byte key commitment `kc`, the encrypted
body `body`, and the context-bound commitment tag `ctag`. -/
structure DNDKCiphertext (CBody CTag : Type) where
  /-- 32-byte derived key commitment `KC`. -/
  kc : FixedBytes 32
  /-- Encrypted payload body under derived key `DK`. -/
  body : CBody
  /-- Context-bound authentication tag `H(KC, N₁, A, T_base)`. -/
  ctag : CTag
deriving DecidableEq

/-- Typed `DNDK-GCM` committing AEAD wrapper over a 24-byte split nonce `(N₀, N₁) :
FixedBytes 12 × FixedBytes 12`, a 256-bit block cipher `E`, a base split-tag AEAD `inner`, and a
context-binding hash `H` on `(KC, N₁, A, T_base)`. -/
@[expose]
def dndkCipher {M D CBody Tag CTag : Type} [DecidableEq CTag]
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (inner : SplitTagAEAD (FixedBytes 32) M D CBody Tag (FixedBytes 12))
    (H : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag → CTag) :
    NonceCipher (FixedBytes 32) M D (DNDKCiphertext CBody CTag)
      (FixedBytes 12 × FixedBytes 12) where
  encrypt k m d n :=
    let dk := dndkDerive E k n.1
    let c := inner.encBody dk.derivedKey n.2 m
    let t := inner.computeTag dk.derivedKey n.2 d c
    ⟨dk.keyCommitment, c, H ⟨dk.keyCommitment, n.2, d, t⟩⟩
  decrypt k ct d n :=
    let dk := dndkDerive E k n.1
    let t := inner.computeTag dk.derivedKey n.2 d ct.body
    if dk.keyCommitment = ct.kc ∧ H ⟨dk.keyCommitment, n.2, d, t⟩ = ct.ctag then
      some (inner.decBody dk.derivedKey n.2 ct.body)
    else
      none

/-- `dndkCipher` satisfies perfect decryption correctness. -/
theorem correct_dndkCipher {M D CBody Tag CTag : Type} [DecidableEq CTag]
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (inner : SplitTagAEAD (FixedBytes 32) M D CBody Tag (FixedBytes 12))
    (H : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag → CTag) :
    (dndkCipher E inner H).Correct := by
  intro k m d ⟨n₀, n₁⟩
  simp [dndkCipher, inner.decBody_encBody]

/-- `dndkCipher` is tidy whenever `inner.encBody` inverts `inner.decBody`. -/
theorem tidy_dndkCipher {M D CBody Tag CTag : Type} [DecidableEq CTag]
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (inner : SplitTagAEAD (FixedBytes 32) M D CBody Tag (FixedBytes 12))
    (hBodyTidy : ∀ k n c, inner.encBody k n (inner.decBody k n c) = c)
    (H : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag → CTag) :
    (dndkCipher E inner H).Tidy := by
  intro k ct d ⟨n₀, n₁⟩ m h
  rcases ct with ⟨kc, c, tstar⟩
  simp only [dndkCipher] at h ⊢
  split_ifs at h with hchk
  · have hm : inner.decBody (dndkDerive E k n₀).derivedKey n₁ c = m := Option.some.inj h
    have hc : inner.encBody (dndkDerive E k n₀).derivedKey n₁ m = c := by rw [← hm, hBodyTidy]
    rcases hchk with ⟨hkc, ht⟩
    rw [hc, ht, hkc]

/-- **Direct `CMT-1` key-commitment reduction for `dndkCipher`**: every `CMT-1` collision against
`dndkCipher E inner H` directly yields a collision `(k₁, n₁.1) ≠ (k₂, n₂.1)` of the key-commitment
derivation `(k, n₀) ↦ (dndkDerive E k n₀).keyCommitment`. -/
theorem dndkKeyCommit_collision_of_cmt1 {M D CBody Tag CTag : Type} [DecidableEq CTag]
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (inner : SplitTagAEAD (FixedBytes 32) M D CBody Tag (FixedBytes 12))
    (H : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag → CTag)
    {validKey : FixedBytes 32 → Bool} {validNonce : FixedBytes 12 × FixedBytes 12 → Bool}
    {col : CMTCollision (FixedBytes 32) D (FixedBytes 12 × FixedBytes 12)
      (DNDKCiphertext CBody CTag)}
    (hcol : (dndkCipher E inner H).IsCMT1Collision validKey validNonce col) :
    (col.lhs.key, col.lhs.nonce.1) ≠ (col.rhs.key, col.rhs.nonce.1) ∧
      (dndkDerive E col.lhs.key col.lhs.nonce.1).keyCommitment =
        (dndkDerive E col.rhs.key col.rhs.nonce.1).keyCommitment := by
  rcases hcol with ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [dndkCipher] at hd₁ hd₂
  split_ifs at hd₁ with h₁
  · split_ifs at hd₂ with h₂
    · exact ⟨fun heq => hne (congrArg Prod.fst heq), h₁.1.trans h₂.1.symm⟩
    · simp at hd₂
  · simp at hd₁

/-- **Typed `CMT-4` collision dichotomy for `dndkCipher`**: every `CMT-4` collision against
`dndkCipher E inner H` produces either a collision `(k₁, n₁.1) ≠ (k₂, n₂.1)` of the key-commitment
derivation `(k, n₀) ↦ (dndkDerive E k n₀).keyCommitment`, or a collision of the context-binding
hash `H` on `(KC, N₁, A, T_base)`. -/
theorem dndkCipher_cmt4_dichotomy {M D CBody Tag CTag : Type} [DecidableEq CTag]
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (inner : SplitTagAEAD (FixedBytes 32) M D CBody Tag (FixedBytes 12))
    (H : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag → CTag)
    {validKey : FixedBytes 32 → Bool} {validNonce : FixedBytes 12 × FixedBytes 12 → Bool}
    {col : CMTCollision (FixedBytes 32) D (FixedBytes 12 × FixedBytes 12)
      (DNDKCiphertext CBody CTag)}
    (hcol : (dndkCipher E inner H).IsCMT4Collision validKey validNonce col) :
    let dk₁ := dndkDerive E col.lhs.key col.lhs.nonce.1
    let dk₂ := dndkDerive E col.rhs.key col.rhs.nonce.1
    let x₁ : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag :=
      ⟨dk₁.keyCommitment, col.lhs.nonce.2, col.lhs.ad,
        inner.computeTag dk₁.derivedKey col.lhs.nonce.2 col.lhs.ad col.ct.body⟩
    let x₂ : CtxInput (FixedBytes 32) (FixedBytes 12) D Tag :=
      ⟨dk₂.keyCommitment, col.rhs.nonce.2, col.rhs.ad,
        inner.computeTag dk₂.derivedKey col.rhs.nonce.2 col.rhs.ad col.ct.body⟩
    ((col.lhs.key, col.lhs.nonce.1) ≠ (col.rhs.key, col.rhs.nonce.1) ∧
        dk₁.keyCommitment = dk₂.keyCommitment) ∨
      (x₁ ≠ x₂ ∧ H x₁ = H x₂) := by
  intro dk₁ dk₂ x₁ x₂
  have h3 := isCMT3Collision_of_isCMT4Collision hcol
  rcases h3 with ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [dndkCipher] at hd₁ hd₂
  split_ifs at hd₁ with h₁
  · split_ifs at hd₂ with h₂
    · by_cases hkn : (col.lhs.key, col.lhs.nonce.1) = (col.rhs.key, col.rhs.nonce.1)
      · right
        refine ⟨fun hx => hne ?_, h₁.2.trans h₂.2.symm⟩
        have hk : col.lhs.key = col.rhs.key := congrArg Prod.fst hkn
        have hn₀ : col.lhs.nonce.1 = col.rhs.nonce.1 := congrArg Prod.snd hkn
        have hn₁ : col.lhs.nonce.2 = col.rhs.nonce.2 := congrArg CtxInput.nonce hx
        have ha : col.lhs.ad = col.rhs.ad := congrArg CtxInput.ad hx
        exact Prod.ext hk (Prod.ext (Prod.ext hn₀ hn₁) ha)
      · exact Or.inl ⟨hkn, h₁.1.trans h₂.1.symm⟩
    · simp at hd₂
  · simp at hd₁

/-- Word-level `DNDK-GCM` committing AEAD cipher over framed split nonces `delimit n₀ ++ n₁` and
framed ciphertexts `delimit kc ++ delimit c ++ ctag`.

Unlike `ctxWordCipher`, the context-binding hash `H` receives the derived key commitment
`kc = deriveKC k n₀` rather than the raw root key `k`, so `CMT-4` security genuinely requires
collision resistance of *both* `deriveKC` and `H` (witnessed by
`not_cmt1_dndkWordCipher_constDerive`). -/
@[expose]
def dndkWordCipher
    (deriveDK deriveKC : List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m d nv :=
    let n₀ := undelimit nv
    let n₁ := dropDelimited nv
    let dk := deriveDK k n₀
    let kc := deriveKC k n₀
    let c := inner.encBody dk n₁ m
    let t := inner.computeTag dk n₁ d c
    let ctag := H (encCtxInput ⟨kc, n₁, d, t⟩)
    delimit kc ++ delimit c ++ ctag
  decrypt k ct d nv :=
    let n₀ := undelimit nv
    let n₁ := dropDelimited nv
    let kcCt := undelimit ct
    let rest := dropDelimited ct
    let c := undelimit rest
    let ctag := dropDelimited rest
    let dk := deriveDK k n₀
    let kc := deriveKC k n₀
    let t := inner.computeTag dk n₁ d c
    if delimit n₀ ++ n₁ == nv &&
        delimit kcCt ++ delimit c ++ ctag == ct &&
        kc == kcCt &&
        H (encCtxInput ⟨kc, n₁, d, t⟩) == ctag then
      some (inner.decBody dk n₁ c)
    else
      none

/-- `dndkWordCipher` satisfies decryption correctness on every framed split nonce
`nv = delimit n₀ ++ n₁`. -/
theorem correct_dndkWordCipher
    (deriveDK deriveKC : List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) (k m d n₀ n₁ : List Bool) :
    (dndkWordCipher deriveDK deriveKC inner H).decrypt k
        ((dndkWordCipher deriveDK deriveKC inner H).encrypt k m d (delimit n₀ ++ n₁))
        d (delimit n₀ ++ n₁) = some m := by
  simp [dndkWordCipher, List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append,
    inner.decBody_encBody]

/-- `dndkWordCipher` is tidy whenever `inner.encBody` inverts `inner.decBody`. -/
theorem tidy_dndkWordCipher
    (deriveDK deriveKC : List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hBodyTidy : ∀ k n c, inner.encBody k n (inner.decBody k n c) = c)
    (H : List Bool → List Bool) : (dndkWordCipher deriveDK deriveKC inner H).Tidy := by
  intro k ct d nv m h
  simp only [dndkWordCipher] at h ⊢
  split_ifs at h with hchk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨_, hct⟩, hkc⟩, htag⟩
    have hm : inner.decBody (deriveDK k (undelimit nv)) (dropDelimited nv)
        (undelimit (dropDelimited ct)) = m := Option.some.inj h
    have hc : inner.encBody (deriveDK k (undelimit nv)) (dropDelimited nv) m =
        undelimit (dropDelimited ct) := by rw [← hm, hBodyTidy]
    rw [hc, htag, hkc, hct]

/-- Input bundle for polynomial-time evaluation of a word-level key/commitment derivation family
`derive n` on `(key, nonce₀)`. -/
structure KdfEvalInput where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Root key word. -/
  key : List Bool
  /-- Nonce prefix word `N₀`. -/
  nonce : List Bool

/-- Canonical word encoding of `KdfEvalInput`: framed unary `secParam`, framed `key`, then raw
`nonce`. -/
enc_structure encKdfEvalInput : KdfEvalInput where
  secParam : encUnary,
  key : encBits,
  nonce : encBits

/-- Deterministic extractor of the `(k, n₀)` pair from a `CMTCollision` against `dndkWordCipher`
for collision resistance of `deriveKC`. -/
@[expose]
def dndkExtractKCPair
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool × List Bool :=
  (encProd encBits encBits (col.lhs.key, undelimit col.lhs.nonce),
    encProd encBits encBits (col.rhs.key, undelimit col.rhs.nonce))

/-- Deterministic extractor of the `CtxInput ⟨kc, n₁, ad, t⟩` pair from a `CMTCollision` against
`dndkWordCipher` for collision resistance of `H`. -/
@[expose]
def dndkExtractHashPair
    (deriveDK deriveKC : List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool × List Bool :=
  let c := undelimit (dropDelimited col.ct)
  let n₀₁ := undelimit col.lhs.nonce
  let n₁₁ := dropDelimited col.lhs.nonce
  let n₀₂ := undelimit col.rhs.nonce
  let n₁₂ := dropDelimited col.rhs.nonce
  let kc₁ := deriveKC col.lhs.key n₀₁
  let kc₂ := deriveKC col.rhs.key n₀₂
  let t₁ := inner.computeTag (deriveDK col.lhs.key n₀₁) n₁₁ col.lhs.ad c
  let t₂ := inner.computeTag (deriveDK col.rhs.key n₀₂) n₁₂ col.rhs.ad c
  (encCtxInput ⟨kc₁, n₁₁, col.lhs.ad, t₁⟩, encCtxInput ⟨kc₂, n₁₂, col.rhs.ad, t₂⟩)

/-- Explicit uniform collision-finder reduction from `CMT-4` of `dndkWordCipher` to collision
resistance of the key-commitment derivation `(k, n₀) ↦ deriveKC k n₀`. -/
@[expose]
def dndkCMT4ToKCCollisionFinder {Param : Type} (adversary : CMTAdversary) :
    CollisionFinderFor Param :=
  fun n _ => dndkExtractKCPair <$> adversary n []

/-- Explicit uniform collision-finder reduction from `CMT-4` of `dndkWordCipher` to collision
resistance of the context-binding hash `H` on `(KC, N₁, A, T)`. -/
@[expose]
def dndkCMT4ToHashCollisionFinder {Param : Type}
    (deriveDK deriveKC : ℕ → List Bool → List Bool → List Bool)
    (inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adversary : CMTAdversary) : CollisionFinderFor Param :=
  fun n _ => dndkExtractHashPair (deriveDK n) (deriveKC n) (inner n) <$> adversary n []

/-- Explicit strict-PPT efficiency certificate for `dndkCMT4ToKCCollisionFinder`. -/
theorem isPPTOn_dndkCMT4ToKCCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {adversary : CMTAdversary} (hA : IsPPT encCMTCollision adversary) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => dndkCMT4ToKCCollisionFinder (Param := Param) adversary p.1 p.2) := by
  have hprepA : ComputableInPolyTime (fun p : ℕ × Param => (p.1, ([] : List Bool)))
      (encProd encUnary encParam) (encProd encUnary encBits) := by
    realize_ppt
  have hrunA : IsPPTOn (encProd encUnary encParam) encCMTCollision
      (fun p : ℕ × Param => adversary p.1 []) :=
    IsPPTOn.preprocess hA hprepA
  exact hrunA.map_with (by unfold dndkExtractKCPair; realize_ppt)

/-- Explicit strict-PPT efficiency certificate for `dndkCMT4ToHashCollisionFinder`. -/
theorem isPPTOn_dndkCMT4ToHashCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {deriveDK deriveKC : ℕ → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveDK x.secParam x.key x.nonce) encKdfEvalInput encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveKC x.secParam x.key x.nonce) encKdfEvalInput encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    {adversary : CMTAdversary} (hA : IsPPT encCMTCollision adversary) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => dndkCMT4ToHashCollisionFinder (Param := Param) deriveDK deriveKC inner
        adversary p.1 p.2) := by
  have hprepA : ComputableInPolyTime (fun p : ℕ × Param => (p.1, ([] : List Bool)))
      (encProd encUnary encParam) (encProd encUnary encBits) := by
    realize_ppt
  have hrunA : IsPPTOn (encProd encUnary encParam) encCMTCollision
      (fun p : ℕ × Param => adversary p.1 []) :=
    IsPPTOn.preprocess hA hprepA
  have hdk₁ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        deriveDK q.1.1 q.2.lhs.key (undelimit q.2.lhs.nonce))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hDK.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.lhs.key, undelimit q.2.lhs.nonce⟩ : KdfEvalInput))
      _ encKdfEvalInput by realize_ppt)
  have hdk₂ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        deriveDK q.1.1 q.2.rhs.key (undelimit q.2.rhs.nonce))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hDK.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.rhs.key, undelimit q.2.rhs.nonce⟩ : KdfEvalInput))
      _ encKdfEvalInput by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        deriveKC q.1.1 q.2.lhs.key (undelimit q.2.lhs.nonce))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hKC.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.lhs.key, undelimit q.2.lhs.nonce⟩ : KdfEvalInput))
      _ encKdfEvalInput by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        deriveKC q.1.1 q.2.rhs.key (undelimit q.2.rhs.nonce))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hKC.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, q.2.rhs.key, undelimit q.2.rhs.nonce⟩ : KdfEvalInput))
      _ encKdfEvalInput by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (inner q.1.1).computeTag (deriveDK q.1.1 q.2.lhs.key (undelimit q.2.lhs.nonce))
          (dropDelimited q.2.lhs.nonce) q.2.lhs.ad (undelimit (dropDelimited q.2.ct)))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hTag.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, deriveDK q.1.1 q.2.lhs.key (undelimit q.2.lhs.nonce),
          dropDelimited q.2.lhs.nonce, q.2.lhs.ad, undelimit (dropDelimited q.2.ct)⟩ :
          TagEvalInput)) _ encTagEvalInput by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (inner q.1.1).computeTag (deriveDK q.1.1 q.2.rhs.key (undelimit q.2.rhs.nonce))
          (dropDelimited q.2.rhs.nonce) q.2.rhs.ad (undelimit (dropDelimited q.2.ct)))
      (encProd (encProd encUnary encParam) encCMTCollision) encBits :=
    hTag.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, deriveDK q.1.1 q.2.rhs.key (undelimit q.2.rhs.nonce),
          dropDelimited q.2.rhs.nonce, q.2.rhs.ad, undelimit (dropDelimited q.2.ct)⟩ :
          TagEvalInput)) _ encTagEvalInput by realize_ppt)
  exact hrunA.map_with (by unfold dndkExtractHashPair; realize_ppt)

/-- Pointwise soundness dichotomy for `dndkWordCipher`: every `CMT-4` collision yields either a
collision of the framed key-commitment map `w ↦ deriveKC (undelimit w) (dropDelimited w)` or a
collision of the context-binding hash `H` on `encCtxInput ⟨kc, n₁, ad, t⟩`. -/
theorem isCollisionFor_dndkExtract_or {ParamKC ParamH : Type}
    (deriveDK deriveKC : List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : ParamH → List Bool → List Bool)
    (validKC : ℕ → ParamKC → List Bool → Bool) (validHash : ℕ → ParamH → List Bool → Bool)
    (validKey validNonce : List Bool → Bool) (n : ℕ) (dKC : ParamKC) (dH : ParamH)
    (hValidKC : ∀ k nv, validKey k = true → validNonce nv = true →
      validKC n dKC (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ kc n₁ ad t, validHash n dH (encCtxInput ⟨kc, n₁, ad, t⟩) = true)
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))
    (hcol : (dndkWordCipher deriveDK deriveKC inner (H dH)).IsCMT4Collision
      validKey validNonce col) :
    isCollisionFor (fun _ w => deriveKC (undelimit w) (dropDelimited w)) validKC n dKC
        (dndkExtractKCPair col).1 (dndkExtractKCPair col).2 = true ∨
      isCollisionFor H validHash n dH
        (dndkExtractHashPair deriveDK deriveKC inner col).1
        (dndkExtractHashPair deriveDK deriveKC inner col).2 = true := by
  have h3 := isCMT3Collision_of_isCMT4Collision hcol
  rcases h3 with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  simp only [dndkWordCipher] at hd₁ hd₂
  split_ifs at hd₁ with h₁
  · split_ifs at hd₂ with h₂
    · simp only [Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      by_cases hkn : (col.lhs.key, undelimit col.lhs.nonce) = (col.rhs.key, undelimit col.rhs.nonce)
      · right
        rw [isCollisionFor_eq_true_iff]
        refine ⟨hValidH _ _ _ _, hValidH _ _ _ _, fun heq => hne ?_, h₁.2.trans h₂.2.symm⟩
        have hctx := encCtxInput.injective heq
        have hk : col.lhs.key = col.rhs.key := congrArg Prod.fst hkn
        have hn₀ : undelimit col.lhs.nonce = undelimit col.rhs.nonce := congrArg Prod.snd hkn
        have hn₁' : dropDelimited col.lhs.nonce = dropDelimited col.rhs.nonce :=
          congrArg CtxInput.nonce hctx
        have hnv : col.lhs.nonce = col.rhs.nonce := by
          rw [← h₁.1.1.1, ← h₂.1.1.1, hn₀, hn₁']
        exact Prod.ext hk (Prod.ext hnv (congrArg CtxInput.ad hctx))
      · left
        rw [isCollisionFor_eq_true_iff]
        refine ⟨hValidKC _ _ hk₁ hn₁, hValidKC _ _ hk₂ hn₂,
          fun heq => hkn ((encProd encBits encBits).injective heq), ?_⟩
        simpa [dndkExtractKCPair, encProd_apply, encBits_apply,
          undelimit_delimit_append, dropDelimited_delimit_append] using h₁.1.2.trans h₂.1.2.symm
    · simp at hd₂
  · simp at hd₁

/-- Concrete two-branch `CMT-4` upper bound for `dndkWordCipher`: the `CMT-4` winning probability
is at most the sum of the collision-finding probability against the key-commitment derivation
`deriveKC` and the collision-finding probability against the context-binding hash `H`. -/
theorem succProbability_cmt4_dndkWordCipher_le_add {ParamKC ParamH : Type}
    (deriveDK deriveKC : ℕ → List Bool → List Bool → List Bool)
    (inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : ParamH → List Bool → List Bool)
    (validKC : ℕ → ParamKC → List Bool → Bool) (validHash : ℕ → ParamH → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ) (dKC : ParamKC) (dH : ParamH)
    (hValidKC : ∀ k nv, validKey n k = true → validNonce n nv = true →
      validKC n dKC (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ kc n₁ ad t, validHash n dH (encCtxInput ⟨kc, n₁, ad, t⟩) = true)
    (adversary : CMTAdversary) :
    Game.succProbability (ProbComp.eval
        ((dndkWordCipher (deriveDK n) (deriveKC n) (inner n) (H dH)).cmt4Experiment
          (validKey n) (validNonce n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval
        (collisionExperiment (fun (_ : ParamKC) w => deriveKC n (undelimit w) (dropDelimited w))
          validKC (dndkCMT4ToKCCollisionFinder adversary) n dKC)) +
      Game.succProbability (ProbComp.eval
        (collisionExperiment H validHash
          (dndkCMT4ToHashCollisionFinder deriveDK deriveKC inner adversary) n dH)) := by
  have henn : ProbComp.eval
        ((dndkWordCipher (deriveDK n) (deriveKC n) (inner n) (H dH)).cmt4Experiment
          (validKey n) (validNonce n) (adversary n [])) true ≤
      ProbComp.eval
        (collisionExperiment (fun (_ : ParamKC) w => deriveKC n (undelimit w) (dropDelimited w))
          validKC (dndkCMT4ToKCCollisionFinder adversary) n dKC) true +
      ProbComp.eval
        (collisionExperiment H validHash
          (dndkCMT4ToHashCollisionFinder deriveDK deriveKC inner adversary) n dH) true := by
    simp only [cmt4Experiment, collisionExperiment, dndkCMT4ToKCCollisionFinder,
      dndkCMT4ToHashCollisionFinder, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    simp only [PMF.map_apply, PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine Summable.tsum_le_tsum (fun col => ?_) CompleteLattice.summable CompleteLattice.summable
    by_cases hcol :
        (dndkWordCipher (deriveDK n) (deriveKC n) (inner n) (H dH)).isCMT4CollisionBool
          (validKey n) (validNonce n) col = true
    · rcases isCollisionFor_dndkExtract_or (deriveDK n) (deriveKC n) (inner n) H validKC
        validHash (validKey n) (validNonce n) n dKC dH hValidKC hValidH col
        ((isCMT4CollisionBool_eq_true_iff _ _ _ _).mp hcol) with hkc | hh
      · simp [hcol, hkc]
      · simp [hcol, hh]
    · simp [hcol]
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Genuine asymptotic `CMT-4` (and hence `CMT-3` and `CMT-1`) security of `dndkWordCipher`**:
reduces `CMT-4` security to collision resistance of *both* the key-commitment derivation
`(k, n₀) ↦ deriveKC k n₀` and the context-binding hash `H` on `(KC, N₁, A, T)`. -/
theorem cmt4_dndkWordCipher_of_collisionResistantForOn
    {deriveDK : ℕ → List Bool → List Bool → List Bool}
    {deriveKC : List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Unit → List Bool → List Bool}
    {validKC validHash : ℕ → Unit → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encUnit (fun _ => PMF.pure ())
      (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC)
    (hCR_H : CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveDK x.secParam x.key x.nonce) encKdfEvalInput encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveKC x.key x.nonce) encKdfEvalInput encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValidKC : ∀ n k nv, validKey n k = true → validNonce n nv = true →
      validKC n () (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ n kc n₁ ad t, validHash n () (encCtxInput ⟨kc, n₁, ad, t⟩) = true) :
    CMT4 (fun n => dndkWordCipher (deriveDK n) deriveKC (inner n) (H ())) validKey validNonce := by
  apply CMT4.of_negligible
  intro A hA
  have hnegKC := hCR_KC.negligible (dndkCMT4ToKCCollisionFinder A)
    (isPPTOn_dndkCMT4ToKCCollisionFinder hA)
  have hnegH := hCR_H.negligible
    (dndkCMT4ToHashCollisionFinder deriveDK (fun _ => deriveKC) inner A)
    (isPPTOn_dndkCMT4ToHashCollisionFinder hDK hKC hTag hA)
  have hle : ∀ n, Game.succProbability (ProbComp.eval
      ((dndkWordCipher (deriveDK n) deriveKC (inner n) (H ())).cmt4Experiment
        (validKey n) (validNonce n) (A n []))) ≤
      Game.succProbability (collisionGameFor (fun _ => PMF.pure ())
        (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC
        (dndkCMT4ToKCCollisionFinder A) n) +
      Game.succProbability (collisionGameFor (fun _ => PMF.pure ()) H validHash
        (dndkCMT4ToHashCollisionFinder deriveDK (fun _ => deriveKC) inner A) n) := fun n => by
    have h := succProbability_cmt4_dndkWordCipher_le_add deriveDK (fun _ => deriveKC) inner H
      validKC validHash validKey validNonce n () () (hValidKC n) (hValidH n) A
    simpa [collisionGameFor, Game.withSetup] using h
  negligible using hle

/-- Corollary: `dndkWordCipher` achieves `CMT3` under collision resistance of `deriveKC` and `H`. -/
theorem cmt3_dndkWordCipher_of_collisionResistantForOn
    {deriveDK : ℕ → List Bool → List Bool → List Bool}
    {deriveKC : List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Unit → List Bool → List Bool}
    {validKC validHash : ℕ → Unit → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encUnit (fun _ => PMF.pure ())
      (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC)
    (hCR_H : CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveDK x.secParam x.key x.nonce) encKdfEvalInput encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput => deriveKC x.key x.nonce) encKdfEvalInput encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValidKC : ∀ n k nv, validKey n k = true → validNonce n nv = true →
      validKC n () (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ n kc n₁ ad t, validHash n () (encCtxInput ⟨kc, n₁, ad, t⟩) = true) :
    CMT3 (fun n => dndkWordCipher (deriveDK n) deriveKC (inner n) (H ())) validKey validNonce :=
  CMT4.cmt3 (cmt4_dndkWordCipher_of_collisionResistantForOn hCR_KC hCR_H hDK hKC hTag
    hValidKC hValidH)

/-- **Standalone `CMT-1` security of `dndkWordCipher` from key-commitment collision resistance
alone**: reduces `CMT-1` directly to collision resistance of `(k, n₀) ↦ deriveKC k n₀` for
*arbitrary* `deriveDK`, `inner`, and `H` (requiring neither collision resistance nor poly-time
computability of `deriveDK`, `inner`, or `H`). -/
theorem cmt1_dndkWordCipher_of_collisionResistantForOn
    {deriveDK : ℕ → List Bool → List Bool → List Bool}
    {deriveKC : List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : ℕ → List Bool → List Bool}
    {validKC : ℕ → Unit → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encUnit (fun _ => PMF.pure ())
      (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC)
    (hValidKC : ∀ n k nv, validKey n k = true → validNonce n nv = true →
      validKC n () (encProd encBits encBits (k, undelimit nv)) = true) :
    CMT1 (fun n => dndkWordCipher (deriveDK n) deriveKC (inner n) (H n)) validKey validNonce := by
  apply CMT1.of_negligible
  intro A hA
  have hnegKC := hCR_KC.negligible (dndkCMT4ToKCCollisionFinder A)
    (isPPTOn_dndkCMT4ToKCCollisionFinder hA)
  have hle : ∀ n, Game.succProbability (ProbComp.eval
      ((dndkWordCipher (deriveDK n) deriveKC (inner n) (H n)).cmt1Experiment
        (validKey n) (validNonce n) (A n []))) ≤
      Game.succProbability (collisionGameFor (fun _ => PMF.pure ())
        (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC
        (dndkCMT4ToKCCollisionFinder A) n) := fun n => by
    simp only [collisionGameFor, Game.withSetup, PMF.pure_bind]
    refine Game.succProbability_mono ?_
    simp only [cmt1Experiment, collisionExperiment, dndkCMT4ToKCCollisionFinder,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
    change ((ProbComp.eval (A n [])).map _) true ≤ ((ProbComp.eval (A n [])).map _) true
    refine Probability.PMF.map_true_mono _ fun col _ hcol => ?_
    rw [isCMT1CollisionBool_eq_true_iff] at hcol
    rcases hcol with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
    simp only [dndkWordCipher] at hd₁ hd₂
    split_ifs at hd₁ with h₁
    · split_ifs at hd₂ with h₂
      · simp only [Bool.and_eq_true, beq_iff_eq] at h₁ h₂
        rw [isCollisionFor_eq_true_iff]
        refine ⟨hValidKC n _ _ hk₁ hn₁, hValidKC n _ _ hk₂ hn₂,
          fun heq => hne (congrArg Prod.fst ((encProd encBits encBits).injective heq)), ?_⟩
        simpa [dndkExtractKCPair, encProd_apply, encBits_apply,
          undelimit_delimit_append, dropDelimited_delimit_append] using h₁.1.2.trans h₂.1.2.symm
      · simp at hd₂
    · simp at hd₁
  negligible using hle

private def dndkConstDeriveAdversary
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) : CMTAdversary :=
  let c := inner.encBody [] [] []
  let ct := delimit [] ++ delimit c ++ H (encCtxInput ⟨[], [], [], inner.computeTag [] [] [] c⟩)
  fun _ _ => pure ⟨ct, ⟨[], [], delimit [] ++ []⟩, ⟨[true], [], delimit [] ++ []⟩⟩

private theorem isPPT_dndkConstDeriveAdversary
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) : IsPPT encCMTCollision (dndkConstDeriveAdversary inner H) := by
  realize_ppt [dndkConstDeriveAdversary]

/-- **Missing-check defensive counterexample for `dndkWordCipher`**: if the key-and-commitment
derivation `(deriveDK, deriveKC)` is constant (`fun _ _ => []`), then `dndkWordCipher` fails
`CMT-1` (and hence `CMT-3` and `CMT-4`) with probability `1` for *every* base cipher `inner` and
*every* hash `H` (including injective `H = id`), confirming that `dndkWordCipher` genuinely relies
on collision resistance of `deriveKC`. -/
theorem not_cmt1_dndkWordCipher_constDerive
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : List Bool → List Bool) :
    ¬ CMT1 (fun _ => dndkWordCipher (fun _ _ => []) (fun _ _ => []) inner H)
        (fun _ _ => true) (fun _ _ => true) := by
  intro h1
  have hneg := h1.negligible (dndkConstDeriveAdversary inner H)
    (isPPT_dndkConstDeriveAdversary inner H)
  have hone : ∀ n, Game.succProbability (ProbComp.eval
      ((dndkWordCipher (fun _ _ => []) (fun _ _ => []) inner H).cmt1Experiment
        (fun _ => true) (fun _ => true) (dndkConstDeriveAdversary inner H n []))) = 1 := by
    intro n
    have hcol : (dndkWordCipher (fun _ _ => []) (fun _ _ => []) inner H).isCMT1CollisionBool
        (fun _ => true) (fun _ => true)
        ⟨delimit [] ++ delimit (inner.encBody [] [] []) ++
            H (encCtxInput ⟨[], [], [], inner.computeTag [] [] [] (inner.encBody [] [] [])⟩),
          ⟨[], [], delimit [] ++ []⟩, ⟨[true], [], delimit [] ++ []⟩⟩ = true := by
      rw [isCMT1CollisionBool_eq_true_iff]
      refine ⟨rfl, rfl, rfl, rfl, by simp, ?_, ?_⟩ <;>
        simp [dndkWordCipher, List.append_assoc, undelimit_delimit_append,
          dropDelimited_delimit_append]
    rw [cmt1Experiment, dndkConstDeriveAdversary, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map, hcol]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hone)

end DNDKGCM

end Cslib.Crypto.Protocols.AEAD.Committing
