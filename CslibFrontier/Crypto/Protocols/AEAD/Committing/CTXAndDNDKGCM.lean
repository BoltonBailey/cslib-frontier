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
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool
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
     winning-probability bound (`succProbability_cmt4_ctxWordCipher_le_collisionGameFor`) where the
     adversary explicitly receives the sampled public setup parameter `d ← setup n`.
   * Setup-parameterized asymptotic `CMT-4` / `CMT-3` security under standard
     `CollisionResistantForOn` and keyed `HashFamily`
     (`cmt4For_ctxWordCipher_of_collisionResistantForOn`,
     `cmt3For_ctxWordCipher_of_collisionResistantForOn`,
     `cmt4For_ctxWordCipher_of_hashFamily`).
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
   * Setup-parameterized two-assumption word-level `CMT-4`/`CMT-3` reduction for `dndkWordCipher`
     requiring collision resistance of *both* the key-commitment derivation `deriveKC` and the
     context-binding hash `H` (with `hValidH` guarded by valid `(k, nv)` and derived `(kc, n₁, t)`),
     with two explicit strict-PPT collision finders
     (`isPPTOn_dndkCMT4ToKCCollisionFinder`, `isPPTOn_dndkCMT4ToHashCollisionFinder`,
     `cmt4For_dndkWordCipher_of_collisionResistantForOn`,
     `cmt3For_dndkWordCipher_of_collisionResistantForOn`), independent-setup and keyed `HashFamily`
     corollaries (`cmt4For_dndkWordCipher_of_indepSetups`,
     `cmt4For_dndkWordCipher_of_hashFamily`), plus a
     standalone setup-parameterized `CMT-1` reduction
     (`cmt1For_dndkWordCipher_of_collisionResistantForOn`,
     `cmt1For_dndkWordCipher_of_hashFamily`) from collision resistance of `deriveKC` alone.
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
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_ctxWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt3For_ctxWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_ctxWordCipher_of_hashFamily`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt3_ctxOmitAD`: `CTX` correctness, certified
  setup-parameterized `CMT-4`/`3` reductions, and missing-AD counterexample.
* `Cslib.Crypto.Protocols.AEAD.Committing.dndkDeriveBlock_injective`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_dndkCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_dndkCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkKeyCommit_collision_of_cmt1`,
  `Cslib.Crypto.Protocols.AEAD.Committing.dndkCipher_cmt4_dichotomy`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_dndkWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_dndkWordCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_dndkCMT4ToKCCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_dndkCMT4ToHashCollisionFinder`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_cmt4GameFor_dndkWordCipher_le_add`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_dndkWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt3For_dndkWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_dndkWordCipher_of_indepSetups`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_dndkWordCipher_of_hashFamily`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt1For_dndkWordCipher_of_collisionResistantForOn`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt1For_dndkWordCipher_of_hashFamily`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt1_dndkWordCipher_constDerive`:
  `DNDK-GCM` correctness, key-commitment, certified setup-parameterized two-branch `CMT-4`/`3`
  and standalone `CMT-1` reductions, and constant-derivation counterexample.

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
  intro k ⟨c, tstar⟩ d n m h
  simp only [ctxCipher] at h ⊢
  split_ifs at h with ht
  have hc : E.encBody k n m = c := by rw [← Option.some.inj h, hBodyTidy]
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
  rcases isCMT3Collision_of_isCMT4Collision hcol with ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [ctxCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, Decidable.not_not] at hd₁ hd₂
  refine ⟨fun heq => hne ?_, hd₁.trans hd₂.symm⟩
  rcases CtxInput.mk.inj heq with ⟨hk, hn, ha, _⟩
  exact Prod.ext hk (Prod.ext hn ha)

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
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hc : E.encBody k n m = undelimit ct := by rw [← Option.some.inj h, hBodyTidy]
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

/-- Explicit uniform collision-finder reduction from setup-parameterized `CMT-4` of
`ctxWordCipher` to collision resistance of `H`: passes the public system parameter `d` directly to
`adversary n d` and applies `ctxExtractPair (E n)`. -/
@[expose]
def ctxCMT4ToCollisionFinder {Param : Type}
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adversary : CMTAdversaryFor Param) : CollisionFinderFor Param :=
  fun n d => ctxExtractPair (E n) <$> adversary n d

/-- Explicit uniform strict-PPT efficiency certificate for `ctxCMT4ToCollisionFinder`. -/
theorem isPPTOn_ctxCMT4ToCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    {adversary : CMTAdversaryFor Param}
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctxCMT4ToCollisionFinder (Param := Param) E adversary p.1 p.2) := by
  have hside (proj : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) →
        CMTClaim (List Bool) (List Bool) (List Bool))
      (hproj : ComputableInPolyTime
        (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
          proj q.2)
        (encProd (encProd encUnary encParam) encCMTCollision) encCMTClaim) :
      ComputableInPolyTime
        (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
          encCtxInput ⟨(proj q.2).key, (proj q.2).nonce, (proj q.2).ad,
            (E q.1.1).computeTag (proj q.2).key (proj q.2).nonce (proj q.2).ad (undelimit q.2.ct)⟩)
        (encProd (encProd encUnary encParam) encCMTCollision) encBits := by
    have htag' := hTag.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, (proj q.2).key, (proj q.2).nonce, (proj q.2).ad, undelimit q.2.ct⟩ : TagEvalInput))
      (encProd (encProd encUnary encParam) encCMTCollision) encTagEvalInput by realize_ppt)
    realize_ppt
  exact hA.map_with
    ((hside CMTCollision.lhs (by realize_ppt)).prod (hside CMTCollision.rhs (by realize_ppt)))

/-- Pointwise soundness of `ctxExtractPair`: every `CMT-4` collision of `ctxWordCipher (E n) (H d)`
extracts a valid collision `(m₁, m₂)` of `H d`. -/
theorem isCollisionFor_ctxExtractPair {Param : Type}
    (E : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool)
    (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : List Bool → Bool) (n : ℕ) (d : Param)
    (hValid : ∀ k nv ad c, validKey k = true → validNonce nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, E.computeTag k nv ad c⟩) = true)
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))
    (hcol : (ctxWordCipher E (H d)).IsCMT4Collision validKey validNonce col) :
    isCollisionFor H validHash n d (ctxExtractPair E col).1 (ctxExtractPair E col).2 = true := by
  rcases isCMT3Collision_of_isCMT4Collision hcol with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  simp only [ctxWordCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, not_not, Bool.and_eq_true, beq_iff_eq] at hd₁ hd₂
  rw [isCollisionFor_eq_true_iff]
  refine ⟨hValid _ _ _ _ hk₁ hn₁, hValid _ _ _ _ hk₂ hn₂, fun heq => hne ?_, hd₁.2.trans hd₂.2.symm⟩
  rcases CtxInput.mk.inj (encCtxInput.injective heq) with ⟨hk, hn, ha, _⟩
  exact Prod.ext hk (Prod.ext hn ha)

/-- Tight `1:1` concrete `CMT-4` reduction bound for `ctxWordCipher` at every fixed setup parameter
`d`: the `CMT-4` winning probability against `ctxWordCipher (E n) (H d)` with public parameter `d`
passed to `adversary n d` is at most the collision-finding probability of
`ctxCMT4ToCollisionFinder E adversary` against `H d`. -/
theorem succProbability_cmt4_ctxWordCipher_le_collisionExperiment {Param : Type}
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool) (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ) (d : Param)
    (hValid : ∀ k nv ad c, validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, (E n).computeTag k nv ad c⟩) = true)
    (adversary : CMTAdversaryFor Param) :
    Game.succProbability (ProbComp.eval
        ((ctxWordCipher (E n) (H d)).cmt4Experiment (validKey n) (validNonce n) (adversary n d))) ≤
      Game.succProbability (ProbComp.eval
        (collisionExperiment H validHash (ctxCMT4ToCollisionFinder E adversary) n d)) := by
  refine Game.succProbability_mono ?_
  simp only [cmt4Experiment, collisionExperiment, ctxCMT4ToCollisionFinder,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  exact Probability.PMF.map_true_mono (ProbComp.eval (adversary n d)) fun col _ hcol =>
    isCollisionFor_ctxExtractPair (E n) H validHash (validKey n) (validNonce n) n d hValid col
      ((isCMT4CollisionBool_eq_true_iff ..).mp hcol)

/-- Setup-averaged concrete `CMT-4` bound for `ctxWordCipher` under `cmt4GameFor`: for any public
hash setup distribution `setup n` passed directly to `adversary n d`, the `CMT-4` winning
probability is at most the `collisionGameFor` success probability of
`ctxCMT4ToCollisionFinder E adversary`. -/
theorem succProbability_cmt4_ctxWordCipher_le_collisionGameFor {Param : Type}
    (setup : ℕ → PMF Param)
    (E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool) (validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ)
    (hValid : ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, (E n).computeTag k nv ad c⟩) = true)
    (adversary : CMTAdversaryFor Param) :
    Game.succProbability (cmt4GameFor setup (fun m d => ctxWordCipher (E m) (H d))
        validKey validNonce adversary n) ≤
      Game.succProbability
        (collisionGameFor setup H validHash (ctxCMT4ToCollisionFinder E adversary) n) :=
  Game.succProbability_bind_mono_on_support (setup n) fun d hd =>
    succProbability_cmt4_ctxWordCipher_le_collisionExperiment E H validHash validKey validNonce
      n d (hValid d hd) adversary

/-- **Setup-parameterized asymptotic `CMT-4` security of `ctxWordCipher`** under standard
`CollisionResistantForOn` ([BonehShoup2023], Definition 8.2): whenever `H` is collision resistant
under `setup` and `E.computeTag` is polynomial-time computable, `ctxWordCipher` achieves `CMT4For`
against uniform strict-PPT adversaries receiving the public parameter `d ← setup n`. -/
theorem cmt4For_ctxWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Param → List Bool → List Bool} {validHash : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H validHash)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValid : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, (E n).computeTag k nv ad c⟩) = true) :
    CMT4For encParam setup (fun n d => ctxWordCipher (E n) (H d)) validKey validNonce := by
  apply CMT4For.of_negligible
  intro A hA
  have hneg := hCR.negligible (ctxCMT4ToCollisionFinder E A)
    (isPPTOn_ctxCMT4ToCollisionFinder hTag hA)
  negligible using fun n =>
    succProbability_cmt4_ctxWordCipher_le_collisionGameFor setup E H validHash validKey validNonce
      n (hValid n) A

/-- Corollary: `ctxWordCipher` achieves setup-parameterized `CMT3For` under standard
`CollisionResistantForOn`. -/
theorem cmt3For_ctxWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Param → List Bool → List Bool} {validHash : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H validHash)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValid : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨k, nv, ad, (E n).computeTag k nv ad c⟩) = true) :
    CMT3For encParam setup (fun n d => ctxWordCipher (E n) (H d)) validKey validNonce :=
  CMT4For.cmt3For (cmt4For_ctxWordCipher_of_collisionResistantForOn hCR hTag hValid)

/-- Keyed word-level `CMT-4` security of `ctxWordCipher` under a standard compressing `HashFamily`.
-/
theorem cmt4For_ctxWordCipher_of_hashFamily
    {E : ℕ → SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : List Bool → List Bool → List Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hH : HashFamily H)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (E x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits) :
    CMT4For encBits (fun n => ProbComp.eval (BitString.sampleList n))
      (fun n d => ctxWordCipher (E n) (H d)) validKey validNonce :=
  cmt4For_ctxWordCipher_of_collisionResistantForOn hH.collisionResistant hTag
    (fun _ _ _ _ _ _ _ _ _ => rfl)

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
    ¬ CMT3 (fun _ => ctxOmitADCipher) (fun _ _ => true) (fun _ _ => true) := fun h3 =>
  not_negligible_const one_ne_zero <|
    (h3.negligible ctxOmitADAdversary isPPT_ctxOmitADAdversary).congr fun _ => by
      simp [cmt3Experiment, ctxOmitADAdversary, isCMT3CollisionBool, ctxOmitADCipher,
        ProbComp.eval_pure, Game.succProbability]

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
  intro k ⟨kc, c, tstar⟩ d ⟨n₀, n₁⟩ m h
  simp only [dndkCipher] at h ⊢
  split_ifs at h with hchk
  have hc : inner.encBody (dndkDerive E k n₀).derivedKey n₁ m = c := by
    rw [← Option.some.inj h, hBodyTidy]
  rw [hc, hchk.2, hchk.1]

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
  simp only [dndkCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, not_not] at hd₁ hd₂
  exact ⟨fun heq => hne (congrArg Prod.fst heq), hd₁.1.trans hd₂.1.symm⟩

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
  rcases isCMT3Collision_of_isCMT4Collision hcol with ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [dndkCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, not_not] at hd₁ hd₂
  by_cases hkn : (col.lhs.key, col.lhs.nonce.1) = (col.rhs.key, col.rhs.nonce.1)
  · refine Or.inr ⟨fun hx => hne ?_, hd₁.2.trans hd₂.2.symm⟩
    rcases Prod.mk.inj hkn with ⟨hk, hn₀⟩
    rcases CtxInput.mk.inj hx with ⟨_, hn₁, ha, _⟩
    exact Prod.ext hk (Prod.ext (Prod.ext hn₀ hn₁) ha)
  · exact Or.inl ⟨hkn, hd₁.1.trans hd₂.1.symm⟩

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
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hct⟩, hkc⟩, htag⟩
  have hc : inner.encBody (deriveDK k (undelimit nv)) (dropDelimited nv) m =
      undelimit (dropDelimited ct) := by rw [← Option.some.inj h, hBodyTidy]
  rw [hc, htag, hkc, hct]

/-- Input bundle for polynomial-time evaluation of a parameterized word-level key/commitment
derivation family `derive n d` on `(key, nonce₀)`. -/
structure KdfEvalInput (Param : Type) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public system parameter. -/
  param : Param
  /-- Root key word. -/
  key : List Bool
  /-- Nonce prefix word `N₀`. -/
  nonce : List Bool

/-- Canonical word encoding of `KdfEvalInput Param`: framed unary `secParam`, framed `param`,
framed `key`, then raw `nonce`. -/
enc_structure encKdfEvalInput (Param : Type) (encParam : Param ↪ List Bool) :
    KdfEvalInput Param where
  secParam : encUnary,
  param : encParam,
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

/-- Explicit uniform collision-finder reduction from setup-parameterized `CMT-4` of
`dndkWordCipher` to collision resistance of the key-commitment derivation `(k, n₀) ↦ deriveKC d k
n₀`, passing the public system parameter `d` directly to `adversary n d`. -/
@[expose]
def dndkCMT4ToKCCollisionFinder {Param : Type} (adversary : CMTAdversaryFor Param) :
    CollisionFinderFor Param :=
  fun n d => dndkExtractKCPair <$> adversary n d

/-- Explicit uniform collision-finder reduction from setup-parameterized `CMT-4` of
`dndkWordCipher` to collision resistance of the context-binding hash `H d` on `(KC, N₁, A, T)`,
passing the public system parameter `d` directly to `adversary n d`. -/
@[expose]
def dndkCMT4ToHashCollisionFinder {Param : Type}
    (deriveDK : ℕ → Param → List Bool → List Bool → List Bool)
    (deriveKC : Param → List Bool → List Bool → List Bool)
    (inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adversary : CMTAdversaryFor Param) : CollisionFinderFor Param :=
  fun n d => dndkExtractHashPair (deriveDK n d) (deriveKC d) (inner n) <$> adversary n d

/-- Explicit strict-PPT efficiency certificate for `dndkCMT4ToKCCollisionFinder`. -/
theorem isPPTOn_dndkCMT4ToKCCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {adversary : CMTAdversaryFor Param}
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => dndkCMT4ToKCCollisionFinder (Param := Param) adversary p.1 p.2) := by
  refine hA.map_with ?_
  unfold dndkExtractKCPair
  realize_ppt

/-- Explicit strict-PPT efficiency certificate for `dndkCMT4ToHashCollisionFinder`. -/
theorem isPPTOn_dndkCMT4ToHashCollisionFinder {Param : Type} {encParam : Param ↪ List Bool}
    {deriveDK : ℕ → Param → List Bool → List Bool → List Bool}
    {deriveKC : Param → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveDK x.secParam x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveKC x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    {adversary : CMTAdversaryFor Param}
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => dndkCMT4ToHashCollisionFinder (Param := Param) deriveDK deriveKC inner
        adversary p.1 p.2) := by
  have hside (proj : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) →
        CMTClaim (List Bool) (List Bool) (List Bool))
      (hproj : ComputableInPolyTime
        (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
          proj q.2)
        (encProd (encProd encUnary encParam) encCMTCollision) encCMTClaim) :
      ComputableInPolyTime
        (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
          encCtxInput ⟨deriveKC q.1.2 (proj q.2).key (undelimit (proj q.2).nonce),
            dropDelimited (proj q.2).nonce, (proj q.2).ad,
            (inner q.1.1).computeTag
              (deriveDK q.1.1 q.1.2 (proj q.2).key (undelimit (proj q.2).nonce))
              (dropDelimited (proj q.2).nonce) (proj q.2).ad
              (undelimit (dropDelimited q.2.ct))⟩)
        (encProd (encProd encUnary encParam) encCMTCollision) encBits := by
    have hkdf : ComputableInPolyTime
        (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
          (⟨q.1.1, q.1.2, (proj q.2).key, undelimit (proj q.2).nonce⟩ : KdfEvalInput Param))
        (encProd (encProd encUnary encParam) encCMTCollision)
        (encKdfEvalInput Param encParam) := by realize_ppt
    have hdk' := hDK.comp hkdf
    have hkc' := hKC.comp hkdf
    dsimp only [Function.comp_def] at hdk' hkc'
    have htag' := hTag.comp (show ComputableInPolyTime
      (fun q : (ℕ × Param) × CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨q.1.1, deriveDK q.1.1 q.1.2 (proj q.2).key (undelimit (proj q.2).nonce),
          dropDelimited (proj q.2).nonce, (proj q.2).ad,
          undelimit (dropDelimited q.2.ct)⟩ : TagEvalInput))
      (encProd (encProd encUnary encParam) encCMTCollision) encTagEvalInput by realize_ppt)
    dsimp only [Function.comp_def] at htag'
    realize_ppt
  exact hA.map_with
    ((hside CMTCollision.lhs (by realize_ppt)).prod (hside CMTCollision.rhs (by realize_ppt)))

/-- Pointwise soundness dichotomy for `dndkWordCipher`: every `CMT-4` collision yields either a
collision of the framed key-commitment map `w ↦ deriveKC dKC (undelimit w) (dropDelimited w)` or a
collision of the context-binding hash `H dH` on `encCtxInput ⟨kc, n₁, ad, t⟩`, with `hValidH`
guarded by valid `(k, nv)` and derived `(kc, n₁, t)`. -/
theorem isCollisionFor_dndkExtract_or {ParamKC ParamH : Type}
    (deriveDK : List Bool → List Bool → List Bool)
    (deriveKC : ParamKC → List Bool → List Bool → List Bool)
    (inner : SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : ParamH → List Bool → List Bool)
    (validKC : ℕ → ParamKC → List Bool → Bool) (validHash : ℕ → ParamH → List Bool → Bool)
    (validKey validNonce : List Bool → Bool) (n : ℕ) (dKC : ParamKC) (dH : ParamH)
    (hValidKC : ∀ k nv, validKey k = true → validNonce nv = true →
      validKC n dKC (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ k nv ad c, validKey k = true → validNonce nv = true →
      validHash n dH (encCtxInput ⟨deriveKC dKC k (undelimit nv), dropDelimited nv, ad,
        inner.computeTag (deriveDK k (undelimit nv)) (dropDelimited nv) ad c⟩) = true)
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))
    (hcol : (dndkWordCipher deriveDK (deriveKC dKC) inner (H dH)).IsCMT4Collision
      validKey validNonce col) :
    isCollisionFor (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC n dKC
        (dndkExtractKCPair col).1 (dndkExtractKCPair col).2 = true ∨
      isCollisionFor H validHash n dH
        (dndkExtractHashPair deriveDK (deriveKC dKC) inner col).1
        (dndkExtractHashPair deriveDK (deriveKC dKC) inner col).2 = true := by
  rcases isCMT3Collision_of_isCMT4Collision hcol with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  simp only [dndkWordCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, not_not, Bool.and_eq_true, beq_iff_eq] at hd₁ hd₂
  by_cases hkn : (col.lhs.key, undelimit col.lhs.nonce) = (col.rhs.key, undelimit col.rhs.nonce)
  · refine Or.inr <| (isCollisionFor_eq_true_iff ..).mpr
      ⟨hValidH _ _ _ _ hk₁ hn₁, hValidH _ _ _ _ hk₂ hn₂, fun heq => hne ?_,
        hd₁.2.trans hd₂.2.symm⟩
    rcases Prod.mk.inj hkn with ⟨hk, hn₀⟩
    rcases CtxInput.mk.inj (encCtxInput.injective heq) with ⟨_, hn₁', ha, _⟩
    exact Prod.ext hk (Prod.ext (by rw [← hd₁.1.1.1, ← hd₂.1.1.1, hn₀, hn₁']) ha)
  · refine Or.inl <| (isCollisionFor_eq_true_iff ..).mpr
      ⟨hValidKC _ _ hk₁ hn₁, hValidKC _ _ hk₂ hn₂,
        fun heq => hkn ((encProd encBits encBits).injective heq), ?_⟩
    simpa [dndkExtractKCPair, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append] using hd₁.1.2.trans hd₂.1.2.symm

/-- Pointwise concrete two-branch `CMT-4` upper bound for `dndkWordCipher` at fixed public
parameter `d`: the `CMT-4` winning probability with `adversary n d` is at most the sum of the
collision-finding probabilities against `deriveKC d` and `H d`. -/
theorem succProbability_cmt4_dndkWordCipher_le_add {Param : Type}
    (deriveDK : ℕ → Param → List Bool → List Bool → List Bool)
    (deriveKC : Param → List Bool → List Bool → List Bool)
    (inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool)
    (validKC validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ) (d : Param)
    (hValidKC : ∀ k nv, validKey n k = true → validNonce n nv = true →
      validKC n d (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ k nv ad c, validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨deriveKC d k (undelimit nv), dropDelimited nv, ad,
        (inner n).computeTag (deriveDK n d k (undelimit nv)) (dropDelimited nv) ad c⟩) = true)
    (adversary : CMTAdversaryFor Param) :
    Game.succProbability (ProbComp.eval
        ((dndkWordCipher (deriveDK n d) (deriveKC d) (inner n) (H d)).cmt4Experiment
          (validKey n) (validNonce n) (adversary n d))) ≤
      Game.succProbability (ProbComp.eval
        (collisionExperiment (fun p w => deriveKC p (undelimit w) (dropDelimited w))
          validKC (dndkCMT4ToKCCollisionFinder adversary) n d)) +
      Game.succProbability (ProbComp.eval
        (collisionExperiment H validHash
          (dndkCMT4ToHashCollisionFinder deriveDK deriveKC inner adversary) n d)) := by
  simp only [cmt4Experiment, collisionExperiment, dndkCMT4ToKCCollisionFinder,
    dndkCMT4ToHashCollisionFinder, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact Game.succProbability_bind_pure_le_add (ProbComp.eval (adversary n d)) fun col _ hcol =>
    isCollisionFor_dndkExtract_or (deriveDK n d) deriveKC (inner n) H validKC
      validHash (validKey n) (validNonce n) n d d hValidKC hValidH col
      ((isCMT4CollisionBool_eq_true_iff ..).mp hcol)

/-- Setup-averaged concrete two-branch `CMT-4` upper bound for `dndkWordCipher` under
`cmt4GameFor`: averages the pointwise dichotomy over any public setup distribution `setup n` passed
directly to `adversary n d`. -/
theorem succProbability_cmt4GameFor_dndkWordCipher_le_add {Param : Type}
    (setup : ℕ → PMF Param)
    (deriveDK : ℕ → Param → List Bool → List Bool → List Bool)
    (deriveKC : Param → List Bool → List Bool → List Bool)
    (inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (H : Param → List Bool → List Bool)
    (validKC validHash : ℕ → Param → List Bool → Bool)
    (validKey validNonce : ℕ → List Bool → Bool) (n : ℕ)
    (hValidKC : ∀ d ∈ (setup n).support, ∀ k nv, validKey n k = true → validNonce n nv = true →
      validKC n d (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨deriveKC d k (undelimit nv), dropDelimited nv, ad,
        (inner n).computeTag (deriveDK n d k (undelimit nv)) (dropDelimited nv) ad c⟩) = true)
    (adversary : CMTAdversaryFor Param) :
    Game.succProbability (cmt4GameFor setup
        (fun m d => dndkWordCipher (deriveDK m d) (deriveKC d) (inner m) (H d))
        validKey validNonce adversary n) ≤
      Game.succProbability (collisionGameFor setup
        (fun p w => deriveKC p (undelimit w) (dropDelimited w))
        validKC (dndkCMT4ToKCCollisionFinder adversary) n) +
      Game.succProbability (collisionGameFor setup H validHash
        (dndkCMT4ToHashCollisionFinder deriveDK deriveKC inner adversary) n) :=
  Game.succProbability_bind_le_add_on_support (setup n) fun d hd =>
    succProbability_cmt4_dndkWordCipher_le_add deriveDK deriveKC inner H validKC validHash
      validKey validNonce n d (hValidKC d hd) (hValidH d hd) adversary

/-- **Setup-parameterized asymptotic `CMT-4` security of `dndkWordCipher`** over a shared public
setup distribution `setup : ℕ → PMF Param` passed directly to the adversary: reduces `CMT4For` to
`CollisionResistantForOn` of *both* the key-commitment derivation `(k, n₀) ↦ deriveKC d k n₀` and
the context-binding hash `H d` on `(KC, N₁, A, T)`, with `hValidH` guarded by valid `(k, nv)` and
derived `(kc, n₁, t)`. -/
theorem cmt4For_dndkWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {deriveDK : ℕ → Param → List Bool → List Bool → List Bool}
    {deriveKC : Param → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Param → List Bool → List Bool}
    {validKC validHash : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encParam setup
      (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC)
    (hCR_H : CollisionResistantForOn encParam setup H validHash)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveDK x.secParam x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveKC x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValidKC : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv,
      validKey n k = true → validNonce n nv = true →
      validKC n d (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨deriveKC d k (undelimit nv), dropDelimited nv, ad,
        (inner n).computeTag (deriveDK n d k (undelimit nv)) (dropDelimited nv) ad c⟩) = true) :
    CMT4For encParam setup
      (fun n d => dndkWordCipher (deriveDK n d) (deriveKC d) (inner n) (H d))
      validKey validNonce := by
  apply CMT4For.of_negligible
  intro A hA
  have hnegKC := hCR_KC.negligible (dndkCMT4ToKCCollisionFinder A)
    (isPPTOn_dndkCMT4ToKCCollisionFinder hA)
  have hnegH := hCR_H.negligible
    (dndkCMT4ToHashCollisionFinder deriveDK deriveKC inner A)
    (isPPTOn_dndkCMT4ToHashCollisionFinder hDK hKC hTag hA)
  negligible using fun n =>
    succProbability_cmt4GameFor_dndkWordCipher_le_add setup deriveDK deriveKC inner H
      validKC validHash validKey validNonce n (hValidKC n) (hValidH n) A

/-- Corollary: `dndkWordCipher` achieves setup-parameterized `CMT3For` under collision resistance
of `deriveKC` and `H`. -/
theorem cmt3For_dndkWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {deriveDK : ℕ → Param → List Bool → List Bool → List Bool}
    {deriveKC : Param → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : Param → List Bool → List Bool}
    {validKC validHash : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encParam setup
      (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC)
    (hCR_H : CollisionResistantForOn encParam setup H validHash)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveDK x.secParam x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput Param => deriveKC x.param x.key x.nonce)
      (encKdfEvalInput Param encParam) encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValidKC : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv,
      validKey n k = true → validNonce n nv = true →
      validKC n d (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n d (encCtxInput ⟨deriveKC d k (undelimit nv), dropDelimited nv, ad,
        (inner n).computeTag (deriveDK n d k (undelimit nv)) (dropDelimited nv) ad c⟩) = true) :
    CMT3For encParam setup
      (fun n d => dndkWordCipher (deriveDK n d) (deriveKC d) (inner n) (H d))
      validKey validNonce :=
  CMT4For.cmt3For (cmt4For_dndkWordCipher_of_collisionResistantForOn hCR_KC hCR_H hDK hKC hTag
    hValidKC hValidH)

private theorem collisionResistantForOn_prod_left {Param₁ Param₂ : Type}
    {encParam₁ : Param₁ ↪ List Bool} {encParam₂ : Param₂ ↪ List Bool}
    {setup₁ : ℕ → PMF Param₁} {sample₂ : ℕ → ProbComp Param₂}
    {H₁ : Param₁ → List Bool → List Bool} {valid₁ : ℕ → Param₁ → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam₁ setup₁ H₁ valid₁)
    (hSample₂ : IsPPTOn encUnary encParam₂ sample₂) :
    CollisionResistantForOn (encProd encParam₁ encParam₂)
      (fun n => (setup₁ n).bind fun d₁ => (ProbComp.eval (sample₂ n)).map (d₁, ·))
      (fun p w => H₁ p.1 w) (fun n p w => valid₁ n p.1 w) := by
  apply CollisionResistantForOn.of_negligible
  intro A hA
  let A' : CollisionFinderFor Param₁ := fun n d₁ => do
    let d₂ ← sample₂ n
    A n (d₁, d₂)
  have hA' : IsPPTOn (encProd encUnary encParam₁) (encProd encBits encBits)
      (fun p => A' p.1 p.2) := by
    refine (hSample₂.preprocess (ComputableInPolyTime.fst encUnary encParam₁)).bind_with
      (hA.preprocess (show ComputableInPolyTime
        (fun q : (ℕ × Param₁) × Param₂ => (q.1.1, (q.1.2, q.2)))
        (encProd (encProd encUnary encParam₁) encParam₂)
        (encProd encUnary (encProd encParam₁ encParam₂)) by realize_ppt))
  refine (hCR.negligible A' hA').congr fun n => congrArg Game.succProbability ?_
  simp only [collisionGameFor, Game.withSetup, collisionExperiment, A', ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rfl

private theorem collisionResistantForOn_prod_right {Param₁ Param₂ : Type}
    {encParam₁ : Param₁ ↪ List Bool} {encParam₂ : Param₂ ↪ List Bool}
    {sample₁ : ℕ → ProbComp Param₁} {setup₂ : ℕ → PMF Param₂}
    {H₂ : Param₂ → List Bool → List Bool} {valid₂ : ℕ → Param₂ → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam₂ setup₂ H₂ valid₂)
    (hSample₁ : IsPPTOn encUnary encParam₁ sample₁) :
    CollisionResistantForOn (encProd encParam₁ encParam₂)
      (fun n => (ProbComp.eval (sample₁ n)).bind fun d₁ => (setup₂ n).map (d₁, ·))
      (fun p w => H₂ p.2 w) (fun n p w => valid₂ n p.2 w) := by
  have hsw := (collisionResistantForOn_prod_left hCR hSample₁).of_map
    (encParam₂ := encProd encParam₁ encParam₂) (f := fun _ p => (p.2, p.1))
    (H₂ := fun p w => H₂ p.2 w) (valid₂ := fun n p w => valid₂ n p.2 w)
    (show ComputableInPolyTime (fun q : ℕ × (Param₂ × Param₁) => (q.2.2, q.2.1))
      (encProd encUnary (encProd encParam₂ encParam₁))
      (encProd encParam₁ encParam₂) by realize_ppt)
    (Filter.Eventually.of_forall fun _ _ _ _ _ hv₁ hv₂ heq => ⟨hv₁, hv₂, heq⟩)
  convert hsw using 1
  funext n
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm (ProbComp.eval (sample₁ n)) (setup₂ n) _

/-- **Independent-setup asymptotic `CMT-4` security of `dndkWordCipher`**: when `deriveKC` and `H`
use independent PPT-sampleable public setups `setupKC` and `setupH`, `dndkWordCipher` achieves
`CMT4For` over the product setup `(dKC, dH) ← setupKC n × setupH n` passed directly to the
adversary. -/
theorem cmt4For_dndkWordCipher_of_indepSetups {ParamKC ParamH : Type}
    {encParamKC : ParamKC ↪ List Bool} {encParamH : ParamH ↪ List Bool}
    {setupKC : ℕ → ProbComp ParamKC} {setupH : ℕ → ProbComp ParamH}
    {deriveDK : ℕ → ParamKC → List Bool → List Bool → List Bool}
    {deriveKC : ParamKC → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : ParamH → List Bool → List Bool}
    {validKC : ℕ → ParamKC → List Bool → Bool} {validHash : ℕ → ParamH → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hSetupKC : IsPPTOn encUnary encParamKC setupKC)
    (hSetupH : IsPPTOn encUnary encParamH setupH)
    (hCR_KC : CollisionResistantForOn encParamKC (fun n => ProbComp.eval (setupKC n))
      (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC)
    (hCR_H : CollisionResistantForOn encParamH (fun n => ProbComp.eval (setupH n)) H validHash)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput ParamKC => deriveDK x.secParam x.param x.key x.nonce)
      (encKdfEvalInput ParamKC encParamKC) encBits)
    (hKC : ComputableInPolyTime
      (fun x : KdfEvalInput ParamKC => deriveKC x.param x.key x.nonce)
      (encKdfEvalInput ParamKC encParamKC) encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits)
    (hValidKC : ∀ n, ∀ dKC ∈ (ProbComp.eval (setupKC n)).support, ∀ k nv,
      validKey n k = true → validNonce n nv = true →
      validKC n dKC (encProd encBits encBits (k, undelimit nv)) = true)
    (hValidH : ∀ n, ∀ dKC ∈ (ProbComp.eval (setupKC n)).support,
      ∀ dH ∈ (ProbComp.eval (setupH n)).support, ∀ k nv ad c,
      validKey n k = true → validNonce n nv = true →
      validHash n dH (encCtxInput ⟨deriveKC dKC k (undelimit nv), dropDelimited nv, ad,
        (inner n).computeTag (deriveDK n dKC k (undelimit nv)) (dropDelimited nv) ad c⟩) = true) :
    CMT4For (encProd encParamKC encParamH)
      (fun n => (ProbComp.eval (setupKC n)).bind fun dKC =>
        (ProbComp.eval (setupH n)).map (dKC, ·))
      (fun n p => dndkWordCipher (deriveDK n p.1) (deriveKC p.1) (inner n) (H p.2))
      validKey validNonce := by
  let prodSetup : ℕ → PMF (ParamKC × ParamH) :=
    fun n => (ProbComp.eval (setupKC n)).bind fun dKC => (ProbComp.eval (setupH n)).map (dKC, ·)
  have hproj : ComputableInPolyTime
      (fun x : KdfEvalInput (ParamKC × ParamH) =>
        (⟨x.secParam, x.param.1, x.key, x.nonce⟩ : KdfEvalInput ParamKC))
      (encKdfEvalInput (ParamKC × ParamH) (encProd encParamKC encParamH))
      (encKdfEvalInput ParamKC encParamKC) := by realize_ppt
  have hDK' : ComputableInPolyTime
      (fun x : KdfEvalInput (ParamKC × ParamH) => deriveDK x.secParam x.param.1 x.key x.nonce)
      (encKdfEvalInput (ParamKC × ParamH) (encProd encParamKC encParamH)) encBits := hDK.comp hproj
  have hKC' : ComputableInPolyTime
      (fun x : KdfEvalInput (ParamKC × ParamH) => deriveKC x.param.1 x.key x.nonce)
      (encKdfEvalInput (ParamKC × ParamH) (encProd encParamKC encParamH)) encBits := hKC.comp hproj
  have hCR_L := collisionResistantForOn_prod_left
    (setup₁ := fun n => ProbComp.eval (setupKC n)) (sample₂ := setupH)
    (H₁ := fun d w => deriveKC d (undelimit w) (dropDelimited w)) (valid₁ := validKC)
    hCR_KC hSetupH
  have hCR_R := collisionResistantForOn_prod_right
    (sample₁ := setupKC) (setup₂ := fun n => ProbComp.eval (setupH n))
    (H₂ := H) (valid₂ := validHash)
    hCR_H hSetupKC
  refine cmt4For_dndkWordCipher_of_collisionResistantForOn
    (encParam := encProd encParamKC encParamH) (setup := prodSetup)
    (deriveDK := fun n p => deriveDK n p.1) (deriveKC := fun p => deriveKC p.1)
    (inner := inner) (H := fun p => H p.2)
    (validKC := fun n p w => validKC n p.1 w) (validHash := fun n p w => validHash n p.2 w)
    (validKey := validKey) (validNonce := validNonce)
    hCR_L hCR_R hDK' hKC' hTag ?_ ?_
  · intro n p hp k nv hk hn
    simp only [prodSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨dKC, hdKC, dH, _, rfl⟩
    exact hValidKC n dKC hdKC k nv hk hn
  · intro n p hp k nv ad c hk hn
    simp only [prodSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨dKC, hdKC, dH, hdH, rfl⟩
    exact hValidH n dKC hdKC dH hdH k nv ad c hk hn

private theorem hashFamily_framedPair_cr {H_KC : List Bool → List Bool → List Bool}
    (hKC : HashFamily H_KC) :
    CollisionResistantForOn encBits
      (fun n => ProbComp.eval (BitString.sampleList n))
      (fun d w => H_KC d (encProd encBits encBits (undelimit w, dropDelimited w)))
      (fun _ _ w => delimit (undelimit w) ++ dropDelimited w == w) := by
  simpa only [PMF.map_id] using hKC.collisionResistant.of_map (f := fun _ => id)
    (H₂ := fun d w => H_KC d (encProd encBits encBits (undelimit w, dropDelimited w)))
    (valid₂ := fun _ _ w => delimit (undelimit w) ++ dropDelimited w == w)
    (ComputableInPolyTime.snd encUnary encBits)
    (Filter.Eventually.of_forall fun _ _ _ m₁ m₂ hv₁ hv₂ heq => by
      have h1 : encProd encBits encBits (undelimit m₁, dropDelimited m₁) = m₁ := beq_iff_eq.mp hv₁
      have h2 : encProd encBits encBits (undelimit m₂, dropDelimited m₂) = m₂ := beq_iff_eq.mp hv₂
      exact ⟨rfl, rfl, by rwa [h1, h2] at heq⟩)

/-- Keyed `CMT-4` security of `dndkWordCipher` from two independent compressing `HashFamily`s
`H_KC` (applied to framed `(k, n₀)`) and `H_ctx` (applied to `encCtxInput`). -/
theorem cmt4For_dndkWordCipher_of_hashFamily
    {deriveDK : ℕ → List Bool → List Bool → List Bool → List Bool}
    {H_KC H_ctx : List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hKC : HashFamily H_KC) (hH : HashFamily H_ctx)
    (hDK : ComputableInPolyTime
      (fun x : KdfEvalInput (List Bool) => deriveDK x.secParam x.param x.key x.nonce)
      (encKdfEvalInput (List Bool) encBits) encBits)
    (hTag : ComputableInPolyTime
      (fun x : TagEvalInput => (inner x.secParam).computeTag x.key x.nonce x.ad x.ctBody)
      encTagEvalInput encBits) :
    CMT4For (encProd encBits encBits)
      (fun n => (ProbComp.eval (BitString.sampleList n)).bind fun kKC =>
        (ProbComp.eval (BitString.sampleList n)).map (kKC, ·))
      (fun n p => dndkWordCipher (deriveDK n p.1)
        (fun k n₀ => H_KC p.1 (encProd encBits encBits (k, n₀))) (inner n) (H_ctx p.2))
      validKey validNonce := by
  have hKCEval : ComputableInPolyTime
      (fun x : KdfEvalInput (List Bool) => H_KC x.param (encProd encBits encBits (x.key, x.nonce)))
      (encKdfEvalInput (List Bool) encBits) encBits :=
    hKC.polyTime.comp (show ComputableInPolyTime
      (fun x : KdfEvalInput (List Bool) => (x.param, encProd encBits encBits (x.key, x.nonce)))
      (encKdfEvalInput (List Bool) encBits) (encProd encBits encBits) by realize_ppt)
  exact cmt4For_dndkWordCipher_of_indepSetups
    (encParamKC := encBits) (encParamH := encBits)
    (setupKC := BitString.sampleList) (setupH := BitString.sampleList)
    (deriveDK := deriveDK)
    (deriveKC := fun d k n₀ => H_KC d (encProd encBits encBits (k, n₀)))
    (inner := inner) (H := H_ctx)
    (validKC := fun _ _ w => delimit (undelimit w) ++ dropDelimited w == w)
    (validHash := fun _ _ _ => true)
    (validKey := validKey) (validNonce := validNonce)
    (by realize_ppt) (by realize_ppt) (hashFamily_framedPair_cr hKC) hH.collisionResistant
    hDK hKCEval hTag
    (fun _ _ _ k nv _ _ => by
      simp [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append])
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- **Standalone setup-parameterized `CMT-1` security of `dndkWordCipher` from key-commitment
collision resistance alone**: reduces `CMT1For` directly to `CollisionResistantForOn` of
`(k, n₀) ↦ deriveKC d k n₀` for *arbitrary* `deriveDK`, `inner`, and `H` (requiring neither
collision resistance nor poly-time computability of `deriveDK`, `inner`, or `H`). -/
theorem cmt1For_dndkWordCipher_of_collisionResistantForOn {Param : Type}
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {deriveDK : ℕ → Param → List Bool → List Bool → List Bool}
    {deriveKC : Param → List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : ℕ → Param → List Bool → List Bool}
    {validKC : ℕ → Param → List Bool → Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hCR_KC : CollisionResistantForOn encParam setup
      (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC)
    (hValidKC : ∀ n, ∀ d ∈ (setup n).support, ∀ k nv,
      validKey n k = true → validNonce n nv = true →
      validKC n d (encProd encBits encBits (k, undelimit nv)) = true) :
    CMT1For encParam setup
      (fun n d => dndkWordCipher (deriveDK n d) (deriveKC d) (inner n) (H n d))
      validKey validNonce := by
  apply CMT1For.of_negligible
  intro A hA
  have hnegKC := hCR_KC.negligible (dndkCMT4ToKCCollisionFinder A)
    (isPPTOn_dndkCMT4ToKCCollisionFinder hA)
  have hle : ∀ n, Game.succProbability (cmt1GameFor setup
      (fun m d => dndkWordCipher (deriveDK m d) (deriveKC d) (inner m) (H m d))
      validKey validNonce A n) ≤
      Game.succProbability (collisionGameFor setup
        (fun d w => deriveKC d (undelimit w) (dropDelimited w)) validKC
        (dndkCMT4ToKCCollisionFinder A) n) := fun n =>
    Game.succProbability_bind_mono_on_support (setup n) fun d hd => by
      refine Game.succProbability_mono ?_
      simp only [cmt1Experiment, collisionExperiment, dndkCMT4ToKCCollisionFinder,
        ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
      refine Probability.PMF.map_true_mono (ProbComp.eval (A n d)) fun col _ hcol => ?_
      rcases (isCMT1CollisionBool_eq_true_iff ..).mp hcol with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
      simp only [dndkWordCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
        imp_false, not_not, Bool.and_eq_true, beq_iff_eq] at hd₁ hd₂
      refine (isCollisionFor_eq_true_iff ..).mpr ⟨hValidKC n d hd _ _ hk₁ hn₁,
        hValidKC n d hd _ _ hk₂ hn₂,
        fun heq => hne (congrArg Prod.fst ((encProd encBits encBits).injective heq)), ?_⟩
      simpa [dndkExtractKCPair, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append] using hd₁.1.2.trans hd₂.1.2.symm
  negligible using hle

/-- Keyed standalone `CMT-1` security of `dndkWordCipher` from a single compressing `HashFamily`
`H_KC` (for arbitrary `deriveDK`, `inner`, and `H`). -/
theorem cmt1For_dndkWordCipher_of_hashFamily
    {deriveDK : ℕ → List Bool → List Bool → List Bool → List Bool}
    {H_KC : List Bool → List Bool → List Bool}
    {inner : ℕ →
      SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {H : ℕ → List Bool → List Bool → List Bool}
    {validKey validNonce : ℕ → List Bool → Bool}
    (hKC : HashFamily H_KC) :
    CMT1For encBits (fun n => ProbComp.eval (BitString.sampleList n))
      (fun n d => dndkWordCipher (deriveDK n d)
        (fun k n₀ => H_KC d (encProd encBits encBits (k, n₀))) (inner n) (H n d))
      validKey validNonce :=
  cmt1For_dndkWordCipher_of_collisionResistantForOn (hashFamily_framedPair_cr hKC)
    fun _ _ _ k nv _ _ => by
      simp [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]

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
        (fun _ _ => true) (fun _ _ => true) := fun h1 =>
  not_negligible_const one_ne_zero <|
    (h1.negligible (dndkConstDeriveAdversary inner H)
      (isPPT_dndkConstDeriveAdversary inner H)).congr fun _ => by
      simp [cmt1Experiment, dndkConstDeriveAdversary, isCMT1CollisionBool, dndkWordCipher,
        List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append,
        ProbComp.eval_pure, Game.succProbability]

end DNDKGCM

end Cslib.Crypto.Protocols.AEAD.Committing
