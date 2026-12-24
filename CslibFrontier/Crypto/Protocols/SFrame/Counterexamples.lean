/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Protocols.SFrame.Spec
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop

/-!
# RFC 9605 SFrame Defensive Counterexamples: KID Collision and Short-Tag Forgery Amplification

This module provides minimal, machine-checked defensive mathematical counterexample theorems
establishing why two core RFC 9605 security requirements are mathematically necessary:

1. **Multi-sender `KID`-collision / nonce-reuse failure (RFC 9605, Sections 4.1, 4.4.1, and 9.1):**
   * `ctrHmac_nonce_reuse_leaks_plaintext_xor` and `sframeCtrHmac_kidCollision_leaks_plaintext_xor`:
     directly on the canonical byte-level RFC 9605 Section 4.5.1 `AES-128-CTR + HMAC-SHA-256`
     specification (`Spec.lean`), whenever two senders share `(baseKey, KID, CTR)` on equal-length
     plaintexts `pt₁, pt₂` (even with distinct `metadata₁, metadata₂`), the XOR of the inner
     encrypted payloads equals `xorBytes pt₁ pt₂` identically.
   * `unguardedLoRGame`, `kidCollisionLoRAdversary`, and `advantage_kidCollisionLoR_eq_one`: in a
     left-or-right confidentiality game that omits `(KID, CTR)` uniqueness enforcement, an explicit
     2-query adversary achieves exact distinguishing advantage `1`.
   * `unguardedIndDollarReal`, `unguardedIndDollarIdeal`, `kidCollisionIndDollarAdversary`, and
     `advantage_kidCollisionIndDollar_eq`: in a real-or-random (`IND$-CPA`) game without
     `(KID, CTR)` uniqueness, an explicit 2-query adversary achieves exact advantage
     `1 - (2 ^ m)⁻¹` over `m`-bit frames.

2. **Short-tag forgery amplification lower-bound witness (RFC 9605, Section 7.5):**
   * `shortTagGuessAdversary`: an explicit zero-encryption-query, `q_v`-verification-query
     adversary attempting `q_v` distinct `τ`-bit tags on a fixed fresh frame.
   * `succProbability_shortTagGuess_ideal_eq`: against a uniform random `τ`-bit tag function
     `D → BitVec τ`, for every `q_v ≤ 2 ^ τ`, the forgery success probability in `vqForgeExperiment`
     is **exactly** `(q_v : ℝ≥0) / (2 ^ τ : ℝ≥0)` (and `(2 ^ τ : ℝ≥0)⁻¹` for `q_v = 1`).
   * `succProbability_shortTagGuess_prf_ge`: against any keyed `τ`-bit truncated-tag MAC
     `F : Key → D → BitVec τ`, the same adversary achieves forgery probability at least
     `q_v / 2 ^ τ - PRF.advantage F (vqMacToPrfAdversary ...)`.
   * `succProbability_shortTagGuess_rfc9605_profiles`: explicit evaluation on RFC 9605's three
     truncated-tag profiles `τ ∈ {32, 64, 80}` (`0x0003`, `0x0002`, `0x0001`), recovering the
     exact Section 7.5 rate `2 ^ 20 / 2 ^ 32 = 2 ^ (-12)` at `q_v = 2 ^ 20` on 32-bit tags.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.UnguardedEncQuery`, `unguardedLoRGame`,
  `kidCollisionLoRAdversary`, `unguardedIndDollarReal`, `unguardedIndDollarIdeal`,
  `kidCollisionIndDollarAdversary`: minimal unguarded confidentiality games and 2-query
  `KID`-collision distinguishers.
* `Cslib.Crypto.Protocols.SFrame.shortTagGuessLoop`,
  `Cslib.Crypto.Protocols.SFrame.shortTagGuessAdversary`: explicit `q_v`-query brute-force
  `τ`-bit tag-guessing adversary.

## Main results

* `Cslib.Crypto.Protocols.SFrame.ctrHmac_nonce_reuse_leaks_plaintext_xor`,
  `Cslib.Crypto.Protocols.SFrame.sframeCtrHmac_kidCollision_leaks_plaintext_xor`: exact byte-level
  plaintext-XOR leakage under RFC 9605 Section 4.5.1 nonce/KID reuse.
* `Cslib.Crypto.Protocols.SFrame.advantage_kidCollisionLoR_eq_one`,
  `Cslib.Crypto.Protocols.SFrame.advantage_kidCollisionIndDollar_eq`: exact `1` and
  `1 - (2 ^ m)⁻¹` distinguishing lower bounds when `(KID, CTR)` uniqueness is omitted.
* `Cslib.Crypto.Protocols.SFrame.isSigningQueryBounded_shortTagGuessAdversary`,
  `Cslib.Crypto.Protocols.SFrame.isVerificationQueryBounded_shortTagGuessAdversary`: query bounds.
* `Cslib.Crypto.Protocols.SFrame.succProbability_shortTagGuess_ideal_eq`,
  `Cslib.Crypto.Protocols.SFrame.succProbability_shortTagGuess_one_ideal_eq`,
  `Cslib.Crypto.Protocols.SFrame.succProbability_shortTagGuess_prf_ge`,
  `Cslib.Crypto.Protocols.SFrame.succProbability_shortTagGuess_rfc9605_profiles`: exact
  `q_v / 2 ^ τ` forgery lower bounds and RFC 9605 `{32, 64, 80}`-bit profile evaluations.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.1, 4.4.1, 4.5.1, 7.5, and 9.1 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 6.2 (Attack Game 6.2).
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ## 1. Multi-Sender KID-Collision / Nonce-Reuse Plaintext-XOR Leakage (RFC 9605 §§4.1, 4.4.1) -/

private theorem xorBytes_cancel_common_mask {a b ks : List Byte}
    (ha : a.length = ks.length) (hb : b.length = ks.length) :
    xorBytes (xorBytes a ks) (xorBytes b ks) = xorBytes a b := by
  induction a generalizing b ks with
  | nil =>
    cases ks with
    | nil => simp
    | cons _ _ => simp at ha
  | cons x xs ih =>
    cases ks with
    | nil => simp at ha
    | cons k ks' =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        simp only [xorBytes_cons, ih ha hb, List.cons.injEq, and_true]
        rw [xorByte_assoc, xorByte_comm k (xorByte y k), xorByte_cancel_right]

/-- **Concrete RFC 9605 Section 4.5.1 nonce-reuse plaintext-XOR leak**: encrypting two equal-length
plaintexts `pt₁, pt₂` under the same `(key, nonce)` with `ctrHmacEncrypt` (even under different
associated data `aad₁, aad₂` or tag lengths `tagLen₁, tagLen₂`) leaks `xorBytes pt₁ pt₂` directly
from the XOR of the inner encrypted payloads. -/
theorem ctrHmac_nonce_reuse_leaks_plaintext_xor {tagLen₁ tagLen₂ : ℕ}
    {key nonce aad₁ aad₂ pt₁ pt₂ ct₁ ct₂ : List Byte}
    (hlen : pt₁.length = pt₂.length)
    (h₁ : ctrHmacEncrypt tagLen₁ key nonce aad₁ pt₁ = some ct₁)
    (h₂ : ctrHmacEncrypt tagLen₂ key nonce aad₂ pt₂ = some ct₂) :
    xorBytes (ct₁.take pt₁.length) (ct₂.take pt₂.length) = xorBytes pt₁ pt₂ := by
  unfold ctrHmacEncrypt at h₁ h₂
  split_ifs at h₁ with hkey hpar₁
  split_ifs at h₂ with hpar₂
  obtain ⟨tag₁, -, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨tag₂, -, rfl⟩ := Option.map_eq_some_iff.mp h₂
  set encKey : FixedBytes 16 := fun i => (deriveCtrHmacSubkeys key).1.getD i.val 0
  have htake₁ : (aes128CtrCrypt encKey nonce pt₁ ++ tag₁).take pt₁.length =
      aes128CtrCrypt encKey nonce pt₁ := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have htake₂ : (aes128CtrCrypt encKey nonce pt₂ ++ tag₂).take pt₂.length =
      aes128CtrCrypt encKey nonce pt₂ := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [htake₁, htake₂]
  simp only [aes128CtrCrypt, hlen]
  exact xorBytes_cancel_common_mask (by simp [hlen]) (by simp)

/-- **End-to-end RFC 9605 multi-sender `KID`-collision plaintext-XOR leak**: if two senders reuse
the same `(baseKey, KID, CTR)` header `h` on equal-length plaintexts `pt₁, pt₂` (even with
different application metadata `metadata₁, metadata₂`) under any RFC 9605 CTR+HMAC cipher suite,
stripping the SFrame header and trailing tag exposes `xorBytes pt₁ pt₂` identically. -/
theorem sframeCtrHmac_kidCollision_leaks_plaintext_xor {suite : CipherSuite} {baseKey : List Byte}
    {h : Header} {metadata₁ metadata₂ pt₁ pt₂ sfCt₁ sfCt₂ : List Byte}
    (hlen : pt₁.length = pt₂.length)
    (h₁ : sframeCtrHmacEncrypt suite baseKey h metadata₁ pt₁ = some sfCt₁)
    (h₂ : sframeCtrHmacEncrypt suite baseKey h metadata₂ pt₂ = some sfCt₂) :
    ∃ hdr, encodeHeader h = some hdr ∧
      xorBytes ((sfCt₁.drop hdr.length).take pt₁.length)
        ((sfCt₂.drop hdr.length).take pt₂.length) = xorBytes pt₁ pt₂ := by
  unfold sframeCtrHmacEncrypt at h₁ h₂
  split_ifs at h₁ with hsuite
  split_ifs at h₂
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨hdr₁, hhdr₁, km₁, hkm₁, nonce₁, hnonce₁, ct₁, hct₁, rfl⟩
  rcases h₂ with ⟨hdr₂, hhdr₂, km₂, hkm₂, nonce₂, hnonce₂, ct₂, hct₂, rfl⟩
  have hhdr : hdr₁ = hdr₂ := Option.some.inj (hhdr₁.symm.trans hhdr₂)
  subst hhdr
  have hkm : km₁ = km₂ := Option.some.inj (hkm₁.symm.trans hkm₂)
  subst hkm
  have hnonce : nonce₁ = nonce₂ := Option.some.inj (hnonce₁.symm.trans hnonce₂)
  subst hnonce
  refine ⟨hdr₁, hhdr₁, ?_⟩
  simp only [List.drop_left]
  exact ctrHmac_nonce_reuse_leaks_plaintext_xor hlen hct₁ hct₂

/-! ## 2. Unguarded Confidentiality Games Broken by `(KID, CTR)` Collision -/

/-- Encryption query `(kid, ctr, pt)` for an unguarded CTR-mode SFrame confidentiality game that
omits RFC 9605 Section 4.3/9.1 `(KID, CTR)` uniqueness enforcement. -/
structure UnguardedEncQuery (KID CTR : Type) (m : ℕ) where
  /-- Key identifier (`KID`). -/
  kid : KID
  /-- Frame counter (`CTR`). -/
  ctr : CTR
  /-- `m`-bit plaintext payload. -/
  pt : BitVec m
  deriving DecidableEq

/-- Left-or-right encryption query `(kid, ctr, m₀, m₁)` without `(KID, CTR)` uniqueness checks. -/
structure UnguardedLoRQuery (KID CTR : Type) (m : ℕ) where
  /-- Key identifier (`KID`). -/
  kid : KID
  /-- Frame counter (`CTR`). -/
  ctr : CTR
  /-- Left plaintext (`bit = false`). -/
  msg₀ : BitVec m
  /-- Right plaintext (`bit = true`). -/
  msg₁ : BitVec m
  deriving DecidableEq

/-- Unguarded left-or-right CTR-mode SFrame confidentiality game omitting `(KID, CTR)` uniqueness:
samples `k ← sampleKey`, answers every query `(kid, ctr, m₀, m₁)` with
`keystream k kid ctr ^^^ (if b then m₁ else m₀)` without rejecting repeated `(kid, ctr)` pairs. -/
@[expose] def unguardedLoRGame {Key KID CTR : Type} {m : ℕ}
    (sampleKey : ProbComp Key) (keystream : Key → KID → CTR → BitVec m)
    (A : ProbOracleComp (fun _ : UnguardedLoRQuery KID CTR m => BitVec m) Bool)
    (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  A.run fun q => pure (keystream k q.kid q.ctr ^^^ (if b then q.msg₁ else q.msg₀))

/-- Explicit 2-query `KID`-collision distinguisher for `unguardedLoRGame`: queries `(kid, ctr)`
twice—first with `(m₀, m₁)` and then with `(m₀, m₀)`—and outputs `decide (c₁ = c₂)`. -/
@[expose] def kidCollisionLoRAdversary {KID CTR : Type} {m : ℕ}
    (kid : KID) (ctr : CTR) (m₀ m₁ : BitVec m) :
    ProbOracleComp (fun _ : UnguardedLoRQuery KID CTR m => BitVec m) Bool := do
  let c₁ ← ProbOracleComp.query (spec := fun _ : UnguardedLoRQuery KID CTR m => BitVec m)
    ⟨kid, ctr, m₀, m₁⟩
  let c₂ ← ProbOracleComp.query (spec := fun _ : UnguardedLoRQuery KID CTR m => BitVec m)
    ⟨kid, ctr, m₀, m₀⟩
  return decide (c₁ = c₂)

/-- `kidCollisionLoRAdversary` makes exactly 2 oracle queries. -/
theorem isQueryBounded_kidCollisionLoRAdversary {KID CTR : Type} {m : ℕ}
    (kid : KID) (ctr : CTR) (m₀ m₁ : BitVec m) :
    (kidCollisionLoRAdversary kid ctr m₀ m₁).IsQueryBounded 2 := by
  unfold kidCollisionLoRAdversary
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- **Exact advantage-`1` break of unguarded SFrame LoR confidentiality**: whenever `(KID, CTR)`
uniqueness is omitted, `kidCollisionLoRAdversary` achieves distinguishing advantage `1` for every
key sampler and keystream function whenever `m₀ ≠ m₁`. -/
theorem advantage_kidCollisionLoR_eq_one {Key KID CTR : Type} {m : ℕ}
    (sampleKey : ProbComp Key) (keystream : Key → KID → CTR → BitVec m)
    (kid : KID) (ctr : CTR) {m₀ m₁ : BitVec m} (hne : m₀ ≠ m₁) :
    Game.advantage
        (ProbComp.eval (unguardedLoRGame sampleKey keystream
          (kidCollisionLoRAdversary kid ctr m₀ m₁) false))
        (ProbComp.eval (unguardedLoRGame sampleKey keystream
          (kidCollisionLoRAdversary kid ctr m₀ m₁) true)) = 1 := by
  have hfalse : ProbComp.eval (unguardedLoRGame sampleKey keystream
      (kidCollisionLoRAdversary kid ctr m₀ m₁) false) = PMF.pure true := by
    simp only [unguardedLoRGame, kidCollisionLoRAdversary, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind,
      decide_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have htrue : ProbComp.eval (unguardedLoRGame sampleKey keystream
      (kidCollisionLoRAdversary kid ctr m₀ m₁) true) = PMF.pure false := by
    have hxor : ∀ k : Key, keystream k kid ctr ^^^ m₁ ≠ keystream k kid ctr ^^^ m₀ := by
      intro k heq
      have h := congrArg (fun x => keystream k kid ctr ^^^ x) heq
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h
      exact hne h.symm
    simp only [unguardedLoRGame, kidCollisionLoRAdversary, ↓reduceIte, ProbComp.eval_bind,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      pure_bind, ProbComp.eval_pure, decide_eq_false (hxor _), PMF.bind_const]
  rw [hfalse, htrue, Game.advantage_pure_true_left]
  simp [Game.failProbability]

/-- Real world of an unguarded CTR-mode SFrame `IND$-CPA` game omitting `(KID, CTR)` uniqueness. -/
@[expose] def unguardedIndDollarReal {Key KID CTR : Type} {m : ℕ}
    (sampleKey : ProbComp Key) (keystream : Key → KID → CTR → BitVec m)
    (A : ProbOracleComp (fun _ : UnguardedEncQuery KID CTR m => BitVec m) Bool) :
    ProbComp Bool := do
  let k ← sampleKey
  A.run fun q => pure (keystream k q.kid q.ctr ^^^ q.pt)

/-- Ideal world of an unguarded SFrame `IND$-CPA` game: answers every query with an independent
uniform `m`-bit ciphertext. -/
@[expose] noncomputable def unguardedIndDollarIdeal {KID CTR : Type} {m : ℕ}
    (A : ProbOracleComp (fun _ : UnguardedEncQuery KID CTR m => BitVec m) Bool) :
    ProbComp Bool :=
  A.run fun _ => ProbComp.uniform (BitVec m)

/-- Explicit 2-query `KID`-collision distinguisher for `IND$-CPA`: encrypts `0#m` twice under the
same `(kid, ctr)` and outputs `decide (c₁ = c₂)`. -/
@[expose] def kidCollisionIndDollarAdversary {KID CTR : Type} {m : ℕ}
    (kid : KID) (ctr : CTR) :
    ProbOracleComp (fun _ : UnguardedEncQuery KID CTR m => BitVec m) Bool := do
  let c₁ ← ProbOracleComp.query (spec := fun _ : UnguardedEncQuery KID CTR m => BitVec m)
    ⟨kid, ctr, 0#m⟩
  let c₂ ← ProbOracleComp.query (spec := fun _ : UnguardedEncQuery KID CTR m => BitVec m)
    ⟨kid, ctr, 0#m⟩
  return decide (c₁ = c₂)

/-- `kidCollisionIndDollarAdversary` makes exactly 2 oracle queries. -/
theorem isQueryBounded_kidCollisionIndDollarAdversary {KID CTR : Type} {m : ℕ}
    (kid : KID) (ctr : CTR) :
    (kidCollisionIndDollarAdversary (m := m) kid ctr).IsQueryBounded 2 := by
  unfold kidCollisionIndDollarAdversary
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- **Exact `1 - (2 ^ m)⁻¹` break of unguarded SFrame `IND$-CPA`**: omitting `(KID, CTR)`
uniqueness lets a 2-query adversary distinguish real CTR-mode SFrame ciphertexts from random
`m`-bit strings with exact advantage `1 - (2 ^ m : ℝ≥0)⁻¹`. -/
theorem advantage_kidCollisionIndDollar_eq {Key KID CTR : Type} {m : ℕ}
    (sampleKey : ProbComp Key) (keystream : Key → KID → CTR → BitVec m)
    (kid : KID) (ctr : CTR) :
    Game.advantage
        (ProbComp.eval (unguardedIndDollarReal sampleKey keystream
          (kidCollisionIndDollarAdversary (m := m) kid ctr)))
        (ProbComp.eval (unguardedIndDollarIdeal
          (kidCollisionIndDollarAdversary (m := m) kid ctr))) =
      1 - (2 ^ m : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (unguardedIndDollarReal sampleKey keystream
      (kidCollisionIndDollarAdversary (m := m) kid ctr)) = PMF.pure true := by
    simp only [unguardedIndDollarReal, kidCollisionIndDollarAdversary, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, decide_true,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hideal : Game.succProbability (ProbComp.eval (unguardedIndDollarIdeal
      (kidCollisionIndDollarAdversary (m := m) kid ctr))) = (2 ^ m : ℝ≥0)⁻¹ := by
    have heq : ProbComp.eval (unguardedIndDollarIdeal
        (kidCollisionIndDollarAdversary (m := m) kid ctr)) =
        (PMF.uniformOfFintype (BitVec m)).bind fun c₁ =>
          (PMF.uniformOfFintype (BitVec m)).map fun c₂ => decide (c₁ = c₂) := by
      simp [unguardedIndDollarIdeal, kidCollisionIndDollarAdversary, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map]
    rw [heq]
    have hcard : (Fintype.card (BitVec m) : ℝ≥0) = (2 ^ m : ℝ≥0) := by
      simp [FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec m)]
    rw [← hcard]
    have hpt := Game.succProbability_bind_uniformOfFintype_decide_eq
      (PMF.uniformOfFintype (BitVec m)) (fun c₁ => PMF.pure c₁)
    rw [← hpt]
    congr 1
    simp only [PMF.map, PMF.pure_bind, Function.comp_def, eq_comm]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-! ## 3. Short-Tag Forgery Amplification Lower-Bound Witness (RFC 9605, Section 7.5) -/

/-- Issue `k` distinct verification queries `(target, BitVec.ofNat τ 0), …, (target, BitVec.ofNat τ
(k - 1))` against a `τ`-bit tag verification oracle (zero signing queries). -/
@[expose] def shortTagGuessLoop {D : Type} (τ : ℕ) (target : D) :
    ℕ → ProbOracleComp (forgeVqSpec D (BitVec τ)) Unit
  | 0 => pure ()
  | k + 1 => do
    shortTagGuessLoop τ target k
    let _ ← ProbOracleComp.query (spec := forgeVqSpec D (BitVec τ))
      (Sum.inr (target, BitVec.ofNat τ k))
    return ()

/-- Explicit zero-signing-query, `q_v`-verification-query brute-force adversary for `τ`-bit
truncated tags (RFC 9605, Section 7.5). -/
@[expose] def shortTagGuessAdversary {D : Type} (τ : ℕ) (target : D) (q_v : ℕ) :
    Unit → ProbOracleComp (forgeVqSpec D (BitVec τ)) Unit :=
  fun () => shortTagGuessLoop τ target q_v

/-- `shortTagGuessAdversary` makes zero signing queries. -/
theorem isSigningQueryBounded_shortTagGuessAdversary {D : Type} (τ : ℕ) (target : D) (q_v : ℕ) :
    IsSigningQueryBounded (shortTagGuessAdversary τ target q_v ()) 0 := by
  unfold shortTagGuessAdversary
  induction q_v with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ k ih =>
    refine (OracleComp.IsCostBounded.bind ih fun _ =>
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inr _)))
        fun _ => OracleComp.IsCostBounded.pure () 0).mono (by simp)

/-- `shortTagGuessAdversary` makes at most `q_v` verification queries. -/
theorem isVerificationQueryBounded_shortTagGuessAdversary {D : Type} (τ : ℕ) (target : D)
    (q_v : ℕ) :
    IsVerificationQueryBounded (shortTagGuessAdversary τ target q_v ()) q_v := by
  unfold shortTagGuessAdversary
  induction q_v with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ k ih =>
    refine (OracleComp.IsCostBounded.bind ih fun _ =>
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inr _)))
        fun _ => OracleComp.IsCostBounded.pure () 0).mono (by simp)

private theorem eval_runState_shortTagGuessLoop {D : Type} [DecidableEq D] (τ : ℕ) (target : D)
    (f : D → BitVec τ) (k : ℕ) (hk : k ≤ 2 ^ τ) :
    ProbComp.eval
        (((shortTagGuessLoop τ target k).runState
          (vqOracle (Signer.ofSign fun g : D → BitVec τ => fun m => pure (g m))
            (fun (_ : Unit) (g : D → BitVec τ) m σ => decide (g m = σ)) () f)).run ⟨[], false⟩) =
      PMF.pure ((), ⟨[], decide ((f target).toNat < k)⟩) := by
  induction k with
  | zero =>
    simp [shortTagGuessLoop]
  | succ k ih =>
    have hlt : k < 2 ^ τ := by omega
    have hih := ih (by omega)
    simp only [shortTagGuessLoop, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind]
    rw [← ProbOracleComp.eval_runState, hih, PMF.pure_bind]
    simp only [ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, vqOracle,
      vqOracleWithFreshness, freshPair, List.not_mem_nil, ProbComp.eval_pure, PMF.pure_bind]
    congr 2
    have htoNat : (BitVec.ofNat τ k).toNat = k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have heq : (f target = BitVec.ofNat τ k) ↔ (f target).toNat = k := by
      constructor
      · intro h
        rw [h, htoNat]
      · intro h
        exact BitVec.eq_of_toNat_eq (h.trans htoNat.symm)
    by_cases h1 : (f target).toNat < k
    · have h2 : (f target).toNat < k + 1 := by omega
      simp only [h1, h2, decide_true, Bool.true_or]
    · by_cases h2 : (f target).toNat = k
      · have hdec : decide (f target = BitVec.ofNat τ k) = true := decide_eq_true (heq.mpr h2)
        have hdec1 : decide ((f target).toNat < k) = false := decide_eq_false h1
        have hdec2 : decide ((f target).toNat < k + 1) = true := decide_eq_true (by omega)
        simp only [hdec, hdec1, hdec2, Bool.false_or, not_false_eq_true, decide_true,
          Bool.true_and]
      · have h3 : ¬ (f target).toNat < k + 1 := by omega
        have h4 : f target ≠ BitVec.ofNat τ k := fun hf => h2 (heq.mp hf)
        simp only [h1, h3, h4, decide_false, Bool.false_and, Bool.or_false]

/-- **Exact short-tag forgery amplification lower bound (ideal random `τ`-bit tag)**:
against a uniform random `τ`-bit tag function `D → BitVec τ`, for any `q_v ≤ 2 ^ τ`, the
`q_v`-verification-query brute-force adversary `shortTagGuessAdversary τ target q_v` succeeds with
**exact** probability `(q_v : ℝ≥0) / (2 ^ τ : ℝ≥0)`. -/
theorem succProbability_shortTagGuess_ideal_eq {D : Type} [Fintype D] [DecidableEq D]
    (τ : ℕ) (target : D) {q_v : ℕ} (hq : q_v ≤ 2 ^ τ) :
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec τ))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary τ target q_v)) =
      (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have heval :
      ProbComp.eval
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec τ))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary τ target q_v)) =
      (PMF.uniformOfFintype (BitVec τ)).map (fun t => decide (t.toNat < q_v)) := by
    have h1 :
        ProbComp.eval
          (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec τ))
            (Signer.ofSign fun f m => pure (f m))
            (fun _ f m σ => decide (f m = σ))
            (shortTagGuessAdversary τ target q_v)) =
        (PMF.uniformOfFintype (D → BitVec τ)).map (fun f => decide ((f target).toNat < q_v)) := by
      simp only [vqForgeExperiment, vqForgeExperimentWithFreshness, shortTagGuessAdversary,
        pmf_norm, ProbComp.eval_uniform, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun f _ => ?_
      rw [eval_runState_shortTagGuessLoop τ target f q_v hq, PMF.pure_bind]
    rw [h1, ← PMF.uniformOfFintype_pi_map_eval (π := fun _ : D => BitVec τ) target, PMF.map_comp]
    rfl
  have hcard :
      (Finset.univ.filter fun t : BitVec τ => t.toNat < q_v).card = q_v := by
    let emb : Fin q_v ↪ BitVec τ :=
      ⟨fun i => BitVec.ofNat τ i.val, fun i j hij => Fin.ext (by
        have hi : i.val < 2 ^ τ := lt_of_lt_of_le i.isLt hq
        have hj : j.val < 2 ^ τ := lt_of_lt_of_le j.isLt hq
        have h := congrArg BitVec.toNat hij
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h)⟩
    have hfin : Finset.univ.filter (fun t : BitVec τ => t.toNat < q_v) =
        Finset.univ.map emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ht
        exact ⟨⟨t.toNat, ht⟩, BitVec.eq_of_toNat_eq (by
          change (BitVec.ofNat τ t.toNat).toNat = t.toNat
          simp)⟩
      · rintro ⟨i, rfl⟩
        change (BitVec.ofNat τ i.val).toNat < q_v
        have hi : i.val < 2 ^ τ := lt_of_lt_of_le i.isLt hq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
        exact i.isLt
    rw [hfin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have henn :
      ((PMF.uniformOfFintype (BitVec τ)).map (fun t => decide (t.toNat < q_v))) true =
        (q_v : ℝ≥0∞) / (2 ^ τ : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype]
    trans (∑ b : BitVec τ, if b.toNat < q_v then (Fintype.card (BitVec τ) : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.toNat < q_v
      · simp [hb, PMF.uniformOfFintype_apply]
      · simp [hb]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard,
        FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec τ),
        ENNReal.div_eq_inv_mul, mul_comm]
      simp
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability, heval] using henn

/-- **Single-attempt short-tag forgery probability**: a single verification guess hits a uniform
`τ`-bit tag with exact probability `(2 ^ τ : ℝ≥0)⁻¹`. -/
theorem succProbability_shortTagGuess_one_ideal_eq {D : Type} [Fintype D] [DecidableEq D]
    (τ : ℕ) (target : D) :
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec τ))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary τ target 1)) =
      (2 ^ τ : ℝ≥0)⁻¹ := by
  have h := succProbability_shortTagGuess_ideal_eq τ target (q_v := 1) (Nat.one_le_two_pow)
  simpa [div_eq_mul_inv] using h

/-- **Short-tag forgery lower bound against any keyed `τ`-bit truncated-tag MAC**: for any finite
keyed function `F : Key → D → BitVec τ` and `q_v ≤ 2 ^ τ`, the brute-force adversary succeeds with
probability at least `q_v / 2 ^ τ - PRF.advantage F (vqMacToPrfAdversary ...)`. -/
theorem succProbability_shortTagGuess_prf_ge {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] (τ : ℕ) (F : Key → D → BitVec τ) (target : D)
    {q_v : ℕ} (hq : q_v ≤ 2 ^ τ) :
    (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) ≤
      Experiment.succProbability
          (vqForgeExperiment (((), ·) <$> ProbComp.uniform Key)
            (Signer.ofSign fun k m => pure (F k m))
            (fun _ k m σ => decide (F k m = σ))
            (shortTagGuessAdversary τ target q_v)) +
        PRF.advantage F (vqMacToPrfAdversary (shortTagGuessAdversary τ target q_v)) := by
  set A := shortTagGuessAdversary τ target q_v
  have hreal := eval_realExperiment_vqMacToPrfAdversary F A
  have hideal :
      ProbComp.eval (PRF.idealExperiment (vqMacToPrfAdversary A)) =
        ProbComp.eval
          (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec τ))
            (Signer.ofSign fun f m => pure (f m))
            (fun _ f m σ => decide (f m = σ)) A) :=
    eval_realExperiment_vqMacToPrfAdversary (id : (D → BitVec τ) → D → BitVec τ) A
  have hEq :
      Game.succProbability (ProbComp.eval (PRF.idealExperiment (vqMacToPrfAdversary A))) =
        (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
    rw [hideal]
    exact succProbability_shortTagGuess_ideal_eq τ target hq
  rw [← hEq, Experiment.succProbability, ← hreal, PRF.advantage]
  game_trans using [le_rfl]

/-- **RFC 9605 Section 7.5 truncated-tag profile witnesses (`τ ∈ {32, 64, 80}`)**: exact ideal
forgery probabilities for single attempts on 32-, 64-, and 80-bit SFrame tags, plus the Section 7.5
high-rate saturation witness (`q_v = 2 ^ 20` attempts against a 32-bit tag yields exact forgery
probability `(2 ^ 12 : ℝ≥0)⁻¹`). -/
theorem succProbability_shortTagGuess_rfc9605_profiles {D : Type} [Fintype D] [DecidableEq D]
    (target : D) :
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec 32))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary 32 target 1)) = (2 ^ 32 : ℝ≥0)⁻¹ ∧
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec 64))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary 64 target 1)) = (2 ^ 64 : ℝ≥0)⁻¹ ∧
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec 80))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary 80 target 1)) = (2 ^ 80 : ℝ≥0)⁻¹ ∧
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (D → BitVec 32))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary 32 target (2 ^ 20))) = (2 ^ 12 : ℝ≥0)⁻¹ := by
  refine ⟨succProbability_shortTagGuess_one_ideal_eq 32 target,
    succProbability_shortTagGuess_one_ideal_eq 64 target,
    succProbability_shortTagGuess_one_ideal_eq 80 target, ?_⟩
  rw [succProbability_shortTagGuess_ideal_eq 32 target (by decide)]
  apply NNReal.eq
  push_cast
  norm_num

end Cslib.Crypto.Protocols.SFrame
