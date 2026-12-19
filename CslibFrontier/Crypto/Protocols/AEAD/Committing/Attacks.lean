/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Hierarchy
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Init
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Defensive Counterexample Witnesses for Non-Committing and Variable-IV AEADs

This module proves two defensive mathematical counterexample theorems demonstrating concrete failure
modes of legacy polynomial-MAC AEAD constructions:

1. **Explicit `CMT-1` break for polynomial-MAC AEADs** (AES-GCM / ChaCha20-Poly1305 style):
   For any polynomial-MAC AEAD over a field `F` whose tag on a 1-block ciphertext `c₀` is
   `ghash (hashKey k) (ad ++ [c₀, lengthBlock ad.length]) + tagMask k n`, equating the tags under
   two distinct keys `k₁ ≠ k₂` reduces to a linear equation `(h₁ ^ 2 - h₂ ^ 2) * c₀ = rhs`. Over
   any field with `h₁ ^ 2 ≠ h₂ ^ 2`—and in characteristic 2 (in particular `Cslib.BinaryField 128`
   with `Cslib.Crypto.ghash128`), for *every* pair of keys with distinct hash subkeys `h₁ ≠ h₂`—
   the closed-form solution `polyMacCollisionBlock` produces a ciphertext `(c₀*, T*)` that validly
   decrypts under both `(k₁, ad, n)` and `(k₂, ad, n)` (`isCMT1Collision_polyMacCipher`,
   `isCMT1Collision_ghash128Cipher`). At the word level, we also instantiate an explicit uniform
   strict-PPT adversary refuting `NonceCipher.CMT1`, `CMT3`, and `NonceCipher.CMT4`
   (`not_cmt1_polyMacWordCipher`).

2. **Explicit Iwata–Ohashi–Minematsu non-96-bit IV trap witness for GCM** (CRYPTO 2012; NIST SP
   800-38D §7.1):
   In GCM, a 96-bit IV maps injectively to `J₀ = IV ‖ 0³¹ ‖ 1` (`gcmJ0_injective_of_len96`),
   whereas any non-96-bit IV is compressed by `ghash128 H (gcmHashInput [] iv)`. We prove that for
   *every* nonzero GHASH subkey `H ≠ 0`:
   * every 96-bit IV collides in `gcmJ0 H` with an explicit 128-bit IV
     (`exists_gcmJ0_collision_len96_len128`);
   * every 128-bit IV collides in `gcmJ0 H` with an explicit 256-bit IV
     (`exists_gcmJ0_collision_non96`).
   Whenever distinct IVs `iv₁ ≠ iv₂` collide in `J₀`, variable-IV GCM suffers both exact CTR
   keystream reuse (`gcmVarIvCipher_keystream_reuse_of_j0_eq`, leaking `m₁ + m₂` under distinct
   nonces) and a deterministic zero-error fresh-nonce ciphertext-integrity forgery
   (`gcmVarIvCipher_forgery_of_j0_eq`). Finally, under a uniform random `H`, we bound the
   `J₀`-collision probability of two distinct non-96-bit IVs by `ℓ / 2 ^ 128` directly via
   `Cslib.Crypto.isDeltaUniversalHash_ghash128_gcmHashInput` (`prob_gcmJ0_collision_le`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.PolyMacParams`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyMacTag`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyMacCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyMacCollisionBlock`: polynomial-MAC AEAD over a field
  and its closed-form `CMT-1` colliding ciphertext block.
* `Cslib.Crypto.Protocols.AEAD.Committing.ghash128Params`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyMacWordCipher`: concrete `BinaryField 128`
  (`ghash128`) and word-level polynomial-MAC AEAD instantiations.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmIv96Block`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmJ0`,
  `Cslib.Crypto.Protocols.AEAD.Committing.GCMVarIvParams`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmVarIvCipher`: NIST SP 800-38D §7.1 initial counter
  block `J₀` and variable-IV GCM single-block AEAD model.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.correct_polyMacCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_polyMacCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyMacTag_collisionBlock_eq`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isCMT1Collision_polyMacCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isCMT1Collision_polyMacCipher_charTwo`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isCMT1Collision_ghash128Cipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt1_polyMacWordCipher`: `CMT-1` break witnesses.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmJ0_injective_of_len96`,
  `Cslib.Crypto.Protocols.AEAD.Committing.exists_gcmJ0_collision_len96_len128`,
  `Cslib.Crypto.Protocols.AEAD.Committing.exists_gcmJ0_collision_non96`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmVarIvCipher_keystream_reuse_of_j0_eq`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmVarIvCipher_forgery_of_j0_eq`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_gcmJ0_collision_le`: Iwata–Ohashi–Minematsu
  non-96-bit IV trap witnesses and random-key collision bound.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.7 (GHASH and GCM, printed pp. 381–382).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Explicit `CMT-1` break witness for polynomial-MAC AEADs -/

section PolyMacAttack

variable {K N F : Type} [Field F]

/-- Parameters of a 1-block polynomial-MAC AEAD over a field `F` (modeling AES-GCM and
ChaCha20-Poly1305-style Encrypt-then-Polynomial-MAC schemes):
* `hashKey k` is the polynomial authenticator key (`E_K(0^128)` in GCM);
* `tagMask k n` is the per-nonce additive tag mask (`E_K(J₀)` in GCM);
* `streamMask k n` is the per-nonce 1-block encryption keystream mask (`E_K(inc₃₂(J₀))` in GCM);
* `lengthBlock adLen` is the framing length block encoding `adLen` and 1 ciphertext block. -/
structure PolyMacParams (K N F : Type) where
  /-- Polynomial MAC evaluation key derived from the AEAD key. -/
  hashKey : K → F
  /-- Additive one-time tag mask derived from the key and nonce. -/
  tagMask : K → N → F
  /-- Additive 1-block encryption mask derived from the key and nonce. -/
  streamMask : K → N → F
  /-- Framing length block for a given number of associated-data blocks and 1 ciphertext block. -/
  lengthBlock : ℕ → F

/-- Polynomial-MAC authentication tag on associated-data blocks `ad` and 1-block ciphertext `c₀`:
`ghash (P.hashKey k) (ad ++ [c₀, P.lengthBlock ad.length]) + P.tagMask k n`. -/
@[expose]
def polyMacTag (P : PolyMacParams K N F) (k : K) (ad : List F) (c₀ : F) (n : N) : F :=
  ghash (P.hashKey k) (ad ++ [c₀, P.lengthBlock ad.length]) + P.tagMask k n

/-- Linear expansion of `polyMacTag` in the ciphertext block `c₀`: the coefficient of `c₀` is
`(P.hashKey k) ^ 2`. -/
theorem polyMacTag_eq (P : PolyMacParams K N F) (k : K) (ad : List F) (c₀ : F) (n : N) :
    polyMacTag P k ad c₀ n =
      c₀ * (P.hashKey k) ^ 2 +
        (ghash (P.hashKey k) ad * (P.hashKey k) ^ 2 +
          P.lengthBlock ad.length * P.hashKey k + P.tagMask k n) := by
  have happ : ad ++ [c₀, P.lengthBlock ad.length] = (ad ++ [c₀]) ++ [P.lengthBlock ad.length] := by
    simp
  rw [polyMacTag, happ, ghash_concat, ghash_concat]
  ring

/-- 1-block polynomial-MAC AEAD `NonceCipher` parameterized by `PolyMacParams`. -/
@[expose]
def polyMacCipher [DecidableEq F] (P : PolyMacParams K N F) :
    NonceCipher K F (List F) (F × F) N where
  encrypt k m ad n :=
    let c₀ := m + P.streamMask k n
    (c₀, polyMacTag P k ad c₀ n)
  decrypt k ct ad n :=
    if polyMacTag P k ad ct.1 n = ct.2 then
      some (ct.1 - P.streamMask k n)
    else
      none

/-- `polyMacCipher P` satisfies perfect decryption correctness. -/
theorem correct_polyMacCipher [DecidableEq F] (P : PolyMacParams K N F) :
    (polyMacCipher P).Correct := by
  intro k m ad n
  simp [polyMacCipher]

/-- `polyMacCipher P` is tidy. -/
theorem tidy_polyMacCipher [DecidableEq F] (P : PolyMacParams K N F) : (polyMacCipher P).Tidy := by
  intro k ct ad n m h
  rcases ct with ⟨c₀, tag⟩
  simp only [polyMacCipher] at h ⊢
  split_ifs at h with ht
  · have hm : c₀ - P.streamMask k n = m := Option.some.inj h
    have hc : m + P.streamMask k n = c₀ := by rw [← hm, sub_add_cancel]
    exact Prod.ext hc (by rw [hc, ht])

/-- Closed-form ciphertext block solving the linear tag-collision equation
`polyMacTag P k₁ ad c₀ n = polyMacTag P k₂ ad c₀ n` whenever `(P.hashKey k₁)^2 ≠ (P.hashKey k₂)^2`.
-/
@[expose]
noncomputable def polyMacCollisionBlock (P : PolyMacParams K N F)
    (k₁ k₂ : K) (ad : List F) (n : N) : F :=
  let h₁ := P.hashKey k₁
  let h₂ := P.hashKey k₂
  let c₁ := ghash h₁ ad * h₁ ^ 2 + P.lengthBlock ad.length * h₁ + P.tagMask k₁ n
  let c₂ := ghash h₂ ad * h₂ ^ 2 + P.lengthBlock ad.length * h₂ + P.tagMask k₂ n
  (h₁ ^ 2 - h₂ ^ 2)⁻¹ * (c₂ - c₁)

/-- `polyMacCollisionBlock` produces identical authentication tags under `k₁` and `k₂` whenever
`(P.hashKey k₁) ^ 2 ≠ (P.hashKey k₂) ^ 2`. -/
theorem polyMacTag_collisionBlock_eq (P : PolyMacParams K N F)
    {k₁ k₂ : K} (hsq : (P.hashKey k₁) ^ 2 ≠ (P.hashKey k₂) ^ 2) (ad : List F) (n : N) :
    polyMacTag P k₁ ad (polyMacCollisionBlock P k₁ k₂ ad n) n =
      polyMacTag P k₂ ad (polyMacCollisionBlock P k₁ k₂ ad n) n := by
  rw [polyMacTag_eq, polyMacTag_eq]
  unfold polyMacCollisionBlock
  have hsub : (P.hashKey k₁) ^ 2 - (P.hashKey k₂) ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  set h₁ := P.hashKey k₁
  set h₂ := P.hashKey k₂
  set c₁ := ghash h₁ ad * h₁ ^ 2 + P.lengthBlock ad.length * h₁ + P.tagMask k₁ n
  set c₂ := ghash h₂ ad * h₂ ^ 2 + P.lengthBlock ad.length * h₂ + P.tagMask k₂ n
  calc
    (h₁ ^ 2 - h₂ ^ 2)⁻¹ * (c₂ - c₁) * h₁ ^ 2 + c₁
        = (h₁ ^ 2 - h₂ ^ 2)⁻¹ * (c₂ - c₁) * ((h₁ ^ 2 - h₂ ^ 2) + h₂ ^ 2) + c₁ := by ring
    _ = ((h₁ ^ 2 - h₂ ^ 2)⁻¹ * (h₁ ^ 2 - h₂ ^ 2)) * (c₂ - c₁) +
          (h₁ ^ 2 - h₂ ^ 2)⁻¹ * (c₂ - c₁) * h₂ ^ 2 + c₁ := by ring
    _ = (h₁ ^ 2 - h₂ ^ 2)⁻¹ * (c₂ - c₁) * h₂ ^ 2 + c₂ := by
          rw [inv_mul_cancel₀ hsub]
          ring

/-- **Explicit `CMT-1` break witness for polynomial-MAC AEADs over any field `F`**: for any two
distinct valid keys `k₁ ≠ k₂` with `(P.hashKey k₁) ^ 2 ≠ (P.hashKey k₂) ^ 2`, any associated data
`ad`, and any valid nonce `n`, the ciphertext `(c₀*, T*)` built from `polyMacCollisionBlock`
validly decrypts under both keys, witnessing `IsCMT1Collision`. -/
theorem isCMT1Collision_polyMacCipher [DecidableEq F] (P : PolyMacParams K N F)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hne : k₁ ≠ k₂) (hsq : (P.hashKey k₁) ^ 2 ≠ (P.hashKey k₂) ^ 2)
    (ad : List F) {n : N} (hn : validNonce n = true) :
    let c₀ := polyMacCollisionBlock P k₁ k₂ ad n
    let tag := polyMacTag P k₁ ad c₀ n
    (polyMacCipher P).IsCMT1Collision validKey validNonce
      ⟨(c₀, tag), ⟨k₁, ad, n⟩, ⟨k₂, ad, n⟩⟩ := by
  intro c₀ tag
  have htag : polyMacTag P k₂ ad c₀ n = tag :=
    (polyMacTag_collisionBlock_eq P hsq ad n).symm
  refine ⟨hk₁, hk₂, hn, hn, hne, ?_, ?_⟩
  · simp [polyMacCipher, tag]
  · simp [polyMacCipher, htag]

/-- In characteristic 2, squaring is injective, so `h₁ ≠ h₂` suffices for `h₁ ^ 2 ≠ h₂ ^ 2`. -/
theorem sq_ne_sq_of_ne_charTwo [CharP F 2] {h₁ h₂ : F} (hne : h₁ ≠ h₂) : h₁ ^ 2 ≠ h₂ ^ 2 := by
  intro heq
  have hsum : (h₁ - h₂) ^ 2 = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc
      (h₁ - h₂) ^ 2 = h₁ ^ 2 - (2 : F) * h₁ * h₂ + h₂ ^ 2 := by ring
      _ = h₁ ^ 2 + h₂ ^ 2 := by rw [h2]; ring
      _ = (2 : F) * h₂ ^ 2 := by rw [heq]; ring
      _ = 0 := by rw [h2, zero_mul]
  exact hne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsum))

/-- **Characteristic-2 `CMT-1` break witness** (covering `GF(2^128)`): any two distinct valid keys
`k₁ ≠ k₂` with distinct hash subkeys `P.hashKey k₁ ≠ P.hashKey k₂` admit a closed-form `CMT-1`
collision. -/
theorem isCMT1Collision_polyMacCipher_charTwo [DecidableEq F] [CharP F 2]
    (P : PolyMacParams K N F)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hne : k₁ ≠ k₂) (hh : P.hashKey k₁ ≠ P.hashKey k₂)
    (ad : List F) {n : N} (hn : validNonce n = true) :
    let c₀ := polyMacCollisionBlock P k₁ k₂ ad n
    let tag := polyMacTag P k₁ ad c₀ n
    (polyMacCipher P).IsCMT1Collision validKey validNonce
      ⟨(c₀, tag), ⟨k₁, ad, n⟩, ⟨k₂, ad, n⟩⟩ :=
  isCMT1Collision_polyMacCipher P hk₁ hk₂ hne (sq_ne_sq_of_ne_charTwo hh) ad hn

end PolyMacAttack

/-! ### 2. Concrete `ghash128` (`BinaryField 128`) and word-level PPT `CMT-1` break -/

section GHash128Attack

/-- Concrete 1-block AES-GCM-style `PolyMacParams` over `BinaryField 128` using NIST SP 800-38D
length block `gcmLengthBlock (128 * adLen) 128` and `ghash128` coordinates. -/
@[expose]
noncomputable def ghash128Params {K N : Type}
    (hashKey : K → BitString 128) (tagMask streamMask : K → N → BitString 128) :
    PolyMacParams K N (BinaryField 128) where
  hashKey k := bf128.symm (hashKey k)
  tagMask k n := bf128.symm (tagMask k n)
  streamMask k n := bf128.symm (streamMask k n)
  lengthBlock adLen := bf128.symm (gcmLengthBlock (128 * adLen) 128)

/-- The `polyMacTag` of `ghash128Params` matches `Cslib.Crypto.ghash128` XORed with `tagMask`. -/
theorem polyMacTag_ghash128Params_eq {K N : Type}
    (hashKey : K → BitString 128) (tagMask streamMask : K → N → BitString 128)
    (k : K) (ad : List (BitString 128)) (c₀ : BitString 128) (n : N) :
    bf128 (polyMacTag (ghash128Params hashKey tagMask streamMask) k
        (ad.map bf128.symm) (bf128.symm c₀) n) =
      ghash128 (hashKey k) (ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128]) + tagMask k n := by
  simp only [polyMacTag, ghash128Params, ghash128, ghashBits_def, map_add, List.map_append,
    List.map_cons, List.map_nil, List.length_map, AddEquiv.apply_symm_apply]

/-- **Concrete `BinaryField 128` / `ghash128` `CMT-1` break witness**: for ANY two distinct keys
`k₁ ≠ k₂` whose 128-bit GHASH subkeys differ (`hashKey k₁ ≠ hashKey k₂`), the GCM-style cipher
`polyMacCipher (ghash128Params hashKey tagMask streamMask)` admits an explicit `IsCMT1Collision`
(and hence `IsCMT3Collision` and `IsCMT4Collision`). -/
theorem isCMT1Collision_ghash128Cipher {K N : Type}
    (hashKey : K → BitString 128) (tagMask streamMask : K → N → BitString 128)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hne : k₁ ≠ k₂) (hh : hashKey k₁ ≠ hashKey k₂)
    (ad : List (BitString 128)) {n : N} (hn : validNonce n = true) :
    let P := ghash128Params hashKey tagMask streamMask
    let adF := ad.map bf128.symm
    let c₀ := polyMacCollisionBlock P k₁ k₂ adF n
    let tag := polyMacTag P k₁ adF c₀ n
    (polyMacCipher P).IsCMT1Collision validKey validNonce
      ⟨(c₀, tag), ⟨k₁, adF, n⟩, ⟨k₂, adF, n⟩⟩ := by
  have hhF : (ghash128Params hashKey tagMask streamMask).hashKey k₁ ≠
      (ghash128Params hashKey tagMask streamMask).hashKey k₂ :=
    fun heq => hh (bf128.symm.injective heq)
  exact isCMT1Collision_polyMacCipher_charTwo (ghash128Params hashKey tagMask streamMask)
    hk₁ hk₂ hne hhF (ad.map bf128.symm) hn

/-- Word-level 1-bit polynomial-MAC AEAD family over `GF(2)` (`Bool` with XOR `+` and AND `*`):
the first key bit `h = k.getD 0 false` is the polynomial MAC key, the second key bit
`s = k.getD 1 false` is the tag mask, and encryption tags a 1-bit ciphertext `c` with
`T(k, c) = (c && h) ^^ s`. This computable model preserves the exact polynomial-MAC tag equation
and witnesses an explicit uniform strict-PPT break of `NonceCipher.CMT1`, `CMT3`, and `CMT4`. -/
@[expose]
def polyMacWordCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ _ :=
    let h := k.getD 0 false
    let s := k.getD 1 false
    let c := m.getD 0 false
    let tag := xor (c && h) s
    [c, tag]
  decrypt k ct _ _ :=
    let h := k.getD 0 false
    let s := k.getD 1 false
    match ct with
    | [c, tag] =>
      if xor (c && h) s == tag then some [c] else none
    | _ => none

private def polyMacWordCMT1Adversary : CMTAdversary :=
  fun n _ =>
    pure ⟨[true, true],
      ⟨false :: true :: List.replicate (n - 2) false, [], []⟩,
      ⟨true :: false :: List.replicate (n - 2) false, [], []⟩⟩

private theorem isPPT_polyMacWordCMT1Adversary :
    IsPPT encCMTCollision polyMacWordCMT1Adversary := by
  realize_ppt [polyMacWordCMT1Adversary]

/-- **Asymptotic word-level `CMT-1` refutation**: `polyMacWordCipher` fails `NonceCipher.CMT1`
(and hence `CMT3` and `NonceCipher.CMT4`) for `n`-bit keys (`n ≥ 2`) with winning probability `1`.
-/
theorem not_cmt1_polyMacWordCipher :
    ¬ CMT1 (fun _ => polyMacWordCipher) (fun n k => decide (2 ≤ n ∧ k.length = n))
        (fun _ _ => true) := by
  intro h1
  have hneg := h1.negligible polyMacWordCMT1Adversary isPPT_polyMacWordCMT1Adversary
  have hev : ∀ᶠ n in Filter.atTop,
      Game.succProbability (ProbComp.eval
        (polyMacWordCipher.cmt1Experiment (fun k => decide (2 ≤ n ∧ k.length = n))
          (fun _ => true) (polyMacWordCMT1Adversary n []))) = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlen : (false :: true :: List.replicate (n - 2) false).length = n := by
      simp only [List.length_cons, List.length_replicate]
      omega
    have hlen2 : (true :: false :: List.replicate (n - 2) false).length = n := by
      simp only [List.length_cons, List.length_replicate]
      omega
    have hne : (false :: true :: List.replicate (n - 2) false) ≠
        (true :: false :: List.replicate (n - 2) false) := by
      intro h
      cases h
    have hcol : polyMacWordCipher.isCMT1CollisionBool
        (fun k => decide (2 ≤ n ∧ k.length = n)) (fun _ => true)
        ⟨[true, true],
          ⟨false :: true :: List.replicate (n - 2) false, [], []⟩,
          ⟨true :: false :: List.replicate (n - 2) false, [], []⟩⟩ = true := by
      rw [isCMT1CollisionBool_eq_true_iff]
      refine ⟨decide_eq_true_eq.mpr ⟨hn, hlen⟩, decide_eq_true_eq.mpr ⟨hn, hlen2⟩, rfl, rfl, hne,
        ?_, ?_⟩
      · simp [polyMacWordCipher]
      · simp [polyMacWordCipher]
    rw [cmt1Experiment, polyMacWordCMT1Adversary, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map, hcol]
    simp [Game.succProbability]
  exact not_negligible_of_eventually_eq_one hev hneg

end GHash128Attack

/-! ### 3. Iwata–Ohashi–Minematsu non-96-bit IV trap witness for GCM -/

section GCMNon96IvTrap

/-- NIST SP 800-38D §7.1 initial counter block for a 96-bit IV: `IV ‖ 0³¹ ‖ 1`. -/
@[expose]
def gcmIv96Block (iv : List Bool) : BitString 128 := fun j =>
  if (j : ℕ) < 96 then iv.getD j false else decide ((j : ℕ) = 127)

/-- NIST SP 800-38D §7.1 GCM initial counter block `J₀`:
* if `iv.length = 96`, `J₀ = IV ‖ 0³¹ ‖ 1` (`gcmIv96Block iv`);
* otherwise, `J₀ = GHASH(H, pad₁₂₈(iv) ‖ [0⁶⁴ ‖ len(iv)₆₄]) = ghash128 H (gcmHashInput [] iv)`. -/
@[expose]
noncomputable def gcmJ0 (H : BitString 128) (iv : List Bool) : BitString 128 :=
  if iv.length = 96 then gcmIv96Block iv else ghash128 H (gcmHashInput [] iv)

/-- Evaluating `gcmJ0` on a 96-bit IV. -/
@[simp, scoped grind =]
theorem gcmJ0_of_len96 (H : BitString 128) {iv : List Bool} (h : iv.length = 96) :
    gcmJ0 H iv = gcmIv96Block iv := by
  simp [gcmJ0, h]

/-- Evaluating `gcmJ0` on a non-96-bit IV. -/
@[simp, scoped grind =]
theorem gcmJ0_of_len_ne96 (H : BitString 128) {iv : List Bool} (h : iv.length ≠ 96) :
    gcmJ0 H iv = ghash128 H (gcmHashInput [] iv) := by
  simp [gcmJ0, h]

/-- **Positive safety property for 96-bit IVs**: restricted to 96-bit IVs, `gcmJ0 H` is strictly
injective for every GHASH key `H`, so distinct 96-bit IVs never collide in `J₀`. -/
theorem gcmJ0_injective_of_len96 (H : BitString 128) {iv₁ iv₂ : List Bool}
    (h₁ : iv₁.length = 96) (h₂ : iv₂.length = 96)
    (heq : gcmJ0 H iv₁ = gcmJ0 H iv₂) : iv₁ = iv₂ := by
  rw [gcmJ0_of_len96 H h₁, gcmJ0_of_len96 H h₂] at heq
  refine List.ext_getElem (h₁.trans h₂.symm) fun i hi₁ hi₂ => ?_
  have hi96 : i < 96 := h₁ ▸ hi₁
  have hbit := congrFun heq ⟨i, by omega⟩
  simpa [gcmIv96Block, hi96, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hbit

private theorem gcmBlocks_eq_toBlocks {s : List Bool} (hs : 128 ∣ s.length) :
    gcmBlocks s = BitString.toBlocks 128 s := by
  obtain ⟨k, hk⟩ := hs
  have hlen : (s.length + 127) / 128 * 128 = s.length := by omega
  simp [gcmBlocks, BitString.toBlocks, hlen]

private theorem ghash128_two (H a b : BitString 128) :
    ghash128 H [a, b] =
      bf128 (bf128.symm a * (bf128.symm H) ^ 2 +
        bf128.symm b * bf128.symm H) := by
  have h2 : ([a, b] : List (BitString 128)) = [a] ++ [b] := rfl
  rw [ghash128, ghashBits_def, h2, List.map_append, List.map_singleton, List.map_singleton,
    ghash_concat, show [bf128.symm a] = [] ++ [bf128.symm a] from rfl,
    ghash_concat, ghash_nil]
  congr 1
  ring

private theorem ghash128_three (H a b c : BitString 128) :
    ghash128 H [a, b, c] =
      bf128 (bf128.symm a * (bf128.symm H) ^ 3 +
        bf128.symm b * (bf128.symm H) ^ 2 +
        bf128.symm c * bf128.symm H) := by
  have h3 : ([a, b, c] : List (BitString 128)) = [a, b] ++ [c] := rfl
  have h2 : ([a, b] : List (BitString 128)) = [a] ++ [b] := rfl
  rw [ghash128, ghashBits_def, h3, List.map_append, List.map_singleton, ghash_concat,
    h2, List.map_append, List.map_singleton, List.map_singleton, ghash_concat,
    show [bf128.symm a] = [] ++ [bf128.symm a] from rfl, ghash_concat, ghash_nil]
  congr 1
  ring

/-- **Iwata–Ohashi–Minematsu Trap Witness 1 (96-bit vs 128-bit IV collision)**: for every nonzero
GHASH key `H ≠ 0` and every 96-bit IV `iv₉₆`, there exists an explicit 128-bit IV `iv₁₂₈ ≠ iv₉₆`
that produces the *exact same* initial counter block `J₀` (`gcmJ0 H iv₁₂₈ = gcmJ0 H iv₉₆`). -/
theorem exists_gcmJ0_collision_len96_len128 {H : BitString 128} (hH : H ≠ 0)
    {iv₉₆ : List Bool} (h96 : iv₉₆.length = 96) :
    ∃ iv₁₂₈ : List Bool, iv₁₂₈.length = 128 ∧ iv₁₂₈ ≠ iv₉₆ ∧ gcmJ0 H iv₁₂₈ = gcmJ0 H iv₉₆ := by
  let h : BinaryField 128 := bf128.symm H
  have hh : h ≠ 0 := fun hz => hH (by simpa [h] using congrArg bf128 hz)
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  let target : BinaryField 128 := bf128.symm (gcmIv96Block iv₉₆)
  let len128 : BinaryField 128 := bf128.symm (gcmLengthBlock 0 128)
  let x : BitString 128 := bf128 ((target - len128 * h) * (h ^ 2)⁻¹)
  have hlenx : (List.ofFn x).length = 128 := List.length_ofFn
  have hne96 : (List.ofFn x).length ≠ 96 := by omega
  refine ⟨List.ofFn x, hlenx, fun heq => by have := congrArg List.length heq; omega, ?_⟩
  rw [gcmJ0_of_len_ne96 H hne96, gcmJ0_of_len96 H h96]
  have hinp : gcmHashInput [] (List.ofFn x) = [x, gcmLengthBlock 0 128] := by
    rw [gcmHashInput, gcmBlocks_eq_toBlocks (dvd_zero _),
      gcmBlocks_eq_toBlocks (by rw [hlenx]),
      BitString.toBlocks_ofFn (by decide), List.length_nil, hlenx]
    rfl
  rw [hinp, ghash128_two]
  have hx : bf128.symm x = (target - len128 * h) * (h ^ 2)⁻¹ :=
    bf128.symm_apply_apply _
  rw [hx]
  have hcalc : (target - len128 * h) * (h ^ 2)⁻¹ * h ^ 2 + len128 * h = target := by
    rw [mul_assoc, inv_mul_cancel₀ hh2, mul_one, sub_add_cancel]
  simpa [h, target, len128] using congrArg bf128 hcalc

/-- **Iwata–Ohashi–Minematsu Trap Witness 2 (two distinct non-96-bit IVs colliding in `J₀`)**: for
every GHASH key `H` (including `H = 0`) and every 128-bit IV `iv₁`, there exists an explicit
256-bit IV `iv₂` (`iv₂.length = 256 ≠ 128 = iv₁.length`, both non-96-bit) producing the *exact
same* initial counter block `gcmJ0 H iv₂ = gcmJ0 H iv₁`. -/
theorem exists_gcmJ0_collision_non96 (H : BitString 128) (b₁ : BitString 128) :
    ∃ iv₂ : List Bool, iv₂.length = 256 ∧ iv₂ ≠ List.ofFn b₁ ∧
      gcmJ0 H iv₂ = gcmJ0 H (List.ofFn b₁) := by
  let h : BinaryField 128 := bf128.symm H
  let x₁ : BinaryField 128 := bf128.symm b₁
  let len128 : BinaryField 128 := bf128.symm (gcmLengthBlock 0 128)
  let len256 : BinaryField 128 := bf128.symm (gcmLengthBlock 0 256)
  let y₁ : BitString 128 := bf128 (x₁ + (len128 - len256) * h⁻¹)
  let iv₂ : List Bool := List.ofFn (0 : BitString 128) ++ List.ofFn y₁
  have hlen1 : (List.ofFn b₁).length = 128 := List.length_ofFn
  have hlen2 : iv₂.length = 256 := by
    simp only [iv₂, List.length_append, List.length_ofFn]
  refine ⟨iv₂, hlen2, fun heq => by have := congrArg List.length heq; omega, ?_⟩
  rw [gcmJ0_of_len_ne96 H (by omega), gcmJ0_of_len_ne96 H (by omega)]
  have hinp₁ : gcmHashInput [] (List.ofFn b₁) = [b₁, gcmLengthBlock 0 128] := by
    rw [gcmHashInput, gcmBlocks_eq_toBlocks (dvd_zero _),
      gcmBlocks_eq_toBlocks (by rw [hlen1]),
      BitString.toBlocks_ofFn (by decide), List.length_nil, hlen1]
    rfl
  have hinp₂ : gcmHashInput [] iv₂ = [0, y₁, gcmLengthBlock 0 256] := by
    rw [gcmHashInput, gcmBlocks_eq_toBlocks (dvd_zero _),
      gcmBlocks_eq_toBlocks (by rw [hlen2]; decide),
      BitString.toBlocks_append (by rw [List.length_ofFn]),
      BitString.toBlocks_ofFn (by decide),
      BitString.toBlocks_ofFn (by decide), List.length_nil, hlen2]
    rfl
  rw [hinp₁, hinp₂, ghash128_two, ghash128_three]
  congr 1
  have hy : bf128.symm y₁ = x₁ + (len128 - len256) * h⁻¹ := bf128.symm_apply_apply _
  rw [map_zero, zero_mul, zero_add, hy]
  change (x₁ + (len128 - len256) * h⁻¹) * h ^ 2 + len256 * h = x₁ * h ^ 2 + len128 * h
  by_cases hh : h = 0
  · simp [hh]
  · calc
      (x₁ + (len128 - len256) * h⁻¹) * h ^ 2 + len256 * h
          = x₁ * h ^ 2 + (len128 - len256) * (h⁻¹ * h) * h + len256 * h := by ring
      _ = x₁ * h ^ 2 + len128 * h := by
            rw [inv_mul_cancel₀ hh]
            ring

/-- Parameters of a 1-block variable-IV GCM AEAD over `BitString 128`, where both the encryption
keystream mask and authentication tag mask depend on the variable-length IV solely through
`J₀ = gcmJ0 (hashKey k) iv` (NIST SP 800-38D §7.1). -/
structure GCMVarIvParams (K : Type) where
  /-- 128-bit GHASH subkey `E_K(0^128)`. -/
  hashKey : K → BitString 128
  /-- Tag mask block `E_K(J₀)`. -/
  tagMaskOfJ0 : K → BitString 128 → BitString 128
  /-- First counter-mode keystream block `E_K(inc₃₂(J₀))`. -/
  streamMaskOfJ0 : K → BitString 128 → BitString 128

/-- Variable-IV 1-block GCM cipher parameterized by `GCMVarIvParams`. -/
@[expose]
noncomputable def gcmVarIvCipher {K : Type} (P : GCMVarIvParams K) :
    NonceCipher K (BitString 128) (List (BitString 128))
      (BitString 128 × BitString 128) (List Bool) where
  encrypt k m ad iv :=
    let j0 := gcmJ0 (P.hashKey k) iv
    let c₀ := m + P.streamMaskOfJ0 k j0
    let tag := ghash128 (P.hashKey k) (ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128]) +
      P.tagMaskOfJ0 k j0
    (c₀, tag)
  decrypt k ct ad iv :=
    let j0 := gcmJ0 (P.hashKey k) iv
    let expected := ghash128 (P.hashKey k) (ad ++ [ct.1, gcmLengthBlock (128 * ad.length) 128]) +
      P.tagMaskOfJ0 k j0
    if expected = ct.2 then some (ct.1 + P.streamMaskOfJ0 k j0) else none

/-- `gcmVarIvCipher P` satisfies perfect decryption correctness. -/
theorem correct_gcmVarIvCipher {K : Type} (P : GCMVarIvParams K) :
    (gcmVarIvCipher P).Correct := by
  intro k m ad iv
  simp [gcmVarIvCipher, add_assoc]

/-- **Confidentiality collapse under non-96-bit `J₀` collision**: whenever two distinct IVs
`iv₁ ≠ iv₂` collide in `gcmJ0 (P.hashKey k)`, encrypting `m₁` under `iv₁` and `m₂` under `iv₂`
reuses the exact same CTR keystream block, so the XOR of the ciphertext bodies equals the exact
plaintext XOR `m₁ + m₂` (breaking nonce-respecting confidentiality despite `iv₁ ≠ iv₂`). -/
theorem gcmVarIvCipher_keystream_reuse_of_j0_eq {K : Type} (P : GCMVarIvParams K)
    (k : K) (m₁ m₂ : BitString 128) (ad₁ ad₂ : List (BitString 128)) {iv₁ iv₂ : List Bool}
    (hj0 : gcmJ0 (P.hashKey k) iv₁ = gcmJ0 (P.hashKey k) iv₂) :
    ((gcmVarIvCipher P).encrypt k m₁ ad₁ iv₁).1 + ((gcmVarIvCipher P).encrypt k m₂ ad₂ iv₂).1 =
      m₁ + m₂ := by
  simp only [gcmVarIvCipher, hj0]
  have hself : P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂) +
      P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂) = 0 := by
    funext i
    rw [Pi.add_apply]
    change xor (P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂) i)
      (P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂) i) = false
    exact Bool.xor_self _
  calc
    (m₁ + P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂)) +
        (m₂ + P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂))
        = (m₁ + m₂) + (P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂) +
            P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv₂)) := by abel
    _ = m₁ + m₂ := by rw [hself, add_zero]

/-- **Authenticity collapse under non-96-bit `J₀` collision**: whenever two distinct IVs
`iv₁ ≠ iv₂` collide in `gcmJ0 (P.hashKey k)`, any ciphertext `ct` encrypted under `(k, m, ad, iv₁)`
is a **fresh-nonce forgery** (`⟨ct, ad, iv₂⟩ ≠ ⟨ct, ad, iv₁⟩`) that decrypts validly to `some m`
under `iv₂` with zero error. -/
theorem gcmVarIvCipher_forgery_of_j0_eq {K : Type} (P : GCMVarIvParams K)
    (k : K) (m : BitString 128) (ad : List (BitString 128)) {iv₁ iv₂ : List Bool}
    (hne : iv₁ ≠ iv₂) (hj0 : gcmJ0 (P.hashKey k) iv₁ = gcmJ0 (P.hashKey k) iv₂) :
    let ct := (gcmVarIvCipher P).encrypt k m ad iv₁
    (⟨ct, ad, iv₂⟩ : Forgery (BitString 128 × BitString 128) (List (BitString 128)) (List Bool)) ≠
        ⟨ct, ad, iv₁⟩ ∧
      (gcmVarIvCipher P).decrypt k ct ad iv₂ = some m := by
  intro ct
  refine ⟨fun h => hne (congrArg Forgery.nonce h).symm, ?_⟩
  have henc : (gcmVarIvCipher P).encrypt k m ad iv₁ = (gcmVarIvCipher P).encrypt k m ad iv₂ := by
    simp [gcmVarIvCipher, hj0]
  rw [show ct = (gcmVarIvCipher P).encrypt k m ad iv₂ from henc]
  exact correct_gcmVarIvCipher P k m ad iv₂

/-- **Iwata–Ohashi–Minematsu random-key `J₀`-collision bound**: for any two distinct non-96-bit IVs
`iv₁ ≠ iv₂` of bit length `< 2 ^ 64` whose padded GHASH inputs have at most `ℓ` blocks (including
the length block), under a uniform 128-bit GHASH key `H`, the probability that `gcmJ0 H iv₁ =
gcmJ0 H iv₂` is at most `ℓ / 2 ^ 128`. -/
-- game-spelling: exempt[ennreal-in-signature] (toOuterMeasure bound matching IsDeltaUniversalHash)
theorem prob_gcmJ0_collision_le {ℓ : ℕ} {iv₁ iv₂ : List Bool}
    (h1ne : iv₁.length ≠ 96) (h2ne : iv₂.length ≠ 96) (hne : iv₁ ≠ iv₂)
    (h1lt : iv₁.length < 2 ^ 64) (h2lt : iv₂.length < 2 ^ 64)
    (h1len : (gcmHashInput [] iv₁).length ≤ ℓ) (h2len : (gcmHashInput [] iv₂).length ≤ ℓ) :
    (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
        {H | gcmJ0 H iv₁ = gcmJ0 H iv₂} ≤ (ℓ : ℝ≥0∞) / 2 ^ 128 := by
  let ivOf : Bool → List Bool := fun b => if b then iv₂ else iv₁
  have hduf := isDeltaUniversalHash_ghash128_gcmHashInput (ℓ := ℓ) (X := Bool)
    (fun _ => []) ivOf
    (fun b₁ b₂ _ h => by
      cases b₁ <;> cases b₂
      · rfl
      · simp only [ivOf, Bool.false_eq_true, ↓reduceIte] at h
        exact (hne h).elim
      · simp only [ivOf, Bool.false_eq_true, ↓reduceIte] at h
        exact (hne h.symm).elim
      · rfl)
    (fun _ => by decide)
    (fun b => by cases b <;> simpa [ivOf])
    (fun b => by cases b <;> simpa [ivOf])
  have hcol := hduf.isUniversalHash false true (by decide)
  have hset : {H : BitString 128 | gcmJ0 H iv₁ = gcmJ0 H iv₂} =
      {H : BitString 128 |
        ghash128 H (gcmHashInput [] (ivOf false)) =
          ghash128 H (gcmHashInput [] (ivOf true))} := by
    ext H
    simp [ivOf, gcmJ0_of_len_ne96 H h1ne, gcmJ0_of_len_ne96 H h2ne]
  rw [hset]
  exact hcol

end GCMNon96IvTrap

end Cslib.Crypto.Protocols.AEAD.Committing
