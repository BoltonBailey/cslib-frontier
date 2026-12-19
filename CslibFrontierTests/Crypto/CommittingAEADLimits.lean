/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AEAD.Committing.AEADLimits
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Attacks
import CslibFrontier.Crypto.Protocols.AEAD.Committing.CTXAndDNDKGCM

/-!
# Kernel-Checked Test Vectors and Non-Vacuity Witnesses for Committing AEADs, RFC 8452, & Limits

This test module checks the deliverables of `CslibFrontier.Crypto.Protocols.AEAD.Committing`:

1. **Official RFC 8452 kernel-checked vectors (`decide +kernel`):**
   - Appendix A `POLYVAL` test vector (`rfc8452_appA_polyval`),
   - Appendix C.1 `AEAD_AES_128_GCM_SIV` vectors (empty PT/AAD and 8-byte PT, including
     round-trip decryption and 1-bit tag tamper rejection directly via `aes128GcmSivCipher`).
2. **Concrete `DNDK-GCM` & framing kernel checks:**
   - Distinct nonces derive distinct 256-bit data keys and distinct 256-bit (32-byte)
     key-commitment values under `dndkAes256Derive` (using FIPS 197 `AES.aes256Encrypt`),
   - `gcmSivHashBlocks` framing separates empty input from a single zero block.
3. **Non-vacuity refutations linked from `manual/programs-crypto-and-probability/assumptions.md`:**
   - `not_cmt3_keyOnly` refuting `Protocols.AEAD.Committing.CMT3` on `keyOnlyCipher` (reusing
     `not_cmt3_keyOnlyCipher` without duplicating `echoCipher`),
   - Concrete witnesses exercising the `CMT-1` polynomial-MAC attack
     (`isCMT1Collision_ghash128Cipher`), the Iwata–Ohashi–Minematsu non-96-bit IV trap
     (`exists_gcmJ0_collision_len96_len128`), and the persistent-key multi-user `GHASH` forgery
     bound (`succProbability_muGhashVerify_le` with an encryption query followed by an adaptive
     verification query against persistent `u = 16` user keys).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CommittingAEADLimits

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.AEAD.Committing
open Cslib.Probability

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def flipFirstFixedByte {n : ℕ} (b : FixedBytes n) : FixedBytes n :=
  fun i =>
    if i.val = 0 then ⟨(b i).val ^^^ 1, Nat.xor_lt_two_pow (b i).isLt (by decide)⟩ else b i

/-! ### 1. Official RFC 8452 kernel-checked test vectors -/

/-- RFC 8452 Appendix A `POLYVAL` key `H`. -/
private def rfc8452_appA_H : FixedBytes 16 :=
  ofBytes [0x25, 0x62, 0x93, 0x47, 0x58, 0x92, 0x42, 0x76,
           0x1d, 0x31, 0xf8, 0x26, 0xba, 0x4b, 0x75, 0x7b]

/-- RFC 8452 Appendix A `POLYVAL` input block `X₁`. -/
private def rfc8452_appA_X1 : FixedBytes 16 :=
  ofBytes [0x4f, 0x4f, 0x95, 0x66, 0x8c, 0x83, 0xdf, 0xb6,
           0x40, 0x17, 0x62, 0xbb, 0x2d, 0x01, 0xa2, 0x62]

/-- RFC 8452 Appendix A `POLYVAL` input block `X₂`. -/
private def rfc8452_appA_X2 : FixedBytes 16 :=
  ofBytes [0xd1, 0xa2, 0x4d, 0xdd, 0x27, 0x21, 0xd0, 0x06,
           0xbb, 0xe4, 0x5f, 0x20, 0xd3, 0xc9, 0xf3, 0x62]

/-- RFC 8452 Appendix A expected `POLYVAL(H, [X₁, X₂])`. -/
private def rfc8452_appA_expected : List Byte :=
  [0xf7, 0xa3, 0xb4, 0x7b, 0x84, 0x61, 0x19, 0xfa,
   0xe5, 0xb7, 0x86, 0x6c, 0xf5, 0xe5, 0xb7, 0x7e]

/-- Kernel-checked RFC 8452 Appendix A `POLYVAL` conformance vector. -/
theorem rfc8452_appA_polyval :
    (polyval rfc8452_appA_H [rfc8452_appA_X1, rfc8452_appA_X2]).toList =
      rfc8452_appA_expected := by
  decide +kernel

/-- RFC 8452 Appendix C.1 `AEAD_AES_128_GCM_SIV` key (`0100..00`). -/
private def rfc8452_c1_key : FixedBytes 16 :=
  ofBytes [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
           0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- RFC 8452 Appendix C.1 `AEAD_AES_128_GCM_SIV` 96-bit nonce (`0300..00`). -/
private def rfc8452_c1_nonce : FixedBytes 12 :=
  ofBytes [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
           0x00, 0x00, 0x00, 0x00]

/-- RFC 8452 Appendix C.1 Vector 1 expected wire output (`AAD = ""`, `PT = ""`). -/
private def rfc8452_c1_v1_expected : List Byte :=
  [0xdc, 0x20, 0xe2, 0xd8, 0x3f, 0x25, 0x70, 0x5b,
   0xb4, 0x9e, 0x43, 0x9e, 0xca, 0x56, 0xde, 0x25]

/-- RFC 8452 Appendix C.1 Vector 2 plaintext (`0100000000000000`). -/
private def rfc8452_c1_v2_pt : List Byte :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- RFC 8452 Appendix C.1 Vector 2 expected wire output (`AAD = ""`, 8-byte `PT`). -/
private def rfc8452_c1_v2_expected : List Byte :=
  [0xb5, 0xd8, 0x39, 0x33, 0x0a, 0xc7, 0xb7, 0x86,
   0x57, 0x87, 0x82, 0xff, 0xf6, 0x01, 0x3b, 0x81,
   0x5b, 0x28, 0x7c, 0x22, 0x49, 0x3a, 0x36, 0x4c]

/-- Kernel-checked RFC 8452 Appendix C.1 `AEAD_AES_128_GCM_SIV` Vector 1 (empty AAD and PT). -/
theorem rfc8452_c1_v1_encrypt :
    (aes128GcmSivCipher.encrypt rfc8452_c1_key [] [] rfc8452_c1_nonce).toBytes =
      rfc8452_c1_v1_expected := by
  decide +kernel

/-- Kernel-checked RFC 8452 Appendix C.1 Vector 1 decryption and 1-bit tag tamper rejection. -/
theorem rfc8452_c1_v1_decrypt_and_tamper :
    let sealed := aes128GcmSivCipher.encrypt rfc8452_c1_key [] [] rfc8452_c1_nonce
    aes128GcmSivCipher.decrypt rfc8452_c1_key sealed [] rfc8452_c1_nonce = some [] ∧
      aes128GcmSivCipher.decrypt rfc8452_c1_key
        ⟨sealed.ciphertext, flipFirstFixedByte sealed.tag⟩ [] rfc8452_c1_nonce = none := by
  decide +kernel

/-- Kernel-checked RFC 8452 Appendix C.1 `AEAD_AES_128_GCM_SIV` Vector 2 (8-byte plaintext). -/
theorem rfc8452_c1_v2_encrypt :
    (aes128GcmSivCipher.encrypt rfc8452_c1_key rfc8452_c1_v2_pt [] rfc8452_c1_nonce).toBytes =
      rfc8452_c1_v2_expected := by
  decide +kernel

/-- Kernel-checked RFC 8452 Appendix C.1 Vector 2 decryption round-trip. -/
theorem rfc8452_c1_v2_decrypt :
    let sealed := aes128GcmSivCipher.encrypt rfc8452_c1_key rfc8452_c1_v2_pt [] rfc8452_c1_nonce
    aes128GcmSivCipher.decrypt rfc8452_c1_key sealed [] rfc8452_c1_nonce =
      some rfc8452_c1_v2_pt := by
  decide +kernel

/-! ### 2. Concrete `DNDK-GCM` and `POLYVAL` framing kernel checks -/

private def sampleAes256Key : FixedBytes 32 :=
  fun i => ⟨i.val, by omega⟩

private def sampleNonceA : FixedBytes 12 :=
  ofBytes [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b]

private def sampleNonceB : FixedBytes 12 :=
  ofBytes [0x01, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b]

/-- Kernel-checked `dndkAes256Derive` non-degeneracy: distinct 96-bit nonces yield distinct
256-bit derived data keys and distinct 256-bit (32-byte) key-commitment values under FIPS 197
AES-256. -/
theorem dndkAes256Derive_distinct_nonces :
    let dA := dndkAes256Derive sampleAes256Key sampleNonceA
    let dB := dndkAes256Derive sampleAes256Key sampleNonceB
    dA.derivedKey ≠ dB.derivedKey ∧ dA.keyCommitment ≠ dB.keyCommitment := by
  have h : (dndkAes256Derive sampleAes256Key sampleNonceA).derivedKey.toList ≠
      (dndkAes256Derive sampleAes256Key sampleNonceB).derivedKey.toList ∧
      (dndkAes256Derive sampleAes256Key sampleNonceA).keyCommitment.toList ≠
      (dndkAes256Derive sampleAes256Key sampleNonceB).keyCommitment.toList := by
    decide +kernel
  exact ⟨fun heq => h.1 (congrArg FixedBytes.toList heq),
    fun heq => h.2 (congrArg FixedBytes.toList heq)⟩

/-- Kernel-checked `gcmSivHashBlocks` framing separates empty input from a single zero block
(contrasting with unframed `polyval_nil_eq_zero_singleton`). -/
theorem gcmSivHashBlocks_separates_empty_and_zero_block :
    gcmSivHashBlocks [] [] ≠ gcmSivHashBlocks [] (List.replicate 16 0) := by
  decide +kernel

/-! ### 3. Non-vacuity of `Protocols.AEAD.Committing.CMT3` (`assumptions.md`) -/

/-- Non-vacuity of `Protocols.AEAD.Committing.CMT3` (linked from
`manual/programs-crypto-and-probability/assumptions.md`): `keyOnlyCipher` satisfies `CMT1` yet
fails `CMT3` via `not_cmt3_keyOnlyCipher`. -/
theorem not_cmt3_keyOnly :
    ¬ CMT3 (fun _ => keyOnlyCipher) (fun _ _ => true) (fun _ _ => true) :=
  not_cmt3_keyOnlyCipher

/-! ### 4. Defensive counterexample instantiations & non-vacuity checks -/

/-- Concrete `CMT-1` polynomial-MAC break witness over `GF(2^128)` (`ghash128`): two distinct
128-bit keys with distinct `GHASH` subkeys produce a concrete ciphertext `(c, tag)` that validly
decrypts under both keys. -/
theorem witness_cmt1_ghash128_break :
    let h1 : BitString 128 := fun i => i.val == 0
    let h2 : BitString 128 := fun i => i.val == 1
    let P := ghash128Params (K := BitString 128) (N := BitString 128)
      (fun k => k) (fun k _ => k) (fun k _ => k)
    ∃ ct : BinaryField 128 × BinaryField 128,
      (polyMacCipher P).IsCMT1Collision
        (fun _ => true) (fun _ => true)
        ⟨ct, ⟨h1, [], fun _ => false⟩, ⟨h2, [], fun _ => false⟩⟩ := by
  intro h1 h2 P
  have hne : h1 ≠ h2 := by
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [h1, h2] at h0
  exact ⟨_, isCMT1Collision_ghash128Cipher (fun k => k) (fun k _ => k) (fun k _ => k)
    (validKey := fun _ => true) (validNonce := fun _ => true)
    rfl rfl hne hne [] (n := fun _ => false) rfl⟩

/-- Concrete Iwata–Ohashi–Minematsu non-96-bit IV trap witness: for any nonzero `GHASH` key `H`,
there exist distinct IVs colliding in `J₀`. -/
theorem witness_iwata_ohashi_minematsu_trap :
    let H : BitString 128 := fun i => i.val == 0
    ∃ iv₁ iv₂ : List Bool, iv₁ ≠ iv₂ ∧ gcmJ0 H iv₁ = gcmJ0 H iv₂ := by
  intro H
  have hne : H ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [H] at h0
  obtain ⟨iv₁₂₈, _, hneIv, hj0⟩ :=
    exists_gcmJ0_collision_len96_len128 hne (iv₉₆ := List.replicate 96 false) (by simp)
  exact ⟨iv₁₂₈, List.replicate 96 false, hneIv, hj0⟩

/-- Concrete non-vacuity of the persistent-key multi-user `GHASH` forgery bound
(`succProbability_muGhashVerify_le`): an adaptive adversary making 1 encryption query to user `0`
(receiving an ideal OTP-masked tag) followed by 1 verification query to user `0` on the same nonce
with a modified ciphertext satisfies `IsVerifyQueryBounded adv 1` over `u = 16` persistent user
keys and `ℓ = 4` blocks, obtaining forgery probability `< 1 / 2^120`. -/
theorem witness_muVerify_nonvacuous :
    let adv : ProbOracleComp
        (MUVerifySpec 16 (Nat × List Bool × List Bool)
          (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128))) Unit := do
      let tagOpt ← ProbOracleComp.query (Sum.inl (⟨0, by decide⟩, (0, [], [false])))
      let _ ← ProbOracleComp.query
        (Sum.inr (⟨0, by decide⟩, (0, [], [true], tagOpt.getD 0)))
      return ()
    IsVerifyQueryBounded adv 1 ∧
      (Game.succProbability
        (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
          (ghashMultiUserCheck (u := 16) (N := Nat) 4) [] adv) : ℝ) < 1 / (2 : ℝ) ^ 120 := by
  intro adv
  have hq : IsVerifyQueryBounded adv 1 := by
    have h0 : IsVerifyQueryBounded
        (ProbOracleComp.query (spec := MUVerifySpec 16 (Nat × List Bool × List Bool)
          (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128)))
          (Sum.inl (⟨0, by decide⟩, (0, [], [false])))) 0 :=
      ProbOracleComp.isCostBounded_query _ _
    have h1 : ∀ tagOpt : Option (BitString 128), IsVerifyQueryBounded
        (do
          let _ ← ProbOracleComp.query (spec := MUVerifySpec 16 (Nat × List Bool × List Bool)
            (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128)))
            (Sum.inr (⟨0, by decide⟩, (0, [], [true], tagOpt.getD 0)))
          return ()) 1 := fun tagOpt => by
      have hq1 : IsVerifyQueryBounded
          (ProbOracleComp.query (spec := MUVerifySpec 16 (Nat × List Bool × List Bool)
            (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128)))
            (Sum.inr (⟨0, by decide⟩, (0, [], [true], tagOpt.getD 0)))) 1 :=
        ProbOracleComp.isCostBounded_query _ _
      simpa only [Nat.add_zero] using hq1.bind fun _ => OracleComp.IsCostBounded.pure () 0
    simpa only [Nat.zero_add] using h0.bind h1
  refine ⟨hq, ?_⟩
  have hle := succProbability_muGhashVerify_le (u := 16) (ℓ := 4) (v := 1) (N := Nat) hq
  refine hle.trans_lt ?_
  unfold ghashForgeryTerm
  norm_num

end CslibFrontierTests.Crypto.CommittingAEADLimits
