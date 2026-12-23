/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AEADLimits
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIVEfficiency
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Attacks
import CslibFrontier.Crypto.Protocols.AEAD.Committing.CTXAndDNDKGCM
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.RealizePPT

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
   - `not_cmt1For_ctxConstHash`, `not_cmt3For_ctxConstHash`, and `not_cmt4For_ctxConstHash`
     refuting `CMT1For`, `CMT3For`, and `CMT4For` on `ctxWordCipher` with `H d _ := d` when the
     adversary receives the sampled public setup key `d ← BitString.sampleList n`.
4. **Positive and negative/boundary witnesses for committing AEADs, limits, and efficiency:**
   - Concrete witnesses exercising the `CMT-1` polynomial-MAC attack
     (`isCMT1Collision_ghash128Cipher`), the Iwata–Ohashi–Minematsu non-96-bit IV trap
     (`exists_gcmJ0_collision_len96_len128`), the same-nonce persistent-key multi-user `GHASH`
     forgery bound (`0 < succProbability < 1 / 2^120`) and its fresh-nonce `0`-probability
     boundary, and isolated-term boundary checks (`AEADLimits`),
   - Unkeyed `Param = Unit` CRHF impossibilities (for bounded-output hashes on `encCtxInput` and
     fixed-width `deriveKC`) alongside positive keyed `HashFamily` and guarded-`validHash`
     instantiations of `CTX` and `DNDK-GCM` (`CTXAndDNDKGCM`),
   - Growing-parameter `α = ℕ` instantiations of `isOraclePPTOn_mraeKdfReductionWord` and
     `isOraclePPTOn_mraeSingleNonceHybridWord` alongside exponential-`u` refutations
     (`AESGCMSIVEfficiency`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CommittingAEADLimits

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.AEAD.Committing
open Cslib.Probability Turing.MultiTapeTM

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

private theorem ghash128_zero (z : List (BitString 128)) : ghash128 0 z = 0 := by
  have hzero : ∀ l : List (BinaryField 128), ghash (0 : BinaryField 128) l = 0 := fun l => by
    rw [ghash_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpos : 0 < l.length - i.val := Nat.sub_pos_of_lt i.isLt
    rw [zero_pow hpos.ne', mul_zero]
  simp only [ghash128, ghashBits_def, map_zero, hzero]

/-- Concrete positive and upper-bound witness for the same-nonce persistent-key multi-user `GHASH`
verification step (`succProbability_muGhashSameNonceVerify_le`): an adaptive adversary making 1
encryption query to user `0` followed by 1 verification query on the same nonce with a modified
ciphertext satisfies `IsVerifyQueryBounded adv 1` over `u = 16` persistent user keys and `ℓ = 4`
blocks, with strictly positive forging probability `< 1 / 2^120` (because `h = 0` always accepts
with probability `> 0`). -/
theorem witness_muVerify_nonvacuous :
    let adv : ProbOracleComp
        (MUVerifySpec 16 (Nat × List Bool × List Bool)
          (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128))) Unit := do
      let tagOpt ← ProbOracleComp.query (Sum.inl (⟨0, by decide⟩, (0, [], [false])))
      let _ ← ProbOracleComp.query
        (Sum.inr (⟨0, by decide⟩, (0, [], [true], tagOpt.getD 0)))
      return ()
    IsVerifyQueryBounded adv 1 ∧
      0 < (Game.succProbability
        (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
          (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv) : ℝ) ∧
      (Game.succProbability
        (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
          (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv) : ℝ) <
        1 / (2 : ℝ) ^ 120 := by
  intro adv
  have hq : IsVerifyQueryBounded adv 1 := by
    let spec := MUVerifySpec 16 (Nat × List Bool × List Bool)
      (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128))
    have h0 : IsVerifyQueryBounded
        (ProbOracleComp.query (spec := spec) (Sum.inl (⟨0, by decide⟩, (0, [], [false])))) 0 :=
      ProbOracleComp.isCostBounded_query _ _
    simpa only [Nat.zero_add] using h0.bind fun tagOpt => by
      have h1 : IsVerifyQueryBounded
          (ProbOracleComp.query (spec := spec)
            (Sum.inr (⟨0, by decide⟩, (0, [], [true], tagOpt.getD 0)))) 1 :=
        ProbOracleComp.isCostBounded_query _ _
      simpa only [Nat.add_zero] using h1.bind fun _ => OracleComp.IsCostBounded.pure () 0
  have hpos : 0 < (Game.succProbability
      (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
        (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv) : ℝ) := by
    have hmem_unif {α : Type} [Fintype α] [Nonempty α] (x : α) :
        x ∈ (PMF.uniformOfFintype α).support := by
      rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hlenF : (gcmHashInput [] [false]).length ≤ 5 := by decide
    have hlenT : (gcmHashInput [] [true]).length ≤ 5 := by decide
    have h0lt : (0 : ℕ) < 2 ^ 64 := by decide
    have h1lt : (1 : ℕ) < 2 ^ 64 := by decide
    have hmem : true ∈ (muPersistentVerifyExperiment
        (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
        (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv).support := by
      simp only [muPersistentVerifyExperiment, adv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, muPersistentVerifyOracle,
        ghashMultiUserEncStep, ghashMultiUserSameNonceCheck, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff]
      refine ⟨fun _ => 0, hmem_unif _,
        ((), ⟨[(⟨0, by decide⟩, 0, [], [false], 0)], true⟩), ?_, rfl⟩
      refine ⟨(some 0, ⟨[(⟨0, by decide⟩, 0, [], [false], 0)], false⟩), ?_, ?_⟩
      · refine ⟨(some 0, [(⟨0, by decide⟩, 0, [], [false], 0)]), ?_, rfl⟩
        simp only [List.all_nil, List.length_nil, List.length_singleton, hlenF, h0lt, h1lt,
          and_self, ↓reduceIte, PMF.mem_support_map_iff]
        exact ⟨0, hmem_unif _, rfl⟩
      · refine ⟨(true, ⟨[(⟨0, by decide⟩, 0, [], [false], 0)], true⟩), ?_, by simp⟩
        rw [PMF.mem_support_pure_iff]
        simp [ghash128_zero, hlenF, hlenT]
    have hne : muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
        (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv true ≠ 0 :=
      (PMF.mem_support_iff ..).mp hmem
    exact ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have hlt : (Game.succProbability
      (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 16) (N := Nat) 4)
        (ghashMultiUserSameNonceCheck (u := 16) (N := Nat) 4) [] adv) : ℝ) <
      1 / (2 : ℝ) ^ 120 :=
    (succProbability_muGhashSameNonceVerify_le (u := 16) (ℓ := 4) (v := 1) (N := Nat) hq).trans_lt
      (by unfold ghashForgeryTerm; norm_num)
  exact ⟨hq, hpos, hlt⟩

/-- **Fresh-nonce boundary witness for `ghashMultiUserSameNonceCheck`**: making a verification
query on an unlogged (fresh) nonce `0` with no prior encryption query yields `Game.succProbability
= 0`, confirming the same-nonce-only scope of `succProbability_muGhashSameNonceVerify_le`. -/
theorem witness_muGhashSameNonce_freshNonce_zero :
    let adv : ProbOracleComp
        (MUVerifySpec 1 (Nat × List Bool × List Bool)
          (Nat × List Bool × List Bool × BitString 128) (Option (BitString 128))) Unit := do
      let _ ← ProbOracleComp.query (Sum.inr (⟨0, by decide⟩, (0, [], [], 0)))
      return ()
    Game.succProbability
      (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := 1) (N := Nat) 4)
        (ghashMultiUserSameNonceCheck (u := 1) (N := Nat) 4) [] adv) = 0 := by
  intro adv
  have hq (keys : Fin 1 → BitString 128) :
      ProbOracleComp.runWith
        (muPersistentVerifyOracle (ghashMultiUserEncStep (u := 1) (N := Nat) 4)
          (ghashMultiUserSameNonceCheck (u := 1) (N := Nat) 4) keys) adv ⟨[], false⟩ =
        PMF.pure ((), ⟨[], false⟩) := by
    simp only [adv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, muPersistentVerifyOracle, ghashMultiUserSameNonceCheck,
      List.find?_nil, Bool.or_false, PMF.pure_bind]
  unfold Game.succProbability muPersistentVerifyExperiment
  simp only [hq, PMF.map, Function.comp_apply, PMF.pure_bind, PMF.bind_const]
  simp

/-- **Isolated-term boundary witness (`AEADLimits`)**: pairs the positive concrete arithmetic
inequalities with boundary checks demonstrating that `ctrBirthdayTerm` vanishes at `ℓ = 0`
(omitting GCM's `J_0` and `H` calls) and `profileIdealGhashForgeryTerm` ignores key collisions even
when `u = 2^65` saturates `multiUserKeyCollisionTerm` at `≥ 1/2`. -/
theorem witness_aeadLimits_isolatedTerms_boundaries :
    ctrBirthdayTerm (2 ^ 32) (2 ^ 16) 128 < 1 / (2 : ℝ) ^ 32 ∧
      ctrBirthdayTerm (2 ^ 65) 0 128 = 0 ∧
      profileIdealGhashForgeryTerm
        { users := 2 ^ 65, encQueries := 2, maxBlocks := 1, verifyQueries := 1,
          keyBits := 128, blockBits := 128, tagBits := 128 } = 2 / (2 : ℝ) ^ 128 ∧
      (1 / 2 : ℝ) ≤ multiUserKeyCollisionTerm (2 ^ 65) 128 := by
  refine ⟨ctrBirthdayTerm_singleUser_2pow32_2pow16_lt, by simp [ctrBirthdayTerm], ?_, ?_⟩
  · unfold profileIdealGhashForgeryTerm ghashForgeryTerm
    norm_num
  · exact multiUserKeyCollisionTerm_ge_half_of_limit_exceeded (by decide) (by norm_num)

/-! ### 5. Setup-parameterized `CMT1For` / `CMT3For` / `CMT4For` witnesses (`CTXAndDNDKGCM`) -/

private def trivialSplitTagAEAD :
    SplitTagAEAD (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encBody _ _ m := m
  decBody _ _ c := c
  computeTag _ _ _ _ := []
  decBody_encBody _ _ _ := rfl

private def ctxConstHashAdversary : CMTAdversaryFor (List Bool) :=
  fun _ d => pure ⟨delimit [] ++ d, ⟨[], [], []⟩, ⟨[true], [], []⟩⟩

private theorem isPPTOn_ctxConstHashAdversary :
    IsPPTOn (encProd encUnary encBits) encCMTCollision
      (fun p => ctxConstHashAdversary p.1 p.2) := by
  realize_ppt [ctxConstHashAdversary]

/-- **Public-setup negative witness (`CMT1For`, linked from `assumptions.md`)**: for the constant
keyed hash `H d _ := d` under uniform `n`-bit setup keys `d ← BitString.sampleList n`, the
strict-PPT adversary receiving `d` breaks `ctxWordCipher` with probability `1` for every `n`
(confirming that `CMT1For` exposes `d` rather than blinding the adversary). -/
theorem not_cmt1For_ctxConstHash :
    ¬ CMT1For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => ctxWordCipher trivialSplitTagAEAD (fun _ => d))
        (fun _ _ => true) (fun _ _ => true) := by
  intro h1
  have hneg := h1.negligible ctxConstHashAdversary isPPTOn_ctxConstHashAdversary
  refine not_negligible_const one_ne_zero (hneg.congr fun n => ?_)
  have hgame : cmt1GameFor (fun m => ProbComp.eval (BitString.sampleList m))
      (fun _ d => ctxWordCipher trivialSplitTagAEAD (fun _ => d))
      (fun _ _ => true) (fun _ _ => true) ctxConstHashAdversary n = PMF.pure true := by
    simp [cmt1GameFor, Game.withSetup, cmt1Experiment, ctxConstHashAdversary,
      isCMT1CollisionBool, ctxWordCipher, trivialSplitTagAEAD,
      ProbComp.eval_pure, PMF.bind_const]
  rw [Game.succProbability, hgame]
  simp

/-- **Public-setup negative witness (`CMT4For`, linked from `assumptions.md`)**: immediate from
`not_cmt1For_ctxConstHash` and `CMT4For.cmt1For`. -/
theorem not_cmt4For_ctxConstHash :
    ¬ CMT4For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => ctxWordCipher trivialSplitTagAEAD (fun _ => d))
        (fun _ _ => true) (fun _ _ => true) :=
  fun h4 => not_cmt1For_ctxConstHash h4.cmt1For

/-- **Public-setup negative witness (`CMT3For`, linked from `assumptions.md`)**: immediate from
`not_cmt1For_ctxConstHash` and `CMT3For.cmt1For`. -/
theorem not_cmt3For_ctxConstHash :
    ¬ CMT3For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => ctxWordCipher trivialSplitTagAEAD (fun _ => d))
        (fun _ _ => true) (fun _ _ => true) :=
  fun h3 => not_cmt1For_ctxConstHash h3.cmt1For

/-- **Unkeyed `Param = Unit` bounded-output CRHF impossibility**: *every* unkeyed hash `H ()` whose
outputs on `encCtxInput ⟨[], [], ad, []⟩` have length at most a constant `L` (including SHA-256 at
`L = 256`) refutes `CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash` under an
unguarded `validHash`, via a constant-pair PPT finder obtained by pigeonhole on `BitString (L + 1)`.
-/
theorem not_collisionResistantForOn_unit_bounded_ctxInput (L : ℕ)
    (H : Unit → List Bool → List Bool) (validHash : ℕ → Unit → List Bool → Bool)
    (hLen : ∀ ad : List Bool, (H () (encCtxInput ⟨[], [], ad, []⟩)).length ≤ L)
    (hValid : ∀ n kc n₁ ad t, validHash n () (encCtxInput ⟨kc, n₁, ad, t⟩) = true) :
    ¬ CollisionResistantForOn encUnit (fun _ => PMF.pure ()) H validHash := by
  let S : Finset (List Bool) :=
    (Finset.range (L + 1)).biUnion fun k =>
      Finset.univ.image (fun b : BitString k => List.ofFn b)
  have hcard : S.card < Fintype.card (BitString (L + 1)) := by
    have hle : S.card ≤ ∑ k ∈ Finset.range (L + 1), 2 ^ k := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => ?_)
      exact (Finset.card_image_le).trans (by simp [BitString])
    have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), 2 ^ k + 1 = 2 ^ (m + 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        omega
    have hsumL := hsum L
    have hfin : Fintype.card (BitString (L + 1)) = 2 ^ (L + 1) := by simp [BitString]
    omega
  let f : BitString (L + 1) → S := fun b =>
    let y := H () (encCtxInput ⟨[], [], List.ofFn b, []⟩)
    ⟨y, Finset.mem_biUnion.mpr ⟨y.length,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hLen _)),
      Finset.mem_image.mpr ⟨fun i : Fin y.length => y[i.val],
        Finset.mem_univ _, List.ofFn_getElem⟩⟩⟩
  obtain ⟨b₁, b₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simpa only [Fintype.card_coe] using hcard)
  let x₁ : List Bool := encCtxInput ⟨[], [], List.ofFn b₁, []⟩
  let x₂ : List Bool := encCtxInput ⟨[], [], List.ofFn b₂, []⟩
  have hxne : x₁ ≠ x₂ := fun h =>
    hne (List.ofFn_injective (CtxInput.mk.inj (encCtxInput.injective h)).2.2.1)
  have hHeq : H () x₁ = H () x₂ := congrArg Subtype.val heq
  let A : CollisionFinderFor Unit := fun _ _ => pure (x₁, x₂)
  have hA : IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits) (fun p => A p.1 p.2) := by
    realize_ppt [A]
  refine not_collisionResistantForOn_of_le_succProbability (c := 1) one_ne_zero A hA fun n => ?_
  have htrue : isCollisionFor H validHash n () x₁ x₂ = true :=
    (isCollisionFor_eq_true_iff ..).mpr ⟨hValid n [] [] _ [], hValid n [] [] _ [], hxne, hHeq⟩
  simp [collisionGameFor, Game.withSetup, collisionExperiment, A, htrue,
    ProbComp.eval_pure, Game.succProbability]

/-- **Unkeyed `Param = Unit` fixed-width `deriveKC` impossibility**: truncating `(k ++ n₀)` to
256 bits on 256-bit keys and 96-bit nonces fails
`CollisionResistantForOn encUnit (fun _ => PMF.pure ())` via a constant PPT finder. -/
theorem not_collisionResistantForOn_unit_fixedWidth_deriveKC :
    let deriveKC : List Bool → List Bool → List Bool := fun k n₀ => (k ++ n₀).take 256
    let validKC : ℕ → Unit → List Bool → Bool := fun _ _ w =>
      (undelimit w).length == 256 && (dropDelimited w).length == 96
    ¬ CollisionResistantForOn encUnit (fun _ => PMF.pure ())
        (fun () w => deriveKC (undelimit w) (dropDelimited w)) validKC := by
  intro deriveKC validKC
  let k : List Bool := List.replicate 256 false
  let w₁ : List Bool := encProd encBits encBits (k, List.replicate 96 false)
  let w₂ : List Bool := encProd encBits encBits (k, List.replicate 96 true)
  let A : CollisionFinderFor Unit := fun _ _ => pure (w₁, w₂)
  have hA : IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits) (fun p => A p.1 p.2) := by
    realize_ppt [A]
  refine not_collisionResistantForOn_of_le_succProbability (c := 1) one_ne_zero A hA fun n => ?_
  have hne : w₁ ≠ w₂ := fun h => by
    have h2 := congrArg Prod.snd ((encProd encBits encBits).injective h)
    have h0 := congrArg List.head? h2
    simp at h0
  have hk : k.length = 256 := List.length_replicate
  have hn₁ : (List.replicate 96 false).length = 96 := List.length_replicate
  have hn₂ : (List.replicate 96 true).length = 96 := List.length_replicate
  have hcol : isCollisionFor (fun () w => deriveKC (undelimit w) (dropDelimited w))
      validKC n () w₁ w₂ = true := by
    refine (isCollisionFor_eq_true_iff ..).mpr ⟨?_, ?_, hne, ?_⟩ <;>
      simp only [deriveKC, validKC, w₁, w₂, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, hk, hn₁, hn₂,
        beq_self_eq_true, Bool.and_self, List.take_append_of_le_length hk.ge]
  simp [collisionGameFor, Game.withSetup, collisionExperiment, A, hcol,
    ProbComp.eval_pure, Game.succProbability]

/-- **Positive unconditional witness for `cmt4For_ctxWordCipher_of_collisionResistantForOn`**:
instantiates `CTX` on the injective keyed family `H d m := m` under uniform `n`-bit setup keys,
discharging every hypothesis unconditionally. -/
theorem witness_cmt4For_ctxWordCipher_injective :
    CMT4For encBits (fun n => ProbComp.eval (BitString.sampleList n))
      (fun _ _ => ctxWordCipher trivialSplitTagAEAD id)
      (fun _ _ => true) (fun _ _ => true) := by
  have hCR : CollisionResistantForOn encBits
      (fun n => ProbComp.eval (BitString.sampleList n)) (fun _ m => m) (fun _ _ _ => true) := by
    apply CollisionResistantForOn.of_negligible
    intro A _
    refine negligible_zero.congr fun n => ?_
    have hfalse : collisionGameFor (fun m => ProbComp.eval (BitString.sampleList m))
        (fun _ m => m) (fun _ _ _ => true) A n true = 0 := by
      simp only [collisionGameFor, Game.withSetup, collisionExperiment, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun d => mul_eq_zero.mpr (Or.inr ?_)
      refine tsum_eq_zero_iff.mpr fun p => mul_eq_zero.mpr (Or.inr ?_)
      have hne : isCollisionFor (fun _ (m : List Bool) => m) (fun _ _ _ => true) n d p.1 p.2 =
          false := by
        cases h : isCollisionFor (fun _ (m : List Bool) => m) (fun _ _ _ => true) n d p.1 p.2
        · rfl
        · exfalso
          rcases (isCollisionFor_eq_true_iff ..).mp h with ⟨_, _, hne, heq⟩
          exact hne heq
      simp [hne]
    rw [Game.succProbability, hfalse]
    simp
  exact cmt4For_ctxWordCipher_of_collisionResistantForOn hCR
    (by realize_ppt [trivialSplitTagAEAD]) (fun _ _ _ _ _ _ _ _ _ => rfl)

/-- **Positive keyed-`HashFamily` witness for `CTX`**: instantiates
`cmt4For_ctxWordCipher_of_hashFamily` (and `CMT4For.cmt3For`) on any compressing `HashFamily H`. -/
theorem witness_cmt4For_ctxWordCipher_hashFamily {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) :
    CMT4For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => ctxWordCipher trivialSplitTagAEAD (H d))
        (fun _ _ => true) (fun _ _ => true) ∧
      CMT3For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => ctxWordCipher trivialSplitTagAEAD (H d))
        (fun _ _ => true) (fun _ _ => true) :=
  let h4 := cmt4For_ctxWordCipher_of_hashFamily hH (by realize_ppt [trivialSplitTagAEAD])
  ⟨h4, CMT4For.cmt3For h4⟩

/-- **Positive keyed-`HashFamily` and guarded-`validHash` witness for `DNDK-GCM`**: shows that
two compressing `HashFamily`s `H_KC` and `H_ctx` satisfy BOTH the standalone `CMT1For` headline
AND the strictly length-guarded `hValidH` shape of `cmt4For_dndkWordCipher_of_indepSetups` (where
`validHash n dH` checks that the extracted `(kc, n₁, t)` fields satisfy `kc.length = n`,
`n₁.length = n`, and `t = []`, rejecting unguarded inputs). -/
theorem witness_cmt4For_dndkWordCipher_guardedValidH
    {H_KC H_ctx : List Bool → List Bool → List Bool}
    (hKC : HashFamily H_KC) (hH : HashFamily H_ctx) :
    let validKey : ℕ → List Bool → Bool := fun n k => k.length == n
    let validNonce : ℕ → List Bool → Bool := fun n nv => (dropDelimited nv).length == n
    CMT4For (encProd encBits encBits)
        (fun n => (ProbComp.eval (BitString.sampleList n)).bind fun kKC =>
          (ProbComp.eval (BitString.sampleList n)).map (kKC, ·))
        (fun _ p => dndkWordCipher (fun k _ => k)
          (fun k n₀ => H_KC p.1 (encProd encBits encBits (k, n₀)))
          trivialSplitTagAEAD (H_ctx p.2))
        validKey validNonce ∧
      CMT1For encBits (fun n => ProbComp.eval (BitString.sampleList n))
        (fun _ d => dndkWordCipher (fun k _ => k)
          (fun k n₀ => H_KC d (encProd encBits encBits (k, n₀)))
          trivialSplitTagAEAD (H_ctx d))
        validKey validNonce := by
  intro validKey validNonce
  let validHash : ℕ → List Bool → List Bool → Bool := fun n _ w =>
    let kc := undelimit w
    let r1 := dropDelimited w
    let n₁ := undelimit r1
    let r2 := dropDelimited r1
    let t := dropDelimited r2
    kc.length == n && n₁.length == n && t.isEmpty
  have hCR_H' : CollisionResistantForOn encBits
      (fun n => ProbComp.eval (BitString.sampleList n)) H_ctx validHash :=
    CollisionResistantForOn.mono hH.collisionResistant
      (Filter.Eventually.of_forall fun _ _ _ _ _ => rfl)
  have hCR_KC' : CollisionResistantForOn encBits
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
  have hKCEval : ComputableInPolyTime
      (fun x : KdfEvalInput (List Bool) => H_KC x.param (encProd encBits encBits (x.key, x.nonce)))
      (encKdfEvalInput (List Bool) encBits) encBits :=
    hKC.polyTime.comp (show ComputableInPolyTime
      (fun x : KdfEvalInput (List Bool) => (x.param, encProd encBits encBits (x.key, x.nonce)))
      (encKdfEvalInput (List Bool) encBits) (encProd encBits encBits) by realize_ppt)
  refine ⟨cmt4For_dndkWordCipher_of_indepSetups
      (encParamKC := encBits) (encParamH := encBits)
      (setupKC := BitString.sampleList) (setupH := BitString.sampleList)
      (deriveDK := fun _ _ k _ => k)
      (deriveKC := fun d k n₀ => H_KC d (encProd encBits encBits (k, n₀)))
      (inner := fun _ => trivialSplitTagAEAD) (H := H_ctx)
      (validKC := fun _ _ w => delimit (undelimit w) ++ dropDelimited w == w)
      (validHash := validHash) (validKey := validKey) (validNonce := validNonce)
      (by realize_ppt) (by realize_ppt) hCR_KC' hCR_H'
      (by realize_ppt) hKCEval (by realize_ppt [trivialSplitTagAEAD])
      (fun _ _ _ k nv _ _ => by
        simp [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append])
      (fun n dKC hdKC _ _ k nv ad c _ hn => by
        have hklen : dKC.length = n :=
          BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hdKC)
        simp only [validHash, encCtxInput_apply, encCtxInputFields, encProd_apply, encBits_apply,
          trivialSplitTagAEAD, undelimit_delimit_append, dropDelimited_delimit_append,
          hKC.length_eq, hklen, beq_iff_eq.mp hn, beq_self_eq_true, List.isEmpty_nil,
          Bool.and_self]),
    cmt1For_dndkWordCipher_of_hashFamily hKC⟩

/-! ### 6. Growing-parameter & exponential-`u` boundary witnesses (`AESGCMSIVEfficiency`) -/

private def echoNonceCipher (K : Type) :
    NonceCipher K (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt _ m _ _ := m
  decrypt _ c _ _ := some c

/-- **Positive growing-parameter witness for `isOraclePPTOn_mraeKdfReductionWord`**: instantiates
at `α = ℕ` (`encUnary`) with growing `keyCap n = n` and length-dependent domain checks. -/
theorem witness_isOraclePPTOn_mraeKdfReductionWord_growing
    {A : ℕ → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn encUnary encBool A) :
    IsOraclePPTOn encUnary encBool (fun n =>
      mraeKdfReductionWord (echoNonceCipher (List Bool))
        (fun m => m.length ≤ n) (fun nv => nv.length == n) n (A n)) :=
  isOraclePPTOn_mraeKdfReductionWord
    (fun _ => echoNonceCipher (List Bool)) (fun n m => m.length ≤ n) (fun n nv => nv.length == n)
    (fun n => n)
    (by realize_ppt [echoNonceCipher, encWordCipherInput])
    (by realize_ppt [echoNonceCipher, encWordCipherInput])
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hA

/-- **Positive growing-parameter witness for `isOraclePPTOn_mraeSingleNonceHybridWord`**:
instantiates at `α = ℕ` (`encUnary`) with growing schedule size `u n = n + 1`, growing key space
`K' n = BitString n` sampled via `ComputableInPolyTime.uniformBitString`, and growing nonce table
`nonces n i = List.replicate i.val true`. -/
theorem witness_isOraclePPTOn_mraeSingleNonceHybridWord_growing
    {A : ℕ → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn encUnary encBool A) :
    let nonces : ∀ n, Fin (n + 1) ↪ List Bool := fun n =>
      ⟨fun i => List.replicate i.val true, fun i j h =>
        Fin.ext (by simpa using congrArg List.length h)⟩
    IsOraclePPTOn encUnary encBool (fun n =>
      mraeSingleNonceHybridWord (echoNonceCipher (BitString n))
        (fun m => pure m) (fun m => m.length ≤ n) (fun nv => nv.length ≤ n)
        (nonces n) ⟨0, Nat.succ_pos n⟩ (fun l => l) (fun l => l) (A n)) := by
  intro nonces
  exact isOraclePPTOn_mraeSingleNonceHybridWord
    (u := fun n => n + 1) (K' := fun n => BitString n)
    (fun n => encBitString n) (fun n => ProbComp.uniform (BitString n))
    (by realize_ppt)
    ((by realize_ppt : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary).uniformBitString)
    (fun n => ProbComp.eval_uniform (BitString n))
    (fun n => echoNonceCipher (BitString n)) (fun _ m => pure m)
    (fun n m => m.length ≤ n) (fun n nv => nv.length ≤ n)
    nonces (fun n => ⟨0, Nat.succ_pos n⟩) (fun _ l => l) (fun _ l => l)
    ((by realize_ppt : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 < p.1 + 1 then List.replicate p.2 true else [])
      (encProd encUnary encUnary) encBits).of_enc_eq fun p => by
        dsimp only [nonces]; split_ifs <;> rfl)
    (by realize_ppt)
    (by realize_ppt [echoNonceCipher, encDepCipherInput])
    (by realize_ppt [echoNonceCipher, encDepCipherInput])
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hA

/-- **Negative/boundary check for eager-sampling `mraeSingleNonceHybrid`**: exponential
`u n = 2 ^ n` is neither unary polynomial-time (`hu` fails) nor admits an `IsPPTOn` eager uniform
key sampler over `Fin (2 ^ n) → Bool`. -/
theorem not_eagerUniformFinFun_two_pow :
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary ∧
      ¬ IsPPTOn encUnary (encFinFunSigma encUnary (fun n => 2 ^ n) fun _ => encBool)
        (fun n => (⟨n, ·⟩ : (Fin (2 ^ n) → Bool) → Σ k, Fin (2 ^ k) → Bool) <$>
          ProbComp.uniform (Fin (2 ^ n) → Bool)) := by
  constructor
  · intro h
    obtain ⟨c, d, hbd⟩ := h.polyBounded_length.exists_le
    obtain ⟨n, hn⟩ :=
      (show PolynomiallyBounded fun n => c * (n + 1) ^ d by fun_prop).eventually_lt_two_pow.exists
    have hle := hbd n
    simp only [encUnary_apply, List.length_replicate] at hle
    omega
  · intro h
    obtain ⟨c, d, hbd⟩ := h.length_le
    obtain ⟨n, hn⟩ :=
      (show PolynomiallyBounded fun n => c * (n + 1) ^ d by fun_prop).eventually_lt_two_pow.exists
    have hmem : (⟨n, fun _ => false⟩ : Σ k, Fin (2 ^ k) → Bool) ∈
        (ProbComp.eval ((⟨n, ·⟩ : (Fin (2 ^ n) → Bool) → Σ k, Fin (2 ^ k) → Bool) <$>
          ProbComp.uniform (Fin (2 ^ n) → Bool))).support := by
      simp [ProbComp.eval_map, ProbComp.eval_uniform]
    have hle := hbd n ⟨n, fun _ => false⟩ hmem
    have hlen : 2 ^ n ≤
        (encFinFunSigma encUnary (fun k => 2 ^ k) (fun _ => encBool)
          ⟨n, fun _ => false⟩).length := by
      simp only [encFinFunSigma, encSigma_apply, encFinFun_apply, List.length_append]
      have h1 : (List.ofFn (fun _ : Fin (2 ^ n) => false)).length ≤
          (encList encBool (List.ofFn (fun _ : Fin (2 ^ n) => false))).length :=
        length_le_length_encList encBool _
      rw [List.length_ofFn] at h1
      omega
    simp only [encUnary_apply, List.length_replicate] at hle
    omega

end CslibFrontierTests.Crypto.CommittingAEADLimits
