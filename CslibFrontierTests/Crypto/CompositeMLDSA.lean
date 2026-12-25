/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.CompositeSig
import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# Kernel-Checked RFC 10073 / RFC 10082 Vectors and Non-Vacuity Tests for Composite ML-DSA

Exercises `CslibFrontier.Crypto.Protocols.CompositeSig` as a downstream `module` client:

1. **Kernel-checked RFC 10073 & RFC 10082 test vectors (`decide +kernel`, zero `native_decide`):**
   * RFC 10073 Section 2.2 domain prefix bytes `"CompositeAlgorithmSignatures2025"` (32 bytes).
   * RFC 10073 Appendix D Message Representative (`M'`) examples for
     `id-MLDSA65-ECDSA-P256-SHA512` on `M = 00010203040506070809` with both empty context
     (matching RFC 10082 Section 3.3 CMS framing) and 8-byte context `0813061205162623`.
   * Context-length boundary: 255-byte context accepted, 256-byte context rejected (`none`).
   * RFC 10073 Appendix E `id-MLDSA44-Ed25519-SHA512` Ed25519 key derivation, composite component
     signing (`signEd25519Component`), verification (`Ed25519.verify`), cross-context rejection, and
     raw-message stripping rejection on `"The quick brown fox jumps over the lazy dog."`.
   * RFC 10073 Section 4 public-key, private-key, and signature serialization/deserialization
     length guards and Ed25519 algorithm-guard / `verifyMLDSAEd25519` boundary checks.
2. **Concrete non-vacuity witnesses for all reductions, counterexamples, and ROM bridge:**
   * Concrete `WordSignatureScheme` instantiations (`detEchoScheme`, `coinFlipScheme`,
     `altKeyScheme`) witnessing joint satisfiability of `IsDeterministicSign`, `signDistinctProb`,
     single-component malleation, and alternate-key verification.
   * Instantiations of all four defensive counterexamples:
     - Missing-domain-prefix stripping (`not_weakNonSeparableLeft_unprefixed`,
       `not_weakNonSeparableRight_unprefixed`).
     - RFC 10073 Section 9.2.2 single-component malleability pass-through
       (`not_sufCma_of_rightMalleable`).
     - RFC 10073 Section 9.2.2 randomized mix-and-match break (`not_sufCma_of_mixAndMatch`,
       concrete lower bound `1 / 4`).
     - Missing public-key-binding BUFF `CEO` break (`not_plainCeo_of_altKey`).
   * Instantiation of specialized uniform-message (no `aux`, no signing oracle) ROM BUFF
     non-resignability (`buff_uniform_nr_rom`, `succProbability_uniformNrRomGame_le`), a low-entropy
     message separation witness exceeding `(Q + 1) / 2 ^ n`, canonical public-key and secret-key
     framing regressions for `buffSign` / `buffVerifyWithDigest` / `buffVerify`, and typed ROM
     combiner completeness (`compositeROMScheme_correct`) pairing `SigmaProtocol.schnorrROMScheme`
     with RFC 10082 `cmsMessageRepresentative`.
-/

namespace CslibFrontierTests.Crypto.CompositeMLDSA

open Cslib Cslib.Crypto Cslib.Crypto.CompositeSig Cslib.Crypto.Protocols
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### RFC 10073 Appendix D Message Representative test vectors -/

private def rfc10073AppDMsg : List Byte := [
  0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
  0x08, 0x09]

private def rfc10073AppDCtx : List Byte := [
  0x08, 0x13, 0x06, 0x12, 0x05, 0x16, 0x26, 0x23]

private def rfc10073AppDMPrimeEmpty : List Byte := [
  0x43, 0x6f, 0x6d, 0x70, 0x6f, 0x73, 0x69, 0x74,
  0x65, 0x41, 0x6c, 0x67, 0x6f, 0x72, 0x69, 0x74,
  0x68, 0x6d, 0x53, 0x69, 0x67, 0x6e, 0x61, 0x74,
  0x75, 0x72, 0x65, 0x73, 0x32, 0x30, 0x32, 0x35,
  0x43, 0x4f, 0x4d, 0x50, 0x53, 0x49, 0x47, 0x2d,
  0x4d, 0x4c, 0x44, 0x53, 0x41, 0x36, 0x35, 0x2d,
  0x45, 0x43, 0x44, 0x53, 0x41, 0x2d, 0x50, 0x32,
  0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31,
  0x32, 0x00, 0x0f, 0x89, 0xee, 0x1f, 0xcb, 0x7b,
  0x0a, 0x4f, 0x78, 0x09, 0xd1, 0x26, 0x7a, 0x02,
  0x97, 0x19, 0x00, 0x4c, 0x5a, 0x5e, 0x5e, 0xc3,
  0x23, 0xa7, 0xc3, 0x52, 0x3a, 0x20, 0x97, 0x4f,
  0x9a, 0x3f, 0x20, 0x2f, 0x56, 0xfa, 0xdb, 0xa4,
  0xcd, 0x9e, 0x8d, 0x65, 0x4a, 0xb9, 0xf2, 0xe9,
  0x6d, 0xc5, 0xc7, 0x95, 0xea, 0x17, 0x6f, 0xa2,
  0x0e, 0xde, 0x8d, 0x85, 0x4c, 0x34, 0x2f, 0x90,
  0x35, 0x33]

private def rfc10073AppDMPrimeWithCtx : List Byte := [
  0x43, 0x6f, 0x6d, 0x70, 0x6f, 0x73, 0x69, 0x74,
  0x65, 0x41, 0x6c, 0x67, 0x6f, 0x72, 0x69, 0x74,
  0x68, 0x6d, 0x53, 0x69, 0x67, 0x6e, 0x61, 0x74,
  0x75, 0x72, 0x65, 0x73, 0x32, 0x30, 0x32, 0x35,
  0x43, 0x4f, 0x4d, 0x50, 0x53, 0x49, 0x47, 0x2d,
  0x4d, 0x4c, 0x44, 0x53, 0x41, 0x36, 0x35, 0x2d,
  0x45, 0x43, 0x44, 0x53, 0x41, 0x2d, 0x50, 0x32,
  0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31,
  0x32, 0x08, 0x08, 0x13, 0x06, 0x12, 0x05, 0x16,
  0x26, 0x23, 0x0f, 0x89, 0xee, 0x1f, 0xcb, 0x7b,
  0x0a, 0x4f, 0x78, 0x09, 0xd1, 0x26, 0x7a, 0x02,
  0x97, 0x19, 0x00, 0x4c, 0x5a, 0x5e, 0x5e, 0xc3,
  0x23, 0xa7, 0xc3, 0x52, 0x3a, 0x20, 0x97, 0x4f,
  0x9a, 0x3f, 0x20, 0x2f, 0x56, 0xfa, 0xdb, 0xa4,
  0xcd, 0x9e, 0x8d, 0x65, 0x4a, 0xb9, 0xf2, 0xe9,
  0x6d, 0xc5, 0xc7, 0x95, 0xea, 0x17, 0x6f, 0xa2,
  0x0e, 0xde, 0x8d, 0x85, 0x4c, 0x34, 0x2f, 0x90,
  0x35, 0x33]

/-- RFC 10073 Section 2.2: exact 32-byte ASCII domain prefix. -/
theorem rfc10073_prefix_vector :
    compositePrefix = rfc10073AppDMPrimeEmpty.take 32 := by
  decide +kernel

/-- RFC 10073 Appendix D Example 1 (empty context): `M'` for `id-MLDSA65-ECDSA-P256-SHA512`. -/
theorem rfc10073_appD_empty_ctx_vector :
    messageRepresentative .mlDSA65ECDSAP256SHA512 [] rfc10073AppDMsg =
      some rfc10073AppDMPrimeEmpty := by
  decide +kernel

/-- RFC 10082 Section 3.3 CMS framing coincides with RFC 10073 empty-context framing. -/
theorem rfc10082_cms_empty_ctx_vector :
    cmsMessageRepresentative .mlDSA65ECDSAP256SHA512 rfc10073AppDMsg =
      rfc10073AppDMPrimeEmpty := by
  decide +kernel

/-- RFC 10073 Appendix D Example 2 (8-byte context): `M'` for `id-MLDSA65-ECDSA-P256-SHA512`. -/
theorem rfc10073_appD_with_ctx_vector :
    messageRepresentative .mlDSA65ECDSAP256SHA512 rfc10073AppDCtx rfc10073AppDMsg =
      some rfc10073AppDMPrimeWithCtx := by
  decide +kernel

/-- RFC 10073 Section 2.2 context length guard: 255 bytes accepted, 256 bytes rejected. -/
theorem rfc10073_ctx_length_boundary :
    (messageRepresentativeFromDigest .mlDSA65Ed25519SHA512 (List.replicate 255 0) []).isSome =
      true ∧
    messageRepresentativeFromDigest .mlDSA65Ed25519SHA512 (List.replicate 256 0) [] = none := by
  decide +kernel

/-! ### RFC 10073 Appendix E `id-MLDSA44-Ed25519-SHA512` Ed25519 component vectors -/

private def rfc10073AppEMsg : List Byte :=
  asciiBytes "The quick brown fox jumps over the lazy dog."

private def rfc10073AppECtx : List Byte :=
  asciiBytes "The lethargic, colorless dog sat beneath the energetic, stationary fox."

private def rfc10073AppEEd25519Sk : List Byte := [
  0x5b, 0xea, 0x6c, 0x24, 0x54, 0x61, 0x7b, 0xfb,
  0x48, 0x47, 0x9e, 0xb8, 0xb1, 0x3b, 0x71, 0x1a,
  0x98, 0x11, 0x6b, 0x73, 0xf7, 0xec, 0xac, 0x30,
  0xfa, 0xf1, 0xdd, 0x9b, 0x4f, 0xa1, 0x7d, 0x68]

private def rfc10073AppEEd25519Pk : List Byte := [
  0xcc, 0x10, 0x46, 0xb2, 0xa7, 0x78, 0x87, 0x81,
  0x82, 0x64, 0x0a, 0xa2, 0x3a, 0x25, 0x8f, 0x91,
  0x10, 0x95, 0x02, 0x18, 0xa6, 0xd0, 0xb3, 0x1e,
  0x3a, 0xb4, 0x91, 0x55, 0x68, 0xba, 0xde, 0x5a]

private def rfc10073AppEEd25519SigEmpty : List Byte := [
  0x38, 0xa7, 0xa6, 0x69, 0x54, 0xe1, 0xfd, 0xa8,
  0x08, 0x21, 0x3a, 0x91, 0xb1, 0x98, 0x2c, 0x12,
  0xe9, 0xd4, 0x94, 0x68, 0x66, 0xf0, 0xc5, 0x68,
  0x42, 0x5c, 0x14, 0xb0, 0x4a, 0xdc, 0xa4, 0xa4,
  0xd2, 0x87, 0x99, 0x14, 0xe6, 0x72, 0x60, 0xf4,
  0x6a, 0xcf, 0xfb, 0x70, 0x16, 0x8a, 0xb0, 0x2b,
  0xb2, 0x53, 0xa8, 0x73, 0x88, 0xb6, 0x26, 0xaa,
  0xa4, 0x6c, 0x83, 0xc4, 0xd8, 0x29, 0x94, 0x0d]

private def rfc10073AppEEd25519SigWithCtx : List Byte := [
  0xf9, 0xf2, 0x1c, 0x2e, 0x07, 0x68, 0x49, 0x97,
  0xb0, 0xf3, 0xcd, 0xed, 0x82, 0x4b, 0x1b, 0x49,
  0xea, 0xf3, 0xc8, 0x2f, 0x2b, 0x9e, 0xe8, 0x40,
  0xbc, 0x59, 0x68, 0x3b, 0x12, 0x87, 0x12, 0x32,
  0x6a, 0x95, 0x19, 0xd1, 0x8f, 0xa2, 0xc6, 0xb2,
  0x87, 0x97, 0xc5, 0x14, 0x29, 0x98, 0x9e, 0xb3,
  0x11, 0x24, 0xa1, 0x11, 0xfd, 0x55, 0x50, 0x2f,
  0x26, 0xa7, 0x10, 0x4d, 0xf4, 0xfc, 0xa9, 0x00]

/-- RFC 10073 Appendix E (`id-MLDSA44-Ed25519-SHA512`): Ed25519 public key derivation. -/
theorem rfc10073_appE_ed25519_keygen_vector :
    Ed25519.keygen rfc10073AppEEd25519Sk = rfc10073AppEEd25519Pk := by
  decide +kernel

/-- RFC 10073 Appendix E (`id-MLDSA44-Ed25519-SHA512`, empty `ctx`): exact Ed25519 component
signature over `M'`. -/
theorem rfc10073_appE_ed25519_sign_empty_ctx_vector :
    signEd25519Component .mlDSA44Ed25519SHA512 rfc10073AppEEd25519Sk rfc10073AppEMsg [] =
      some rfc10073AppEEd25519SigEmpty := by
  decide +kernel

/-- RFC 10073 Appendix E (`id-MLDSA44-Ed25519-SHA512`, 71-byte `ctx`): exact Ed25519 component
signature over `M'`. -/
theorem rfc10073_appE_ed25519_sign_with_ctx_vector :
    signEd25519Component .mlDSA44Ed25519SHA512 rfc10073AppEEd25519Sk rfc10073AppEMsg
        rfc10073AppECtx =
      some rfc10073AppEEd25519SigWithCtx := by
  decide +kernel

/-- RFC 10073 Appendix E Ed25519 verification accepts on the framed `M'`, rejects on the raw
unframed message (anti-stripping), and rejects cross-context replay. -/
theorem rfc10073_appE_ed25519_verify_and_domain_sep :
    Ed25519.verify rfc10073AppEEd25519Pk
      (cmsMessageRepresentative .mlDSA44Ed25519SHA512 rfc10073AppEMsg)
      rfc10073AppEEd25519SigEmpty = true ∧
    Ed25519.verify rfc10073AppEEd25519Pk rfc10073AppEMsg rfc10073AppEEd25519SigEmpty = false ∧
    Ed25519.verify rfc10073AppEEd25519Pk
      (cmsMessageRepresentative .mlDSA44Ed25519SHA512 rfc10073AppEMsg)
      rfc10073AppEEd25519SigWithCtx = false := by
  decide +kernel

/-- RFC 10073 Section 4 serialization/deserialization guards for `id-MLDSA44-Ed25519-SHA512`
and `id-MLDSA65-Ed25519-SHA512`, including private-key 32-byte seed splitting. -/
theorem rfc10073_serialization_guards :
    deserializePublicKey .mlDSA44Ed25519SHA512 (List.replicate 1311 0) = none ∧
    deserializeSignatureValue .mlDSA44Ed25519SHA512 (List.replicate 2419 0) = none ∧
    (deserializePublicKey .mlDSA65Ed25519SHA512
      (serializePublicKey (List.replicate 1952 0) rfc10073AppEEd25519Pk)).isSome = true ∧
    (deserializeSignatureValue .mlDSA65Ed25519SHA512
      (serializeSignatureValue (List.replicate 3309 0) rfc10073AppEEd25519SigEmpty)).isSome =
      true ∧
    deserializePrivateKey (List.replicate 31 0) = none ∧
    deserializePrivateKey (serializePrivateKey (List.replicate 32 0x42) rfc10073AppEEd25519Sk) =
      some (List.replicate 32 0x42, rfc10073AppEEd25519Sk) := by
  decide +kernel

/-- Algorithm-family and boundary checks for `signEd25519Component` and `verifyMLDSAEd25519`:
non-Ed25519 algorithms and oversized contexts return `none`, and malformed key/signature lengths
return `some false`. -/
theorem rfc10073_ed25519_algorithm_and_verify_guards :
    signEd25519Component .mlDSA44ECDSAP256SHA256 rfc10073AppEEd25519Sk rfc10073AppEMsg [] = none ∧
    verifyMLDSAEd25519 .mlDSA44ECDSAP256SHA256 [] rfc10073AppEMsg [] [] = none ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 [] rfc10073AppEMsg [] (List.replicate 256 0) = none ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 (List.replicate 10 0) rfc10073AppEMsg
      (List.replicate 10 0) [] = some false := by
  decide +kernel

/-! ### Concrete non-vacuity witnesses for L2/L3 reductions and counterexamples -/

/-- Minimal deterministic `WordSignatureScheme` (used for non-vacuity and counterexample
witnesses). -/
private noncomputable def detEchoScheme : WordSignatureScheme where
  keyGen _ := pure ([false], [true])
  sign _ msg := pure msg
  verify pk msg sig := pk == [false] && sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by fun_prop
  verify_sign _ pk sk hkeys msg sig hsig := by
    obtain ⟨rfl, rfl⟩ : pk = [false] ∧ sk = [true] := by simpa using hkeys
    obtain rfl : sig = msg := by simpa using hsig
    simp

/-- `detEchoScheme` satisfies `IsDeterministicSign`. -/
private theorem isDeterministicSign_detEchoScheme : IsDeterministicSign detEchoScheme := by
  intro _ msg σ₁ σ₂ h₁ h₂
  have e₁ : σ₁ = msg := by simpa [detEchoScheme] using h₁
  have e₂ : σ₂ = msg := by simpa [detEchoScheme] using h₂
  exact e₁.trans e₂.symm

/-- Minimal randomized / malleable `WordSignatureScheme`: signs every message with a uniform random
1-bit signature `[false]` or `[true]`. -/
private noncomputable def coinFlipScheme : WordSignatureScheme where
  keyGen _ := pure ([false], [true])
  sign _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  verify pk _ sig := pk == [false] && (sig == [false] || sig == [true])
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by fun_prop
  verify_sign _ pk sk hkeys _ sig hsig := by
    obtain ⟨rfl, rfl⟩ : pk = [false] ∧ sk = [true] := by simpa using hkeys
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hsig
    obtain ⟨b, _, rfl⟩ := hsig
    cases b <;> rfl

/-- Two independent signatures from `coinFlipScheme` differ with probability `1 / 2`. -/
private theorem half_le_signDistinctProb_coinFlip (sk msg : List Bool) :
    (1 / 2 : ℝ≥0) ≤ signDistinctProb coinFlipScheme sk msg := by
  rw [signDistinctProb, Game.le_succProbability_iff_le_apply_true]
  simp only [coinFlipScheme, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, PMF.pure_apply, one_div,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  simp only [ne_eq, List.cons.injEq, and_true, not_true_eq_false, decide_false, Bool.true_eq_false,
    ↓reduceIte, mul_zero, zero_add, not_false_eq_true, decide_true, mul_one,
    Bool.false_eq_true, add_zero]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Minimal `WordSignatureScheme` whose verifier accepts an alternate public key `[true]` in
addition to the honest key `[false]`. -/
private noncomputable def altKeyScheme : WordSignatureScheme where
  keyGen _ := pure ([false], [true])
  sign _ msg := pure msg
  verify pk msg sig := (pk == [false] || pk == [true]) && sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by fun_prop
  verify_sign _ pk sk hkeys msg sig hsig := by
    obtain ⟨rfl, rfl⟩ : pk = [false] ∧ sk = [true] := by simpa using hkeys
    obtain rfl : sig = msg := by simpa using hsig
    simp

/-- **Non-vacuity check 1 (missing-domain-prefix stripping counterexample):** instantiates both
left and right stripping refutations on concrete deterministic schemes. -/
theorem nonvacuity_missing_prefix_stripping :
    ¬ WeakNonSeparableLeft detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash ∧
    ¬ WeakNonSeparableRight detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash :=
  ⟨not_weakNonSeparableLeft_unprefixed detEchoScheme detEchoScheme,
   not_weakNonSeparableRight_unprefixed detEchoScheme detEchoScheme⟩

/-- **Non-vacuity check 2 (RFC 10073 §9.2.2 single-component malleability counterexample):**
pairing deterministic `detEchoScheme` with malleable `coinFlipScheme` breaks composite `SUFCMA`. -/
theorem nonvacuity_malleable_right_not_sufCma :
    ¬ (compositeScheme detEchoScheme coinFlipScheme rawMsgHash
        (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash).SUFCMA := by
  refine not_sufCma_of_rightMalleable detEchoScheme coinFlipScheme rawMsgHash
    (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash
    (malleate := fun _ _ σ => [!σ.headD false]) ?_ ?_
  · ppt
  · intro _ pk₂ sk₂ hkeys _ σ₂ hσ₂
    obtain ⟨rfl, rfl⟩ : pk₂ = [false] ∧ sk₂ = [true] := by simpa [coinFlipScheme] using hkeys
    simp only [coinFlipScheme, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hσ₂
    obtain ⟨b, _, rfl⟩ := hσ₂
    cases b <;> simp [coinFlipScheme]

/-- **Non-vacuity check 3 (RFC 10073 §9.2.2 randomized mix-and-match counterexample):** pairing
two randomized `coinFlipScheme` components breaks composite `SUFCMA` via 2-query mix-and-match. -/
theorem nonvacuity_mixAndMatch_not_sufCma :
    ¬ (compositeScheme coinFlipScheme coinFlipScheme rawMsgHash
        (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash).SUFCMA :=
  not_sufCma_of_mixAndMatch coinFlipScheme coinFlipScheme rawMsgHash
    (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash
    (p₁ := 1 / 2) (p₂ := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ sk₁ _ _ _ => half_le_signDistinctProb_coinFlip sk₁ _)
    (fun _ _ sk₂ _ _ _ => half_le_signDistinctProb_coinFlip sk₂ _)

/-- **Non-vacuity check 4 (missing public-key-binding BUFF `CEO` counterexample):** omitting
public-key binding breaks `PlainCompositeCEO` on `altKeyScheme` paired with `detEchoScheme`. -/
theorem nonvacuity_missing_pk_binding_not_ceo :
    ¬ PlainCompositeCEO altKeyScheme detEchoScheme rawMsgHash
        (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash := by
  refine not_plainCeo_of_altKey altKeyScheme detEchoScheme rawMsgHash
    (domainTagBits .mlDSA65Ed25519SHA512 []) computableInPolyTime_rawMsgHash
    (altPK₁ := fun pk => [!pk.headD false]) ?_ ?_
  · ppt
  · intro _ pk₁ sk₁ hkeys
    obtain ⟨rfl, rfl⟩ : pk₁ = [false] ∧ sk₁ = [true] := by simpa [altKeyScheme] using hkeys
    refine ⟨by decide, fun msg σ₁ hv => ?_⟩
    simpa [altKeyScheme] using hv

/-- **Non-vacuity check 5 (specialized uniform-message ROM BUFF non-resignability & deterministic
witness):** instantiates `buff_uniform_nr_rom` (uniform `mStar ← {0, 1}^n`, no `aux`, no signing
oracle) on concrete `WordSignatureScheme` components and confirms `IsDeterministicSign` is jointly
satisfiable. -/
theorem nonvacuity_buff_uniform_nr_rom_and_det :
    BuffUniformNRROM detEchoScheme detEchoScheme (domainTagBits .mlDSA65Ed25519SHA512 []) ∧
    IsDeterministicSign detEchoScheme :=
  ⟨buff_uniform_nr_rom detEchoScheme detEchoScheme (domainTagBits .mlDSA65Ed25519SHA512 []),
   isDeterministicSign_detEchoScheme⟩

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Non-vacuity check 6 (typed ROM combiner bridge with `SigmaProtocol.schnorrROMScheme`):**
combining two `schnorrROMScheme` instances over `ZMod 7` with RFC 10082 `cmsMessageRepresentative`
preserves full `ROMSignature.Scheme.Correct` completeness. -/
theorem nonvacuity_compositeROMScheme_schnorr_correct :
    (compositeROMScheme (cmsMessageRepresentative .mlDSA65Ed25519SHA512)
      (SigmaProtocol.schnorrROMScheme (M := List Byte) (Function.Embedding.refl (ZMod 7))
        (1 : ZMod 7))
      (SigmaProtocol.schnorrROMScheme (M := List Byte) (Function.Embedding.refl (ZMod 7))
        (1 : ZMod 7))).Correct :=
  compositeROMScheme_correct (cmsMessageRepresentative .mlDSA65Ed25519SHA512)
    (SigmaProtocol.schnorrROMScheme_correct (M := List Byte)
      (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7))
    (SigmaProtocol.schnorrROMScheme_correct (M := List Byte)
      (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7))

/-! ### Negative non-vacuity witnesses for all security games -/

private def constZeroHash (_ _ : List Bool) : List Bool := []

private def ceoBrokenAdv : BuffCeoAdversary := fun _ _ =>
  pure ⟨[], encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩, encBuffPK ⟨[true], [false]⟩⟩

private def deoBrokenAdv : BuffDeoAdversary := fun _ _ =>
  pure ⟨[], [true], encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩, encBuffPK ⟨[true], [false]⟩⟩

private def mbsBrokenAdv : BuffMbsAdversary := fun _ _ =>
  pure ⟨encBuffPK ⟨[false], [false]⟩, encBuffPK ⟨[false], [false]⟩, [], [true],
    encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩⟩

private def nrZeroBitAdv : NRAdversary := fun _ _ =>
  pure (encBuffPK ⟨[true], [false]⟩, encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩)

private def crossAlgBrokenAdv : Forger := fun _ _ =>
  pure ([], domainTagBits .mlDSA65Ed25519SHA512 [])

private def freshBrokenAdv : Forger := fun _ _ =>
  pure ([], [])

/-- Negative witness showing `ceoGame` is winnable with probability `1` when `H` is constant. -/
theorem negative_witness_ceoGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (ceoGame altKeyScheme detEchoScheme constZeroHash [] ceoBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (ceoGame altKeyScheme detEchoScheme constZeroHash [] ceoBrokenAdv n) = PMF.pure true := by
    have hne : (encBuffPK ⟨[true], [false]⟩ != encBuffPK ⟨[false], [false]⟩) = true := by
      decide
    simp only [ceoGame, ceoBrokenAdv, buffKeyGen, altKeyScheme, detEchoScheme, constZeroHash,
      buffVerify, buffVerifyWithDigest, OracleComp.interpret_pure, StateT.run_pure,
      buffPKDecoder.decode_enc, buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc, hne,
      List.append_nil, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `deoGame` is winnable with probability `1` when `H` is constant. -/
theorem negative_witness_deoGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (deoGame altKeyScheme detEchoScheme constZeroHash [] deoBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (deoGame altKeyScheme detEchoScheme constZeroHash [] deoBrokenAdv n) = PMF.pure true := by
    have hne : (encBuffPK ⟨[true], [false]⟩ != encBuffPK ⟨[false], [false]⟩) = true := by
      decide
    simp only [deoGame, deoBrokenAdv, buffKeyGen, altKeyScheme, detEchoScheme, constZeroHash,
      buffVerify, buffVerifyWithDigest, OracleComp.interpret_pure, StateT.run_pure,
      buffPKDecoder.decode_enc, buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc, hne,
      List.append_nil, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `mbsGame` is winnable with probability `1` when `H` is constant. -/
theorem negative_witness_mbsGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (mbsGame detEchoScheme detEchoScheme constZeroHash [] mbsBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (mbsGame detEchoScheme detEchoScheme constZeroHash [] mbsBrokenAdv n) = PMF.pure true := by
    have hne : (([] : List Bool) != [true]) = true := by decide
    simp only [mbsGame, mbsBrokenAdv, detEchoScheme, constZeroHash, buffVerify,
      buffVerifyWithDigest, buffPKDecoder.decode_enc, buffSigDecoder.decode_enc,
      compositeSigDecoder.decode_enc, hne, List.append_nil, beq_self_eq_true, Bool.and_self,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `uniformNrRomGame` is non-vacuously winnable with probability `1` at
the `n = 0` (0-bit message and digest) boundary. -/
theorem negative_witness_uniformNrRomGame :
    Game.succProbability (ProbComp.eval
      (uniformNrRomGame altKeyScheme detEchoScheme [] nrZeroBitAdv 0)) = 1 := by
  have heval : ProbComp.eval
      (uniformNrRomGame altKeyScheme detEchoScheme [] nrZeroBitAdv 0) = PMF.pure true := by
    have hpkne : (encBuffPK ⟨[true], [false]⟩ != encBuffPK ⟨[false], [false]⟩) = true := by
      decide
    have hne : (buffInput (encBuffPK ⟨[true], [false]⟩) [] ==
        buffInput (encBuffPK ⟨[false], [false]⟩) []) = false := by
      decide
    simp only [uniformNrRomGame, nrZeroBitAdv, buffKeyGen, altKeyScheme, detEchoScheme,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList_zero, PMF.pure_bind]
    simp only [nrRoOracle, StateT.run, List.lookup, hne, hpkne, buffVerifyWithDigest,
      buffPKDecoder.decode_enc, buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc,
      List.nil_append, beq_self_eq_true, Bool.or_true, Bool.and_self, Bool.true_and,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      BitString.uniformList_zero, PMF.pure_bind]
  rw [heval]
  simp [Game.succProbability]

/-- One-query certified `IsOraclePPT` adversary guessing `mStar = List.replicate n false`, querying
`RO(buffInput pk' (List.replicate n false))`, and re-signing under `pk' = ⟨[true], [false]⟩`. -/
private def nrAllZeroGuessAdv : NRAdversary := fun n _ => do
  let h' ← List.take n <$>
    ProbOracleComp.query ((), buffInput (encBuffPK ⟨[true], [false]⟩) (List.replicate n false))
  return (encBuffPK ⟨[true], [false]⟩, encBuffSig ⟨encCompositeSig ⟨h', h'⟩, h'⟩)

private theorem isOraclePPT_nrAllZeroGuessAdv :
    IsOraclePPT (encProd encBits encBits) nrAllZeroGuessAdv := by
  realize_ppt [nrAllZeroGuessAdv, buffInput]

private theorem isQueryBounded_nrAllZeroGuessAdv (n : ℕ) (aux : List Bool) :
    (nrAllZeroGuessAdv n aux).IsQueryBounded 1 :=
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
    fun _ => .pure _ 0

/-- Generalized `k`-bit min-entropy variant of `uniformNrRomGame` (`mStar = 0^{n-k} ++ r` for
uniform `r ← {0, 1}^k`, coinciding with `uniformNrRomGame` when `k = n`). -/
private noncomputable def lowEntropyNrRomGame (adversary : NRAdversary) (n k : ℕ) :
    ProbComp Bool := do
  let (pk, sk) ← buffKeyGen altKeyScheme detEchoScheme n
  let skRec := buffSKDecoder.decode sk
  let r ← BitString.sampleList k
  let mStar := List.replicate (n - k) false ++ r
  let hStar ← BitString.sampleList n
  let σ₁ ← altKeyScheme.sign skRec.pqSK hStar
  let σ₂ ← detEchoScheme.sign skRec.tradSK hStar
  let sigStar := encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩
  let qStar := buffInput pk mStar
  let ((pk', sig'), cache) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) (nrRoOracle n))
    (adversary n (encProd encBits encBits (pk, sigStar)))).run [(qStar, hStar)]
  let (h', _) ← (nrRoOracle n ((), buffInput pk' mStar)).run cache
  return (pk' != pk) && buffVerifyWithDigest altKeyScheme detEchoScheme [] pk' h' sig'

private theorem pow_half_le_succProbability_lowEntropyNrRomGame {n k : ℕ} (hk : k ≤ n) :
    ((1 / 2 : ℝ≥0) ^ k) ≤
      Game.succProbability (ProbComp.eval (lowEntropyNrRomGame nrAllZeroGuessAdv n k)) := by
  rw [Game.le_succProbability_iff_le_apply_true]
  have hpkne : (encBuffPK ⟨[true], [false]⟩ != encBuffPK ⟨[false], [false]⟩) = true := by decide
  have hqne : (buffInput (encBuffPK ⟨[true], [false]⟩) (List.replicate n false) ==
      buffInput (encBuffPK ⟨[false], [false]⟩) (List.replicate n false)) = false :=
    beq_false_of_ne fun h => by
      have hpk := encBuffPK.injective (buffInput_injective h).1
      cases hpk
  simp only [lowEntropyNrRomGame, nrAllZeroGuessAdv, buffKeyGen,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList]
  dsimp only [altKeyScheme, detEchoScheme]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (List.replicate k false))
  have hm : List.replicate (n - k) false ++ List.replicate k false = List.replicate n false := by
    rw [← List.replicate_add, Nat.sub_add_cancel hk]
  rw [hm, show ((BitString.uniformList n).bind _) = PMF.pure true from by
    refine PMF.bind_eq_pure_of_forall_mem_support fun hStar _ => ?_
    simp only [StateT.run, nrRoOracle, List.lookup, hqne, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun h' hh' => ?_
    have htake : h'.take n = h' :=
      List.take_of_length_le (BitString.length_of_mem_support_uniformList hh').le
    simp only [htake, hpkne, buffVerifyWithDigest, buffPKDecoder.decode_enc,
      buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc, List.nil_append,
      beq_self_eq_true, Bool.or_true, Bool.true_and, ProbComp.eval_pure,
      PMF.pure_bind], BitString.uniformList_apply]
  simp [ENNReal.coe_pow, one_div]

/-- Positive quantitative witness instantiating `succProbability_uniformNrRomGame_le` at `n = 4`,
`Q = 1` on the certified `IsOraclePPT` 1-query adversary `nrAllZeroGuessAdv`, yielding the
non-trivial concrete upper bound `≤ 1 / 8 < 1`. -/
theorem nonvacuity_succProbability_uniformNrRomGame_le_q1 :
    IsOraclePPT (encProd encBits encBits) nrAllZeroGuessAdv ∧
    Game.succProbability
        (ProbComp.eval (uniformNrRomGame altKeyScheme detEchoScheme [] nrAllZeroGuessAdv 4)) ≤
      1 / 8 := by
  refine ⟨isOraclePPT_nrAllZeroGuessAdv, ?_⟩
  refine (succProbability_uniformNrRomGame_le altKeyScheme detEchoScheme []
    nrAllZeroGuessAdv 4 1 fun _ _ _ _ _ _ _ _ _ => isQueryBounded_nrAllZeroGuessAdv 4 _).trans ?_
  norm_num

/-- Non-trivial `n > 0` (`n = 1`) attack witness on `uniformNrRomGame` achieving success
probability at least `1 / 2` with `Q = 1` random-oracle query. -/
theorem positive_param_attack_uniformNrRomGame :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability (ProbComp.eval
      (uniformNrRomGame altKeyScheme detEchoScheme [] nrAllZeroGuessAdv 1)) := by
  have heq : lowEntropyNrRomGame nrAllZeroGuessAdv 1 1 =
      uniformNrRomGame altKeyScheme detEchoScheme [] nrAllZeroGuessAdv 1 := by
    simp [lowEntropyNrRomGame, uniformNrRomGame]
  simpa only [pow_one, heq] using pow_half_le_succProbability_lowEntropyNrRomGame (le_refl 1)

/-- Separation witness between `uniformNrRomGame` and general min-entropy `NR`: at `n = 4` with
`k = 2`-bit min-entropy (`mStar = [false, false] ++ r`), the 1-query `IsOraclePPT` adversary
`nrAllZeroGuessAdv` wins with probability at least `1 / 4`, strictly exceeding the uniform-message
bound `(Q + 1) / 2 ^ n = 2 / 16 = 1 / 8`. -/
theorem separation_lowEntropy_exceeds_uniformNrRom_bound :
    (((1 + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ 4) < 1 / 4) ∧
    (1 / 4 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval (lowEntropyNrRomGame nrAllZeroGuessAdv 4 2)) := by
  refine ⟨by norm_num, ?_⟩
  simpa only [show ((1 / 2 : ℝ≥0) ^ 2) = 1 / 4 by norm_num] using
    pow_half_le_succProbability_lowEntropyNrRomGame (by decide : 2 ≤ 4)

/-- Negative witness showing `crossAlgStripLeftGame` is winnable with probability `1` on a
trivially forgeable left component. -/
theorem negative_witness_crossAlgStripLeftGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (crossAlgStripLeftGame detEchoScheme detEchoScheme rawMsgHash
        .mlDSA44Ed25519SHA512 .mlDSA65Ed25519SHA512 [] []
        computableInPolyTime_rawMsgHash crossAlgBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (crossAlgStripLeftGame detEchoScheme detEchoScheme rawMsgHash
        .mlDSA44Ed25519SHA512 .mlDSA65Ed25519SHA512 [] []
        computableInPolyTime_rawMsgHash crossAlgBrokenAdv n) = PMF.pure true := by
    simp only [crossAlgStripLeftGame, crossAlgBrokenAdv, compositeScheme, compositeKeyGen,
      detEchoScheme, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      compositePKDecoder.decode_enc, List.append_nil, beq_self_eq_true, Bool.and_self,
      PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `crossAlgStripRightGame` is winnable with probability `1` on a
trivially forgeable right component. -/
theorem negative_witness_crossAlgStripRightGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (crossAlgStripRightGame detEchoScheme detEchoScheme rawMsgHash
        .mlDSA44Ed25519SHA512 .mlDSA65Ed25519SHA512 [] []
        computableInPolyTime_rawMsgHash crossAlgBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (crossAlgStripRightGame detEchoScheme detEchoScheme rawMsgHash
        .mlDSA44Ed25519SHA512 .mlDSA65Ed25519SHA512 [] []
        computableInPolyTime_rawMsgHash crossAlgBrokenAdv n) = PMF.pure true := by
    simp only [crossAlgStripRightGame, crossAlgBrokenAdv, compositeScheme, compositeKeyGen,
      detEchoScheme, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      compositePKDecoder.decode_enc, List.append_nil, beq_self_eq_true, Bool.and_self,
      PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `freshStripLeftGame` is winnable with probability `1` on a trivially
forgeable left component. -/
theorem negative_witness_freshStripLeftGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (freshStripLeftGame detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash freshBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (freshStripLeftGame detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash freshBrokenAdv n) = PMF.pure true := by
    simp only [freshStripLeftGame, freshBrokenAdv, compositeScheme, compositeKeyGen, detEchoScheme,
      framedRep, rawMsgHash, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      compositePKDecoder.decode_enc, List.contains_nil, Bool.not_false, List.append_nil,
      beq_self_eq_true, Bool.and_self, PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Negative witness showing `freshStripRightGame` is winnable with probability `1` on a trivially
forgeable right component. -/
theorem negative_witness_freshStripRightGame (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (freshStripRightGame detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash freshBrokenAdv n)) = 1 := by
  have heval : ProbComp.eval
      (freshStripRightGame detEchoScheme detEchoScheme rawMsgHash []
        computableInPolyTime_rawMsgHash freshBrokenAdv n) = PMF.pure true := by
    simp only [freshStripRightGame, freshBrokenAdv, compositeScheme, compositeKeyGen, detEchoScheme,
      framedRep, rawMsgHash, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
      compositePKDecoder.decode_enc, List.contains_nil, Bool.not_false, List.append_nil,
      beq_self_eq_true, Bool.and_self, PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-! ### Canonical public-key and secret-key framing regressions for BUFF -/

/-- Minimal deterministic `WordSignatureScheme` whose honest keys are `([], [])`, used to separate
canonical `encBuffPK ⟨[], []⟩` / `encBuffSK ⟨[], [], [], []⟩` from malformed short words. -/
private noncomputable def zeroKeyEchoScheme : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify pk msg sig := pk == [] && sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by fun_prop
  verify_sign _ pk sk hkeys msg sig hsig := by
    obtain ⟨rfl, rfl⟩ : pk = [] ∧ sk = [] := by simpa using hkeys
    obtain rfl : sig = msg := by simpa using hsig
    simp

/-- Non-canonical prefix of `encBuffPK ⟨pqPK, []⟩` obtained by omitting the trailing `false`
delimiter bit. -/
private def unframedBuffPK (pqPK : List Bool) : List Bool :=
  pqPK.flatMap fun b => [true, b]

private theorem unframedBuffPK_ne_encBuffPK (pqPK : List Bool) (r : BuffPK) :
    unframedBuffPK pqPK ≠ encBuffPK r := by
  simp only [encBuffPK_apply, encProd_apply, encBits_apply]
  obtain ⟨a, b⟩ := r
  dsimp only
  induction a generalizing pqPK with
  | nil =>
    cases pqPK <;> simp [unframedBuffPK, delimit]
  | cons x xs ih =>
    cases pqPK with
    | nil => simp [unframedBuffPK, delimit]
    | cons y ys =>
      simp only [unframedBuffPK, List.flatMap_cons, List.cons_append, List.nil_append,
        delimit, ne_eq, List.cons.injEq, true_and, not_and]
      intro _
      exact ih ys

/-- Positive BUFF canonical key-framing regression across edge cases (`n = 0`, `n = 1`, empty and
non-empty messages): canonically framed `encBuffSK` signs to a canonical signature accepted by
`buffVerify` under `encBuffPK`. -/
theorem buff_canonical_sign_and_verify_positive :
    let sig0 := encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩
    let pk1 := encBuffPK ⟨[false], [false]⟩
    let sk1 := encBuffSK ⟨[true], [true], [false], [false]⟩
    let h1 := rawMsgHash [true] (buffInput pk1 [true, false])
    let sig1 := encBuffSig ⟨encCompositeSig ⟨h1, h1⟩, h1⟩
    buffSign zeroKeyEchoScheme zeroKeyEchoScheme constZeroHash [] []
        (encBuffSK ⟨[], [], [], []⟩) [] = pure sig0 ∧
      buffVerify zeroKeyEchoScheme zeroKeyEchoScheme constZeroHash [] []
        (encBuffPK ⟨[], []⟩) [] sig0 = true ∧
      buffSign detEchoScheme detEchoScheme rawMsgHash [] [true] sk1 [true, false] = pure sig1 ∧
      buffVerify detEchoScheme detEchoScheme rawMsgHash [] [true] pk1 [true, false] sig1 =
        true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [buffSign, buffSKDecoder.decode_enc, beq_self_eq_true, ↓reduceIte, constZeroHash,
      zeroKeyEchoScheme, List.nil_append, pure_bind]
  · simp only [buffVerify, buffVerifyWithDigest, constZeroHash, zeroKeyEchoScheme,
      buffPKDecoder.decode_enc, buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc,
      List.nil_append, beq_self_eq_true, Bool.and_self]
  · simp only [buffSign, buffSKDecoder.decode_enc, beq_self_eq_true, ↓reduceIte, detEchoScheme,
      List.nil_append, pure_bind]
  · simp only [buffVerify, buffVerifyWithDigest, detEchoScheme, buffPKDecoder.decode_enc,
      buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc, List.nil_append, beq_self_eq_true,
      Bool.and_self]

/-- Negative BUFF public-key framing regression: for every `pqPK`, the delimiter-stripped word
`unframedBuffPK pqPK` is distinct from `encBuffPK ⟨pqPK, []⟩` and unconditionally rejected by
`buffVerifyWithDigest` and `buffVerify`. -/
theorem buff_rejects_unframed_pk (S₁ S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag hk pqPK h msg sig : List Bool) :
    unframedBuffPK pqPK ≠ encBuffPK ⟨pqPK, []⟩ ∧
      buffVerifyWithDigest S₁ S₂ tag (unframedBuffPK pqPK) h sig = false ∧
      buffVerify S₁ S₂ H tag hk (unframedBuffPK pqPK) msg sig = false := by
  have hne : unframedBuffPK pqPK ≠ encBuffPK (buffPKDecoder.decode (unframedBuffPK pqPK)) :=
    unframedBuffPK_ne_encBuffPK pqPK _
  refine ⟨unframedBuffPK_ne_encBuffPK pqPK ⟨pqPK, []⟩, ?_, ?_⟩
  · simp only [buffVerifyWithDigest, beq_false_of_ne hne, Bool.false_and]
  · simp only [buffVerify, buffVerifyWithDigest, beq_false_of_ne hne, Bool.false_and]

/-- Negative BUFF malformed-key aliasing regression: `[]` and `[true]` are unconditionally rejected
by `buffVerifyWithDigest` and `buffVerify`, strictly separating them from canonical
`encBuffPK ⟨[], []⟩`. -/
theorem buff_rejects_malformed_pk_words (S₁ S₂ : WordSignatureScheme)
    (tag h sig : List Bool) :
    buffVerifyWithDigest S₁ S₂ tag [] h sig = false ∧
      buffVerifyWithDigest S₁ S₂ tag [true] h sig = false ∧
      buffVerify S₁ S₂ constZeroHash tag [] [] [] sig = false ∧
      buffVerify S₁ S₂ constZeroHash tag [] [true] [] sig = false ∧
      buffVerifyWithDigest zeroKeyEchoScheme zeroKeyEchoScheme []
        (encBuffPK ⟨[], []⟩) [] (encBuffSig ⟨encCompositeSig ⟨[], []⟩, []⟩) = true := by
  have h0 : (([] : List Bool) == encBuffPK (buffPKDecoder.decode [])) = false := by decide
  have h1 : (([true] : List Bool) == encBuffPK (buffPKDecoder.decode [true])) = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [buffVerifyWithDigest, h0, Bool.false_and]
  · simp only [buffVerifyWithDigest, h1, Bool.false_and]
  · simp only [buffVerify, buffVerifyWithDigest, h0, Bool.false_and]
  · simp only [buffVerify, buffVerifyWithDigest, h1, Bool.false_and]
  · simp only [buffVerifyWithDigest, zeroKeyEchoScheme, buffPKDecoder.decode_enc,
      buffSigDecoder.decode_enc, compositeSigDecoder.decode_enc, List.nil_append, beq_self_eq_true,
      Bool.and_self]

/-- Negative BUFF secret-key framing regression: malformed secret keys `[]`, `[false]`, `[true]`,
and `[false, false]` fail closed to `pure []` in `buffSign`, the fail-closed output `[]` is
unconditionally rejected by `buffVerifyWithDigest`, and malformed secret keys never alias the
canonical zero-component secret key `encBuffSK ⟨[], [], [], []⟩`. -/
theorem buff_sign_rejects_malformed_sk (S₁ S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag hk pk h msg : List Bool) :
    buffSign S₁ S₂ H tag hk [] msg = pure [] ∧
      buffSign S₁ S₂ H tag hk [false] msg = pure [] ∧
      buffSign S₁ S₂ H tag hk [true] msg = pure [] ∧
      buffSign S₁ S₂ H tag hk [false, false] msg = pure [] ∧
      buffVerifyWithDigest S₁ S₂ tag pk h [] = false ∧
      ProbComp.eval (buffSign S₁ S₂ H tag hk [] msg) ≠
        ProbComp.eval (buffSign S₁ S₂ H tag hk (encBuffSK ⟨[], [], [], []⟩) msg) := by
  have hs0 : (([] : List Bool) == encBuffSK (buffSKDecoder.decode [])) = false := by decide
  have hs1 : (([false] : List Bool) == encBuffSK (buffSKDecoder.decode [false])) = false := by
    decide
  have hs2 : (([true] : List Bool) == encBuffSK (buffSKDecoder.decode [true])) = false := by decide
  have hs3 : (([false, false] : List Bool) ==
      encBuffSK (buffSKDecoder.decode [false, false])) = false := by decide
  have hsig0 : (([] : List Bool) == encBuffSig (buffSigDecoder.decode [])) = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [buffSign, hs0, Bool.false_eq_true, ↓reduceIte]
  · simp only [buffSign, hs1, Bool.false_eq_true, ↓reduceIte]
  · simp only [buffSign, hs2, Bool.false_eq_true, ↓reduceIte]
  · simp only [buffSign, hs3, Bool.false_eq_true, ↓reduceIte]
  · simp only [buffVerifyWithDigest, hsig0, Bool.and_false, Bool.false_and]
  · intro heq
    have hmem : ([] : List Bool) ∈ (ProbComp.eval (buffSign S₁ S₂ H tag hk [] msg)).support := by
      simp only [buffSign, hs0, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff]
    rw [heq] at hmem
    simp only [buffSign, buffSKDecoder.decode_enc, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨σ₁, _, σ₂, _, hnil⟩ := hmem
    have hlen := congrArg List.length hnil
    simp only [List.length_nil, encBuffSig_apply, length_encProd, encBits_apply] at hlen
    omega

end CslibFrontierTests.Crypto.CompositeMLDSA
