/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# HKDF (RFC 5869) kernel-verified vectors and security-game witnesses

This test module verifies:
1. Official RFC 5869 Appendix A Test Cases 1, 2, and 3 (`HKDF-SHA256` exact PRK and OKM hex
   outputs) directly in the Lean kernel (`decide +kernel`) on the single canonical definitions
   `hkdfExtractSHA256`, `hkdfExpandSHA256`, and `hkdfSHA256`.
2. Checked negative/tamper witnesses: flipping one bit of `info` changes `hkdfExpandSHA256` and
   `hkdfSHA256` outputs, and flipping one bit of `salt` changes `hkdfExtractSHA256` and
   `hkdfSHA256` outputs (all verified in the Lean kernel via `decide +kernel`).
3. Checked security-game witnesses on the Extract-then-Expand KDF games (`hkdfRealGame` vs
   `hkdfIdealGame`):
   * A concrete attack witness (`advantage_zeroKeyHKDF_eq_half`,
     `not_indistinguishable_zeroKeyHKDF`) exhibiting a uniform strict-PPT distinguisher with
     advantage `1 / 2` against a constant-zero KDF.
   * A non-vacuity witness (`advantage_uniformOneBitHKDF_eq_zero`,
     `advantage_uniformOneBitHKDF_lt_one`, `indistinguishable_uniformOneBitHKDF`) with advantage
     `0 < 1` on a non-degenerate 1-bit instance.
   * Boundary consumption of the concrete structural laws (`hkdfExtractSHA256_nil`,
     `take_hkdfExpandSHA256`) and the single-session security step (`hkdf_singleSession_secure`).
-/

-- This module checks the exported HKDF API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HKDF

open Cslib Cslib.Crypto Cslib.Crypto.HKDF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ## RFC 5869 Appendix A Test Cases 1, 2, and 3 (kernel-checked) -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

/- ### Test Case 1 (RFC 5869, Appendix A.1) -/

private def tc1IKM : List Byte := List.replicate 22 0x0b
private def tc1Salt : List Byte := byteRange 0x00 13
private def tc1Info : List Byte := byteRange 0xf0 10

private def tc1PRK : List Byte :=
  [0x07, 0x77, 0x09, 0x36, 0x2c, 0x2e, 0x32, 0xdf,
    0x0d, 0xdc, 0x3f, 0x0d, 0xc4, 0x7b, 0xba, 0x63,
    0x90, 0xb6, 0xc7, 0x3b, 0xb5, 0x0f, 0x9c, 0x31,
    0x22, 0xec, 0x84, 0x4a, 0xd7, 0xc2, 0xb3, 0xe5]

private def tc1OKM : List Byte :=
  [0x3c, 0xb2, 0x5f, 0x25, 0xfa, 0xac, 0xd5, 0x7a,
    0x90, 0x43, 0x4f, 0x64, 0xd0, 0x36, 0x2f, 0x2a,
    0x2d, 0x2d, 0x0a, 0x90, 0xcf, 0x1a, 0x5a, 0x4c,
    0x5d, 0xb0, 0x2d, 0x56, 0xec, 0xc4, 0xc5, 0xbf,
    0x34, 0x00, 0x72, 0x08, 0xd5, 0xb8, 0x87, 0x18,
    0x58, 0x65]

example : ValidHKDFExpandLen 32 42 := by decide

/-- RFC 5869 Appendix A.1 (`HKDF-SHA256` Test Case 1): PRK verified in the Lean kernel. -/
theorem hkdf_tc1_extract : hkdfExtractSHA256 tc1Salt tc1IKM = tc1PRK := by
  decide +kernel

/-- RFC 5869 Appendix A.1 (`HKDF-SHA256` Test Case 1): OKM verified in the Lean kernel. -/
theorem hkdf_tc1_expand : hkdfExpandSHA256 tc1PRK tc1Info 42 = some tc1OKM := by
  decide +kernel

/-- RFC 5869 Appendix A.1 (`HKDF-SHA256` Test Case 1): end-to-end HKDF verified in the kernel. -/
theorem hkdf_tc1_full : hkdfSHA256 tc1Salt tc1IKM tc1Info 42 = some tc1OKM := by
  decide +kernel

/- ### Test Case 2 (RFC 5869, Appendix A.2) -/

private def tc2IKM : List Byte := byteRange 0x00 80
private def tc2Salt : List Byte := byteRange 0x60 80
private def tc2Info : List Byte := byteRange 0xb0 80

private def tc2PRK : List Byte :=
  [0x06, 0xa6, 0xb8, 0x8c, 0x58, 0x53, 0x36, 0x1a,
    0x06, 0x10, 0x4c, 0x9c, 0xeb, 0x35, 0xb4, 0x5c,
    0xef, 0x76, 0x00, 0x14, 0x90, 0x46, 0x71, 0x01,
    0x4a, 0x19, 0x3f, 0x40, 0xc1, 0x5f, 0xc2, 0x44]

private def tc2OKM : List Byte :=
  [0xb1, 0x1e, 0x39, 0x8d, 0xc8, 0x03, 0x27, 0xa1,
    0xc8, 0xe7, 0xf7, 0x8c, 0x59, 0x6a, 0x49, 0x34,
    0x4f, 0x01, 0x2e, 0xda, 0x2d, 0x4e, 0xfa, 0xd8,
    0xa0, 0x50, 0xcc, 0x4c, 0x19, 0xaf, 0xa9, 0x7c,
    0x59, 0x04, 0x5a, 0x99, 0xca, 0xc7, 0x82, 0x72,
    0x71, 0xcb, 0x41, 0xc6, 0x5e, 0x59, 0x0e, 0x09,
    0xda, 0x32, 0x75, 0x60, 0x0c, 0x2f, 0x09, 0xb8,
    0x36, 0x77, 0x93, 0xa9, 0xac, 0xa3, 0xdb, 0x71,
    0xcc, 0x30, 0xc5, 0x81, 0x79, 0xec, 0x3e, 0x87,
    0xc1, 0x4c, 0x01, 0xd5, 0xc1, 0xf3, 0x43, 0x4f,
    0x1d, 0x87]

example : ValidHKDFExpandLen 32 82 := by decide

/-- RFC 5869 Appendix A.2 (`HKDF-SHA256` Test Case 2): PRK with 80-byte salt and IKM. -/
theorem hkdf_tc2_extract : hkdfExtractSHA256 tc2Salt tc2IKM = tc2PRK := by
  decide +kernel

/-- RFC 5869 Appendix A.2 (`HKDF-SHA256` Test Case 2): 3-block 82-byte OKM with 80-byte info. -/
theorem hkdf_tc2_expand : hkdfExpandSHA256 tc2PRK tc2Info 82 = some tc2OKM := by
  decide +kernel

/-- RFC 5869 Appendix A.2 (`HKDF-SHA256` Test Case 2): end-to-end HKDF verified in the kernel. -/
theorem hkdf_tc2_full : hkdfSHA256 tc2Salt tc2IKM tc2Info 82 = some tc2OKM := by
  decide +kernel

/- ### Test Case 3 (RFC 5869, Appendix A.3) -/

private def tc3PRK : List Byte :=
  [0x19, 0xef, 0x24, 0xa3, 0x2c, 0x71, 0x7b, 0x16,
    0x7f, 0x33, 0xa9, 0x1d, 0x6f, 0x64, 0x8b, 0xdf,
    0x96, 0x59, 0x67, 0x76, 0xaf, 0xdb, 0x63, 0x77,
    0xac, 0x43, 0x4c, 0x1c, 0x29, 0x3c, 0xcb, 0x04]

private def tc3OKM : List Byte :=
  [0x8d, 0xa4, 0xe7, 0x75, 0xa5, 0x63, 0xc1, 0x8f,
    0x71, 0x5f, 0x80, 0x2a, 0x06, 0x3c, 0x5a, 0x31,
    0xb8, 0xa1, 0x1f, 0x5c, 0x5e, 0xe1, 0x87, 0x9e,
    0xc3, 0x45, 0x4e, 0x5f, 0x3c, 0x73, 0x8d, 0x2d,
    0x9d, 0x20, 0x13, 0x95, 0xfa, 0xa4, 0xb6, 0x1a,
    0x96, 0xc8]

/-- RFC 5869 Appendix A.3 (`HKDF-SHA256` Test Case 3): empty-salt PRK verified in the kernel. -/
theorem hkdf_tc3_extract : hkdfExtractSHA256 [] tc1IKM = tc3PRK := by
  decide +kernel

/-- RFC 5869 Appendix A.3 (`HKDF-SHA256` Test Case 3): empty-info OKM verified in the kernel. -/
theorem hkdf_tc3_expand : hkdfExpandSHA256 tc3PRK [] 42 = some tc3OKM := by
  decide +kernel

/-- RFC 5869 Appendix A.3 (`HKDF-SHA256` Test Case 3): end-to-end HKDF verified in the kernel. -/
theorem hkdf_tc3_full : hkdfSHA256 [] tc1IKM [] 42 = some tc3OKM := by
  decide +kernel

/-! ## Negative / tamper witnesses (bit-flip sensitivity) -/

/-- Flipping bit 0 of the first byte of `tc1Info` (`0xf0` → `0xf1`). -/
private def tc1InfoFlipped : List Byte :=
  0xf1 :: tc1Info.tail

/-- Flipping bit 0 of the first byte of `tc1Salt` (`0x00` → `0x01`). -/
private def tc1SaltFlipped : List Byte :=
  0x01 :: tc1Salt.tail

/-- Flipping one bit of `info` changes `hkdfExpandSHA256` output. -/
theorem hkdf_info_bitflip_changes_expand :
    hkdfExpandSHA256 tc1PRK tc1InfoFlipped 42 ≠ some tc1OKM := by
  decide +kernel

/-- Flipping one bit of `info` changes `hkdfSHA256` output. -/
theorem hkdf_info_bitflip_changes_okm :
    hkdfSHA256 tc1Salt tc1IKM tc1InfoFlipped 42 ≠ some tc1OKM := by
  decide +kernel

/-- Flipping one bit of `salt` changes `hkdfExtractSHA256` PRK. -/
theorem hkdf_salt_bitflip_changes_extract :
    hkdfExtractSHA256 tc1SaltFlipped tc1IKM ≠ tc1PRK := by
  decide +kernel

/-- Flipping one bit of `salt` changes `hkdfSHA256` OKM. -/
theorem hkdf_salt_bitflip_changes_okm :
    hkdfSHA256 tc1SaltFlipped tc1IKM tc1Info 42 ≠ some tc1OKM := by
  decide +kernel

/-- RFC 5869 §2.3 output-length bound rejection: requesting `L > 255 * 32` (`8161`) bytes returns
`none` rather than wrapping the 1-byte block counter to `0x00`, and `hashLen = 0` rejects `L = 1`.
-/
theorem hkdf_overlong_expand_rejected :
    hkdfExpandSHA256 tc1PRK tc1Info (255 * 32 + 1) = none ∧
    hkdfSHA256 tc1Salt tc1IKM tc1Info (255 * 32 + 1) = none ∧
    hkdfExpandWith (fun _ _ => []) 0 [] [] 1 = none := by
  decide +kernel

/-! ## Structural API checks (empty-salt and prefix consistency on RFC 5869 vectors) -/

example : hkdfExtractSHA256 (List.replicate 32 0) tc1IKM = tc3PRK := by
  rw [← hkdfExtractSHA256_nil, hkdf_tc3_extract]

example : hkdfExpandSHA256 tc1PRK tc1Info 16 = some (tc1OKM.take 16) := by
  rw [← take_hkdfExpandSHA256 tc1PRK tc1Info (L₂ := 42) (by decide) (by decide), hkdf_tc1_expand]
  rfl

/-! ## Security-game negative attack witness and non-vacuity witness -/

/-- Explicit PPT distinguisher checking whether the derived 1-bit key equals `[false]`. -/
private def zeroBitDistinguisher : KeyDerivation.Distinguisher Unit (List Bool) :=
  fun _ _ okm => pure (okm == [false])

private theorem zeroBitDistinguisher_isPPT :
    zeroBitDistinguisher.IsPPT encUnit encBits := by
  unfold KeyDerivation.Distinguisher.IsPPT zeroBitDistinguisher
  ppt

/-- Concrete negative attack witness: a constant-zero Extract-then-Expand KDF outputting 1 bit
is distinguished from uniform by `zeroBitDistinguisher` with exact `Game.advantage = 1 / 2`. -/
theorem advantage_zeroKeyHKDF_eq_half (n : ℕ) :
    Game.advantage
      (hkdfRealGame (fun _ => PMF.pure ()) id (fun _ => []) (fun _ _ => [false])
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1) zeroBitDistinguisher n)
      (hkdfIdealGame (fun _ => PMF.pure ()) id (fun _ => 1) zeroBitDistinguisher n) = 1 / 2 := by
  have hreal :
      hkdfRealGame (fun _ => PMF.pure ()) id (fun _ => []) (fun _ _ => [false])
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1) zeroBitDistinguisher n =
        PMF.pure true := by
    simp [hkdfRealGame, KeyDerivation.realGame, KeyDerivation.realOutput, hkdfDerive,
      hkdfExpandBits, expandBitsStep, zeroBitDistinguisher]
  have hideal :
      hkdfIdealGame (fun _ => PMF.pure ()) id (fun _ => 1) zeroBitDistinguisher n =
        PMF.uniformOfFintype Bool := by
    simp only [hkdfIdealGame, KeyDerivation.idealGame, KeyDerivation.idealOutput,
      zeroBitDistinguisher, ProbComp.eval_pure, PMF.pure_bind, BitString.uniformList_succ,
      BitString.uniformList_zero, PMF.pure_map, PMF.bind_bind]
    have hbeq : (fun b : Bool => PMF.pure ([b] == [false])) =
        fun b : Bool => PMF.pure (!b) := by
      funext b; cases b <;> rfl
    rw [hbeq]
    change (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool
    simpa only [Equiv.coe_fn_mk] using
      PMF.uniformOfFintype_map_equiv ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  rw [hreal, hideal]
  apply NNReal.eq
  rw [Game.coe_guessingAdvantage]
  simp [Game.succProbability]
  norm_num

/-- Negative attack witness: the constant-zero Extract-then-Expand KDF fails
`Game.Indistinguishable` against uniform strict-PPT distinguishers. -/
theorem not_indistinguishable_zeroKeyHKDF :
    ¬ Game.Indistinguishable
      (hkdfRealGame (fun _ => PMF.pure ()) id (fun _ => []) (fun _ _ => [false])
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1))
      (hkdfIdealGame (fun _ => PMF.pure ()) id (fun _ => 1))
      (KeyDerivation.Distinguisher.IsPPT encUnit encBits) := by
  intro hsec
  have hneg := hsec zeroBitDistinguisher zeroBitDistinguisher_isPPT
  simp only [advantage_zeroKeyHKDF_eq_half] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Non-vacuity witness: on a non-degenerate 1-bit source with identity extractor and single-block
identity PRF, the Extract-then-Expand real and ideal games are identical, so `Game.advantage = 0`
for every distinguisher. -/
theorem advantage_uniformOneBitHKDF_eq_zero
    (D : KeyDerivation.Distinguisher Unit (List Bool)) (n : ℕ) :
    Game.advantage
      (hkdfRealGame (fun _ => BitString.uniformList 1) (fun _ => ()) id (fun prk _ => prk)
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1) D n)
      (hkdfIdealGame (fun _ => BitString.uniformList 1) (fun _ => ()) (fun _ => 1) D n) = 0 := by
  have heq :
      hkdfRealGame (fun _ => BitString.uniformList 1) (fun _ => ()) id (fun prk _ => prk)
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1) D n =
      hkdfIdealGame (fun _ => BitString.uniformList 1) (fun _ => ()) (fun _ => 1) D n := by
    simp only [hkdfRealGame, hkdfIdealGame, KeyDerivation.realGame, KeyDerivation.idealGame,
      KeyDerivation.realOutput, KeyDerivation.idealOutput, hkdfDerive, hkdfExpandBits,
      expandBitsStep, Function.iterate_one, List.nil_append, id_eq, PMF.bind_const]
    apply PMF.bind_congr_on_support
    intro k hk
    have hlen : k.length = 1 := BitString.length_of_mem_support_uniformList hk
    simp [List.take_of_length_le hlen.le]
  rw [heq, Game.advantage_self]

/-- Non-vacuity bound `< 1` at concrete parameters for the 1-bit Extract-then-Expand instance. -/
theorem advantage_uniformOneBitHKDF_lt_one
    (D : KeyDerivation.Distinguisher Unit (List Bool)) (n : ℕ) :
    Game.advantage
      (hkdfRealGame (fun _ => BitString.uniformList 1) (fun _ => ()) id (fun prk _ => prk)
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1) D n)
      (hkdfIdealGame (fun _ => BitString.uniformList 1) (fun _ => ()) (fun _ => 1) D n) < 1 := by
  rw [advantage_uniformOneBitHKDF_eq_zero]
  exact zero_lt_one

/-- Non-vacuity: the 1-bit Extract-then-Expand instance satisfies `Game.Indistinguishable`. -/
theorem indistinguishable_uniformOneBitHKDF :
    Game.Indistinguishable
      (hkdfRealGame (fun _ => BitString.uniformList 1) (fun _ => ()) id (fun prk _ => prk)
        (fun _ => []) (fun _ => 1) (fun _ => 1) (fun _ => 1))
      (hkdfIdealGame (fun _ => BitString.uniformList 1) (fun _ => ()) (fun _ => 1))
      (KeyDerivation.Distinguisher.IsPPT encUnit encBits) := by
  intro D _
  exact negligible_zero.congr fun n => (advantage_uniformOneBitHKDF_eq_zero D n).symm

/-- Boundary client exercising `hkdf_singleSession_secure` across the module boundary. -/
example {S X : Type} {encX : X ↪ List Bool}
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
      (KeyDerivation.Distinguisher.IsPPT encX encBits) :=
  hkdf_singleSession_secure hextract hprf hsamplePPT hsample hctx hblocksPT houtLenPT houtBitsPT
    hblocks houtBits hvalid

end CslibFrontierTests.Crypto.HKDF
