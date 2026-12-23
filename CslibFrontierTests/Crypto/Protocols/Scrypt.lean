/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Scrypt.Scrypt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete RFC 7914 Test Vectors and Non-Vacuity Witnesses for `scrypt`

This test suite verifies:

1. **Official RFC 7914 Sections 8-12 test vectors** reduced directly in the Lean kernel
   (`decide +kernel`): `salsa20Core8` (§8), `scryptBlockMix` (§9), `scryptROMix` (§10),
   checked `pbkdf2HMACSHA256` (§11), checked `scrypt` (§12), and the `collapsedROMixOracle`
   bridge from `romixEval` to Section 10 `scryptROMix`.
2. **Negative and algebraic checks:** decidable parameter validation (`ValidScryptParams`,
   `ValidPbkdf2Params`), `none` rejection on out-of-range KDF parameters (`c = 0`, `dkLen = 0`,
   32-bit block-counter overflow `dkLen = 2 ^ 32 * 32` and `p = 2 ^ 30 + 1` at `r = 1`, `r = 0`,
   `p = 0`, `N ∈ {0, 1, 15, 2 ^ 16}`), the `k > 512` `integerify` non-uniformity boundary
   (`ValidScryptParams (2 ^ 513) 33 1 32 ∧ ¬ IsUniformIndex (rfc7914Index 33 513)`), tamper
   sensitivity under password, salt, and cost-factor mutations, PBKDF2 prefix consistency, and
   `Salsa20` double-round invertibility on the Section 8 state.
3. **Concrete `pROM` non-vacuity and variable-length witnesses:** concrete (`r = 1`, `N = 64`,
   `w = 1024`, `q = 65536`, `h = 887`) instantiations of
   `rfc7914Index_domainSep_romix_prom_evalGame_prob_le`,
   `rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge`, and
   `rfc7914Index_domainSep_romix_honest_upper_bound`, plus an unconditional variable-length witness
   via `halfHonestROMixPROMAdversary` achieving success probability `≥ 1 / 2` and joint expected
   cumulative state `≥ 1400` bits while incurring `0` state bits on half of the oracle space.
-/

-- This test module checks the exported Scrypt API and exports no test fixtures.
set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.Scrypt.Tests

open Cslib.Crypto Cslib.Crypto.MemoryHard Cslib.Crypto.Protocols.Scrypt Cslib.Probability

/-! ## Official RFC 7914 Sections 8–12 byte vectors -/

private def salsaIn : List Byte := [
  0x7e, 0x87, 0x9a, 0x21, 0x4f, 0x3e, 0xc9, 0x86, 0x7c, 0xa9, 0x40, 0xe6, 0x41, 0x71, 0x8f, 0x26,
  0xba, 0xee, 0x55, 0x5b, 0x8c, 0x61, 0xc1, 0xb5, 0x0d, 0xf8, 0x46, 0x11, 0x6d, 0xcd, 0x3b, 0x1d,
  0xee, 0x24, 0xf3, 0x19, 0xdf, 0x9b, 0x3d, 0x85, 0x14, 0x12, 0x1e, 0x4b, 0x5a, 0xc5, 0xaa, 0x32,
  0x76, 0x02, 0x1d, 0x29, 0x09, 0xc7, 0x48, 0x29, 0xed, 0xeb, 0xc6, 0x8d, 0xb8, 0xb8, 0xc2, 0x5e
]

private def salsaOut : List Byte := [
  0xa4, 0x1f, 0x85, 0x9c, 0x66, 0x08, 0xcc, 0x99, 0x3b, 0x81, 0xca, 0xcb, 0x02, 0x0c, 0xef, 0x05,
  0x04, 0x4b, 0x21, 0x81, 0xa2, 0xfd, 0x33, 0x7d, 0xfd, 0x7b, 0x1c, 0x63, 0x96, 0x68, 0x2f, 0x29,
  0xb4, 0x39, 0x31, 0x68, 0xe3, 0xc9, 0xe6, 0xbc, 0xfe, 0x6b, 0xc5, 0xb7, 0xa0, 0x6d, 0x96, 0xba,
  0xe4, 0x24, 0xcc, 0x10, 0x2c, 0x91, 0x74, 0x5c, 0x24, 0xad, 0x67, 0x3d, 0xc7, 0x61, 0x8f, 0x81
]

private def blockMixIn : List Byte := [
  0xf7, 0xce, 0x0b, 0x65, 0x3d, 0x2d, 0x72, 0xa4, 0x10, 0x8c, 0xf5, 0xab, 0xe9, 0x12, 0xff, 0xdd,
  0x77, 0x76, 0x16, 0xdb, 0xbb, 0x27, 0xa7, 0x0e, 0x82, 0x04, 0xf3, 0xae, 0x2d, 0x0f, 0x6f, 0xad,
  0x89, 0xf6, 0x8f, 0x48, 0x11, 0xd1, 0xe8, 0x7b, 0xcc, 0x3b, 0xd7, 0x40, 0x0a, 0x9f, 0xfd, 0x29,
  0x09, 0x4f, 0x01, 0x84, 0x63, 0x95, 0x74, 0xf3, 0x9a, 0xe5, 0xa1, 0x31, 0x52, 0x17, 0xbc, 0xd7,
  0x89, 0x49, 0x91, 0x44, 0x72, 0x13, 0xbb, 0x22, 0x6c, 0x25, 0xb5, 0x4d, 0xa8, 0x63, 0x70, 0xfb,
  0xcd, 0x98, 0x43, 0x80, 0x37, 0x46, 0x66, 0xbb, 0x8f, 0xfc, 0xb5, 0xbf, 0x40, 0xc2, 0x54, 0xb0,
  0x67, 0xd2, 0x7c, 0x51, 0xce, 0x4a, 0xd5, 0xfe, 0xd8, 0x29, 0xc9, 0x0b, 0x50, 0x5a, 0x57, 0x1b,
  0x7f, 0x4d, 0x1c, 0xad, 0x6a, 0x52, 0x3c, 0xda, 0x77, 0x0e, 0x67, 0xbc, 0xea, 0xaf, 0x7e, 0x89
]

private def blockMixOut : List Byte := [
  0xa4, 0x1f, 0x85, 0x9c, 0x66, 0x08, 0xcc, 0x99, 0x3b, 0x81, 0xca, 0xcb, 0x02, 0x0c, 0xef, 0x05,
  0x04, 0x4b, 0x21, 0x81, 0xa2, 0xfd, 0x33, 0x7d, 0xfd, 0x7b, 0x1c, 0x63, 0x96, 0x68, 0x2f, 0x29,
  0xb4, 0x39, 0x31, 0x68, 0xe3, 0xc9, 0xe6, 0xbc, 0xfe, 0x6b, 0xc5, 0xb7, 0xa0, 0x6d, 0x96, 0xba,
  0xe4, 0x24, 0xcc, 0x10, 0x2c, 0x91, 0x74, 0x5c, 0x24, 0xad, 0x67, 0x3d, 0xc7, 0x61, 0x8f, 0x81,
  0x20, 0xed, 0xc9, 0x75, 0x32, 0x38, 0x81, 0xa8, 0x05, 0x40, 0xf6, 0x4c, 0x16, 0x2d, 0xcd, 0x3c,
  0x21, 0x07, 0x7c, 0xfe, 0x5f, 0x8d, 0x5f, 0xe2, 0xb1, 0xa4, 0x16, 0x8f, 0x95, 0x36, 0x78, 0xb7,
  0x7d, 0x3b, 0x3d, 0x80, 0x3b, 0x60, 0xe4, 0xab, 0x92, 0x09, 0x96, 0xe5, 0x9b, 0x4d, 0x53, 0xb6,
  0x5d, 0x2a, 0x22, 0x58, 0x77, 0xd5, 0xed, 0xf5, 0x84, 0x2c, 0xb9, 0xf1, 0x4e, 0xef, 0xe4, 0x25
]

private def romixOut : List Byte := [
  0x79, 0xcc, 0xc1, 0x93, 0x62, 0x9d, 0xeb, 0xca, 0x04, 0x7f, 0x0b, 0x70, 0x60, 0x4b, 0xf6, 0xb6,
  0x2c, 0xe3, 0xdd, 0x4a, 0x96, 0x26, 0xe3, 0x55, 0xfa, 0xfc, 0x61, 0x98, 0xe6, 0xea, 0x2b, 0x46,
  0xd5, 0x84, 0x13, 0x67, 0x3b, 0x99, 0xb0, 0x29, 0xd6, 0x65, 0xc3, 0x57, 0x60, 0x1f, 0xb4, 0x26,
  0xa0, 0xb2, 0xf4, 0xbb, 0xa2, 0x00, 0xee, 0x9f, 0x0a, 0x43, 0xd1, 0x9b, 0x57, 0x1a, 0x9c, 0x71,
  0xef, 0x11, 0x42, 0xe6, 0x5d, 0x5a, 0x26, 0x6f, 0xdd, 0xca, 0x83, 0x2c, 0xe5, 0x9f, 0xaa, 0x7c,
  0xac, 0x0b, 0x9c, 0xf1, 0xbe, 0x2b, 0xff, 0xca, 0x30, 0x0d, 0x01, 0xee, 0x38, 0x76, 0x19, 0xc4,
  0xae, 0x12, 0xfd, 0x44, 0x38, 0xf2, 0x03, 0xa0, 0xe4, 0xe1, 0xc4, 0x7e, 0xc3, 0x14, 0x86, 0x1f,
  0x4e, 0x90, 0x87, 0xcb, 0x33, 0x39, 0x6a, 0x68, 0x73, 0xe8, 0xf9, 0xd2, 0x53, 0x9a, 0x4b, 0x8e
]

private def pbkdf2Out : List Byte := [
  0x55, 0xac, 0x04, 0x6e, 0x56, 0xe3, 0x08, 0x9f, 0xec, 0x16, 0x91, 0xc2, 0x25, 0x44, 0xb6, 0x05,
  0xf9, 0x41, 0x85, 0x21, 0x6d, 0xde, 0x04, 0x65, 0xe6, 0x8b, 0x9d, 0x57, 0xc2, 0x0d, 0xac, 0xbc,
  0x49, 0xca, 0x9c, 0xcc, 0xf1, 0x79, 0xb6, 0x45, 0x99, 0x16, 0x64, 0xb3, 0x9d, 0x77, 0xef, 0x31,
  0x7c, 0x71, 0xb8, 0x45, 0xb1, 0xe3, 0x0b, 0xd5, 0x09, 0x11, 0x20, 0x41, 0xd3, 0xa1, 0x97, 0x83
]

private def scryptOut : List Byte := [
  0x77, 0xd6, 0x57, 0x62, 0x38, 0x65, 0x7b, 0x20, 0x3b, 0x19, 0xca, 0x42, 0xc1, 0x8a, 0x04, 0x97,
  0xf1, 0x6b, 0x48, 0x44, 0xe3, 0x07, 0x4a, 0xe8, 0xdf, 0xdf, 0xfa, 0x3f, 0xed, 0xe2, 0x14, 0x42,
  0xfc, 0xd0, 0x06, 0x9d, 0xed, 0x09, 0x48, 0xf8, 0x32, 0x6a, 0x75, 0x3a, 0x0f, 0xc8, 0x1f, 0x17,
  0xe8, 0xd3, 0xe0, 0xfb, 0x2e, 0x0d, 0x36, 0x28, 0xcf, 0x35, 0xe2, 0x0c, 0x38, 0xd1, 0x89, 0x06
]

private def passwdBytes : List Byte := [0x70, 0x61, 0x73, 0x73, 0x77, 0x64]
private def saltBytes : List Byte := [0x73, 0x61, 0x6c, 0x74]

/-! ## Kernel-checked RFC 7914 test vectors -/

/-- RFC 7914 Section 8: `Salsa20/8 Core` test vector. -/
example : salsa20Core8 salsaIn = salsaOut := by decide +kernel

/-- RFC 7914 Section 9: `scryptBlockMix` (`r = 1`) test vector. -/
example : scryptBlockMix 1 blockMixIn = blockMixOut := by decide +kernel

/-- RFC 7914 Section 10: `scryptROMix` (`r = 1`, `N = 16`) test vector. -/
example : scryptROMix 1 16 blockMixIn = romixOut := by decide +kernel

/-- RFC 7914 Section 10 via `collapsedROMixOracle`: `romixEval` on the collapsed single-function
oracle with `scryptBlockMix 1` produces the exact Section 10 `romixOut` byte vector. -/
example :
    blockBitsToBytes 1 (romixEval Nat.one_le_two_pow (rfc7914Index 1 4)
      (collapsedROMixOracle (2 ^ 4) 1 (scryptBlockMix 1) (bytesToBlockBits 1 blockMixIn))) =
      romixOut := by
  rw [blockBitsToBytes_romixEval_collapsedROMixOracle_scryptBlockMix,
    blockBitsToBytes_bytesToBlockBits 1 (show blockMixIn.length = 128 * 1 from rfl)]
  decide +kernel

/-- RFC 7914 Section 11: `PBKDF2-HMAC-SHA-256` (`P="passwd"`, `S="salt"`, `c=1`, `dkLen=64`). -/
example : pbkdf2HMACSHA256 passwdBytes saltBytes 1 64 = some pbkdf2Out := by decide +kernel

/-- RFC 7914 Section 12: `scrypt` (`P=""`, `S=""`, `N=16`, `r=1`, `p=1`, `dkLen=64`). -/
example : scrypt [] [] 16 1 1 64 = some scryptOut := by decide +kernel

/-! ## Negative, tamper, and algebraic sanity checks -/

/-- RFC 7914 parameter validity accepts `(N=16, r=1, p=1, dkLen=64)` via `Decidable`. -/
example : ValidScryptParams 16 1 1 64 := by decide

/-- RFC 7914 parameter validity rejects non-power-of-two cost factor `N = 15` via `Decidable`. -/
example : ¬ ValidScryptParams 15 1 1 64 := by decide

/-- Checked `pbkdf2HMACSHA256` and `scrypt` reject all RFC 2898 Section 5.2 and RFC 7914 Sections 2
and 6 boundary violations with `none` (zero iteration count `c = 0`, zero output length `dkLen = 0`,
32-bit block-counter wrap `dkLen = 2 ^ 32 * 32` and `p = 2 ^ 30 + 1` at `r = 1`, degenerate `r = 0`
and `p = 0`, and invalid `N ∈ {0, 1, 15, 2 ^ 16}` at `r = 1`). -/
example :
    pbkdf2HMACSHA256 passwdBytes saltBytes 0 64 = none ∧
    pbkdf2HMACSHA256 passwdBytes saltBytes 1 0 = none ∧
    pbkdf2HMACSHA256 passwdBytes saltBytes 1 (2 ^ 32 * 32) = none ∧
    scrypt [] [] 16 1 1 (2 ^ 32 * 32) = none ∧
    scrypt [] [] 16 1 (2 ^ 30 + 1) 64 = none ∧
    scrypt [] [] 16 0 1 64 = none ∧
    scrypt [] [] 16 1 0 64 = none ∧
    scrypt [] [] 0 1 1 64 = none ∧
    scrypt [] [] 1 1 1 64 = none ∧
    scrypt [] [] 15 1 1 64 = none ∧
    scrypt [] [] (2 ^ 16) 1 1 64 = none ∧
    scrypt [] [] 16 1 1 0 = none := by
  decide +kernel

/-- Model-boundary negative witness (`k = 513 > 512` at `r = 33`):
`ValidScryptParams (2 ^ 513) 33 1 32` holds (`513 < 16 * 33 = 528`), yet `rfc7914Index 33 513`
fails `IsUniformIndex` because RFC 7914 `integerify` reads only 64 bytes (`< 2 ^ 512`). -/
example :
    ValidScryptParams (2 ^ 513) 33 1 32 ∧ ¬ IsUniformIndex (rfc7914Index 33 513) := by
  have hgen : ∀ r m k, 0 < r → 8 * 64 = m → m < k → k < 16 * r →
      1 * (128 * r) ≤ (2 ^ 32 - 1) * 32 →
      ValidScryptParams (2 ^ k) r 1 32 ∧ ¬ IsUniformIndex (rfc7914Index r k) := by
    intro r m k hr hm hk1 hk2 hr_le
    refine ⟨⟨Nat.one_lt_two_pow (by omega), ⟨k, rfl⟩,
      Nat.pow_lt_pow_right (by omega) hk2, hr, by omega, hr_le, by omega, by omega⟩,
      fun hunif => ?_⟩
    let j : Fin (2 ^ k) := ⟨2 ^ m, Nat.pow_lt_pow_right (by omega) hk1⟩
    have hempty : (Finset.univ.filter fun y : Cslib.BitString (1024 * r) =>
        rfc7914Index r k y = j) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun y _ hy => ?_
      have hlt : (rfc7914Index r k y).val < 2 ^ m := by
        dsimp only [rfc7914Index, integerify]
        refine (Nat.mod_le _ _).trans_lt ?_
        calc bytesToNatLE (((blockBitsToBytes r y).drop (64 * (2 * r - 1))).take 64)
            < 256 ^ (((blockBitsToBytes r y).drop (64 * (2 * r - 1))).take 64).length :=
              bytesToNatLE_lt_pow _
          _ ≤ 256 ^ 64 := Nat.pow_le_pow_right (by omega) (List.length_take_le 64 _)
          _ = 2 ^ m := by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, hm]
      rw [hy] at hlt
      exact Nat.lt_irrefl _ hlt
    have hj := hunif j
    rw [hempty, Finset.card_empty, Nat.mul_zero] at hj
    exact absurd hj.symm (Nat.ne_of_gt (Nat.two_pow_pos (1024 * r)))
  exact hgen 33 512 513 (by omega) rfl (by omega) (by omega) (by omega)

/-- Mutating password, salt, or cost factor changes the derived `scrypt` key, and `PBKDF2`
is prefix-consistent at `32 ≤ 64`. -/
example :
    scrypt [0x61] [] 2 1 1 64 ≠ scrypt [] [] 2 1 1 64 ∧
    scrypt [] [0x61] 2 1 1 64 ≠ scrypt [] [] 2 1 1 64 ∧
    scrypt [] [] 2 1 1 64 ≠ some scryptOut ∧
    pbkdf2HMACSHA256 passwdBytes saltBytes 1 32 = some (pbkdf2Out.take 32) ∧
    salsaDoubleRoundInv (salsaDoubleRound (loadStateLE salsaIn)) = loadStateLE salsaIn := by
  decide +kernel

/-! ## Concrete `pROM` non-vacuity and variable-length witnesses -/

/-- Non-vacuity of `rfc7914Index_domainSep_romix_prom_evalGame_prob_le` on parameters
`r = 1` (`w = 1024`), `N = 64` (`k = 6`), `q = 65536`, `R = 65536`, `b = 77`, `r_sec = 60`,
`h = 887`: any deterministic variable-length-state `pROM` adversary with cumulative state
`< 887 * 64² / 640` bits on every oracle `H` succeeds with probability `< 1 / 500`. -/
example (A : ROMixParallelROAdversary (2 ^ 6) (1024 * 1))
    (hrounds : A.rounds ≤ 65536) (hq : A.IsQueryBounded 65536)
    (hcmc : ∀ H : ROMixOracle (2 ^ 6) (1024 * 1),
      640 * A.cumulativeStateOn H < 887 * (2 ^ 6) ^ 2) :
    Pr[romixEvalGame Nat.one_le_two_pow (rfc7914Index 1 6) A] <
      1 / 500 := by
  have hbound := rfc7914Index_domainSep_romix_prom_evalGame_prob_le (r := 1) (k := 6) (by decide) A
    (q := 65536) (b := 77) (h := 887) (r_sec := 60) hq (by norm_num) (by decide) hcmc
  have hR : ((A.rounds + 1 : ℕ) : ℝ) ≤ (65537 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hrounds 1
  have hstep :
      ((A.rounds + 1 : ℕ) * (2 ^ 6 * (2 ^ 6 + 1) * 65536 + 1) : ℝ) / (2 : ℝ) ^ 60 ≤
        (65537 * (2 ^ 6 * (2 ^ 6 + 1) * 65536 + 1) : ℝ) / (2 : ℝ) ^ 60 := by
    gcongr
  have hnum :
      (9 / 10 : ℝ) ^ (2 ^ 6) +
        (65537 * (2 ^ 6 * (2 ^ 6 + 1) * 65536 + 1) : ℝ) / (2 : ℝ) ^ 60 < 1 / 500 := by
    norm_num
  linarith

/-- Non-vacuity of `rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge` on the same
regime (`r = 1`, `N = 64`, `w = 1024`, `q = 65536`, `R_max = 65536`, `h = 887`, `ε = 1 / 2`): any
randomized `pROM` adversary succeeding with probability `≥ 1 / 2` incurs joint expected cumulative
state at least `1400` bits over `Ω × ROMixOracle`, while the honest evaluator succeeds with
probability `1` and cumulative state at most `8586240` bits on every oracle `H`. -/
example {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (R : RandomizedROMixParallelROAdversary (2 ^ 6) (1024 * 1) Ω)
    (hrounds : ∀ ω, (R.adv ω).rounds ≤ 65536)
    (hq : ∀ ω, (R.adv ω).IsQueryBounded 65536)
    (hwin : (1 / 2 : ℝ) ≤
      Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index 1 6) R]) :
    (1400 : ℝ) ≤ R.expectedCumulativeState ∧
      ∀ H : ROMixOracle (2 ^ 6) (1024 * 1),
        (honestROMixPROMAdversary Nat.one_le_two_pow
          (rfc7914Index 1 6)).cumulativeStateOn H ≤ 8586240 := by
  have hlow := rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge (r := 1) (k := 6)
    (by decide) R (R_max := 65536) (q := 65536) (b := 77) (h := 887) (r_sec := 60) hrounds hq
    (by norm_num) (by decide) (ε := 1 / 2) (by norm_num) hwin
  have hhon := (rfc7914Index_domainSep_romix_honest_upper_bound (r := 1) (k := 6)).2.2
  refine ⟨?_, fun H => (hhon H).trans (by decide)⟩
  have h1400 : (1400 : ℝ) ≤ (1 / 2 : ℝ) * (887 : ℝ) * ((2 ^ 6 : ℕ) : ℝ) ^ 2 / 1280 := by norm_num
  exact h1400.trans hlow

/-- Unconditional concrete variable-length witness: instantiating
`rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge` on the early-aborting variable-length
evaluator `halfHonestROMixPROMAdversary` at `(r = 1, k = 6)` yields win probability `≥ 1 / 2`,
joint expected cumulative state `≥ 1400` bits, and an explicit oracle `H` on which its cumulative
state is `0` bits. -/
example :
    let R : RandomizedROMixParallelROAdversary (2 ^ 6) (1024 * 1) Unit :=
      ⟨fun _ => halfHonestROMixPROMAdversary Nat.one_le_two_pow (by decide) (rfc7914Index 1 6)⟩
    (1 / 2 : ℝ) ≤ Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index 1 6) R] ∧
    (1400 : ℝ) ≤ R.expectedCumulativeState ∧
    ∃ H : ROMixOracle (2 ^ 6) (1024 * 1), (R.adv ()).cumulativeStateOn H = 0 := by
  intro R
  have hwin : (1 / 2 : ℝ) ≤
      Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index 1 6) R] := by
    rw [randomizedRomixEvalGame_prob_eq]
    simpa using halfHonestROMixPROMAdversary_evalGame_prob_ge Nat.one_le_two_pow (by decide)
      (rfc7914Index 1 6)
  have hlow := rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge (r := 1) (k := 6)
    (by decide) R (R_max := 65536) (q := 65536) (b := 77) (h := 887) (r_sec := 60)
    (fun _ => by simp [R])
    (fun _ H => (halfHonestROMixPROMAdversary_isQueryBounded Nat.one_le_two_pow (by decide)
      (rfc7914Index 1 6) H).trans (by decide))
    (by norm_num) (by decide) (ε := 1 / 2) (by norm_num) hwin
  have h1400 : (1400 : ℝ) ≤ (1 / 2 : ℝ) * (887 : ℝ) * ((2 ^ 6 : ℕ) : ℝ) ^ 2 / 1280 := by norm_num
  refine ⟨hwin, h1400.trans hlow, ⟨⟨fun _ _ => true, fun _ _ => false⟩, ?_⟩⟩
  exact halfHonestROMixPROMAdversary_cumulativeStateOn_of_true Nat.one_le_two_pow (by decide)
    (rfc7914Index 1 6) (by rw [romixFillLabel, graphLabel_eq])

end Cslib.Crypto.Protocols.Scrypt.Tests
