/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.VerificationFrontend
import CslibFrontier.Crypto.Computational.Falcon.NTRUTrapdoorQROM

meta import CslibFrontier.Crypto.Computational.Falcon.BerExpLazy

/-!
# Falcon Signature and BerExp Sampler Tests

Consolidated tests for Falcon lattice parameters/arithmetic, BerExp, and lazy-byte BerExp.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.Falcon

open Cslib.Crypto.Falcon


abbrev toyParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 5
  q_pos := by decide

abbrev h : Polynomial toyParams := Cslib.Negacyclic.ofCoeffs fun _ => 1
abbrev c : Polynomial toyParams := Cslib.Negacyclic.ofCoeffs fun _ => 3
abbrev s₁ : IntegerPolynomial toyParams := fun _ => 2
abbrev s₂ : IntegerPolynomial toyParams := fun _ => 1
abbrev longS₂ : IntegerPolynomial toyParams := fun _ => 3

example : VerificationParams.falcon512.n = 512 ∧
    VerificationParams.falcon512.q = 12289 ∧
    VerificationParams.falcon512.squaredNormBound = 34034726 := by decide

example : VerificationParams.falcon1024.n = 1024 ∧
    VerificationParams.falcon1024.q = 12289 ∧
    VerificationParams.falcon1024.squaredNormBound = 70265242 := by decide

example : SigningRelation toyParams h c s₁ s₂ := by decide

example : IsCentered toyParams s₁ := by decide

example : pairSquaredNorm toyParams s₁ s₂ = 5 := by decide

/-- The relation witness `(2, 1)` reconstructs `2 + 1 = 3 mod 7` and meets the bound exactly. -/
example : verify toyParams h c s₂ = true :=
  verify_of_signingRelation toyParams (s₁ := s₁) (by decide) (by decide) (by decide)

/-- The decoded second component `3` reconstructs first component `0`, so its squared norm is
`9`, above the configured bound `5`. -/
example : verify toyParams h c longS₂ = false := by decide

/- ### Encoded verification frontend -/

abbrev frontendParams : VerificationParams where
  n := 2
  q := 7
  squaredNormBound := 5
  q_pos := by decide

abbrev frontendH : Polynomial frontendParams := Cslib.Negacyclic.ofCoeffs fun _ => 0

private def frontendSignedMessage : ByteString :=
  [0, 4] ++ List.replicate 40 0 ++ [7, 8, 33, 1, 128, 64]

private def frontendXof (input : ByteString) : ByteString :=
  if input = List.replicate 40 0 ++ [7, 8] then [0, 2, 0, 0] else []

/-- The coefficients `(1, 0)` occupy 18 bits; the six unused bits in the final byte are zero. -/
example : decompressCoefficients 2 [1, 128, 64] = some [1, 0] := by decide

/-- Negative zero is not a canonical coefficient encoding. -/
example : decompressCoefficients 1 [128, 128] = none := by decide

/-- A nonzero unused bit and a redundant whole byte are both rejected. -/
example : decompressCoefficients 1 [0, 192] = none ∧
    decompressCoefficients 1 [0, 128, 0] = none := by decide

example : ((parseNistSignedMessage frontendParams frontendSignedMessage).map fun signed =>
    (signed.salt.length, signed.message, signed.second 0, signed.second 1)) =
      some (40, [7, 8], 1, 0) := by decide

/-- A length claiming one extra signature byte and a degree header for `n = 4` are rejected. -/
example : parseNistSignedMessage frontendParams
      ([0, 5] ++ List.replicate 40 0 ++ [7, 8, 33, 1, 128, 64]) = none ∧
    parseNistSignedMessage frontendParams
      ([0, 4] ++ List.replicate 40 0 ++ [7, 8, 34, 1, 128, 64]) = none := by decide

/-- The first 16-bit word is rejected; the following two are reduced as the first two point
coefficients. -/
example : hashToPointCoefficients 12289 2 [255, 255, 22, 224, 85, 201] =
    some [5856, 9672] := by decide

example : hashToPointCoefficients 12289 1 [255, 255] = none ∧
    hashToPointCoefficients 0 1 [0, 0] = none ∧
    hashToPointCoefficients 12289 0 [] = none := by decide

/- The first 20 compressed-signature bytes in `falcon512-KAT.rsp`, `count = 0`, encode its first
16 coefficients and end exactly at a byte boundary. -/
example : decompressCoefficients 16
      [0x07, 0x65, 0x84, 0x3D, 0x1E, 0x46, 0x0D, 0x17, 0xA5, 0x27,
       0xD2, 0xBC, 0xA4, 0x05, 0xBD, 0x55, 0xBB, 0xC7, 0xDA, 0x09] =
    some [135, -406, 143, 158, 280, -34, -233, 39, -165, -357, 129, -189, 86, -350,
      -118, 4] := by decide +kernel

/- Python's standard SHAKE-256 applied to `falcon512-KAT.rsp`, `count = 0`'s `salt ++ message`
begins with this prefix; Algorithm 3 maps its first ten pairs to these ten coefficients. -/
example : hashToPointCoefficients 12289 10
      [0x16, 0xE0, 0x55, 0xC9, 0x01, 0x62, 0xB5, 0xFA, 0x1D, 0x15,
       0xA8, 0x8E, 0x88, 0xE0, 0xE1, 0x90, 0x00, 0x55, 0x6F, 0x02] =
    some [5856, 9672, 354, 9719, 7445, 6283, 10462, 8588, 85, 3840] := by decide +kernel

/-- The parsed `(1, 0)` and hash point `(2, 0)` have squared norm `5` for zero public key, so the
encoded frontend reaches the algebraic verifier and accepts at the bound. -/
example : verifyNistWithXof frontendParams frontendXof frontendH frontendSignedMessage = true := by
  decide


end CslibFrontierTests.Crypto.Falcon

end

section

namespace CslibFrontierTests.Crypto.FalconBerExp

open Cslib Cslib.Crypto.Falcon Cslib.Probability


private abbrev zeroThreshold : BerExpThreshold := ⟨0, by norm_num⟩
private abbrev oneThreshold : BerExpThreshold := ⟨1, by norm_num⟩
private abbrev halfThreshold : BerExpThreshold := ⟨2 ^ 63, by norm_num⟩
private abbrev maxThreshold : BerExpThreshold := ⟨2 ^ 64 - 1, by norm_num⟩

/-- The strict comparison accepts zero below threshold one, but rejects equality and every sample
at threshold zero. -/
example : berExpThresholdAccepts oneThreshold zeroThreshold.val = true ∧
    berExpThresholdAccepts oneThreshold oneThreshold.val = false ∧
    berExpThresholdAccepts zeroThreshold zeroThreshold.val = false := by decide

/-- Threshold zero has zero acceptance probability. -/
example : Pr[berExpThresholdCoin zeroThreshold] = 0 := by
  rw [eval_berExpThresholdCoin_true]
  norm_num

/-- Threshold one accepts exactly one of the `2^64` uniform words. -/
example : Pr[berExpThresholdCoin oneThreshold] = 1 / (2 ^ 64 : ℝ) := by
  rw [eval_berExpThresholdCoin_true]
  norm_num

/-- The midpoint threshold is an exact fair coin. -/
example : Pr[berExpThresholdCoin halfThreshold] = 1 / 2 := by
  rw [eval_berExpThresholdCoin_true]
  norm_num

/-- The maximal 64-bit threshold rejects exactly the single equal word. -/
example : (ProbComp.eval (berExpThresholdCoin maxThreshold) false).toReal =
    1 / (2 ^ 64 : ℝ) := by
  rw [eval_berExpThresholdCoin_false_toReal]
  norm_num


end CslibFrontierTests.Crypto.FalconBerExp

end

section

-- This module checks the exported Falcon API and exports no test fixtures.


namespace CslibFrontierTests.Crypto.FalconBerExpLazy

open Cslib Cslib.Crypto Cslib.Crypto.Falcon Probability

set_option linter.hashCommand false

#guard (berExpLazyTrace [16, 32] [15, 255]).accepted
#guard (berExpLazyTrace [16, 32] [15, 255]).bytesRead == 1

#guard !(berExpLazyTrace [16, 32] [17, 0]).accepted
#guard (berExpLazyTrace [16, 32] [17, 0]).bytesRead == 1

#guard (berExpLazyTrace [16, 32] [16, 31]).accepted
#guard (berExpLazyTrace [16, 32] [16, 31]).bytesRead == 2

#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 7]).accepted
#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 7]).bytesRead == 8

#guard !(berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 8]).accepted
#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 8]).bytesRead == 8

#guard (berExpLazyTrace [16, 32] [16, 31]).resources ==
  { byteDrawCount := 2, byteSubtractionCount := 2, byteComparisonCount := 2,
    randomBits := 16, oracleQueries := 0, handlerCalls := 0 }

private abbrev threshold256 : BerExpThreshold := ⟨256, by norm_num⟩
private abbrev sample255 : BerExpThreshold := ⟨255, by norm_num⟩

example : (berExpLazyTrace (natToFixedBytesBE 8 threshold256.val).toList
    (natToFixedBytesBE 8 sample255.val).toList).accepted = true := by
  rw [berExpLazyTrace64_accepted]
  decide

example : Pr[(fun result => decide (1 < result.bytesRead)) <$> berExpLazyCoin threshold256] =
    1 / 2 ^ 8 :=
  eval_berExpLazyCoin_bytesRead_gt_one threshold256

example : Pr[BerExpLazyResult.accepted <$> berExpLazyCoin threshold256] = 256 / 2 ^ 64 :=
  eval_berExpLazyCoin_accepted_true threshold256

example {result : BerExpLazyResult}
    (hresult : result ∈ (ProbComp.eval (berExpLazyCoin threshold256)).support) :
    result.resources.byteDrawCount = result.bytesRead ∧
      result.resources.byteSubtractionCount = result.bytesRead ∧
      result.resources.byteComparisonCount = result.bytesRead ∧
      result.resources.randomBits = 8 * result.bytesRead ∧
      result.resources.oracleQueries = 0 ∧
      result.resources.handlerCalls = 0 :=
  mem_support_berExpLazyCoin_resources hresult

end CslibFrontierTests.Crypto.FalconBerExpLazy

namespace CslibFrontierTests.Crypto.FalconConcrete

open Cslib Cslib.Probability Cslib.Probability.ControlTime Cslib.Crypto
open Cslib.Crypto.Falcon Turing.MultiTapeTM
open scoped NNReal

private abbrev nonCenteredParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 17
  q_pos := by decide

private abbrev normBallBreakParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 10
  q_pos := by decide

private abbrev hardUnitParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 1
  q_pos := by decide

private abbrev constFamily (P : VerificationParams) (hn : 0 < P.n) :
    FalconFamily where
  params _ := P
  n_pos _ := hn
  n_poly := ComputableInPolyTime.const P.n
  q_poly := ComputableInPolyTime.const P.q

private abbrev falconToy : VerificationParams := CslibFrontierTests.Crypto.Falcon.toyParams

/-- Without `4 * B < q ^ 2` (here `4 * 17 = 68 > 49 = 7 ^ 2`) and even when `s₁` is NOT centered
(`s₁ 0 = 4`), `SigningRelation` and `pairSquaredNorm ≤ B` still imply `verify = true`. -/
example :
    let h : Polynomial nonCenteredParams := 1
    let c : Polynomial nonCenteredParams := 5
    let s₁ : IntegerPolynomial nonCenteredParams := fun _ => 4
    let s₂ : IntegerPolynomial nonCenteredParams := fun _ => 1
    ¬ IsCentered nonCenteredParams s₁ ∧
      verify nonCenteredParams h c s₂ = true := by
  intro h c s₁ s₂
  refine ⟨fun hc => by have h0 := hc 0; revert h0; decide,
    verify_of_signingRelation_of_bound (s₁ := s₁) (by decide) (by decide)⟩

/-- Zero-point and shared-point verification signatures reduce to nonzero `[1 | h]` `ℓ₂`-SIS
solutions for `falconVerificationMatrix`. -/
example :
    SIS.IsEll2Solution
      (falconVerificationMatrix falconToy CslibFrontierTests.Crypto.Falcon.h)
      (Real.sqrt falconToy.squaredNormBound)
      (falconPairVec falconToy
        (reconstructFirst falconToy CslibFrontierTests.Crypto.Falcon.h 0 1) 1) ∧
    SIS.IsEll2Solution
      (falconVerificationMatrix falconToy (2 : Polynomial falconToy))
      (2 * Real.sqrt falconToy.squaredNormBound)
      (falconPairVec falconToy
        (reconstructFirst falconToy 2 0 0 - reconstructFirst falconToy 2 0 1) (0 - 1)) :=
  ⟨isEll2Solution_falconVerificationMatrix_of_verify_zero (by decide) (by decide),
    isEll2Solution_falconVerificationMatrix_of_verify_collision (by decide)
      (by decide) (by decide)⟩

/-- At `n = 1, q = 7, B = 1, h = 1`, no integer kernel vector of `[1 | 1]` has `ℓ₂`-norm `≤ 1`,
so `falconVerifyZero_control_of_ell2SIS` and `falconVerifyZeroSecure_of_ell2SISControlWithin` hold
non-vacuously with `ε = 0`. -/
example :
    (∃ _kGlue _sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (FalconFamily.falconVerifyZeroGame (constFamily hardUnitParams (by decide))
          (fun _ => PMF.pure (1 : Polynomial hardUnitParams)))
        (FalconFamily.WithinFalconZeroControl (constFamily hardUnitParams (by decide)))
        (fun _ _ => (0 : ℝ≥0))) ∧
    FalconFamily.FalconVerifyZeroSecure (constFamily hardUnitParams (by decide))
      (fun _ => PMF.pure (1 : Polynomial hardUnitParams)) := by
  let F := constFamily hardUnitParams (by decide)
  let setup : (κ : ℕ) → PMF (Polynomial (F.params κ)) := fun _ => PMF.pure 1
  have hno : ∀ z : Fin (2 * hardUnitParams.n) → ℤ,
      ¬ SIS.IsEll2Solution (falconVerificationMatrix hardUnitParams 1) (1 : ℝ) z := by
    intro z hsol
    obtain ⟨hne, hnorm, hker⟩ :=
      (SIS.isEll2Solution_nat_iff (falconVerificationMatrix hardUnitParams 1) 1 z).mp
        (by simpa using hsol)
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 := by
      simpa [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] using hnorm
    have hzpair : z = falconPairVec hardUnitParams (fun _ => z 0) (fun _ => z 1) := by
      ext i; fin_cases i <;> rfl
    have hk0 : ((z 0 + z 1 : ℤ) : ZMod 7) = 0 := by
      have hrel := (falconVerificationMatrix_mulVec_eq_zero_iff hardUnitParams 1 _ _).mp
        (hzpair ▸ hker)
      have h0 := congrFun (congrArg Negacyclic.coeffs hrel) 0
      simpa [SigningRelation, reduce] using h0
    have h0l : -1 ≤ z 0 := by nlinarith
    have h0u : z 0 ≤ 1 := by nlinarith
    have h1l : -1 ≤ z 1 := by nlinarith
    have h1u : z 1 ≤ 1 := by nlinarith
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0 + z 1) 7).mp hk0
    have hzsum : z 0 + z 1 = 0 := by omega
    have hz1 : z 1 = 0 := by nlinarith
    have hz0 : z 0 = 0 := by omega
    exact hne (funext fun i => by fin_cases i <;> [exact hz0; exact hz1])
  have hSIS : Game.SuccWithin (F.falconParityEll2SISGame setup (fun _ => 1))
      (FalconFamily.WithinFalconSISControl F) (fun _ _ => (0 : ℝ≥0)) := by
    classical
    intro κ B S _
    have hfun : (fun z =>
        decide (IsFalconParityEll2Solution (F.params κ) 1 1 z)) =
        fun _ => false :=
      funext fun z => decide_eq_false (fun hz => hno z hz.2)
    simp [FalconFamily.falconParityEll2SISGame, setup, Game.succProbability, hfun]
  exact ⟨by
      obtain ⟨kGlue, sGlue, c, d, hc, hd, hzero⟩ :=
        F.falconVerifyZero_control_of_ell2SIS setup (fun _ => 1) hSIS
          (fun _ => by dsimp [F, constFamily]; decide)
          (fun _ => by norm_num [F, constFamily, hardUnitParams])
      exact ⟨kGlue, sGlue, c, d, hc, hd, hzero⟩,
    F.falconVerifyZeroSecure_of_ell2SISControlWithin setup (fun _ => 1) hSIS
      (fun _ => by dsimp [F, constFamily]; decide)
      (fun _ => by norm_num [F, constFamily, hardUnitParams])
      (fun _ _ => negligible_zero)⟩

/-- At `n = 1, q = 7, B = 1, h = 2`, every integer kernel vector `z` of `[1 | 2]` with
`‖z‖₂ ≤ 2 = 2 * √B` satisfies `-6 ≤ z 0 + 2 * z 1 ≤ 6` and `7 ∣ (z 0 + 2 * z 1)`, hence
`z 0 = -2 * z 1` and `5 * (z 1) ^ 2 ≤ 4`, forcing `z = 0`. Thus
`falconVerifyCollision_control_of_ell2SIS` and
`falconVerifyCollisionSecure_of_ell2SISControlWithin` hold non-vacuously with `ε = 0`. -/
example :
    let h₂ : Polynomial hardUnitParams := Cslib.Negacyclic.ofCoeffs fun _ => 2
    (∃ _k₁ _s₁ c₁ d₁ _k₂ _s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin (FalconFamily.falconVerifyCollisionGame
          (constFamily hardUnitParams (by decide))
          (fun _ => PMF.pure h₂)
          (zeroTargetSampler (constFamily hardUnitParams (by decide))))
        (FalconFamily.WithinFalconCollisionControl (constFamily hardUnitParams (by decide)))
        (fun _ _ => (0 : ℝ≥0))) ∧
    FalconFamily.FalconVerifyCollisionSecure (constFamily hardUnitParams (by decide))
      (fun _ => PMF.pure h₂)
      (zeroTargetSampler (constFamily hardUnitParams (by decide))) := by
  intro h₂
  let F := constFamily hardUnitParams (by decide)
  let setup : (κ : ℕ) → PMF (Polynomial (F.params κ)) := fun _ => PMF.pure h₂
  have hno : ∀ z : Fin (2 * hardUnitParams.n) → ℤ,
      ¬ IsFalconParityEll2Solution hardUnitParams h₂ (2 : ℝ) z := by
    rintro z ⟨_, hsol⟩
    obtain ⟨hne, hnorm, hker⟩ :=
      (SIS.isEll2Solution_nat_iff (falconVerificationMatrix hardUnitParams h₂) 2 z).mp
        (by simpa using hsol)
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 4 := by
      simpa [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] using hnorm
    have hzpair : z = falconPairVec hardUnitParams (fun _ => z 0) (fun _ => z 1) := by
      ext i; fin_cases i <;> rfl
    have hk0 : ((z 0 + z 1 * 2 : ℤ) : ZMod 7) = 0 := by
      have hrel := (falconVerificationMatrix_mulVec_eq_zero_iff hardUnitParams h₂ _ _).mp
        (hzpair ▸ hker)
      have h0 := congrFun (congrArg Negacyclic.coeffs hrel) 0
      simpa only [h₂, SigningRelation, reduce, Negacyclic.coeffs_add, Negacyclic.coeffs_mul,
        Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_zero, negacyclicMul, rotMatrix,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, Fin.val_zero, Pi.add_apply,
        Pi.zero_apply, Function.comp_apply, le_refl, ↓reduceDIte, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat] using h0
    have h0b : -2 ≤ z 0 ∧ z 0 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h1b : -2 ≤ z 1 ∧ z 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0 + z 1 * 2) 7).mp hk0
    have hrel0 : z 0 = -2 * z 1 := by omega
    have hz1 : z 1 = 0 := by nlinarith
    have hz0 : z 0 = 0 := by omega
    exact hne (funext fun i => by fin_cases i <;> [exact hz0; exact hz1])
  have hSIS : Game.SuccWithin (F.falconParityEll2SISGame setup (fun _ => 2))
      (FalconFamily.WithinFalconSISControl F) (fun _ _ => (0 : ℝ≥0)) := by
    classical
    intro κ B S _
    have hfun : (fun z =>
        decide (IsFalconParityEll2Solution (F.params κ) h₂ 2 z)) =
        fun _ => false :=
      funext fun z => decide_eq_false (hno z)
    simp [FalconFamily.falconParityEll2SISGame, setup, Game.succProbability, hfun]
  exact ⟨F.falconVerifyCollision_control_of_ell2SIS setup (isPPT_zeroTargetSampler F)
      (fun _ => 2) hSIS (fun _ => by norm_num [F, constFamily, hardUnitParams]),
    F.falconVerifyCollisionSecure_of_ell2SISControlWithin setup (isPPT_zeroTargetSampler F)
      (fun _ => 2) hSIS (fun _ => by norm_num [F, constFamily, hardUnitParams])
      (fun _ _ => negligible_zero)⟩

/-- Real uniform finite-control (`WithinFalconZeroControl`, `WithinFalconCollisionControl`,
`WithinFalconSISControl`) witnesses transfer through `exists_falconZeroToEll2_controlProfile` and
`exists_falconCollisionToEll2_controlProfile` (with `isPPT_zeroTargetSampler`) and realize all
four concrete uniform finite-control boundary refutations without vacuous `Within` predicates. -/
example (setupZ : (κ : ℕ) → PMF (Polynomial normBallBreakParams)) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      FalconFamily.WithinFalconSISControl (constFamily falconToy (by decide)) 0 B
        (FalconFamily.falconZeroToEll2Solver (constFamily falconToy (by decide))
          (falconQBasisZeroSolver (constFamily falconToy (by decide))))) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      FalconFamily.WithinFalconSISControl (constFamily falconToy (by decide)) 0 B
        (FalconFamily.falconCollisionToEll2Solver (constFamily falconToy (by decide))
          (zeroTargetSampler (constFamily falconToy (by decide)))
          (falconTrivialCollisionSolver (constFamily falconToy (by decide))))) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyZeroGame
        (constFamily normBallBreakParams (by decide)) setupZ)
      (FalconFamily.WithinFalconZeroControl (constFamily normBallBreakParams (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyCollisionGame
        (constFamily normBallBreakParams (by decide)) setupZ
        (zeroTargetSampler (constFamily normBallBreakParams (by decide))))
      (FalconFamily.WithinFalconCollisionControl
        (constFamily normBallBreakParams (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyZeroGame
        (constFamily falconToy (by decide)) (fun _ => PMF.pure 0))
      (FalconFamily.WithinFalconZeroControl (constFamily falconToy (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconParityEll2SISGame
        (constFamily normBallBreakParams (by decide)) (fun _ => PMF.pure 0) (fun _ => 4))
      (FalconFamily.WithinFalconSISControl (constFamily normBallBreakParams (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let FT := constFamily falconToy (by decide)
  let FB := constFamily normBallBreakParams (by decide)
  obtain ⟨Bz, hBz, hwBz⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconQBasisZeroSolver FT)
  obtain ⟨kZ, sZ, cZ, dZ, _, _, hwrapZ⟩ := FT.exists_falconZeroToEll2_controlProfile
  obtain ⟨Bc, hBc, hwBc⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconTrivialCollisionSolver FT)
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hwrapC⟩ :=
    FT.exists_falconCollisionToEll2_controlProfile (isPPT_zeroTargetSampler FT)
  obtain ⟨Bu, _, hwBu⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconUnitBasisZeroSolver FB)
  obtain ⟨kZB, sZB, cZB, dZB, _, _, hwrapZB⟩ := FB.exists_falconZeroToEll2_controlProfile
  obtain ⟨BcB, _, hwBcB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconTrivialCollisionSolver FB)
  obtain ⟨BuT, _, hwBuT⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconUnitBasisZeroSolver FT)
  have hsqrt10 : Real.sqrt (((FB.params 0).n * ((FB.params 0).q / 2) ^ 2 + 1 : ℕ) : ℝ) ≤ 4 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num [FB, constFamily, normBallBreakParams]
  exact ⟨⟨wrapControlProfile kZ sZ cZ dZ Bz, polynomiallyBounded_wrapSteps hBz,
      hwrapZ 0 Bz (falconQBasisZeroSolver FT) (hwBz 0)⟩,
    ⟨samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ Bc),
      polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_wrapSteps hBc),
      hwrapC 0 Bc (falconTrivialCollisionSolver FT) (hwBc 0)⟩,
    not_falconVerifyZero_of_normBall_le_bound FB setupZ 0 Bu (by decide) (hwBu 0) (by norm_num),
    not_falconVerifyCollision_of_normBall_le_bound FB setupZ (zeroTargetSampler FB) 0 BcB
      (by decide) (by decide) (hwBcB 0) (by norm_num),
    not_falconVerifyZero_of_zeroSetup FT 0 BuT (by decide) (hwBuT 0) (by norm_num),
    not_falconParityEll2SIS_of_normBall_le_beta FB (fun _ => PMF.pure 0) (fun _ => 4) 0
      (wrapControlProfile kZB sZB cZB dZB Bu) (by decide) hsqrt10
      (hwrapZB 0 Bu (falconUnitBasisZeroSolver FB) (hwBu 0)) (by norm_num)⟩

/-- `FalconFamily.toSISParams.β` stores the unsquared ceiling Euclidean norm bound `⌈√B⌉`
(`5834 < 12289` on Falcon-512 and `8383 < 12289` on Falcon-1024), whereas at a `q ^ 2 ≤ B`
instance (`q = 7, B = 49`, `toSISParams.β 0 = 7`), `not_sisConcreteGame_succWithin_of_q_le_beta`
refutes `sisConcreteGame` bounds `< 1`. -/
example :
    let qSqBreakParams : VerificationParams := { falconToy with squaredNormBound := 49 }
    (constFamily .falcon512 (by decide)).toSISParams.β 0 = 5834 ∧
      (constFamily .falcon512 (by decide)).toSISParams.β 0 < VerificationParams.falcon512.q ∧
      (constFamily .falcon1024 (by decide)).toSISParams.β 0 = 8383 ∧
      (constFamily .falcon1024 (by decide)).toSISParams.β 0 < VerificationParams.falcon1024.q ∧
      ¬ Game.SuccWithin
        (sisConcreteGame (constFamily qSqBreakParams (by decide)).toSISParams)
        (FalconFamily.WithinFalconSISControl (constFamily qSqBreakParams (by decide)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro qSqBreakParams
  let FQ := constFamily qSqBreakParams (by decide)
  have hm : ComputableInPolyTime FQ.toSISParams.m encUnary encUnary := by
    change ComputableInPolyTime (fun _ : ℕ => 2 * 1) encUnary encUnary
    fun_prop
  obtain ⟨Bq, _, hwBq⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_qBasisSolver FQ.toSISParams hm FQ.q_poly)
  have hb512 : (constFamily .falcon512 (by decide)).toSISParams.β 0 = 5834 := by
    dsimp [constFamily, FalconFamily.toSISParams]
    have hne : VerificationParams.falcon512.squaredNormBound ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    have hsq : (VerificationParams.falcon512.squaredNormBound - 1).sqrt = 5833 :=
      (Nat.eq_sqrt'.mpr ⟨by norm_num [VerificationParams.falcon512],
        by norm_num [VerificationParams.falcon512]⟩).symm
    omega
  have hb1024 : (constFamily .falcon1024 (by decide)).toSISParams.β 0 = 8383 := by
    dsimp [constFamily, FalconFamily.toSISParams]
    have hne : VerificationParams.falcon1024.squaredNormBound ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    have hsq : (VerificationParams.falcon1024.squaredNormBound - 1).sqrt = 8382 :=
      (Nat.eq_sqrt'.mpr ⟨by norm_num [VerificationParams.falcon1024],
        by norm_num [VerificationParams.falcon1024]⟩).symm
    omega
  have hqβ : FQ.toSISParams.q 0 ≤ FQ.toSISParams.β 0 := by
    change 7 ≤ if (49 : ℕ) = 0 then 0 else (49 - 1).sqrt + 1
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have hsq : (49 - 1).sqrt = 6 :=
      (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
    omega
  exact ⟨hb512, by rw [hb512]; decide, hb1024, by rw [hb1024]; decide,
    not_sisConcreteGame_succWithin_of_q_le_beta FQ.toSISParams 0 Bq (by decide) hqβ
      (hwBq 0) (by norm_num)⟩

/-- Ceiling vs floor `ℓ₂`-SIS contrast on a non-square bound (`falconToy` has `q = 7, B = 5`):
`s₂ = 2` under `h = 3` verifies at target `0` with `pairSquaredNorm = 1 ^ 2 + 2 ^ 2 = 5`, so
`FalconFamily.isEll2Solution_toSISParams_of_verify_zero` certifies an `ℓ₂`-SIS solution at the
ceiling bound `toSISParams.β 0 = 3 < 7`, whereas the floor `Nat.sqrt 5 = 2` fails (`5 > 2 ^ 2`). -/
example :
    let FT := constFamily falconToy (by decide)
    let h3 : Polynomial falconToy := Cslib.Negacyclic.ofCoeffs fun _ => 3
    let s2 : IntegerPolynomial falconToy := fun _ => 2
    FT.toSISParams.β 0 = 3 ∧
      FT.toSISParams.β 0 < falconToy.q ∧
      SIS.IsEll2Solution (falconVerificationMatrix falconToy h3) (FT.toSISParams.β 0 : ℝ)
        (falconPairVec falconToy (reconstructFirst falconToy h3 0 s2) s2) ∧
      ¬ SIS.IsEll2Solution (falconVerificationMatrix falconToy h3)
        ((Nat.sqrt falconToy.squaredNormBound : ℕ) : ℝ)
        (falconPairVec falconToy (reconstructFirst falconToy h3 0 s2) s2) := by
  intro FT h3 s2
  have hbFT : FT.toSISParams.β 0 = 3 := by
    change (if (5 : ℕ) = 0 then 0 else (5 - 1).sqrt + 1) = 3
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have hsq : (5 - 1).sqrt = 2 :=
      (Nat.eq_sqrt'.mpr ⟨by norm_num, by norm_num⟩).symm
    omega
  have hs2 : s2 ≠ 0 := fun h0 => by
    have := congrFun h0 ⟨0, by decide⟩
    revert this
    decide
  have hsol_floor :
      ¬ SIS.IsEll2Solution (falconVerificationMatrix falconToy h3)
        ((Nat.sqrt falconToy.squaredNormBound : ℕ) : ℝ)
        (falconPairVec falconToy (reconstructFirst falconToy h3 0 s2) s2) := by
    have hsq5 : falconToy.squaredNormBound.sqrt = 2 :=
      (Nat.eq_sqrt'.mpr ⟨by norm_num [falconToy, CslibFrontierTests.Crypto.Falcon.toyParams],
        by norm_num [falconToy, CslibFrontierTests.Crypto.Falcon.toyParams]⟩).symm
    rw [SIS.isEll2Solution_nat_iff, hsq5]
    rintro ⟨_, hnorm, _⟩
    revert hnorm
    decide
  exact ⟨hbFT, by rw [hbFT]; decide,
    FT.isEll2Solution_toSISParams_of_verify_zero 0 hs2 (by decide), hsol_floor⟩

/-- On `VerificationParams.falcon1024` (`4 * 70265242 > 12289 ^ 2`), the uncentered polynomial
`s₂ = 6145 · e₀` and its centered mod-`q` alias `s₂' = -6144 · e₀` satisfy `s₂ ≠ s₂'` and
`reduce .falcon1024 s₂ = reduce .falcon1024 s₂'`, and both pass `verify` at target
`c = reduce .falcon1024 s₂ * h` for every public key `h`, witnessing why
`FalconFamily.falconVerifyCollisionGame` requires mod-`q` distinctness
`reduce P s₂ ≠ reduce P s₂'`. -/
example (h : Polynomial .falcon1024) :
    let s₂ : IntegerPolynomial .falcon1024 := fun i => if (i : ℕ) = 0 then 6145 else 0
    let s₂' : IntegerPolynomial .falcon1024 := fun i => if (i : ℕ) = 0 then -6144 else 0
    s₂ ≠ s₂' ∧
      reduce .falcon1024 s₂ = reduce .falcon1024 s₂' ∧
      ¬ IsCentered .falcon1024 s₂ ∧
      verify .falcon1024 h (reduce .falcon1024 s₂ * h) s₂ = true ∧
      verify .falcon1024 h (reduce .falcon1024 s₂ * h) s₂' = true := by
  intro s₂ s₂'
  have hne : s₂ ≠ s₂' := fun heq =>
    absurd (congrFun heq ⟨0, by decide⟩) (by decide)
  have hred : reduce .falcon1024 s₂ = reduce .falcon1024 s₂' := by
    ext i
    by_cases hi : (i : ℕ) = 0 <;> simp only [reduce_coeffs, s₂, s₂', hi, ↓reduceIte]
    decide
  have hnot : ¬ IsCentered .falcon1024 s₂ := fun hc =>
    absurd (hc ⟨0, by decide⟩) (by decide)
  have haccept (c : ℤ) (hc : c.natAbs ^ 2 ≤ 70265242) :
      let v : IntegerPolynomial .falcon1024 := fun i => if (i : ℕ) = 0 then c else 0
      verify .falcon1024 h (reduce .falcon1024 v * h) v = true := by
    intro v
    refine verify_of_signingRelation_of_bound (s₁ := 0)
      (by rw [SigningRelation]; ext i; simp [reduce]) ?_
    have hsum : (∑ i : Fin VerificationParams.falcon1024.n, (v i).natAbs ^ 2) = c.natAbs ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin VerificationParams.falcon1024.n)
        (fun j _ hj => by simp [v, Fin.ext_iff.not.mp hj]) (by simp)]
      simp [v]
    change (∑ i, ((0 : IntegerPolynomial .falcon1024) i).natAbs ^ 2) + (∑ i, (v i).natAbs ^ 2) ≤
      70265242
    simpa [hsum] using hc
  exact ⟨hne, hred, hnot, haccept 6145 (by decide),
    hred ▸ haccept (-6144) (by decide)⟩

/-- Concrete NIST `Falcon-512` and `Falcon-1024` regime checks: `Falcon-512` forces `IsCentered`
and `reduce s₂ ≠ reduce s₂' ↔ s₂ ≠ s₂'` on all verified pairs, `Falcon-1024` has
`q = 12289 < 2 * √70265242 ≤ 16765 < √(1024 * 6144 ^ 2 + 1)` with `qBasisSolver` scoring `0` in
`falconParityEll2SISGame`, both instantiate concrete finite-control
`falconVerifyCollision_control_of_ell2SIS`, and both constant families refute asymptotic
`FalconVerifyZeroSecure` under uniform public keys (`not_falconVerifyZeroSecure_const_uniform`). -/
example
    (setup512 : ℕ → PMF (Polynomial .falcon512))
    (setup1024 : ℕ → PMF (Polynomial .falcon1024))
    {ε512 ε1024 : ℕ → ControlProfile → ℝ≥0}
    (hSIS512 : Game.SuccWithin
      ((constFamily .falcon512 (by decide)).falconParityEll2SISGame setup512 (fun _ => 11668))
      (FalconFamily.WithinFalconSISControl (constFamily .falcon512 (by decide))) ε512)
    (hSIS1024 : Game.SuccWithin
      ((constFamily .falcon1024 (by decide)).falconParityEll2SISGame setup1024 (fun _ => 16765))
      (FalconFamily.WithinFalconSISControl (constFamily .falcon1024 (by decide))) ε1024) :
    (∀ (h c : Polynomial .falcon512) (s₂ s₂' : IntegerPolynomial .falcon512),
      verify .falcon512 h c s₂ = true → verify .falcon512 h c s₂' = true →
      (reduce .falcon512 s₂ ≠ reduce .falcon512 s₂' ↔ s₂ ≠ s₂')) ∧
    (VerificationParams.falcon1024.q : ℝ) <
      2 * Real.sqrt VerificationParams.falcon1024.squaredNormBound ∧
    2 * Real.sqrt VerificationParams.falcon1024.squaredNormBound ≤ (16765 : ℝ) ∧
    (16765 : ℝ) < Real.sqrt
      ((VerificationParams.falcon1024.n * (VerificationParams.falcon1024.q / 2) ^ 2 + 1 : ℕ) : ℝ) ∧
    Game.succProbability
      ((constFamily .falcon1024 (by decide)).falconParityEll2SISGame setup1024 (fun _ => 16765)
        (qBasisSolver (constFamily .falcon1024 (by decide)).toSISParams) 0) = 0 ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        ((constFamily .falcon512 (by decide)).falconVerifyCollisionGame setup512
          (zeroTargetSampler (constFamily .falcon512 (by decide))))
        (FalconFamily.WithinFalconCollisionControl (constFamily .falcon512 (by decide)))
        (fun κ B => ε512 κ (samplePrepareControlProfile k₁ s₁ c₁ d₁
          (wrapControlProfile k₂ s₂ c₂ d₂ B)))) ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        ((constFamily .falcon1024 (by decide)).falconVerifyCollisionGame setup1024
          (zeroTargetSampler (constFamily .falcon1024 (by decide))))
        (FalconFamily.WithinFalconCollisionControl (constFamily .falcon1024 (by decide)))
        (fun κ B => ε1024 κ (samplePrepareControlProfile k₁ s₁ c₁ d₁
          (wrapControlProfile k₂ s₂ c₂ d₂ B)))) ∧
    ¬ (constFamily .falcon512 (by decide)).FalconVerifyZeroSecure
      (fun _ => PMF.uniformOfFintype (Polynomial .falcon512)) ∧
    ¬ (constFamily .falcon1024 (by decide)).FalconVerifyZeroSecure
      (fun _ => PMF.uniformOfFintype (Polynomial .falcon1024)) := by
  have h512 : ∀ κ,
      2 * Real.sqrt ((constFamily .falcon512 (by decide)).params κ).squaredNormBound ≤ 11668 :=
    fun _ => by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num [constFamily, VerificationParams.falcon512]
  have h1024_gt : (VerificationParams.falcon1024.q : ℝ) <
      2 * Real.sqrt VerificationParams.falcon1024.squaredNormBound := by
    rw [← sq_lt_sq₀ (Nat.cast_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num [VerificationParams.falcon1024]
  have h1024_le : 2 * Real.sqrt VerificationParams.falcon1024.squaredNormBound ≤ 16765 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num [VerificationParams.falcon1024]
  have h1024_ball : (16765 : ℝ) < Real.sqrt ((VerificationParams.falcon1024.n *
      (VerificationParams.falcon1024.q / 2) ^ 2 + 1 : ℕ) : ℝ) := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num [VerificationParams.falcon1024]
  exact ⟨fun _ _ _ _ hv hv' =>
      not_congr (reduce_eq_iff_of_isCentered (isCentered_of_verify (by decide) hv)
        (isCentered_of_verify (by decide) hv')),
    h1024_gt, h1024_le, h1024_ball,
    succProbability_falconParityEll2SIS_qBasisSolver_eq_zero
      (constFamily .falcon1024 (by decide)) setup1024 (fun _ => 16765) 0,
    (constFamily .falcon512 (by decide)).falconVerifyCollision_control_of_ell2SIS setup512
      (isPPT_zeroTargetSampler _) (fun _ => 11668) hSIS512 h512,
    (constFamily .falcon1024 (by decide)).falconVerifyCollision_control_of_ell2SIS setup1024
      (isPPT_zeroTargetSampler _) (fun _ => 16765) hSIS1024 (fun _ => h1024_le),
    not_falconVerifyZeroSecure_const_uniform .falcon512 (by decide) (by decide),
    not_falconVerifyZeroSecure_const_uniform .falcon1024 (by decide) (by decide)⟩

end CslibFrontierTests.Crypto.FalconConcrete

namespace CslibFrontierTests.Crypto.FalconNTRUTrapdoorQROM

open Cslib Cslib.Crypto Cslib.Crypto.Falcon Cslib.Crypto.QROM Cslib.Quantum
open scoped ENNReal NNReal

private abbrev falconNonTrivParams : VerificationParams where
  n := 4
  q := 7
  squaredNormBound := 20
  q_pos := by decide

private def falcon7Pair (u : ZMod 7 × Bool) : ℤ × ℤ :=
  match u.1.val, u.2 with
  | 0, false => (0, 0)
  | 0, true => (1, -1)
  | 1, false => (1, 0)
  | 1, true => (0, 1)
  | 2, false => (1, 1)
  | 2, true => (2, 0)
  | 3, false => (2, 1)
  | 3, true => (1, 2)
  | 4, false => (-2, -1)
  | 4, true => (-1, -2)
  | 5, false => (-1, -1)
  | 5, true => (-2, 0)
  | _, false => (-1, 0)
  | _, true => (0, -1)

private theorem falcon7Pair_norm (u : ZMod 7 × Bool) :
    (falcon7Pair u).1.natAbs ^ 2 + (falcon7Pair u).2.natAbs ^ 2 ≤ 5 := by
  rcases u with ⟨x, b⟩
  fin_cases x <;> cases b <;> decide

private theorem falcon7Pair_sum (u : ZMod 7 × Bool) :
    ((falcon7Pair u).1 : ZMod 7) + ((falcon7Pair u).2 : ZMod 7) = u.1 := by
  rcases u with ⟨x, b⟩
  fin_cases x <;> cases b <;> decide

private theorem falcon7Pair_snd_ne (x : ZMod 7) :
    (falcon7Pair (x, false)).2 ≠ (falcon7Pair (x, true)).2 := by
  fin_cases x <;> decide

private def falconNonTrivPair (u : Fin 4 → ZMod 7 × Bool) :
    IntegerPolynomial falconNonTrivParams × IntegerPolynomial falconNonTrivParams :=
  (fun i => (falcon7Pair (u i)).1, fun i => (falcon7Pair (u i)).2)

private theorem falconNonTrivPair_short (u : Fin 4 → ZMod 7 × Bool) :
    pairSquaredNorm falconNonTrivParams (falconNonTrivPair u).1 (falconNonTrivPair u).2 ≤
      falconNonTrivParams.squaredNormBound := by
  unfold pairSquaredNorm falconNonTrivPair
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin 4, ((falcon7Pair (u i)).1.natAbs ^ 2 + (falcon7Pair (u i)).2.natAbs ^ 2)
      ≤ ∑ _i : Fin 4, 5 := Finset.sum_le_sum fun i _ => falcon7Pair_norm (u i)
    _ = 20 := by decide

private theorem falconNonTrivPair_syndrome (u : Fin 4 → ZMod 7 × Bool) :
    falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) =
      Negacyclic.ofCoeffs (fun i => (u i).1) := by
  rw [falconSyndrome, mul_one]
  ext i
  simp only [reduce, falconNonTrivPair, Negacyclic.coeffs_add, Pi.add_apply]
  exact falcon7Pair_sum (u i)

private theorem card_falconNonTriv_poly :
    Fintype.card (Polynomial falconNonTrivParams) = 7 ^ 4 := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv]
  change Fintype.card (Fin 4 → ZMod 7) = 7 ^ 4
  simp

private theorem falconNonTrivPair_syndrome_uniform :
    (Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)).map
        (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair) =
      Cslib.Probability.PMF.uniformOfFintype (Polynomial falconNonTrivParams) := by
  classical
  ext c
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [Function.comp_apply, falconNonTrivPair_syndrome,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hbij :
      (Finset.univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
        c = Negacyclic.ofCoeffs (fun i => (u i).1)).card =
        (Finset.univ : Finset (Fin 4 → Bool)).card :=
    Finset.card_bij (fun u _ i => (u i).2) (fun _ _ => Finset.mem_univ _)
      (fun u₁ h₁ u₂ h₂ heq => funext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext
          ((congrFun (congrArg Negacyclic.coeffs h₁) i).symm.trans
            (congrFun (congrArg Negacyclic.coeffs h₂) i))
          (congrFun heq i))
      (fun b _ => ⟨fun i => (c.coeffs i, b i), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩)
  have h1 : Fintype.card (Fin 4 → ZMod 7 × Bool) = 16 * 7 ^ 4 := by simp [Fintype.card_prod]
  rw [← Finset.sum_filter, Finset.sum_const, hbij, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, h1, card_falconNonTriv_poly,
    Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (2 ^ 4 : ℕ) = 16 by decide, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem falconNonTrivPair_coll (c : Polynomial falconNonTrivParams)
    (z : IntegerPolynomial falconNonTrivParams) :
    (∑ u : Fin 4 → ZMod 7 × Bool,
        if falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
            (falconNonTrivPair u).2 = z
        then ((Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)) u).toReal
        else 0) ≤
      (1 / 16 : ℝ) *
        (((Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)).map
          (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair)) c).toReal := by
  rw [falconNonTrivPair_syndrome_uniform]
  have hcard2 : Fintype.card (Fin 4 → ZMod 7 × Bool) = 16 * 7 ^ 4 := by simp [Fintype.card_prod]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, card_falconNonTriv_poly, hcard2]
  have hsub :
      (Finset.univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
        falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
          (falconNonTrivPair u).2 = z).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u₁ h₁ u₂ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, falconNonTrivPair_syndrome] at h₁ h₂
    funext i
    have hx : (u₁ i).1 = (u₂ i).1 :=
      congrFun (congrArg Negacyclic.coeffs (h₁.1.trans h₂.1.symm)) i
    have hsnd : (falcon7Pair (u₁ i)).2 = (falcon7Pair (u₂ i)).2 :=
      congrFun (h₁.2.trans h₂.2.symm) i
    rcases h1eq : u₁ i with ⟨x₁, b₁⟩
    rcases h2eq : u₂ i with ⟨x₂, b₂⟩
    rw [h1eq, h2eq] at hx hsnd
    dsimp only at hx
    subst hx
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hsnd (falcon7Pair_snd_ne x₁)
    · exact absurd hsnd.symm (falcon7Pair_snd_ne x₁)
    · rfl
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hle : ((Finset.univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
      falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
        (falconNonTrivPair u).2 = z).card : ℝ) ≤ (1 : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hsub
  calc _ ≤ (1 : ℝ) * ((16 * 7 ^ 4 : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 / 16 * ((7 ^ 4 : ℕ) : ℝ)⁻¹ := by norm_num

private theorem falconNonTriv_not_isEll2_of_const100
    (u : Fin 4 → ZMod 7 × Bool) (s₁ : IntegerPolynomial falconNonTrivParams) :
    ¬ SIS.IsEll2Solution (falconVerificationMatrix falconNonTrivParams 1)
        (2 * Real.sqrt falconNonTrivParams.squaredNormBound)
        (falconPairVec falconNonTrivParams s₁
          ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2)) := by
  rintro ⟨_, hnorm, _⟩
  have hsq : ‖(WithLp.toLp 2 fun k =>
      ((falconPairVec falconNonTrivParams s₁
        ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2) k : ℤ) : ℝ))‖ ^ 2 ≤ 80 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    norm_num [falconNonTrivParams] at h1
    exact h1
  rw [EuclideanSpace.norm_sq_eq] at hsq
  have hterm := (Finset.single_le_sum (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (finProdFinEquiv
      ((1 : Fin 2), (0 : Fin falconNonTrivParams.n))))).trans hsq
  rw [WithLp.ofLp_toLp, falconPairVec, flattenPolyVec_apply] at hterm
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply, falconNonTrivPair,
    Real.norm_eq_abs, sq_abs] at hterm
  have hle5 := falcon7Pair_norm (u 0)
  have hbound : (falcon7Pair (u 0)).2.natAbs ≤ 2 := by nlinarith
  have hge98 : (98 : ℝ) ≤ ((100 - (falcon7Pair (u 0)).2 : ℤ) : ℝ) := by
    exact_mod_cast (show (98 : ℤ) ≤ 100 - (falcon7Pair (u 0)).2 by omega)
  nlinarith

/-- Genuine `q = 1` `addStep` non-vacuity witness for `falcon_salted_qrom_forgery_to_ell2SIS_le`
strictly outside the trivial-forgery regime (`squaredNormBound = 20 < 36 = 4 * (7 / 2)²`) with
`Salt = Fin 64`: proves the inequality, `2 * 1 / √64 = 1 / 4 < 1`, and `RHS = 13 / 16 < 1`. -/
example :
    let msgs : Fin 1 ↪ Bool := ⟨fun _ => false, fun i j _ => Subsingleton.elim i j⟩
    let A : (Fin 1 → Polynomial falconNonTrivParams) →
        QuantumOracleAlg (Fin 64 × Bool) (Polynomial falconNonTrivParams) Unit :=
      fun _ =>
        { queries := 1
          init := ket (((0 : Fin 64), true), (0 : Polynomial falconNonTrivParams), ())
          unitary := fun _ => LinearIsometry.id }
    let preLaw := Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)
    let outZ : (Fin 64 × Bool) × Polynomial falconNonTrivParams × Unit →
        IntegerPolynomial falconNonTrivParams := fun _ => fun _ => (100 : ℤ)
    let rhs :=
      2 * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64)) +
        ((2 * 1 + 1 : ℕ) : ℝ) ^ 2 *
          ((Game.advantage
              (falconSaltedMrSisGame falconNonTrivParams 1 preLaw falconNonTrivPair addStep A
                (fun _ => (norm_ket _).le) (fun p => p.1) outZ)
              (PMF.pure false) : ℝ) +
            (1 / 16 : ℝ) + 0)
    falconNonTrivParams.squaredNormBound <
        falconNonTrivParams.n * (falconNonTrivParams.q / 2) ^ 2 ∧
      (Game.advantage
        (falconSaltedQromForgeGame falconNonTrivParams 1 msgs addStep A
          (fun _ => (norm_ket _).le) (fun p => p.1) outZ)
        (PMF.pure false) : ℝ) ≤ rhs ∧
      rhs = 13 / 16 ∧ rhs < 1 := by
  intro msgs A preLaw outZ rhs
  have hsyn : (1 / 2 : ℝ) * ∑ c : Polynomial falconNonTrivParams,
      |((preLaw.map (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair)) c).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Polynomial falconNonTrivParams)) c).toReal| ≤
      0 := by
    rw [falconNonTrivPair_syndrome_uniform]
    simp
  have hle := falcon_salted_qrom_forgery_to_ell2SIS_le falconNonTrivParams 1 msgs preLaw
    falconNonTrivPair (fun u _ => falconNonTrivPair_short u) hsyn falconNonTrivPair_coll
    addStep A 1 (fun _ => le_rfl) (fun _ => (norm_ket _).le) (fun p => p.1) outZ
  have hsis0 :
      (Game.advantage
        (falconSaltedMrSisGame falconNonTrivParams 1 preLaw falconNonTrivPair addStep A
          (fun _ => (norm_ket _).le) (fun p => p.1) outZ)
        (PMF.pure false) : ℝ) = 0 := by
    have hprob0 (y : Fin 1 → Polynomial falconNonTrivParams)
        (H : Fin 64 × Bool → Polynomial falconNonTrivParams) (u : Fin 4 → ZMod 7 × Bool) :
        falconMrSisProbAt falconNonTrivParams 1 addStep (A y) (fun p => p.1) outZ H
          (falconNonTrivPair u) = 0 := by
      classical
      unfold falconMrSisProbAt
      refine Finset.sum_eq_zero fun x₀ _ => ?_
      have hacc_empty : ∀ Θ, mrAcc (fun p => p.1) outZ
          (fun _ c' z => decide (SIS.IsEll2Solution (falconVerificationMatrix falconNonTrivParams 1)
            (2 * Real.sqrt falconNonTrivParams.squaredNormBound)
            (falconPairVec falconNonTrivParams
              (reconstructFirst falconNonTrivParams 1 c' z -
                reconstructFirst falconNonTrivParams 1 c' (falconNonTrivPair u).2)
              (z - (falconNonTrivPair u).2))))
          x₀ Θ = ∅ := fun Θ => by
        ext p
        simp only [mrAcc, outZ, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.notMem_empty, iff_false, not_and]
        exact fun _ => falconNonTriv_not_isEll2_of_const100 u _
      rw [mrSimProb, hacc_empty]
      simp [measureProb]
    rw [Game.advantage_pure_false, Game.coe_succProbability]
    simp only [falconSaltedMrSisGame, falconMrSisGame,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal,
      ↓reduceIte, hprob0, mul_zero, Finset.sum_const_zero]
  have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : rhs = 13 / 16 := by
    simp only [rhs, hsis0, Fintype.card_fin, Nat.cast_ofNat, hsqrt64]
    norm_num
  exact ⟨by decide, by simpa [rhs] using hle, hrhs, by linarith⟩

end CslibFrontierTests.Crypto.FalconNTRUTrapdoorQROM

end
