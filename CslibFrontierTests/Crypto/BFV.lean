/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.BFV.Concrete
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.RLWEZeroSecret
meta import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic

/-!
# Concrete Witnesses and Non-Vacuity Tests for BFV Scale-Invariant RLWE FHE

External-module witnesses for `CslibFrontier.Crypto.Computational.RLWE.BFV`:

1. **Direct computable evaluations** (`decide` without theorem rewriting): symmetric BFV
   encryption, `ZMod.modulusSwitch`-based decryption, homomorphic addition, and rounded tensor
   multiplication + relinearization at `d = 2, t = 2, q = 32`.
2. **Primary multi-premise witness at `d = 4, t = 2, q = 2048`** (`Δ = 1024, r_t = 0`,
   `2 ∣ 2048`, `2048 ≤ 2^(6 * 2)`): verifies `decrypt_encrypt`, `decrypt_add` (`‖v_add‖_∞ ≤ 2`),
   and `decrypt_mul` with the sharper `6 * 4 * 3 * 1 = 72` KSK bound (`‖v_mul‖_∞ < 139`).
3. **Nonzero-remainder multi-premise witness at `d = 4, t = 3, q = 2048`** (`Δ = 682, r_t = 2 ≠ 0`):
   reuses the exact same unscaled relinearization key `witnessRlk`, verifying `decrypt_encrypt`,
   `decrypt_add` wrap-around noise (`≤ 4`), and `decrypt_mul` (`‖v_mul‖_∞ < 299`,
   `2 * (3 * 299 + 2 * 2) = 1802 < 2048`).
4. **Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`** (`not_circularSecure_zeroNoise`):
   refutes `CircularSecure` at `d = 1, q = 2, b = 1, ℓ = 1` with zero secret and zero noise via an
   explicit strict-PPT distinguisher achieving constant advantage `1 / 2`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BFV Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Direct Computable Evaluation -/

/-- Direct computable check (proved by `decide` without theorem rewriting) at `d = 2, t = 2, q = 32`
(`b = 2, ℓ = 3`): fresh decryption, homomorphic addition, and multiplication + relinearization
compute the exact plaintext results. -/
example :
    let s : Negacyclic (ZMod 32) 2 := Negacyclic.ofCoeffs ![1, -1]
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let ct₁ := encrypt 2 s (Negacyclic.ofCoeffs ![5, 11]) (Negacyclic.ofCoeffs ![1, 0]) m₁
    let ct₂ := encrypt 2 s (Negacyclic.ofCoeffs ![13, 7]) (Negacyclic.ofCoeffs ![0, -1]) m₂
    let rlkA : Fin 3 → Negacyclic (ZMod 32) 2 :=
      ![Negacyclic.ofCoeffs ![3, 9], Negacyclic.ofCoeffs ![17, 5], Negacyclic.ofCoeffs ![21, 13]]
    let rlk : KeySwitchKey 2 32 3 :=
      ⟨fun j => ⟨rlkA j, rlkA j * s + (2 ^ (j.val * 2) : ZMod 32) • (s ^ 2) +
        castPoly (Negacyclic.ofCoeffs ![1, 0])⟩⟩
    decrypt 2 s ct₁ = m₁ ∧
      decrypt 2 s (ct₁ + ct₂) = m₁ + m₂ ∧
      decrypt 2 s (mul 2 2 3 rlk ct₁ ct₂) = m₁ * m₂ := by
  intro s m₁ m₂ ct₁ ct₂ rlkA rlk
  simp only [decrypt, ZMod.modulusSwitch, mul, BFV.tensorMul, tensorMulInt, roundScalePoly,
    ZMod.round_scale_eq_div (by decide : 0 < 32)]
  decide

/-! ### Multi-Premise Non-Vacuity Witnesses (`r_t = 0` and `r_t ≠ 0`) -/

private def witnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
private def witnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
private def witnessM₁Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 1, 2, 0]
private def witnessM₂Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 2, 1, 2]
private def witnessA₁ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
private def witnessA₂ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
private def witnessV₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessV₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]

private def witnessRlkA : Fin 6 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503], Negacyclic.ofCoeffs ![547, 577, 607, 641]]

private def witnessERlk : Fin 6 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1], Negacyclic.ofCoeffs ![-1, 1, 0, -1]]

private def witnessRlk : KeySwitchKey 4 2048 6 :=
  ⟨fun j =>
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s_q + (2 ^ (j.val * 2) : ZMod 2048) • (s_q ^ 2) +
      castPoly (witnessERlk j)⟩⟩

private theorem witness_eval_ok {t B_add : ℕ} [NeZero t] {B_mul : ℚ}
    (m₁ m₂ : Negacyclic (ZMod t) 4)
    (hf1 : 2 * (t * 1 + (2048 % t) * (t - 1)) < 2048)
    (hadd_b : 1 + 1 + 2048 % t ≤ B_add)
    (hadd_dec : 2 * (t * (1 + 1 + 2048 % t) + (2048 % t) * (t - 1)) < 2048)
    (hmul_lt : tensorNoiseBound 4 t 2048 1 1 1 + ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ) < B_mul)
    (hmul_dec : 2 * ((t : ℚ) * (tensorNoiseBound 4 t 2048 1 1 1 +
      ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ)) + ((2048 % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) <
      (2048 : ℚ)) :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
    let ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
    let ct_mul := mul t 2 6 witnessRlk ct₁ ct₂
    (decrypt t s_q ct₁ = m₁ ∧ decrypt t s_q ct₂ = m₂) ∧
    (decrypt t s_q (ct₁ + ct₂) = m₁ + m₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ + m₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ B_add) ∧
    (decrypt t s_q ct_mul = m₁ * m₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < B_mul) := by
  dsimp only
  set s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
  set ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
  set ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
  have hs : ∀ i : Fin 4, |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₁ : ∀ i : Fin 4, |witnessV₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂ : ∀ i : Fin 4, |witnessV₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ (j : Fin 6) (i : Fin 4), |(witnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsKSK 2 s_q (s_q ^ 2) witnessRlk witnessERlk := fun j => by
    simp only [Ciphertext.phase, witnessRlk, s_q]
    abel
  have hph₁ := phase_encrypt t s_q witnessA₁ witnessV₁ m₁
  have hph₂ := phase_encrypt t s_q witnessA₂ witnessV₂ m₂
  obtain ⟨hadd_ph, hadd_bd⟩ := phase_add_noise_le s_q ct₁ ct₂ m₁ m₂ _ _ hph₁ hph₂ hv₁ hv₂
  obtain ⟨_, _, v_mul, _, hmul_ph, hmul_bd⟩ := mul_phase_and_noise_le (t := t) 2 6 1 1 1 1
    (by decide) witnessS hs witnessRlk witnessERlk hrlk he ct₁ ct₂ m₁ m₂
    witnessV₁ witnessV₂ hph₁ hph₂ hv₁ hv₂ (by decide) (by decide)
  refine ⟨⟨decrypt_encrypt s_q _ _ _ hv₁ hf1, decrypt_encrypt s_q _ _ _ hv₂ hf1⟩,
    ⟨decrypt_add s_q ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hadd_dec,
      ⟨_, hadd_ph, fun i => (hadd_bd i).trans (Int.ofNat_le.mpr hadd_b)⟩⟩,
    ⟨decrypt_mul (t := t) 2 6 1 1 1 1 (by decide) witnessS hs witnessRlk
        witnessERlk hrlk he ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hmul_dec,
      ⟨v_mul, hmul_ph, fun i => lt_of_le_of_lt (hmul_bd i) hmul_lt⟩⟩⟩

/-- Primary non-vacuity witness at `d = 4, t = 2, q = 2048` (`Δ = 1024, r_t = 0`), exercising
fresh decryption, addition (`‖v_add‖_∞ ≤ 2`), and multiplication + relinearization
(`‖v_mul‖_∞ < 139`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s_q witnessA₁ witnessV₁ witnessM₁
    let ct₂ := encrypt 2 s_q witnessA₂ witnessV₂ witnessM₂
    let ct_mul := mul 2 2 6 witnessRlk ct₁ ct₂
    (decrypt 2 s_q ct₁ = witnessM₁ ∧ decrypt 2 s_q ct₂ = witnessM₂) ∧
    (decrypt 2 s_q (ct₁ + ct₂) = witnessM₁ + witnessM₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ + witnessM₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 2) ∧
    (decrypt 2 s_q ct_mul = witnessM₁ * witnessM₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ * witnessM₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 139) :=
  witness_eval_ok witnessM₁ witnessM₂ (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])

/-- Nonzero-remainder non-vacuity witness at `d = 4, t = 3, q = 2048` (`Δ = 682, r_t = 2 ≠ 0`),
reusing the exact same unscaled relinearization key `witnessRlk`, with `‖v_add‖_∞ ≤ 4` and
`‖v_mul‖_∞ < 299` (`2 * (3 * 299 + 2 * 2) = 1802 < 2048`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 3 s_q witnessA₁ witnessV₁ witnessM₁Mod3
    let ct₂ := encrypt 3 s_q witnessA₂ witnessV₂ witnessM₂Mod3
    let ct_mul := mul 3 2 6 witnessRlk ct₁ ct₂
    (decrypt 3 s_q ct₁ = witnessM₁Mod3 ∧ decrypt 3 s_q ct₂ = witnessM₂Mod3) ∧
    (decrypt 3 s_q (ct₁ + ct₂) = witnessM₁Mod3 + witnessM₂Mod3 ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 + witnessM₂Mod3) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 4) ∧
    (decrypt 3 s_q ct_mul = witnessM₁Mod3 * witnessM₂Mod3 ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 * witnessM₂Mod3) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 299) :=
  witness_eval_ok witnessM₁Mod3 witnessM₂Mod3 (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])

/-! ### Failing-Instance Nonvacuity for `RLWE.BFV.CircularSecure` -/

/-- Poly-time distinguisher checking whether the encoded sample's `b` vector equals `[0]`. -/
private def sampleBIsZero : Distinguisher :=
  fun _ word =>
    let sampleWord := ((Decoder.pair Decoder.bits Decoder.bits).decode word).2
    let bList := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sampleWord).2
    pure (bList == [0])

private theorem sampleBIsZero_ppt : IsPPT encBool sampleBIsZero := by
  unfold sampleBIsZero
  ppt

private theorem sampleBIsZero_encode (κ : ℕ) {rlk : KeySwitchKey 1 2 1}
    {p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)} :
    sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
      pure ([(p.2 0 0).val] == [0]) := by
  simp only [sampleBIsZero, encodeRelinAndSample, ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

/-- Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`: at `d = 1, q = 2, b = 1, ℓ = 1`
with zero secret and zero noise, `sampleBIsZero` distinguishes `circularRealEnsemble` from
`circularIdealEnsemble` with constant advantage `1 / 2`. -/
theorem not_circularSecure_zeroNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law := by
  intro h
  have hneg := h sampleBIsZero sampleBIsZero_ppt
  have hreal (κ : ℕ) :
      distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ) true = 1 := by
    have hpmf : distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
        (fun _ => 1) zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ) =
        PMF.pure true := by
      simp only [distinguishingGame_eq_bind, circularRealEnsemble, zeroRank1Law, pmf_norm,
        zeroSecret_sample_eq_zero, sampleBIsZero_encode, ProbComp.eval_pure, PMF.bind_const,
        Pi.zero_apply, ZMod.val_zero]
      rfl
    rw [hpmf, PMF.pure_apply_self]
  have hideal (κ : ℕ) :
      distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ) true = 2⁻¹ := by
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, uniformKSK, pmf_norm]
    have hprob := uniform_rank1_mod2_prob_half (fun p => [(p.2 0 0).val] == [0]) (by decide)
    have hinner (rlk : KeySwitchKey 1 2 1) :
        ((PMF.uniformOfFintype
            (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))).bind fun p =>
          ProbComp.eval (sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p))))
          true = 2⁻¹ := by
      simpa only [sampleBIsZero_encode, ProbComp.eval_pure] using hprob
    simp only [PMF.bind_apply, hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ))
      (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ)) = 2⁻¹ := by
    have hs1 : Game.succProbability
        (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
          (fun _ => 1) zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ)) = 1 := by
      ennreal_to_nnreal [Game.succProbability] using hreal κ
    have hs2 : Game.succProbability
        (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
          (sampleBIsZero κ)) = 2⁻¹ := by
      ennreal_to_nnreal [Game.succProbability] using hideal κ
    rw [Game.advantage, hs1, hs2]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-! ### Concrete Noise-Margin, Sharpness, and Concrete-Break Checks -/

section Concrete

open Probability.ControlTime

/-- Concrete `bfvDecryptRatio < 1` checks: divisible `t = 2` (`bfvDecryptRatio_dvd`), non-divisible
`t = 3` at `q = 2048` (`bfvDecryptRatio_lt_one_of_delta_lt`), multiplication (`tensorNoiseBound`),
and Galois automorphism noise ratios. -/
example :
    bfvDecryptRatio 2048 2 1 < 1 ∧
      bfvDecryptRatio 2048 3 1 < 1 ∧
      bfvDecryptRatio 2048 2 (tensorNoiseBound 4 2 2048 1 1 1 + (6 * 4 * (2 ^ 2 - 1) * 1 : ℕ)) < 1 ∧
      bfvDecryptRatio 2048 3 (1 + 6 * 4 * (2 ^ 2 - 1) * 1 + 2048 % 3 : ℕ) < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bfvDecryptRatio_dvd (by decide : 2 ∣ 2048)]
    norm_num
  · exact bfvDecryptRatio_lt_one_of_delta_lt (by norm_num) (by decide) (by norm_num [delta])
  · norm_num [bfvDecryptRatio, tensorNoiseBound, scaledProdNoiseBound, delta]
  · norm_num [bfvDecryptRatio]

/-- Fresh decryption guard strictness at `(d, t, q, B_v) = (1, 2, 4, 1)`: `bfvDecryptRatio = 1`
breaks decryption even for `m = 0`. -/
example :
    bfvDecryptRatio 4 2 1 = 1 ∧
      decrypt 2 (0 : Negacyclic (ZMod 4) 1)
        (encrypt 2 (0 : Negacyclic (ZMod 4) 1) 0 (Negacyclic.ofCoeffs ![1]) 0) ≠ 0 := by
  refine ⟨by norm_num [bfvDecryptRatio], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 4)]
  decide

/-- Homomorphic addition wrap-around sharpness at `(d, t, q) = (1, 3, 7)`: zero-noise fresh
encryptions of `2` decrypt (`bfvDecryptRatio 7 3 0 = 4 / 7 < 1`), while adding them incurs
`q % t = 1` wrap noise (`bfvDecryptRatio 7 3 1 = 10 / 7 ≥ 1`) and fails decryption. -/
example :
    bfvDecryptRatio 7 3 0 < 1 ∧ 1 ≤ bfvDecryptRatio 7 3 (0 + 0 + 7 % 3 : ℕ) ∧
      let s : Negacyclic (ZMod 7) 1 := 0
      let m : Negacyclic (ZMod 3) 1 := Negacyclic.ofCoeffs ![2]
      let ct := encrypt 3 s 0 0 m
      decrypt 3 s ct = m ∧ decrypt 3 s (ct + ct) ≠ m + m := by
  refine ⟨by norm_num [bfvDecryptRatio], by norm_num [bfvDecryptRatio], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 7)]
  decide

/-- Sharpness and `q < t` scaling-collapse checks. -/
example :
    (0 : Negacyclic (ZMod 5) 1) ≠ 1 ∧
      decrypt 5 (0 : Negacyclic (ZMod 3) 1) (encrypt 5 (0 : Negacyclic (ZMod 3) 1) 0 0 0) =
        decrypt 5 (0 : Negacyclic (ZMod 3) 1) (encrypt 5 (0 : Negacyclic (ZMod 3) 1) 0 0 1) ∧
      ciphertextLaw (d := 1) (q := 3) (t := 5) (PMF.pure 0) (PMF.pure 0) 0 =
        ciphertextLaw (d := 1) (q := 3) (t := 5) (PMF.pure 0) (PMF.pure 0) 1 :=
  ⟨(decrypt_encrypt_collides_of_lt (d := 1) (q := 3) (t := 5)
      (by decide) (by decide) (by decide) 0 0).1,
   (decrypt_encrypt_collides_of_lt (d := 1) (q := 3) (t := 5)
      (by decide) (by decide) (by decide) 0 0).2,
   ciphertextLaw_eq_of_lt (d := 1) (q := 3) (t := 5) (by decide) _ _ 0 1⟩

/-- Concrete break non-vacuity checks: asymptotic and finite-control refutations without
parameter-computability assumptions on `d, q, t`. -/
example :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (65⁻¹ : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 1)
        (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble (fun _ => 2) (fun _ => 4)
        (fun _ => 2) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
      (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_oneTime_indistinguishable_zeroSecretZeroNoise (fun _ => 1) (fun _ => 4) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
  · exact not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
      fun _ _ => ⟨0, by norm_num⟩
  · exact not_oneTime_indistinguishable_zeroNoise_fixedParams (d := 2) (q := 8) (t := 2)
      (by decide) (by decide) (by decide) _
  · exact not_oneTimeControlWithin_zeroNoise_of_lt_inv (d := 2) (q := 8) (t := 2)
      (by decide) (by decide) (by decide) _ fun _ _ => ⟨0, by norm_num⟩
  · exact not_circularControlWithin_zeroSecretZeroNoise_of_lt (fun _ => 2) (fun _ => 4)
      (fun _ => 1) (fun _ => 2) fun _ _ =>
        ⟨0, by
          have hle : ((4 ^ 2 : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by norm_num
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle]
          norm_num⟩
  · exact not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
      fun _ _ => ⟨0, by norm_num⟩
  · exact not_relinOneTime_indistinguishable_zeroSecretZeroNoise (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)

/-- Exact values of `bfvZeroBodyDistinguisher`, `bfvZeroMaskPlainDistinguisher`, and
`bfvRelinZeroBodyDistinguisher` on concrete instantiations. -/
example :
    Game.advantage
      (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (bfvZeroBodyDistinguisher 0))
      (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) 0)
        (bfvZeroBodyDistinguisher 0)) = 1 ∧
    (let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 4))
     let target : List ℕ := coeffResidues (scalePlain (q := 4) (1 : Negacyclic (ZMod 2) 1))
     let W := bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)
     Game.advantage
       (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
         (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) (fun _ => PMF.pure 0)
         (fun _ => 0) 0) (W 0))
       (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
         (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) (fun _ => PMF.pure 0)
         (fun _ => 1) 0) (W 0)) = (4⁻¹ : ℝ≥0)) ∧
    Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 1)
        (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) 0)
        (bfvRelinZeroBodyDistinguisher 0))
      (distinguishingGame (circularIdealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 2) 0)
        (bfvRelinZeroBodyDistinguisher 0)) =
      (1 - 16⁻¹ : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (bfvRelinZeroBodyDistinguisher 0))
      (distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) 0)
        (bfvRelinZeroBodyDistinguisher 0)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one (fun _ => 1) (fun _ => 4) (fun _ => 2)
      0 le_rfl le_rfl (by decide)
  · simpa using advantage_bfvZeroMaskPlain_zeroNoise_eq_inv (d := 1) (q := 4) (t := 2)
      (by decide) (by decide) (by decide)
      (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) 0
  · rw [advantage_bfvRelinZeroBody_circular_eq_one_sub_inv]
    norm_num
  · exact advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2) 0 le_rfl le_rfl (by decide)

end Concrete

/-! ### Concrete Threshold RLWE FHE Smudging, Margin, Transfer, and Break Checks -/

section ThresholdFHEConcrete

open Cslib.Crypto.RLWE.ThresholdFHE Probability.ControlTime

/-- Concrete multi-ciphertext (`Q = 2`) zero-smudging break with non-zero mask (`mask = 1`) at
`n = 2, q = 4, d = 1`. -/
example :
    let C : Finset (Fin 2) := {0}
    let hC : C ≠ Finset.univ := by decide
    let cts : Fin 2 → Ciphertext 1 4 := ![⟨1, 0⟩, ⟨1, 1⟩]
    let test : MultiAdditiveView 1 4 2 C → Bool := fun v =>
      decide ((cts 1).body - (∑ i : C, (cts 1).mask * v.1 i) -
        (∑ i : ↥(Finset.univ \ C), v.2 1 i) ≠ 0)
    Game.advantage ((multiAdditiveReal 1 0 (0 : Negacyclic (ZMod 4) 1) cts C).map test)
      ((multiAdditiveSim 1 0 cts (fun _ => 0) C hC).map test) = 1 := by
  let C : Finset (Fin 2) := {0}
  let hC : C ≠ Finset.univ := by decide
  let cts : Fin 2 → Ciphertext 1 4 := ![⟨1, 0⟩, ⟨1, 1⟩]
  exact multiAdditive_zeroSmudging_advantage_eq_one 1 (0 : Negacyclic (ZMod 4) 1)
    cts (fun _ => 0) 1
    (fun h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [cts, Ciphertext.phase, mul_zero, sub_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, Negacyclic.coeffs_one, Negacyclic.coeffs_zero] at h0
      exact absurd h0 (by decide))
    C hC

/-- Concrete `< 1` threshold BFV and BGV decryption-error games (`e = 1`, `B_e = 1`, `B_sm = 64`)
for instantiated keys `(s, s_share, a, m)` and exact `= 1` full-step overflow failure under
`e = Δ • 1` at `d = 1, t = 2, q = 2048`. -/
example :
    let s : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 3
    let s_share : Fin 2 → Negacyclic (ZMod 2048) 1 :=
      ![Negacyclic.ofCoeffs fun _ => 1, Negacyclic.ofCoeffs fun _ => 2]
    let a : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 5
    let m : Negacyclic (ZMod 2) 1 := 1
    let errLaw : PMF (Negacyclic ℤ 1) := PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ℤ))
    Game.succProbability (bfvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a errLaw m) < 1 ∧
      Game.succProbability (bgvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a errLaw m) < 1 ∧
      Game.succProbability (bfvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a (PMF.pure ((BFV.delta 2048 2 : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)))
        m) = 1 := by
  let s : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 3
  let s_share : Fin 2 → Negacyclic (ZMod 2048) 1 :=
    ![Negacyclic.ofCoeffs fun _ => 1, Negacyclic.ofCoeffs fun _ => 2]
  have hs : ∑ i ∈ (Finset.univ : Finset (Fin 2)), s_share i = s := by
    ext i
    rw [Fin.eq_zero i]
    decide
  let a : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 5
  let m : Negacyclic (ZMod 2) 1 := 1
  let errLaw : PMF (Negacyclic ℤ 1) := PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ℤ))
  have htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin 1, |e.coeffs k| ≤ (1 : ℤ)} ≤
      ((0 : ℝ≥0) : ENNReal) := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  refine ⟨?_, ?_, ?_⟩
  · exact (succProbability_bfvThresholdDecodeErrorGame_le Finset.univ s s_share hs a
      errLaw m (B_e := 1) (by decide) htail).trans_lt (by norm_num)
  · exact (succProbability_bgvThresholdDecodeErrorGame_le Finset.univ s s_share hs a
      errLaw m (B_e := 1) (by decide) htail).trans_lt (by norm_num)
  · exact succProbability_bfvThresholdDecodeErrorGame_shift_eq_one Finset.univ (by decide)
      (by decide) s s_share hs a m (by decide)

/-- Concrete non-vacuous finite-control transfer from uniform-noise rank-1 `ModuleLWE` (checking
the resulting bound `< 1` at `κ = 0`). -/
example :
    let secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4))) :=
      fun _ => PMF.uniformOfFintype _
    let error : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4))) :=
      fun _ => PMF.uniformOfFintype _
    ∃ bound : ℕ → ControlProfile → ℝ≥0,
      (∀ B, bound 0 B < 1) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 2)
            secret error (fun _ => 0) (fun _ => {0}) κ) (W κ))
        (fun W κ => distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 2)
            secret error (fun _ => 1) (fun _ => {0}) κ) (W κ))
        WithinDistinguisherControl bound := by
  intro secret error
  have hpow : ComputableInPolyTime (fun κ => (2 : ℕ) ^ (κ + 4)) encUnary encNat := by polytime
  have hm0 : ComputableInPolyTime (fun κ => coeffResidues (0 : Negacyclic (ZMod (2 ^ (κ + 4))) 1))
      encUnary (encList encNat) := by
    have heq : (fun κ => coeffResidues (0 : Negacyclic (ZMod (2 ^ (κ + 4))) 1)) =
        fun _ => [0] := funext fun κ => by
      simp [coeffResidues, flattenPolyVec, Function.uncurry]
    rw [heq]
    polytime
  have hm1 : ComputableInPolyTime (fun κ => coeffResidues (1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1))
      encUnary (encList encNat) := by
    have heq : (fun κ => coeffResidues (1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1)) =
        fun _ => [1] := funext fun κ => by
      have : Fact (1 < 2 ^ (κ + 4)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
      simp only [coeffResidues, flattenPolyVec, Function.comp_apply, Function.uncurry, mul_one,
        List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
      have h1 : ∀ i : Fin 1,
          ((1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1).coeffs i).val = 1 := fun i => by
        rw [Fin.eq_zero i]
        simpa using ZMod.val_one (2 ^ (κ + 4))
      exact h1 _
    rw [heq]
    polytime
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, htrans⟩ :=
    corruptShareCt_controlWithin_of_moduleLWE (fun _ => 1) (fun κ => 2 ^ (κ + 4))
      (fun _ => 2) (fun κ => κ + 2) (fun _ => 0) (fun _ => 1) (fun _ => {0})
      (fun _ => by decide) (by polytime) hpow (by polytime) hm0 hm1
  have hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => 0) := by
    intro κ _ W _
    have heq : ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4)) secret error κ =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) κ := by
      have hsample : ModuleLWE.sampleLaw (secret κ) (error κ) =
          PMF.uniformOfFintype _ := by
        have hinner (s : Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4)))
            (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ (κ + 4)))) :
            ((error κ).bind fun e => PMF.pure (A, ModuleLWE.sample A s e)) =
            (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4)))).map (A, ·) := by
          dsimp only [error, ModuleLWE.sample]
          exact PMF.uniformOfFintype_bind_add_left (moduleSISMap A s)
            (fun b => PMF.pure (A, b))
        unfold ModuleLWE.sampleLaw
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        simp_rw [hinner]
        rw [PMF.bind_const, ← PMF.uniformOfFintype_prod]
      rw [ModuleLWE.realEnsemble, hsample]
      rfl
    dsimp only
    rw [heq, Game.advantage_self]
  exact ⟨fun κ _ => 2 * (0 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ (κ + 2),
    fun _ => by norm_num, htrans secret error (fun _ _ => 0) hLWE⟩

/-- Concrete positive witness: statistical and computational indistinguishability on full-transcript
ensembles (including public `(q κ, cts κ, targets κ)`) with nonzero mask `ct.mask = 1` and
super-polynomial smudging `B_sm κ = 2 ^ κ`. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1 := fun _ => Negacyclic.ofCoeffs ![3]
    let cts : (κ : ℕ) → Fin 1 → Ciphertext 1 (q κ) := fun κ _ =>
      ⟨Negacyclic.ofCoeffs ![1],
        Negacyclic.ofCoeffs ![1] * s κ + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![1])⟩
    let targets : (κ : ℕ) → Fin 1 → Negacyclic (ZMod (q κ)) 1 := fun _ _ => 0
    StatisticallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) ∧
      ComputationallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) := by
  intro q s cts targets
  have hneg : Negligible fun κ => smudgingError 1 1 (2 ^ κ) := by
    refine negligible_of_le
      (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)) fun κ => ?_
    have hpow : (2 : ℝ≥0) ^ κ ≤ (2 * 2 ^ κ + 1 : ℕ) := by
      exact_mod_cast (show 2 ^ κ ≤ 2 * 2 ^ κ + 1 by omega)
    rw [smudgingError, one_div, inv_pow, one_mul, Nat.cast_one, one_div]
    exact inv_anti₀ (by positivity) hpow
  have hphase : ∀ κ (k : Fin 1),
      (cts κ k).phase (s κ) = targets κ k + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![1]) :=
    fun κ _ => by dsimp only [cts, targets, Ciphertext.phase]; rw [add_sub_cancel_left, zero_add]
  have he : ∀ (_ : ℕ) (_ : Fin 1) (r : Fin 1),
      |(Negacyclic.ofCoeffs ![(1 : ℤ)]).coeffs r| ≤ (1 : ℤ) :=
    fun _ _ r => by rw [Fin.eq_zero r]; simp
  exact ⟨multiAdditive_statisticallyIndistinguishable (fun _ => 1) q (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ κ) (fun _ => 1) s cts targets
      (fun _ _ => Negacyclic.ofCoeffs ![1]) hphase he
      (fun _ => {0}) (fun _ => by decide) (PolynomiallyBounded.const 1) hneg,
    multiAdditive_indistinguishable_of_negligible_smudging (fun _ => 1) q (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ κ) (fun _ => 1) s cts targets
      (fun _ _ => Negacyclic.ofCoeffs ![1]) hphase he
      (fun _ => {0}) (fun _ => by decide) (PolynomiallyBounded.const 1) hneg⟩

/-- Concrete PPT word-level zero-smudging break refuting `WithinDistinguisherControl` bounds
at `ct.mask = 0`. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) (fun _ => 0)
          (fun _ _ => ⟨0, 0 + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs fun _ => 1)⟩)
          (fun _ _ => 0) (fun _ => {0}) κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1)
          (fun _ _ => ⟨0, 0 + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs fun _ => 1)⟩)
          (fun _ _ => 0) (fun _ => {0}) (fun _ => by decide) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_multiAdditive_controlWithin_zeroSmudging (fun _ => 1) (fun _ => 4) (fun _ => 2)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => Negacyclic.ofCoeffs fun _ => 1)
    (fun _ h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [Negacyclic.coeffs_zero, Pi.zero_apply, castPoly] at h0
      exact absurd h0 (by decide))
    (fun _ => {0}) (fun _ => by decide) (fun _ _ => ⟨0, by norm_num⟩)

/-- Concrete PPT word-level zero-smudging break with nonzero mask (`ct.mask = 1`, `q κ = 2^(κ+1)`,
`e = 2^κ`, `n = 2`, `C = {0}`) refuting both `ComputationallyIndistinguishable` and
`WithinDistinguisherControl` bounds on the full-transcript ensembles. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 1)
    let s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1 := fun _ => Negacyclic.ofCoeffs ![1]
    let cts : (κ : ℕ) → Fin 1 → Ciphertext 1 (q κ) := fun κ _ =>
      ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![1 + (2 ^ κ : ZMod (q κ))]⟩
    let targets : (κ : ℕ) → Fin 1 → Negacyclic (ZMod (q κ)) 1 := fun _ _ => 0
    ¬ ComputationallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
            (fun _ => 0) (fun _ => 1) s cts targets (fun _ => {0}) κ) (W κ))
        (fun W κ => distinguishingGame
          (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
            (fun _ => 0) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  intro q s cts targets
  have hne : ∀ κ, (cts κ ⟨0, Nat.zero_lt_one⟩).phase (s κ) ≠ targets κ ⟨0, Nat.zero_lt_one⟩ := by
    intro κ h
    have h0 := congrArg (fun p : Negacyclic (ZMod (q κ)) 1 => p.coeffs 0) h
    have hmul : (Negacyclic.ofCoeffs ![1] * s κ).coeffs 0 = (1 : ZMod (q κ)) := by
      rw [Negacyclic.coeffs_mul, negacyclicMul]
      simp [s, rotMatrix, Matrix.mulVec, dotProduct]
    simp only [cts, targets, Ciphertext.phase, Negacyclic.coeffs_sub, Pi.sub_apply, hmul,
      Matrix.cons_val_zero, add_sub_cancel_left, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
    have hval : ((2 ^ κ : ℕ) : ZMod (q κ)).val = 2 ^ κ :=
      ZMod.val_natCast_of_lt (by
        dsimp only [q]
        rw [pow_succ]
        have := Nat.two_pow_pos κ
        omega)
    have hpow0 : (2 : ℕ) ^ κ = 0 := by
      rw [← hval, Nat.cast_pow, Nat.cast_ofNat, h0, ZMod.val_zero]
    exact pow_ne_zero κ two_ne_zero hpow0
  exact ⟨not_multiAdditive_indistinguishable_zeroSmudging_of_phase_ne q (fun _ => 2) (fun _ => 1)
      (fun _ => 1) s cts targets (fun _ => {0}) (fun _ => by decide) (fun _ => Nat.zero_lt_one)
      (Filter.Frequently.of_forall hne),
    not_multiAdditive_controlWithin_zeroSmudging_of_phase_ne q (fun _ => 2) (fun _ => 1)
      (fun _ => 1) s cts targets (fun _ => {0}) (fun _ => by decide) (fun _ => Nat.zero_lt_one)
      hne (fun _ _ => ⟨0, by norm_num⟩)⟩

/-- Concrete PPT word-level non-degenerate uniform-secret full-corruption break. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1)
          (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.pure 0) (fun _ => 0)
          (fun _ => Finset.univ) κ) (W κ))
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1)
          (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.pure 0) (fun _ => 1)
          (fun _ => Finset.univ) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_corruptShareCt_controlWithin_fullCorrupt (fun _ => 4) (by polytime)
    (fun _ => PMF.uniformOfFintype _) (fun _ => 1)
    (fun _ h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [Negacyclic.coeffs_one, Negacyclic.coeffs_zero] at h0
      exact absurd h0 (by decide))
    (fun _ _ => ⟨0, by norm_num⟩)

end ThresholdFHEConcrete

/-! ### Multi-Key RLWE Relinearization Compiled `@[csimp]` Scaling and Boundary Checks -/

section MultiKeyRelinScaling

open Cslib.Crypto.RLWE.MultiKey

-- Compiled `@[csimp]` evaluation of `MultiKey.bgvMul` at `n = 3, d = 16, q = 67108859, t = 3,
-- b = 9`, multiplying `m₁ = 1 + X^9` (party `0`) by `m₂ = 2 + X^8` (party `2`) across degree-16
-- negacyclic wrap-around `(1 + X^9) * (2 + X^8) = 2 + 2 X + X^8 + 2 X^9` in
-- `(ZMod 3)[X]/(X^16 + 1)`. Succeeds at `ℓ = 3` (`q ≤ 2 ^ 27`, within the worst-case
-- `mkRelinNoiseBound` decryption margin) and fails when under-decomposed at `ℓ = 1` (`q > 2 ^ 9`).
private def checkScaledMultiKeyBGVMul (ℓ : ℕ) : Bool :=
  let q := 67108859
  let t : ℕ := 3
  let b := 9
  let s : Fin 3 → Negacyclic (ZMod q) 16 := fun i =>
    Negacyclic.ofCoeffs fun p => if p.val = i.val then 1 else if p.val = i.val + 1 then -1 else 0
  let r : Fin 3 → Negacyclic (ZMod q) 16 := fun i =>
    Negacyclic.ofCoeffs fun p => if p.val = i.val + 2 then 1 else 0
  let a : Fin ℓ → Negacyclic (ZMod q) 16 := fun k =>
    Negacyclic.ofCoeffs fun p => ((1024 * (k.val + 1) + 17 * p.val + 3 : ℕ) : ZMod q)
  let a' : Fin ℓ → Negacyclic (ZMod q) 16 := fun k =>
    Negacyclic.ofCoeffs fun p => ((2048 * (k.val + 1) + 29 * p.val + 5 : ℕ) : ZMod q)
  let e : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun p => if p.val = 0 then 1 else 0
  let rks : Fin 3 → MKRelinKey 16 q ℓ := fun i =>
    { bVec := fun k => a k * s i + castPoly ((t : ℤ) • e)
      dVec := fun k => a k * r i + (2 ^ (k.val * b) : ZMod q) • s i + castPoly ((t : ℤ) • e)
      fVec := fun k => a' k * s i + (2 ^ (k.val * b) : ZMod q) • r i + castPoly ((t : ℤ) • e) }
  let m₁ : Negacyclic (ZMod t) 16 :=
    Negacyclic.ofCoeffs fun p => if p.val = 0 then 1 else if p.val = 9 then 1 else 0
  let m₂ : Negacyclic (ZMod t) 16 :=
    Negacyclic.ofCoeffs fun p => if p.val = 0 then 2 else if p.val = 8 then 1 else 0
  let ct₁ : MKCiphertext 3 16 q :=
    MKCiphertext.ofSingle 0 (BGV.encrypt t (s 0)
      (Negacyclic.ofCoeffs fun p => ((5000 * (p.val + 1) + 11 : ℕ) : ZMod q)) e m₁)
  let ct₂ : MKCiphertext 3 16 q :=
    MKCiphertext.ofSingle 2 (BGV.encrypt t (s 2)
      (Negacyclic.ofCoeffs fun p => ((7000 * (p.val + 1) + 13 : ℕ) : ZMod q)) e m₂)
  let v₁ : Negacyclic ℤ 16 := centerLiftPoly m₁ + (t : ℤ) • e
  let v₂ : Negacyclic ℤ 16 := centerLiftPoly m₂ + (t : ℤ) • e
  let prod := bgvMul b a' rks ct₁ ct₂
  decide (∀ p, |v₁.coeffs p| ≤ 4) &&
    decide (∀ p, |v₂.coeffs p| ≤ 2) &&
    (2 * (16 * 4 * 2 + t * mkRelinNoiseBound 3 16 b ℓ 1 1 1 1 1 + t * 3 * 1) < q) &&
    decide (bgvDecrypt t prod (fun i => mkPartial t prod i (s i) e) = m₁ * m₂)

#guard checkScaledMultiKeyBGVMul 3
#guard !checkScaledMultiKeyBGVMul 1

end MultiKeyRelinScaling

end CslibFrontierTests.Crypto.BFV
