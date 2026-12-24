/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging

import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Threshold Ring-LWE FHE and Polynomial Noise Smudging

Hub module re-exporting 1-round threshold decryption and unconditional statistical noise smudging
for Ring-LWE BFV and BGV ciphertexts over `Negacyclic (ZMod q) d`:

* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging`: `d`-dimensional polynomial
  noise smudging (`polyUniformPMF`, `polyUniformPMF_apply`, `mem_support_polyUniformPMF`,
  `polySmudging_closeTo`, `polySmudging_sub_closeTo`) wrapping `Cslib.Probability.sampleBox` with
  statistical distance `≤ ((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1)`.
* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt`: 1-round threshold BFV and BGV
  partial decryption and combination for additive `n`-of-`n` secret sharing
  (`bfv_decrypt_correct`, `bgv_decrypt_correct`) and arbitrary monotone access structures via
  `replicatedAccessScheme` (`replicatedOwner`, `replicatedEffectiveShare`,
  `bfv_replicated_decrypt_correct`, `bgv_replicated_decrypt_correct`).
* `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`: unconditional statistical
  simulation of 1-round partial-decryption transcripts — both single-ciphertext (`dist`) and
  fixed-`Q` shared-key multi-ciphertext (`CloseTo`) — for additive `n`-of-`n` sharing
  (`partialDecrypt_sim_dist_le`, `bfv_partialDecrypt_sim_dist_le`,
  `bgv_partialDecrypt_sim_dist_le`, `MultiAdditiveView`, `multiAdditiveReal`, `multiAdditiveSim`,
  `partialDecrypt_multi_closeTo`) and general monotone access structures via
  `replicatedAccessScheme` (`replicated_partialDecrypt_sim_dist_le`,
  `bfv_replicated_partialDecrypt_sim_dist_le`, `bgv_replicated_partialDecrypt_sim_dist_le`,
  `MultiReplicatedView`, `multiReplicatedReal`, `multiReplicatedSim`,
  `replicated_partialDecrypt_multi_closeTo`).

## Scope

The three modules directly re-exported here (`Smudging`, `Decrypt`, and `Simulation`) provide
self-contained statistical-distance, `CloseTo`, and deterministic decryption statements over
`Negacyclic (ZMod q) d` (zero computational assumptions) for 1-round static passive partial
decryption — both single-ciphertext and fixed-`Q` shared-key multi-ciphertext transcripts with
bounded phase noise; adaptive corruption and distributed key generation are outside scope. Concrete
`ℝ≥0` smudging bounds (`smudgingError`), uniform `Q`-ciphertext `smudgingError` corollaries, exact
1D tightness and `B_sm = 0` breaks, finite-control computational bounds, and parameter-degeneration
/ small-parameter break witnesses live in the sibling modules `ThresholdFHE.Concrete.Smudging` and
`ThresholdFHE.Concrete`. Primary paper PDFs were not locally inspected for internal theorem or
section locators, and no `CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993], Journal of Cryptology 1993.
-/

section NonVacuityWitness

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.ThresholdFHE Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Probability.PMF

/-- External `module` non-vacuity check (`d = 4, n = 3, t = 2, B_e = 1, B_sm = 64, q = 2048`):
simultaneous 3-party additive and `(2, 3)` replicated BFV/BGV correctness and `≤ 4 / 129`
statistical simulation distance for disjoint and overlapping corrupt sets without `import all`. -/
private example :
    let s : Negacyclic (ZMod 2048) 4 := castPoly (Negacyclic.ofCoeffs ![1, 0, -1, 1])
    let sh1 : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![317, 1024, 511, 888]
    let sh2 : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![705, 512, 999, 123]
    let shares : Fin 3 → Negacyclic (ZMod 2048) 4 := ![sh1, sh2, s - sh1 - sh2]
    let m : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
    let a : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![19, 211, 777, 1543]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let sm : Fin 3 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![64, -32, 17, -64],
        Negacyclic.ofCoeffs ![-45, 64, -64, 21],
        Negacyclic.ofCoeffs ![12, -19, 64, -55]]
    let A := AccessStructure.threshold (Fin 3) 2
    let ct_bfv := BFV.encrypt 2 s a e m
    let ct_bgv := BGV.encrypt 2 s a e m
    let S2 : Finset (Fin 3) := {0, 1}
    let C1 : Finset (Fin 3) := {2}
    let C1_ov : Finset (Fin 3) := {0}
    bfvDecrypt 2 Finset.univ ct_bfv (fun i => bfvPartial ct_bfv (shares i) (sm i)) = m ∧
    bgvDecrypt 2 Finset.univ ct_bgv (fun i => bgvPartial 2 ct_bgv (shares i) (sm i)) = m ∧
    (∀ r : ReplicatedKey A (Negacyclic (ZMod 2048) 4),
      bfvDecrypt 2 S2 ct_bfv (fun i => bfvPartial ct_bfv
        (replicatedEffectiveShare A S2 (by simp [A, S2]) i
          ((replicatedAccessScheme A _ (by simp [A])).share r s i))
        (sm i)) = m ∧
      bgvDecrypt 2 S2 ct_bgv (fun i => bgvPartial 2 ct_bgv
        (replicatedEffectiveShare A S2 (by simp [A, S2]) i
          ((replicatedAccessScheme A _ (by simp [A])).share r s i))
        (sm i)) = m) ∧
    dist (polyUniformPMF 4 64 |>.map (castPoly (q := 2048)))
        ((polyUniformPMF 4 64 |>.map (· + e)).map (castPoly (q := 2048))) ≤ (4 : ℝ) / 129 ∧
    dist (bfvAdditiveReal 64 s ct_bfv S2) (bfvAdditiveSim 64 ct_bfv m S2 (by decide)) ≤
      (4 : ℝ) / 129 ∧
    dist (bgvAdditiveReal 2 64 s ct_bgv S2) (bgvAdditiveSim 2 64 ct_bgv m S2 (by decide)) ≤
      (4 : ℝ) / 129 ∧
    dist (bfvReplicatedReal A (by simp [A]) S2 (by simp [A, S2]) 64 s ct_bfv C1)
        (bfvReplicatedSim A S2 (by simp [A, S2]) 64 ct_bfv m C1 (by simp [A, C1])) ≤
      (4 : ℝ) / 129 ∧
    dist (bgvReplicatedReal A (by simp [A]) S2 (by simp [A, S2]) 2 64 s ct_bgv C1)
        (bgvReplicatedSim A S2 (by simp [A, S2]) 2 64 ct_bgv m C1 (by simp [A, C1])) ≤
      (4 : ℝ) / 129 ∧
    dist (bfvReplicatedReal A (by simp [A]) S2 (by simp [A, S2]) 64 s ct_bfv C1_ov)
        (bfvReplicatedSim A S2 (by simp [A, S2]) 64 ct_bfv m C1_ov (by simp [A, C1_ov])) ≤
      (4 : ℝ) / 129 ∧
    dist (bgvReplicatedReal A (by simp [A]) S2 (by simp [A, S2]) 2 64 s ct_bgv C1_ov)
        (bgvReplicatedSim A S2 (by simp [A, S2]) 2 64 ct_bgv m C1_ov (by simp [A, C1_ov])) ≤
      (4 : ℝ) / 129 := by
  extract_lets s sh1 sh2 shares m a e sm A ct_bfv ct_bgv S2 C1 C1_ov
  have hEmpty : ¬ A.authorized ∅ := by simp [A]
  have hS2 : A.authorized S2 := by simp [A, S2]
  have hC1 : ¬ A.authorized C1 := by simp [A, C1]
  have hC1_ov : ¬ A.authorized C1_ov := by simp [A, C1_ov]
  have hS2_ne : S2 ≠ Finset.univ := by decide
  have hsum : ∑ i : Fin 3, shares i = s := by
    simp only [Fin.sum_univ_three, shares, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    abel
  have he : ∀ k : Fin 4, |e.coeffs k| ≤ (1 : ℤ) := fun k => by fin_cases k <;> decide
  have hsm : ∀ (i : Fin 3) (k : Fin 4), |(sm i).coeffs k| ≤ (64 : ℤ) :=
    fun i k => by fin_cases i <;> fin_cases k <;> decide
  have hph_bfv : ct_bfv.phase s = castPoly ((BFV.delta 2048 2 : ℤ) • BFV.plainLift m + e) :=
    BFV.phase_encrypt 2 s a e m
  have hph_bgv : ct_bgv.phase s = castPoly (centerLiftPoly m + ((2 : ℕ) : ℤ) • e) :=
    BGV.phase_encrypt 2 s a e m
  have hv_bgv : ∀ k : Fin 4, |(centerLiftPoly m + ((2 : ℕ) : ℤ) • e).coeffs k| ≤ (3 : ℤ) :=
    fun k => by fin_cases k <;> decide
  have hmod_bgv : castPoly (q := 2) (centerLiftPoly m + ((2 : ℕ) : ℤ) • e) = m := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have h4129 : (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (2 * ((64 : ℕ) : ℝ) + 1) = (4 : ℝ) / 129 := by
    norm_num
  have hS2_card : S2.card = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bfv_decrypt_correct s shares hsum ct_bfv m e sm hph_bfv he hsm (by decide)
  · exact bgv_decrypt_correct s shares hsum ct_bgv
      (centerLiftPoly m + ((2 : ℕ) : ℤ) • e) m sm hph_bgv hmod_bgv hv_bgv hsm (by decide)
  · intro r
    exact ⟨bfv_replicated_decrypt_correct A hEmpty S2 hS2 r s ct_bfv m e sm
        hph_bfv he (fun i _ => hsm i) (by rw [hS2_card]; norm_num),
      bgv_replicated_decrypt_correct A hEmpty S2 hS2 r s ct_bgv
        (centerLiftPoly m + ((2 : ℕ) : ℤ) • e) m sm hph_bgv hmod_bgv hv_bgv
        (fun i _ => hsm i) (by rw [hS2_card]; norm_num)⟩
  · exact (Cslib.Probability.closeTo_coe_iff_dist_le.mp
      ((polySmudging_closeTo e he).map (castPoly (q := 2048)))).trans_eq (by
        push_cast
        norm_num)
  · exact (bfv_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      s ct_bfv m e hph_bfv he S2 hS2_ne).trans_eq h4129
  · exact (bgv_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      s ct_bgv m e hph_bgv he S2 hS2_ne).trans_eq h4129
  · exact (bfv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      A hEmpty S2 hS2 s ct_bfv m e hph_bfv he C1 hC1).trans_eq h4129
  · exact (bgv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      A hEmpty S2 hS2 s ct_bgv m e hph_bgv he C1 hC1).trans_eq h4129
  · exact (bfv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      A hEmpty S2 hS2 s ct_bfv m e hph_bfv he C1_ov hC1_ov).trans_eq h4129
  · exact (bgv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      A hEmpty S2 hS2 s ct_bgv m e hph_bgv he C1_ov hC1_ov).trans_eq h4129

end NonVacuityWitness
