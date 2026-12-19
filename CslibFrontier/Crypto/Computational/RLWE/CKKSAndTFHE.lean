/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance

/-!
# CKKS `IND-CPA^D`, Li–Micciancio Key-Recovery Separation, and TFHE Blind-Rotation Noise Variance

Umbrella module publicly re-exporting three FHE depth components built directly on
`CslibFrontier.Crypto.Computational.RLWE.CKKS`, `CslibFrontier.Crypto.Computational.RLWE.TFHE`,
`CslibFrontier.Crypto.Computational.RLWE.RGSW`, and
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging`:

1. **Approximate HE `IND-CPA^D` security & noise-flooding restoration**
   (`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD`):
   * Structured stateful `IND-CPA^D` oracle (`ApproxHEScheme`, `INDCPADEntry`, `INDCPADState`,
     `INDCPADQuery`, `indCPADOracle`, `indCPADRealGame`, `indCPADAdvantage`) restricting decryption
     queries to matching plaintext entries (`m₀ = m₁`).
   * Exact game-law equivalence at `q_D = 0` with passive `IND-CPA`
     (`indCPADRealGame_eq_passive_of_decQueryBounded_zero`) and simulated-to-passive game-law
     equivalence (`indCPADSimGame_eq_indCPAGame_toPassiveAdversary`).
   * Smudging / noise-flooding restoration theorem (`indCPADAdvantage_le_sim_add_two_mul`,
     `indCPADGuessAdvantage_le_sim_add_mul`): bounding `IND-CPA^D` advantage by
     `indCPADSimAdvantage + 2 * q_D * δ` whenever each valid decryption query is within
     total-variation distance `δ` of a key-independent simulator, instantiated for fresh CKKS
     encryptions (`Op = Empty`) via `ThresholdFHE.polySmudging_closeTo`.
2. **Li–Micciancio key-recovery attack & one-time passive vs. `IND-CPA^D` separation on CKKS**
   (`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio`):
   * General algebraic key recovery (`recoverSecret_encrypt_eq`, `recoverSecret_of_decrypt_eq`)
     over `Negacyclic (ZMod q) d` for both centered-lift phase and complex-slot `CKKS.decrypt`.
   * One-time (single-ciphertext) passive indistinguishability of unit-mask CKKS for arbitrary/short
     secrets directly from rank-1 `DecisionModuleLWEWith` with zero novel assumptions
     (`unitMask_oneTime_advantage_le_prime`, `unitMask_oneTime_indistinguishable_of_moduleLWEWith`,
     `unitMask_oneTime_indistinguishable_of_moduleLWEWith_prime`, plus unconditional one-time-pad
     equality `unitMaskCiphertextLaw_uniformSecret_eq` for a uniform secret).
   * Explicit 1-decryption-query `IND-CPA^D` break witnesses achieving exact advantage `1` on
     unit-mask CKKS (`indCPADAdvantage_unitMaskCKKSScheme_eq_one`,
     `indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one`) and exact advantage
     `card R_qˣ / card R_q` (`= 1 - 1 / q` for prime `q`, `d = 1`) on unmodified
     `CKKS.ciphertextLaw` (`indCPADAdvantage_standardCKKSScheme_eq`,
     `indCPADAdvantage_standardCKKSScheme_prime_eq`).
3. **TFHE external-product & `n`-step blind-rotation additive noise-variance bounds**
   (`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance`):
   * Monomial rotation isometry (`coeffs_negacyclicMonomial_mul`,
     `variance_negacyclicMonomial_mul`).
   * Exact additive blind-rotation noise decomposition (`blindRotateNoise`,
     `phase_blindRotate_eq_blindRotateNoise`).
   * External-product variance bound `≤ 2 * ℓ * d * (2 ^ b - 1)² * σ²`
     (`variance_rgswExtNoise_le`) and `n`-step adaptive blind-rotation additive variance bound
     `≤ n * (2 * ℓ * d * (2 ^ b_g - 1)² * σ²)` (`variance_blindRotateNoise_le`).
   * Chebyshev tail-probability corollaries (`blindRotateNoise_chebyshev_coeff_le`,
     `blindRotateNoise_chebyshev_linf_le`) linked directly to `TFHE.pbsNoiseMarginOK` and
     `TFHE.pbsDecodeErrorGame` (`succProbability_pbsDecodeErrorGame_le_of_variance`,
     `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance`).

## References

* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/
