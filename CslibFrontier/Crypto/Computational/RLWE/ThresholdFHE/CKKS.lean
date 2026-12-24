/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-Round Threshold CKKS Decryption and Single-Honest-Party IND-CPA^D Flooding

Formalizes 1-round threshold approximate decryption and single-honest-party smudging for CKKS over
`Negacyclic (ZMod q) d` on top of `CslibFrontier.Crypto.Computational.RLWE.CKKS` and the threshold
FHE infrastructure in `Decrypt`, `Simulation`, `Shamir`, and `CKKSAndTFHE.INDCPAD`. Background:
threshold FHE decryption and noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], Shamir secret sharing [Shamir1979], CKKS
approximate arithmetic [CheonKimKimSong2017], and IND-CPA^D security for approximate HE
[LiMicciancio2021].

1. **1-round threshold CKKS approximate decryption** (`ckksDecrypt`,
   `ckks_decrypt_approx_error_of_sum`, `ckks_replicated_decrypt_approx_error_le`,
   `ckksShamirDecrypt`, `ckks_shamir_decrypt_approx_error_of_lagrange_le`,
   `ckks_shamir_decrypt_approx_error_le`): supports additive `n`-of-`n`, monotone `AccessStructure`
   via `replicatedAccessScheme`, and `(k + 1)`-of-`n` Shamir sharing (absorbing `(n!) ^ 2` directly
   into the real scaling factor `Δ`, with no `Nat.Coprime (Nat.factorial n) t` requirement).
2. **Single-honest-party flooding and `IND-CPA^D` security** (`ckksThresholdDecPMF`,
   `ckksThresholdIdealDecPMF`, `ckksThresholdDecPMF_coeff_error_le`,
   `closeTo_ckksThresholdDec_ideal`, `ckksThresholdFreshScheme`,
   `ckksThresholdFreshScheme_dec_error_le`, `indCPADAdvantage_ckksThresholdFreshScheme_le`):
   parameterized by a corrupt coalition `C : Finset (Fin n)`, pairing the combined decryption output
   with the corrupt coalition's own semi-honest smudging coins `(e_sm i)_{i ∈ C}` (and exposing
   corrupt shares in `PK`). When `C ≠ Finset.univ`, pivoting on the honest party
   `canonicalHonest C hC ∉ C` absorbs `e` while leaving all remaining coins (including `C`'s)
   unchanged, yielding `CloseTo` distance `(d * B_e) / (2 * B_sm + 1)` independent of `n` and a
   concrete `IND-CPA^D` statistical-simulation step on fresh encryptions. When `C = Finset.univ`,
   subtracting the exposed corrupt smudging coins breaks flooding with `Game.advantage = 1`.

## Scope

* Contrast with related library modules:
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean` treats exact 1-round
    BFV/BGV threshold decryption.
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` treats exact Shamir
    BFV/BGV decryption requiring `Nat.Coprime n! t`.
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean` and `Shamir.lean` cover
    multi-query partial-decryption transcripts directly via `partialDecrypt_multi_closeTo`,
    `replicated_partialDecrypt_multi_closeTo`, and `multiShamir_closeTo` (instantiated at
    `scale = 1` for CKKS; no duplicate CKKS wrappers are added here).
  - `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean` instantiates single-key
    `ckksFloodedFreshScheme` (`PK = Unit`).
* `INDCPAD.ApproxHEScheme` models combined-output decryption (with the corrupt coalition's own
  semi-honest smudging coins `(e_sm i)_{i ∈ C}` exposed in `Out`) rather than individual honest
  partial decryptions `(p_i)_{i ∉ C}`, since `INDCPAD.indCPADSimOracle`'s `sim : PK → M → PMF Out`
  does not take the ciphertext `ct`. Individual partial-decryption transcripts are directly covered
  by `partialDecrypt_multi_closeTo`, `replicated_partialDecrypt_multi_closeTo`, and
  `multiShamir_closeTo` at `scale = 1`.
* `ckksThresholdFreshScheme` covers fresh encryptions (`Op = Empty`) with semi-honest corrupt
  shares exposed in `PK` and yields a concrete `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` statistical-
  simulation step (`s_share` sums to `s`; fresh encryption randomness and smudging randomness are
  conditionally independent given `s_share`), providing no `IsOraclePPT` witness for
  `toPassiveAdversary`, no computational RLWE reduction, no malicious/active corrupt smudging
  noise, no leveled homomorphic `Eval` queries, and no runtime bounds.
* No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.ckksDecrypt` (interface lemma `ckksDecrypt_eq`): 1-round
  additive/replicated threshold CKKS approximate decryption via `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirDecrypt` (interface lemma `ckksShamirDecrypt_eq`):
  1-round Shamir threshold CKKS approximate decryption absorbing `(n!) ^ 2` into `Δ`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdIdealDecPMF`: real and plaintext-only ideal `n`-party
  flooded threshold CKKS decryption distributions returning `(out, (e_sm i)_{i ∈ C})`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdFreshScheme`: `n`-party additive threshold CKKS
  `INDCPAD.ApproxHEScheme` exposing corrupt coalition shares `C` in `PK` and corrupt smudging coins
  in `Out` (`Op = Empty`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.ckks_decrypt_approx_error_of_sum`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_replicated_decrypt_approx_error_le`: additive and monotone
  access-structure 1-round threshold CKKS decryption error bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckks_shamir_decrypt_approx_error_of_lagrange_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_shamir_decrypt_approx_error_le`: Shamir 1-round threshold
  CKKS decryption `(n!) ^ 2`-canceled error bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdDecPMF_coeff_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_ckksThresholdDec_ideal`: support error bound and
  `n`-independent single-honest-party flooding `CloseTo` bound for `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdFreshScheme_dec_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksThresholdFreshScheme_le`: paired
  approximate correctness and `IND-CPA^D` statistical-simulation step for
  `ckksThresholdFreshScheme`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. 1-Round Threshold CKKS Approximate Decryption -/

/-- Final 1-round threshold CKKS approximate decryption from combined partial decryptions (reusing
`CKKS.decrypt`). -/
noncomputable def ckksDecrypt {d q : ℕ} {ι : Type*} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset ι) (ct : Ciphertext d q) (partials : ι → Negacyclic (ZMod q) d) :
    Fin (d / 2) → ℂ :=
  CKKS.decrypt hd Δ 0 ⟨0, combine S ct partials⟩

/-- Exact specification of `ckksDecrypt` as centered decoding of `combine S ct partials`. -/
theorem ckksDecrypt_eq {d q : ℕ} {ι : Type*} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset ι) (ct : Ciphertext d q) (partials : ι → Negacyclic (ZMod q) d) :
    ckksDecrypt hd Δ S ct partials = CKKS.decode hd Δ (centerLiftPoly (combine S ct partials)) := by
  ext j
  simp only [ckksDecrypt, CKKS.decrypt_apply, Ciphertext.phase, mul_zero, sub_zero]

/-- General coalition 1-round threshold CKKS approximate decryption error bound for any additive
sharing `∑ i ∈ S, s_share i = s` with no wrap-around on `m + e - ∑ i ∈ S, e_sm i`. -/
theorem ckks_decrypt_approx_error_of_sum {d q B_e B_sm : ℕ} {ι : Type*}
    (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (S : Finset ι)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : ι → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hnowrap : ∀ r : Fin d, |((m + e - ∑ i ∈ S, e_sm i).coeffs r : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksDecrypt hd Δ S ct (fun i => partialScaled 1 ct (s_share i) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  let v := m + e - ∑ i ∈ S, e_sm i
  have hph0 : Ciphertext.phase 0
      ⟨0, combine S ct fun i => partialScaled 1 ct (s_share i) (e_sm i)⟩ = castPoly v := by
    rw [Ciphertext.phase, mul_zero, sub_zero, combine_scaled_eq S 1 s s_share hs ct e_sm, hphase,
      one_smul, map_sub]
  refine CKKS.decrypt_approx_error_le hd hΔ 0 _ v target hph0 hnowrap (fun j' => ?_) j
  have hrew : CKKS.embedInt hd v j' - (Δ : ℂ) * target j' =
      (CKKS.embedInt hd m j' - (Δ : ℂ) * target j') +
        CKKS.embedInt hd (e - ∑ i ∈ S, e_sm i) j' := by
    rw [show v = m + (e - ∑ i ∈ S, e_sm i) by simp only [v]; ring, map_add, Pi.add_apply]
    ring
  have herr_bd : ∀ r : Fin d,
      |((e - ∑ i ∈ S, e_sm i).coeffs r : ℝ)| ≤ (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) := by
    intro r
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    have hsum : |((∑ i ∈ S, e_sm i).coeffs r : ℝ)| ≤ (S.card : ℝ) * (B_sm : ℝ) := by
      exact_mod_cast (by simpa only [Finset.sum_const, nsmul_eq_mul] using
        Negacyclic.abs_sum_coeffs_le S e_sm r (fun i hi => hsm i hi r) :
        |(∑ i ∈ S, e_sm i).coeffs r| ≤ (S.card : ℤ) * (B_sm : ℤ))
    exact (abs_sub _ _).trans (add_le_add (by exact_mod_cast he r) hsum)
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add (hm j') (CKKS.norm_embedInt_le hd _ herr_bd j'))

/-- General monotone access structure 1-round threshold CKKS decryption bound via
`replicatedAccessScheme` and `replicatedEffectiveShare`. -/
theorem ckks_replicated_decrypt_approx_error_le {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d q B_e B_sm : ℕ} (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (m e : Negacyclic ℤ d) (e_sm : Party → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hnowrap : ∀ k : Fin d, |((m + e - ∑ i ∈ S, e_sm i).coeffs k : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksDecrypt hd Δ S ct (fun i => partialScaled 1 ct
        (replicatedEffectiveShare A S hS i ((replicatedAccessScheme A _ hempty).share r s i))
        (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ :=
  ckks_decrypt_approx_error_of_sum hd hΔ S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct m e e_sm target hphase hm he hsm hnowrap j

/-- Final 1-round Shamir threshold CKKS decryption from `shamirCombine`, absorbing `(n!) ^ 2` into
the real scaling factor `Δ` without requiring `Nat.Coprime (Nat.factorial n) t`. -/
noncomputable def ckksShamirDecrypt {d q n : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset (Fin n)) (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    Fin (d / 2) → ℂ :=
  CKKS.decrypt hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) 0 ⟨0, shamirCombine S ct partials⟩

/-- Exact specification of `ckksShamirDecrypt` as centered decoding at scale `(n!) ^ 2 * Δ`. -/
theorem ckksShamirDecrypt_eq {d q n : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset (Fin n)) (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    ckksShamirDecrypt hd Δ S ct partials =
      CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (centerLiftPoly (shamirCombine S ct partials)) := by
  ext j
  simp only [ckksShamirDecrypt, CKKS.decrypt_apply, Ciphertext.phase, mul_zero, sub_zero]

/-- Tight Lagrange-weighted 1-round Shamir threshold CKKS approximate decryption bound. -/
theorem ckks_shamir_decrypt_approx_error_of_lagrange_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let N : ℕ := Nat.factorial n ^ 2
    let L_sum : ℕ := ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs
    ‖ckksShamirDecrypt hd Δ S ct
        (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) j - target j‖ ≤
      ((N : ℝ) * ε_m + (d : ℝ) * ((N : ℝ) * (B_e : ℝ) + (L_sum : ℝ) * (B_sm : ℝ))) /
        ((N : ℝ) * Δ) := by
  let N : ℕ := Nat.factorial n ^ 2
  let err_poly : Negacyclic ℤ d :=
    (N : ℤ) • e - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  let v : Negacyclic ℤ d := (N : ℤ) • (m + e) -
    ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hΔ' : (0 : ℝ) < (N : ℝ) * Δ := mul_pos hN_pos hΔ
  have hph0 : Ciphertext.phase 0
      ⟨0, shamirCombine S ct fun i =>
        shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)⟩ = castPoly v := by
    rw [Ciphertext.phase, mul_zero, sub_zero,
      shamirCombine_scaled_eq 1 hkn hnq r s S hS ct e_sm, hphase, one_smul]
    dsimp only [v]
    rw [map_sub, BGV.castPoly_smul_nat]
  refine CKKS.decrypt_approx_error_le hd hΔ' 0 _ v target hph0 hnowrap (fun j' => ?_) j
  have hrew : CKKS.embedInt hd v j' - ((((N : ℝ) * Δ : ℝ)) : ℂ) * target j' =
      ((N : ℂ) * (CKKS.embedInt hd m j' - (Δ : ℂ) * target j')) +
        CKKS.embedInt hd err_poly j' := by
    rw [show v = (N : ℤ) • m + err_poly by simp only [v, err_poly, smul_add]; ring,
      map_add, Pi.add_apply, map_zsmul, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have herr_bd : ∀ l : Fin d, |((err_poly.coeffs l : ℝ))| ≤
      (N : ℝ) * (B_e : ℝ) + ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) *
        (B_sm : ℝ) := by
    intro l
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_sum, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hsum : |((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℤ) : ℝ)| ≤
        ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) * (B_sm : ℝ) := by
      have h1 : |∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l| ≤
          ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℤ) * (B_sm : ℤ) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs]
        exact mul_le_mul_of_nonneg_left (hsm i hi l) (Nat.cast_nonneg _)
      simpa only [← Int.cast_abs, Int.cast_mul, Int.cast_natCast] using
        (Int.cast_le (R := ℝ).mpr h1)
    exact (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast he l) (Nat.cast_nonneg _)) hsum)
  have hmN : ‖(N : ℂ) * (CKKS.embedInt hd m j' - (Δ : ℂ) * target j')‖ ≤ (N : ℝ) * ε_m := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hm j') (Nat.cast_nonneg _)
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add hmN (CKKS.norm_embedInt_le hd _ herr_bd j'))

/-- Clean `(n!) ^ 2`-canceled 1-round Shamir threshold CKKS approximate decryption bound:
bounding each `|lagrangeInt n S i| ≤ (n!) ^ 2` via `abs_lagrangeInt_le` cancels `(n!) ^ 2` from
the numerator and denominator. -/
theorem ckks_shamir_decrypt_approx_error_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksShamirDecrypt hd Δ S ct
        (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  have hlag := ckks_shamir_decrypt_approx_error_of_lagrange_le hkn hnq hd hΔ S hS r s ct m e
    e_sm target hphase hm he hsm hnowrap j
  let N : ℕ := Nat.factorial n ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_le : (∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) ≤ S.card * N := by
    calc ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs
        ≤ ∑ _i ∈ S, N := Finset.sum_le_sum fun i _ =>
          Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le (abs_lagrangeInt_le n S i))
      _ = S.card * N := by simp
  have hnum : ((N : ℝ) * ε_m + (d : ℝ) * ((N : ℝ) * (B_e : ℝ) +
        ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) * (B_sm : ℝ))) /
      ((N : ℝ) * Δ) ≤ (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
    have hL_R : ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) ≤
        (S.card : ℝ) * (N : ℝ) := by
      exact_mod_cast hL_le
    have hprod : (d : ℝ) * ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) *
        (B_sm : ℝ) * Δ ≤ (d : ℝ) * ((S.card : ℝ) * (N : ℝ)) * (B_sm : ℝ) * Δ := by
      gcongr
    rw [div_le_div_iff₀ (mul_pos hN_pos hΔ) hΔ]
    linarith [hprod]
  exact hlag.trans hnum

/-! ### 2. Single-Honest-Party Additive Flooding and IND-CPA^D Security (`C ⊂ Fin n`) -/

private theorem ofReal_smudging_eq_coe (d B_e B_sm : ℕ) :
    ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1)) =
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.coe_div (by positivity),
    ← Nat.cast_mul, ENNReal.ofReal_natCast, ENNReal.coe_natCast,
    show (2 * (B_sm : ℝ) + 1 : ℝ) = ((2 * B_sm + 1 : ℕ) : ℝ) by push_cast; rfl,
    show (2 * (B_sm : ℝ≥0) + 1 : ℝ≥0) = ((2 * B_sm + 1 : ℕ) : ℝ≥0) by push_cast; rfl,
    ENNReal.ofReal_natCast, ENNReal.coe_natCast]

/-- Real `n`-party additive threshold CKKS flooded decryption distribution for corrupt coalition
`C`: draws independent uniform smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` from
`polyUniformPMF d B_sm`, evaluates `partialScaled 1 ct (s_share i) (e_sm i)`, and outputs
`centerLiftPoly` of the combined phase paired with `C`'s own semi-honest smudging coins
`fun i : C => e_sm i.val`. -/
noncomputable def ckksThresholdDecPMF {d q n : ℕ} (C : Finset (Fin n)) (B_sm : ℕ)
    (s_share : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (centerLiftPoly (combine Finset.univ ct fun i => partialScaled 1 ct (s_share i) (e_sm i)),
      fun i : C => e_sm i.val)

/-- Ideal plaintext-only threshold CKKS flooded decryption simulator for corrupt coalition `C`:
draws fresh independent smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` and outputs
`(m.poly - ∑ i, e_sm i, fun i : C => e_sm i.val)` without using `s_share` or `ct`. -/
noncomputable def ckksThresholdIdealDecPMF {d M_max n : ℕ} (C : Finset (Fin n)) (B_sm : ℕ)
    (m : BoundedPoly d M_max) : PMF (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    (m.poly - ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val)

private theorem mem_support_pi_polyUniformPMF {d B_sm n : ℕ}
    {e_sm : Fin n → Negacyclic ℤ d}
    (he : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support)
    (i : Fin n) (r : Fin d) : |(e_sm i).coeffs r| ≤ (B_sm : ℤ) := by
  have hi : e_sm i ∈ (polyUniformPMF d B_sm).support := by
    rw [PMF.mem_support_iff] at he ⊢
    rw [piFintype_apply] at he
    exact (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ i)
  exact (mem_support_polyUniformPMF d B_sm (e_sm i)).mp hi r

private theorem centerLiftPoly_threshold_combine_eq {d q n M_max B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    {e_sm : Fin n → Negacyclic ℤ d}
    (hsm : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support) :
    centerLiftPoly (combine Finset.univ ct fun i => partialScaled 1 ct (s_share i) (e_sm i)) =
      m.poly + e - ∑ i : Fin n, e_sm i := by
  rw [combine_scaled_eq Finset.univ 1 s s_share hs ct e_sm, hphase, one_smul, ← map_sub,
    add_sub_assoc]
  refine CKKS.centerLiftPoly_castPoly_eq_of_real fun r => ?_
  have hsum : |((∑ i : Fin n, e_sm i).coeffs r : ℝ)| ≤ (n : ℝ) * (B_sm : ℝ) := by
    have hbd := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm r
      (fun i _ => mem_support_pi_polyUniformPMF hsm i r)
    exact_mod_cast (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hbd : |(∑ i : Fin n, e_sm i).coeffs r| ≤ (n : ℤ) * (B_sm : ℤ))
  rw [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply, Int.cast_add,
    Int.cast_sub]
  have htri :
      |((m.poly.coeffs r : ℝ) + ((e.coeffs r : ℝ) - ((∑ i : Fin n, e_sm i).coeffs r : ℝ)))| ≤
        |(m.poly.coeffs r : ℝ)| +
          (|(e.coeffs r : ℝ)| + |((∑ i : Fin n, e_sm i).coeffs r : ℝ)|) := by
    linarith [abs_add_le (m.poly.coeffs r : ℝ)
        ((e.coeffs r : ℝ) - ((∑ i : Fin n, e_sm i).coeffs r : ℝ)),
      abs_sub (e.coeffs r : ℝ) ((∑ i : Fin n, e_sm i).coeffs r : ℝ)]
  cast_linarith [m.bound r, he r, hsum, hnowrap, htri]

/-- Support-level coefficientwise and decoded-slot approximate correctness of
`ckksThresholdDecPMF`: under `2 * (M_max + B_e + n * B_sm) < q`, every supported output `y`
satisfies `|(y - m.poly).coeffs r| ≤ B_e + n * B_sm` and `CKKS.decode` error
`≤ d * (B_e + n * B_sm) / Δ`. -/
theorem ckksThresholdDecPMF_coeff_error_le {d q n M_max B_e B_sm : ℕ}
    (C : Finset (Fin n)) (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    {y : Negacyclic ℤ d} {coins : (i : C) → Negacyclic ℤ d}
    (hy : (y, coins) ∈ (ckksThresholdDecPMF C B_sm s_share ct).support) :
    (∀ r : Fin d, |(y - m.poly).coeffs r| ≤ (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ)) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m.poly j‖ ≤
        (d : ℝ) * ((B_e : ℝ) + (n : ℝ) * (B_sm : ℝ)) / Δ) := by
  rw [ckksThresholdDecPMF] at hy
  obtain ⟨e_sm, hsm, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  cases hpair
  rw [centerLiftPoly_threshold_combine_eq s s_share hs ct m e hphase he hnowrap hsm]
  have hcoeff : ∀ r : Fin d,
      |((m.poly + e - ∑ i : Fin n, e_sm i - m.poly).coeffs r)| ≤
        (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ) := by
    intro r
    rw [show m.poly + e - ∑ i : Fin n, e_sm i - m.poly = e - ∑ i : Fin n, e_sm i by ring,
      Negacyclic.coeffs_sub, Pi.sub_apply]
    have hsum := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm r
      (fun i _ => mem_support_pi_polyUniformPMF hsm i r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (abs_sub _ _).trans (add_le_add (he r) hsum)
  refine ⟨hcoeff, fun hd Δ hΔ j => ?_⟩
  rw [CKKS.decode_apply, CKKS.decode_apply, ← CKKS.embedInt_apply, ← CKKS.embedInt_apply,
    ← mul_sub, ← Pi.sub_apply, ← map_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hΔ, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  exact CKKS.norm_embedInt_le hd _ (fun r => by exact_mod_cast hcoeff r) j

/-- Single-honest-party flooding statistical-closeness bound: for any proper corrupt coalition
`C ≠ Finset.univ`, pivoting on the honest party `canonicalHonest C hC ∉ C` absorbs `e` while all
remaining smudging polynomials—including `C`'s exposed semi-honest coins `(e_sm i)_{i ∈ C}`—match
identically in real and ideal executions, yielding `CloseTo` distance `(d * B_e) / (2 * B_sm + 1)`
independent of `n`. -/
theorem closeTo_ckksThresholdDec_ideal {d q n M_max B_e B_sm : ℕ}
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q) :
    CloseTo (ckksThresholdDecPMF C B_sm s_share ct)
      (ckksThresholdIdealDecPMF (n := n) C B_sm m)
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have hmap_real : ckksThresholdDecPMF C B_sm s_share ct =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (m.poly + e - ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val) :=
    PMF.map_congr_on_support _ _ _ fun e_sm hsm => Prod.ext
      (centerLiftPoly_threshold_combine_eq s s_share hs ct m e hphase he hnowrap hsm) rfl
  let x₀ : ↥(Finset.univ : Finset (Fin n)) := ⟨canonicalHonest C hC, Finset.mem_univ _⟩
  have hnotC : x₀.val ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  have hpi_univ : (piFintype fun _ : Fin n => polyUniformPMF d B_sm) =
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B_sm).map
        (fun f i => f ⟨i, Finset.mem_univ i⟩) := by
    ext w
    rw [PMF.map_apply, tsum_eq_single (fun i => w i.val)]
    · simp only [piFintype_apply, ite_true]
      exact (Fintype.prod_equiv
        ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
        (fun i => polyUniformPMF d B_sm (w i.val))
        (fun i => polyUniformPMF d B_sm (w i)) fun _ => rfl).symm
    · exact fun f hf => ite_eq_right fun h =>
        absurd (funext fun ⟨i, _⟩ => congrFun h.symm i) hf
  have hsum_comb (z : Negacyclic ℤ d)
      (e_rem : ↥((Finset.univ : Finset (Fin n)).erase x₀.val) → Negacyclic ℤ d) :
      ∑ i : Fin n, combineFinsetElem x₀ z e_rem ⟨i, Finset.mem_univ i⟩ =
        z + ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀.val)]
    refine congrArg₂ (· + ·) (by simp [combineFinsetElem]) ?_
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).erase x₀.val)]
    simp only [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by
      simp [combineFinsetElem, show (⟨j, Finset.mem_univ j⟩ :
        ↥(Finset.univ : Finset (Fin n))) ≠ x₀ from
        fun h => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h)]
  have hcoins (z : Negacyclic ℤ d)
      (e_rem : ↥((Finset.univ : Finset (Fin n)).erase x₀.val) → Negacyclic ℤ d) (i : C) :
      combineFinsetElem x₀ z e_rem ⟨i.val, Finset.mem_univ i.val⟩ =
        e_rem ⟨i.val, Finset.mem_erase.mpr
          ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩ := by
    have hne : (⟨i.val, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin n))) ≠ x₀ :=
      fun h => hnotC (congrArg Subtype.val h ▸ i.property)
    simp [combineFinsetElem, hne]
  rw [hmap_real, ckksThresholdIdealDecPMF, hpi_univ,
    piFintype_finset_eq_bind_erase x₀ (fun _ => polyUniformPMF d B_sm)]
  simp only [_root_.PMF.map_bind]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  simp only [_root_.PMF.map_comp, Function.comp_def, hsum_comb, hcoins]
  let g : Negacyclic ℤ d → Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d) := fun x =>
    ((m.poly - ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j) - x,
      fun i : C => e_rem ⟨i.val, Finset.mem_erase.mpr
        ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩)
  rw [show (fun z => (m.poly + e - (z + ∑ j, e_rem j),
      fun i : C => e_rem ⟨i.val, Finset.mem_erase.mpr
        ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩)) = g ∘ (· - e) from
      funext fun z => Prod.ext (by dsimp [g]; abel) rfl,
    show (fun z => (m.poly - (z + ∑ j, e_rem j),
      fun i : C => e_rem ⟨i.val, Finset.mem_erase.mpr
        ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩)) = g from
      funext fun z => Prod.ext (by dsimp [g]; abel) rfl, ← _root_.PMF.map_comp]
  exact ofReal_smudging_eq_coe d B_e B_sm ▸
    (polySmudging_sub_closeTo (B_sm := B_sm) e he).symm.map g

/-- `n`-party additive threshold CKKS `INDCPAD.ApproxHEScheme` over `BoundedPoly d M_max`
(`Op = Empty`): samples `s ~ secretLaw`, additively splits `s` into `s_share : Fin n → _`,
exposes the corrupt coalition's shares `(i : C) → Negacyclic (ZMod q) d` in `PK`, encrypts under
`∑ i, s_share i` with fresh noise from `errorIntLaw`, and decrypts via `ckksThresholdDecPMF C`
(exposing `C`'s own semi-honest smudging coins in `Out`). -/
noncomputable def ckksThresholdFreshScheme {d q M_max n : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) (B_sm : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (BoundedPoly d M_max) (Ciphertext d q)
      ((i : C) → Negacyclic (ZMod q) d) (Fin n → Negacyclic (ZMod q) d)
      Empty (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d)) where
  keyGen :=
    have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
    secretLaw.bind fun s =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).map fun shares =>
        ⟨fun i : C => shares i.val, shares⟩
  enc _ s_share m := do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorIntLaw
    return CKKS.encrypt (∑ i : Fin n, s_share i) a m.poly e
  evalPlain op _ := op.elim
  evalCt _ op _ := op.elim
  dec s_share ct := ckksThresholdDecPMF C B_sm s_share ct

/-- Paired approximate correctness of `ckksThresholdFreshScheme` on fresh encryptions: under
`‖e‖_∞ ≤ B_e` and `2 * (M_max + B_e + n * B_sm) < q`, every supported ciphertext `ct` and
threshold decryption output `(y, coins)` satisfy coefficientwise error `≤ B_e + n * B_sm` and
`CKKS.decode` error `≤ d * (B_e + n * B_sm) / Δ`. -/
theorem ckksThresholdFreshScheme_dec_error_le {d q M_max n B_e B_sm : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    (s_C : (i : C) → Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (m : BoundedPoly d M_max) {ct : Ciphertext d q}
    (hct : ct ∈ ((ckksThresholdFreshScheme C hC B_sm secretLaw errorIntLaw).enc
      s_C s_share m).support)
    {y : Negacyclic ℤ d} {coins : (i : C) → Negacyclic ℤ d}
    (hy : (y, coins) ∈ ((ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw
      errorIntLaw).dec s_share ct).support) :
    (∀ r : Fin d, |(y - m.poly).coeffs r| ≤ (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ)) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m.poly j‖ ≤
        (d : ℝ) * ((B_e : ℝ) + (n : ℝ) * (B_sm : ℝ)) / Δ) := by
  dsimp only [ckksThresholdFreshScheme] at hct hy
  supp_cases hct with ⟨a, e, he, rfl⟩
  exact ckksThresholdDecPMF_coeff_error_le C (∑ i : Fin n, s_share i) s_share rfl _ m e
    (CKKS.phase_encrypt _ _ _ _) (herr e he) hnowrap hy

/-- Concrete `n`-party additive threshold CKKS `IND-CPA^D` statistical-simulation lemma
(`PK` exposes corrupt shares on `C ≠ Finset.univ`, `Out` exposes corrupt semi-honest smudging coins
`(e_sm i)_{i ∈ C}`, `Op = Empty`, fresh encryptions and smudging noise are conditionally
independent given `s_share`): this is a concrete `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` step, not an
end-to-end computational `IND-CPA^D` security theorem. When `‖e‖_∞ ≤ B_e` and
`2 * (M_max + B_e + n * B_sm) < q`, any `q_D`-decryption-query adversary's `IND-CPA^D` advantage is
bounded by `indCPADSimAdvantage` plus `2 * q_D * ((d * B_e) / (2 * B_sm + 1))` (with per-query
flooding distance independent of `n`). -/
theorem indCPADAdvantage_ckksThresholdFreshScheme_le {d q M_max n B_e B_sm : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    (A : INDCPADAdversary (BoundedPoly d M_max) (Ciphertext d q)
      ((i : C) → Negacyclic (ZMod q) d) Empty (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
        A ≤
      indCPADSimAdvantage
          (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
          (fun _ m => ckksThresholdIdealDecPMF (n := n) C B_sm m) A +
        2 * (q_D : ℝ≥0) * ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) := by
  let Inv : ((i : C) → Negacyclic (ZMod q) d) → (Fin n → Negacyclic (ZMod q) d) → Bool →
      INDCPADState (BoundedPoly d M_max) (Ciphertext d q) → Prop :=
    fun _ s_share b st => ∀ entry ∈ st.entries, ∃ e : Negacyclic ℤ d,
      entry.ct.phase (∑ i : Fin n, s_share i) =
        castPoly ((if b then entry.msg1 else entry.msg0).poly + e) ∧
      ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)
  have hcontract :
      INDCPADSmudgingContract
        (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
        (fun _ m => ckksThresholdIdealDecPMF (n := n) C B_sm m) Inv
        (((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) :=
    { init := fun _ _ _ entry hmem => by simp at hmem
      enc := fun b kp _ st m₀ m₁ ct hst hct entry hmem => by
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hst entry hmem
        · dsimp only [ckksThresholdFreshScheme] at hct
          supp_cases hct with ⟨a, e, he, rfl⟩
          exact ⟨e, CKKS.phase_encrypt _ _ _ _, herr e he⟩
      eval := fun _ _ _ _ op _ _ _ _ => op.elim
      dec := fun b kp _ st idx entry hst hidx heq => by
        obtain ⟨e, hph, he_bd⟩ := hst entry (List.mem_of_getElem? hidx)
        have hmsg : (if b then entry.msg1 else entry.msg0) = entry.msg0 := by
          cases b <;> simp [heq]
        rw [hmsg] at hph
        have hc := closeTo_ckksThresholdDec_ideal C hC (∑ i : Fin n, kp.sk i) kp.sk rfl entry.ct
          entry.msg0 e hph he_bd hnowrap
        dsimp only [ckksThresholdFreshScheme]
        simpa only [Nat.cast_mul] using hc }
  exact indCPADAdvantage_le_sim_add_two_mul
    (ckksThresholdFreshScheme C hC B_sm secretLaw errorIntLaw)
    (fun _ m => ckksThresholdIdealDecPMF (n := n) C B_sm m) Inv
    ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) hcontract A hq

/-! ### 3. Checked Non-Vacuity and Negative Witnesses -/

-- Witness 1a (joint-satisfiability instantiation): non-collapsed `d = 4, n = 3, S = {0, 1}`,
-- prime `q = 65537`, nonzero non-constant `s`, `m`, `e`, `e_sm`, and `Δ = 1000`, instantiating
-- `ckks_decrypt_approx_error_of_sum` with error `< 1`.
private example :
    let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let s₀ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 0, 1, -1]
    let s_share : Fin 3 → Negacyclic (ZMod 65537) 4 :=
      ![s₀, s - s₀, Negacyclic.ofCoeffs ![0, 1, 0, 1]]
    let m : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![10, -5, 3, 2]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e_sm : Fin 3 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![2, -1, 1, -2], Negacyclic.ofCoeffs ![-1, 1, 0, 1],
        Negacyclic.ofCoeffs ![1, 0, -1, 2]]
    let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m e
    let target : Fin 2 → ℂ := fun j => CKKS.decode (by decide : (4 : ℕ) ≠ 0) 1000 m j
    ∀ j : Fin 2, ‖ckksDecrypt (by decide : (4 : ℕ) ≠ 0) 1000 {0, 1} ct
        (fun i => partialScaled 1 ct (s_share i) (e_sm i)) j - target j‖ < 1 := by
  intro s s₀ s_share m e e_sm ct target j
  have hm : ∀ j' : Fin 2,
      ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) m j' - (1000 : ℂ) * target j'‖ ≤ 0 := fun j' => by
    have h1000 : ((1000 : ℝ) : ℂ) = 1000 := by norm_num
    simp only [target, CKKS.decode_apply, CKKS.embedInt_apply, h1000,
      mul_inv_cancel_left₀ (by norm_num : (1000 : ℂ) ≠ 0), sub_self, norm_zero, le_refl]
  have he : ∀ l : Fin 4, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hsm : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ l : Fin 4, |(e_sm i).coeffs l| ≤ (2 : ℤ) := by
    intro i _ l; fin_cases i <;> fin_cases l <;> decide
  have hs : ∑ i ∈ ({0, 1} : Finset (Fin 3)), s_share i = s := by simp [s_share]
  have hnw : ∀ l : Fin 4, |((m + e - ∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| <
      (65537 : ℝ) / 2 := by
    intro l
    have hm_bd : |m.coeffs l| ≤ 10 := by fin_cases l <;> decide
    have hs_bd : |(∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l| ≤ 2 * 2 := by
      simpa using Negacyclic.abs_sum_coeffs_le ({0, 1} : Finset (Fin 3)) e_sm l
        (fun i hi => hsm i hi l)
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply, Int.cast_sub,
      Int.cast_add]
    have htri : |((m.coeffs l : ℝ) + (e.coeffs l : ℝ)) -
        ((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| ≤
        |(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)| +
          |((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| := by
      linarith [abs_sub ((m.coeffs l : ℝ) + (e.coeffs l : ℝ))
          ((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ),
        abs_add_le (m.coeffs l : ℝ) (e.coeffs l : ℝ)]
    cast_linarith [hm_bd, he l, hs_bd, htri]
  refine (ckks_decrypt_approx_error_of_sum (B_e := 1) (B_sm := 2) (by decide) (by norm_num)
    {0, 1} s s_share hs ct m e e_sm target (CKKS.phase_encrypt _ _ _ _) hm he hsm hnw j).trans_lt
    (by norm_num [show ({0, 1} : Finset (Fin 3)).card = 2 by decide])

-- Witness 1b (joint-satisfiability instantiation): non-collapsed `d = 4, n = 3, k = 1, S = {0, 1}`,
-- prime `q = 65537`, nonzero non-constant `s`, `m`, `e`, `e_sm`, and `Δ = 1000`, instantiating
-- `ckks_shamir_decrypt_approx_error_le` with error `< 1`.
private example :
    ∃ (_ : Fact (Nat.Prime 65537)),
      let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
      let m : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![10, -5, 3, 2]
      let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
      let e_sm : Fin 3 → Negacyclic ℤ 4 :=
        ![Negacyclic.ofCoeffs ![2, -1, 1, -2], Negacyclic.ofCoeffs ![-1, 1, 0, 1],
          Negacyclic.ofCoeffs ![1, 0, -1, 2]]
      let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m e
      let r : Fin 4 → Shamir.Randomness (Shamir.zmodShamirParams (by decide : 1 < 3)
          (by decide : 3 < 65537)) := fun _ _ => 5
      let target : Fin 2 → ℂ := fun j => CKKS.decode (by decide : (4 : ℕ) ≠ 0) 1000 m j
      ∀ j : Fin 2, ‖ckksShamirDecrypt (by decide : (4 : ℕ) ≠ 0) 1000 {0, 1} ct
          (fun i => shamirPartial 3 1 ct (shamirShare _ _ r s i) (e_sm i)) j - target j‖ < 1 := by
  have hq : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  intro s m e e_sm ct r target j
  have hm : ∀ j' : Fin 2,
      ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) m j' - (1000 : ℂ) * target j'‖ ≤ 0 := fun j' => by
    have h1000 : ((1000 : ℝ) : ℂ) = 1000 := by norm_num
    simp only [target, CKKS.decode_apply, CKKS.embedInt_apply, h1000,
      mul_inv_cancel_left₀ (by norm_num : (1000 : ℂ) ≠ 0), sub_self, norm_zero, le_refl]
  have he : ∀ l : Fin 4, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hsm : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ l : Fin 4, |(e_sm i).coeffs l| ≤ (2 : ℤ) := by
    intro i _ l; fin_cases i <;> fin_cases l <;> decide
  have hnw : ∀ l : Fin 4, |(((Nat.factorial 3 ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l :
      ℝ)| < (65537 : ℝ) / 2 := by
    intro l
    have hm_bd : |m.coeffs l| ≤ 10 := by fin_cases l <;> decide
    have hsum_bd : |(∑ i ∈ ({0, 1} : Finset (Fin 3)),
        ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l| ≤ 2 * 36 * 2 := by
      refine (Negacyclic.abs_sum_coeffs_le _ _ l (B := fun _ => (36 * 2 : ℤ))
        fun i hi => ?_).trans_eq (by decide)
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul (by simpa [Nat.factorial] using abs_lagrangeInt_le 3 {0, 1} i)
        (hsm i hi l) (abs_nonneg _) (by norm_num)
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_add]
    have hfac : ((Nat.factorial 3 ^ 2 : ℤ) : ℝ) = 36 := by norm_num [Nat.factorial]
    rw [hfac]
    have h36 : |36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ))| =
        36 * |(m.coeffs l : ℝ) + (e.coeffs l : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    have htri : |36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ)) -
        ((∑ i ∈ ({0, 1} : Finset (Fin 3)),
          ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ)| ≤
        36 * (|(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)|) +
          |((∑ i ∈ ({0, 1} : Finset (Fin 3)),
            ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ)| := by
      linarith [abs_sub (36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ)))
          ((∑ i ∈ ({0, 1} : Finset (Fin 3)),
            ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ),
        abs_add_le (m.coeffs l : ℝ) (e.coeffs l : ℝ), h36]
    cast_linarith [hm_bd, he l, hsum_bd, htri]
  refine (ckks_shamir_decrypt_approx_error_le (B_e := 1) (B_sm := 2) (by decide) (by decide)
    (by decide) (by norm_num) {0, 1} (by decide) r s ct m e e_sm target
    (CKKS.phase_encrypt _ _ _ _) hm he hsm hnw j).trans_lt
    (by norm_num [show ({0, 1} : Finset (Fin 3)).card = 2 by decide])

-- Witness 2 (closed joint-satisfiability instantiation): `d = 4, n = 3, C = {0, 1}` with honest
-- party `2`, `M_max = 10, B_e = 1, B_sm = 100, q = 65537, q_D = 2`, concrete `secretLaw`,
-- `errorIntLaw := polyUniformPMF 4 1`, and a concrete 2-decryption-query adversary `A` with proved
-- `DecQueryBounded A 2`, instantiating `closeTo_ckksThresholdDec_ideal`,
-- `ckksThresholdFreshScheme_dec_error_le`, and `indCPADAdvantage_ckksThresholdFreshScheme_le` with
-- `2 * q_D * δ < 1`.
private example :
    let C : Finset (Fin 3) := {0, 1}
    let hC : C ≠ Finset.univ := by decide
    let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let s₀ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 0, 1, -1]
    let s₁ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![0, 1, -1, 0]
    let s_share : Fin 3 → Negacyclic (ZMod 65537) 4 := ![s₀, s₁, s - (s₀ + s₁)]
    let m : BoundedPoly 4 10 := ⟨Negacyclic.ofCoeffs ![10, -5, 3, 2], fun r => by
      fin_cases r <;> decide⟩
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m.poly e
    let secretLaw : PMF (Negacyclic (ZMod 65537) 4) := PMF.uniformOfFintype _
    let errorIntLaw : PMF (Negacyclic ℤ 4) := polyUniformPMF 4 1
    let A : INDCPADAdversary (BoundedPoly 4 10) (Ciphertext 4 65537)
        ((i : C) → Negacyclic (ZMod 65537) 4) Empty
        (Negacyclic ℤ 4 × ((i : C) → Negacyclic ℤ 4)) := fun _ => do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m m)
      let _ ← ProbOracleComp.query (INDCPADQuery.dec 0)
      let d₁ ← ProbOracleComp.query (INDCPADQuery.dec 0)
      return d₁.isSome
    2 * (10 + 1 + 3 * 100) < 65537 ∧
      2 * (2 : ℝ≥0) * ((4 * 1 : ℝ≥0) / (2 * 100 + 1 : ℝ≥0)) < 1 ∧
      CloseTo (ckksThresholdDecPMF C 100 s_share ct)
        (ckksThresholdIdealDecPMF (n := 3) C 100 m)
        ((((4 * 1 : ℕ) : ℝ≥0) / (2 * 100 + 1 : ℝ≥0) : ℝ≥0)) ∧
      (∀ r : Fin 4, |((m.poly + e) - m.poly).coeffs r| ≤ (1 : ℤ) + (3 : ℤ) * (100 : ℤ)) ∧
      indCPADAdvantage (ckksThresholdFreshScheme (M_max := 10) C hC 100 secretLaw errorIntLaw)
          A ≤
        indCPADSimAdvantage
            (ckksThresholdFreshScheme (M_max := 10) C hC 100 secretLaw errorIntLaw)
            (fun _ msg => ckksThresholdIdealDecPMF (n := 3) C 100 msg) A +
          2 * (2 : ℝ≥0) * ((4 * 1 : ℝ≥0) / (2 * 100 + 1 : ℝ≥0)) := by
  intro C hC s s₀ s₁ s_share m e ct secretLaw errorIntLaw A
  have hs : ∑ i : Fin 3, s_share i = s := by simp [s_share, Fin.sum_univ_three]
  have he : ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℤ) := fun r => by fin_cases r <;> decide
  have herr : ∀ e' ∈ errorIntLaw.support, ∀ r : Fin 4, |e'.coeffs r| ≤ (1 : ℤ) :=
    fun e' he' => (mem_support_polyUniformPMF 4 1 e').mp he'
  have h0sm : (fun _ : Fin 3 => (0 : Negacyclic ℤ 4)) ∈
      (piFintype fun _ : Fin 3 => polyUniformPMF 4 100).support := by
    rw [PMF.mem_support_iff, piFintype_apply]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ => by
      rw [← _root_.PMF.mem_support_iff]
      exact (mem_support_polyUniformPMF 4 100 0).mpr fun r => by simp
  have hct : ct ∈ ((ckksThresholdFreshScheme C hC 100 secretLaw errorIntLaw).enc
      (fun i : C => s_share i.val) s_share m).support := by
    simp only [ckksThresholdFreshScheme, Bind.bind, Pure.pure, _root_.PMF.mem_support_bind_iff,
      _root_.PMF.mem_support_pure_iff]
    exact ⟨Negacyclic.ofCoeffs ![7, 0, 3, 1], mem_support_uniformOfFintype _,
      e, (mem_support_polyUniformPMF 4 1 e).mpr he, by simp [ct, hs]⟩
  have hy : (m.poly + e, fun _ : C => (0 : Negacyclic ℤ 4)) ∈
      ((ckksThresholdFreshScheme (M_max := 10) C hC 100 secretLaw errorIntLaw).dec
        s_share ct).support := by
    dsimp only [ckksThresholdFreshScheme]
    rw [ckksThresholdDecPMF, PMF.mem_support_map_iff]
    refine ⟨fun _ => 0, h0sm, Prod.ext ?_ rfl⟩
    simpa using centerLiftPoly_threshold_combine_eq (B_e := 1) (B_sm := 100) s s_share hs ct m e
      (CKKS.phase_encrypt _ _ _ _) he (by decide) h0sm
  have hA : DecQueryBounded A 2 := fun _ => by
    let sp := indCPADSpec (BoundedPoly 4 10) (Ciphertext 4 65537) Empty
      (Negacyclic ℤ 4 × ((i : C) → Negacyclic ℤ 4))
    simpa only [decQueryCost_enc, decQueryCost_dec] using
      (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
        (INDCPADQuery.enc m m)).bind fun _ =>
        (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
          (INDCPADQuery.dec 0)).bind fun _ =>
          (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
            (INDCPADQuery.dec 0)).bind fun d₁ =>
            OracleComp.IsCostBounded.pure d₁.isSome 0
  refine ⟨by decide, by norm_num, ?_, ?_, ?_⟩
  · exact closeTo_ckksThresholdDec_ideal C hC (B_sm := 100) s s_share hs ct m e
      (CKKS.phase_encrypt _ _ _ _) he (by decide)
  · exact (ckksThresholdFreshScheme_dec_error_le (B_e := 1) C hC secretLaw errorIntLaw herr
      (by decide) (fun i : C => s_share i.val) s_share m hct hy).1
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      indCPADAdvantage_ckksThresholdFreshScheme_le (B_e := 1) (B_sm := 100) C hC secretLaw
        errorIntLaw herr (by decide) A hA

-- Witness 3 (checked negative witness at full corruption `C = Finset.univ`): at `d = 1, n = 2,
-- q = 97, B_sm = 1` with nonzero error `e = 1`, exposing all corrupt smudging coins lets a
-- distinguisher add them back and separate real `ckksThresholdDecPMF Finset.univ` from ideal
-- `ckksThresholdIdealDecPMF Finset.univ` with exact `Game.advantage = 1`.
private example :
    let C : Finset (Fin 2) := Finset.univ
    let s_share : Fin 2 → Negacyclic (ZMod 97) 1 := fun _ => 0
    let m : BoundedPoly 1 1 := ⟨0, fun _ => by simp⟩
    let e : Negacyclic ℤ 1 := 1
    let ct : Ciphertext 1 97 := CKKS.encrypt 0 0 m.poly e
    let test : Negacyclic ℤ 1 × ((i : C) → Negacyclic ℤ 1) → Bool :=
      fun p => decide (p.1 + ∑ i : C, p.2 i ≠ m.poly)
    Cslib.Crypto.Game.advantage
      ((ckksThresholdDecPMF C 1 s_share ct).map test)
      ((ckksThresholdIdealDecPMF (n := 2) C 1 m).map test) = 1 := by
  intro C s_share m e ct test
  have hreal : (ckksThresholdDecPMF C 1 s_share ct).map test = PMF.pure true := by
    rw [ckksThresholdDecPMF, _root_.PMF.map_comp, PMF.map_congr_on_support _ _ (fun _ => true)]
    · exact PMF.map_const _ true
    · intro e_sm hsm
      have hcl := centerLiftPoly_threshold_combine_eq (B_e := 1) (B_sm := 1)
        (0 : Negacyclic (ZMod 97) 1) s_share (by simp [s_share]) ct m e
        (CKKS.phase_encrypt _ _ _ _) (fun r => by simp [e, Fin.eq_zero r]) (by decide) hsm
      dsimp only [Function.comp_def, test]
      rw [hcl, Finset.sum_coe_sort C e_sm]
      simp [C, m, e, show (1 : Negacyclic ℤ 1) ≠ 0 from fun h => by
        have := congrArg (fun p : Negacyclic ℤ 1 => p.coeffs 0) h
        simp at this]
  have hideal : (ckksThresholdIdealDecPMF (n := 2) C 1 m).map test = PMF.pure false := by
    rw [ckksThresholdIdealDecPMF, _root_.PMF.map_comp,
      PMF.map_congr_on_support _ _ (fun _ => false)]
    · exact PMF.map_const _ false
    · intro e_sm _
      dsimp only [Function.comp_def, test]
      rw [Finset.sum_coe_sort C e_sm]
      simp [C, m]
  rw [hreal, hideal]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
