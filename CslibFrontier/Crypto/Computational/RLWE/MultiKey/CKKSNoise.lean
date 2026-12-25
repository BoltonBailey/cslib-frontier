/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Approximate Decoding-Error Games and Multi-Query Simulation for Multi-Key CKKS

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` with probabilistic approximate
decoding-error games, tail union bounds, independent sub-Gaussian coefficient bounds, exact `= 1`
target-mismatch theorems, and `Q`-query smudging simulation bounds for `n`-party CRS-based
multi-key CKKS over `Negacyclic (ZMod q) (2 ^ m)` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [CheonKimKimSong2017], [Hoeffding1963],
[Vershynin2018]):

1. **Approximate decoding-error games** (`mkCKKSAddDecodeErrorGame`,
   `mkCKKSMulRescaleDecodeErrorGame`): draws party secrets, fresh uniform masks, input errors,
   independent `PMF.iid` smudging polynomials from `ThresholdFHE.polyUniformPMF (2 ^ m) B_sm`, and
   (for multiplication) auxiliary randomness, uniform CRS vectors, and `η = 1` relinearization keys
   from `mkRelinKeysLaw` (`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`), then
   checks whether any slot of `mkCKKSDecrypt` deviates from its target vector by strictly more than
   `ε_target`.
2. **Zero-slot, union-bound, sub-Gaussian, and exact `= 1` mismatch theorems**
   (`succProbability_mkCKKSAddDecodeErrorGame_{zero,le,le_of_subgaussian,eq_one}`,
   `succProbability_mkCKKSMulRescaleDecodeErrorGame_{zero,le,le_of_subgaussian,eq_one}`): bounds
   failure probability by the `ℓ_∞` tail sums (two tails for addition, seven tails for
   multiplication-relinearization-rescaling), specializes to independent sub-Gaussian coordinate
   laws without requiring positivity on `σ : ℝ≥0`, and establishes exact probability `1` failure
   under a supported slot mismatch exceeding `ε_target` plus the worst-case decryption error.
3. **Multi-query smudging simulation** (`mkCKKSAdd_multiCombine_closeTo_of_ne_univ`,
   `mkCKKSMulRescale_multiCombine_closeTo_of_ne_univ`,
   `mkCKKSMulRescale_multiPartial_closeTo_singleHonest`): transports canonical-embedding error
   bounds into coefficientwise smudging bounds via `abs_coeffs_int_le_of_embedInt` and lifts
   `mkMultiCombine_closeTo_of_ne_univ` and `mkMultiPartial_closeTo_singleHonest` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` to `Q`-tuples of multi-key
   CKKS additions and multiply-relinearize-rescale outputs.

## Scope

* Reuses `Cslib.Crypto.RLWE.MultiKey.mkRelinKeysLaw`,
  `Cslib.Crypto.RLWE.MultiKey.isMKRelinKey_of_kskEncrypt`,
  `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_mkAdd_bind_le`, and
  `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_mkMul_bind_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`,
  `Cslib.Crypto.RLWE.MultiKey.abs_coeffs_sub_encode_le` and
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_encode_phase_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean`,
  `Cslib.Crypto.RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
  `Cslib.Crypto.RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`, and
  `Cslib.Crypto.RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`, and
  `Game.succProbability_le_of_toOuterMeasure_true_le` and
  `Game.succProbability_eq_one_of_toOuterMeasure_false_zero` from
  `CslibFrontier/Crypto/Game/Eval.lean`.
* Sub-Gaussian corollaries carry no positivity assumption on `σ : ℝ≥0`: at `σ = 0`, Lean's division
  by zero sets `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* The `Q`-query simulation theorems are static, non-adaptive statistical `CloseTo` bounds over
  fixed `Q`-tuples of input ciphertexts and fixed party secrets; computational RLWE/CRS hiding,
  adaptive `IND-CPA^D` queries, RNS representations, rotations, and multi-key bootstrapping are
  outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkCKKSAddDecodeErrorGame`: probabilistic 1-round smudged approximate
  decoding-error game for `MKCiphertext.add`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescaleDecodeErrorGame`: probabilistic 1-round smudged
  approximate decoding-error game for `mkCKKSMulRescale`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSAddDecodeErrorGame_zero`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSAddDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSAddDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSAddDecodeErrorGame_eq_one`: zero-slot,
  two-tail, sub-Gaussian, and exact `= 1` mismatch theorems for `mkCKKSAddDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSMulRescaleDecodeErrorGame_zero`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSMulRescaleDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSMulRescaleDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkCKKSMulRescaleDecodeErrorGame_eq_one`: zero-slot,
  seven-tail, sub-Gaussian, and exact `= 1` mismatch theorems for
  `mkCKKSMulRescaleDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSAdd_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_multiPartial_closeTo_singleHonest`: `Q`-query
  proper-coalition combined and single-honest-party partial-decryption smudging simulation bounds
  for multi-key CKKS addition and multiply-relinearize-rescale.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237, pp. 483–501,
  Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Approximate Decoding-Error Games for Multi-Key CKKS -/

open Classical in
/-- Probabilistic 1-round smudged approximate decoding-error game for multi-key CKKS addition:
draws party secrets `s ← secretLaw`, fresh uniform masks `a₁, a₂`, integer errors
`e₁ ← errLaw₁`, `e₂ ← errLaw₂`, and `n` independent smudging polynomials from
`PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n`, adds the single-party ciphertexts for
`m₁` (party `p₁`) and `m₂` (party `p₂`), decodes at scale `Δ`, and returns `true` iff some slot
deviates from `z₁ j + z₂ j` by strictly more than `ε_target`. -/
@[expose] noncomputable def mkCKKSAddDecodeErrorGame {n m q : ℕ} [NeZero q] (B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  secretLaw.bind fun s =>
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a₁ =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a₂ =>
        errLaw₁.bind fun e₁ =>
          errLaw₂.bind fun e₂ =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              let ct₁ := MKCiphertext.ofSingle p₁ ⟨a₁, a₁ * s p₁ + castPoly (m₁ + e₁)⟩
              let ct₂ := MKCiphertext.ofSingle p₂ ⟨a₂, a₂ * s p₂ + castPoly (m₂ + e₂)⟩
              let ct := ct₁.add ct₂
              let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct
                (fun i => mkPartial 1 ct i (s i) (e_sm i))
              _root_.PMF.pure (decide (∃ j : Fin (2 ^ m / 2), ε_target < ‖dec j - (z₁ j + z₂ j)‖))

open Classical in
/-- Probabilistic 1-round smudged approximate decoding-error game for `mkCKKSMulRescale`:
draws integer secrets `s ← secretLaw`, auxiliary randomness `r ← randLaw`, uniform CRS vectors
`(a, a')`, `η = 1` relinearization keys `rks ← mkRelinKeysLaw 1 b a a' s r ebLaw edLaw efLaw`,
fresh uniform masks `(a₁, a₂)`, integer errors `(e₁, e₂)`, and `n` independent smudging
polynomials, runs `mkCKKSMulRescale q q' b a' rks`, decodes at scale
`Δ' = (q' / q) * (Δ₁ * Δ₂)`, and returns `true` iff some slot deviates from `z₁ j * z₂ j` by
strictly more than `ε_target`. -/
@[expose] noncomputable def mkCKKSMulRescaleDecodeErrorGame {n m ℓ : ℕ} (q q' : ℕ) [NeZero q]
    (b B_sm : ℕ) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) (Δ₁ Δ₂ : ℝ)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)
  secretLaw.bind fun s =>
    randLaw.bind fun r =>
      (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) (2 ^ m))).bind fun a' =>
          (mkRelinKeysLaw 1 b a a' s r ebLaw edLaw efLaw).bind fun rks =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a₁ =>
              (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a₂ =>
                errLaw₁.bind fun e₁ =>
                  errLaw₂.bind fun e₂ =>
                    (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind
                      fun e_sm =>
                        let ct₁ := MKCiphertext.ofSingle p₁
                          ⟨a₁, a₁ * castPoly (s p₁) + castPoly (m₁ + e₁)⟩
                        let ct₂ := MKCiphertext.ofSingle p₂
                          ⟨a₂, a₂ * castPoly (s p₂) + castPoly (m₂ + e₂)⟩
                        let ct := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
                        let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ' ct
                          (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i))
                        _root_.PMF.pure
                          (decide (∃ j : Fin (2 ^ m / 2), ε_target < ‖dec j - z₁ j * z₂ j‖))

/-! ### 2. Shared Private Noise, Tail, and Encoding Helpers -/

private theorem embedInt_add_err_le {d B : ℕ} (hd : d ≠ 0) {Δ ε : ℝ}
    (m_pt e : Negacyclic ℤ d) (z : Fin (d / 2) → ℂ)
    (hm : ∀ j, ‖embedInt hd m_pt j - (Δ : ℂ) * z j‖ ≤ ε)
    (he : ∀ l, |e.coeffs l| ≤ (B : ℤ)) (j : Fin (d / 2)) :
    ‖embedInt hd (m_pt + e) j - (Δ : ℂ) * z j‖ ≤ ε + (d : ℝ) * (B : ℝ) := by
  have hsplit : embedInt hd (m_pt + e) j - (Δ : ℂ) * z j =
      (embedInt hd m_pt j - (Δ : ℂ) * z j) + embedInt hd e j := by
    simp only [map_add, Pi.add_apply]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (hm j) ?_)
  exact norm_embedInt_le hd e (fun l => by
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (he l)) j

private theorem mkCKKSAdd_approx_le {n m q B₁ B₂ B_sm : ℕ} (hm : 1 ≤ m)
    (p₁ p₂ : Fin n) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a₁ a₂ : Negacyclic (ZMod q) (2 ^ m)) (m₁ m₂ e₁ e₂ : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    {Δ M₁ M₂ ε₁ ε₂ : ℝ} (hΔ : 0 < Δ) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (he₁ : ∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) (he₂ : ∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ))
    (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : Δ * (M₁ + M₂) +
      ((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ct₁ := MKCiphertext.ofSingle p₁ ⟨a₁, a₁ * s p₁ + castPoly (m₁ + e₁)⟩
    let ct₂ := MKCiphertext.ofSingle p₂ ⟨a₂, a₂ * s p₂ + castPoly (m₂ + e₂)⟩
    let ct := ct₁.add ct₂
    let E_add := (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct
        (fun i => mkPartial 1 ct i (s i) (e_sm i)) j - (z₁ j + z₂ j)‖ ≤
      (E_add + (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ := by
  intro ct₁ ct₂ ct E_add
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hph₁ : ct₁.phase s = castPoly (m₁ + e₁) := by
    simp only [ct₁, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hph₂ : ct₂.phase s = castPoly (m₂ + e₂) := by
    simp only [ct₂, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hE₁ : ∀ i, ‖embedInt hd (m₁ + e₁) i - (Δ : ℂ) * z₁ i‖ ≤ ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ) :=
    fun i => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using embedInt_add_err_le hd m₁ e₁ z₁ hm₁ he₁ i
  have hE₂ : ∀ i, ‖embedInt hd (m₂ + e₂) i - (Δ : ℂ) * z₂ i‖ ≤ ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ) :=
    fun i => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using embedInt_add_err_le hd m₂ e₂ z₂ hm₂ he₂ i
  have hadd := mkCKKSAdd_phase_and_error_le hd s ct₁ ct₂ (m₁ + e₁) (m₂ + e₂) z₁ z₂
    hph₁ hph₂ hE₁ hE₂
  have hdec := mkCKKSDecrypt_approx_error_le hd hΔ s ct ((m₁ + e₁) + (m₂ + e₂)) e_sm
    (fun i => z₁ i + z₂ i) hadd.1 hsm (fun l => by
      have hcoef := abs_coeffs_int_le_of_approx hm hΔ.le ((m₁ + e₁) + (m₂ + e₂))
        (fun i => z₁ i + z₂ i) (fun i => (norm_add_le _ _).trans (add_le_add (hM₁ i) (hM₂ i)))
        hadd.2 l
      linarith) j (hadd.2 j)
  simpa only [E_add, Nat.cast_pow, Nat.cast_ofNat] using hdec

private theorem mkCKKSMulRescale_approx_le
    {n m q q' ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (s r : Fin n → Negacyclic ℤ (2 ^ m))
    (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (a₁ a₂ : Negacyclic (ZMod q) (2 ^ m))
    (m₁ m₂ e₁ e₂ : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (he₁ : ∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) (he₂ : ∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ))
    (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂) * (M₁ * M₂) +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
        (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q' : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let rks : Fin n → MKRelinKey (2 ^ m) q ℓ := fun i =>
      { bVec := fun k => ((kskEncrypt b (castPoly (s i)) 0 a (eb i)).entries k).body
        dVec := fun k =>
          ((kskEncrypt b (castPoly (r i)) (castPoly (s i)) a (ed i)).entries k).body
        fVec := fun k =>
          ((kskEncrypt b (castPoly (s i)) (castPoly (r i)) a' (ef i)).entries k).body }
    let ct₁ := MKCiphertext.ofSingle p₁ ⟨a₁, a₁ * castPoly (s p₁) + castPoly (m₁ + e₁)⟩
    let ct₂ := MKCiphertext.ofSingle p₂ ⟨a₂, a₂ * castPoly (s p₂) + castPoly (m₂ + e₂)⟩
    let ct := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
    let Δ' := ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)
    let E' := mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
      (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ' ct
        (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) j - z₁ j * z₂ j‖ ≤
      (E' + (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ' := by
  intro rks ct₁ ct₂ ct Δ' E'
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i) := fun i => by
    simpa only [Nat.cast_one, one_smul] using
      isMKRelinKey_of_kskEncrypt 1 b a a' (castPoly (s i)) (castPoly (r i)) (eb i) (ed i) (ef i)
  have hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly (m₁ + e₁) := by
    simp only [ct₁, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly (m₂ + e₂) := by
    simp only [ct₂, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hE₁ : ∀ i, ‖embedInt hd (m₁ + e₁) i - (Δ₁ : ℂ) * z₁ i‖ ≤ ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ) :=
    fun i => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using embedInt_add_err_le hd m₁ e₁ z₁ hm₁ he₁ i
  have hE₂ : ∀ i, ‖embedInt hd (m₂ + e₂) i - (Δ₂ : ℂ) * z₂ i‖ ≤ ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ) :=
    fun i => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using embedInt_add_err_le hd m₂ e₂ z₂ hm₂ he₂ i
  have hdec := mkCKKSDecrypt_mulRescale hm hq hΔ₁ hΔ₂ (Δ' := Δ') rfl a a' s r rks eb ed ef hrk
    hs hr heb hed hef ct₁ ct₂ (m₁ + e₁) (m₂ + e₂) z₁ z₂ e_sm hph₁ hph₂ hM₁ hM₂ hE₁ hE₂ hsm
    hnowrap j
  simpa only [E', Nat.cast_pow, Nat.cast_ofNat] using hdec

/-! ### 3. Multi-Key CKKS Addition Error Bounds -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `mkCKKSAddDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_mkCKKSAddDecodeErrorGame_zero {n q : ℕ} [NeZero q] (B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ 0)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ 0)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ 0)) (Δ : ℝ)
    (z₁ z₂ : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (mkCKKSAddDecodeErrorGame B_sm p₁ p₂ secretLaw errLaw₁ errLaw₂ m₁ m₂ Δ z₁ z₂
      ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [mkCKKSAddDecodeErrorGame, Game.succProbability, hfalse, decide_false,
    _root_.PMF.bind_const, _root_.PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero]

/-- Two-tail union bound for `mkCKKSAddDecodeErrorGame`: if the worst-case approximate decryption
error fits within `ε_target` and `q / 2`, then failure probability is at most `δ₁ + δ₂` for
arbitrary party secrets `s`. -/
theorem succProbability_mkCKKSAddDecodeErrorGame_le {n m q B₁ B₂ B_sm : ℕ} [NeZero q]
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ M₁ M₂ ε₁ ε₂ ε_target : ℝ} (hΔ : 0 < Δ)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : Δ * (M₁ + M₂) +
      ((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : (((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
      (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ ≤ ε_target)
    {δ₁ δ₂ : ℝ≥0}
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂) :
    (mkCKKSAddDecodeErrorGame B_sm p₁ p₂ secretLaw errLaw₁ errLaw₂ m₁ m₂ Δ z₁ z₂
      ε_target).succProbability ≤ δ₁ + δ₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [succProbability_mkCKKSAddDecodeErrorGame_zero]
    exact bot_le
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_mkAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {true} δ₁ δ₂ hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  exact fun j => (mkCKKSAdd_approx_le hm p₁ p₂ s a₁ a₂ m₁ m₂ e₁ e₂ e_sm hΔ z₁ z₂
    he₁ he₂ hsm hM₁ hM₂ hm₁ hm₂ hnowrap j).trans hε

/-- Sub-Gaussian approximate decoding-failure bound for `mkCKKSAddDecodeErrorGame` under
independent sub-Gaussian integer error laws with variance proxies `σ₁ ^ 2` and `σ₂ ^ 2`. -/
theorem succProbability_mkCKKSAddDecodeErrorGame_le_of_subgaussian
    {n m q B₁ B₂ B_sm : ℕ} [NeZero q] {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin (2 ^ m) → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin (2 ^ m) → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ M₁ M₂ ε₁ ε₂ ε_target : ℝ} (hΔ : 0 < Δ)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : Δ * (M₁ + M₂) +
      ((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : (((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
      (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ ≤ ε_target) :
    (mkCKKSAddDecodeErrorGame B_sm p₁ p₂ secretLaw
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l))
      m₁ m₂ Δ z₁ z₂ ε_target).succProbability ≤
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) :=
  succProbability_mkCKKSAddDecodeErrorGame_le p₁ p₂ secretLaw _ _ m₁ m₂ hΔ z₁ z₂
    hM₁ hM₂ hm₁ hm₂ hnowrap hε
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)

/-- Exact `= 1` target-mismatch theorem for `mkCKKSAddDecodeErrorGame`: if `m₁, m₂` encode
`z₁_bad, z₂_bad` within `ε₁, ε₂` and slot `j₀` separates `z₁_bad j₀ + z₂_bad j₀` from
`z₁ j₀ + z₂ j₀` by strictly more than `ε_target` plus the worst-case decryption error, then
failure probability is `1`. -/
theorem succProbability_mkCKKSAddDecodeErrorGame_eq_one {n m q B₁ B₂ B_sm : ℕ} [NeZero q]
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ M₁ M₂ ε₁ ε₂ ε_target : ℝ} (hΔ : 0 < Δ)
    (z₁ z₂ z₁_bad z₂_bad : Fin (2 ^ m / 2) → ℂ) (j₀ : Fin (2 ^ m / 2))
    (hM₁ : ∀ j, ‖z₁_bad j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂_bad j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ : ℂ) * z₁_bad j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ : ℂ) * z₂_bad j‖ ≤ ε₂)
    (hnowrap : Δ * (M₁ + M₂) +
      ((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hmis : ε_target + (((ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) + (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ))) +
        (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ <
      ‖(z₁_bad j₀ + z₂_bad j₀) - (z₁ j₀ + z₂ j₀)‖)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0) :
    (mkCKKSAddDecodeErrorGame B_sm p₁ p₂ secretLaw errLaw₁ errLaw₂ m₁ m₂ Δ z₁ z₂
      ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j₀)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_mkAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {false} 0 0 hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_).trans (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  refine ⟨j₀, ?_⟩
  let ct := (MKCiphertext.ofSingle p₁ ⟨a₁, a₁ * s p₁ + castPoly (m₁ + e₁)⟩).add
    (MKCiphertext.ofSingle p₂ ⟨a₂, a₂ * s p₂ + castPoly (m₂ + e₂)⟩)
  have hdec := mkCKKSAdd_approx_le hm p₁ p₂ s a₁ a₂ m₁ m₂ e₁ e₂ e_sm hΔ z₁_bad z₂_bad
    he₁ he₂ hsm hM₁ hM₂ hm₁ hm₂ hnowrap j₀
  let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct
    (fun i => mkPartial 1 ct i (s i) (e_sm i)) j₀
  have htri := norm_sub_le_norm_sub_add_norm_sub (z₁_bad j₀ + z₂_bad j₀) dec (z₁ j₀ + z₂ j₀)
  rw [norm_sub_rev (z₁_bad j₀ + z₂_bad j₀) dec] at htri
  change ‖dec - (z₁_bad j₀ + z₂_bad j₀)‖ ≤ _ at hdec
  change ε_target < ‖dec - (z₁ j₀ + z₂ j₀)‖
  linarith

/-! ### 4. Multi-Key CKKS Multiplication-Relinearization-Rescaling Error Bounds -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `mkCKKSMulRescaleDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_mkCKKSMulRescaleDecodeErrorGame_zero {n ℓ : ℕ} (q q' : ℕ) [NeZero q]
    (b B_sm : ℕ) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ 0)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ 0)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ 0)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ 0)) (Δ₁ Δ₂ : ℝ)
    (z₁ z₂ : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (mkCKKSMulRescaleDecodeErrorGame q q' b B_sm p₁ p₂ secretLaw randLaw errLaw₁ errLaw₂
      ebLaw edLaw efLaw m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [mkCKKSMulRescaleDecodeErrorGame, mkRelinKeysLaw, Game.succProbability, hfalse,
    decide_false, _root_.PMF.bind_const, _root_.PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero]

/-- Seven-tail union bound for `mkCKKSMulRescaleDecodeErrorGame`: under `q ≤ 2 ^ (ℓ * b)` and the
no-wrap and `ε_target` inequalities, failure probability is at most
`δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f`. -/
theorem succProbability_mkCKKSMulRescaleDecodeErrorGame_le
    {n m q q' ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂) * (M₁ * M₂) +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
        (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q' : ℝ) / 2)
    (hε : (mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) /
      (((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)) ≤ ε_target)
    {δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f : ℝ≥0}
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ δ_b)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f) :
    (mkCKKSMulRescaleDecodeErrorGame q q' b B_sm p₁ p₂ secretLaw randLaw errLaw₁ errLaw₂
      ebLaw edLaw efLaw m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability ≤
      δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [succProbability_mkCKKSMulRescaleDecodeErrorGame_zero]
    exact bot_le
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkCKKSMulRescaleDecodeErrorGame mkRelinKeysLaw
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind, Nat.cast_one, one_smul]
  refine toOuterMeasure_mkMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {true} δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  exact fun j => (mkCKKSMulRescale_approx_le hm hq p₁ p₂ s r a a' eb ed ef a₁ a₂ m₁ m₂ e₁ e₂
    e_sm hΔ₁ hΔ₂ z₁ z₂ hs hr heb hed hef he₁ he₂ hsm hM₁ hM₂ hm₁ hm₂ hnowrap j).trans hε

/-- Sub-Gaussian approximate decoding-failure bound for `mkCKKSMulRescaleDecodeErrorGame` under
independent sub-Gaussian coordinate laws for secrets, auxiliary randomness, input errors, and
relinearization-key errors (no positivity premise on any `σ`). -/
theorem succProbability_mkCKKSMulRescaleDecodeErrorGame_le_of_subgaussian
    {n m q q' ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    {Ω_s Ω_r Ω₁ Ω₂ Ω_b Ω_d Ω_f : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_d] [MeasurableSpace Ω_d] [MeasurableSingletonClass Ω_d]
    [Finite Ω_f] [MeasurableSpace Ω_f] [MeasurableSingletonClass Ω_f]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (val_s : Ω_s → ℤ) (μ_s : Fin n × Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (hsub_s : ∀ il, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s il).toMeasure)
    (val_r : Ω_r → ℤ) (μ_r : Fin n × Fin (2 ^ m) → PMF Ω_r) (σ_r : ℝ≥0)
    (hsub_r : ∀ il, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r il).toMeasure)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin (2 ^ m) → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin (2 ^ m) → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (val_b : Ω_b → ℤ) (μ_b : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (σ_b : ℝ≥0)
    (hsub_b : ∀ ikl, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b ikl).toMeasure)
    (val_d : Ω_d → ℤ) (μ_d : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_d) (σ_d : ℝ≥0)
    (hsub_d : ∀ ikl, HasSubgaussianMGF (fun x => (val_d x : ℝ)) (σ_d ^ 2) (μ_d ikl).toMeasure)
    (val_f : Ω_f → ℤ) (μ_f : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_f) (σ_f : ℝ≥0)
    (hsub_f : ∀ ikl, HasSubgaussianMGF (fun x => (val_f x : ℝ)) (σ_f ^ 2) (μ_f ikl).toMeasure)
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂) * (M₁ * M₂) +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
        (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q' : ℝ) / 2)
    (hε : (mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) /
      (((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)) ≤ ε_target) :
    (mkCKKSMulRescaleDecodeErrorGame q q' b B_sm p₁ p₂
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun l => val_s (ω (i, l)))
      ((Probability.PMF.pi μ_r).map fun ω i => Negacyclic.ofCoeffs fun l => val_r (ω (i, l)))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l))
      ((Probability.PMF.pi μ_b).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_b (ω ((i, k), l)))
      ((Probability.PMF.pi μ_d).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_d (ω ((i, k), l)))
      ((Probability.PMF.pi μ_f).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_f (ω ((i, k), l)))
      m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability ≤
      Real.toNNReal ((n * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))
      + Real.toNNReal ((n * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2))))
      + Real.toNNReal ((2 ^ m : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2))))
      + Real.toNNReal ((2 ^ m : ℝ) *
        (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) :=
  succProbability_mkCKKSMulRescaleDecodeErrorGame_le hq p₁ p₂ _ _ _ _ _ _ _ m₁ m₂ hΔ₁ hΔ₂
    z₁ z₂ hM₁ hM₂ hm₁ hm₂ hnowrap hε
    (by simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_s val_s σ_s B_s hsub_s)
    (by simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_r val_r σ_r B_r hsub_r)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)
    (by
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ) μ_b val_b σ_b B_b
          hsub_b)
    (by
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ) μ_d val_d σ_d B_d
          hsub_d)
    (by
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ) μ_f val_f σ_f B_f
          hsub_f)

/-- Exact `= 1` target-mismatch theorem for `mkCKKSMulRescaleDecodeErrorGame`: if `m₁, m₂`
encode `z₁_bad, z₂_bad` within `ε₁, ε₂` and slot `j₀` separates `z₁_bad j₀ * z₂_bad j₀` from
`z₁ j₀ * z₂ j₀` by strictly more than `ε_target` plus the worst-case decryption error, then
failure probability is `1`. -/
theorem succProbability_mkCKKSMulRescaleDecodeErrorGame_eq_one
    {n m q q' ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ z₁_bad z₂_bad : Fin (2 ^ m / 2) → ℂ)
    (j₀ : Fin (2 ^ m / 2)) (hM₁ : ∀ j, ‖z₁_bad j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂_bad j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁_bad j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂_bad j‖ ≤ ε₂)
    (hnowrap : ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂) * (M₁ * M₂) +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
        (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q' : ℝ) / 2)
    (hmis : ε_target + (mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) +
        (2 ^ m : ℝ) * (n : ℝ) * (B_sm : ℝ)) /
      (((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)) < ‖z₁_bad j₀ * z₂_bad j₀ - z₁ j₀ * z₂ j₀‖)
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ 0)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ 0)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ 0)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ 0)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ 0) :
    (mkCKKSMulRescaleDecodeErrorGame q q' b B_sm p₁ p₂ secretLaw randLaw errLaw₁ errLaw₂
      ebLaw edLaw efLaw m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j₀)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkCKKSMulRescaleDecodeErrorGame mkRelinKeysLaw
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind, Nat.cast_one, one_smul]
  refine (toOuterMeasure_mkMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {false} 0 0 0 0 0 0 0 hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_).trans (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  refine ⟨j₀, ?_⟩
  let rks : Fin n → MKRelinKey (2 ^ m) q ℓ := fun i =>
    { bVec := fun k => ((kskEncrypt b (castPoly (s i)) 0 a (eb i)).entries k).body
      dVec := fun k =>
        ((kskEncrypt b (castPoly (r i)) (castPoly (s i)) a (ed i)).entries k).body
      fVec := fun k =>
        ((kskEncrypt b (castPoly (s i)) (castPoly (r i)) a' (ef i)).entries k).body }
  let ct := mkCKKSMulRescale q q' b a' rks
    (MKCiphertext.ofSingle p₁ ⟨a₁, a₁ * castPoly (s p₁) + castPoly (m₁ + e₁)⟩)
    (MKCiphertext.ofSingle p₂ ⟨a₂, a₂ * castPoly (s p₂) + castPoly (m₂ + e₂)⟩)
  have hdec := mkCKKSMulRescale_approx_le hm hq p₁ p₂ s r a a' eb ed ef a₁ a₂ m₁ m₂ e₁ e₂ e_sm
    hΔ₁ hΔ₂ z₁_bad z₂_bad hs hr heb hed hef he₁ he₂ hsm hM₁ hM₂ hm₁ hm₂ hnowrap j₀
  let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂)) ct
    (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) j₀
  have htri := norm_sub_le_norm_sub_add_norm_sub (z₁_bad j₀ * z₂_bad j₀) dec (z₁ j₀ * z₂ j₀)
  rw [norm_sub_rev (z₁_bad j₀ * z₂_bad j₀) dec] at htri
  change ‖dec - z₁_bad j₀ * z₂_bad j₀‖ ≤ _ at hdec
  change ε_target < ‖dec - z₁ j₀ * z₂ j₀‖
  linarith

/-! ### 5. Multi-Query Smudging Simulation for Multi-Key CKKS Outputs -/

/-- Multi-query proper-coalition combined simulation for multi-key CKKS addition: for any
`C ≠ Finset.univ` and `Q` pairs of ciphertexts with canonical-embedding errors `(E₁ k, E₂ k)` at
scales `Δ k > 0`, `mkMultiCombineReal` is `CloseTo` `mkMultiCombineSim` around the encoded slotwise
sums `encode hm (Δ k) (z₁ k + z₂ k)` within `∑ k, (2 ^ m * B_v k) / (2 * B_sm + 1)`. -/
theorem mkCKKSAdd_multiCombine_closeTo_of_ne_univ {n m q Q B_sm : ℕ} (hm : 1 ≤ m)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (cts₁ cts₂ : Fin Q → MKCiphertext n (2 ^ m) q)
    (v₁ v₂ : Fin Q → Negacyclic ℤ (2 ^ m)) (z₁ z₂ : Fin Q → Fin (2 ^ m / 2) → ℂ)
    (Δ E₁ E₂ : Fin Q → ℝ) (B_v : Fin Q → ℕ)
    (hΔ : ∀ k, 0 < Δ k)
    (hph₁ : ∀ k, (cts₁ k).phase s = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase s = castPoly (v₂ k))
    (hE₁ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ k) j - (Δ k : ℂ) * z₁ k j‖ ≤ E₁ k)
    (hE₂ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₂ k) j - (Δ k : ℂ) * z₂ k j‖ ≤ E₂ k)
    (hBv : ∀ k, ((2 ^ m : ℕ) : ℝ) / 2 + (E₁ k + E₂ k) ≤ (B_v k : ℝ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal 1 B_sm (fun k => (cts₁ k).add (cts₂ k)) s C)
      (mkMultiCombineSim 1 B_sm
        (fun k => castPoly (encode hm (Δ k) fun j => z₁ k j + z₂ k j)) C)
      ((∑ k : Fin Q,
        (((2 ^ m * B_v k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  have hadd := fun k => mkCKKSAdd_phase_and_error_le (pow_ne_zero m two_ne_zero) s
    (cts₁ k) (cts₂ k) (v₁ k) (v₂ k) (z₁ k) (z₂ k) (hph₁ k) (hph₂ k) (hE₁ k) (hE₂ k)
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) 1 (fun k => (cts₁ k).add (cts₂ k)) s
    (fun k => castPoly (encode hm (Δ k) fun j => z₁ k j + z₂ k j))
    (fun k => (v₁ k + v₂ k) - encode hm (Δ k) fun j => z₁ k j + z₂ k j) B_v
    (fun k => by rw [(hadd k).1, Nat.cast_one, one_smul, ← map_add, add_sub_cancel])
    (fun k p => abs_coeffs_sub_encode_le hm (hΔ k) (v₁ k + v₂ k) (fun j => z₁ k j + z₂ k j)
      (hadd k).2 (hBv k) p)
    C hC

/-- Multi-query proper-coalition combined simulation for `mkCKKSMulRescale`: for any
`C ≠ Finset.univ`, valid `η = 1` relinearization keys under `q ≤ 2 ^ (ℓ * b)`, and `Q` pairs of
ciphertexts at scales `(Δ₁ k, Δ₂ k)`, `mkMultiCombineReal` is `CloseTo` `mkMultiCombineSim` around
the encoded slotwise products at output scales `Δ' k = (q' / q) * (Δ₁ k * Δ₂ k)` within
`∑ k, (2 ^ m * B_v k) / (2 * B_sm + 1)`. -/
theorem mkCKKSMulRescale_multiCombine_closeTo_of_ne_univ
    {n m q q' ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero q] (hm : 1 ≤ m)
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (s r : Fin n → Negacyclic ℤ (2 ^ m)) (rks : Fin n → MKRelinKey (2 ^ m) q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (cts₁ cts₂ : Fin Q → MKCiphertext n (2 ^ m) q) (v₁ v₂ : Fin Q → Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin Q → Fin (2 ^ m / 2) → ℂ) (Δ₁ Δ₂ M₁ M₂ E₁ E₂ : Fin Q → ℝ)
    (B_v : Fin Q → ℕ) (hΔ₁ : ∀ k, 0 < Δ₁ k) (hΔ₂ : ∀ k, 0 < Δ₂ k)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) = castPoly (v₂ k))
    (hM₁ : ∀ k j, ‖z₁ k j‖ ≤ M₁ k) (hM₂ : ∀ k j, ‖z₂ k j‖ ≤ M₂ k)
    (hE₁ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ k) j - (Δ₁ k : ℂ) * z₁ k j‖ ≤ E₁ k)
    (hE₂ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₂ k) j - (Δ₂ k : ℂ) * z₂ k j‖ ≤ E₂ k)
    (hBv : ∀ k, ((2 ^ m : ℕ) : ℝ) / 2 +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f
        (Δ₁ k) (Δ₂ k) (M₁ k) (M₂ k) (E₁ k) (E₂ k) ≤ B_v k)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal 1 B_sm (fun k => mkCKKSMulRescale q q' b a' rks (cts₁ k) (cts₂ k))
        (fun i => castPoly (s i)) C)
      (mkMultiCombineSim 1 B_sm
        (fun k => castPoly (encode hm (((q' : ℝ) / (q : ℝ)) * (Δ₁ k * Δ₂ k))
          fun j => z₁ k j * z₂ k j)) C)
      ((∑ k : Fin Q,
        (((2 ^ m * B_v k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose e_tot he_ph he_bd using fun k =>
    mkCKKSMulRescale_encode_phase_le hm hq (hΔ₁ k) (hΔ₂ k) rfl a a' s r rks eb ed ef hrk
      hs hr heb hed hef (cts₁ k) (cts₂ k) (v₁ k) (v₂ k) (z₁ k) (z₂ k)
      (hph₁ k) (hph₂ k) (hM₁ k) (hM₂ k) (hE₁ k) (hE₂ k) (hBv k)
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) 1
    (fun k => mkCKKSMulRescale q q' b a' rks (cts₁ k) (cts₂ k)) (fun i => castPoly (s i))
    (fun k => castPoly (encode hm (((q' : ℝ) / (q : ℝ)) * (Δ₁ k * Δ₂ k))
      fun j => z₁ k j * z₂ k j)) e_tot B_v he_ph he_bd C hC

/-- Multi-query single-honest-party partial-decryption simulation for `mkCKKSMulRescale`: against
`n - 1` corrupt parties (honest party `h`), `mkMultiPartialReal` is `CloseTo` `mkMultiPartialSim`
around the encoded slotwise products at output scales `Δ' k = (q' / q) * (Δ₁ k * Δ₂ k)` within
`∑ k, (2 ^ m * B_v k) / (2 * B_sm + 1)`. -/
theorem mkCKKSMulRescale_multiPartial_closeTo_singleHonest
    {n m q q' ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero q] (hm : 1 ≤ m)
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (s r : Fin n → Negacyclic ℤ (2 ^ m)) (rks : Fin n → MKRelinKey (2 ^ m) q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (cts₁ cts₂ : Fin Q → MKCiphertext n (2 ^ m) q) (v₁ v₂ : Fin Q → Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin Q → Fin (2 ^ m / 2) → ℂ) (Δ₁ Δ₂ M₁ M₂ E₁ E₂ : Fin Q → ℝ)
    (B_v : Fin Q → ℕ) (h : Fin n) (hΔ₁ : ∀ k, 0 < Δ₁ k) (hΔ₂ : ∀ k, 0 < Δ₂ k)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) = castPoly (v₂ k))
    (hM₁ : ∀ k j, ‖z₁ k j‖ ≤ M₁ k) (hM₂ : ∀ k j, ‖z₂ k j‖ ≤ M₂ k)
    (hE₁ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ k) j - (Δ₁ k : ℂ) * z₁ k j‖ ≤ E₁ k)
    (hE₂ : ∀ k j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₂ k) j - (Δ₂ k : ℂ) * z₂ k j‖ ≤ E₂ k)
    (hBv : ∀ k, ((2 ^ m : ℕ) : ℝ) / 2 +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f
        (Δ₁ k) (Δ₂ k) (M₁ k) (M₂ k) (E₁ k) (E₂ k) ≤ B_v k) :
    CloseTo
      (mkMultiPartialReal 1 B_sm (fun k => mkCKKSMulRescale q q' b a' rks (cts₁ k) (cts₂ k)) h
        (fun i => castPoly (s i)))
      (mkMultiPartialSim 1 B_sm (fun k => mkCKKSMulRescale q q' b a' rks (cts₁ k) (cts₂ k))
        (fun k => castPoly (encode hm (((q' : ℝ) / (q : ℝ)) * (Δ₁ k * Δ₂ k))
          fun j => z₁ k j * z₂ k j)) h
        fun i _ => castPoly (s i))
      ((∑ k : Fin Q,
        (((2 ^ m * B_v k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose e_tot he_ph he_bd using fun k =>
    mkCKKSMulRescale_encode_phase_le hm hq (hΔ₁ k) (hΔ₂ k) rfl a a' s r rks eb ed ef hrk
      hs hr heb hed hef (cts₁ k) (cts₂ k) (v₁ k) (v₂ k) (z₁ k) (z₂ k)
      (hph₁ k) (hph₂ k) (hM₁ k) (hM₂ k) (hE₁ k) (hE₂ k) (hBv k)
  exact mkMultiPartial_closeTo_singleHonest (B_sm := B_sm) 1
    (fun k => mkCKKSMulRescale q q' b a' rks (cts₁ k) (cts₂ k)) (fun i => castPoly (s i))
    (fun k => castPoly (encode hm (((q' : ℝ) / (q : ℝ)) * (Δ₁ k * Δ₂ k))
      fun j => z₁ k j * z₂ k j)) e_tot B_v h he_ph he_bd

/-! ### 6. Non-Degenerate Concrete Witnesses (`m = 2`, `d = 4`, 2 complex slots) -/

private abbrev witSlot0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
private abbrev witSlot1 : Fin (2 ^ 2 / 2) := ⟨1, by decide⟩

private def witSign (b : Bool) : ℤ := if b then 1 else -1

private theorem witExpBound_B5 : 2 * Real.exp (-18) < (1 / 1000 : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h18 : (2 : ℝ) ^ 18 < Real.exp 18 := by
    have hp := pow_lt_pow_left₀ he (by norm_num) (by decide : (18 : ℕ) ≠ 0)
    rwa [← Real.exp_natCast_mul, mul_one] at hp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 18)]
  norm_num at h18 ⊢
  linarith

private theorem witCoin_tail_zero {ι β : Type*} [Fintype ι] (φ : (ι → Bool) → β)
    (bad : Set β) (hsupp : ∀ ω, φ ω ∉ bad) :
    ((Probability.PMF.pi fun _ : ι => Probability.PMF.uniformOfFintype Bool).map φ).toOuterMeasure
        bad ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun y hy => ?_).le
  obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hy
  exact hsupp ω

-- Witness 1a (`< 1` sub-Gaussian bound for `mkCKKSAddDecodeErrorGame`): `n = 2` (`p₁ = 0 ≠ 1`),
-- `m = 2` (`d = 4`, 2 complex slots), `q = 65537`, `Δ = 1000`, `B_sm = 1`, distinct non-constant
-- `z₁ = ![1, -2]`, `z₂ = ![1/2, 1]` (`z₁ + z₂ = ![3/2, -1]`, `ε_target = 1/4 < ‖target j‖`),
-- fair `±1` coin errors (`σ = 1, B = 5`).
private example :
    let secretLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 65537) (2 ^ 2))
    let errLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω => Negacyclic.ofCoeffs fun l => witSign (ω l)
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -2
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) 1000 z₁
    let m₂ := encode (m := 2) (by decide) 1000 z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 + z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 + z₂ witSlot1‖ ∧
      (mkCKKSAddDecodeErrorGame 1 (0 : Fin 2) 1 secretLaw errLaw errLaw m₁ m₂ 1000 z₁ z₂
        (1 / 4)).succProbability < 1 := by
  intro secretLaw errLaw z₁ z₂ m₁ m₂
  have hM₁ : ∀ j, ‖z₁ j‖ ≤ (2 : ℝ) := fun j => by
    simp only [z₁]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have hle := succProbability_mkCKKSAddDecodeErrorGame_le_of_subgaussian (B₁ := 5) (B₂ := 5)
    (B_sm := 1) (M₁ := 2) (M₂ := 1) (ε₁ := 2) (ε₂ := 2) (ε_target := 1 / 4) (0 : Fin 2) 1 secretLaw
    witSign (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by norm_num) z₁ z₂ hM₁ hM₂
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁ j).trans
      (by norm_num))
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
      (by norm_num))
    (by norm_num) (by norm_num)
  have hlt : Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    norm_num
    linarith [witExpBound_B5]
  exact ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1], hle.trans_lt hlt⟩

-- Witness 1b (`= 1` target-mismatch sharpness for `mkCKKSAddDecodeErrorGame`): `m₁` encodes
-- `z₁_bad = ![-1, 2]` vs `z₁ = ![1, -2]` with `z₂ = ![1/2, 1]` and `ε_target = 1/4 < ‖target j‖`.
private example :
    let secretLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 65537) (2 ^ 2))
    let errLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω => Negacyclic.ofCoeffs fun l => witSign (ω l)
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -2
    let z₁_bad : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then -1 else 2
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) 1000 z₁_bad
    let m₂ := encode (m := 2) (by decide) 1000 z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 + z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 + z₂ witSlot1‖ ∧
      (mkCKKSAddDecodeErrorGame 1 (0 : Fin 2) 1 secretLaw errLaw errLaw m₁ m₂ 1000 z₁ z₂
        (1 / 4)).succProbability = 1 := by
  intro secretLaw errLaw z₁ z₁_bad z₂ m₁ m₂
  have hM₁ : ∀ j, ‖z₁_bad j‖ ≤ (2 : ℝ) := fun j => by
    simp only [z₁_bad]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have htail := witCoin_tail_zero
    (fun ω : Fin (2 ^ 2) → Bool => Negacyclic.ofCoeffs fun l => witSign (ω l))
    {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)}
    (fun ω => not_not.mpr fun l => by cases h : ω l <;> simp [witSign, h])
  exact ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1],
    succProbability_mkCKKSAddDecodeErrorGame_eq_one (B₁ := 1) (B₂ := 1) (B_sm := 1)
      (M₁ := 2) (M₂ := 1) (ε₁ := 2) (ε₂ := 2) (0 : Fin 2) 1 secretLaw errLaw errLaw m₁ m₂
      (by norm_num) z₁ z₂ z₁_bad z₂ witSlot0 hM₁ hM₂
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁_bad j).trans
        (by norm_num))
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
        (by norm_num))
      (by norm_num)
      (by
        simp [z₁, z₁_bad, z₂, witSlot0]
        norm_num) htail htail⟩

-- Witness 2a (`< 1` sub-Gaussian bound for `mkCKKSMulRescaleDecodeErrorGame`): `n = 2`
-- (`p₁ = 0 ≠ 1`), `m = 2` (`d = 4`), `b = 1, ℓ = 27`, `q = 2 ^ 27, q' = 2 ^ 15`,
-- `Δ₁ = 2 ^ 13, Δ₂ = 2 ^ 11` (`Δ' = 2 ^ 12`), distinct `z₁ = ![1, -2]`, `z₂ = ![1/2, 1]`
-- (`z₁ * z₂ = ![1/2, -2]`, `ε_target = 1/4 < ‖target j‖`), fair `±1` coin laws (`σ = 1, B = 5`).
private example :
    let q := 2 ^ 27
    let q' := 2 ^ 15
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun l => witSign (ω (i, l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω => Negacyclic.ofCoeffs fun l => witSign (ω l)
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 27) × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witSign (ω ((i, k), l))
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -2
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) (2 ^ 13) z₁
    let m₂ := encode (m := 2) (by decide) (2 ^ 11) z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 * z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 * z₂ witSlot1‖ ∧
      (mkCKKSMulRescaleDecodeErrorGame q q' 1 1 (0 : Fin 2) 1 sLaw sLaw eLaw eLaw
        kLaw kLaw kLaw m₁ m₂ (2 ^ 13) (2 ^ 11) z₁ z₂ (1 / 4)).succProbability < 1 := by
  intro q q' sLaw eLaw kLaw z₁ z₂ m₁ m₂
  have hM₁ : ∀ j, ‖z₁ j‖ ≤ (2 : ℝ) := fun j => by
    simp only [z₁]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have hle := succProbability_mkCKKSMulRescaleDecodeErrorGame_le_of_subgaussian
    (q := q) (q' := q') (b := 1) (ℓ := 27)
    (B_s := 5) (B_r := 5) (B_b := 5) (B_d := 5) (B_f := 5) (B₁ := 5) (B₂ := 5) (B_sm := 1)
    (M₁ := 2) (M₂ := 1) (ε₁ := 2) (ε₂ := 2) (ε_target := 1 / 4) (by decide) (0 : Fin 2) 1
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witSign _ 1 (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m₁ m₂ (by norm_num) (by norm_num) z₁ z₂ hM₁ hM₂
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁ j).trans
      (by norm_num))
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
      (by norm_num))
    (by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])
    (by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])
  have hlt :
      Real.toNNReal ((2 * 2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 27 * 2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 27 * 2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      + Real.toNNReal ((2 * 27 * 2 ^ 2 : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    simp only [NNReal.coe_add]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    norm_num
    linarith [witExpBound_B5]
  exact ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1], hle.trans_lt hlt⟩

-- Witness 2b (`= 1` target-mismatch sharpness for `mkCKKSMulRescaleDecodeErrorGame`): `m₁` encodes
-- `z₁_bad = ![-1, 2]` vs `z₁ = ![1, -2]` with `z₂ = ![1/2, 1]` and `ε_target = 1/4 < ‖target j‖`.
private example :
    let q := 2 ^ 27
    let q' := 2 ^ 15
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun l => witSign (ω (i, l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω => Negacyclic.ofCoeffs fun l => witSign (ω l)
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 27) × Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witSign (ω ((i, k), l))
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -2
    let z₁_bad : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then -1 else 2
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) (2 ^ 13) z₁_bad
    let m₂ := encode (m := 2) (by decide) (2 ^ 11) z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 * z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 * z₂ witSlot1‖ ∧
      (mkCKKSMulRescaleDecodeErrorGame q q' 1 1 (0 : Fin 2) 1 sLaw sLaw eLaw eLaw
        kLaw kLaw kLaw m₁ m₂ (2 ^ 13) (2 ^ 11) z₁ z₂ (1 / 4)).succProbability = 1 := by
  intro q q' sLaw eLaw kLaw z₁ z₁_bad z₂ m₁ m₂
  have hM₁ : ∀ j, ‖z₁_bad j‖ ≤ (2 : ℝ) := fun j => by
    simp only [z₁_bad]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have hts := witCoin_tail_zero
    (fun ω : Fin 2 × Fin (2 ^ 2) → Bool => fun i => Negacyclic.ofCoeffs fun l => witSign (ω (i, l)))
    {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (1 : ℤ)}
    (fun ω => not_not.mpr fun i l => by cases h : ω (i, l) <;> simp [witSign, h])
  have hte := witCoin_tail_zero
    (fun ω : Fin (2 ^ 2) → Bool => Negacyclic.ofCoeffs fun l => witSign (ω l))
    {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)}
    (fun ω => not_not.mpr fun l => by cases h : ω l <;> simp [witSign, h])
  have htk := witCoin_tail_zero
    (fun ω : (Fin 2 × Fin 27) × Fin (2 ^ 2) → Bool => fun i k =>
      Negacyclic.ofCoeffs fun l => witSign (ω ((i, k), l)))
    {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (1 : ℤ)}
    (fun ω => not_not.mpr fun i k l => by cases h : ω ((i, k), l) <;> simp [witSign, h])
  exact ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1],
    succProbability_mkCKKSMulRescaleDecodeErrorGame_eq_one
      (q := q) (q' := q') (b := 1) (ℓ := 27)
      (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (B₁ := 1) (B₂ := 1) (B_sm := 1)
      (M₁ := 2) (M₂ := 1) (ε₁ := 2) (ε₂ := 2) (by decide) (0 : Fin 2) 1
      sLaw sLaw eLaw eLaw kLaw kLaw kLaw m₁ m₂ (by norm_num) (by norm_num) z₁ z₂ z₁_bad z₂
      witSlot0 hM₁ hM₂
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁_bad j).trans
        (by norm_num))
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
        (by norm_num))
      (by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])
      (by
        simp [z₁, z₁_bad, z₂, witSlot0]
        norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])
      hts hts hte hte htk htk htk⟩

-- Witness 3 (`Q = 2` smudging simulation `< 1` for `mkCKKSAdd` and `mkCKKSMulRescale`): `n = 3`,
-- `m = 2` (`d = 4`), `b = 1, ℓ = 27`, `q = 2 ^ 27, q' = 2 ^ 15`, `C = {0}` (2 honest parties
-- `{1, 2}`), `h = 1`, `B_sm = 1000`, distinct nonzero secrets and randomness, nonzero CRS
-- `(a, a')`, and non-constant complex targets across both queries.
private example :
    let q := 2 ^ 27
    let q' := 2 ^ 15
    let s : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
        Negacyclic.ofCoeffs ![1, 1, 0, 0]]
    let r : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 1], Negacyclic.ofCoeffs ![1, 0, 1, 0],
        Negacyclic.ofCoeffs ![-1, 0, 1, 0]]
    let e : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, 0, 0]
    let a : Fin 27 → Negacyclic (ZMod q) (2 ^ 2) :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 1 : ℕ) : ZMod q), 1, 0, 0]
    let a' : Fin 27 → Negacyclic (ZMod q) (2 ^ 2) :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 3 : ℕ) : ZMod q), 0, 1, 0]
    let rks : Fin 3 → MKRelinKey (2 ^ 2) q 27 := fun i =>
      { bVec := fun k => ((kskEncrypt 1 (castPoly (s i)) 0 a (fun _ => e)).entries k).body
        dVec := fun k =>
          ((kskEncrypt 1 (castPoly (r i)) (castPoly (s i)) a (fun _ => e)).entries k).body
        fVec := fun k =>
          ((kskEncrypt 1 (castPoly (s i)) (castPoly (r i)) a' (fun _ => e)).entries k).body }
    let z₁ : Fin 2 → Fin (2 ^ 2 / 2) → ℂ :=
      ![fun j => if j.val = 0 then 1 else -2, fun j => if j.val = 0 then 2 else -1]
    let z₂ : Fin 2 → Fin (2 ^ 2 / 2) → ℂ :=
      ![fun j => if j.val = 0 then 1 / 2 else 1, fun j => if j.val = 0 then 1 else -1 / 2]
    let v₁ : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      fun k => encode (m := 2) (by decide) (2 ^ 13) (z₁ k) + e
    let v₂ : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      fun k => encode (m := 2) (by decide) (2 ^ 11) (z₂ k) + e
    let v₂Add : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      fun k => encode (m := 2) (by decide) (2 ^ 13) (z₂ k) + e
    let cts₁ : Fin 2 → MKCiphertext 3 (2 ^ 2) q := fun k =>
      let idx := Fin.castLE (by decide : 2 ≤ 27) k
      MKCiphertext.ofSingle 0 ⟨a idx, a idx * castPoly (s 0) + castPoly (v₁ k)⟩
    let cts₂ : Fin 2 → MKCiphertext 3 (2 ^ 2) q := fun k =>
      let idx := Fin.castLE (by decide : 2 ≤ 27) k
      MKCiphertext.ofSingle 1 ⟨a' idx, a' idx * castPoly (s 1) + castPoly (v₂ k)⟩
    let cts₂Add : Fin 2 → MKCiphertext 3 (2 ^ 2) q := fun k =>
      let idx := Fin.castLE (by decide : 2 ≤ 27) k
      MKCiphertext.ofSingle 1 ⟨a' idx, a' idx * castPoly (s 1) + castPoly (v₂Add k)⟩
    let C : Finset (Fin 3) := {0}
    let epsAdd : ℝ≥0 := ∑ _k : Fin 2, (((2 ^ 2 * 14 : ℕ) : ℝ≥0) / (2 * 1000 + 1 : ℝ≥0) : ℝ≥0)
    let epsMul : ℝ≥0 := ∑ _k : Fin 2, (((2 ^ 2 * 65 : ℕ) : ℝ≥0) / (2 * 1000 + 1 : ℝ≥0) : ℝ≥0)
    s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ (Finset.univ \ C).card = 2 ∧ epsMul < 1 ∧
      CloseTo
        (mkMultiCombineReal 1 1000 (fun k => (cts₁ k).add (cts₂Add k)) (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 1 1000
          (fun k => castPoly (encode (m := 2) (by decide) (2 ^ 13) fun j => z₁ k j + z₂ k j)) C)
        epsAdd ∧
      CloseTo
        (mkMultiCombineReal 1 1000 (fun k => mkCKKSMulRescale q q' 1 a' rks (cts₁ k) (cts₂ k))
          (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 1 1000
          (fun k => castPoly (encode (m := 2) (by decide) (((q' : ℝ) / (q : ℝ)) * (2 ^ 13 * 2 ^ 11))
            fun j => z₁ k j * z₂ k j)) C) epsMul ∧
      CloseTo
        (mkMultiPartialReal 1 1000 (fun k => mkCKKSMulRescale q q' 1 a' rks (cts₁ k) (cts₂ k)) 1
          (fun i => castPoly (s i)))
        (mkMultiPartialSim 1 1000 (fun k => mkCKKSMulRescale q q' 1 a' rks (cts₁ k) (cts₂ k))
          (fun k => castPoly (encode (m := 2) (by decide) (((q' : ℝ) / (q : ℝ)) * (2 ^ 13 * 2 ^ 11))
            fun j => z₁ k j * z₂ k j)) 1 fun i _ => castPoly (s i)) epsMul := by
  intro q q' s r e a a' rks z₁ z₂ v₁ v₂ v₂Add cts₁ cts₂ cts₂Add C epsAdd epsMul
  have hs : ∀ i p, |(s i).coeffs p| ≤ (1 : ℕ) :=
    fun i p => by fin_cases i <;> fin_cases p <;> decide
  have hr : ∀ i p, |(r i).coeffs p| ≤ (1 : ℕ) :=
    fun i p => by fin_cases i <;> fin_cases p <;> decide
  have he : ∀ p, |e.coeffs p| ≤ (1 : ℤ) := fun p => by fin_cases p <;> decide
  have hrk : ∀ i, IsMKRelinKey 1 1 a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (fun _ => e) (fun _ => e) (fun _ => e) := fun i => by
    simpa only [Nat.cast_one, one_smul] using
      isMKRelinKey_of_kskEncrypt 1 1 a a' (castPoly (s i)) (castPoly (r i))
        (fun _ => e) (fun _ => e) (fun _ => e)
  have hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) = castPoly (v₁ k) := fun _ => by
    simp only [cts₁, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) = castPoly (v₂ k) := fun _ => by
    simp only [cts₂, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hph₂Add : ∀ k, (cts₂Add k).phase (fun i => castPoly (s i)) = castPoly (v₂Add k) :=
    fun _ => by
      simp only [cts₂Add, MKCiphertext.phase_ofSingle, Ciphertext.phase]
      ring
  have hE (Δ : ℝ) (hΔ : 0 < Δ) (z : Fin (2 ^ 2 / 2) → ℂ) (j : Fin (2 ^ 2 / 2)) :
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (encode (m := 2) (by decide) Δ z + e) j -
        (Δ : ℂ) * z j‖ ≤ 6 :=
    (embedInt_add_err_le (B := 1) (Δ := Δ) (ε := 2) (pow_ne_zero 2 two_ne_zero) _ e z
      (fun i => (norm_embedInt_encode_sub_le (m := 2) (by decide) hΔ z i).trans
        (by norm_num : _ ≤ (2 : ℝ))) he j).trans (by norm_num : _ ≤ (6 : ℝ))
  refine ⟨by decide, by decide, by decide, by norm_num [epsMul, Fin.sum_univ_two],
    mkCKKSAdd_multiCombine_closeTo_of_ne_univ (m := 2) (by decide) (fun i => castPoly (s i))
      cts₁ cts₂Add v₁ v₂Add z₁ z₂ (fun _ => 2 ^ 13) (fun _ => 6) (fun _ => 6) (fun _ => 14)
      (fun _ => by norm_num) hph₁ hph₂Add
      (fun k j => hE (2 ^ 13) (by norm_num) (z₁ k) j)
      (fun k j => hE (2 ^ 13) (by norm_num) (z₂ k) j) (fun _ => by norm_num) C (by decide),
    mkCKKSMulRescale_multiCombine_closeTo_of_ne_univ (m := 2) (q := q) (q' := q') (b := 1) (ℓ := 27)
      (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (by decide) (by decide) a a' s r rks
      _ _ _ hrk hs hr (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) cts₁ cts₂ v₁ v₂ z₁ z₂
      (fun _ => 2 ^ 13) (fun _ => 2 ^ 11) (fun _ => 2) (fun _ => 1) (fun _ => 6) (fun _ => 6)
      (fun _ => 65) (fun _ => by norm_num) (fun _ => by norm_num) hph₁ hph₂
      (fun k j => by fin_cases k <;> fin_cases j <;> simp [z₁])
      (fun k j => by fin_cases k <;> fin_cases j <;> norm_num [z₂])
      (fun k j => hE (2 ^ 13) (by norm_num) (z₁ k) j)
      (fun k j => hE (2 ^ 11) (by norm_num) (z₂ k) j)
      (fun _ => by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])
      C (by decide),
    mkCKKSMulRescale_multiPartial_closeTo_singleHonest (m := 2) (q := q) (q' := q') (b := 1)
      (ℓ := 27) (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (by decide) (by decide)
      a a' s r rks _ _ _ hrk hs hr (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) cts₁ cts₂ v₁ v₂
      z₁ z₂ (fun _ => 2 ^ 13) (fun _ => 2 ^ 11) (fun _ => 2) (fun _ => 1) (fun _ => 6) (fun _ => 6)
      (fun _ => 65) 1 (fun _ => by norm_num) (fun _ => by norm_num) hph₁ hph₂
      (fun k j => by fin_cases k <;> fin_cases j <;> simp [z₁])
      (fun k j => by fin_cases k <;> fin_cases j <;> norm_num [z₂])
      (fun k j => hE (2 ^ 13) (by norm_num) (z₁ k) j)
      (fun k j => hE (2 ^ 11) (by norm_num) (z₂ k) j)
      (fun _ => by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q'])⟩

end Cslib.Crypto.RLWE.MultiKey
