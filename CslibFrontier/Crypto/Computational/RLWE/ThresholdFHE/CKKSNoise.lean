/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Approximate Decoding-Error Games for Threshold CKKS

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS`, extending the
probabilistic threshold decryption-error games of
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNoise` from exact BFV/BGV decryption
to approximate CKKS decryption over `Negacyclic (ZMod q) d`. Background: threshold FHE decryption
and noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018], Shamir secret sharing [Shamir1979], integer `n!`
denominator clearing [Shoup2000Threshold], CKKS approximate arithmetic [CheonKimKimSong2017], and
sub-Gaussian tail bounds [Hoeffding1963, Vershynin2018].

1. **General share-sum threshold CKKS decoding-error game** (`thresholdCkksDecryptErrorGame`,
   `succProbability_thresholdCkksDecryptErrorGame_le`,
   `succProbability_thresholdCkksDecryptErrorGame_le_of_subgaussian`,
   `succProbability_thresholdCkksDecryptErrorGame_mismatch_eq_one`): draws shares
   `s_share ← shareLaw`, uniform mask `a`, ciphertext error `e ← errLaw`, and party smudging
   polynomials `e_sm ← smudgLaw`, encrypts `m` under `∑ i ∈ S, s_share i`, and checks whether any
   slot `j : Fin (d / 2)` exceeds `ε_target` against `z_target`. Taking an arbitrary `shareLaw`
   covers additive sharing and monotone access structures via `replicatedEffectiveShare` in one
   game. Proves a 2-tail union bound `δ_e + δ_sm` via `ckks_decrypt_approx_error_of_sum`, a
   sub-Gaussian `(d + S.card * d)` exponential tail corollary reusing
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
   `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`, and exact `= 1` failure under a
   single-slot target mismatch exceeding `ε_target` plus the error envelope.
2. **Shamir `(k + 1)`-of-`n` threshold CKKS decoding-error game** (`shamirCkksDecryptErrorGame`,
   `succProbability_shamirCkksDecryptErrorGame_le`,
   `succProbability_shamirCkksDecryptErrorGame_le_of_subgaussian`,
   `succProbability_shamirCkksDecryptErrorGame_mismatch_eq_one`): draws `s ← secretLaw`, uniform
   Shamir randomness `r`, uniform mask `a`, `e ← errLaw`, and `e_sm ← smudgLaw`, then runs
   `shamirShare`, `shamirPartial` (`scale = 1`), and `ckksShamirDecrypt` over `S` (prime `q`,
   `k < n < q`). Proves the matching 2-tail union bound via
   `ckks_shamir_decrypt_approx_error_le`, sub-Gaussian tail corollary, and exact `= 1`
   single-slot target-mismatch theorem, reusing `succProbability_twoTail_le_of_clean`,
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, and
   `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`.

## Scope

* All games integrate over independent key/share, uniform Shamir-randomness (for Shamir), uniform
  RLWE-mask, ciphertext-error, and party-smudging distributions (`PMF`). Both `Game` definitions
  are `noncomputable`; computational key-generation indistinguishability, active/malicious
  corruptions, adaptive reconstruction-set choice, and PPT witnesses are outside scope.
* In the sub-Gaussian corollaries, no positivity hypothesis is placed on `σ_e, σ_sm : ℝ≥0`; at
  `σ = 0`, Lean's real division yields `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2`, giving a valid
  trivial upper bound (matching `CslibFrontier.Probability.Product.SubGaussian`).
* The Shamir game wraps the `(n!) ^ 2`-canceled bound `ckks_shamir_decrypt_approx_error_le` and
  uses the uniform `n! ^ 2` coefficient no-wrap guard; see
  `ckks_shamir_decrypt_approx_error_of_lagrange_le` in
  `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS` for the Lagrange-weighted bound.
* Contrast with sibling modules:
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise` supplies the arity-free 2-tail
    game reduction helper shared with BFV/BGV; `CslibFrontier.Crypto.Computational.RLWE.SubGaussian`
    supplies the single-polynomial and subset-restricted polynomial-family sub-Gaussian tails.
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS` proves the deterministic threshold
    CKKS bounds and `IND-CPA^D` statistical-simulation step for fresh encryptions.
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNoise` treats exact Shamir BFV and
    BGV decryption-error games.
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir` and
    `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt` treat exact threshold decryption
    and multi-ciphertext smudging simulation.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdCkksDecryptErrorGame`: approximate decoding-error
  `Game` for 1-round share-sum (additive or replicated) threshold CKKS decryption over `S`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCkksDecryptErrorGame`: approximate decoding-error `Game`
  for 1-round `(k + 1)`-of-`n` Shamir threshold CKKS decryption over `S`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_thresholdCkksDecryptErrorGame_le`: 2-tail union
  bound `δ_e + δ_sm` for `thresholdCkksDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_thresholdCkksDecryptErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `thresholdCkksDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_thresholdCkksDecryptErrorGame_mismatch_eq_one`:
  exact `= 1` failure for `thresholdCkksDecryptErrorGame` under a target-slot mismatch.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksDecryptErrorGame_le`: 2-tail union
  bound `δ_e + δ_sm` for `shamirCkksDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksDecryptErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `shamirCkksDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirCkksDecryptErrorGame_mismatch_eq_one`:
  exact `= 1` failure for `shamirCkksDecryptErrorGame` under a target-slot mismatch.

## References

Background references only.

* [Gilad Asharov, Abhishek Jain, Adriana López-Alt, Eran Tromer, Vinod Vaikuntanathan, and Daniel
  Wichs, *Multiparty Computation with Low Communication, Computation and Interaction via Threshold
  FHE*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 483--501, Springer, 2012][AsharovJainLopezAltTromerVaikuntanathanWichs2012].
* [Dan Boneh, Rosario Gennaro, Steven Goldfeder, Aayush Jain, Sam Kim, Peter M. R. Rasmussen, and
  Amit Sahai, *Threshold Cryptosystems from Threshold Fully Homomorphic Encryption*, Advances in
  Cryptology -- CRYPTO 2018, Lecture Notes in Computer Science, vol. 10991, pp. 565--596,
  Springer, 2018][BonehGennaroGoldfederJainKimRasmussenSahai2018].
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Adi Shamir, *How to Share a Secret*, Communications of the ACM, vol. 22, no. 11, pp. 612--613,
  1979][Shamir1979].
* [Victor Shoup, *Practical Threshold Signatures*, Advances in Cryptology -- EUROCRYPT 2000,
  Lecture Notes in Computer Science, vol. 1807, pp. 207--220, Springer, 2000][Shoup2000Threshold].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped NNReal

/-! ### Shared No-Wrap and Mismatch Helpers -/

private theorem additive_nowrap_of_coeff_bound {d q B_e B_sm : ℕ} {ι : Type*}
    (S : Finset ι) {m e : Negacyclic ℤ d} {e_sm : ι → Negacyclic ℤ d}
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    (l : Fin d) :
    |((m + e - ∑ i ∈ S, e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2 := by
  have hsum : |((∑ i ∈ S, e_sm i).coeffs l : ℝ)| ≤ (S.card : ℝ) * (B_sm : ℝ) := by
    exact_mod_cast (by simpa only [Finset.sum_const, nsmul_eq_mul] using
      Negacyclic.abs_sum_coeffs_le S e_sm l (fun i hi => hsm i hi l) :
      |(∑ i ∈ S, e_sm i).coeffs l| ≤ (S.card : ℤ) * (B_sm : ℤ))
  have he' : |(e.coeffs l : ℝ)| ≤ (B_e : ℝ) := by exact_mod_cast he l
  have htri : |((m + e - ∑ i ∈ S, e_sm i).coeffs l : ℝ)| ≤
      |(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)| + |((∑ i ∈ S, e_sm i).coeffs l : ℝ)| := by
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply,
      Int.cast_sub, Int.cast_add]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [hnowrap l]

private theorem shamir_nowrap_of_coeff_bound {d q n B_e B_sm : ℕ}
    (S : Finset (Fin n)) {m e : Negacyclic ℤ d} {e_sm : Fin n → Negacyclic ℤ d}
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
      (|(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ)) < (q : ℝ) / 2)
    (l : Fin d) :
    |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2 := by
  let N : ℕ := Nat.factorial n ^ 2
  have hsum : |(∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l| ≤
      (S.card : ℤ) * ((N : ℤ) * (B_sm : ℤ)) := by
    refine (Negacyclic.abs_sum_coeffs_le S _ l (B := fun _ => (N : ℤ) * (B_sm : ℤ))
      fun i hi => ?_).trans_eq (by simp)
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul (abs_lagrangeInt_le n S i) (hsm i hi l) (abs_nonneg _) (Nat.cast_nonneg _)
  have hsumR : |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| ≤
      (N : ℝ) * ((S.card : ℝ) * (B_sm : ℝ)) := by
    have : |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| ≤
        (S.card : ℝ) * ((N : ℝ) * (B_sm : ℝ)) := by exact_mod_cast hsum
    linarith
  have he' : |(e.coeffs l : ℝ)| ≤ (B_e : ℝ) := by exact_mod_cast he l
  have htri : |(((N : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| ≤
      (N : ℝ) * (|(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)|) +
        |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| := by
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| ≤
      (N : ℝ) * (|(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)|) +
        |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| := by
    simpa only [N, Nat.cast_pow] using htri
  have h2 := mul_le_mul_of_nonneg_left he' hN0
  have h3 : (N : ℝ) * (|(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ)) <
      (q : ℝ) / 2 := hnowrap l
  linarith

private theorem gt_of_approx_mismatch {out z z_target : ℂ} {ε_target err : ℝ}
    (happrox : ‖out - z‖ ≤ err) (hmis : ε_target + err < ‖z - z_target‖) :
    ε_target < ‖out - z_target‖ := by
  have htri : ‖z - z_target‖ ≤ ‖out - z‖ + ‖out - z_target‖ := by
    rw [show z - z_target = (out - z_target) - (out - z) by ring]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  linarith

private theorem embedInt_sub_slotExtend_le {d : ℕ} (hd : d ≠ 0) {Δ ε_m : ℝ} (hΔ : 0 < Δ)
    (m : Negacyclic ℤ d) (j₀ : Fin (d / 2)) (z₀ : ℂ)
    (hm : ‖CKKS.embedInt hd m j₀ - (Δ : ℂ) * z₀‖ ≤ ε_m) (j : Fin (d / 2)) :
    ‖CKKS.embedInt hd m j -
      (Δ : ℂ) * (if j = j₀ then z₀ else CKKS.decode hd Δ m j)‖ ≤ ε_m := by
  by_cases hj : j = j₀
  · subst hj
    simpa only [↓reduceIte] using hm
  · have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have hε : 0 ≤ ε_m := (norm_nonneg _).trans hm
    simpa only [hj, ↓reduceIte, CKKS.decode_apply, CKKS.embedInt_apply,
      mul_inv_cancel_left₀ hΔC, sub_self, norm_zero] using hε

/-! ### Section 1: General Share-Sum Threshold CKKS Decoding-Error Game -/

/-- Probabilistic approximate decoding-error game for 1-round share-sum (additive or replicated)
threshold CKKS decryption over `S`: draws `s_share ← shareLaw`, uniform mask `a`, ciphertext error
`e ← errLaw`, and party smudging polynomials `e_sm ← smudgLaw`, encrypts `m` under
`∑ i ∈ S, s_share i`, and returns `true` iff some slot error against `z_target` exceeds
`ε_target`. -/
@[expose] noncomputable def thresholdCkksDecryptErrorGame {d q : ℕ} [NeZero q] {ι : Type*}
    (hd : d ≠ 0) (Δ : ℝ) (S : Finset ι)
    (shareLaw : PMF (ι → Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (ι → Negacyclic ℤ d))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ) (ε_target : ℝ) : Game :=
  open scoped Classical in
  shareLaw.bind fun s_share =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.bind fun e =>
        smudgLaw.map fun e_sm =>
          let ct := CKKS.encrypt (∑ i ∈ S, s_share i) a m e
          decide (∃ j : Fin (d / 2),
            ε_target < ‖ckksDecrypt hd Δ S ct
              (fun i => partialScaled 1 ct (s_share i) (e_sm i)) j - z_target j‖)

/-- Two-tail union bound for `thresholdCkksDecryptErrorGame`: whenever `0 < Δ`, the encoding error
`ε_m` plus the worst-case noise term fits within `ε_target`, no-wrap holds for `m` and
`(B_e, B_sm)`, `Pr[‖e‖_∞ > B_e] ≤ δ_e`, and `Pr[∃ i ∈ S, ‖e_sm i‖_∞ > B_sm] ≤ δ_sm`, failure
probability is at most `δ_e + δ_sm`. -/
theorem succProbability_thresholdCkksDecryptErrorGame_le {d q B_e B_sm : ℕ} [NeZero q] {ι : Type*}
    (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ) (S : Finset ι)
    (shareLaw : PMF (ι → Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (ι → Negacyclic ℤ d))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * z_target j‖ ≤ ε_m)
    (hbudget : (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target)
    (hnowrap : ∀ l : Fin d, |(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    {δ_e δ_sm : ℝ≥0}
    (he : errLaw.toOuterMeasure {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : smudgLaw.toOuterMeasure
      {e_sm | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdCkksDecryptErrorGame hd Δ S shareLaw errLaw smudgLaw m z_target
      ε_target).succProbability ≤ δ_e + δ_sm := by
  classical
  unfold thresholdCkksDecryptErrorGame
  refine Game.succProbability_bind_le_of_support shareLaw _ fun s_share _ =>
    Game.succProbability_bind_le_of_support _ _ fun a _ =>
      succProbability_twoTail_le_of_clean errLaw smudgLaw _ _ _
        (fun e e_sm he' hsm' => ?_) he hsm
  have hnot : ¬ ∃ j : Fin (d / 2),
      ε_target < ‖ckksDecrypt hd Δ S (CKKS.encrypt (∑ i ∈ S, s_share i) a m e)
        (fun i => partialScaled 1 (CKKS.encrypt (∑ i ∈ S, s_share i) a m e) (s_share i)
          (e_sm i)) j - z_target j‖ := by
    rintro ⟨j, hj⟩
    have hbd := ckks_decrypt_approx_error_of_sum hd hΔ S (∑ i ∈ S, s_share i) s_share rfl
      (CKKS.encrypt (∑ i ∈ S, s_share i) a m e) m e e_sm z_target (CKKS.phase_encrypt _ _ _ _)
      hm he' hsm' (additive_nowrap_of_coeff_bound S he' hsm' hnowrap) j
    linarith
  simp [hnot]

/-- Sub-Gaussian exponential tail bound for `thresholdCkksDecryptErrorGame`: under independent
sub-Gaussian coordinate laws for ciphertext error (`σ_e`) and participating party smudging (`σ_sm`
for `i ∈ S`), failure probability is bounded by `d * 2 * exp (-(B_e + 1)² / (2 * σ_e²)) +
(S.card * d) * 2 * exp (-(B_sm + 1)² / (2 * σ_sm²))`. -/
theorem succProbability_thresholdCkksDecryptErrorGame_le_of_subgaussian
    {d q B_e B_sm : ℕ} [NeZero q] {ι : Type*} [Fintype ι] {Ω_e Ω_sm : Type*}
    [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ) (S : Finset ι)
    (shareLaw : PMF (ι → Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ l : Fin d, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (μ_sm : ι × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : ∀ i ∈ S, ∀ l : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, l)).toMeasure)
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * z_target j‖ ≤ ε_m)
    (hbudget : (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target)
    (hnowrap : ∀ l : Fin d, |(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2) :
    (thresholdCkksDecryptErrorGame hd Δ S shareLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun l => val_sm (ω (i, l)))
      m z_target ε_target).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_thresholdCkksDecryptErrorGame_le hd hΔ S shareLaw _ _ m z_target hm hbudget
    hnowrap (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Exact `= 1` target-mismatch failure for `thresholdCkksDecryptErrorGame`: if `m` approximates
`z₀` at slot `j₀` within `ε_m`, every supported `(e, e_sm)` satisfies `(B_e, B_sm)` and no-wrap
holds, and `z₀` separates from `z_target j₀` by more than `ε_target` plus the error envelope,
then failure probability equals `1`. -/
theorem succProbability_thresholdCkksDecryptErrorGame_mismatch_eq_one
    {d q B_e B_sm : ℕ} [NeZero q] {ι : Type*}
    (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ) (S : Finset ι)
    (shareLaw : PMF (ι → Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (ι → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm ∈ smudgLaw.support, ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (j₀ : Fin (d / 2)) (z₀ : ℂ)
    (hm : ‖CKKS.embedInt hd m j₀ - (Δ : ℂ) * z₀‖ ≤ ε_m)
    (hnowrap : ∀ l : Fin d, |(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    (hmis : ε_target + (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ <
      ‖z₀ - z_target j₀‖) :
    (thresholdCkksDecryptErrorGame hd Δ S shareLaw errLaw smudgLaw m z_target
      ε_target).succProbability = 1 := by
  classical
  unfold thresholdCkksDecryptErrorGame
  refine Game.succProbability_eq_one_iff.mpr <|
    PMF.bind_eq_pure_of_forall_mem_support fun s_share _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun e he' =>
    PMF.map_eq_pure_iff.mpr fun e_sm hsm' => ?_
  have happrox := ckks_decrypt_approx_error_of_sum hd hΔ S (∑ i ∈ S, s_share i) s_share rfl
    (CKKS.encrypt (∑ i ∈ S, s_share i) a m e) m e e_sm
    (fun j => if j = j₀ then z₀ else CKKS.decode hd Δ m j) (CKKS.phase_encrypt _ _ _ _)
    (embedInt_sub_slotExtend_le hd hΔ m j₀ z₀ hm) (he e he') (hsm e_sm hsm')
    (additive_nowrap_of_coeff_bound S (he e he') (hsm e_sm hsm') hnowrap) j₀
  simp only [↓reduceIte] at happrox
  exact decide_eq_true ⟨j₀, gt_of_approx_mismatch happrox hmis⟩

/-! ### Section 2: Shamir `(k + 1)`-of-`n` Threshold CKKS Decoding-Error Game -/

/-- Probabilistic approximate decoding-error game for 1-round `(k + 1)`-of-`n` Shamir threshold
CKKS decryption over `S`: draws `s ← secretLaw`, uniform Shamir sharing randomness `r`, uniform
mask `a`, ciphertext error `e ← errLaw`, and party smudging polynomials `e_sm ← smudgLaw`, returning
`true` iff some slot error of `ckksShamirDecrypt` against `z_target` exceeds `ε_target`. -/
@[expose] noncomputable def shamirCkksDecryptErrorGame {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) (Δ : ℝ) (S : Finset (Fin n))
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ) (ε_target : ℝ) : Game :=
  open scoped Classical in
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          smudgLaw.map fun e_sm =>
            let ct := CKKS.encrypt s a m e
            let shares := shamirShare hkn hnq r s
            decide (∃ j : Fin (d / 2),
              ε_target < ‖ckksShamirDecrypt hd Δ S ct
                (fun i => shamirPartial n 1 ct (shares i) (e_sm i)) j - z_target j‖)

/-- Two-tail union bound for `shamirCkksDecryptErrorGame`: whenever `k + 1 ≤ S.card`, `0 < Δ`, the
`(n!) ^ 2`-canceled error bound fits within `ε_target`, no-wrap holds at scale `(n!) ^ 2`,
`Pr[‖e‖_∞ > B_e] ≤ δ_e`, and `Pr[∃ i ∈ S, ‖e_sm i‖_∞ > B_sm] ≤ δ_sm`, failure probability is at
most `δ_e + δ_sm`. -/
theorem succProbability_shamirCkksDecryptErrorGame_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * z_target j‖ ≤ ε_m)
    (hbudget : (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target)
    (hnowrap : ∀ l : Fin d, ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
      (|(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ)) < (q : ℝ) / 2)
    {δ_e δ_sm : ℝ≥0}
    (he : errLaw.toOuterMeasure {e | ¬ ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : smudgLaw.toOuterMeasure
      {e_sm | ¬ ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirCkksDecryptErrorGame hkn hnq hd Δ S secretLaw errLaw smudgLaw m z_target
      ε_target).succProbability ≤ δ_e + δ_sm := by
  classical
  unfold shamirCkksDecryptErrorGame
  refine Game.succProbability_bind_le_of_support secretLaw _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun r _ =>
      Game.succProbability_bind_le_of_support _ _ fun a _ =>
        succProbability_twoTail_le_of_clean errLaw smudgLaw _ _ _
          (fun e e_sm he' hsm' => ?_) he hsm
  have hnot : ¬ ∃ j : Fin (d / 2),
      ε_target < ‖ckksShamirDecrypt hd Δ S (CKKS.encrypt s a m e)
        (fun i => shamirPartial n 1 (CKKS.encrypt s a m e) (shamirShare hkn hnq r s i)
          (e_sm i)) j - z_target j‖ := by
    rintro ⟨j, hj⟩
    have hbd := ckks_shamir_decrypt_approx_error_le hkn hnq hd hΔ S hS r s
      (CKKS.encrypt s a m e) m e e_sm z_target (CKKS.phase_encrypt _ _ _ _)
      hm he' hsm' (shamir_nowrap_of_coeff_bound S he' hsm' hnowrap) j
    linarith
  simp [hnot]

/-- Sub-Gaussian exponential tail bound for `shamirCkksDecryptErrorGame`: under independent
sub-Gaussian coordinate laws for ciphertext error (`σ_e`) and participating party smudging (`σ_sm`
for `i ∈ S`), failure probability is bounded by `d * 2 * exp (-(B_e + 1)² / (2 * σ_e²)) +
(S.card * d) * 2 * exp (-(B_sm + 1)² / (2 * σ_sm²))`. -/
theorem succProbability_shamirCkksDecryptErrorGame_le_of_subgaussian
    {d q k n B_e B_sm : ℕ} [Fact q.Prime] {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ l : Fin d, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : ∀ i ∈ S, ∀ l : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, l)).toMeasure)
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * z_target j‖ ≤ ε_m)
    (hbudget : (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε_target)
    (hnowrap : ∀ l : Fin d, ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
      (|(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ)) < (q : ℝ) / 2) :
    (shamirCkksDecryptErrorGame hkn hnq hd Δ S secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun l => val_sm (ω (i, l)))
      m z_target ε_target).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirCkksDecryptErrorGame_le hkn hnq hd hΔ S hS secretLaw _ _ m z_target hm
    hbudget hnowrap (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Exact `= 1` target-mismatch failure for `shamirCkksDecryptErrorGame`: if `k + 1 ≤ S.card`, `m`
approximates `z₀` at slot `j₀` within `ε_m`, every supported `(e, e_sm)` satisfies `(B_e, B_sm)`,
no-wrap holds at scale `(n!) ^ 2`, and `z₀` separates from `z_target j₀` by more than `ε_target`
plus the error envelope, then failure probability equals `1`. -/
theorem succProbability_shamirCkksDecryptErrorGame_mismatch_eq_one
    {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ ε_m ε_target : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm ∈ smudgLaw.support, ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (m : Negacyclic ℤ d) (z_target : Fin (d / 2) → ℂ)
    (j₀ : Fin (d / 2)) (z₀ : ℂ)
    (hm : ‖CKKS.embedInt hd m j₀ - (Δ : ℂ) * z₀‖ ≤ ε_m)
    (hnowrap : ∀ l : Fin d, ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
      (|(m.coeffs l : ℝ)| + (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ)) < (q : ℝ) / 2)
    (hmis : ε_target + (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ <
      ‖z₀ - z_target j₀‖) :
    (shamirCkksDecryptErrorGame hkn hnq hd Δ S secretLaw errLaw smudgLaw m z_target
      ε_target).succProbability = 1 := by
  classical
  unfold shamirCkksDecryptErrorGame
  refine Game.succProbability_eq_one_iff.mpr <|
    PMF.bind_eq_pure_of_forall_mem_support fun s _ => PMF.bind_eq_pure_of_forall_mem_support
      fun r _ => PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e he' =>
      PMF.map_eq_pure_iff.mpr fun e_sm hsm' => ?_
  have happrox := ckks_shamir_decrypt_approx_error_le hkn hnq hd hΔ S hS r s
    (CKKS.encrypt s a m e) m e e_sm
    (fun j => if j = j₀ then z₀ else CKKS.decode hd Δ m j) (CKKS.phase_encrypt _ _ _ _)
    (embedInt_sub_slotExtend_le hd hΔ m j₀ z₀ hm) (he e he') (hsm e_sm hsm')
    (shamir_nowrap_of_coeff_bound S (he e he') (hsm e_sm hsm') hnowrap) j₀
  simp only [↓reduceIte] at happrox
  exact decide_eq_true ⟨j₀, gt_of_approx_mismatch happrox hmis⟩

/-! ### Section 3: Non-Vacuous Witnesses (`d = 4`, `k = 1`, `n = 3`, `S = {0, 2}`, `q = 16001`) -/

private def witMsg : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![200, -20, 10, 5]

private noncomputable def witTarget : Fin 2 → ℂ :=
  CKKS.decode (by decide : (4 : ℕ) ≠ 0) 100 witMsg

private theorem witTarget_approx (j : Fin 2) :
    ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) witMsg j - (100 : ℂ) * witTarget j‖ ≤ 0 := by
  have h100 : ((100 : ℝ) : ℂ) = 100 := by norm_num
  simp only [witTarget, CKKS.decode_apply, CKKS.embedInt_apply, h100,
    mul_inv_cancel_left₀ (by norm_num : (100 : ℂ) ≠ 0), sub_self, norm_zero, le_refl]

private theorem witTarget_re_ge (j : Fin 2) : (6 : ℝ) / 5 ≤ (witTarget j).re := by
  let rest : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -20, 10, 5]
  have hsplit : witMsg = Negacyclic.ofCoeffs ![200, 0, 0, 0] + rest := by
    ext l
    fin_cases l <;> decide
  have hconst : CKKS.embedInt (by decide : (4 : ℕ) ≠ 0)
      (Negacyclic.ofCoeffs ![200, 0, 0, 0]) j = (200 : ℂ) := by
    have hsm : Negacyclic.ofCoeffs ![200, 0, 0, 0] = (200 : ℤ) • (1 : Negacyclic ℤ 4) := by
      ext l
      fin_cases l <;> simp
    rw [hsm, map_zsmul, map_one]
    simp
  have hrest : ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) rest j‖ ≤ 80 := by
    have h := CKKS.norm_embedInt_le (by decide : (4 : ℕ) ≠ 0) rest (B := 20)
      (fun l => by fin_cases l <;> norm_num [rest]) j
    linarith
  have hre : (120 : ℝ) ≤ (CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) witMsg j).re := by
    rw [hsplit, map_add, Pi.add_apply, hconst, Complex.add_re]
    have hneg : -‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) rest j‖ ≤
        (CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) rest j).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have h200 : (200 : ℂ).re = 200 := by norm_num
    linarith
  have hdec : (witTarget j).re = (CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) witMsg j).re / 100 := by
    simp only [witTarget, CKKS.decode_apply, ← CKKS.embedInt_apply,
      show (((100 : ℝ) : ℂ)⁻¹) = ((100⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
  linarith

private theorem witMsg_abs_le (l : Fin 4) : |(witMsg.coeffs l : ℝ)| ≤ 200 := by
  have : |witMsg.coeffs l| ≤ 200 := by fin_cases l <;> decide
  exact_mod_cast this

private theorem witTail_lt_one :
    Real.toNNReal ((4 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((({0, 2} : Finset (Fin 3)).card * 4 : ℕ) : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hterm : (4 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      ((({0, 2} : Finset (Fin 3)).card * 4 : ℕ) : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) =
      24 / Real.exp 32 := by
    rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num [Real.exp_neg]
    ring
  rw [hterm, div_lt_one (Real.exp_pos 32)]
  exact (by norm_num : (24 : ℝ) < 32 + 1).trans (Real.add_one_lt_exp (by norm_num))

-- Witness 1 (additive `< 1` sub-Gaussian): `d = 4` (2 complex slots), `n = 3`, `S = {0, 2}`,
-- prime `q = 16001`, `Δ = 100`, `ε_target = 1 < ‖witTarget j‖`, non-constant `witMsg`, randomized
-- additive shares of ternary secret `(polyUniformPMF 4 1).map castPoly`, fair `±1` coin error and
-- smudging laws (`σ_e = σ_sm = 1`, `B_e = B_sm = 7`).
private example :
    let S : Finset (Fin 3) := {0, 2}
    let secretLaw : PMF (Negacyclic (ZMod 16001) 4) := (polyUniformPMF 4 1).map castPoly
    let shareLaw : PMF (Fin 3 → Negacyclic (ZMod 16001) 4) :=
      secretLaw.bind fun s => (polyUniformPMF 4 1).map fun r =>
        ![castPoly r, 0, s - castPoly r]
    let errLaw := (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => if ω l then (1 : ℤ) else -1
    let smudgLaw := (PMF.pi fun _ : Fin 3 × Fin 4 => PMF.uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun l => if ω (i, l) then (1 : ℤ) else -1
    (∀ j : Fin 2, 1 < ‖witTarget j‖) ∧
      (thresholdCkksDecryptErrorGame (by decide : (4 : ℕ) ≠ 0) 100 S shareLaw errLaw smudgLaw
        witMsg witTarget 1).succProbability < 1 := by
  intro S secretLaw shareLaw errLaw smudgLaw
  have hnorm : ∀ j : Fin 2, 1 < ‖witTarget j‖ := fun j =>
    lt_of_lt_of_le (by linarith [witTarget_re_ge j])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  refine ⟨hnorm, ?_⟩
  have hle := succProbability_thresholdCkksDecryptErrorGame_le_of_subgaussian
    (q := 16001) (B_e := 7) (B_sm := 7) (ε_m := 0) (ε_target := 1)
    (by decide) (by norm_num : (0 : ℝ) < 100) S shareLaw
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    witMsg witTarget witTarget_approx
    (by norm_num [show S.card = 2 by decide])
    (fun l => by
      have : S.card = 2 := by decide
      rw [this]
      linarith [witMsg_abs_le l])
  exact hle.trans_lt witTail_lt_one

-- Witness 2 (additive `= 1` target mismatch): `d = 4`, `n = 3`, `S = {0, 2}`, `q = 16001`,
-- `Δ = 100`, `ε_target = 1`, nonzero `witBadTarget j = witTarget j + 3` (`1 < ‖witBadTarget j‖`),
-- randomized additive shares, and box error/smudging laws `polyUniformPMF 4 1`.
private example :
    let S : Finset (Fin 3) := {0, 2}
    let secretLaw : PMF (Negacyclic (ZMod 16001) 4) := (polyUniformPMF 4 1).map castPoly
    let shareLaw : PMF (Fin 3 → Negacyclic (ZMod 16001) 4) :=
      secretLaw.bind fun s => (polyUniformPMF 4 1).map fun r =>
        ![castPoly r, 0, s - castPoly r]
    let errLaw : PMF (Negacyclic ℤ 4) := polyUniformPMF 4 1
    let smudgLaw : PMF (Fin 3 → Negacyclic ℤ 4) := piFintype fun _ : Fin 3 => polyUniformPMF 4 1
    let witBadTarget : Fin 2 → ℂ := fun j => witTarget j + 3
    (∀ j : Fin 2, 1 < ‖witBadTarget j‖) ∧
      (thresholdCkksDecryptErrorGame (by decide : (4 : ℕ) ≠ 0) 100 S shareLaw errLaw smudgLaw
        witMsg witBadTarget 1).succProbability = 1 := by
  intro S secretLaw shareLaw errLaw smudgLaw witBadTarget
  have hnorm : ∀ j : Fin 2, 1 < ‖witBadTarget j‖ := fun j => by
    have hre : (witBadTarget j).re = (witTarget j).re + 3 := by simp [witBadTarget]
    exact lt_of_lt_of_le (by linarith [witTarget_re_ge j])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  refine ⟨hnorm, ?_⟩
  have hsep : (1 : ℝ) + (0 + (4 : ℝ) * ((1 : ℝ) + (S.card : ℝ) * (1 : ℝ))) / 100 <
      ‖witTarget 0 - witBadTarget 0‖ := by
    have hdiff : ‖witTarget 0 - witBadTarget 0‖ = 3 := by
      simp [witBadTarget]
    norm_num [hdiff, show S.card = 2 by decide]
  exact succProbability_thresholdCkksDecryptErrorGame_mismatch_eq_one
    (q := 16001) (B_e := 1) (B_sm := 1) (by decide) (by norm_num : (0 : ℝ) < 100) S shareLaw
    errLaw smudgLaw
    (fun _ he => (mem_support_polyUniformPMF 4 1 _).mp he)
    (fun _ hsm i _ =>
      (mem_support_polyUniformPMF 4 1 _).mp ((mem_support_piFintype_iff _ _).mp hsm i))
    witMsg witBadTarget 0 (witTarget 0) (witTarget_approx 0)
    (fun l => by
      have : S.card = 2 := by decide
      rw [this]
      linarith [witMsg_abs_le l])
    (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hsep)

-- Witness 3 (Shamir `< 1` sub-Gaussian): `d = 4`, `k = 1`, `n = 3`, `S = {0, 2}`, prime
-- `q = 16001`, `Δ = 100`, `ε_target = 1 < ‖witTarget j‖`, ternary secret law, fair `±1` coin
-- error and smudging laws (`σ_e = σ_sm = 1`, `B_e = B_sm = 7`).
private example :
    ∃ hq : Fact (Nat.Prime 16001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 16001 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let secretLaw : PMF (Negacyclic (ZMod 16001) 4) := (polyUniformPMF 4 1).map castPoly
      let errLaw := (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun l => if ω l then (1 : ℤ) else -1
      let smudgLaw := (PMF.pi fun _ : Fin 3 × Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω i => Negacyclic.ofCoeffs fun l => if ω (i, l) then (1 : ℤ) else -1
      (shamirCkksDecryptErrorGame hkn hnq (by decide : (4 : ℕ) ≠ 0) 100 S secretLaw errLaw
        smudgLaw witMsg witTarget 1).succProbability < 1 := by
  have hq : Fact (Nat.Prime 16001) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  have hle := succProbability_shamirCkksDecryptErrorGame_le_of_subgaussian
    (d := 4) (q := 16001) (k := 1) (n := 3) (B_e := 7) (B_sm := 7) (ε_m := 0) (ε_target := 1)
    (by decide) (by decide) (by decide) (by norm_num : (0 : ℝ) < 100)
    ({0, 2} : Finset (Fin 3)) (by decide) ((polyUniformPMF 4 1).map castPoly)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    witMsg witTarget witTarget_approx
    (by norm_num [show ({0, 2} : Finset (Fin 3)).card = 2 by decide])
    (fun l => by
      have : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      have hfac : ((Nat.factorial 3 ^ 2 : ℕ) : ℝ) = 36 := by norm_num [Nat.factorial]
      rw [this, hfac]
      linarith [witMsg_abs_le l])
  exact hle.trans_lt witTail_lt_one

-- Witness 4 (Shamir `= 1` target mismatch): `d = 4`, `k = 1`, `n = 3`, `S = {0, 2}`, prime
-- `q = 16001`, `Δ = 100`, `ε_target = 1`, nonzero `witBadTarget j = witTarget j + 3`, ternary
-- secret law, and box error/smudging laws `polyUniformPMF 4 1`.
private example :
    ∃ hq : Fact (Nat.Prime 16001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 16001 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let secretLaw : PMF (Negacyclic (ZMod 16001) 4) := (polyUniformPMF 4 1).map castPoly
      let errLaw : PMF (Negacyclic ℤ 4) := polyUniformPMF 4 1
      let smudgLaw : PMF (Fin 3 → Negacyclic ℤ 4) := piFintype fun _ : Fin 3 => polyUniformPMF 4 1
      let witBadTarget : Fin 2 → ℂ := fun j => witTarget j + 3
      (shamirCkksDecryptErrorGame hkn hnq (by decide : (4 : ℕ) ≠ 0) 100 S secretLaw errLaw
        smudgLaw witMsg witBadTarget 1).succProbability = 1 := by
  have hq : Fact (Nat.Prime 16001) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  have hsep : (1 : ℝ) + (0 + (4 : ℝ) * ((1 : ℝ) +
      (({0, 2} : Finset (Fin 3)).card : ℝ) * (1 : ℝ))) / 100 <
      ‖witTarget 0 - (witTarget 0 + 3)‖ := by
    have hdiff : ‖witTarget 0 - (witTarget 0 + 3)‖ = 3 := by simp
    norm_num [hdiff, show ({0, 2} : Finset (Fin 3)).card = 2 by decide]
  exact succProbability_shamirCkksDecryptErrorGame_mismatch_eq_one
    (d := 4) (q := 16001) (k := 1) (n := 3) (B_e := 1) (B_sm := 1)
    (by decide) (by decide) (by decide) (by norm_num : (0 : ℝ) < 100)
    ({0, 2} : Finset (Fin 3)) (by decide) ((polyUniformPMF 4 1).map castPoly)
    (polyUniformPMF 4 1) (piFintype fun _ : Fin 3 => polyUniformPMF 4 1)
    (fun _ he => (mem_support_polyUniformPMF 4 1 _).mp he)
    (fun _ hsm i _ =>
      (mem_support_polyUniformPMF 4 1 _).mp ((mem_support_piFintype_iff _ _).mp hsm i))
    witMsg (fun j => witTarget j + 3) 0 (witTarget 0) (witTarget_approx 0)
    (fun l => by
      have : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      have hfac : ((Nat.factorial 3 ^ 2 : ℕ) : ℝ) = 36 := by norm_num [Nat.factorial]
      rw [this, hfac]
      linarith [witMsg_abs_le l])
    (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hsep)

end Cslib.Crypto.RLWE.ThresholdFHE
