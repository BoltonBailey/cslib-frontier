/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Probabilistic Decryption-Error Games for Shamir Threshold BFV and BGV

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir`, providing probabilistic
decryption-failure games, 2-tail union bounds, sub-Gaussian exponential tail bounds, and exact `= 1`
overflow-shift sharpness theorems for 1-round `(k + 1)`-of-`n` Shamir threshold BFV and BGV
decryption over `Negacyclic (ZMod q) d` (prime `q`, `k < n < q`,
`Nat.Coprime (Nat.factorial n) t`). Background: Shamir secret sharing [Shamir1979], integer `n!`
denominator clearing [Shoup2000Threshold], 1-round threshold decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012, BonehGennaroGoldfederJainKimRasmussenSahai2018],
BFV/BGV encryption [BrakerskiGentryVaikuntanathan2014, FanVercauteren2012], and sub-Gaussian tail
bounds [Hoeffding1963, Vershynin2018].

1. **Shamir threshold BFV decoding-error game** (`shamirBfvDecryptErrorGame`,
   `succProbability_shamirBfvDecryptErrorGame_le`,
   `succProbability_shamirBfvDecryptErrorGame_le_of_subgaussian`,
   `succProbability_shamirBfvDecryptErrorGame_shift_eq_one`): draws secret key `s ← secretLaw`,
   uniform Shamir sharing randomness `r`, uniform ciphertext mask `a`, ciphertext error
   `e ← errLaw`, and party smudging polynomials `e_sm ← smudgLaw`, then runs `shamirShare`,
   `shamirPartial` (`scale = 1`), and `shamirBfvDecrypt` over `S`. Proves a 2-tail union bound
   `δ_e + δ_sm` via `shamirBfvDecrypt_correct`, a sub-Gaussian exponential tail corollary via
   `Cslib.Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`, and exact `= 1` decryption
   failure under the plaintext-step shift `(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`).
2. **Shamir threshold BGV decoding-error game** (`shamirBgvDecryptErrorGame`,
   `succProbability_shamirBgvDecryptErrorGame_le`,
   `succProbability_shamirBgvDecryptErrorGame_le_of_subgaussian`,
   `succProbability_shamirBgvDecryptErrorGame_shift_eq_one`): draws `(s, r, a, e, e_sm)` from the
   same independent laws and runs `shamirPartial` (`scale = t`) and `shamirBgvDecrypt` over `S`.
   Proves a 2-tail union bound `δ_e + δ_sm` via `shamirBgvDecrypt_correct`, a sub-Gaussian
   exponential tail corollary, and exact `= 1` mod-`q` wrap-around failure under the all-`(q / t)`
   shift `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` whenever `¬ t ∣ q` and `[NeZero d]`.

## Scope

All games integrate over independent key, uniform Shamir-randomness, uniform RLWE-mask, ciphertext
noise, and party smudging laws (`PMF`). Both `Game` definitions are `noncomputable`; computational
key-generation indistinguishability, active/malicious corruptions, adaptive reconstruction-set
choice, and PPT witnesses are outside scope. In the sub-Gaussian corollaries, if either variance
proxy `σ = 0`, Lean's real division yields `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2`, giving a valid
trivial upper bound (matching `CslibFrontier.Probability.Product.SubGaussian`). For smudging
simulation of multi-ciphertext transcripts, see `multiShamir_closeTo` in
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecryptErrorGame`: failure-event distribution (`Game`)
  for `(k + 1)`-of-`n` Shamir threshold BFV decryption over `S`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecryptErrorGame`: failure-event distribution (`Game`)
  for `(k + 1)`-of-`n` Shamir threshold BGV decryption over `S`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBfvDecryptErrorGame_le`: 2-tail union
  bound `δ_e + δ_sm` for `shamirBfvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBfvDecryptErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `shamirBfvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBfvDecryptErrorGame_shift_eq_one`: exact
  `= 1` overflow failure for `shamirBfvDecryptErrorGame` under the shift
  `(BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`).
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBgvDecryptErrorGame_le`: 2-tail union
  bound `δ_e + δ_sm` for `shamirBgvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBgvDecryptErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `shamirBgvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBgvDecryptErrorGame_shift_eq_one`: exact
  `= 1` mod-`q` wrap-around failure for `shamirBgvDecryptErrorGame` under the all-`(q / t)` shift
  `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)`.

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
* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014][BrakerskiGentryVaikuntanathan2014].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Shared Probabilistic Shamir-Game Helpers -/

private theorem succProbability_shamir2_le_of_clean {α β γ ε ζ : Type*}
    (pS : PMF α) (pR : PMF β) (pA : PMF γ) (pE : PMF ε) (pSm : PMF ζ)
    (goodE : ε → Prop) (goodSm : ζ → Prop) (fail : α → β → γ → ε → ζ → Bool)
    (hclean : ∀ s r a e e_sm, goodE e → goodSm e_sm → fail s r a e e_sm = false)
    {δE δSm : ℝ≥0}
    (hE : pE.toOuterMeasure {e | ¬ goodE e} ≤ δE)
    (hSm : pSm.toOuterMeasure {e_sm | ¬ goodSm e_sm} ≤ δSm) :
    Game.succProbability (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) ≤ δE + δSm := by
  have houter : (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm).toOuterMeasure {true} ≤
      (δE : ℝ≥0∞) + δSm := by
    refine (PMF.toOuterMeasure_bind_le_add pS _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun s _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pR _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun r _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pA _ ∅ {true} ((δE : ℝ≥0∞) + δSm)
      fun a _ _ => ?_).trans_eq (by simp)
    refine (PMF.toOuterMeasure_bind_le_add pE _ {e | ¬ goodE e} {true} (δSm : ℝ≥0∞)
      fun e _ he => ?_).trans (add_le_add hE le_rfl)
    refine le_trans ?_ hSm
    rw [PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.OuterMeasure.mono _ fun e_sm hesm hgood => ?_
    have htrue : fail s r a e e_sm = true := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hesm
    rw [hclean s r a e e_sm (not_not.mp he) hgood] at htrue
    exact Bool.false_ne_true htrue
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

private theorem succProbability_shamir2_eq_one_of_fail {α β γ ε ζ : Type*}
    (pS : PMF α) (pR : PMF β) (pA : PMF γ) (pE : PMF ε) (pSm : PMF ζ)
    (fail : α → β → γ → ε → ζ → Bool)
    (hfail : ∀ s ∈ pS.support, ∀ r ∈ pR.support, ∀ a ∈ pA.support,
      ∀ e ∈ pE.support, ∀ e_sm ∈ pSm.support, fail s r a e e_sm = true) :
    Game.succProbability (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) = 1 := by
  have hpure : (pS.bind fun s => pR.bind fun r => pA.bind fun a =>
      pE.bind fun e => pSm.map fun e_sm => fail s r a e e_sm) = PMF.pure true :=
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r hr =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha =>
          Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
            Probability.PMF.map_eq_pure_iff.mpr fun e_sm hsm =>
              hfail s hs r hr a ha e he e_sm hsm
  rw [hpure]
  simp [Game.succProbability]

private theorem poly_tail_subgaussian_le {d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ j : Fin d, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ j).toMeasure) :
    ((PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun j => val (ω j)).toOuterMeasure
        {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B : ℤ)} ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_fin] using
    PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω => Negacyclic.ofCoeffs fun j => val (ω j))
      {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B : ℤ)}
      (fun ω hω => by simpa only [Set.mem_ofPred_eq, Negacyclic.coeffs_ofCoeffs] using hω)

private theorem polyVec_subset_tail_subgaussian_le {n d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (S : Finset (Fin n))
    (μ : Fin n × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ i ∈ S, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ (i, j)).toMeasure) :
    ((PMF.pi μ).map fun ω i => Negacyclic.ofCoeffs fun j => val (ω (i, j))).toOuterMeasure
        {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ≤
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  let δ : ℝ := 2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))
  let bad (idx : Fin n × Fin d) : Set Ω :=
    if idx.1 ∈ S then {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|} else ∅
  let φ : (Fin n × Fin d → Ω) → (Fin n → Negacyclic ℤ d) :=
    fun ω i => Negacyclic.ofCoeffs fun j => val (ω (i, j))
  have hsub_ev : φ ⁻¹' {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ⊆
      {ω | ∃ idx, ω idx ∈ bad idx} := fun ω hω => by
    simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, j, hij⟩ := hω
    refine ⟨(i, j), ?_⟩
    simp only [bad, hi, ↓reduceIte, Set.mem_ofPred_eq]
    exact_mod_cast show (B : ℤ) + 1 ≤ |val (ω (i, j))| by omega
  have hmono : ((PMF.pi μ).map φ).toOuterMeasure
        {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B : ℤ)} ≤
      (PMF.pi μ).toOuterMeasure {ω | ∃ idx, ω idx ∈ bad idx} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ hsub_ev
  have hsum := toOuterMeasure_pi_exists_le μ bad
  ennreal_to_real at hmono hsum
  have hterm : ∑ idx : Fin n × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal ≤
      ((S.card * d : ℕ) : ℝ) * δ := by
    calc ∑ idx : Fin n × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal
        = ∑ idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)),
            ((μ idx).toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal := by
          have hfilt : (Finset.univ : Finset (Fin n × Fin d)).filter (fun idx => idx.1 ∈ S) =
              S ×ˢ (Finset.univ : Finset (Fin d)) := by
            ext ⟨i, j⟩
            simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hi : idx.1 ∈ S <;> simp [bad, hi]
      _ ≤ ∑ _idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)), δ :=
          Finset.sum_le_sum fun ⟨i, j⟩ hidx => by
            have hi : i ∈ S := (Finset.mem_product.mp hidx).1
            simpa only [δ, NNReal.coe_pow] using
              toOuterMeasure_abs_ge_toReal_le (μ (i, j)) (fun x => (val x : ℝ)) (σ ^ 2)
                (Nat.cast_nonneg (B + 1)) (hsub i hi j)
      _ = ((S.card * d : ℕ) : ℝ) * δ := by
          simp [Finset.card_product, nsmul_eq_mul]
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((hmono.trans hsum).trans hterm)

/-! ### Section 1: Shamir Threshold BFV Decryption-Error Game -/

/-- Probabilistic decryption-error game for 1-round `(k + 1)`-of-`n` Shamir threshold BFV
decryption over `S`: draws `s ← secretLaw`, uniform Shamir sharing randomness `r`, uniform mask
`a`, ciphertext noise `e ← errLaw`, and party smudging polynomials `e_sm ← smudgLaw`, returning
`true` iff `shamirBfvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def shamirBfvDecryptErrorGame {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          smudgLaw.map fun e_sm =>
            let ct := BFV.encrypt t s a e m
            let shares := shamirShare hkn hnq r s
            decide (shamirBfvDecrypt t hcop S ct
              (fun i => shamirPartial n 1 ct (shares i) (e_sm i)) ≠ m)

/-- Two-tail union bound for `shamirBfvDecryptErrorGame`: whenever `k + 1 ≤ S.card`, the Shamir
BFV noise budget `hq` holds, `Pr[‖e‖_∞ > B_e] ≤ δ_e`, and
`Pr[∃ i ∈ S, ‖e_sm i‖_∞ > B_sm] ≤ δ_sm`, decryption failure probability is at most
`δ_e + δ_sm`. -/
theorem succProbability_shamirBfvDecryptErrorGame_le {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q)
    {δ_e δ_sm : ℝ≥0}
    (he : errLaw.toOuterMeasure {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : smudgLaw.toOuterMeasure
      {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirBfvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m).succProbability ≤
      δ_e + δ_sm := by
  unfold shamirBfvDecryptErrorGame
  refine succProbability_shamir2_le_of_clean _ _ _ _ _ _ _ _
    (fun s r a e e_sm he' hsm' => ?_) he hsm
  have hdec := shamirBfvDecrypt_correct hkn hnq hcop r s S hS
    (BFV.encrypt t s a e m) m e e_sm (BFV.phase_encrypt t s a e m) he' hsm' hq
  simp [hdec]

/-- Sub-Gaussian exponential tail bound for `shamirBfvDecryptErrorGame`: under independent
sub-Gaussian coordinate laws for ciphertext error (`σ_e`) and participating party smudging (`σ_sm`
for `i ∈ S`), failure probability is bounded by `d * 2 * exp (-(B_e + 1)² / (2 * σ_e²)) +
(S.card * d) * 2 * exp (-(B_sm + 1)² / (2 * σ_sm²))`. -/
theorem succProbability_shamirBfvDecryptErrorGame_le_of_subgaussian {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t] {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ j : Fin d, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : ∀ i ∈ S, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    (shamirBfvDecryptErrorGame hkn hnq hcop S secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirBfvDecryptErrorGame_le hkn hnq hcop S hS secretLaw _ _ m hq
    (poly_tail_subgaussian_le μ_e val_e σ_e hsub_e)
    (polyVec_subset_tail_subgaussian_le S μ_sm val_sm σ_sm hsub_sm)

/-- Exact `= 1` overflow failure for `shamirBfvDecryptErrorGame`: shifting any `B_e`-supported
error law `errLaw` by `e_shift = (BFV.delta q t : ℤ) • BFV.plainLift δm` (`δm ≠ 0`) forces
`shamirBfvDecrypt` to return `m + δm ≠ m` on every supported draw when the Shamir BFV noise budget
holds at `B_e + q % t`. -/
theorem succProbability_shamirBfvDecryptErrorGame_shift_eq_one {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm ∈ smudgLaw.support, ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (m δm : Negacyclic (ZMod t) d) (hδm : δm ≠ 0)
    (hq : 2 * (t * (Nat.factorial n ^ 2 * (B_e + q % t) + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (shamirBfvDecryptErrorGame hkn hnq hcop S secretLaw (errLaw.map (· + e_shift)) smudgLaw
      m).succProbability = 1 := by
  intro e_shift
  unfold shamirBfvDecryptErrorGame
  refine succProbability_shamir2_eq_one_of_fail _ _ _ _ _ _ fun s _ r _ a _ e' he' e_sm hsm' => ?_
  obtain ⟨e, he_supp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
  let e_eff : Negacyclic ℤ d := e - ((q % t : ℕ) : ℤ) • BFV.addWrap m δm
  have hphase : (BFV.encrypt t s a (e + e_shift) m).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m + δm) + e_eff) := by
    rw [BFV.phase_encrypt]
    have hsum : (BFV.delta q t : ℤ) • BFV.plainLift m + (e + e_shift) =
        (BFV.delta q t : ℤ) • (BFV.plainLift m + BFV.plainLift δm) + e := by
      dsimp only [e_shift]
      rw [smul_add]
      abel
    rw [hsum, BFV.plainLift_add_eq m δm, smul_add, map_add, map_add, BFV.castPoly_delta_mul_t]
    simp only [e_eff, map_add, map_sub]
    abel
  have he_eff : ∀ j : Fin d, |e_eff.coeffs j| ≤ ((B_e + q % t : ℕ) : ℤ) := fun j => by
    have hwrap : |(((q % t : ℕ) : ℤ) • BFV.addWrap m δm).coeffs j| ≤ ((q % t : ℕ) : ℤ) := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast]
      exact (mul_le_mul_of_nonneg_left (BFV.abs_addWrap_le_one m δm j)
        (Int.natCast_nonneg _)).trans_eq (mul_one _)
    simpa only [e_eff, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
      (abs_sub _ _).trans (add_le_add (he e he_supp j) hwrap)
  have hdec := shamirBfvDecrypt_correct hkn hnq hcop r s S hS
    (BFV.encrypt t s a (e + e_shift) m) (m + δm) e_eff e_sm hphase he_eff (hsm e_sm hsm') hq
  have hne : m + δm ≠ m := fun h => hδm (add_eq_left.mp h)
  simp [hdec, hne]

/-! ### Section 2: Shamir Threshold BGV Decryption-Error Game -/

/-- Probabilistic decryption-error game for 1-round `(k + 1)`-of-`n` Shamir threshold BGV
decryption over `S`: draws `s ← secretLaw`, uniform Shamir sharing randomness `r`, uniform mask
`a`, ciphertext noise `e ← errLaw`, and party smudging polynomials `e_sm ← smudgLaw`, returning
`true` iff `shamirBgvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def shamirBgvDecryptErrorGame {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          smudgLaw.map fun e_sm =>
            let ct := BGV.encrypt t s a e m
            let shares := shamirShare hkn hnq r s
            decide (shamirBgvDecrypt t hcop S ct
              (fun i => shamirPartial n (t : ℤ) ct (shares i) (e_sm i)) ≠ m)

/-- Two-tail union bound for `shamirBgvDecryptErrorGame`: whenever `k + 1 ≤ S.card`, the Shamir
BGV noise budget `hq` holds, `Pr[‖e‖_∞ > B_e] ≤ δ_e`, and
`Pr[∃ i ∈ S, ‖e_sm i‖_∞ > B_sm] ≤ δ_sm`, decryption failure probability is at most
`δ_e + δ_sm`. -/
theorem succProbability_shamirBgvDecryptErrorGame_le {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    {δ_e δ_sm : ℝ≥0}
    (he : errLaw.toOuterMeasure {e | ¬ ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ)} ≤ δ_e)
    (hsm : smudgLaw.toOuterMeasure
      {e_sm | ¬ ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirBgvDecryptErrorGame hkn hnq hcop S secretLaw errLaw smudgLaw m).succProbability ≤
      δ_e + δ_sm := by
  unfold shamirBgvDecryptErrorGame
  refine succProbability_shamir2_le_of_clean _ _ _ _ _ _ _ _
    (fun s r a e e_sm he' hsm' => ?_) he hsm
  have hv : ∀ j : Fin d, |(centerLiftPoly m + (t : ℤ) • e).coeffs j| ≤
      ((t / 2 + t * B_e : ℕ) : ℤ) := fun j => by
    have htri : |(centerLiftPoly m + (t : ℤ) • e).coeffs j| ≤
        |(centerLiftPoly m).coeffs j| + (t : ℤ) * |e.coeffs j| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
        abs_add_le ((centerLiftPoly m).coeffs j) ((t : ℤ) * e.coeffs j)
    rw [Nat.cast_add, Nat.cast_mul]
    exact htri.trans (add_le_add (abs_centerLiftPoly_le m j)
      (mul_le_mul_of_nonneg_left (he' j) (Int.natCast_nonneg t)))
  have hmod : castPoly (q := t) (centerLiftPoly m + (t : ℤ) • e) = m := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hdec := shamirBgvDecrypt_correct hkn hnq hcop r s S hS
    (BGV.encrypt t s a e m) (centerLiftPoly m + (t : ℤ) • e) m e_sm
    (BGV.phase_encrypt t s a e m) hmod hv hsm' hq
  simp [hdec]

/-- Sub-Gaussian exponential tail bound for `shamirBgvDecryptErrorGame`: under independent
sub-Gaussian coordinate laws for ciphertext error (`σ_e`) and participating party smudging (`σ_sm`
for `i ∈ S`), failure probability is bounded by `d * 2 * exp (-(B_e + 1)² / (2 * σ_e²)) +
(S.card * d) * 2 * exp (-(B_sm + 1)² / (2 * σ_sm²))`. -/
theorem succProbability_shamirBgvDecryptErrorGame_le_of_subgaussian {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero t] {Ω_e Ω_sm : Type*} [Finite Ω_e] [Finite Ω_sm]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ j : Fin d, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e j).toMeasure)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : ∀ i ∈ S, ∀ j : Fin d,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, j)).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e) +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    (shamirBgvDecryptErrorGame hkn hnq hcop S secretLaw
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun j => val_e (ω j))
      ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirBgvDecryptErrorGame_le hkn hnq hcop S hS secretLaw _ _ m hq
    (poly_tail_subgaussian_le μ_e val_e σ_e hsub_e)
    (polyVec_subset_tail_subgaussian_le S μ_sm val_sm σ_sm hsub_sm)

/-- Exact `= 1` mod-`q` wrap-around failure for `shamirBgvDecryptErrorGame`: shifting any
`B_e`-supported error law `errLaw` by `e_shift = Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)`
when `¬ t ∣ q` and `0 < d` forces `shamirBgvDecrypt` to shift the recovered plaintext by
`-(q : ZMod t) ≠ 0` on every supported draw under the Shamir BGV noise budget `hq` (which also
forces `t ≠ 0`). -/
theorem succProbability_shamirBgvDecryptErrorGame_shift_eq_one {d t q k n B_e B_sm : ℕ}
    [Fact q.Prime] [NeZero d] (hdvd : ¬ t ∣ q)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errLaw : PMF (Negacyclic ℤ d)) (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support, ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ e_sm ∈ smudgLaw.support, ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (Nat.factorial n ^ 2 * (t / 2 + t * B_e + q % t) +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (shamirBgvDecryptErrorGame hkn hnq hcop S secretLaw (errLaw.map (· + e_shift)) smudgLaw
      m).succProbability = 1 := by
  have : NeZero t := ⟨fun ht => by
    subst ht
    have hfac : 0 < Nat.factorial n ^ 2 := pow_pos (Nat.factorial_pos n) 2
    have hqpos : 0 < q := (Fact.out : q.Prime).pos
    have h1 : q ≤ Nat.factorial n ^ 2 * q := Nat.le_mul_of_pos_left q hfac
    simp only [Nat.zero_div, zero_mul, add_zero, zero_add, Nat.mod_zero, mul_zero] at hq
    omega⟩
  intro e_shift
  unfold shamirBgvDecryptErrorGame
  refine succProbability_shamir2_eq_one_of_fail _ _ _ _ _ _ fun s _ r _ a _ e' he' e_sm hsm' => ?_
  obtain ⟨e, he_supp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
  let oneZ : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (1 : ℤ)
  let v_eff : Negacyclic ℤ d := centerLiftPoly m + (t : ℤ) • (e + e_shift) - (q : ℤ) • oneZ
  have hphase : (BGV.encrypt t s a (e + e_shift) m).phase s = castPoly v_eff := by
    rw [BGV.phase_encrypt]
    simp only [v_eff, map_sub, castPoly_smul_self, sub_zero]
  have hv : ∀ j : Fin d, |v_eff.coeffs j| ≤ ((t / 2 + t * B_e + q % t : ℕ) : ℤ) := fun j => by
    have hdmZ : (t : ℤ) * ((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
      exact_mod_cast Nat.div_add_mod q t
    have hcoeff : v_eff.coeffs j =
        (centerLiftPoly m).coeffs j + (t : ℤ) * e.coeffs j - ((q % t : ℕ) : ℤ) := by
      simp only [v_eff, e_shift, oneZ, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
        Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
    have h1 := abs_sub ((centerLiftPoly m).coeffs j + (t : ℤ) * e.coeffs j) ((q % t : ℕ) : ℤ)
    have h2 := abs_add_le ((centerLiftPoly m).coeffs j) ((t : ℤ) * e.coeffs j)
    rw [hcoeff, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    rw [Int.abs_natCast] at h1
    rw [abs_mul, Int.abs_natCast] at h2
    exact h1.trans (add_le_add (h2.trans (add_le_add (abs_centerLiftPoly_le m j)
      (mul_le_mul_of_nonneg_left (he e he_supp j) (Int.natCast_nonneg t)))) le_rfl)
  have hdec := shamirBgvDecrypt_correct hkn hnq hcop r s S hS
    (BGV.encrypt t s a (e + e_shift) m) v_eff (castPoly (q := t) v_eff) e_sm
    hphase rfl hv (hsm e_sm hsm') hq
  have hne : castPoly (q := t) v_eff ≠ m := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
    simp only [v_eff, oneZ, map_sub, map_add, castPoly_centerLiftPoly, castPoly_smul_self,
      add_zero, Negacyclic.coeffs_sub, Pi.sub_apply, sub_eq_self, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_one,
      Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact hdvd h0
  simp [hdec, hne]

/-! ### Section 3: Non-Vacuous Witnesses (`k = 1, n = 3, S = {0, 2}, d = 2, t = 5, q = 7001`) -/

private noncomputable def witSecretLaw : PMF (Negacyclic (ZMod 7001) 2) :=
  (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    castPoly (Negacyclic.ofCoeffs fun j => if ω j then (1 : ℤ) else -1)

private noncomputable def witCoinPoly : PMF (Negacyclic ℤ 2) :=
  (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun j => if ω j then (1 : ℤ) else -1

private theorem mem_support_witCoinPoly {e : Negacyclic ℤ 2} (he : e ∈ witCoinPoly.support)
    (j : Fin 2) : |e.coeffs j| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases h : ω j <;> simp [h]

private theorem mem_support_boxSmudg {d n B : ℕ} {e_sm : Fin n → Negacyclic ℤ d}
    (hsm : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B).support)
    (i : Fin n) (j : Fin d) : |(e_sm i).coeffs j| ≤ (B : ℤ) :=
  (mem_support_polyUniformPMF d B _).mp ((mem_support_piFintype_iff _ _).mp hsm i) j

private theorem witSubgaussianTail_lt_one :
    Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((({0, 2} : Finset (Fin 3)).card * 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp : (2 : ℝ) ^ 18 < Real.exp 18 := by
    have hpow := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 18 ≠ 0)
    rwa [← Real.exp_natCast_mul, mul_one] at hpow
  have hinv : Real.exp (-18) < (262144 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    have h262 : (262144 : ℝ) < Real.exp 18 := by
      norm_num at hexp
      linarith
    exact inv_strictAnti₀ (by norm_num) h262
  have hneg : -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -18 := by norm_num
  have hcard : (({0, 2} : Finset (Fin 3)).card * 2 : ℕ) = 4 := by decide
  rw [hneg, hcard, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num
  linarith

-- Non-vacuous `< 1` Shamir threshold BFV sub-Gaussian witness at `k = 1, n = 3, S = {0, 2}`,
-- `d = 2, t = 5, q = 7001`, non-constant message `![1, 2]`, fair `±1` coin secrets, errors, and
-- smudging (`σ = 1`).
private example :
    ∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let smudgLaw := (PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i => Negacyclic.ofCoeffs fun j => if ω (i, j) then (1 : ℤ) else -1
      S.card = 2 ∧
        (shamirBfvDecryptErrorGame hkn hnq hcop S witSecretLaw witCoinPoly smudgLaw
          m).succProbability < 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  refine ⟨hq, by decide, ?_⟩
  have hle := succProbability_shamirBfvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (B_e := 5) (B_sm := 5)
    (by decide) (by decide) (by decide) ({0, 2} : Finset (Fin 3)) (by decide)
    witSecretLaw (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![1, 2]) (by decide)
  exact hle.trans_lt witSubgaussianTail_lt_one

-- Non-vacuous `= 1` Shamir threshold BFV shift witness at `k = 1, n = 3, S = {0, 2}`,
-- `d = 2, t = 5, q = 7001`, non-constant `m = ![1, 2]`, `δm = ![1, 0]`, fair `±1` coin secrets
-- and errors, and uniform box smudging `polyUniformPMF 2 1`.
private example :
    ∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let δm : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 0]
      let e_shift : Negacyclic ℤ 2 := (BFV.delta 7001 5 : ℤ) • BFV.plainLift δm
      let smudgLaw := piFintype fun _ : Fin 3 => polyUniformPMF 2 1
      (shamirBfvDecryptErrorGame hkn hnq hcop S witSecretLaw (witCoinPoly.map (· + e_shift))
        smudgLaw m).succProbability = 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  exact succProbability_shamirBfvDecryptErrorGame_shift_eq_one
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (B_e := 1) (B_sm := 1)
    (by decide) (by decide) (by decide) ({0, 2} : Finset (Fin 3)) (by decide)
    witSecretLaw witCoinPoly (piFintype fun _ : Fin 3 => polyUniformPMF 2 1)
    (fun _ he => mem_support_witCoinPoly he)
    (fun _ hsm i _ => mem_support_boxSmudg hsm i)
    (Negacyclic.ofCoeffs ![1, 2]) (Negacyclic.ofCoeffs ![1, 0]) (by decide) (by decide)

-- Non-vacuous `< 1` Shamir threshold BGV sub-Gaussian witness at `k = 1, n = 3, S = {0, 2}`,
-- `d = 2, t = 5, q = 7001`, non-constant message `![1, 2]`, fair `±1` coin secrets, errors, and
-- smudging (`σ = 1`).
private example :
    ∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let smudgLaw := (PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i => Negacyclic.ofCoeffs fun j => if ω (i, j) then (1 : ℤ) else -1
      S.card = 2 ∧
        (shamirBgvDecryptErrorGame hkn hnq hcop S witSecretLaw witCoinPoly smudgLaw
          m).succProbability < 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  refine ⟨hq, by decide, ?_⟩
  have hle := succProbability_shamirBgvDecryptErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (B_e := 5) (B_sm := 5)
    (by decide) (by decide) (by decide) ({0, 2} : Finset (Fin 3)) (by decide)
    witSecretLaw (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ => hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) (fun b => if b then 1 else -1) 1
    (fun _ _ _ => hasSubgaussianMGF_fairBoolCoin)
    (Negacyclic.ofCoeffs ![1, 2]) (by decide)
  exact hle.trans_lt witSubgaussianTail_lt_one

-- Non-vacuous `= 1` Shamir threshold BGV wrap-around shift witness at `k = 1, n = 3, S = {0, 2}`,
-- `d = 2, t = 5, q = 7001`, non-constant `m = ![1, 2]`, fair `±1` coin secrets and errors, and
-- uniform box smudging `polyUniformPMF 2 1`.
private example :
    ∃ hq : Fact (Nat.Prime 7001),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 7001 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {0, 2}
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let e_shift : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun _ => ((7001 / 5 : ℕ) : ℤ)
      let smudgLaw := piFintype fun _ : Fin 3 => polyUniformPMF 2 1
      (shamirBgvDecryptErrorGame hkn hnq hcop S witSecretLaw (witCoinPoly.map (· + e_shift))
        smudgLaw m).succProbability = 1 := by
  have hq : Fact (Nat.Prime 7001) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  exact succProbability_shamirBgvDecryptErrorGame_shift_eq_one
    (d := 2) (t := 5) (q := 7001) (k := 1) (n := 3) (B_e := 1) (B_sm := 1)
    (by decide) (by decide) (by decide) (by decide) ({0, 2} : Finset (Fin 3)) (by decide)
    witSecretLaw witCoinPoly (piFintype fun _ : Fin 3 => polyUniformPMF 2 1)
    (fun _ he => mem_support_witCoinPoly he)
    (fun _ hsm i _ => mem_support_boxSmudg hsm i)
    (Negacyclic.ofCoeffs ![1, 2]) (by decide)

end Cslib.Crypto.RLWE.ThresholdFHE
