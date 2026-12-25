/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Bootstrap
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Refresh Error Games and Multi-Query Mod-`q` Simulation for Collective Bootstrapping

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Bootstrap`,
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete`, and
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation` providing probabilistic
decryption/slot-error games with sub-Gaussian exponential tails and exact `= 1` overflow failures,
together with `Q`-query proper-coalition statistical simulation of the mod-`q` share component for
1-round collective modulus refresh (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [Hoeffding1963], [Vershynin2018]).

1. **Probabilistic 1-round collective refresh error games**:
   - **BFV** (`bfvRefreshDecodeErrorGame`, `succProbability_bfvRefreshDecodeErrorGame_le`,
     `succProbability_bfvRefreshDecodeErrorGame_le_of_subgaussian`,
     `succProbability_bfvRefreshDecodeErrorGame_shift_eq_one`): 3-tail union bound
     `δ_e + δ₀ + δ₁` via `bfvRefresh_decrypt_eq`, sub-Gaussian exponential tail corollary via
     `Cslib.Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`, and exact `= 1` overflow
     failure under the all-ones plaintext shift
     `(BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)` when `1 < t`, `t ∣ q`.
   - **BGV** (`bgvRefreshDecodeErrorGame`, `succProbability_bgvRefreshDecodeErrorGame_le`,
     `succProbability_bgvRefreshDecodeErrorGame_le_of_subgaussian`,
     `succProbability_bgvRefreshDecodeErrorGame_shift_eq_one`): 3-tail union bound via
     `refresh_phase_and_noise_le` at `η = t` and `BGV.decrypt_of_phase`, sub-Gaussian exponential
     tail corollary, and exact `= 1` mod-`q` wrap-around failure under the all-`(q / t)` shift
     `e_shift = Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)` when `¬ t ∣ q`.
   - **CKKS** (`ckksRefreshErrorGame`, `succProbability_ckksRefreshErrorGame_le`,
     `succProbability_ckksRefreshErrorGame_le_of_subgaussian`,
     `succProbability_ckksRefreshErrorGame_shift_eq_one`): 3-tail union bound on the centered-lift
     canonical-embedding slot error at `η = 1`, sub-Gaussian exponential tail corollary, and exact
     `= 1` slot-shift failure under the constant shift `(K : ℤ) • 1`.
2. **`Q`-query proper-coalition (`C ≠ Finset.univ`) collective-refresh mod-`q` simulation**
   (`MultiRefreshModQView`, `multiRefreshModQRealViewWith`, `multiRefreshModQSimViewWith`,
   `multiRefreshModQRealView`, `multiRefreshModQSimView`, `multiBFVRefreshModQRealView`,
   `multiBFVRefreshModQSimView`, `multiRefreshModQView_closeTo_of_ne_univ`,
   `multiBFVRefreshModQView_closeTo_of_ne_univ`): shares one uniform additive secret sharing of `s`
   across all `Q` refresh queries with fresh independent per-query masks and smudging errors,
   proving direct `ℝ≥0` `CloseTo` bounds summed over `r : Fin Q`.

## Scope

The probabilistic refresh error games fix keys, shares, and public masks
`(s, s_share, s', s'_share, a, a')` and integrate over independent input-noise, mod-`q` smudging,
mod-`Q` noise, and uniform refresh-mask laws. In the sub-Gaussian corollaries, if any variance
proxy `σ = 0`, Lean's real division yields `-(B + 1)² / 0 = 0`, so `2 * exp 0 = 2`, giving a valid
trivial upper bound (matching `CslibFrontier.Probability.Product.SubGaussian`).

The `Q`-query statistical simulation results cover **only the mod-`q` share component** (excluding
the accompanying mod-`Q` shares `refreshShare1` and `bfvRefreshShare1`), for a static passive
corrupt coalition `C ≠ Finset.univ` and a fixed query vector `cts : Fin Q → Ciphertext d q`
reusing one additive secret sharing of `s` (matching the scope of
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Bootstrap`). Computational RLWE security of
the accompanying mod-`Q` shares, joint `(h₀, h₁)` transcript privacy, adaptive query choice,
active/malicious corruptions, and multi-party CRS generation are out of scope. All `Game` and
`PMF`-valued views are `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshDecodeErrorGame`: failure-event distribution (`Game`)
  for 1-round collective BFV refresh decoding error under random input, mod-`q`, and mod-`Q`
  noise and uniform plaintext masks.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshDecodeErrorGame`: failure-event distribution (`Game`)
  for 1-round collective BGV refresh decoding error (`η = t`) under random input, mod-`q`, and
  mod-`Q` noise and uniform integer masks in `[-B_u, B_u]^d`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksRefreshErrorGame`: failure-event distribution (`Game`) for
  1-round collective CKKS refresh slot error (`η = 1`) exceeding `ε_target` at slot `j`.
* `Cslib.Crypto.RLWE.ThresholdFHE.MultiRefreshModQView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiRefreshModQRealViewWith`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiRefreshModQSimViewWith`: `Q`-query mod-`q` share adversary
  view type and parameterized real/simulated distributions sharing one additive secret sharing.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiRefreshModQRealView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiRefreshModQSimView`: real and simulated `Q`-query mod-`q`
  share distributions for `η`-scaled collective refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiBFVRefreshModQRealView`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiBFVRefreshModQSimView`: real and simulated `Q`-query mod-`q`
  share distributions for BFV collective refresh with uniform plaintext masks.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bfvRefreshDecodeErrorGame_le`: 3-tail union bound
  `δ_e + δ₀ + δ₁` for `bfvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bfvRefreshDecodeErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `bfvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bfvRefreshDecodeErrorGame_shift_eq_one`: exact
  `= 1` overflow failure for `bfvRefreshDecodeErrorGame` under the all-ones shift
  `(BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bgvRefreshDecodeErrorGame_le`: 3-tail union bound
  `δ_e + δ₀ + δ₁` for `bgvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bgvRefreshDecodeErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `bgvRefreshDecodeErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_bgvRefreshDecodeErrorGame_shift_eq_one`: exact
  `= 1` mod-`q` wrap-around failure for `bgvRefreshDecodeErrorGame` under the all-`(q / t)` shift
  `Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_ckksRefreshErrorGame_le`: 3-tail union bound
  `δ_e + δ₀ + δ₁` for `ckksRefreshErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_ckksRefreshErrorGame_le_of_subgaussian`:
  sub-Gaussian exponential tail corollary for `ckksRefreshErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_ckksRefreshErrorGame_shift_eq_one`: exact `= 1`
  slot-shift failure for `ckksRefreshErrorGame` under `(K : ℤ) • 1`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiRefreshModQView_closeTo_of_ne_univ`: `Q`-query `CloseTo`
  bound `∑ r, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_u + 1)` for `η`-scaled collective refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiBFVRefreshModQView_closeTo_of_ne_univ`: `Q`-query `CloseTo`
  bound `∑ r, ((d * (B_e r + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)` for BFV collective refresh.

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
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Shared Probabilistic Refresh Helpers -/

private theorem succProbability_refresh3_le_of_clean {α β γ U : Type*}
    (pA : PMF α) (pB : PMF β) (pC : PMF γ) (pU : PMF U)
    (goodA : α → Prop) (goodB : β → Prop) (goodC : γ → Prop)
    (fail : α → β → γ → U → Bool)
    (hclean : ∀ a b c u, goodA a → goodB b → goodC c → u ∈ pU.support → fail a b c u = false)
    {δA δB δC : ℝ≥0}
    (hA : pA.toOuterMeasure {a | ¬ goodA a} ≤ δA)
    (hB : pB.toOuterMeasure {b | ¬ goodB b} ≤ δB)
    (hC : pC.toOuterMeasure {c | ¬ goodC c} ≤ δC) :
    Game.succProbability (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.map fun u => fail a b c u) ≤ δA + δB + δC := by
  have houter : (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.map fun u => fail a b c u).toOuterMeasure {true} ≤ (δA : ℝ≥0∞) + ((δB : ℝ≥0∞) + δC) := by
    refine (PMF.toOuterMeasure_bind_le_add pA _ {a | ¬ goodA a} {true} ((δB : ℝ≥0∞) + δC)
      fun a _ ha => ?_).trans (add_le_add hA le_rfl)
    refine (PMF.toOuterMeasure_bind_le_add pB _ {b | ¬ goodB b} {true} (δC : ℝ≥0∞)
      fun b _ hb => ?_).trans (add_le_add hB le_rfl)
    refine (PMF.toOuterMeasure_bind_le_add pC _ {c | ¬ goodC c} {true} 0
      fun c _ hc => ?_).trans (by simpa only [add_zero] using hC)
    have hfalse : (pU.map fun u => fail a b c u) = PMF.pure false := by
      rw [← _root_.PMF.bind_pure_comp]
      exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun u hu => by
        simp [hclean a b c u (not_not.mp ha) (not_not.mp hb) (not_not.mp hc) hu]
    rw [hfalse]
    simp
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  refine (?_ : Game.succProbability _ ≤ δA + (δB + δC)).trans_eq (by ac_rfl)
  ennreal_to_nnreal using houter

private theorem succProbability_refresh3_eq_one_of_fail {α β γ U : Type*}
    (pA : PMF α) (pB : PMF β) (pC : PMF γ) (pU : PMF U)
    (fail : α → β → γ → U → Bool)
    (hfail : ∀ a ∈ pA.support, ∀ b ∈ pB.support, ∀ c ∈ pC.support, ∀ u ∈ pU.support,
      fail a b c u = true) :
    Game.succProbability (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.map fun u => fail a b c u) = 1 := by
  have hpure : (pA.bind fun a => pB.bind fun b => pC.bind fun c =>
      pU.map fun u => fail a b c u) = PMF.pure true :=
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun b hb =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => by
          rw [← _root_.PMF.bind_pure_comp]
          exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun u hu => by
            simp [hfail a ha b hb c hc u hu]
  rw [hpure]
  simp [Game.succProbability]

private theorem poly_tail_subgaussian_le {d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ k, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k).toMeasure) :
    ((PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun k => val (ω k)).toOuterMeasure
        {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B : ℤ)} ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_fin] using
    PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω => Negacyclic.ofCoeffs fun k => val (ω k))
      {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B : ℤ)}
      (fun ω hω => by simpa only [Set.mem_ofPred_eq, Negacyclic.coeffs_ofCoeffs] using hω)

private theorem polyVec_tail_subgaussian_le {n d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin n × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    ((PMF.pi μ).map fun ω i => Negacyclic.ofCoeffs fun k => val (ω (i, k))).toOuterMeasure
        {e | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e i).coeffs k| ≤ (B : ℤ)} ≤
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω i => Negacyclic.ofCoeffs fun k => val (ω (i, k)))
      {e | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e i).coeffs k| ≤ (B : ℤ)}
      (fun ω hω hall => hω fun i k => by
        simpa only [Negacyclic.coeffs_ofCoeffs] using hall (i, k))

/-! ### Section 1: BFV Collective Refresh Decoding-Error Game -/

/-- Failure-event distribution (`Game`) for 1-round collective BFV refresh decoding error: the
distribution of the decoding-error indicator `BFV.decrypt t s' ct_out ≠ m` over input ciphertext
noise `errLaw`, mod-`q` smudging noise `e₀Law`, mod-`Q` noise `e₁Law`, and independent uniform
plaintext masks in `Negacyclic (ZMod t) d`. -/
@[expose] noncomputable def bfvRefreshDecodeErrorGame {d t q Q n : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => PMF.uniformOfFintype (Negacyclic (ZMod t) d)).map fun u =>
          let ct := BFV.encrypt t s a e m
          decide (BFV.decrypt t s'
            (bfvRefreshCombine t ct a'
              (fun i => bfvRefreshShare0 t ct (s_share i) (u i) (e₀ i))
              (fun i => bfvRefreshShare1 t a' (s'_share i) (u i) (e₁ i))) ≠ m)

/-- Tail-probability upper bound for `bfvRefreshDecodeErrorGame`: under the BFV refresh mod-`q`
and mod-`Q` thresholds, the decoding-error probability is at most `δ_e + δ₀ + δ₁`. -/
theorem succProbability_bfvRefreshDecodeErrorGame_le {d t q Q n B_e B₀ B₁ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : 2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (bfvRefreshDecodeErrorGame s s_share s' s'_share a a' errLaw e₀Law e₁Law m).succProbability ≤
      δ_e + δ₀ + δ₁ := by
  unfold bfvRefreshDecodeErrorGame
  refine succProbability_refresh3_le_of_clean _ _ _ _ _ _ _ _ (fun e e₀ e₁ u he he₀ he₁ _ => ?_)
    htail_e htail₀ htail₁
  have hdec := bfvRefresh_decrypt_eq s s_share hs s' s'_share hs' (BFV.encrypt t s a e m) a' m e
    u e₀ e₁ (BFV.phase_encrypt t s a e m) he he₀ he₁ hq hQ
  simp [hdec]

/-- Sub-Gaussian exponential tail corollary for `bfvRefreshDecodeErrorGame`: independent
sub-Gaussian coordinate laws with proxies `σ_e`, `σ₀`, and `σ₁` yield decoding-error probability
at most `2 * d * exp (-(B_e + 1)² / (2 * σ_e²)) + 2 * n * d * exp (-(B₀ + 1)² / (2 * σ₀²)) +
2 * n * d * exp (-(B₁ + 1)² / (2 * σ₁²))`. -/
theorem succProbability_bfvRefreshDecodeErrorGame_le_of_subgaussian {d t q Q n B_e B₀ B₁ : ℕ}
    [NeZero t] {Ω_e Ω₀ Ω₁ : Type*} [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (B_e + n * B₀ + n * (q % t)) + (q % t) * (t - 1)) < q)
    (hQ : 2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q) :
    (bfvRefreshDecodeErrorGame s s_share s' s'_share a a'
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_bfvRefreshDecodeErrorGame_le s s_share hs s' s'_share hs' a a' _ _ _ m hq hQ
    (poly_tail_subgaussian_le μ_e val_e σ_e hsub_e)
    (polyVec_tail_subgaussian_le μ₀ val₀ σ₀ hsub₀)
    (polyVec_tail_subgaussian_le μ₁ val₁ σ₁ hsub₁)

/-- Exact `= 1` BFV collective refresh decoding failure under the all-ones plaintext overflow
`e_shift = (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)`: when `1 < t`, `t ∣ q`,
`0 < d`, and the mod-`q` and mod-`Q` noise bounds hold on the supports of `e₀Law` and `e₁Law`,
`bfvRefreshDecodeErrorGame` decodes to `m + Negacyclic.ofCoeffs fun _ => (1 : ZMod t) ≠ m` with
probability `1`. -/
theorem succProbability_bfvRefreshDecodeErrorGame_shift_eq_one {d t q Q n B₀ B₁ : ℕ}
    [NeZero d] [NeZero t] (ht : 1 < t) (htq : t ∣ q)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t * (n * B₀)) < q)
    (hQ : 2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    (bfvRefreshDecodeErrorGame s s_share s' s'_share a a' (PMF.pure e_shift) e₀Law e₁Law
      m).succProbability = 1 := by
  intro e_shift
  unfold bfvRefreshDecodeErrorGame
  refine succProbability_refresh3_eq_one_of_fail _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u _ => ?_
  rw [PMF.mem_support_pure_iff] at he
  subst he
  let oneT : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun _ => (1 : ZMod t)
  have hplain_one : BFV.plainLift oneT = Negacyclic.ofCoeffs fun _ => (1 : ℤ) := by
    have : Fact (1 < t) := ⟨ht⟩
    ext k
    rw [BFV.coeffs_plainLift, Negacyclic.coeffs_ofCoeffs, ZMod.val_one]
    rfl
  have hphase : BFV.PhaseRel t s (BFV.encrypt t s a e_shift m) (BFV.plainLift (m + oneT)) 0 := by
    have hlift := congrArg (castPoly (q := q) ∘ ((BFV.delta q t : ℤ) • ·))
      (BFV.plainLift_add_eq m oneT)
    simp only [Function.comp_apply, smul_add, map_add, BFV.castPoly_delta_mul_t,
      Nat.mod_eq_zero_of_dvd htq, Nat.cast_zero, zero_smul, map_zero, neg_zero, add_zero] at hlift
    rw [BFV.PhaseRel, BFV.phase_encrypt, add_zero, map_add,
      show e_shift = (BFV.delta q t : ℤ) • BFV.plainLift oneT from by rw [hplain_one], ← hlift]
  have hdec := bfvRefresh_decrypt_eq (B_e := 0) s s_share hs s' s'_share hs'
    (BFV.encrypt t s a e_shift m) a' (m + oneT) 0 u e₀ e₁ hphase
    (fun _ => by simp) (h₀ e₀ he₀) (h₁ e₁ he₁)
    (by simpa only [zero_add, Nat.mod_eq_zero_of_dvd htq, mul_zero, add_zero, zero_mul] using hq) hQ
  have hne : m + oneT ≠ m := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
    simp only [Negacyclic.coeffs_add, Pi.add_apply, oneT, add_eq_left,
      ZMod.one_eq_zero_iff] at h0
    exact ht.ne' h0
  simp [hdec, hne]

/-! ### Section 2: BGV Collective Refresh Decoding-Error Game -/

/-- Failure-event distribution (`Game`) for 1-round collective BGV refresh decoding error (`η = t`):
the distribution of the decoding-error indicator `BGV.decrypt t s' ct_out ≠ m` over input
ciphertext noise `errLaw`, mod-`q` smudging noise `e₀Law`, mod-`Q` noise `e₁Law`, and independent
uniform integer masks in `[-B_u, B_u]^d`. -/
@[expose] noncomputable def bgvRefreshDecodeErrorGame {d t q Q n : ℕ}
    (B_u : ℕ) (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
          let ct := BGV.encrypt t s a e m
          decide (BGV.decrypt t s'
            (refreshCombine ct a'
              (fun i => refreshShare0 t ct (s_share i) (u i) (e₀ i))
              (fun i => refreshShare1 t a' (s'_share i) (u i) (e₁ i))) ≠ m)

/-- Tail-probability upper bound for `bgvRefreshDecodeErrorGame`: whenever the mod-`q` mask-removal
threshold and mod-`Q` BGV decryption threshold hold for `B_v := t / 2 + t * B_e`, the decoding-error
probability is at most `δ_e + δ₀ + δ₁`. -/
theorem succProbability_bgvRefreshDecodeErrorGame_le {d t q Q n B_u B_e B₀ B₁ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * ((t / 2 + t * B_e) + n * B_u + n * t * B₀) < q)
    (hQ : 2 * refreshNoiseBound t n (t / 2 + t * B_e) B₀ B₁ < Q)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (bgvRefreshDecodeErrorGame B_u s s_share s' s'_share a a' errLaw e₀Law e₁Law
      m).succProbability ≤ δ_e + δ₀ + δ₁ := by
  unfold bgvRefreshDecodeErrorGame
  refine succProbability_refresh3_le_of_clean _ _ _ _ _ _ _ _ (fun e e₀ e₁ u he he₀ he₁ hu => ?_)
    htail_e htail₀ htail₁
  let v := centerLiftPoly m + (t : ℤ) • e
  have hv : ∀ k : Fin d, |v.coeffs k| ≤ ((t / 2 + t * B_e : ℕ) : ℤ) := fun k => by
    have hm := abs_centerLiftPoly_le m k
    have hte := BGV.abs_natSmul_coeffs_le (t := t) he k
    simp only [v, Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hm hte)
  have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
    (mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  obtain ⟨e_rf, hph, hmod, _, hbd⟩ := refresh_phase_and_noise_le (η := t) s s_share hs s' s'_share
    hs' (BGV.encrypt t s a e m) a' v u e₀ e₁ (BGV.phase_encrypt t s a e m) hv hu' he₀ he₁ hq
  have hdec := BGV.decrypt_of_phase s' _ (v + (t : ℤ) • e_rf) m hph
    (by rw [hmod, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun k => by
      have hQ' : (2 : ℤ) * (refreshNoiseBound t n (t / 2 + t * B_e) B₀ B₁ : ℤ) < Q := by
        exact_mod_cast hQ
      linarith [hbd k])
  simp [hdec]

/-- Sub-Gaussian exponential tail corollary for `bgvRefreshDecodeErrorGame`: independent
sub-Gaussian coordinate laws with proxies `σ_e`, `σ₀`, and `σ₁` yield decoding-error probability
at most `2 * d * exp (-(B_e + 1)² / (2 * σ_e²)) + 2 * n * d * exp (-(B₀ + 1)² / (2 * σ₀²)) +
2 * n * d * exp (-(B₁ + 1)² / (2 * σ₁²))`. -/
theorem succProbability_bgvRefreshDecodeErrorGame_le_of_subgaussian
    {d t q Q n B_u B_e B₀ B₁ : ℕ} [NeZero t] {Ω_e Ω₀ Ω₁ : Type*}
    [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * ((t / 2 + t * B_e) + n * B_u + n * t * B₀) < q)
    (hQ : 2 * refreshNoiseBound t n (t / 2 + t * B_e) B₀ B₁ < Q) :
    (bgvRefreshDecodeErrorGame B_u s s_share s' s'_share a a'
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_bgvRefreshDecodeErrorGame_le s s_share hs s' s'_share hs' a a' _ _ _ m hq hQ
    (poly_tail_subgaussian_le μ_e val_e σ_e hsub_e)
    (polyVec_tail_subgaussian_le μ₀ val₀ σ₀ hsub₀)
    (polyVec_tail_subgaussian_le μ₁ val₁ σ₁ hsub₁)

/-- Exact `= 1` BGV collective refresh decoding failure under mod-`q` wrap-around shift
`e_shift = Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)`: when `¬ t ∣ q`, `0 < d`, and the
mod-`q` and mod-`Q` noise bounds hold for residual phase bound `t / 2 + q % t` on the supports of
`e₀Law` and `e₁Law`, the centered lift subtracts `q`, shifting the decrypted plaintext by
`-(q : ZMod t) ≠ 0` with probability `1`. -/
theorem succProbability_bgvRefreshDecodeErrorGame_shift_eq_one {d t q Q n B_u B₀ B₁ : ℕ}
    [NeZero d] [NeZero t] (hdvd : ¬ t ∣ q)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (m : Negacyclic (ZMod t) d)
    (hq : 2 * ((t / 2 + q % t) + n * B_u + n * t * B₀) < q)
    (hQ : 2 * refreshNoiseBound t n (t / 2 + q % t) B₀ B₁ < Q) :
    let e_shift : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => ((q / t : ℕ) : ℤ)
    (bgvRefreshDecodeErrorGame B_u s s_share s' s'_share a a' (PMF.pure e_shift) e₀Law e₁Law
      m).succProbability = 1 := by
  intro e_shift
  unfold bgvRefreshDecodeErrorGame
  refine succProbability_refresh3_eq_one_of_fail _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u hu => ?_
  rw [PMF.mem_support_pure_iff] at he
  subst he
  let oneZ : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (1 : ℤ)
  let v_eff : Negacyclic ℤ d := centerLiftPoly m + (t : ℤ) • e_shift - (q : ℤ) • oneZ
  have hphase : (BGV.encrypt t s a e_shift m).phase s = castPoly v_eff := by
    rw [BGV.phase_encrypt]
    simp only [v_eff, map_sub, castPoly_smul_self, sub_zero]
  have hv : ∀ k : Fin d, |v_eff.coeffs k| ≤ ((t / 2 + q % t : ℕ) : ℤ) := fun k => by
    have hrem : (t : ℤ) * ((q / t : ℕ) : ℤ) - (q : ℤ) = -((q % t : ℕ) : ℤ) := by
      have hdm : t * (q / t) + q % t = q := Nat.div_add_mod q t
      have hdmZ : (t : ℤ) * ((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
        exact_mod_cast hdm
      linarith
    have hcoeff : v_eff.coeffs k = (centerLiftPoly m).coeffs k - ((q % t : ℕ) : ℤ) := by
      simp only [v_eff, e_shift, oneZ, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
        Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
    rw [hcoeff, Nat.cast_add]
    have hsub := abs_sub ((centerLiftPoly m).coeffs k) ((q % t : ℕ) : ℤ)
    rw [Nat.abs_cast] at hsub
    exact hsub.trans (add_le_add (abs_centerLiftPoly_le m k) le_rfl)
  have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
    (mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  obtain ⟨e_rf, hph, hmod, _, hbd⟩ := refresh_phase_and_noise_le (η := t) s s_share hs s' s'_share
    hs' (BGV.encrypt t s a e_shift m) a' v_eff u e₀ e₁ hphase hv hu' (h₀ e₀ he₀) (h₁ e₁ he₁) hq
  have hdec := BGV.decrypt_of_phase s' _ (v_eff + (t : ℤ) • e_rf) (castPoly (q := t) v_eff) hph
    hmod (fun k => by
      have hQ' : (2 : ℤ) * (refreshNoiseBound t n (t / 2 + q % t) B₀ B₁ : ℤ) < Q := by
        exact_mod_cast hQ
      linarith [hbd k])
  have hne : castPoly (q := t) v_eff ≠ m := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
    simp only [v_eff, oneZ, map_sub, map_add, castPoly_centerLiftPoly, castPoly_smul_self,
      add_zero, Negacyclic.coeffs_sub, Pi.sub_apply, sub_eq_self, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_one,
      Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact hdvd h0
  simp [hdec, hne]

/-! ### Section 3: CKKS Collective Refresh Slot-Error Game -/

open Classical in
/-- Failure-event distribution (`Game`) for 1-round collective CKKS refresh slot error (`η = 1`):
the distribution of the indicator `ε_target < ‖CKKS.embedInt hd (centerLiftPoly (ct_out.phase s'))
j - w‖` over input noise `errLaw` added to `v₀`, mod-`q` smudging `e₀Law`, mod-`Q` noise `e₁Law`,
and independent uniform integer masks in `[-B_u, B_u]^d`. -/
@[expose] noncomputable def ckksRefreshErrorGame {d q Q n : ℕ} (hd : d ≠ 0) (B_u : ℕ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (j : Fin (d / 2)) (w : ℂ) (ε_target : ℝ) : Game :=
  errLaw.bind fun e =>
    e₀Law.bind fun e₀ =>
      e₁Law.bind fun e₁ =>
        (piFintype fun _ : Fin n => polyUniformPMF d B_u).map fun u =>
          let ct : Ciphertext d q := ⟨a, a * s + castPoly (v₀ + e)⟩
          let ct_out := refreshCombine ct a'
            (fun i => refreshShare0 1 ct (s_share i) (u i) (e₀ i))
            (fun i => refreshShare1 1 a' (s'_share i) (u i) (e₁ i))
          decide (ε_target < ‖CKKS.embedInt hd (centerLiftPoly (ct_out.phase s')) j - w‖)

private theorem exists_centerLift_ckksRefresh {d q Q n B_u B_v₀ B_e B₀ B₁ : ℕ} (hd : d ≠ 0)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ e : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (j : Fin (d / 2))
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hu : u ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_u).support)
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hq : 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q) :
    let ct : Ciphertext d q := ⟨a, a * s + castPoly (v₀ + e)⟩
    ∃ e_rf : Negacyclic ℤ d,
      centerLiftPoly ((refreshCombine ct a'
        (fun i => refreshShare0 1 ct (s_share i) (u i) (e₀ i))
        (fun i => refreshShare1 1 a' (s'_share i) (u i) (e₁ i))).phase s') = v₀ + e + e_rf ∧
      ‖CKKS.embedInt hd e_rf j‖ ≤ (d : ℝ) * (n * (B₁ + B₀) : ℕ) := by
  intro ct
  have hv : ∀ k : Fin d, |(v₀ + e).coeffs k| ≤ ((B_v₀ + B_e : ℕ) : ℤ) := fun k => by
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hv₀ k) (he k))
  have hu' : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ) := fun i =>
    (mem_support_polyUniformPMF d B_u _).mp ((mem_support_piFintype_iff _ _).mp hu i)
  have hph0 : ct.phase s = castPoly (v₀ + e) := add_sub_cancel_left (a * s) _
  obtain ⟨e_rf, hph, _, herf, hbd⟩ := refresh_phase_and_noise_le (η := 1) s s_share hs s' s'_share
    hs' ct a' (v₀ + e) u e₀ e₁ hph0 hv hu' he₀ he₁ (by simpa only [mul_one] using hq)
  refine ⟨e_rf, ?_, CKKS.norm_embedInt_le hd e_rf (fun k => by exact_mod_cast herf k) j⟩
  rw [hph, Nat.cast_one, one_smul]
  refine centerLiftPoly_castPoly_eq fun k => ?_
  have hQ' : (2 : ℤ) * (refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ : ℤ) < Q := by exact_mod_cast hQ
  have hbd' := hbd k
  simp only [Nat.cast_one, one_smul] at hbd'
  linarith

/-- Tail-probability upper bound for `ckksRefreshErrorGame`: whenever `‖embedInt hd v₀ j - w‖ ≤
B_err`, the mod-`q` and mod-`Q` no-wrap guards hold for `B_v₀ + B_e`, and
`B_err + d * B_e + d * (n * (B₁ + B₀)) ≤ ε_target`, the probability that the refreshed slot error
exceeds `ε_target` is at most `δ_e + δ₀ + δ₁`. -/
theorem succProbability_ckksRefreshErrorGame_le {d q Q n B_u B_v₀ B_e B₀ B₁ : ℕ} (hd : d ≠ 0)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d) (errLaw : PMF (Negacyclic ℤ d))
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - w‖ ≤ B_err)
    (hq : 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q)
    (hε : B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * (n * (B₁ + B₀) : ℕ) ≤ ε_target)
    {δ_e δ₀ δ₁ : ℝ≥0}
    (htail_e : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (htail₀ : e₀Law.toOuterMeasure
      {e₀ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ)} ≤ δ₀)
    (htail₁ : e₁Law.toOuterMeasure
      {e₁ | ¬ ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)} ≤ δ₁) :
    (ckksRefreshErrorGame hd B_u s s_share s' s'_share a a' v₀ errLaw e₀Law e₁Law j w
      ε_target).succProbability ≤ δ_e + δ₀ + δ₁ := by
  unfold ckksRefreshErrorGame
  refine succProbability_refresh3_le_of_clean _ _ _ _ _ _ _ _ (fun e e₀ e₁ u he he₀ he₁ hu => ?_)
    htail_e htail₀ htail₁
  obtain ⟨e_rf, hcl, hnrf⟩ := exists_centerLift_ckksRefresh hd s s_share hs s' s'_share hs' a a'
    v₀ e u e₀ e₁ j hv₀ he hu he₀ he₁ hq hQ
  have hne : ‖CKKS.embedInt hd e j‖ ≤ (d : ℝ) * (B_e : ℝ) :=
    CKKS.norm_embedInt_le hd e (fun k => by exact_mod_cast he k) j
  have hslot : ‖CKKS.embedInt hd (v₀ + e + e_rf) j - w‖ ≤ ε_target := by
    rw [show CKKS.embedInt hd (v₀ + e + e_rf) j - w =
        (CKKS.embedInt hd v₀ j - w) + CKKS.embedInt hd e j + CKKS.embedInt hd e_rf j by
      simp only [map_add, Pi.add_apply]
      ring]
    linarith [norm_add_le ((CKKS.embedInt hd v₀ j - w) + CKKS.embedInt hd e j)
      (CKKS.embedInt hd e_rf j), norm_add_le (CKKS.embedInt hd v₀ j - w) (CKKS.embedInt hd e j)]
  dsimp only
  rw [show centerLiftPoly _ = v₀ + e + e_rf from hcl]
  exact decide_eq_false (not_lt.mpr hslot)

/-- Sub-Gaussian exponential tail corollary for `ckksRefreshErrorGame`: independent sub-Gaussian
coordinate laws with proxies `σ_e`, `σ₀`, and `σ₁` yield slot-error exceedance probability at most
`2 * d * exp (-(B_e + 1)² / (2 * σ_e²)) + 2 * n * d * exp (-(B₀ + 1)² / (2 * σ₀²)) +
2 * n * d * exp (-(B₁ + 1)² / (2 * σ₁²))`. -/
theorem succProbability_ckksRefreshErrorGame_le_of_subgaussian
    {d q Q n B_u B_v₀ B_e B₀ B₁ : ℕ} (hd : d ≠ 0) {Ω_e Ω₀ Ω₁ : Type*}
    [Finite Ω_e] [Finite Ω₀] [Finite Ω₁]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d)
    (μ_e : Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : ∀ k, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e k).toMeasure)
    (μ₀ : Fin n × Fin d → PMF Ω₀) (val₀ : Ω₀ → ℤ) (σ₀ : ℝ≥0)
    (hsub₀ : ∀ idx, HasSubgaussianMGF (fun x => (val₀ x : ℝ)) (σ₀ ^ 2) (μ₀ idx).toMeasure)
    (μ₁ : Fin n × Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ idx, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ idx).toMeasure)
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - w‖ ≤ B_err)
    (hq : 2 * ((B_v₀ + B_e) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + B_e) B₀ B₁ < Q)
    (hε : B_err + (d : ℝ) * (B_e : ℝ) + (d : ℝ) * (n * (B₁ + B₀) : ℕ) ≤ ε_target) :
    (ckksRefreshErrorGame hd B_u s s_share s' s'_share a a' v₀
      ((PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun k => val_e (ω k))
      ((PMF.pi μ₀).map fun ω i => Negacyclic.ofCoeffs fun k => val₀ (ω (i, k)))
      ((PMF.pi μ₁).map fun ω i => Negacyclic.ofCoeffs fun k => val₁ (ω (i, k)))
      j w ε_target).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₀ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₀ : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) :=
  succProbability_ckksRefreshErrorGame_le hd s s_share hs s' s'_share hs' a a' v₀ _ _ _ j w B_err
    ε_target hv₀ herr hq hQ hε
    (poly_tail_subgaussian_le μ_e val_e σ_e hsub_e)
    (polyVec_tail_subgaussian_le μ₀ val₀ σ₀ hsub₀)
    (polyVec_tail_subgaussian_le μ₁ val₁ σ₁ hsub₁)

/-- Exact `= 1` CKKS collective refresh slot-error exceedance under the constant shift
`e_shift = (K : ℤ) • (1 : Negacyclic ℤ d)`: when `ε_target + B_err + d * (n * (B₁ + B₀)) < K`
and the mod-`q` and mod-`Q` no-wrap guards hold for `B_v₀ + K` on the supports of `e₀Law` and
`e₁Law`, `ckksRefreshErrorGame` exceeds `ε_target` at slot `j` with probability `1`. -/
theorem succProbability_ckksRefreshErrorGame_shift_eq_one {d q Q n B_u B_v₀ K B₀ B₁ : ℕ}
    (hd : d ≠ 0)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (a : Negacyclic (ZMod q) d) (a' : Negacyclic (ZMod Q) d)
    (v₀ : Negacyclic ℤ d)
    (e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (h₀ : ∀ e₀ ∈ e₀Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (B₀ : ℤ))
    (h₁ : ∀ e₁ ∈ e₁Law.support, ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (j : Fin (d / 2)) (w : ℂ) (B_err ε_target : ℝ)
    (hv₀ : ∀ k : Fin d, |v₀.coeffs k| ≤ (B_v₀ : ℤ))
    (herr : ‖CKKS.embedInt hd v₀ j - w‖ ≤ B_err)
    (hq : 2 * ((B_v₀ + K) + n * B_u + n * B₀) < q)
    (hQ : 2 * refreshNoiseBound 1 n (B_v₀ + K) B₀ B₁ < Q)
    (hK : ε_target + B_err + (d : ℝ) * (n * (B₁ + B₀) : ℕ) < (K : ℝ)) :
    let e_shift : Negacyclic ℤ d := (K : ℤ) • (1 : Negacyclic ℤ d)
    (ckksRefreshErrorGame hd B_u s s_share s' s'_share a a' v₀ (PMF.pure e_shift) e₀Law e₁Law j w
      ε_target).succProbability = 1 := by
  intro e_shift
  unfold ckksRefreshErrorGame
  refine succProbability_refresh3_eq_one_of_fail _ _ _ _ _ fun e he e₀ he₀ e₁ he₁ u hu => ?_
  rw [PMF.mem_support_pure_iff] at he
  subst he
  have hshift_bd : ∀ k : Fin d, |e_shift.coeffs k| ≤ (K : ℤ) := fun k => by
    simp only [e_shift, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one]
    split_ifs <;> simp
  obtain ⟨e_rf, hcl, hnrf⟩ := exists_centerLift_ckksRefresh hd s s_share hs s' s'_share hs' a a'
    v₀ e_shift u e₀ e₁ j hv₀ hshift_bd hu (h₀ e₀ he₀) (h₁ e₁ he₁) hq hQ
  have hembed_shift : CKKS.embedInt hd e_shift j = (K : ℂ) := by
    simp only [e_shift, zsmul_eq_mul, mul_one, Int.cast_natCast, map_natCast, Pi.natCast_apply]
  have hgt : ε_target < ‖CKKS.embedInt hd (v₀ + e_shift + e_rf) j - w‖ := by
    have hdecomp : (K : ℂ) = (CKKS.embedInt hd (v₀ + e_shift + e_rf) j - w) -
        ((CKKS.embedInt hd v₀ j - w) + CKKS.embedInt hd e_rf j) := by
      simp only [map_add, Pi.add_apply, hembed_shift]
      ring
    have hnormK : (K : ℝ) ≤ ‖CKKS.embedInt hd (v₀ + e_shift + e_rf) j - w‖ +
        ‖(CKKS.embedInt hd v₀ j - w) + CKKS.embedInt hd e_rf j‖ := by
      simpa only [Complex.norm_natCast] using
        (congrArg norm hdecomp).le.trans (norm_sub_le _ _)
    linarith [norm_add_le (CKKS.embedInt hd v₀ j - w) (CKKS.embedInt hd e_rf j)]
  dsimp only
  rw [show centerLiftPoly _ = v₀ + e_shift + e_rf from hcl]
  exact decide_eq_true hgt

/-! ### Section 4: `Q`-Query Proper-Coalition Collective-Refresh Mod-`q` Simulation -/

/-- Multi-query mod-`q` share adversary view for a corrupt coalition `C` across `Q` collective
refresh executions sharing one additive secret sharing of `s`: corrupt secret shares
`(s_i)_{i ∈ C}` once, paired with per-query corrupt coins `(u_{r,i}, e₀_{r,i})_{i ∈ C}` and all
`n` mod-`q` shares for each query `r : Fin Q` (excluding accompanying mod-`Q` shares). -/
abbrev MultiRefreshModQView (d q n Q : ℕ) (Mask : Type) (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) ×
    (Fin Q → (((i : C) → Mask × Negacyclic ℤ d) × (Fin n → Negacyclic (ZMod q) d)))

/-- Parameterized real `Q`-query mod-`q` share distribution for 1-round collective refresh under a
single uniform additive secret sharing of `s` reused across all `Q` queries `cts`, with
independent per-query masks from `maskLaw` and smudging errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def multiRefreshModQRealViewWith {d q n Q : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) : PMF (MultiRefreshModQView d q n Q Mask C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (PMF.piFin fun r : Fin Q =>
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
        (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
          (fun i : C => (u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
           fun i : Fin n => refreshShare0 η (cts r) (shares i)
             (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩))).map
      (fun i : C => shares i.val, ·)

/-- Parameterized simulated `Q`-query mod-`q` share distribution for 1-round collective refresh
pivoting on `canonicalHonest C hC`: the non-pivot shares `s_rem` are shared across all `Q` queries
with independent per-query masks and smudging noise, depending only on `cts`, `C`, `η`, `maskLaw`,
`liftMask`, and `B₀`. -/
@[expose] noncomputable def multiRefreshModQSimViewWith {d q n Q : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (MultiRefreshModQView d q n Q Mask C) :=
  let hstar := canonicalHonest C hC
  let hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  (PMF.uniformOfFintype (↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)).bind fun s_rem =>
    (PMF.piFin fun r : Fin Q =>
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
        (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
          (fun i : C => (u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩),
           fun i : Fin n =>
             if hi : i = hstar then
               (cts r).body -
                 (∑ j : ↥(Finset.univ.erase hstar), (cts r).mask * s_rem j) +
                 castPoly ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩) -
                 castPoly (liftMask (u ⟨i, Finset.mem_univ _⟩))
             else
               refreshShare0 η (cts r)
                 (s_rem ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
                 (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩))).map
      (fun i : C =>
        s_rem ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩,
        ·)

/-- Real `Q`-query mod-`q` share distribution for `η`-scaled 1-round collective refresh with
uniform integer masks in `[-B_u, B_u]^d` and smudging errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def multiRefreshModQRealView {d q n Q : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) : PMF (MultiRefreshModQView d q n Q (Negacyclic ℤ d) C) :=
  multiRefreshModQRealViewWith η (polyUniformPMF d B_u) id B₀ s cts C

/-- Simulated `Q`-query mod-`q` share distribution for `η`-scaled 1-round collective refresh
pivoting on `canonicalHonest C hC`: depends only on `cts`, `C`, `η`, `B_u`, and `B₀`. -/
@[expose] noncomputable def multiRefreshModQSimView {d q n Q : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    PMF (MultiRefreshModQView d q n Q (Negacyclic ℤ d) C) :=
  multiRefreshModQSimViewWith η (polyUniformPMF d B_u) id B₀ cts C hC

/-- Real `Q`-query mod-`q` share distribution for BFV 1-round collective refresh with uniform
plaintext masks in `Negacyclic (ZMod t) d` and smudging errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def multiBFVRefreshModQRealView {d q n Q : ℕ} [NeZero q]
    (t : ℕ) [NeZero t] (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) : PMF (MultiRefreshModQView d q n Q (Negacyclic (ZMod t) d) C) :=
  multiRefreshModQRealViewWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ s cts C

/-- Simulated `Q`-query mod-`q` share distribution for BFV 1-round collective refresh pivoting on
`canonicalHonest C hC`: depends only on `cts`, `C`, `t`, and `B₀`. -/
@[expose] noncomputable def multiBFVRefreshModQSimView {d q n Q : ℕ} [NeZero q]
    (t : ℕ) [NeZero t] (B₀ : ℕ) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    PMF (MultiRefreshModQView d q n Q (Negacyclic (ZMod t) d) C) :=
  multiRefreshModQSimViewWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ cts C hC

private theorem multiRefreshModQViewWith_closeTo_of_inner {d q n Q : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) (δ : Fin Q → ℝ≥0)
    (hinner : ∀ (s_rem : ↥(Finset.univ.erase (canonicalHonest C hC)) → Negacyclic (ZMod q) d)
      (r : Fin Q),
      CloseTo
        (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
          refreshShare0 η (cts r) (ProbComp.completeSharesErase (canonicalHonest C hC) s s_rem
            (canonicalHonest C hC)) (liftMask u_h) e_h)
        (maskLaw.bind fun u_h => (polyUniformPMF d B₀).map fun e_h =>
          (cts r).body -
            (∑ j : ↥(Finset.univ.erase (canonicalHonest C hC)), (cts r).mask * s_rem j) +
            castPoly ((η : ℤ) • e_h) - castPoly (liftMask u_h))
        (δ r)) :
    CloseTo (multiRefreshModQRealViewWith η maskLaw liftMask B₀ s cts C)
      (multiRefreshModQSimViewWith η maskLaw liftMask B₀ cts C hC)
      ((∑ r : Fin Q, δ r : ℝ≥0)) := by
  have : NeZero n := ⟨fun hn => hC (Finset.eq_univ_of_forall fun i => Fin.elim0 (hn ▸ i))⟩
  let hstar := canonicalHonest C hC
  have hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  rw [multiRefreshModQRealViewWith, multiRefreshModQSimViewWith,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s, _root_.PMF.bind_map]
  have hsum : ((∑ r : Fin Q, δ r : ℝ≥0) : ENNReal) = ∑ r : Fin Q, (δ r : ENNReal) := by
    push_cast
    rfl
  rw [hsum]
  refine CloseTo.bind_right _ fun s_rem _ => ?_
  dsimp only [Function.comp_apply]
  have hcor : (fun i : C => ProbComp.completeSharesErase hstar s s_rem i.val) =
      fun i : C =>
        s_rem ⟨i.val, Finset.mem_erase.mpr
          ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩ :=
    funext fun ⟨i, hiC⟩ => by
      simp [ProbComp.completeSharesErase, show i ≠ hstar from fun h => hnotC (h ▸ hiC)]
  rw [hcor]
  exact (CloseTo.piFin_sum fun r =>
    refreshModQRow_closeTo_of_inner η maskLaw liftMask B₀ s (cts r) C hC s_rem (hinner s_rem r)).map
      _

/-- `Q`-query statistical simulation of the mod-`q` share component (excluding accompanying mod-`Q`
shares) for `η`-scaled 1-round collective refresh: sharing one additive secret sharing across `Q`
ciphertexts `cts` with phase bounds `B_v r` incurs `CloseTo` distance at most
`∑ r : Fin Q, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_u + 1)` against any proper coalition
`C ≠ Finset.univ`. -/
theorem multiRefreshModQView_closeTo_of_ne_univ {d q n Q : ℕ} [NeZero q]
    (η B_u B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (vs : Fin Q → Negacyclic ℤ d) (B_v : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = castPoly (vs r))
    (hv : ∀ r : Fin Q, ∀ k : Fin d, |(vs r).coeffs k| ≤ (B_v r : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiRefreshModQRealView η B_u B₀ s cts C)
      (multiRefreshModQSimView η B_u B₀ cts C hC)
      ((∑ r : Fin Q, ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  rw [multiRefreshModQRealView, multiRefreshModQSimView]
  exact multiRefreshModQViewWith_closeTo_of_inner η (polyUniformPMF d B_u) id B₀ s cts C hC
    (fun r => ((d * B_v r : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0)) fun s_rem r =>
      refreshModQPivot_closeTo_of_phase η B_u B₀ (canonicalHonest C hC) s s_rem (cts r) (vs r)
        (hphase r) (hv r)

/-- `Q`-query statistical simulation of the mod-`q` share component (excluding accompanying mod-`Q`
shares) for BFV 1-round collective refresh: sharing one additive secret sharing across `Q` BFV
ciphertexts `cts` with noise bounds `B_e r` incurs `CloseTo` distance at most
`∑ r : Fin Q, ((d * (B_e r + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1)` against any proper coalition
`C ≠ Finset.univ`. -/
theorem multiBFVRefreshModQView_closeTo_of_ne_univ {d q n Q t : ℕ} [NeZero q] [NeZero t]
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (ms : Fin Q → Negacyclic (ZMod t) d) (es : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, BFV.PhaseRel t s (cts r) (BFV.plainLift (ms r)) (es r))
    (he : ∀ r : Fin Q, ∀ k : Fin d, |(es r).coeffs k| ≤ (B_e r : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiBFVRefreshModQRealView t B₀ s cts C)
      (multiBFVRefreshModQSimView t B₀ cts C hC)
      ((∑ r : Fin Q, ((d * (B_e r + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1 : ℝ≥0) : ℝ≥0)) := by
  rw [multiBFVRefreshModQRealView, multiBFVRefreshModQSimView]
  exact multiRefreshModQViewWith_closeTo_of_inner 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) B₀ s cts C hC
    (fun r => ((d * (B_e r + q % t) : ℕ) : ℝ≥0) / (2 * B₀ + 1 : ℝ≥0)) fun s_rem r =>
      bfvRefreshModQPivot_closeTo_of_phase B₀ (canonicalHonest C hC) s s_rem (cts r) (ms r) (es r)
        (hphase r) (he r)

/-! ### Section 5: Concrete Witnesses -/

private def coinVal (b : Bool) : ℤ := if b then 1 else -1

private theorem subgaussian_coinBound_lt_one {d : ℕ} (hd : d ≤ 4) :
    Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((2 * d : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((2 * d : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hexp8 : (256 : ℝ) ≤ Real.exp 8 := calc
    (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
    _ = Real.exp 8 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have hneg : Real.exp (-8) ≤ 1 / 256 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hexp8)
  have harg : -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -8 := by norm_num
  have hdR : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  have hpos : 0 ≤ Real.exp (-8) := (Real.exp_pos _).le
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, harg]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

-- Witness 1: Closed `< 1` sub-Gaussian BFV collective refresh decoding-error witness at
-- `d = 2, n = 2, t = 3, q = 97` (`3 ∤ 97`), `Q = 65535`, `B_e = B₀ = B₁ = 3`, with nonzero shares,
-- masks, plaintext, and fair `±1` sub-Gaussian noise.
private example :
    let s_share : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![4, -1], Negacyclic.ofCoeffs ![2, 5]]
    let a : Negacyclic (ZMod 97) 2 := Negacyclic.ofCoeffs ![7, 11]
    let a' : Negacyclic (ZMod 65535) 2 := Negacyclic.ofCoeffs ![13, 17]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (bfvRefreshDecodeErrorGame (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a'
      ((PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun k => coinVal (ω k))
      ((PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      ((PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      m).succProbability < 1 := by
  intro s_share s'_share a a' m
  exact (succProbability_bfvRefreshDecodeErrorGame_le_of_subgaussian
    (B_e := 3) (B₀ := 3) (B₁ := 3) (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl
    a a' (fun _ => PMF.uniformOfFintype Bool) coinVal 1
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    m (by decide) (by decide)).trans_lt (subgaussian_coinBound_lt_one (by decide))

-- Witness 2: Closed `< 1` sub-Gaussian BGV collective refresh decoding-error witness at
-- `d = 2, n = 2, t = 3, B_u = 4, q = 257, Q = 65537, B_e = B₀ = B₁ = 3`.
private example :
    let s_share : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![5, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let a : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![7, 11]
    let a' : Negacyclic (ZMod 65537) 2 := Negacyclic.ofCoeffs ![13, 17]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (bgvRefreshDecodeErrorGame 4 (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a'
      ((PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun k => coinVal (ω k))
      ((PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      ((PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      m).succProbability < 1 := by
  intro s_share s'_share a a' m
  exact (succProbability_bgvRefreshDecodeErrorGame_le_of_subgaussian
    (B_e := 3) (B₀ := 3) (B₁ := 3) (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl
    a a' (fun _ => PMF.uniformOfFintype Bool) coinVal 1
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    m (by decide) (by decide)).trans_lt (subgaussian_coinBound_lt_one (by decide))

-- Witness 3: Closed `< 1` sub-Gaussian CKKS collective refresh slot-error witness at
-- `d = 4` (`2` complex slots, nontrivial slot `j = 1`), `n = 2, B_u = 4, q = 257, Q = 65537,
-- B_e = B₀ = B₁ = 3, ε_target = 60`.
private example :
    let hd : (4 : ℕ) ≠ 0 := by decide
    let s_share : Fin 2 → Negacyclic (ZMod 257) 4 :=
      ![Negacyclic.ofCoeffs ![1, 2, -1, 3], Negacyclic.ofCoeffs ![3, -1, 2, 1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65537) 4 :=
      ![Negacyclic.ofCoeffs ![5, -2, 1, 4], Negacyclic.ofCoeffs ![-1, 4, 3, -2]]
    let a : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![7, 11, 5, 13]
    let a' : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![13, 17, 19, 23]
    let v₀ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, -2]
    (ckksRefreshErrorGame hd 4 (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a' v₀
      ((PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun k => coinVal (ω k))
      ((PMF.pi fun _ : Fin 2 × Fin 4 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      ((PMF.pi fun _ : Fin 2 × Fin 4 => PMF.uniformOfFintype Bool).map fun ω i =>
        Negacyclic.ofCoeffs fun k => coinVal (ω (i, k)))
      1 (CKKS.embedInt hd v₀ 1) 60).succProbability < 1 := by
  intro hd s_share s'_share a a' v₀
  exact (succProbability_ckksRefreshErrorGame_le_of_subgaussian (B_v₀ := 2) (B_e := 3) (B₀ := 3)
    (B₁ := 3) hd (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl a a' v₀
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) coinVal 1 (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    1 (CKKS.embedInt hd v₀ 1) 0 60 (fun k => by fin_cases k <;> decide) (by simp)
    (by decide) (by decide) (by norm_num)).trans_lt (subgaussian_coinBound_lt_one (by decide))

-- Witness 4: Exact `= 1` overflow failure witness for `bfvRefreshDecodeErrorGame` at
-- `d = 2, n = 2, t = 3, q = 99, Q = 65535` with non-degenerate uniform smudging/refresh noise.
private example :
    let s_share : Fin 2 → Negacyclic (ZMod 99) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65535) 2 :=
      ![Negacyclic.ofCoeffs ![4, -1], Negacyclic.ofCoeffs ![2, 5]]
    let a : Negacyclic (ZMod 99) 2 := Negacyclic.ofCoeffs ![7, 11]
    let a' : Negacyclic (ZMod 65535) 2 := Negacyclic.ofCoeffs ![13, 17]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := (BFV.delta 99 3 : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    let noiseLaw := piFintype fun _ : Fin 2 => polyUniformPMF 2 1
    (bfvRefreshDecodeErrorGame (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a'
      (PMF.pure e_shift) noiseLaw noiseLaw m).succProbability = 1 := by
  intro s_share s'_share a a' m e_shift noiseLaw
  have hsup : ∀ e ∈ noiseLaw.support, ∀ i : Fin 2, ∀ k : Fin 2, |(e i).coeffs k| ≤ (1 : ℤ) :=
    fun e he i => (mem_support_polyUniformPMF 2 1 _).mp ((mem_support_piFintype_iff _ _).mp he i)
  exact succProbability_bfvRefreshDecodeErrorGame_shift_eq_one (by decide) (by decide)
    (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl a a' noiseLaw noiseLaw hsup hsup
    m (by decide) (by decide)

-- Witness 5: Exact `= 1` mod-`q` wrap-around failure witness for `bgvRefreshDecodeErrorGame` at
-- `d = 2, n = 2, t = 3, B_u = 4, q = 257` (`3 ∤ 257`), `Q = 65537`.
private example :
    let s_share : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, -1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65537) 2 :=
      ![Negacyclic.ofCoeffs ![5, -2], Negacyclic.ofCoeffs ![-1, 4]]
    let a : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![7, 11]
    let a' : Negacyclic (ZMod 65537) 2 := Negacyclic.ofCoeffs ![13, 17]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun _ => ((257 / 3 : ℕ) : ℤ)
    let noiseLaw := piFintype fun _ : Fin 2 => polyUniformPMF 2 1
    (bgvRefreshDecodeErrorGame 4 (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a'
      (PMF.pure e_shift) noiseLaw noiseLaw m).succProbability = 1 := by
  intro s_share s'_share a a' m e_shift noiseLaw
  have hsup : ∀ e ∈ noiseLaw.support, ∀ i : Fin 2, ∀ k : Fin 2, |(e i).coeffs k| ≤ (1 : ℤ) :=
    fun e he i => (mem_support_polyUniformPMF 2 1 _).mp ((mem_support_piFintype_iff _ _).mp he i)
  exact succProbability_bgvRefreshDecodeErrorGame_shift_eq_one (by decide)
    (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl a a' noiseLaw noiseLaw hsup hsup
    m (by decide) (by decide)

-- Witness 6: Exact `= 1` slot-shift failure witness for `ckksRefreshErrorGame` at
-- `d = 4` (`2` complex slots, nontrivial slot `j = 1`), `n = 2, B_u = 4, q = 257, Q = 65537,
-- ε_target = 10, K = 30`.
private example :
    let hd : (4 : ℕ) ≠ 0 := by decide
    let s_share : Fin 2 → Negacyclic (ZMod 257) 4 :=
      ![Negacyclic.ofCoeffs ![1, 2, -1, 3], Negacyclic.ofCoeffs ![3, -1, 2, 1]]
    let s'_share : Fin 2 → Negacyclic (ZMod 65537) 4 :=
      ![Negacyclic.ofCoeffs ![5, -2, 1, 4], Negacyclic.ofCoeffs ![-1, 4, 3, -2]]
    let a : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![7, 11, 5, 13]
    let a' : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![13, 17, 19, 23]
    let v₀ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, -2]
    let e_shift : Negacyclic ℤ 4 := (30 : ℤ) • (1 : Negacyclic ℤ 4)
    let noiseLaw := piFintype fun _ : Fin 2 => polyUniformPMF 4 1
    (ckksRefreshErrorGame hd 4 (∑ i, s_share i) s_share (∑ i, s'_share i) s'_share a a' v₀
      (PMF.pure e_shift) noiseLaw noiseLaw 1 (CKKS.embedInt hd v₀ 1) 10).succProbability = 1 := by
  intro hd s_share s'_share a a' v₀ e_shift noiseLaw
  have hsup : ∀ e ∈ noiseLaw.support, ∀ i : Fin 2, ∀ k : Fin 4, |(e i).coeffs k| ≤ (1 : ℤ) :=
    fun e he i => (mem_support_polyUniformPMF 4 1 _).mp ((mem_support_piFintype_iff _ _).mp he i)
  exact succProbability_ckksRefreshErrorGame_shift_eq_one (B_v₀ := 2) (K := 30) hd
    (∑ i, s_share i) s_share rfl (∑ i, s'_share i) s'_share rfl a a' v₀ noiseLaw noiseLaw hsup
    hsup 1 (CKKS.embedInt hd v₀ 1) 0 10 (fun k => by fin_cases k <;> decide) (by simp)
    (by decide) (by decide) (by norm_num)

-- Witness 7: Closed `Q = 2` distinct-ciphertext multi-query mod-`q` simulation witness at
-- `d = 2, n = 2, C = {0}, q = 97, t = 3` (`3 ∤ 97`), nonzero secret `s`, distinct nonzero masks
-- and errors, proving nontrivial `< 1` `CloseTo` bounds for both `multiRefreshModQView` and
-- `multiBFVRefreshModQView`.
private example :
    let C : Finset (Fin 2) := {0}
    let hC : C ≠ Finset.univ := by decide
    let s : Negacyclic (ZMod 97) 2 := Negacyclic.ofCoeffs ![1, 2]
    let a : Fin 2 → Negacyclic (ZMod 97) 2 :=
      ![Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![7, -2]]
    let es : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![-2, 1]]
    let ms : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 0]]
    let cts : Fin 2 → Ciphertext 2 97 := fun r => ⟨a r, a r * s + castPoly (es r)⟩
    let cts_bfv : Fin 2 → Ciphertext 2 97 := fun r => BFV.encrypt 3 s (a r) (es r) (ms r)
    let B : Fin 2 → ℕ := ![1, 2]
    let ε_gen : ℝ≥0 := ∑ r : Fin 2, ((2 * B r : ℕ) : ℝ≥0) / (2 * 5 + 1 : ℝ≥0)
    let ε_bfv : ℝ≥0 := ∑ r : Fin 2, ((2 * (B r + 97 % 3) : ℕ) : ℝ≥0) / (2 * 5 + 1 : ℝ≥0)
    cts 0 ≠ cts 1 ∧ cts_bfv 0 ≠ cts_bfv 1 ∧
      (ε_gen : ENNReal) < 1 ∧ (ε_bfv : ENNReal) < 1 ∧
      CloseTo (multiRefreshModQRealView 1 5 1 s cts C)
        (multiRefreshModQSimView 1 5 1 cts C hC) ε_gen ∧
      CloseTo (multiBFVRefreshModQRealView 3 5 s cts_bfv C)
        (multiBFVRefreshModQSimView 3 5 cts_bfv C hC) ε_bfv := by
  intro C hC s a es ms cts cts_bfv B ε_gen ε_bfv
  have he : ∀ r : Fin 2, ∀ k : Fin 2, |(es r).coeffs k| ≤ (B r : ℤ) := fun r k => by
    fin_cases r <;> fin_cases k <;> decide
  have hε_gen : (ε_gen : ENNReal) < 1 := by
    rw [show (1 : ENNReal) = ((1 : ℝ≥0) : ENNReal) from rfl, ENNReal.coe_lt_coe]
    simp only [ε_gen, Fin.sum_univ_two, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hε_bfv : (ε_bfv : ENNReal) < 1 := by
    rw [show (1 : ENNReal) = ((1 : ℝ≥0) : ENNReal) from rfl, ENNReal.coe_lt_coe]
    simp only [ε_bfv, Fin.sum_univ_two, B, Matrix.cons_val_zero, Matrix.cons_val_one,
      show 97 % 3 = 1 by decide]
    norm_num
  have hsim_gen := multiRefreshModQView_closeTo_of_ne_univ 1 5 1 s cts es B
    (fun r => add_sub_cancel_left (a r * s) _) he C hC
  have hsim_bfv := multiBFVRefreshModQView_closeTo_of_ne_univ 5 s cts_bfv ms es B
    (fun r => BFV.phase_encrypt 3 s (a r) (es r) (ms r)) he C hC
  exact ⟨fun h => (by decide : a 0 ≠ a 1) (congrArg Ciphertext.mask h),
    fun h => (by decide : a 0 ≠ a 1) (congrArg Ciphertext.mask h),
    hε_gen, hε_bfv, hsim_gen, hsim_bfv⟩

end Cslib.Crypto.RLWE.ThresholdFHE
