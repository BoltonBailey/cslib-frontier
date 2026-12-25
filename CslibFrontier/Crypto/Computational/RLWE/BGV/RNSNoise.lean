/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.RNS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for Pure-RNS BGV

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean` with probabilistic decoding-error
games, tail union bounds, sub-Gaussian coefficient bounds, and exact `= 1` modular wrap-around
shift sharpness for pure-RNS leveled BGV over an `RNSBasis` (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [HaleviPolyakovShoup2019],
[Hoeffding1963], [Vershynin2018]):

1. **Fresh RNS-BGV encryption error game** (`rnsBGVEncryptErrorGame`,
   `succProbability_rnsBGVEncryptErrorGame_le`,
   `succProbability_rnsBGVEncryptErrorGame_le_of_subgaussian`,
   `succProbability_rnsBGVEncryptErrorGame_shift_eq_one`): samples uniform limb masks and integer
   error `e ← errLaw`, bounds decoding failure via `errLaw`'s `ℓ_∞` tail and independent
   sub-Gaussian coefficients, and proves exact probability `1` failure under the modular wrap
   shift `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q`.
2. **RNS-BGV relinearized multiplication error game** (`rnsBGVMulRelinErrorGame`,
   `succProbability_rnsBGVMulRelinErrorGame_le`,
   `succProbability_rnsBGVMulRelinErrorGame_le_of_subgaussian`,
   `succProbability_rnsBGVMulRelinErrorGame_shift_eq_one`): samples uniform masks for both
   ciphertexts and the relinearization key (constructed via `RLWE.rnsRelinKeyOfErr`) together with
   `(e₁, e₂, e_k)`, bounds failure by the three `ℓ_∞` tails and sub-Gaussian products, and proves
   exact probability `1` wrap-around failure when `((B.Q % t : ℕ) : ZMod t) • m₂ ≠ 0`.
3. **RNS-BGV multiplication-and-mod-switch error game** (`rnsBGVMulModSwitchErrorGame`,
   `succProbability_rnsBGVMulModSwitchErrorGame_le`,
   `succProbability_rnsBGVMulModSwitchErrorGame_le_of_subgaussian`,
   `succProbability_rnsBGVMulModSwitchErrorGame_shift_eq_one`): samples secret `s`, uniform limb
   masks, and `(e₁, e₂, e_k)` over `B : RNSBasis (k + 1)`, evaluates `rnsMulModSwitch` down to
   `B.init`, bounds failure by the four `ℓ_∞` tails and sub-Gaussian products when
   `B.q (Fin.last k) ≡ 1 [MOD t]`, and proves exact probability `1` wrap-around failure.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean` (deterministic algebraic
  correctness and worst-case `ℓ_∞` noise bounds for pure-RNS BGV without sampled error games),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (single-modulus leveled BFV
  sampled-noise circuit failure), and
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Concrete.lean` (single-modulus threshold
  BFV/BGV decoding-failure games).
* Noise propagation uses the deterministic worst-case `ℓ_∞` bounds `rnsMulRelinNoiseBound` and
  `rnsModSwitchNoiseBound` on the clean event, combined with independent per-coefficient
  sub-Gaussian tail bounds (`Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`).
* Sub-Gaussian theorems take `σ : ℝ≥0` with no positivity side condition: at `σ = 0`, Lean's
  division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a
  valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Security reductions (`IND-CPA` / `IND-CPA^D`), hybrid key switching with special primes, and
  multi-depth circuit graphs are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.rnsBGVEncryptErrorGame`: fresh-encryption decoding-error game for
  pure-RNS BGV.
* `Cslib.Crypto.RLWE.BGV.rnsBGVMulRelinErrorGame`: relinearized-multiplication decoding-error
  game for pure-RNS BGV.
* `Cslib.Crypto.RLWE.BGV.rnsBGVMulModSwitchErrorGame`: combined multiplication, relinearization,
  and prime-dropping modulus-switch decoding-error game over `RNSBasis (k + 1)`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVEncryptErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVEncryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVEncryptErrorGame_shift_eq_one`: tail union bound,
  sub-Gaussian bound, and exact `= 1` wrap-around sharpness for `rnsBGVEncryptErrorGame`.
* `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulRelinErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulRelinErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulRelinErrorGame_shift_eq_one`: three-tail union
  bound, sub-Gaussian bound, and exact `= 1` wrap-around sharpness for `rnsBGVMulRelinErrorGame`.
* `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulModSwitchErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulModSwitchErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_rnsBGVMulModSwitchErrorGame_shift_eq_one`: four-tail
  union bound, sub-Gaussian bound, and exact `= 1` wrap-around sharpness for
  `rnsBGVMulModSwitchErrorGame`.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, Lecture Notes in Computer Science, pp. 423--442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83--105, Springer, 2019.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Games for Pure-RNS BGV -/

/-- Fresh-encryption decoding-error game for pure-RNS BGV over `B : RNSBasis k`: pairs uniform limb
masks with integer error `e ← errLaw` and tests whether `rnsDecrypt` disagrees with `m`. -/
@[expose] noncomputable def rnsBGVEncryptErrorGame {k d : ℕ} (t : ℕ) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a =>
    errLaw.map fun e => decide (rnsDecrypt t B s (rnsEncrypt t B s a e m) ≠ m)

/-- Relinearized-multiplication decoding-error game for pure-RNS BGV over `B : RNSBasis k`: pairs
uniform limb masks for both input ciphertexts and the `t`-scaled relinearization key with errors
`(e₁, e₂, e_k)` and tests whether `rnsDecrypt` of `rnsMulRelin` disagrees with `m₁ * m₂`. -/
@[expose] noncomputable def rnsBGVMulRelinErrorGame {k d : ℕ} (t : ℕ) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
    (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
      (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind fun a_rlk =>
        errLaw₁.bind fun e₁ =>
          errLaw₂.bind fun e₂ =>
            rlkErrLaw.map fun e_k =>
              let rlk := rnsRelinKeyOfErr B s a_rlk fun i => (t : ℤ) • e_k i
              let rct₁ := rnsEncrypt t B s a₁ e₁ m₁
              let rct₂ := rnsEncrypt t B s a₂ e₂ m₂
              decide (rnsDecrypt t B s (rnsMulRelin B rlk rct₁ rct₂) ≠ m₁ * m₂)

/-- Combined multiplication, relinearization, and prime-dropping modulus-switch decoding-error game
for pure-RNS BGV over `B : RNSBasis (k + 1)`: pairs integer secret `s ← secretLaw`, uniform limb
masks for both inputs and the `t`-scaled relinearization key, and errors `(e₁, e₂, e_k)`, and
tests whether `rnsDecrypt` over `B.init` of `rnsMulModSwitch` disagrees with `m₁ * m₂`. -/
@[expose] noncomputable def rnsBGVMulModSwitchErrorGame {k d : ℕ} (t : ℕ) (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
        (PMF.uniformOfFintype (Fin (k + 1) → ∀ j : Fin (k + 1),
            Negacyclic (ZMod (B.q j)) d)).bind fun a_rlk =>
          errLaw₁.bind fun e₁ =>
            errLaw₂.bind fun e₂ =>
              rlkErrLaw.map fun e_k =>
                let sRNS : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d := fun _ => castPoly s
                let rlk := rnsRelinKeyOfErr B sRNS a_rlk fun i => (t : ℤ) • e_k i
                let rct₁ := rnsEncrypt t B sRNS a₁ e₁ m₁
                let rct₂ := rnsEncrypt t B sRNS a₂ e₂ m₂
                decide (rnsDecrypt t B.init (fun _ => castPoly s)
                  (rnsMulModSwitch t B rlk rct₁ rct₂) ≠ m₁ * m₂)

/-! ### 2. Shared Private Tail, Shift, and Sub-Gaussian Helpers -/

private theorem neZero_of_last_modEq_one {k t : ℕ} (B : RNSBasis (k + 1))
    (h1 : B.q (Fin.last k) ≡ 1 [MOD t]) : NeZero t :=
  ⟨fun ht => by
    have hq1 : B.q (Fin.last k) = 1 := Nat.modEq_zero_iff.mp (ht ▸ h1)
    have hgt : 1 < B.q (Fin.last k) := B.hq (Fin.last k)
    omega⟩

private theorem toOuterMeasure_polyOfCoeffLaw_le {d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Fin d → PMF Ω) (val : Ω → ℤ)
    (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ r).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun r => val (ω r)).toOuterMeasure
        {p | ¬ ∀ r : Fin d, |p.coeffs r| ≤ (B : ℤ)} ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_fin] using
    Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω => Negacyclic.ofCoeffs fun r => val (ω r))
      {p | ¬ ∀ r : Fin d, |p.coeffs r| ≤ (B : ℤ)} (fun ω hω => by simpa using hω)

private theorem toOuterMeasure_rlkErrOfCoeffLaw_le {k d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Fin k × Fin d → PMF Ω) (val : Ω → ℤ)
    (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ p : Fin k × Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ p).toMeasure) :
    (((Probability.PMF.pi μ).map fun ω i =>
        Negacyclic.ofCoeffs fun r => val (ω (i, r))).toOuterMeasure
        {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B : ℤ)}) ≤
      Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
    Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω i => Negacyclic.ofCoeffs fun r => val (ω (i, r)))
      {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B : ℤ)}
      (fun ω hω hall => hω fun i r => by simpa using hall (i, r))

private theorem succProbability_le_of_toOuterMeasure_true_le (g : Game) (δ : ℝ≥0)
    (h : g.toOuterMeasure {true} ≤ (δ : ENNReal)) : g.succProbability ≤ δ := by
  rw [PMF.toOuterMeasure_apply_singleton] at h
  ennreal_to_nnreal [Game.succProbability] using h

private theorem succProbability_eq_one_of_toOuterMeasure_false_zero (g : Game)
    (h0 : g.toOuterMeasure {false} ≤ 0) : g.succProbability = 1 := by
  have hfail : g.failProbability ≤ 0 := by
    rw [PMF.toOuterMeasure_apply_singleton] at h0
    ennreal_to_nnreal [Game.failProbability] using h0
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

private theorem rnsEncrypt_phase_bound {d t B_e : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d)
    {e : Negacyclic ℤ d} (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)) (r : Fin d) :
    |(centerLiftPoly m + (t : ℤ) • e).coeffs r| ≤ ((t / 2 + t * B_e : ℕ) : ℤ) := by
  simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
    (abs_add_le _ _).trans (add_le_add (abs_centerLiftPoly_le m r) (abs_natSmul_coeffs_le he r))

private theorem castPoly_t_mul_Q_div_eq_neg_mod {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (p : Negacyclic ℤ d) (i : Fin k) :
    castPoly (q := B.q i) ((t : ℤ) • (((B.Q / t : ℕ) : ℤ) • p)) =
      -castPoly (q := B.q i) (((B.Q % t : ℕ) : ℤ) • p) := by
  have hQ0 : ((B.Q : ℕ) : ZMod (B.q i)) = 0 :=
    (ZMod.natCast_eq_zero_iff B.Q (B.q i)).mpr (B.q_dvd_Q i)
  have hadd : ((t : ZMod (B.q i)) * ((B.Q / t : ℕ) : ZMod (B.q i))) +
      ((B.Q % t : ℕ) : ZMod (B.q i)) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, hQ0]
  rw [castPoly_smul_nat, castPoly_smul_nat, castPoly_smul_nat, smul_smul,
    eq_neg_of_add_eq_zero_left hadd, neg_smul]

private theorem rnsModSwitchNoiseBound_le_of_bound {k d t B_v B_s : ℕ} (B : RNSBasis (k + 1))
    {s : Negacyclic ℤ d} (hs : ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)) :
    rnsModSwitchNoiseBound B t B_v s ≤
      (2 * B_v + B.q (Fin.last k) * t * (1 + d * B_s)) / (2 * B.q (Fin.last k)) := by
  have hsum : ∑ l : Fin d, (s.coeffs l).natAbs ≤ d * B_s :=
    (Finset.sum_le_sum fun l _ => Int.ofNat_le.mp <| by
      simpa only [Int.natCast_natAbs] using hs l).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  exact Nat.div_le_div_right (by gcongr)

private theorem toOuterMeasure_rnsMul_bind_le {k d : ℕ} (B : RNSBasis k)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (B_e1 B_e2 B_ksk : ℕ) (ev : Set Bool) (δ₁ δ₂ δ_k : ℝ≥0)
    (pred : (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d) →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin k → Negacyclic ℤ d) → Bool)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ≤ δ₁)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k)
    (hgood : ∀ a₁ a₂ a_rlk e₁ e₂ e_k,
      (∀ r : Fin d, |e₁.coeffs r| ≤ (B_e1 : ℤ)) →
      (∀ r : Fin d, |e₂.coeffs r| ≤ (B_e2 : ℤ)) →
      (∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ)) →
      pred a₁ a₂ a_rlk e₁ e₂ e_k ∉ ev) :
    letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    ((PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
        (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind
          fun a_rlk => errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
            rlkErrLaw.map fun e_k => pred a₁ a₂ a_rlk e₁ e₂ e_k).toOuterMeasure ev ≤
      ((δ₁ + δ₂ + δ_k : ℝ≥0) : ENNReal) := by
  have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk => ?_
  rw [ENNReal.coe_add, ENNReal.coe_add, add_assoc]
  refine (PMF.toOuterMeasure_bind_le_add errLaw₁ _
    {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ev ((δ₂ : ENNReal) + δ_k)
    fun e₁ _ h1 => ?_).trans (add_le_add he₁ le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add errLaw₂ _
    {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ev (δ_k : ENNReal)
    fun e₂ _ h2 => ?_).trans (add_le_add he₂ le_rfl)
  rw [← PMF.bind_pure_comp]
  refine (PMF.toOuterMeasure_bind_le_add rlkErrLaw _
    {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ev 0
    fun e_k _ hk => ?_).trans (by simpa only [add_zero] using hek)
  have hnot := hgood a₁ a₂ a_rlk e₁ e₂ e_k (not_not.mp h1) (not_not.mp h2) (not_not.mp hk)
  simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

private theorem rnsMulRelin_shift_phase_and_bound {k d t B_e1 B_e2 B_ksk : ℕ} [NeZero t]
    (B : RNSBasis k) (s a₁ a₂ : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (a_rlk : Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)
    (e₁ e₂ : Negacyclic ℤ d) (e_k : Fin k → Negacyclic ℤ d)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e1 : ℤ))
    (he₂ : ∀ r : Fin d, |e₂.coeffs r| ≤ (B_e2 : ℤ))
    (hek : ∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    let rlk := rnsRelinKeyOfErr B s a_rlk fun i => (t : ℤ) • e_k i
    let rct₁ := rnsEncrypt t B s a₁ (e₁ + e_shift) m₁
    let rct₂ := rnsEncrypt t B s a₂ e₂ m₂
    ∃ w : Negacyclic ℤ d,
      (∀ i, (rnsMulRelin B rlk rct₁ rct₂ i).phase (s i) = castPoly w) ∧
      castPoly (q := t) w = m₁ * m₂ - ((B.Q % t : ℕ) : ZMod t) • m₂ ∧
      ∀ r : Fin d, |w.coeffs r| ≤
        ((rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
          (B.Q % t) * (t / 2 + t * B_e2) : ℕ) : ℤ) := by
  intro e_shift rlk rct₁ rct₂
  let v₁ : Negacyclic ℤ d := centerLiftPoly m₁ + (t : ℤ) • e₁
  let v₂ : Negacyclic ℤ d := centerLiftPoly m₂ + (t : ℤ) • e₂
  have hm₁ : castPoly (q := t) v₁ = m₁ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hm₂ : castPoly (q := t) v₂ = m₂ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  let qct : ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d := fun i => tensorMul (rct₁ i) (rct₂ i)
  have hsmul : rnsRelinNoise B qct (fun i => (t : ℤ) • e_k i) =
      (t : ℤ) • rnsRelinNoise B qct e_k := by
    simp only [rnsRelinNoise, mul_smul_comm, Finset.smul_sum]
  refine ⟨v₁ * v₂ + (t : ℤ) • rnsRelinNoise B qct e_k - ((B.Q % t : ℕ) : ℤ) • v₂,
    fun i => ?_, ?_, fun r => ?_⟩
  · have hph₁ : (rct₁ i).phase (s i) =
        castPoly v₁ - castPoly (((B.Q % t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) := by
      rw [rnsEncrypt_phase, smul_add, ← add_assoc, map_add, castPoly_t_mul_Q_div_eq_neg_mod,
        sub_eq_add_neg]
    rw [rnsMulRelin, rnsRelin_phase_eq s rlk _ (isRNSRelinKey_rnsRelinKeyOfErr B s a_rlk _) qct i,
      hsmul, phase_tensorMul, hph₁, rnsEncrypt_phase]
    simp only [v₁, v₂, map_sub, map_add, map_mul, sub_mul, castPoly_smul_nat, map_one,
      smul_mul_assoc, one_mul]
    ring
  · rw [map_sub, map_add, map_mul, hm₁, hm₂, castPoly_smul_self, add_zero, castPoly_smul_nat, hm₂]
  · have hks := abs_natSmul_coeffs_le (t := t) (abs_rnsRelinNoise_le hek qct) r
    have hmul := abs_negacyclicMul_le (rnsEncrypt_phase_bound m₁ he₁)
      (rnsEncrypt_phase_bound m₂ he₂) r
    rw [← Negacyclic.coeffs_mul] at hmul
    have hmod := abs_natSmul_coeffs_le (t := B.Q % t) (rnsEncrypt_phase_bound m₂ he₂) r
    have htri := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hmul hks)) hmod)
    simpa only [rnsMulRelinNoiseBound, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
      Pi.sub_apply, Pi.add_apply, Nat.cast_add, Nat.cast_mul] using htri

/-! ### 3. Fresh RNS-BGV Encryption Error Bounds -/

/-- Tail union bound for `rnsBGVEncryptErrorGame`: under `2 * (t / 2 + t * B_e) < B.Q`, the
decoding-failure probability is at most `δ_e`. -/
theorem succProbability_rnsBGVEncryptErrorGame_le {k d t B_e : ℕ} [NeZero t] (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) (hQ : 2 * (t / 2 + t * B_e) < B.Q) (δ_e : ℝ≥0)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} ≤ δ_e) :
    (rnsBGVEncryptErrorGame t B s errLaw m).succProbability ≤ δ_e := by
  refine succProbability_le_of_toOuterMeasure_true_le _ δ_e ?_
  unfold rnsBGVEncryptErrorGame
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [← PMF.bind_pure_comp]
  refine (PMF.toOuterMeasure_bind_le_add errLaw _
    {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} {true} 0
    fun e _ h => ?_).trans (by simpa only [add_zero] using he)
  simp [rnsDecrypt_rnsEncrypt B s a e m (not_not.mp h) hQ]

/-- Sub-Gaussian tail bound for `rnsBGVEncryptErrorGame`: when `errLaw` draws `d` independent
sub-Gaussian integer coefficients with variance proxy `σ ^ 2`, failure probability is at most
`d * (2 * exp (-(B_e + 1)² / (2 * σ²)))`. -/
theorem succProbability_rnsBGVEncryptErrorGame_le_of_subgaussian {k d t B_e : ℕ} [NeZero t]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (μ : Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ r).toMeasure)
    (m : Negacyclic (ZMod t) d) (hQ : 2 * (t / 2 + t * B_e) < B.Q) :
    (rnsBGVEncryptErrorGame t B s
        ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun r => val (ω r))
        m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  succProbability_rnsBGVEncryptErrorGame_le B s _ m hQ _
    (toOuterMeasure_polyOfCoeffLaw_le μ val σ B_e hsub)

/-- Exact `= 1` modular wrap-around sharpness for `rnsBGVEncryptErrorGame`: shifting any error law
supported on `‖e‖_∞ ≤ B_e` by `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q` and
`2 * (t / 2 + t * B_e + B.Q % t) < B.Q` yields decoding failure with probability `1`. -/
theorem succProbability_rnsBGVEncryptErrorGame_shift_eq_one {k d t B_e : ℕ} [NeZero d]
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) (hdvd : ¬ t ∣ B.Q)
    (hQ : 2 * (t / 2 + t * B_e + B.Q % t) < B.Q)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBGVEncryptErrorGame t B s (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  intro e_shift
  have : NeZero t := ⟨fun ht => by
    subst ht
    simp only [Nat.zero_div, zero_mul, zero_add, Nat.mod_zero] at hQ
    omega⟩
  refine succProbability_eq_one_of_toOuterMeasure_false_zero _ ?_
  unfold rnsBGVEncryptErrorGame
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  refine (PMF.toOuterMeasure_bind_le_add errLaw _
    {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} {false} 0
    fun e _ h => ?_).trans (by simpa only [add_zero] using he)
  let w : Negacyclic ℤ d := centerLiftPoly m + (t : ℤ) • e - ((B.Q % t : ℕ) : ℤ) • 1
  have hph (i : Fin k) : (rnsEncrypt t B s a (e + e_shift) m i).phase (s i) = castPoly w := by
    rw [rnsEncrypt_phase, smul_add, ← add_assoc, map_add, castPoly_t_mul_Q_div_eq_neg_mod,
      map_sub, sub_eq_add_neg]
  have hm : castPoly (q := t) w = m - ((B.Q % t : ℕ) : ZMod t) • 1 := by
    rw [map_sub, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero, castPoly_smul_nat,
      map_one]
  have hw (r : Fin d) : |w.coeffs r| ≤ ((t / 2 + t * B_e + B.Q % t : ℕ) : ℤ) := by
    have h1 := rnsEncrypt_phase_bound m (not_not.mp h) r
    have h2 : |(((B.Q % t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)).coeffs r| ≤ (B.Q % t : ℕ) := by
      have h1' : ∀ r' : Fin d, |(1 : Negacyclic ℤ d).coeffs r'| ≤ (1 : ℕ) := fun r' => by
        rw [Negacyclic.coeffs_one]
        split_ifs <;> simp
      simpa only [mul_one] using abs_natSmul_coeffs_le (t := B.Q % t) h1' r
    simpa only [w, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
      (abs_sub _ _).trans (add_le_add h1 h2)
  have hdec := rnsDecrypt_correct B s _ w (m - ((B.Q % t : ℕ) : ZMod t) • 1) hph hm hw hQ
  have hne : m - ((B.Q % t : ℕ) : ZMod t) • (1 : Negacyclic (ZMod t) d) ≠ m := by
    intro heq
    have h0 : (((B.Q % t : ℕ) : ZMod t) • (1 : Negacyclic (ZMod t) d)).coeffs ⟨0, NeZero.pos d⟩ =
        0 := by
      rw [sub_eq_self.mp heq, Negacyclic.coeffs_zero, Pi.zero_apply]
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one,
      ↓reduceIte, mul_one] at h0
    exact hdvd (Nat.dvd_iff_mod_eq_zero.mpr
      ((Nat.mod_mod B.Q t).symm.trans
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (B.Q % t) t).mp h0))))
  have hnot : decide (rnsDecrypt t B s (rnsEncrypt t B s a (e + e_shift) m) ≠ m) ∉
      ({false} : Set Bool) := by
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 4. Relinearized-Multiplication Error Bounds -/

/-- Three-tail union bound for `rnsBGVMulRelinErrorGame`: under
`2 * rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk < B.Q`, the
decoding-failure probability is at most `δ₁ + δ₂ + δ_k`. -/
theorem succProbability_rnsBGVMulRelinErrorGame_le {k d t B_e1 B_e2 B_ksk : ℕ} [NeZero t]
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hQ : 2 * rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk < B.Q)
    (δ₁ δ₂ δ_k : ℝ≥0)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ≤ δ₁)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k) :
    (rnsBGVMulRelinErrorGame t B s errLaw₁ errLaw₂ rlkErrLaw m₁ m₂).succProbability ≤
      δ₁ + δ₂ + δ_k := by
  refine succProbability_le_of_toOuterMeasure_true_le _ (δ₁ + δ₂ + δ_k) ?_
  refine toOuterMeasure_rnsMul_bind_le B errLaw₁ errLaw₂ rlkErrLaw B_e1 B_e2 B_ksk {true}
    δ₁ δ₂ δ_k _ he₁ he₂ hek fun a₁ a₂ a_rlk e₁ e₂ e_k h1 h2 hk => ?_
  obtain ⟨v', hph', hm', hbd'⟩ := rnsMulRelin_phase_and_noise_le B s
    (rnsRelinKeyOfErr B s a_rlk fun i => (t : ℤ) • e_k i) e_k
    (isRNSRelinKey_rnsRelinKeyOfErr B s a_rlk _) hk
    (rnsEncrypt t B s a₁ e₁ m₁) (rnsEncrypt t B s a₂ e₂ m₂)
    (centerLiftPoly m₁ + (t : ℤ) • e₁) (centerLiftPoly m₂ + (t : ℤ) • e₂) m₁ m₂
    (rnsEncrypt_phase t B s a₁ e₁ m₁) (rnsEncrypt_phase t B s a₂ e₂ m₂)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (rnsEncrypt_phase_bound m₁ h1) (rnsEncrypt_phase_bound m₂ h2)
  have hdec := rnsDecrypt_correct B s _ v' (m₁ * m₂) hph' hm' hbd' hQ
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Sub-Gaussian tail bound for `rnsBGVMulRelinErrorGame`: when `e₁, e₂, e_k` draw independent
sub-Gaussian integer coefficients with variance proxies `σ₁ ^ 2, σ₂ ^ 2, σ_k ^ 2`, failure
probability is at most the sum of the three coefficient-count exponential tails. -/
theorem succProbability_rnsBGVMulRelinErrorGame_le_of_subgaussian {k d t B_e1 B_e2 B_ksk : ℕ}
    [NeZero t] {Ω₁ Ω₂ Ω_k : Type*} [Finite Ω₁] [Finite Ω₂] [Finite Ω_k]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [MeasurableSpace Ω_k] [MeasurableSingletonClass Ω_k]
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (μ₁ : Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin d → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (μ_k : Fin k × Fin d → PMF Ω_k) (val_k : Ω_k → ℤ) (σ_k : ℝ≥0)
    (hsub₁ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (hsub_k : ∀ p : Fin k × Fin d,
      HasSubgaussianMGF (fun x => (val_k x : ℝ)) (σ_k ^ 2) (μ_k p).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hQ : 2 * rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk < B.Q) :
    (rnsBGVMulRelinErrorGame t B s
        ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
        ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
        ((Probability.PMF.pi μ_k).map fun ω i => Negacyclic.ofCoeffs fun r => val_k (ω (i, r)))
        m₁ m₂).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
      Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_k : ℝ) ^ 2)))) :=
  succProbability_rnsBGVMulRelinErrorGame_le B s _ _ _ m₁ m₂ hQ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B_e1 hsub₁)
    (toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B_e2 hsub₂)
    (toOuterMeasure_rlkErrOfCoeffLaw_le μ_k val_k σ_k B_ksk hsub_k)

/-- Exact `= 1` modular wrap-around sharpness for `rnsBGVMulRelinErrorGame`: shifting `errLaw₁` by
`((B.Q / t : ℕ) : ℤ) • 1` when `((B.Q % t : ℕ) : ZMod t) • m₂ ≠ 0` and all three error laws are
supported within `(B_e1, B_e2, B_ksk)` forces `rnsDecrypt` to return
`m₁ * m₂ - ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ m₁ * m₂` on every supported draw. -/
theorem succProbability_rnsBGVMulRelinErrorGame_shift_eq_one {k d t B_e1 B_e2 B_ksk : ℕ}
    [NeZero t] (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ 0)
    (hQ : 2 * (rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
      (B.Q % t) * (t / 2 + t * B_e2)) < B.Q)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ≤ 0)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ≤ 0)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBGVMulRelinErrorGame t B s (errLaw₁.map (· + e_shift)) errLaw₂ rlkErrLaw
      m₁ m₂).succProbability = 1 := by
  intro e_shift
  refine succProbability_eq_one_of_toOuterMeasure_false_zero _ ?_
  have hshift : rnsBGVMulRelinErrorGame t B s (errLaw₁.map (· + e_shift)) errLaw₂ rlkErrLaw m₁ m₂ =
      (letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
       (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
         (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
           (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind
             fun a_rlk => errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ => rlkErrLaw.map fun e_k =>
               decide (rnsDecrypt t B s (rnsMulRelin B
                 (rnsRelinKeyOfErr B s a_rlk fun i => (t : ℤ) • e_k i)
                 (rnsEncrypt t B s a₁ (e₁ + e_shift) m₁)
                 (rnsEncrypt t B s a₂ e₂ m₂)) ≠ m₁ * m₂)) := by
    simp only [rnsBGVMulRelinErrorGame, PMF.bind_map]
    rfl
  rw [hshift]
  refine (toOuterMeasure_rnsMul_bind_le B errLaw₁ errLaw₂ rlkErrLaw B_e1 B_e2 B_ksk {false}
    0 0 0 _ he₁ he₂ hek fun a₁ a₂ a_rlk e₁ e₂ e_k h1 h2 hk => ?_).trans (by simp)
  obtain ⟨w, hph, hm, hbd⟩ := rnsMulRelin_shift_phase_and_bound B s a₁ a₂ a_rlk e₁ e₂ e_k m₁ m₂
    h1 h2 hk
  have hdec := rnsDecrypt_correct B s _ w _ hph hm hbd hQ
  have hne : m₁ * m₂ - ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ m₁ * m₂ := fun h => hm₂ (sub_eq_self.mp h)
  dsimp only [e_shift]
  rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
  exact hne

/-! ### 5. Combined Multiplication-and-Mod-Switch Error Bounds -/

/-- Four-tail union bound for `rnsBGVMulModSwitchErrorGame`: when `B.q (Fin.last k) ≡ 1 [MOD t]`
and the worst-case `B_s`-bounded modulus-switched noise passes the `B.init.Q` decryption guard,
decoding failure probability is at most `δ_s + δ₁ + δ₂ + δ_k`. -/
theorem succProbability_rnsBGVMulModSwitchErrorGame_le {k d t B_s B_e1 B_e2 B_ksk : ℕ}
    (B : RNSBasis (k + 1)) (h1 : B.q (Fin.last k) ≡ 1 [MOD t])
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hQ : 2 * ((2 * rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
      B.q (Fin.last k) * t * (1 + d * B_s)) / (2 * B.q (Fin.last k))) < B.init.Q)
    (δ_s δ₁ δ₂ δ_k : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ≤ δ₁)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k) :
    (rnsBGVMulModSwitchErrorGame t B secretLaw errLaw₁ errLaw₂ rlkErrLaw m₁ m₂).succProbability ≤
      δ_s + δ₁ + δ₂ + δ_k := by
  have : NeZero t := neZero_of_last_modEq_one B h1
  refine succProbability_le_of_toOuterMeasure_true_le _ (δ_s + δ₁ + δ₂ + δ_k) ?_
  unfold rnsBGVMulModSwitchErrorGame
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, add_assoc, add_assoc]
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _
    {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} {true} (((δ₁ + δ₂ + δ_k : ℝ≥0) : ENNReal))
    fun s _ hsg => ?_).trans (by
      simpa only [ENNReal.coe_add, add_assoc] using add_le_add hs le_rfl)
  refine toOuterMeasure_rnsMul_bind_le B errLaw₁ errLaw₂ rlkErrLaw B_e1 B_e2 B_ksk {true}
    δ₁ δ₂ δ_k _ he₁ he₂ hek fun a₁ a₂ a_rlk e₁ e₂ e_k h1e h2e hke => ?_
  have hQs : 2 * rnsModSwitchNoiseBound B t
      (rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk) s < B.init.Q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (rnsModSwitchNoiseBound_le_of_bound B (not_not.mp hsg))) hQ
  have hdec := rnsDecrypt_rnsMulModSwitch B s h1
    (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk fun i => (t : ℤ) • e_k i) e_k
    (isRNSRelinKey_rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk _) hke
    (rnsEncrypt t B (fun _ => castPoly s) a₁ e₁ m₁)
    (rnsEncrypt t B (fun _ => castPoly s) a₂ e₂ m₂)
    (centerLiftPoly m₁ + (t : ℤ) • e₁) (centerLiftPoly m₂ + (t : ℤ) • e₂) m₁ m₂
    (rnsEncrypt_phase t B (fun _ => castPoly s) a₁ e₁ m₁)
    (rnsEncrypt_phase t B (fun _ => castPoly s) a₂ e₂ m₂)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (rnsEncrypt_phase_bound m₁ h1e) (rnsEncrypt_phase_bound m₂ h2e) hQs
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Sub-Gaussian tail bound for `rnsBGVMulModSwitchErrorGame`: when `s, e₁, e₂, e_k` draw
independent sub-Gaussian integer coefficients with variance proxies
`σ_s ^ 2, σ₁ ^ 2, σ₂ ^ 2, σ_k ^ 2`, failure probability is at most the sum of the four
coefficient-count exponential tails. -/
theorem succProbability_rnsBGVMulModSwitchErrorGame_le_of_subgaussian
    {k d t B_s B_e1 B_e2 B_ksk : ℕ}
    {Ω_s Ω₁ Ω₂ Ω_k : Type*} [Finite Ω_s] [Finite Ω₁] [Finite Ω₂] [Finite Ω_k]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [MeasurableSpace Ω_k] [MeasurableSingletonClass Ω_k]
    (B : RNSBasis (k + 1)) (h1 : B.q (Fin.last k) ≡ 1 [MOD t])
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ₁ : Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin d → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (μ_k : Fin (k + 1) × Fin d → PMF Ω_k) (val_k : Ω_k → ℤ) (σ_k : ℝ≥0)
    (hsub_s : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub₁ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (hsub_k : ∀ p : Fin (k + 1) × Fin d,
      HasSubgaussianMGF (fun x => (val_k x : ℝ)) (σ_k ^ 2) (μ_k p).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hQ : 2 * ((2 * rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
      B.q (Fin.last k) * t * (1 + d * B_s)) / (2 * B.q (Fin.last k))) < B.init.Q) :
    (rnsBGVMulModSwitchErrorGame t B
        ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
        ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
        ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
        ((Probability.PMF.pi μ_k).map fun ω i => Negacyclic.ofCoeffs fun r => val_k (ω (i, r)))
        m₁ m₂).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
      Real.toNNReal ((((k + 1) * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_k : ℝ) ^ 2)))) :=
  succProbability_rnsBGVMulModSwitchErrorGame_le B h1 _ _ _ _ m₁ m₂ hQ _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B_e1 hsub₁)
    (toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B_e2 hsub₂)
    (toOuterMeasure_rlkErrOfCoeffLaw_le μ_k val_k σ_k B_ksk hsub_k)

/-- Exact `= 1` modular wrap-around sharpness for `rnsBGVMulModSwitchErrorGame`: shifting `errLaw₁`
by `((B.Q / t : ℕ) : ℤ) • 1` when `B.q (Fin.last k) ≡ 1 [MOD t]` and
`((B.Q % t : ℕ) : ZMod t) • m₂ ≠ 0` forces `rnsDecrypt` over `B.init` to return
`m₁ * m₂ - ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ m₁ * m₂` on every supported draw. -/
theorem succProbability_rnsBGVMulModSwitchErrorGame_shift_eq_one
    {k d t B_s B_e1 B_e2 B_ksk : ℕ}
    (B : RNSBasis (k + 1)) (h1 : B.q (Fin.last k) ≡ 1 [MOD t])
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ 0)
    (hQ : 2 * ((2 * (rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
        (B.Q % t) * (t / 2 + t * B_e2)) +
      B.q (Fin.last k) * t * (1 + d * B_s)) / (2 * B.q (Fin.last k))) < B.init.Q)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (he₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e1 : ℤ)} ≤ 0)
    (he₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e2 : ℤ)} ≤ 0)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBGVMulModSwitchErrorGame t B secretLaw (errLaw₁.map (· + e_shift)) errLaw₂ rlkErrLaw
      m₁ m₂).succProbability = 1 := by
  intro e_shift
  have : NeZero t := neZero_of_last_modEq_one B h1
  have hcop_t : Nat.Coprime t (B.q (Fin.last k)) :=
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using h1)).symm
  have hq1 : (B.q (Fin.last k) : ZMod t) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ t).mpr h1
  refine succProbability_eq_one_of_toOuterMeasure_false_zero _ ?_
  unfold rnsBGVMulModSwitchErrorGame
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _
    {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} {false} 0
    fun s _ hsg => ?_).trans (by simpa only [add_zero] using hs)
  simp only [PMF.bind_map]
  refine (toOuterMeasure_rnsMul_bind_le B errLaw₁ errLaw₂ rlkErrLaw B_e1 B_e2 B_ksk {false}
    0 0 0 _ he₁ he₂ hek fun a₁ a₂ a_rlk e₁ e₂ e_k h1e h2e hke => ?_).trans (by simp)
  obtain ⟨w, hph, hm, hbd⟩ := rnsMulRelin_shift_phase_and_bound B (fun _ => castPoly s)
    a₁ a₂ a_rlk e₁ e₂ e_k m₁ m₂ h1e h2e hke
  have hQs : 2 * rnsModSwitchNoiseBound B t
      (rnsMulRelinNoiseBound B d t (t / 2 + t * B_e1) (t / 2 + t * B_e2) B_ksk +
        (B.Q % t) * (t / 2 + t * B_e2)) s < B.init.Q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (rnsModSwitchNoiseBound_le_of_bound B (not_not.mp hsg))) hQ
  have hdec := rnsDecrypt_rnsModSwitch B s hcop_t _ w _ hph hm hbd hQs
  rw [hq1, ZMod.inv_one, one_smul] at hdec
  have hne : m₁ * m₂ - ((B.Q % t : ℕ) : ZMod t) • m₂ ≠ m₁ * m₂ := fun h => hm₂ (sub_eq_self.mp h)
  rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  dsimp only [e_shift, rnsMulModSwitch]
  rw [hdec]
  exact hne

/-! ### 6. Concrete Non-Degenerate `< 1` and `= 1` Witnesses -/

private def witBasis2 : RNSBasis 2 where
  q := ![1009, 1021]
  hq := by
    intro i
    fin_cases i <;> decide
  hcop := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private def witBasis3 : RNSBasis 3 where
  q := ![1009, 1021, 1033]
  hq := by
    intro i
    fin_cases i <;> decide
  hcop := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private theorem witBasis2_Q : witBasis2.Q = 1030189 := by
  simp [witBasis2, RNSBasis.Q, Fin.prod_univ_two]

private theorem witBasis3_init_Q : witBasis3.init.Q = 1030189 := by
  simp [witBasis3, RNSBasis.init, RNSBasis.Q, Fin.prod_univ_two]

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => if ω r then 1 else -1

private noncomputable def witCoinRlkLaw (k : ℕ) : PMF (Fin k → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin k × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
    Negacyclic.ofCoeffs fun r => if ω (i, r) then 1 else -1

private theorem witCoinPolyLaw_tail_zero :
    witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ r : Fin 2, |p.coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [witCoinPolyLaw, PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun r => by cases h : ω r <;> simp [h]

private theorem witCoinRlkLaw_tail_zero (k : ℕ) :
    (witCoinRlkLaw k).toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
  rw [witCoinRlkLaw, PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact not_not.mpr fun i r => by cases h : ω (i, r) <;> simp [h]

private theorem witExpTail_le :
    Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 33 := by
  have h1 : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  rw [show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(32 : ℝ) by norm_num,
    Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h1

-- Witness 1a (`< 1` sub-Gaussian bound for `rnsBGVEncryptErrorGame`): `k = 2` (`![1009, 1021]`),
-- `d = 2`, `t = 3`, non-constant `m = ![1, 1]`, nonzero secret `s = ![1, -1]`, uniform limb masks,
-- and fair `±1` coin error (`σ = 1, B_e = 7`).
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasis2.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    (rnsBGVEncryptErrorGame 3 witBasis2 s witCoinPolyLaw m).succProbability < 1 := by
  intro s m
  have hQ : 2 * (3 / 2 + 3 * 7) < witBasis2.Q := by
    rw [witBasis2_Q]
    decide
  have hle := succProbability_rnsBGVEncryptErrorGame_le_of_subgaussian (B_e := 7) witBasis2 s
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m hQ
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  rw [NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  have hexp := witExpTail_le
  norm_num at hexp ⊢
  linarith

-- Witness 1b (negative witness for `rnsBGVEncryptErrorGame`): exact probability `1` under wrap
-- shift `((witBasis2.Q / 3 : ℕ) : ℤ) • 1` with random uniform masks and random `±1` coin error.
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasis2.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let e_shift : Negacyclic ℤ 2 := ((witBasis2.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBGVEncryptErrorGame 3 witBasis2 s (witCoinPolyLaw.map (· + e_shift)) m).succProbability =
      1 := by
  have hdvd : ¬ 3 ∣ witBasis2.Q := by
    rw [witBasis2_Q]
    decide
  have hQ : 2 * (3 / 2 + 3 * 1 + witBasis2.Q % 3) < witBasis2.Q := by
    rw [witBasis2_Q]
    decide
  exact succProbability_rnsBGVEncryptErrorGame_shift_eq_one (B_e := 1) witBasis2
    (fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])) witCoinPolyLaw (Negacyclic.ofCoeffs ![1, 1])
    hdvd hQ witCoinPolyLaw_tail_zero

-- Witness 2a (`< 1` sub-Gaussian bound for `rnsBGVMulRelinErrorGame`): `k = 2` (`![1009, 1021]`),
-- `d = 2`, `t = 3`, non-constant `m₁ = ![1, 1]`, `m₂ = ![2, 1]`, uniform masks, fair `±1` coin
-- errors (`σ = 1, B = 7`).
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasis2.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (rnsBGVMulRelinErrorGame 3 witBasis2 s witCoinPolyLaw witCoinPolyLaw (witCoinRlkLaw 2)
      m₁ m₂).succProbability < 1 := by
  intro s m₁ m₂
  have hQ : 2 * rnsMulRelinNoiseBound witBasis2 2 3 (3 / 2 + 3 * 7) (3 / 2 + 3 * 7) 7 <
      witBasis2.Q := by
    rw [witBasis2_Q]
    simp [rnsMulRelinNoiseBound, witBasis2, Fin.sum_univ_two]
  have hle := succProbability_rnsBGVMulRelinErrorGame_le_of_subgaussian
    (B_e1 := 7) (B_e2 := 7) (B_ksk := 7) witBasis2 s
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ hQ
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  have hexp := witExpTail_le
  norm_num at hexp ⊢
  linarith

-- Witness 2b (negative witness for `rnsBGVMulRelinErrorGame`): exact probability `1` under wrap
-- shift on `errLaw₁` with non-constant `m₁ = ![1, 1]`, `m₂ = ![2, 1]`, uniform masks, and random
-- `±1` coin errors.
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasis2.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := ((witBasis2.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBGVMulRelinErrorGame 3 witBasis2 s (witCoinPolyLaw.map (· + e_shift)) witCoinPolyLaw
      (witCoinRlkLaw 2) m₁ m₂).succProbability = 1 := by
  have hm₂ : ((witBasis2.Q % 3 : ℕ) : ZMod 3) •
      (Negacyclic.ofCoeffs ![2, 1] : Negacyclic (ZMod 3) 2) ≠ 0 := by
    rw [witBasis2_Q]
    decide
  have hQ : 2 * (rnsMulRelinNoiseBound witBasis2 2 3 (3 / 2 + 3 * 1) (3 / 2 + 3 * 1) 1 +
      (witBasis2.Q % 3) * (3 / 2 + 3 * 1)) < witBasis2.Q := by
    rw [witBasis2_Q]
    simp [rnsMulRelinNoiseBound, witBasis2, Fin.sum_univ_two]
  exact succProbability_rnsBGVMulRelinErrorGame_shift_eq_one (B_e1 := 1) (B_e2 := 1) (B_ksk := 1)
    witBasis2 (fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])) witCoinPolyLaw witCoinPolyLaw
    (witCoinRlkLaw 2) (Negacyclic.ofCoeffs ![1, 1]) (Negacyclic.ofCoeffs ![2, 1])
    hm₂ hQ witCoinPolyLaw_tail_zero witCoinPolyLaw_tail_zero (witCoinRlkLaw_tail_zero 2)

-- Witness 3a (`< 1` sub-Gaussian bound for `rnsBGVMulModSwitchErrorGame`): `k + 1 = 3`
-- (`![1009, 1021, 1033]`), `d = 2`, `t = 3`, non-constant `m₁ = ![1, 1]`, `m₂ = ![2, 1]`, uniform
-- masks, and fair `±1` coin secret/errors (`σ = 1, B = 7`).
private example :
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (rnsBGVMulModSwitchErrorGame 3 witBasis3 witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw
      (witCoinRlkLaw 3) m₁ m₂).succProbability < 1 := by
  intro m₁ m₂
  have hQ : 2 * ((2 * rnsMulRelinNoiseBound witBasis3 2 3 (3 / 2 + 3 * 7) (3 / 2 + 3 * 7) 7 +
      witBasis3.q (Fin.last 2) * 3 * (1 + 2 * 7)) / (2 * witBasis3.q (Fin.last 2))) <
      witBasis3.init.Q := by
    rw [witBasis3_init_Q]
    simp [rnsMulRelinNoiseBound, witBasis3, Fin.sum_univ_three]
  have hle := succProbability_rnsBGVMulModSwitchErrorGame_le_of_subgaussian
    (B_s := 7) (B_e1 := 7) (B_e2 := 7) (B_ksk := 7) witBasis3 (by decide)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ hQ
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hexp := witExpTail_le
  norm_num at hexp ⊢
  linarith

-- Witness 3b (negative witness for `rnsBGVMulModSwitchErrorGame`): exact probability `1` under
-- wrap shift on `errLaw₁` over `![1009, 1021, 1033]` with non-constant `m₁ = ![1, 1]`,
-- `m₂ = ![2, 1]`, uniform masks, and random `±1` coin secret/errors.
private example :
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := ((witBasis3.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBGVMulModSwitchErrorGame 3 witBasis3 witCoinPolyLaw (witCoinPolyLaw.map (· + e_shift))
      witCoinPolyLaw (witCoinRlkLaw 3) m₁ m₂).succProbability = 1 := by
  have hQ3 : witBasis3.Q = 1064185237 := by
    simp [witBasis3, RNSBasis.Q, Fin.prod_univ_three]
  have hm₂ : ((witBasis3.Q % 3 : ℕ) : ZMod 3) •
      (Negacyclic.ofCoeffs ![2, 1] : Negacyclic (ZMod 3) 2) ≠ 0 := by
    rw [hQ3]
    decide
  have hQ : 2 * ((2 * (rnsMulRelinNoiseBound witBasis3 2 3 (3 / 2 + 3 * 1) (3 / 2 + 3 * 1) 1 +
      (witBasis3.Q % 3) * (3 / 2 + 3 * 1)) +
      witBasis3.q (Fin.last 2) * 3 * (1 + 2 * 1)) / (2 * witBasis3.q (Fin.last 2))) <
      witBasis3.init.Q := by
    rw [witBasis3_init_Q, hQ3]
    simp [rnsMulRelinNoiseBound, witBasis3, Fin.sum_univ_three]
  exact succProbability_rnsBGVMulModSwitchErrorGame_shift_eq_one
    (B_s := 1) (B_e1 := 1) (B_e2 := 1) (B_ksk := 1) witBasis3 (by decide) witCoinPolyLaw
    witCoinPolyLaw witCoinPolyLaw (witCoinRlkLaw 3) (Negacyclic.ofCoeffs ![1, 1])
    (Negacyclic.ofCoeffs ![2, 1]) hm₂ hQ witCoinPolyLaw_tail_zero
    witCoinPolyLaw_tail_zero witCoinPolyLaw_tail_zero (witCoinRlkLaw_tail_zero 3)

end Cslib.Crypto.RLWE.BGV
