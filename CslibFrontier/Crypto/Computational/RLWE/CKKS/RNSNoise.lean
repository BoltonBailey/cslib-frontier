/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RNS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Approximate Decoding-Error Games and Sub-Gaussian Bounds for Full-RNS CKKS

Extends `CslibFrontier/Crypto/Computational/RLWE/CKKS/RNS.lean` with probabilistic approximate
decoding-error games, tail union bounds, independent sub-Gaussian coefficient bounds, and exact
`= 1` target-mismatch theorems for prime-dropping rescaling and combined multiplication,
relinearization, and rescaling over an `RNSBasis` (background: [CheonKimKimSong2017],
[BajardEynardHasanZucca2017], [HaleviPolyakovShoup2019], [Hoeffding1963], [Vershynin2018]):

1. **RNS relinearization-key distribution** (`rnsCKKSRelinKeyLaw`): samples uniform limb masks and
   an integer error family `e_k ← rlkErrLaw`, forming an unscaled RNS relinearization key via
   `Cslib.Crypto.RLWE.rnsRelinKeyOfErr` for any `RNSBasis k`.
2. **Prime-dropping rescaling error game** (`ckksRNSRescaleDecodeErrorGame`,
   `succProbability_ckksRNSRescaleDecodeErrorGame_zero`,
   `succProbability_ckksRNSRescaleDecodeErrorGame_le`,
   `succProbability_ckksRNSRescaleDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRNSRescaleDecodeErrorGame_eq_one`): samples integer secret `s ← secretLaw`,
   uniform limb mask `a`, and integer error `e ← errLaw`, runs `rnsRescale` from `B` to `B.init`,
   decodes at scale `Δ / B.q (Fin.last k)`, and checks whether any slot error exceeds `ε_target`.
3. **Multiplication-relinearization-rescaling error game** (`ckksRNSMulRescaleDecodeErrorGame`,
   `succProbability_ckksRNSMulRescaleDecodeErrorGame_zero`,
   `succProbability_ckksRNSMulRescaleDecodeErrorGame_le`,
   `succProbability_ckksRNSMulRescaleDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRNSMulRescaleDecodeErrorGame_eq_one`): samples `s`,
   `rlk ← rnsCKKSRelinKeyLaw B s rlkErrLaw`, uniform masks `a₁, a₂`, and errors `(e₁, e₂)`, runs
   `rnsMulRescale` from `B` to `B.init`, decodes at scale `Δ₁ * Δ₂ / B.q (Fin.last k)`, bounds
   failure by the four `ℓ_∞` tails (paying `(k + 1) * d` coefficients for `rlkErrLaw`), and proves
   exact probability `1` failure under a supported target mismatch exceeding the error envelope.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/CKKS/RNS.lean` (deterministic worst-case
  phase and canonical-embedding error bounds),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/RNSNoise.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/BGV/RNSNoise.lean` (exact full-RNS decoding-error
  games), and `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean` (approximate
  bootstrapping error game).
* Reuses `Cslib.Crypto.RLWE.toOuterMeasure_polyOfCoeffLaw_le` and
  `Cslib.Crypto.RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le` (`ι := Fin (k + 1)`) from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`, together with
  `Game.succProbability_le_of_toOuterMeasure_true_le` and
  `Game.succProbability_eq_one_of_toOuterMeasure_false_zero` from
  `CslibFrontier/Crypto/Game/Eval.lean`.
* Sub-Gaussian bounds carry no positivity hypothesis on `σ : ℝ≥0`: at `σ = 0`, Lean's division by
  zero yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* Worst-case `ℓ_∞` noise propagation feeds the deterministic bounds of
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/RNS.lean` on the clean event. Variance/CLT
  analysis, hybrid key switching with special primes, lazy rescaling, and computational security
  reductions are out of scope. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.rnsCKKSRelinKeyLaw`: sampling distribution of an unscaled RNS
  relinearization key via `RLWE.rnsRelinKeyOfErr`.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSRescaleDecodeErrorGame`: approximate decoding-error game for
  `rnsRescale` from `B : RNSBasis (k + 1)` to `B.init`.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSMulRescaleDecodeErrorGame`: approximate decoding-error game for
  `rnsMulRescale` from `B : RNSBasis (k + 1)` to `B.init`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSRescaleDecodeErrorGame_zero`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSRescaleDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSRescaleDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSRescaleDecodeErrorGame_eq_one`: zero-slot,
  two-tail union, sub-Gaussian, and exact `= 1` target-mismatch theorems for
  `ckksRNSRescaleDecodeErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSMulRescaleDecodeErrorGame_zero`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSMulRescaleDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSMulRescaleDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRNSMulRescaleDecodeErrorGame_eq_one`: zero-slot,
  four-tail union, sub-Gaussian, and exact `= 1` target-mismatch theorems for
  `ckksRNSMulRescaleDecodeErrorGame`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Relinearization-Key Law and Approximate Decoding-Error Games -/

/-- Distribution of an unscaled RNS relinearization key over `B : RNSBasis k` under integer secret
`s`: pairs uniform limb masks with an integer error family `e_k ← rlkErrLaw` via
`RLWE.rnsRelinKeyOfErr`. -/
@[expose] noncomputable def rnsCKKSRelinKeyLaw {k d : ℕ} (B : RNSBasis k)
    (s : Negacyclic ℤ d) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) :
    PMF (Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) :=
  letI : ∀ j, NeZero (B.q j) := fun j => ⟨B.q_ne_zero j⟩
  (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind fun a_rlk =>
    rlkErrLaw.map fun e_k => rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k

open Classical in
/-- Approximate decoding-error game for `rnsRescale` from `B : RNSBasis (k + 1)` to `B.init`:
samples integer secret `s ← secretLaw`, uniform limb mask `a`, and integer error `e ← errLaw`,
rescales `rnsEncrypt B (fun _ => castPoly s) a m_pt e`, decodes at scale
`Δ / B.q (Fin.last k)`, and returns `true` iff some slot deviates from `z` by strictly more than
`ε_target`. -/
@[expose] noncomputable def ckksRNSRescaleDecodeErrorGame {k m : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_pt : Negacyclic ℤ (2 ^ m))
    (Δ : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  let Δ_out := Δ / (B.q (Fin.last k) : ℝ)
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) (2 ^ m))).bind fun a =>
      errLaw.map fun e =>
        let rct := rnsEncrypt B (fun _ => castPoly s) a m_pt e
        let dec := rnsDecrypt (pow_ne_zero m two_ne_zero) B.init Δ_out
          (fun _ => castPoly s) (rnsRescale B rct)
        decide (∃ j : Fin (2 ^ m / 2), ε_target < ‖dec j - z j‖)

open Classical in
/-- Approximate decoding-error game for `rnsMulRescale` from `B : RNSBasis (k + 1)` to `B.init`:
samples integer secret `s ← secretLaw`, `rlk ← rnsCKKSRelinKeyLaw B s rlkErrLaw`, uniform limb
masks `a₁, a₂`, and integer errors `(e₁, e₂)`, runs `rnsMulRescale`, decodes at scale
`Δ₁ * Δ₂ / B.q (Fin.last k)`, and returns `true` iff some slot deviates from `z₁ * z₂` by strictly
more than `ε_target`. -/
@[expose] noncomputable def ckksRNSMulRescaleDecodeErrorGame {k m : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) (Δ₁ Δ₂ : ℝ)
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  let Δ_out := Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)
  secretLaw.bind fun s =>
    (rnsCKKSRelinKeyLaw B s rlkErrLaw).bind fun rlk =>
      (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) (2 ^ m))).bind fun a₁ =>
        (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) (2 ^ m))).bind
          fun a₂ =>
            errLaw₁.bind fun e₁ =>
              errLaw₂.map fun e₂ =>
                let rct₁ := rnsEncrypt B (fun _ => castPoly s) a₁ m₁ e₁
                let rct₂ := rnsEncrypt B (fun _ => castPoly s) a₂ m₂ e₂
                let dec := rnsDecrypt (pow_ne_zero m two_ne_zero) B.init Δ_out
                  (fun _ => castPoly s) (rnsMulRescale B rlk rct₁ rct₂)
                decide (∃ j : Fin (2 ^ m / 2), ε_target < ‖dec j - z₁ j * z₂ j‖)

/-! ### 2. Shared Private Helpers -/

private theorem rnsRescaleNoise_le_of_bound {d B_s : ℕ} {s : Negacyclic ℤ d}
    (hs : ∀ l : Fin d, |s.coeffs l| ≤ (B_s : ℤ)) :
    rnsRescaleNoise s ≤ ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  have hsum : ∑ l : Fin d, |(s.coeffs l : ℝ)| ≤ (d : ℝ) * (B_s : ℝ) := by
    calc ∑ l : Fin d, |(s.coeffs l : ℝ)|
        ≤ ∑ _l : Fin d, (B_s : ℝ) := Finset.sum_le_sum fun l _ => by
          simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hs l)
      _ = (d : ℝ) * (B_s : ℝ) := by simp
  simp only [rnsRescaleNoise]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private theorem rnsMulRescaleError_le_of_secret_bound {k d B_s B_ksk : ℕ}
    (B : RNSBasis (k + 1)) (M₁ M₂ E₁ E₂ : ℝ) {s : Negacyclic ℤ d}
    (hs : ∀ l : Fin d, |s.coeffs l| ≤ (B_s : ℤ)) :
    rnsMulRescaleError B M₁ M₂ E₁ E₂ B_ksk s ≤
      rnsMulRelinError B d M₁ M₂ E₁ E₂ B_ksk / (B.q (Fin.last k) : ℝ) +
        ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  simp only [rnsMulRescaleError]
  linarith [rnsRescaleNoise_le_of_bound hs]

private theorem exists_gt_of_approx_mismatch {ι : Type*} {dec z z_bad : ι → ℂ}
    {ε_target err : ℝ} {j₀ : ι}
    (happrox : ‖dec j₀ - z_bad j₀‖ ≤ err)
    (hmis : ε_target + err < ‖z_bad j₀ - z j₀‖) :
    ∃ j : ι, ε_target < ‖dec j - z j‖ := by
  refine ⟨j₀, ?_⟩
  have htri : ‖z_bad j₀ - z j₀‖ ≤ ‖dec j₀ - z_bad j₀‖ + ‖dec j₀ - z j₀‖ := by
    calc ‖z_bad j₀ - z j₀‖
        = ‖(z_bad j₀ - dec j₀) + (dec j₀ - z j₀)‖ := by ring_nf
      _ ≤ ‖z_bad j₀ - dec j₀‖ + ‖dec j₀ - z j₀‖ := norm_add_le _ _
      _ = ‖dec j₀ - z_bad j₀‖ + ‖dec j₀ - z j₀‖ := by rw [norm_sub_rev]
  linarith

private theorem rnsDecrypt_rnsRescale_approx_le {k m B_s B_e : ℕ} (B : RNSBasis (k + 1))
    {Δ M ε_m : ℝ} (hΔ : 0 < Δ) (s e : Negacyclic ℤ (2 ^ m))
    (a : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) (2 ^ m))
    (m_pt : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hs : ∀ l, |s.coeffs l| ≤ (B_s : ℤ)) (he : ∀ l, |e.coeffs l| ≤ (B_e : ℤ))
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hm_pt : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hnowrap : (Δ / (B.q (Fin.last k) : ℝ)) * M +
      ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let Δ_out := Δ / (B.q (Fin.last k) : ℝ)
    let err := (ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
      ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))
    ‖rnsDecrypt (pow_ne_zero m two_ne_zero) B.init Δ_out (fun _ => castPoly s)
        (rnsRescale B (rnsEncrypt B (fun _ => castPoly s) a m_pt e)) j - z j‖ ≤
      err / Δ_out := by
  intro Δ_out err
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j)
  have hq_pos : (0 : ℝ) < B.q (Fin.last k) := Nat.cast_pos.mpr (B.q_pos (Fin.last k))
  have hΔ_out : 0 < Δ_out := div_pos hΔ hq_pos
  have henc := rnsEncrypt_phase_and_error_le (pow_ne_zero m two_ne_zero) B (fun _ => castPoly s)
    a m_pt e z hm_pt he
  obtain ⟨p', hp', he'⟩ := rnsRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) B s
    (rnsEncrypt B (fun _ => castPoly s) a m_pt e) (m_pt + e) (fun i => (Δ : ℂ) * z i) henc.1 henc.2
  have herr (i : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) p' i - (Δ_out : ℂ) * z i‖ ≤ err := by
    have h1 := (he' i).trans (add_le_add le_rfl (rnsRescaleNoise_le_of_bound hs))
    rw [show (Δ_out : ℂ) * z i = (Δ : ℂ) * z i / (B.q (Fin.last k) : ℂ) by
      simp only [Δ_out]
      push_cast
      ring]
    simpa only [err, Nat.cast_pow, Nat.cast_ofNat] using h1
  exact rnsDecrypt_approx_error_le (pow_ne_zero m two_ne_zero) B.init hΔ_out _ _ p' z hp'
    (fun r => (abs_coeffs_int_le_of_approx hm hΔ_out.le p' z hM herr r).trans_lt hnowrap) herr j

private theorem rnsDecrypt_rnsMulRescale_approx_le {k m B_s B₁ B₂ B_ksk : ℕ}
    (B : RNSBasis (k + 1)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (s e₁ e₂ : Negacyclic ℤ (2 ^ m))
    (a_rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Negacyclic (ZMod (B.q j)) (2 ^ m))
    (e_k : Fin (k + 1) → Negacyclic ℤ (2 ^ m))
    (a₁ a₂ : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) (2 ^ m))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hs : ∀ r, |s.coeffs r| ≤ (B_s : ℤ))
    (hk : ∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ))
    (h1 : ∀ r, |e₁.coeffs r| ≤ (B₁ : ℤ)) (h2 : ∀ r, |e₂.coeffs r| ≤ (B₂ : ℤ))
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) * (M₁ * M₂) +
      (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let Δ_out := Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)
    let err := rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
        (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
      (B.q (Fin.last k) : ℝ) +
      ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))
    ‖rnsDecrypt (pow_ne_zero m two_ne_zero) B.init Δ_out (fun _ => castPoly s)
        (rnsMulRescale B (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k)
          (rnsEncrypt B (fun _ => castPoly s) a₁ m₁ e₁)
          (rnsEncrypt B (fun _ => castPoly s) a₂ m₂ e₂)) j - z₁ j * z₂ j‖ ≤
      err / Δ_out := by
  intro Δ_out err
  have hq_pos : (0 : ℝ) < B.q (Fin.last k) := Nat.cast_pos.mpr (B.q_pos (Fin.last k))
  have hΔ_out : 0 < Δ_out := by positivity
  have henc₁ := rnsEncrypt_phase_and_error_le (pow_ne_zero m two_ne_zero) B (fun _ => castPoly s)
    a₁ m₁ e₁ z₁ hm₁ h1
  have henc₂ := rnsEncrypt_phase_and_error_le (pow_ne_zero m two_ne_zero) B (fun _ => castPoly s)
    a₂ m₂ e₂ z₂ hm₂ h2
  have herr_le := rnsMulRescaleError_le_of_secret_bound B (Δ₁ * M₁) (Δ₂ * M₂)
    (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) (B_ksk := B_ksk) hs
  simp only [Nat.cast_pow, Nat.cast_ofNat] at herr_le
  have hdec := rnsDecrypt_rnsMulRescale B s (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k)
    e_k (isRNSRelinKey_rnsRelinKeyOfErr B _ a_rlk e_k) hk
    (rnsEncrypt B (fun _ => castPoly s) a₁ m₁ e₁)
    (rnsEncrypt B (fun _ => castPoly s) a₂ m₂ e₂) (m₁ + e₁) (m₂ + e₂) z₁ z₂ hΔ₁ hΔ₂
    henc₁.1 henc₂.1 hM₁ hM₂ (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using henc₁.2)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using henc₂.2)
    (lt_of_le_of_lt (add_le_add le_rfl herr_le) hnowrap) j
  exact hdec.trans (div_le_div_of_nonneg_right herr_le hΔ_out.le)

private theorem toOuterMeasure_rnsCKKSRescale_bind_le {k d : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw : PMF (Negacyclic ℤ d)) (B_s B_e : ℕ) (ev : Set Bool) (δ_s δ_e : ℝ≥0)
    (pred : Negacyclic ℤ d → (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) →
      Negacyclic ℤ d → Bool)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} ≤ δ_e)
    (hgood : ∀ s a e, (∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)) →
      (∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)) → pred s a e ∉ ev) :
    letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    (secretLaw.bind fun s =>
      (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a =>
        errLaw.map fun e => pred s a e).toOuterMeasure ev ≤ ((δ_s + δ_e : ℝ≥0) : ℝ≥0∞) := by
  have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  simp only [← PMF.bind_pure_comp, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev (δ_e : ℝ≥0∞) fun s _ hsg =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_bind_le_add errLaw _ {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)} ev 0
        fun e _ heg => by
          have hnot := hgood s a e (not_not.mp hsg) (not_not.mp heg)
          simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot,
            le_rfl]).trans (by simpa only [add_zero] using he)).trans (add_le_add hs le_rfl)

private theorem toOuterMeasure_rnsCKKSMulRescale_bind_le {k d : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ d))
    (B_s B₁ B₂ B_ksk : ℕ) (ev : Set Bool) (δ_s δ₁ δ₂ δ_k : ℝ≥0)
    (pred : Negacyclic ℤ d →
      (Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j)) →
      (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) →
      (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) →
      Negacyclic ℤ d → Negacyclic ℤ d → Bool)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k)
    (hgood : ∀ s a_rlk e_k a₁ a₂ e₁ e₂,
      (∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)) →
      (∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ)) →
      (∀ r : Fin d, |e₁.coeffs r| ≤ (B₁ : ℤ)) →
      (∀ r : Fin d, |e₂.coeffs r| ≤ (B₂ : ℤ)) →
      pred s (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k) a₁ a₂ e₁ e₂ ∉ ev) :
    letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    (secretLaw.bind fun s =>
      (rnsCKKSRelinKeyLaw B s rlkErrLaw).bind fun rlk =>
        (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
          (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
            errLaw₁.bind fun e₁ =>
              errLaw₂.map fun e₂ => pred s rlk a₁ a₂ e₁ e₂).toOuterMeasure ev ≤
      ((δ_s + δ₁ + δ₂ + δ_k : ℝ≥0) : ℝ≥0∞) := by
  have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  simp only [rnsCKKSRelinKeyLaw, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def,
    PMF.pure_bind, ENNReal.coe_add]
  have hreord : ((δ_s : ℝ≥0∞) + ((δ_k : ℝ≥0∞) + ((δ₁ : ℝ≥0∞) + δ₂))) =
      δ_s + δ₁ + δ₂ + δ_k := by ac_rfl
  rw [← hreord]
  have hstep2 (s : Negacyclic ℤ d)
      (a_rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Negacyclic (ZMod (B.q j)) d)
      (e_k : Fin (k + 1) → Negacyclic ℤ d)
      (a₁ a₂ : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) (e₁ : Negacyclic ℤ d)
      (hsg : ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ))
      (hk : ∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ))
      (h1 : ∀ r : Fin d, |e₁.coeffs r| ≤ (B₁ : ℤ)) :
      (errLaw₂.bind fun e₂ =>
        PMF.pure (pred s (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k)
          a₁ a₂ e₁ e₂)).toOuterMeasure ev ≤ (δ₂ : ℝ≥0∞) := by
    refine (PMF.toOuterMeasure_bind_le_add errLaw₂ _
      {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B₂ : ℤ)} ev 0 fun e₂ _ h2 => ?_).trans
      (by simpa only [add_zero] using hv₂)
    have hnot := hgood s a_rlk e_k a₁ a₂ e₁ e₂ hsg hk h1 (not_not.mp h2)
    simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]
  have hstep1 (s : Negacyclic ℤ d)
      (a_rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Negacyclic (ZMod (B.q j)) d)
      (e_k : Fin (k + 1) → Negacyclic ℤ d)
      (a₁ a₂ : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)
      (hsg : ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ))
      (hk : ∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ)) :
      (errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
        PMF.pure (pred s (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k)
          a₁ a₂ e₁ e₂)).toOuterMeasure ev ≤ (δ₁ : ℝ≥0∞) + δ₂ :=
    (PMF.toOuterMeasure_bind_le_add errLaw₁ _
      {e | ¬ ∀ r : Fin d, |e.coeffs r| ≤ (B₁ : ℤ)} ev (δ₂ : ℝ≥0∞)
      fun e₁ _ h1 => hstep2 s a_rlk e_k a₁ a₂ e₁ hsg hk (not_not.mp h1)).trans
      (add_le_add hv₁ le_rfl)
  have hstepk (s : Negacyclic ℤ d)
      (a_rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Negacyclic (ZMod (B.q j)) d)
      (hsg : ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)) :
      (rlkErrLaw.bind fun e_k =>
        (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
        (PMF.uniformOfFintype (∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
        errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
        PMF.pure (pred s (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k)
          a₁ a₂ e₁ e₂)).toOuterMeasure ev ≤ (δ_k : ℝ≥0∞) + ((δ₁ : ℝ≥0∞) + δ₂) :=
    (PMF.toOuterMeasure_bind_le_add rlkErrLaw _
      {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ev ((δ₁ : ℝ≥0∞) + δ₂) fun e_k _ hk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      hstep1 s a_rlk e_k a₁ a₂ hsg (not_not.mp hk)).trans (add_le_add hek le_rfl)
  exact (PMF.toOuterMeasure_bind_le_add secretLaw _
    {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ev ((δ_k : ℝ≥0∞) + ((δ₁ : ℝ≥0∞) + δ₂))
    fun s _ hsg => PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk =>
      hstepk s a_rlk (not_not.mp hsg)).trans (add_le_add hs le_rfl)

/-! ### 3. Prime-Dropping Rescaling Error Bounds -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksRNSRescaleDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_ckksRNSRescaleDecodeErrorGame_zero {k : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw : PMF (Negacyclic ℤ (2 ^ 0))) (m_pt : Negacyclic ℤ (2 ^ 0))
    (Δ : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksRNSRescaleDecodeErrorGame B secretLaw errLaw m_pt Δ z ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksRNSRescaleDecodeErrorGame, Game.succProbability, hfalse, decide_false,
    ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, ENNReal.toNNReal_zero]

/-- Two-tail union bound for `ckksRNSRescaleDecodeErrorGame`: if the worst-case rescaled
approximate decryption error fits within `ε_target` and `B.init.Q / 2`, then failure probability is
at most `δ_s + δ_e`. -/
theorem succProbability_ckksRNSRescaleDecodeErrorGame_le {k m B_s B_e : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_pt : Negacyclic ℤ (2 ^ m))
    {Δ M ε_m ε_target : ℝ} (hΔ : 0 < Δ) (z : Fin (2 ^ m / 2) → ℂ)
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hm_pt : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hnowrap : (Δ / (B.q (Fin.last k) : ℝ)) * M +
      ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hε : ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ / (B.q (Fin.last k) : ℝ)) ≤ ε_target)
    (δ_s δ_e : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_e : ℤ)} ≤ δ_e) :
    (ckksRNSRescaleDecodeErrorGame B secretLaw errLaw m_pt Δ z ε_target).succProbability ≤
      δ_s + δ_e := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_rnsCKKSRescale_bind_le B secretLaw errLaw B_s B_e {true} δ_s δ_e _ hs he
    fun s a e hsg heg => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  intro j
  exact (rnsDecrypt_rnsRescale_approx_le B hΔ s e a m_pt z hsg heg hM hm_pt hnowrap j).trans hε

/-- Sub-Gaussian tail bound for `ckksRNSRescaleDecodeErrorGame`: when `s, e` draw independent
sub-Gaussian integer coefficients with variance proxies `σ_s ^ 2, σ_e ^ 2`, failure probability is
at most the sum of the two `2 ^ m`-coefficient exponential tails. -/
theorem succProbability_ckksRNSRescaleDecodeErrorGame_le_of_subgaussian
    {k m B_s B_e : ℕ} {Ω_s Ω_e : Type*} [Finite Ω_s] [Finite Ω_e]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (B : RNSBasis (k + 1))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_e : Fin (2 ^ m) → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_s : ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub_e : ∀ r, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e r).toMeasure)
    (m_pt : Negacyclic ℤ (2 ^ m)) {Δ M ε_m ε_target : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (hM : ∀ j, ‖z j‖ ≤ M)
    (hm_pt : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hnowrap : (Δ / (B.q (Fin.last k) : ℝ)) * M +
      ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hε : ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ / (B.q (Fin.last k) : ℝ)) ≤ ε_target) :
    (ckksRNSRescaleDecodeErrorGame B
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun r => val_e (ω r))
      m_pt Δ z ε_target).succProbability ≤
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) :=
  succProbability_ckksRNSRescaleDecodeErrorGame_le B _ _ m_pt hΔ z hM hm_pt hnowrap hε _ _
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)

/-- Exact `= 1` target-mismatch theorem for `ckksRNSRescaleDecodeErrorGame`: if `m_pt` encodes
`z_bad` within `ε_m` and some slot `j₀` separates `z_bad j₀` from `z j₀` by strictly more than
`ε_target` plus the worst-case rescaled decryption error, then failure probability is `1`. -/
theorem succProbability_ckksRNSRescaleDecodeErrorGame_eq_one {k m B_s B_e : ℕ}
    (B : RNSBasis (k + 1)) (secretLaw errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (m_pt : Negacyclic ℤ (2 ^ m)) {Δ M ε_m ε_target : ℝ} (hΔ : 0 < Δ)
    (z z_bad : Fin (2 ^ m / 2) → ℂ) (j₀ : Fin (2 ^ m / 2))
    (hM : ∀ j, ‖z_bad j‖ ≤ M)
    (hm_pt : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m_pt j - (Δ : ℂ) * z_bad j‖ ≤ ε_m)
    (hnowrap : (Δ / (B.q (Fin.last k) : ℝ)) * M +
      ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hmis : ε_target + ((ε_m + (2 ^ m : ℝ) * (B_e : ℝ)) / (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ / (B.q (Fin.last k) : ℝ)) < ‖z_bad j₀ - z j₀‖)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r, |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (he : errLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_e : ℤ)} ≤ 0) :
    (ckksRNSRescaleDecodeErrorGame B secretLaw errLaw m_pt Δ z ε_target).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_rnsCKKSRescale_bind_le B secretLaw errLaw B_s B_e {false} 0 0 _ hs he
    fun s a e hsg heg => ?_).trans (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact exists_gt_of_approx_mismatch
    (rnsDecrypt_rnsRescale_approx_le B hΔ s e a m_pt z_bad hsg heg hM hm_pt hnowrap j₀) hmis

/-! ### 4. Multiplication, Relinearization, and Rescaling Error Bounds -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksRNSMulRescaleDecodeErrorGame` fails with
probability `0`. -/
theorem succProbability_ckksRNSMulRescaleDecodeErrorGame_zero {k : ℕ} (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ (2 ^ 0)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ 0)) (Δ₁ Δ₂ : ℝ)
    (z₁ z₂ : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksRNSMulRescaleDecodeErrorGame B secretLaw errLaw₁ errLaw₂ rlkErrLaw
      m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksRNSMulRescaleDecodeErrorGame, Game.succProbability, hfalse, decide_false,
    ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, ENNReal.toNNReal_zero]

/-- Four-tail union bound for `ckksRNSMulRescaleDecodeErrorGame`: if the worst-case
multiply-relinearize-rescale decryption error fits within `ε_target` and `B.init.Q / 2`, then
failure probability is at most `δ_s + δ₁ + δ₂ + δ_k`. -/
theorem succProbability_ckksRNSMulRescaleDecodeErrorGame_le {k m B_s B₁ B₂ B_ksk : ℕ}
    (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) * (M₁ * M₂) +
      (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hε : (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) ≤ ε_target)
    (δ_s δ₁ δ₂ δ_k : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k) :
    (ckksRNSMulRescaleDecodeErrorGame B secretLaw errLaw₁ errLaw₂ rlkErrLaw
      m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability ≤ δ_s + δ₁ + δ₂ + δ_k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_rnsCKKSMulRescale_bind_le B secretLaw errLaw₁ errLaw₂ rlkErrLaw
    B_s B₁ B₂ B_ksk {true} δ_s δ₁ δ₂ δ_k _ hs hv₁ hv₂ hek
    fun s a_rlk e_k a₁ a₂ e₁ e₂ hsg hk h1 h2 => ?_
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  intro j
  exact (rnsDecrypt_rnsMulRescale_approx_le B hΔ₁ hΔ₂ s e₁ e₂ a_rlk e_k a₁ a₂ m₁ m₂ z₁ z₂
    hsg hk h1 h2 hM₁ hM₂ hm₁ hm₂ hnowrap j).trans hε

/-- Sub-Gaussian tail bound for `ckksRNSMulRescaleDecodeErrorGame`: when `s, e₁, e₂, e_k` draw
independent sub-Gaussian integer coefficients with variance proxies
`σ_s ^ 2, σ₁ ^ 2, σ₂ ^ 2, σ_k ^ 2`, failure probability is at most the sum of the four exponential
tails (`2 ^ m`, `2 ^ m`, `2 ^ m`, and `(k + 1) * 2 ^ m` for the `k + 1` limbs of `B`). -/
theorem succProbability_ckksRNSMulRescaleDecodeErrorGame_le_of_subgaussian
    {k m B_s B₁ B₂ B_ksk : ℕ} {Ω_s Ω₁ Ω₂ Ω_k : Type*}
    [Finite Ω_s] [Finite Ω₁] [Finite Ω₂] [Finite Ω_k]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [MeasurableSpace Ω_k] [MeasurableSingletonClass Ω_k]
    (B : RNSBasis (k + 1))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ₁ : Fin (2 ^ m) → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin (2 ^ m) → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (μ_k : Fin (k + 1) × Fin (2 ^ m) → PMF Ω_k) (val_k : Ω_k → ℤ) (σ_k : ℝ≥0)
    (hsub_s : ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub₁ : ∀ r, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (hsub_k : ∀ p, HasSubgaussianMGF (fun x => (val_k x : ℝ)) (σ_k ^ 2) (μ_k p).toMeasure)
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ ε₂)
    (hnowrap : (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) * (M₁ * M₂) +
      (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hε : (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) ≤ ε_target) :
    (ckksRNSMulRescaleDecodeErrorGame B
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
      ((Probability.PMF.pi μ_k).map fun ω i => Negacyclic.ofCoeffs fun r => val_k (ω (i, r)))
      m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability ≤
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
      Real.toNNReal ((((k + 1) * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_k : ℝ) ^ 2)))) :=
  succProbability_ckksRNSMulRescaleDecodeErrorGame_le B _ _ _ _ m₁ m₂ hΔ₁ hΔ₂ z₁ z₂
    hM₁ hM₂ hm₁ hm₂ hnowrap hε _ _ _ _
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)
    (by
      simpa only [Fintype.card_fin] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin (k + 1)) μ_k val_k σ_k B_ksk hsub_k)

/-- Exact `= 1` target-mismatch theorem for `ckksRNSMulRescaleDecodeErrorGame`: if `m₁, m₂`
encode `z₁_bad, z₂_bad` within `ε₁, ε₂` and some slot `j₀` separates `z₁_bad j₀ * z₂_bad j₀` from
`z₁ j₀ * z₂ j₀` by strictly more than `ε_target` plus the worst-case decryption error, then
failure probability is `1`. -/
theorem succProbability_ckksRNSMulRescaleDecodeErrorGame_eq_one {k m B_s B₁ B₂ B_ksk : ℕ}
    (B : RNSBasis (k + 1))
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : PMF (Fin (k + 1) → Negacyclic ℤ (2 ^ m)))
    (m₁ m₂ : Negacyclic ℤ (2 ^ m)) {Δ₁ Δ₂ M₁ M₂ ε₁ ε₂ ε_target : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (z₁ z₂ z₁_bad z₂_bad : Fin (2 ^ m / 2) → ℂ)
    (j₀ : Fin (2 ^ m / 2)) (hM₁ : ∀ j, ‖z₁_bad j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂_bad j‖ ≤ M₂)
    (hm₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₁ j - (Δ₁ : ℂ) * z₁_bad j‖ ≤ ε₁)
    (hm₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) m₂ j - (Δ₂ : ℂ) * z₂_bad j‖ ≤ ε₂)
    (hnowrap : (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) * (M₁ * M₂) +
      (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) < (B.init.Q : ℝ) / 2)
    (hmis : ε_target + (rnsMulRelinError B (2 ^ m) (Δ₁ * M₁) (Δ₂ * M₂)
          (ε₁ + (2 ^ m : ℝ) * (B₁ : ℝ)) (ε₂ + (2 ^ m : ℝ) * (B₂ : ℝ)) B_ksk /
        (B.q (Fin.last k) : ℝ) +
        ((2 ^ m : ℝ) / 2) * (1 + (2 ^ m : ℝ) * (B_s : ℝ))) /
      (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) < ‖z₁_bad j₀ * z₂_bad j₀ - z₁ j₀ * z₂ j₀‖)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r, |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (hv₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₁ : ℤ)} ≤ 0)
    (hv₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₂ : ℤ)} ≤ 0)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    (ckksRNSMulRescaleDecodeErrorGame B secretLaw errLaw₁ errLaw₂ rlkErrLaw
      m₁ m₂ Δ₁ Δ₂ z₁ z₂ ε_target).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_rnsCKKSMulRescale_bind_le B secretLaw errLaw₁ errLaw₂ rlkErrLaw
    B_s B₁ B₂ B_ksk {false} 0 0 0 0 _ hs hv₁ hv₂ hek
    fun s a_rlk e_k a₁ a₂ e₁ e₂ hsg hk h1 h2 => ?_).trans (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact exists_gt_of_approx_mismatch (z_bad := fun j => z₁_bad j * z₂_bad j)
    (rnsDecrypt_rnsMulRescale_approx_le B hΔ₁ hΔ₂ s e₁ e₂ a_rlk e_k a₁ a₂ m₁ m₂ z₁_bad z₂_bad
      hsg hk h1 h2 hM₁ hM₂ hm₁ hm₂ hnowrap j₀) hmis

/-! ### 5. Non-Degenerate Concrete Witnesses (`m = 2`, `d = 4`, `k = 1`, `B = [1000003, 100033]`) -/

private def witCKKSBasis : RNSBasis 2 where
  q := ![1000003, 100033]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private noncomputable def witCoinPoly4 : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun r => if ω r then (1 : ℤ) else -1

private noncomputable def witCoinRlk2 : PMF (Fin 2 → Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun r => if ω (i, r) then (1 : ℤ) else -1

private theorem witCoinPoly4_tail_zero :
    witCoinPoly4.toOuterMeasure {p | ¬ ∀ r : Fin (2 ^ 2), |p.coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [witCoinPoly4, PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun r => by cases h : ω r <;> simp [h]

private theorem witCoinRlk2_tail_zero :
    witCoinRlk2.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
  rw [witCoinRlk2, PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact not_not.mpr fun i r => by cases h : ω (i, r) <;> simp [h]

private theorem witTail4_lt_fifth :
    Real.toNNReal (((2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < (1 / 5 : ℝ≥0) := by
  have hexp : (81 : ℝ) ≤ Real.exp 8 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : (3 : ℝ) ^ 4 ≤ (Real.exp 2) ^ 4 := by gcongr
    rw [← Real.exp_natCast_mul] at h4
    norm_num at h4 ⊢
    exact h4
  have hlt : (4 : ℝ) * (2 * Real.exp (-8)) < 1 / 5 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 8)⁻¹ ≤ (81 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
    linarith
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
  norm_num at hlt ⊢
  exact hlt

private theorem witCKKSBasis_vals :
    witCKKSBasis.q (Fin.last 1) = 100033 ∧ witCKKSBasis.init.Q = 1000003 ∧
      ∑ i : Fin 2, witCKKSBasis.q i / 2 = 550017 := by
  refine ⟨by decide, by decide, by decide⟩

private abbrev witSlot0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
private abbrev witSlot1 : Fin (2 ^ 2 / 2) := ⟨1, by decide⟩

-- Witness 1a (`< 1` sub-Gaussian bound for `ckksRNSRescaleDecodeErrorGame`): `m = 2` (`d = 4`,
-- 2 complex slots), `B = [1000003, 100033]`, `Δ = 200 * 100033`, `z = ![1, -1]`, `ε_target = 1/4`
-- (`ε_target < ‖z j‖ = 1`), fair `±1` coin secret and error (`σ = 1, B = 3`).
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -1
    let m_pt := encode (m := 2) (by decide) (200 * 100033) z
    (1 / 4 : ℝ) < ‖z witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z witSlot1‖ ∧
      (ckksRNSRescaleDecodeErrorGame witCKKSBasis witCoinPoly4 witCoinPoly4 m_pt
        (200 * 100033) z (1 / 4)).succProbability < 1 := by
  intro z m_pt
  obtain ⟨hql, hQi, -⟩ := witCKKSBasis_vals
  have hM : ∀ j, ‖z j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z]
    split_ifs <;> norm_num
  have hnowrap : ((200 * 100033 : ℝ) / (witCKKSBasis.q (Fin.last 1) : ℝ)) * 1 +
      ((2 + (2 ^ 2 : ℝ) * (3 : ℝ)) / (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (3 : ℝ))) < (witCKKSBasis.init.Q : ℝ) / 2 := by
    rw [hql, hQi]
    norm_num
  have hε : ((2 + (2 ^ 2 : ℝ) * (3 : ℝ)) / (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (3 : ℝ))) /
      ((200 * 100033 : ℝ) / (witCKKSBasis.q (Fin.last 1) : ℝ)) ≤ (1 / 4 : ℝ) := by
    rw [hql]
    norm_num
  have hle := succProbability_ckksRNSRescaleDecodeErrorGame_le_of_subgaussian
    (B_s := 3) (B_e := 3) (ε_m := 2) witCKKSBasis
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m_pt (by norm_num) z hM
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z j).trans
      (by norm_num))
    hnowrap hε
  refine ⟨by norm_num [z, witSlot0], by norm_num [z, witSlot1], hle.trans_lt ?_⟩
  calc _ < (1 / 5 : ℝ≥0) + 1 / 5 := add_lt_add witTail4_lt_fifth witTail4_lt_fifth
    _ < 1 := by norm_num

-- Witness 1b (negative witness for `ckksRNSRescaleDecodeErrorGame`): exact probability `1` under
-- opposite target `z_bad = ![-1, 1]` vs `z = ![1, -1]` with `ε_target = 1/4 < ‖z j‖`.
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -1
    let z_bad : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then -1 else 1
    let m_pt := encode (m := 2) (by decide) (200 * 100033) z_bad
    (1 / 4 : ℝ) < ‖z witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z witSlot1‖ ∧
      (ckksRNSRescaleDecodeErrorGame witCKKSBasis witCoinPoly4 witCoinPoly4 m_pt
        (200 * 100033) z (1 / 4)).succProbability = 1 := by
  intro z z_bad m_pt
  obtain ⟨hql, hQi, -⟩ := witCKKSBasis_vals
  have hM : ∀ j, ‖z_bad j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z_bad]
    split_ifs <;> norm_num
  have hnowrap : ((200 * 100033 : ℝ) / (witCKKSBasis.q (Fin.last 1) : ℝ)) * 1 +
      ((2 + (2 ^ 2 : ℝ) * (1 : ℝ)) / (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (1 : ℝ))) < (witCKKSBasis.init.Q : ℝ) / 2 := by
    rw [hql, hQi]
    norm_num
  have hmis : (1 / 4 : ℝ) + ((2 + (2 ^ 2 : ℝ) * (1 : ℝ)) / (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (1 : ℝ))) /
      ((200 * 100033 : ℝ) / (witCKKSBasis.q (Fin.last 1) : ℝ)) <
      ‖z_bad witSlot0 - z witSlot0‖ := by
    rw [hql]
    simp [z, z_bad, witSlot0]
    norm_num
  exact ⟨by norm_num [z, witSlot0], by norm_num [z, witSlot1],
    succProbability_ckksRNSRescaleDecodeErrorGame_eq_one (B_s := 1) (B_e := 1) (ε_m := 2)
      witCKKSBasis witCoinPoly4 witCoinPoly4 m_pt (by norm_num) z z_bad witSlot0 hM
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z_bad j).trans
        (by norm_num))
      (by simpa only [Nat.cast_one] using hnowrap) (by simpa only [Nat.cast_one] using hmis)
      witCoinPoly4_tail_zero witCoinPoly4_tail_zero⟩

-- Witness 2a (`< 1` sub-Gaussian bound for `ckksRNSMulRescaleDecodeErrorGame`): `m = 2` (`d = 4`),
-- `B = [1000003, 100033]`, `Δ₁ = Δ₂ = 100033`, distinct `z₁ = ![1, -1]`, `z₂ = ![1/2, 1]`,
-- `ε_target = 1/4 < 1/2 ≤ ‖z₁ j * z₂ j‖`, fair `±1` coin secret/errors (`σ = 1, B = 3`).
private example :
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -1
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) 100033 z₁
    let m₂ := encode (m := 2) (by decide) 100033 z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 * z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 * z₂ witSlot1‖ ∧
      (ckksRNSMulRescaleDecodeErrorGame witCKKSBasis witCoinPoly4 witCoinPoly4 witCoinPoly4
        witCoinRlk2 m₁ m₂ 100033 100033 z₁ z₂ (1 / 4)).succProbability < 1 := by
  intro z₁ z₂ m₁ m₂
  obtain ⟨hql, hQi, hsum⟩ := witCKKSBasis_vals
  have hM₁ : ∀ j, ‖z₁ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₁]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have hnowrap : ((100033 : ℝ) * 100033 / (witCKKSBasis.q (Fin.last 1) : ℝ)) * (1 * 1) +
      (rnsMulRelinError witCKKSBasis (2 ^ 2) (100033 * 1) (100033 * 1)
          (2 + (2 ^ 2 : ℝ) * (3 : ℝ)) (2 + (2 ^ 2 : ℝ) * (3 : ℝ)) 3 /
        (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (3 : ℝ))) < (witCKKSBasis.init.Q : ℝ) / 2 := by
    simp only [rnsMulRelinError, hql, hQi, hsum]
    norm_num
  have hε : (rnsMulRelinError witCKKSBasis (2 ^ 2) (100033 * 1) (100033 * 1)
          (2 + (2 ^ 2 : ℝ) * (3 : ℝ)) (2 + (2 ^ 2 : ℝ) * (3 : ℝ)) 3 /
        (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (3 : ℝ))) /
      ((100033 : ℝ) * 100033 / (witCKKSBasis.q (Fin.last 1) : ℝ)) ≤ (1 / 4 : ℝ) := by
    simp only [rnsMulRelinError, hql, hsum]
    norm_num
  have hle := succProbability_ckksRNSMulRescaleDecodeErrorGame_le_of_subgaussian
    (B_s := 3) (B₁ := 3) (B₂ := 3) (B_ksk := 3) (ε₁ := 2) (ε₂ := 2) witCKKSBasis
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m₁ m₂ (by norm_num) (by norm_num) z₁ z₂ hM₁ hM₂
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁ j).trans
      (by norm_num))
    (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
      (by norm_num))
    hnowrap hε
  refine ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1], hle.trans_lt ?_⟩
  have ht := witTail4_lt_fifth
  have hk : Real.toNNReal ((((1 + 1) * 2 ^ 2 : ℕ) : ℝ) *
      (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < (2 / 5 : ℝ≥0) := by
    rw [show (((1 + 1) * 2 ^ 2 : ℕ) : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) = 2 * (((2 ^ 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) by
          push_cast
          ring,
      Real.toNNReal_mul (by norm_num)]
    calc Real.toNNReal 2 * _ < Real.toNNReal 2 * (1 / 5 : ℝ≥0) :=
          mul_lt_mul_of_pos_left ht (by norm_num)
      _ = 2 / 5 := by norm_num
  calc _ < (1 / 5 : ℝ≥0) + 1 / 5 + 1 / 5 + 2 / 5 :=
        add_lt_add (add_lt_add (add_lt_add ht ht) ht) hk
    _ = 1 := by norm_num

-- Witness 2b (negative witness for `ckksRNSMulRescaleDecodeErrorGame`): exact probability `1`
-- when `m₁` encodes `z₁_bad = ![-1, 1]` against `z₁ = ![1, -1]`, `z₂ = ![1/2, 1]`, and
-- `ε_target = 1/4 < 1/2 ≤ ‖z₁ j * z₂ j‖`.
private example :
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -1
    let z₁_bad : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then -1 else 1
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 / 2 else 1
    let m₁ := encode (m := 2) (by decide) 100033 z₁_bad
    let m₂ := encode (m := 2) (by decide) 100033 z₂
    (1 / 4 : ℝ) < ‖z₁ witSlot0 * z₂ witSlot0‖ ∧ (1 / 4 : ℝ) < ‖z₁ witSlot1 * z₂ witSlot1‖ ∧
      (ckksRNSMulRescaleDecodeErrorGame witCKKSBasis witCoinPoly4 witCoinPoly4 witCoinPoly4
        witCoinRlk2 m₁ m₂ 100033 100033 z₁ z₂ (1 / 4)).succProbability = 1 := by
  intro z₁ z₁_bad z₂ m₁ m₂
  obtain ⟨hql, hQi, hsum⟩ := witCKKSBasis_vals
  have hM₁ : ∀ j, ‖z₁_bad j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₁_bad]
    split_ifs <;> norm_num
  have hM₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by
    simp only [z₂]
    split_ifs <;> norm_num
  have hnowrap : ((100033 : ℝ) * 100033 / (witCKKSBasis.q (Fin.last 1) : ℝ)) * (1 * 1) +
      (rnsMulRelinError witCKKSBasis (2 ^ 2) (100033 * 1) (100033 * 1)
          (2 + (2 ^ 2 : ℝ) * (1 : ℝ)) (2 + (2 ^ 2 : ℝ) * (1 : ℝ)) 1 /
        (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (1 : ℝ))) < (witCKKSBasis.init.Q : ℝ) / 2 := by
    simp only [rnsMulRelinError, hql, hQi, hsum]
    norm_num
  have hmis : (1 / 4 : ℝ) + (rnsMulRelinError witCKKSBasis (2 ^ 2) (100033 * 1) (100033 * 1)
          (2 + (2 ^ 2 : ℝ) * (1 : ℝ)) (2 + (2 ^ 2 : ℝ) * (1 : ℝ)) 1 /
        (witCKKSBasis.q (Fin.last 1) : ℝ) +
        ((2 ^ 2 : ℝ) / 2) * (1 + (2 ^ 2 : ℝ) * (1 : ℝ))) /
      ((100033 : ℝ) * 100033 / (witCKKSBasis.q (Fin.last 1) : ℝ)) <
      ‖z₁_bad witSlot0 * z₂ witSlot0 - z₁ witSlot0 * z₂ witSlot0‖ := by
    simp only [rnsMulRelinError, hql, hsum, z₁, z₁_bad, z₂, witSlot0]
    norm_num
  exact ⟨by norm_num [z₁, z₂, witSlot0], by norm_num [z₁, z₂, witSlot1],
    succProbability_ckksRNSMulRescaleDecodeErrorGame_eq_one
      (B_s := 1) (B₁ := 1) (B₂ := 1) (B_ksk := 1) (ε₁ := 2) (ε₂ := 2)
      witCKKSBasis witCoinPoly4 witCoinPoly4 witCoinPoly4 witCoinRlk2 m₁ m₂
      (by norm_num) (by norm_num) z₁ z₂ z₁_bad z₂ witSlot0 hM₁ hM₂
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₁_bad j).trans
        (by norm_num))
      (fun j => (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num) z₂ j).trans
        (by norm_num))
      (by simpa only [Nat.cast_one] using hnowrap) (by simpa only [Nat.cast_one] using hmis)
      witCoinPoly4_tail_zero witCoinPoly4_tail_zero witCoinPoly4_tail_zero
      witCoinRlk2_tail_zero⟩

end Cslib.Crypto.RLWE.CKKS
