/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiValue
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Batched TFHE Programmable Bootstrapping with Secret Distributions and Joint Error Bounds

Probabilistic joint decoding-error bounds for two batched TFHE programmable bootstrapping
constructions (background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]) under
arbitrary binary LWE secret distributions `sInLaw : PMF (Fin n → Bool)` (capturing both dense and
sparse secret regimes via a Hamming-weight tail `Pr[BitString.weight s_in > W] ≤ δ_s`):

1. **Multi-value PBS (`mvPBSDecodeErrorGame`)**: evaluates `k` distinct integer negacyclic lookup
   tables `gs : Fin k → ZMod (2 * d) → ℤ` on one LWE ciphertext by factoring through a single
   shared `mvBlindRotate` accumulator and one `(bk, ksk)` key pair from `tfheEvalKeyLaw` (for odd
   `q`). `succProbability_mvPBSDecodeErrorGame_le` bounds the joint failure probability across all
   `k` outputs by the single shared sum `δ_s + δ_in + δ_bk + δ_ksk` (no factor of `k`), and
   `succProbability_mvPBSDecodeErrorGame_le_of_subgaussian` specializes the key-error tails under
   independent sub-Gaussian coefficient laws (background: [Vershynin2018], [Hoeffding1963]).
2. **Shared-key multi-ciphertext batched PBS (`batchPBS`, `batchPBSDecodeErrorGame`)**: evaluates
   `k` lookup tables `fs` on `k` independently encrypted LWE inputs sharing one `(bk, ksk)` key
   pair from `tfheEvalKeyLaw` and independent input errors from `PMF.piFin inErrLaws`.
   `succProbability_batchPBSDecodeErrorGame_le` amortizes the shared secret and evaluation-key
   tails once across the batch (`δ_s + δ_bk + δ_ksk + ∑ r : Fin k, δ_in r`),
   `succProbability_batchPBSDecodeErrorGame_le_of_subgaussian` specializes to sub-Gaussian key
   errors, and `succProbability_batchPBSDecodeErrorGame_halfModulus_eq_one` proves exact `= 1`
   joint failure whenever a single slot `r₀ : Fin k` suffers a half-modulus input shift `q / 2`
   with `outMsgs r₀ ≠ -outMsgs r₀`.

## Scope

* All bounds feed the deterministic worst-case noise budgets of `mvPBS_decode_correct` and
  `pbs_decode_correct_of_scaled`: the sampled binary secret `s_in` enters through its Hamming
  weight `BitString.weight s_in ≤ W`, while the evaluation-key randomness is independent of the
  input masks and errors conditional on `(s_in, S)`. Because key-error tails are controlled
  entrywise in `ℓ_∞`, the shared evaluation key `(bk, ksk)` is paid once for the entire `k`-output
  or `k`-ciphertext batch without assuming independence across outputs.
* Empty batches (`k = 0`) are covered directly (`succProbability_mvPBSDecodeErrorGame_zero`,
  `succProbability_batchPBSDecodeErrorGame_zero`, and `∑ r : Fin 0, δ_in r = 0`) without requiring
  `NeZero k`.
* **Zero-proxy convention:** following `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`,
  the sub-Gaussian bounds take no positivity hypothesis on `σ_bk` or `σ_ksk`; at proxy `0`, Lean's
  division `-t ^ 2 / 0 = 0` yields the trivial tail `2 * exp 0 = 2`.
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiValue`: deterministic algebraic identities
    and worst-case noise bounds for `mvPBS`, without probabilistic games or secret/error laws.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise`: single-ciphertext, single-LUT
    `pbsDecodeErrorGame` with `BitString.weight s_in` bounded globally by `n`.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`: blind-rotation and key-switching
    sub-Gaussian proxies and single-PBS exponential tail.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNoise`: single-ciphertext decoding
    game for integer-secret automorphic PBS (`autPBS`).
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitFailure`: shared-key Boolean De Morgan
    circuit failure games (`gateCircuitErrorGame`, `gateBootErrorGame`) under `8 ∣ q`.
* No computational hardness assumptions or runtime certificates are involved.
  No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.mvPBSDecodeErrorGame`: joint decoding-failure game for `k`-output
  multi-value PBS `mvPBS` under arbitrary `sInLaw`, `sRLWELaw`, `inErrLaw`, `bkErrLaw`, and
  `kskErrLaw`.
* `Cslib.Crypto.RLWE.TFHE.batchPBS`: shared-key `k`-input batched programmable bootstrapping.
* `Cslib.Crypto.RLWE.TFHE.batchPBSDecodeErrorGame`: joint decoding-failure game for `batchPBS`
  with independent per-ciphertext input errors drawn via `PMF.piFin`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.batchPBS_eq`: coordinate specification of `batchPBS`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSDecodeErrorGame_zero`: exact `0` failure
  probability for empty (`k = 0`) multi-value PBS batches.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSDecodeErrorGame_le`: shared-tail joint failure
  bound `δ_s + δ_in + δ_bk + δ_ksk` for `mvPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_mvPBSDecodeErrorGame_le_of_subgaussian`: exponential
  key-tail specialization of `succProbability_mvPBSDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_batchPBSDecodeErrorGame_zero`: exact `0` failure
  probability for empty (`k = 0`) shared-key PBS batches.
* `Cslib.Crypto.RLWE.TFHE.succProbability_batchPBSDecodeErrorGame_le`: amortized shared-key joint
  failure bound `δ_s + δ_bk + δ_ksk + ∑ r : Fin k, δ_in r` for `batchPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_batchPBSDecodeErrorGame_le_of_subgaussian`: exponential
  key-tail specialization of `succProbability_batchPBSDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_batchPBSDecodeErrorGame_halfModulus_eq_one`: exact `= 1`
  joint failure when any single batch coordinate takes the half-modulus input shift `q / 2`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Multi-Value PBS Joint Decoding-Error Game -/

/-- Joint decoding-error game for `k`-output multi-value TFHE bootstrapping (`mvPBS`): samples a
binary LWE secret `s_in ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform input mask, input error
`e_in ← inErrLaw`, and evaluation key `(bk, ksk) ← tfheEvalKeyLaw`; runs `mvPBS` at scale `q / p`
on `k` integer LUTs `gs` and reports `true` iff any output `r : Fin k` fails to decode `outMsg r`
under `ZMod.modulusSwitch p`. -/
@[expose] noncomputable def mvPBSDecodeErrorGame {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (gs : Fin k → ZMod (2 * d) → ℤ) (m : ZMod (2 * d)) (outMsg : Fin k → ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let cts := mvPBS b_g b_ks ek.bk ek.ksk ((q / p : ℕ) : ZMod q) gs ct_in
  pure (decide (∃ r : Fin k,
    ZMod.modulusSwitch p ((cts r).phase (binarySecret q s_in)) ≠ outMsg r))

/-- An empty (`k = 0`) multi-value PBS batch never fails decoding, regardless of the secret and
noise laws. -/
theorem succProbability_mvPBSDecodeErrorGame_zero {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (gs : Fin 0 → ZMod (2 * d) → ℤ) (m : ZMod (2 * d)) (outMsg : Fin 0 → ZMod p) :
    (mvPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs m
      outMsg).succProbability = 0 := by
  simp [mvPBSDecodeErrorGame, Game.succProbability, pmf_norm]

/-- Shared-tail joint failure bound for `mvPBSDecodeErrorGame`: for odd `q`, gadget coverage
(`hq_bg`, `hq_ks`), negacyclic integer LUTs `gs` with flatness on radius
`2 * d / q * B_in + m.val * (q % (2 * d)) / q + (1 + W) / 2`, bounded residues `hgm`, and strict
per-table noise budgets `hbudget`, the probability that any of the `k` outputs fails decoding is
at most `δ_s + δ_in + δ_bk + δ_ksk` (with no factor of `k`). -/
theorem succProbability_mvPBSDecodeErrorGame_le {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (m : ZMod (2 * d)) (outMsg : Fin k → ZMod p)
    (htol : ∀ (r : Fin k) (δ : ℤ),
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hgm : ∀ r : Fin k, |gs r m| ≤ ((p - 1 : ℕ) : ℤ) ∧ (gs r m : ZMod p) = outMsg r)
    (hbudget : ∀ r : Fin k,
      2 * p * mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
          (polyL1Norm (mvFactorPoly (gs r))) +
        2 * (p - 1) * (q % p) < q)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (mvPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs m
      outMsg).succProbability ≤ δ_s + δ_in + δ_bk + δ_ksk := by
  change ((mvPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw gs m
    outMsg) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw bkErrLaw kskErrLaw _ _ δ_s δ_in δ_bk δ_ksk {true} _ hs hin hbk hksk
    fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
  have hW : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_in
  have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  have hdec := mvPBS_decode_correct hq_odd b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in ek.bk
    e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk gs hgs _ m _ _ outMsg
    (phase_lweEncrypt (binarySecret q s_in) a_in _) (exists_abs_scaled_div_sub_le m hE)
    (fun r δ hδ => htol r δ (by linarith)) hgm hbudget
  dsimp only
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    ne_eq, hdec, not_true_eq_false, exists_false, ↓reduceIte, le_rfl]

/-- Exponential key-tail specialization of `succProbability_mvPBSDecodeErrorGame_le` for
independent sub-Gaussian bootstrapping-key and key-switching-key error coefficients with variance
proxies `σ_bk ^ 2` and `σ_ksk ^ 2`. -/
theorem succProbability_mvPBSDecodeErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n k p : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ksk : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ksk : ℝ≥0)
    (hsub_bk : ∀ j idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk j idx).toMeasure)
    (hsub_ksk : ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (hq_odd : Odd q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (m : ZMod (2 * d)) (outMsg : Fin k → ZMod p)
    (htol : ∀ (r : Fin k) (δ : ℤ),
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hgm : ∀ r : Fin k, |gs r m| ≤ ((p - 1 : ℕ) : ℤ) ∧ (gs r m : ZMod p) = outMsg r)
    (hbudget : ∀ r : Fin k,
      2 * p * mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
          (polyL1Norm (mvFactorPoly (gs r))) +
        2 * (p - 1) * (q % p) < q)
    (δ_s δ_in : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (mvPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val_bk μ_bk)
      ((PMF.pi μ_ksk).map fun ω j r => val_ks (ω (j, r))) gs m outMsg).succProbability ≤
      δ_s + δ_in +
        Real.toNNReal ((2 * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_mvPBSDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
    _ _ hq_odd hq_bg hq_ks gs hgs m outMsg htol hgm hbudget δ_s δ_in _ _ hs hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ksk σ_ksk B_lweks hsub_ksk)

/-! ### 2. Multi-Ciphertext Shared-Key Batched PBS -/

/-- Shared-key batched TFHE programmable bootstrapping: applies `pbs` with one shared evaluation
key pair `(bk, ksk)` to `k` scalar LWE ciphertexts `cts` and `k` lookup tables `fs`. -/
@[expose] def batchPBS {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin k → ZMod (2 * d) → ZMod q) (cts : Fin k → LWECiphertext n q) :
    Fin k → LWECiphertext n q :=
  fun r => pbs b_g b_ks bk ksk (fs r) (cts r)

/-- Coordinate specification of `batchPBS`. -/
@[simp] theorem batchPBS_eq {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin k → ZMod (2 * d) → ZMod q) (cts : Fin k → LWECiphertext n q) (r : Fin k) :
    batchPBS b_g b_ks bk ksk fs cts r = pbs b_g b_ks bk ksk (fs r) (cts r) := rfl

/-- Joint decoding-error game for `k`-input shared-key batched PBS (`batchPBS`): samples a binary
LWE secret `s_in ← sInLaw`, RLWE secret `S ← sRLWELaw`, `k` independent uniform LWE masks, `k`
independent integer input errors via `PMF.piFin inErrLaws`, and one shared evaluation key
`(bk, ksk) ← tfheEvalKeyLaw`; runs `batchPBS` and reports `true` iff any coordinate `r : Fin k`
fails to decode `outMsgs r` under `ZMod.modulusSwitch p`. -/
@[expose] noncomputable def batchPBSDecodeErrorGame {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin k → ZMod (2 * d) → ZMod q) (ms : Fin k → ZMod (2 * d))
    (outMsgs : Fin k → ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  let e_in ← PMF.piFin inErrLaws
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let cts r := lweEncrypt (binarySecret q s_in) (a_in r)
    ((((ms r).val : ℤ) * (q / (2 * d) : ℕ) + e_in r : ℤ) : ZMod q)
  let outs := batchPBS b_g b_ks ek.bk ek.ksk fs cts
  pure (decide (∃ r : Fin k,
    ZMod.modulusSwitch p ((outs r).phase (binarySecret q s_in)) ≠ outMsgs r))

/-- An empty (`k = 0`) shared-key PBS batch never fails decoding, regardless of the secret and
noise laws. -/
theorem succProbability_batchPBSDecodeErrorGame_zero {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin 0 → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin 0 → ZMod (2 * d) → ZMod q) (ms : Fin 0 → ZMod (2 * d))
    (outMsgs : Fin 0 → ZMod p) :
    (batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws bkErrLaw kskErrLaw fs ms
      outMsgs).succProbability = 0 := by
  simp [batchPBSDecodeErrorGame, Game.succProbability, pmf_norm]

/-- Amortized shared-key joint failure bound for `batchPBSDecodeErrorGame`: under gadget coverage
(`hq_bg`, `hq_ks`), negacyclic LUTs `fs` encoding `outMsgs` at `ms`, `pbsNoiseMarginOK`, and
per-coordinate flatness `htol` with secret-weight threshold `W` and input-error thresholds `B_in`,
the probability that any coordinate `r : Fin k` fails decoding is at most
`δ_s + δ_bk + δ_ksk + ∑ r : Fin k, δ_in r`, paying the shared secret and evaluation-key tails once
across the entire batch. -/
theorem succProbability_batchPBSDecodeErrorGame_le {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks W : ℕ) (B_in : Fin k → ℕ) (B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (fs : Fin k → ZMod (2 * d) → ZMod q) (hfs : ∀ r, IsNegacyclicLUT d q (fs r))
    (ms : Fin k → ZMod (2 * d)) (outMsgs : Fin k → ZMod p)
    (hfout : ∀ r, fs r (ms r) = ((((outMsgs r).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ (r : Fin k) (δ : ℤ),
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in r + ((ms r).val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      fs r (ms r + (δ : ZMod (2 * d))) = fs r (ms r))
    (δ_s : ℝ≥0) (δ_in : Fin k → ℝ≥0) (δ_bk δ_ksk : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : ∀ r, (inErrLaws r).toOuterMeasure {e | ¬ |e| ≤ (B_in r : ℤ)} ≤ δ_in r)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws bkErrLaw kskErrLaw fs ms
      outMsgs).succProbability ≤ δ_s + δ_bk + δ_ksk + ∑ r : Fin k, δ_in r := by
  change ((batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws bkErrLaw kskErrLaw fs ms
    outMsgs) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  have hin_all : (PMF.piFin inErrLaws).toOuterMeasure {e | ∃ r, ¬ |e r| ≤ (B_in r : ℤ)} ≤
      ((∑ r : Fin k, δ_in r : ℝ≥0) : ℝ≥0∞) :=
    (PMF.toOuterMeasure_piFin_exists_le inErrLaws fun r => {e | ¬ |e| ≤ (B_in r : ℤ)}).trans <| by
      push_cast
      exact Finset.sum_le_sum fun r _ => hin r
  refine (toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
    (PMF.piFin inErrLaws) bkErrLaw kskErrLaw _ {e | ∃ r, ¬ |e r| ≤ (B_in r : ℤ)} δ_s
    (∑ r : Fin k, δ_in r) δ_bk δ_ksk {true} _ hs hin_all hbk hksk
    fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ =>
      ?_).trans_eq (by ring)
  have hW : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_in
  have hdec (r : Fin k) :
      ZMod.modulusSwitch p
        ((pbs b_g b_ks ek.bk ek.ksk (fs r)
          (lweEncrypt (binarySecret q s_in) (a_in r)
            ((((ms r).val : ℤ) * (q / (2 * d) : ℕ) + e_in r : ℤ) : ZMod q))).phase
          (binarySecret q s_in)) = outMsgs r := by
    have hEr : |(e_in r : ℚ)| ≤ B_in r := by
      exact_mod_cast not_not.mp (not_exists.mp he_in r)
    exact (pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in ek.bk e₀ e₁
      hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk (fs r) (hfs r) _ (ms r) (e_in r)
      (phase_lweEncrypt (binarySecret q s_in) (a_in r) _)
      (fun δ hδ => htol r δ (hδ.trans (by gcongr))) (outMsgs r) (hfout r) hmargin).1
  dsimp only
  simp only [batchPBS_eq, pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_true_eq, ne_eq, hdec, not_true_eq_false, exists_false, ↓reduceIte, le_rfl]

/-- Exponential key-tail specialization of `succProbability_batchPBSDecodeErrorGame_le` for
independent sub-Gaussian bootstrapping-key and key-switching-key error coefficients with variance
proxies `σ_bk ^ 2` and `σ_ksk ^ 2`. -/
theorem succProbability_batchPBSDecodeErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n k p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk]
    [MeasurableSingletonClass Ω_bk] [Finite Ω_ks] [MeasurableSpace Ω_ks]
    [MeasurableSingletonClass Ω_ks] (b_g b_ks W : ℕ) (B_in : Fin k → ℕ) (B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin k → PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ksk : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ksk : ℝ≥0)
    (hsub_bk : ∀ j idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk j idx).toMeasure)
    (hsub_ksk : ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (fs : Fin k → ZMod (2 * d) → ZMod q) (hfs : ∀ r, IsNegacyclicLUT d q (fs r))
    (ms : Fin k → ZMod (2 * d)) (outMsgs : Fin k → ZMod p)
    (hfout : ∀ r, fs r (ms r) = ((((outMsgs r).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ (r : Fin k) (δ : ℤ),
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in r + ((ms r).val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      fs r (ms r + (δ : ZMod (2 * d))) = fs r (ms r))
    (δ_s : ℝ≥0) (δ_in : Fin k → ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : ∀ r, (inErrLaws r).toOuterMeasure {e | ¬ |e| ≤ (B_in r : ℤ)} ≤ δ_in r) :
    (batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws (bkErrLawOfCoeff val_bk μ_bk)
      ((PMF.pi μ_ksk).map fun ω j r => val_ks (ω (j, r))) fs ms outMsgs).succProbability ≤
      δ_s +
        Real.toNNReal ((2 * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) +
        ∑ r : Fin k, δ_in r :=
  succProbability_batchPBSDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaws _ _ hq_bg hq_ks fs hfs ms outMsgs hfout hmargin htol δ_s δ_in _ _ hs hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ksk σ_ksk B_lweks hsub_ksk)

/-- Exact `= 1` joint failure under a single-slot half-modulus shift: when `2 * d ∣ q`, gadget
coverage (`hq_bg`, `hq_ks`) and `pbsNoiseMarginOK` hold, the secret and key-error laws stay within
`W`, `B_rgsw`, and `B_lweks` on their supports, and some batch coordinate `r₀ : Fin k` has
negacyclic LUT `fs r₀` encoding `outMsgs r₀ ≠ -outMsgs r₀`, flatness `htol₀` on radius
`(1 + W) / 2`, and input error `PMF.pure (q / 2)`, coordinate `r₀` always decodes to
`-outMsgs r₀` (regardless of the other batch coordinates), so `batchPBSDecodeErrorGame` fails with
probability `1`. -/
theorem succProbability_batchPBSDecodeErrorGame_halfModulus_eq_one {d q ℓ ℓ_ks n k p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ j₁ j₂ i, |(err.1 j₁ j₂).coeffs i| ≤ B_rgsw ∧ |(err.2 j₁ j₂).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ B_lweks)
    (fs : Fin k → ZMod (2 * d) → ZMod q) (ms : Fin k → ZMod (2 * d))
    (outMsgs : Fin k → ZMod p) (r₀ : Fin k)
    (hr₀ : inErrLaws r₀ = PMF.pure ((q / 2 : ℕ) : ℤ))
    (hfs₀ : IsNegacyclicLUT d q (fs r₀))
    (hfout₀ : fs r₀ (ms r₀) = ((((outMsgs r₀).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne₀ : outMsgs r₀ ≠ -outMsgs r₀)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol₀ : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ (1 + (W : ℚ)) / 2 → fs r₀ (ms r₀ + (δ : ZMod (2 * d))) = fs r₀ (ms r₀)) :
    (batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws bkErrLaw kskErrLaw fs ms
      outMsgs).succProbability = 1 := by
  let g := batchPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaws bkErrLaw kskErrLaw fs ms
    outMsgs
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    let z {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
        μ.toOuterMeasure {x | ¬ P x} ≤ 0 :=
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr (h _ hx)).le
    refine (toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      (PMF.piFin inErrLaws) bkErrLaw kskErrLaw _ {e | e r₀ ≠ ((q / 2 : ℕ) : ℤ)} 0 0 0 0 {false} _
      (z hs_supp)
      (z fun e he => by simpa [hr₀] using (PMF.mem_support_piFin_iff inErrLaws e).mp he r₀)
      (z hbk_supp) (z hksk_supp)
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ =>
        ?_).trans_eq (by simp)
    set ct₀ := lweEncrypt (binarySecret q s_in) (a_in r₀)
      ((((ms r₀).val : ℤ) * (q / (2 * d) : ℕ) + e_in r₀ : ℤ) : ZMod q)
    have hph_shift : ct₀.phase (binarySecret q s_in) =
        ((((ms r₀ + (d : ZMod (2 * d))).val : ℤ) * (q / (2 * d) : ℕ) + (0 : ℤ) : ℤ) : ZMod q) := by
      simpa only [ct₀, not_ne_iff.mp he_in] using halfModulus_lwe_phase hdq (ms r₀) (a_in r₀) s_in
    have hW : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_in
    obtain ⟨e_out, hph, hbd⟩ := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in
      ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk (fs r₀) hfs₀ ct₀ (ms r₀ + d) 0
      hph_shift fun δ hδ => by
        rw [Nat.mod_eq_zero_of_dvd hdq] at hδ
        simp only [Int.cast_zero, abs_zero, mul_zero, Nat.cast_zero, zero_div, add_zero,
          zero_add] at hδ
        rw [add_right_comm, hfs₀, hfs₀]
        exact congrArg Neg.neg (htol₀ δ (by linarith))
    have hdec : ZMod.modulusSwitch p
        ((pbs b_g b_ks ek.bk ek.ksk (fs r₀) ct₀).phase (binarySecret q s_in)) = -outMsgs r₀ := by
      rw [hph, hfs₀, hfout₀]
      exact modulusSwitch_neg_scaled_add_eq (outMsgs r₀) hbd hmargin
    dsimp only
    rw [show (pure (decide _) : PMF Bool) = PMF.pure true from
      congrArg PMF.pure (decide_eq_true ⟨r₀, hdec.trans_ne hne₀.symm⟩)]
    simp
  rw [PMF.toOuterMeasure_apply_singleton] at hnn
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hnn)

/-! ### 3. Concrete Non-Vacuity and Boundary Witnesses -/

private def coinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def sparseBinLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => ![b, !b]

private theorem weight_sparseBinLaw_le {s : Fin 2 → Bool} (hs : s ∈ sparseBinLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  cases b <;> decide

private theorem abs_coinVal_le_one {e : ℤ}
    (he : e ∈ ((PMF.uniformOfFintype Bool).map coinVal).support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases b <;> decide

private theorem exp_tail_960_lt_one :
    Real.toNNReal ((2 * 2 * 24 * 4 : ℝ) *
      (2 * Real.exp (-((45 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
    Real.toNNReal ((4 * 24 : ℝ) *
      (2 * Real.exp (-((45 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
  have hexp : (1059 : ℝ) < Real.exp 1058 := by
    linarith [Real.add_one_lt_exp (x := 1058) (by norm_num)]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    show -(46 : ℝ) ^ 2 / (2 * 1 ^ 2) = -1058 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  have hpos := Real.exp_pos 1058
  field_simp
  nlinarith

private def mvWitLUT (r : Fin 2) (k : ZMod (2 * 4)) : ℤ :=
  if k.val = 0 ∨ k.val = 4 then 0
  else if k.val < 4 then (r.val : ℤ) + 1 else -((r.val : ℤ) + 1)

private def batchWitLUT (k : ZMod (2 * 4)) : ZMod 16777216 :=
  if k.val = 0 ∨ k.val = 4 then 0 else if k.val < 4 then 4194304 else -4194304

-- Witness 1: `mvPBSDecodeErrorGame` `< 1` at `k = 2` (two distinct nonzero outputs `1 ≠ 2` in
-- `ZMod 3`, odd `q = 2 ^ 24 - 1`, weight-1 sparse binary secret law on `n = 2` with `W = 1 < n`,
-- `±1` coin input and sub-Gaussian key errors).
private example :
    (mvPBSDecodeErrorGame (d := 4) (q := 16777215) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2)
      (p := 3) 1 1 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777215) 4))
      ((PMF.uniformOfFintype Bool).map coinVal)
      (bkErrLawOfCoeff coinVal fun (_ : Fin 2) (_ : RGSWCoeffIdx 4 24) =>
        PMF.uniformOfFintype Bool)
      ((PMF.pi fun _ : Fin 4 × Fin 24 => PMF.uniformOfFintype Bool).map fun ω j r =>
        coinVal (ω (j, r)))
      mvWitLUT 2 ![1, 2]).succProbability < 1 := by
  have hmv := succProbability_mvPBSDecodeErrorGame_le_of_subgaussian
    (d := 4) (q := 16777215) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2) (p := 3)
    1 1 1 1 45 45 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777215) 4))
    ((PMF.uniformOfFintype Bool).map coinVal) coinVal
    (fun _ _ => PMF.uniformOfFintype Bool) 1 coinVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (by decide) (by norm_num) (by norm_num) mvWitLUT
    (fun r k => by fin_cases r <;> fin_cases k <;> decide) 2 ![1, 2]
    (fun r δ hδ => by
      rw [show (2 : ZMod (2 * 4)).val = 2 by decide] at hδ
      have h : |δ| < 2 := by exact_mod_cast (hδ.trans_lt (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
      obtain ⟨h1, h2⟩ := abs_lt.mp h
      fin_cases r <;> interval_cases δ <;> decide)
    (fun r => by fin_cases r <;> decide) (fun r => by fin_cases r <;> decide) 0 0
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (weight_sparseBinLaw_le h)).le
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (abs_coinVal_le_one h)).le
  rw [zero_add, zero_add] at hmv
  exact lt_of_le_of_lt hmv
    (by simpa only [Nat.cast_ofNat, NNReal.coe_one] using exp_tail_960_lt_one)

-- Witness 2: `batchPBSDecodeErrorGame` `< 1` at `k = 2` (two distinct slots `ms = ![2, 6]` and
-- outputs `outMsgs = ![1, 3]` in `ZMod 4` sharing one `(bk, ksk)` key pair and weight-1 sparse
-- binary secret law, via `succProbability_batchPBSDecodeErrorGame_le_of_subgaussian`).
private example :
    (batchPBSDecodeErrorGame (d := 4) (q := 16777216) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2)
      (p := 4) 1 1 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 4))
      (fun _ => (PMF.uniformOfFintype Bool).map coinVal)
      (bkErrLawOfCoeff coinVal fun (_ : Fin 2) (_ : RGSWCoeffIdx 4 24) =>
        PMF.uniformOfFintype Bool)
      ((PMF.pi fun _ : Fin 4 × Fin 24 => PMF.uniformOfFintype Bool).map fun ω j r =>
        coinVal (ω (j, r)))
      (fun _ => batchWitLUT) ![2, 6] ![1, 3]).succProbability < 1 := by
  have hb := succProbability_batchPBSDecodeErrorGame_le_of_subgaussian
    (d := 4) (q := 16777216) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2) (p := 4)
    1 1 1 ![1, 1] 45 45 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 4))
    (fun _ => (PMF.uniformOfFintype Bool).map coinVal) coinVal
    (fun _ _ => PMF.uniformOfFintype Bool) 1 coinVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (by norm_num) (by norm_num) (fun _ => batchWitLUT)
    (fun _ k => by fin_cases k <;> decide) ![2, 6] ![1, 3]
    (fun r => by fin_cases r <;> decide) (by norm_num [pbsNoiseMarginOK, pbsNoiseBound])
    (fun r δ hδ => by
      have h : |δ| < 2 := by
        fin_cases r <;>
          exact_mod_cast (hδ.trans_lt (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
      obtain ⟨h1, h2⟩ := abs_lt.mp h
      fin_cases r <;> interval_cases δ <;> decide)
    0 ![0, 0]
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (weight_sparseBinLaw_le h)).le
    (fun r => by
      fin_cases r <;>
        exact (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
          fun _ h => not_not.mpr (abs_coinVal_le_one h)).le)
  simp only [zero_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hb
  exact lt_of_le_of_lt hb (by simpa only [Nat.cast_ofNat, NNReal.coe_one] using exp_tail_960_lt_one)

-- Witness 3: `batchPBSDecodeErrorGame` `= 1` half-modulus sharpness at `k = 2` (slot `0` has good
-- `±1` coin noise, slot `1` receives half-modulus shift `q / 2` sending slot `6` to slot `2` where
-- `batchWitLUT` encodes `1 = -3 ≠ 3` in `ZMod 4`).
private example :
    (batchPBSDecodeErrorGame (d := 4) (q := 16777216) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2)
      (p := 4) 1 1 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 4))
      ![(PMF.uniformOfFintype Bool).map coinVal, PMF.pure ((16777216 / 2 : ℕ) : ℤ)]
      (PMF.pure (0, 0)) (PMF.pure 0) (fun _ => batchWitLUT) ![2, 6] ![1, 3]).succProbability = 1 :=
  succProbability_batchPBSDecodeErrorGame_halfModulus_eq_one
    (d := 4) (q := 16777216) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2) (p := 4)
    1 1 1 0 0 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 4))
    ![(PMF.uniformOfFintype Bool).map coinVal, PMF.pure ((16777216 / 2 : ℕ) : ℤ)]
    (PMF.pure (0, 0)) (PMF.pure 0) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hs => weight_sparseBinLaw_le hs)
    (fun _ h => by simp [Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h)])
    (fun _ h => by simp [Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h)])
    (fun _ => batchWitLUT) ![2, 6] ![1, 3] 1 rfl
    (fun k => by fin_cases k <;> decide) (by decide) (by decide)
    (by norm_num [pbsNoiseMarginOK, pbsNoiseBound])
    fun δ hδ => by
      have h : |δ| < 2 := by exact_mod_cast (hδ.trans_lt (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
      obtain ⟨h1, h2⟩ := abs_lt.mp h
      interval_cases δ <;> decide

-- Witness 4: negative half-modulus overflow witness for `mvPBSDecodeErrorGame` (`= 1`) at `k = 2`:
-- at odd `q = 2 ^ 24 - 1`, injecting input error `q / 2 = 8388607` shifts slot `2` into slot `6`,
-- where `mvWitLUT` negates both outputs (`![2, 1]` instead of `![1, 2]` in `ZMod 3`), forcing
-- failure with probability `1`.
private example :
    (mvPBSDecodeErrorGame (d := 4) (q := 16777215) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2)
      (p := 3) 1 1 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777215) 4))
      (PMF.pure ((16777215 / 2 : ℕ) : ℤ)) (PMF.pure (0, 0)) (PMF.pure 0)
      mvWitLUT 2 ![1, 2]).succProbability = 1 := by
  let g := mvPBSDecodeErrorGame (d := 4) (q := 16777215) (ℓ := 24) (ℓ_ks := 24) (n := 2) (k := 2)
    (p := 3) 1 1 sparseBinLaw (PMF.uniformOfFintype (Negacyclic (ZMod 16777215) 4))
    (PMF.pure ((16777215 / 2 : ℕ) : ℤ)) (PMF.pure (0, 0)) (PMF.pure 0) mvWitLUT 2 ![1, 2]
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    refine (toOuterMeasure_tfheEvalKey_secret_bind_le 1 1 0 0 sparseBinLaw _ _ _ _
      {s | ¬ BitString.weight s ≤ 1} {e | e ≠ ((16777215 / 2 : ℕ) : ℤ)} 0 0 0 0 {false} _
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (weight_sparseBinLaw_le h)).le (by simp)
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => by simp [Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h)]).le
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => by simp [Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h)]).le
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ =>
        ?_).trans_eq (by simp)
    have hW : (BitString.weight s_in : ℚ) ≤ 1 := by exact_mod_cast not_not.mp hs_in
    have hdec := mvPBS_decode_correct (d := 4) (q := 16777215) (ℓ := 24) (ℓ_ks := 24) (n := 2)
      (k := 2) (p := 3) (by decide) 1 1 0 0 (by norm_num) (by norm_num) S s_in ek.bk e₀ e₁ hbk_ek
      he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk mvWitLUT
      (fun r k => by fin_cases r <;> fin_cases k <;> decide)
      (lweEncrypt (binarySecret 16777215 s_in) a_in
        (((2 : ZMod 8).val * (16777215 / 8 : ℕ) + e_in : ℤ) : ZMod 16777215))
      6 (((2 : ZMod 8).val : ℤ) * (16777215 / 8 : ℕ) + (16777215 / 2 : ℕ)) (1 / 2) ![2, 1]
      (by
        rw [not_ne_iff.mp he_in]
        exact phase_lweEncrypt _ _ _)
      ⟨0, by
        rw [show (2 : ZMod 8).val = 2 by decide, show (6 : ZMod 8).val = 6 by decide]
        norm_num⟩
      (fun r δ hδ => by
        have h : |δ| < 2 := by exact_mod_cast (hδ.trans_lt (by linarith) : |(δ : ℚ)| < (2 : ℤ))
        obtain ⟨h1, h2⟩ := abs_lt.mp h
        fin_cases r <;> interval_cases δ <;> decide)
      (fun r => by fin_cases r <;> decide) (fun r => by fin_cases r <;> decide) 0
    dsimp only
    rw [show (pure (decide _) : PMF Bool) = PMF.pure true from
      congrArg PMF.pure (decide_eq_true ⟨0, hdec.trans_ne (by decide)⟩)]
    simp
  rw [PMF.toOuterMeasure_apply_singleton] at hnn
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hnn)

end Cslib.Crypto.RLWE.TFHE
