/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMul
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FFTRounding
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Complex
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Approximate-Multiplier and Float-FFT TFHE PBS

Connects the deterministic approximate negacyclic multiplication bounds of
`CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMul` (`approxPBS`, `approxPBS_correct`,
`approxPBS_decode_correct`) and the floating-point Cooley–Tukey FFT rounding bounds of
`CslibFrontier.Crypto.Computational.RLWE.TFHE.FFTRounding` (`FloatRealModel`,
`floatNegacyclicMul`, `fftNegacyclicErrorBound`, `isApproxNegacyclicMul_floatNegacyclicMul`) to
probabilistic TFHE programmable bootstrapping decoding-error games (background:
[ChillottiGamaGeorgievaIzabachene2016], [CooleyTukey1965], [CLRS2009], [GentrySahaiWaters2013]):

1. **Decoding-error game and four-tail union bound** (`approxPBSDecodeErrorGame`,
   `succProbability_approxPBSDecodeErrorGame_le`): samples `(s_in, S, a_in, e_in)` and joint
   evaluation key `ek` from `tfheEvalKeyLaw` (with `S : Negacyclic ℤ d` cast to `ZMod q`), runs
   `approxPBS` with any supplied multiplier `mul`, and checks whether `ZMod.modulusSwitch p` fails
   to recover `outMsg`; bounds failure by `δ_S + δ_in + δ_bk + δ_ks` reusing
   `toOuterMeasure_rgswVec_bind_le` and `toOuterMeasure_lweKskLaw_bind_le`.
2. **Independent sub-Gaussian and floating-point FFT specializations**
   (`succProbability_approxPBSDecodeErrorGame_le_of_subgaussian`,
   `succProbability_approxPBSDecodeErrorGame_le_of_floatFFT`): specializes `bkErrLaw` and
   `kskErrLaw` to independent coordinate-product laws with distinct carriers and variance proxies
   `(σ_bk ^ 2, σ_ks ^ 2)` (background: [Hoeffding1963], [Vershynin2018]), and instantiates `mul`
   directly with `floatNegacyclicMul M w nInv` so floating-point FFT rounding feeds straight into
   the PBS failure probability.
3. **Exact `= 1` half-modulus shift sharpness**
   (`succProbability_approxPBSDecodeErrorGame_halfModulus_eq_one`): when `2 * d ∣ q`,
   `outMsg ≠ -outMsg`, and `inErrLaw` injects the half-modulus shift `q / 2`, decoding fails with
   probability `1` (reusing `phase_lweEncrypt`, `exists_halfModulus_scaled_eq`, and
   `modulusSwitch_neg_scaled_add_eq` from `TFHE.Noise`, without requiring `p ∣ q`).

## Scope

* All upper bounds feed the deterministic worst-case `approxPBSNoiseBound` budget of
  `approxPBS_decode_correct`. Secrets and key-error families are controlled entrywise in `ℓ_∞`
  (and `s_in` via `BitString.weight_le_length`); input, mask, and key randomness are independent
  conditional on `(s_in, S)`. No variance-based blind-rotation bound is proved here.
* **Zero-proxy convention.** As in `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`,
  `succProbability_approxPBSDecodeErrorGame_le_of_subgaussian` and
  `succProbability_approxPBSDecodeErrorGame_le_of_floatFFT` take no positivity hypothesis on
  `(σ_bk, σ_ks : ℝ≥0)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial
  per-coordinate tail `2 * exp 0 = 2`.
* Floating-point FFT rounding uses `FloatRealModel u` from
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.FFTRounding`, which models relative-error
  addition, subtraction, and multiplication without IEEE-754 bit layouts, subnormals, or overflow.
* No computational hardness assumptions, circular-security claims, or runtime certificates are
  involved. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.approxPBSDecodeErrorGame`: probabilistic decoding-failure experiment for
  `approxPBS` under an arbitrary integer negacyclic multiplier `mul` and `tfheEvalKeyLaw`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_approxPBSDecodeErrorGame_le`: four-tail union bound
  `δ_S + δ_in + δ_bk + δ_ks` on `approxPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_approxPBSDecodeErrorGame_le_of_subgaussian`: independent
  sub-Gaussian key-tail specialization with distinct carriers and variance proxies.
* `Cslib.Crypto.RLWE.TFHE.succProbability_approxPBSDecodeErrorGame_le_of_floatFFT`: end-to-end
  floating-point FFT PBS decoding-failure bound instantiated with `floatNegacyclicMul`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_approxPBSDecodeErrorGame_halfModulus_eq_one`: exact
  `= 1` failure probability under a half-modulus input shift when `2 * d ∣ q` and
  `outMsg ≠ -outMsg`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016.
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965], Mathematics of Computation 19(90), pp. 297--301, 1965.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 3rd
  ed.][CLRS2009], MIT Press, 2009.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game and Key-Sampling Union Bound -/

/-- Probabilistic approximate-multiplier TFHE PBS decoding-error game: samples binary LWE secret
`s_in`, integer RLWE secret `S`, uniform mask `a_in`, input error `e_in`, and evaluation key `ek`
from `tfheEvalKeyLaw` (encrypting `castPoly S`), runs `approxPBS` with `mul`, and checks whether
`ZMod.modulusSwitch p` fails to recover `outMsg`. -/
@[expose] noncomputable def approxPBSDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks (castPoly S) s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val * (q / (2 * d)) : ℕ) : ZMod q) + (e_in : ZMod q))
  let ct_out := approxPBS b_g b_ks mul ek.bk ek.ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

private theorem toOuterMeasure_approxPBS_bind_le {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    (b_g b_ks B_S B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badIn : Set ℤ) (δ_S δ_in δ_bk δ_ks : ℝ≥0) (ev : Set Bool)
    (out : (Fin n → Bool) → Negacyclic ℤ d → (Fin n → ZMod q) → ℤ →
      TFHEEvalKey d n q ℓ ℓ_ks → Bool)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ i, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hgood : ∀ s_in S a_in e_in ek, (∀ i, |S.coeffs i| ≤ (B_S : ℤ)) → e_in ∉ badIn →
      (∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
        IsBootstrappingKey b_g (castPoly S) s_in ek.bk e₀ e₁ ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ek.ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      out s_in S a_in e_in ek ∉ ev) :
    (sInLaw.bind fun s_in =>
      sRLWELaw.bind fun S =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
          inErrLaw.bind fun e_in =>
            (tfheEvalKeyLaw b_g b_ks (castPoly S) s_in bkErrLaw kskErrLaw).bind fun ek =>
              pure (out s_in S a_in e_in ek)).toOuterMeasure ev ≤
      ↑(δ_S + δ_in + δ_bk + δ_ks) := by
  rw [show (↑(δ_S + δ_in + δ_bk + δ_ks) : ℝ≥0∞) =
      (δ_S : ℝ≥0∞) + ((δ_in : ℝ≥0∞) + ↑(δ_bk + δ_ks)) by
    simp only [ENNReal.coe_add]
    ring]
  refine Probability.PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in => ?_
  refine (PMF.toOuterMeasure_bind_le_add sRLWELaw _ _ ev _ fun S _ hS' => ?_).trans
    (add_le_add hS le_rfl)
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
  refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev _ fun e_in _ he_in => ?_).trans
    (add_le_add hin le_rfl)
  simp only [tfheEvalKeyLaw, bkLaw, pmf_norm]
  refine toOuterMeasure_rgswVec_bind_le b_g B_rgsw (castPoly S) (fun i => if s_in i then 1 else 0)
    bkErrLaw δ_bk δ_ks ev _ hbk fun bk hbk_ek => ?_
  refine toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) (castPoly S).coeffs
    kskErrLaw δ_ks ev _ hksk fun ksk hksk_ek => ?_
  have hnot := hgood s_in S a_in e_in ⟨bk, ksk⟩ (not_not.mp hS') he_in hbk_ek hksk_ek
  simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, le_rfl]

/-! ### 2. Tail Union Bound, Sub-Gaussian and Float-FFT Specializations, and `= 1` Sharpness -/

/-- Four-tail union bound for `approxPBSDecodeErrorGame`: under `IsApproxNegacyclicMul`, gadget
coverage, a negacyclic LUT `f` flat within `2 * d / q * B_in + m.val * (q % (2 * d)) / q +
(1 + n) / 2` around `m`, and the `approxPBSNoiseBound` budget, decoding fails with probability at
most `δ_S + δ_in + δ_bk + δ_ks`. -/
theorem succProbability_approxPBSDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p]
    (b_g b_ks B_S B_in B_rgsw B_err B_lweks : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (n : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (δ_S δ_in δ_bk δ_ks : ℝ≥0)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ i, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks) :
    (approxPBSDecodeErrorGame b_g b_ks mul sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw
      f m outMsg).succProbability ≤ δ_S + δ_in + δ_bk + δ_ks := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold approxPBSDecodeErrorGame
  refine toOuterMeasure_approxPBS_bind_le b_g b_ks B_S B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw _ δ_S δ_in δ_bk δ_ks {true} _ hS hin hbk hksk
    fun s_in S a_in e_in ek hS' he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
  have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  have hW : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast BitString.weight_le_length s_in
  have hct : (lweEncrypt (binarySecret q s_in) a_in
      (((m.val * (q / (2 * d)) : ℕ) : ZMod q) + (e_in : ZMod q))).phase (binarySecret q s_in) =
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q) := by
    rw [phase_lweEncrypt]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hdec := approxPBS_decode_correct b_g b_ks B_rgsw B_S B_err B_lweks hq_g hq_ks mul hmul S hS'
    s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk f hf _ m _ _ outMsg hct
    (exists_abs_scaled_div_sub_le m hE)
    (fun δ hδ => hflat δ (hδ.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add le_rfl hW) (by norm_num)))))
    hfm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  exact hdec

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_approxPBSDecodeErrorGame_le` with distinct carriers `(Ω_bk, Ω_ks)` and variance
proxies `(σ_bk ^ 2, σ_ks ^ 2)` (with no positivity assumption on the proxies). -/
theorem succProbability_approxPBSDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks B_S B_in B_rgsw B_err B_lweks : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ks : ∀ jr, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (n : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (δ_S δ_in : ℝ≥0)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ i, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (approxPBSDecodeErrorGame b_g b_ks mul sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val_bk μ_bk)
      ((Probability.PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      f m outMsg).succProbability ≤
      δ_S + δ_in +
        Real.toNNReal ((2 * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_approxPBSDecodeErrorGame_le b_g b_ks B_S B_in B_rgsw B_err B_lweks mul hmul
    (δ_S := δ_S) (δ_in := δ_in)
    (δ_bk := Real.toNNReal ((2 * n * ℓ * d : ℝ) *
      (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))))
    (δ_ks := Real.toNNReal ((d * ℓ_ks : ℝ) *
      (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))))
    sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val_bk μ_bk)
    ((Probability.PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
    hq_g hq_ks f hf m outMsg hfm hflat hbudget hS hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks hsub_ks)

/-- End-to-end floating-point FFT PBS decoding-error bound: instantiates
`succProbability_approxPBSDecodeErrorGame_le_of_subgaussian` directly with
`floatNegacyclicMul M w nInv` at degree `d = 2 ^ m`, propagating `fftNegacyclicErrorBound` into
`approxPBSNoiseBound`. Derives `NeZero (2 ^ m)` internally. -/
theorem succProbability_approxPBSDecodeErrorGame_le_of_floatFFT
    {m q ℓ ℓ_ks n p : ℕ} [NeZero q] [NeZero p]
    {Ω_bk Ω_ks : Type*} [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks B_S B_in B_rgsw B_err B_lweks : ℕ) {u δ_w δ_n : ℝ}
    (M : FloatRealModel u) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ m = -1) (w : ℕ → ℂ) (nInv : ℂ)
    (hw : ∀ j : ℕ, j < 2 ^ m → ‖w j - ω₀ ^ j‖ ≤ δ_w)
    (hn : ‖nInv - (2 ^ (m + 1) : ℂ)⁻¹‖ ≤ δ_n * ‖(2 ^ (m + 1) : ℂ)⁻¹‖)
    (hB : fftNegacyclicErrorBound m u δ_w δ_n (2 ^ b_g - 1) (q / 2) + 1 / 2 < (B_err : ℝ) + 1)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ks : ∀ jr, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f) (msg : ZMod (2 * 2 ^ m))
    (outMsg : ZMod p) (hfm : f msg = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ((2 ^ m : ℕ) : ℚ) / q * B_in +
        (msg.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q + (1 + (n : ℚ)) / 2 →
      f (msg + (δ : ZMod (2 * 2 ^ m))) = f msg)
    (hbudget :
      2 * p * approxPBSNoiseBound n (2 ^ m) b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (δ_S δ_in : ℝ≥0)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ i, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (approxPBSDecodeErrorGame b_g b_ks (floatNegacyclicMul M w nInv) sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk)
      ((Probability.PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      f msg outMsg).succProbability ≤
      δ_S + δ_in +
        Real.toNNReal ((2 * n * ℓ * (2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  exact succProbability_approxPBSDecodeErrorGame_le_of_subgaussian b_g b_ks B_S B_in B_rgsw B_err
    B_lweks (floatNegacyclicMul M w nInv)
    (isApproxNegacyclicMul_floatNegacyclicMul M ω₀ hω₀ w nInv hw hn hB)
    sInLaw sRLWELaw inErrLaw val_bk μ_bk σ_bk val_ks μ_ks σ_ks hsub_bk hsub_ks hq_g hq_ks
    f hf msg outMsg hfm hflat hbudget δ_S δ_in hS hin

/-- Exact `= 1` half-modulus input-overflow failure for `approxPBSDecodeErrorGame`: when
`2 * d ∣ q`, `outMsg ≠ -outMsg`, and `inErrLaw = PMF.pure (q / 2)`, every key and secret in
support decodes to `-outMsg ≠ outMsg`, forcing failure probability `1` (without requiring
`p ∣ q`). -/
theorem succProbability_approxPBSDecodeErrorGame_halfModulus_eq_one
    {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_g b_ks B_S B_rgsw B_err B_lweks : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ i, |S.coeffs i| ≤ (B_S : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + (n : ℚ)) / 2 → f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    (approxPBSDecodeErrorGame b_g b_ks mul sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ))
      bkErrLaw kskErrLaw f m outMsg).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold approxPBSDecodeErrorGame
  refine (toOuterMeasure_approxPBS_bind_le b_g b_ks B_S B_rgsw B_lweks sInLaw sRLWELaw
    (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw {e | e ≠ ((q / 2 : ℕ) : ℤ)} 0 0 0 0 {false} _
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (hS_supp _ h)).le
    (by simp)
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (hbk_supp _ h)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (hksk_supp _ h)).le
    fun s_in S a_in e_in ek hS' he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ ⟨e_ksk, hksk_ek, he_ksk⟩ => ?_
    ).trans_eq (by simp)
  have he_eq : e_in = ((q / 2 : ℕ) : ℤ) := not_ne_iff.mp he_in
  subst he_eq
  let ct_in : LWECiphertext n q := lweEncrypt (binarySecret q s_in) a_in
    (((m.val * (q / (2 * d)) : ℕ) : ZMod q) + (((q / 2 : ℕ) : ℤ) : ZMod q))
  have hct : ct_in.phase (binarySecret q s_in) =
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + (q / 2 : ℕ) : ℤ) : ZMod q) := by
    rw [phase_lweEncrypt]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hflat' : ∀ δ : ℤ, |(δ : ℚ)| ≤ 0 + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = f (m + (d : ZMod (2 * d))) := fun δ hδ => by
    have hW : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast BitString.weight_le_length s_in
    rw [add_right_comm, hf, hf]
    exact congrArg Neg.neg (hflat δ (hδ.trans (by
      rw [zero_add]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl hW) (by norm_num))))
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ := approxPBS_correct b_g b_ks B_rgsw B_S B_err B_lweks hq_g
    hq_ks mul hmul S hS' s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk f hf ct_in
    (m + (d : ZMod (2 * d))) _ 0 hct (exists_halfModulus_scaled_eq hdq m) hflat'
  have hdec : ZMod.modulusSwitch p
      ((approxPBS b_g b_ks mul ek.bk ek.ksk f ct_in).phase (binarySecret q s_in)) = -outMsg := by
    rw [hpbs_ph, hf m, hfm]
    exact modulusSwitch_neg_scaled_add_eq outMsg hpbs_bd hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  rw [hdec]
  exact hne.symm

/-! ### 3. Concrete Non-Degenerate Float-FFT Witnesses (`m = 2, d = 4, n = 2, p = 3, q = 2 ^ 20`) -/

private def witSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witSign_le (b : Bool) : |witSign b| ≤ (1 : ℤ) := by
  cases b <;> simp [witSign]

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 4) :=
  (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witSign (ω i)

private noncomputable def witCoinBK : Fin 2 → RGSWCoeffIdx 4 20 → PMF Bool :=
  fun _ _ => PMF.uniformOfFintype Bool

private noncomputable def witCoinKSK : Fin 4 × Fin 20 → PMF Bool :=
  fun _ => PMF.uniformOfFintype Bool

private def witNegLUT : ZMod (2 * 4) → ZMod (2 ^ 20) := fun x =>
  if x.val < 4 then -((2 * (2 ^ 20 / 3) : ℕ) : ZMod (2 ^ 20))
  else ((2 * (2 ^ 20 / 3) : ℕ) : ZMod (2 ^ 20))

private theorem witNegLUT_isNeg : IsNegacyclicLUT 4 (2 ^ 20) witNegLUT := fun k => by
  fin_cases k <;> decide

private theorem witNegLUT_flat {tol : ℚ} (htol : tol < 2) :
    ∀ δ : ℤ, |(δ : ℚ)| ≤ tol → witNegLUT (6 + (δ : ZMod (2 * 4))) = witNegLUT 6 := fun δ hδ => by
  have hlt2 : |δ| < 2 := by exact_mod_cast (lt_of_le_of_lt hδ htol : |(δ : ℚ)| < (2 : ℤ))
  have ⟨h1, h2⟩ := abs_lt.mp hlt2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

private theorem witPoly_bd {S : Negacyclic ℤ 4} (h : S ∈ witCoinPolyLaw.support) (i : Fin 4) :
    |S.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witSign_le (ω i)

private theorem wit_m2_floatFFT_lt_one {u : ℝ} (hu : 0 ≤ u) (B_err : ℕ)
    (hB : fftNegacyclicErrorBound 2 u u 0 (2 ^ 1 - 1) (2 ^ 20 / 2) + 1 / 2 < (B_err : ℝ) + 1)
    (hbudget :
      2 * 3 * approxPBSNoiseBound 2 (2 ^ 2) 1 20 89 1 B_err 1 20 89 +
        2 * (3 - 1) * (2 ^ 20 % 3) < 2 ^ 20) :
    let ω₀ : ℂ := Cslib.Query.complexRootPowTwo 2
    (approxPBSDecodeErrorGame (d := 2 ^ 2) (q := 2 ^ 20) 1 1
      (floatNegacyclicMul (FloatRealModel.mulOneAdd u hu) (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹)
      (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw
      ((PMF.uniformOfFintype Bool).map witSign)
      (bkErrLawOfCoeff witSign witCoinBK)
      ((Probability.PMF.pi witCoinKSK).map fun ω j r => witSign (ω (j, r)))
      witNegLUT 6 (2 : ZMod 3)).succProbability < 1 := by
  intro ω₀
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ((2 ^ 2 : ℕ) : ℚ) / 2 ^ 20 * (1 : ℕ) +
        ((6 : ZMod (2 * 2 ^ 2)).val : ℚ) * ((2 ^ 20 % (2 * 2 ^ 2) : ℕ) : ℚ) / 2 ^ 20 +
        (1 + (2 : ℚ)) / 2 →
      witNegLUT (6 + (δ : ZMod (2 * 2 ^ 2))) = witNegLUT 6 :=
    witNegLUT_flat (by norm_num [show (6 : ZMod (2 * 2 ^ 2)).val = 6 by decide])
  have hS0 : witCoinPolyLaw.toOuterMeasure {S | ¬ ∀ i, |S.coeffs i| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ h => not_not.mpr (witPoly_bd h)).le
  have hin0 : ((PMF.uniformOfFintype Bool).map witSign).toOuterMeasure
      {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ h => by
      obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact not_not.mpr (abs_witSign_le b)).le
  have hle := succProbability_approxPBSDecodeErrorGame_le_of_floatFFT
    (m := 2) (q := 2 ^ 20) (ℓ := 20) (ℓ_ks := 20) (n := 2) (p := 3)
    1 1 1 1 89 B_err 89 (FloatRealModel.mulOneAdd u hu) ω₀
    (Cslib.Query.complexRootPowTwo_pow_eq_neg_one 2) (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹
    (fun _ _ => by
      simp only [sub_self, norm_zero]
      exact hu)
    (by simp only [sub_self, norm_zero, zero_mul, le_rfl]) hB
    (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw
    ((PMF.uniformOfFintype Bool).map witSign)
    witSign witCoinBK 1 witSign witCoinKSK 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (by decide) (by decide) witNegLUT witNegLUT_isNeg 6 (2 : ZMod 3) (by decide) hflat
    hbudget 0 0 hS0 hin0
  refine hle.trans_lt ?_
  have hexp : (4051 : ℝ) < Real.exp 4050 := by
    linarith [Real.add_one_lt_exp (x := 4050) (by norm_num)]
  have harg : -((89 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -4050 := by norm_num
  have hpos := Real.exp_pos 4050
  rw [harg, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_zero, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.exp_neg]
  norm_num
  have hsum : (320 : ℝ) * (2 * (Real.exp 4050)⁻¹) + 80 * (2 * (Real.exp 4050)⁻¹) =
      800 / Real.exp 4050 := by ring
  rw [hsum, div_lt_one hpos]
  linarith

-- Witness 1a (`< 1` IEEE-754 binary64 Float-FFT PBS sub-Gaussian witness, `B_err = 0`):
-- `m = 2, d = 4, n = 2, p = 3, q = 2 ^ 20`, `b_g = b_ks = 1, ℓ = ℓ_ks = 20`,
-- `B_rgsw = B_lweks = 89`, `σ = 1`, `msg = 6`, `outMsg = 2 ≠ 0`, genuinely inexact
-- `FloatRealModel.mulOneAdd u`, and explicit `Cslib.Query.complexRootPowTwo 2`.
private example :
    let u64 : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    let ω₀ : ℂ := Cslib.Query.complexRootPowTwo 2
    (approxPBSDecodeErrorGame (d := 2 ^ 2) (q := 2 ^ 20) 1 1
      (floatNegacyclicMul (FloatRealModel.mulOneAdd u64 (by positivity))
        (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹)
      (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw
      ((PMF.uniformOfFintype Bool).map witSign)
      (bkErrLawOfCoeff witSign witCoinBK)
      ((Probability.PMF.pi witCoinKSK).map fun ω j r => witSign (ω (j, r)))
      witNegLUT 6 (2 : ZMod 3)).succProbability < 1 := by
  intro u64 _
  refine wit_m2_floatFFT_lt_one (u := u64) (by positivity) 0 ?_ (by decide)
  have h := fftNegacyclicErrorBound_le_linear (m := 2) (B_x := 2 ^ 1 - 1) (B_y := 2 ^ 20 / 2)
    (u := u64) (by positivity) (by norm_num [u64])
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith [h.trans_lt (by norm_num [u64] : _ < (1 / 2 : ℝ))]

-- Witness 1b (`< 1` IEEE-754 binary32 Float-FFT PBS sub-Gaussian witness, nonzero `B_err = 67`):
-- same parameters and genuinely inexact `FloatRealModel.mulOneAdd u` at `u = 2 ^ (-24)`.
private example :
    let u32 : ℝ := (2 : ℝ) ^ (-24 : ℤ)
    let ω₀ : ℂ := Cslib.Query.complexRootPowTwo 2
    (approxPBSDecodeErrorGame (d := 2 ^ 2) (q := 2 ^ 20) 1 1
      (floatNegacyclicMul (FloatRealModel.mulOneAdd u32 (by positivity))
        (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹)
      (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw
      ((PMF.uniformOfFintype Bool).map witSign)
      (bkErrLawOfCoeff witSign witCoinBK)
      ((Probability.PMF.pi witCoinKSK).map fun ω j r => witSign (ω (j, r)))
      witNegLUT 6 (2 : ZMod 3)).succProbability < 1 := by
  intro u32 _
  refine wit_m2_floatFFT_lt_one (u := u32) (by positivity) 67 ?_ (by decide)
  have h := fftNegacyclicErrorBound_le_linear (m := 2) (B_x := 2 ^ 1 - 1) (B_y := 2 ^ 20 / 2)
    (u := u32) (by positivity) (by norm_num [u32])
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith [h.trans_lt (by norm_num [u32] : _ < (67 + 1 / 2 : ℝ))]

-- Witness 2 (`= 1` half-modulus shift sharpness with IEEE-754 binary32 `floatNegacyclicMul` at
-- `B_err = 67`): same `m = 2, d = 4, n = 2, p = 3, q = 2 ^ 20` (`2 * 4 ∣ q`), `msg = 6`,
-- `outMsg = 2 ≠ -2`, `B_rgsw = B_lweks = 1`, exact failure probability `1`.
private example :
    let u32 : ℝ := (2 : ℝ) ^ (-24 : ℤ)
    let ω₀ : ℂ := Cslib.Query.complexRootPowTwo 2
    let M32 := FloatRealModel.mulOneAdd u32 (by positivity)
    let bkLaw := bkErrLawOfCoeff witSign witCoinBK
    let kskLaw := (Probability.PMF.pi witCoinKSK).map fun ω j r => witSign (ω (j, r))
    (approxPBSDecodeErrorGame (d := 2 ^ 2) (q := 2 ^ 20) 1 1
      (floatNegacyclicMul M32 (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹)
      (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw (PMF.pure ((2 ^ 20 / 2 : ℕ) : ℤ))
      bkLaw kskLaw witNegLUT 6 (2 : ZMod 3)).succProbability = 1 := by
  intro u32 ω₀ M32 bkLaw kskLaw
  have hb32 : fftNegacyclicErrorBound 2 u32 u32 0 (2 ^ 1 - 1) (2 ^ 20 / 2) + 1 / 2 <
      ((67 : ℕ) : ℝ) + 1 := by
    have h := fftNegacyclicErrorBound_le_linear (m := 2) (B_x := 2 ^ 1 - 1) (B_y := 2 ^ 20 / 2)
      (u := u32) (by positivity) (by norm_num [u32])
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith [h.trans_lt (by norm_num [u32] : _ < (67 + 1 / 2 : ℝ))]
  have hmul32 := isApproxNegacyclicMul_floatNegacyclicMul M32 ω₀
    (Cslib.Query.complexRootPowTwo_pow_eq_neg_one 2) (fun j => ω₀ ^ j) (2 ^ 3 : ℂ)⁻¹
    (fun _ _ => by
      simp only [sub_self, norm_zero]
      positivity)
    (by simp only [sub_self, norm_zero, zero_mul, le_rfl]) hb32
  exact succProbability_approxPBSDecodeErrorGame_halfModulus_eq_one
    1 1 1 1 67 1 _ hmul32 (PMF.uniformOfFintype (Fin 2 → Bool)) witCoinPolyLaw bkLaw kskLaw
    (by decide) (by decide) (by decide) (fun _ h => witPoly_bd h)
    (fun _ h => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact fun _ _ _ => ⟨abs_witSign_le _, abs_witSign_le _⟩)
    (fun _ h => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact fun _ _ => abs_witSign_le _)
    witNegLUT witNegLUT_isNeg 6 (2 : ZMod 3) (by decide) (by decide)
    (witNegLUT_flat (by norm_num)) (by decide)

end Cslib.Crypto.RLWE.TFHE
