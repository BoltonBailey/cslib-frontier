/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decoding-Error Game, Sub-Gaussian Tails, and Coefficient-`0` Simulation for Multi-Key TFHE

Probabilistic decoding-error bounds, exact half-modulus sharpness, and coefficient-`0` partial
decryption smudging simulation for the `k`-party multi-key TFHE programmable bootstrapping `mkPBS`
of `CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE` (background:
[ChillottiGamaGeorgievaIzabachene2016], [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]):

1. **Evaluation key laws and decoding-error game** (`MKTFHEEvalKey`, `mkPKOfErr`, `mkUniEncOfErr`,
   `mkTFHEEvalKeyLaw`, `mkPBSDecodeErrorGame`): constructs per-party public keys and uni-encryption
   bootstrapping keys via `kskEncrypt` relative to uniform shared CRS vectors `(a, a')`, and defines
   the decoding-failure experiment for `mkPBS` followed by 1-round `mkPartial 1` + `mkCombine` and
   `ZMod.modulusSwitch p` on coefficient `0`.
2. **Union bounds, sub-Gaussian tails, and half-modulus sharpness**
   (`succProbability_mkPBSDecodeErrorGame_le`,
   `succProbability_mkPBSDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkPBSDecodeErrorGame_halfModulus_eq_one`): bounds the decoding-failure
   probability by the sum of the eight per-component tail probabilities (LWE secret Hamming weight,
   RLWE secret `ℓ_∞`, input error, uni-encryption randomness, public-key and uni-encryption errors,
   and smudging noise); specializes independent sub-Gaussian key-error coefficients (background:
   [Vershynin2018], [Hoeffding1963]) to exponential `ℓ_∞` union bounds via
   `PMF.toOuterMeasure_map_pi_le_of_subgaussian`; and proves exact `= 1` failure when `2 * d ∣ q`,
   the input error is shifted by `q / 2`, and `outMsg ≠ -outMsg`.
3. **Coefficient-`0` partial-decryption smudging simulation** (`mkPBSPartialCoeff0Real`,
   `mkPBSPartialCoeff0Sim`, `mkPartialCoeff0_closeTo_singleHonest`,
   `mkPBSPartialCoeff0_closeTo_singleHonest`, `mkPBSCombineCoeff0Real`, `mkPBSCombineCoeff0Sim`,
   `mkCombineCoeff0_closeTo_of_ne_univ`, `mkPBSCombineCoeff0_closeTo_of_ne_univ`): because non-zero
   coefficients of `mkPBS` carry rotated `TFHE.testPoly f` entries, parties expose only coefficient
   `0` of their `mkPartial 1` shares. Projecting `ThresholdFHE.polyUniformPMF d B_sm` to coefficient
   `0` reduces smudging to a `1`-dimensional box (`BoxSmudging.smudging_closeTo` on `Fin 1`), giving
   direct `ℝ≥0` `CloseTo` distance `((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` with no factor
   of `d` (with `B_v = k * n * mkExtProdNoiseBound ...` for `mkPBS`), both for full individual
   coefficient-`0` shares against `k - 1` corruptions and for combined coefficient-`0` outputs
   against any proper coalition `C ≠ Finset.univ`.

## Scope

* All decoding-error bounds feed the deterministic worst-case budget of `mkPBS_decode_correct`:
  each secret, randomness, error, and smudging family is controlled entrywise in `ℓ_∞` (and the
  binary LWE secret through its total Hamming weight `W`), and the component tails are added.
  No variance-based or central-limit blind-rotation noise bound is proved here.
* **Zero-proxy convention.** As in `CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNoise`,
  `succProbability_mkPBSDecodeErrorGame_le_of_subgaussian` takes no positivity hypothesis on the
  variance proxies `(σ_b, σ_d, σ_f)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding
  the trivial per-coordinate bound `2 * exp 0 = 2`.
* The simulation theorems cover static passive (honest-but-curious) single-query partial decryption
  on coefficient `0` for fixed ciphertexts and fixed per-party secrets; adaptive queries,
  distributed key generation, PPT simulator certificates, and computational RLWE or circular
  security assumptions are outside scope.
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHE` provides deterministic worst-case `ℓ_∞`
    bounds for `mkPBS` and `mkPBS_decode_correct`.
  - `CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic` and
    `CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation` simulate full-polynomial partial
    shares and `Q`-query combined outputs with statistical distance scaling by the ring degree `d`,
    whereas coefficient-`0` extraction here avoids leaking rotated `testPoly` entries and removes
    the factor of `d` from the smudging bound.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` and
    `CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNoise` treat single-key TFHE
    decoding-error games without multi-key CRS keys or partial-decryption smudging.
* No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKTFHEEvalKey`: shared CRS `(crsA, crsA')`, per-party public keys
  `pk`, and per-party uni-encryption bootstrapping keys `bk`.
* `Cslib.Crypto.RLWE.MultiKey.mkPKOfErr`, `Cslib.Crypto.RLWE.MultiKey.mkUniEncOfErr`: `kskEncrypt`
  constructors for per-party public keys and `MKUniEnc` bootstrapping keys.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEEvalKeyLaw`: joint sampling law of `MKTFHEEvalKey` over uniform
  CRS vectors `(a, a')` and caller-supplied randomness and key-error laws.
* `Cslib.Crypto.RLWE.MultiKey.mkPBSDecodeErrorGame`: decoding-failure experiment for `mkPBS` with
  1-round smudged `mkPartial 1` + `mkCombine` and `ZMod.modulusSwitch p` on coefficient `0`.
* `Cslib.Crypto.RLWE.MultiKey.mkPBSPartialCoeff0Real`,
  `Cslib.Crypto.RLWE.MultiKey.mkPBSPartialCoeff0Sim`: real and simulated single-honest-party
  coefficient-`0` partial-decryption transcripts.
* `Cslib.Crypto.RLWE.MultiKey.mkPBSCombineCoeff0Real`,
  `Cslib.Crypto.RLWE.MultiKey.mkPBSCombineCoeff0Sim`: real and simulated proper-coalition combined
  coefficient-`0` transcripts paired with corrupt smudging coins.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkPBSDecodeErrorGame_le`: eight-tail union bound on
  the success probability of `mkPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkPBSDecodeErrorGame_le_of_subgaussian`: exponential
  `ℓ_∞` decoding-error bound under independent sub-Gaussian key-error coefficients.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkPBSDecodeErrorGame_halfModulus_eq_one`: exact `= 1`
  decoding failure under the half-modulus input shift when `2 * d ∣ q` and `outMsg ≠ -outMsg`.
* `Cslib.Crypto.RLWE.MultiKey.mkPartialCoeff0_closeTo_singleHonest`,
  `Cslib.Crypto.RLWE.MultiKey.mkPBSPartialCoeff0_closeTo_singleHonest`: unconditional
  single-honest-party coefficient-`0` smudging simulation with bound
  `((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`).
* `Cslib.Crypto.RLWE.MultiKey.mkCombineCoeff0_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkPBSCombineCoeff0_closeTo_of_ne_univ`: unconditional
  proper-coalition (`C ≠ Finset.univ`) combined coefficient-`0` smudging simulation with bound
  `((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`).

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012: multi-key and threshold
  partial-decryption noise smudging.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018: threshold partial
  decryption simulation.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016:
  TFHE programmable bootstrapping.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 1963: sub-Gaussian bounds for bounded errors.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press 2018: sub-Gaussian tails.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped _root_.Matrix NNReal ENNReal

/-! ### 1. Evaluation Key Laws and Decoding-Error Game -/

/-- Multi-key TFHE evaluation key bundle: shared CRS vectors `(crsA, crsA')`, per-party public keys
`pk`, and per-party uni-encryption bootstrapping keys `bk`. -/
structure MKTFHEEvalKey (k d q ℓ n : ℕ) where
  /-- Shared CRS vector `a` used for public keys and uni-encryption `dVec` components. -/
  crsA : Fin ℓ → Negacyclic (ZMod q) d
  /-- Shared CRS vector `a'` used for uni-encryption `fVec` components. -/
  crsA' : Fin ℓ → Negacyclic (ZMod q) d
  /-- Per-party public-key body vectors `pk j t = crsA t * s j + eb j t`. -/
  pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d
  /-- Per-party uni-encryption bootstrapping keys encrypting each binary LWE secret bit. -/
  bk : Fin k → Fin n → MKUniEnc d q ℓ

/-- Per-party public-key body vector built via `kskEncrypt` under CRS `a`, secret `s_j`, and
integer error vector `eb_j`. -/
@[expose] def mkPKOfErr {d q ℓ : ℕ} (b : ℕ) (a : Fin ℓ → Negacyclic (ZMod q) d)
    (s_j : Negacyclic (ZMod q) d) (eb_j : Fin ℓ → Negacyclic ℤ d) :
    Fin ℓ → Negacyclic (ZMod q) d :=
  fun t => ((kskEncrypt b s_j 0 a eb_j).entries t).body

/-- Multi-key uni-encryption of `μ` under party secret `s_i` and auxiliary randomness `r`, built
from `kskEncrypt` relative to CRS `(a, a')` and integer error vectors `(ed, ef)`. -/
@[expose] def mkUniEncOfErr {d q ℓ : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s_i r μ : Negacyclic (ZMod q) d) (ed ef : Fin ℓ → Negacyclic ℤ d) : MKUniEnc d q ℓ where
  dVec := fun t => ((kskEncrypt b r μ a ed).entries t).body
  fVec := fun t => ((kskEncrypt b s_i r a' ef).entries t).body

/-- Joint sampling distribution of `MKTFHEEvalKey` given per-party RLWE secrets `s` and binary LWE
secrets `s_in`: draws uniform CRS vectors `(a, a')`, auxiliary randomness `r`, and integer key
errors `(eb, ed, ef)`, then builds `pk` and `bk` via `mkPKOfErr` and `mkUniEncOfErr`. -/
@[expose] noncomputable def mkTFHEEvalKeyLaw {k d q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (s : Fin k → Negacyclic ℤ d) (s_in : Fin k → Fin n → Bool)
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)) :
    PMF (MKTFHEEvalKey k d q ℓ n) := do
  let a ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let a' ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let r ← rLaw
  let eb ← ebLaw
  let ed ← edLaw
  let ef ← efLaw
  pure
    { crsA := a
      crsA' := a'
      pk := fun j => mkPKOfErr b a (castPoly (s j)) (eb j)
      bk := fun i j => mkUniEncOfErr b a a' (castPoly (s i)) (castPoly (r i j))
        (if s_in i j then 1 else 0) (ed i j) (ef i j) }

/-- Decoding-error game for `k`-party multi-key TFHE programmable bootstrapping: samples binary LWE
secrets `s_in`, integer RLWE secrets `s`, uniform `k`-party LWE masks `a_lwe`, input error `e_in`,
a multi-key evaluation key `ek` from `mkTFHEEvalKeyLaw`, and smudging polynomials `e_sm`; encrypts
slot `m` scaled by `q / (2 * d)` with error `e_in`, runs `mkPBS`, combines `mkPartial 1` shares via
`mkCombine`, and reports whether `ZMod.modulusSwitch p` on coefficient `0` differs from `outMsg`. -/
@[expose] noncomputable def mkPBSDecodeErrorGame {k d q ℓ n p : ℕ} [NeZero d] [NeZero q]
    (b : ℕ) (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (smLaw : PMF (Fin k → Negacyclic ℤ d))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let a_lwe ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw
  let e_sm ← smLaw
  let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct := mkPBS b ek.crsA ek.crsA' ek.pk ek.bk f a_lwe b_lwe
  pure (decide (ZMod.modulusSwitch p
    ((mkCombine ct fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)).coeffs 0) ≠ outMsg))

/-! ### 2. Union-Bound, Sub-Gaussian, and Half-Modulus Decoding-Error Theorems -/

/-- Eight-tail union bound for experiments sampling `(s_in, s, a_lwe, e_in, ek, e_sm)` via
`mkTFHEEvalKeyLaw`: if the bad events have probabilities at most `δ_sIn`, `δ_s`, `δ_in`, `δ_r`,
`δ_b`, `δ_d`, `δ_f`, and `δ_sm`, and the continuation avoids `ev` on all good outcomes, then the
outer measure of `ev` is at most the sum of the eight tails. -/
private theorem toOuterMeasure_mkTFHE_bind_le {k d q ℓ n : ℕ} [NeZero q]
    (b B_s B_r B_b B_d B_f B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (smLaw : PMF (Fin k → Negacyclic ℤ d))
    (badSIn : Set (Fin k → Fin n → Bool)) (badIn : Set ℤ)
    (δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_sm : ℝ≥0) (ev : Set Bool)
    (cont : (Fin k → Fin n → Bool) → (Fin k → Negacyclic ℤ d) → (Fin k → Fin n → ZMod q) →
      ℤ → MKTFHEEvalKey k d q ℓ n → (Fin k → Negacyclic ℤ d) → PMF Bool)
    (hsIn : sInLaw.toOuterMeasure badSIn ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hgood : ∀ s_in s a_lwe e_in ek e_sm, s_in ∉ badSIn → (∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)) →
      e_in ∉ badIn → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      (∃ (eb : Fin k → Fin ℓ → Negacyclic ℤ d) (r : Fin k → Fin n → Negacyclic ℤ d)
          (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d),
        (∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨ek.crsA t, ek.pk j t⟩⟩ (eb j)) ∧
        (∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)) ∧
        (∀ i j, IsMKUniEnc b ek.crsA ek.crsA' (castPoly (s i)) (castPoly (r i j))
          (if s_in i j then 1 else 0) (ek.bk i j) (ed i j) (ef i j)) ∧
        (∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)) ∧
        (∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)) ∧
        (∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ))) →
      (cont s_in s a_lwe e_in ek e_sm).toOuterMeasure ev ≤ 0) :
    ((do
      let s_in ← sInLaw
      let s ← sLaw
      let a_lwe ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_in ← inErrLaw
      let ek ← mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw
      let e_sm ← smLaw
      cont s_in s a_lwe e_in ek e_sm).toOuterMeasure ev).toNNReal ≤
      δ_sIn + δ_s + δ_in + δ_r + δ_b + δ_d + δ_f + δ_sm := by
  have houter :
      (do
        let s_in ← sInLaw
        let s ← sLaw
        let a_lwe ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
        let e_in ← inErrLaw
        let ek ← mkTFHEEvalKeyLaw b s s_in rLaw ebLaw edLaw efLaw
        let e_sm ← smLaw
        cont s_in s a_lwe e_in ek e_sm).toOuterMeasure ev ≤
        (δ_sIn : ℝ≥0∞) + (δ_s + (δ_in + (δ_r + (δ_b + (δ_d + (δ_f + δ_sm)))))) := by
    simp only [mkTFHEEvalKeyLaw, pmf_norm]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badSIn ev _ fun s_in _ hs_in =>
      (PMF.toOuterMeasure_bind_le_add sLaw _ _ ev _ fun s _ hs' =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a_lwe =>
        (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev _ fun e_in _ he_in =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a' =>
          (PMF.toOuterMeasure_bind_le_add rLaw _ _ ev _ fun r _ hr' =>
            (PMF.toOuterMeasure_bind_le_add ebLaw _ _ ev _ fun eb _ heb' =>
              (PMF.toOuterMeasure_bind_le_add edLaw _ _ ev _ fun ed _ hed' =>
                (PMF.toOuterMeasure_bind_le_add efLaw _ _ ev _ fun ef _ hef' =>
                  (PMF.toOuterMeasure_bind_le_add smLaw _ _ ev 0 fun e_sm _ hsm' =>
                    hgood s_in s a_lwe e_in _ e_sm hs_in (not_not.mp hs') he_in (not_not.mp hsm')
                      ⟨eb, r, ed, ef, fun j => isKSK_kskEncrypt _ _ _ _ _, not_not.mp heb',
                        fun i j => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
                        not_not.mp hr', not_not.mp hed', not_not.mp hef'⟩).trans
                    (by simpa only [add_zero] using hsm)).trans
                  (add_le_add hef le_rfl)).trans
                (add_le_add hed le_rfl)).trans
              (add_le_add heb le_rfl)).trans
            (add_le_add hr le_rfl)).trans
          (add_le_add hin le_rfl)).trans
        (add_le_add hs le_rfl)).trans
      (add_le_add hsIn le_rfl)
  refine (?_ : _ ≤ δ_sIn + (δ_s + (δ_in + (δ_r + (δ_b + (δ_d + (δ_f + δ_sm))))))).trans_eq
    (by ac_rfl)
  ennreal_to_nnreal using houter

/-- Eight-tail union bound on `mkPBSDecodeErrorGame`: under gadget coverage `q ≤ 2 ^ (ℓ * b)`,
a negacyclic lookup table `f` encoding `outMsg` at `m` and flat within
`2 * d / q * B_in + m.val * (q % (2 * d)) / q + (1 + W) / 2` around `m`, and the strict decoding
noise budget `2 * p * (k * n * mkExtProdNoiseBound + k * B_sm) + 2 * (p - 1) * (q % p) < q`,
the decoding-error probability is at most `δ_sIn + δ_s + δ_in + δ_r + δ_b + δ_d + δ_f + δ_sm`. -/
theorem succProbability_mkPBSDecodeErrorGame_le {k d q ℓ n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b W B_in B_s B_r B_b B_d B_f B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (smLaw : PMF (Fin k → Negacyclic ℤ d))
    (hq : q ≤ 2 ^ (ℓ * b)) (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in +
        (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : 2 * p * (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm) +
      2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_sm : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (heb : ebLaw.toOuterMeasure {eb | ¬ ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hed : edLaw.toOuterMeasure {ed | ¬ ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hef : efLaw.toOuterMeasure {ef | ¬ ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkPBSDecodeErrorGame b sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw smLaw f m
      outMsg).succProbability ≤ δ_sIn + δ_s + δ_in + δ_r + δ_b + δ_d + δ_f + δ_sm := by
  change ((mkPBSDecodeErrorGame b sInLaw sLaw inErrLaw rLaw ebLaw edLaw efLaw smLaw f m
    outMsg) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_mkTFHE_bind_le b B_s B_r B_b B_d B_f B_sm sInLaw sLaw inErrLaw rLaw ebLaw
    edLaw efLaw smLaw _ _ δ_sIn δ_s δ_in δ_r δ_b δ_d δ_f δ_sm {true} _ hsIn hs hin hr heb hed hef
    hsm fun s_in s a_lwe e_in ek e_sm hs_in hs' he_in hsm'
      ⟨eb, r, ed, ef, hpk, heb', hbk, hr', hed', hef'⟩ => ?_
  have hW : ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_in
  have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  have hdec := mkPBS_decode_correct (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B_sm := B_sm) hq ek.crsA ek.crsA' ek.pk s eb hpk hs' heb' s_in r ek.bk ed ef hbk
    hr' hed' hef' f hf a_lwe b_lwe m _ _ outMsg e_sm hsm' (by simp [b_lwe, mkLWEPhase])
    (TFHE.exists_abs_scaled_div_sub_le m hE) (fun δ hδ => htol δ (by linarith)) hfm hbudget
  dsimp only [b_lwe] at hdec ⊢
  rw [hdec, show (pure (decide (outMsg ≠ outMsg)) : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply]
  simp

/-- Exponential decoding-failure bound for `mkPBSDecodeErrorGame` under independent sub-Gaussian
key-error coefficients: `eb`, `ed`, and `ef` are drawn coordinatewise from finite sub-Gaussian
laws with variance proxies `σ_b ^ 2`, `σ_d ^ 2`, and `σ_f ^ 2`, giving exponential `ℓ_∞` tails
scaled by the respective coefficient counts `k * ℓ * d`, `k * n * ℓ * d`, and `k * n * ℓ * d`. -/
theorem succProbability_mkPBSDecodeErrorGame_le_of_subgaussian {k d q ℓ n p : ℕ} [NeZero d]
    [NeZero q] [NeZero p] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b W B_in B_s B_r B_b B_d B_f B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (inErrLaw : PMF ℤ) (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (val : Ω → ℤ) (μ_b : Fin k × Fin ℓ × Fin d → PMF Ω)
    (μ_d μ_f : Fin k × Fin n × Fin ℓ × Fin d → PMF Ω) (σ_b σ_d σ_f : ℝ≥0)
    (smLaw : PMF (Fin k → Negacyclic ℤ d))
    (hsub_b : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_d : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_d ^ 2) (μ_d idx).toMeasure)
    (hsub_f : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_f ^ 2) (μ_f idx).toMeasure)
    (hq : q ≤ 2 ^ (ℓ * b)) (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in +
        (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : 2 * p * (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm) +
      2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_s δ_in δ_r δ_sm : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} ≤ δ_sIn)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hr : rLaw.toOuterMeasure {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hsm : smLaw.toOuterMeasure {e_sm | ¬ ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (mkPBSDecodeErrorGame b sInLaw sLaw inErrLaw rLaw
      ((PMF.pi μ_b).map fun ω j t => Negacyclic.ofCoeffs fun l => val (ω (j, t, l)))
      ((PMF.pi μ_d).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      ((PMF.pi μ_f).map fun ω i j t => Negacyclic.ofCoeffs fun l => val (ω (i, j, t, l)))
      smLaw f m outMsg).succProbability ≤
      δ_sIn + δ_s + δ_in + δ_r +
        Real.toNNReal ((k * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        Real.toNNReal ((k * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2)))) +
        Real.toNNReal ((k * n * ℓ * d : ℝ) *
          (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) +
        δ_sm := by
  refine succProbability_mkPBSDecodeErrorGame_le b W B_in B_s B_r B_b B_d B_f B_sm sInLaw sLaw
    inErrLaw rLaw _ _ _ smLaw hq f hf m outMsg hfm htol hbudget δ_sIn δ_s δ_in δ_r _ _ _ δ_sm
    hsIn hs hin hr ?_ ?_ ?_ hsm
  · refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_b val σ_b B_b hsub_b _ _
      fun ω hω hall => absurd (fun j t l => hall (j, t, l)) hω).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  · refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_d val σ_d B_d hsub_d _ _
      fun ω hω hall => absurd (fun i j t l => hall (i, j, t, l)) hω).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  · refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_f val σ_f B_f hsub_f _ _
      fun ω hω hall => absurd (fun i j t l => hall (i, j, t, l)) hω).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]

/-- Exact `= 1` decoding failure under the half-modulus input shift: when `2 * d ∣ q`, the input
error is the point mass at `q / 2`, `outMsg ≠ -outMsg`, `f` is a negacyclic LUT encoding `outMsg`
at `m` and flat on radius `(1 + W) / 2` around `m`, all secret/randomness/error/smudging laws are
supported within their thresholds, and the strict decoding noise budget holds, `mkPBS` negates
coefficient `0` so `mkPBSDecodeErrorGame` succeeds (fails to decode `outMsg`) with probability `1`.
-/
theorem succProbability_mkPBSDecodeErrorGame_halfModulus_eq_one {k d q ℓ n p : ℕ} [NeZero d]
    [NeZero q] (b W B_s B_r B_b B_d B_f B_sm : ℕ)
    (sInLaw : PMF (Fin k → Fin n → Bool)) (sLaw : PMF (Fin k → Negacyclic ℤ d))
    (rLaw : PMF (Fin k → Fin n → Negacyclic ℤ d))
    (ebLaw : PMF (Fin k → Fin ℓ → Negacyclic ℤ d))
    (edLaw efLaw : PMF (Fin k → Fin n → Fin ℓ → Negacyclic ℤ d))
    (smLaw : PMF (Fin k → Negacyclic ℤ d))
    (hdq : 2 * d ∣ q) (hq : q ≤ 2 ^ (ℓ * b))
    (hsIn_supp : ∀ s_in ∈ sInLaw.support, ∑ i, BitString.weight (s_in i) ≤ W)
    (hs_supp : ∀ s ∈ sLaw.support, ∀ j i, |(s j).coeffs i| ≤ (B_s : ℤ))
    (hr_supp : ∀ r ∈ rLaw.support, ∀ i j l, |(r i j).coeffs l| ≤ (B_r : ℤ))
    (heb_supp : ∀ eb ∈ ebLaw.support, ∀ j t i, |(eb j t).coeffs i| ≤ (B_b : ℤ))
    (hed_supp : ∀ ed ∈ edLaw.support, ∀ i j t l, |(ed i j t).coeffs l| ≤ (B_d : ℤ))
    (hef_supp : ∀ ef ∈ efLaw.support, ∀ i j t l, |(ef i j t).coeffs l| ≤ (B_f : ℤ))
    (hsm_supp : ∀ e_sm ∈ smLaw.support, ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hbudget : 2 * p * (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm) +
      2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + (W : ℚ)) / 2 → f (m + (δ : ZMod (2 * d))) = f m) :
    (mkPBSDecodeErrorGame b sInLaw sLaw (PMF.pure ((q / 2 : ℕ) : ℤ)) rLaw ebLaw edLaw efLaw smLaw
      f m outMsg).succProbability = 1 := by
  let g := mkPBSDecodeErrorGame b sInLaw sLaw (PMF.pure ((q / 2 : ℕ) : ℤ)) rLaw ebLaw edLaw efLaw
    smLaw f m outMsg
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 := by
    let z {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
        μ.toOuterMeasure {x | ¬ P x} ≤ 0 :=
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr (h _ hx)).le
    refine toOuterMeasure_mkTFHE_bind_le b B_s B_r B_b B_d B_f B_sm sInLaw sLaw _ rLaw ebLaw edLaw
      efLaw smLaw {s_in | ¬ ∑ i, BitString.weight (s_in i) ≤ W} {e | e ≠ ((q / 2 : ℕ) : ℤ)}
      0 0 0 0 0 0 0 0 {false} _ (z hsIn_supp) (z hs_supp) (by simp) (z hr_supp) (z heb_supp)
      (z hed_supp) (z hef_supp) (z hsm_supp)
      fun s_in s a_lwe e_in ek e_sm hs_in hs' he_in hsm'
        ⟨eb, r, ed, ef, hpk, heb', hbk, hr', hed', hef'⟩ => ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hout0 : (0 : ZMod 0) ≠ outMsg := fun h => hne (by rw [← h, neg_zero])
      simp [ZMod.modulusSwitch, hout0]
    · have : NeZero p := ⟨hp.ne'⟩
      obtain rfl := not_ne_iff.mp he_in
      have hW : ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ) ≤ W := by
        exact_mod_cast not_not.mp hs_in
      let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (s_in i)) +
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q)
      obtain ⟨e_br, hbr_ph, hbr_bd⟩ := mkPBS_correct hq ek.crsA ek.crsA' ek.pk s eb hpk hs' heb'
        s_in r ek.bk ed ef hbk hr' hed' hef' f hf a_lwe b_lwe (m + (d : ZMod (2 * d))) _ 0
        (by simp [b_lwe, mkLWEPhase]) (TFHE.exists_halfModulus_scaled_eq hdq m) fun δ hδ => by
          rw [add_right_comm, hf, hf, htol δ (by linarith)]
      have he_tot : |e_br.coeffs 0 - ∑ i : Fin k, (e_sm i).coeffs 0| ≤
          ((k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm : ℕ) : ℤ) := by
        have hsm_sum : |∑ i : Fin k, (e_sm i).coeffs 0| ≤ (k : ℤ) * B_sm := by
          simpa only [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul] using
            Negacyclic.abs_sum_coeffs_le Finset.univ e_sm 0 fun i _ => hsm' i 0
        simpa only [Nat.cast_add, Nat.cast_mul] using
          (abs_sub (e_br.coeffs 0) _).trans (add_le_add (hbr_bd 0) hsm_sum)
      dsimp only [b_lwe] at hbr_ph ⊢
      rw [mkCombine_eq, Nat.cast_one, one_smul, Negacyclic.coeffs_sub, Pi.sub_apply, hbr_ph, hf,
        hfm, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sum, Finset.sum_apply,
        add_sub_assoc, ← Int.cast_sub,
        TFHE.modulusSwitch_neg_scaled_add_eq outMsg he_tot hbudget]
      simp [hne.symm]
  have hfail : g.failProbability ≤ 0 := by
    rw [Game.failProbability, ← PMF.toOuterMeasure_apply_singleton]
    exact hnn.trans (by simp)
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

/-! ### 3. Coefficient-`0` Partial-Decryption Smudging Simulation -/

/-- Marginal distribution of coefficient `0` of `ThresholdFHE.polyUniformPMF d B_sm`: equals the
`1`-dimensional uniform box sampler `sampleBox (Fin 1) B_sm` evaluated at `0`. -/
private theorem polyUniformPMF_map_coeff0 (d B_sm : ℕ) [NeZero d] :
    (ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0) =
      (ProbComp.eval (sampleBox (Fin 1) B_sm)).map (fun v => v 0) := by
  have : NeZero (2 * B_sm + 1) := ⟨by omega⟩
  have h1 : (ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0) =
      (PMF.uniformOfFintype (ZMod (2 * B_sm + 1))).map (fun a => (a.val : ℤ) - B_sm) := by
    rw [ThresholdFHE.polyUniformPMF, sampleBox, ProbComp.eval_map, ProbComp.eval_uniform,
      _root_.PMF.map_comp, _root_.PMF.map_comp]
    have hcomp :
        (((fun e : Negacyclic ℤ d => e.coeffs 0) ∘ Negacyclic.ofCoeffs) ∘
            fun x : Fin d → ZMod (2 * B_sm + 1) => fun p => ((x p).val : ℤ) - B_sm) =
          (fun a : ZMod (2 * B_sm + 1) => (a.val : ℤ) - B_sm) ∘ fun x => x 0 := rfl
    rw [hcomp, ← _root_.PMF.map_comp, PMF.uniformOfFintype_pi_map_eval]
  have h2 : (ProbComp.eval (sampleBox (Fin 1) B_sm)).map (fun v => v 0) =
      (PMF.uniformOfFintype (ZMod (2 * B_sm + 1))).map (fun a => (a.val : ℤ) - B_sm) := by
    rw [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform, _root_.PMF.map_comp]
    have hcomp :
        ((fun v : Fin 1 → ℤ => v 0) ∘
            fun x : Fin 1 → ZMod (2 * B_sm + 1) => fun p => ((x p).val : ℤ) - B_sm) =
          (fun a : ZMod (2 * B_sm + 1) => (a.val : ℤ) - B_sm) ∘ fun x => x 0 := rfl
    rw [hcomp, ← _root_.PMF.map_comp, PMF.uniformOfFintype_pi_map_eval]
  exact h1.trans h2.symm

/-- Scalar (`1`-coordinate) smudging on coefficient `0` of `ThresholdFHE.polyUniformPMF d B_sm`:
shifting coefficient `0` by `-v` with `|v| ≤ B_v` incurs `CloseTo` distance at most
`((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (independent of `d`). -/
private theorem coeff0Smudging_sub_closeTo {d B_v B_sm : ℕ} [NeZero d] (v : ℤ)
    (hv : |v| ≤ (B_v : ℤ)) :
    CloseTo ((ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0 - v))
      ((ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0))
      ((((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  have h := (smudging_closeTo (ι := Fin 1) B_sm (fun _ => -v) (T := B_v) fun _ => by
      have := abs_le.mp hv
      omega).map (fun u : Fin 1 → ℤ => u 0)
  rw [Fintype.card_fin, one_mul] at h
  have hL : ((ProbComp.eval (sampleBox (Fin 1) B_sm)).map (· + fun _ => -v)).map
      (fun u : Fin 1 → ℤ => u 0) =
      (ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0 - v) := by
    rw [show (fun e : Negacyclic ℤ d => e.coeffs 0 - v) =
          (· - v) ∘ (fun e : Negacyclic ℤ d => e.coeffs 0) from rfl,
      ← _root_.PMF.map_comp, polyUniformPMF_map_coeff0 d B_sm,
      _root_.PMF.map_comp, _root_.PMF.map_comp]
    exact congrArg (fun f => (ProbComp.eval (sampleBox (Fin 1) B_sm)).map f)
      (funext fun u => by simp [sub_eq_add_neg])
  rw [hL, ← polyUniformPMF_map_coeff0 d B_sm] at h
  exact h.mono (le_of_eq (by
    push_cast
    rfl))

/-- Real single-honest-party coefficient-`0` partial-decryption transcript: samples corrupt smudging
polynomials outside `h` and honest party `h`'s smudging polynomial independently from
`ThresholdFHE.polyUniformPMF d B_sm`, and outputs the corrupt smudging coins paired with
coefficient `0` of every party's `mkPartial 1` share. -/
@[expose] noncomputable def mkPBSPartialCoeff0Real {k d q : ℕ} [NeZero d] (B_sm : ℕ)
    (ct : MKCiphertext k d q) (h : Fin k) (s : Fin k → Negacyclic (ZMod q) d) :
    PMF (((i : ↥(Finset.univ.erase h)) → Negacyclic ℤ d) × (Fin k → ZMod q)) :=
  (piFintype fun _ : ↥(Finset.univ.erase h) => ThresholdFHE.polyUniformPMF d B_sm).bind
    fun e_sm_c =>
      (ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm_h =>
        (e_sm_c, fun i =>
          if hi : i = h then (mkPartial 1 ct h (s h) e_sm_h).coeffs 0
          else (mkPartial 1 ct i (s i)
            (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).coeffs 0)

/-- Simulated single-honest-party coefficient-`0` partial-decryption transcript given only
`(ct, target₀, h, s_corrupt)`: syntactically independent of `s h`, non-zero rotated coefficients of
`ct.phase s`, and blind-rotation noise. -/
@[expose] noncomputable def mkPBSPartialCoeff0Sim {k d q : ℕ} [NeZero d] (B_sm : ℕ)
    (ct : MKCiphertext k d q) (target₀ : ZMod q) (h : Fin k)
    (s_corrupt : ∀ i : Fin k, i ≠ h → Negacyclic (ZMod q) d) :
    PMF (((i : ↥(Finset.univ.erase h)) → Negacyclic ℤ d) × (Fin k → ZMod q)) :=
  (piFintype fun _ : ↥(Finset.univ.erase h) => ThresholdFHE.polyUniformPMF d B_sm).bind
    fun e_sm_c =>
      (ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm_h =>
        (e_sm_c, fun i =>
          if hi : i = h then
            ct.body.coeffs 0 - target₀ -
              (∑ j ∈ (Finset.univ.erase h).attach,
                (ct.masks j.val * s_corrupt j.val (Finset.mem_erase.mp j.property).1).coeffs 0) +
              (e_sm_h.coeffs 0 : ZMod q)
          else (mkPartial 1 ct i (s_corrupt i hi)
            (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).coeffs 0)

/-- Unconditional single-honest-party coefficient-`0` smudging simulation for any `MKCiphertext`
whose phase at coefficient `0` equals `target₀ + v` with `|v| ≤ B_v`: `CloseTo` distance is at most
`((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`). -/
theorem mkPartialCoeff0_closeTo_singleHonest {k d q B_v : ℕ} [NeZero d] (B_sm : ℕ)
    (ct : MKCiphertext k d q) (s : Fin k → Negacyclic (ZMod q) d) (target₀ : ZMod q) (v : ℤ)
    (h : Fin k) (hphase : (ct.phase s).coeffs 0 = target₀ + (v : ZMod q))
    (hv : |v| ≤ (B_v : ℤ)) :
    CloseTo (mkPBSPartialCoeff0Real B_sm ct h s)
      (mkPBSPartialCoeff0Sim B_sm ct target₀ h fun i _ => s i)
      ((((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  have hmask : (ct.masks h * s h).coeffs 0 = ct.body.coeffs 0 - target₀ -
      (∑ j ∈ Finset.univ.erase h, (ct.masks j * s j).coeffs 0) - (v : ZMod q) := by
    have hsplit : ∑ i : Fin k, (ct.masks i * s i).coeffs 0 =
        (ct.masks h * s h).coeffs 0 + ∑ j ∈ Finset.univ.erase h, (ct.masks j * s j).coeffs 0 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)).symm
    rw [MKCiphertext.phase, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_sum,
      Finset.sum_apply, hsplit] at hphase
    linear_combination -hphase
  refine CloseTo.bind_right _ fun e_sm_c _ => ?_
  let g : ℤ → ((i : ↥(Finset.univ.erase h)) → Negacyclic ℤ d) × (Fin k → ZMod q) := fun u =>
    (e_sm_c, fun i =>
      if hi : i = h then
        ct.body.coeffs 0 - target₀ -
          (∑ j ∈ (Finset.univ.erase h).attach, (ct.masks j.val * s j.val).coeffs 0) + (u : ZMod q)
      else (mkPartial 1 ct i (s i)
        (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).coeffs 0)
  have hL : (ThresholdFHE.polyUniformPMF d B_sm).map (fun e_sm_h =>
      (e_sm_c, fun i =>
        if hi : i = h then (mkPartial 1 ct h (s h) e_sm_h).coeffs 0
        else (mkPartial 1 ct i (s i)
          (e_sm_c ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)).coeffs 0)) =
      ((ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0 - v)).map g := by
    rw [_root_.PMF.map_comp]
    refine congrArg (fun f => (ThresholdFHE.polyUniformPMF d B_sm).map f)
      (funext fun e_sm_h => Prod.ext rfl (funext fun i => ?_))
    by_cases hi : i = h
    · subst hi
      simp only [Function.comp_apply, g, dite_true, mkPartial, ThresholdFHE.partialScaled,
        Nat.cast_one, one_smul, Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly,
        Int.coe_castRingHom, Finset.sum_attach (Finset.univ.erase i)
          (fun x => (ct.masks x * s x).coeffs 0), hmask, Int.cast_sub]
      abel
    · simp only [Function.comp_apply, g, hi, dite_false]
  rw [hL, show (ThresholdFHE.polyUniformPMF d B_sm).map (fun e_sm_h => g (e_sm_h.coeffs 0)) =
      ((ThresholdFHE.polyUniformPMF d B_sm).map (fun e => e.coeffs 0)).map g from
    (_root_.PMF.map_comp (fun e : Negacyclic ℤ d => e.coeffs 0) _ g).symm]
  exact (coeff0Smudging_sub_closeTo v hv).map g

/-- Single-honest-party coefficient-`0` partial-decryption smudging simulation for `mkPBS`: under
the hypotheses of `mkPBS_correct`, `mkPBSPartialCoeff0Real` and `mkPBSPartialCoeff0Sim` (given only
`f m`, the ciphertext, and corrupt secrets) are within `CloseTo` distance
`((k * n * mkExtProdNoiseBound ... : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`).
-/
theorem mkPBSPartialCoeff0_closeTo_singleHonest {k d q ℓ n b B_s B_r B_b B_d B_f : ℕ}
    [NeZero d] [NeZero q] (B_sm : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (s : Fin k → Negacyclic ℤ d) (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j p, |(r i j).coeffs p| ≤ B_r) (hed : ∀ i j t p, |(ed i j t).coeffs p| ≤ B_d)
    (hef : ∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (a_lwe : Fin k → Fin n → ZMod q) (b_lwe : ZMod q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : mkLWEPhase (fun i => TFHE.binarySecret q (s_in i)) a_lwe b_lwe = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + k_wrap * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) (h : Fin k) :
    CloseTo
      (mkPBSPartialCoeff0Real B_sm (mkPBS b a a' pk bk f a_lwe b_lwe) h
        (fun j => castPoly (s j)))
      (mkPBSPartialCoeff0Sim B_sm (mkPBS b a a' pk bk f a_lwe b_lwe) (f m) h
        fun j _ => castPoly (s j))
      ((((k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) : ℝ≥0) /
        ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := mkPBS_correct hq a a' pk s eb hpk hs heb s_in r bk ed ef hbk hr
    hed hef f hf a_lwe b_lwe m μ_q tol hct htol hflat
  exact mkPartialCoeff0_closeTo_singleHonest B_sm _ _ (f m) (e_br.coeffs 0) h hbr_ph (hbr_bd 0)

/-- Real proper-coalition combined coefficient-`0` partial-decryption transcript: pairs coefficient
`0` of `mkCombine` applied to `mkPartial 1` shares with coalition `C`'s exposed smudging coins. -/
@[expose] noncomputable def mkPBSCombineCoeff0Real {k d q : ℕ} [NeZero d] (B_sm : ℕ)
    (ct : MKCiphertext k d q) (s : Fin k → Negacyclic (ZMod q) d) (C : Finset (Fin k)) :
    PMF (ZMod q × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm =>
    ((mkCombine ct fun i => mkPartial 1 ct i (s i) (e_sm i)).coeffs 0, fun i : C => e_sm i.val)

/-- Ideal proper-coalition combined coefficient-`0` transcript given only `target₀ : ZMod q` and
`C` (syntactically independent of `ct`, `s`, and blind-rotation noise). -/
@[expose] noncomputable def mkPBSCombineCoeff0Sim {k d q : ℕ} [NeZero d] (B_sm : ℕ)
    (target₀ : ZMod q) (C : Finset (Fin k)) :
    PMF (ZMod q × ((i : C) → Negacyclic ℤ d)) :=
  (piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF d B_sm).map fun e_sm =>
    (target₀ - ((∑ i : Fin k, (e_sm i).coeffs 0 : ℤ) : ZMod q), fun i : C => e_sm i.val)

/-- Unconditional proper-coalition (`C ≠ Finset.univ`) combined coefficient-`0` smudging
simulation: pivoting on `ThresholdFHE.canonicalHonest C hC ∉ C`, if
`(ct.phase s).coeffs 0 = target₀ + v` with `|v| ≤ B_v`, then `mkPBSCombineCoeff0Real` and
`mkPBSCombineCoeff0Sim` satisfy `CloseTo` within
`((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`). -/
theorem mkCombineCoeff0_closeTo_of_ne_univ {k d q B_v : ℕ} [NeZero d] (B_sm : ℕ)
    (ct : MKCiphertext k d q) (s : Fin k → Negacyclic (ZMod q) d) (target₀ : ZMod q) (v : ℤ)
    (hphase : (ct.phase s).coeffs 0 = target₀ + (v : ZMod q)) (hv : |v| ≤ (B_v : ℤ))
    (C : Finset (Fin k)) (hC : C ≠ Finset.univ) :
    CloseTo (mkPBSCombineCoeff0Real B_sm ct s C) (mkPBSCombineCoeff0Sim B_sm target₀ C)
      ((((B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  let x₀ : ↥(Finset.univ : Finset (Fin k)) := ⟨ThresholdFHE.canonicalHonest C hC, Finset.mem_univ _⟩
  have hnotC : x₀.val ∉ C := (Finset.mem_sdiff.mp (ThresholdFHE.canonicalHonest_mem_sdiff C hC)).2
  have hpi : (piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF d B_sm) =
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin k)) =>
        ThresholdFHE.polyUniformPMF d B_sm).map fun f i => f ⟨i, Finset.mem_univ i⟩ := by
    ext w
    rw [piFintype_apply,
      PMF.map_apply_eq_of_unique
        (piFintype fun _ : ↥(Finset.univ : Finset (Fin k)) => ThresholdFHE.polyUniformPMF d B_sm)
        (a₀ := fun i => w i.val) rfl fun _ _ h => funext fun i => congrFun h i.val,
      piFintype_apply]
    exact (Finset.prod_coe_sort (Finset.univ : Finset (Fin k)) fun i =>
      ThresholdFHE.polyUniformPMF d B_sm (w i)).symm
  rw [mkPBSCombineCoeff0Real, mkPBSCombineCoeff0Sim, hpi,
    piFintype_finset_eq_bind_erase x₀ (fun _ => ThresholdFHE.polyUniformPMF d B_sm)]
  simp only [_root_.PMF.map_bind, _root_.PMF.map_comp]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  let c : (i : C) → Negacyclic ℤ d := fun i =>
    e_rem ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩
  let g : ℤ → ZMod q × ((i : C) → Negacyclic ℤ d) := fun u =>
    (target₀ - ((u + ∑ j : ↥((Finset.univ : Finset (Fin k)).erase x₀.val),
      (e_rem j).coeffs 0 : ℤ) : ZMod q), c)
  have hsum (z : Negacyclic ℤ d) :
      ∑ i : Fin k, (combineFinsetElem x₀ z e_rem ⟨i, Finset.mem_univ i⟩).coeffs 0 =
        z.coeffs 0 + ∑ j : ↥((Finset.univ : Finset (Fin k)).erase x₀.val), (e_rem j).coeffs 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀.val),
      ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin k)).erase x₀.val)]
    refine congrArg₂ (· + ·) (by simp [combineFinsetElem]) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (fun p : Negacyclic ℤ d => p.coeffs 0)
      (dite_eq_right fun h => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val h))
  have hcoins (z : Negacyclic ℤ d) :
      (fun i : C => combineFinsetElem x₀ z e_rem ⟨i.val, Finset.mem_univ i.val⟩) = c :=
    funext fun i => dite_eq_right fun h => hnotC (congrArg Subtype.val h ▸ i.property)
  have hL : (ThresholdFHE.polyUniformPMF d B_sm).map
      ((fun e_sm : Fin k → Negacyclic ℤ d =>
          ((mkCombine ct fun i => mkPartial 1 ct i (s i) (e_sm i)).coeffs 0,
            fun i : C => e_sm i.val)) ∘
        (fun f i => f ⟨i, Finset.mem_univ i⟩) ∘ fun z => combineFinsetElem x₀ z e_rem) =
      ((ThresholdFHE.polyUniformPMF d B_sm).map (fun z => z.coeffs 0 - v)).map g := by
    rw [_root_.PMF.map_comp]
    refine congrArg (fun f => (ThresholdFHE.polyUniformPMF d B_sm).map f)
      (funext fun z => Prod.ext ?_ (hcoins z))
    simp only [Function.comp_apply, g, mkCombine_eq, Nat.cast_one, one_smul, Negacyclic.coeffs_sub,
      Pi.sub_apply, hphase, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sum,
      Finset.sum_apply, hsum z]
    push_cast
    ring
  have hR : (ThresholdFHE.polyUniformPMF d B_sm).map
      ((fun e_sm : Fin k → Negacyclic ℤ d =>
          (target₀ - ((∑ i : Fin k, (e_sm i).coeffs 0 : ℤ) : ZMod q), fun i : C => e_sm i.val)) ∘
        (fun f i => f ⟨i, Finset.mem_univ i⟩) ∘ fun z => combineFinsetElem x₀ z e_rem) =
      ((ThresholdFHE.polyUniformPMF d B_sm).map (fun z => z.coeffs 0)).map g := by
    rw [_root_.PMF.map_comp]
    exact congrArg (fun f => (ThresholdFHE.polyUniformPMF d B_sm).map f)
      (funext fun z => Prod.ext (by simp only [Function.comp_apply, g, hsum z]) (hcoins z))
  rw [hL, hR]
  exact (coeff0Smudging_sub_closeTo v hv).map g

/-- Proper-coalition (`C ≠ Finset.univ`) combined coefficient-`0` smudging simulation for `mkPBS`:
under the hypotheses of `mkPBS_correct`, `mkPBSCombineCoeff0Real` and `mkPBSCombineCoeff0Sim`
(given only `f m` and `C`) satisfy `CloseTo` within
`((k * n * mkExtProdNoiseBound ... : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)` (no factor of `d`).
-/
theorem mkPBSCombineCoeff0_closeTo_of_ne_univ {k d q ℓ n b B_s B_r B_b B_d B_f : ℕ}
    [NeZero d] [NeZero q] (B_sm : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (s : Fin k → Negacyclic ℤ d) (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j p, |(r i j).coeffs p| ≤ B_r) (hed : ∀ i j t p, |(ed i j t).coeffs p| ≤ B_d)
    (hef : ∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (a_lwe : Fin k → Fin n → ZMod q) (b_lwe : ZMod q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : mkLWEPhase (fun i => TFHE.binarySecret q (s_in i)) a_lwe b_lwe = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + k_wrap * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (C : Finset (Fin k)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkPBSCombineCoeff0Real B_sm (mkPBS b a a' pk bk f a_lwe b_lwe)
        (fun j => castPoly (s j)) C)
      (mkPBSCombineCoeff0Sim B_sm (f m) C)
      ((((k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) : ℝ≥0) /
        ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := mkPBS_correct hq a a' pk s eb hpk hs heb s_in r bk ed ef hbk hr
    hed hef f hf a_lwe b_lwe m μ_q tol hct htol hflat
  exact mkCombineCoeff0_closeTo_of_ne_univ B_sm _ _ (f m) (e_br.coeffs 0) hbr_ph (hbr_bd 0) C hC

/-! ### 4. Boundary and Non-Vacuity Witnesses -/

/-- Negacyclic lookup table on `ZMod 8` with values in `ZMod (2 ^ 24)`: `q / 4` on `[1, 3]`,
`-(q / 4)` on `[5, 7]`, and `0` at `0` and `4`. -/
private def witLUT (x : ZMod (2 * 4)) : ZMod 16777216 :=
  if x.val = 0 ∨ x.val = 4 then 0 else if x.val < 4 then 4194304 else -4194304

private theorem isNegacyclicLUT_witLUT : TFHE.IsNegacyclicLUT 4 16777216 witLUT := by
  intro x
  fin_cases x <;> decide

private theorem witLUT_flat (δ : ℤ) (hδ : |(δ : ℚ)| < 2) :
    witLUT (2 + (δ : ZMod (2 * 4))) = witLUT 2 := by
  have h : |δ| < 2 := by exact_mod_cast hδ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  interval_cases δ <;> decide

/-- Distinct nonzero binary LWE secrets for 2-party witnesses (`weight = 2`). -/
private def witSIn : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, true]]

private theorem weight_witSIn : ∑ i : Fin 2, BitString.weight (witSIn i) = 2 := by decide

/-- `±1` fair-coin coefficient value. -/
private def coinVal (x : Bool) : ℤ := if x then 1 else -1

/-- `PMF.piFin` of `ThresholdFHE.polyUniformPMF d B` has zero tail above `B`, via
`PMF.toOuterMeasure_piFin_exists_le`. -/
private theorem polyUniformPiFin_tail_le_zero {m d B : ℕ} :
    (PMF.piFin fun _ : Fin m => ThresholdFHE.polyUniformPMF d B).toOuterMeasure
      {v | ¬ ∀ j i, |(v j).coeffs i| ≤ (B : ℤ)} ≤ 0 := by
  have hsub : {v : Fin m → Negacyclic ℤ d | ¬ ∀ j i, |(v j).coeffs i| ≤ (B : ℤ)} ⊆
      {v | ∃ j, v j ∈ {p : Negacyclic ℤ d | ¬ ∀ i, |p.coeffs i| ≤ (B : ℤ)}} := by
    intro v hv
    push Not at hv
    obtain ⟨j, i, hi⟩ := hv
    exact ⟨j, fun h => not_le.mpr hi (h i)⟩
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((PMF.toOuterMeasure_piFin_exists_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun _ _ => (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun p hp => not_not.mpr ((ThresholdFHE.mem_support_polyUniformPMF d B p).mp hp)).le).trans ?_
  simp

-- Witness 1: 2-party (`k = 2, n = 2, d = 4, p = 4, q = 2 ^ 24, b = 1, ℓ = 24`) instantiation of
-- `succProbability_mkPBSDecodeErrorGame_le_of_subgaussian` with distinct nonzero binary LWE
-- secrets `witSIn 0 ≠ witSIn 1`, uniform `[-1, 1]^4` RLWE secrets, randomness, and smudging
-- polynomials, uniform `{-1, 0, 1}` input error, and independent fair `±1` coin key errors
-- (`σ = 1`, thresholds `B_b = B_d = B_f = 61`): yields decoding-error probability `< 1`.
private example :
    witSIn 0 ≠ witSIn 1 ∧
      (mkPBSDecodeErrorGame (q := 16777216) 1 (PMF.pure witSIn)
        (PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1)
        ((ProbComp.eval (sampleBox (Fin 1) 1)).map fun e => e 0)
        (PMF.piFin fun _ : Fin 2 => PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1)
        ((PMF.pi fun _ : Fin 2 × Fin 24 × Fin 4 => PMF.uniformOfFintype Bool).map
          fun ω j t => Negacyclic.ofCoeffs fun l => coinVal (ω (j, t, l)))
        ((PMF.pi fun _ : Fin 2 × Fin 2 × Fin 24 × Fin 4 => PMF.uniformOfFintype Bool).map
          fun ω i j t => Negacyclic.ofCoeffs fun l => coinVal (ω (i, j, t, l)))
        ((PMF.pi fun _ : Fin 2 × Fin 2 × Fin 24 × Fin 4 => PMF.uniformOfFintype Bool).map
          fun ω i j t => Negacyclic.ofCoeffs fun l => coinVal (ω (i, j, t, l)))
        (PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1)
        witLUT 2 (1 : ZMod 4)).succProbability < 1 := by
  refine ⟨by decide, ?_⟩
  have hr : (PMF.piFin fun _ : Fin 2 =>
      PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1).toOuterMeasure
      {r | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (1 : ℤ)} ≤ 0 := by
    have hsub : {r : Fin 2 → Fin 2 → Negacyclic ℤ 4 | ¬ ∀ i j l, |(r i j).coeffs l| ≤ (1 : ℤ)} ⊆
        {r | ∃ i, r i ∈ {v : Fin 2 → Negacyclic ℤ 4 | ¬ ∀ j l, |(v j).coeffs l| ≤ (1 : ℤ)}} := by
      intro r hr'
      push Not at hr'
      obtain ⟨i, j, l, h⟩ := hr'
      exact ⟨i, fun hv => not_le.mpr h (hv j l)⟩
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
      ((PMF.toOuterMeasure_piFin_exists_le _ _).trans ?_)
    exact (Finset.sum_le_sum fun _ _ => polyUniformPiFin_tail_le_zero).trans (by simp)
  refine lt_of_le_of_lt (succProbability_mkPBSDecodeErrorGame_le_of_subgaussian
    1 2 1 1 1 61 61 61 1 _ _ _ _ coinVal _ _ _ 1 1 1 _
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin) (by norm_num) witLUT isNegacyclicLUT_witLUT
    2 (1 : ZMod 4) (by decide) (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))
    (by decide) 0 0 0 0 0
    (by
      rw [PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_ofPred_eq, weight_witSIn, le_refl, not_true_eq_false, ite_false,
        zero_le])
    polyUniformPiFin_tail_le_zero
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he => not_not.mpr <| by
      obtain ⟨s, hs, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
      exact mem_support_eval_sampleBox_iff.mp hs 0).le hr polyUniformPiFin_tail_le_zero) ?_
  have hexp : (1923 : ℝ) < Real.exp 1922 := by
    linarith [Real.add_one_lt_exp (x := 1922) (by norm_num)]
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rw [show -(62 : ℝ) ^ 2 / (2 * 1 ^ 2) = -1922 by norm_num, Real.exp_neg]
  have hpos := Real.exp_pos 1922
  rw [← div_eq_mul_inv]
  field_simp
  nlinarith

-- Witness 2: negative half-modulus sharpness instantiation at `k = 2, n = 2, d = 4, p = 4`,
-- `q = 2 ^ 24`: with nonzero distinct `witSIn`, nonzero uniform `[-1, 1]^4` secrets, randomness,
-- key errors, and smudging noise, shifting `e_in` to `q / 2` moves slot `2` to `6`, where `witLUT`
-- encodes `-1 ≠ 1`, forcing `mkPBSDecodeErrorGame.succProbability = 1`.
private example :
    let e0 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let poly1 := PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1
    (mkPBSDecodeErrorGame (q := 16777216) (ℓ := 24) 1 (PMF.pure witSIn) poly1
      (PMF.pure ((16777216 / 2 : ℕ) : ℤ)) (PMF.pure fun _ _ => e0) (PMF.pure fun _ _ => e0)
      (PMF.pure fun _ _ _ => e0) (PMF.pure fun _ _ _ => e0) poly1 witLUT 2
      (1 : ZMod 4)).succProbability = 1 := by
  have he0 : ∀ i : Fin 4, |(Negacyclic.ofCoeffs ![1, 0, -1, 1] : Negacyclic ℤ 4).coeffs i| ≤
      (1 : ℤ) := fun i => by fin_cases i <;> decide
  have hsupp_poly : ∀ v ∈ (PMF.piFin fun _ : Fin 2 => ThresholdFHE.polyUniformPMF 4 1).support,
      ∀ j i, |(v j).coeffs i| ≤ (1 : ℤ) := fun v hv j i =>
    (ThresholdFHE.mem_support_polyUniformPMF 4 1 (v j)).mp
      ((PMF.mem_support_piFin_iff _ _).mp hv j) i
  exact succProbability_mkPBSDecodeErrorGame_halfModulus_eq_one 1 2 1 1 1 1 1 1 _ _ _ _ _ _ _
    (by decide) (by norm_num)
    (fun s hs => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact weight_witSIn.le)
    hsupp_poly
    (fun _ h => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact fun _ _ => he0)
    (fun _ h => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact fun _ _ => he0)
    (fun _ h => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact fun _ _ _ => he0)
    (fun _ h => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact fun _ _ _ => he0)
    hsupp_poly witLUT isNegacyclicLUT_witLUT 2 (1 : ZMod 4) (by decide) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))

-- Witness 3: coefficient-`0` partial-decryption smudging simulation (`k = 2, n = 2, d = 4`,
-- `q = 2 ^ 24, b = 1, ℓ = 24, B_sm = 7000`) for an actual non-collapsed `mkPBS` ciphertext with
-- distinct nonzero secrets `s 0 ≠ s 1`, `witSIn`, nonzero CRS `(a, a')`, and nonzero errors:
-- establishes both `mkPBSPartialCoeff0_closeTo_singleHonest` and
-- `mkPBSCombineCoeff0_closeTo_of_ne_univ` (`C = {1}`) with direct `ℝ≥0` bound `6912 / 14001 < 1`
-- (whereas the full-polynomial bound `4 * 6912 / 14001 > 1` is vacuous at `B_sm = 7000`).
private example :
    let q := 16777216
    let s : Fin 2 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, 1, 1, -1]]
    let r : Fin 2 → Fin 2 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a : Fin 24 → Negacyclic (ZMod q) 4 :=
      fun t => Negacyclic.ofCoeffs ![(t.val + 1 : ℕ), 0, 2, 0]
    let a' : Fin 24 → Negacyclic (ZMod q) 4 :=
      fun t => Negacyclic.ofCoeffs ![3, (t.val + 1 : ℕ), 0, 1]
    let pk : Fin 2 → Fin 24 → Negacyclic (ZMod q) 4 :=
      fun j => mkPKOfErr 1 a (castPoly (s j)) (fun _ => e)
    let bk : Fin 2 → Fin 2 → MKUniEnc 4 q 24 := fun i j =>
      mkUniEncOfErr 1 a a' (castPoly (s i)) (castPoly (r i j))
        (if witSIn i j then 1 else 0) (fun _ => e) (fun _ => e)
    let a_lwe : Fin 2 → Fin 2 → ZMod q := ![![5, 11], ![7, 13]]
    let b_lwe : ZMod q := (∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret q (witSIn i)) +
      (((2 : ℤ) * (q / 8 : ℕ) : ℤ) : ZMod q)
    let ct := mkPBS 1 a a' pk bk witLUT a_lwe b_lwe
    let B_v := 2 * 2 * mkExtProdNoiseBound 2 4 1 24 1 1 1 1 1
    let δ : ℝ≥0 := ((B_v : ℕ) : ℝ≥0) / ((2 * 7000 + 1 : ℕ) : ℝ≥0)
    δ < 1 ∧ 1 < (4 : ℝ≥0) * δ ∧
      CloseTo (mkPBSPartialCoeff0Real 7000 ct 0 (fun j => castPoly (s j)))
        (mkPBSPartialCoeff0Sim 7000 ct (witLUT 2) 0 fun j _ => castPoly (s j)) δ ∧
      CloseTo (mkPBSCombineCoeff0Real 7000 ct (fun j => castPoly (s j)) ({1} : Finset (Fin 2)))
        (mkPBSCombineCoeff0Sim 7000 (witLUT 2) ({1} : Finset (Fin 2))) δ := by
  intro q s r e a a' pk bk a_lwe b_lwe ct B_v δ
  have hs : ∀ j p, |(s j).coeffs p| ≤ (1 : ℕ) :=
    fun j p => by fin_cases j <;> fin_cases p <;> decide
  have hr : ∀ i j p, |(r i j).coeffs p| ≤ (1 : ℕ) := fun _ _ p => by fin_cases p <;> decide
  have he : ∀ p, |e.coeffs p| ≤ (1 : ℕ) := fun p => by fin_cases p <;> decide
  have hflat : ∀ δ' : ℤ,
      |(δ' : ℚ)| ≤ 0 + (1 + ((∑ i, BitString.weight (witSIn i) : ℕ) : ℚ)) / 2 →
      witLUT (2 + (δ' : ZMod 8)) = witLUT 2 := fun δ' hδ' => by
    rw [weight_witSIn] at hδ'
    exact witLUT_flat δ' (hδ'.trans_lt (by norm_num))
  have hwrap : ∃ k_wrap : ℤ,
      |(2 * 4 : ℚ) / q * (((2 : ℤ) * (q / 8 : ℕ) : ℤ) : ℚ) -
        (((2 : ZMod 8).val : ℚ) + (k_wrap : ℚ) * (2 * 4 : ℚ))| ≤ 0 :=
    ⟨0, by
      rw [show (2 : ZMod 8).val = 2 from rfl]
      norm_num [q]⟩
  have hBv : B_v = 6912 := by decide
  refine ⟨?_, ?_,
    mkPBSPartialCoeff0_closeTo_singleHonest 7000 (by norm_num) a a' pk s (fun _ _ => e)
      (fun _ => isKSK_kskEncrypt _ _ _ _ _) hs (fun _ _ => he) witSIn r bk (fun _ _ _ => e)
      (fun _ _ _ => e) (fun _ _ => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩)
      hr (fun _ _ _ => he) (fun _ _ _ => he) witLUT isNegacyclicLUT_witLUT a_lwe b_lwe 2 _ 0
      (by simp [b_lwe, mkLWEPhase]) hwrap hflat 0,
    mkPBSCombineCoeff0_closeTo_of_ne_univ 7000 (by norm_num) a a' pk s (fun _ _ => e)
      (fun _ => isKSK_kskEncrypt _ _ _ _ _) hs (fun _ _ => he) witSIn r bk (fun _ _ _ => e)
      (fun _ _ _ => e) (fun _ _ => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩)
      hr (fun _ _ _ => he) (fun _ _ _ => he) witLUT isNegacyclicLUT_witLUT a_lwe b_lwe 2 _ 0
      (by simp [b_lwe, mkLWEPhase]) hwrap hflat ({1} : Finset (Fin 2)) (by decide)⟩
  · rw [← NNReal.coe_lt_coe]
    dsimp only [δ]
    rw [hBv]
    norm_num
  · rw [← NNReal.coe_lt_coe]
    dsimp only [δ]
    rw [hBv]
    norm_num

end Cslib.Crypto.RLWE.MultiKey
