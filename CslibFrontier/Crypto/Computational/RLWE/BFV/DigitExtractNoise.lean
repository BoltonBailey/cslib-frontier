/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtract
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BFV Digit Extraction

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` with a probabilistic
decoding-error game, a three-tail union bound, an independent sub-Gaussian coefficient tail
specialization, and exact `= 1` MSB-shift overflow sharpness for iterative prime-power BFV digit
extraction `u mod p ^ (e + r) ↦ ⌊u / p ^ r⌋ mod p ^ e` (background: [BeigelTarui1994],
[FanVercauteren2012], [GentryHaleviSmart2012b], [Hoeffding1963], [Toda1991], [Vershynin2018]):

1. **Decoding-error game (`bfvDigitExtractDecodeErrorGame`)**: samples integer secret `s ← sLaw`,
   unscaled base-`2 ^ P.b` relinearization key
   `rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map castPoly) (castPoly s) (castPoly s ^ 2)`, uniform
   ciphertext mask `a_in`, and fresh integer noise `v_in ← vLaw`; encrypts
   `((u : ZMod (p ^ (e + r))) • 1)` under `castPoly s` modulo `q`; evaluates
   `bfvDigitExtract d q p e r P rlk ct_in`; and outputs whether `BFV.decrypt (p ^ e) (castPoly s)`
   disagrees with `((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1`.
2. **Tail union bound and sub-Gaussian specialization
   (`succProbability_bfvDigitExtractDecodeErrorGame_le`,
   `succProbability_bfvDigitExtractDecodeErrorGame_le_of_subgaussian`)**: bounds failure
   probability by `(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v` under `p ^ (e + r) ∣ q`
   and `2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q`, and specializes to independent
   sub-Gaussian integer coefficient laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `= 1` MSB-shift sharpness
   (`succProbability_bfvDigitExtractDecodeErrorGame_shift_eq_one`)**:
   shifting `vLaw` by
   `(delta q (p ^ (e + r)) : ℤ) • plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • 1)` when
   `1 < p ^ e` and `[NeZero d]` shifts the encrypted integer by `+ p ^ r` with zero wrap-around
   noise (since `p ^ (e + r) ∣ q`), forcing `bfvDigitExtract` to decrypt cleanly to
   `((u / p ^ r + 1 : ℕ) : ZMod (p ^ e)) • 1 ≠ ((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` on every
   supported draw and giving failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` (deterministic
  prime-power BFV digit extraction and worst-case `ℓ_∞` noise bound `bfvDigitExtractNoise`),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNoise.lean` (full-polynomial BFV
  bootstrapping decoding-error game), and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (general leveled BFV circuit failure).
* **Boundary guards and minimal typeclasses.** All three public theorems derive `NeZero q`
  internally from `hdec` (and `NeZero (p ^ e)` / `NeZero (p ^ (e + r))` from `hdvd` and `hdec`).
  At `r = 0`, `bfvDigitExtract` is the identity and `bfvDigitExtractNoise` equals `B_in`, so
  `hp : r ≠ 0 → p.Prime`, `hs`, `hrlk`, and their sub-Gaussian / support counterparts are guarded
  by `r ≠ 0 →` with `if r = 0 then 0 else ...` on the bound (covering arbitrary composite `p` and
  unconstrained `sLaw`/`rlkErrLaw` at `r = 0`). At the degenerate subsingleton codomains `e = 0`,
  `p = 1`, or `d = 0`, decryption agrees trivially (`succProbability = 0`); on `_shift_eq_one`,
  `[NeZero d]` and `hpe : 1 < p ^ e` exclude exactly those subsingleton codomains.
* **Zero-proxy convention.** No positivity hypothesis is required on `σ_s, σ_v, σ_rlk : ℝ≥0` in
  `_le_of_subgaussian`: at `σ = 0`, Lean's division-by-zero convention gives
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper bound.
* Conditional on `s`, the relinearization-key masks/errors and input ciphertext mask/noise are
  sampled independently. Chen–Han lower-degree lifting polynomials, baby-step / giant-step
  evaluation, packed non-constant CRT slots, circular-security reductions, and runtime
  certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractDecodeErrorGame`: probabilistic decoding-error game for
  iterative prime-power BFV digit extraction (`bfvDigitExtract`).

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractDecodeErrorGame_le`: three-tail union
  bound `(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v` for `bfvDigitExtractDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian coefficient tail specialization for `bfvDigitExtractDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvDigitExtractDecodeErrorGame_shift_eq_one`: exact `= 1`
  MSB-shift sharpness under the `+ p ^ r` plaintext-digit error shift.

## References

Background references only.

* [Richard Beigel and Jun Tarui, *On ACC*, Computational Complexity, vol. 4, no. 4, pp. 350--366,
  1994][BeigelTarui1994].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Seinosuke Toda, *PP Is as Hard as the Polynomial-Time Hierarchy*, SIAM Journal on Computing,
  vol. 20, no. 5, pp. 865--877, 1991][Toda1991].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for iterative prime-power BFV digit extraction
(`bfvDigitExtract`): samples integer secret `s ← sLaw`, unscaled base-`2 ^ P.b` relinearization
key `rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map castPoly) (castPoly s) (castPoly s ^ 2)`, uniform
mask `a_in`, and fresh integer noise `v_in ← vLaw`; encrypts `((u : ZMod (p ^ (e + r))) • 1)`
under `castPoly s` modulo `q`; evaluates `bfvDigitExtract d q p e r P rlk ct_in`; and returns
`true` iff `BFV.decrypt (p ^ e) (castPoly s)` disagrees with
`((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1`. -/
@[expose] noncomputable def bfvDigitExtractDecodeErrorGame {d : ℕ} (q : ℕ) [NeZero q]
    (p e r : ℕ) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ) : Game :=
  sLaw.bind fun s =>
    (kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := q)))
      (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
        vLaw.map fun v_in =>
          let ct_in := encrypt (p ^ (e + r)) (castPoly s) a_in v_in
            ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
          let ct_out := bfvDigitExtract d q p e r P rlk ct_in
          decide (decrypt (p ^ e) (castPoly s) ct_out ≠
            ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d))

/-! ### 2. Shared Private Deterministic and Tail-Peel Helpers -/

private theorem bfvDigitExtract_decrypt_of_phase {d q p e r u B_in : ℕ}
    (hp : r ≠ 0 → p.Prime) (P : LeveledParams q) (s : Negacyclic ℤ d)
    (rlk : KeySwitchKey d q P.ksLen)
    (hs : r ≠ 0 → ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : r ≠ 0 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk ∧
      ∀ j i, |(e_rlk j).coeffs i| ≤ (P.kskBd : ℤ))
    (hdvd : p ^ (e + r) ∣ q) (ct : Ciphertext d q)
    (hin : ∃ v : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly s) ct
        (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v ∧
      ∀ i, |v.coeffs i| ≤ (B_in : ℤ))
    (hdec : 2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q) :
    decrypt (p ^ e) (castPoly s) (bfvDigitExtract d q p e r P rlk ct) =
      ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hpe_ne : p ^ e ≠ 0 := fun h0 => by
      rw [add_zero, h0, zero_dvd_iff] at hdvd
      omega
    have : NeZero (p ^ e) := ⟨hpe_ne⟩
    obtain ⟨v, hv_ph, hv_bd⟩ := hin
    have hmod : q % p ^ e = 0 := Nat.mod_eq_zero_of_dvd (by simpa only [add_zero] using hdvd)
    simp only [bfvDigitExtract_zero, pow_zero, Nat.div_one]
    refine decrypt_correct_of_nat_bound (castPoly s) ct _ v (by simpa only [add_zero] using hv_ph)
      hv_bd ?_
    rw [hmod, zero_mul, add_zero, ← mul_assoc]
    simpa only [bfvDigitExtractNoise] using hdec
  · obtain ⟨e_rlk, hk, he_bd⟩ := hrlk hr
    exact bfvDigitExtract_decrypt_eq (hp hr) P s rlk e_rlk (hs hr) hk he_bd hdvd ct hin hdec

private theorem toOuterMeasure_bfvDigitExtractGame_le {d q r B_in : ℕ} [NeZero q]
    (P : LeveledParams q) (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (ev : Set Bool) (δ_s δ_v δ_rlk : ℝ≥0)
    (hs : r ≠ 0 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_v)
    (hrlk : r ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ i, |e_k.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (pred : Negacyclic ℤ d → KeySwitchKey d q P.ksLen → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → Bool)
    (hgood : ∀ s rlk a_in v_in,
      (r ≠ 0 → ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)) →
      (r ≠ 0 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
        IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk ∧
        ∀ j i, |(e_rlk j).coeffs i| ≤ (P.kskBd : ℤ)) →
      (∀ i, |v_in.coeffs i| ≤ (B_in : ℤ)) →
      pred s rlk a_in v_in ∉ ev) :
    (sLaw.bind fun s =>
      (kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := q)))
        (castPoly s) (castPoly s ^ 2)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
          vLaw.map fun v_in => pred s rlk a_in v_in).toOuterMeasure ev ≤
      (((if r = 0 then 0 else δ_s + (P.ksLen : ℝ≥0) * δ_rlk) + δ_v : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s rlk) (hs' : r ≠ 0 → ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ))
      (hrlk' : r ≠ 0 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
        IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk ∧
        ∀ j i, |(e_rlk j).coeffs i| ≤ (P.kskBd : ℤ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
        vLaw.map fun v_in => pred s rlk a_in v_in).toOuterMeasure ev ≤ (δ_v : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in => ?_
    rw [← PMF.bind_pure_comp]
    simpa only [add_zero] using
      ThresholdFHE.toOuterMeasure_bind_tail_le vLaw (PMF.pure ∘ pred s rlk a_in) _ ev (err := 0) hv
        fun v_in hv' => by
          simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply,
            ite_eq_right (hgood s rlk a_in v_in hs' hrlk' hv'), zero_le]
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte, zero_add]
    exact PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      hinner s rlk (fun h => absurd hr h) (fun h => absurd hr h)
  · simp only [hr, ↓reduceIte, add_assoc]
    exact ThresholdFHE.toOuterMeasure_bind_tail_le sLaw _ _ ev (hs hr) fun s hs' =>
      toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s) (castPoly s ^ 2) (hrlk hr) ev _
        (errRest := δ_v) fun rlk hrlk' => hinner s rlk (fun _ => hs') (fun _ => hrlk')

/-! ### 3. Tail Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Three-tail union bound for `bfvDigitExtractDecodeErrorGame`: under `p ^ (e + r) ∣ q` and
`2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q`, decoding fails with probability at most
`(if r = 0 then 0 else δ_s + P.ksLen * δ_rlk) + δ_v`, deriving `NeZero q` from `hdec` and
guarding `hp`, `hs`, and `hrlk` on `r ≠ 0 →`. -/
theorem succProbability_bfvDigitExtractDecodeErrorGame_le {d q p e r B_in : ℕ}
    (hp : r ≠ 0 → p.Prime) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ)
    (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q)
    (δ_s δ_v δ_rlk : ℝ≥0)
    (hs : r ≠ 0 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_v)
    (hrlk : r ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ i, |e_k.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk) :
    have : NeZero q := ⟨by omega⟩
    (bfvDigitExtractDecodeErrorGame q p e r P sLaw vLaw rlkErrLaw u).succProbability ≤
      (if r = 0 then 0 else δ_s + (P.ksLen : ℝ≥0) * δ_rlk) + δ_v := by
  have : NeZero q := ⟨by omega⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_bfvDigitExtractGame_le P sLaw vLaw rlkErrLaw {true}
    δ_s δ_v δ_rlk hs hv hrlk _ fun s rlk a_in v_in hs' hrlk' hv' => ?_
  have hok := bfvDigitExtract_decrypt_of_phase hp P s rlk hs' hrlk' hdvd
    (encrypt (p ^ (e + r)) (castPoly s) a_in v_in ((u : ZMod (p ^ (e + r))) • 1))
    ⟨v_in, phase_encrypt (p ^ (e + r)) (castPoly s) a_in v_in _, hv'⟩ hdec
  simp [hok]

/-- Independent sub-Gaussian tail specialization for `bfvDigitExtractDecodeErrorGame` with distinct
finite coordinate carriers and unguarded variance proxies `σ_s, σ_v, σ_rlk : ℝ≥0`. -/
theorem succProbability_bfvDigitExtractDecodeErrorGame_le_of_subgaussian {d q p e r B_in : ℕ}
    {Ω_s Ω_v Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (hp : r ≠ 0 → p.Prime) (P : LeveledParams q)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin d → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_v : ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_rlk : r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (u : ℕ) (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q) :
    have : NeZero q := ⟨by omega⟩
    (bfvDigitExtractDecodeErrorGame q p e r P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      u).succProbability ≤
      (if r = 0 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.secretBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) := by
  have : NeZero q := ⟨by omega⟩
  exact succProbability_bfvDigitExtractDecodeErrorGame_le hp P _ _ _ u hdvd hdec _ _ _
    (fun hr => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s P.secretBd (hsub_s hr))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_in hsub_v)
    (fun hr => toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd (hsub_rlk hr))

/-- Exact `= 1` MSB-shift overflow sharpness for `bfvDigitExtractDecodeErrorGame`: shifting `vLaw`
by `(delta q (p ^ (e + r)) : ℤ) • plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • 1)` when
`1 < p ^ e` and `[NeZero d]` shifts the encrypted integer by `+ p ^ r` with zero wrap-around noise
(since `p ^ (e + r) ∣ q`), forcing decryption to
`((u / p ^ r + 1 : ℕ) : ZMod (p ^ e)) • 1 ≠ ((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` on every
supported draw. -/
theorem succProbability_bfvDigitExtractDecodeErrorGame_shift_eq_one {d q p e r B_in : ℕ}
    [NeZero d] (hp : r ≠ 0 → p.Prime) (hpe : 1 < p ^ e) (P : LeveledParams q)
    (sLaw vLaw rlkErrLaw : PMF (Negacyclic ℤ d)) (u : ℕ)
    (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q)
    (hs_supp : r ≠ 0 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_in : ℤ))
    (hrlk_supp : r ≠ 0 → ∀ e_k ∈ rlkErrLaw.support, ∀ i, |e_k.coeffs i| ≤ (P.kskBd : ℤ)) :
    have : NeZero q := ⟨by omega⟩
    let e_shift : Negacyclic ℤ d := (delta q (p ^ (e + r)) : ℤ) •
      plainLift (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
    (bfvDigitExtractDecodeErrorGame q p e r P sLaw (vLaw.map (· + e_shift)) rlkErrLaw
      u).succProbability = 1 := by
  have : NeZero q := ⟨by omega⟩
  have htext_ne : p ^ (e + r) ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have : NeZero (p ^ (e + r)) := ⟨htext_ne⟩
  have hpr_pos : 0 < p ^ r := Nat.pos_of_ne_zero fun h0 => htext_ne (by rw [pow_add, h0, mul_zero])
  have hmod0 : q % p ^ (e + r) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  intro _ e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (bfvDigitExtractDecodeErrorGame q p e r P sLaw (vLaw.map (· + e_shift)) rlkErrLaw
      u).toOuterMeasure {false} ≤
      (((if r = 0 then 0 else (0 : ℝ≥0) + (P.ksLen : ℝ≥0) * 0) + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [bfvDigitExtractDecodeErrorGame, PMF.map_comp]
    refine toOuterMeasure_bfvDigitExtractGame_le P sLaw vLaw rlkErrLaw {false} 0 0 0
      (fun hr => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_supp hr _ h)).le)
      ((Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hv_supp _ h)).le)
      (fun hr => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hrlk_supp hr _ h)).le)
      _ fun s rlk a_in v_in hs' hrlk' hv' => ?_
    obtain ⟨hph, -⟩ := phase_encrypt_add_shift (castPoly (q := q) s) a_in v_in hv'
      ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
      (((p ^ r : ℕ) : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
    rw [hmod0, Nat.cast_zero, zero_smul, sub_zero, ← add_smul, ← Nat.cast_add] at hph
    have hok := bfvDigitExtract_decrypt_of_phase (u := u + p ^ r) hp P s rlk hs' hrlk' hdvd
      (encrypt (p ^ (e + r)) (castPoly s) a_in (v_in + e_shift)
        ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d)))
      ⟨v_in, hph, hv'⟩ hdec
    have hdiv : (((u + p ^ r) / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d) =
        ((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1 + 1 := by
      rw [Nat.add_div_right u hpr_pos, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hne : ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d) + 1 ≠
        ((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1 := ne_self_add_one hpe _
    rw [hdiv] at hok
    simp only [Function.comp_apply, Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hok]
    exact hne
  exact hzero.trans (by simp)

/-! ### 4. Non-Degenerate Concrete Witnesses -/

private def witParams : LeveledParams (2 ^ 24) where
  b := 4
  ksLen := 6
  kskBd := 5
  secretBd := 5
  hq_decomp := by decide

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem wit_exp_neg18_le : Real.exp (-(18 : ℝ)) ≤ 1 / 343 := by
  have h7 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have h343 : (343 : ℝ) ≤ Real.exp 18 := by
    have hpow : (7 : ℝ) ^ 3 ≤ (Real.exp 6) ^ 3 := pow_le_pow_left₀ (by norm_num) h7 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h343

private theorem wit_supp_coin {p : Negacyclic ℤ 2}
    (hp : p ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).support) (i : Fin 2) :
    |p.coeffs i| ≤ (5 : ℤ) := by
  rw [PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witCoin]

private theorem wit_step_le {n B C : ℕ}
    (hn : hornerNoise 2 4 (2 ^ 24) witParams 5 n ≤ B)
    (hC : ⌊tensorNoiseBound 2 4 (2 ^ 24) 5 5 B⌋₊ + 900 ≤ C) :
    hornerNoise 2 4 (2 ^ 24) witParams 5 (n + 1) ≤ C := by
  have hmono : tensorNoiseBound 2 4 (2 ^ 24) 5 5 (hornerNoise 2 4 (2 ^ 24) witParams 5 n) ≤
      tensorNoiseBound 2 4 (2 ^ 24) 5 5 B := by
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    gcongr
  have hfl := Nat.floor_mono hmono
  have h900 : witParams.ksLen * 2 * (2 ^ witParams.b - 1) * witParams.kskBd = 900 := rfl
  have hs5 : witParams.secretBd = 5 := rfl
  have h0 : 2 ^ 24 % 4 = 0 := by decide
  simp only [hornerNoise, noiseInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_add, h900, hs5, h0, add_zero]
  omega

private theorem wit_hdec :
    2 * 2 ^ 1 * bfvDigitExtractNoise 2 (2 ^ 24) 2 1 1 witParams 5 < 2 ^ 24 := by
  have h0 : hornerNoise 2 4 (2 ^ 24) witParams 5 0 ≤ 0 := by
    simp [hornerNoise, noiseInterpretation]
  have h1 : hornerNoise 2 4 (2 ^ 24) witParams 5 1 ≤ 1226 :=
    wit_step_le h0 (Nat.add_le_add_right
      (Nat.floor_le_of_le (by norm_num [tensorNoiseBound, scaledProdNoiseBound])) 900)
  have h2 : hornerNoise 2 4 (2 ^ 24) witParams 5 2 ≤ 67430 :=
    wit_step_le h1 (Nat.add_le_add_right
      (Nat.floor_le_of_le (by norm_num [tensorNoiseBound, scaledProdNoiseBound])) 900)
  have h3 : hornerNoise 2 4 (2 ^ 24) witParams 5 3 ≤ 3642447 :=
    wit_step_le h2 (Nat.add_le_add_right
      (Nat.floor_le_of_le (by norm_num [tensorNoiseBound, scaledProdNoiseBound])) 900)
  simp only [bfvDigitExtractNoise]
  rw [show (2 ^ (1 + 0 + 1) : ℕ) = 4 by decide,
    show max 1 ((2 * (1 + 0 + 1) - 1) * (2 - 1)) = 3 by decide]
  omega

-- Witness 1 (`r = 1`, nontrivial prime-power extraction `u = 3 mod 4 ↦ 1 mod 2`): `d = 2`,
-- `q = 2 ^ 24`, `p = 2, e = 1, r = 1`, `b = 4, ksLen = 6`, random `±1` fair-coin secret, RLK
-- errors, and input noise (`σ = 1, B = 5`), uniform masks, proving BOTH `< 1` sub-Gaussian
-- decoding-error bound and exact `= 1` overflow sharpness under the `+ 2` digit shift (all
-- noise-budget checks discharged via `norm_num` + `omega`).
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let e_shift : Negacyclic ℤ 2 := (delta (2 ^ 24) (2 ^ (1 + 1)) : ℤ) •
      plainLift (((2 ^ 1 : ℕ) : ZMod (2 ^ (1 + 1))) • (1 : Negacyclic (ZMod (2 ^ (1 + 1))) 2))
    (bfvDigitExtractDecodeErrorGame (2 ^ 24) 2 1 1 witParams coinLaw coinLaw coinLaw
      3).succProbability < 1 ∧
      (bfvDigitExtractDecodeErrorGame (2 ^ 24) 2 1 1 witParams coinLaw
        (coinLaw.map (· + e_shift)) coinLaw 3).succProbability = 1 := by
  intro coinLaw e_shift
  have hle := succProbability_bfvDigitExtractDecodeErrorGame_le_of_subgaussian (q := 2 ^ 24)
    (p := 2) (e := 1) (r := 1) (B_in := 5) (fun _ => Nat.prime_two) witParams
    witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) 3 (by decide) wit_hdec
  refine ⟨hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvDigitExtractDecodeErrorGame_shift_eq_one (q := 2 ^ 24)
      (p := 2) (e := 1) (r := 1) (B_in := 5) (fun _ => Nat.prime_two) (by decide) witParams
      coinLaw coinLaw coinLaw 3 (by decide) wit_hdec
      (fun _ _ hp => wit_supp_coin hp) (fun _ hp => wit_supp_coin hp)
      (fun _ _ hp => wit_supp_coin hp)⟩
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, witParams, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h18 := wit_exp_neg18_le
  norm_num at h18 ⊢
  linarith

-- Witness 2 (`r = 0` boundary with composite `p = 4` and unbounded secret/RLK errors): directly
-- exercises the `r ≠ 0 →` guards on `hp`, `hs`, and `hrlk`, proving `< 1` (paying only `δ_v`) and
-- exact `= 1` under the `r = 0` `+ 1` shift at `q = 256, p = 4, e = 1, r = 0, u = 3` even when
-- `s = ![100, -100]` and `e_rlk = ![99, -99]` violate `P.secretBd = P.kskBd = 0`.
private example :
    let P0 : LeveledParams 256 := ⟨4, 2, 0, 0, by decide⟩
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let bigS := PMF.pure (Negacyclic.ofCoeffs ![100, -100] : Negacyclic ℤ 2)
    let bigE := PMF.pure (Negacyclic.ofCoeffs ![99, -99] : Negacyclic ℤ 2)
    let e_shift : Negacyclic ℤ 2 := (delta 256 (4 ^ (1 + 0)) : ℤ) •
      plainLift (((4 ^ 0 : ℕ) : ZMod (4 ^ (1 + 0))) • (1 : Negacyclic (ZMod (4 ^ (1 + 0))) 2))
    ¬ Nat.Prime 4 ∧
      (bfvDigitExtractDecodeErrorGame 256 4 1 0 P0 bigS coinLaw bigE 3).succProbability < 1 ∧
      (bfvDigitExtractDecodeErrorGame 256 4 1 0 P0 bigS (coinLaw.map (· + e_shift)) bigE
        3).succProbability = 1 := by
  intro P0 coinLaw bigS bigE e_shift
  have hle := succProbability_bfvDigitExtractDecodeErrorGame_le (q := 256) (p := 4) (e := 1)
    (r := 0) (B_in := 5) (fun h => absurd rfl h) P0 bigS coinLaw bigE 3 (by decide) (by decide)
    0 (Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))) 0
    (fun h => absurd rfl h)
    (toOuterMeasure_polyOfCoeffLaw_le (fun _ : Fin 2 => PMF.uniformOfFintype Bool) witCoin 1 5
      fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun h => absurd rfl h)
  refine ⟨by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_bfvDigitExtractDecodeErrorGame_shift_eq_one (q := 256) (p := 4) (e := 1)
      (r := 0) (B_in := 5) (fun h => absurd rfl h) (by decide) P0 bigS coinLaw bigE 3 (by decide)
      (by decide) (fun h => absurd rfl h) (fun _ hp => wit_supp_coin hp) (fun h => absurd rfl h)⟩
  simp only [↓reduceIte, zero_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h18 := wit_exp_neg18_le
  norm_num at h18 ⊢
  linarith

end Cslib.Crypto.RLWE.BFV
