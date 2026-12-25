/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.RNS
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for Pure-RNS BFV

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/RNS.lean` with probabilistic decoding-error
games, tail union bounds, independent sub-Gaussian coefficient bounds, and exact `= 1`
message-shift sharpness for pure-RNS Fan–Vercauteren BFV over an `RNSBasis` with dyadic decryption
(background: [BajardEynardHasanZucca2017], [FanVercauteren2012], [HaleviPolyakovShoup2019],
[Hoeffding1963], [Vershynin2018]):

1. **Fresh RNS-BFV encryption error game** (`rnsBFVEncryptErrorGame`,
   `succProbability_rnsBFVEncryptErrorGame_le`,
   `succProbability_rnsBFVEncryptErrorGame_le_of_subgaussian`,
   `succProbability_rnsBFVEncryptErrorGame_shift_eq_one`): samples uniform limb masks and integer
   error `v ← errLaw`, bounds dyadic RNS decoding failure via `errLaw`'s `ℓ_∞` tail and independent
   sub-Gaussian coefficients, and proves exact probability `1` failure under the MSB shift
   `(delta B.Q t : ℤ) • 1` for every `1 < t` (with no divisibility constraint between `t` and
   `B.Q`).
2. **RNS-BFV homomorphic-addition error game** (`rnsBFVAddErrorGame`,
   `succProbability_rnsBFVAddErrorGame_le`,
   `succProbability_rnsBFVAddErrorGame_le_of_subgaussian`,
   `succProbability_rnsBFVAddErrorGame_shift_eq_one`): samples uniform limb masks and independent
   errors `(v₁, v₂)`, adds the two RNS ciphertexts limbwise while tracking exact modular plaintext
   wrap-around via `BFV.plainLift_add_eq` and `BFV.castPoly_delta_mul_t` (contributing at most
   `B.Q % t`), bounds failure by the two `ℓ_∞` tails and sub-Gaussian products, and proves exact
   probability `1` failure under the MSB shift `(delta B.Q t : ℤ) • 1` on `errLaw₁` under the same
   noise guard `B₁ + B₂ + B.Q % t`.
3. **RNS-BFV multiplication error game** (`rnsBFVMulErrorGame`,
   `succProbability_rnsBFVMulErrorGame_le`,
   `succProbability_rnsBFVMulErrorGame_le_of_subgaussian`,
   `succProbability_rnsBFVMulErrorGame_shift_eq_one`): samples integer secret `s ← secretLaw`,
   uniform limb masks for both inputs and the unscaled RNS relinearization key (constructed via
   `RLWE.rnsRelinKeyOfErr`), and errors `(v₁, v₂, e_k)`, evaluates `rnsMul` (centered fast base
   extension into `B'` and `m_sk`, dyadic `t / B.Q` scaling, Shenoy–Kumaresan back-conversion, and
   `rnsRelin`) followed by `rnsDecrypt`, bounds failure by the four `ℓ_∞` tails and sub-Gaussian
   products (paying only the `k` limbs of `B` for `e_k`), and proves exact probability `1` failure
   under the MSB shift on `errLaw₁` whenever `m₂ ≠ 0`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/RNS.lean` (deterministic algebraic
  correctness and worst-case `ℓ_∞` noise bounds for pure-RNS BFV without sampled error games),
  `CslibFrontier/Crypto/Computational/RLWE/BGV/RNSNoise.lean` (pure-RNS BGV decoding-error games),
  and `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (single-modulus leveled BFV
  sampled-noise circuit failure).
* Noise propagation feeds the deterministic worst-case `ℓ_∞` bounds of `rnsDecrypt_rnsEncrypt`,
  limbwise addition with `addWrap`, and `rnsDecrypt_rnsMul` on the clean event, combined with
  independent per-coefficient sub-Gaussian tail bounds
  (`Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`).
* Sub-Gaussian theorems take `σ : ℝ≥0` with no positivity side condition: at `σ = 0`, Lean's
  division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid
  (trivial) upper bound matching `HasSubgaussianMGF`.
* Security reductions (`IND-CPA` / `IND-CPA^D`), hybrid key switching with special primes, and
  multi-depth circuit graphs are outside scope. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.rnsBFVEncryptErrorGame`: fresh-encryption dyadic decoding-error game for
  pure-RNS BFV.
* `Cslib.Crypto.RLWE.BFV.rnsBFVAddErrorGame`: limbwise homomorphic-addition dyadic decoding-error
  game for pure-RNS BFV.
* `Cslib.Crypto.RLWE.BFV.rnsBFVMulErrorGame`: pure-RNS multiplication (`rnsMul`) dyadic
  decoding-error game over `(B, B', m_sk)`.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVEncryptErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVEncryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVEncryptErrorGame_shift_eq_one`: tail union bound,
  sub-Gaussian bound, and exact `= 1` MSB-shift sharpness for `rnsBFVEncryptErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVAddErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVAddErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVAddErrorGame_shift_eq_one`: two-tail union bound,
  sub-Gaussian bound, and exact `= 1` MSB-shift sharpness for `rnsBFVAddErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVMulErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVMulErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_rnsBFVMulErrorGame_shift_eq_one`: four-tail union bound,
  sub-Gaussian bound, and exact `= 1` MSB-shift sharpness for `rnsBFVMulErrorGame`.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, Lecture Notes in Computer Science, pp. 423--442, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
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

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Games for Pure-RNS BFV -/

/-- Fresh-encryption dyadic decoding-error game for pure-RNS BFV over `B : RNSBasis k`: pairs
uniform limb masks with integer error `v ← errLaw` and tests whether `rnsDecrypt` disagrees with
`m`. -/
@[expose] noncomputable def rnsBFVEncryptErrorGame {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a =>
    errLaw.map fun v => decide (rnsDecrypt B t prec s (rnsEncrypt t B s a v m) ≠ m)

/-- Limbwise homomorphic-addition dyadic decoding-error game for pure-RNS BFV over `B : RNSBasis k`:
pairs uniform limb masks and independent errors `(v₁, v₂)` for two fresh encryptions of `(m₁, m₂)`
and tests whether `rnsDecrypt` of their limbwise sum disagrees with `m₁ + m₂`. -/
@[expose] noncomputable def rnsBFVAddErrorGame {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
    (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
      errLaw₁.bind fun v₁ =>
        errLaw₂.map fun v₂ =>
          let rct₁ := rnsEncrypt t B s a₁ v₁ m₁
          let rct₂ := rnsEncrypt t B s a₂ v₂ m₂
          decide (rnsDecrypt B t prec s (fun i => rct₁ i + rct₂ i) ≠ m₁ + m₂)

/-- Pure-RNS BFV multiplication dyadic decoding-error game over `(B, B', m_sk)`: samples integer
secret `s ← secretLaw`, uniform limb masks for both input ciphertexts and the unscaled RNS
relinearization key (`rnsRelinKeyOfErr`), and errors `(v₁, v₂, e_k)`, and tests whether
`rnsDecrypt` of `rnsMul` disagrees with `m₁ * m₂`. -/
@[expose] noncomputable def rnsBFVMulErrorGame {k k' d : ℕ} (B : RNSBasis k) (B' : RNSBasis k')
    (m_sk t prec : ℕ) (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  secretLaw.bind fun s =>
    (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
        (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind
          fun a_rlk =>
            errLaw₁.bind fun v₁ =>
              errLaw₂.bind fun v₂ =>
                rlkErrLaw.map fun e_k =>
                  let sRNS : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d := fun _ => castPoly s
                  let rlk := rnsRelinKeyOfErr B sRNS a_rlk e_k
                  let rct₁ := rnsEncrypt t B sRNS a₁ v₁ m₁
                  let rct₂ := rnsEncrypt t B sRNS a₂ v₂ m₂
                  decide (rnsDecrypt B t prec sRNS (rnsMul B B' m_sk t prec rlk rct₁ rct₂) ≠
                    m₁ * m₂)

/-! ### 2. Shared Private Tail, Wrap-Around, and MSB-Shift Helpers -/

private theorem castPoly_delta_mul_t_limb {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (w : Negacyclic ℤ d) (i : Fin k) :
    castPoly (q := B.q i) ((delta B.Q t : ℤ) • ((t : ℤ) • w)) =
      -castPoly (q := B.q i) (((B.Q % t : ℕ) : ℤ) • w) := by
  have h := congrArg (fun x => rnsPolyEquiv B d x i) (castPoly_delta_mul_t (M := B.Q) (t := t) w)
  simpa only [rnsPolyEquiv_castPoly, map_neg, Pi.neg_apply] using h

private theorem ne_self_add_one {d t : ℕ} [NeZero d] (ht : 1 < t) (m : Negacyclic (ZMod t) d) :
    m + 1 ≠ m := by
  have : Fact (1 < t) := ⟨ht⟩
  intro h
  have h1 : (1 : Negacyclic (ZMod t) d) = 0 := add_eq_left.mp h
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h1
  simp only [Negacyclic.coeffs_one, ↓reduceIte, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

private theorem rnsEncrypt_shift_phase {k d t B_v : ℕ} (ht : 1 < t) (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta B.Q t : ℤ) • (1 : Negacyclic ℤ d)
    let v' : Negacyclic ℤ d := v - ((B.Q % t : ℕ) : ℤ) • addWrap m 1
    (∀ i, (rnsEncrypt t B s a (v + e_shift) m i).phase (s i) =
        castPoly ((delta B.Q t : ℤ) • plainLift (m + 1) + v')) ∧
      ∀ j : Fin d, |v'.coeffs j| ≤ ((B_v + B.Q % t : ℕ) : ℤ) := by
  have : NeZero t := ⟨by omega⟩
  have : Fact (1 < t) := ⟨ht⟩
  have h1 : plainLift (1 : Negacyclic (ZMod t) d) = 1 := by
    ext j
    simp only [coeffs_plainLift, Negacyclic.coeffs_one]
    split_ifs
    · exact_mod_cast ZMod.val_one t
    · simp
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hrearr : (delta B.Q t : ℤ) • plainLift m + (v + (delta B.Q t : ℤ) • (1 : Negacyclic ℤ d)) =
        (delta B.Q t : ℤ) • (plainLift m + plainLift (1 : Negacyclic (ZMod t) d)) + v := by
      rw [h1, smul_add]
      abel
    simp only [rnsEncrypt, Ciphertext.phase, add_sub_cancel_left]
    rw [hrearr, plainLift_add_eq m 1, smul_add, map_add, map_add, castPoly_delta_mul_t_limb]
    simp only [map_add, map_sub]
    abel
  · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add]
    have htri := abs_sub (v.coeffs j) (((B.Q % t : ℕ) : ℤ) * (addWrap m 1).coeffs j)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at htri
    linarith [hv j, mul_le_mul_of_nonneg_left (abs_addWrap_le_one m 1 j)
      (Int.natCast_nonneg (B.Q % t))]

private theorem rnsAdd_phase_eq {k d t : ℕ} [NeZero t] (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i))
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ∀ i, (rct₁ i).phase (s i) = castPoly ((delta B.Q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ∀ i, (rct₂ i).phase (s i) = castPoly ((delta B.Q t : ℤ) • plainLift m₂ + v₂))
    (i : Fin k) :
    (rct₁ i + rct₂ i).phase (s i) =
      castPoly ((delta B.Q t : ℤ) • plainLift (m₁ + m₂) +
        (v₁ + v₂ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ m₂)) := by
  have hrearr : (delta B.Q t : ℤ) • plainLift m₁ + v₁ + ((delta B.Q t : ℤ) • plainLift m₂ + v₂) =
      (delta B.Q t : ℤ) • (plainLift m₁ + plainLift m₂) + (v₁ + v₂) := by
    rw [smul_add]
    abel
  rw [Ciphertext.phase_add, hph₁ i, hph₂ i, ← map_add, hrearr, plainLift_add_eq, smul_add,
    map_add, map_add, castPoly_delta_mul_t_limb]
  simp only [map_add, map_sub]
  abel

private theorem toOuterMeasure_rnsAdd_bind_le {k d : ℕ} (B : RNSBasis k)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (B₁ B₂ : ℕ) (ev : Set Bool) (δ₁ δ₂ : ℝ≥0)
    (pred : (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      Negacyclic ℤ d → Negacyclic ℤ d → Bool)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hgood : ∀ a₁ a₂ v₁ v₂,
      (∀ r : Fin d, |v₁.coeffs r| ≤ (B₁ : ℤ)) →
      (∀ r : Fin d, |v₂.coeffs r| ≤ (B₂ : ℤ)) →
      pred a₁ a₂ v₁ v₂ ∉ ev) :
    letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    ((PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
        errLaw₁.bind fun v₁ => errLaw₂.map fun v₂ => pred a₁ a₂ v₁ v₂).toOuterMeasure ev ≤
      ((δ₁ + δ₂ : ℝ≥0) : ENNReal) := by
  have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  simp only [← PMF.bind_pure_comp, ENNReal.coe_add]
  exact PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
    (PMF.toOuterMeasure_bind_le_add errLaw₁ _ _ ev (δ₂ : ENNReal) fun v₁ _ h1 =>
      (PMF.toOuterMeasure_bind_le_add errLaw₂ _ {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ev 0
        fun v₂ _ h2 => by
          have hnot := hgood a₁ a₂ v₁ v₂ (not_not.mp h1) (not_not.mp h2)
          simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot,
            le_rfl]).trans (by simpa only [add_zero] using hv₂)).trans (add_le_add hv₁ le_rfl)

private theorem toOuterMeasure_rnsMul_bind_le {k d : ℕ} (B : RNSBasis k)
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (B_s B₁ B₂ B_ksk : ℕ) (ev : Set Bool) (δ_s δ₁ δ₂ δ_k : ℝ≥0)
    (pred : Negacyclic ℤ d →
      (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) →
      (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d) →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin k → Negacyclic ℤ d) → Bool)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k)
    (hgood : ∀ s a₁ a₂ a_rlk v₁ v₂ e_k,
      (∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)) →
      (∀ r : Fin d, |v₁.coeffs r| ≤ (B₁ : ℤ)) →
      (∀ r : Fin d, |v₂.coeffs r| ≤ (B₂ : ℤ)) →
      (∀ i r, |(e_k i).coeffs r| ≤ (B_ksk : ℤ)) →
      pred s a₁ a₂ a_rlk v₁ v₂ e_k ∉ ev) :
    letI : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    (secretLaw.bind fun s =>
      (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₁ =>
        (PMF.uniformOfFintype (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)).bind fun a₂ =>
          (PMF.uniformOfFintype (Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)).bind
            fun a_rlk => errLaw₁.bind fun v₁ => errLaw₂.bind fun v₂ =>
              rlkErrLaw.map fun e_k => pred s a₁ a₂ a_rlk v₁ v₂ e_k).toOuterMeasure ev ≤
      ((δ_s + δ₁ + δ₂ + δ_k : ℝ≥0) : ENNReal) := by
  have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
  simp only [← PMF.bind_pure_comp, ENNReal.coe_add, add_assoc]
  exact (PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev ((δ₁ : ENNReal) + ((δ₂ : ENNReal) + δ_k))
    fun s _ hsg =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk =>
      (PMF.toOuterMeasure_bind_le_add errLaw₁ _ _ ev ((δ₂ : ENNReal) + δ_k) fun v₁ _ h1 =>
        (PMF.toOuterMeasure_bind_le_add errLaw₂ _ _ ev (δ_k : ENNReal) fun v₂ _ h2 =>
          (PMF.toOuterMeasure_bind_le_add rlkErrLaw _
            {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ev 0 fun e_k _ hk => by
              have hnot := hgood s a₁ a₂ a_rlk v₁ v₂ e_k (not_not.mp hsg) (not_not.mp h1)
                (not_not.mp h2) (not_not.mp hk)
              simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot,
                le_rfl]).trans (by simpa only [add_zero] using hek)).trans
          (add_le_add hv₂ le_rfl)).trans (add_le_add hv₁ le_rfl)).trans (add_le_add hs le_rfl)

/-! ### 3. Fresh RNS-BFV Encryption Error Bounds -/

/-- Tail union bound for `rnsBFVEncryptErrorGame`: under `k * t / 2 ^ prec < ε` and
`2 * (t * B_v + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q`, the dyadic decoding-failure probability
is at most `δ_v`. -/
theorem succProbability_rnsBFVEncryptErrorGame_le {k d t prec B_v : ℕ} [NeZero t] {ε : ℚ}
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * B_v + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (1 - 2 * ε) * B.Q)
    (δ_v : ℝ≥0) (hv : errLaw.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_v) :
    (rnsBFVEncryptErrorGame B t prec s errLaw m).succProbability ≤ δ_v := by
  have houter : (rnsBFVEncryptErrorGame B t prec s errLaw m).toOuterMeasure {true} ≤
      (δ_v : ENNReal) := by
    unfold rnsBFVEncryptErrorGame
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [← PMF.bind_pure_comp]
    refine (PMF.toOuterMeasure_bind_le_add errLaw _
      {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ)} {true} 0
      fun v _ h => ?_).trans (by simpa only [add_zero] using hv)
    have hdec := rnsDecrypt_rnsEncrypt hprec s a v m fun j => by
      have hj : |(v.coeffs j : ℚ)| ≤ (B_v : ℚ) := by
        simpa only [Int.cast_abs, Int.cast_natCast] using
          (Int.cast_le (R := ℚ)).mpr (not_not.mp h j)
      nlinarith [Nat.cast_nonneg (α := ℚ) t]
    simp [hdec]
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

/-- Sub-Gaussian tail bound for `rnsBFVEncryptErrorGame`: when `errLaw` draws `d` independent
sub-Gaussian integer coefficients with variance proxy `σ ^ 2`, failure probability is at most
`d * (2 * exp (-(B_v + 1)² / (2 * σ²)))`. -/
theorem succProbability_rnsBFVEncryptErrorGame_le_of_subgaussian {k d t prec B_v : ℕ} [NeZero t]
    {ε : ℚ} {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (μ : Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ r).toMeasure)
    (m : Negacyclic (ZMod t) d) (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * B_v + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (1 - 2 * ε) * B.Q) :
    (rnsBFVEncryptErrorGame B t prec s
        ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun r => val (ω r))
        m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  succProbability_rnsBFVEncryptErrorGame_le B s _ m hprec hQ _
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B_v hsub
          (fun ω => Negacyclic.ofCoeffs fun r => val (ω r)) _ fun _ h => by simpa using h)

/-- Exact `= 1` MSB-shift sharpness for `rnsBFVEncryptErrorGame`: for every `1 < t` (with no
divisibility condition between `t` and `B.Q`), shifting any error law supported on `‖v‖_∞ ≤ B_v`
by `(delta B.Q t : ℤ) • 1` causes `rnsDecrypt` to return `m + 1 ≠ m` on every supported draw,
forcing failure probability `1`. -/
theorem succProbability_rnsBFVEncryptErrorGame_shift_eq_one {k d t prec B_v : ℕ} [NeZero d]
    {ε : ℚ} (ht : 1 < t) (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * ((B_v + B.Q % t : ℕ) : ℚ) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q)
    (hv : errLaw.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta B.Q t : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBFVEncryptErrorGame B t prec s (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  intro e_shift
  have : NeZero t := ⟨by omega⟩
  have h0 : (rnsBFVEncryptErrorGame B t prec s (errLaw.map (· + e_shift)) m).toOuterMeasure
      {false} ≤ 0 := by
    unfold rnsBFVEncryptErrorGame
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    refine (PMF.toOuterMeasure_bind_le_add errLaw _
      {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ)} {false} 0
      fun v _ h => ?_).trans (by simpa only [add_zero] using hv)
    obtain ⟨hph, hbd⟩ := rnsEncrypt_shift_phase ht B s a v m (not_not.mp h)
    have hdec := rnsDecrypt_eq hprec s _ (m + 1) _ hph fun j => by
      have hj : |((v - ((B.Q % t : ℕ) : ℤ) • addWrap m 1).coeffs j : ℚ)| ≤
          ((B_v + B.Q % t : ℕ) : ℚ) := by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr (hbd j)
      nlinarith [Nat.cast_nonneg (α := ℚ) t]
    have hnot : decide (rnsDecrypt B t prec s (rnsEncrypt t B s a (v + e_shift) m) ≠ m) ∉
        ({false} : Set Bool) := by
      dsimp only [e_shift]
      simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
      exact ne_self_add_one ht m
    simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]
  rw [PMF.toOuterMeasure_apply_singleton] at h0
  exact le_antisymm (Game.succProbability_le_one _) (by
    simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le
      (Game.failProbability_le_iff_apply_false_le (c := 0).mpr
        (by simpa only [ENNReal.coe_zero] using h0)))

/-! ### 4. Homomorphic-Addition Error Bounds -/

/-- Two-tail union bound for `rnsBFVAddErrorGame`: under `k * t / 2 ^ prec < ε` and
`2 * (t * (B₁ + B₂ + B.Q % t) + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q`, the dyadic
decoding-failure probability of limbwise ciphertext addition is at most `δ₁ + δ₂`. -/
theorem succProbability_rnsBFVAddErrorGame_le {k d t prec B₁ B₂ : ℕ} [NeZero t] {ε : ℚ}
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * ((B₁ + B₂ + B.Q % t : ℕ) : ℚ) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q)
    (δ₁ δ₂ : ℝ≥0)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂) :
    (rnsBFVAddErrorGame B t prec s errLaw₁ errLaw₂ m₁ m₂).succProbability ≤ δ₁ + δ₂ := by
  have houter : (rnsBFVAddErrorGame B t prec s errLaw₁ errLaw₂ m₁ m₂).toOuterMeasure {true} ≤
      ((δ₁ + δ₂ : ℝ≥0) : ENNReal) := by
    refine toOuterMeasure_rnsAdd_bind_le B errLaw₁ errLaw₂ B₁ B₂ {true} δ₁ δ₂ _ hv₁ hv₂
      fun a₁ a₂ v₁ v₂ h1 h2 => ?_
    have hph := rnsAdd_phase_eq B s (rnsEncrypt t B s a₁ v₁ m₁) (rnsEncrypt t B s a₂ v₂ m₂) m₁ m₂
      v₁ v₂ (fun i => by simp [rnsEncrypt, Ciphertext.phase])
      (fun i => by simp [rnsEncrypt, Ciphertext.phase])
    have hdec := rnsDecrypt_eq hprec s _ (m₁ + m₂) _ hph fun j => by
      have hbd : |(v₁ + v₂ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ m₂).coeffs j| ≤
          ((B₁ + B₂ + B.Q % t : ℕ) : ℤ) := by
        simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
        have htri := abs_sub (v₁.coeffs j + v₂.coeffs j)
          (((B.Q % t : ℕ) : ℤ) * (addWrap m₁ m₂).coeffs j)
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at htri
        linarith [abs_add_le (v₁.coeffs j) (v₂.coeffs j), h1 j, h2 j,
          mul_le_mul_of_nonneg_left (abs_addWrap_le_one m₁ m₂ j) (Int.natCast_nonneg (B.Q % t))]
      have hj : |((v₁ + v₂ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ m₂).coeffs j : ℚ)| ≤
          ((B₁ + B₂ + B.Q % t : ℕ) : ℚ) := by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hbd
      nlinarith [Nat.cast_nonneg (α := ℚ) t]
    dsimp only
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

/-- Sub-Gaussian tail bound for `rnsBFVAddErrorGame`: when `v₁, v₂` draw independent sub-Gaussian
integer coefficients with variance proxies `σ₁ ^ 2, σ₂ ^ 2`, failure probability is at most the sum
of the two `d`-coefficient exponential tails. -/
theorem succProbability_rnsBFVAddErrorGame_le_of_subgaussian {k d t prec B₁ B₂ : ℕ} [NeZero t]
    {ε : ℚ} {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (μ₁ : Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin d → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (hsub₁ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d) (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * ((B₁ + B₂ + B.Q % t : ℕ) : ℚ) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q) :
    (rnsBFVAddErrorGame B t prec s
        ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
        ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
        m₁ m₂).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) :=
  succProbability_rnsBFVAddErrorGame_le B s _ _ m₁ m₂ hprec hQ _ _
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ₁ val₁ σ₁ B₁ hsub₁
          (fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r)) _ fun _ h => by simpa using h)
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ₂ val₂ σ₂ B₂ hsub₂
          (fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r)) _ fun _ h => by simpa using h)

/-- Exact `= 1` MSB-shift sharpness for `rnsBFVAddErrorGame`: for every `1 < t` (with no
divisibility condition between `t` and `B.Q`), shifting `errLaw₁` by `(delta B.Q t : ℤ) • 1`
under the same noise guard `B₁ + B₂ + B.Q % t` causes `rnsDecrypt` to return
`(m₁ + m₂) + 1 ≠ m₁ + m₂` on every supported draw. -/
theorem succProbability_rnsBFVAddErrorGame_shift_eq_one {k d t prec B₁ B₂ : ℕ} [NeZero d] {ε : ℚ}
    (ht : 1 < t) (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (hQ : 2 * ((t : ℚ) * ((B₁ + B₂ + B.Q % t : ℕ) : ℚ) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ 0)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta B.Q t : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBFVAddErrorGame B t prec s (errLaw₁.map (· + e_shift)) errLaw₂ m₁ m₂).succProbability =
      1 := by
  intro e_shift
  have : NeZero t := ⟨by omega⟩
  have : Fact (1 < t) := ⟨ht⟩
  have h0 : (rnsBFVAddErrorGame B t prec s (errLaw₁.map (· + e_shift)) errLaw₂ m₁ m₂).toOuterMeasure
      {false} ≤ 0 := by
    unfold rnsBFVAddErrorGame
    simp only [PMF.bind_map]
    refine (toOuterMeasure_rnsAdd_bind_le B errLaw₁ errLaw₂ B₁ B₂ {false} 0 0 _ hv₁ hv₂
      fun a₁ a₂ v₁ v₂ h1 h2 => ?_).trans (by simp)
    obtain ⟨hph₁, -⟩ := rnsEncrypt_shift_phase ht B s a₁ v₁ m₁ h1
    set w := v₁ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ 1 + v₂ -
      ((B.Q % t : ℕ) : ℤ) • addWrap (m₁ + 1) m₂
    have hph := rnsAdd_phase_eq B s (rnsEncrypt t B s a₁ (v₁ + e_shift) m₁)
      (rnsEncrypt t B s a₂ v₂ m₂) (m₁ + 1) m₂ (v₁ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ 1) v₂
      hph₁ (fun i => by simp [rnsEncrypt, Ciphertext.phase])
    have hcarry (j : Fin d) : |(addWrap m₁ 1 + addWrap (m₁ + 1) m₂).coeffs j| ≤ 1 := by
      have hm₁ := ZMod.val_lt (m₁.coeffs j)
      have hm₂ := ZMod.val_lt (m₂.coeffs j)
      have h1v : ((1 : Negacyclic (ZMod t) d).coeffs j).val ≤ 1 := by
        rw [Negacyclic.coeffs_one]
        split_ifs
        · simp [ZMod.val_one t]
        · simp
      have hsum : ((m₁.coeffs j).val + ((1 : Negacyclic (ZMod t) d).coeffs j).val) / t +
          (((m₁.coeffs j).val + ((1 : Negacyclic (ZMod t) d).coeffs j).val) % t +
            (m₂.coeffs j).val) / t ≤ 1 := by
        by_cases hlt : (m₁.coeffs j).val + ((1 : Negacyclic (ZMod t) d).coeffs j).val < t
        · rw [Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt hlt]
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        · have heq : (m₁.coeffs j).val + ((1 : Negacyclic (ZMod t) d).coeffs j).val = t := by omega
          rw [heq, Nat.div_self (by omega), Nat.mod_self, zero_add, Nat.div_eq_of_lt hm₂]
      simp only [Negacyclic.coeffs_add, Pi.add_apply, addWrap, ZMod.val_add]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hsum
    have hdec := rnsDecrypt_eq hprec s _ ((m₁ + 1) + m₂) w hph fun j => by
      have hrew : w.coeffs j = (v₁.coeffs j + v₂.coeffs j) -
          ((B.Q % t : ℕ) : ℤ) * (addWrap m₁ 1 + addWrap (m₁ + 1) m₂).coeffs j := by
        simp only [w, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hbd : |w.coeffs j| ≤ ((B₁ + B₂ + B.Q % t : ℕ) : ℤ) := by
        rw [hrew]
        have htri := abs_sub (v₁.coeffs j + v₂.coeffs j)
          (((B.Q % t : ℕ) : ℤ) * (addWrap m₁ 1 + addWrap (m₁ + 1) m₂).coeffs j)
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at htri
        simp only [Nat.cast_add]
        linarith [abs_add_le (v₁.coeffs j) (v₂.coeffs j), h1 j, h2 j,
          mul_le_mul_of_nonneg_left (hcarry j) (Int.natCast_nonneg (B.Q % t))]
      have hj : |(w.coeffs j : ℚ)| ≤ ((B₁ + B₂ + B.Q % t : ℕ) : ℚ) := by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hbd
      nlinarith [Nat.cast_nonneg (α := ℚ) t]
    rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    dsimp only [e_shift]
    rw [hdec, show (m₁ + 1) + m₂ = (m₁ + m₂) + 1 by ring]
    exact ne_self_add_one ht (m₁ + m₂)
  rw [PMF.toOuterMeasure_apply_singleton] at h0
  exact le_antisymm (Game.succProbability_le_one _) (by
    simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le
      (Game.failProbability_le_iff_apply_false_le (c := 0).mpr
        (by simpa only [ENNReal.coe_zero] using h0)))

/-! ### 5. Pure-RNS Multiplication Error Bounds -/

/-- Four-tail union bound for `rnsBFVMulErrorGame`: under the coprimality, auxiliary-modulus,
dyadic-precision, and multiplication noise-budget hypotheses of `rnsDecrypt_rnsMul`, the dyadic
decoding-failure probability of `rnsMul` is at most `δ_s + δ₁ + δ₂ + δ_k`. -/
theorem succProbability_rnsBFVMulErrorGame_le {k k' d m_sk t prec B_s B₁ B₂ B_ksk : ℕ}
    [NeZero t] {ε : ℚ} (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : Nat.Coprime B.Q B'.Q) (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk)
    (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hdec : 2 * ((t : ℚ) * (rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ +
        (d * (∑ i, B.q i / 2) * B_ksk : ℕ)) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q)
    (δ_s δ₁ δ₂ δ_k : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_k) :
    (rnsBFVMulErrorGame B B' m_sk t prec secretLaw errLaw₁ errLaw₂ rlkErrLaw m₁ m₂).succProbability
      ≤ δ_s + δ₁ + δ₂ + δ_k := by
  have houter : (rnsBFVMulErrorGame B B' m_sk t prec secretLaw errLaw₁ errLaw₂ rlkErrLaw
      m₁ m₂).toOuterMeasure {true} ≤ ((δ_s + δ₁ + δ₂ + δ_k : ℝ≥0) : ENNReal) := by
    refine toOuterMeasure_rnsMul_bind_le B secretLaw errLaw₁ errLaw₂ rlkErrLaw B_s B₁ B₂ B_ksk
      {true} δ_s δ₁ δ₂ δ_k _ hs hv₁ hv₂ hek fun s a₁ a₂ a_rlk v₁ v₂ e_k hsg h1 h2 hk => ?_
    have hmul := rnsDecrypt_rnsMul hQP hQsk hPsk hms hP hprec s hsg
      (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k) e_k
      (isRNSRelinKey_rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k) hk
      (rnsEncrypt t B (fun _ => castPoly s) a₁ v₁ m₁)
      (rnsEncrypt t B (fun _ => castPoly s) a₂ v₂ m₂) m₁ m₂ v₁ v₂
      (fun i => by simp [rnsEncrypt, Ciphertext.phase])
      (fun i => by simp [rnsEncrypt, Ciphertext.phase]) h1 h2 hdec
    dsimp only
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hmul]
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

/-- Sub-Gaussian tail bound for `rnsBFVMulErrorGame`: when `s, v₁, v₂, e_k` draw independent
sub-Gaussian integer coefficients with variance proxies `σ_s ^ 2, σ₁ ^ 2, σ₂ ^ 2, σ_k ^ 2`, failure
probability is at most the sum of the four coefficient-count exponential tails (`d`, `d`, `d`, and
`k * d` for the `k` limbs of `B`). -/
theorem succProbability_rnsBFVMulErrorGame_le_of_subgaussian
    {k k' d m_sk t prec B_s B₁ B₂ B_ksk : ℕ} [NeZero t] {ε : ℚ}
    {Ω_s Ω₁ Ω₂ Ω_k : Type*} [Finite Ω_s] [Finite Ω₁] [Finite Ω₂] [Finite Ω_k]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [MeasurableSpace Ω_k] [MeasurableSingletonClass Ω_k]
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : Nat.Coprime B.Q B'.Q) (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk)
    (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ₁ : Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin d → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (μ_k : Fin k × Fin d → PMF Ω_k) (val_k : Ω_k → ℤ) (σ_k : ℝ≥0)
    (hsub_s : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (hsub₁ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (hsub_k : ∀ p : Fin k × Fin d,
      HasSubgaussianMGF (fun x => (val_k x : ℝ)) (σ_k ^ 2) (μ_k p).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hdec : 2 * ((t : ℚ) * (rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ +
        (d * (∑ i, B.q i / 2) * B_ksk : ℕ)) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q) :
    (rnsBFVMulErrorGame B B' m_sk t prec
        ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
        ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
        ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
        ((Probability.PMF.pi μ_k).map fun ω i => Negacyclic.ofCoeffs fun r => val_k (ω (i, r)))
        m₁ m₂).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
      Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_k : ℝ) ^ 2)))) :=
  succProbability_rnsBFVMulErrorGame_le B B' hQP hQsk hPsk hms hP hprec _ _ _ _ m₁ m₂ hdec
    _ _ _ _
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_s val_s σ_s B_s hsub_s
          (fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r)) _ fun _ h => by simpa using h)
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ₁ val₁ σ₁ B₁ hsub₁
          (fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r)) _ fun _ h => by simpa using h)
    (by
      simpa only [Fintype.card_fin] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ₂ val₂ σ₂ B₂ hsub₂
          (fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r)) _ fun _ h => by simpa using h)
    (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
        Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_k val_k σ_k B_ksk hsub_k
          (fun ω i => Negacyclic.ofCoeffs fun r => val_k (ω (i, r)))
          {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)}
          (fun ω hω hall => hω fun i r => by simpa using hall (i, r)))

/-- Exact `= 1` MSB-shift sharpness for `rnsBFVMulErrorGame`: whenever `m₂ ≠ 0` (with no
divisibility condition between `t` and `B.Q`), shifting `errLaw₁` by `(delta B.Q t : ℤ) • 1`
causes `rnsDecrypt` of `rnsMul` to return `(m₁ + 1) * m₂ = m₁ * m₂ + m₂ ≠ m₁ * m₂` on every
supported draw, forcing failure probability `1`. -/
theorem succProbability_rnsBFVMulErrorGame_shift_eq_one
    {k k' d m_sk t prec B_s B₁ B₂ B_ksk : ℕ} [NeZero t] {ε : ℚ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : Nat.Coprime B.Q B'.Q) (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk)
    (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (secretLaw errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : m₂ ≠ 0)
    (hdec : 2 * ((t : ℚ) * (rnsTensorNoiseBound d t k B.Q prec B_s (B₁ + B.Q % t) B₂ +
        (d * (∑ i, B.q i / 2) * B_ksk : ℕ)) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ r : Fin d, |s.coeffs r| ≤ (B_s : ℤ)} ≤ 0)
    (hv₁ : errLaw₁.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₁ : ℤ)} ≤ 0)
    (hv₂ : errLaw₂.toOuterMeasure {v | ¬ ∀ r : Fin d, |v.coeffs r| ≤ (B₂ : ℤ)} ≤ 0)
    (hek : rlkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_ksk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta B.Q t : ℤ) • (1 : Negacyclic ℤ d)
    (rnsBFVMulErrorGame B B' m_sk t prec secretLaw (errLaw₁.map (· + e_shift)) errLaw₂ rlkErrLaw
      m₁ m₂).succProbability = 1 := by
  intro e_shift
  have ht : 1 < t := by
    have hpos := NeZero.pos t
    by_contra hle
    have ht1 : t = 1 := by omega
    subst ht1
    exact hm₂ (by
      ext j
      exact Subsingleton.elim _ _)
  have h0 : (rnsBFVMulErrorGame B B' m_sk t prec secretLaw (errLaw₁.map (· + e_shift)) errLaw₂
      rlkErrLaw m₁ m₂).toOuterMeasure {false} ≤ 0 := by
    unfold rnsBFVMulErrorGame
    simp only [PMF.bind_map]
    refine (toOuterMeasure_rnsMul_bind_le B secretLaw errLaw₁ errLaw₂ rlkErrLaw B_s B₁ B₂ B_ksk
      {false} 0 0 0 0 _ hs hv₁ hv₂ hek fun s a₁ a₂ a_rlk v₁ v₂ e_k hsg h1 h2 hk => ?_).trans
      (by simp)
    obtain ⟨hph₁, hbd₁⟩ := rnsEncrypt_shift_phase ht B (fun _ => castPoly s) a₁ v₁ m₁ h1
    have hmul := rnsDecrypt_rnsMul hQP hQsk hPsk hms hP hprec s hsg
      (rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k) e_k
      (isRNSRelinKey_rnsRelinKeyOfErr B (fun _ => castPoly s) a_rlk e_k) hk
      (rnsEncrypt t B (fun _ => castPoly s) a₁ (v₁ + e_shift) m₁)
      (rnsEncrypt t B (fun _ => castPoly s) a₂ v₂ m₂) (m₁ + 1) m₂
      (v₁ - ((B.Q % t : ℕ) : ℤ) • addWrap m₁ 1) v₂
      hph₁ (fun i => by simp [rnsEncrypt, Ciphertext.phase]) hbd₁ h2 hdec
    have hne : (m₁ + 1) * m₂ ≠ m₁ * m₂ := by
      rw [add_mul, one_mul]
      intro h
      exact hm₂ (add_eq_left.mp h)
    rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    dsimp only [e_shift]
    rw [hmul]
    exact hne
  rw [PMF.toOuterMeasure_apply_singleton] at h0
  exact le_antisymm (Game.succProbability_le_one _) (by
    simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le
      (Game.failProbability_le_iff_apply_false_le (c := 0).mpr
        (by simpa only [ENNReal.coe_zero] using h0)))

/-! ### 6. Concrete Non-Degenerate `< 1` and `= 1` Witnesses -/

private def witBasisQ : RNSBasis 2 where
  q := ![1009, 1021]
  hq := by
    intro i
    fin_cases i <;> decide
  hcop := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private def witBasisP : RNSBasis 2 where
  q := ![10007, 10009]
  hq := by
    intro i
    fin_cases i <;> decide
  hcop := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private theorem witBasisQ_Q : witBasisQ.Q = 1030189 := by
  simp [witBasisQ, RNSBasis.Q, Fin.prod_univ_two]

private theorem witBasisP_Q : witBasisP.Q = 100160063 := by
  simp [witBasisP, RNSBasis.Q, Fin.prod_univ_two]

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => if ω r then 1 else -1

private noncomputable def witCoinRlkLaw : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map fun ω i =>
    Negacyclic.ofCoeffs fun r => if ω (i, r) then 1 else -1

private theorem witCoinPolyLaw_tail_zero :
    witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ r : Fin 2, |p.coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [witCoinPolyLaw, PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun r => by cases h : ω r <;> simp [h]

private theorem witPolyTail_lt_fifth :
    Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) <
      (1 / 5 : ℝ≥0) := by
  have hexp : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity),
    show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(32 : ℝ) by norm_num, Real.exp_neg]
  have hpos := Real.exp_pos 32
  push_cast
  rw [← mul_assoc, mul_inv_lt_iff₀ hpos]
  linarith

-- Witness 1a (`< 1` sub-Gaussian bound for `rnsBFVEncryptErrorGame`): `k = 2` (`![1009, 1021]`,
-- `Q % 5 = 4 ≠ 0`), `d = 2`, `t = 5`, `prec = 7`, `ε = 1 / 8`, non-constant `m = ![3, 2]`, nonzero
-- secret `s = ![1, -1]`, uniform limb masks, and fair `±1` coin error (`σ = 1, B_v = 7`).
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasisQ.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    (rnsBFVEncryptErrorGame witBasisQ 5 7 s witCoinPolyLaw m).succProbability < 1 := by
  intro s m
  have hQ : 2 * ((5 : ℚ) * (7 : ℕ) + ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) <
      (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q]
    norm_num
  have hle := succProbability_rnsBFVEncryptErrorGame_le_of_subgaussian (prec := 7) (B_v := 7)
    (ε := 1 / 8) witBasisQ s (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by norm_num) hQ
  exact hle.trans_lt (by
    simpa only [Nat.cast_ofNat, NNReal.coe_one] using witPolyTail_lt_fifth.trans (by norm_num))

-- Witness 1b (negative witness for `rnsBFVEncryptErrorGame`): exact probability `1` under MSB
-- shift `(delta witBasisQ.Q 5 : ℤ) • 1` with random uniform masks and random `±1` coin error.
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasisQ.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    let e_shift : Negacyclic ℤ 2 := (delta witBasisQ.Q 5 : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBFVEncryptErrorGame witBasisQ 5 7 s (witCoinPolyLaw.map (· + e_shift)) m).succProbability =
      1 := by
  have hQ : 2 * ((5 : ℚ) * ((1 + witBasisQ.Q % 5 : ℕ) : ℚ) +
      ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) < (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q]
    norm_num
  exact succProbability_rnsBFVEncryptErrorGame_shift_eq_one (B_v := 1) (ε := 1 / 8) (by decide)
    witBasisQ (fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])) witCoinPolyLaw
    (Negacyclic.ofCoeffs ![3, 2]) (by norm_num) hQ witCoinPolyLaw_tail_zero

-- Witness 2a (`< 1` sub-Gaussian bound for `rnsBFVAddErrorGame`): `k = 2` (`![1009, 1021]`),
-- `d = 2`, `t = 5`, `prec = 7`, `ε = 1 / 8`, non-constant `m₁ = ![3, 2]`, `m₂ = ![4, 2]` (wrapping
-- modulo `5` in slot `0`), uniform limb masks, and fair `±1` coin errors (`σ = 1, B = 7`).
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasisQ.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![4, 2]
    (rnsBFVAddErrorGame witBasisQ 5 7 s witCoinPolyLaw witCoinPolyLaw m₁ m₂).succProbability <
      1 := by
  intro s m₁ m₂
  have hQ : 2 * ((5 : ℚ) * ((7 + 7 + witBasisQ.Q % 5 : ℕ) : ℚ) +
      ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) < (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q]
    norm_num
  have hle := succProbability_rnsBFVAddErrorGame_le_of_subgaussian (prec := 7) (B₁ := 7) (B₂ := 7)
    (ε := 1 / 8) witBasisQ s
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by norm_num) hQ
  refine hle.trans_lt ?_
  have ht : Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < (1 / 5 : ℝ≥0) := by
    simpa only [NNReal.coe_one] using witPolyTail_lt_fifth
  calc _ < (1 / 5 : ℝ≥0) + (1 / 5 : ℝ≥0) := add_lt_add ht ht
    _ < 1 := by norm_num

-- Witness 2b (negative witness for `rnsBFVAddErrorGame`): exact probability `1` under MSB shift on
-- `errLaw₁` with non-constant `m₁ = ![3, 2]`, `m₂ = ![4, 2]`, uniform masks, and random `±1` coin
-- errors.
private example :
    let s : ∀ i : Fin 2, Negacyclic (ZMod (witBasisQ.q i)) 2 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![4, 2]
    let e_shift : Negacyclic ℤ 2 := (delta witBasisQ.Q 5 : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBFVAddErrorGame witBasisQ 5 7 s (witCoinPolyLaw.map (· + e_shift)) witCoinPolyLaw
      m₁ m₂).succProbability = 1 := by
  have hQ : 2 * ((5 : ℚ) * ((1 + 1 + witBasisQ.Q % 5 : ℕ) : ℚ) +
      ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) < (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q]
    norm_num
  exact succProbability_rnsBFVAddErrorGame_shift_eq_one (B₁ := 1) (B₂ := 1) (ε := 1 / 8)
    (by decide) witBasisQ (fun _ => castPoly (Negacyclic.ofCoeffs ![1, -1])) witCoinPolyLaw
    witCoinPolyLaw (Negacyclic.ofCoeffs ![3, 2]) (Negacyclic.ofCoeffs ![4, 2]) (by norm_num) hQ
    witCoinPolyLaw_tail_zero witCoinPolyLaw_tail_zero

private theorem witMul_params :
    Nat.Coprime witBasisQ.Q witBasisP.Q ∧ Nat.Coprime witBasisQ.Q 3 ∧
      Nat.Coprime witBasisP.Q 3 ∧
      2 ^ 7 * (2 * (2 + 1) ^ 2 * 5 * witBasisQ.Q + 1) + 2 * 2 * 5 < 2 ^ 7 * witBasisP.Q ∧
      ∑ i, witBasisQ.q i / 2 = 1014 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · rw [witBasisQ_Q, witBasisP_Q]
    decide
  · rw [witBasisQ_Q]
    decide
  · rw [witBasisP_Q]
    decide
  · rw [witBasisQ_Q, witBasisP_Q]
    norm_num

-- Witness 3a (`< 1` sub-Gaussian bound for `rnsBFVMulErrorGame`): `B = [1009, 1021]`,
-- `B' = [10007, 10009]`, `m_sk = 3`, `d = 2`, `t = 5`, `prec = 7`, `ε = 1 / 8`, non-constant
-- `m₁ = ![3, 2]`, `m₂ = ![4, 2]`, uniform masks, and fair `±1` coin secret/errors (`σ = 1, B = 7`).
private example :
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![4, 2]
    (rnsBFVMulErrorGame witBasisQ witBasisP 3 5 7 witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw
      witCoinRlkLaw m₁ m₂).succProbability < 1 := by
  intro m₁ m₂
  obtain ⟨hQP, hQsk, hPsk, hP, hsum⟩ := witMul_params
  have hdec : 2 * ((5 : ℚ) * (rnsTensorNoiseBound 2 5 2 witBasisQ.Q 7 7 7 7 +
      (2 * (∑ i, witBasisQ.q i / 2) * 7 : ℕ)) + ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) <
      (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q, hsum]
    norm_num [rnsTensorNoiseBound, tensorNoiseBound, scaledProdNoiseBound]
  have hle := succProbability_rnsBFVMulErrorGame_le_of_subgaussian
    (B_s := 7) (B₁ := 7) (B₂ := 7) (B_ksk := 7) (ε := 1 / 8) witBasisQ witBasisP
    hQP hQsk hPsk (by decide) hP (by norm_num)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ hdec
  refine hle.trans_lt ?_
  have ht : Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < (1 / 5 : ℝ≥0) := by
    simpa only [NNReal.coe_one] using witPolyTail_lt_fifth
  have hk : Real.toNNReal ((((2 * 2 : ℕ) : ℝ)) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < (2 / 5 : ℝ≥0) := by
    rw [show (((2 * 2 : ℕ) : ℝ)) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) = 2 * ((2 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) by ring, Real.toNNReal_mul (by norm_num)]
    calc Real.toNNReal 2 * _ < Real.toNNReal 2 * (1 / 5 : ℝ≥0) :=
          mul_lt_mul_of_pos_left ht (by norm_num)
      _ = 2 / 5 := by norm_num
  calc _ < (1 / 5 : ℝ≥0) + 1 / 5 + 1 / 5 + 2 / 5 :=
        add_lt_add (add_lt_add (add_lt_add ht ht) ht) hk
    _ = 1 := by norm_num

-- Witness 3b (negative witness for `rnsBFVMulErrorGame`): exact probability `1` under MSB shift on
-- `errLaw₁` over `B = [1009, 1021]`, `B' = [10007, 10009]`, `m_sk = 3`, `t = 5`, with non-constant
-- `m₁ = ![3, 2]`, `m₂ = ![4, 2] ≠ 0`, uniform masks, and random `±1` coin secret/errors.
private example :
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![3, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![4, 2]
    let e_shift : Negacyclic ℤ 2 := (delta witBasisQ.Q 5 : ℤ) • (1 : Negacyclic ℤ 2)
    (rnsBFVMulErrorGame witBasisQ witBasisP 3 5 7 witCoinPolyLaw
      (witCoinPolyLaw.map (· + e_shift)) witCoinPolyLaw witCoinRlkLaw m₁ m₂).succProbability =
      1 := by
  obtain ⟨hQP, hQsk, hPsk, hP, hsum⟩ := witMul_params
  have hdec : 2 * ((5 : ℚ) * (rnsTensorNoiseBound 2 5 2 witBasisQ.Q 7 1 (1 + witBasisQ.Q % 5) 1 +
      (2 * (∑ i, witBasisQ.q i / 2) * 1 : ℕ)) + ((witBasisQ.Q % 5 : ℕ) : ℚ) * (5 - 1 : ℕ)) <
      (1 - 2 * (1 / 8 : ℚ)) * witBasisQ.Q := by
    rw [witBasisQ_Q, hsum]
    norm_num [rnsTensorNoiseBound, tensorNoiseBound, scaledProdNoiseBound]
  have hrk : witCoinRlkLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (1 : ℤ)} ≤ 0 := by
    refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => ?_).le
    rw [witCoinRlkLaw, PMF.mem_support_map_iff] at he
    obtain ⟨ω, -, rfl⟩ := he
    exact not_not.mpr fun i r => by cases h : ω (i, r) <;> simp [h]
  exact succProbability_rnsBFVMulErrorGame_shift_eq_one
    (B_s := 1) (B₁ := 1) (B₂ := 1) (B_ksk := 1) (ε := 1 / 8) witBasisQ witBasisP
    hQP hQsk hPsk (by decide) hP (by norm_num) witCoinPolyLaw witCoinPolyLaw
    witCoinPolyLaw witCoinRlkLaw (Negacyclic.ofCoeffs ![3, 2]) (Negacyclic.ofCoeffs ![4, 2])
    (by decide) hdec witCoinPolyLaw_tail_zero witCoinPolyLaw_tail_zero witCoinPolyLaw_tail_zero hrk

end Cslib.Crypto.RLWE.BFV
