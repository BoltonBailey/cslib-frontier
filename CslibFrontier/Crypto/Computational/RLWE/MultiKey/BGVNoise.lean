/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games, Sub-Gaussian Tails, and Simulation for Multi-Key BGV

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` with probabilistic
decoding-error games, sub-Gaussian tail bounds, exact `= 1` overflow-shift sharpness, and
multi-query smudging simulation for `n`-party CRS-based multi-key BGV over
`Negacyclic (ZMod q) d` (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[Hoeffding1963], [Vershynin2018]):

1. **Multi-key BGV decoding-error games** (`mkBGVModSwitchDecodeErrorGame`,
   `mkBGVAddDecodeErrorGame`, `mkBGVMulDecodeErrorGame`): defines probabilistic 1-round smudged
   decoding-error games (`bgvDecrypt` with `mkPartial t`) for lifted fresh multi-key BGV
   encryption followed by `mkBGVModSwitch t q q'`, homomorphic addition (`MKCiphertext.add`), and
   `η = t` relinearized multiplication (`bgvMul`, reusing `mkRelinKeysLaw t` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`), with uniform masks/CRS vectors
   and independent `PMF.iid` smudging polynomials from `ThresholdFHE.polyUniformPMF d B_sm`.
2. **Union-bound and sub-Gaussian decoding-failure bounds**
   (`succProbability_mkBGVModSwitchDecodeErrorGame_le`,
   `succProbability_mkBGVModSwitchDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkBGVAddDecodeErrorGame_le`,
   `succProbability_mkBGVAddDecodeErrorGame_le_of_subgaussian`,
   `succProbability_mkBGVMulDecodeErrorGame_le`,
   `succProbability_mkBGVMulDecodeErrorGame_le_of_subgaussian`): reuses
   `toOuterMeasure_mkAdd_bind_le` and `toOuterMeasure_mkMul_bind_le` from
   `CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise`, and
   specializes to independent sub-Gaussian coordinate laws via
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`, and
   `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`.
3. **Exact `= 1` overflow-shift sharpness**
   (`succProbability_mkBGVModSwitchDecodeErrorGame_shift_eq_one`,
   `succProbability_mkBGVAddDecodeErrorGame_shift_eq_one`,
   `succProbability_mkBGVMulDecodeErrorGame_shift_eq_one`): shifts the input error law by
   `((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)` (reusing `BGV.phase_encrypt_add_shift` and
   `BGV.sub_natSmul_ne_self_of_not_dvd`), forcing failure probability `1` when `¬ t ∣ q` and
   `0 < d` (modulus switching and addition) or `(q : ZMod t) • m₂ ≠ 0` (multiplication).
4. **Multi-query smudging simulation** (`mkBGVModSwitch_multiCombine_closeTo_of_ne_univ`,
   `mkBGVAdd_multiCombine_closeTo_of_ne_univ`, `mkBGVMul_multiCombine_closeTo_of_ne_univ`,
   `mkBGVMul_multiPartial_closeTo_singleHonest`): combines `mkBGVModSwitch_phase_and_noise_le`,
   `MKCiphertext.phase_add`, and `bgvMul_phase_and_noise_le` with `exists_bgv_quot_real`
   (from `CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGV`)
   and `mkMultiCombine_closeTo_of_ne_univ` / `mkMultiPartial_closeTo_singleHonest` at `η = t`,
   using target phase `castPoly (BFV.plainLift m)`.

## Scope

* All decoding-error games draw ciphertext masks and CRS vectors uniformly from
  `Negacyclic (ZMod q) d` (requiring `[NeZero q]`), independent per-party smudging polynomials from
  `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n`, and arbitrary caller-supplied secret,
  randomness, ciphertext-error, and relinearization-key-error `PMF`s. `NeZero t` and `0 < q` are
  derived internally from `0 < t` and `[NeZero q]`, and `[NeZero q']` is not required. The shift
  sharpness theorems for modulus switching and addition also derive `0 < t` internally from the
  decryption budget (at `t = 0`, `q % 0 = q` yields `2 * q < q`), whereas the multiplication shift
  theorem retains `0 < t` because `t = 0` zeroes the second factor `t / 2 + t * B₂` in the budget.
  The four multi-query simulation theorems drop `0 < t` entirely (at `t = 0`, the quotient budget
  forces `v = 0`, `m = 0`, and `e_v = 0`). On all four modulus-switching theorems, secret-bound
  hypotheses are guarded by `q' ≠ q →` because `mkBGVModSwitch t q q` is the identity.
* Sub-Gaussian corollaries require only `[Finite Ω]` and
  `HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2)` on each coordinate law, with no positivity
  premise on `σ : ℝ≥0` (at `σ = 0`, `-((B + 1) : ℝ) ^ 2 / 0 = 0`, giving the trivial bound
  `2 * Real.exp 0 = 2`).
* The `Q`-query simulation theorems are static, non-adaptive statistical `CloseTo` bounds over
  fixed `Q`-tuples of ciphertexts and fixed party secrets. Computational RLWE/CRS key-hiding,
  adaptive `IND-CPA^D` queries, RNS scaling, and multi-key bootstrapping are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitchDecodeErrorGame`: probabilistic 1-round smudged
  decoding-error game for a lifted fresh multi-key BGV ciphertext followed by `mkBGVModSwitch`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVAddDecodeErrorGame`: probabilistic 1-round smudged
  decoding-error game for `MKCiphertext.add`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVMulDecodeErrorGame`: probabilistic 1-round smudged
  decoding-error game for `bgvMul` using `η = t` relinearization keys.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVModSwitchDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVModSwitchDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVModSwitchDecodeErrorGame_shift_eq_one`:
  two-tail bound, sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for modulus-switched
  multi-key BGV decryption.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVAddDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVAddDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVAddDecodeErrorGame_shift_eq_one`: two-tail
  bound, sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for multi-key BGV addition.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVMulDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVMulDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBGVMulDecodeErrorGame_shift_eq_one`: seven-tail
  bound, sub-Gaussian bound, and exact `= 1` overflow-shift sharpness for multi-key BGV
  multiplication.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitch_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVAdd_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMul_multiCombine_closeTo_of_ne_univ`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMul_multiPartial_closeTo_singleHonest`: `Q`-query proper-
  coalition combined and single-honest-party partial-decryption smudging simulation bounds.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT 2012,
  Lecture Notes in Computer Science, vol. 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology -- CRYPTO
  2018, Lecture Notes in Computer Science, vol. 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Multi-Key BGV Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error game for a lifted fresh multi-key BGV ciphertext
followed by `mkBGVModSwitch t q q'`: draws integer secrets `s ← secretLaw`, a uniform mask `a`,
ciphertext error `e ← errLaw`, and `n` independent smudging polynomials, switches from `q` to `q'`,
and tests whether `bgvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def mkBGVModSwitchDecodeErrorGame {n d t : ℕ} (q q' : ℕ) [NeZero q]
    (B_sm : ℕ) (p₀ : Fin n) (secretLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.bind fun e =>
        (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
          let ct := mkBGVModSwitch t q q'
            (MKCiphertext.ofSingle p₀ (BGV.encrypt t (castPoly (s p₀)) a e m))
          _root_.PMF.pure
            (decide (bgvDecrypt t ct (fun i => mkPartial t ct i (castPoly (s i)) (e_sm i)) ≠ m))

/-- Probabilistic 1-round smudged decoding-error game for multi-key BGV addition: draws party
secrets `s ← secretLaw`, uniform masks `a₁, a₂`, input errors `e₁ ← errLaw₁`, `e₂ ← errLaw₂`, and
`n` independent smudging polynomials, adds the lifted ciphertexts of `m₁` (party `p₁`) and `m₂`
(party `p₂`), and tests whether `bgvDecrypt` fails to recover `m₁ + m₂`. -/
@[expose] noncomputable def mkBGVAddDecodeErrorGame {n d t q : ℕ} [NeZero q] (B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
        errLaw₁.bind fun e₁ =>
          errLaw₂.bind fun e₂ =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              let ct := (MKCiphertext.ofSingle p₁ (BGV.encrypt t (s p₁) a₁ e₁ m₁)).add
                (MKCiphertext.ofSingle p₂ (BGV.encrypt t (s p₂) a₂ e₂ m₂))
              _root_.PMF.pure
                (decide (bgvDecrypt t ct (fun i => mkPartial t ct i (s i) (e_sm i)) ≠ m₁ + m₂))

/-- Probabilistic 1-round smudged decoding-error game for multi-key BGV multiplication: draws
integer secrets `s ← secretLaw`, auxiliary randomness `r ← randLaw`, uniform CRS vectors `(a, a')`,
`η = t` relinearization keys `rks ← mkRelinKeysLaw t b a a' s r ebLaw edLaw efLaw`, fresh uniform
masks `(a₁, a₂)`, ciphertext errors `(e₁, e₂)`, and `n` independent smudging polynomials, runs
`bgvMul`, and tests whether `bgvDecrypt` fails to recover `m₁ * m₂`. -/
@[expose] noncomputable def mkBGVMulDecodeErrorGame {n d t ℓ : ℕ} (q : ℕ) [NeZero q] (b B_sm : ℕ)
    (p₁ p₂ : Fin n) (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  secretLaw.bind fun s =>
    randLaw.bind fun r =>
      (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a =>
        (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a' =>
          (mkRelinKeysLaw t b a a' s r ebLaw edLaw efLaw).bind fun rks =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
              (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
                errLaw₁.bind fun e₁ =>
                  errLaw₂.bind fun e₂ =>
                    (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
                      let ct₁ := MKCiphertext.ofSingle p₁
                        (BGV.encrypt t (castPoly (s p₁)) a₁ e₁ m₁)
                      let ct₂ := MKCiphertext.ofSingle p₂
                        (BGV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂)
                      let ct := bgvMul b a' rks ct₁ ct₂
                      _root_.PMF.pure (decide (bgvDecrypt t ct
                        (fun i => mkPartial t ct i (castPoly (s i)) (e_sm i)) ≠ m₁ * m₂))

/-! ### 2. Shared Private Helpers -/

private theorem abs_one_coeffs_le {d : ℕ} (i : Fin d) :
    |((1 : Negacyclic ℤ d).coeffs i)| ≤ 1 := by
  rw [Negacyclic.coeffs_one]
  split_ifs <;> decide

private theorem mkBGVModSwitch_self {n d : ℕ} (t q : ℕ) (ct : MKCiphertext n d q) :
    mkBGVModSwitch t q q ct = ct := by
  have hrc : ∀ p : Negacyclic ℤ d, BGV.roundCongruentPoly t q q p = p := fun p => by
    ext i
    simp only [BGV.coeffs_roundCongruentPoly, BGV.roundCongruent, sub_self, mul_zero, zero_mul,
      zero_add]
    split_ifs with h
    · rfl
    · have hD : (0 : ℤ) < (q : ℤ) * (t : ℤ) :=
        mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (not_or.mp h).2))
          (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (not_or.mp h).1))
      rw [Int.ediv_eq_zero_of_lt hD.le (by linarith), mul_zero, add_zero]
  cases ct with
  | mk masks body => simp [mkBGVModSwitch, hrc]

private theorem mkBGVDecrypt_modSwitch_of_guard {n d t q q' B_s B_v B_sm : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t]) (s : Fin n → Negacyclic ℤ d)
    (hs : q' ≠ q → ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ))
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n → Negacyclic ℤ d) (hph : ct.phase (fun i => castPoly (s i)) = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ l, |v.coeffs l| ≤ (B_v : ℤ))
    (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hbudget : 2 * ((((q' : ℝ) / (q : ℝ)) * (B_v : ℝ) +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) +
      (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q' : ℝ)) :
    bgvDecrypt t (mkBGVModSwitch t q q' ct)
      (fun i => mkPartial t (mkBGVModSwitch t q q' ct) i (castPoly (s i)) (e_sm i)) = m := by
  by_cases hqq' : q' = q
  · subst q'
    rw [mkBGVModSwitch_self]
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [div_self hqpos.ne', one_mul] at hbudget
    have hnn : (0 : ℝ) ≤ ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ)) := by positivity
    have hlt : (2 : ℝ) * ((B_v : ℝ) + (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q : ℝ) := by linarith
    exact bgvDecrypt_correct (fun i => castPoly (s i)) ct v m e_sm hph hm hv hsm
      (by exact_mod_cast hlt)
  · exact mkBGVDecrypt_modSwitch ht hq hmod s (hs hqq') ct v m e_sm hph hm
      (fun l => by
        simpa only [Int.cast_abs, Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (hv l))
      hsm hbudget

private theorem toOuterMeasure_mkBGVModSwitch_bind_le {n d q q' B_s B_e B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (ev : Set Bool) (δ_s δ_e : ℝ≥0)
    (hδs : q' ≠ q → secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e)
    (f : (Fin n → Negacyclic ℤ d) → Negacyclic (ZMod q) d → Negacyclic ℤ d →
      (Fin n → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a e e_sm, (q' ≠ q → ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) →
      (∀ l, |e.coeffs l| ≤ (B_e : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            _root_.PMF.pure (f s a e e_sm)).toOuterMeasure ev ≤
      (((if q' = q then 0 else δ_s) + δ_e : ℝ≥0) : ℝ≥0∞) := by
  have hinner : ∀ s, (q' ≠ q → ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) →
      ((Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errLaw.bind fun e =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
            _root_.PMF.pure (f s a e e_sm)).toOuterMeasure ev ≤ (δ_e : ℝ≥0∞) := fun s hs => by
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw _ _ ev 0 fun e _ he => ?_).trans
      (by simpa only [add_zero] using hδe)
    exact le_of_eq (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => by
      obtain ⟨e_sm, hsm, hbe⟩ := (_root_.PMF.mem_support_bind_iff _ _ _).mp hb
      simp only [_root_.PMF.support_pure, Set.mem_singleton_iff] at hbe
      rw [hbe]
      exact hgood s a e e_sm hs (not_not.mp he) (mem_support_iid_polyUniform hsm))
  by_cases hqq' : q' = q
  · simp only [ite_eq_left hqq', zero_add]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s => hinner s fun h => (h hqq').elim
  · rw [ite_eq_right hqq', ENNReal.coe_add]
    exact (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev (δ_e : ℝ≥0∞)
      fun s _ hs => hinner s fun _ => not_not.mp hs).trans (add_le_add (hδs hqq') le_rfl)

/-! ### 3. Modulus-Switched Decryption Error Bounds and Sharpness -/

/-- Two-tail decoding-failure upper bound for `mkBGVModSwitchDecodeErrorGame`: under `0 < t`,
`q' ≡ q [MOD t]`, and the switched decryption budget, failure probability is at most
`(if q' = q then 0 else δ_s) + δ_e` (when `q' = q`, `mkBGVModSwitch t q q` is the identity and the
secret tail hypothesis is not needed). -/
theorem succProbability_mkBGVModSwitchDecodeErrorGame_le {n d t q q' B_s B_e B_sm : ℕ} [NeZero q]
    (ht : 0 < t) (hmod : q' ≡ q [MOD t]) (p₀ : Fin n)
    (secretLaw : PMF (Fin n → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((((q' : ℝ) / (q : ℝ)) * ((t / 2 + t * B_e : ℕ) : ℝ) +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) +
      (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q' : ℝ))
    {δ_s δ_e : ℝ≥0}
    (hδs : q' ≠ q → secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkBGVModSwitchDecodeErrorGame q q' B_sm p₀ secretLaw errLaw m).succProbability ≤
      (if q' = q then 0 else δ_s) + δ_e := by
  have : NeZero t := ⟨ht.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBGVModSwitchDecodeErrorGame
  refine toOuterMeasure_mkBGVModSwitch_bind_le (q' := q') (B_s := B_s) (B_e := B_e) (B_sm := B_sm)
    secretLaw errLaw {true} δ_s δ_e hδs hδe _ fun s a e e_sm hs he hsm => ?_
  have hdec := mkBGVDecrypt_modSwitch_of_guard ht (NeZero.pos q) hmod s hs
    (MKCiphertext.ofSingle p₀ (BGV.encrypt t (castPoly (s p₀)) a e m))
    (centerLiftPoly m + (t : ℤ) • e) m e_sm
    (by simp [MKCiphertext.phase_ofSingle])
    (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m he) hsm hbudget
  simp [hdec]

/-- Sub-Gaussian decoding-failure upper bound for `mkBGVModSwitchDecodeErrorGame` under independent
sub-Gaussian coordinate laws for secrets (`σ_s`, required only when `q' ≠ q`) and input errors
(`σ_e`). -/
theorem succProbability_mkBGVModSwitchDecodeErrorGame_le_of_subgaussian
    {n d t q q' B_s B_e B_sm : ℕ} [NeZero q] {Ω_s Ω_e : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : 0 < t) (hmod : q' ≡ q [MOD t]) (p₀ : Fin n)
    (val_s : Ω_s → ℤ) (μ_s : Fin n × Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (hsub_s : q' ≠ q → ∀ il,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s il).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : ∀ l, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((((q' : ℝ) / (q : ℝ)) * ((t / 2 + t * B_e : ℕ) : ℝ) +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) +
      (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q' : ℝ)) :
    Game.succProbability (mkBGVModSwitchDecodeErrorGame q q' B_sm p₀
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun l => val_s (ω (i, l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l)) m) ≤
      (if q' = q then 0 else Real.toNNReal ((n * d : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) :=
  succProbability_mkBGVModSwitchDecodeErrorGame_le ht hmod p₀ _ _ m hbudget
    (fun hne => by simpa only [Fintype.card_fin, Nat.cast_mul] using
      RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_s val_s σ_s B_s (hsub_s hne))
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)

/-- Exact `= 1` overflow-shift sharpness for `mkBGVModSwitchDecodeErrorGame`: shifting `errLaw` by
`((q / t : ℕ) : ℤ) • 1` when `¬ t ∣ q` and `0 < d` forces every supported sample to decrypt to
`m - (q : ZMod t) • 1 ≠ m` (the secret bound `hδs` is required only when `q' ≠ q`). -/
theorem succProbability_mkBGVModSwitchDecodeErrorGame_shift_eq_one
    {n d t q q' B_s B_e B_sm : ℕ} [NeZero q]
    (hd : 0 < d) (hmod : q' ≡ q [MOD t]) (hdvd : ¬ t ∣ q) (p₀ : Fin n)
    (secretLaw : PMF (Fin n → Negacyclic ℤ d)) (errLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((((q' : ℝ) / (q : ℝ)) * ((t / 2 + t * B_e + q % t : ℕ) : ℝ) +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) +
      (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q' : ℝ))
    (hδs : q' ≠ q → secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (mkBGVModSwitchDecodeErrorGame q q' B_sm p₀ secretLaw
      (errLaw.map (· + e_shift)) m).succProbability = 1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
    subst ht0
    have hq' : q' = q := Nat.modEq_zero_iff.mp hmod
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    subst hq'
    simp only [Nat.zero_div, zero_mul, Nat.zero_add, Nat.mod_zero, div_self hqpos.ne', one_mul,
      Nat.cast_zero, zero_div] at hbudget
    linarith
  have : NeZero t := ⟨ht.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBGVModSwitchDecodeErrorGame
  simp only [_root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkBGVModSwitch_bind_le (q' := q') (B_s := B_s) (B_e := B_e) (B_sm := B_sm)
    secretLaw errLaw {false} 0 0 hδs hδe _ fun s a e e_sm hs he hsm => ?_).trans (by simp)
  obtain ⟨hph, hmv, hvb⟩ :=
    BGV.phase_encrypt_add_shift (castPoly (s p₀)) a e 1 he abs_one_coeffs_le m
  have hdec := mkBGVDecrypt_modSwitch_of_guard ht (NeZero.pos q) hmod s hs
    (MKCiphertext.ofSingle p₀ (BGV.encrypt t (castPoly (s p₀)) a (e + e_shift) m)) _ _ e_sm
    (by rwa [MKCiphertext.phase_ofSingle]) hmv hvb hsm hbudget
  have hne := BGV.sub_natSmul_ne_self_of_not_dvd (q := q) m (castPoly (1 : Negacyclic ℤ d))
    ⟨0, hd⟩ (by simp [map_one, Negacyclic.coeffs_one]) hdvd
  simpa only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec] using hne

/-! ### 4. Addition Error Bounds and Sharpness -/

/-- Two-tail decoding-failure upper bound for `mkBGVAddDecodeErrorGame`: under `0 < t` and
`2 * ((t / 2 + t * B₁) + (t / 2 + t * B₂) + t * n * B_sm) < q`, failure probability is at most
`δ₁ + δ₂` for arbitrary party secrets `s`. -/
theorem succProbability_mkBGVAddDecodeErrorGame_le {n d t q B₁ B₂ B_sm : ℕ} [NeZero q]
    (ht : 0 < t) (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t / 2 + t * B₁) + (t / 2 + t * B₂) + t * n * B_sm) < q)
    {δ₁ δ₂ : ℝ≥0}
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂) :
    (mkBGVAddDecodeErrorGame B_sm p₁ p₂ secretLaw errLaw₁ errLaw₂ m₁ m₂).succProbability ≤
      δ₁ + δ₂ := by
  have : NeZero t := ⟨ht.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBGVAddDecodeErrorGame
  refine toOuterMeasure_mkAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {true} δ₁ δ₂ hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_
  have hdec := bgvDecrypt_correct s
    ((MKCiphertext.ofSingle p₁ (BGV.encrypt t (s p₁) a₁ e₁ m₁)).add
      (MKCiphertext.ofSingle p₂ (BGV.encrypt t (s p₂) a₂ e₂ m₂)))
    ((centerLiftPoly m₁ + (t : ℤ) • e₁) + (centerLiftPoly m₂ + (t : ℤ) • e₂)) (m₁ + m₂) e_sm
    (by simp [MKCiphertext.phase_add, MKCiphertext.phase_ofSingle, map_add])
    (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun l => by
      have h1 := BGV.abs_encrypt_phase_le m₁ he₁ l
      have h2 := BGV.abs_encrypt_phase_le m₂ he₂ l
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add h1 h2))
    hsm hbudget
  simp [hdec]

/-- Sub-Gaussian decoding-failure upper bound for `mkBGVAddDecodeErrorGame` under independent
sub-Gaussian coordinate laws with variance proxies `σ₁ ^ 2` and `σ₂ ^ 2`. -/
theorem succProbability_mkBGVAddDecodeErrorGame_le_of_subgaussian {n d t q B₁ B₂ B_sm : ℕ}
    [NeZero q] {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (ht : 0 < t) (p₁ p₂ : Fin n) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t / 2 + t * B₁) + (t / 2 + t * B₂) + t * n * B_sm) < q) :
    Game.succProbability (mkBGVAddDecodeErrorGame B_sm p₁ p₂ secretLaw
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l)) m₁ m₂) ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) :=
  succProbability_mkBGVAddDecodeErrorGame_le ht p₁ p₂ secretLaw _ _ m₁ m₂ hbudget
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)

/-- Exact `= 1` overflow-shift sharpness for `mkBGVAddDecodeErrorGame`: shifting `errLaw₁` by
`((q / t : ℕ) : ℤ) • 1` when `¬ t ∣ q` and `0 < d` forces every supported sample to decrypt to
`(m₁ + m₂) - (q : ZMod t) • 1 ≠ m₁ + m₂`. -/
theorem succProbability_mkBGVAddDecodeErrorGame_shift_eq_one {n d t q B₁ B₂ B_sm : ℕ} [NeZero q]
    (hd : 0 < d) (hdvd : ¬ t ∣ q) (p₁ p₂ : Fin n)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t / 2 + t * B₁ + q % t) + (t / 2 + t * B₂) + t * n * B_sm) < q)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    Game.succProbability (mkBGVAddDecodeErrorGame B_sm p₁ p₂ secretLaw (errLaw₁.map (· + e_shift))
      errLaw₂ m₁ m₂) = 1 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
    subst ht0
    simp only [Nat.zero_div, zero_mul, Nat.zero_add, Nat.mod_zero] at hbudget
    omega
  have : NeZero t := ⟨ht.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBGVAddDecodeErrorGame
  simp only [_root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkAdd_bind_le (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw errLaw₁
    errLaw₂ {false} 0 0 hδ₁ hδ₂ _ fun s a₁ a₂ e₁ e₂ e_sm he₁ he₂ hsm => ?_).trans (by simp)
  obtain ⟨hph₁, hm₁, hv₁⟩ := BGV.phase_encrypt_add_shift (s p₁) a₁ e₁ 1 he₁ abs_one_coeffs_le m₁
  have hdec := bgvDecrypt_correct s
    ((MKCiphertext.ofSingle p₁ (BGV.encrypt t (s p₁) a₁ (e₁ + e_shift) m₁)).add
      (MKCiphertext.ofSingle p₂ (BGV.encrypt t (s p₂) a₂ e₂ m₂)))
    ((centerLiftPoly m₁ + (t : ℤ) • e₁ - ((q % t : ℕ) : ℤ) • 1) +
      (centerLiftPoly m₂ + (t : ℤ) • e₂))
    ((m₁ + m₂) - (q : ZMod t) • 1) e_sm
    (by
      rw [MKCiphertext.phase_add, MKCiphertext.phase_ofSingle, MKCiphertext.phase_ofSingle, hph₁,
        BGV.phase_encrypt]
      simp only [map_add])
    (by
      rw [map_add, hm₁, map_one, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
      abel)
    (fun l => by
      have h2 := BGV.abs_encrypt_phase_le m₂ he₂ l
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (hv₁ l) h2))
    hsm hbudget
  have hne := BGV.sub_natSmul_ne_self_of_not_dvd (q := q) (m₁ + m₂) 1 ⟨0, hd⟩
    (by simp [Negacyclic.coeffs_one]) hdvd
  simpa only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec] using hne

/-! ### 5. Multiplication Error Bounds and Sharpness -/

/-- Seven-tail decoding-failure upper bound for `mkBGVMulDecodeErrorGame`: under `0 < t`,
`q ≤ 2 ^ (ℓ * b)`, and the multiplicative decryption budget, failure probability is at most
`δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f`. -/
theorem succProbability_mkBGVMulDecodeErrorGame_le
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    (ht : 0 < t) (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (d * (t / 2 + t * B₁) * (t / 2 + t * B₂) +
      t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + t * n * B_sm) < q)
    {δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f : ℝ≥0}
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ δ_b)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f) :
    Game.succProbability (mkBGVMulDecodeErrorGame q b B_sm p₁ p₂ secretLaw randLaw errLaw₁ errLaw₂
      ebLaw edLaw efLaw m₁ m₂) ≤ δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f := by
  have : NeZero t := ⟨ht.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold mkBGVMulDecodeErrorGame mkRelinKeysLaw
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine toOuterMeasure_mkMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {true} δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_
  obtain ⟨v, hv_ph, hv_mod, hv_bd⟩ := bgvMul_phase_and_noise_le hq a a' s r _ eb ed ef
    (fun i => isMKRelinKey_of_kskEncrypt t b a a' (castPoly (s i)) (castPoly (r i)) (eb i) (ed i)
      (ef i)) hs hr heb hed hef
    (MKCiphertext.ofSingle p₁ (BGV.encrypt t (castPoly (s p₁)) a₁ e₁ m₁))
    (MKCiphertext.ofSingle p₂ (BGV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂))
    (centerLiftPoly m₁ + (t : ℤ) • e₁) (centerLiftPoly m₂ + (t : ℤ) • e₂) m₁ m₂
    (by simp [MKCiphertext.phase_ofSingle]) (by simp [MKCiphertext.phase_ofSingle])
    (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m₁ he₁) (BGV.abs_encrypt_phase_le m₂ he₂)
  have hdec := bgvDecrypt_correct (fun i => castPoly (s i)) _ v (m₁ * m₂) e_sm hv_ph hv_mod hv_bd
    hsm hbudget
  simpa only [Set.mem_singleton_iff, decide_eq_true_eq, not_not] using hdec

/-- Sub-Gaussian decoding-failure upper bound for `mkBGVMulDecodeErrorGame` under independent
sub-Gaussian coordinate laws for secrets (`σ_s`), randomness (`σ_r`), input errors (`σ₁, σ₂`), and
relinearization-key errors (`σ_b, σ_d, σ_f`). -/
theorem succProbability_mkBGVMulDecodeErrorGame_le_of_subgaussian
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    {Ω_s Ω_r Ω₁ Ω₂ Ω_b Ω_d Ω_f : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_d] [MeasurableSpace Ω_d] [MeasurableSingletonClass Ω_d]
    [Finite Ω_f] [MeasurableSpace Ω_f] [MeasurableSingletonClass Ω_f]
    (ht : 0 < t) (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (val_s : Ω_s → ℤ) (μ_s : Fin n × Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (hsub_s : ∀ il, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s il).toMeasure)
    (val_r : Ω_r → ℤ) (μ_r : Fin n × Fin d → PMF Ω_r) (σ_r : ℝ≥0)
    (hsub_r : ∀ il, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r il).toMeasure)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (hsub₁ : ∀ l, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ l).toMeasure)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (hsub₂ : ∀ l, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ l).toMeasure)
    (val_b : Ω_b → ℤ) (μ_b : (Fin n × Fin ℓ) × Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (hsub_b : ∀ ikl, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b ikl).toMeasure)
    (val_d : Ω_d → ℤ) (μ_d : (Fin n × Fin ℓ) × Fin d → PMF Ω_d) (σ_d : ℝ≥0)
    (hsub_d : ∀ ikl, HasSubgaussianMGF (fun x => (val_d x : ℝ)) (σ_d ^ 2) (μ_d ikl).toMeasure)
    (val_f : Ω_f → ℤ) (μ_f : (Fin n × Fin ℓ) × Fin d → PMF Ω_f) (σ_f : ℝ≥0)
    (hsub_f : ∀ ikl, HasSubgaussianMGF (fun x => (val_f x : ℝ)) (σ_f ^ 2) (μ_f ikl).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * (d * (t / 2 + t * B₁) * (t / 2 + t * B₂) +
      t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + t * n * B_sm) < q) :
    Game.succProbability (mkBGVMulDecodeErrorGame q b B_sm p₁ p₂
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun l => val_s (ω (i, l)))
      ((Probability.PMF.pi μ_r).map fun ω i => Negacyclic.ofCoeffs fun l => val_r (ω (i, l)))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun l => val₁ (ω l))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun l => val₂ (ω l))
      ((Probability.PMF.pi μ_b).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_b (ω ((i, k), l)))
      ((Probability.PMF.pi μ_d).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_d (ω ((i, k), l)))
      ((Probability.PMF.pi μ_f).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_f (ω ((i, k), l)))
      m₁ m₂) ≤
      Real.toNNReal ((n * d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))
      + Real.toNNReal ((n * d : ℝ) *
        (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2))))
      + Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2))))
      + Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_d + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_d : ℝ) ^ 2))))
      + Real.toNNReal ((n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_f + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_f : ℝ) ^ 2)))) :=
  succProbability_mkBGVMulDecodeErrorGame_le ht hq p₁ p₂ _ _ _ _ _ _ _ m₁ m₂ hbudget
    ((RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_s val_s σ_s B_s hsub_s).trans_eq
      (by simp only [Fintype.card_fin, Nat.cast_mul]))
    ((RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_r val_r σ_r B_r hsub_r).trans_eq
      (by simp only [Fintype.card_fin, Nat.cast_mul]))
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)
    ((RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ)
      μ_b val_b σ_b B_b hsub_b).trans_eq (by simp only [Fintype.card_fin, Nat.cast_mul]))
    ((RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ)
      μ_d val_d σ_d B_d hsub_d).trans_eq (by simp only [Fintype.card_fin, Nat.cast_mul]))
    ((RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ)
      μ_f val_f σ_f B_f hsub_f).trans_eq (by simp only [Fintype.card_fin, Nat.cast_mul]))

/-- Exact `= 1` overflow-shift sharpness for `mkBGVMulDecodeErrorGame`: shifting `errLaw₁` by
`((q / t : ℕ) : ℤ) • 1` when `(q : ZMod t) • m₂ ≠ 0` forces every supported sample to decrypt to
`(m₁ - (q : ZMod t) • 1) * m₂ ≠ m₁ * m₂`. -/
theorem succProbability_mkBGVMulDecodeErrorGame_shift_eq_one
    {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ} [NeZero q]
    (ht : 0 < t) (hq : q ≤ 2 ^ (ℓ * b)) (p₁ p₂ : Fin n)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) (hshift : (q : ZMod t) • m₂ ≠ 0)
    (hbudget : 2 * (d * (t / 2 + t * B₁ + q % t) * (t / 2 + t * B₂) +
      t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + t * n * B_sm) < q)
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ 0)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ 0)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ 0)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ 0)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ 0)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ 0)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    Game.succProbability (mkBGVMulDecodeErrorGame q b B_sm p₁ p₂ secretLaw randLaw
      (errLaw₁.map (· + e_shift)) errLaw₂ ebLaw edLaw efLaw m₁ m₂) = 1 := by
  have : NeZero t := ⟨ht.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBGVMulDecodeErrorGame mkRelinKeysLaw
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkMul_bind_le (B_s := B_s) (B_r := B_r) (B_b := B_b) (B_d := B_d)
    (B_f := B_f) (B₁ := B₁) (B₂ := B₂) (B_sm := B_sm) secretLaw randLaw errLaw₁ errLaw₂ ebLaw
    edLaw efLaw {false} 0 0 0 0 0 0 0 hδs hδr hδ₁ hδ₂ hδb hδd hδf _
    fun s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm hs hr heb hed hef he₁ he₂ hsm => ?_).trans (by simp)
  obtain ⟨hph₁, hm₁, hv₁⟩ :=
    BGV.phase_encrypt_add_shift (castPoly (s p₁)) a₁ e₁ 1 he₁ abs_one_coeffs_le m₁
  obtain ⟨v, hv_ph, hv_mod, hv_bd⟩ := bgvMul_phase_and_noise_le hq a a' s r _ eb ed ef
    (fun i => isMKRelinKey_of_kskEncrypt t b a a' (castPoly (s i)) (castPoly (r i)) (eb i) (ed i)
      (ef i)) hs hr heb hed hef
    (MKCiphertext.ofSingle p₁ (BGV.encrypt t (castPoly (s p₁)) a₁ (e₁ + e_shift) m₁))
    (MKCiphertext.ofSingle p₂ (BGV.encrypt t (castPoly (s p₂)) a₂ e₂ m₂))
    _ (centerLiftPoly m₂ + (t : ℤ) • e₂) _ m₂
    (by rwa [MKCiphertext.phase_ofSingle]) (by simp [MKCiphertext.phase_ofSingle])
    hm₁ (by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    hv₁ (BGV.abs_encrypt_phase_le m₂ he₂)
  have hdec := bgvDecrypt_correct (fun i => castPoly (s i)) _ v _ e_sm hv_ph hv_mod hv_bd hsm
    hbudget
  have hne : (m₁ - (q : ZMod t) • castPoly (1 : Negacyclic ℤ d)) * m₂ ≠ m₁ * m₂ := fun h => by
    rw [map_one, sub_mul, smul_mul_assoc, one_mul] at h
    exact hshift (sub_eq_self.mp h)
  simpa only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec] using hne

/-! ### 6. Multi-Query Smudging Simulation for Multi-Key BGV Outputs -/

/-- Multi-query proper-coalition combined simulation after `mkBGVModSwitch`: for `C ≠ Finset.univ`,
`0 < q`, `q' ≡ q [MOD t]`, and `Q` multi-key BGV ciphertexts, `mkMultiCombineReal` at `η = t` is
`CloseTo` `mkMultiCombineSim` (with target phase `castPoly (BFV.plainLift (m k))`) within
`∑ k, (d * B_e k) / (2 * B_sm + 1)` (the secret bound `hs` is required only when `q' ≠ q`). -/
theorem mkBGVModSwitch_multiCombine_closeTo_of_ne_univ {n d t q q' Q B_s B_sm : ℕ}
    (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s : Fin n → Negacyclic ℤ d) (hs : q' ≠ q → ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ))
    (cts : Fin Q → MKCiphertext n d q) (m : Fin Q → Negacyclic (ZMod t) d)
    (v : Fin Q → Negacyclic ℤ d) (B_v : Fin Q → ℝ) (B_e : Fin Q → ℕ)
    (hph : ∀ k, (cts k).phase (fun i => castPoly (s i)) = castPoly (v k))
    (hm : ∀ k, castPoly (q := t) (v k) = m k)
    (hv : ∀ k l, |((v k).coeffs l : ℝ)| ≤ B_v k)
    (hBe : ∀ k, ((q' : ℝ) / (q : ℝ)) * B_v k +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ)) + ((t - 1 : ℕ) : ℝ) ≤
      (t : ℝ) * (B_e k : ℝ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal t B_sm (fun k => mkBGVModSwitch t q q' (cts k))
        (fun i => castPoly (s i)) C)
      (mkMultiCombineSim t B_sm (fun k => castPoly (q := q') (BFV.plainLift (m k))) C)
      ((∑ k : Fin Q, (((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  have hstep : ∀ k, ∃ e_v : Negacyclic ℤ d,
      (mkBGVModSwitch t q q' (cts k)).phase (fun i => castPoly (s i)) =
        castPoly (BFV.plainLift (m k)) + castPoly ((t : ℤ) • e_v) ∧
      ∀ l, |e_v.coeffs l| ≤ (B_e k : ℤ) := fun k => by
    by_cases hqq' : q' = q
    · subst q'
      rw [mkBGVModSwitch_self]
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hBek := hBe k
      rw [div_self hqpos.ne', one_mul] at hBek
      have hnn : (0 : ℝ) ≤ ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ)) := by positivity
      obtain ⟨e_v, heq, heb⟩ := exists_bgv_quot_real (v k) (m k) (hm k) (hv k) (by linarith)
      exact ⟨e_v, by rw [hph k, heq, map_add], heb⟩
    · have ht : 0 < t := Nat.pos_of_ne_zero fun ht0 => by
        subst ht0
        exact hqq' (Nat.modEq_zero_iff.mp hmod)
      obtain ⟨v', hp', hc', hb'⟩ := mkBGVModSwitch_phase_and_noise_le ht hq hmod s (hs hqq')
        (cts k) (v k) (hph k)
      obtain ⟨e_v, heq, heb⟩ := exists_bgv_quot_real v' (m k) (hc'.trans (hm k))
        (fun l => (hb' l).trans (by
          have hmul := mul_le_mul_of_nonneg_left (hv k l) (by positivity : (0 : ℝ) ≤ q' / q)
          linarith))
        (hBe k)
      exact ⟨e_v, by rw [hp', heq, map_add], heb⟩
  choose e_v he_ph he_bd using hstep
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) t _ _ _ e_v B_e he_ph he_bd C hC

/-- Multi-query proper-coalition combined simulation for `MKCiphertext.add` in BGV. -/
theorem mkBGVAdd_multiCombine_closeTo_of_ne_univ {n d t q Q B_sm : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (cts₁ cts₂ : Fin Q → MKCiphertext n d q)
    (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d) (v₁ v₂ : Fin Q → Negacyclic ℤ d)
    (B₁ B₂ B_e : Fin Q → ℕ)
    (hph₁ : ∀ k, (cts₁ k).phase s = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase s = castPoly (v₂ k))
    (hm₁ : ∀ k, castPoly (q := t) (v₁ k) = m₁ k)
    (hm₂ : ∀ k, castPoly (q := t) (v₂ k) = m₂ k)
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (hBe : ∀ k, B₁ k + B₂ k + (t - 1) ≤ t * B_e k)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal t B_sm (fun k => (cts₁ k).add (cts₂ k)) s C)
      (mkMultiCombineSim t B_sm (fun k => castPoly (BFV.plainLift (m₁ k + m₂ k))) C)
      ((∑ k : Fin Q, (((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  have hstep : ∀ k, ∃ e_v : Negacyclic ℤ d,
      ((cts₁ k).add (cts₂ k)).phase s =
        castPoly (BFV.plainLift (m₁ k + m₂ k)) + castPoly ((t : ℤ) • e_v) ∧
      ∀ l, |e_v.coeffs l| ≤ (B_e k : ℤ) := fun k => by
    obtain ⟨e_v, heq, heb⟩ := exists_bgv_quot_real (B_e := B_e k) (B_v := ((B₁ k + B₂ k : ℕ) : ℝ))
      (v₁ k + v₂ k) (m₁ k + m₂ k)
      (by rw [map_add, hm₁ k, hm₂ k])
      (fun l => by
        have h : |(v₁ k + v₂ k).coeffs l| ≤ ((B₁ k + B₂ k : ℕ) : ℤ) := by
          simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
            (abs_add_le _ _).trans (add_le_add (hv₁ k l) (hv₂ k l))
        exact_mod_cast h)
      (by exact_mod_cast hBe k)
    exact ⟨e_v, by rw [MKCiphertext.phase_add, hph₁ k, hph₂ k, ← map_add, heq, map_add], heb⟩
  choose e_v he_ph he_bd using hstep
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) t _ _ _ e_v B_e he_ph he_bd C hC

private theorem exists_bgvMul_quot {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_e : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey t b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (ct₁ ct₂ : MKCiphertext n d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ l, |v₁.coeffs l| ≤ (B₁ : ℤ)) (hv₂ : ∀ l, |v₂.coeffs l| ≤ (B₂ : ℤ))
    (hBe : d * B₁ * B₂ + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + (t - 1) ≤ t * B_e) :
    ∃ e_v : Negacyclic ℤ d,
      (bgvMul b a' rks ct₁ ct₂).phase (fun i => castPoly (s i)) =
        castPoly (BFV.plainLift (m₁ * m₂)) + castPoly ((t : ℤ) • e_v) ∧
      ∀ l, |e_v.coeffs l| ≤ (B_e : ℤ) := by
  obtain ⟨v, hp, hm, hb⟩ := bgvMul_phase_and_noise_le hq a a' s r rks eb ed ef hrk hs hr heb hed
    hef ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  obtain ⟨e_v, heq, heb'⟩ := exists_bgv_quot_real (B_e := B_e)
    (B_v := ((d * B₁ * B₂ + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f : ℕ) : ℝ))
    v (m₁ * m₂) hm
    (fun l => by exact_mod_cast hb l) (by exact_mod_cast hBe)
  exact ⟨e_v, by rw [hp, heq, map_add], heb'⟩

/-- Multi-query proper-coalition combined simulation for `bgvMul`. -/
theorem mkBGVMul_multiCombine_closeTo_of_ne_univ
    {n d t q ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey t b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (cts₁ cts₂ : Fin Q → MKCiphertext n d q) (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d)
    (v₁ v₂ : Fin Q → Negacyclic ℤ d) (B₁ B₂ B_e : Fin Q → ℕ)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) = castPoly (v₂ k))
    (hm₁ : ∀ k, castPoly (q := t) (v₁ k) = m₁ k)
    (hm₂ : ∀ k, castPoly (q := t) (v₂ k) = m₂ k)
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (hBe : ∀ k, d * B₁ k * B₂ k + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + (t - 1) ≤
      t * B_e k)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal t B_sm (fun k => bgvMul b a' rks (cts₁ k) (cts₂ k))
        (fun i => castPoly (s i)) C)
      (mkMultiCombineSim t B_sm (fun k => castPoly (BFV.plainLift (m₁ k * m₂ k))) C)
      ((∑ k : Fin Q, (((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose e_v he_ph he_bd using fun k =>
    exists_bgvMul_quot hq a a' s r rks eb ed ef hrk hs hr heb hed hef
      (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k) (hph₁ k) (hph₂ k) (hm₁ k) (hm₂ k)
      (hv₁ k) (hv₂ k) (hBe k)
  exact mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) t _ _ _ e_v B_e he_ph he_bd C hC

/-- Multi-query single-honest-party partial-decryption simulation for `bgvMul`. -/
theorem mkBGVMul_multiPartial_closeTo_singleHonest
    {n d t q ℓ Q b B_s B_r B_b B_d B_f B_sm : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey t b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) (hr : ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ))
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ))
    (hed : ∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ))
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ))
    (cts₁ cts₂ : Fin Q → MKCiphertext n d q) (m₁ m₂ : Fin Q → Negacyclic (ZMod t) d)
    (v₁ v₂ : Fin Q → Negacyclic ℤ d) (B₁ B₂ B_e : Fin Q → ℕ) (h : Fin n)
    (hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) = castPoly (v₁ k))
    (hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) = castPoly (v₂ k))
    (hm₁ : ∀ k, castPoly (q := t) (v₁ k) = m₁ k)
    (hm₂ : ∀ k, castPoly (q := t) (v₂ k) = m₂ k)
    (hv₁ : ∀ k l, |(v₁ k).coeffs l| ≤ (B₁ k : ℤ))
    (hv₂ : ∀ k l, |(v₂ k).coeffs l| ≤ (B₂ k : ℤ))
    (hBe : ∀ k, d * B₁ k * B₂ k + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f + (t - 1) ≤
      t * B_e k) :
    CloseTo
      (mkMultiPartialReal t B_sm (fun k => bgvMul b a' rks (cts₁ k) (cts₂ k)) h
        (fun i => castPoly (s i)))
      (mkMultiPartialSim t B_sm (fun k => bgvMul b a' rks (cts₁ k) (cts₂ k))
        (fun k => castPoly (BFV.plainLift (m₁ k * m₂ k))) h fun i _ => castPoly (s i))
      ((∑ k : Fin Q, (((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  choose e_v he_ph he_bd using fun k =>
    exists_bgvMul_quot hq a a' s r rks eb ed ef hrk hs hr heb hed hef
      (cts₁ k) (cts₂ k) (m₁ k) (m₂ k) (v₁ k) (v₂ k) (hph₁ k) (hph₂ k) (hm₁ k) (hm₂ k)
      (hv₁ k) (hv₂ k) (hBe k)
  exact mkMultiPartial_closeTo_singleHonest (B_sm := B_sm) t _ _ _ e_v B_e h he_ph he_bd

/-! ### 7. Concrete Non-Degenerate Witnesses -/

private def bgvCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem bgvExpBound :
    2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 / 1000000 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hp : (2 : ℝ) ^ 24 < Real.exp (49 / 2) := by
    calc (2 : ℝ) ^ 24 < Real.exp 1 ^ 24 := pow_lt_pow_left₀ he (by norm_num) (by decide)
      _ = Real.exp 24 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      _ ≤ Real.exp (49 / 2) := Real.exp_le_exp.2 (by norm_num)
  have heq : -((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(49 / 2 : ℝ) := by norm_num
  rw [heq, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  norm_num at hp ⊢
  linarith

private theorem bgvCoin_toOuterMeasure_zero {ι : Type*} [Fintype ι] {α : Type*}
    (g : (ι → Bool) → α) (P : α → Prop) (hP : ∀ ω, P (g ω)) :
    ((Probability.PMF.pi fun _ : ι => Probability.PMF.uniformOfFintype Bool).map g).toOuterMeasure
      {x | ¬ P x} ≤ 0 := by
  exact le_of_eq (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hx
    exact not_not.mpr (hP ω))

private theorem abs_bgvCoin (b : Bool) : |bgvCoin b| ≤ (1 : ℤ) := by
  cases b <;> decide

-- Witness 1 (`mkBGVModSwitchDecodeErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2`, `d = 2`,
-- `t = 3`, `q = 2000`, `q' = 500` (`q' < q`, `q' ≡ q [MOD 3]`, `¬ 3 ∣ q`), `B_sm = 1`, non-zero
-- `m = ![2, 1]`, and fair `±1` coin secrets and errors (`σ = 1`).
private example :
    let secLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω i => Negacyclic.ofCoeffs fun l => bgvCoin (ω (i, l))
    let errLaw := (Probability.PMF.pi fun _ : Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun l => bgvCoin (ω l)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := ((2000 / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    Game.succProbability (mkBGVModSwitchDecodeErrorGame 2000 500 1 (0 : Fin 2)
        secLaw errLaw m) < 1 ∧
      Game.succProbability (mkBGVModSwitchDecodeErrorGame 2000 500 1 (0 : Fin 2)
        secLaw (errLaw.map (· + e_shift)) m) = 1 := by
  intro secLaw errLaw m e_shift
  have hle := succProbability_mkBGVModSwitchDecodeErrorGame_le_of_subgaussian
    (q := 2000) (q' := 500) (B_s := 6) (B_e := 6) (B_sm := 1) (by decide) (by decide) (0 : Fin 2)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by norm_num)
  exact ⟨hle.trans_lt (by
      rw [ite_eq_right (by decide), ← NNReal.coe_lt_coe]
      simp (disch := positivity) only [NNReal.coe_add, NNReal.coe_one, Nat.cast_ofNat,
        Real.coe_toNNReal]
      linarith [bgvExpBound]),
    succProbability_mkBGVModSwitchDecodeErrorGame_shift_eq_one (q := 2000) (q' := 500)
      (B_s := 1) (B_e := 1) (B_sm := 1) (by decide) (by decide) (by decide) (0 : Fin 2)
      secLaw errLaw m (by norm_num)
      (fun _ => bgvCoin_toOuterMeasure_zero _ _ fun ω i l => abs_bgvCoin (ω (i, l)))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω l => abs_bgvCoin (ω l))⟩

-- Witness 2 (`mkBGVAddDecodeErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2` (`p₁ = 0 ≠ 1`),
-- `d = 2`, `t = 3`, `q = 200` (`¬ 3 ∣ q`), `B_sm = 1`, `m₁ = ![1, 2]`, `m₂ = ![2, 0]`, and fair
-- `±1` coin errors (`σ = 1`).
private example :
    let secLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 200) 2)
    let errLaw := (Probability.PMF.pi fun _ : Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun l => bgvCoin (ω l)
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 0]
    let e_shift : Negacyclic ℤ 2 := ((200 / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    Game.succProbability (mkBGVAddDecodeErrorGame 1 (0 : Fin 2) 1 secLaw errLaw errLaw m₁ m₂) < 1 ∧
      Game.succProbability (mkBGVAddDecodeErrorGame 1 (0 : Fin 2) 1 secLaw
        (errLaw.map (· + e_shift)) errLaw m₁ m₂) = 1 := by
  intro secLaw errLaw m₁ m₂ e_shift
  have hle := succProbability_mkBGVAddDecodeErrorGame_le_of_subgaussian
    (B₁ := 6) (B₂ := 6) (B_sm := 1) (by decide) (0 : Fin 2) 1 secLaw
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by decide)
  exact ⟨hle.trans_lt (by
      rw [← NNReal.coe_lt_coe]
      simp (disch := positivity) only [NNReal.coe_add, NNReal.coe_one, Nat.cast_ofNat,
        Real.coe_toNNReal]
      linarith [bgvExpBound]),
    succProbability_mkBGVAddDecodeErrorGame_shift_eq_one (B₁ := 1) (B₂ := 1) (B_sm := 1)
      (by decide) (by decide) (0 : Fin 2) 1 secLaw errLaw errLaw m₁ m₂ (by decide)
      (bgvCoin_toOuterMeasure_zero _ _ fun ω l => abs_bgvCoin (ω l))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω l => abs_bgvCoin (ω l))⟩

-- Witness 3 (`mkBGVMulDecodeErrorGame` `< 1` sub-Gaussian & `= 1` shift): `n = 2` (`p₁ = 0 ≠ 1`),
-- `d = 2`, `t = 3`, `q = 2 ^ 24`, `b = 4`, `ℓ = 6`, `B_sm = 1`, `m₁ = ![1, 1]`, `m₂ = ![2, 1]`
-- (so `(q : ZMod 3) • m₂ = m₂ ≠ 0` and `m₁ * m₂ ≠ 0`), and fair `±1` coin laws (`σ = 1`).
private example :
    let q := 2 ^ 24
    let famLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω i => Negacyclic.ofCoeffs fun l => bgvCoin (ω (i, l))
    let errLaw := (Probability.PMF.pi fun _ : Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun l => bgvCoin (ω l)
    let rkLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 6) × Fin 2 =>
      Probability.PMF.uniformOfFintype Bool).map
        fun ω i k => Negacyclic.ofCoeffs fun l => bgvCoin (ω ((i, k), l))
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e_shift : Negacyclic ℤ 2 := ((q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    m₁ * m₂ ≠ 0 ∧
      Game.succProbability (mkBGVMulDecodeErrorGame q 4 1 (0 : Fin 2) 1 famLaw famLaw errLaw errLaw
        rkLaw rkLaw rkLaw m₁ m₂) < 1 ∧
      Game.succProbability (mkBGVMulDecodeErrorGame q 4 1 (0 : Fin 2) 1 famLaw famLaw
        (errLaw.map (· + e_shift)) errLaw rkLaw rkLaw rkLaw m₁ m₂) = 1 := by
  intro q famLaw errLaw rkLaw m₁ m₂ e_shift
  have hle := succProbability_mkBGVMulDecodeErrorGame_le_of_subgaussian
    (q := q) (ℓ := 6) (b := 4) (B_s := 6) (B_r := 6) (B_b := 6) (B_d := 6) (B_f := 6)
    (B₁ := 6) (B₂ := 6) (B_sm := 1) (by decide) (by decide) (0 : Fin 2) 1
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    bgvCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂
    (by norm_num [mkRelinNoiseBound, q])
  refine ⟨by decide, hle.trans_lt (by
      rw [← NNReal.coe_lt_coe]
      simp (disch := positivity) only [NNReal.coe_add, NNReal.coe_one, Nat.cast_ofNat,
        Real.coe_toNNReal]
      linarith [bgvExpBound]),
    succProbability_mkBGVMulDecodeErrorGame_shift_eq_one
      (q := q) (ℓ := 6) (b := 4) (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1)
      (B₁ := 1) (B₂ := 1) (B_sm := 1) (by decide) (by decide) (0 : Fin 2) 1 famLaw famLaw errLaw
      errLaw rkLaw rkLaw rkLaw m₁ m₂ (by decide)
      (by norm_num [mkRelinNoiseBound, q])
      (bgvCoin_toOuterMeasure_zero _ _ fun ω i l => abs_bgvCoin (ω (i, l)))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω i l => abs_bgvCoin (ω (i, l)))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω l => abs_bgvCoin (ω l))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω l => abs_bgvCoin (ω l))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω i k l => abs_bgvCoin (ω ((i, k), l)))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω i k l => abs_bgvCoin (ω ((i, k), l)))
      (bgvCoin_toOuterMeasure_zero _ _ fun ω i k l => abs_bgvCoin (ω ((i, k), l)))⟩

-- Witness 4 (Multi-query smudging simulation, `CloseTo` `< 1`): `n = 2`, `d = 2`, `t = 3`, `Q = 2`,
-- `q = 65536`, `q' = 4096` (`q' < q`, `q' ≡ q [MOD 3]`), `b = 4`, `ℓ = 4`, `B_sm = 10000`,
-- `C = {0} ≠ univ`, honest party `1`, distinct nonzero secrets, randomness, masks, and errors.
private example :
    let q := 65536
    let q' := 4096
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let r : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![-1, 0], Negacyclic.ofCoeffs ![1, 1]]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let er : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
    let a : Fin 4 → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![(k.val + 2 : ℕ), 5]
    let a' : Fin 4 → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![7, (k.val + 3 : ℕ)]
    let rks : Fin 2 → MKRelinKey 2 q 4 := fun i =>
      { bVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) 0 a fun _ => (3 : ℤ) • er).entries k).body
        dVec := fun k =>
          ((kskEncrypt 4 (castPoly (r i)) (castPoly (s i)) a fun _ => (3 : ℤ) • er).entries k).body
        fVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (r i)) a'
            fun _ => (3 : ℤ) • er).entries k).body }
    let m₁ : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 1]]
    let m₂ : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![1, 0]]
    let cts₁ : Fin 2 → MKCiphertext 2 2 q := fun k =>
      MKCiphertext.ofSingle 0 (BGV.encrypt 3 (castPoly (s 0)) (a k.castSucc.castSucc) e₁ (m₁ k))
    let cts₂ : Fin 2 → MKCiphertext 2 2 q := fun k =>
      MKCiphertext.ofSingle 1 (BGV.encrypt 3 (castPoly (s 1)) (a' k.castSucc.castSucc) e₂ (m₂ k))
    let C : Finset (Fin 2) := {0}
    let epsSmall : ℝ≥0 :=
      ∑ _k : Fin 2, (((2 * 4 : ℕ) : ℝ≥0) / (2 * 10000 + 1 : ℝ≥0) : ℝ≥0)
    let epsMul : ℝ≥0 :=
      ∑ _k : Fin 2, (((2 * 2412 : ℕ) : ℝ≥0) / (2 * 10000 + 1 : ℝ≥0) : ℝ≥0)
    epsMul < 1 ∧
      CloseTo
        (mkMultiCombineReal 3 10000 (fun k => mkBGVModSwitch 3 q q' (cts₁ k))
          (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 3 10000 (fun k => castPoly (BFV.plainLift (m₁ k))) C) epsSmall ∧
      CloseTo
        (mkMultiCombineReal 3 10000 (fun k => (cts₁ k).add (cts₂ k)) (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 3 10000 (fun k => castPoly (BFV.plainLift (m₁ k + m₂ k))) C) epsSmall ∧
      CloseTo
        (mkMultiCombineReal 3 10000 (fun k => bgvMul 4 a' rks (cts₁ k) (cts₂ k))
          (fun i => castPoly (s i)) C)
        (mkMultiCombineSim 3 10000 (fun k => castPoly (BFV.plainLift (m₁ k * m₂ k))) C) epsMul ∧
      CloseTo
        (mkMultiPartialReal 3 10000 (fun k => bgvMul 4 a' rks (cts₁ k) (cts₂ k)) 1
          (fun i => castPoly (s i)))
        (mkMultiPartialSim 3 10000 (fun k => bgvMul 4 a' rks (cts₁ k) (cts₂ k))
          (fun k => castPoly (BFV.plainLift (m₁ k * m₂ k))) 1
          fun i _ => castPoly (s i)) epsMul := by
  intro q q' s r e₁ e₂ er a a' rks m₁ m₂ cts₁ cts₂ C epsSmall epsMul
  have hs : ∀ i l, |(s i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have hr : ∀ i l, |(r i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have he₁ : ∀ l, |e₁.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have he₂ : ∀ l, |e₂.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have her : ∀ l, |er.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have hrk := fun i => isMKRelinKey_of_kskEncrypt 3 4 a a' (castPoly (s i)) (castPoly (r i))
    (fun _ => er) (fun _ => er) (fun _ => er)
  have hv₁ : ∀ k l, |(centerLiftPoly (m₁ k) + (3 : ℤ) • e₁).coeffs l| ≤ (4 : ℕ) :=
    fun k => BGV.abs_encrypt_phase_le (m₁ k) he₁
  have hv₂ : ∀ k l, |(centerLiftPoly (m₂ k) + (3 : ℤ) • e₂).coeffs l| ≤ (4 : ℕ) :=
    fun k => BGV.abs_encrypt_phase_le (m₂ k) he₂
  have hph₁ : ∀ k, (cts₁ k).phase (fun i => castPoly (s i)) =
      castPoly (centerLiftPoly (m₁ k) + (3 : ℤ) • e₁) :=
    fun _ => by simp [cts₁, MKCiphertext.phase_ofSingle]
  have hph₂ : ∀ k, (cts₂ k).phase (fun i => castPoly (s i)) =
      castPoly (centerLiftPoly (m₂ k) + (3 : ℤ) • e₂) :=
    fun _ => by simp [cts₂, MKCiphertext.phase_ofSingle]
  have hm₁ : ∀ k, castPoly (q := 3) (centerLiftPoly (m₁ k) + ((3 : ℕ) : ℤ) • e₁) = m₁ k :=
    fun _ => by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hm₂ : ∀ k, castPoly (q := 3) (centerLiftPoly (m₂ k) + ((3 : ℕ) : ℤ) • e₂) = m₂ k :=
    fun _ => by simp only [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  refine ⟨by norm_num [epsMul],
    mkBGVModSwitch_multiCombine_closeTo_of_ne_univ (by decide) (by decide) s (fun _ => hs) cts₁
      m₁ _ (fun _ => (4 : ℝ)) (fun _ => 4) hph₁ hm₁ (fun k l => by exact_mod_cast hv₁ k l)
      (fun _ => by norm_num [q, q']) C (by decide),
    mkBGVAdd_multiCombine_closeTo_of_ne_univ (fun i => castPoly (s i)) cts₁ cts₂ m₁ m₂
      _ _ (fun _ => 4) (fun _ => 4) (fun _ => 4) hph₁ hph₂ hm₁ hm₂ hv₁ hv₂ (fun _ => by decide)
      C (by decide),
    mkBGVMul_multiCombine_closeTo_of_ne_univ (by decide) a a' s r rks _ _ _ hrk hs hr
      (fun _ _ => her) (fun _ _ => her) (fun _ _ => her) cts₁ cts₂ m₁ m₂ _ _ (fun _ => 4)
      (fun _ => 4) (fun _ => 2412) hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
      (fun _ => by decide) C (by decide),
    mkBGVMul_multiPartial_closeTo_singleHonest (by decide) a a' s r rks _ _ _ hrk hs
      hr (fun _ _ => her) (fun _ _ => her) (fun _ _ => her) cts₁ cts₂ m₁ m₂ _ _ (fun _ => 4)
      (fun _ => 4) (fun _ => 2412) 1 hph₁ hph₂ hm₁ hm₂ hv₁ hv₂ (fun _ => by decide)⟩

end Cslib.Crypto.RLWE.MultiKey
