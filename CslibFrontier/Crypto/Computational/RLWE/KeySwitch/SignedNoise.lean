/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Signed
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
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Probabilistic BFV Decoding-Error Bounds for Signed RLWE Key-Switching

Probabilistic BFV decoding-error games, sub-Gaussian exponential tail bounds, and exact `= 1`
noise-overflow sharpness for exact signed balanced (`keySwitchSigned`) and approximate signed
(`keySwitchApproxSigned`) RLWE key-switching over `Negacyclic (ZMod q) d` (background:
[BrakerskiGentryVaikuntanathan2014], [ChillottiGamaGeorgievaIzabachene2016], [FanVercauteren2012],
[Hoeffding1963], [MicciancioPeikert2012], [Vershynin2018]):

1. **Exact signed balanced key-switching (`keySwitchSignedBfvDecodeErrorGame`,
   `succProbability_keySwitchSignedBfvDecodeErrorGame_le`,
   `succProbability_keySwitchSignedBfvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_keySwitchSignedBfvDecodeErrorGame_shift_eq_one`)**: parameterized by any exact
   signed recomposition hypothesis `hrec` (covering both `signedPolyDecomp_recompose_of_dvd` and
   `signedPolyDecomp_recompose_of_range`), replacing the unsigned factor `2 ^ b - 1` by `2 ^ b / 2`.
2. **Approximate signed key-switching (`keySwitchApproxSignedBfvDecodeErrorGame`,
   `succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le`,
   `succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_keySwitchApproxSignedBfvDecodeErrorGame_shift_eq_one`)**: handles
   `q ∣ 2 ^ (shift + ℓ * b)` with rounding-error term `d * (2 ^ shift / 2) * B_in` that vanishes
   automatically when `shift = 0`.

## Scope

* Both `sInLaw` and `sLaw` are completely arbitrary secret distributions; `keySwitchSigned`
  imposes no norm bound on `s_in`, and `keySwitchApproxSigned` requires a norm bound on `s_in`
  only when `shift ≠ 0` (`2 ^ 0 / 2 = 0` at `shift = 0`).
* Empty-key, zero-base, and zero-shift boundaries are guarded explicitly: `hksk`, `hsub_ksk`, and
  `hksk_supp` carry `ℓ ≠ 0 → b ≠ 0 →` (with `if ℓ = 0 ∨ b = 0 then 0 else ...` on both the
  union-bound and sub-Gaussian RHSs, since `2 ^ 0 / 2 = 0` zeroes out both signed decompositions at
  `b = 0`), and `hs_in`, `hsub_s_in`, and `hs_in_supp` carry `shift ≠ 0 →` (with
  `if shift = 0 then 0 else ...` on both RHSs). At the fully truncated boundary `q ≤ 2 ^ shift`,
  every `approxSignedPolyDecomp` digit vanishes even when `b, ℓ > 0`, so the KSK tail is valid but
  conservative there.
* **Zero-proxy convention.** In both `_le_of_subgaussian` theorems, no positivity hypothesis is
  required on `σ_v, σ_in, σ_ksk : ℝ≥0`. At `σ = 0`, Lean's division gives
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper bound.
* All six public theorems derive `NeZero q` internally from `hbudget`; both `_shift_eq_one`
  theorems also derive `NeZero t` internally from `ht : 1 < t`.
* Computational RLWE/KDM security assumptions and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.keySwitchSignedBfvDecodeErrorGame`: BFV decoding-error game for
  `keySwitchSigned`.
* `Cslib.Crypto.RLWE.keySwitchApproxSignedBfvDecodeErrorGame`: BFV decoding-error game for
  `keySwitchApproxSigned`.

## Main results

* `Cslib.Crypto.RLWE.succProbability_keySwitchSignedBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_keySwitchSignedBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_keySwitchSignedBfvDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian tail bound, and exact `= 1` noise-overflow sharpness for `keySwitchSigned`.
* `Cslib.Crypto.RLWE.succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_keySwitchApproxSignedBfvDecodeErrorGame_shift_eq_one`:
  union bound, sub-Gaussian tail bound, and exact `= 1` noise-overflow sharpness for
  `keySwitchApproxSigned`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1--36.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13--30.
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], EUROCRYPT 2012, LNCS 7237, pp. 700--718.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Exact Signed Balanced Key-Switching (`keySwitchSigned`) -/

private theorem toOuterMeasure_ksk_bind_guard {d b ℓ B_ksk : ℕ} {β : Type*}
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (f : (Fin ℓ → Negacyclic ℤ d) → PMF β)
    (δ_ksk : ℝ≥0) (ev : Set β)
    (hksk : ℓ ≠ 0 → b ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hgood : ∀ (e_ksk : Fin ℓ → Negacyclic ℤ d) (B_eff : ℕ),
      (∀ j i, |(e_ksk j).coeffs i| ≤ (B_eff : ℤ)) →
      ℓ * d * (2 ^ b / 2) * B_eff = ℓ * d * (2 ^ b / 2) * B_ksk →
      (f e_ksk).toOuterMeasure ev ≤ 0) :
    (kskErrLaw.bind f).toOuterMeasure ev ≤
      ((if ℓ = 0 ∨ b = 0 then 0 else δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  let bad : Set (Fin ℓ → Negacyclic ℤ d) :=
    if ℓ = 0 ∨ b = 0 then ∅ else {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)}
  have hbad : kskErrLaw.toOuterMeasure bad ≤
      ((if ℓ = 0 ∨ b = 0 then 0 else δ_ksk : ℝ≥0) : ℝ≥0∞) := by
    by_cases h0 : ℓ = 0 ∨ b = 0
    · simp [bad, h0]
    · simp only [bad, h0, ↓reduceIte]
      exact hksk (fun h => h0 (.inl h)) (fun h => h0 (.inr h))
  refine (PMF.toOuterMeasure_bind_le_add kskErrLaw f bad ev 0 fun e_ksk _ he_good => ?_).trans
    (by simpa only [add_zero] using hbad)
  by_cases hb : b = 0
  · refine hgood e_ksk
      (Finset.univ.sup fun p : Fin ℓ × Fin d => ((e_ksk p.1).coeffs p.2).natAbs)
      (fun j i => by
        simpa only [← Int.natCast_natAbs] using
          Int.ofNat_le.mpr (Finset.le_sup
            (f := fun p : Fin ℓ × Fin d => ((e_ksk p.1).coeffs p.2).natAbs)
            (Finset.mem_univ (j, i))))
      (by simp [hb])
  · refine hgood e_ksk B_ksk (fun j i => ?_) rfl
    by_cases hℓ : ℓ = 0
    · subst hℓ
      exact Fin.elim0 j
    · have he' : ¬ ¬ ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ) := by
        simpa only [bad, hℓ, hb, or_self, ↓reduceIte, Set.mem_ofPred_eq] using he_good
      exact not_not.mp he' j i

private theorem toOuterMeasure_map_add_shift_bad_le {d B_v : ℕ}
    (vLaw : PMF (Negacyclic ℤ d)) (shift : Negacyclic ℤ d)
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_v : ℤ)) :
    (vLaw.map fun v => v + shift).toOuterMeasure
      {v | ¬ ∃ e, v = e + shift ∧ ∀ i, |e.coeffs i| ≤ (B_v : ℤ)} ≤ 0 :=
  (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hv => by
    rw [PMF.support_map] at hv
    obtain ⟨e, he, rfl⟩ := hv
    exact not_not.mpr ⟨e, rfl, hv_supp e he⟩).le

private theorem abs_plainLift_add_one_le {d t : ℕ} (ht : 1 < t)
    (m : Negacyclic (ZMod t) d) (i : Fin d) :
    |(BFV.plainLift m + BFV.plainLift (t := t) 1).coeffs i| ≤ (t : ℤ) := by
  have : NeZero t := ⟨by omega⟩
  rw [BFV.plainLift_one ht]
  have h1 := BFV.abs_plainLift_le m i
  have h2 := abs_add_le ((BFV.plainLift m).coeffs i) ((1 : Negacyclic ℤ d).coeffs i)
  have h3 : |(1 : Negacyclic ℤ d).coeffs i| ≤ 1 := by
    simp only [Negacyclic.coeffs_one]
    split_ifs <;> norm_num
  simp only [Negacyclic.coeffs_add, Pi.add_apply]
  omega

/-- BFV decoding-error game for exact signed balanced key-switching (`keySwitchSigned`): samples
`s_in`, `s`, uniform masks `a_in` and `a_ksk`, fresh noise `v`, and key-switching error `e_ksk`,
encrypts `m` under `s_in`, switches to `s` via `keySwitchSigned`, and outputs whether
`BFV.decrypt t s` disagrees with `m`. -/
@[expose] noncomputable def keySwitchSignedBfvDecodeErrorGame {d t q : ℕ} [NeZero q] (b ℓ : ℕ)
    (sInLaw sLaw : PMF (Negacyclic (ZMod q) d)) (vLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v ← vLaw
  let a_ksk ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e_ksk ← kskErrLaw
  let ct := BFV.encrypt t s_in a_in v m
  let ksk := kskEncrypt b s s_in a_ksk e_ksk
  pure (decide (BFV.decrypt t s (keySwitchSigned b ℓ ksk ct) ≠ m))

private theorem toOuterMeasure_signedGame_le {d t q : ℕ} [NeZero q]
    (b ℓ B_v B_ksk M_int : ℕ)
    (sInLaw sLaw : PMF (Negacyclic (ZMod q) d)) (vLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (m m' : Negacyclic (ZMod t) d)
    (m_int : Negacyclic ℤ d)
    (hrec : ∀ a : Negacyclic (ZMod q) d,
      (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a)
    (hcast : castPoly (q := t) m_int = m')
    (hM_bd : ∀ i : Fin d, |m_int.coeffs i| ≤ (M_int : ℤ))
    (hbudget : 2 * (t * (B_v + ℓ * d * (2 ^ b / 2) * B_ksk) + (q % t) * M_int) < q)
    (badV : Set (Negacyclic ℤ d)) (errOf : Negacyclic ℤ d → Negacyclic ℤ d)
    (δ_v δ_ksk : ℝ≥0) (ev : Set Bool)
    (hv : vLaw.toOuterMeasure badV ≤ δ_v)
    (hksk : ℓ ≠ 0 → b ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hph' : ∀ (s_in a_in : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d), v ∉ badV →
      (BFV.encrypt t s_in a_in v m).phase s_in =
        castPoly ((BFV.delta q t : ℤ) • m_int + errOf v))
    (hbd' : ∀ v, v ∉ badV → ∀ i, |(errOf v).coeffs i| ≤ (B_v : ℤ))
    (hev : decide (m' ≠ m) ∉ ev) :
    (keySwitchSignedBfvDecodeErrorGame b ℓ sInLaw sLaw vLaw kskErrLaw m).toOuterMeasure ev ≤
      ((δ_v + if ℓ = 0 ∨ b = 0 then 0 else δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_add]
  simp only [keySwitchSignedBfvDecodeErrorGame, pmf_norm]
  refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
    PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (PMF.toOuterMeasure_bind_le_add vLaw _ badV ev _ fun v _ hv_good =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
      toOuterMeasure_ksk_bind_guard kskErrLaw _ δ_ksk ev hksk
        fun e_ksk B_eff he_eff hterm => by
        obtain ⟨hph, hks_bd⟩ := phase_keySwitchSigned_noise_le b ℓ B_eff s s_in
          (kskEncrypt b s s_in a_ksk e_ksk) e_ksk (isKSK_kskEncrypt b s s_in a_ksk e_ksk)
          he_eff (BFV.encrypt t s_in a_in v m) (hrec a_in)
        have hdec : BFV.decrypt t s (keySwitchSigned b ℓ (kskEncrypt b s s_in a_ksk e_ksk)
            (BFV.encrypt t s_in a_in v m)) = m' := by
          refine (BFV.decrypt_correct_int s _ m_int
            (errOf v - signedPolyDecomp b ℓ (BFV.encrypt t s_in a_in v m).mask ⬝ᵥ e_ksk) ?_
            ?_).trans hcast
          · rw [hph, hph' s_in a_in v hv_good, ← map_sub]
            exact congrArg castPoly (by abel)
          · intro i
            have hk := hks_bd i
            have htermZ : (ℓ : ℤ) * d * (2 ^ b / 2 : ℕ) * B_eff =
                (ℓ : ℤ) * d * (2 ^ b / 2 : ℕ) * B_ksk := by exact_mod_cast hterm
            rw [htermZ] at hk
            have hab := abs_sub ((errOf v).coeffs i)
              ((signedPolyDecomp b ℓ (BFV.encrypt t s_in a_in v m).mask ⬝ᵥ e_ksk).coeffs i)
            have hq' : (2 : ℤ) * ((t : ℤ) * (B_v + ℓ * d * (2 ^ b / 2 : ℕ) * B_ksk) +
                ((q % t : ℕ) : ℤ) * M_int) < q := by exact_mod_cast hbudget
            simp only [Negacyclic.coeffs_sub, Pi.sub_apply] at hk hab ⊢
            nlinarith [hbd' v hv_good i, hM_bd i]
        rw [hdec, PMF.toOuterMeasure_pure_apply]
        simp only [hev, ↓reduceIte, le_rfl]).trans (add_le_add hv le_rfl)

/-- Tail union bound for `keySwitchSignedBfvDecodeErrorGame` under any exact signed recomposition
hypothesis `hrec`, deriving `NeZero q` from `hbudget` and guarding `hksk` with `ℓ ≠ 0 → b ≠ 0 →`.
-/
theorem succProbability_keySwitchSignedBfvDecodeErrorGame_le {d t q : ℕ} [NeZero t]
    (b ℓ B_v B_ksk : ℕ)
    (sInLaw sLaw : PMF (Negacyclic (ZMod q) d)) (vLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hrec : ∀ a : Negacyclic (ZMod q) d,
      (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a)
    (hbudget : 2 * (t * (B_v + ℓ * d * (2 ^ b / 2) * B_ksk) + (q % t) * (t - 1)) < q)
    (δ_v δ_ksk : ℝ≥0)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v)
    (hksk : ℓ ≠ 0 → b ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchSignedBfvDecodeErrorGame b ℓ sInLaw sLaw vLaw kskErrLaw m).succProbability ≤
      δ_v + if ℓ = 0 ∨ b = 0 then 0 else δ_ksk := by
  have : NeZero q := ⟨by omega⟩
  exact Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_signedGame_le b ℓ B_v B_ksk (t - 1) sInLaw sLaw vLaw kskErrLaw m m
      (BFV.plainLift m) hrec (BFV.castPoly_plainLift m) (BFV.abs_plainLift_le m) hbudget
      {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} id δ_v δ_ksk {true} hv hksk
      (fun s_in a_in v _ => BFV.phase_encrypt t s_in a_in v m)
      (fun _ hv_good i => not_not.mp hv_good i) (by simp))

/-- Sub-Gaussian specialization of `succProbability_keySwitchSignedBfvDecodeErrorGame_le` with
distinct finite coordinate carriers, unguarded variance proxies `σ_v, σ_ksk : ℝ≥0`, and
`ℓ ≠ 0 → b ≠ 0 →` guard on `hsub_ksk`. -/
theorem succProbability_keySwitchSignedBfvDecodeErrorGame_le_of_subgaussian {d t q : ℕ} [NeZero t]
    {Ω_v Ω_ksk : Type*}
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_v B_ksk : ℕ)
    (sInLaw sLaw : PMF (Negacyclic (ZMod q) d))
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin ℓ × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_v : ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_ksk : ℓ ≠ 0 → b ≠ 0 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hrec : ∀ a : Negacyclic (ZMod q) d,
      (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a)
    (hbudget : 2 * (t * (B_v + ℓ * d * (2 ^ b / 2) * B_ksk) + (q % t) * (t - 1)) < q) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchSignedBfvDecodeErrorGame b ℓ sInLaw sLaw
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
      (if ℓ = 0 ∨ b = 0 then 0 else Real.toNNReal (((ℓ * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))) := by
  have : NeZero q := ⟨by omega⟩
  exact succProbability_keySwitchSignedBfvDecodeErrorGame_le b ℓ B_v B_ksk sInLaw sLaw _ _ m hrec
    hbudget _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hℓ hb => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hℓ hb))

/-- Exact `= 1` noise-overflow sharpness for `keySwitchSignedBfvDecodeErrorGame`: shifting `vLaw`
by `(BFV.delta q t : ℤ) • BFV.plainLift 1` forces decryption to `m + 1 ≠ m` at the true plaintext
`m` with probability `1` (using `BFV.decrypt_correct_int`, deriving `NeZero q` from `hbudget` and
`NeZero t` from `ht`). -/
theorem succProbability_keySwitchSignedBfvDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero d]
    (ht : 1 < t) (b ℓ B_v B_ksk : ℕ)
    (sInLaw sLaw : PMF (Negacyclic (ZMod q) d)) (vLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hrec : ∀ a : Negacyclic (ZMod q) d,
      (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a)
    (hbudget : 2 * (t * (B_v + ℓ * d * (2 ^ b / 2) * B_ksk) + (q % t) * t) < q)
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_v : ℤ))
    (hksk_supp : ℓ ≠ 0 → b ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchSignedBfvDecodeErrorGame b ℓ sInLaw sLaw
      (vLaw.map fun v => v + (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1)
      kskErrLaw m).succProbability = 1 := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  have hne : m + 1 ≠ m := BFV.ne_self_add_one ht m
  have hbadV := toOuterMeasure_map_add_shift_bad_le vLaw
    ((BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1) hv_supp
  have hzero : (keySwitchSignedBfvDecodeErrorGame b ℓ sInLaw sLaw
      (vLaw.map fun v => v + (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1) kskErrLaw
      m).toOuterMeasure {false} ≤ 0 :=
    (toOuterMeasure_signedGame_le b ℓ B_v B_ksk t sInLaw sLaw _ kskErrLaw m (m + 1)
      (BFV.plainLift m + BFV.plainLift (t := t) 1) hrec
      (by simp only [map_add, BFV.castPoly_plainLift])
      (abs_plainLift_add_one_le ht m)
      hbudget _ (fun v => v - (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1)
      0 0 {false} hbadV
      (fun hℓ hb => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ he => not_not.mpr (hksk_supp hℓ hb _ he)).le)
      (fun s_in a_in v _ => by
        rw [BFV.phase_encrypt, smul_add]
        exact congrArg castPoly (by abel))
      (fun v hv i => by
        obtain ⟨e, rfl, he⟩ := not_not.mp hv
        simpa only [add_sub_cancel_right] using he i)
      (by simp [hne])).trans (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hzero

/-! ### 2. Approximate Signed Key-Switching (`keySwitchApproxSigned`) -/

/-- BFV decoding-error game for approximate signed key-switching (`keySwitchApproxSigned`): samples
integer `s_in`, `s`, uniform masks `a_in` and `a_ksk`, fresh noise `v`, and key-switching error
`e_ksk`, encrypts `m` under ciphertext source secret `castPoly s_in`, switches from the KSK's scaled
source `(2 ^ shift : ZMod q) • castPoly s_in` to `s` via `keySwitchApproxSigned`, and outputs
whether `BFV.decrypt t s` disagrees with `m`. -/
@[expose] noncomputable def keySwitchApproxSignedBfvDecodeErrorGame {d t q : ℕ} [NeZero q]
    (b ℓ shift : ℕ)
    (sInLaw : PMF (Negacyclic ℤ d)) (sLaw : PMF (Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game := do
  let s_in ← sInLaw
  let s ← sLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v ← vLaw
  let a_ksk ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e_ksk ← kskErrLaw
  let ct := BFV.encrypt t (castPoly s_in) a_in v m
  let ksk := kskEncrypt b s ((2 ^ shift : ZMod q) • castPoly s_in) a_ksk e_ksk
  pure (decide (BFV.decrypt t s (keySwitchApproxSigned b ℓ shift ksk ct) ≠ m))

private theorem toOuterMeasure_approxSignedGame_le {d t q : ℕ} [NeZero q]
    (b ℓ shift B_v B_in B_ksk M_int : ℕ) (hq : q ∣ 2 ^ (shift + ℓ * b))
    (sInLaw : PMF (Negacyclic ℤ d)) (sLaw : PMF (Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (m_int : Negacyclic ℤ d)
    (hcast : castPoly (q := t) m_int = m')
    (hM_bd : ∀ i : Fin d, |m_int.coeffs i| ≤ (M_int : ℤ))
    (hbudget :
      2 * (t * (B_v + d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk) +
        (q % t) * M_int) < q)
    (badV : Set (Negacyclic ℤ d)) (errOf : Negacyclic ℤ d → Negacyclic ℤ d)
    (δ_v δ_in δ_ksk : ℝ≥0) (ev : Set Bool)
    (hv : vLaw.toOuterMeasure badV ≤ δ_v)
    (hs_in : shift ≠ 0 →
      sInLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : ℓ ≠ 0 → b ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hph' : ∀ (s_in : Negacyclic ℤ d) (a_in : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d),
      v ∉ badV →
      (BFV.encrypt t (castPoly s_in) a_in v m).phase (castPoly s_in) =
        castPoly ((BFV.delta q t : ℤ) • m_int + errOf v))
    (hbd' : ∀ v, v ∉ badV → ∀ i, |(errOf v).coeffs i| ≤ (B_v : ℤ))
    (hev : decide (m' ≠ m) ∉ ev) :
    (keySwitchApproxSignedBfvDecodeErrorGame b ℓ shift sInLaw sLaw vLaw kskErrLaw m).toOuterMeasure
      ev ≤
      ((δ_v + (if shift = 0 then 0 else δ_in) + (if ℓ = 0 ∨ b = 0 then 0 else δ_ksk) : ℝ≥0) :
        ℝ≥0∞) := by
  let badIn : Set (Negacyclic ℤ d) :=
    if shift = 0 then ∅ else {s | ¬ ∀ i, |s.coeffs i| ≤ (B_in : ℤ)}
  have hbadIn : sInLaw.toOuterMeasure badIn ≤
      ((if shift = 0 then 0 else δ_in : ℝ≥0) : ℝ≥0∞) := by
    by_cases hs0 : shift = 0
    · simp [badIn, hs0]
    · simp only [badIn, hs0, ↓reduceIte]
      exact hs_in hs0
  have hgoal :
      ((if shift = 0 then 0 else δ_in : ℝ≥0) : ℝ≥0∞) +
        ((δ_v : ℝ≥0∞) + ((if ℓ = 0 ∨ b = 0 then 0 else δ_ksk : ℝ≥0) : ℝ≥0∞)) =
      ((δ_v + (if shift = 0 then 0 else δ_in) + (if ℓ = 0 ∨ b = 0 then 0 else δ_ksk) : ℝ≥0) :
        ℝ≥0∞) := by
    simp only [ENNReal.coe_add]
    ac_rfl
  rw [← hgoal]
  simp only [keySwitchApproxSignedBfvDecodeErrorGame, pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badIn ev _ fun s_in _ hs_good =>
    PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (PMF.toOuterMeasure_bind_le_add vLaw _ badV ev _ fun v _ hv_good =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
      toOuterMeasure_ksk_bind_guard kskErrLaw _ δ_ksk ev hksk
        fun e_ksk B_eff he_eff hterm_k => by
        let B_in_eff := if shift = 0 then Finset.univ.sup fun i => (s_in.coeffs i).natAbs else B_in
        have hs_eff : ∀ i, |s_in.coeffs i| ≤ (B_in_eff : ℤ) := fun i => by
          by_cases hs0 : shift = 0
          · simpa only [B_in_eff, hs0, ↓reduceIte, ← Int.natCast_natAbs] using
              Int.ofNat_le.mpr (Finset.le_sup (f := fun i => (s_in.coeffs i).natAbs)
                (Finset.mem_univ i))
          · have hs_in' : ¬ ¬ ∀ i, |s_in.coeffs i| ≤ (B_in : ℤ) := by
              simpa only [badIn, hs0, ↓reduceIte, Set.mem_ofPred_eq] using hs_good
            simpa only [B_in_eff, hs0, ↓reduceIte] using not_not.mp hs_in' i
        have hterm_s : d * (2 ^ shift / 2) * B_in_eff = d * (2 ^ shift / 2) * B_in := by
          by_cases hs0 : shift = 0 <;> simp [B_in_eff, hs0]
        set ct := BFV.encrypt t (castPoly s_in) a_in v m
        obtain ⟨hph, hks_bd⟩ := phase_keySwitchApproxSigned_noise_le b ℓ shift B_in_eff B_eff hq s
          s_in (kskEncrypt b s ((2 ^ shift : ZMod q) • castPoly s_in) a_ksk e_ksk) e_ksk
          (isKSK_kskEncrypt _ _ _ _ _) hs_eff he_eff ct
        set e_ks := approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e_ksk -
          signedPolyDecomp shift 1 ct.mask 0 * s_in
        have hdec : BFV.decrypt t s (keySwitchApproxSigned b ℓ shift
            (kskEncrypt b s ((2 ^ shift : ZMod q) • castPoly s_in) a_ksk e_ksk) ct) = m' := by
          refine (BFV.decrypt_correct_int s _ m_int (errOf v - e_ks)
            (by
              rw [hph, hph' s_in a_in v hv_good, ← map_sub]
              exact congrArg castPoly (by abel))
            (fun i => by
              have hk := hks_bd i
              rw [hterm_s, hterm_k] at hk
              have hab := abs_sub ((errOf v).coeffs i) (e_ks.coeffs i)
              have hq' : (2 : ℤ) * ((t : ℤ) * (B_v + d * (2 ^ shift / 2 : ℕ) * B_in +
                  ℓ * d * (2 ^ b / 2 : ℕ) * B_ksk) + ((q % t : ℕ) : ℤ) * M_int) < q := by
                exact_mod_cast hbudget
              simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add,
                Nat.cast_mul] at hk hab ⊢
              nlinarith [hbd' v hv_good i, hM_bd i])).trans hcast
        rw [hdec, PMF.toOuterMeasure_pure_apply]
        simp only [hev, ↓reduceIte, le_rfl]).trans
      (add_le_add hv le_rfl)).trans (add_le_add hbadIn le_rfl)

/-- Tail union bound for `keySwitchApproxSignedBfvDecodeErrorGame` under `q ∣ 2 ^ (shift + ℓ * b)`,
deriving `NeZero q` from `hbudget` and guarding `hs_in` (`shift ≠ 0 →`) and `hksk`
(`ℓ ≠ 0 → b ≠ 0 →`). -/
theorem succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le {d t q : ℕ} [NeZero t]
    (b ℓ shift B_v B_in B_ksk : ℕ) (hq : q ∣ 2 ^ (shift + ℓ * b))
    (sInLaw : PMF (Negacyclic ℤ d)) (sLaw : PMF (Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk) +
        (q % t) * (t - 1)) < q)
    (δ_v δ_in δ_ksk : ℝ≥0)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v)
    (hs_in : shift ≠ 0 →
      sInLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : ℓ ≠ 0 → b ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchApproxSignedBfvDecodeErrorGame b ℓ shift sInLaw sLaw vLaw kskErrLaw
      m).succProbability ≤
      δ_v + (if shift = 0 then 0 else δ_in) + (if ℓ = 0 ∨ b = 0 then 0 else δ_ksk) := by
  have : NeZero q := ⟨by omega⟩
  exact Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_approxSignedGame_le b ℓ shift B_v B_in B_ksk (t - 1) hq sInLaw sLaw vLaw
      kskErrLaw m m (BFV.plainLift m) (BFV.castPoly_plainLift m) (BFV.abs_plainLift_le m)
      hbudget {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} id δ_v δ_in δ_ksk {true} hv hs_in hksk
      (fun s_in a_in v _ => BFV.phase_encrypt t (castPoly s_in) a_in v m)
      (fun _ hv_good i => not_not.mp hv_good i) (by simp))

/-- Sub-Gaussian specialization of `succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le`
with distinct finite coordinate carriers, unguarded variance proxies `σ_v, σ_in, σ_ksk : ℝ≥0`,
`shift ≠ 0 →` guard on `hsub_s_in`, and `ℓ ≠ 0 → b ≠ 0 →` guard on `hsub_ksk`. -/
theorem succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero t]
    {Ω_v Ω_in Ω_ksk : Type*}
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ shift B_v B_in B_ksk : ℕ) (hq : q ∣ 2 ^ (shift + ℓ * b))
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (sLaw : PMF (Negacyclic (ZMod q) d))
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin ℓ × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_v : ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_s_in : shift ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : ℓ ≠ 0 → b ≠ 0 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk) +
        (q % t) * (t - 1)) < q) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchApproxSignedBfvDecodeErrorGame b ℓ shift
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i)) sLaw
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
      (if shift = 0 then 0 else Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))) +
      (if ℓ = 0 ∨ b = 0 then 0 else Real.toNNReal (((ℓ * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))) := by
  have : NeZero q := ⟨by omega⟩
  exact succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le b ℓ shift B_v B_in B_ksk hq _
    sLaw _ _ m hbudget _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hs => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_s_in hs))
    (fun hℓ hb => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hℓ hb))

/-- Exact `= 1` noise-overflow sharpness for `keySwitchApproxSignedBfvDecodeErrorGame`: shifting
`vLaw` by `(BFV.delta q t : ℤ) • BFV.plainLift 1` forces decryption to `m + 1 ≠ m` at the true
plaintext `m` with probability `1` (using `BFV.decrypt_correct_int`, deriving `NeZero q` from
`hbudget` and `NeZero t` from `ht`). -/
theorem succProbability_keySwitchApproxSignedBfvDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero d]
    (ht : 1 < t) (b ℓ shift B_v B_in B_ksk : ℕ) (hq : q ∣ 2 ^ (shift + ℓ * b))
    (sInLaw : PMF (Negacyclic ℤ d)) (sLaw : PMF (Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk) +
        (q % t) * t) < q)
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_v : ℤ))
    (hs_in_supp : shift ≠ 0 → ∀ s ∈ sInLaw.support, ∀ i, |s.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : ℓ ≠ 0 → b ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    have : NeZero q := ⟨by omega⟩
    (keySwitchApproxSignedBfvDecodeErrorGame b ℓ shift sInLaw sLaw
      (vLaw.map fun v => v + (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1)
      kskErrLaw m).succProbability = 1 := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  have hne : m + 1 ≠ m := BFV.ne_self_add_one ht m
  have hbadV := toOuterMeasure_map_add_shift_bad_le vLaw
    ((BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1) hv_supp
  have hzero : (keySwitchApproxSignedBfvDecodeErrorGame b ℓ shift sInLaw sLaw
      (vLaw.map fun v => v + (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1) kskErrLaw
      m).toOuterMeasure {false} ≤ 0 :=
    (toOuterMeasure_approxSignedGame_le b ℓ shift B_v B_in B_ksk t hq sInLaw sLaw _
      kskErrLaw m (m + 1) (BFV.plainLift m + BFV.plainLift (t := t) 1)
      (by simp only [map_add, BFV.castPoly_plainLift])
      (abs_plainLift_add_one_le ht m)
      hbudget _ (fun v => v - (BFV.delta q t : ℤ) • BFV.plainLift (t := t) 1)
      0 0 0 {false} hbadV
      (fun hs => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_in_supp hs _ h)).le)
      (fun hℓ hb => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ he => not_not.mpr (hksk_supp hℓ hb _ he)).le)
      (fun s_in a_in v _ => by
        rw [BFV.phase_encrypt, smul_add]
        exact congrArg castPoly (by abel))
      (fun v hv i => by
        obtain ⟨e, rfl, he⟩ := not_not.mp hv
        simpa only [add_sub_cancel_right] using he i)
      (by simp [hne])).trans (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hzero

/-! ### 3. Concrete Non-Degenerate Witnesses (`d = 2`, `t = 3`, `b = 4`, `ℓ = 4`) -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem wit_hasSubgaussian_coin :
    HasSubgaussianMGF (fun x : Bool => (witCoin x : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem wit_abs_coin_le (x : Bool) : |witCoin x| ≤ (7 : ℤ) := by
  cases x <;> norm_num [witCoin]

private theorem wit_exp32_ge : (6561 : ℝ) ≤ Real.exp 32 := by
  have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  calc (6561 : ℝ) = (9 : ℝ) ^ 4 := by norm_num
    _ ≤ (Real.exp 8) ^ 4 := pow_le_pow_left₀ (by norm_num) h9 4
    _ = Real.exp 32 := by
      rw [← Real.exp_natCast_mul]
      norm_num

-- W1: Exact signed `< 1` at prime `q = 4099` (`signedPolyDecomp_recompose_of_range`) plus strict
-- budget separation over unsigned key-switching (`2734 < 4099 < 5086`).
private example :
    have : NeZero 4099 := ⟨by decide⟩
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    Nat.Prime 4099 ∧
    2 * (3 * (7 + 4 * 2 * (2 ^ 4 / 2) * 7) + (4099 % 3) * (3 - 1)) < 4099 ∧
    4099 < 2 * (3 * (7 + 4 * 2 * (2 ^ 4 - 1) * 7) + (4099 % 3) * (3 - 1)) ∧
    (keySwitchSignedBfvDecodeErrorGame (d := 2) (t := 3) (q := 4099) 4 4
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _)
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i))
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i)))
      m).succProbability < 1 := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  have hle := succProbability_keySwitchSignedBfvDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 3) (q := 4099) 4 4 7 7 (PMF.uniformOfFintype _) (PMF.uniformOfFintype _)
    witCoin _ 1 witCoin _ 1
    (fun _ => wit_hasSubgaussian_coin) (fun _ _ _ => wit_hasSubgaussian_coin)
    (Negacyclic.ofCoeffs ![1, 2])
    (signedPolyDecomp_recompose_of_range 4 4 (by decide) (by decide)) (by decide)
  refine hle.trans_lt ?_
  rw [← NNReal.coe_lt_coe]
  simp only [show (4 : ℕ) ≠ 0 by decide, or_self, ↓reduceIte, NNReal.coe_add, NNReal.coe_one]
  have h32 : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 6561 := by
    rw [show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -32 by norm_num, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) wit_exp32_ge
  norm_num [Real.coe_toNNReal] at h32 ⊢
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]
  linarith

-- W2: Exact signed `= 1` genuine `delta 4099 3 • plainLift 1` noise-overflow sharpness at true `m`.
private example :
    have : NeZero 4099 := ⟨by decide⟩
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    (keySwitchSignedBfvDecodeErrorGame (d := 2) (t := 3) (q := 4099) 4 4
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _)
      (((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).map
          fun v => v + (BFV.delta 4099 3 : ℤ) • BFV.plainLift (t := 3) 1)
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i)))
      m).succProbability = 1 :=
  succProbability_keySwitchSignedBfvDecodeErrorGame_shift_eq_one
    (d := 2) (t := 3) (q := 4099) (by decide) 4 4 7 7
    (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) _ _ (Negacyclic.ofCoeffs ![1, 2])
    (signedPolyDecomp_recompose_of_range 4 4 (by decide) (by decide)) (by decide)
    (fun v hv i => by
      rw [PMF.support_map] at hv
      obtain ⟨ω, _, rfl⟩ := hv
      exact wit_abs_coin_le (ω i))
    (fun _ _ e he j i => by
      rw [PMF.support_map] at he
      obtain ⟨ω, _, rfl⟩ := he
      exact wit_abs_coin_le (ω (j, i)))

-- W3: Approximate signed `< 1` at `shift = 2 > 0`, `q = 2 ^ 16 = 65536` (`q ∣ 2 ^ (2 + 4 * 4)`).
private example :
    have : NeZero (2 ^ 16) := ⟨by decide⟩
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    (keySwitchApproxSignedBfvDecodeErrorGame (d := 2) (t := 3) (q := 2 ^ 16) 4 4 2
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i))
      (PMF.uniformOfFintype _)
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i))
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i)))
      m).succProbability < 1 := by
  have hle := succProbability_keySwitchApproxSignedBfvDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 3) (q := 2 ^ 16) 4 4 2 7 7 7 (by decide)
    witCoin _ 1 (PMF.uniformOfFintype _) witCoin _ 1 witCoin _ 1
    (fun _ => wit_hasSubgaussian_coin) (fun _ _ => wit_hasSubgaussian_coin)
    (fun _ _ _ => wit_hasSubgaussian_coin) (Negacyclic.ofCoeffs ![1, 2]) (by decide)
  refine hle.trans_lt ?_
  rw [← NNReal.coe_lt_coe]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 0 by decide, or_self, ↓reduceIte,
    NNReal.coe_add, NNReal.coe_one]
  have h32 : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 6561 := by
    rw [show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -32 by norm_num, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) wit_exp32_ge
  norm_num [Real.coe_toNNReal] at h32 ⊢
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]
  linarith

-- W4: Approximate signed `= 1` genuine `delta (2 ^ 16) 3 • plainLift 1` overflow at `shift = 2`.
private example :
    have : NeZero (2 ^ 16) := ⟨by decide⟩
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    (keySwitchApproxSignedBfvDecodeErrorGame (d := 2) (t := 3) (q := 2 ^ 16) 4 4 2
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i))
      (PMF.uniformOfFintype _)
      (((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).map
          fun v => v + (BFV.delta (2 ^ 16) 3 : ℤ) • BFV.plainLift (t := 3) 1)
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i)))
      m).succProbability = 1 :=
  succProbability_keySwitchApproxSignedBfvDecodeErrorGame_shift_eq_one
    (d := 2) (t := 3) (q := 2 ^ 16) (by decide) 4 4 2 7 7 7 (by decide)
    _ (PMF.uniformOfFintype _) _ _ (Negacyclic.ofCoeffs ![1, 2]) (by decide)
    (fun v hv i => by
      rw [PMF.support_map] at hv
      obtain ⟨ω, _, rfl⟩ := hv
      exact wit_abs_coin_le (ω i))
    (fun _ s hs i => by
      rw [PMF.support_map] at hs
      obtain ⟨ω, _, rfl⟩ := hs
      exact wit_abs_coin_le (ω i))
    (fun _ _ e he j i => by
      rw [PMF.support_map] at he
      obtain ⟨ω, _, rfl⟩ := he
      exact wit_abs_coin_le (ω (j, i)))

end Cslib.Crypto.RLWE
