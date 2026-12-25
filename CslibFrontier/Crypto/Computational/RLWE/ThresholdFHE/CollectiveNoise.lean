/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Collective Threshold BFV

Companion to `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective`, providing
finite-sample probabilistic decoding-error games, union tail bounds, independent sub-Gaussian
exponential tail specializations, and exact `= 1` noise-overflow sharpness theorems for 1-round
collective threshold BFV (`η = 1`) multiparty protocols over `Negacyclic (ZMod q) d` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [FanVercauteren2012], [Hoeffding1963],
[Vershynin2018]):

1. **1-round collective public-key encryption (`DKG`)** (`collectivePKBfvDecryptErrorGame`,
   `succProbability_collectivePKBfvDecryptErrorGame_le`,
   `succProbability_collectivePKBfvDecryptErrorGame_le_of_subgaussian`,
   `succProbability_collectivePKBfvDecryptErrorGame_shift_eq_one`): draws common mask `a`,
   additive party secret shares `s`, party public-key errors `e`, ephemeral secret `u`, and
   encryption errors `e₀, e₁`; aggregates `collectivePK` and encrypts `m` via
   `PublicKey.encryptDet 1`. Proves a union tail bound (gating all `n`-dependent sources `s, e,
   u, e₀` on `n ≠ 0`), a sub-Gaussian exponential tail specialization, and exact `= 1` decoding
   failure at the true plaintext `m` when `e₁Law` is shifted by
   `(BFV.delta q t : ℤ) • BFV.plainLift 1`.
2. **1-round collective public-key switching (`PCKS`)** (`pcksBfvDecryptErrorGame`,
   `succProbability_pcksBfvDecryptErrorGame_le`,
   `succProbability_pcksBfvDecryptErrorGame_le_of_subgaussian`,
   `succProbability_pcksBfvDecryptErrorGame_shift_eq_one`): draws arbitrary `ZMod q` source
   secret shares `s`, fresh BFV ciphertext mask `a_in` and noise `v`, target public-key mask `a'`,
   target secret `s'` and error `e'`, and per-party switching randomness `(u, e₀, e₁)`; switches
   from `∑ s_i` to `s'` via `pcksShare 1` and `pcksCombine`. Proves a union tail bound (gating
   target-key and party-share sources `s', e', u, e₀, e₁` on `n ≠ 0`), a sub-Gaussian
   specialization, and exact `= 1` failure at the true plaintext `m` when `vLaw` is shifted by
   `(BFV.delta q t : ℤ) • BFV.plainLift 1`.
3. **1-round collective secret-to-secret key switching (`CKS`)** (`cksBfvDecryptErrorGame`,
   `succProbability_cksBfvDecryptErrorGame_le`,
   `succProbability_cksBfvDecryptErrorGame_le_of_subgaussian`,
   `succProbability_cksBfvDecryptErrorGame_shift_eq_one`): draws arbitrary `ZMod q` source and
   target secret shares `(s, s')`, fresh BFV ciphertext mask `a_in` and noise `v`, and per-party
   smudging polynomials `e_sm`; switches from `∑ s_i` to `∑ s'_i` via `cksShare 1` and
   `cksCombine`. Proves a 2-source union tail bound (gating `e_sm` on `n ≠ 0`), a sub-Gaussian
   specialization, and exact `= 1` failure at the true plaintext `m` when `vLaw` is shifted by
   `(BFV.delta q t : ℤ) • BFV.plainLift 1`.

## Scope

* All games treat 1-round collective BFV (`η = 1`) `DKG` encryption, `PCKS`, and `CKS` over
  arbitrary independent `PMF` laws (the sub-Gaussian specializations assume finite coordinate
  carriers); BGV (`η = t`), CKKS, collective evaluation-key games (`RTG`, `RKG`), computational
  Ring-LWE indistinguishability, and active/adaptive corruptions are out of scope.
* At the empty-party boundary `n = 0`, `collectivePK a Fin.elim0 = ⟨a, 0⟩` leaves the phase
  dependent only on `e₁`, while `pcksCombine ct Fin.elim0 = ⟨0, ct.body⟩` and
  `cksCombine ct Fin.elim0 = ct` leave the phase dependent only on `v`. Every theorem therefore
  guards all `n`-dependent hypotheses with `n ≠ 0` and drops `n`-dependent tail mass at `n = 0`
  (via `if n = 0 then 0 else ...`, or via the vanishing `n * d` factor in
  `succProbability_cksBfvDecryptErrorGame_le_of_subgaussian`) so `n = 0` callers incur zero
  unused premises or phantom tail mass.
* Each theorem derives `NeZero q` internally from its BFV budget inequality `< q`, and each
  `_shift_eq_one` theorem derives `NeZero t` from `1 < t` and uses `BFV.decrypt_correct_int` on
  `BFV.plainLift m + BFV.plainLift 1` directly (`2 * (t * B + (q % t) * t) < q`). In the
  sub-Gaussian specializations, no positivity guard is required on any `σ : ℝ≥0`; at `σ = 0`,
  Lean's division-by-zero convention gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding
  a valid trivial upper bound.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectivePKBfvDecryptErrorGame`: decoding-error `Game` for
  BFV encryption under a 1-round collective public key (`DKG`).
* `Cslib.Crypto.RLWE.ThresholdFHE.pcksBfvDecryptErrorGame`: decoding-error `Game` for 1-round
  collective public-key switching (`PCKS`) of a fresh BFV ciphertext.
* `Cslib.Crypto.RLWE.ThresholdFHE.cksBfvDecryptErrorGame`: decoding-error `Game` for 1-round
  collective secret-to-secret key switching (`CKS`) of a fresh BFV ciphertext.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectivePKBfvDecryptErrorGame_le`: union tail
  bound for `collectivePKBfvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectivePKBfvDecryptErrorGame_le_of_subgaussian`
  and `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectivePKBfvDecryptErrorGame_shift_eq_one`:
  independent sub-Gaussian specialization and exact `= 1` noise-overflow sharpness for `DKG`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_pcksBfvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_pcksBfvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_pcksBfvDecryptErrorGame_shift_eq_one`:
  union tail bound, independent sub-Gaussian specialization, and exact `= 1` noise-overflow
  sharpness for `pcksBfvDecryptErrorGame`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_cksBfvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_cksBfvDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_cksBfvDecryptErrorGame_shift_eq_one`:
  union tail bound, independent sub-Gaussian specialization, and exact `= 1` noise-overflow
  sharpness for `cksBfvDecryptErrorGame`.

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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Shared Private Helpers -/

private theorem bfvDecrypt_shift_ne {d t q B : ℕ} [NeZero d] (ht : 1 < t)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) •
        (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d)) + v))
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ (B : ℤ))
    (hbudget : 2 * (t * B + (q % t) * t) < q) :
    BFV.decrypt t s ct ≠ m := by
  have _ : NeZero t := ⟨by omega⟩
  have hdec := BFV.decrypt_correct_int s ct
    (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d)) v hphase fun i => by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg t))
        (mul_le_mul_of_nonneg_left (BFV.abs_plainLift_add_one_le m i)
          (Int.natCast_nonneg (q % t)))) (by norm_num)) ?_
      exact_mod_cast hbudget
  rw [hdec, map_add, BFV.castPoly_plainLift, BFV.castPoly_plainLift]
  exact BFV.ne_self_add_one ht m

private theorem phase_bfvEncrypt_scaled {d t q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    (BFV.encrypt t s a v m).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m) + castPoly ((1 : ℤ) • v) := by
  rw [BFV.phase_encrypt, one_smul, map_add]

/-! ### 1. 1-Round Collective Public-Key Encryption (`DKG`) -/

/-- Probabilistic BFV (`η = 1`) decoding-error game under a 1-round collective public key (`DKG`):
draws common mask `a`, party secrets `s`, party public-key errors `e`, ephemeral secret `u`, and
encryption errors `e₀, e₁`; aggregates `collectivePK`, encrypts `m` via `PublicKey.encryptDet 1`,
and returns `true` iff `BFV.decrypt t (castPoly (∑ i, s i))` fails to recover `m`. -/
@[expose] noncomputable def collectivePKBfvDecryptErrorGame {d t q n : ℕ} [NeZero q]
    (secretLaw pkErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
    secretLaw.bind fun s =>
      pkErrLaw.bind fun e =>
        uLaw.bind fun u =>
          e₀Law.bind fun e₀ =>
            e₁Law.map fun e₁ =>
              let pk := collectivePK a fun i =>
                PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e i))
              let ct := PublicKey.encryptDet 1 pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))
              decide (BFV.decrypt t (castPoly (∑ i : Fin n, s i)) ct ≠ m)

/-- Union tail bound for `collectivePKBfvDecryptErrorGame`: when
`2 * (t * PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + (q % t) * (t - 1)) < q`, the
decoding-error probability is at most `(if n = 0 then 0 else δ_s + δ_e + δ_u + δ_e₀) + δ_e₁`.
All `n`-dependent hypotheses are guarded by `n ≠ 0`. -/
theorem succProbability_collectivePKBfvDecryptErrorGame_le {d t q n : ℕ} [NeZero t]
    (B_s B_e B_u B_e' : ℕ)
    (secretLaw pkErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + (q % t) * (t - 1)) < q)
    (δ_s δ_e δ_u δ_e₀ δ_e₁ : ℝ≥0)
    (hs : n ≠ 0 → secretLaw.toOuterMeasure {s | ¬ ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : n ≠ 0 → pkErrLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_e : ℤ)} ≤ δ_e)
    (hu : n ≠ 0 → uLaw.toOuterMeasure {u | ¬ ∀ r, |u.coeffs r| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : n ≠ 0 → e₀Law.toOuterMeasure {e₀ | ¬ ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ)} ≤ δ_e₀)
    (he₁ : e₁Law.toOuterMeasure {e₁ | ¬ ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ)} ≤ δ_e₁) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    Game.succProbability
      (collectivePKBfvDecryptErrorGame (q := q) secretLaw pkErrLaw uLaw e₀Law e₁Law m) ≤
      (if n = 0 then 0 else δ_s + δ_e + δ_u + δ_e₀) + δ_e₁ := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_)
  by_cases hn : n = 0
  · subst hn
    simp only [zero_mul, PublicKey.pkNoiseBound, mul_zero, add_zero, zero_add] at hbudget
    simp only [↓reduceIte, zero_add]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e =>
        PMF.toOuterMeasure_bind_le _ _ _ fun u =>
          PMF.toOuterMeasure_bind_le _ _ _ fun e₀ => ?_
    refine (toOuterMeasure_map_true_le_of_clean _ _ _ fun e₁ he₁_bd => ?_).trans he₁
    have hph : (PublicKey.encryptDet 1
        (collectivePK a fun i : Fin 0 => PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
        (castPoly u) (castPoly e₀) (castPoly e₁)
        (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))).phase
        (castPoly (∑ i : Fin 0, s i)) =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e₁) := by
      simp [Ciphertext.phase, PublicKey.encryptDet, collectivePK, add_comm]
    simp only [BFV.decrypt_correct_of_nat_bound _ _ m e₁ hph he₁_bd hbudget, ne_eq,
      not_true_eq_false, decide_false]
  · simp only [hn, ↓reduceIte, add_assoc]
    refine toOuterMeasure_bind_tail_le _ _ _ _ (hs hn) fun s hs_bd =>
      toOuterMeasure_bind_tail_le _ _ _ _ (he hn) fun e he_bd =>
        toOuterMeasure_bind_tail_le _ _ _ _ (hu hn) fun u hu_bd =>
          toOuterMeasure_bind_tail_le _ _ _ _ (he₀ hn) fun e₀ he₀_bd =>
            (toOuterMeasure_map_true_le_of_clean _ _ _ fun e₁ he₁_bd => ?_).trans he₁
    obtain ⟨hph, hbd⟩ := collectivePK_encrypt_phase_and_noise_le 1 a s e u e₀ e₁
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) _ (fun _ => rfl)
      hs_bd he_bd hu_bd he₀_bd he₁_bd
    rw [Nat.cast_one, one_smul, add_comm, ← map_add] at hph
    simp only [BFV.decrypt_correct_of_nat_bound _ _ m _ hph hbd hbudget, ne_eq, not_true_eq_false,
      decide_false]

/-- Sub-Gaussian specialization for `collectivePKBfvDecryptErrorGame`: independent finite
sub-Gaussian coefficient laws over distinct carriers yield an explicit exponential tail bound,
with all `n`-dependent premises and terms guarded on `n ≠ 0`. -/
theorem succProbability_collectivePKBfvDecryptErrorGame_le_of_subgaussian
    {d t q n : ℕ} [NeZero t] {Ω_s Ω_e Ω_u Ω_e₀ Ω_e₁ : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    (B_s B_e B_u B_e' : ℕ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : n ≠ 0 → ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (μ_e : Fin n × Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (hsub_e : n ≠ 0 → ∀ p, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e p).toMeasure)
    (μ_u : Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (hsub_u : n ≠ 0 → ∀ r, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u r).toMeasure)
    (μ_e₀ : Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (hsub_e₀ : n ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ r).toMeasure)
    (μ_e₁ : Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (hsub_e₁ : ∀ r, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ r).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    Game.succProbability (collectivePKBfvDecryptErrorGame (q := q)
        ((PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun r => val_s (ω (i, r)))
        ((PMF.pi μ_e).map fun ω i => Negacyclic.ofCoeffs fun r => val_e (ω (i, r)))
        ((PMF.pi μ_u).map fun ω => Negacyclic.ofCoeffs fun r => val_u (ω r))
        ((PMF.pi μ_e₀).map fun ω => Negacyclic.ofCoeffs fun r => val_e₀ (ω r))
        ((PMF.pi μ_e₁).map fun ω => Negacyclic.ofCoeffs fun r => val_e₁ (ω r)) m) ≤
      (if n = 0 then 0 else
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) :=
  succProbability_collectivePKBfvDecryptErrorGame_le B_s B_e B_u B_e' _ _ _ _ _ m hbudget
    _ _ _ _ _
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hn))
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hn))
    (fun hn => toOuterMeasure_polyOfCoeffLaw_le μ_u val_u σ_u B_u (hsub_u hn))
    (fun hn => toOuterMeasure_polyOfCoeffLaw_le μ_e₀ val_e₀ σ_e₀ B_e' (hsub_e₀ hn))
    (toOuterMeasure_polyOfCoeffLaw_le μ_e₁ val_e₁ σ_e₁ B_e' hsub_e₁)

/-- Exact `= 1` noise-overflow sharpness for `collectivePKBfvDecryptErrorGame`: shifting `e₁Law`
by `(BFV.delta q t : ℤ) • BFV.plainLift 1` forces every supported execution to decrypt to
`m + 1 ≠ m` when `1 < t`, `[NeZero d]`, and the shifted BFV budget
`2 * (t * PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + (q % t) * t) < q` holds. -/
theorem succProbability_collectivePKBfvDecryptErrorGame_shift_eq_one {d t q n : ℕ} [NeZero d]
    (ht : 1 < t) (B_s B_e B_u B_e' : ℕ)
    (secretLaw pkErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' + (q % t) * t) < q)
    (hs : n ≠ 0 → ∀ s ∈ secretLaw.support, ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : n ≠ 0 → ∀ e ∈ pkErrLaw.support, ∀ i r, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : n ≠ 0 → ∀ u ∈ uLaw.support, ∀ r, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : n ≠ 0 → ∀ e₀ ∈ e₀Law.support, ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ e₁ ∈ e₁Law.support, ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    Game.succProbability (collectivePKBfvDecryptErrorGame (q := q) secretLaw pkErrLaw uLaw e₀Law
        (e₁Law.map (· + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d))) m) =
      1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_eq_one_iff.mpr
    (PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun s hs_s =>
        PMF.bind_eq_pure_of_forall_mem_support fun e he_s =>
          PMF.bind_eq_pure_of_forall_mem_support fun u hu_s =>
            PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀_s =>
              PMF.map_eq_pure_iff.mpr fun e₁' he₁' => ?_)
  obtain ⟨e₁, he₁_s, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he₁'
  refine decide_eq_true ?_
  by_cases hn : n = 0
  · subst hn
    simp only [zero_mul, PublicKey.pkNoiseBound, mul_zero, add_zero, zero_add] at hbudget
    refine bfvDecrypt_shift_ne ht _ _ m e₁ ?_ (he₁ e₁ he₁_s) hbudget
    simp [Ciphertext.phase, PublicKey.encryptDet, collectivePK, smul_add, add_comm, add_left_comm]
  · obtain ⟨hph, hbd⟩ := collectivePK_encrypt_phase_and_noise_le 1 a s e u e₀ e₁
      (castPoly ((BFV.delta q t : ℤ) •
        (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d)))) _
      (fun _ => rfl) (hs hn s hs_s) (he hn e he_s) (hu hn u hu_s) (he₀ hn e₀ he₀_s)
      (he₁ e₁ he₁_s)
    have hct : PublicKey.encryptDet 1
        (collectivePK a fun i => PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
        (castPoly u) (castPoly e₀)
        (castPoly (e₁ + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d)))
        (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) =
      PublicKey.encryptDet 1
        (collectivePK a fun i => PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e i)))
        (castPoly u) (castPoly e₀) (castPoly e₁)
        (castPoly ((BFV.delta q t : ℤ) •
          (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d)))) := by
      ext
      · rfl
      · simp only [PublicKey.encryptDet, Nat.cast_one, one_smul, smul_add, map_add, add_assoc]
        abel_nf
    refine bfvDecrypt_shift_ne ht _ _ m _ ?_ hbd hbudget
    rw [hct, hph, Nat.cast_one, one_smul, add_comm, ← map_add]

/-! ### 2. 1-Round Collective Public-Key Switching (`PCKS`) -/

/-- Probabilistic BFV (`η = 1`) decoding-error game for 1-round collective public-key switching
(`PCKS`): draws arbitrary `ZMod q` source secret shares `s`, fresh BFV mask `a_in` and error `v`,
target public-key mask `a'`, target secret `s'` and error `e'`, and per-party switching randomness
`(u, e₀, e₁)`; switches `BFV.encrypt t (∑ s_i) a_in v m` to `pk'` via `pcksShare 1` and
`pcksCombine`, returning `true` iff `BFV.decrypt t (castPoly s')` fails to recover `m`. -/
@[expose] noncomputable def pcksBfvDecryptErrorGame {d t q n : ℕ} [NeZero q]
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw s'Law e'Law : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
      vLaw.bind fun v =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a' =>
          s'Law.bind fun s' =>
            e'Law.bind fun e' =>
              uLaw.bind fun u =>
                e₀Law.bind fun e₀ =>
                  e₁Law.map fun e₁ =>
                    let ct := BFV.encrypt t (∑ i : Fin n, s i) a_in v m
                    let pk' := PublicKey.keyGenDet 1 (castPoly s') a' (castPoly e')
                    let ct' := pcksCombine ct fun i =>
                      pcksShare 1 pk' ct (s i) (castPoly (u i))
                        (castPoly (e₀ i)) (castPoly (e₁ i))
                    decide (BFV.decrypt t (castPoly s') ct' ≠ m)

/-- Union tail bound for `pcksBfvDecryptErrorGame`: when
`2 * (t * (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e) + (q % t) * (t - 1)) < q`, the
decoding-error probability is at most
`δ_v + if n = 0 then 0 else δ_s' + δ_e' + δ_u + δ_e₀ + δ_e₁`. All `n`-dependent hypotheses are
guarded by `n ≠ 0`. -/
theorem succProbability_pcksBfvDecryptErrorGame_le {d t q n : ℕ} [NeZero t]
    (B_v B_s' B_e' B_u B_e : ℕ)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw s'Law e'Law : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e) +
        (q % t) * (t - 1)) < q)
    (δ_v δ_s' δ_e' δ_u δ_e₀ δ_e₁ : ℝ≥0)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_v)
    (hs' : n ≠ 0 → s'Law.toOuterMeasure {s' | ¬ ∀ r, |s'.coeffs r| ≤ (B_s' : ℤ)} ≤ δ_s')
    (he' : n ≠ 0 → e'Law.toOuterMeasure {e' | ¬ ∀ r, |e'.coeffs r| ≤ (B_e' : ℤ)} ≤ δ_e')
    (hu : n ≠ 0 → uLaw.toOuterMeasure {u | ¬ ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : n ≠ 0 → e₀Law.toOuterMeasure {e₀ | ¬ ∀ i r, |(e₀ i).coeffs r| ≤ (B_e : ℤ)} ≤ δ_e₀)
    (he₁ : n ≠ 0 → e₁Law.toOuterMeasure {e₁ | ¬ ∀ i r, |(e₁ i).coeffs r| ≤ (B_e : ℤ)} ≤ δ_e₁) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (pcksBfvDecryptErrorGame (q := q) sLaw vLaw s'Law e'Law uLaw e₀Law e₁Law m).succProbability ≤
      δ_v + if n = 0 then 0 else δ_s' + δ_e' + δ_u + δ_e₀ + δ_e₁ := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_bind_le_of_support _ _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun a_in _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, add_zero, zero_mul] at hbudget ⊢
    refine (toOuterMeasure_bind_tail_le (err := 0) _ _ _ _ hv fun v hv_bd =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a' =>
        PMF.toOuterMeasure_bind_le _ _ _ fun s' =>
          PMF.toOuterMeasure_bind_le _ _ _ fun e' =>
            PMF.toOuterMeasure_bind_le _ _ _ fun u =>
              PMF.toOuterMeasure_bind_le _ _ _ fun e₀ =>
                (toOuterMeasure_map_true_le_of_clean _ (fun _ => True) _ fun e₁ _ => ?_).trans_eq
                  (by simp)).trans_eq (by rw [add_zero])
    have hph : (pcksCombine (BFV.encrypt t (∑ i : Fin 0, s i) a_in v m) fun i : Fin 0 =>
        pcksShare 1 (PublicKey.keyGenDet 1 (castPoly s') a' (castPoly e'))
          (BFV.encrypt t (∑ i : Fin 0, s i) a_in v m) (s i)
          (castPoly (u i)) (castPoly (e₀ i)) (castPoly (e₁ i))).phase (castPoly s') =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + v) := by
      simp [pcksCombine, Ciphertext.phase, BFV.encrypt]
    simp only [BFV.decrypt_correct_of_nat_bound _ _ m v hph hv_bd hbudget, ne_eq, not_true_eq_false,
      decide_false]
  · simp only [hn, ↓reduceIte, add_assoc]
    refine toOuterMeasure_bind_tail_le _ _ _ _ hv fun v hv_bd =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a' =>
        toOuterMeasure_bind_tail_le _ _ _ _ (hs' hn) fun s' hs'_bd =>
          toOuterMeasure_bind_tail_le _ _ _ _ (he' hn) fun e' he'_bd =>
            toOuterMeasure_bind_tail_le _ _ _ _ (hu hn) fun u hu_bd =>
              toOuterMeasure_bind_tail_le _ _ _ _ (he₀ hn) fun e₀ he₀_bd =>
                (toOuterMeasure_map_true_le_of_clean _ _ _ fun e₁ he₁_bd => ?_).trans (he₁ hn)
    obtain ⟨hph, hbd⟩ := pcks_phase_and_noise_le 1 _ _ a' s' e' v s u e₀ e₁ _ _ rfl
      (fun _ => rfl) (phase_bfvEncrypt_scaled (∑ i, s i) a_in v m) hv_bd hs'_bd he'_bd hu_bd
      he₀_bd he₁_bd
    rw [Nat.cast_one, one_smul, ← map_add] at hph
    simp only [BFV.decrypt_correct_of_nat_bound _ _ m _ hph hbd hbudget, ne_eq, not_true_eq_false,
      decide_false]

/-- Sub-Gaussian specialization for `pcksBfvDecryptErrorGame`: independent finite sub-Gaussian
coefficient laws over distinct carriers yield an explicit exponential tail bound, with all
`n`-dependent premises and terms guarded on `n ≠ 0`. -/
theorem succProbability_pcksBfvDecryptErrorGame_le_of_subgaussian
    {d t q n : ℕ} [NeZero t] {Ω_v Ω_s' Ω_e' Ω_u Ω_e₀ Ω_e₁ : Type*}
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_s'] [MeasurableSpace Ω_s'] [MeasurableSingletonClass Ω_s']
    [Finite Ω_e'] [MeasurableSpace Ω_e'] [MeasurableSingletonClass Ω_e']
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    (B_v B_s' B_e' B_u B_e : ℕ)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (μ_v : Fin d → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (hsub_v : ∀ r, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v r).toMeasure)
    (μ_s' : Fin d → PMF Ω_s') (val_s' : Ω_s' → ℤ) (σ_s' : ℝ≥0)
    (hsub_s' : n ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_s' x : ℝ)) (σ_s' ^ 2) (μ_s' r).toMeasure)
    (μ_e' : Fin d → PMF Ω_e') (val_e' : Ω_e' → ℤ) (σ_e' : ℝ≥0)
    (hsub_e' : n ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_e' x : ℝ)) (σ_e' ^ 2) (μ_e' r).toMeasure)
    (μ_u : Fin n × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (hsub_u : n ≠ 0 → ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (μ_e₀ : Fin n × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (hsub_e₀ : n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (μ_e₁ : Fin n × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (hsub_e₁ : n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e) +
        (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    Game.succProbability (pcksBfvDecryptErrorGame (q := q) sLaw
        ((PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun r => val_v (ω r))
        ((PMF.pi μ_s').map fun ω => Negacyclic.ofCoeffs fun r => val_s' (ω r))
        ((PMF.pi μ_e').map fun ω => Negacyclic.ofCoeffs fun r => val_e' (ω r))
        ((PMF.pi μ_u).map fun ω i => Negacyclic.ofCoeffs fun r => val_u (ω (i, r)))
        ((PMF.pi μ_e₀).map fun ω i => Negacyclic.ofCoeffs fun r => val_e₀ (ω (i, r)))
        ((PMF.pi μ_e₁).map fun ω i => Negacyclic.ofCoeffs fun r => val_e₁ (ω (i, r))) m) ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
      if n = 0 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s' : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e' : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) :=
  succProbability_pcksBfvDecryptErrorGame_le B_v B_s' B_e' B_u B_e sLaw _ _ _ _ _ _ m hbudget
    _ _ _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hn => toOuterMeasure_polyOfCoeffLaw_le μ_s' val_s' σ_s' B_s' (hsub_s' hn))
    (fun hn => toOuterMeasure_polyOfCoeffLaw_le μ_e' val_e' σ_e' B_e' (hsub_e' hn))
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_u val_u σ_u B_u (hsub_u hn))
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_e₀ val_e₀ σ_e₀ B_e (hsub_e₀ hn))
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_e₁ val_e₁ σ_e₁ B_e (hsub_e₁ hn))

/-- Exact `= 1` noise-overflow sharpness for `pcksBfvDecryptErrorGame`: shifting `vLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift 1` forces every supported execution to decrypt to
`m + 1 ≠ m` when `1 < t`, `[NeZero d]`, and the shifted BFV budget
`2 * (t * (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e) + (q % t) * t) < q` holds. -/
theorem succProbability_pcksBfvDecryptErrorGame_shift_eq_one {d t q n : ℕ} [NeZero d]
    (ht : 1 < t) (B_v B_s' B_e' B_u B_e : ℕ)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw s'Law e'Law : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget :
      2 * (t * (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e) + (q % t) * t) < q)
    (hv : ∀ v ∈ vLaw.support, ∀ r, |v.coeffs r| ≤ (B_v : ℤ))
    (hs' : n ≠ 0 → ∀ s' ∈ s'Law.support, ∀ r, |s'.coeffs r| ≤ (B_s' : ℤ))
    (he' : n ≠ 0 → ∀ e' ∈ e'Law.support, ∀ r, |e'.coeffs r| ≤ (B_e' : ℤ))
    (hu : n ≠ 0 → ∀ u ∈ uLaw.support, ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he₀ : n ≠ 0 → ∀ e₀ ∈ e₀Law.support, ∀ i r, |(e₀ i).coeffs r| ≤ (B_e : ℤ))
    (he₁ : n ≠ 0 → ∀ e₁ ∈ e₁Law.support, ∀ i r, |(e₁ i).coeffs r| ≤ (B_e : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (pcksBfvDecryptErrorGame (q := q) sLaw
        (vLaw.map (· + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d)))
        s'Law e'Law uLaw e₀Law e₁Law m).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_eq_one_iff.mpr
    (PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a_in _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun v' hv' =>
          PMF.bind_eq_pure_of_forall_mem_support fun a' _ =>
            PMF.bind_eq_pure_of_forall_mem_support fun s' hs'_s =>
              PMF.bind_eq_pure_of_forall_mem_support fun e' he'_s =>
                PMF.bind_eq_pure_of_forall_mem_support fun u hu_s =>
                  PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀_s =>
                    PMF.map_eq_pure_iff.mpr fun e₁ he₁_s => ?_)
  obtain ⟨v, hv_s, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv'
  refine decide_eq_true ?_
  by_cases hn : n = 0
  · subst hn
    simp only [zero_mul, add_zero] at hbudget
    refine bfvDecrypt_shift_ne ht _ _ m v ?_ (hv v hv_s) hbudget
    simp [pcksCombine, Ciphertext.phase, BFV.encrypt, smul_add, add_comm, add_left_comm]
  · obtain ⟨hph, hbd⟩ := pcks_phase_and_noise_le 1 _
      (BFV.encrypt t (∑ i : Fin n, s i) a_in
        (v + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d)) m)
      a' s' e' v s u e₀ e₁
      (castPoly ((BFV.delta q t : ℤ) •
        (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d))))
      _ rfl (fun _ => rfl)
      (by
        rw [BFV.phase_encrypt, smul_add, Nat.cast_one, one_smul, map_add, map_add, map_add]
        ac_rfl)
      (hv v hv_s) (hs' hn s' hs'_s) (he' hn e' he'_s) (hu hn u hu_s) (he₀ hn e₀ he₀_s)
      (he₁ hn e₁ he₁_s)
    refine bfvDecrypt_shift_ne ht _ _ m _ ?_ hbd hbudget
    simpa only [Nat.cast_one, one_smul, map_add] using hph

/-! ### 3. 1-Round Collective Secret-to-Secret Key Switching (`CKS`) -/

/-- Probabilistic BFV (`η = 1`) decoding-error game for 1-round collective secret-to-secret key
switching (`CKS`): draws arbitrary `ZMod q` source and target secret shares `(s, s')`, fresh BFV
mask `a_in` and error `v`, and per-party smudging polynomials `e_sm`; switches
`BFV.encrypt t (∑ s_i) a_in v m` to `∑ s'_i` via `cksShare 1` and `cksCombine`, returning `true`
iff `BFV.decrypt t (∑ s'_i)` fails to recover `m`. -/
@[expose] noncomputable def cksBfvDecryptErrorGame {d t q n : ℕ} [NeZero q]
    (sLaw s'Law : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  sLaw.bind fun s =>
    s'Law.bind fun s' =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
        vLaw.bind fun v =>
          smudgLaw.map fun e_sm =>
            let ct := BFV.encrypt t (∑ i : Fin n, s i) a_in v m
            let ct' := cksCombine ct fun i => cksShare 1 ct (s i) (s' i) (e_sm i)
            decide (BFV.decrypt t (∑ i : Fin n, s' i) ct' ≠ m)

/-- Union tail bound for `cksBfvDecryptErrorGame`: when
`2 * (t * (B_v + n * B_sm) + (q % t) * (t - 1)) < q`, the decoding-error probability is at most
`δ_v + if n = 0 then 0 else δ_sm`. The smudging hypothesis is guarded by `n ≠ 0`. -/
theorem succProbability_cksBfvDecryptErrorGame_le {d t q n : ℕ} [NeZero t]
    (B_v B_sm : ℕ)
    (sLaw s'Law : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + n * B_sm) + (q % t) * (t - 1)) < q)
    (δ_v δ_sm : ℝ≥0)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ r, |v.coeffs r| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : n ≠ 0 → smudgLaw.toOuterMeasure {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (cksBfvDecryptErrorGame (q := q) sLaw s'Law vLaw smudgLaw m).succProbability ≤
      δ_v + if n = 0 then 0 else δ_sm := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_bind_le_of_support _ _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun s' _ =>
      Game.succProbability_bind_le_of_support _ _ fun a_in _ =>
        succProbability_twoTail_le_of_clean vLaw smudgLaw
          (fun v => ∀ r, |v.coeffs r| ≤ (B_v : ℤ))
          (fun e => ∀ i r, |(e i).coeffs r| ≤ (B_sm : ℤ)) _
          (fun v e_sm hv_bd hsm_bd => ?_) hv ?_
  · obtain ⟨hph, hbd⟩ := cks_phase_and_noise_le 1 _ s s' v e_sm _
      (phase_bfvEncrypt_scaled (∑ i, s i) a_in v m) hv_bd hsm_bd
    rw [Nat.cast_one, one_smul, ← map_add] at hph
    simp only [BFV.decrypt_correct_of_nat_bound _ _ m _ hph hbd hbudget, ne_eq, not_true_eq_false,
      decide_false]
  · by_cases hn : n = 0
    · subst hn
      simp [IsEmpty.forall_iff]
    · simpa only [hn, ↓reduceIte] using hsm hn

/-- Sub-Gaussian specialization for `cksBfvDecryptErrorGame`: independent finite sub-Gaussian
coefficient laws over distinct carriers yield an explicit exponential tail bound, with `hsub_sm`
guarded on `n ≠ 0` (the `n * d` smudging term vanishes automatically at `n = 0`). -/
theorem succProbability_cksBfvDecryptErrorGame_le_of_subgaussian
    {d t q n : ℕ} [NeZero t] {Ω_v Ω_sm : Type*}
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (B_v B_sm : ℕ)
    (sLaw s'Law : PMF (Fin n → Negacyclic (ZMod q) d))
    (μ_v : Fin d → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (hsub_v : ∀ r, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v r).toMeasure)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_sm : n ≠ 0 → ∀ p,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + n * B_sm) + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    Game.succProbability (cksBfvDecryptErrorGame (q := q) sLaw s'Law
        ((PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun r => val_v (ω r))
        ((PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun r => val_sm (ω (i, r))) m) ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
      Real.toNNReal (((n * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) := by
  have h := succProbability_cksBfvDecryptErrorGame_le B_v B_sm sLaw s'Law _ _ m hbudget
    (Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))))
    (Real.toNNReal (((n * d : ℕ) : ℝ) *
      (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (fun hn => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_sm val_sm σ_sm B_sm (hsub_sm hn))
  by_cases hn : n = 0
  · subst hn
    simpa only [↓reduceIte, zero_mul, Nat.cast_zero, Real.toNNReal_zero] using h
  · simpa only [hn, ↓reduceIte] using h

/-- Exact `= 1` noise-overflow sharpness for `cksBfvDecryptErrorGame`: shifting `vLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift 1` forces every supported execution to decrypt to
`m + 1 ≠ m` when `1 < t`, `[NeZero d]`, and the shifted BFV budget
`2 * (t * (B_v + n * B_sm) + (q % t) * t) < q` holds. -/
theorem succProbability_cksBfvDecryptErrorGame_shift_eq_one {d t q n : ℕ} [NeZero d]
    (ht : 1 < t) (B_v B_sm : ℕ)
    (sLaw s'Law : PMF (Fin n → Negacyclic (ZMod q) d))
    (vLaw : PMF (Negacyclic ℤ d))
    (smudgLaw : PMF (Fin n → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + n * B_sm) + (q % t) * t) < q)
    (hv : ∀ v ∈ vLaw.support, ∀ r, |v.coeffs r| ≤ (B_v : ℤ))
    (hsm : n ≠ 0 → ∀ e ∈ smudgLaw.support, ∀ i r, |(e i).coeffs r| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (cksBfvDecryptErrorGame (q := q) sLaw s'Law
        (vLaw.map (· + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d)))
        smudgLaw m).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_eq_one_iff.mpr
    (PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun s' _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun a_in _ =>
          PMF.bind_eq_pure_of_forall_mem_support fun v' hv' =>
            PMF.map_eq_pure_iff.mpr fun e_sm hsm_s => ?_)
  obtain ⟨v, hv_s, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv'
  refine decide_eq_true ?_
  obtain ⟨hph, hbd⟩ := cks_phase_and_noise_le 1
    (BFV.encrypt t (∑ i : Fin n, s i) a_in
      (v + (BFV.delta q t : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod t) d)) m)
    s s' v e_sm
    (castPoly ((BFV.delta q t : ℤ) •
      (BFV.plainLift m + BFV.plainLift (1 : Negacyclic (ZMod t) d))))
    (by
      rw [BFV.phase_encrypt, smul_add, Nat.cast_one, one_smul, map_add, map_add, map_add]
      ac_rfl)
    (hv v hv_s) (fun i => hsm (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) e_sm hsm_s i)
  refine bfvDecrypt_shift_ne ht _ _ m _ ?_ hbd hbudget
  simpa only [Nat.cast_one, one_smul, map_add] using hph

/-! ### 4. Concrete Non-Degenerate Witnesses (`n = 2, d = 2, t = 3, q = 4097`) -/

private noncomputable def witCoin : PMF Bool := PMF.uniformOfFintype Bool

private def witVal (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def witPolyLaw : PMF (Negacyclic ℤ 2) :=
  (PMF.pi fun _ : Fin 2 => witCoin).map fun ω => Negacyclic.ofCoeffs fun r => witVal (ω r)

private noncomputable def witFamLaw : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (PMF.pi fun _ : Fin 2 × Fin 2 => witCoin).map fun ω i =>
    Negacyclic.ofCoeffs fun r => witVal (ω (i, r))

private def witMsg : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]

private def witSharesA : Fin 2 → Negacyclic (ZMod 4097) 2 :=
  ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]]

private def witSharesB : Fin 2 → Negacyclic (ZMod 4097) 2 :=
  ![Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]]

private theorem witSub_coin :
    HasSubgaussianMGF (fun x => (witVal x : ℝ)) ((1 : ℝ≥0) ^ 2) witCoin.toMeasure := by
  simpa only [witCoin, witVal, one_pow] using hasSubgaussianMGF_fairBoolCoin

private theorem witPolyLaw_support_le (p : Negacyclic ℤ 2) (hp : p ∈ witPolyLaw.support)
    (r : Fin 2) : |p.coeffs r| ≤ (7 : ℤ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  cases h : ω r <;> simp [witVal, h]

private theorem witFamLaw_support_le (p : Fin 2 → Negacyclic ℤ 2) (hp : p ∈ witFamLaw.support)
    (i r : Fin 2) : |(p i).coeffs r| ≤ (7 : ℤ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  cases h : ω (i, r) <;> simp [witVal, h]

private theorem witTail_lt_one (c : ℕ) (hc : (2 : ℝ) * c ≤ 289) :
    ((c : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have h16 : (17 : ℝ) < Real.exp 16 := by linarith [Real.add_one_lt_exp (x := 16) (by norm_num)]
  have h32 : (289 : ℝ) < Real.exp 32 := by
    have hmul : (17 : ℝ) * 17 < Real.exp 16 * Real.exp 16 := by nlinarith
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have harg : -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -32 := by norm_num
  rw [harg, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 32 := Real.exp_pos 32
  rw [show (c : ℝ) * (2 * (Real.exp 32)⁻¹) = (2 * c) / Real.exp 32 by ring,
    div_lt_one hpos]
  linarith

private theorem coe_witTerm (k : ℕ) (x : ℝ) :
    ((Real.toNNReal ((k : ℝ) * (2 * Real.exp x))) : ℝ) = (k : ℝ) * (2 * Real.exp x) :=
  Real.coe_toNNReal _ (by positivity)

-- Witness 1 (DKG, `< 1`): `n = 2, d = 2, t = 3, q = 4097` (`q % t = 2`), fair `±1` coins.
private example :
    (collectivePKBfvDecryptErrorGame (q := 4097) witFamLaw witFamLaw witPolyLaw witPolyLaw
      witPolyLaw witMsg).succProbability < 1 := by
  have h := succProbability_collectivePKBfvDecryptErrorGame_le_of_subgaussian (q := 4097) (n := 2)
    7 7 7 7 _ witVal 1 (fun _ _ => witSub_coin) _ witVal 1 (fun _ _ => witSub_coin)
    _ witVal 1 (fun _ _ => witSub_coin) _ witVal 1 (fun _ _ => witSub_coin)
    _ witVal 1 (fun _ => witSub_coin) witMsg (by decide)
  refine lt_of_le_of_lt h ?_
  rw [← NNReal.coe_lt_coe]
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, NNReal.coe_add, NNReal.coe_one, coe_witTerm]
  have hlt := witTail_lt_one 14 (by norm_num)
  push_cast at hlt ⊢
  linarith

-- Witness 2 (DKG, `= 1`): genuine noise-overflow failure with carry at `witMsg = ![2, 1]`.
private example :
    (collectivePKBfvDecryptErrorGame (q := 4097) witFamLaw witFamLaw witPolyLaw witPolyLaw
      (witPolyLaw.map (· + (BFV.delta 4097 3 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 3) 2)))
      witMsg).succProbability = 1 :=
  succProbability_collectivePKBfvDecryptErrorGame_shift_eq_one (q := 4097) (by decide) 7 7 7 7
    witFamLaw witFamLaw witPolyLaw witPolyLaw witPolyLaw witMsg (by decide)
    (fun _ => witFamLaw_support_le) (fun _ => witFamLaw_support_le)
    (fun _ => witPolyLaw_support_le) (fun _ => witPolyLaw_support_le) witPolyLaw_support_le

-- Witness 3 (PCKS, `< 1`): distinct nonzero source shares `witSharesA`, fair `±1` coins.
private example :
    witSharesA 0 ≠ witSharesA 1 ∧
      (pcksBfvDecryptErrorGame (q := 4097) (PMF.pure witSharesA) witPolyLaw witPolyLaw witPolyLaw
        witFamLaw witFamLaw witFamLaw witMsg).succProbability < 1 := by
  refine ⟨by decide, ?_⟩
  have h := succProbability_pcksBfvDecryptErrorGame_le_of_subgaussian (q := 4097) (n := 2)
    7 7 7 7 7 (PMF.pure witSharesA) _ witVal 1 (fun _ => witSub_coin)
    _ witVal 1 (fun _ _ => witSub_coin) _ witVal 1 (fun _ _ => witSub_coin)
    _ witVal 1 (fun _ _ => witSub_coin) _ witVal 1 (fun _ _ => witSub_coin)
    _ witVal 1 (fun _ _ => witSub_coin) witMsg (by decide)
  refine lt_of_le_of_lt h ?_
  rw [← NNReal.coe_lt_coe]
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, NNReal.coe_add, NNReal.coe_one, coe_witTerm]
  have hlt := witTail_lt_one 18 (by norm_num)
  push_cast at hlt ⊢
  linarith

-- Witness 4 (PCKS, `= 1`): genuine noise-overflow failure with carry at `witMsg = ![2, 1]`.
private example :
    (pcksBfvDecryptErrorGame (q := 4097) (PMF.pure witSharesA)
      (witPolyLaw.map (· + (BFV.delta 4097 3 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 3) 2)))
      witPolyLaw witPolyLaw witFamLaw witFamLaw witFamLaw witMsg).succProbability = 1 :=
  succProbability_pcksBfvDecryptErrorGame_shift_eq_one (q := 4097) (by decide) 7 7 7 7 7
    (PMF.pure witSharesA) witPolyLaw witPolyLaw witPolyLaw witFamLaw witFamLaw witFamLaw
    witMsg (by decide) witPolyLaw_support_le (fun _ => witPolyLaw_support_le)
    (fun _ => witPolyLaw_support_le) (fun _ => witFamLaw_support_le)
    (fun _ => witFamLaw_support_le) (fun _ => witFamLaw_support_le)

-- Witness 5 (CKS, `< 1`): distinct nonzero source/target shares `witSharesA` / `witSharesB`.
private example :
    witSharesA 0 ≠ witSharesA 1 ∧ witSharesB 0 ≠ witSharesB 1 ∧
      (cksBfvDecryptErrorGame (q := 4097) (PMF.pure witSharesA) (PMF.pure witSharesB)
        witPolyLaw witFamLaw witMsg).succProbability < 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h := succProbability_cksBfvDecryptErrorGame_le_of_subgaussian (q := 4097) (n := 2)
    7 7 (PMF.pure witSharesA) (PMF.pure witSharesB) _ witVal 1 (fun _ => witSub_coin)
    _ witVal 1 (fun _ _ => witSub_coin) witMsg (by decide)
  refine lt_of_le_of_lt h ?_
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, coe_witTerm]
  have hlt := witTail_lt_one 6 (by norm_num)
  push_cast at hlt ⊢
  linarith

-- Witness 6 (CKS, `= 1`): genuine noise-overflow failure with carry at `witMsg = ![2, 1]`.
private example :
    (cksBfvDecryptErrorGame (q := 4097) (PMF.pure witSharesA) (PMF.pure witSharesB)
      (witPolyLaw.map (· + (BFV.delta 4097 3 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 3) 2)))
      witFamLaw witMsg).succProbability = 1 :=
  succProbability_cksBfvDecryptErrorGame_shift_eq_one (q := 4097) (by decide) 7 7
    (PMF.pure witSharesA) (PMF.pure witSharesB) witPolyLaw witFamLaw witMsg (by decide)
    witPolyLaw_support_le (fun _ => witFamLaw_support_le)

end Cslib.Crypto.RLWE.ThresholdFHE
