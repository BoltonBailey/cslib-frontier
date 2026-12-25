/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Key BGV Modulus Switching and Leveled Circuit Evaluation

Formalizes residue-preserving modulus switching, conditional `L`-level arithmetic circuit
evaluation, 1-round smudged decryption, and single-honest-party smudging simulation for `n`-party
multi-key Brakerski–Gentry–Vaikuntanathan (BGV) over `Negacyclic (ZMod q) d`, stacked on
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic` (`MKCiphertext`, `MKRelinKey`,
`IsMKRelinKey`, `mkRelin`, `bgvMul`, `mkPartial`, `bgvDecrypt`, `mkPartial_closeTo_singleHonest`)
and `CslibFrontier.Crypto.Computational.RLWE.BGV` (`roundCongruentPoly`,
`modSwitch_phase_and_noise_int_fin`, `LeveledParams`, `Circuit`, `Circuit.noiseBoundWith`,
`Circuit.SatisfiesChainWith`). Background: [BrakerskiGentryVaikuntanathan2014],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], and
[BonehGennaroGoldfederJainKimRasmussenSahai2018].

1. **Multi-key BGV modulus switching** (`mkBGVModSwitch`, `mkBGVModSwitch_phase_and_noise_int`,
   `mkBGVModSwitch_phase_and_noise_le`, `mkBGVDecrypt_modSwitch`,
   `mkBGVModSwitch_partial_closeTo_singleHonest`): lifts each mask and the body via
   `centerLiftPoly` (mapping into `(-q/2, q/2]` for `q > 0` and equal to the identity at `q = 0`),
   applies `BGV.roundCongruentPoly t q q'`, preserves residues modulo `t` when `q' ≡ q [MOD t]`,
   and bounds the switched noise by `(q' / q) * |v_i| + (t / 2) * (1 + n * d * B_s)`.
2. **Conditional `L`-level multi-key BGV circuit evaluation** (`mkBGVRelinNoise`,
   `ValidMKRelinKeys`, `ValidMKFreshInputs`, `mkBGVEvalCt`, `mkBGVNoiseBound`,
   `mkBGVSatisfiesChain`, `mkBGVEval_phase_and_noise_le`, `mkBGVNoiseBound_le_of_chain`,
   `mkBGVLeveledEval_correct_of_chain`, `mkBGVEval_partial_closeTo_singleHonest`): evaluates
   `BGV.Circuit d t L ℓ` over `n`-party ciphertexts, tracks recursive noise via
   `BGV.Circuit.noiseBoundWith`, proves 1-round smudged decryption recovery at level `0` under the
   chain invariant `mkBGVSatisfiesChain`, and connects post-evaluation phases to single-honest-party
   smudging simulation (`CloseTo` with direct `ℝ≥0` distance).

## Scope

All bounds are deterministic worst-case `ℓ_∞` bounds on integer secrets `s : Fin n → Negacyclic ℤ d`
for an already level-indexed circuit `c : BGV.Circuit d t L ℓ` under caller-supplied parameter,
relinearization-key, input, fan-in, and chain-invariant hypotheses. Single-honest-party statistical
simulation (`mkBGVModSwitch_partial_closeTo_singleHonest`, `mkBGVEval_partial_closeTo_singleHonest`)
covers `n - 1` corrupt parties via `mkPartial_closeTo_singleHonest` at `η = t` using the canonical
unsigned lift `BFV.plainLift` of the plaintext modulo `t`. RNS/NTT execution, parameter or
key-generation families, multi-honest-party simulation, bootstrapping, and computational RLWE or
circular security are outside scope. Contrast with
`CslibFrontier/Crypto/Computational/RLWE/BGV.lean` (single-key BGV modulus switching, leveled
evaluation, and fixed-message confidentiality),
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean` (single-level multi-key `bgvMul`,
`bgvDecrypt_correct`, and `mkPartial_closeTo_singleHonest`),
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFV.lean` (multi-key BFV rescaled tensor
multiplication), and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean` (multi-query multi-key
proper-coalition combined decryption simulation).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitch`: residue-preserving `n`-party BGV modulus switching.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVRelinNoise`: per-level additive multi-key relinearization noise
  `t * mkRelinNoiseBound ...`.
* `Cslib.Crypto.RLWE.MultiKey.ValidMKRelinKeys`, `Cslib.Crypto.RLWE.MultiKey.ValidMKFreshInputs`:
  per-level `n`-party BGV relinearization-key and level-`L` fresh-input predicates.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCt`: homomorphic `n`-party evaluation of `BGV.Circuit`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVNoiseBound`, `Cslib.Crypto.RLWE.MultiKey.mkBGVSatisfiesChain`:
  recursive worst-case `ℓ_∞` noise bound and level-modulus chain invariant via
  `BGV.Circuit.noiseBoundWith` and `BGV.Circuit.SatisfiesChainWith`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitch_phase_and_noise_int`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVDecrypt_modSwitch`: integer and real phase-noise shrinkage and
  1-round smudged decryption correctness after `mkBGVModSwitch`.
* `Cslib.Crypto.RLWE.MultiKey.exists_bgv_quot_real`: extracts a bounded `t`-scaled integer error
  quotient from an integer phase lifting `m` modulo `t` (including `t = 0`).
* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitch_partial_closeTo_singleHonest`: unconditional
  single-honest-party smudging simulation after `mkBGVModSwitch`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEval_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVNoiseBound_le_of_chain`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVLeveledEval_correct_of_chain`: inductive multi-key leveled
  circuit invariant, chain-invariant bound, and level-`0` 1-round smudged decryption correctness.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEval_partial_closeTo_singleHonest`: unconditional
  single-honest-party smudging simulation for evaluated multi-key BGV circuits.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT
  2012, Lecture Notes in Computer Science, vol. 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology -- CRYPTO
  2018, Lecture Notes in Computer Science, vol. 10991, pp. 565–596, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal

/-! ### 1. Multi-Key BGV Modulus Switching -/

/-- Multi-key BGV modulus switching: lifts each mask polynomial and the body via `centerLiftPoly`
(mapping into `(-q/2, q/2]` for `q > 0`, and equal to the identity at `q = 0`), rounds each
coefficient to the nearest integer congruent modulo `t` to `(q' / q) * x`, and reduces mod `q'`. -/
@[expose] def mkBGVModSwitch {n d : ℕ} (t q q' : ℕ) (ct : MKCiphertext n d q) :
    MKCiphertext n d q' where
  masks := fun j =>
    castPoly (q := q') (BGV.roundCongruentPoly t q q' (centerLiftPoly (ct.masks j)))
  body := castPoly (q := q') (BGV.roundCongruentPoly t q q' (centerLiftPoly ct.body))

/-- Pure-integer multi-key BGV modulus-switching phase identity, mod-`t` residue preservation, and
scaled integer noise upper bound
`2 * q * |v'.coeffs p| ≤ 2 * q' * |v.coeffs p| + q * t * (1 + n * d * B_s)`. -/
theorem mkBGVModSwitch_phase_and_noise_int {n d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ j p, |(s j).coeffs p| ≤ B_s)
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (fun j => castPoly (q := q) (s j)) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (mkBGVModSwitch t q q' ct).phase (fun j => castPoly (q := q') (s j)) =
        castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ p : Fin d,
        2 * (q : ℤ) * |v'.coeffs p| ≤
          2 * (q' : ℤ) * |v.coeffs p| +
            (q : ℤ) * (t : ℤ) * (1 + (n : ℤ) * (d : ℤ) * (B_s : ℤ)) :=
  BGV.modSwitch_phase_and_noise_int_fin ht hq hmod s hs ct.masks ct.body v hphase

/-- Real-valued multi-key BGV modulus-switching phase preservation and noise upper bound
`|(v'.coeffs p : ℝ)| ≤ (q' / q) * |(v.coeffs p : ℝ)| + (t / 2) * (1 + n * d * B_s)`. -/
theorem mkBGVModSwitch_phase_and_noise_le {n d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ j p, |(s j).coeffs p| ≤ B_s)
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (fun j => castPoly (q := q) (s j)) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (mkBGVModSwitch t q q' ct).phase (fun j => castPoly (q := q') (s j)) =
        castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ p : Fin d,
        |(v'.coeffs p : ℝ)| ≤
          ((q' : ℝ) / (q : ℝ)) * |(v.coeffs p : ℝ)| +
            ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨v', hph', hcast', hint⟩ := mkBGVModSwitch_phase_and_noise_int ht hq hmod s hs ct v hphase
  exact ⟨v', hph', hcast', fun p => by
    simpa only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] using
      BGV.modSwitch_real_bound_of_int hq (hint p)⟩

private theorem bgvDecrypt_of_real_bound {n d t q B_sm : ℕ} {B_v : ℝ}
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p, |(v.coeffs p : ℝ)| ≤ B_v) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hdec : 2 * (B_v + (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q : ℝ)) :
    bgvDecrypt t ct (fun i => mkPartial t ct i (s i) (e_sm i)) = m := by
  refine BGV.decrypt_of_phase 0 _ (v - (t : ℤ) • ∑ i, e_sm i) m
    (by rw [Ciphertext.phase, mul_zero, sub_zero, mkCombine_eq, hphase, ← map_sub])
    (by rw [map_sub, hmod, castPoly_smul_self, sub_zero]) fun p => ?_
  have hsum : |(∑ i, e_sm i).coeffs p| ≤ (n : ℤ) * B_sm := by
    simpa [Finset.sum_const] using
      Negacyclic.abs_sum_coeffs_le Finset.univ e_sm p fun i _ => hsm i p
  have hts : |((t : ℤ) • ∑ i, e_sm i).coeffs p| ≤ (t : ℤ) * (n : ℤ) * B_sm := by
    have hmul := mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg t)
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      Int.abs_natCast, mul_assoc] using hmul
  have hsm_r : |(((t : ℤ) • ∑ i, e_sm i).coeffs p : ℝ)| ≤ (t : ℝ) * (n : ℝ) * (B_sm : ℝ) := by
    exact_mod_cast hts
  have htri : |((v - (t : ℤ) • ∑ i, e_sm i).coeffs p : ℝ)| ≤
      |(v.coeffs p : ℝ)| + |(((t : ℤ) • ∑ i, e_sm i).coeffs p : ℝ)| := by
    simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub] using
      abs_sub (v.coeffs p : ℝ) (((t : ℤ) • ∑ i, e_sm i).coeffs p : ℝ)
  have hlt : (2 : ℝ) * |((v - (t : ℤ) • ∑ i, e_sm i).coeffs p : ℝ)| < (q : ℝ) := by
    linarith [hv p]
  exact_mod_cast hlt

/-- Extracts a bounded `t`-scaled integer error quotient `e_v` from an integer phase `v` lifting
`m` modulo `t`: `v = BFV.plainLift m + (t : ℤ) • e_v` and `|e_v.coeffs p| ≤ B_e`, assuming
`|v.coeffs p| ≤ B_v` and `B_v + (t - 1) ≤ t * B_e` (including `t = 0`, where `B_v ≤ 0` forces
`v = 0`, `m = 0`, and `e_v = 0`). -/
theorem exists_bgv_quot_real {d t B_e : ℕ} {B_v : ℝ}
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p : Fin d, |(v.coeffs p : ℝ)| ≤ B_v)
    (hBe : B_v + ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) * (B_e : ℝ)) :
    ∃ e_v : Negacyclic ℤ d,
      v = BFV.plainLift m + (t : ℤ) • e_v ∧ ∀ p : Fin d, |e_v.coeffs p| ≤ (B_e : ℤ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hv0 : v = 0 := by
      ext p
      simp only [Nat.cast_zero, zero_mul, Nat.zero_sub, add_zero] at hBe
      exact Int.cast_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hv p).trans hBe) (abs_nonneg _)))
    subst hv0
    subst hmod
    refine ⟨0, ?_, fun _ => by simp⟩
    ext p
    simp [BFV.plainLift, map_zero]
  · have : NeZero t := ⟨ht.ne'⟩
    obtain ⟨e_v, he_v⟩ := exists_quot_of_castPoly_eq t v (BFV.plainLift m)
      (hmod.trans (BFV.castPoly_plainLift m).symm)
    refine ⟨e_v, he_v, fun p => ?_⟩
    have hc : (t : ℝ) * (e_v.coeffs p : ℝ) = (v.coeffs p : ℝ) - ((BFV.plainLift m).coeffs p : ℝ) :=
      by
        have hp := congrArg (fun x : Negacyclic ℤ d => (x.coeffs p : ℝ)) he_v
        simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hp
        linarith
    have hml : |((BFV.plainLift m).coeffs p : ℝ)| ≤ ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast BFV.abs_plainLift_le m p
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hmul : (t : ℝ) * |(e_v.coeffs p : ℝ)| ≤ (t : ℝ) * (B_e : ℝ) := by
      calc (t : ℝ) * |(e_v.coeffs p : ℝ)|
          = |(t : ℝ) * (e_v.coeffs p : ℝ)| := by rw [abs_mul, abs_of_pos htR]
        _ = |(v.coeffs p : ℝ) - ((BFV.plainLift m).coeffs p : ℝ)| := by rw [hc]
        _ ≤ |(v.coeffs p : ℝ)| + |((BFV.plainLift m).coeffs p : ℝ)| := abs_sub _ _
        _ ≤ (t : ℝ) * (B_e : ℝ) := by linarith [hv p]
    exact_mod_cast le_of_mul_le_mul_left hmul htR

private theorem mkBGV_partial_closeTo_of_phase {n d t q B_sm B_e : ℕ} {B_v : ℝ}
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (h : Fin n)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p, |(v.coeffs p : ℝ)| ≤ B_v)
    (hBe : B_v + ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) * (B_e : ℝ)) :
    CloseTo (mkPartialReal t B_sm ct h (s h))
      (mkPartialSim t B_sm ct (castPoly (BFV.plainLift m)) h fun i _ => s i)
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  obtain ⟨e_v, he_v, he_bd⟩ := exists_bgv_quot_real v m hmod hv hBe
  exact (mkPartial_closeTo_singleHonest t B_sm ct s (castPoly (BFV.plainLift m)) e_v h
    (by rw [hphase, he_v, map_add]) he_bd).mono (le_of_eq (by
      push_cast
      rfl))

/-- 1-round smudged multi-key BGV decryption correctness after `mkBGVModSwitch`: recovers `m`
whenever `2 * (((q' / q) * B_v + (t / 2) * (1 + n * d * B_s)) + t * n * B_sm) < q'`. -/
theorem mkBGVDecrypt_modSwitch {n d t q q' B_s B_sm : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ j p, |(s j).coeffs p| ≤ B_s)
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase (fun j => castPoly (q := q) (s j)) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ p, |(v.coeffs p : ℝ)| ≤ B_v)
    (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hdec : 2 * ((((q' : ℝ) / (q : ℝ)) * B_v +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) +
      (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (q' : ℝ)) :
    let ct' := mkBGVModSwitch t q q' ct
    bgvDecrypt t ct' (fun i => mkPartial t ct' i (castPoly (q := q') (s i)) (e_sm i)) = m := by
  obtain ⟨v', hph', hcast', hbd'⟩ := mkBGVModSwitch_phase_and_noise_le ht hq hmod s hs ct v hphase
  refine bgvDecrypt_of_real_bound (fun i => castPoly (q := q') (s i)) (mkBGVModSwitch t q q' ct)
    v' m e_sm hph' (hcast'.trans hm) (fun p => ?_) hsm hdec
  have h1 := hbd' p
  have h2 := mul_le_mul_of_nonneg_left (hv p) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  linarith

/-- Unconditional single-honest-party smudging simulation after `mkBGVModSwitch`: against `n - 1`
corrupt parties, when `((q' / q) * B_v + (t / 2) * (1 + n * d * B_s)) + (t - 1) ≤ t * B_e`, the
real and simulated partial-decryption distributions of honest party `h` (with target phase
`castPoly (BFV.plainLift m)`) are within `CloseTo` distance `(d * B_e : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkBGVModSwitch_partial_closeTo_singleHonest {n d t q q' B_s B_sm B_e : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ j p, |(s j).coeffs p| ≤ B_s)
    (ct : MKCiphertext n d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (h : Fin n)
    (hphase : ct.phase (fun j => castPoly (q := q) (s j)) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ p, |(v.coeffs p : ℝ)| ≤ B_v)
    (hBe : (((q' : ℝ) / (q : ℝ)) * B_v +
      ((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))) + ((t - 1 : ℕ) : ℝ) ≤
      (t : ℝ) * (B_e : ℝ)) :
    let ct' := mkBGVModSwitch t q q' ct
    CloseTo (mkPartialReal t B_sm ct' h (castPoly (q := q') (s h)))
      (mkPartialSim t B_sm ct' (castPoly (q := q') (BFV.plainLift m)) h
        fun i _ => castPoly (q := q') (s i))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  obtain ⟨v', hph', hcast', hbd'⟩ := mkBGVModSwitch_phase_and_noise_le ht hq hmod s hs ct v hphase
  refine mkBGV_partial_closeTo_of_phase (mkBGVModSwitch t q q' ct)
    (fun i => castPoly (q := q') (s i)) v' m h hph' (hcast'.trans hm) (fun p => ?_) hBe
  have h1 := hbd' p
  have h2 := mul_le_mul_of_nonneg_left (hv p) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  linarith

/-! ### 2. Conditional Leveled Multi-Key BGV Circuit Evaluation -/

/-- Per-level additive multi-key BGV relinearization noise `t * mkRelinNoiseBound ...`. -/
@[expose] def mkBGVRelinNoise {d t L : ℕ} (n : ℕ) (P : BGV.LeveledParams d t L)
    (B_r B_b B_d B_f ℓ : ℕ) : ℕ :=
  t * mkRelinNoiseBound n d (P.b ℓ) (P.ksLen ℓ) P.secretBd B_r B_b B_d B_f

/-- Valid per-level `n`-party BGV relinearization keys (`η = t`) and error/randomness bounds for
all levels `j ≤ L`. -/
@[expose] def ValidMKRelinKeys {n d t L : ℕ} (P : BGV.LeveledParams d t L)
    (B_r B_b B_d B_f : ℕ)
    (a a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (s r : Fin n → Negacyclic ℤ d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (eb ed ef : ∀ j, Fin n → Fin (P.ksLen j) → Negacyclic ℤ d) : Prop :=
  (∀ i p, |(r i).coeffs p| ≤ B_r) ∧
  (∀ j ≤ L, ∀ i, IsMKRelinKey t (P.b j) (a j) (a' j)
    (castPoly (q := P.q j) (s i)) (castPoly (q := P.q j) (r i))
    (rks j i) (eb j i) (ed j i) (ef j i)) ∧
  (∀ j ≤ L, ∀ i k p, |(eb j i k).coeffs p| ≤ B_b) ∧
  (∀ j ≤ L, ∀ i k p, |(ed j i k).coeffs p| ≤ B_d) ∧
  (∀ j ≤ L, ∀ i k p, |(ef j i k).coeffs p| ≤ B_f)

/-- Valid fresh level-`L` multi-key BGV ciphertexts encrypting `inputs` under `s` with `ℓ_∞` phase
noise at most `P.freshBd`. -/
@[expose] def ValidMKFreshInputs {n d t L : ℕ} (P : BGV.LeveledParams d t L)
    (s : Fin n → Negacyclic ℤ d) (inputs : ℕ → Negacyclic (ZMod t) d)
    (cts : ℕ → MKCiphertext n d (P.q L)) : Prop :=
  ∀ idx, ∃ v : Negacyclic ℤ d,
    (cts idx).phase (fun i => castPoly (q := P.q L) (s i)) = castPoly v ∧
    castPoly (q := t) v = inputs idx ∧ ∀ p : Fin d, |v.coeffs p| ≤ P.freshBd

/-- Homomorphic `n`-party multi-key evaluation of a leveled BGV circuit `c : BGV.Circuit d t L ℓ`
using `MKCiphertext.add`, `bgvMul`, and `mkBGVModSwitch`. -/
@[expose] def mkBGVEvalCt {n d t L : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (cts : ℕ → MKCiphertext n d (P.q L)) :
    {ℓ : ℕ} → BGV.Circuit d t L ℓ → MKCiphertext n d (P.q ℓ)
  | _, .input idx => cts idx
  | _, .add c₁ c₂ => (mkBGVEvalCt P a' rks cts c₁).add (mkBGVEvalCt P a' rks cts c₂)
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      mkBGVModSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (bgvMul (P.b (ℓ + 1)) (a' (ℓ + 1)) (rks (ℓ + 1))
          (mkBGVEvalCt P a' rks cts c₁) (mkBGVEvalCt P a' rks cts c₂))
  | ℓ, .modSwitch _ c =>
      mkBGVModSwitch t (P.q (ℓ + 1)) (P.q ℓ) (mkBGVEvalCt P a' rks cts c)

/-- Real-valued worst-case `ℓ_∞` phase-noise bound tracked recursively across a leveled multi-key
BGV circuit via `BGV.Circuit.noiseBoundWith`. -/
@[expose] noncomputable def mkBGVNoiseBound {d t L : ℕ} (n : ℕ) (P : BGV.LeveledParams d t L)
    (B_r B_b B_d B_f : ℕ) {ℓ : ℕ} (c : BGV.Circuit d t L ℓ) : ℝ :=
  c.noiseBoundWith P.q (P.freshBd : ℝ)
    (fun j => (mkBGVRelinNoise n P B_r B_b B_d B_f j : ℝ))
    (((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (P.secretBd : ℝ)))

/-- Explicit `n`-party multi-key BGV level-modulus chain inequality maintaining noise invariant `B`
across all `L` levels for additive fan-in bound `A`. -/
@[expose] def mkBGVSatisfiesChain {d t L : ℕ} (n : ℕ) (P : BGV.LeveledParams d t L)
    (B_r B_b B_d B_f A : ℕ) (B : ℝ) : Prop :=
  BGV.Circuit.SatisfiesChainWith d L P.q (P.freshBd : ℝ)
    (fun j => (mkBGVRelinNoise n P B_r B_b B_d B_f j : ℝ))
    (((t : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (P.secretBd : ℝ))) A B

/-- Inductive phase and `ℓ_∞` noise invariant for leveled multi-key BGV circuit evaluation. -/
theorem mkBGVEval_phase_and_noise_le {n d t L ℓ B_r B_b B_d B_f : ℕ}
    (P : BGV.LeveledParams d t L)
    (a a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (s r : Fin n → Negacyclic ℤ d) (hs : ∀ i p, |(s i).coeffs p| ≤ P.secretBd)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (eb ed ef : ∀ j, Fin n → Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrk : ValidMKRelinKeys P B_r B_b B_d B_f a a' s r rks eb ed ef)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → MKCiphertext n d (P.q L))
    (hfresh : ValidMKFreshInputs P s inputs cts) (c : BGV.Circuit d t L ℓ) :
    ∃ v : Negacyclic ℤ d,
      (mkBGVEvalCt P a' rks cts c).phase (fun i => castPoly (q := P.q ℓ) (s i)) = castPoly v ∧
      castPoly (q := t) v = c.evalPlain inputs ∧
      ∀ p : Fin d, |(v.coeffs p : ℝ)| ≤ mkBGVNoiseBound n P B_r B_b B_d B_f c := by
  have ht_pos : 0 < t := Nat.lt_of_lt_of_le (by decide) P.ht
  induction c with
  | input idx =>
    obtain ⟨v, hph, hmod, hv⟩ := hfresh idx
    refine ⟨v, hph, hmod, fun p => ?_⟩
    simp only [mkBGVNoiseBound, BGV.Circuit.noiseBoundWith]
    exact_mod_cast hv p
  | add c₁ c₂ ih₁ ih₂ =>
    obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
    obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
    refine ⟨v₁ + v₂, by rw [mkBGVEvalCt, MKCiphertext.phase_add, hph₁, hph₂, map_add],
      by rw [BGV.Circuit.evalPlain, map_add, hmod₁, hmod₂], fun p => ?_⟩
    have htri : |((v₁ + v₂).coeffs p : ℝ)| ≤ |(v₁.coeffs p : ℝ)| + |(v₂.coeffs p : ℝ)| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
        abs_add_le (v₁.coeffs p : ℝ) (v₂.coeffs p : ℝ)
    have h1 := hv₁ p
    have h2 := hv₂ p
    simp only [mkBGVNoiseBound, BGV.Circuit.noiseBoundWith] at h1 h2 ⊢
    linarith
  | @mulModSwitch j hj c₁ c₂ ih₁ ih₂ =>
    obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
    obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
    have hj1 : j + 1 ≤ L := hj
    let : NeZero (P.q (j + 1)) := ⟨P.q_ne_zero hj1⟩
    obtain ⟨e_ks, hks_ph, hks_bd⟩ := mkRelin_phase_and_noise_le (P.hq_decomp (j + 1) hj1)
      (a (j + 1)) (a' (j + 1)) s r (rks (j + 1)) (eb (j + 1)) (ed (j + 1)) (ef (j + 1))
      (hrk.2.1 (j + 1) hj1) hs hrk.1 (hrk.2.2.1 (j + 1) hj1) (hrk.2.2.2.1 (j + 1) hj1)
      (hrk.2.2.2.2 (j + 1) hj1)
      (tensorMul (mkBGVEvalCt P a' rks cts c₁) (mkBGVEvalCt P a' rks cts c₂))
    have hmul_ph : (bgvMul (P.b (j + 1)) (a' (j + 1)) (rks (j + 1))
        (mkBGVEvalCt P a' rks cts c₁) (mkBGVEvalCt P a' rks cts c₂)).phase
        (fun i => castPoly (q := P.q (j + 1)) (s i)) = castPoly (v₁ * v₂ + (t : ℤ) • e_ks) := by
      rw [bgvMul, hks_ph, phase_tensorMul, hph₁, hph₂, map_add, map_mul]
    obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := mkBGVModSwitch_phase_and_noise_le ht_pos
      (P.hq_pos (j + 1) hj1) (P.hq_mod j hj) s hs _ (v₁ * v₂ + (t : ℤ) • e_ks) hmul_ph
    refine ⟨v', hsw_ph, by rw [hsw_cast, map_add, map_mul, hmod₁, hmod₂, castPoly_smul_self,
      add_zero, BGV.Circuit.evalPlain], fun p => ?_⟩
    have hks_r : |(((t : ℤ) • e_ks).coeffs p : ℝ)| ≤
        (mkBGVRelinNoise n P B_r B_b B_d B_f (j + 1) : ℝ) := by
      exact_mod_cast BGV.abs_natSmul_coeffs_le hks_bd p
    have hmul_bd : |((v₁ * v₂ + (t : ℤ) • e_ks).coeffs p : ℝ)| ≤
        (d : ℝ) * mkBGVNoiseBound n P B_r B_b B_d B_f c₁ *
          mkBGVNoiseBound n P B_r B_b B_d B_f c₂ +
          (mkBGVRelinNoise n P B_r B_b B_d B_f (j + 1) : ℝ) := by
      rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (BGV.abs_negacyclicMul_le_real hv₁ hv₂ p) hks_r)
    have h2 := mul_le_mul_of_nonneg_left hmul_bd (by positivity : (0 : ℝ) ≤ P.q j / P.q (j + 1))
    simp only [mkBGVNoiseBound, BGV.Circuit.noiseBoundWith] at h2 ⊢
    linarith [hsw_bd p]
  | @modSwitch j hj c ih =>
    obtain ⟨v, hph, hmod, hv⟩ := ih
    obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := mkBGVModSwitch_phase_and_noise_le ht_pos
      (P.hq_pos (j + 1) hj) (P.hq_mod j hj) s hs _ v hph
    refine ⟨v', hsw_ph, hsw_cast.trans hmod, fun p => ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (hv p) (by positivity : (0 : ℝ) ≤ P.q j / P.q (j + 1))
    simp only [mkBGVNoiseBound, BGV.Circuit.noiseBoundWith] at h2 ⊢
    linarith [hsw_bd p]

/-- Under `mkBGVSatisfiesChain n P B_r B_b B_d B_f A B`, every circuit `c` with `c.maxAddFactor ≤ A`
satisfies `mkBGVNoiseBound n P B_r B_b B_d B_f c ≤ c.addFactor * B`. -/
theorem mkBGVNoiseBound_le_of_chain {n d t L ℓ B_r B_b B_d B_f A : ℕ}
    (P : BGV.LeveledParams d t L) {B : ℝ}
    (hchain : mkBGVSatisfiesChain n P B_r B_b B_d B_f A B)
    (c : BGV.Circuit d t L ℓ) (hA : c.maxAddFactor ≤ A) :
    mkBGVNoiseBound n P B_r B_b B_d B_f c ≤ (c.addFactor : ℝ) * B :=
  c.noiseBoundWith_le_of_chain (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (by positivity)
    hchain hA

/-- Conditional `L`-level multi-key BGV evaluation correctness with 1-round smudged decryption at
level `0` under `mkBGVSatisfiesChain`, `c.maxAddFactor ≤ A`, and
`2 * (A * B + t * n * B_sm) < q 0`. -/
theorem mkBGVLeveledEval_correct_of_chain {n d t L B_r B_b B_d B_f A B_sm : ℕ}
    (P : BGV.LeveledParams d t L) {B : ℝ}
    (a a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (s r : Fin n → Negacyclic ℤ d) (hs : ∀ i p, |(s i).coeffs p| ≤ P.secretBd)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (eb ed ef : ∀ j, Fin n → Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrk : ValidMKRelinKeys P B_r B_b B_d B_f a a' s r rks eb ed ef)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → MKCiphertext n d (P.q L))
    (hfresh : ValidMKFreshInputs P s inputs cts)
    (hchain : mkBGVSatisfiesChain n P B_r B_b B_d B_f A B)
    (e_sm : Fin n → Negacyclic ℤ d) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hdec : 2 * ((A : ℝ) * B + (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (P.q 0 : ℝ))
    (c : BGV.Circuit d t L 0) (hA : c.maxAddFactor ≤ A) :
    let ct_out := mkBGVEvalCt P a' rks cts c
    bgvDecrypt t ct_out (fun i => mkPartial t ct_out i (castPoly (q := P.q 0) (s i)) (e_sm i)) =
      c.evalPlain inputs := by
  obtain ⟨v, hph, hmod, hv⟩ := mkBGVEval_phase_and_noise_le P a a' s r hs rks eb ed ef hrk
    inputs cts hfresh c
  have hnb : mkBGVNoiseBound n P B_r B_b B_d B_f c ≤ (A : ℝ) * B :=
    (mkBGVNoiseBound_le_of_chain P hchain c hA).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.addFactor_le_maxAddFactor.trans hA))
        hchain.1)
  exact bgvDecrypt_of_real_bound (fun i => castPoly (q := P.q 0) (s i))
    (mkBGVEvalCt P a' rks cts c) v (c.evalPlain inputs) e_sm hph hmod
    (fun p => (hv p).trans hnb) hsm hdec

/-- Unconditional single-honest-party smudging simulation for an evaluated multi-key BGV circuit at
level `ℓ`: against `n - 1` corrupt parties, whenever
`mkBGVNoiseBound n P B_r B_b B_d B_f c + (t - 1) ≤ t * B_e`, the real and simulated
partial-decryption distributions of honest party `h` are within `CloseTo` distance
`(d * B_e : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkBGVEval_partial_closeTo_singleHonest {n d t L ℓ B_r B_b B_d B_f B_sm B_e : ℕ}
    (P : BGV.LeveledParams d t L)
    (a a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (s r : Fin n → Negacyclic ℤ d) (hs : ∀ i p, |(s i).coeffs p| ≤ P.secretBd)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (eb ed ef : ∀ j, Fin n → Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrk : ValidMKRelinKeys P B_r B_b B_d B_f a a' s r rks eb ed ef)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → MKCiphertext n d (P.q L))
    (hfresh : ValidMKFreshInputs P s inputs cts) (c : BGV.Circuit d t L ℓ) (h : Fin n)
    (hBe : mkBGVNoiseBound n P B_r B_b B_d B_f c + ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) * (B_e : ℝ)) :
    let ct_out := mkBGVEvalCt P a' rks cts c
    CloseTo (mkPartialReal t B_sm ct_out h (castPoly (q := P.q ℓ) (s h)))
      (mkPartialSim t B_sm ct_out (castPoly (q := P.q ℓ) (BFV.plainLift (c.evalPlain inputs))) h
        fun i _ => castPoly (q := P.q ℓ) (s i))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have ht_pos : 0 < t := Nat.lt_of_lt_of_le (by decide) P.ht
  obtain ⟨v, hph, hmod, hv⟩ := mkBGVEval_phase_and_noise_le P a a' s r hs rks eb ed ef hrk
    inputs cts hfresh c
  exact mkBGV_partial_closeTo_of_phase (mkBGVEvalCt P a' rks cts c)
    (fun i => castPoly (q := P.q ℓ) (s i)) v (c.evalPlain inputs) h hph hmod hv hBe

/-! ### 3. Concrete Non-Vacuity Witnesses -/

-- Witness 1: Non-collapsed `n = 2, d = 2, t = 3, q₁ = 259, q₀ = 103` (`259 ≡ 103 ≡ 1 mod 3`)
-- instantiation of `mkBGVModSwitch_phase_and_noise_int` and `mkBGVDecrypt_modSwitch` with nonzero
-- secrets `s = ![1, 2 X]`, nonzero masks, nonzero plaintext `m = 2 + X`, nonzero fresh noise
-- `v = 5 - 2 X` (`B_v = 5`), and nonzero smudging `e_sm = ![1, -X]` (`B_sm = 1`).
private example :
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 2]]
    let a : Fin 2 → Negacyclic (ZMod 259) 2 :=
      ![Negacyclic.ofCoeffs ![3, 1], Negacyclic.ofCoeffs ![2, 5]]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![5, -2]
    let ct : MKCiphertext 2 2 259 :=
      ⟨a, ∑ j : Fin 2, a j * castPoly (q := 259) (s j) + castPoly (q := 259) v⟩
    let ct' := mkBGVModSwitch 3 259 103 ct
    let e_sm : Fin 2 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]
    (∃ v' : Negacyclic ℤ 2,
      ct'.phase (fun j => castPoly (q := 103) (s j)) = castPoly (q := 103) v' ∧
      castPoly (q := 3) v' = m ∧
      ∀ p : Fin 2, 2 * (259 : ℤ) * |v'.coeffs p| ≤
        2 * (103 : ℤ) * |v.coeffs p| + (259 : ℤ) * 3 * (1 + 2 * 2 * 2)) ∧
      bgvDecrypt 3 ct' (fun i => mkPartial 3 ct' i (castPoly (q := 103) (s i)) (e_sm i)) = m := by
  intro s a m v ct ct' e_sm
  have hs : ∀ j p, |(s j).coeffs p| ≤ (2 : ℕ) := fun j p => by
    fin_cases j <;> fin_cases p <;> decide
  have hph : ct.phase (fun j => castPoly (q := 259) (s j)) = castPoly (q := 259) v := by
    simp [ct, MKCiphertext.phase]
  have hm : castPoly (q := 3) v = m := by decide
  obtain ⟨v', hph', hcast', hbd'⟩ := mkBGVModSwitch_phase_and_noise_int (B_s := 2) (by decide)
    (by decide) (by decide : 103 ≡ 259 [MOD 3]) s hs ct v hph
  refine ⟨⟨v', hph', hcast'.trans hm, hbd'⟩,
    mkBGVDecrypt_modSwitch (B_s := 2) (B_sm := 1) (B_v := 5) (by decide) (by decide)
      (by decide : 103 ≡ 259 [MOD 3]) s hs ct v m e_sm hph hm
      (fun p => by fin_cases p <;> norm_num [v])
      (fun i p => by fin_cases i <;> fin_cases p <;> decide)
      (by norm_num)⟩

-- Witness 2: Closed 1-level `mkBGVLeveledEval_correct_of_chain` instantiation at `n = 2, d = 1,
-- L = 1, t = 3, q 0 = 49, q 1 = 65533` (`49 ≡ 65533 ≡ 1 mod 3`), `b = 4, ksLen = 4`,
-- `c = .mulModSwitch _ (.input 0) (.input 1)` on `m₀ = 2, m₁ = 2` (`m₀ * m₁ = 1`), with nonzero
-- secrets `s = ![1, 2]`, randomness `r = ![2, 1]`, CRS `(a, a')`, masks, key errors, fresh noise,
-- and smudging errors (`B_sm = 1`), discharging `mkBGVSatisfiesChain` at `A = 1, B = 12`.
private example :
    let P : BGV.LeveledParams 1 3 1 :=
      { q := fun j => if j = 0 then 49 else 65533
        b := fun _ => 4
        ksLen := fun _ => 4
        freshBd := 5
        kskBd := 1
        secretBd := 2
        ht := by decide
        hq_pos := fun j _ => by split_ifs <;> decide
        hq_mono := fun j hj => by
          interval_cases j
          decide
        hq_mod := fun j hj => by
          interval_cases j
          decide
        hq_decomp := fun j _ => by split_ifs <;> decide }
    let s : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let r : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![1]]
    let a (j : ℕ) : Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) 1 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 1 : ℕ) : ZMod (P.q j))]
    let a' (j : ℕ) : Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) 1 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 3 : ℕ) : ZMod (P.q j))]
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let rks (j : ℕ) (i : Fin 2) : MKRelinKey 1 (P.q j) (P.ksLen j) :=
      { bVec := fun k => a j k * castPoly (s i) + castPoly ((3 : ℤ) • e)
        dVec := fun k => a j k * castPoly (r i) +
          (2 ^ (k.val * P.b j) : ZMod (P.q j)) • castPoly (s i) + castPoly ((3 : ℤ) • e)
        fVec := fun k => a' j k * castPoly (s i) +
          (2 ^ (k.val * P.b j) : ZMod (P.q j)) • castPoly (r i) + castPoly ((3 : ℤ) • e) }
    let inputs : ℕ → Negacyclic (ZMod 3) 1 := fun _ => Negacyclic.ofCoeffs ![2]
    let cts : ℕ → MKCiphertext 2 1 (P.q 1) := fun idx =>
      if idx = 0 then
        MKCiphertext.ofSingle 0 ⟨Negacyclic.ofCoeffs ![5],
          Negacyclic.ofCoeffs ![5] * castPoly (s 0) + castPoly (Negacyclic.ofCoeffs ![5])⟩
      else
        MKCiphertext.ofSingle 1 ⟨Negacyclic.ofCoeffs ![7],
          Negacyclic.ofCoeffs ![7] * castPoly (s 1) + castPoly (Negacyclic.ofCoeffs ![-1])⟩
    let c : BGV.Circuit 1 3 1 0 := .mulModSwitch (by decide) (.input 0) (.input 1)
    let e_sm : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![-1]]
    let ct_out := mkBGVEvalCt P a' rks cts c
    mkBGVSatisfiesChain 2 P 2 1 1 1 1 12 ∧
      c.evalPlain inputs = Negacyclic.ofCoeffs ![1] ∧
      bgvDecrypt 3 ct_out (fun i => mkPartial 3 ct_out i (castPoly (q := P.q 0) (s i)) (e_sm i)) =
        c.evalPlain inputs := by
  intro P s r a a' e rks inputs cts c e_sm ct_out
  have hchain : mkBGVSatisfiesChain 2 P 2 1 1 1 1 12 := by
    refine ⟨by norm_num, by norm_num [P], fun j hj => ?_, fun j hj => ?_⟩
    · interval_cases j
      norm_num [P, mkBGVRelinNoise, mkRelinNoiseBound]
    · interval_cases j
      norm_num [P]
  have hs : ∀ i p, |(s i).coeffs p| ≤ P.secretBd := fun i p => by
    fin_cases i <;> fin_cases p <;> decide
  have hrk : ValidMKRelinKeys P 2 1 1 1 a a' s r rks (fun _ _ _ => e) (fun _ _ _ => e)
      (fun _ _ _ => e) :=
    ⟨fun i p => by fin_cases i <;> fin_cases p <;> decide,
     fun j _ i => ⟨fun k => by simp [rks, Ciphertext.phase],
       fun k => by
         simp only [rks, Ciphertext.phase, add_assoc, add_sub_cancel_left, Nat.cast_ofNat],
       fun k => by
         simp only [rks, Ciphertext.phase, add_assoc, add_sub_cancel_left, Nat.cast_ofNat]⟩,
     fun _ _ _ _ _ => by simp [e],
     fun _ _ _ _ _ => by simp [e],
     fun _ _ _ _ _ => by simp [e]⟩
  have hfresh : ValidMKFreshInputs P s inputs cts := fun idx => by
    by_cases hidx : idx = 0
    · refine ⟨Negacyclic.ofCoeffs ![5], ?_, by decide, fun p => by
          fin_cases p
          decide⟩
      simp only [cts, hidx, ↓reduceIte, MKCiphertext.phase_ofSingle, Ciphertext.phase]
      exact add_sub_cancel_left _ _
    · refine ⟨Negacyclic.ofCoeffs ![-1], ?_, by decide, fun p => by
          fin_cases p
          decide⟩
      simp only [cts, hidx, ↓reduceIte, MKCiphertext.phase_ofSingle, Ciphertext.phase]
      exact add_sub_cancel_left _ _
  have hdec := mkBGVLeveledEval_correct_of_chain (B_sm := 1) P a a' s r hs rks
    (fun _ _ _ => e) (fun _ _ _ => e) (fun _ _ _ => e) hrk inputs cts hfresh hchain e_sm
    (fun i p => by fin_cases i <;> fin_cases p <;> decide) (by norm_num [P]) c (by decide)
  exact ⟨hchain, by decide, hdec⟩

-- Witness 3: Closed `mkBGVModSwitch_partial_closeTo_singleHonest` instantiation at
-- `n = 2, d = 2, t = 3, q₁ = 259, q₀ = 103`, `B_v = 5, B_s = 2, B_e = 6, B_sm = 10`
-- verifying the direct `ℝ≥0` statistical distance bound `12 / 21 < 1`.
private example :
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 2]]
    let a : Fin 2 → Negacyclic (ZMod 259) 2 :=
      ![Negacyclic.ofCoeffs ![3, 1], Negacyclic.ofCoeffs ![2, 5]]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![5, -2]
    let ct : MKCiphertext 2 2 259 :=
      ⟨a, ∑ j : Fin 2, a j * castPoly (q := 259) (s j) + castPoly (q := 259) v⟩
    let ct' := mkBGVModSwitch 3 259 103 ct
    ((((2 * 6 : ℕ) : ℝ≥0) / (2 * 10 + 1 : ℝ≥0) : ℝ≥0) < 1) ∧
      CloseTo (mkPartialReal 3 10 ct' 0 (castPoly (q := 103) (s 0)))
        (mkPartialSim 3 10 ct' (castPoly (q := 103) (BFV.plainLift m)) 0
          fun i _ => castPoly (q := 103) (s i))
        ((((2 * 6 : ℕ) : ℝ≥0) / (2 * 10 + 1 : ℝ≥0) : ℝ≥0)) := by
  intro s a m v ct ct'
  refine ⟨by norm_num,
    mkBGVModSwitch_partial_closeTo_singleHonest (B_s := 2) (B_sm := 10) (B_e := 6) (B_v := 5)
      (by decide) (by decide) (by decide : 103 ≡ 259 [MOD 3]) s
      (fun j p => by fin_cases j <;> fin_cases p <;> decide) ct v m 0
      (by simp [ct, MKCiphertext.phase]) (by decide)
      (fun p => by fin_cases p <;> norm_num [v]) (by norm_num)⟩

end Cslib.Crypto.RLWE.MultiKey
