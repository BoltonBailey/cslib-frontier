/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collective Key Generation and Key Switching for Threshold RLWE FHE

Formalizes additive `n`-of-`n` multiparty setup and key-switching protocols over
`Negacyclic (ZMod q) d`, parameterized by a single noise scale `η : ℕ` (specializing to `η = 1`
for BFV ([FanVercauteren2012]) and CKKS, and `η = t` for BGV
([BrakerskiGentryVaikuntanathan2014])):

1. **1-round collective public key generation (`DKG`)**: `collectivePK` aggregates party public-key
   shares under a common mask `a`, reproducing `PublicKey.keyGenDet` for the summed secret and
   error (`collectivePK_eq_keyGenDet`, `collectivePK_encrypt_phase_and_noise_le`).
2. **1-round collective automorphism / rotation key generation (`RTG`)**: `collectiveAutKeyShare`
   and `collectiveAutKey` produce a base-`2^b` key-switching key from `galoisAutomorph k hk (∑ s_i)`
   to `∑ s_i` with summed scaled errors (`isKSK_collectiveAutKey`), without requiring integer lifts
   of the secrets.
3. **2-round collective relinearization key generation (`RKG`)**: following the 2-round protocol
   background in [AsharovJainLopezAltTromerVaikuntanathanWichs2012], `sumKeySwitchKeys`,
   `rkgRound1Share`, and `rkgRound2Share` generate a base-`2^b` key-switching key from
   `(∑ s_i)^2` to `∑ s_i` under any public key for `∑ s_i`, with an exact scaled phase formula
   (`isKSK_rkg_phase`) and explicit `ℓ_∞` noise bound `rkgNoiseBound` (`isKSK_rkg`).
4. **1-round public-key switching (`PCKS`) and collective key switching (`CKS`)**: `pcksShare` /
   `pcksCombine` re-encrypts a ciphertext from `∑ s_i` to an arbitrary target public key `pk'`
   (`pcks_phase_and_noise_le`); `cksShare` / `cksCombine` switches a ciphertext from `∑ s_i` to
   `∑ s'_i` using `ThresholdFHE.partialScaled` and `ThresholdFHE.combine`
   (`cks_phase_and_noise_le`). For `n - 1` corrupt parties (one honest party `h`),
   `cksShare_closeTo_singleHonest` proves unconditional `CloseTo` statistical simulation of the
   honest party's share via `polySmudging_sub_closeTo`.

## Scope

This module covers deterministic multiparty key-generation and switching algebra, `ℓ_∞` noise
bounds, and unconditional statistical simulation of a single honest party's `CKS` share against
`n - 1` corrupt parties (passive / honest-but-curious model). Simulating `≥ 2` individual honest
shares under small secrets is computational (Ring-LWE) and is out of scope, as are
malicious-party zero-knowledge proofs, adaptive corruption, and runtime certificates. This
complements `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Smudging.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean` (which treat partial
decryption rather than distributed key generation or collective switching; background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]), and is distinct from discrete-log DKG in
`CslibFrontier/Crypto/Protocols/Threshold/DKG.lean`. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectivePK`: 1-round additive collective public key under a
  common mask `a`.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKeyShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutKey`: 1-round collective Galois automorphism
  key-switching key share and aggregation.
* `Cslib.Crypto.RLWE.ThresholdFHE.sumKeySwitchKeys`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound1Share`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgRound2Share`,
  `Cslib.Crypto.RLWE.ThresholdFHE.rkgNoiseBound`: componentwise key-switching key aggregation,
  2-round collective relinearization key shares, and `ℓ_∞` error bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.pcksShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.pcksCombine`: 1-round public-key switching share and combiner.
* `Cslib.Crypto.RLWE.ThresholdFHE.cksShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksCombine`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksRealShare`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksSimShare`: 1-round collective key-switching share, combiner,
  real single-honest-party share distribution, and ideal simulator distribution.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.collectivePK_eq_keyGenDet`,
  `Cslib.Crypto.RLWE.ThresholdFHE.collectivePK_encrypt_phase_and_noise_le`: collective public-key
  identity and encryption phase/noise bound under per-party secret and error bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.isKSK_collectiveAutKey`: `IsKSK` relation and summed error
  bound for 1-round collective automorphism keys.
* `Cslib.Crypto.RLWE.ThresholdFHE.isKSK_rkg_phase`,
  `Cslib.Crypto.RLWE.ThresholdFHE.isKSK_rkg`: exact `IsKSK` phase formula and `ℓ_∞` noise bound
  for 2-round collective relinearization keys.
* `Cslib.Crypto.RLWE.ThresholdFHE.pcks_phase_and_noise_le`: phase preservation and `ℓ_∞` noise
  bound for 1-round public-key switching.
* `Cslib.Crypto.RLWE.ThresholdFHE.cks_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.cksShare_closeTo_singleHonest`: phase preservation, `ℓ_∞` noise
  bound, and unconditional single-honest-party `CloseTo` simulation for collective key switching.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Private Helpers -/

private theorem abs_sum_fin_poly_le {d n B : ℕ} (p : Fin n → Negacyclic ℤ d)
    (hp : ∀ i : Fin n, ∀ r : Fin d, |(p i).coeffs r| ≤ (B : ℤ)) (r : Fin d) :
    |(∑ i : Fin n, p i).coeffs r| ≤ (n : ℤ) * (B : ℤ) := by
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hp i r).trans_eq (by simp))

/-! ### 1-Round Collective Public Key Generation (`DKG`) -/

/-- Aggregate `n` additive public-key shares under a common mask polynomial `a`. -/
@[expose] def collectivePK {d q n : ℕ} (a : Negacyclic (ZMod q) d)
    (shares : Fin n → Ciphertext d q) : Ciphertext d q :=
  ⟨a, ∑ i : Fin n, (shares i).body⟩

/-- Aggregating honest public-key shares `keyGenDet η (s i) a (e i)` yields
`keyGenDet η (∑ i, s i) a (∑ i, e i)`. -/
theorem collectivePK_eq_keyGenDet (η : ℕ) {d q n : ℕ} (a : Negacyclic (ZMod q) d)
    (s e : Fin n → Negacyclic (ZMod q) d) (shares : Fin n → Ciphertext d q)
    (hshares : ∀ i : Fin n, shares i = PublicKey.keyGenDet η (s i) a (e i)) :
    collectivePK a shares = PublicKey.keyGenDet η (∑ i : Fin n, s i) a (∑ i : Fin n, e i) := by
  ext
  · rfl
  · simp only [collectivePK, hshares, PublicKey.keyGenDet, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.smul_sum]

/-- Encryption under an honest `collectivePK` has exact scaled noise
`(∑ i, e i) * u + e₁ - e₀ * (∑ i, s i)`, whose `ℓ_∞` norm is at most
`PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e'` under per-party bounds `B_s, B_e`. -/
theorem collectivePK_encrypt_phase_and_noise_le (η : ℕ) {d q n B_s B_e B_u B_e' : ℕ}
    (a : Negacyclic (ZMod q) d) (s e : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m_q : Negacyclic (ZMod q) d)
    (shares : Fin n → Ciphertext d q)
    (hshares : ∀ i : Fin n,
      shares i = PublicKey.keyGenDet η (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ)) :
    let v := (∑ i : Fin n, e i) * u + e₁ - e₀ * (∑ i : Fin n, s i)
    (PublicKey.encryptDet η (collectivePK a shares)
      (castPoly u) (castPoly e₀) (castPoly e₁) m_q).phase (castPoly (∑ i : Fin n, s i)) =
      castPoly ((η : ℤ) • v) + m_q ∧
    ∀ r : Fin d, |v.coeffs r| ≤ (PublicKey.pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' : ℤ) := by
  refine ⟨?_, fun r => ?_⟩
  · rw [collectivePK_eq_keyGenDet η a (fun i => castPoly (s i)) (fun i => castPoly (e i))
      shares hshares, ← map_sum, ← map_sum, PublicKey.phase_encryptDet_keyGenDet,
      BGV.castPoly_smul_nat]
    simp only [map_sub, map_add, map_mul]
  · exact PublicKey.abs_pkNoise_le
      (fun r => by simpa only [Nat.cast_mul] using abs_sum_fin_poly_le s hs r)
      (fun r => by simpa only [Nat.cast_mul] using abs_sum_fin_poly_le e he r)
      hu he₀ he₁ r

/-! ### 1-Round Collective Automorphism Key Generation (`RTG`) -/

/-- Party `i`'s 1-round share of a base-`2^b` Galois automorphism key-switching key from
`galoisAutomorph k hk (∑ s_i)` to `∑ s_i` under common mask vector `a`. -/
@[expose] def collectiveAutKeyShare (η b k : ℕ) (hk : Odd k) {d q ℓ : ℕ}
    (a : Fin ℓ → Negacyclic (ZMod q) d) (s_i : Negacyclic (ZMod q) d)
    (e_i : Fin ℓ → Negacyclic (ZMod q) d) : KeySwitchKey d q ℓ where
  entries j :=
    PublicKey.keyGenDet η s_i (a j) (e_i j) +
      ⟨0, (2 ^ (j.val * b) : ZMod q) • galoisAutomorph k hk s_i⟩

/-- Aggregate `n` additive collective automorphism key shares under common mask vector `a`. -/
@[expose] def collectiveAutKey {d q ℓ n : ℕ} (a : Fin ℓ → Negacyclic (ZMod q) d)
    (shares : Fin n → KeySwitchKey d q ℓ) : KeySwitchKey d q ℓ where
  entries j := ⟨a j, ∑ i : Fin n, ((shares i).entries j).body⟩

/-- Aggregating honest `collectiveAutKeyShare` shares produces a valid base-`2^b` key-switching
key from `galoisAutomorph k hk (∑ i, s i)` to `∑ i, s i` with error `fun j => (η : ℤ) • ∑ i, e i j`
and `ℓ_∞` bound `n * B_e` on each summed error polynomial. Works for arbitrary `ZMod q` secrets. -/
theorem isKSK_collectiveAutKey (η b k : ℕ) (hk : Odd k) {d q ℓ n B_e : ℕ}
    (a : Fin ℓ → Negacyclic (ZMod q) d) (s : Fin n → Negacyclic (ZMod q) d)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d) (shares : Fin n → KeySwitchKey d q ℓ)
    (hshares : ∀ i : Fin n,
      shares i = collectiveAutKeyShare η b k hk a (s i) (fun j => castPoly (e i j)))
    (he : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ r : Fin d, |(e i j).coeffs r| ≤ (B_e : ℤ)) :
    IsKSK b (∑ i : Fin n, s i) (galoisAutomorph k hk (∑ i : Fin n, s i))
      (collectiveAutKey a shares) (fun j => (η : ℤ) • ∑ i : Fin n, e i j) ∧
    ∀ j : Fin ℓ, ∀ r : Fin d, |(∑ i : Fin n, e i j).coeffs r| ≤ (n * B_e : ℤ) := by
  refine ⟨fun j => ?_, fun j r => by
    simpa only [Nat.cast_mul] using abs_sum_fin_poly_le (fun i => e i j) (fun i => he i j) r⟩
  simp only [collectiveAutKey, Ciphertext.phase, hshares, collectiveAutKeyShare,
    Ciphertext.body_add, PublicKey.keyGenDet, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.smul_sum, ← map_sum, BGV.castPoly_smul_nat]
  abel

/-! ### 2-Round Collective Relinearization Key Generation (`RKG`) -/

/-- Componentwise aggregation of `n` key-switching keys (reused across both `RKG` rounds). -/
@[expose] def sumKeySwitchKeys {d q ℓ n : ℕ}
    (shares : Fin n → KeySwitchKey d q ℓ) : KeySwitchKey d q ℓ where
  entries j :=
    ⟨∑ i : Fin n, ((shares i).entries j).mask, ∑ i : Fin n, ((shares i).entries j).body⟩

private theorem phase_sumKeySwitchKeys {d q ℓ n : ℕ} (s : Negacyclic (ZMod q) d)
    (shares : Fin n → KeySwitchKey d q ℓ) (j : Fin ℓ) :
    ((sumKeySwitchKeys shares).entries j).phase s =
      ∑ i : Fin n, ((shares i).entries j).phase s := by
  simp only [sumKeySwitchKeys, Ciphertext.phase, Finset.sum_mul, Finset.sum_sub_distrib]

/-- Round 1 of 2-round collective relinearization key generation: party `i` encrypts
`2^(j * b) • s_i` under the public key `pk`. -/
@[expose] def rkgRound1Share (η b : ℕ) {d q ℓ : ℕ} (pk : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (u_i e₀_i e₁_i : Fin ℓ → Negacyclic (ZMod q) d) :
    KeySwitchKey d q ℓ where
  entries j :=
    PublicKey.encryptDet η pk (u_i j) (e₀_i j) (e₁_i j) ((2 ^ (j.val * b) : ZMod q) • s_i)

/-- Round 2 of 2-round collective relinearization key generation: party `i` multiplies the
aggregated Round 1 key `h0` by `s_i` and re-randomizes with a fresh encryption of `0` under `pk`. -/
@[expose] def rkgRound2Share (η : ℕ) {d q ℓ : ℕ} (pk : Ciphertext d q)
    (h0 : KeySwitchKey d q ℓ) (s_i : Negacyclic (ZMod q) d)
    (r_i e₂_i e₃_i : Fin ℓ → Negacyclic (ZMod q) d) : KeySwitchKey d q ℓ where
  entries j := (h0.entries j).mulConst s_i + PublicKey.encryptDet η pk (r_i j) (e₂_i j) (e₃_i j) 0

/-- Explicit `ℓ_∞` bound on the unscaled error polynomial produced by 2-round collective
relinearization key generation across `n` parties. -/
@[expose] def rkgNoiseBound (n d B_s B_pk B_u B_e1 B_r B_e2 : ℕ) : ℕ :=
  n ^ 2 * d * B_s * PublicKey.pkNoiseBound d (n * B_s) B_pk B_u B_e1 +
    n * PublicKey.pkNoiseBound d (n * B_s) B_pk B_r B_e2

/-- Exact `IsKSK` phase relation for 2-round collective relinearization key generation under any
public key `pk = keyGenDet η (castPoly (∑ i, s i)) a (castPoly e_pk)` (requiring no norm bounds). -/
theorem isKSK_rkg_phase (η b : ℕ) {d q ℓ n : ℕ} (pk : Ciphertext d q)
    (a : Negacyclic (ZMod q) d) (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : pk = PublicKey.keyGenDet η (castPoly (∑ i : Fin n, s i)) a (castPoly e_pk)) :
    let S := ∑ i : Fin n, s i
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share η b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share η pk h0 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let v₀ : Fin ℓ → Negacyclic ℤ d := fun j =>
      ∑ i : Fin n, (e_pk * u i j + e₁ i j - e₀ i j * S)
    let v₂ : Fin ℓ → Negacyclic ℤ d := fun j =>
      ∑ i : Fin n, (e_pk * r i j + e₃ i j - e₂ i j * S)
    IsKSK b (castPoly S) (castPoly S ^ 2) rlk (fun j => (η : ℤ) • (S * v₀ j + v₂ j)) := by
  intro S h0 rlk v₀ v₂ j
  have hh0 : (h0.entries j).phase (castPoly S) =
      (2 ^ (j.val * b) : ZMod q) • castPoly S + castPoly ((η : ℤ) • v₀ j) := by
    rw [phase_sumKeySwitchKeys]
    have hpk' : pk = PublicKey.keyGenDet η (castPoly S) a (castPoly e_pk) := hpk
    simp only [rkgRound1Share, hpk', PublicKey.phase_encryptDet_keyGenDet,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    have hsum_s : (∑ x : Fin n, castPoly (q := q) (s x)) = castPoly S := by
      simp only [S, map_sum]
    have hv₀_eq : (η : ZMod q) • ∑ x : Fin n,
        (castPoly (q := q) e_pk * castPoly (u x j) + castPoly (e₁ x j) -
          castPoly (e₀ x j) * castPoly S) = castPoly ((η : ℤ) • v₀ j) := by
      simp only [v₀, BGV.castPoly_smul_nat, map_sum, map_sub, map_add, map_mul]
    rw [hsum_s, hv₀_eq, add_comm]
  rw [phase_sumKeySwitchKeys]
  have hpk' : pk = PublicKey.keyGenDet η (castPoly S) a (castPoly e_pk) := hpk
  simp only [rkgRound2Share, hpk', Ciphertext.phase_add, Ciphertext.phase_mulConst,
    PublicKey.phase_encryptDet_keyGenDet, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
    hh0, ← Finset.smul_sum]
  have hsum_s : (∑ i : Fin n, castPoly (q := q) (s i)) = castPoly S := by
    simp only [S, map_sum]
  rw [hsum_s, BGV.castPoly_smul_nat, BGV.castPoly_smul_nat]
  simp only [v₂, Algebra.smul_def, map_add, map_mul, map_sub, map_sum]
  ring

/-- 2-round collective relinearization key generation yields a valid base-`2^b` key-switching key
from `(∑ i, s i)^2` to `∑ i, s i` whose unscaled error polynomials have `ℓ_∞` norm at most
`rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2`. -/
theorem isKSK_rkg (η b : ℕ) {d q ℓ n B_s B_pk B_u B_e1 B_r B_e2 : ℕ}
    (pk : Ciphertext d q) (a : Negacyclic (ZMod q) d)
    (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : pk = PublicKey.keyGenDet η (castPoly (∑ i : Fin n, s i)) a (castPoly e_pk))
    (hs : ∀ i : Fin n, ∀ k : Fin d, |(s i).coeffs k| ≤ (B_s : ℤ))
    (hepk : ∀ k : Fin d, |e_pk.coeffs k| ≤ (B_pk : ℤ))
    (hu : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(u i j).coeffs k| ≤ (B_u : ℤ))
    (he₀ : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₀ i j).coeffs k| ≤ (B_e1 : ℤ))
    (he₁ : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₁ i j).coeffs k| ≤ (B_e1 : ℤ))
    (hr : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(r i j).coeffs k| ≤ (B_r : ℤ))
    (he₂ : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₂ i j).coeffs k| ≤ (B_e2 : ℤ))
    (he₃ : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₃ i j).coeffs k| ≤ (B_e2 : ℤ)) :
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share η b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share η pk h0 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    ∃ err : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) rlk
        (fun j => (η : ℤ) • err j) ∧
      ∀ j : Fin ℓ, ∀ k : Fin d,
        |(err j).coeffs k| ≤ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2 : ℤ) := by
  set S : Negacyclic ℤ d := ∑ i : Fin n, s i
  let v₀ : Fin ℓ → Negacyclic ℤ d := fun j =>
    ∑ i : Fin n, (e_pk * u i j + e₁ i j - e₀ i j * S)
  let v₂ : Fin ℓ → Negacyclic ℤ d := fun j =>
    ∑ i : Fin n, (e_pk * r i j + e₃ i j - e₂ i j * S)
  refine ⟨fun j => S * v₀ j + v₂ j, isKSK_rkg_phase η b pk a s e_pk u e₀ e₁ r e₂ e₃ hpk,
    fun j k => ?_⟩
  have hS : ∀ k' : Fin d, |S.coeffs k'| ≤ ((n * B_s : ℕ) : ℤ) := fun k' => by
    simpa only [Nat.cast_mul] using abs_sum_fin_poly_le s hs k'
  have hv₀ : ∀ k' : Fin d,
      |(v₀ j).coeffs k'| ≤
        ((n * PublicKey.pkNoiseBound d (n * B_s) B_pk B_u B_e1 : ℕ) : ℤ) := fun k' => by
    simpa only [Nat.cast_mul] using abs_sum_fin_poly_le _ (fun i =>
      PublicKey.abs_pkNoise_le hS hepk (hu i j) (he₀ i j) (he₁ i j)) k'
  have hv₂ : |(v₂ j).coeffs k| ≤
      ((n * PublicKey.pkNoiseBound d (n * B_s) B_pk B_r B_e2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul] using abs_sum_fin_poly_le _ (fun i =>
      PublicKey.abs_pkNoise_le hS hepk (hr i j) (he₂ i j) (he₃ i j)) k
  have hmul : |(S * v₀ j).coeffs k| ≤
      (d : ℤ) * ((n * B_s : ℕ) : ℤ) *
        ((n * PublicKey.pkNoiseBound d (n * B_s) B_pk B_u B_e1 : ℕ) : ℤ) := by
    simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le hS hv₀ k
  have hadd : |(S * v₀ j + v₂ j).coeffs k| ≤ |(S * v₀ j).coeffs k| + |(v₂ j).coeffs k| := by
    simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
  push_cast [rkgNoiseBound] at hmul hv₂ ⊢
  linarith

/-! ### 1-Round Public-Key Switching (`PCKS`) and Collective Key Switching (`CKS`) -/

/-- Party `i`'s 1-round public-key switching share from `s_i` to target public key `pk'`. -/
@[expose] def pcksShare (η : ℕ) {d q : ℕ} (pk' ct : Ciphertext d q)
    (s_i u_i e₀_i e₁_i : Negacyclic (ZMod q) d) : Ciphertext d q :=
  PublicKey.encryptDet η pk' u_i e₀_i e₁_i (-(ct.mask * s_i))

/-- Combine `n` public-key switching shares for ciphertext `ct`. -/
@[expose] def pcksCombine {d q n : ℕ} (ct : Ciphertext d q)
    (shares : Fin n → Ciphertext d q) : Ciphertext d q :=
  ⟨∑ i : Fin n, (shares i).mask, ct.body + ∑ i : Fin n, (shares i).body⟩

/-- 1-round public-key switching preserves the plaintext phase `msg` and increases the unscaled
`ℓ_∞` noise bound by at most `n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e`. The source secret
shares `s i` are arbitrary `ZMod q` polynomials (no integer lift required). -/
theorem pcks_phase_and_noise_le (η : ℕ) {d q n B_v B_s' B_e' B_u B_e : ℕ}
    (pk' ct : Ciphertext d q) (a' : Negacyclic (ZMod q) d)
    (s' e' v : Negacyclic ℤ d) (s : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ : Fin n → Negacyclic ℤ d) (msg : Negacyclic (ZMod q) d)
    (shares : Fin n → Ciphertext d q)
    (hpk' : pk' = PublicKey.keyGenDet η (castPoly s') a' (castPoly e'))
    (hshares : ∀ i : Fin n, shares i =
      pcksShare η pk' ct (s i) (castPoly (u i)) (castPoly (e₀ i)) (castPoly (e₁ i)))
    (hphase : ct.phase (∑ i : Fin n, s i) = msg + castPoly ((η : ℤ) • v))
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ))
    (hs' : ∀ r : Fin d, |s'.coeffs r| ≤ (B_s' : ℤ))
    (he' : ∀ r : Fin d, |e'.coeffs r| ≤ (B_e' : ℤ))
    (hu : ∀ i : Fin n, ∀ r : Fin d, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he₀ : ∀ i : Fin n, ∀ r : Fin d, |(e₀ i).coeffs r| ≤ (B_e : ℤ))
    (he₁ : ∀ i : Fin n, ∀ r : Fin d, |(e₁ i).coeffs r| ≤ (B_e : ℤ)) :
    let e_out := v + ∑ i : Fin n, (e' * u i + e₁ i - e₀ i * s')
    (pcksCombine ct shares).phase (castPoly s') = msg + castPoly ((η : ℤ) • e_out) ∧
    ∀ r : Fin d, |e_out.coeffs r| ≤ (B_v + n * PublicKey.pkNoiseBound d B_s' B_e' B_u B_e : ℤ) := by
  let w : Fin n → Negacyclic ℤ d := fun i => e' * u i + e₁ i - e₀ i * s'
  refine ⟨?_, fun r => ?_⟩
  · have hsum : (pcksCombine ct shares).phase (castPoly s') =
        ct.body + ∑ i : Fin n, (shares i).phase (castPoly s') := by
      simp only [pcksCombine, Ciphertext.phase, Finset.sum_mul, Finset.sum_sub_distrib]
      abel
    rw [hsum]
    simp only [hshares, pcksShare, hpk', PublicKey.phase_encryptDet_keyGenDet,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.smul_sum]
    have hhw : (η : ZMod q) • ∑ i : Fin n,
        (castPoly (q := q) e' * castPoly (u i) + castPoly (e₁ i) - castPoly (e₀ i) * castPoly s') =
        castPoly ((η : ℤ) • ∑ i : Fin n, w i) := by
      simp only [w, BGV.castPoly_smul_nat, map_sum, map_sub, map_add, map_mul]
    rw [hhw]
    rw [show ct.body + (castPoly ((η : ℤ) • ∑ i : Fin n, w i) + -(ct.mask * ∑ i : Fin n, s i)) =
        ct.phase (∑ i : Fin n, s i) + castPoly ((η : ℤ) • ∑ i : Fin n, w i) by
          simp only [Ciphertext.phase]; abel, hphase]
    simp only [map_add, smul_add, add_assoc]
    rfl
  · have hw : |(∑ i : Fin n, w i).coeffs r| ≤
        (n : ℤ) * (PublicKey.pkNoiseBound d B_s' B_e' B_u B_e : ℤ) :=
      abs_sum_fin_poly_le w (fun i =>
        PublicKey.abs_pkNoise_le hs' he' (hu i) (he₀ i) (he₁ i)) r
    have hadd : |(v + ∑ i : Fin n, w i).coeffs r| ≤
        |v.coeffs r| + |(∑ i : Fin n, w i).coeffs r| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
    linarith [hv r]

/-- Party `i`'s 1-round collective key-switching share from `s_i` to `s'_i`, reusing
`ThresholdFHE.partialScaled` at scale `η`. -/
@[expose] def cksShare (η : ℕ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i s'_i : Negacyclic (ZMod q) d) (e_sm_i : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  partialScaled (η : ℤ) ct (s_i - s'_i) e_sm_i

/-- Combine `n` collective key-switching shares for ciphertext `ct`, reusing
`ThresholdFHE.combine`. -/
@[expose] def cksCombine {d q n : ℕ} (ct : Ciphertext d q)
    (shares : Fin n → Negacyclic (ZMod q) d) : Ciphertext d q :=
  ⟨ct.mask, combine Finset.univ ct shares⟩

/-- 1-round collective key switching switches the secret key from `∑ i, s i` to `∑ i, s' i`
(for arbitrary `ZMod q` shares) with exact unscaled noise `v - ∑ i, e_sm i` and `ℓ_∞` bound
at most `B_v + n * B_sm`. -/
theorem cks_phase_and_noise_le (η : ℕ) {d q n B_v B_sm : ℕ}
    (ct : Ciphertext d q) (s s' : Fin n → Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d) (msg : Negacyclic (ZMod q) d)
    (hphase : ct.phase (∑ i : Fin n, s i) = msg + castPoly ((η : ℤ) • v))
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ)) :
    (cksCombine ct (fun i => cksShare η ct (s i) (s' i) (e_sm i))).phase (∑ i : Fin n, s' i) =
      msg + castPoly ((η : ℤ) • (v - ∑ i : Fin n, e_sm i)) ∧
    ∀ r : Fin d, |(v - ∑ i : Fin n, e_sm i).coeffs r| ≤ (B_v + n * B_sm : ℤ) := by
  refine ⟨?_, fun r => ?_⟩
  · simp only [cksCombine, Ciphertext.phase, cksShare]
    rw [combine_scaled_eq Finset.univ (η : ℤ) (∑ i : Fin n, (s i - s' i))
      (fun i => s i - s' i) rfl ct e_sm]
    simp only [Ciphertext.phase, Finset.sum_sub_distrib, mul_sub]
    rw [show ct.body - (ct.mask * ∑ i : Fin n, s i - ct.mask * ∑ i : Fin n, s' i) -
        castPoly ((η : ℤ) • ∑ i : Fin n, e_sm i) - ct.mask * ∑ i : Fin n, s' i =
      ct.phase (∑ i : Fin n, s i) - castPoly ((η : ℤ) • ∑ i : Fin n, e_sm i) by
        simp only [Ciphertext.phase]; abel, hphase]
    simp only [map_sub, smul_sub, add_sub_assoc]
  · have hsub : |(v - ∑ i : Fin n, e_sm i).coeffs r| ≤
        |v.coeffs r| + |(∑ i : Fin n, e_sm i).coeffs r| := by
      simpa only [Negacyclic.coeffs_sub, Pi.sub_apply] using abs_sub _ _
    linarith [hv r, abs_sum_fin_poly_le e_sm hsm r]

/-- Real distribution of a single honest party's `CKS` share with uniform smudging noise drawn
from `polyUniformPMF d B_sm`. -/
@[expose] noncomputable def cksRealShare (η B_sm : ℕ) {d q : ℕ}
    (ct : Ciphertext d q) (s_h s'_h : Negacyclic (ZMod q) d) : PMF (Negacyclic (ZMod q) d) :=
  (polyUniformPMF d B_sm).map (cksShare η ct s_h s'_h)

/-- Ideal simulator distribution for honest party `h`'s `CKS` share against `n - 1` corrupt parties:
depends only on `ct`, `targetBody` (equal to `ct.mask * (∑ i, s' i) + msg`), and the corrupt
key-share differences on `Finset.univ.erase h` — syntactically independent of `s h`, `s' h`,
and the ciphertext noise `v`. -/
@[expose] noncomputable def cksSimShare (η B_sm : ℕ) {d q n : ℕ}
    (ct : Ciphertext d q) (targetBody : Negacyclic (ZMod q) d)
    (h : Fin n) (corruptDelta : ↥(Finset.univ.erase h) → Negacyclic (ZMod q) d) :
    PMF (Negacyclic (ZMod q) d) :=
  (polyUniformPMF d B_sm).map fun u =>
    ct.body - targetBody - (∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i) +
      castPoly ((η : ℤ) • u)

/-- Unconditional single-honest-party `CloseTo` simulation for 1-round `CKS` against `n - 1`
corrupt parties: whenever `ct.phase (∑ i, s i) = msg + castPoly ((η : ℤ) • v)` and `‖v‖_∞ ≤ B_v`,
the honest party's real share is within statistical distance `(d * B_v) / (2 * B_sm + 1)` of
`cksSimShare` evaluated at `targetBody := ct.mask * (∑ i, s' i) + msg` and the corrupt
differences `fun i => s i.val - s' i.val`. -/
theorem cksShare_closeTo_singleHonest (η B_sm B_v : ℕ) {d q n : ℕ}
    (ct : Ciphertext d q) (h : Fin n) (s s' : Fin n → Negacyclic (ZMod q) d)
    (msg : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase (∑ i : Fin n, s i) = msg + castPoly ((η : ℤ) • v))
    (hv : ∀ r : Fin d, |v.coeffs r| ≤ (B_v : ℤ)) :
    let targetBody := ct.mask * (∑ i : Fin n, s' i) + msg
    let corruptDelta : ↥(Finset.univ.erase h) → Negacyclic (ZMod q) d :=
      fun i => s i.val - s' i.val
    CloseTo (cksRealShare η B_sm ct (s h) (s' h))
      (cksSimShare η B_sm ct targetBody h corruptDelta)
      (((d * B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)) := by
  intro targetBody corruptDelta
  let f : Negacyclic ℤ d → Negacyclic (ZMod q) d := fun u =>
    ct.body - targetBody - (∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i) +
      castPoly ((η : ℤ) • u)
  have hs_split : ∑ i : Fin n, (s i - s' i) =
      (s h - s' h) + ∑ i ∈ Finset.univ.erase h, (s i - s' i) :=
    (Finset.add_sum_erase Finset.univ (fun i => s i - s' i) (Finset.mem_univ h)).symm
  have hcorrupt : ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i =
      ct.mask * ∑ i ∈ Finset.univ.erase h, (s i - s' i) := by
    simp only [corruptDelta, Finset.mul_sum]
    exact Finset.sum_coe_sort (Finset.univ.erase h) (fun i => ct.mask * (s i - s' i))
  have hreal_eq : cksRealShare η B_sm ct (s h) (s' h) =
      ((polyUniformPMF d B_sm).map (· - v)).map f := by
    rw [cksRealShare, _root_.PMF.map_comp]
    congr 1; funext u
    have hdiff : ct.mask * (s h - s' h) =
        ct.body - targetBody - (∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i) -
          castPoly ((η : ℤ) • v) := by
      have hp : ct.body - ct.mask * ∑ i : Fin n, s i = msg + castPoly ((η : ℤ) • v) := hphase
      have htot : ct.mask * ∑ i : Fin n, (s i - s' i) =
          ct.mask * (s h - s' h) + ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i := by
        rw [hs_split, mul_add, hcorrupt]
      simp only [Finset.sum_sub_distrib, mul_sub] at htot
      have hsum_eq : ct.mask * ∑ i : Fin n, s i = ct.body - msg - castPoly ((η : ℤ) • v) := by
        calc ct.mask * ∑ i : Fin n, s i
            = ct.body - (ct.body - ct.mask * ∑ i : Fin n, s i) := by abel
          _ = ct.body - (msg + castPoly ((η : ℤ) • v)) := by rw [hp]
          _ = ct.body - msg - castPoly ((η : ℤ) • v) := by abel
      rw [hsum_eq] at htot
      simp only [targetBody]
      calc ct.mask * (s h - s' h)
          = (ct.mask * s h - ct.mask * s' h +
              ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i) -
              ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i := by ring
        _ = (ct.body - msg - castPoly ((η : ℤ) • v) - ct.mask * ∑ i : Fin n, s' i) -
              ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i := by rw [← htot]
        _ = ct.body - (ct.mask * ∑ i : Fin n, s' i + msg) -
              ∑ i : ↥(Finset.univ.erase h), ct.mask * corruptDelta i -
              castPoly ((η : ℤ) • v) := by abel
    simp only [cksShare, partialScaled, f, Function.comp_apply, smul_sub, map_sub, hdiff]
    abel
  have hbd : ENNReal.ofReal (((d : ℝ) * (B_v : ℝ)) / (2 * (B_sm : ℝ) + 1)) =
      (((d * B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    · simp [← Nat.cast_mul, ENNReal.ofReal_natCast]
    · simp [ENNReal.ofReal_add, ENNReal.ofReal_mul]
  rw [hreal_eq, show cksSimShare η B_sm ct targetBody h corruptDelta =
      (polyUniformPMF d B_sm).map f from rfl, ← hbd]
  exact ((polySmudging_sub_closeTo v hv).symm).map f

/-! ### Inline Witnesses -/

-- Witness 1: independent concrete `decide` check (`n = 2, d = 1, q = 257, η = 3, b = 4, ℓ = 3`)
-- covering `collectivePK`, `collectiveAutKey`, 2-round `RKG` phase & `rkgNoiseBound`, `PCKS`,
-- and `CKS` with nonzero secrets, masks, and errors.
private example :
    let a : Negacyclic (ZMod 257) 1 := Negacyclic.ofCoeffs ![5]
    let aVec : Fin 3 → Negacyclic (ZMod 257) 1 :=
      fun j => Negacyclic.ofCoeffs ![((j.val : ZMod 257) + 3)]
    let s : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let s' : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![1]]
    let e_pk : Fin 2 → Negacyclic ℤ 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![-1]]
    let pk := collectivePK a (fun i =>
      PublicKey.keyGenDet 3 (castPoly (s i)) a (castPoly (e_pk i)))
    let eAut : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun i j =>
      Negacyclic.ofCoeffs ![(i.val : ℤ) + (j.val : ℤ) + 1]
    let autKey := collectiveAutKey aVec (fun i =>
      collectiveAutKeyShare 3 4 1 odd_one aVec (castPoly (s i)) (fun j => castPoly (eAut i j)))
    let u : Fin 2 → Fin 3 → Negacyclic ℤ 1 :=
      fun i _ => Negacyclic.ofCoeffs ![if i = 0 then 1 else -1]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![1]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![1]
    let r : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![1]
    let e₂ : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![-1]
    let e₃ : Fin 2 → Fin 3 → Negacyclic ℤ 1 := fun _ _ => Negacyclic.ofCoeffs ![1]
    let h0 := sumKeySwitchKeys fun i =>
      rkgRound1Share 3 4 pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i =>
      rkgRound2Share 3 pk h0 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ct := PublicKey.encryptDet 3 pk (castPoly (Negacyclic.ofCoeffs ![1]))
      (castPoly (Negacyclic.ofCoeffs ![1])) (castPoly (Negacyclic.ofCoeffs ![0]))
      (Negacyclic.ofCoeffs ![42])
    let pcksCt := pcksCombine ct (fun i =>
      pcksShare 3 pk ct (castPoly (s i)) (castPoly (Negacyclic.ofCoeffs ![1]))
        (castPoly (Negacyclic.ofCoeffs ![0])) (castPoly (Negacyclic.ofCoeffs ![1])))
    let cksCt := cksCombine ct (fun i =>
      cksShare 3 ct (castPoly (s i)) (castPoly (s' i)) (Negacyclic.ofCoeffs ![1]))
    pk.mask = (PublicKey.keyGenDet 3 (Negacyclic.ofCoeffs ![3]) a 0).mask ∧
    pk.body = (PublicKey.keyGenDet 3 (Negacyclic.ofCoeffs ![3]) a 0).body ∧
    (∀ j : Fin 3, (autKey.entries j).phase (Negacyclic.ofCoeffs ![3]) =
      (2 ^ (j.val * 4) : ZMod 257) • Negacyclic.ofCoeffs ![3] +
        castPoly ((3 : ℤ) • ∑ i : Fin 2, eAut i j)) ∧
    (∀ j : Fin 3, (rlk.entries j).phase (Negacyclic.ofCoeffs ![3]) =
      (2 ^ (j.val * 4) : ZMod 257) • Negacyclic.ofCoeffs ![9] +
        castPoly ((3 : ℤ) • Negacyclic.ofCoeffs ![-4])) ∧
    (4 ≤ rkgNoiseBound 2 1 2 1 1 1 1 1) ∧
    pcksCt.phase (Negacyclic.ofCoeffs ![3]) = Negacyclic.ofCoeffs ![39] ∧
    cksCt.phase (Negacyclic.ofCoeffs ![3]) = Negacyclic.ofCoeffs ![27] := by
  decide +kernel

-- Witness 2: joint-satisfiability instantiation (not an independent evaluation) of
-- `cksShare_closeTo_singleHonest` at nonzero parameters
-- (`n = 2, d = 2, q = 257, B_v = 1, B_sm = 10`), showing the bound `2 / 21 < 1`.
private example :
    let ct : Ciphertext 2 257 :=
      ⟨Negacyclic.ofCoeffs ![7, 3], Negacyclic.ofCoeffs ![15, 19]⟩
    let s : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 1]]
    let s' : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![0, 1]]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msg : Negacyclic (ZMod 257) 2 := ct.phase (∑ i : Fin 2, s i) - castPoly ((3 : ℤ) • v)
    let targetBody := ct.mask * (∑ i : Fin 2, s' i) + msg
    let corruptDelta : ↥(Finset.univ.erase (0 : Fin 2)) → Negacyclic (ZMod 257) 2 :=
      fun i => s i.val - s' i.val
    CloseTo (cksRealShare 3 10 ct (s 0) (s' 0))
      (cksSimShare 3 10 ct targetBody 0 corruptDelta)
      (((2 * 1 : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0)) ∧
    (((2 * 1 : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0) < 1 := by
  refine ⟨cksShare_closeTo_singleHonest 3 10 1 _ 0 _ _ _ (Negacyclic.ofCoeffs ![1, -1])
    (by abel_nf) fun r => ?_, by norm_num⟩
  fin_cases r <;> norm_num

-- Witness 3: negative/boundary check showing omitting party `1`'s share from `pcksCombine`
-- (`n = 2, d = 1, q = 257`) changes the switched phase by `ct.mask * s 1 ≠ 0`.
private example :
    let a : Negacyclic (ZMod 257) 1 := Negacyclic.ofCoeffs ![5]
    let s : Fin 2 → Negacyclic (ZMod 257) 1 :=
      ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let pk := PublicKey.keyGenDet 3 (∑ i : Fin 2, s i) a 0
    let ct := PublicKey.encryptDet 3 pk (Negacyclic.ofCoeffs ![1]) 0 0 (Negacyclic.ofCoeffs ![42])
    let share0 := pcksShare 3 pk ct (s 0) 0 0 0
    let drop1 : Ciphertext 1 257 := ⟨share0.mask, ct.body + share0.body⟩
    drop1.phase (∑ i : Fin 2, s i) ≠ ct.phase (∑ i : Fin 2, s i) ∧
    drop1.phase (∑ i : Fin 2, s i) - ct.phase (∑ i : Fin 2, s i) = ct.mask * s 1 ∧
    ct.mask * s 1 ≠ 0 := by
  decide

end Cslib.Crypto.RLWE.ThresholdFHE
