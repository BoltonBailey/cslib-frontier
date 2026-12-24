/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic

import CslibFrontier.Crypto.Computational.RLWE.CKKS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-RNS CKKS Approximate Arithmetic Homomorphic Encryption

Formalizes pure-RNS CKKS symmetric encryption, addition, relinearized multiplication,
prime-dropping rescaling, combined multiplication-relinearization-rescaling, and approximate
decryption over an `RNSBasis` `B` (background: [CheonKimKimSong2017], [BajardEynardHasanZucca2017],
[HaleviPolyakovShoup2019], [LeeLeeLeeKimNo2021]).

A level-`k` RNS-CKKS ciphertext over `B : RNSBasis k` is represented limbwise as
`∀ i : Fin k, Ciphertext d (B.q i)`, so every homomorphic operation operates strictly on limb
residues without reconstructing elements of `ZMod B.Q`:

1. **Encryption and addition** (`rnsEncrypt`, `rnsAdd`): limbwise RLWE encryption and componentwise
   addition over `B`.
2. **Relinearized multiplication** (`rnsMulRelin`, `rnsMulRelinError`): limbwise `RLWE.tensorMul`
   followed by the shared `Cslib.Crypto.RLWE.rnsRelin` using centered CRT digits without a special
   modulus, parameterized by arbitrary per-operand complex targets `w₁, w₂` so non-uniform RNS
   scaling factors `Δ_ℓ` are supported directly.
3. **Prime-dropping rescaling** (`rnsRescale`, `rnsRescaleNoise`, `rnsMulRescale`,
   `rnsMulRescaleError`): drops `q_last = B.q (Fin.last k)` from `B : RNSBasis (k + 1)` to `B.init`
   via `Cslib.Crypto.RLWE.bgvRNSModDownPoly B.init 1 q_last`, dividing the phase by `q_last` with
   coefficient error at most `(1 / 2) * (1 + ∑ l, |s_l|)` (requiring no `‖p‖_∞ < B.Q / 2` bound).
4. **Approximate decryption** (`rnsDecrypt`, `rnsDecrypt_approx_error_le`,
   `rnsDecrypt_rnsMulRescale`): CRT-lifts the limb phases and decodes at scale `Δ` (kept unexposed,
   matching `Cslib.Crypto.RLWE.CKKS.decrypt`).

## Scope

This module contrasts with:
* `CslibFrontier.Crypto.Computational.RLWE.CKKS`: single-modulus `ZMod q` CKKS with base-`2^b`
  gadget key-switching and uniform rescaling.
* `CslibFrontier.Crypto.Computational.RLWE.BFV.RNS`: full-RNS exact BFV over the same
  `∀ i, Ciphertext d (B.q i)` representation and shared `Cslib.Crypto.RLWE.rnsRelin`.
* `CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`: scalar and polynomial RNS bases, CRT
  equivalences, `bgvRNSModDownPoly`, and `rnsRelin` primitives.

Full-RNS CKKS supports arbitrary per-level scaling factors `Δ_ℓ` because `rnsRescale` divides by the
dropped prime `B.q (Fin.last k)`. All bounds are deterministic worst-case bounds. Limbwise Galois
rotation and hybrid key-switching (`CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid`),
lazy rescaling, approximate-scale correction, security, and runtime are out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.rnsEncrypt`: limbwise symmetric CKKS encryption over `RNSBasis k`.
* `Cslib.Crypto.RLWE.CKKS.rnsAdd`: limbwise homomorphic addition of RNS-CKKS ciphertexts.
* `Cslib.Crypto.RLWE.CKKS.rnsMulRelin`, `Cslib.Crypto.RLWE.CKKS.rnsMulRelinError`: pure-RNS
  multiplication with relinearization and its canonical-embedding `ℓ_∞` error bound.
* `Cslib.Crypto.RLWE.CKKS.rnsRescale`, `Cslib.Crypto.RLWE.CKKS.rnsRescaleNoise`: pure-RNS
  prime-dropping rescaling via `bgvRNSModDownPoly` and its additive canonical-embedding rounding
  noise.
* `Cslib.Crypto.RLWE.CKKS.rnsMulRescale`, `Cslib.Crypto.RLWE.CKKS.rnsMulRescaleError`: combined
  multiplication, relinearization, and prime-dropping rescaling with its canonical-embedding `ℓ_∞`
  error bound.
* `Cslib.Crypto.RLWE.CKKS.rnsDecrypt`: approximate decryption from limb phases (unexposed).

## Main results

* `Cslib.Crypto.RLWE.CKKS.rnsEncrypt_phase`,
  `Cslib.Crypto.RLWE.CKKS.rnsEncrypt_phase_and_error_le`: exact limbwise phase and
  canonical-embedding error bound for `rnsEncrypt`.
* `Cslib.Crypto.RLWE.CKKS.rnsAdd_phase_and_error_le`: additive phase and canonical-embedding error
  bound for `rnsAdd`.
* `Cslib.Crypto.RLWE.CKKS.rnsMulRelin_phase_and_error_le`: phase identity and canonical-embedding
  error bound for `rnsMulRelin`.
* `Cslib.Crypto.RLWE.CKKS.rnsRescale_phase_and_coeff_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rnsRescale_phase_and_error_le`: coefficientwise and canonical-embedding
  rescaling error bounds for `rnsRescale`.
* `Cslib.Crypto.RLWE.CKKS.rnsMulRescale_phase_and_error_le`: combined phase identity and
  canonical-embedding error bound for `rnsMulRescale`.
* `Cslib.Crypto.RLWE.CKKS.rnsDecrypt_approx_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rnsDecrypt_rnsMulRescale`: approximate decryption bounds for general
  RNS ciphertexts and for `rnsMulRescale` at scale `Δ₁ * Δ₂ / B.q (Fin.last k)`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Finset

/-! ### Pure-RNS Operations and Error Bounds -/

/-- Limbwise symmetric CKKS encryption `⟨a_i, a_i * s_i + m + e⟩` in every modulus `B.q i`. -/
@[expose] def rnsEncrypt {k d : ℕ} (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (m e : Negacyclic ℤ d) :
    ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => ⟨a i, a i * s i + castPoly m + castPoly e⟩

/-- Limbwise homomorphic addition of two RNS-CKKS ciphertexts over `B`. -/
@[expose] def rnsAdd {k d : ℕ} (B : RNSBasis k)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => rct₁ i + rct₂ i

/-- Pure-RNS CKKS multiplication: limbwise `tensorMul` followed by shared `RLWE.rnsRelin`. -/
@[expose] def rnsMulRelin {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ j : Fin k, Ciphertext d (B.q j) :=
  rnsRelin B rlk fun i => tensorMul (rct₁ i) (rct₂ i)

/-- Canonical-embedding `ℓ_∞` error bound for `rnsMulRelin` given target magnitude bounds `M₁, M₂`,
input error bounds `E₁, E₂`, and relinearization-key error bound `B_ksk`. -/
@[expose] noncomputable def rnsMulRelinError {k : ℕ} (B : RNSBasis k) (d : ℕ)
    (M₁ M₂ E₁ E₂ : ℝ) (B_ksk : ℕ) : ℝ :=
  M₁ * E₂ + M₂ * E₁ + E₁ * E₂ +
    (d : ℝ) ^ 2 * ((∑ i : Fin k, B.q i / 2 : ℕ) : ℝ) * (B_ksk : ℝ)

/-- Pure-RNS prime-dropping rescaling from `B : RNSBasis (k + 1)` to `B.init : RNSBasis k`,
dividing by `B.q (Fin.last k)` via `bgvRNSModDownPoly B.init 1 (B.q (Fin.last k))`. -/
@[expose] def rnsRescale {k d : ℕ} (B : RNSBasis (k + 1))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) : ∀ i : Fin k, Ciphertext d (B.init.q i) :=
  let a' := bgvRNSModDownPoly B.init 1 (B.q (Fin.last k))
    (fun i => (rct i.castSucc).mask) (rct (Fin.last k)).mask
  let b' := bgvRNSModDownPoly B.init 1 (B.q (Fin.last k))
    (fun i => (rct i.castSucc).body) (rct (Fin.last k)).body
  fun i => ⟨a' i, b' i⟩

/-- Additive canonical-embedding `ℓ_∞` rounding noise `(d / 2) * (1 + ∑ l, |s_l|)` of
`rnsRescale`. -/
@[expose] noncomputable def rnsRescaleNoise {d : ℕ} (s : Negacyclic ℤ d) : ℝ :=
  ((d : ℝ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|)

/-- Pure-RNS CKKS multiplication, relinearization, and prime-dropping rescaling. -/
@[expose] def rnsMulRescale {k d : ℕ} (B : RNSBasis (k + 1))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ∀ i : Fin k, Ciphertext d (B.init.q i) :=
  rnsRescale B (rnsMulRelin B rlk rct₁ rct₂)

/-- Canonical-embedding `ℓ_∞` error bound for `rnsMulRescale` from `B` to `B.init`. -/
@[expose] noncomputable def rnsMulRescaleError {k d : ℕ} (B : RNSBasis (k + 1))
    (M₁ M₂ E₁ E₂ : ℝ) (B_ksk : ℕ) (s : Negacyclic ℤ d) : ℝ :=
  rnsMulRelinError B d M₁ M₂ E₁ E₂ B_ksk / (B.q (Fin.last k) : ℝ) + rnsRescaleNoise s

/-- Approximate RNS-CKKS decryption: CRT-lifts the limbwise phases into `ZMod B.Q`, centers to
`(-B.Q / 2, B.Q / 2]`, and decodes at scale `Δ`. -/
noncomputable def rnsDecrypt {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k) (Δ : ℝ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) : Fin (d / 2) → ℂ :=
  decode hd Δ (centerLiftPoly ((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)))

/-! ### Phase and Error Bounds -/

/-- Exact limbwise decryption phase of `rnsEncrypt`. -/
theorem rnsEncrypt_phase {k d : ℕ} (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (m e : Negacyclic ℤ d) (i : Fin k) :
    (rnsEncrypt B s a m e i).phase (s i) = castPoly (m + e) := by
  simp only [rnsEncrypt, Ciphertext.phase, map_add]
  ring

/-- Phase and canonical-embedding error bound for `rnsEncrypt`: encoding error `ε_m` and noise
bound `‖e‖_∞ ≤ B_e` give total embedding error at most `ε_m + d * B_e`. -/
theorem rnsEncrypt_phase_and_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (m e : Negacyclic ℤ d)
    {Δ ε_m : ℝ} {B_e : ℕ} (z : Fin (d / 2) → ℂ)
    (hm : ∀ j : Fin (d / 2), ‖embedInt hd m j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (he : ∀ r : Fin d, |e.coeffs r| ≤ B_e) :
    (∀ i : Fin k, (rnsEncrypt B s a m e i).phase (s i) = castPoly (m + e)) ∧
      ∀ j : Fin (d / 2), ‖embedInt hd (m + e) j - (Δ : ℂ) * z j‖ ≤ ε_m + (d : ℝ) * (B_e : ℝ) := by
  refine ⟨rnsEncrypt_phase B s a m e, fun j => ?_⟩
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (hm j)
    (norm_embedInt_le hd e (fun r => by exact_mod_cast he r) j))

/-- Additive limbwise phase and canonical-embedding error bound for `rnsAdd`. -/
theorem rnsAdd_phase_and_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) (p₁ p₂ : Negacyclic ℤ d)
    (w₁ w₂ : Fin (d / 2) → ℂ) {E₁ E₂ : ℝ}
    (hph₁ : ∀ i, (rct₁ i).phase (s i) = castPoly p₁)
    (hph₂ : ∀ i, (rct₂ i).phase (s i) = castPoly p₂)
    (hE₁ : ∀ j : Fin (d / 2), ‖embedInt hd p₁ j - w₁ j‖ ≤ E₁)
    (hE₂ : ∀ j : Fin (d / 2), ‖embedInt hd p₂ j - w₂ j‖ ≤ E₂) :
    (∀ i : Fin k, (rnsAdd B rct₁ rct₂ i).phase (s i) = castPoly (p₁ + p₂)) ∧
      ∀ j : Fin (d / 2), ‖embedInt hd (p₁ + p₂) j - (w₁ j + w₂ j)‖ ≤ E₁ + E₂ := by
  refine ⟨fun i => by rw [rnsAdd, Ciphertext.phase_add, hph₁ i, hph₂ i, map_add], fun j => ?_⟩
  rw [map_add, Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hE₁ j) (hE₂ j))

/-- Phase and canonical-embedding error bound for `rnsMulRelin`: parameterized by arbitrary complex
slot targets `w₁, w₂` (supporting distinct per-level scales `Δ₁, Δ₂`) with `‖w_r j‖ ≤ M_r` and
`‖σ(p_r) j - w_r j‖ ≤ E_r`. -/
theorem rnsMulRelin_phase_and_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e_rlk : Fin k → Negacyclic ℤ d)
    {B_ksk : ℕ} (hrlk : IsRNSRelinKey B s rlk e_rlk)
    (he_rlk : ∀ i r, |(e_rlk i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) (p₁ p₂ : Negacyclic ℤ d)
    (w₁ w₂ : Fin (d / 2) → ℂ) {M₁ M₂ E₁ E₂ : ℝ}
    (hph₁ : ∀ i, (rct₁ i).phase (s i) = castPoly p₁)
    (hph₂ : ∀ i, (rct₂ i).phase (s i) = castPoly p₂)
    (hM₁ : ∀ j : Fin (d / 2), ‖w₁ j‖ ≤ M₁) (hM₂ : ∀ j : Fin (d / 2), ‖w₂ j‖ ≤ M₂)
    (hE₁ : ∀ j : Fin (d / 2), ‖embedInt hd p₁ j - w₁ j‖ ≤ E₁)
    (hE₂ : ∀ j : Fin (d / 2), ‖embedInt hd p₂ j - w₂ j‖ ≤ E₂) :
    ∃ p' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsMulRelin B rlk rct₁ rct₂ i).phase (s i) = castPoly p') ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd p' j - w₁ j * w₂ j‖ ≤ rnsMulRelinError B d M₁ M₂ E₁ E₂ B_ksk := by
  obtain ⟨e_ks, hks_ph, hks_bd⟩ := rnsRelin_phase_and_noise_le s rlk e_rlk hrlk he_rlk
    fun i => tensorMul (rct₁ i) (rct₂ i)
  refine ⟨p₁ * p₂ + e_ks, fun i => ?_, fun j => ?_⟩
  · rw [rnsMulRelin, hks_ph i, phase_tensorMul, hph₁ i, hph₂ i, map_add, map_mul]
  · have hm {u v : ℂ} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) : ‖u * v‖ ≤ U * V :=
      (norm_mul u v).le.trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
    have hks_emb := norm_embedInt_le hd e_ks
      (B := ((d * (∑ i : Fin k, B.q i / 2) * B_ksk : ℕ) : ℝ))
      (fun r => by
        rw [← Int.cast_abs]
        simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hks_bd r)) j
    rw [show embedInt hd (p₁ * p₂ + e_ks) j - w₁ j * w₂ j =
        w₁ j * (embedInt hd p₂ j - w₂ j) + w₂ j * (embedInt hd p₁ j - w₁ j) +
          (embedInt hd p₁ j - w₁ j) * (embedInt hd p₂ j - w₂ j) + embedInt hd e_ks j by
      simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply]
      ring]
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (hm (hM₁ j) (hE₂ j)) (hm (hM₂ j) (hE₁ j))) (hm (hE₁ j) (hE₂ j))) hks_emb).trans ?_
    simp only [rnsMulRelinError, Nat.cast_mul]
    linarith [show (d : ℝ) * ((d : ℝ) * ((∑ i : Fin k, B.q i / 2 : ℕ) : ℝ) * (B_ksk : ℝ)) =
      (d : ℝ) ^ 2 * ((∑ i : Fin k, B.q i / 2 : ℕ) : ℝ) * (B_ksk : ℝ) by ring]

/-- Coefficientwise phase-scaling error bound for `rnsRescale`: drops `q_last = B.q (Fin.last k)`
without requiring `‖p‖_∞ < B.Q / 2`, producing an integer phase `p'` matching every limb of
`B.init` with `|p'_r - p_r / q_last| ≤ (1 / 2) * (1 + ∑ l, |s_l|)`. -/
theorem rnsRescale_phase_and_coeff_error_le {k d : ℕ} (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) (p : Negacyclic ℤ d)
    (hph : ∀ i : Fin (k + 1), (rct i).phase (castPoly s) = castPoly p) :
    ∃ p' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsRescale B rct i).phase (castPoly s) = castPoly p') ∧
      ∀ r : Fin d,
        |(p'.coeffs r : ℝ) - (p.coeffs r : ℝ) / (B.q (Fin.last k) : ℝ)| ≤
          (1 / 2 : ℝ) * (1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  set q_last := B.q (Fin.last k)
  let liftPoly (f : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) : Negacyclic ℤ d :=
    centerLiftPoly ((rnsPolyEquiv B d).symm f)
  have hlift (f : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) (i : Fin (k + 1)) :
      castPoly (q := B.q i) (liftPoly f) = f i := by
    rw [← rnsPolyEquiv_castPoly B, castPoly_centerLiftPoly, RingEquiv.apply_symm_apply]
  let a_int := liftPoly fun i => (rct i).mask
  let b_int := liftPoly fun i => (rct i).body
  have hphQ : castPoly (q := B.Q) (b_int - a_int * s) = castPoly (q := B.Q) p := by
    apply (rnsPolyEquiv B d).injective
    funext i
    rw [rnsPolyEquiv_castPoly, rnsPolyEquiv_castPoly, map_sub, map_mul, hlift _ i, hlift _ i]
    exact hph i
  obtain ⟨u, hu⟩ := exists_quot_of_castPoly_eq B.Q (b_int - a_int * s) p hphQ
  obtain ⟨ha_eq, hb_eq, -, herr_q⟩ := bgvRNSModDownPoly_phase_error_le B.init 1 q_last
    (B.q_pos (Fin.last k)) B.coprime_init_Q_last (Nat.coprime_one_left q_last) a_int b_int s
  let a' := bgvRNSModDownPolyInt 1 q_last a_int
  let b' := bgvRNSModDownPolyInt 1 q_last b_int
  refine ⟨b' - a' * s - (B.init.Q : ℤ) • u, fun i => ?_, fun r => ?_⟩
  · have hmod (f : ∀ l : Fin (k + 1), Negacyclic (ZMod (B.q l)) d)
        (heq : bgvRNSModDownPoly B.init 1 q_last (fun l => castPoly (liftPoly f))
          (castPoly (liftPoly f)) =
          rnsPolyEquiv B.init d (castPoly (bgvRNSModDownPolyInt 1 q_last (liftPoly f)))) :
        bgvRNSModDownPoly B.init 1 q_last (fun l => f l.castSucc) (f (Fin.last k)) i =
          castPoly (bgvRNSModDownPolyInt 1 q_last (liftPoly f)) :=
      (congrArg₂ (fun g h => bgvRNSModDownPoly B.init 1 q_last g h i)
        (funext fun l => (hlift f l.castSucc).symm :
          ((fun l : Fin k => f l.castSucc) : ∀ l, Negacyclic (ZMod (B.init.q l)) d) = _)
        (hlift f (Fin.last k)).symm).trans
        ((congrFun heq i).trans (rnsPolyEquiv_castPoly B.init _ i))
    change bgvRNSModDownPoly B.init 1 q_last
        (fun l => (rct l.castSucc).body) (rct (Fin.last k)).body i -
      bgvRNSModDownPoly B.init 1 q_last
        (fun l => (rct l.castSucc).mask) (rct (Fin.last k)).mask i * castPoly s = _
    rw [hmod _ ha_eq, hmod _ hb_eq, map_sub, map_sub, map_mul, castPoly_Q_smul B.init u i, sub_zero]
  · have hq_ne : (q_last : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.q_ne_zero (Fin.last k))
    have hsplit : ((b_int - a_int * s).coeffs r : ℝ) =
        (p.coeffs r : ℝ) + (B.init.Q : ℝ) * (q_last : ℝ) * (u.coeffs r : ℝ) := by
      have hZ := congrArg (fun g : Negacyclic ℤ d => g.coeffs r) hu
      rw [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, B.Q_eq_init_mul_last, Nat.cast_mul] at hZ
      exact_mod_cast hZ
    have heq_r : ((b' - a' * s - (B.init.Q : ℤ) • u).coeffs r : ℝ) - (p.coeffs r : ℝ) / q_last =
        ((b' - a' * s).coeffs r : ℝ) - ((b_int - a_int * s).coeffs r : ℝ) / q_last := by
      rw [hsplit, Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub, Negacyclic.coeffs_smul,
        Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    simpa only [heq_r, a', b', q_last, Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one, Rat.cast_sum,
      Nat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (herr_q r)

/-- Canonical-embedding phase-scaling error bound for `rnsRescale`: scales target `w` by
`1 / B.q (Fin.last k)` with error at most `E / B.q (Fin.last k) + rnsRescaleNoise s`. -/
theorem rnsRescale_phase_and_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) (p : Negacyclic ℤ d)
    (w : Fin (d / 2) → ℂ) {E : ℝ}
    (hph : ∀ i : Fin (k + 1), (rct i).phase (castPoly s) = castPoly p)
    (hE : ∀ j : Fin (d / 2), ‖embedInt hd p j - w j‖ ≤ E) :
    ∃ p' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsRescale B rct i).phase (castPoly s) = castPoly p') ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd p' j - w j / (B.q (Fin.last k) : ℂ)‖ ≤
          E / (B.q (Fin.last k) : ℝ) + rnsRescaleNoise s := by
  let q_last : ℝ := B.q (Fin.last k)
  have hq_pos : 0 < q_last := Nat.cast_pos.mpr (B.q_pos (Fin.last k))
  obtain ⟨p', hp', hcoeff⟩ := rnsRescale_phase_and_coeff_error_le B s rct p hph
  refine ⟨p', hp', fun j => ?_⟩
  let e_rs : Negacyclic ℝ d :=
    mapPoly (Int.castRingHom ℝ) p' - q_last⁻¹ • mapPoly (Int.castRingHom ℝ) p
  have he_emb : ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤ rnsRescaleNoise s := by
    refine (norm_canonicalEmbed_le d hd _
      (B := (1 / 2 : ℝ) * (1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|)) (fun r => ?_) j).trans_eq (by
      simp only [rnsRescaleNoise]
      ring)
    simp only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, e_rs,
      Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Int.coe_castRingHom, inv_mul_eq_div, q_last]
    exact hcoeff r
  rw [show embedInt hd p' j - w j / (B.q (Fin.last k) : ℂ) =
      (q_last : ℂ)⁻¹ * (embedInt hd p j - w j) +
        canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, e_rs, map_sub,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, div_eq_inv_mul, Complex.ofReal_inv, q_last, Complex.ofReal_natCast]
    ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ he_emb)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hE j) hq_pos.le

/-- Combined phase and canonical-embedding error bound for `rnsMulRescale`. -/
theorem rnsMulRescale_phase_and_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d)
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (e_rlk : Fin (k + 1) → Negacyclic ℤ d) {B_ksk : ℕ}
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk e_rlk)
    (he_rlk : ∀ i r, |(e_rlk i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) (p₁ p₂ : Negacyclic ℤ d)
    (w₁ w₂ : Fin (d / 2) → ℂ) {M₁ M₂ E₁ E₂ : ℝ}
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly p₁)
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly p₂)
    (hM₁ : ∀ j : Fin (d / 2), ‖w₁ j‖ ≤ M₁) (hM₂ : ∀ j : Fin (d / 2), ‖w₂ j‖ ≤ M₂)
    (hE₁ : ∀ j : Fin (d / 2), ‖embedInt hd p₁ j - w₁ j‖ ≤ E₁)
    (hE₂ : ∀ j : Fin (d / 2), ‖embedInt hd p₂ j - w₂ j‖ ≤ E₂) :
    ∃ p' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsMulRescale B rlk rct₁ rct₂ i).phase (castPoly s) = castPoly p') ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd p' j - (w₁ j * w₂ j) / (B.q (Fin.last k) : ℂ)‖ ≤
          rnsMulRescaleError B M₁ M₂ E₁ E₂ B_ksk s := by
  obtain ⟨p_mul, hp_mul, he_mul⟩ := rnsMulRelin_phase_and_error_le hd B (fun _ => castPoly s)
    rlk e_rlk hrlk he_rlk rct₁ rct₂ p₁ p₂ w₁ w₂ hph₁ hph₂ hM₁ hM₂ hE₁ hE₂
  exact rnsRescale_phase_and_error_le hd B s _ p_mul (fun j => w₁ j * w₂ j) hp_mul he_mul

/-- Approximate decryption error bound for `rnsDecrypt`, reusing `CKKS.decrypt_approx_error_le`:
if every limb has phase `castPoly p` with `‖p‖_∞ < B.Q / 2` and `‖σ(p) j - Δ * z j‖ ≤ E` for
`Δ > 0`, then `‖rnsDecrypt hd B Δ s rct j - z j‖ ≤ E / Δ`. -/
theorem rnsDecrypt_approx_error_le {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k) {Δ E : ℝ} (hΔ : 0 < Δ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) (p : Negacyclic ℤ d) (z : Fin (d / 2) → ℂ)
    (hph : ∀ i : Fin k, (rct i).phase (s i) = castPoly p)
    (hnowrap : ∀ r : Fin d, |(p.coeffs r : ℝ)| < (B.Q : ℝ) / 2)
    (herr : ∀ j : Fin (d / 2), ‖embedInt hd p j - (Δ : ℂ) * z j‖ ≤ E)
    (j : Fin (d / 2)) :
    ‖rnsDecrypt hd B Δ s rct j - z j‖ ≤ E / Δ := by
  let ctQ : Ciphertext d B.Q := ⟨0, (rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)⟩
  have hphQ_eq : ctQ.phase 0 = (rnsPolyEquiv B d).symm fun i => (rct i).phase (s i) := by
    simp [ctQ, Ciphertext.phase]
  have hphQ : ctQ.phase 0 = castPoly p := by
    apply (rnsPolyEquiv B d).injective
    funext i
    rw [hphQ_eq, RingEquiv.apply_symm_apply, rnsPolyEquiv_castPoly, hph i]
  simpa only [rnsDecrypt, decrypt_apply, hphQ_eq] using
    decrypt_approx_error_le hd hΔ 0 ctQ p z hphQ hnowrap herr j

/-- End-to-end approximate decryption bound for `rnsMulRescale` at output scale
`Δ_out = Δ₁ * Δ₂ / B.q (Fin.last k)` for power-of-two ring dimension `2 ^ m`. (Existence of a slot
index `j : Fin (2 ^ m / 2)` implies `1 ≤ m`.) -/
theorem rnsDecrypt_rnsMulRescale {k m : ℕ} (B : RNSBasis (k + 1)) (s : Negacyclic ℤ (2 ^ m))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext (2 ^ m) (B.q j))
    (e_rlk : Fin (k + 1) → Negacyclic ℤ (2 ^ m)) {B_ksk : ℕ}
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk e_rlk)
    (he_rlk : ∀ i r, |(e_rlk i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext (2 ^ m) (B.q i)) (p₁ p₂ : Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) {Δ₁ Δ₂ M₁ M₂ E₁ E₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly p₁)
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly p₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) p₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) p₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂)
    (hnowrap : (Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)) * (M₁ * M₂) +
      rnsMulRescaleError B (Δ₁ * M₁) (Δ₂ * M₂) E₁ E₂ B_ksk s < (B.init.Q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let Δ_out := Δ₁ * Δ₂ / (B.q (Fin.last k) : ℝ)
    ‖rnsDecrypt (pow_ne_zero m two_ne_zero) B.init Δ_out (fun _ => castPoly s)
        (rnsMulRescale B rlk rct₁ rct₂) j - z₁ j * z₂ j‖ ≤
      rnsMulRescaleError B (Δ₁ * M₁) (Δ₂ * M₂) E₁ E₂ B_ksk s / Δ_out := by
  intro Δ_out
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j)
  have hq_pos : (0 : ℝ) < B.q (Fin.last k) := Nat.cast_pos.mpr (B.q_pos (Fin.last k))
  have hΔ_out : 0 < Δ_out := by positivity
  have hscale (Δ : ℝ) (hΔ : 0 < Δ) (z : Fin (2 ^ m / 2) → ℂ) (M : ℝ) (hM : ∀ i, ‖z i‖ ≤ M) i :
      ‖(Δ : ℂ) * z i‖ ≤ Δ * M := by
    simpa [abs_of_pos hΔ] using mul_le_mul_of_nonneg_left (hM i) hΔ.le
  obtain ⟨p', hp', he'⟩ := rnsMulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) B s rlk
    e_rlk hrlk he_rlk rct₁ rct₂ p₁ p₂ (fun i => (Δ₁ : ℂ) * z₁ i) (fun i => (Δ₂ : ℂ) * z₂ i)
    hph₁ hph₂ (hscale Δ₁ hΔ₁ z₁ M₁ hM₁) (hscale Δ₂ hΔ₂ z₂ M₂ hM₂) hE₁ hE₂
  have herr (i : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) p' i - (Δ_out : ℂ) * (z₁ i * z₂ i)‖ ≤
        rnsMulRescaleError B (Δ₁ * M₁) (Δ₂ * M₂) E₁ E₂ B_ksk s := by
    simpa only [show (Δ_out : ℂ) * (z₁ i * z₂ i) =
        ((Δ₁ : ℂ) * z₁ i * ((Δ₂ : ℂ) * z₂ i)) / (B.q (Fin.last k) : ℂ) by
      simp only [Δ_out]
      push_cast
      ring] using he' i
  refine rnsDecrypt_approx_error_le (pow_ne_zero m two_ne_zero) B.init hΔ_out _ _ p'
    (fun i => z₁ i * z₂ i) hp' (fun r => (abs_coeffs_int_le_of_embedInt hm p' (fun i => ?_) r
      ).trans_lt hnowrap) herr j
  have hM12 (l : Fin (2 ^ m / 2)) : ‖z₁ l * z₂ l‖ ≤ M₁ * M₂ :=
    (norm_mul _ _).le.trans (mul_le_mul (hM₁ l) (hM₂ l) (norm_nonneg _)
      ((norm_nonneg _).trans (hM₁ l)))
  have hpl := hscale Δ_out hΔ_out (fun l => z₁ l * z₂ l) (M₁ * M₂) hM12 i
  linarith [norm_sub_norm_le (embedInt (pow_ne_zero m two_ne_zero) p' i)
    ((Δ_out : ℂ) * (z₁ i * z₂ i)), herr i]

/-! ### Witnesses -/

private def basis5711 : RNSBasis 3 where
  q := ![5, 7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem basis5711_cofactor (i : Fin 3) : basis5711.cofactor i = ![77, 55, 35] i := by
  rw [RNSBasis.cofactor_eq_natCast]
  fin_cases i <;> decide

private theorem basis5711_invZMod (i : Fin 3) :
    match i with
    | 0 => basis5711.invZMod 0 = 3
    | 1 => basis5711.invZMod 1 = 6
    | 2 => basis5711.invZMod 2 = 6 := by
  have h (l : Fin 3) : basis5711.cofactorNat l = ![77, 55, 35] l := by fin_cases l <;> decide
  match i with
  | 0 | 1 | 2 => exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [h]; decide)

-- Independent `decide` check of `rnsMulRelin` at `d = 2`, `B = [5, 7, 11]` (`Q = 385`),
-- nonzero non-constant `s = ![1, 2]`, nonzero masks, and nonzero RLK error `![1, 0]`, without
-- invoking `rnsMulRelin_phase_and_error_le`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    let e_rlk : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, 0]
    let rlk : Fin 3 → ∀ j : Fin 3, Ciphertext 2 (basis5711.q j) := fun i j =>
      let a : Negacyclic (ZMod (basis5711.q j)) 2 := castPoly (Negacyclic.ofCoeffs ![1, 1])
      ⟨a, a * castPoly s + basis5711.cofactor i • castPoly s ^ 2 + castPoly (e_rlk i)⟩
    let rct₁ := rnsEncrypt basis5711 (fun _ => castPoly s)
      (fun _ => castPoly (Negacyclic.ofCoeffs ![1, 0])) (Negacyclic.ofCoeffs ![2, 1]) 0
    let rct₂ := rnsEncrypt basis5711 (fun _ => castPoly s)
      (fun _ => castPoly (Negacyclic.ofCoeffs ![0, 1])) (Negacyclic.ofCoeffs ![1, 3]) 0
    basis5711.Q = 385 ∧
      ∀ i : Fin 3, (rnsMulRelin basis5711 rlk rct₁ rct₂ i).phase (castPoly s) =
        castPoly (Negacyclic.ofCoeffs ![-1, -1]) := by
  intro s e_rlk rlk rct₁ rct₂
  refine ⟨by decide, fun i => ?_⟩
  have hu (l : Fin 3) (r : Fin 2) :
      rnsCoeffCentered basis5711 (fun j => (tensorMul (rct₁ j) (rct₂ j)).c2.coeffs r) l =
        if r.val = 0 then 0 else ![-2, -1, -5] l := by
    match l with
    | 0 =>
      simp only [rnsCoeffCentered, tensorMul, rct₁, rct₂, rnsEncrypt, basis5711_invZMod 0]
      fin_cases r <;> decide
    | 1 =>
      simp only [rnsCoeffCentered, tensorMul, rct₁, rct₂, rnsEncrypt, basis5711_invZMod 1]
      fin_cases r <;> decide
    | 2 =>
      simp only [rnsCoeffCentered, tensorMul, rct₁, rct₂, rnsEncrypt, basis5711_invZMod 2]
      fin_cases r <;> decide
  have hct₁ (j : Fin 3) : rct₁ j =
      ⟨castPoly (Negacyclic.ofCoeffs ![1, 0]), castPoly (Negacyclic.ofCoeffs ![3, 3])⟩ := by
    refine congrArg (Ciphertext.mk _) ?_
    simp only [s, ← map_mul, ← map_add]
    exact congrArg castPoly (by decide)
  have hct₂ (j : Fin 3) : rct₂ j =
      ⟨castPoly (Negacyclic.ofCoeffs ![0, 1]), castPoly (Negacyclic.ofCoeffs ![-1, 4])⟩ := by
    refine congrArg (Ciphertext.mk _) ?_
    simp only [s, ← map_mul, ← map_add]
    exact congrArg castPoly (by decide)
  have hrlk (l j : Fin 3) : rlk l j = ⟨castPoly (Negacyclic.ofCoeffs ![1, 1]),
      castPoly (Negacyclic.ofCoeffs (![![-231, 311], ![-165, 223], ![-105, 143]] l))⟩ := by
    refine congrArg (Ciphertext.mk _) ?_
    simp only [s, e_rlk, ← map_pow, ← map_zsmul, ← map_mul, ← map_add]
    refine congrArg castPoly ?_
    rw [show (Negacyclic.ofCoeffs ![1, 2] : Negacyclic ℤ 2) ^ 2 = Negacyclic.ofCoeffs ![-3, 4]
        by decide,
      show (Negacyclic.ofCoeffs ![1, 1] : Negacyclic ℤ 2) * Negacyclic.ofCoeffs ![1, 2] =
        Negacyclic.ofCoeffs ![-1, 3] by decide]
    ext r
    simp only [basis5711_cofactor, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fin_cases l <;> fin_cases r <;> decide
  match i with
  | 0 | 1 | 2 =>
    rw [rnsMulRelin, rnsRelin]
    dsimp only
    simp_rw [hu]
    simp only [Fin.sum_univ_three, Fin.isValue, hrlk, hct₁, hct₂, tensorMul, s]
    decide

-- Independent `decide` check of `rnsRescale` dropping `q_last = 11` from `B = [5, 7, 11]` to
-- `B.init = [5, 7]` (`Q' = 35`) at `d = 2`, `s = ![1, 2]` (`‖s‖₁ = 3`), checking the rescaled
-- phase error `≤ (1 / 2) * (1 + 3)` directly without invoking `rnsRescale_phase_and_error_le`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    let p : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![23, -15]
    let rct_rs := rnsEncrypt basis5711 (fun _ => castPoly s)
      (fun _ => castPoly (Negacyclic.ofCoeffs ![9, -7])) p 0
    let p' : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    basis5711.init.Q = 35 ∧
      (∀ i : Fin 2, (rnsRescale basis5711 rct_rs i).phase (castPoly s) = castPoly p') ∧
      (∀ r : Fin 2, |(p'.coeffs r : ℚ) - (p.coeffs r : ℚ) / 11| ≤ (1 / 2 : ℚ) * (1 + 3)) := by
  have m0 : ((11 : ℕ) : ZMod (basis5711.q 0))⁻¹ = 1 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have m1 : ((11 : ℕ) : ZMod (basis5711.q 1))⁻¹ = 2 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have hinv11 : (1 : ZMod (basis5711.q (Fin.last 2)))⁻¹ = 1 := ZMod.inv_one _
  have hql : basis5711.q (Fin.last 2) = 11 := rfl
  intro s p rct_rs p'
  refine ⟨by decide, fun i => ?_, fun r => by fin_cases r <;> (simp only [p, p']; norm_num)⟩
  match i with
  | 0 =>
    dsimp only [rnsRescale, bgvRNSModDownPoly, bgvRNSModDown, bgvRNSModDownDelta, rct_rs,
      rnsEncrypt, RNSBasis.init]
    simp only [Nat.cast_one, hinv11, mul_one, hql, m0]
    decide
  | 1 =>
    dsimp only [rnsRescale, bgvRNSModDownPoly, bgvRNSModDown, bgvRNSModDownDelta, rct_rs,
      rnsEncrypt, RNSBasis.init]
    simp only [Nat.cast_one, hinv11, mul_one, hql, m1]
    decide

private def basisBig : RNSBasis 3 where
  q := ![1009, 1013, 1019]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

-- Non-collapsed joint-satisfiability instantiation (not an independent numeric evaluation) at
-- `d = 4` (`m = 2`, 2 slots), `B = [1009, 1013, 1019]`, `s = ![1, -1, 0, 1]` (`‖s‖₁ = 3`),
-- nonzero `e₁ = e₂ = e_rlk = ![1, 0, -1, 0]` (`B_ksk = B_e = 1`), distinct nonzero `z₁, z₂`,
-- `Δ₁ = Δ₂ = 1000`, directly instantiating `rnsRescale_phase_and_coeff_error_le`,
-- `rnsMulRescale_phase_and_error_le`, and `rnsDecrypt_rnsMulRescale` with relative error `< 1`.
private example :
    let hd := pow_ne_zero 2 two_ne_zero
    let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e_err : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a : ∀ i : Fin 3, Negacyclic (ZMod (basisBig.q i)) 4 :=
      fun _ => castPoly (Negacyclic.ofCoeffs ![3, 5, 7, 11])
    let rlk : Fin 3 → ∀ j : Fin 3, Ciphertext 4 (basisBig.q j) := fun i j =>
      ⟨a j, a j * castPoly s + basisBig.cofactor i • castPoly s ^ 2 + castPoly e_err⟩
    let z₁ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then 1 else -1
    let z₂ : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else 1
    let m₁ := encode (m := 2) (by decide) 1000 z₁
    let m₂ := encode (m := 2) (by decide) 1000 z₂
    let rct₁ := rnsEncrypt basisBig (fun _ => castPoly s) a m₁ e_err
    let rct₂ := rnsEncrypt basisBig (fun _ => castPoly s) a m₂ e_err
    let Δ_out : ℝ := 1000 * 1000 / (basisBig.q (Fin.last 2) : ℝ)
    let err := rnsMulRescaleError basisBig (1000 * 1) (1000 * 1) 6 6 1 s
    (∃ p' : Negacyclic ℤ 4,
      (∀ i : Fin 2, (rnsRescale basisBig rct₁ i).phase (castPoly s) = castPoly p') ∧
      ∀ r : Fin 4, |(p'.coeffs r : ℝ) - ((m₁ + e_err).coeffs r : ℝ) / 1019| ≤ 2) ∧
    (∃ p' : Negacyclic ℤ 4,
      (∀ i : Fin 2, (rnsMulRescale basisBig rlk rct₁ rct₂ i).phase (castPoly s) = castPoly p') ∧
      ∀ j, ‖embedInt hd p' j - ((1000 : ℂ) * z₁ j * ((1000 : ℂ) * z₂ j)) / 1019‖ ≤ err) ∧
    err / Δ_out < 1 ∧
    ∀ j : Fin (2 ^ 2 / 2),
      ‖rnsDecrypt hd basisBig.init Δ_out (fun _ => castPoly s)
        (rnsMulRescale basisBig rlk rct₁ rct₂) j - z₁ j * z₂ j‖ < 1 := by
  intro hd s e_err a rlk z₁ z₂ m₁ m₂ rct₁ rct₂ Δ_out err
  have he : ∀ r : Fin 4, |e_err.coeffs r| ≤ (1 : ℕ) := fun r => by fin_cases r <;> decide
  have hs1 : ∑ l : Fin 4, |(s.coeffs l : ℝ)| = 3 := by
    simp only [s, Fin.sum_univ_four]
    norm_num
  have hrlk : IsRNSRelinKey basisBig (fun _ => castPoly s) rlk (fun _ => e_err) := fun i j => by
    simp only [rlk, Ciphertext.phase]
    ring
  have henc (z : Fin (2 ^ 2 / 2) → ℂ) := rnsEncrypt_phase_and_error_le hd basisBig
    (fun _ => castPoly s) a (encode (m := 2) (by decide) 1000 z) e_err z
    (norm_embedInt_encode_sub_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 1000) z) he
  have hE₁ : ∀ j, ‖embedInt hd (m₁ + e_err) j - (1000 : ℂ) * z₁ j‖ ≤ 6 := fun j =>
    (henc z₁).2 j |>.trans (by norm_num)
  have hE₂ : ∀ j, ‖embedInt hd (m₂ + e_err) j - (1000 : ℂ) * z₂ j‖ ≤ 6 := fun j =>
    (henc z₂).2 j |>.trans (by norm_num)
  have hz₁ : ∀ j, ‖z₁ j‖ ≤ (1 : ℝ) := fun j => by simp only [z₁]; split_ifs <;> norm_num
  have hz₂ : ∀ j, ‖z₂ j‖ ≤ (1 : ℝ) := fun j => by simp only [z₂]; split_ifs <;> norm_num
  have hsum : ∑ i : Fin 3, basisBig.q i / 2 = 1519 := by decide
  have hQi : basisBig.init.Q = 1022117 := by decide
  have hql : basisBig.q (Fin.last 2) = 1019 := by decide
  have herr_lt : err < 44 := by
    simp only [err, rnsMulRescaleError, rnsMulRelinError, rnsRescaleNoise, hsum, hs1, hql]
    norm_num
  have hnowrap : Δ_out * (1 * 1) + err < (basisBig.init.Q : ℝ) / 2 := by
    rw [hQi]
    simp only [Δ_out, hql]
    norm_num
    linarith
  have hrel : err / Δ_out < 1 := by
    simp only [Δ_out, hql]
    rw [div_lt_one (by norm_num)]
    linarith
  have hsc (z : Fin (2 ^ 2 / 2) → ℂ) (hz : ∀ j, ‖z j‖ ≤ (1 : ℝ)) j :
      ‖(1000 : ℂ) * z j‖ ≤ 1000 * 1 := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left (hz j) (by norm_num : (0 : ℝ) ≤ 1000)
  refine ⟨?_, ?_, hrel, fun j => (rnsDecrypt_rnsMulRescale basisBig s rlk (fun _ => e_err) hrlk
      (fun _ => he) rct₁ rct₂ (m₁ + e_err) (m₂ + e_err) z₁ z₂ (by norm_num) (by norm_num)
      (henc z₁).1 (henc z₂).1 hz₁ hz₂ hE₁ hE₂ hnowrap j).trans_lt hrel⟩
  · simpa only [hql, hs1, Nat.cast_ofNat, show (1 / 2 : ℝ) * (1 + 3) = 2 by norm_num] using
      rnsRescale_phase_and_coeff_error_le basisBig s rct₁ (m₁ + e_err) (henc z₁).1
  · obtain ⟨p', hp', he'⟩ := rnsMulRescale_phase_and_error_le hd basisBig s rlk (fun _ => e_err)
      hrlk (fun _ => he) rct₁ rct₂ (m₁ + e_err) (m₂ + e_err)
      (fun j => (1000 : ℂ) * z₁ j) (fun j => (1000 : ℂ) * z₂ j)
      (henc z₁).1 (henc z₂).1 (hsc z₁ hz₁) (hsc z₂ hz₂) hE₁ hE₂
    exact ⟨p', hp', fun j => by
      rw [← show (basisBig.q (Fin.last 2) : ℂ) = 1019 by exact_mod_cast hql]
      exact he' j⟩

end Cslib.Crypto.RLWE.CKKS
