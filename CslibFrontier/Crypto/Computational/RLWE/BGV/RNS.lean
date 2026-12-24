/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
public import CslibFrontier.Init

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pure-RNS Leveled BGV Homomorphic Encryption

Formalizes pure-RNS leveled Brakerski–Gentry–Vaikuntanathan (BGV) encryption, relinearized
multiplication, prime-dropping modulus switching, and decryption over an `RNSBasis k` at an
arbitrary plaintext modulus `t : ℕ` (background: [BrakerskiGentryVaikuntanathan2014],
[HaleviPolyakovShoup2019], [BajardEynardHasanZucca2017]).

A level-`k` RNS-BGV ciphertext over `B : RNSBasis k` is represented limbwise as
`∀ i : Fin k, Ciphertext d (B.q i)`, so all homomorphic operations act strictly on limb residues
without reconstructing elements of `ZMod B.Q`:

1. **Encryption and addition** (`rnsEncrypt`, `rnsAdd_phase_and_noise_le`): limbwise `BGV.encrypt`
   and componentwise addition via the existing `Pi.instAdd` (`rct₁ + rct₂`).
2. **Relinearized multiplication** (`rnsMulRelin`, `rnsMulRelinNoiseBound`,
   `rnsMulRelin_phase_and_noise_le`): limbwise `tensorMul` followed by the shared
   `Cslib.Crypto.RLWE.rnsRelin` using a `t`-scaled `IsRNSRelinKey`, adding integer noise bounded by
   `t * (d * (∑ i, B.q i / 2) * B_ksk)`.
3. **Prime-dropping modulus switching** (`rnsModSwitch`, `rnsModSwitchNoiseBound`,
   `rnsModSwitch_phase_and_noise_le`): drops `q_last = B.q (Fin.last k)` from `B : RNSBasis (k + 1)`
   to `B.init` via `Cslib.Crypto.RLWE.bgvRNSModDownCt B t`, canceling the CRT wrap polynomial
   modulo `t` and shrinking the `ℓ_∞` noise bound by `q_last` plus
   `(t / 2) * (1 + ∑ l, |s_l|)`.
4. **Combined multiplication-and-mod-switch and decryption** (`rnsMulModSwitch`,
   `rnsMulModSwitch_phase_and_noise_le`, `rnsDecrypt`, `rnsDecrypt_correct`,
   `rnsDecrypt_rnsEncrypt`, `rnsDecrypt_rnsModSwitch`, `rnsDecrypt_rnsMulModSwitch`): CRT-lifts
   limb phases and delegates to `BGV.decrypt` (kept unexposed, matching
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/RNS.lean`).

## Scope

This module contrasts with:
* `CslibFrontier.Crypto.Computational.RLWE.BGV.Basic`: single-modulus BGV encryption, decryption,
  and homomorphic operations.
* `CslibFrontier.Crypto.Computational.RLWE.BGV`: single-modulus leveled BGV and security
  reductions.
* `CslibFrontier.Crypto.Computational.RLWE.BFV.RNS`: full-RNS exact BFV over the same
  `∀ i, Ciphertext d (B.q i)` representation.
* `CslibFrontier.Crypto.Computational.RLWE.CKKS.RNS`: full-RNS approximate CKKS over the same
  representation.
* `CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`: shared CRT equivalences,
  `bgvRNSModDownCt`, `bgvRNSModDownPoly`, and `rnsRelin`.

Pure-RNS relinearization uses centered CRT digits without a special prime, so key-switching noise
scales linearly with `t * ∑ i, B.q i / 2`. Hybrid key switching, NTT, rotations, RNS-native
decryption without `rnsPolyEquiv`, sampling, and security reductions are out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.rnsEncrypt`, `Cslib.Crypto.RLWE.BGV.rnsEncrypt_phase`: limbwise
  symmetric BGV encryption over `RNSBasis k` and its exact phase unfolding.
* `Cslib.Crypto.RLWE.BGV.rnsMulRelin`, `Cslib.Crypto.RLWE.BGV.rnsMulRelinNoiseBound`: pure-RNS
  multiplication with `t`-scaled relinearization and its computable `ℕ` noise bound.
* `Cslib.Crypto.RLWE.BGV.rnsModSwitch`, `Cslib.Crypto.RLWE.BGV.rnsModSwitchNoiseBound`: pure-RNS
  prime-dropping BGV modulus switching via `bgvRNSModDownCt` and its computable `ℕ` noise bound.
* `Cslib.Crypto.RLWE.BGV.rnsMulModSwitch`: combined `rnsMulRelin` followed by `rnsModSwitch`.
* `Cslib.Crypto.RLWE.BGV.rnsDecrypt`: decryption by CRT-lifting limb phases into `ZMod B.Q` and
  applying `BGV.decrypt` (unexposed).

## Main results

* `Cslib.Crypto.RLWE.BGV.rnsAdd_phase_and_noise_le`: additive phase and `ℓ_∞` noise bound directly
  on `rct₁ + rct₂`.
* `Cslib.Crypto.RLWE.BGV.rnsMulRelin_phase_and_noise_le`: phase identity and `ℓ_∞` noise bound for
  `rnsMulRelin` under a `t`-scaled `IsRNSRelinKey`.
* `Cslib.Crypto.RLWE.BGV.rnsModSwitch_phase_and_noise_le`: residue relation and exact `ℚ`/`ℕ`
  `ℓ_∞` noise bounds for `rnsModSwitch`.
* `Cslib.Crypto.RLWE.BGV.rnsMulModSwitch_phase_and_noise_le`: combined phase, residue, and noise
  bounds for `rnsMulModSwitch`.
* `Cslib.Crypto.RLWE.BGV.rnsDecrypt_correct`, `Cslib.Crypto.RLWE.BGV.rnsDecrypt_rnsEncrypt`,
  `Cslib.Crypto.RLWE.BGV.rnsDecrypt_rnsModSwitch`,
  `Cslib.Crypto.RLWE.BGV.rnsDecrypt_rnsMulModSwitch`: decryption correctness for bounded-noise,
  fresh, modulus-switched, and multiplied-and-switched RNS-BGV ciphertexts.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83--105, Springer, 2019.
* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, Lecture Notes in Computer Science, pp. 423--442, Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto.RLWE Finset

/-! ### 1. Pure-RNS BGV Operations and Noise Bounds -/

/-- Limbwise symmetric BGV encryption over an `RNSBasis k` reusing `BGV.encrypt`. -/
@[expose] def rnsEncrypt {k d : ℕ} (t : ℕ) (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => encrypt t (s i) (a i) e m

/-- Exact limbwise decryption phase of `rnsEncrypt`. -/
theorem rnsEncrypt_phase {k d : ℕ} (t : ℕ) (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (i : Fin k) :
    (rnsEncrypt t B s a e m i).phase (s i) = castPoly (centerLiftPoly m + (t : ℤ) • e) :=
  phase_encrypt t (s i) (a i) e m

/-- Pure-RNS BGV multiplication: limbwise `tensorMul` followed by shared `RLWE.rnsRelin`. -/
@[expose] def rnsMulRelin {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    ∀ i : Fin k, Ciphertext d (B.q i) :=
  rnsRelin B rlk fun i => tensorMul (rct₁ i) (rct₂ i)

/-- Computable `ℓ_∞` noise bound for `rnsMulRelin` with a `t`-scaled `IsRNSRelinKey`. -/
@[expose] def rnsMulRelinNoiseBound {k : ℕ} (B : RNSBasis k) (d t B₁ B₂ B_ksk : ℕ) : ℕ :=
  d * B₁ * B₂ + t * (d * (∑ i : Fin k, B.q i / 2) * B_ksk)

/-- Pure-RNS prime-dropping BGV modulus switch from `B : RNSBasis (k + 1)` to `B.init`,
delegating to `Cslib.Crypto.RLWE.bgvRNSModDownCt B t`. -/
@[expose] def rnsModSwitch {k d : ℕ} (t : ℕ) (B : RNSBasis (k + 1))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ∀ i : Fin k, Ciphertext d (B.init.q i) :=
  bgvRNSModDownCt B t rct

/-- Computable `ℕ` floor `ℓ_∞` noise bound for `rnsModSwitch` dropping `q_last = B.q (Fin.last k)`:
`⌊(2 * B_v + q_last * t * (1 + ∑ l, |s_l|)) / (2 * q_last)⌋`. -/
@[expose] def rnsModSwitchNoiseBound {k d : ℕ} (B : RNSBasis (k + 1)) (t B_v : ℕ)
    (s : Negacyclic ℤ d) : ℕ :=
  (2 * B_v + B.q (Fin.last k) * t * (1 + ∑ l : Fin d, (s.coeffs l).natAbs)) /
    (2 * B.q (Fin.last k))

/-- Combined pure-RNS BGV multiplication, relinearization, and prime-dropping modulus switch. -/
@[expose] def rnsMulModSwitch {k d : ℕ} (t : ℕ) (B : RNSBasis (k + 1))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ∀ i : Fin k, Ciphertext d (B.init.q i) :=
  rnsModSwitch t B (rnsMulRelin B rlk rct₁ rct₂)

/-- RNS-BGV decryption: CRT-lifts the limbwise phases into `ZMod B.Q` and applies `BGV.decrypt`. -/
noncomputable def rnsDecrypt {k d : ℕ} (t : ℕ) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) : Negacyclic (ZMod t) d :=
  decrypt t 0 ⟨0, (rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)⟩

/-! ### 2. Phase Identities and Noise Bounds -/

/-- Additive limbwise phase and `ℓ_∞` noise bound directly on `rct₁ + rct₂`. -/
theorem rnsAdd_phase_and_noise_le {k d t B₁ B₂ : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i))
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ∀ i, (rct₁ i).phase (s i) = castPoly v₁)
    (hph₂ : ∀ i, (rct₂ i).phase (s i) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ r : Fin d, |v₁.coeffs r| ≤ B₁) (hv₂ : ∀ r : Fin d, |v₂.coeffs r| ≤ B₂) :
    (∀ i, ((rct₁ + rct₂) i).phase (s i) = castPoly (v₁ + v₂)) ∧
      castPoly (q := t) (v₁ + v₂) = m₁ + m₂ ∧
      ∀ r : Fin d, |(v₁ + v₂).coeffs r| ≤ (B₁ + B₂ : ℕ) :=
  ⟨fun i => by
      change (rct₁ i + rct₂ i).phase (s i) = castPoly (v₁ + v₂)
      rw [Ciphertext.phase_add, hph₁ i, hph₂ i, map_add],
    by rw [map_add, hm₁, hm₂],
    fun r => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (hv₁ r) (hv₂ r))⟩

/-- Exact phase identity and `ℓ_∞` noise bound for `rnsMulRelin` under a `t`-scaled
`IsRNSRelinKey`, reusing `rnsRelin_phase_eq` and `abs_rnsRelinNoise_le`. -/
theorem rnsMulRelin_phase_and_noise_le {k d t B₁ B₂ B_ksk : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e_k : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B s rlk fun i => (t : ℤ) • e_k i)
    (he_k : ∀ i r, |(e_k i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i))
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ∀ i, (rct₁ i).phase (s i) = castPoly v₁)
    (hph₂ : ∀ i, (rct₂ i).phase (s i) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ r : Fin d, |v₁.coeffs r| ≤ B₁) (hv₂ : ∀ r : Fin d, |v₂.coeffs r| ≤ B₂) :
    ∃ v' : Negacyclic ℤ d,
      (∀ i, (rnsMulRelin B rlk rct₁ rct₂ i).phase (s i) = castPoly v') ∧
      castPoly (q := t) v' = m₁ * m₂ ∧
      ∀ r : Fin d, |v'.coeffs r| ≤ rnsMulRelinNoiseBound B d t B₁ B₂ B_ksk := by
  let qct : ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d := fun i => tensorMul (rct₁ i) (rct₂ i)
  have hsmul : rnsRelinNoise B qct (fun i => (t : ℤ) • e_k i) =
      (t : ℤ) • rnsRelinNoise B qct e_k := by
    simp only [rnsRelinNoise, mul_smul_comm, smul_sum]
  refine ⟨v₁ * v₂ + (t : ℤ) • rnsRelinNoise B qct e_k, fun i => ?_, ?_, fun r => ?_⟩
  · rw [rnsMulRelin, rnsRelin_phase_eq s rlk _ hrlk qct i, hsmul,
      phase_tensorMul, hph₁ i, hph₂ i, map_add, map_mul]
  · rw [map_add, map_mul, hm₁, hm₂, castPoly_smul_self, add_zero]
  · have hks := abs_natSmul_coeffs_le (t := t) (abs_rnsRelinNoise_le he_k qct) r
    have hmul := abs_negacyclicMul_le hv₁ hv₂ r
    rw [← Negacyclic.coeffs_mul] at hmul
    simpa only [rnsMulRelinNoiseBound, Negacyclic.coeffs_add, Pi.add_apply,
      Nat.cast_add, Nat.cast_mul] using (abs_add_le _ _).trans (add_le_add hmul hks)

private theorem rnsModSwitch_int_bound {q_last t B_v d : ℕ} {v'_r : ℤ} {s : Negacyclic ℤ d}
    (hq : 0 < q_last)
    (htri : |(v'_r : ℚ)| ≤
      (B_v : ℚ) / (q_last : ℕ) + ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|)) :
    |v'_r| ≤ ((2 * B_v + q_last * t * (1 + ∑ l : Fin d, (s.coeffs l).natAbs)) /
      (2 * q_last) : ℕ) := by
  have hq_ne : (q_last : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hsum : (∑ l : Fin d, |(s.coeffs l : ℚ)|) = ((∑ l : Fin d, (s.coeffs l).natAbs : ℕ) : ℚ) := by
    simp only [Nat.cast_sum]
    exact sum_congr rfl fun l _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hmulQ := mul_le_mul_of_nonneg_left (hsum ▸ htri) (show (0 : ℚ) ≤ 2 * q_last by positivity)
  have hZ : (((2 * q_last : ℕ) : ℤ) * |v'_r|) ≤
      ((2 * B_v + q_last * t * (1 + ∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) : ℤ) :=
    Int.cast_le (R := ℚ).mp <| by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_abs, Int.cast_natCast]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hmulQ ⊢
      exact hmulQ.trans_eq (by field_simp)
  rw [Int.natCast_ediv]
  exact (Int.le_ediv_iff_mul_le (by positivity)).mpr (by linarith)

/-- Pure-RNS prime-dropping BGV modulus switching correctness and sharp `ℚ`/`ℕ` `ℓ_∞` noise bounds:
given `Nat.Coprime t (B.q (Fin.last k))` and limbwise phase `castPoly v` with `castPoly v = m`
mod `t` and `‖v‖_∞ ≤ B_v`, `rnsModSwitch` yields an integer phase `v'` matching every limb of
`B.init`, satisfying `q_last • castPoly (q := t) v' = m`, the rational bound
`|v'_r| ≤ B_v / q_last + (t / 2) * (1 + ∑ l, |s_l|)`, and the computable integer bound
`rnsModSwitchNoiseBound B t B_v s`. -/
theorem rnsModSwitch_phase_and_noise_le {k d t B_v : ℕ} (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (hcop_t : Nat.Coprime t (B.q (Fin.last k)))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i))
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ∀ i : Fin (k + 1), (rct i).phase (castPoly s) = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ r : Fin d, |v.coeffs r| ≤ B_v) :
    ∃ v' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsModSwitch t B rct i).phase (castPoly s) = castPoly v') ∧
      ((B.q (Fin.last k) : ZMod t) • castPoly (q := t) v' = m) ∧
      (∀ r : Fin d, |(v'.coeffs r : ℚ)| ≤
        (B_v : ℚ) / (B.q (Fin.last k) : ℕ) +
          ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|)) ∧
      (∀ r : Fin d, |v'.coeffs r| ≤ rnsModSwitchNoiseBound B t B_v s) := by
  obtain ⟨v', hph', hmod, herr_q⟩ :=
    bgvRNSModDownCt_phase_and_error_le B t s hcop_t rct v hph
  have hrat (r : Fin d) : |(v'.coeffs r : ℚ)| ≤ (B_v : ℚ) / (B.q (Fin.last k) : ℕ) +
      ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|) := by
    have hqQ : (0 : ℚ) < (B.q (Fin.last k) : ℕ) := Nat.cast_pos.mpr (B.q_pos (Fin.last k))
    have hdiv :
        |(v.coeffs r : ℚ) / (B.q (Fin.last k) : ℕ)| ≤ (B_v : ℚ) / (B.q (Fin.last k) : ℕ) := by
      rw [abs_div, abs_of_pos hqQ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hv r) hqQ.le
    have hsub := sub_add_cancel (v'.coeffs r : ℚ) ((v.coeffs r : ℚ) / (B.q (Fin.last k) : ℕ))
    linarith [herr_q r, hsub ▸
      abs_add_le ((v'.coeffs r : ℚ) - (v.coeffs r : ℚ) / (B.q (Fin.last k) : ℕ))
        ((v.coeffs r : ℚ) / (B.q (Fin.last k) : ℕ))]
  refine ⟨v', hph', ?_, hrat, fun r => rnsModSwitch_int_bound (B.q_pos (Fin.last k)) (hrat r)⟩
  rw [← hm]
  ext r
  simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] using
    (ZMod.intCast_eq_intCast_iff _ _ t).mpr (hmod r)

/-- Phase, residue, and computable `ℕ` noise bound for `rnsMulModSwitch` (combining
`rnsMulRelin_phase_and_noise_le` and `rnsModSwitch_phase_and_noise_le`). -/
theorem rnsMulModSwitch_phase_and_noise_le {k d t B₁ B₂ B_ksk : ℕ} (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (hcop_t : Nat.Coprime t (B.q (Fin.last k)))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (e_k : Fin (k + 1) → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk fun i => (t : ℤ) • e_k i)
    (he_k : ∀ i r, |(e_k i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i))
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly v₁)
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ r : Fin d, |v₁.coeffs r| ≤ B₁) (hv₂ : ∀ r : Fin d, |v₂.coeffs r| ≤ B₂) :
    ∃ v' : Negacyclic ℤ d,
      (∀ i : Fin k, (rnsMulModSwitch t B rlk rct₁ rct₂ i).phase (castPoly s) = castPoly v') ∧
      ((B.q (Fin.last k) : ZMod t) • castPoly (q := t) v' = m₁ * m₂) ∧
      ∀ r : Fin d, |v'.coeffs r| ≤
        rnsModSwitchNoiseBound B t (rnsMulRelinNoiseBound B d t B₁ B₂ B_ksk) s := by
  obtain ⟨v_mul, hph_mul, hm_mul, hbd_mul⟩ := rnsMulRelin_phase_and_noise_le B
    (fun i => castPoly s) rlk e_k hrlk he_k rct₁ rct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  obtain ⟨v', hph', hm', -, hbd'⟩ := rnsModSwitch_phase_and_noise_le B s hcop_t
    (rnsMulRelin B rlk rct₁ rct₂) v_mul (m₁ * m₂) hph_mul hm_mul hbd_mul
  exact ⟨v', hph', hm', hbd'⟩

/-! ### 3. RNS-BGV Decryption Correctness -/

/-- Decryption correctness for any RNS-BGV ciphertext whose limb phases match `castPoly v` with
`castPoly (q := t) v = m` and `2 * B_v < B.Q`. -/
theorem rnsDecrypt_correct {k d t B_v : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i))
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ∀ i, (rct i).phase (s i) = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ r : Fin d, |v.coeffs r| ≤ B_v)
    (hQ : 2 * B_v < B.Q) :
    rnsDecrypt t B s rct = m := by
  have hlift : ((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)) = castPoly (q := B.Q) v :=
    rnsPolyEquiv_symm_eq_castPoly B _ v hph
  refine decrypt_of_phase 0 _ v m ?_ hm fun r => ?_
  · rw [Ciphertext.phase, mul_zero, sub_zero, hlift]
  · have := hv r
    omega

/-- Decryption correctness for fresh `rnsEncrypt` ciphertexts under
`2 * (t / 2 + t * B_e) < B.Q`. -/
theorem rnsDecrypt_rnsEncrypt {k d t B_e : ℕ} [NeZero t] (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (he : ∀ r : Fin d, |e.coeffs r| ≤ B_e) (hQ : 2 * (t / 2 + t * B_e) < B.Q) :
    rnsDecrypt t B s (rnsEncrypt t B s a e m) = m :=
  rnsDecrypt_correct B s _ (centerLiftPoly m + (t : ℤ) • e) m (rnsEncrypt_phase t B s a e m)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun r => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (abs_centerLiftPoly_le m r)
          (abs_natSmul_coeffs_le he r)))
    hQ

/-- General decryption correctness for `rnsModSwitch`: for any `Nat.Coprime t q_last`, recovers
`(q_last : ZMod t)⁻¹ • m` whenever `2 * rnsModSwitchNoiseBound B t B_v s < B.init.Q`. -/
theorem rnsDecrypt_rnsModSwitch {k d t B_v : ℕ} (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (hcop_t : Nat.Coprime t (B.q (Fin.last k)))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i))
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ∀ i : Fin (k + 1), (rct i).phase (castPoly s) = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ r : Fin d, |v.coeffs r| ≤ B_v)
    (hQ : 2 * rnsModSwitchNoiseBound B t B_v s < B.init.Q) :
    rnsDecrypt t B.init (fun _ => castPoly s) (rnsModSwitch t B rct) =
      (B.q (Fin.last k) : ZMod t)⁻¹ • m := by
  obtain ⟨v', hph', hqm, -, hbd'⟩ := rnsModSwitch_phase_and_noise_le B s hcop_t rct v m hph hm hv
  have hmod : castPoly (q := t) v' = (B.q (Fin.last k) : ZMod t)⁻¹ • m := by
    rw [← hqm, smul_smul, mul_comm, ZMod.coe_mul_inv_eq_one _ hcop_t.symm, one_smul]
  exact rnsDecrypt_correct B.init (fun _ => castPoly s) _ v' _ hph' hmod hbd' hQ

/-- Direct decryption correctness for `rnsMulModSwitch` when `B.q (Fin.last k) ≡ 1 [MOD t]`:
recovers `m₁ * m₂` exactly whenever
`2 * rnsModSwitchNoiseBound B t (rnsMulRelinNoiseBound B d t B₁ B₂ B_ksk) s < B.init.Q`. -/
theorem rnsDecrypt_rnsMulModSwitch {k d t B₁ B₂ B_ksk : ℕ} (B : RNSBasis (k + 1))
    (s : Negacyclic ℤ d) (h1 : B.q (Fin.last k) ≡ 1 [MOD t])
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (e_k : Fin (k + 1) → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk fun i => (t : ℤ) • e_k i)
    (he_k : ∀ i r, |(e_k i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i))
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly v₁)
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ r : Fin d, |v₁.coeffs r| ≤ B₁) (hv₂ : ∀ r : Fin d, |v₂.coeffs r| ≤ B₂)
    (hQ : 2 * rnsModSwitchNoiseBound B t (rnsMulRelinNoiseBound B d t B₁ B₂ B_ksk) s < B.init.Q) :
    rnsDecrypt t B.init (fun _ => castPoly s) (rnsMulModSwitch t B rlk rct₁ rct₂) = m₁ * m₂ := by
  have hcop_t : Nat.Coprime t (B.q (Fin.last k)) :=
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using h1)).symm
  obtain ⟨v', hph', hqm, hbd'⟩ := rnsMulModSwitch_phase_and_noise_le B s hcop_t rlk e_k hrlk he_k
    rct₁ rct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  have hq1 : (B.q (Fin.last k) : ZMod t) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ t).mpr h1
  rw [hq1, one_smul] at hqm
  exact rnsDecrypt_correct B.init (fun _ => castPoly s) _ v' (m₁ * m₂) hph' hqm hbd' hQ

/-! ### 4. Joint-Satisfiability and Boundary Witnesses -/

-- Witness 1: Non-collapsed `d = 2, t = 3, k = 2` (`B = ![1009, 1021, 1033]`, all `≡ 1 [MOD 3]`)
-- instantiation of `rnsDecrypt_rnsMulModSwitch` with nonzero ternary `s = ![1, -1]`, nonzero
-- `m₁ * m₂ ≠ 0`, `e₁ = e₂ = 1`, `B_ksk = 1`, checking genuine noise shrinkage `9212 → 13`.
private example :
    let B : RNSBasis 3 :=
      { q := ![1009, 1021, 1033]
        hq := by intro i; fin_cases i <;> decide
        hcop := by
          intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e_k : Fin 3 → Negacyclic ℤ 2 := fun _ => 1
    let rlk : Fin 3 → ∀ j : Fin 3, Ciphertext 2 (B.q j) := fun i j =>
      ⟨0, B.cofactor i • (castPoly (q := B.q j) s) ^ 2 + castPoly ((3 : ℤ) • e_k i)⟩
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    let rct₁ := rnsEncrypt 3 B (fun _ => castPoly s) (fun _ => 0) 1 m₁
    let rct₂ := rnsEncrypt 3 B (fun _ => castPoly s) (fun _ => 0) 1 m₂
    m₁ * m₂ ≠ 0 ∧
      rnsMulRelinNoiseBound B 2 3 4 4 1 = 9212 ∧
      rnsModSwitchNoiseBound B 3 (rnsMulRelinNoiseBound B 2 3 4 4 1) s = 13 ∧
      rnsDecrypt 3 B.init (fun _ => castPoly s) (rnsMulModSwitch 3 B rlk rct₁ rct₂) = m₁ * m₂ := by
  intro B s e_k rlk m₁ m₂ rct₁ rct₂
  have hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk fun i => (3 : ℤ) • e_k i := fun i j => by
    dsimp only [rlk, Ciphertext.phase]
    rw [zero_mul, sub_zero]
  have he1 : ∀ r : Fin 2, |(1 : Negacyclic ℤ 2).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]; split_ifs <;> simp
  have hm_bd (m : Negacyclic (ZMod 3) 2) (r : Fin 2) :
      |(centerLiftPoly m + (3 : ℤ) • (1 : Negacyclic ℤ 2)).coeffs r| ≤ (4 : ℕ) := by
    have h1 := abs_centerLiftPoly_le m r
    have h2 := abs_natSmul_coeffs_le (t := 3) he1 r
    have htri := abs_add_le ((centerLiftPoly m).coeffs r)
      (((3 : ℤ) • (1 : Negacyclic ℤ 2)).coeffs r)
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    change _ ≤ (4 : ℤ)
    change |(centerLiftPoly m).coeffs r| ≤ 1 at h1
    change |((3 : ℤ) • (1 : Negacyclic ℤ 2)).coeffs r| ≤ 3 at h2
    linarith
  have hres := rnsDecrypt_rnsMulModSwitch B s (by decide) rlk e_k hrlk (fun _ => he1)
    rct₁ rct₂ _ _ m₁ m₂
    (rnsEncrypt_phase 3 B _ _ 1 m₁) (rnsEncrypt_phase 3 B _ _ 1 m₂)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (hm_bd m₁) (hm_bd m₂) (by decide)
  refine ⟨?_, by decide, by decide, hres⟩
  intro h0
  have h := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 0) h0
  have hmul0 : (m₁ * m₂).coeffs 0 = (1 : ZMod 3) := by decide
  rw [hmul0, Negacyclic.coeffs_zero, Pi.zero_apply] at h
  exact one_ne_zero h

-- Witness 2: Real `rnsDecrypt` wrap-around failure on `B = ![7, 13]` (`B.Q = 91`) when
-- `v = 46 • 1` violates `2 * 46 < 91`: `(46 : ZMod 91).valMinAbs = -45 ≡ 0 [MOD 3]` while
-- `castPoly (q := 3) v = 1`.
private example :
    let B : RNSBasis 2 :=
      { q := ![7, 13]
        hq := by intro i; fin_cases i <;> decide
        hcop := by
          intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let v : Negacyclic ℤ 2 := (46 : ℤ) • 1
    let rct : ∀ i : Fin 2, Ciphertext 2 (B.q i) := fun _ => ⟨0, castPoly v⟩
    B.Q = 91 ∧ ¬ (2 * 46 < B.Q) ∧
      (∀ i, (rct i).phase 0 = castPoly v) ∧
      rnsDecrypt 3 B 0 rct ≠ castPoly (q := 3) v := by
  intro B v rct
  have hQ : B.Q = 91 := by decide
  have hlift : ((rnsPolyEquiv B 2).symm fun i =>
      (rct i).phase ((0 : ∀ j, Negacyclic (ZMod (B.q j)) 2) i)) = castPoly (q := B.Q) v := by
    apply (rnsPolyEquiv B 2).injective
    funext i
    rw [RingEquiv.apply_symm_apply, rnsPolyEquiv_castPoly]
    simp [rct, Ciphertext.phase]
  refine ⟨hQ, by omega, fun _ => by simp [rct, Ciphertext.phase], fun heq => ?_⟩
  have h0 := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 0) heq
  dsimp only [rnsDecrypt, decrypt] at h0
  rw [Ciphertext.phase, mul_zero, sub_zero, hlift] at h0
  have hval : ((46 : ZMod B.Q).valMinAbs : ZMod 3) = 0 := by decide
  have h1 : (46 : ZMod 3) = 1 := by decide
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, v,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one, Fin.val_zero,
    ↓reduceIte, mul_one, Int.cast_ofNat] at h0
  rw [hval, h1] at h0
  exact zero_ne_one h0

end Cslib.Crypto.RLWE.BGV
