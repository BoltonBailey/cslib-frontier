/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Key CKKS Approximate Arithmetic, Rescaling, and Smudging Decryption

Stacks `n`-party Cheon–Kim–Kim–Song (CKKS) approximate arithmetic [CheonKimKimSong2017],
modulus rescaling, 1-round partial decryption, and single-honest-party smudging simulation
[AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018] on top of
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic` (`MKCiphertext`, `mkRelin`, `mkPartial`,
`mkCombine`, `mkPartial_closeTo_singleHonest` at `η = 1`) and
`CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding` (`embedInt`, `encode`, `decode`).

## Scope

* Deterministic worst-case canonical-embedding bounds for `n`-party multi-key CKKS operations over
  `Negacyclic (ZMod q) d`: coefficientwise modulus rescaling (`mkRescale`,
  `mkRescale_phase_and_error_le`), homomorphic addition (`mkCKKSAdd_phase_and_error_le` on
  `MKCiphertext.add`), relinearized multiplication (`mkCKKSMulRelin_phase_and_error_le`), combined
  multiplication-relinearization-rescaling (`mkCKKSMulRescale`, `mkCKKSMulRescaleErr`,
  `mkCKKSMulRescale_phase_and_error_le`), and combined 1-round partial decryption (`mkCKKSDecrypt`,
  `mkCKKSDecrypt_approx_error_le`, `mkCKKSDecrypt_mulRescale`).
* Unconditional single-honest-party smudging simulation against `n - 1` corrupt parties for `η = 1`
  follows directly from `mkPartial_closeTo_singleHonest 1`;
  `mkCKKSMulRescale_partial_closeTo_singleHonest` bridges canonical-embedding product error bounds
  through `abs_coeffs_int_le_of_embedInt` into the coefficientwise smudging bound of
  `mkPartial_closeTo_singleHonest`.
* Computational RLWE/IND-CPA security (see `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`), single-key / additive
  threshold decryption (`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE.lean`), RNS
  representations, rotation automorphisms, bootstrapping, and multi-honest-party simulation are
  outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkRescale`, `Cslib.Crypto.RLWE.MultiKey.mkRescale_masks_coeffs`,
  `Cslib.Crypto.RLWE.MultiKey.mkRescale_body_coeffs`, `Cslib.Crypto.RLWE.MultiKey.mkRescaleNoise`:
  `n`-party coefficientwise modulus switch, coordinate lemmas, and closed-form
  canonical-embedding rescaling noise bound.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale`, `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescaleErr`:
  combined multiplication, non-interactive `mkRelin`, and rescaling step with error bound.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSDecrypt`, `Cslib.Crypto.RLWE.MultiKey.mkCKKSDecrypt_eq`:
  centered-lift CKKS decode of `mkCombine` and its unfolding lemma.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkRescale_phase_and_error_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSAdd_phase_and_error_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRelin_phase_and_error_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_phase_and_error_le`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSDecrypt_approx_error_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSDecrypt_mulRescale`,
  `Cslib.Crypto.RLWE.MultiKey.abs_coeffs_sub_encode_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_encode_phase_le`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescale_partial_closeTo_singleHonest`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237, pp. 483–501,
  Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open scoped NNReal

/-! ### 1. Multi-Key CKKS Rescaling -/

/-- Coefficientwise nearest-integer modulus rescaling of an `n`-party `MKCiphertext` from `q`
to `q'`. -/
@[expose] def mkRescale {n d : ℕ} (q q' : ℕ) (ct : MKCiphertext n d q) : MKCiphertext n d q' where
  masks := fun i => Negacyclic.ofCoeffs fun k => ZMod.modulusSwitch q' ((ct.masks i).coeffs k)
  body := Negacyclic.ofCoeffs fun k => ZMod.modulusSwitch q' (ct.body.coeffs k)

/-- Coefficientwise unfolding equation for `(mkRescale q q' ct).masks`. -/
@[simp] theorem mkRescale_masks_coeffs {n d : ℕ} (q q' : ℕ) (ct : MKCiphertext n d q)
    (i : Fin n) (k : Fin d) :
    ((mkRescale q q' ct).masks i).coeffs k = ZMod.modulusSwitch q' ((ct.masks i).coeffs k) := by
  rfl

/-- Coefficientwise unfolding equation for `(mkRescale q q' ct).body`. -/
@[simp] theorem mkRescale_body_coeffs {n d : ℕ} (q q' : ℕ) (ct : MKCiphertext n d q) (k : Fin d) :
    (mkRescale q q' ct).body.coeffs k = ZMod.modulusSwitch q' (ct.body.coeffs k) := by
  rfl

/-- Closed-form canonical-embedding rescaling rounding noise `(d / 2) * (1 + n * d * B_s)` for
`n` parties each holding a secret key bounded by `B_s`. -/
@[expose] noncomputable def mkRescaleNoise (n d B_s : ℕ) : ℝ :=
  ((d : ℝ) / 2) * (1 + (n : ℝ) * (d : ℝ) * (B_s : ℝ))

private theorem mkPhase_coeffs_eq_innerPoly {n d q₀ : ℕ} (s : Fin n → Negacyclic ℤ d)
    (ct : MKCiphertext n d q₀) :
    (ct.phase (fun i => castPoly (q := q₀) (s i))).coeffs =
      ct.body.coeffs - innerPoly (fun i => (ct.masks i).coeffs)
        (fun i l => ((s i).coeffs l : ZMod q₀)) := by
  ext l
  simp only [MKCiphertext.phase, Negacyclic.coeffs_sub, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_mul, Pi.sub_apply, Finset.sum_apply, innerPoly]
  rfl

/-- Multi-key CKKS rescaling phase and `ℓ₁`-sharp error bound, derived from
`exists_moduleLWEModulusSwitch_phase_of_intCast`: rescaling `ct` from `q` to `q'` maps
phase `v` to `v' = (q' / q) • v + e_rs` (exact over `ℝ`) with coefficient error at most
`(1 + ∑ i, ∑ l, |(s i).coeffs l|) / 2` and canonical-embedding error at most `d` times that
bound. -/
theorem mkRescale_phase_and_error_le {n d q q' : ℕ} [NeZero q] (hd : d ≠ 0)
    (s : Fin n → Negacyclic ℤ d) (ct : MKCiphertext n d q) (v : Negacyclic ℤ d)
    (hph : ct.phase (fun i => castPoly (q := q) (s i)) = castPoly (q := q) v) :
    ∃ (v' : Negacyclic ℤ d) (e_rs : Negacyclic ℝ d),
      (mkRescale q q' ct).phase (fun i => castPoly (q := q') (s i)) = castPoly (q := q') v' ∧
      mapPoly (Int.castRingHom ℝ) v' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v + e_rs ∧
      (∀ k : Fin d,
        |e_rs.coeffs k| ≤ (1 + ∑ i : Fin n, ∑ l : Fin d, |((s i).coeffs l : ℝ)|) / 2) ∧
      (∀ j : Fin (d / 2),
        ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤
          (d : ℝ) * ((1 + ∑ i : Fin n, ∑ l : Fin d, |((s i).coeffs l : ℝ)|) / 2)) := by
  obtain ⟨e', he'_ph, he'_near, _⟩ := exists_moduleLWEModulusSwitch_phase_of_intCast
    (p := q') (NeZero.pos q) (fun i => (ct.masks i).coeffs, ct.body.coeffs)
    (fun i => (s i).coeffs) v.coeffs (by rw [← mkPhase_coeffs_eq_innerPoly, hph]; rfl)
  obtain ⟨e_rs, hrs, hco, hemb⟩ :=
    exists_rescale_real_error_le hd q q' (Negacyclic.ofCoeffs e') v he'_near
  have hB : (((1 + ∑ i : Fin n, ∑ l : Fin d, |((s i).coeffs l : ℚ)|) / 2 : ℚ) : ℝ) =
      (1 + ∑ i : Fin n, ∑ l : Fin d, |((s i).coeffs l : ℝ)|) / 2 := by
    push_cast
    rfl
  refine ⟨Negacyclic.ofCoeffs e', e_rs, Negacyclic.ext ?_, hrs, fun k => (hco k).trans_eq hB,
    fun j => (hemb j).trans_eq (by rw [hB])⟩
  rw [mkPhase_coeffs_eq_innerPoly]
  exact he'_ph

/-! ### 2. Homomorphic Addition and Multi-Key Multiplication-Relinearization-Rescaling -/

/-- Multi-key CKKS homomorphic addition (`MKCiphertext.add`) phase and canonical-embedding error
bound. -/
theorem mkCKKSAdd_phase_and_error_le {n d q : ℕ} (hd : d ≠ 0) {Δ E₁ E₂ : ℝ}
    (s : Fin n → Negacyclic (ZMod q) d) (ct₁ ct₂ : MKCiphertext n d q)
    (v₁ v₂ : Negacyclic ℤ d) (z₁ z₂ : Fin (d / 2) → ℂ)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hE₁ : ∀ j, ‖embedInt hd v₁ j - (Δ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt hd v₂ j - (Δ : ℂ) * z₂ j‖ ≤ E₂) :
    (ct₁.add ct₂).phase s = castPoly (v₁ + v₂) ∧
      ∀ j : Fin (d / 2), ‖embedInt hd (v₁ + v₂) j - (Δ : ℂ) * (z₁ j + z₂ j)‖ ≤ E₁ + E₂ := by
  refine ⟨by rw [MKCiphertext.phase_add, hph₁, hph₂, map_add], fun j => ?_⟩
  rw [show embedInt hd (v₁ + v₂) j - (Δ : ℂ) * (z₁ j + z₂ j) =
      (embedInt hd v₁ j - (Δ : ℂ) * z₁ j) + (embedInt hd v₂ j - (Δ : ℂ) * z₂ j) by
    simp only [map_add, Pi.add_apply]; ring]
  exact (norm_add_le _ _).trans (add_le_add (hE₁ j) (hE₂ j))

/-- Multi-key CKKS multiplication + non-interactive relinearization (`mkRelin` at `η = 1`)
canonical-embedding error bound before rescaling. -/
theorem mkCKKSMulRelin_phase_and_error_le {n d q ℓ b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hd : d ≠ 0) (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n d q) (v₁ v₂ : Negacyclic ℤ d) (z₁ z₂ : Fin (d / 2) → ℂ)
    {Δ₁ Δ₂ M₁ M₂ E₁ E₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt hd v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt hd v₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂) :
    ∃ e_ks : Negacyclic ℤ d,
      (mkRelin b a' rks (tensorMul ct₁ ct₂)).phase (fun i => castPoly (s i)) =
        castPoly (v₁ * v₂ + e_ks) ∧
      (∀ p, |e_ks.coeffs p| ≤ mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f) ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd (v₁ * v₂ + e_ks) j - ((Δ₁ * Δ₂ : ℝ) : ℂ) * (z₁ j * z₂ j)‖ ≤
          Δ₁ * M₁ * E₂ + Δ₂ * M₂ * E₁ + E₁ * E₂ +
            (d : ℝ) * (mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f : ℝ) := by
  obtain ⟨e_ks, hks_ph, hks_bd⟩ := mkRelin_phase_and_noise_le hq a a' s r rks eb ed ef hrk
    hs hr heb hed hef (tensorMul ct₁ ct₂)
  refine ⟨e_ks, ?_, hks_bd, fun j => ?_⟩
  · rw [hks_ph, phase_tensorMul, hph₁, hph₂, ← map_mul, Nat.cast_one, one_smul, ← map_add]
  · have hscale₁ : ‖(Δ₁ : ℂ) * z₁ j‖ ≤ Δ₁ * M₁ := by
      simpa [abs_of_pos hΔ₁] using mul_le_mul_of_nonneg_left (hM₁ j) hΔ₁.le
    have hscale₂ : ‖(Δ₂ : ℂ) * z₂ j‖ ≤ Δ₂ * M₂ := by
      simpa [abs_of_pos hΔ₂] using mul_le_mul_of_nonneg_left (hM₂ j) hΔ₂.le
    have hmul := norm_mul_approx_add_le hscale₁ hscale₂ (hE₁ j) (hE₂ j)
      (norm_embedInt_le hd e_ks
        (fun p => by simpa using (Int.cast_le (R := ℝ)).mpr (hks_bd p)) j)
    simpa only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, Complex.ofReal_mul] using by
      convert hmul using 2
      ring

/-- Multi-key CKKS multiplication, non-interactive relinearization, and modulus rescaling from
`q` to `q'`. -/
@[expose] def mkCKKSMulRescale {n d : ℕ} (q q' : ℕ) {ℓ : ℕ} (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) : MKCiphertext n d q' :=
  mkRescale q q' (mkRelin b a' rks (tensorMul ct₁ ct₂))

/-- Canonical-embedding error bound for `mkCKKSMulRescale` from `q` to `q'` at input scales
`Δ₁, Δ₂`, plaintext bounds `M₁, M₂`, and input error bounds `E₁, E₂`. -/
@[expose] noncomputable def mkCKKSMulRescaleErr
    (n d q q' b ℓ B_s B_r B_b B_d B_f : ℕ) (Δ₁ Δ₂ M₁ M₂ E₁ E₂ : ℝ) : ℝ :=
  ((q' : ℝ) / (q : ℝ)) *
    (Δ₁ * M₁ * E₂ + Δ₂ * M₂ * E₁ + E₁ * E₂ +
      (d : ℝ) * (mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f : ℝ)) +
    mkRescaleNoise n d B_s

/-- Multi-key CKKS multiplication-relinearization-rescaling phase and canonical-embedding error
bound at output modulus `q'` and output scale `Δ' = (q' / q) * (Δ₁ * Δ₂)`. -/
theorem mkCKKSMulRescale_phase_and_error_le {n d q q' ℓ b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hd : d ≠ 0) (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ₂ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂))
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Fin n → Negacyclic ℤ d)
    (rks : Fin n → MKRelinKey d q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n d q) (v₁ v₂ : Negacyclic ℤ d) (z₁ z₂ : Fin (d / 2) → ℂ)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt hd v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt hd v₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂) :
    ∃ v' : Negacyclic ℤ d,
      (mkCKKSMulRescale q q' b a' rks ct₁ ct₂).phase (fun i => castPoly (q := q') (s i)) =
        castPoly (q := q') v' ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j)‖ ≤
          mkCKKSMulRescaleErr n d q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂ E₁ E₂ := by
  obtain ⟨e_ks, hrel_ph, _, hrel_emb⟩ := mkCKKSMulRelin_phase_and_error_le hd hq a a' s r rks
    eb ed ef hrk hs hr heb hed hef ct₁ ct₂ v₁ v₂ z₁ z₂ hΔ₁ hΔ₂ hph₁ hph₂ hM₁ hM₂ hE₁ hE₂
  obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
    mkRescale_phase_and_error_le (q' := q') hd s _ _ hrel_ph
  refine ⟨v', hrs_ph, fun j => ?_⟩
  let rQ : ℝ := (q' : ℝ) / (q : ℝ)
  have hrow (i : Fin n) : ∑ l : Fin d, |((s i).coeffs l : ℝ)| ≤ (d : ℝ) * B_s :=
    (Finset.sum_le_sum fun l _ => (by exact_mod_cast hs i l : _ ≤ (B_s : ℝ))).trans_eq (by simp)
  have hsum : ∑ i : Fin n, ∑ l : Fin d, |((s i).coeffs l : ℝ)| ≤ (n : ℝ) * (d : ℝ) * B_s :=
    (Finset.sum_le_sum fun i _ => hrow i).trans_eq (by simp [mul_assoc])
  rw [show embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j) =
      (rQ : ℂ) * (embedInt hd (v₁ * v₂ + e_ks) j - ((Δ₁ * Δ₂ : ℝ) : ℂ) * (z₁ j * z₂ j)) +
        canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, hrs_eq, map_add,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, (by exact_mod_cast hstep : (Δ' : ℂ) = (rQ : ℂ) * ((Δ₁ * Δ₂ : ℝ) : ℂ)), rQ]
    ring]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((hrs_emb j).trans (by dsimp only [mkRescaleNoise]; nlinarith)))
  simpa [rQ, abs_of_nonneg (by positivity : 0 ≤ rQ)] using
    mul_le_mul_of_nonneg_left (hrel_emb j) (by positivity : 0 ≤ rQ)

/-! ### 3. Multi-Key 1-Round Approximate Decryption -/

/-- Multi-key CKKS approximate decryption from combined 1-round partial decryption shares:
centers `mkCombine ct shares` with `centerLiftPoly` (into `(-q/2, q/2]` for `q > 0`; the identity
for `q = 0`) and decodes at scale `Δ`. -/
noncomputable def mkCKKSDecrypt {n d q : ℕ} (hd : d ≠ 0) (Δ : ℝ) (ct : MKCiphertext n d q)
    (shares : Fin n → Negacyclic (ZMod q) d) : Fin (d / 2) → ℂ :=
  decode hd Δ (centerLiftPoly (mkCombine ct shares))

/-- Unfolding equation for `mkCKKSDecrypt`. -/
@[simp] theorem mkCKKSDecrypt_eq {n d q : ℕ} (hd : d ≠ 0) (Δ : ℝ) (ct : MKCiphertext n d q)
    (shares : Fin n → Negacyclic (ZMod q) d) :
    mkCKKSDecrypt hd Δ ct shares = decode hd Δ (centerLiftPoly (mkCombine ct shares)) := by
  rfl

/-- Multi-key CKKS approximate decryption error bound at slot `j` from 1-round partial decryption
shares `mkPartial 1 ct i (s i) (e_sm i)` (`η = 1`), given phase `castPoly v` with no-wrap guard
`|v_k| + n * B_sm < q / 2` and canonical-embedding error `‖σ(v) j - Δ * target j‖ ≤ B` at that
slot. -/
theorem mkCKKSDecrypt_approx_error_le {n d q B_sm : ℕ} (hd : d ≠ 0) {Δ B : ℝ} (hΔ : 0 < Δ)
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) (v : Negacyclic ℤ d)
    (e_sm : Fin n → Negacyclic ℤ d) (target : Fin (d / 2) → ℂ)
    (hph : ct.phase s = castPoly (q := q) v)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ B_sm)
    (hnowrap : ∀ k : Fin d, |(v.coeffs k : ℝ)| + (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (d / 2)) (herr : ‖embedInt hd v j - (Δ : ℂ) * target j‖ ≤ B) :
    ‖mkCKKSDecrypt hd Δ ct (fun i => mkPartial 1 ct i (s i) (e_sm i)) j - target j‖ ≤
      (B + (d : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ := by
  let w := v - ∑ i, e_sm i
  have hsum_sm (k : Fin d) : |((∑ i : Fin n, e_sm i).coeffs k : ℝ)| ≤ (n : ℝ) * (B_sm : ℝ) := by
    have h := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm k fun i _ => hsm i k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact_mod_cast h
  have hw_nowrap : ∀ k : Fin d, |(w.coeffs k : ℝ)| < (q : ℝ) / 2 := fun k => by
    simp only [w, Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl (hsum_sm k)) (hnowrap k))
  rw [mkCKKSDecrypt, mkCombine_eq, hph, Nat.cast_one, one_smul, ← map_sub,
    centerLiftPoly_castPoly_eq_of_real hw_nowrap]
  refine norm_decode_sub_le hd hΔ w target j ?_
  rw [show embedInt hd w j - (Δ : ℂ) * target j =
      (embedInt hd v j - (Δ : ℂ) * target j) - embedInt hd (∑ i, e_sm i) j by
    simp only [w, map_sub, Pi.sub_apply]; ring]
  exact (norm_sub_le _ _).trans
    (add_le_add herr ((norm_embedInt_le hd (∑ i, e_sm i) hsum_sm j).trans_eq (by ring)))

/-- End-to-end multi-key CKKS multiplication, relinearization, rescaling, and 1-round partial
decryption bound over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`): verifies no-wrap automatically
from `Δ' * (M₁ * M₂) + E' + n * B_sm < q' / 2` via `abs_coeffs_int_le_of_approx`. -/
theorem mkCKKSDecrypt_mulRescale {n m q q' ℓ b B_s B_r B_b B_d B_f B_sm : ℕ}
    [NeZero q] (hm : 1 ≤ m) (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ₂ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂))
    (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) (s r : Fin n → Negacyclic ℤ (2 ^ m))
    (rks : Fin n → MKRelinKey (2 ^ m) q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ B_sm)
    (hnowrap : Δ' * (M₁ * M₂) +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂ E₁ E₂ +
        (n : ℝ) * (B_sm : ℝ) < (q' : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ct' := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
    let E' := mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂ E₁ E₂
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ' ct'
        (fun i => mkPartial 1 ct' i (castPoly (s i)) (e_sm i)) j - z₁ j * z₂ j‖ ≤
      (E' + ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / Δ' := by
  have hq'nat : 0 < q' := Nat.pos_of_ne_zero fun hq0 => by
    have hd2 : (2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) hm)
    have hns : (1 : ℝ) ≤ mkRescaleNoise n (2 ^ m) B_s := by
      dsimp only [mkRescaleNoise]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) * ((2 ^ m : ℕ) : ℝ) * B_s by positivity]
    have hsm0 : (0 : ℝ) ≤ (n : ℝ) * B_sm := by positivity
    simp only [hq0, Nat.cast_zero, zero_div, zero_mul, zero_add,
      mkCKKSMulRescaleErr] at hstep hnowrap
    rw [hstep, zero_mul, zero_add] at hnowrap
    linarith
  have hq'pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'nat
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hΔ' : 0 < Δ' := by rw [hstep]; positivity
  obtain ⟨v', hph', herr'⟩ := mkCKKSMulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) hq
    hΔ₁ hΔ₂ hstep a a' s r rks eb ed ef hrk hs hr heb hed hef ct₁ ct₂ v₁ v₂ z₁ z₂
    hph₁ hph₂ hM₁ hM₂ hE₁ hE₂
  refine mkCKKSDecrypt_approx_error_le (pow_ne_zero m two_ne_zero) hΔ' _ _ v' e_sm
    (fun j => z₁ j * z₂ j) hph' hsm (fun k => ?_) j (herr' j)
  linarith [abs_coeffs_int_le_of_approx hm hΔ'.le v' (fun j' => z₁ j' * z₂ j')
    (fun j' => norm_mul_le_of_le (hM₁ j') (hM₂ j')) herr' k]

/-! ### 4. Single-Honest-Party Smudging Simulation -/

/-- Coefficientwise bound on the encoding residual `v - encode hm Δ z`: if every canonical-embedding
slot of `v` is within `E` of `Δ * z` and `2 ^ m / 2 + E ≤ B_v`, then every integer coefficient of
`v - encode hm Δ z` has magnitude at most `B_v`. -/
theorem abs_coeffs_sub_encode_le {m B_v : ℕ} (hm : 1 ≤ m) {Δ E : ℝ} (hΔ : 0 < Δ)
    (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hv : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤ E)
    (hBv : ((2 ^ m : ℕ) : ℝ) / 2 + E ≤ (B_v : ℝ)) (p : Fin (2 ^ m)) :
    |(v - encode hm Δ z).coeffs p| ≤ (B_v : ℤ) := by
  have htri : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v - encode hm Δ z) j‖ ≤ (B_v : ℝ) :=
    fun j => by
      have hsplit : embedInt (pow_ne_zero m two_ne_zero) (v - encode hm Δ z) j =
          (embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j) -
            (embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z) j - (Δ : ℂ) * z j) := by
        simp only [map_sub, Pi.sub_apply]
        ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hv j) (norm_embedInt_encode_sub_le hm hΔ z j)).trans (by linarith))
  exact_mod_cast abs_coeffs_int_le_of_embedInt hm (v - encode hm Δ z) htri p

/-- Decomposes the phase of `mkCKKSMulRescale` into the encoded slotwise product
`castPoly (encode hm Δ' (z₁ * z₂))` plus an integer residual `e_tot` bounded entrywise by `B_v`,
handling both `q' = 0` and `0 < q'`. -/
theorem mkCKKSMulRescale_encode_phase_le {n m q q' ℓ b B_s B_r B_b B_d B_f B_v : ℕ}
    [NeZero q] (hm : 1 ≤ m) (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ₂ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂))
    (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) (s r : Fin n → Negacyclic ℤ (2 ^ m))
    (rks : Fin n → MKRelinKey (2 ^ m) q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂)
    (hBv : ((2 ^ m : ℕ) : ℝ) / 2 +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂ E₁ E₂ ≤ B_v) :
    let ct' := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
    ∃ e_tot : Negacyclic ℤ (2 ^ m),
      ct'.phase (fun i => castPoly (s i)) =
        castPoly (encode hm Δ' fun j => z₁ j * z₂ j) + castPoly ((1 : ℤ) • e_tot) ∧
      ∀ p, |e_tot.coeffs p| ≤ (B_v : ℤ) := by
  intro ct'
  rcases Nat.eq_zero_or_pos q' with rfl | hq'nat
  · refine ⟨0, ?_, fun p => by simp⟩
    have hm0 (i : Fin n) : ct'.masks i = 0 :=
      Negacyclic.ext (funext fun l => by
        simp [ct', mkCKKSMulRescale, mkRescale, ZMod.modulusSwitch])
    have hb0 : ct'.body = 0 :=
      Negacyclic.ext (funext fun l => by
        simp [ct', mkCKKSMulRescale, mkRescale, ZMod.modulusSwitch])
    have henc0 : encode hm Δ' (fun j => z₁ j * z₂ j) = 0 := by
      ext l
      simp [hstep]
    rw [MKCiphertext.phase, hb0, henc0, map_zero, smul_zero, map_zero, add_zero]
    simp [hm0]
  · have hq'pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'nat
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hΔ' : 0 < Δ' := by rw [hstep]; positivity
    obtain ⟨v', hph', herr'⟩ := mkCKKSMulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) hq
      hΔ₁ hΔ₂ hstep a a' s r rks eb ed ef hrk hs hr heb hed hef ct₁ ct₂ v₁ v₂ z₁ z₂
      hph₁ hph₂ hM₁ hM₂ hE₁ hE₂
    refine ⟨v' - encode hm Δ' (fun j => z₁ j * z₂ j), ?_,
      abs_coeffs_sub_encode_le hm hΔ' v' (fun j => z₁ j * z₂ j) herr' hBv⟩
    rw [hph', one_smul, ← map_add, add_sub_cancel]

/-- Single-honest-party smudging simulation after `mkCKKSMulRescale`: writing the exact scaled
integer output phase as `encode hm Δ' (fun j => z₁ j * z₂ j) + e_tot`,
`abs_coeffs_int_le_of_embedInt` bounds `‖e_tot‖_∞` by any `B_v : ℕ` dominating
`((2 ^ m : ℕ) : ℝ) / 2 + mkCKKSMulRescaleErr ...`, so `mkPartial_closeTo_singleHonest 1` bounds
the simulation distance against `n - 1` corrupt parties by
`(2 ^ m * B_v : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkCKKSMulRescale_partial_closeTo_singleHonest
    {n m q q' ℓ b B_s B_r B_b B_d B_f B_v : ℕ} [NeZero q] (hm : 1 ≤ m)
    (B_sm : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ₂ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * (Δ₁ * Δ₂))
    (a a' : Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) (s r : Fin n → Negacyclic ℤ (2 ^ m))
    (rks : Fin n → MKRelinKey (2 ^ m) q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n (2 ^ m) q) (v₁ v₂ : Negacyclic ℤ (2 ^ m))
    (z₁ z₂ : Fin (2 ^ m / 2) → ℂ) (h : Fin n)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (Δ₂ : ℂ) * z₂ j‖ ≤ E₂)
    (hBv : ((2 ^ m : ℕ) : ℝ) / 2 +
      mkCKKSMulRescaleErr n (2 ^ m) q q' b ℓ B_s B_r B_b B_d B_f Δ₁ Δ₂ M₁ M₂ E₁ E₂ ≤ B_v) :
    let ct' := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
    let msg : Negacyclic (ZMod q') (2 ^ m) := castPoly (encode hm Δ' fun j => z₁ j * z₂ j)
    CloseTo (mkPartialReal 1 B_sm ct' h (castPoly (s h)))
      (mkPartialSim 1 B_sm ct' msg h fun i _ => castPoly (s i))
      ((((2 ^ m * B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  obtain ⟨e_tot, he_ph, he_bd⟩ := mkCKKSMulRescale_encode_phase_le hm hq hΔ₁ hΔ₂ hstep a a' s r
    rks eb ed ef hrk hs hr heb hed hef ct₁ ct₂ v₁ v₂ z₁ z₂ hph₁ hph₂ hM₁ hM₂ hE₁ hE₂ hBv
  exact mkPartial_closeTo_singleHonest 1 B_sm (mkCKKSMulRescale q q' b a' rks ct₁ ct₂)
    (fun i => castPoly (s i)) _ e_tot h (by simpa only [Nat.cast_one] using he_ph) he_bd

/-! ### 5. Non-Vacuity and Boundary Witnesses -/

-- Joint-satisfiability witness for `mkCKKSDecrypt_mulRescale` and
-- `mkCKKSMulRescale_partial_closeTo_singleHonest` (not an independent numeric evaluation) at
-- `n = 2, m = 2 (d = 4), b = 1, ℓ = 28`, `q = 2 ^ 27, q' = 2 ^ 15`, asymmetric input scales
-- `Δ₁ = 2 ^ 13 ≠ Δ₂ = 2 ^ 11` (`Δ' = 2 ^ 12`), distinct nonzero ternary secrets `s 0 ≠ s 1`,
-- nonzero errors `e₁, e₂, eb, ed, ef`, and nonzero smudging noise `e_sm 0, e_sm 1`.
private example :
    let q := 2 ^ 27
    let q' := 2 ^ 15
    let b := 1
    let ℓ := 28
    let s : Fin 2 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1]]
    let r : Fin 2 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 1], Negacyclic.ofCoeffs ![1, 0, 1, 0]]
    let a : Fin ℓ → Negacyclic (ZMod q) 4 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 1 : ℕ) : ZMod q), 1, 0, 0]
    let a' : Fin ℓ → Negacyclic (ZMod q) 4 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 3 : ℕ) : ZMod q), 0, 1, 0]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, 0, 0]
    let rks : Fin 2 → MKRelinKey 4 q ℓ := fun i =>
      { bVec := fun k => a k * castPoly (s i) + castPoly e
        dVec := fun k => a k * castPoly (r i) + (2 ^ (k.val * b) : ZMod q) • castPoly (s i) +
          castPoly e
        fVec := fun k => a' k * castPoly (s i) + (2 ^ (k.val * b) : ZMod q) • castPoly (r i) +
          castPoly e }
    let v₁ : Negacyclic ℤ 4 := ((8192 : ℕ) : Negacyclic ℤ 4) + e
    let v₂ : Negacyclic ℤ 4 := ((4096 : ℕ) : Negacyclic ℤ 4) + Negacyclic.ofCoeffs ![0, 1, 0, 0]
    let ct₁ : MKCiphertext 2 4 q :=
      MKCiphertext.ofSingle 0 ⟨Negacyclic.ofCoeffs ![5, 1, 0, 0],
        Negacyclic.ofCoeffs ![5, 1, 0, 0] * castPoly (s 0) + castPoly v₁⟩
    let ct₂ : MKCiphertext 2 4 q :=
      MKCiphertext.ofSingle 1 ⟨Negacyclic.ofCoeffs ![7, 0, 1, 0],
        Negacyclic.ofCoeffs ![7, 0, 1, 0] * castPoly (s 1) + castPoly v₂⟩
    let ct' := mkCKKSMulRescale q q' b a' rks ct₁ ct₂
    let e_sm : Fin 2 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, 0, 0], Negacyclic.ofCoeffs ![-1, 0, 0, 0]]
    let z₁ : Fin (4 / 2) → ℂ := fun _ => 1
    let z₂ : Fin (4 / 2) → ℂ := fun _ => 2
    s 0 ≠ s 1 ∧ e_sm 0 ≠ 0 ∧ e_sm 1 ≠ 0 ∧
      (∀ j : Fin (4 / 2),
        ‖mkCKKSDecrypt (by decide : 4 ≠ 0) (2 ^ 12 : ℝ) ct'
          (fun i => mkPartial 1 ct' i (castPoly (s i)) (e_sm i)) j - z₁ j * z₂ j‖ < 1) ∧
      CloseTo (mkPartialReal 1 100 ct' 0 (castPoly (s 0)))
        (mkPartialSim 1 100 ct' (castPoly (encode (m := 2) (by decide) (2 ^ 12 : ℝ)
          fun j => z₁ j * z₂ j)) 0 fun i _ => castPoly (s i))
        ((((4 * 40 : ℕ) : ℝ≥0) / ((2 * 100 + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  intro q q' b ℓ s r a a' e rks v₁ v₂ ct₁ ct₂ ct' e_sm z₁ z₂
  let eb : Fin 2 → Fin ℓ → Negacyclic ℤ 4 := fun _ _ => e
  have hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (eb i) (eb i) := fun i => ⟨
    fun _ => by simp [Ciphertext.phase, rks, eb],
    fun _ => by simp [Ciphertext.phase, rks, eb]; abel,
    fun _ => by simp [Ciphertext.phase, rks, eb]; abel⟩
  have hs : ∀ i p, |(s i).coeffs p| ≤ 1 := fun i p => by fin_cases i <;> fin_cases p <;> decide
  have hr : ∀ i p, |(r i).coeffs p| ≤ 1 := fun i p => by fin_cases i <;> fin_cases p <;> decide
  have heb : ∀ i k p, |(eb i k).coeffs p| ≤ 1 := fun _ _ p => by fin_cases p <;> decide
  have hsm : ∀ i k, |(e_sm i).coeffs k| ≤ 1 := fun i k => by fin_cases i <;> fin_cases k <;> decide
  have hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁ := by
    simp only [ct₁, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂ := by
    simp only [ct₂, MKCiphertext.phase_ofSingle, Ciphertext.phase]
    ring
  have hc (c : ℕ) (j : Fin (4 / 2)) :
      embedInt (by decide : 4 ≠ 0) (c : Negacyclic ℤ 4) j = (c : ℂ) := by
    simp only [embedInt_apply, map_natCast, Pi.natCast_apply]
  have hE₁ : ∀ j, ‖embedInt (by decide : 4 ≠ 0) v₁ j - ((2 ^ 13 : ℝ) : ℂ) * z₁ j‖ ≤ 4 :=
    fun j => by
      rw [show embedInt (by decide : 4 ≠ 0) v₁ j - ((2 ^ 13 : ℝ) : ℂ) * z₁ j =
          embedInt (by decide : 4 ≠ 0) e j by
        dsimp only [v₁, z₁]
        rw [map_add, Pi.add_apply, hc]
        norm_num]
      simpa using norm_embedInt_le (by decide : 4 ≠ 0) e (B := 1)
        (fun p => by exact_mod_cast (by fin_cases p <;> decide : |e.coeffs p| ≤ 1)) j
  have hE₂ : ∀ j, ‖embedInt (by decide : 4 ≠ 0) v₂ j - ((2 ^ 11 : ℝ) : ℂ) * z₂ j‖ ≤ 4 :=
    fun j => by
      rw [show embedInt (by decide : 4 ≠ 0) v₂ j - ((2 ^ 11 : ℝ) : ℂ) * z₂ j =
          embedInt (by decide : 4 ≠ 0) (Negacyclic.ofCoeffs ![0, 1, 0, 0]) j by
        dsimp only [v₂, z₂]
        rw [map_add, Pi.add_apply, hc]
        norm_num]
      simpa using norm_embedInt_le (by decide : 4 ≠ 0) (Negacyclic.ofCoeffs ![0, 1, 0, 0])
        (B := 1) (fun p => by exact_mod_cast (by fin_cases p <;> decide :
          |(Negacyclic.ofCoeffs ![0, 1, 0, 0] : Negacyclic ℤ 4).coeffs p| ≤ 1)) j
  refine ⟨by decide, by decide, by decide, fun j => ?_, ?_⟩
  · refine lt_of_le_of_lt (mkCKKSDecrypt_mulRescale (q := q) (q' := q') (m := 2) (by decide)
      (by decide) (Δ₁ := 2 ^ 13) (Δ₂ := 2 ^ 11) (Δ' := 2 ^ 12) (M₁ := 1) (M₂ := 2)
      (E₁ := 4) (E₂ := 4) (by norm_num) (by norm_num) (by norm_num [q, q']) a a' s r rks
      eb eb eb hrk hs hr heb heb heb ct₁ ct₂ v₁ v₂ z₁ z₂ e_sm hph₁ hph₂
      (fun _ => by norm_num [z₁]) (fun _ => by norm_num [z₂]) hE₁ hE₂ hsm
      (by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q', b, ℓ]) j) ?_
    norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q', b, ℓ]
  · exact mkCKKSMulRescale_partial_closeTo_singleHonest (q := q) (q' := q') (m := 2) (by decide)
      100 (by decide) (Δ₁ := 2 ^ 13) (Δ₂ := 2 ^ 11) (Δ' := 2 ^ 12) (M₁ := 1) (M₂ := 2)
      (E₁ := 4) (E₂ := 4) (by norm_num) (by norm_num) (by norm_num [q, q']) a a' s r rks
      eb eb eb hrk hs hr heb heb heb ct₁ ct₂ v₁ v₂ z₁ z₂ 0 hph₁ hph₂
      (fun _ => by norm_num [z₁]) (fun _ => by norm_num [z₂]) hE₁ hE₂
      (by norm_num [mkCKKSMulRescaleErr, mkRelinNoiseBound, mkRescaleNoise, q, q', b, ℓ])

-- Boundary and necessity witnesses: (a) concrete `mkRescale` evaluation from `q = 16` to `q' = 4`
-- at `n = 2, d = 2`; (b) wrap-around failure of `mkCKKSDecrypt` when `2 * |v.coeffs 0| ≥ q`
-- (`v = 9` modulo `q = 16` wraps to `-7`, producing decryption error `16` at `Δ = 1`).
private example :
    let ctR : MKCiphertext 2 2 16 :=
      ⟨![Negacyclic.ofCoeffs ![4, 8], Negacyclic.ofCoeffs ![12, 1]], Negacyclic.ofCoeffs ![8, 4]⟩
    let s : Fin 2 → Negacyclic (ZMod 16) 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]
    let ctW : MKCiphertext 2 2 16 :=
      ⟨![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]],
        castPoly ((9 : ℕ) : Negacyclic ℤ 2) + ∑ i, ![Negacyclic.ofCoeffs ![1, 0],
          Negacyclic.ofCoeffs ![0, 1]] i * s i⟩
    let shares := fun i => mkPartial 1 ctW i (s i) 0
    (mkRescale 16 4 ctR).masks 0 = Negacyclic.ofCoeffs ![1, 2] ∧
      (mkRescale 16 4 ctR).masks 1 = Negacyclic.ofCoeffs ![3, 0] ∧
      (mkRescale 16 4 ctR).body = Negacyclic.ofCoeffs ![2, 1] ∧
      centerLiftPoly (mkCombine ctW shares) = -((7 : ℕ) : Negacyclic ℤ 2) ∧
      mkCKKSDecrypt (by decide : 2 ≠ 0) 1 ctW shares 0 = (-7 : ℂ) := by
  intro ctR s ctW shares
  have hwrap : centerLiftPoly (mkCombine ctW shares) = -((7 : ℕ) : Negacyclic ℤ 2) := by
    rw [mkCombine_eq]
    have hph : ctW.phase s = castPoly ((9 : ℕ) : Negacyclic ℤ 2) := by
      simp [ctW, MKCiphertext.phase]
    rw [hph, show (∑ i : Fin 2, (0 : Negacyclic ℤ 2)) = 0 by simp, smul_zero, map_zero, sub_zero]
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, hwrap, ?_⟩
  simp only [mkCKKSDecrypt, hwrap, decode_apply, map_neg, map_natCast, Pi.neg_apply,
    Pi.natCast_apply]
  norm_num

end Cslib.Crypto.RLWE.MultiKey
