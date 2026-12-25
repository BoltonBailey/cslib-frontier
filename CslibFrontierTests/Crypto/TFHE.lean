/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic
meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphic
import CslibFrontier.Crypto.Computational.RLWE.TFHE.Concrete
meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBS
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Witnesses for TFHE Blind Rotation and Programmable Bootstrapping

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.TFHE` (without `import all`):

1. **Concrete PBS phase witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
   `ℓ = ℓ_ks = 3`** (`257 ≤ 2 ^ 9`): exercises `coeffs_zero_negacyclicMonomial_mul_testPoly`,
   `phase_blindRotate` (`‖e_br‖_∞ ≤ 336`), `phase_sampleExtract`, `phase_lweKeySwitch`,
   `abs_lweKSNoise_le` (`|e_ks| ≤ 84`), and `pbs_correct_of_scaled` (`|e_out| ≤ 420`) with a
   non-constant negacyclic sign LUT, mixed binary secret `s_in = ![true, false]`, and nonzero
   input, RGSW, and LWE-KSK noise.
2. **Concrete end-to-end `pbs_decode_correct` witness at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
   `b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`** (`2048 ≤ 2 ^ 11`, `2 * 4 * 220 < 2048`): exercises
   `ZMod.modulusSwitch 4` decoding after `pbs` on a noisy scaled input of `m = 6` (`e_in = 10`)
   with nonzero RGSW and LWE-KSK noise, recovering `outMsg = 3 : ZMod 4` (`-512 ≡ 3 * 512`).
3. **External defining-equation check**: exercises `blindRotate_eq`, `sampleExtract_mask`,
   `sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
   `lweModSwitch_body`, and `pbs_eq` without `import all`.
4. **Concrete noise-margin, boundary, and circular-security nonvacuity (`section Concrete`)**:
   exercises iterated `pbs_iter_correct`, `< 1` and `= 1` `pbsDecodeErrorGame` bounds,
   `ZMod.modulusSwitch_halfStep_ne_zero`, concrete odd-modulus `n = 0` (`adv = 1`) and
   zero-noise refutations `not_lweCircularSecure_zeroNoise` / `not_rlweCircularSecure_zeroNoise`,
   and hoisted-overhead finite-control transfers (`lweCt_controlWithin_of_moduleLWE`,
   `rlweTestPoly_controlWithin_of_moduleLWE`) sharing one overhead tuple across distinct secret
   laws alongside zero-dimension and zero-noise refutations without `import all`.
5. **Blind-rotation additive variance and Chebyshev PBS decoding bounds (`section
   BlindRotateVariance`)**: exercises `variance_rgswExtNoise_le`, `variance_blindRotateNoise_le`,
   `blindRotateNoise_chebyshev_coeff_le`,
   `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` (`< 1 / 50` at `q = 2048`), and
   `succProbability_pbsDecodeErrorGame_le_of_variance` (`< 1` at `q = 65536`) under Rademacher
   (`±1`, variance `1`) RGSW errors.
6. **Materialized automorphic blind-rotation regression and boundary witnesses (`section
   Automorphic`)**: verifies compiled polynomial-time execution of `autBlindRotate` at
   `m = 2, 3, 4` (`d = 4, 8, 16`) and `autPBS` at `m = 3` (`d = 8`), plus a negative witness
   showing an even nonzero mask entry breaks the phase identity.
7. **Encrypted-accumulator `blindRotateAcc` / `blindRotateAccImpl` witnesses and compiled `#eval`
   regression checks (`n = 4, 8, 16`)**: verifies `blindRotateAcc_eq_blindRotateAccImpl`,
   encrypted-accumulator `phase_blindRotateAcc` with nonzero initial mask and noise, wrong-key and
   half-step initial-noise boundary refutations at `n = 16`, and linear-time compiled evaluation of
   `blindRotateAcc`, `blindRotate`, and `pbs` across `n = 4, 8, 16`.
8. **Materialized approximate-signed blind-rotation and PBS compiled `#eval` regression checks
   (`section SignedPBS`)**: verifies polynomial-time compiled evaluation of
   `approxSignedBlindRotate` (`n = 4, 8, 16`) and `approxSignedPBS` (`n = 8, 16`) under both
   approximate (`shift = 2, ℓ = 3`) and exact (`shift = 0, ℓ = 4`) signed gadgets at `q = 16384`,
   plus a wrong-key negative check at `n = 16`.
-/

set_option linter.privateModule false

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Turing.MultiTapeTM
open scoped _root_.Matrix

private def signLUT257 : ZMod (2 * 4) → ZMod 257 :=
  fun k => if k.val < 4 then (64 : ZMod 257) else (-64 : ZMod 257)

private theorem signLUT257_negacyclic : IsNegacyclicLUT 4 257 signLUT257 := by
  intro k
  fin_cases k <;> decide

private def signLUT2048 : ZMod (2 * 4) → ZMod 2048 :=
  fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)

private theorem signLUT2048_negacyclic : IsNegacyclicLUT 4 2048 signLUT2048 := by
  intro k
  fin_cases k <;> decide

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
`ℓ = ℓ_ks = 3`, `B_rgsw = B_lweks = 1`, exercising test-polynomial lookup, blind rotation
(`‖e_br‖_∞ ≤ 336`), sample extraction, LWE key-switching (`|e_ks| ≤ 84`), and
`pbs_correct_of_scaled` (`|e_out| ≤ 420`) with mixed secret `s_in = ![true, false]` and nonzero
input, RGSW, and LWE-KSK noise. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (kskA : Fin 4 → Fin 3 → Fin 2 → ZMod 257)
    (a_in : Fin 2 → ZMod 257) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 3 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 257 3 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 257 s_in +
        (2 ^ (r.val * 3) : ZMod 257) * S.coeffs j + (e_ksk j r : ZMod 257)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 257 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 257 s_in + (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257)⟩
    let br_ct := blindRotate 3 bk a_br b_br (testPoly signLUT257)
    let ext_ct := sampleExtract br_ct
    (∀ x : ZMod 8, (negacyclicMonomial (2 * 4 - x.val) * testPoly signLUT257).coeffs 0 =
      signLUT257 x) ∧
    (∃ e_br : Negacyclic ℤ 4,
      br_ct.phase S =
        negacyclicMonomial (2 * 4 - (b_br - a_br ⬝ᵥ binarySecret 8 s_in).val) *
          testPoly signLUT257 + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 336) ∧
    (ext_ct.phase S.coeffs = (br_ct.phase S).coeffs 0) ∧
    ((lweKeySwitch 3 ksk ext_ct).phase (binarySecret 257 s_in) =
        ext_ct.phase S.coeffs - (lweKSNoise 3 ext_ct.mask e_ksk : ZMod 257) ∧
      |lweKSNoise 3 ext_ct.mask e_ksk| ≤ 84) ∧
    (∃ e_out : ℤ,
      (pbs 3 3 bk ksk signLUT257 ct_in).phase (binarySecret 257 s_in) =
        (-64 : ZMod 257) + (e_out : ZMod 257) ∧
      |e_out| ≤ 420) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in br_ct ext_ct
  have hbk : IsBootstrappingKey 3 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 3 (binarySecret 257 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 257 s_in) =
      (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * 4 : ℚ) / 257 * |(3 : ℚ)| +
          (m.val : ℚ) * ((257 % (2 * 4) : ℕ) : ℚ) / 257) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT257 (m + (δ : ZMod (2 * 4))) = signLUT257 m := by
    intro δ hδ
    have hm_val : (m.val : ℚ) = 6 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hm_val, hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  refine ⟨fun x => coeffs_zero_negacyclicMonomial_mul_testPoly signLUT257 signLUT257_negacyclic x,
    ?_, phase_sampleExtract S br_ct, ?_, ?_⟩
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ :=
      phase_blindRotate 3 1 (by decide) S s_in bk e₀ e₁ hbk he₀ he₁ a_br b_br
        (testPoly signLUT257)
    exact ⟨e_br, hbr_ph, fun i => (hbr_bd i).trans (by decide)⟩
  · exact ⟨phase_lweKeySwitch 3 (by decide) (binarySecret 257 s_in) S.coeffs ksk e_ksk hksk ext_ct,
      (abs_lweKSNoise_le 3 1 ext_ct.mask e_ksk he_ksk).trans (by decide)⟩
  · have hfm : signLUT257 m = (-64 : ZMod 257) := by decide
    have hpbs := pbs_correct_of_scaled 3 3 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
      ksk e_ksk hksk he_ksk signLUT257 signLUT257_negacyclic ct_in m 3 hct hflat
    simpa only [hfm, show ((pbsNoiseBound 2 4 3 3 1 3 3 1 : ℕ) : ℤ) = 420 by decide] using hpbs

/-- Concrete non-vacuity witness for `pbs_decode_correct` at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
`b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`, `B_rgsw = B_lweks = 1` (`pbsNoiseBound = 220`,
`2 * 4 * 220 = 1760 < 2048`): decodes `pbs` on a noisy input of `m = 6` (`e_in = 10`) to
`outMsg = 3 : ZMod 4` via `ZMod.modulusSwitch 4`. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (kskA : Fin 4 → Fin 11 → Fin 2 → ZMod 2048) (a_in : Fin 2 → ZMod 2048) :
    let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 2048 11 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 11 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 2048 11 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 2048 s_in +
        (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (e_ksk j r : ZMod 2048)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in + (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048)⟩
    ZMod.modulusSwitch 4 ((pbs 1 1 bk ksk signLUT2048 ct_in).phase (binarySecret 2048 s_in)) =
      (3 : ZMod 4) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 2048 s_in) =
      (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have htol : |(2 * 4 : ℚ) / 2048 * (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ℚ) -
      (m.val : ℚ)| ≤ 1 / 8 := by
    have hm_val : (m.val : ℚ) = 6 := by decide
    push_cast
    rw [hm_val]
    norm_num
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 8 + (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT2048 (m + (δ : ZMod (2 * 4))) = signLUT2048 m := by
    intro δ hδ
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  exact pbs_decode_correct 1 1 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
    ksk e_ksk hksk he_ksk signLUT2048 signLUT2048_negacyclic ct_in m
    ((m.val : ℤ) * (2048 / 8 : ℕ) + 10) (1 / 8) (3 : ZMod 4) hct htol hflat
    (by decide) (by decide)

/-- Exercise defining equation lemmas (`blindRotate_eq`, `sampleExtract_mask`,
`sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
`lweModSwitch_body`, `pbs_eq`) from an external module without `import all`. -/
example {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (lwe_d : LWECiphertext d q)
    (lwe_n : LWECiphertext n q) (j : Fin d) (i : Fin n) :
    (blindRotate b_g bk a b tv =
      Fin.foldl n
        (fun acc r => rgswCMux b_g ℓ (bk r) acc (acc.mulConst (negacyclicMonomial (a r).val)))
        ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩) ∧
    (sampleExtract ct).body = ct.body.coeffs 0 ∧
    (sampleExtract ct).mask j =
      (if hj : j.val = 0 then ct.mask.coeffs 0
        else -ct.mask.coeffs ⟨d - j.val, by have := j.isLt; omega⟩) ∧
    (lweKeySwitch b_ks ksk lwe_d).body =
      lwe_d.body - ∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) * (ksk.entries r s).body ∧
    (lweKeySwitch b_ks ksk lwe_d).mask =
      -∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) • (ksk.entries r s).mask ∧
    (lweModSwitch (2 * d) lwe_n).mask i = ZMod.modulusSwitch (2 * d) (lwe_n.mask i) ∧
    (lweModSwitch (2 * d) lwe_n).body = ZMod.modulusSwitch (2 * d) lwe_n.body ∧
    pbs b_g b_ks bk ksk f lwe_n =
      lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_g bk (lweModSwitch (2 * d) lwe_n).mask
        (lweModSwitch (2 * d) lwe_n).body (testPoly f))) := by
  exact ⟨blindRotate_eq .., sampleExtract_body ct, sampleExtract_mask ct j,
    lweKeySwitch_body .., lweKeySwitch_mask .., lweModSwitch_mask .., lweModSwitch_body ..,
    pbs_eq ..⟩

private def signLUT16 : ZMod (2 * 4) → ZMod 16 :=
  fun k => if k.val < 4 then (4 : ZMod 16) else (12 : ZMod 16)

private theorem signLUT16_negacyclic : IsNegacyclicLUT 4 16 signLUT16 := by
  intro k
  fin_cases k <;> decide

/-- Encrypted-accumulator positive witness for `blindRotateAcc`, `blindRotateAccImpl`,
`blindRotateAcc_eq`, `blindRotateAcc_eq_blindRotateAccImpl`, and `phase_blindRotateAcc` at
`d = 4`, `n = 2`, `q = 257`, `b_g = 3`, `ℓ = 3`, `B_init = 2`, `B_rgsw = 1` (`‖e_br‖_∞ ≤ 338`). -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (a_init : Negacyclic (ZMod 257) 4) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_init : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 0, 2]
    let acc₀ : Ciphertext 4 257 := ⟨a_init, a_init * S + testPoly signLUT257 + castPoly e_init⟩
    blindRotateAccImpl 3 bk a_br b_br acc₀ =
      Fin.foldl 2
        (fun acc r => rgswCMux 3 3 (bk r) acc (acc.mulConst (negacyclicMonomial (a_br r).val)))
        (acc₀.mulConst (negacyclicMonomial (2 * 4 - b_br.val))) ∧
    ∃ e_br : Negacyclic ℤ 4,
      (blindRotateAccImpl 3 bk a_br b_br acc₀).phase S =
        negacyclicMonomial (2 * 4 - (b_br - a_br ⬝ᵥ binarySecret 8 s_in).val) *
          testPoly signLUT257 + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 338 := by
  intro S s_in e₀ e₁ bk e_init acc₀
  have himpl : blindRotateAccImpl 3 bk a_br b_br acc₀ = blindRotateAcc 3 bk a_br b_br acc₀ := by
    rw [← blindRotateAcc_eq_blindRotateAccImpl]
  have hbk : IsBootstrappingKey 3 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hacc₀ : acc₀.phase S = testPoly signLUT257 + castPoly e_init := by
    simp only [acc₀, Ciphertext.phase]; ring
  have he_init : ∀ i : Fin 4, |e_init.coeffs i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAcc 3 1 2 (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
    a_br b_br acc₀ (testPoly signLUT257) e_init hacc₀ he_init
  exact ⟨himpl.trans (blindRotateAcc_eq 3 bk a_br b_br acc₀), e_br, himpl ▸ hph,
    fun i => (hbd i).trans (by decide)⟩

/-- Positive vs boundary/negative witnesses for 16-step `blindRotateAccImpl` at `d = 4`, `q = 16`,
`p = 4`, `b_g = 2`, `ℓ = 2` (`n = 16`): within-margin initial noise (`e = -1`, `2 * 4 * 1 < 16`)
decodes to `3 : ZMod 4`, whereas wrong bootstrapping-key secret bits (`s_wrong = false`) and
half-step initial noise (`e = -2`, `2 * 4 * 2 = 16`) both fail to decode to `3 : ZMod 4`. -/
example
    (S : Negacyclic (ZMod 16) 4)
    (bkA₀ bkA₁ : Fin 16 → Fin 2 → Negacyclic (ZMod 16) 4)
    (a_init : Negacyclic (ZMod 16) 4) :
    let s_true : Fin 16 → Bool := fun i => decide (i.val = 0)
    let s_wrong : Fin 16 → Bool := fun _ => false
    let a_br : Fin 16 → ZMod 8 := fun i => if i.val = 0 then 4 else 0
    let bk_true : Fin 16 → RGSWCiphertext 4 16 2 := fun i =>
      rgswEncrypt 2 S (if s_true i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
    let bk_wrong : Fin 16 → RGSWCiphertext 4 16 2 := fun i =>
      rgswEncrypt 2 S (if s_wrong i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
    let mkAcc (c : ZMod 16) : Ciphertext 4 16 :=
      ⟨a_init, a_init * S + (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4))⟩
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_true a_br 0 (mkAcc (-1))).phase S).coeffs 0) =
      (3 : ZMod 4) ∧
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_wrong a_br 0 (mkAcc 0)).phase S).coeffs 0) ≠
      (3 : ZMod 4) ∧
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_true a_br 0 (mkAcc (-2))).phase S).coeffs 0) ≠
      (3 : ZMod 4) := by
  intro s_true s_wrong a_br bk_true bk_wrong mkAcc
  have heval (s : Fin 16 → Bool) (bk : Fin 16 → RGSWCiphertext 4 16 2)
      (hbk : IsBootstrappingKey 2 S s bk 0 0) (c : ZMod 16) :
      ((blindRotateAccImpl 2 bk a_br 0 (mkAcc c)).phase S).coeffs 0 =
        (negacyclicMonomial (2 * 4 - (0 - a_br ⬝ᵥ binarySecret 8 s).val) *
          (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4))).coeffs 0 := by
    rw [← blindRotateAcc_eq_blindRotateAccImpl]
    obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAcc 2 0 0 (by decide) S s bk 0 0 hbk
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) a_br 0 (mkAcc c)
      (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4)) 0
      (by simp only [mkAcc, Ciphertext.phase, map_zero, add_zero]; ring) (fun _ => by simp)
    have he0 : e_br = 0 := Negacyclic.ext (funext fun i => abs_nonpos_iff.mp (by simpa using hbd i))
    simp only [hph, he0, map_zero, add_zero]
  have hbt : IsBootstrappingKey 2 S s_true bk_true 0 0 := fun i =>
    isRGSW_rgswEncrypt 2 S (if s_true i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
  have hbw : IsBootstrappingKey 2 S s_wrong bk_wrong 0 0 := fun i =>
    isRGSW_rgswEncrypt 2 S (if s_wrong i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
  have hdt : (0 - a_br ⬝ᵥ binarySecret 8 s_true : ZMod 8).val = 4 := by decide
  have hdw : (0 - a_br ⬝ᵥ binarySecret 8 s_wrong : ZMod 8).val = 0 := by decide
  rw [heval s_true bk_true hbt (-1), heval s_wrong bk_wrong hbw 0, heval s_true bk_true hbt (-2),
    hdt, hdw]
  simp only [mul_add, mul_smul_comm, mul_one, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, Fin.val_zero, smul_eq_mul,
    ↓reduceIte]
  have hlut4 := coeffs_zero_negacyclicMonomial_mul_testPoly signLUT16 signLUT16_negacyclic 4
  have hlut0 := coeffs_zero_negacyclicMonomial_mul_testPoly signLUT16 signLUT16_negacyclic 0
  simp only [show (4 : ZMod 8).val = 4 from rfl, show (0 : ZMod 8).val = 0 from rfl] at hlut4 hlut0
  rw [hlut4, hlut0,
    show signLUT16 4 + -1 * (-1 : ZMod 16) ^ ((2 * 4 - 4) / 4) = ((13 : ℤ) : ZMod 16) by decide,
    show signLUT16 0 + 0 * (-1 : ZMod 16) ^ ((2 * 4 - 0) / 4) = ((4 : ℤ) : ZMod 16) by decide,
    show signLUT16 4 + -2 * (-1 : ZMod 16) ^ ((2 * 4 - 4) / 4) = ((14 : ℤ) : ZMod 16) by decide]
  have h13 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 13
  have h4 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 4
  have h14 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 14
  refine ⟨ZMod.val_injective 4 (h13.symm.trans (by decide)),
    fun h => absurd (h4.trans (congrArg ZMod.val h)) (by decide),
    fun h => absurd (h14.trans (congrArg ZMod.val h)) (by decide)⟩

section Concrete

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

private theorem signLUT2048_flat_of_lt {m : ZMod 8} (hm : m = 2 ∨ m = 6) {δ : ℤ}
    (hδ : |(δ : ℚ)| < (2 : ℤ)) : signLUT2048 (m + ↑δ) = signLUT2048 m := by
  rcases abs_lt.mp hδ with ⟨h1, h2⟩
  have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
  have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete witness for 2-step `pbs_iter_correct` alternating `6 → 2 → 6` modulo `8` via
`-signLUT2048` with nonzero noise and depth-independent noise bound `|e₂| ≤ 220`. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (kskA : Fin 4 → Fin 11 → Fin 2 → ZMod 2048) (a_in : Fin 2 → ZMod 2048) :
    let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 2048 11 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 11 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 2048 11 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 2048 s_in +
        (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (e_ksk j r : ZMod 2048)⟩⟩
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in +
        (((6 : ZMod 8).val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ)⟩
    let funs : ℕ → ZMod 8 → ZMod 2048 := fun _ k => -signLUT2048 k
    let msgs : ℕ → ZMod 8 := fun r => if r % 2 = 0 then 6 else 2
    ∃ e₂ : ℤ,
      (pbsIter 1 1 bk ksk funs 2 ct_in).phase (binarySecret 2048 s_in) =
        ↑(↑(msgs 2).val * ↑(2048 / 8) + e₂) ∧
      |e₂| ≤ ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) := by
  intro S s_in e₀ e₁ bk e_ksk ksk ct_in funs msgs
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]
    ring
  have heksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hph : ct_in.phase (binarySecret 2048 s_in) =
      ↑(↑(msgs 0).val * ↑(2048 / 8) + (10 : ℤ)) := by
    simp only [ct_in, msgs, LWECiphertext.phase]
    push_cast
    ring
  have hflut : ∀ r, IsNegacyclicLUT 4 2048 (funs r) := fun _ k => by
    have hneg := signLUT2048_negacyclic k
    simp only [funs, hneg]
  have hfnext : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(2048 / 8) : ℤ) : ZMod 2048) := by
    intro r
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have h1 : (r + 1) % 2 = 1 := by omega
      simp only [funs, msgs, h, h1, Nat.one_ne_zero, ↓reduceIte]
      decide
    · have h0 : (r + 1) % 2 = 0 := by omega
      simp only [funs, msgs, h, h0, Nat.one_ne_zero, ↓reduceIte]
      decide
  have htolIter : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (10 : ℤ) ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) →
      ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * |(e_cur : ℚ)| +
          ↑(msgs r).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r) := by
    intro r e_cur he_cur δ hδ
    have hbd : pbsNoiseBound 2 4 1 11 1 1 11 1 = 220 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    have hq_e : |(e_cur : ℚ)| ≤ 220 := by
      exact_mod_cast (by simpa [hbd] using he_cur : |e_cur| ≤ 220)
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hwt, hmod] at hδ
    have hlt2 : |(δ : ℚ)| < (2 : ℤ) := by
      norm_num at hδ ⊢
      linarith
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · simp only [funs, msgs, hr, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inr rfl) hlt2)
    · simp only [funs, msgs, hr, Nat.one_ne_zero, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inl rfl) hlt2)
  obtain ⟨e₂, hph₂, _, hbd₂⟩ := pbs_iter_correct 1 1 1 1 10 (by decide) (by decide) S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk funs msgs hflut hfnext htolIter ct_in 10 hph
    (by decide) 2
  exact ⟨e₂, hph₂, hbd₂ (by decide)⟩

/-- Concrete `< 1` regime witness on a randomized uniform-mod-4 input error law
(`P(e = 200) = 1 / 4`, `P(e = 0) = 3 / 4`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let inErrLaw : PMF ℤ :=
      (PMF.uniformOfFintype (Fin 4)).map (fun i : Fin 4 => if i = 0 then (200 : ℤ) else 0)
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw inErrLaw bkErrLaw
      kskErrLaw signLUT2048 6 (3 : ZMod 4)) < 1 := by
  intro inErrLaw bkErrLaw kskErrLaw
  have hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (10 : ℤ)} ≤ (1 / 4 : ℝ≥0) := by
    rw [PMF.toOuterMeasure_apply]
    have hsingle : (∑' e : ℤ, ({e : ℤ | ¬ |e| ≤ 10}.indicator inErrLaw) e) = inErrLaw 200 := by
      rw [tsum_eq_single (200 : ℤ)]
      · simp [Set.indicator]
      · intro e he
        by_cases h0 : e = 0
        · subst h0
          simp [Set.indicator]
        · have hz : inErrLaw e = 0 := by
            simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
            simp [h0, he]
          simp [Set.indicator, hz]
    rw [hsingle]
    have hval : inErrLaw 200 = (1 / 4 : ENNReal) := by
      simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
      norm_num
    rw [hval]
    norm_num
  have hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧
        |(err.2 k j).coeffs i| ≤ (1 : ℕ)} ≤ (0 : ℝ≥0) := by
    simp [bkErrLaw, PMF.toOuterMeasure_pure_apply]
  have hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) := by
    simp [kskErrLaw, PMF.toOuterMeasure_pure_apply]
  have htolLt : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(10 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
        (1 + ↑(2 : ℕ)) / 2 → signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hmod] at hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  exact (succProbability_pbsDecodeErrorGame_le (p := 4) 1 1 10 1 1 sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
    (by decide) hmargin htolLt (1 / 4) 0 0 hin hbk hksk).trans_lt (by norm_num)

/-- Concrete `= 1` boundary sharpness witnesses (`ZMod.modulusSwitch_halfStep_ne_zero`,
`succProbability_pbsDecodeErrorGame_halfModulus_eq_one`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 ∧
      Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
        (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4)) = 1 ∧
      ¬ Game.SuccWithin
        (fun (_ : Unit) (_ : ℕ) => pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
          (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro bkErrLaw kskErrLaw
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  have hhalf : ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 := by
    simpa using ZMod.modulusSwitch_halfStep_ne_zero (p := 4) (B := 256) (by decide) (by decide)
  have hbkS : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧ |(err.2 k j).coeffs i| ≤ (1 : ℕ) := by
    intro err herr
    simp only [bkErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _ _
    simp
  have hkskS : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (1 : ℤ) := by
    intro err herr
    simp only [kskErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _
    simp
  have htolHalf : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + ↑(2 : ℕ)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have heq := succProbability_pbsDecodeErrorGame_halfModulus_eq_one (p := 4) 1 1 1 1 sInLaw
    sRLWELaw bkErrLaw kskErrLaw (by decide) (by decide) (by decide) (by decide) hbkS hkskS
    signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4) (by decide) (by decide) hmargin htolHalf
  refine ⟨hhalf, heq, fun hsucc => ?_⟩
  have h1 := hsucc 0 () () trivial
  rw [heq] at h1
  exact absurd h1 (by norm_num)

/-! ### Nonvacuity for `LweCircularSecure` and `RlweCircularSecure` -/

private def kskBodyZeroWord : Distinguisher :=
  fun _ word =>
    let outer := (Decoder.bits.pair Decoder.bits).decode word
    let ekPair := (Decoder.nat.list.pair Decoder.nat.list).decode outer.1
    pure (decide (ekPair.2.getD 1 1 = 0))

private theorem kskBodyZeroWord_ppt : IsPPT encBool kskBodyZeroWord := by
  have hdec1 := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hdec2 := (Decoder.nat.list.pair Decoder.nat.list).computableInPolyTime
  refine ComputableInPolyTime.isPPTOn ?_
  polytime

private theorem kskBodyZeroWord_encode (κ : ℕ) (ek : TFHEEvalKey 1 1 2 1 1)
    (ctWord : List Bool) :
    kskBodyZeroWord κ (encodeEvalAndWord ek ctWord) =
      pure (decide ((ek.ksk.entries 0 0).body.val = 0)) := by
  unfold kskBodyZeroWord encodeEvalAndWord encodeTFHEEvalKey encTFHEEvalKeyResidues
  rw [Decoder.decode_enc]
  dsimp only
  rw [Decoder.decode_enc]
  have hget : (encKskResidues ek.ksk).getD 1 1 = (ek.ksk.entries 0 0).body.val := by
    have hidx : (kskIdxEquiv 1 1 1).symm ⟨1, by decide⟩ = (0, 0, Fin.last 1) := by decide
    have hlt : 1 < kskResidueCount 1 1 1 := by decide
    simp only [encKskResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true,
      Option.getD_some, kskVectorEquiv, Equiv.coe_fn_mk]
    rw [hidx]
    simp only [Fin.lastCases_last]
  rw [hget]

private theorem uniformTFHEEvalKey_kskBodyZero_prob :
    ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
      PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true = (1 / 2 : ENNReal) := by
  let idx1 : Fin (kskResidueCount 1 1 1) := kskIdxEquiv 1 1 1 (0, 0, Fin.last 1)
  unfold uniformTFHEEvalKeyLaw
  rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [Function.comp_def, evalKeyEquiv, Equiv.coe_fn_symm_mk, kskVectorEquiv, PMF.bind_map]
  have hdrop :
      ((PMF.uniformOfFintype (Fin (bkResidueCount 1 1 1) → ZMod 2)).bind fun _ =>
        (PMF.uniformOfFintype (Fin (kskResidueCount 1 1 1) → ZMod 2)).bind fun f =>
          PMF.pure (decide ((f idx1).val = 0))) =
        (PMF.uniformOfFintype (Fin (kskResidueCount 1 1 1) → ZMod 2)).bind fun f =>
          PMF.pure (decide ((f idx1).val = 0)) :=
    PMF.bind_const _ _
  rw [show ((PMF.uniformOfFintype (Fin (bkResidueCount 1 1 1) → ZMod 2)).bind fun _ => _) = _
    from hdrop]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    PMF.pure_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard : (2 : ℕ) ^ kskResidueCount 1 1 1 = 4 := by decide
  rw [hcard, ← Finset.mul_sum, Nat.cast_ofNat]
  have hsum :
      (∑ f : Fin (kskResidueCount 1 1 1) → ZMod 2,
        (if true = decide ((f idx1).val = 0) then (1 : ENNReal) else 0)) = 2 := by
    have hfilt :
        (∑ f : Fin (kskResidueCount 1 1 1) → ZMod 2,
          if decide ((f idx1).val = 0) then (1 : ENNReal) else 0) =
          ((Finset.univ.filter fun f : Fin (kskResidueCount 1 1 1) → ZMod 2 =>
            decide ((f idx1).val = 0) = true).card : ENNReal) := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcnt :
        (Finset.univ.filter fun f : Fin (kskResidueCount 1 1 1) → ZMod 2 =>
          decide ((f idx1).val = 0) = true).card = 2 := by
      decide
    simpa only [eq_comm (a := true), Nat.cast_ofNat] using hfilt.trans (congrArg Nat.cast hcnt)
  trans (4 : ENNReal)⁻¹ * 2
  · congr 1
    convert hsum
  · rw [show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]

private theorem hyb_kskBodyZero_prob (mBase : PMF (List Bool)) (κ : ℕ) :
    distinguishingGame
      ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
        mBase.map fun ctWord => encodeEvalAndWord ek ctWord)
      (kskBodyZeroWord κ) true = (1 / 2 : ENNReal) := by
  unfold distinguishingGame Game.withSetup
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  calc
    (mBase.bind fun _ => (uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
        PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true
        = ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
            PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true := by simp
    _ = 1 / 2 := uniformTFHEEvalKey_kskBodyZero_prob

private theorem not_indist_kskBodyZero {realE hybE : ℕ → PMF (List Bool)}
    (hreal : ∀ κ, distinguishingGame (realE κ) (kskBodyZeroWord κ) = PMF.pure true)
    (hhyb : ∀ κ, distinguishingGame (hybE κ) (kskBodyZeroWord κ) true = (1 / 2 : ENNReal)) :
    ¬ ComputationallyIndistinguishable realE hybE := by
  intro h
  have hneg := h kskBodyZeroWord kskBodyZeroWord_ppt
  have hadv (κ : ℕ) :
      Game.advantage (distinguishingGame (realE κ) (kskBodyZeroWord κ))
        (distinguishingGame (hybE κ) (kskBodyZeroWord κ)) = 1 / 2 := by
    rw [Game.advantage, hreal κ, Game.succProbability, Game.succProbability, hhyb κ]
    simp only [PMF.pure_apply, ite_true, ENNReal.toNNReal_one]
    rw [show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe,
      NNReal.nnDist_eq, tsub_eq_zero_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1),
      max_eq_left zero_le, tsub_eq_iff_eq_add_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
    ring
  simp_rw [hadv] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Failing-instance nonvacuity for `LweCircularSecure`: at `d = 1, q = 2, n = 1, ℓ = 1, ℓ_ks = 1`
with zero secret and zero errors, `kskBodyZeroWord` achieves constant distinguishing advantage
`1 / 2`. -/
private theorem not_lweCircularSecure_zeroNoise :
    ¬ LweCircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1)
        (fun _ => PMF.pure (fun _ => false)) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure (0, 0)) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) := by
  refine not_indist_kskBodyZero (fun κ => ?_) (fun κ => hyb_kskBodyZero_prob _ κ)
  unfold distinguishingGame Game.withSetup tfheLweKeyRealBaseEnsemble tfheEvalKeyLaw bkLaw lweKskLaw
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  repeat refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp [lweEncrypt, dotProduct, binarySecret]

/-- Failing-instance nonvacuity for `RlweCircularSecure`: at `d = 1, q = 2, n = 1, ℓ = 1, ℓ_ks = 1`
with zero secret and zero errors, `kskBodyZeroWord` achieves constant distinguishing advantage
`1 / 2`. -/
private theorem not_rlweCircularSecure_zeroNoise :
    ¬ RlweCircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1)
        (fun _ => PMF.pure (fun _ => false)) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure (0, 0)) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) := by
  refine not_indist_kskBodyZero (fun κ => ?_) (fun κ => hyb_kskBodyZero_prob _ κ)
  unfold distinguishingGame Game.withSetup tfheRlweKeyRealBaseEnsemble tfheEvalKeyLaw bkLaw
    lweKskLaw
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  repeat refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp [lweEncrypt, dotProduct, binarySecret]

/-- Concrete odd-modulus `n = 0` (`q κ = 2 * κ + 3`) security break with zero noise. -/
example :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 0) (fun κ => 2 * κ + 3) (fun _ => PMF.pure Fin.elim0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 0) (fun κ => 2 * κ + 3) (fun _ => PMF.pure Fin.elim0)
        (fun _ => PMF.pure 0) (fun κ => (((2 * κ + 3) / 2 : ℕ) : ZMod (2 * κ + 3)))) :=
  not_lweCt_indistinguishable_zeroDim (fun _ => PMF.pure Fin.elim0) (fun κ => by omega)

private theorem moduleLWE_uniformError_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (ε : ℕ → ControlTime.ControlProfile → ℝ≥0) :
    Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (sLaw κ)
        (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε := by
  intro κ _ D _
  have hreal :
      ModuleLWE.realGame (sLaw κ)
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))) (D κ) =
        ModuleLWE.randomGame (D κ) := by
    rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
    have hshift (s : Fin (d κ) → Fin (n κ) → ZMod (q κ)) :
        ((PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun e =>
          ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
        (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun b =>
          ProbComp.eval (D κ A b) := by
      have hmap := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s))
      conv_rhs => rw [← hmap, PMF.bind_map]
      rfl
    simp_rw [hshift, PMF.bind_const]
  dsimp only
  rw [hreal, Game.advantage_self]
  exact zero_le

private theorem lweErrorLaw_uniform {q : ℕ} [NeZero q] :
    lweErrorLaw (PMF.uniformOfFintype (ZMod q)) =
      PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod q) := by
  let eEquiv : ZMod q ≃ (Fin 1 → Fin 1 → ZMod q) :=
    { toFun := fun e _ _ => e
      invFun := fun f => f 0 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => funext fun j => by
        simp only [Fin.eq_zero i, Fin.eq_zero j] }
  exact Probability.PMF.uniformOfFintype_map_equiv eEquiv

/-- Positive + negative hoisted-overhead witness for `lweCt_controlWithin_of_moduleLWE`:
one existentially obtained overhead tuple instantiates across two distinct secret laws and two
dimensions (`n = 1` vs `n = 2`) under uniform noise with a nontrivial profile-dependent `< 1`
bound, while zero-dimension and zero-noise binary instances refute `< 1` and `< 1 / 2` bounds. -/
example :
    let ε : ℕ → ControlTime.ControlProfile → ℝ≥0 :=
      fun _ B => ((B.tapes + B.states + B.profile 0 + 3 : ℕ) : ℝ≥0)⁻¹
    (∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ : ℕ,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure (fun _ => 0))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure (fun _ => 0))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ => 1))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ => 1))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B))) ∧
    (¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure Fin.elim0)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure Fin.elim0)
          (fun _ => PMF.pure 0) (fun _ => ((2 / 2 : ℕ) : ZMod 2)) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) := by
  intro ε
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
      lweCt_controlWithin_of_moduleLWE (q := fun _ => 2) (m₀ := fun _ => 0) (m₁ := fun _ => 1)
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [0])
        (ComputableInPolyTime.const [1])
    have hLWE₁ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
      (n := fun _ => 1) (q := fun _ => 2) (fun _ => lweSecretLaw (PMF.pure (fun _ => 0))) ε
    have hLWE₂ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 2)
      (n := fun _ => 1) (q := fun _ => 2) (fun _ => lweSecretLaw (PMF.pure (fun _ => 1))) ε
    simp only [← lweErrorLaw_uniform] at hLWE₁ hLWE₂
    exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr hLWE₁, htr hLWE₂⟩
  · exact not_lweCt_controlWithin_zeroDim (q := fun _ => 2) (fun _ => PMF.pure Fin.elim0)
      (κ := 0) le_rfl (fun _ _ => by norm_num)
  · exact not_lweCt_controlWithin_zeroNoiseBinary (κ := 0) (fun _ _ => by norm_num)

/-- Positive hoisted-overhead witness for `rlweTestPoly_controlWithin_of_moduleLWE`: one
existentially obtained overhead tuple instantiates across two distinct RLWE secret laws under
uniform noise with a nontrivial profile-dependent `< 1` bound. -/
example :
    let ε : ℕ → ControlTime.ControlProfile → ℝ≥0 :=
      fun _ B => ((B.tapes + B.states + B.profile 0 + 3 : ℕ) : ℝ≥0)⁻¹
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ : ℕ,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0)
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0)
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1))
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1))
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  intro ε
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
    rlweTestPoly_controlWithin_of_moduleLWE (d := fun _ => 2) (q := fun _ => 2)
      (f₀ := fun _ _ => 0) (f₁ := fun _ _ => 1) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const [0, 0]) (ComputableInPolyTime.const [1, 1])
  have hLWE₁ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
    (n := fun _ => 2) (q := fun _ => 2) (fun _ => PMF.pure 0) ε
  have hLWE₂ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
    (n := fun _ => 2) (q := fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1)) ε
  exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr hLWE₁, htr hLWE₂⟩

section BlindRotateVariance

open Cslib.Crypto.RLWE.CKKSAndTFHE

private def rademacherVal (b : Bool) : ℤ := if b then 1 else -1

private theorem expect_rademacher :
    Probability.PMF.expect (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) = 0 := by
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private theorem variance_rademacher_le_one :
    Probability.PMF.variance (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) ≤
      (1 : ℝ) ^ 2 := by
  rw [Probability.PMF.variance_eq_expect_sq_sub_sq, expect_rademacher, zero_pow two_ne_zero,
    sub_zero]
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private def signLUT65536 : ZMod (2 * 4) → ZMod 65536 :=
  fun k => if k.val < 4 then (16384 : ZMod 65536) else (-16384 : ZMod 65536)

private theorem signLUT65536_negacyclic : IsNegacyclicLUT 4 65536 signLUT65536 := by
  intro k
  fin_cases k <;> decide

private theorem signLUT65536_flat_at6 {δ : ℤ} (hδ : |(δ : ℚ)| < (2 : ℤ)) :
    signLUT65536 (6 + ↑δ) = signLUT65536 6 := by
  have hbd : |δ| < 2 := by exact_mod_cast hδ
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have ⟨h1, h2⟩ := abs_lt.mp hbd
    omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete TFHE external-product (`≤ 88`), 2-step adaptive blind-rotation additive variance
(`≤ 176`), and per-coefficient Chebyshev tail (`≤ 11 / 25 < 1` at `B = 20`) witness at `d = 4`,
`n = 2`, `q = 2048`, `b_g = 1`, `ℓ = 11` under Rademacher (`±1`, variance `1`) RGSW errors. -/
example
    (S : Negacyclic (ZMod 2048) 4) (s_in : Fin 2 → Bool)
    (a₀ a₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (ct : Ciphertext 4 2048) (a : Fin 2 → ZMod 8) (b : ZMod 8) (i : Fin 4) :
    let μ_step : RGSWCoeffIdx 4 11 → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let μ : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    Probability.PMF.variance (Probability.PMF.pi μ_step)
      (fun ω => ((rgswExtNoise 1 11 ct (rgswErrPoly₀ rademacherVal ω)
        (rgswErrPoly₁ rademacherVal ω)).coeffs i : ℝ)) ≤ 88 ∧
    Probability.PMF.variance (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)) ≤ 176 ∧
    ((bkCoeffProductLaw μ).toOuterMeasure
      {ω | (20 : ℝ) ≤ |((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)|}).toReal ≤ 11 / 25 := by
  intro μ_step μ
  have hext := variance_rgswExtNoise_le 1 11 ct rademacherVal μ_step 1
    (fun _ => variance_rademacher_le_one) i
  have hbr := variance_blindRotateNoise_le 1 S s_in a₀ a₁ rademacherVal μ 1
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one) a b
    (testPoly signLUT2048) i
  have hcheb := blindRotateNoise_chebyshev_coeff_le 1 S s_in a₀ a₁ rademacherVal μ 1 20
    (by norm_num) (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one) a b
    (testPoly signLUT2048) i
  have h88 : rgswExtVarianceBound 4 1 11 1 = 88 := by
    unfold rgswExtVarianceBound
    norm_num
  have h176 : blindRotateVarianceBound 2 4 1 11 1 = 176 := by
    unfold blindRotateVarianceBound rgswExtVarianceBound
    norm_num
  refine ⟨hext.trans_eq h88, hbr.trans_eq h176, hcheb.trans ?_⟩
  rw [h176]
  norm_num

/-- Concrete `< 1 / 50` PBS decoding-error witness via
`succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` at `q = 2048, B_br = 100` under
Rademacher (`±1`, variance `1`) bootstrapping-key noise. -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWE2048 : PMF (Negacyclic (ZMod 2048) 4)) :
    let μ11 : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let ksk11 : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure 0
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE2048 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ11)
      ksk11 signLUT2048 6 (3 : ZMod 4)).succProbability < 1 / 50 := by
  intro μ11 ksk11
  have htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := fun _ hδ =>
    signLUT2048_flat_of_lt (Or.inr rfl) (by
      have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith)
  have h1 := succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance (p := 4)
    1 1 0 100 0 sInLaw sRLWE2048 (PMF.pure 0) rademacherVal μ11 1 ksk11
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one)
    (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
    (by decide) (by decide) htol 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
    (by simp [ksk11, PMF.toOuterMeasure_pure_apply])
  refine h1.trans_lt ?_
  simp only [zero_add, add_zero, blindRotateVarianceBound, rgswExtVarianceBound]
  rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
  norm_num

/-- Concrete `< 1` PBS decoding-error witness via
`succProbability_pbsDecodeErrorGame_le_of_variance` (`pbsNoiseMarginOK`) at `q = 65536, ℓ = 16,
B_rgsw = 20` under Rademacher (`±1`, variance `1`) bootstrapping-key noise. -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWE65536 : PMF (Negacyclic (ZMod 65536) 4)) :
    let μ16 : Fin 2 → RGSWCoeffIdx 4 16 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let ksk16 : PMF (Fin 4 → Fin 16 → ℤ) := PMF.pure 0
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE65536 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ16)
      ksk16 signLUT65536 6 (3 : ZMod 4)).succProbability < 1 := by
  intro μ16 ksk16
  have htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(65536 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(65536 % (2 * 4) : ℕ) / ↑(65536 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT65536 (6 + ↑δ) = signLUT65536 6 := fun _ hδ =>
    signLUT65536_flat_at6 (by
      have hmod : (↑(65536 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 16 20 1 16 0 4 65536 := by
    unfold pbsNoiseMarginOK
    decide
  have h2 := succProbability_pbsDecodeErrorGame_le_of_variance (p := 4)
    1 1 0 20 0 sInLaw sRLWE65536 (PMF.pure 0) rademacherVal μ16 1 ksk16
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one)
    (by decide) (by decide) signLUT65536 signLUT65536_negacyclic 6 (3 : ZMod 4)
    (by decide) hmargin htol 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
    (by simp [ksk16, PMF.toOuterMeasure_pure_apply])
  refine h2.trans_lt ?_
  simp only [zero_add, add_zero]
  rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
  norm_num

end BlindRotateVariance

section Automorphic

private meta def mkTestKSK (d q ℓ b : ℕ) (S S_in : Negacyclic (ZMod q) d) : KeySwitchKey d q ℓ where
  entries j :=
    ⟨1 + negacyclicX, (1 + negacyclicX) * S + (2 ^ (j.val * b) : ZMod q) • S_in⟩

private meta def mkTestABK (m q ℓ_g ℓ_ak n b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) : AutBootKey m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => 0) (fun _ => 0)
  ak5 := mkTestKSK (2 ^ m) q ℓ_ak b_ak S (galoisAutomorph 5 odd_five S)
  akNeg := mkTestKSK (2 ^ m) q ℓ_ak b_ak S
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)

private meta def checkAutBlindRotate (m q ℓ n b : ℕ) : Bool :=
  let S : Negacyclic (ZMod q) (2 ^ m) := 1 + negacyclicX
  let s_in : Fin n → ℤ := fun i => if i.val % 2 = 0 then 1 else -1
  let a : Fin n → ZMod (2 * 2 ^ m) := fun i => ((2 * i.val + 1 : ℕ) : ZMod (2 * 2 ^ m))
  let body : ZMod (2 * 2 ^ m) := 3
  let tv : Negacyclic (ZMod q) (2 ^ m) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod q)
  let abk := mkTestABK m q ℓ ℓ n b b S s_in
  let ct := autBlindRotate b b abk a body tv
  let rot := body - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))
  let expected := negacyclicMonomial (2 * 2 ^ m - rot.val) * tv
  decide (ct.phase S = expected)

private meta def checkAutPBS_m3 : ZMod 3 :=
  let q := 16383
  let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
  let s_in : Fin 3 → ℤ := ![1, -1, 0]
  let abk := mkTestABK 3 q 14 14 3 1 1 S s_in
  let ksk : LWEKeySwitchKey (2 ^ 3) 3 q 14 :=
    ⟨fun j r => ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      (2 ^ (r.val * 1) : ZMod q) * S.coeffs j⟩⟩
  let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
  let ct_in : LWECiphertext 3 q :=
    ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      ((4093 : ℤ) : ZMod q)⟩
  ZMod.modulusSwitch 3 ((autPBS 1 1 1 abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)))

private meta def checkAutBlindRotateEvenSkip : Bool :=
  let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
  let s_in : Fin 1 → ℤ := ![1]
  let a : Fin 1 → ZMod (2 * 2 ^ 2) := ![2]
  let tv : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
  let abk := mkTestABK 2 17 2 2 1 3 3 S s_in
  let ct := autBlindRotate 3 3 abk a 0 tv
  let expected := negacyclicMonomial (2 * 2 ^ 2 - (0 - a 0 * (s_in 0 : ZMod _)).val) * tv
  decide (ct.phase S ≠ expected)

/-- info: (true, true, true, 1, true) -/
#guard_msgs in
#eval (checkAutBlindRotate 2 17 2 2 3,
  checkAutBlindRotate 3 17 3 3 2,
  checkAutBlindRotate 4 17 4 4 2,
  checkAutPBS_m3,
  checkAutBlindRotateEvenSkip)

private meta def mkTestWBK (w m q ℓ_g ℓ_ak n b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) :
    WindowedAutBootKey w m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => 0) (fun _ => 0)
  ak r := mkTestKSK (2 ^ m) q ℓ_ak b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
  akNeg := mkTestKSK (2 ^ m) q ℓ_ak b_ak S
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)

private meta def checkWindowedAutMask {n : ℕ} (w m q ℓ b : ℕ) (a : Fin n → ZMod (2 * 2 ^ m)) :
    Bool :=
  let S : Negacyclic (ZMod q) (2 ^ m) := 1 + negacyclicX
  let s_in : Fin n → ℤ := fun i => if i.val % 2 = 0 then 1 else -1
  let body : ZMod (2 * 2 ^ m) := 4
  let tv : Negacyclic (ZMod q) (2 ^ m) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod q)
  let wbk := mkTestWBK w m q ℓ ℓ n b b S s_in
  let ct := windowedAutBlindRotate b b wbk a body tv
  let rot := body - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))
  let expected := negacyclicMonomial (2 * 2 ^ m - rot.val) * tv
  decide (ct.phase S = expected)

private meta def checkWindowedAutPBS_m3 : ZMod 3 :=
  let q := 16383
  let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
  let s_in : Fin 2 → ℤ := ![1, -1]
  let wbk := mkTestWBK 2 3 q 14 14 2 1 1 S s_in
  let ksk : LWEKeySwitchKey (2 ^ 3) 2 q 14 :=
    ⟨fun j r => ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + (1 : ℤ)⟩⟩
  let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
  let ct_in : LWECiphertext 2 q :=
    ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      ((4093 : ℤ) : ZMod q)⟩
  ZMod.modulusSwitch 3
    ((windowedAutPBS 1 1 1 wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q)))

private meta def checkWindowedAutBoundary : Bool :=
  let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
  let s_in : Fin 1 → ℤ := ![1]
  let tv : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
  let wbk2 := mkTestWBK 2 2 17 2 2 1 3 3 S s_in
  let ctEven := windowedAutBlindRotate 3 3 wbk2 ![2] 0 tv
  let expEven := negacyclicMonomial (2 * 2 ^ 2 - (0 - (2 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
  let wbk0 := mkTestWBK 0 2 17 2 2 1 3 3 S s_in
  let ct0 := windowedAutBlindRotate 3 3 wbk0 ![5] 0 tv
  let exp0 := negacyclicMonomial (2 * 2 ^ 2 - (0 - (5 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
  decide (ctEven.phase S ≠ expEven ∧ ct0.phase S ≠ exp0)

/-- info: (true, true, true, true, true, true, true, 1, true) -/
#guard_msgs in
#eval (checkWindowedAutMask 2 3 17 3 2 (![5, 3] : Fin 2 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![15, 1] : Fin 2 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![13] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![15] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![0] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 4 17 4 2 (fun i : Fin 4 => ((2 * i.val + 1 : ℕ) : ZMod (2 * 2 ^ 4))),
  checkWindowedAutMask 3 4 17 4 2 (![1, 31] : Fin 2 → ZMod (2 * 2 ^ 4)),
  checkWindowedAutPBS_m3,
  checkWindowedAutBoundary)

end Automorphic

end Concrete

/-! ### Executable materialized `blindRotateAcc`, `blindRotate`, and `pbs` regression checks -/

private meta def runMaterializedBlindRotate16 (n : ℕ) (useWrongKey : Bool) (initNoise : ZMod 16) :
    ℕ × ℕ :=
  let S : Negacyclic (ZMod 16) 4 := Negacyclic.ofCoeffs ![1, 3, 15, 2]
  let s_in : Fin n → Bool := fun i => if useWrongKey then false else decide (i.val = 0)
  let a₀ : Fin n → Fin 2 → Negacyclic (ZMod 16) 4 :=
    fun i j => Negacyclic.ofCoeffs fun r => ((i.val + 2 * j.val + 3 * r.val + 1 : ℕ) : ZMod 16)
  let a₁ : Fin n → Fin 2 → Negacyclic (ZMod 16) 4 :=
    fun i j => Negacyclic.ofCoeffs fun r => ((3 * i.val + j.val + 5 * r.val + 2 : ℕ) : ZMod 16)
  let bk : Fin n → RGSWCiphertext 4 16 2 := fun i =>
    rgswEncrypt 2 S (if s_in i then 1 else 0) (a₀ i) (a₁ i) 0 0
  let a_br : Fin n → ZMod 8 := fun i => if i.val = 0 then 4 else 0
  let tv : Negacyclic (ZMod 16) 4 :=
    Negacyclic.ofCoeffs fun j => if j.val < 4 then (4 : ZMod 16) else (12 : ZMod 16)
  let a_init : Negacyclic (ZMod 16) 4 := Negacyclic.ofCoeffs ![5, 2, 11, 7]
  let acc₀ : Ciphertext 4 16 :=
    ⟨a_init, a_init * S + (tv + initNoise • (1 : Negacyclic (ZMod 16) 4))⟩
  let ctAcc := blindRotateAcc 2 bk a_br 0 acc₀
  let ctTriv := blindRotate 2 bk a_br 0 tv
  ((ZMod.modulusSwitch 4 ((ctAcc.phase S).coeffs 0)).val,
    (ZMod.modulusSwitch 4 ((ctTriv.phase S).coeffs 0)).val)

private meta def runMaterializedPBS2048 (n : ℕ) (eIn : ℤ) : ℕ :=
  let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let s_in : Fin n → Bool := fun i => decide (i.val % 3 = 0)
  let e₀ : Fin n → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
  let e₁ : Fin n → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
  let a₀ : Fin n → Fin 11 → Negacyclic (ZMod 2048) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((17 * i.val + 5 * j.val + r.val + 3 : ℕ) : ZMod 2048)
  let a₁ : Fin n → Fin 11 → Negacyclic (ZMod 2048) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((9 * i.val + 13 * j.val + 7 * r.val + 1 : ℕ) : ZMod 2048)
  let bk : Fin n → RGSWCiphertext 4 2048 11 := fun i =>
    rgswEncrypt 1 S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (e₀ i) (e₁ i)
  let ksk : LWEKeySwitchKey 4 n 2048 11 := ⟨fun j r =>
    let mask : Fin n → ZMod 2048 :=
      fun i => ((11 * j.val + 3 * r.val + 5 * i.val + 7 : ℕ) : ZMod 2048)
    ⟨mask, mask ⬝ᵥ binarySecret 2048 s_in +
      (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (1 : ZMod 2048)⟩⟩
  let a_in : Fin n → ZMod 2048 := fun i => ((257 * i.val + 19 : ℕ) : ZMod 2048)
  let ct_in : LWECiphertext n 2048 :=
    ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in + (((6 : ℤ) * (2048 / 8 : ℕ) + eIn : ℤ) : ZMod 2048)⟩
  let lut : ZMod (2 * 4) → ZMod 2048 :=
    fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)
  let ct_out := pbs 1 1 bk ksk lut ct_in
  (ZMod.modulusSwitch 4 (ct_out.phase (binarySecret 2048 s_in))).val

/-- info: ((3, 3), (3, 3), (3, 3), (1, 1), (0, 3), 3, 1) -/
#guard_msgs in
#eval (runMaterializedBlindRotate16 4 false (-1),
  runMaterializedBlindRotate16 8 false (-1),
  runMaterializedBlindRotate16 16 false (-1),
  runMaterializedBlindRotate16 16 true 0,
  runMaterializedBlindRotate16 16 false (-2),
  runMaterializedPBS2048 8 10,
  runMaterializedPBS2048 8 1024)

section SignedPBS

private meta def runMaterializedSignedBR (n ℓ shift : ℕ) (useWrongKey : Bool) : ℕ :=
  let q := 16384
  let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let s_in : Fin n → Bool := fun i => if useWrongKey then false else decide (i.val = 0)
  let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let a₀ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((3 * i.val + 5 * j.val + 7 * r.val + 3 : ℕ) : ZMod q)
  let a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((5 * i.val + 3 * j.val + 11 * r.val + 2 : ℕ) : ZMod q)
  let bk : Fin n → RGSWCiphertext 4 q ℓ := fun i =>
    rgswEncrypt 4 (castPoly S) ((2 ^ shift : ZMod q) • (if s_in i then 1 else 0))
      (a₀ i) (a₁ i) (fun _ => e) (fun _ => e)
  let f : ZMod 8 → ZMod q := fun x =>
    if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
  let a_br : Fin n → ZMod 8 := fun i => if i.val = 0 then 4 else 0
  let ct := approxSignedBlindRotate 4 shift bk a_br 3 (testPoly f)
  (ZMod.modulusSwitch 3 ((ct.phase (castPoly S)).coeffs 0)).val

private meta def runMaterializedSignedPBS (n ℓ shift : ℕ) : ℕ :=
  let q := 16384
  let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let s_in : Fin n → Bool := fun i => decide (i.val = 0)
  let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let a₀ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((3 * i.val + 5 * j.val + 7 * r.val + 3 : ℕ) : ZMod q)
  let a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((5 * i.val + 3 * j.val + 11 * r.val + 2 : ℕ) : ZMod q)
  let bk : Fin n → RGSWCiphertext 4 q ℓ := fun i =>
    rgswEncrypt 4 (castPoly S) ((2 ^ shift : ZMod q) • (if s_in i then 1 else 0))
      (a₀ i) (a₁ i) (fun _ => e) (fun _ => e)
  let ksk : LWEKeySwitchKey 4 n q 4 := ⟨fun j r =>
    let mask : Fin n → ZMod q :=
      fun i => ((7 * j.val + 3 * r.val + 5 * i.val + 7 : ℕ) : ZMod q)
    ⟨mask, mask ⬝ᵥ binarySecret q s_in +
      ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
  let f : ZMod 8 → ZMod q := fun x =>
    if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
  let a_in : Fin n → ZMod q := fun i => if i.val = 0 then (2048 : ZMod q) else 0
  let ct_in : LWECiphertext n q := ⟨a_in, ((-2047 : ℤ) : ZMod q)⟩
  let ct_out := approxSignedPBS 4 shift 4 bk ksk f ct_in
  (ZMod.modulusSwitch 3 (ct_out.phase (binarySecret q s_in))).val

/-- info: (2, 2, 2, 1, 2, 2, 2) -/
#guard_msgs in
#eval (runMaterializedSignedBR 4 3 2 false,
  runMaterializedSignedBR 8 3 2 false,
  runMaterializedSignedBR 16 3 2 false,
  runMaterializedSignedBR 16 3 2 true,
  runMaterializedSignedPBS 8 3 2,
  runMaterializedSignedPBS 16 3 2,
  runMaterializedSignedPBS 8 4 0)

end SignedPBS
