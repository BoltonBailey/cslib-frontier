/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

import CslibFrontier.Crypto.Computational.RLWE.CRT
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic

/-!
# Li-Micciancio Key-Recovery Attack Steps and Unit-Mask CKKS One-Time Indistinguishability

Formalizes algebraic secret-key recovery following Li and Micciancio [LiMicciancio2021] against
approximate CKKS decryption (`Cslib.Crypto.RLWE.CKKS`), one-time (single-ciphertext) passive
indistinguishability of unit-mask CKKS from rank-1 `DecisionModuleLWEWith` at power-of-two
splitting primes, and unbounded/non-PPT 2-Enc/1-Dec query-level `IND-CPA^D` attack witnesses on
symmetric-key (`PK = Unit`) CKKS. These results do **not** establish a PPT or multi-query
`IND-CPA` vs. `IND-CPA^D` separation (see Scope):

1. **General algebraic Li-Micciancio key recovery** (`recoverSecret`, `recoverSecret_encrypt_eq`,
   `encode_decode_eq_self`, `encode_decrypt_eq_centerLiftPoly`, `recoverSecret_of_decrypt_eq`):
   for any CKKS ciphertext `ct = encrypt s u.val m e` over `Negacyclic (ZMod q) d` with invertible
   mask `u`, observing `y = centerLiftPoly (ct.phase s)` (or, for `d = 2 ^ m`, the complex-slot
   `CKKS.decrypt` output re-encoded via `CKKS.encode`) deterministically recovers the exact secret
   key `s = u⁻¹ * (ct.body - castPoly y)` unconditionally (with no wrap-around precondition on the
   key-recovery ciphertext, because `castPoly (centerLiftPoly p) = p`).
2. **Unit-mask CKKS one-time passive indistinguishability from `DecisionModuleLWEWith`**
   (`unitMaskLaw`, `closeTo_unitMaskLaw_uniform`, `nonUnitFraction_negacyclic_two_pow_prime_eq`,
   `nonUnitFraction_negacyclic_two_pow_prime_le`, `unitFraction_negacyclic_two_pow_prime_eq`,
   `closeTo_unitMaskLaw_uniform_two_pow_prime`, `unitMaskCiphertextLaw`,
   `unitMaskCiphertextLaw_uniformSecret_eq`, `unitMask_oneTime_advantage_le`,
   `unitMask_oneTime_advantage_le_two_pow_prime`,
   `unitMask_oneTime_indistinguishable_of_moduleLWEWith`,
   `unitMask_oneTime_indistinguishable_of_moduleLWEWith_two_pow_prime`): sampling
   `a ← Uniform(R_qˣ)` stays within statistical distance `nonUnitFraction R_q` of
   `CKKS.ciphertextLaw`. At splitting primes `2 * 2 ^ m ∣ q - 1`, CRT (`negacyclicCRTEquiv`) yields
   `nonUnitFraction (Negacyclic (ZMod q) (2 ^ m)) = 1 - (1 - q⁻¹) ^ (2 ^ m) ≤ 2 ^ m / q`, giving
   both concrete (`+ 2 * (2 ^ m / q)`) and asymptotic `ComputationallyIndistinguishable` one-time
   (single-ciphertext) passive indistinguishability for power-of-two degrees `d κ = 2 ^ (m κ + 1)`
   from rank-1 `DecisionModuleLWEWith` whenever `Negligible (fun κ => 2 ^ (m κ + 1) / q κ)` (e.g.,
   in the non-LLL subexponential modulus regime `q κ = 2 ^ ((d κ) ^ ε)`, `0 < ε < 1`, with growing
   `poly(κ)` degree `d κ`; note that 1D `d = 1` Module-LWE is broken in PPT whenever
   `B_s * B_e = o(q)`). For a uniform secret `s ← Uniform(R_q)`, a single unit-mask ciphertext is
   already an unconditional one-time pad.
3. **Unbounded/non-PPT 2-Enc/1-Dec query-level `IND-CPA^D` attack witnesses**
   (`unitMaskCKKSScheme`, `unitMaskCKKSDecodedScheme`, `standardCKKSScheme`,
   `liMicciancioAdversary`, `liMicciancioDecodedAdversary`,
   `indCPADAdvantage_unitMaskCKKSScheme_eq_one`,
   `indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one`,
   `indCPADAdvantage_standardCKKSScheme_eq`,
   `indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq`,
   `indCPADAdvantage_standardCKKSScheme_prime_eq`): explicit unbounded `ProbOracleComp` adversaries
   making 2 `Enc` queries and 1 `Dec` query against symmetric-key (`PK = Unit`) CKKS achieve exact
   advantage `1` on unit-mask CKKS (using exact infinite-precision `ℂ` `CKKS.decrypt`/`CKKS.encode`
   in the decoded-slot variant) and exact advantage `card R_qˣ / card R_q` (`= (1 - 1 / q) ^ (2^m)`
   at splitting primes `2 * 2 ^ m ∣ q - 1`) on unmodified `CKKS.ciphertextLaw`.

## Scope

* `[LiMicciancio2021]` and `[CheonKimKimSong2017]` are cited as literature references; primary
  paper PDFs were not locally inspected for internal theorem or page locators.
* Passive security proves only single-ciphertext (1-Enc), fixed-two-message one-time
  indistinguishability via `CKKS.oneTime_indistinguishable_of_moduleLWEWith`, matching `CKKS.lean`.
  It does **not** prove multi-query passive `indCPAGame` security, and in symmetric-key
  (`PK = Unit`) mode 1-Enc security does not imply 2-Enc passive security (a 2-Enc, 0-Dec passive
  adversary already breaks zero-noise/low-noise symmetric CKKS).
* `liMicciancioAdversary` and `liMicciancioDecodedAdversary` are unbounded `noncomputable`
  `ProbOracleComp` adversaries with no `IsOraclePPT` efficiency certificate, and
  `unitMaskCKKSDecodedScheme` / `liMicciancioDecodedAdversary` rely on exact infinite-precision `ℂ`
  `CKKS.decrypt` and `CKKS.encode`.
* A full PPT, multi-query `IND-CPA` vs. `IND-CPA^D` separation remains open.

## Main definitions

* `Cslib.Crypto.RLWE.CKKSAndTFHE.recoverSecret`: algebraic secret-key recovery from an invertible-
  mask ciphertext and observed approximate phase.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.nonUnitFraction`, `Cslib.Crypto.RLWE.CKKSAndTFHE.unitFraction`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskLaw`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskCiphertextLaw`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskEncodedEnsemble`: unit-mask distribution and ensemble.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskCKKSScheme`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskCKKSDecodedScheme`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.standardCKKSScheme`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.liMicciancioAdversary`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.liMicciancioDecodedAdversary`: symmetric-key CKKS
  `ApproxHEScheme` instances and unbounded 2-Enc/1-Dec `IND-CPA^D` attack adversaries.

## Main results

* `Cslib.Crypto.RLWE.CKKSAndTFHE.recoverSecret_encrypt_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.encode_decode_eq_self`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.recoverSecret_of_decrypt_eq`: exact deterministic key recovery.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.nonUnitFraction_negacyclic_two_pow_prime_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.nonUnitFraction_negacyclic_two_pow_prime_le`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitFraction_negacyclic_two_pow_prime_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.closeTo_unitMaskLaw_uniform_two_pow_prime`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskCiphertextLaw_uniformSecret_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_advantage_le_two_pow_prime`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_indistinguishable_of_moduleLWEWith_two_pow_prime`:
  one-time passive indistinguishability of unit-mask CKKS from `DecisionModuleLWEWith` at
  power-of-two splitting primes.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_unitMaskCKKSScheme_eq_one`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_standardCKKSScheme_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_standardCKKSScheme_prime_eq`: unbounded/non-PPT
  2-Enc/1-Dec query-level `IND-CPA^D` attack steps.

## References

* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKSAndTFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. General Algebraic Li–Micciancio Key Recovery -/

/-- Li–Micciancio algebraic secret-key recovery formula `u⁻¹ * (ct.body - castPoly y)` given an
invertible ciphertext mask `u` and recovered integer phase `y = m + e`. -/
@[expose] def recoverSecret {d q : ℕ} (u : (Negacyclic (ZMod q) d)ˣ)
    (ct : Ciphertext d q) (y : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  u⁻¹.val * (ct.body - castPoly y)

@[simp, scoped grind =]
theorem recoverSecret_eq {d q : ℕ} (u : (Negacyclic (ZMod q) d)ˣ)
    (ct : Ciphertext d q) (y : Negacyclic ℤ d) :
    recoverSecret u ct y = u⁻¹.val * (ct.body - castPoly y) := rfl

/-- **General algebraic Li–Micciancio key-recovery theorem (centered-lift phase)**: for any CKKS
ciphertext `ct = encrypt s u.val m e` with invertible mask `u`, observing
`y = centerLiftPoly (ct.phase s)` deterministically recovers the exact secret key `s`
unconditionally (no wrap-around precondition is needed, since `castPoly (centerLiftPoly p) = p`). -/
theorem recoverSecret_encrypt_eq {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (u : (Negacyclic (ZMod q) d)ˣ) (m e : Negacyclic ℤ d) :
    let ct := CKKS.encrypt s u.val m e
    recoverSecret u ct (centerLiftPoly (ct.phase s)) = s := by
  intro ct
  dsimp only [ct]
  rw [recoverSecret_eq, castPoly_centerLiftPoly, CKKS.phase_encrypt, CKKS.encrypt_eq]
  simp only [map_add]
  calc u⁻¹.val * (u.val * s + castPoly m + castPoly e - (castPoly m + castPoly e))
      = (u⁻¹.val * u.val) * s := by ring
    _ = 1 * s := by rw [Units.inv_mul]
    _ = s := one_mul s

/-- Applying `CKKS.encode` at nonzero scale `Δ` to `CKKS.decode Δ y` recovers the exact integer
polynomial `y`. -/
theorem encode_decode_eq_self {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (y : Negacyclic ℤ (2 ^ m)) :
    CKKS.encode hm Δ (CKKS.decode (pow_ne_zero m two_ne_zero) Δ y) = y := by
  have hd := pow_ne_zero m two_ne_zero
  have hreal :
      (CKKS.canonicalEmbedRealEquiv hm) (Δ⁻¹ • mapPoly (Int.castRingHom ℝ) y) =
        CKKS.decode hd Δ y := by
    funext j
    rw [CKKS.decode_apply, ← CKKS.embedInt_apply, CKKS.embedInt_eq_canonicalEmbedReal,
      CKKS.canonicalEmbedReal_apply]
    simp only [CKKS.canonicalEmbedRealEquiv_apply, mapPoly_smul, Complex.ofRealHom_eq_coe,
      CKKS.canonicalEmbed_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  have hsymm :
      (CKKS.canonicalEmbedRealEquiv hm).symm (CKKS.decode hd Δ y) =
        Δ⁻¹ • mapPoly (Int.castRingHom ℝ) y := by
    rw [← hreal, LinearEquiv.symm_apply_apply]
  ext k
  rw [CKKS.coeffs_encode, hsymm, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul, coeffs_mapPoly, Int.coe_castRingHom]
  exact round_intCast (y.coeffs k)

/-- Re-encoding the complex-slot `CKKS.decrypt` output at nonzero scale `Δ` recovers the exact
centered-lift integer phase `centerLiftPoly (ct.phase s)`. -/
theorem encode_decrypt_eq_centerLiftPoly {m q : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    CKKS.encode hm Δ (CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ s ct) =
      centerLiftPoly (ct.phase s) := by
  have hdec : CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ s ct =
      CKKS.decode (pow_ne_zero m two_ne_zero) Δ (centerLiftPoly (ct.phase s)) :=
    funext fun j => CKKS.decrypt_apply _ Δ s ct j
  rw [hdec]
  exact encode_decode_eq_self hm hΔ (centerLiftPoly (ct.phase s))

/-- **General algebraic Li–Micciancio key-recovery theorem (complex-slot `CKKS.decrypt`)**:
observing only the complex-slot approximate decryption `z = CKKS.decrypt hd Δ s ct` (`Δ ≠ 0`) of
any ciphertext with invertible mask `u` deterministically recovers the exact secret key `s` via
`recoverSecret u ct (CKKS.encode hm Δ z)`. -/
theorem recoverSecret_of_decrypt_eq {m q : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (s : Negacyclic (ZMod q) (2 ^ m)) (u : (Negacyclic (ZMod q) (2 ^ m))ˣ)
    (msg err : Negacyclic ℤ (2 ^ m)) :
    let ct := CKKS.encrypt s u.val msg err
    recoverSecret u ct (CKKS.encode hm Δ (CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ s ct)) =
      s := by
  intro ct
  rw [encode_decrypt_eq_centerLiftPoly hm hΔ s ct]
  exact recoverSecret_encrypt_eq s u msg err

/-! ### 2. Unit-Mask CKKS One-Time Passive Indistinguishability from `DecisionModuleLWEWith` -/

/-- Fraction of non-units in a finite ring `R`: `(card R - card Rˣ) / card R`. -/
@[expose] noncomputable def nonUnitFraction (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    ℝ≥0 :=
  ((Fintype.card R - Fintype.card Rˣ : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)

/-- Fraction of units in a finite ring `R`: `card Rˣ / card R`. -/
@[expose] noncomputable def unitFraction (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    ℝ≥0 :=
  (Fintype.card Rˣ : ℝ≥0) / (Fintype.card R : ℝ≥0)

private theorem card_filter_isUnit (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] :
    (Finset.univ.filter fun x : R => IsUnit x).card = Fintype.card Rˣ := by
  have himg : (Finset.univ.filter fun x : R => IsUnit x) =
      Finset.univ.image (Units.val : Rˣ → R) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => Units.ext h), Finset.card_univ]

private theorem closeTo_uniformUnits_uniform (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    CloseTo ((PMF.uniformOfFintype Rˣ).map Units.val) (PMF.uniformOfFintype R)
      (nonUnitFraction R : ℝ≥0∞) := by
  classical
  have hcard_le : Fintype.card Rˣ ≤ Fintype.card R :=
    Fintype.card_le_of_injective Units.val (fun _ _ h => Units.ext h)
  have hcardR_pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨0⟩
  refine CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)
  rw [tsum_fintype]
  have hterm (x : R) :
      PMF.uniformOfFintype R x - ((PMF.uniformOfFintype Rˣ).map Units.val) x =
        if IsUnit x then 0 else (Fintype.card R : ℝ≥0∞)⁻¹ := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [ite_eq_left u.isUnit]
      have hmap : ((PMF.uniformOfFintype Rˣ).map Units.val) u.val =
          (Fintype.card Rˣ : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single u]
        · simp [PMF.uniformOfFintype_apply]
        · intro v _ hv
          simp [show u.val ≠ v.val from fun h => hv (Units.ext h.symm)]
        · intro hu
          exact absurd (Finset.mem_univ u) hu
      rw [PMF.uniformOfFintype_apply, hmap, tsub_eq_zero_iff_le]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hcard_le)
    · rw [ite_eq_right hx]
      have hmap : ((PMF.uniformOfFintype Rˣ).map Units.val) x = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun v _ => by simp [show x ≠ v.val from fun h => hx (h ▸ v.isUnit)]
      rw [PMF.uniformOfFintype_apply, hmap, tsub_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun x : R => ¬ IsUnit x).card =
      Fintype.card R - Fintype.card Rˣ := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
      (fun x : R => IsUnit x)
    rw [card_filter_isUnit R, Finset.card_univ] at hsum
    omega
  rw [hfilt, nonUnitFraction, ENNReal.coe_div (Nat.cast_ne_zero.mpr hcardR_pos.ne'),
    ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]

/-- Uniform distribution over invertible masks `(Negacyclic (ZMod q) d)ˣ` embedded in
`Negacyclic (ZMod q) d`. -/
@[expose] noncomputable def unitMaskLaw (d q : ℕ) [NeZero q] : PMF (Negacyclic (ZMod q) d) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)ˣ).map Units.val

/-- Statistical closeness of `unitMaskLaw d q` to the full uniform polynomial law. -/
theorem closeTo_unitMaskLaw_uniform (d q : ℕ) [NeZero q] :
    CloseTo (unitMaskLaw d q) (PMF.uniformOfFintype (Negacyclic (ZMod q) d))
      (nonUnitFraction (Negacyclic (ZMod q) d) : ℝ≥0∞) :=
  closeTo_uniformUnits_uniform (Negacyclic (ZMod q) d)

private def negacyclicOneRingEquiv (R : Type*) [CommRing R] : Negacyclic R 1 ≃+* R where
  toFun p := p.coeffs 0
  invFun r := Negacyclic.ofCoeffs fun _ => r
  left_inv p := by
    ext i
    rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_mul' p q := by
    simp [Negacyclic.coeffs_mul, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]
  map_add' p q := by simp

private theorem card_negacyclic_one_zmod_prime (q : ℕ) [Fact q.Prime] :
    Fintype.card (Negacyclic (ZMod q) 1) = q ∧
      Fintype.card (Negacyclic (ZMod q) 1)ˣ = q - 1 := by
  have h1 : Fintype.card (Negacyclic (ZMod q) 1) = q := by
    rw [Fintype.card_congr (negacyclicOneRingEquiv (ZMod q)).toEquiv, ZMod.card]
  have h2 : Fintype.card (Negacyclic (ZMod q) 1)ˣ = q - 1 := by
    rw [Fintype.card_congr (Units.mapEquiv (negacyclicOneRingEquiv (ZMod q)).toMulEquiv).toEquiv,
      Fintype.card_units, ZMod.card]
  exact ⟨h1, h2⟩

/-- At `d = 1` and prime `q`, the non-unit fraction of `Negacyclic (ZMod q) 1` equals `q⁻¹`. -/
theorem nonUnitFraction_negacyclic_one_prime (q : ℕ) [Fact q.Prime] :
    nonUnitFraction (Negacyclic (ZMod q) 1) = (q : ℝ≥0)⁻¹ := by
  obtain ⟨hR, hU⟩ := card_negacyclic_one_zmod_prime q
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  simp only [nonUnitFraction, hR, hU, show q - (q - 1) = 1 by omega, Nat.cast_one, one_div]

/-- At `d = 1` and prime `q`, the unit fraction of `Negacyclic (ZMod q) 1` equals `1 - q⁻¹`. -/
theorem unitFraction_negacyclic_one_prime (q : ℕ) [Fact q.Prime] :
    unitFraction (Negacyclic (ZMod q) 1) = 1 - (q : ℝ≥0)⁻¹ := by
  obtain ⟨hR, hU⟩ := card_negacyclic_one_zmod_prime q
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  apply NNReal.eq
  simp only [unitFraction, hR, hU, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast hq : (1 : ℝ≥0) ≤ q)),
    NNReal.coe_one, NNReal.coe_inv]
  rw [Nat.cast_sub hq, Nat.cast_one, sub_div,
    div_self (by exact_mod_cast (Fact.out : q.Prime).ne_zero), one_div]

/-- At `d = 1` and prime `q`, `unitMaskLaw 1 q` is within statistical distance `q⁻¹` of uniform.
This is a degree-`1` statistical fact only; short-secret/short-error 1D Module-LWE is broken in
PPT whenever `B_s * B_e = o(q)` (use `closeTo_unitMaskLaw_uniform_two_pow_prime` for
`d = 2 ^ m`). -/
theorem closeTo_unitMaskLaw_uniform_prime (q : ℕ) [Fact q.Prime] :
    CloseTo (unitMaskLaw 1 q) (PMF.uniformOfFintype (Negacyclic (ZMod q) 1))
      ((((q : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) := by
  have h := closeTo_unitMaskLaw_uniform 1 q
  rwa [nonUnitFraction_negacyclic_one_prime q] at h

private theorem card_negacyclic_two_pow_zmod_prime (m q : ℕ) [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) :
    Fintype.card (Negacyclic (ZMod q) (2 ^ m)) = q ^ (2 ^ m) ∧
      Fintype.card (Negacyclic (ZMod q) (2 ^ m))ˣ = (q - 1) ^ (2 ^ m) := by
  obtain ⟨ζ, hprim, _⟩ := exists_negacyclic_root hdvd
  let e := negacyclicCRTEquiv ζ hprim
  have h1 : Fintype.card (Negacyclic (ZMod q) (2 ^ m)) = q ^ (2 ^ m) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2 : Fintype.card (Negacyclic (ZMod q) (2 ^ m))ˣ = (q - 1) ^ (2 ^ m) := by
    rw [Fintype.card_congr
        ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv,
      Fintype.card_fun, Fintype.card_units, ZMod.card, Fintype.card_fin]
  exact ⟨h1, h2⟩

/-- For prime `q` with `2 * 2 ^ m ∣ q - 1`, `Negacyclic (ZMod q) (2 ^ m)` splits via
`negacyclicCRTEquiv` into `2 ^ m` copies of `ZMod q`, so its unit fraction equals
`(1 - q⁻¹) ^ (2 ^ m)`. -/
theorem unitFraction_negacyclic_two_pow_prime_eq (m q : ℕ) [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) :
    unitFraction (Negacyclic (ZMod q) (2 ^ m)) = (1 - (q : ℝ≥0)⁻¹) ^ (2 ^ m) := by
  obtain ⟨hR, hU⟩ := card_negacyclic_two_pow_zmod_prime m q hdvd
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  apply NNReal.eq
  simp only [unitFraction, hR, hU, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast hq : (1 : ℝ≥0) ≤ q)),
    NNReal.coe_one, NNReal.coe_inv]
  rw [Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_sub hq, Nat.cast_one, sub_div, div_self hq0,
    one_div]

/-- For prime `q` with `2 * 2 ^ m ∣ q - 1`, the non-unit fraction of
`Negacyclic (ZMod q) (2 ^ m)` equals `1 - (1 - q⁻¹) ^ (2 ^ m)`. -/
theorem nonUnitFraction_negacyclic_two_pow_prime_eq (m q : ℕ) [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) :
    nonUnitFraction (Negacyclic (ZMod q) (2 ^ m)) = 1 - (1 - (q : ℝ≥0)⁻¹) ^ (2 ^ m) := by
  obtain ⟨hR, hU⟩ := card_negacyclic_two_pow_zmod_prime m q hdvd
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hle : (q - 1) ^ (2 ^ m) ≤ q ^ (2 ^ m) := Nat.pow_le_pow_left (Nat.sub_le q 1) _
  have hinv : ((q : ℝ≥0)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have hpow_le : (1 - (q : ℝ≥0)⁻¹) ^ (2 ^ m) ≤ 1 := pow_le_one₀ (by positivity) tsub_le_self
  apply NNReal.eq
  simp only [nonUnitFraction, hR, hU, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hpow_le, NNReal.coe_pow, NNReal.coe_sub hinv, NNReal.coe_one, NNReal.coe_inv]
  rw [Nat.cast_sub hle, sub_div, Nat.cast_pow, Nat.cast_pow, div_self (pow_ne_zero _ hq0),
    ← div_pow, Nat.cast_sub hq, Nat.cast_one, sub_div, div_self hq0, one_div]

/-- Splitting-prime union/Bernoulli upper bound on `nonUnitFraction`: for prime `q` with
`2 * 2 ^ m ∣ q - 1`, `nonUnitFraction (Negacyclic (ZMod q) (2 ^ m)) ≤ 2 ^ m / q`. -/
theorem nonUnitFraction_negacyclic_two_pow_prime_le (m q : ℕ) [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) :
    nonUnitFraction (Negacyclic (ZMod q) (2 ^ m)) ≤ ((2 ^ m : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  rw [nonUnitFraction_negacyclic_two_pow_prime_eq m q hdvd]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hinv : ((q : ℝ≥0)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have hpow_le : (1 - (q : ℝ≥0)⁻¹) ^ (2 ^ m) ≤ 1 := pow_le_one₀ (by positivity) tsub_le_self
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sub hpow_le, NNReal.coe_pow, NNReal.coe_sub hinv, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_div, NNReal.coe_natCast]
  have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * (-(q : ℝ)⁻¹) ≤ (1 + (-(q : ℝ)⁻¹)) ^ (2 ^ m) :=
    one_add_mul_le_pow (by linarith [inv_le_one_of_one_le₀ hq]) (2 ^ m)
  rw [← sub_eq_add_neg] at hbern
  rw [div_eq_mul_inv]
  linarith

/-- For prime `q` with `2 * 2 ^ m ∣ q - 1`, `unitMaskLaw (2 ^ m) q` is within statistical
distance `2 ^ m / q` of the uniform polynomial law on `Negacyclic (ZMod q) (2 ^ m)`. -/
theorem closeTo_unitMaskLaw_uniform_two_pow_prime (m q : ℕ) [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) :
    CloseTo (unitMaskLaw (2 ^ m) q) (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)))
      ((((2 ^ m : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0)) :=
  (closeTo_unitMaskLaw_uniform (2 ^ m) q).mono
    (ENNReal.coe_le_coe.mpr (nonUnitFraction_negacyclic_two_pow_prime_le m q hdvd))

/-- Distribution of a unit-mask CKKS ciphertext `⟨a, a * s + e + castPoly m⟩` with
`a ← unitMaskLaw`. -/
@[expose] noncomputable def unitMaskCiphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) :
    PMF (Ciphertext d q) := do
  let s ← secretLaw
  let a ← unitMaskLaw d q
  let e ← errorLaw
  return ⟨a, a * s + e + castPoly m⟩

/-- `unitMaskCiphertextLaw` with integer-cast errors agrees with sampling `s`, unit `a`, and
integer error `e`, then applying `CKKS.encrypt`. -/
theorem unitMaskCiphertextLaw_eq_encrypt {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic ℤ d) :
    unitMaskCiphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← unitMaskLaw d q
      let e ← errorIntLaw
      return CKKS.encrypt s a m e := by
  simp only [unitMaskCiphertextLaw, CKKS.encrypt_eq, pmf_norm, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)))
  congr 1
  ring

/-- **Unconditional one-time pad for a uniform secret**: for a single unit-mask ciphertext under a
uniform secret `s ← Uniform(R_q)`, multiplying `s` by a unit `u` is a bijection on `R_q`, so
`unitMaskCiphertextLaw` is identical for any two plaintexts `m₀, m₁` (even at zero noise).
Computational hardness (`DecisionModuleLWEWith`) is genuinely needed for non-uniform/short secrets
or multiple ciphertexts. -/
theorem unitMaskCiphertextLaw_uniformSecret_eq {d q : ℕ} [NeZero q]
    (errorLaw : PMF (Negacyclic (ZMod q) d)) (m₀ m₁ : Negacyclic ℤ d) :
    unitMaskCiphertextLaw (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) errorLaw m₀ =
      unitMaskCiphertextLaw (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) errorLaw m₁ := by
  have hsingle (m : Negacyclic ℤ d) :
      unitMaskCiphertextLaw (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) errorLaw m =
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)ˣ).bind fun u =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map fun b => ⟨u.val, b⟩ := by
    unfold unitMaskCiphertextLaw unitMaskLaw
    pmf_swap with u
    pmf_hoist errorLaw
    drop_uniform with e
    let bij : Negacyclic (ZMod q) d ≃ Negacyclic (ZMod q) d :=
      { toFun := fun s => u.val * s + e + castPoly m
        invFun := fun b => u⁻¹.val * (b - castPoly m - e)
        left_inv := fun s => by
          dsimp only
          rw [add_sub_cancel_right, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun b => by
          dsimp only
          rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel, sub_add_cancel] }
    rw [PMF.map]
    relabel_uniform bij with s
  rw [hsingle m₀, hsingle m₁]

/-- `unitMaskCiphertextLaw` is within `nonUnitFraction (Negacyclic (ZMod q) d)` of
`CKKS.ciphertextLaw`. -/
theorem closeTo_unitMaskCiphertextLaw_ciphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) :
    CloseTo (unitMaskCiphertextLaw secretLaw errorLaw m)
      (CKKS.ciphertextLaw secretLaw errorLaw m)
      (nonUnitFraction (Negacyclic (ZMod q) d) : ℝ≥0∞) := by
  unfold unitMaskCiphertextLaw
  rw [CKKS.ciphertextLaw_eq]
  refine CloseTo.bind_right secretLaw fun s _ => ?_
  exact (closeTo_unitMaskLaw_uniform d q).bind_left _

/-- Concrete one-time (single-ciphertext) passive distinguishing advantage bound for unit-mask
CKKS from rank-1 `ModuleLWE.advantage`. -/
theorem unitMask_oneTime_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic ℤ d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((unitMaskCiphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((unitMaskCiphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₁) (pairToCtEquiv d q (A, b)))) +
      2 * nonUnitFraction (Negacyclic (ZMod q) d) := by
  have hhop (m : Negacyclic ℤ d) :
      Game.advantage
        ((unitMaskCiphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind fun ct =>
          ProbComp.eval (D ct))
        ((CKKS.ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      nonUnitFraction (Negacyclic (ZMod q) d) :=
    Game.advantage_bind_le_of_closeTo
      (closeTo_unitMaskCiphertextLaw_ciphertextLaw _ _ m) (fun ct => ProbComp.eval (D ct))
  have hlwe := CKKS.oneTime_advantage_le secretLaw errorLaw m₀ m₁ D
  game_trans
    [(CKKS.ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
        ProbComp.eval (D ct),
     (CKKS.ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
        ProbComp.eval (D ct)]
    using [hhop m₀, hlwe, hhop m₁]

/-- Concrete power-of-two splitting-prime one-time (single-ciphertext) passive distinguishing
advantage bound for unit-mask CKKS: for prime `q` with `2 * 2 ^ m ∣ q - 1`,
`Adv ≤ Adv_MLWE(m₀) + Adv_MLWE(m₁) + 2 * (2 ^ m / q)`. -/
theorem unitMask_oneTime_advantage_le_two_pow_prime {m q : ℕ} [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (m₀ m₁ : Negacyclic ℤ (2 ^ m))
    (D : Ciphertext (2 ^ m) q → ProbComp Bool) :
    Game.advantage
        ((unitMaskCiphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((unitMaskCiphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₀) (pairToCtEquiv (2 ^ m) q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₁) (pairToCtEquiv (2 ^ m) q (A, b)))) +
      2 * (((2 ^ m : ℕ) : ℝ≥0) / (q : ℝ≥0)) :=
  (unitMask_oneTime_advantage_le secretLaw errorLaw m₀ m₁ D).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (nonUnitFraction_negacyclic_two_pow_prime_le m q hdvd) (by positivity)))

/-- Encoded unit-mask CKKS ciphertext ensemble encrypting plaintext family `m κ`. -/
@[expose] noncomputable def unitMaskEncodedEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (unitMaskCiphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

/-- Asymptotic one-time (single-ciphertext) passive indistinguishability of unit-mask CKKS for an
arbitrary/short secret distribution `secret` from rank-1 `DecisionModuleLWEWith`, whenever
`nonUnitFraction (Negacyclic (ZMod (q κ)) (d κ))` is negligible. -/
theorem unitMask_oneTime_indistinguishable_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hfrac : Negligible fun κ => nonUnitFraction (Negacyclic (ZMod (q κ)) (d κ)))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (unitMaskEncodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (unitMaskEncodedEnsemble d q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) := by
  have hstat (m : (κ : ℕ) → Negacyclic ℤ (d κ)) :
      ComputationallyIndistinguishable
        (unitMaskEncodedEnsemble d q (fun κ => polyLaw (secret κ))
          (fun κ => polyLaw (error κ)) m)
        (CKKS.encodedEnsemble d q (fun κ => polyLaw (secret κ))
          (fun κ => polyLaw (error κ)) m) := by
    intro A _
    refine negligible_of_le hfrac fun κ => ?_
    dsimp only [distinguishingGame, Game.withSetup, unitMaskEncodedEnsemble]
    rw [CKKS.encodedEnsemble_eq]
    exact Game.advantage_bind_le_of_closeTo
      ((closeTo_unitMaskCiphertextLaw_ciphertextLaw (q := q κ) _ _ (m κ)).map encodeCiphertext)
      (fun word => ProbComp.eval (A κ word))
  exact (hstat m₀).trans
    ((CKKS.oneTime_indistinguishable_of_moduleLWEWith d q secret error m₀ m₁ hq hm₀ hm₁ hlwe).trans
      (hstat m₁).symm)

/-- Power-of-two splitting-prime specialization of
`unitMask_oneTime_indistinguishable_of_moduleLWEWith`: for degree `d κ = 2 ^ (m κ + 1)`
(ensuring `1 ≤ m κ + 1`, nonempty CKKS complex slots, and excluding degenerate 1D `d = 1`, where
short-secret/short-error Module-LWE is broken in PPT whenever `B_s * B_e = o(q)`), splitting prime
moduli `2 * 2 ^ (m κ + 1) ∣ q κ - 1`, and `Negligible (fun κ => 2 ^ (m κ + 1) / q κ)` (for
example in the non-LLL subexponential modulus regime `q κ = 2 ^ ((d κ) ^ ε)`, `0 < ε < 1`, with
growing `poly(κ)` degree `d κ`), one-time passive indistinguishability follows from rank-1
`DecisionModuleLWEWith`. -/
theorem unitMask_oneTime_indistinguishable_of_moduleLWEWith_two_pow_prime (m q : ℕ → ℕ)
    [∀ κ, Fact (q κ).Prime]
    (hdvd : ∀ κ, 2 * 2 ^ (m κ + 1) ∣ q κ - 1)
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ (m κ + 1)) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (2 ^ (m κ + 1)))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hfrac : Negligible fun κ => ((2 ^ (m κ + 1) : ℕ) : ℝ≥0) / (q κ : ℝ≥0))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ (m κ + 1)) q
      secret error) :
    ComputationallyIndistinguishable
      (unitMaskEncodedEnsemble (fun κ => 2 ^ (m κ + 1)) q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (unitMaskEncodedEnsemble (fun κ => 2 ^ (m κ + 1)) q (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) :=
  unitMask_oneTime_indistinguishable_of_moduleLWEWith (fun κ => 2 ^ (m κ + 1)) q secret error m₀ m₁
    hq hm₀ hm₁
    (negligible_of_le hfrac fun κ => nonUnitFraction_negacyclic_two_pow_prime_le _ _ (hdvd κ))
    hlwe

/-! ### 3. Unbounded/Non-PPT 2-Enc/1-Dec Query-Level `IND-CPA^D` Attack Witnesses -/

/-- Unit-mask symmetric CKKS `ApproxHEScheme` with homomorphic addition (`Op = Unit`) and
centered-lift approximate decryption `centerLiftPoly (ct.phase s)`. -/
@[expose] noncomputable def unitMaskCKKSScheme {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic ℤ d) (Ciphertext d q) Unit (Negacyclic (ZMod q) d)
      Unit (Negacyclic ℤ d) where
  keyGen := secretLaw.map fun s => ⟨(), s⟩
  enc _ s m := do
    let a ← unitMaskLaw d q
    let e ← errorIntLaw
    return CKKS.encrypt s a m e
  evalPlain _ ms := ms.foldl (· + ·) 0
  evalCt _ _ cts := cts.foldl (· + ·) 0
  dec s ct := PMF.pure (centerLiftPoly (ct.phase s))

/-- Unmodified symmetric CKKS `ApproxHEScheme` drawing uniform masks `a ← Uniform(R_q)` (matching
`CKKS.ciphertextLaw`), with homomorphic addition and centered-lift approximate decryption. -/
@[expose] noncomputable def standardCKKSScheme {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic ℤ d) (Ciphertext d q) Unit (Negacyclic (ZMod q) d)
      Unit (Negacyclic ℤ d) where
  keyGen := secretLaw.map fun s => ⟨(), s⟩
  enc _ s m := do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorIntLaw
    return CKKS.encrypt s a m e
  evalPlain _ ms := ms.foldl (· + ·) 0
  evalCt _ _ cts := cts.foldl (· + ·) 0
  dec s ct := PMF.pure (centerLiftPoly (ct.phase s))

/-- Unit-mask CKKS `ApproxHEScheme` outputting complex-slot approximate decryptions via
`CKKS.decrypt` (`d = 2 ^ m`). -/
@[expose] noncomputable def unitMaskCKKSDecodedScheme {m q : ℕ} [NeZero q] (Δ : ℝ)
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Negacyclic ℤ (2 ^ m)) (Ciphertext (2 ^ m) q) Unit
      (Negacyclic (ZMod q) (2 ^ m)) Unit (Fin (2 ^ m / 2) → ℂ) where
  keyGen := secretLaw.map fun s => ⟨(), s⟩
  enc _ s msg := do
    let a ← unitMaskLaw (2 ^ m) q
    let e ← errorIntLaw
    return CKKS.encrypt s a msg e
  evalPlain _ ms := ms.foldl (· + ·) 0
  evalCt _ _ cts := cts.foldl (· + ·) 0
  dec s ct := PMF.pure (CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ s ct)

private def matchesTarget {d q : ℕ} (B_e : ℕ) (m₁ : Negacyclic ℤ d)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) : Bool :=
  decide (∀ i : Fin d, |(centerLiftPoly (ct.phase s) - m₁).coeffs i| ≤ (B_e : ℤ))

open Classical in
private noncomputable def tryRecoverSecret {d q : ℕ} (ct₀ : Ciphertext d q)
    (y : Negacyclic ℤ d) : Option (Negacyclic (ZMod q) d) :=
  if h : IsUnit ct₀.mask then some (recoverSecret h.unit ct₀ y) else none

private def liMicciancioProgram {M Ct Op Out : Type} (zeroMsg m₀ m₁ : M)
    (decideOut : Ct → Option Out → Ct → Bool) :
    ProbOracleComp (indCPADSpec M Ct Op Out) Bool := do
  let ct₀ ← ProbOracleComp.query (INDCPADQuery.enc zeroMsg zeroMsg)
  let yOpt ← ProbOracleComp.query (INDCPADQuery.dec 0)
  let ct₁ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
  return decideOut ct₀ yOpt ct₁

/-- Unbounded/non-PPT 2-Enc/1-Dec query-level attack adversary on symmetric-key (`PK = Unit`) CKKS
(centered-lift oracle): falls short of a PPT or `IND-CPA` vs. `IND-CPA^D` separation because it
carries no `IsOraclePPT` witness and issues 2 `Enc` queries (outside single-ciphertext security).
Queries `ct₀ ← Enc(0, 0)`, `y ← Dec(0)`, recovers `s` via classical `IsUnit` inversion whenever
`ct₀.mask` is a unit, queries `ct₁ ← Enc(m₀, m₁)`, and tests whether `ct₁` decrypts within radius
`B_e` of `m₁`. -/
noncomputable def liMicciancioAdversary {d q : ℕ} (B_e : ℕ)
    (m₀ m₁ : Negacyclic ℤ d) :
    INDCPADAdversary (Negacyclic ℤ d) (Ciphertext d q) Unit Unit (Negacyclic ℤ d) :=
  fun _ => liMicciancioProgram 0 m₀ m₁ fun ct₀ yOpt ct₁ =>
    match yOpt with
    | some y =>
        match tryRecoverSecret ct₀ y with
        | some sHat => matchesTarget B_e m₁ sHat ct₁
        | none => false
    | none => false

/-- Unbounded/non-PPT, exact-`ℂ` 2-Enc/1-Dec query-level attack adversary on symmetric-key
(`PK = Unit`) CKKS against the complex-slot `CKKS.decrypt` oracle: falls short of a PPT or
`IND-CPA` vs. `IND-CPA^D` separation because it carries no `IsOraclePPT` witness, issues 2 `Enc`
queries, and invokes `CKKS.encode hm Δ` on exact infinite-precision `ℂ` slot vectors. -/
noncomputable def liMicciancioDecodedAdversary {m q : ℕ} (hm : 1 ≤ m) (Δ : ℝ)
    (B_e : ℕ) (m₀ m₁ : Negacyclic ℤ (2 ^ m)) :
    INDCPADAdversary (Negacyclic ℤ (2 ^ m)) (Ciphertext (2 ^ m) q) Unit Unit
      (Fin (2 ^ m / 2) → ℂ) :=
  fun _ => liMicciancioProgram 0 m₀ m₁ fun ct₀ zOpt ct₁ =>
    match zOpt with
    | some z =>
        match tryRecoverSecret ct₀ (CKKS.encode hm Δ z) with
        | some sHat => matchesTarget B_e m₁ sHat ct₁
        | none => false
    | none => false

private theorem isCostBounded_liMicciancioProgram {M Ct Op Out : Type}
    (zeroMsg m₀ m₁ : M) (decideOut : Ct → Option Out → Ct → Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (liMicciancioProgram (Op := Op) zeroMsg m₀ m₁ decideOut) 1 := by
  have h1 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (ProbOracleComp.query (spec := indCPADSpec M Ct Op Out) (INDCPADQuery.enc zeroMsg zeroMsg))
      0 := ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc zeroMsg zeroMsg)
  have h2 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (ProbOracleComp.query (spec := indCPADSpec M Ct Op Out) (INDCPADQuery.dec 0))
      1 := ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)
  have h3 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (ProbOracleComp.query (spec := indCPADSpec M Ct Op Out) (INDCPADQuery.enc m₀ m₁))
      0 := ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc m₀ m₁)
  simpa [liMicciancioProgram] using h1.bind fun ct₀ => h2.bind fun yOpt => h3.bind fun ct₁ =>
    OracleComp.IsCostBounded.pure (decideOut ct₀ yOpt ct₁) 0

/-- `liMicciancioAdversary` makes at most `1` decryption query (`DecQueryBounded _ 1`). -/
theorem decQueryBounded_liMicciancioAdversary {d q : ℕ} (B_e : ℕ) (m₀ m₁ : Negacyclic ℤ d) :
    DecQueryBounded (liMicciancioAdversary (q := q) B_e m₀ m₁) 1 :=
  fun _ => isCostBounded_liMicciancioProgram 0 m₀ m₁ _

/-- `liMicciancioDecodedAdversary` makes at most `1` decryption query (`DecQueryBounded _ 1`). -/
theorem decQueryBounded_liMicciancioDecodedAdversary {m q : ℕ} (hm : 1 ≤ m) (Δ : ℝ)
    (B_e : ℕ) (m₀ m₁ : Negacyclic ℤ (2 ^ m)) :
    DecQueryBounded (liMicciancioDecodedAdversary (q := q) hm Δ B_e m₀ m₁) 1 :=
  fun _ => isCostBounded_liMicciancioProgram 0 m₀ m₁ _

private theorem matchesTarget_encrypt_true {d q : ℕ} {B_e : ℕ}
    {s a : Negacyclic (ZMod q) d} {m₁ e : Negacyclic ℤ d}
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnowrap : ∀ i : Fin d, |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2) :
    matchesTarget B_e m₁ s (CKKS.encrypt s a m₁ e) = true := by
  rw [matchesTarget, decide_eq_true_iff]
  intro i
  rw [CKKS.phase_encrypt, CKKS.centerLiftPoly_castPoly_eq_of_real hnowrap, add_sub_cancel_left]
  exact he i

private theorem matchesTarget_encrypt_false {d q : ℕ} {B_e : ℕ}
    {s a : Negacyclic (ZMod q) d} {m₀ m₁ e : Negacyclic ℤ d}
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnowrap : ∀ i : Fin d, |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin d, 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    matchesTarget B_e m₁ s (CKKS.encrypt s a m₀ e) = false := by
  rw [matchesTarget, decide_eq_false_iff_not]
  rintro hall
  obtain ⟨i, hi⟩ := hsep
  have h1 := hall i
  rw [CKKS.phase_encrypt, CKKS.centerLiftPoly_castPoly_eq_of_real hnowrap,
    Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply] at h1
  have htri :
      |m₁.coeffs i - m₀.coeffs i| ≤ |m₀.coeffs i + e.coeffs i - m₁.coeffs i| + |e.coeffs i| := by
    have hEq :
        m₁.coeffs i - m₀.coeffs i = -(m₀.coeffs i + e.coeffs i - m₁.coeffs i) + e.coeffs i := by
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith [he i]

private theorem tryRecoverSecret_unit_encrypt {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (u : (Negacyclic (ZMod q) d)ˣ) (e : Negacyclic ℤ d) :
    let ct₀ := CKKS.encrypt s u.val 0 e
    tryRecoverSecret ct₀ (centerLiftPoly (ct₀.phase s)) = some s := by
  intro ct₀
  have hmask : ct₀.mask = u.val := by
    dsimp only [ct₀]
    rw [CKKS.encrypt_eq]
  have hunit : IsUnit ct₀.mask := hmask ▸ u.isUnit
  simp only [tryRecoverSecret, dite_eq_left hunit]
  have hrec := recoverSecret_encrypt_eq s hunit.unit 0 e
  have hval : hunit.unit.val = u.val := hunit.unit_spec.trans hmask
  simpa only [ct₀, hval] using congrArg some hrec

private theorem runWith_liMicciancioProgram_eq {d q : ℕ} {Out : Type}
    (scheme : ApproxHEScheme (Negacyclic ℤ d) (Ciphertext d q) Unit
      (Negacyclic (ZMod q) d) Unit Out)
    (maskLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (decFn : Negacyclic (ZMod q) d → Ciphertext d q → Out)
    (henc : ∀ sk msg, scheme.enc () sk msg =
      maskLaw.bind fun a => errorIntLaw.bind fun e => PMF.pure (CKKS.encrypt sk a msg e))
    (hdec : ∀ sk ct, scheme.dec sk ct = PMF.pure (decFn sk ct))
    (s : Negacyclic (ZMod q) d) (b : Bool) (m₀ m₁ : Negacyclic ℤ d)
    (decideOut : Ciphertext d q → Option Out → Ciphertext d q → Bool) :
    (ProbOracleComp.runWith (indCPADOracle scheme () s b)
      (liMicciancioProgram 0 m₀ m₁ decideOut) ⟨[]⟩).map Prod.fst =
      maskLaw.bind fun a₀ => errorIntLaw.bind fun e₀ =>
      maskLaw.bind fun a₁ => errorIntLaw.bind fun e₁ =>
        PMF.pure (decideOut (CKKS.encrypt s a₀ 0 e₀)
          (some (decFn s (CKKS.encrypt s a₀ 0 e₀)))
          (CKKS.encrypt s a₁ (if b then m₁ else m₀) e₁)) := by
  simp only [liMicciancioProgram, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    indCPADOracle, henc, hdec, runWith_norm, pmf_norm, List.nil_append, List.getElem?_cons_zero,
    ite_self, ite_true]

/-- Unbounded/non-PPT 2-Enc/1-Dec query-level attack step on symmetric-key (`PK = Unit`)
unit-mask CKKS: falls short of and does not establish a PPT or multi-query `IND-CPA` vs.
`IND-CPA^D` separation (single-ciphertext passive security does not cover 2-Enc symmetric queries,
and `liMicciancioAdversary` is not `IsOraclePPT`). Under bounded noise (`|e| ≤ B_e`), no-wrap on
`m₀, m₁`, and `2 * B_e < |m₁ - m₀|` in at least one coordinate, `liMicciancioAdversary` achieves
exact advantage `1`. -/
theorem indCPADAdvantage_unitMaskCKKSScheme_eq_one {d q : ℕ} [NeZero q] (B_e : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m₀ m₁ : Negacyclic ℤ d)
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnwL : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hnwR : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin d, 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    indCPADAdvantage (unitMaskCKKSScheme secretLaw errorIntLaw)
      (liMicciancioAdversary B_e m₀ m₁) = 1 := by
  have hgame (b : Bool) :
      indCPADRealGame (unitMaskCKKSScheme secretLaw errorIntLaw) b
        (liMicciancioAdversary B_e m₀ m₁) = PMF.pure b := by
    unfold indCPADRealGame
    simp only [unitMaskCKKSScheme, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    change (ProbOracleComp.runWith (indCPADOracle (unitMaskCKKSScheme secretLaw errorIntLaw) () s b)
      (liMicciancioProgram 0 m₀ m₁ _) ⟨[]⟩).map Prod.fst = PMF.pure b
    rw [runWith_liMicciancioProgram_eq _ (unitMaskLaw d q) errorIntLaw
      (fun sk ct => centerLiftPoly (ct.phase sk)) (fun _ _ => rfl) (fun _ _ => rfl), unitMaskLaw]
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun u _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => ?_
    rw [tryRecoverSecret_unit_encrypt s u e₀]
    cases b
    · simp [matchesTarget_encrypt_false (herr e₁ he₁) (hnwL e₁ he₁) hsep]
    · simp [matchesTarget_encrypt_true (herr e₁ he₁) (hnwR e₁ he₁)]
  rw [indCPADAdvantage, hgame false, hgame true, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Unbounded/non-PPT, exact-`ℂ` 2-Enc/1-Dec query-level attack step on symmetric-key (`PK = Unit`)
complex-slot `CKKS.decrypt` unit-mask CKKS: falls short of and does not establish a PPT or
multi-query `IND-CPA` vs. `IND-CPA^D` separation (`liMicciancioDecodedAdversary` is not
`IsOraclePPT`, issues 2 `Enc` queries, and applies `CKKS.encode hm Δ` to exact infinite-precision
`ℂ` outputs). Achieves exact advantage `1`. -/
theorem indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one {m q : ℕ} [NeZero q] (hm : 1 ≤ m)
    {Δ : ℝ} (hΔ : Δ ≠ 0) (B_e : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (m₀ m₁ : Negacyclic ℤ (2 ^ m))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (B_e : ℤ))
    (hnwL : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hnwR : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin (2 ^ m), 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    indCPADAdvantage (unitMaskCKKSDecodedScheme Δ secretLaw errorIntLaw)
      (liMicciancioDecodedAdversary hm Δ B_e m₀ m₁) = 1 := by
  have hgame (b : Bool) :
      indCPADRealGame (unitMaskCKKSDecodedScheme Δ secretLaw errorIntLaw) b
        (liMicciancioDecodedAdversary hm Δ B_e m₀ m₁) = PMF.pure b := by
    unfold indCPADRealGame
    simp only [unitMaskCKKSDecodedScheme, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    change (ProbOracleComp.runWith
      (indCPADOracle (unitMaskCKKSDecodedScheme Δ secretLaw errorIntLaw) () s b)
      (liMicciancioProgram 0 m₀ m₁ _) ⟨[]⟩).map Prod.fst = PMF.pure b
    rw [runWith_liMicciancioProgram_eq _ (unitMaskLaw (2 ^ m) q) errorIntLaw
      (fun sk ct => CKKS.decrypt (pow_ne_zero m two_ne_zero) Δ sk ct)
      (fun _ _ => rfl) (fun _ _ => rfl), unitMaskLaw]
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun u _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => ?_
    rw [encode_decrypt_eq_centerLiftPoly hm hΔ, tryRecoverSecret_unit_encrypt s u e₀]
    cases b
    · simp [matchesTarget_encrypt_false (herr e₁ he₁) (hnwL e₁ he₁) hsep]
    · simp [matchesTarget_encrypt_true (herr e₁ he₁) (hnwR e₁ he₁)]
  rw [indCPADAdvantage, hgame false, hgame true, Game.advantage_pure_false_left]
  simp [Game.succProbability]

private theorem uniform_map_decide_isUnit_true (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] :
    ((PMF.uniformOfFintype R).map fun a => decide (IsUnit a)) true = (unitFraction R : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_fintype]
  have hcardR : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨0⟩
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_iff,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_isUnit R, unitFraction]
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hcardR.ne'), ENNReal.coe_natCast, ENNReal.coe_natCast,
    div_eq_mul_inv]

/-- Unbounded/non-PPT 2-Enc/1-Dec query-level attack step on symmetric-key (`PK = Unit`)
unmodified `CKKS.ciphertextLaw` (uniform `a ∈ R_q`): falls short of and does not establish a PPT
or multi-query `IND-CPA` vs. `IND-CPA^D` separation. Achieves exact advantage
`unitFraction (Negacyclic (ZMod q) d) = card R_qˣ / card R_q` for all `d` and `[NeZero q]`. -/
theorem indCPADAdvantage_standardCKKSScheme_eq {d q : ℕ} [NeZero q] (B_e : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m₀ m₁ : Negacyclic ℤ d)
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnwL : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hnwR : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin d, 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    indCPADAdvantage (standardCKKSScheme secretLaw errorIntLaw)
      (liMicciancioAdversary B_e m₀ m₁) = unitFraction (Negacyclic (ZMod q) d) := by
  classical
  let scheme := standardCKKSScheme secretLaw errorIntLaw
  have hfalse :
      indCPADRealGame scheme false (liMicciancioAdversary B_e m₀ m₁) = PMF.pure false := by
    unfold indCPADRealGame
    simp only [scheme, standardCKKSScheme, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    change (ProbOracleComp.runWith (indCPADOracle scheme () s false)
      (liMicciancioProgram 0 m₀ m₁ _) ⟨[]⟩).map Prod.fst = _
    rw [runWith_liMicciancioProgram_eq _ (PMF.uniformOfFintype _) errorIntLaw
      (fun sk ct => centerLiftPoly (ct.phase sk)) (fun _ _ => rfl) (fun _ _ => rfl)]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => ?_
    by_cases ha : IsUnit a₀
    · obtain ⟨u, rfl⟩ := ha
      dsimp only
      rw [tryRecoverSecret_unit_encrypt s u e₀]
      simp [matchesTarget_encrypt_false (herr e₁ he₁) (hnwL e₁ he₁) hsep]
    · simp [tryRecoverSecret, CKKS.encrypt_eq, ha]
  have htrue :
      indCPADRealGame scheme true (liMicciancioAdversary B_e m₀ m₁) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map fun a₀ => decide (IsUnit a₀) := by
    have hinner (s : Negacyclic (ZMod q) d) :
        (ProbOracleComp.runWith (indCPADOracle scheme () s true)
          (liMicciancioAdversary B_e m₀ m₁ ()) ⟨[]⟩).map Prod.fst =
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map fun a₀ => decide (IsUnit a₀) := by
      change (ProbOracleComp.runWith (indCPADOracle scheme () s true)
        (liMicciancioProgram 0 m₀ m₁ _) ⟨[]⟩).map Prod.fst = _
      rw [runWith_liMicciancioProgram_eq _ (PMF.uniformOfFintype _) errorIntLaw
        (fun sk ct => centerLiftPoly (ct.phase sk)) (fun _ _ => rfl) (fun _ _ => rfl), PMF.map]
      refine congrArg (PMF.bind _) (funext fun a₀ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => ?_)
      by_cases ha : IsUnit a₀
      · obtain ⟨u, rfl⟩ := ha
        dsimp only
        rw [tryRecoverSecret_unit_encrypt s u e₀]
        simp [matchesTarget_encrypt_true (herr e₁ he₁) (hnwR e₁ he₁), u.isUnit]
      · simp [tryRecoverSecret, CKKS.encrypt_eq, ha]
    unfold indCPADRealGame
    simp only [scheme, standardCKKSScheme, pmf_norm]
    drop_uniform with s
    exact hinner s
  rw [indCPADAdvantage, hfalse, htrue, Game.advantage_pure_false_left, Game.succProbability,
    uniform_map_decide_isUnit_true, ENNReal.toNNReal_coe]

/-- Unbounded/non-PPT 2-Enc/1-Dec query-level attack step on symmetric-key (`PK = Unit`)
unmodified `CKKS.ciphertextLaw` at power-of-two splitting primes `2 * 2 ^ m ∣ q - 1`: falls short
of a PPT or multi-query `IND-CPA` vs. `IND-CPA^D` separation; achieves exact advantage
`(1 - 1 / q) ^ (2 ^ m)`. -/
theorem indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq {m q : ℕ} [Fact q.Prime]
    (hdvd : 2 * 2 ^ m ∣ q - 1) (B_e : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (m₀ m₁ : Negacyclic ℤ (2 ^ m))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (B_e : ℤ))
    (hnwL : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hnwR : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin (2 ^ m), 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    indCPADAdvantage (standardCKKSScheme secretLaw errorIntLaw)
      (liMicciancioAdversary B_e m₀ m₁) = (1 - (q : ℝ≥0)⁻¹) ^ (2 ^ m) := by
  rw [indCPADAdvantage_standardCKKSScheme_eq B_e secretLaw errorIntLaw m₀ m₁ herr hnwL hnwR
    hsep, unitFraction_negacyclic_two_pow_prime_eq m q hdvd]

/-- Unbounded/non-PPT 2-Enc/1-Dec query-level attack step on symmetric-key (`PK = Unit`)
unmodified `CKKS.ciphertextLaw` at degree `d = 1` and prime `q`: falls short of a PPT or
multi-query `IND-CPA` vs. `IND-CPA^D` separation (and 1D short-secret/short-error Module-LWE is
broken in PPT whenever `B_s * B_e = o(q)`); achieves exact advantage `1 - 1 / q`. -/
theorem indCPADAdvantage_standardCKKSScheme_prime_eq {q : ℕ} [Fact q.Prime] (B_e : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) 1)) (errorIntLaw : PMF (Negacyclic ℤ 1))
    (m₀ m₁ : Negacyclic ℤ 1)
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin 1, |e.coeffs i| ≤ (B_e : ℤ))
    (hnwL : ∀ e ∈ errorIntLaw.support, ∀ i : Fin 1, |((m₀ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hnwR : ∀ e ∈ errorIntLaw.support, ∀ i : Fin 1, |((m₁ + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (hsep : ∃ i : Fin 1, 2 * (B_e : ℤ) < |m₁.coeffs i - m₀.coeffs i|) :
    indCPADAdvantage (standardCKKSScheme secretLaw errorIntLaw)
      (liMicciancioAdversary B_e m₀ m₁) = 1 - (q : ℝ≥0)⁻¹ := by
  rw [indCPADAdvantage_standardCKKSScheme_eq B_e secretLaw errorIntLaw m₀ m₁ herr hnwL hnwR
    hsep, unitFraction_negacyclic_one_prime q]

end Cslib.Crypto.RLWE.CKKSAndTFHE
