/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS

import Mathlib.Tactic.Ring

/-!
# CKKS Modulus Raising, Conjugation, and `CoeffToSlot` / `SlotToCoeff`

Concrete ciphertext-level primitives for three linear stages of full-slot (`h = 2 ^ m / 2`,
`1 ≤ m`) CKKS bootstrapping, motivated by [CheonHanKimKimSong2018] over the CKKS approximate
homomorphic encryption scheme [CheonKimKimSong2017] on `Negacyclic (ZMod q) (2 ^ m)`:

1. **Modulus raising**: lifting a ciphertext from `q₀` to `Q` via `centerLiftPoly`, tracking the
   exact `v + q₀ • I` phase and bounding the overflow quotient `I`.
2. **Slotwise complex conjugation**: homomorphic `τ_{2d - 1}` via `automorphKeySwitch`, plus
   a compact `KeySwitchSpec` validity bundle for rotation and conjugation keys.
3. **`CoeffToSlot` and `SlotToCoeff` transforms**: the `h × h` Vandermonde blocks
   `slotToCoeffMat m false` (`U₀`) and `slotToCoeffMat m true` (`U₁`), their algebraic splitting
   and conjugate-transpose inversion (via `canonicalEmbedReal_coeff_eq`), and homomorphic
   evaluation under approximate diagonal plaintext encodings wired through `diagLinear`.

## Scope

* Deterministic algebraic identities and worst-case `ℓ_∞` / canonical-embedding error bounds for
  modulus raising (`modRaise`), slotwise conjugation (`conjugate`), and homomorphic
  `CoeffToSlot` / `SlotToCoeff` (`coeffToSlotHalf`, `slotToCoeff`).
* The diagonal-transform error hypothesis `happrox` accepts any integer diagonal polynomials
  approximating the scaled target matrix within `ε_diag` (such as `CKKS.encode` via
  `norm_embedInt_encode_sub_le`); no specific diagonal rounding rule is instantiated here.
* Polynomial `EvalMod` approximation, post-transform rescaling, baby-step giant-step hoisting, and
  end-to-end refreshed bootstrapping are out of scope for this module.
* Uses the unsigned base-`2^b` gadget decomposition of `automorphKeySwitch`; no security
  assumptions, sampling laws, or native runtime certificates are included. The references below
  are background only, and no `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.modRaise`: lifts a ciphertext from modulus `q₀` to modulus `Q` via
  `centerLiftPoly`.
* `Cslib.Crypto.RLWE.CKKS.KeySwitchSpec`, `Cslib.Crypto.RLWE.CKKS.KeySwitchSpec.ValidRotKeys`,
  `Cslib.Crypto.RLWE.CKKS.KeySwitchSpec.ValidConjKey`: base-`2^b` gadget parameters and validity
  predicates for rotation (`τ_{5^k}`) and conjugation (`τ_{2d - 1}`) key-switching keys.
* `Cslib.Crypto.RLWE.CKKS.conjugate`: homomorphic slotwise complex conjugation (`τ_{2d - 1}`).
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffMat`, `Cslib.Crypto.RLWE.CKKS.halfCoeffs`: the `h × h`
  Vandermonde blocks `U₀` (`false`) / `U₁` (`true`) of the slot-ordered canonical embedding and
  the corresponding lower/upper real coefficient halves.
* `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalf`, `Cslib.Crypto.RLWE.CKKS.slotToCoeff`: homomorphic
  `CoeffToSlot` (one half) and `SlotToCoeff` transforms built on `diagLinear` and `conjugate`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.modRaise_phase_and_quot_l1_le`,
  `Cslib.Crypto.RLWE.CKKS.modRaise_phase_and_quot_linf_le`: exact raised phase `v + q₀ • I` with
  the `ℓ₁`-secret quotient bound and the `ℓ_∞` bound `|I_i| ≤ (d * B_s + 1) / 2` when
  `2 * B_v < q₀`.
* `Cslib.Crypto.RLWE.CKKS.conjugate_phase_and_error_le`: phase `τ_{2d - 1} msg + e_conj` and
  additive key-switching error bound for `conjugate`.
* `Cslib.Crypto.RLWE.CKKS.canonicalEmbedReal_eq_slotToCoeff`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlot_canonicalEmbedReal`: exact Vandermonde decomposition and
  conjugate-transpose inversion recovering `halfCoeffs hi a` scaled by `2 ^ m`.
* `Cslib.Crypto.RLWE.CKKS.diagLinear_approx_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlot_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeff_phase_and_error_le`: canonical-embedding phase and error
  bounds under approximate diagonal encodings.

## References

Background references only:

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, LNCS, pp. 360–384 — modulus raising,
  conjugation, and the `CoeffToSlot` / `SlotToCoeff` factorization via `U₀`, `U₁`, and their
  conjugate transposes.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437 — underlying CKKS
  approximate encryption, canonical embedding, and rotation primitives.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE

/-! ### 1. Modulus Raising -/

/-- Lift a ciphertext from modulus `q₀` to modulus `Q` by centered-lifting both components to `ℤ`
and reducing modulo `Q`. -/
@[expose] def modRaise {d : ℕ} (q₀ Q : ℕ) (ct : Ciphertext d q₀) : Ciphertext d Q where
  mask := castPoly (centerLiftPoly ct.mask)
  body := castPoly (centerLiftPoly ct.body)

/-- **Modulus raising phase and `ℓ₁`-secret quotient bound**: if
`ct.phase (castPoly s) = castPoly v` modulo `q₀`, then
`(modRaise q₀ Q ct).phase (castPoly s) = castPoly (v + q₀ • I)` modulo any `Q`, for an integer
wrap-around polynomial `I` satisfying `q₀ * |I_i| ≤ (q₀ / 2) * (1 + ∑ l, |s_l|) + |v_i|`. -/
theorem modRaise_phase_and_quot_l1_le {d q₀ Q : ℕ}
    (s v : Negacyclic ℤ d) (ct : Ciphertext d q₀)
    (hph : ct.phase (castPoly s) = castPoly v) :
    ∃ I : Negacyclic ℤ d,
      (modRaise q₀ Q ct).phase (castPoly s) = castPoly (v + (q₀ : ℤ) • I) ∧
      ∀ i : Fin d, (q₀ : ℤ) * |I.coeffs i| ≤
        ((q₀ / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s.coeffs l|) + |v.coeffs i| := by
  let aInt := centerLiftPoly ct.mask
  let bInt := centerLiftPoly ct.body
  have hcast : castPoly (q := q₀) (bInt - aInt * s) = castPoly (q := q₀) v := by
    rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
    exact hph
  obtain ⟨I, hI⟩ := exists_quot_of_castPoly_eq q₀ (bInt - aInt * s) v hcast
  refine ⟨I, ?_, fun i => ?_⟩
  · rw [Ciphertext.phase, modRaise, ← map_mul, ← map_sub, hI]
  · rcases Nat.eq_zero_or_pos q₀ with rfl | hq₀
    · simp
    have _ : NeZero q₀ := ⟨hq₀.ne'⟩
    have hmul : |(aInt * s).coeffs i| ≤ (∑ l : Fin d, |s.coeffs l|) * ((q₀ / 2 : ℕ) : ℤ) := by
      rw [mul_comm, coeffs_mul]
      exact abs_negacyclicMul_le_sum_abs_mul (abs_centerLiftPoly_le ct.mask) i
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hI
    simp only [coeffs_sub, coeffs_add, coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    have hdiff : (q₀ : ℤ) * I.coeffs i = bInt.coeffs i - (aInt * s).coeffs i - v.coeffs i := by
      linarith
    have habs : |(q₀ : ℤ) * I.coeffs i| = (q₀ : ℤ) * |I.coeffs i| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q₀)]
    rw [← habs, hdiff]
    have hb := abs_centerLiftPoly_le ct.body i
    have htri₁ := abs_sub (bInt.coeffs i - (aInt * s).coeffs i) (v.coeffs i)
    have htri₂ := abs_sub (bInt.coeffs i) ((aInt * s).coeffs i)
    nlinarith

/-- **`ℓ_∞` modulus-raising quotient bound**: when `‖s‖_∞ ≤ B_s`, `‖v‖_∞ ≤ B_v`, and
`2 * B_v < q₀`, the wrap-around polynomial `I` satisfies `|I_i| ≤ (d * B_s + 1) / 2` (in particular
`|I_i| ≤ (d + 1) / 2` for ternary secrets `B_s = 1`). -/
theorem modRaise_phase_and_quot_linf_le {d q₀ Q B_s B_v : ℕ} (hBv : 2 * B_v < q₀)
    (s v : Negacyclic ℤ d) (ct : Ciphertext d q₀)
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hph : ct.phase (castPoly s) = castPoly v) :
    ∃ I : Negacyclic ℤ d,
      (modRaise q₀ Q ct).phase (castPoly s) = castPoly (v + (q₀ : ℤ) • I) ∧
      ∀ i : Fin d, |I.coeffs i| ≤ (((d * B_s + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨I, hphase, hbd⟩ := modRaise_phase_and_quot_l1_le s v ct hph
  refine ⟨I, hphase, fun i => ?_⟩
  have hsum : ∑ l : Fin d, |s.coeffs l| ≤ (d : ℤ) * (B_s : ℤ) :=
    (Finset.sum_le_sum fun l _ => hs l).trans_eq (by simp)
  have h1 := hbd i
  have h2 := hv i
  have hmul : ((q₀ / 2 : ℕ) : ℤ) * (∑ l : Fin d, |s.coeffs l|) ≤
      ((q₀ / 2 : ℕ) : ℤ) * ((d : ℤ) * (B_s : ℤ)) :=
    mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg (q₀ / 2))
  have hqhalf : 2 * ((q₀ / 2 : ℕ) : ℤ) ≤ (q₀ : ℤ) := by omega
  have hqBv : 2 * (B_v : ℤ) + 1 ≤ (q₀ : ℤ) := by omega
  have hdb : 0 ≤ (d : ℤ) * (B_s : ℤ) := by positivity
  have htwo : (q₀ : ℤ) * (2 * |I.coeffs i|) < (q₀ : ℤ) * ((d : ℤ) * (B_s : ℤ) + 2) := by
    nlinarith
  have hle : 2 * |I.coeffs i| ≤ (d : ℤ) * (B_s : ℤ) + 1 := by nlinarith
  have hdiv : ((d : ℤ) * (B_s : ℤ) + 1) / 2 = (((d * B_s + 1) / 2 : ℕ) : ℤ) := by omega
  omega

/-! ### 2. Key-Switching Parameter Bundle and Complex Conjugation -/

/-- Base-`2^b` gadget key-switching parameters `(b, ℓ, noiseBound)` shared across rotation and
conjugation error bounds: the gadget fields `b`, `ksLen` and `kskBound` of `LeveledParams` at a
single level. -/
structure KeySwitchSpec where
  /-- Gadget bit-width `b` (decomposition base `2 ^ b`). -/
  b : ℕ
  /-- Number of gadget digits `ℓ`. -/
  ℓ : ℕ
  /-- Coefficient `ℓ_∞` bound on each key-switching error polynomial. -/
  noiseBound : ℕ

/-- Validity of power-of-5 rotation keys `τ_{5^k}` (`0 ≤ k < 2 ^ m / 2`) under secret `s` for
gadget specification `ks` at modulus `q`. -/
@[expose] def KeySwitchSpec.ValidRotKeys {m q : ℕ} (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ) : Prop :=
  q ≤ 2 ^ (ks.ℓ * ks.b) ∧
  ∀ k : Fin (2 ^ m / 2), ∃ e : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
    IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e ∧
    ∀ j i, |(e j).coeffs i| ≤ ks.noiseBound

/-- Validity of a conjugation key-switching key `τ_{2d - 1}` under secret `s` for gadget
specification `ks` at modulus `q`. -/
@[expose] def KeySwitchSpec.ValidConjKey {d q : ℕ} (ks : KeySwitchSpec) (hd : d ≠ 0)
    (s : Negacyclic (ZMod q) d) (ck : KeySwitchKey d q ks.ℓ) : Prop :=
  q ≤ 2 ^ (ks.ℓ * ks.b) ∧
  ∃ e : Fin ks.ℓ → Negacyclic ℤ d,
    IsKSK ks.b s (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) s) ck e ∧
    ∀ j i, |(e j).coeffs i| ≤ ks.noiseBound

/-- Homomorphic slotwise complex conjugation (`τ_{2d - 1}` for `d ≠ 0`): sends each slot `z_j` of a
real-polynomial ciphertext to `star z_j`. -/
@[expose] def conjugate {d q : ℕ} (hd : d ≠ 0) (b ℓ : ℕ) (ck : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  automorphKeySwitch b ℓ (2 * d - 1) (odd_two_mul_sub_one hd) ck ct

/-- Phase and error bound for `conjugate` under a valid conjugation key: the output phase is
`τ_{2d - 1} msg + e_conj`, whose slot `j` is `star` of slot `j` of `msg` by
`embedInt_automorph_neg_one`, with purely additive key-switching error
`d * ℓ * d * (2^b - 1) * noiseBound`. -/
theorem conjugate_phase_and_error_le {d q : ℕ} [NeZero q] (hd : d ≠ 0) (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) d) (ck : KeySwitchKey d q ks.ℓ)
    (hck : ks.ValidConjKey hd s ck) (ct : Ciphertext d q) (msg err : Negacyclic ℤ d) {B : ℝ}
    (hph : ct.phase s = castPoly (msg + err))
    (hB : ∀ j : Fin (d / 2), ‖embedInt hd err j‖ ≤ B) :
    ∃ e_conj : Negacyclic ℤ d,
      (conjugate hd ks.b ks.ℓ ck ct).phase s =
          castPoly (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) msg + e_conj) ∧
        ∀ j : Fin (d / 2),
          ‖embedInt hd e_conj j‖ ≤
            B + (d : ℝ) * (ks.ℓ : ℝ) * (d : ℝ) * ((2 ^ ks.b - 1 : ℕ) : ℝ) *
              (ks.noiseBound : ℝ) := by
  obtain ⟨hq, e_int, hksk, he⟩ := hck
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le ks.b ks.ℓ ks.noiseBound hq
    (2 * d - 1) (odd_two_mul_sub_one hd) s ck e_int hksk he ct
  refine ⟨galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) err -
      polyDecomp ks.b ks.ℓ
        (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) ct.mask) ⬝ᵥ e_int,
    ?_, fun j => ?_⟩
  · rw [conjugate, hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, ← map_sub, add_sub_assoc]
  · have hks := norm_embedInt_ks_le hd _ hks_bd j
    have herr : ‖embedInt hd (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) err) j‖ ≤ B := by
      rw [embedInt_automorph_neg_one, norm_star]
      exact hB j
    simp only [map_sub, Pi.sub_apply]
    linarith [norm_sub_le
      (embedInt hd (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) err) j)
      (embedInt hd
        (polyDecomp ks.b ks.ℓ
          (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) ct.mask) ⬝ᵥ e_int) j)]

/-! ### 3. Concrete Vandermonde `SlotToCoeff` and `CoeffToSlot` Matrices -/

/-- Vandermonde block of size `h × h` (`h = 2 ^ m / 2`) for `SlotToCoeff`: `hi = false` gives
`U₀` (`(root (2 ^ m) j) ^ k`), and `hi = true` gives `U₁` (`(root (2 ^ m) j) ^ (h + k)`). -/
@[expose] noncomputable def slotToCoeffMat (m : ℕ) (hi : Bool) :
    Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
  Matrix.of fun j k => (root (2 ^ m) j) ^ ((if hi then 2 ^ m / 2 else 0) + k.val)

/-- Lower (`hi = false`) or upper (`hi = true`) `2 ^ m / 2` coefficients of a real polynomial in
`Negacyclic ℝ (2 ^ m)`, embedded into `ℂ`. -/
@[expose] noncomputable def halfCoeffs {m : ℕ} (hi : Bool) (a : Negacyclic ℝ (2 ^ m)) :
    Fin (2 ^ m / 2) → ℂ :=
  fun k => (a.coeffs ⟨(if hi then 2 ^ m / 2 else 0) + k.val, by cases hi <;> simp <;> omega⟩ : ℂ)

private theorem sum_norm_smul_row {n : ℕ} (Δ : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (hrow : ∀ i : Fin n, ‖M j i‖ = 1) :
    ∑ i : Fin n, ‖((Δ : ℂ) • M) j i‖ = |Δ| * (n : ℝ) := by
  simp [Matrix.smul_apply, hrow, mul_comm]

/-- **Vandermonde decomposition (`SlotToCoeff`)**: `canonicalEmbedReal` splits into
`U₀ *ᵥ halfCoeffs false a + U₁ *ᵥ halfCoeffs true a`. -/
theorem canonicalEmbedReal_eq_slotToCoeff {m : ℕ} (a : Negacyclic ℝ (2 ^ m)) :
    canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) a =
      (slotToCoeffMat m false).mulVec (halfCoeffs false a) +
        (slotToCoeffMat m true).mulVec (halfCoeffs true a) := by
  funext j
  have h2 : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel'
    (dvd_pow_self 2 (Nat.one_lt_two_pow_iff.mp (by have := j.isLt; omega)))
  simp only [canonicalEmbedReal_apply, canonicalEmbed_apply, coeffs_mapPoly,
    Complex.ofRealHom_eq_coe, Pi.add_apply, Matrix.mulVec, dotProduct, slotToCoeffMat,
    Matrix.of_apply, halfCoeffs, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [← (finCongr h2).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · simp only [finCongr_apply, Fin.isValue, mul_comm]
    rfl
  · simp only [finCongr_apply, Fin.isValue, mul_comm]
    rw [show (Fin.cast h2 (finProdFinEquiv (1, k)) : Fin (2 ^ m)) = ⟨2 ^ m / 2 + k.val, by omega⟩
      from Fin.ext (by simp [add_comm])]

/-- **`CoeffToSlot` inversion**: for `hi : Bool` and `w = canonicalEmbedReal a`,
`(slotToCoeffMat m hi)ᴴ *ᵥ w + star ((slotToCoeffMat m hi)ᴴ *ᵥ w) = (2 ^ m) • halfCoeffs hi a`. -/
theorem coeffToSlot_canonicalEmbedReal {m : ℕ} (hi : Bool) (a : Negacyclic ℝ (2 ^ m)) :
    let w := canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) a
    (slotToCoeffMat m hi).conjTranspose.mulVec w +
        star ((slotToCoeffMat m hi).conjTranspose.mulVec w) =
      ((2 ^ m : ℕ) : ℂ) • halfCoeffs hi a := by
  funext k
  simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, slotToCoeffMat,
    Matrix.of_apply, Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, halfCoeffs] using
    canonicalEmbedReal_coeff_eq
      (Nat.one_le_iff_ne_zero.mpr (Nat.one_lt_two_pow_iff.mp (by have := k.isLt; omega))) a
      ⟨(if hi then 2 ^ m / 2 else 0) + k.val, by cases hi <;> simp <;> omega⟩

/-! ### 4. Homomorphic `CoeffToSlot` and `SlotToCoeff` under Approximate Diagonals -/

/-- Homomorphic `diagLinear` phase and canonical-embedding error bound under valid rotation keys,
when `diagPt k` approximates diagonal `k` of `M_target` within `ε_diag`. -/
theorem diagLinear_approx_phase_and_error_le {m q : ℕ} [NeZero q] (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j - M_target j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (msg + err))
    (hmsg : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hBerr : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err j‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    let h := ((2 ^ m / 2 : ℕ) : ℝ)
    let B_ks := ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (diagLinear ks.b rotPow diagPt ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j - M_target.mulVec (embedInt hd msg) j‖ ≤
          h * ε_diag * B_msg +
            ((∑ i : Fin (2 ^ m / 2), ‖M_target j i‖) + h * ε_diag) * (B_err + B_ks) := by
  obtain ⟨hq, hksk⟩ := hrk
  choose e_rot hksk_rot he_rot using hksk
  let hd := pow_ne_zero m two_ne_zero
  let M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ :=
    Matrix.of fun j i => embedInt hd (diagPt (i - j)) j
  have hM : ∀ j k : Fin (2 ^ m / 2), embedInt hd (diagPt k) j = M j (j + k) := fun j k => by
    have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
    simp [M]
  obtain ⟨hphase, hmsg_eq, herr_bd⟩ := diagLinear_phase_and_error_le ks.b ks.ℓ ks.noiseBound hq s
    rotPow e_rot hksk_rot he_rot diagPt M hM ct msg err hph hBerr
  refine ⟨_, hphase, fun j => ?_⟩
  have _ : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  have hdiff (i : Fin (2 ^ m / 2)) : ‖M j i - M_target j i‖ ≤ ε_diag := by
    simpa only [M, Matrix.of_apply, add_sub_cancel] using happrox j (i - j)
  have hrow : ∑ i : Fin (2 ^ m / 2), ‖M j i‖ ≤
      (∑ i : Fin (2 ^ m / 2), ‖M_target j i‖) + ((2 ^ m / 2 : ℕ) : ℝ) * ε_diag := by
    calc _ ≤ ∑ i : Fin (2 ^ m / 2), (‖M_target j i‖ + ε_diag) := Finset.sum_le_sum fun i _ => by
            linarith [norm_sub_norm_le (M j i) (M_target j i), hdiff i]
      _ = _ := by
            rw [Finset.sum_add_distrib]
            simp
  have hmv : ‖M.mulVec (embedInt hd msg) j - M_target.mulVec (embedInt hd msg) j‖ ≤
      ((2 ^ m / 2 : ℕ) : ℝ) * ε_diag * B_msg := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin (2 ^ m / 2), ‖(M j i - M_target j i) * embedInt hd msg i‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [sub_mul])
      _ ≤ ∑ _i : Fin (2 ^ m / 2), ε_diag * B_msg := Finset.sum_le_sum fun i _ => by
            rw [norm_mul]
            exact mul_le_mul (hdiff i) (hmsg i) (norm_nonneg _) ((norm_nonneg _).trans (hdiff i))
      _ = _ := by simp [mul_assoc]
  have hBerr_nn : 0 ≤ B_err + ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ) := by
    have := (norm_nonneg _).trans (hBerr j)
    positivity
  have herr_j := (herr_bd j).trans (mul_le_mul_of_nonneg_right hrow hBerr_nn)
  set e_out := ∑ k : Fin (2 ^ m / 2),
    diagPt k * (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err -
      polyDecomp ks.b ks.ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k)
  simp only [map_add, Pi.add_apply, hmsg_eq]
  rw [show M.mulVec (embedInt hd msg) j + embedInt hd e_out j -
        M_target.mulVec (embedInt hd msg) j =
      (M.mulVec (embedInt hd msg) j - M_target.mulVec (embedInt hd msg) j) + embedInt hd e_out j by
    ring]
  linarith [norm_add_le (M.mulVec (embedInt hd msg) j - M_target.mulVec (embedInt hd msg) j)
    (embedInt hd e_out j)]

/-- One half of homomorphic `CoeffToSlot`: applies `diagLinear` and adds its slotwise conjugate. -/
@[expose] def coeffToSlotHalf {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) (ck : KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q :=
  let u := diagLinear b rotPow diagPt ct
  u + conjugate (pow_ne_zero m two_ne_zero) b ℓ ck u

/-- **Homomorphic `CoeffToSlot` bound**: under valid rotation and conjugation keys, when `diagPt`
approximates `Δ • (slotToCoeffMat m hi)ᴴ` within `ε_diag`, `coeffToSlotHalf` outputs
`Δ * (2 ^ m) * halfCoeffs hi msg` within the stated additive error. -/
theorem coeffToSlot_phase_and_error_le {m q : ℕ} [NeZero q] (hi : Bool)
    (ks : KeySwitchSpec) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j -
        (Δ : ℂ) * (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (msg + err))
    (hmsg : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hBerr : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err j‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    let h := ((2 ^ m / 2 : ℕ) : ℝ)
    let B_ks := ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (coeffToSlotHalf ks.b rotPow ck diagPt ct).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) j‖ ≤
          2 * (h * ε_diag * B_msg + (|Δ| * h + h * ε_diag) * (B_err + B_ks)) + B_ks := by
  let hd := pow_ne_zero m two_ne_zero
  let M := (slotToCoeffMat m hi).conjTranspose
  obtain ⟨v_u, hph_u, hbd_u⟩ := diagLinear_approx_phase_and_error_le ks s rotPow hrk diagPt
    ((Δ : ℂ) • M) happrox ct msg err hph hmsg hBerr
  obtain ⟨e_c, hph_c, herr_c⟩ := conjugate_phase_and_error_le hd ks s ck hck
    (diagLinear ks.b rotPow diagPt ct) v_u 0 (B := 0) (by simpa only [add_zero] using hph_u)
    (fun j => by simp)
  refine ⟨v_u + (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one hd) v_u + e_c), ?_,
    fun j => ?_⟩
  · rw [coeffToSlotHalf, Ciphertext.phase_add, hph_u, hph_c, ← map_add]
  · have hbu := hbd_u j
    rw [sum_norm_smul_row Δ M j (fun i => by simp [M, slotToCoeffMat, norm_root]),
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hbu
    have hbc := herr_c j
    rw [zero_add] at hbc
    have hinv := congrFun (coeffToSlot_canonicalEmbedReal hi (mapPoly (Int.castRingHom ℝ) msg)) j
    simp only [Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      ← embedInt_eq_canonicalEmbedReal] at hinv
    set z := M.mulVec (embedInt hd msg) j
    have hΔstar : star ((Δ : ℂ) * z) = (Δ : ℂ) * star z := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
    simp only [map_add, Pi.add_apply, embedInt_automorph_neg_one, mul_assoc, ← hinv]
    have hsplit : embedInt hd v_u j + (star (embedInt hd v_u j) + embedInt hd e_c j) -
        (Δ : ℂ) * (z + star z) =
        (embedInt hd v_u j - (Δ : ℂ) * z) + star (embedInt hd v_u j - (Δ : ℂ) * z) +
          embedInt hd e_c j := by
      rw [star_sub, hΔstar]
      ring
    rw [hsplit]
    have hst : ‖star (embedInt hd v_u j - (Δ : ℂ) * z)‖ = ‖embedInt hd v_u j - (Δ : ℂ) * z‖ :=
      norm_star _
    linarith [norm_add_le
      ((embedInt hd v_u j - (Δ : ℂ) * z) + star (embedInt hd v_u j - (Δ : ℂ) * z))
      (embedInt hd e_c j),
      norm_add_le (embedInt hd v_u j - (Δ : ℂ) * z) (star (embedInt hd v_u j - (Δ : ℂ) * z))]

/-- Homomorphic `SlotToCoeff`: sums `diagLinear` for `U₀` on `ctLo` and `U₁` on `ctHi`. -/
@[expose] def slotToCoeff {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  diagLinear b rotPow diagLo ctLo + diagLinear b rotPow diagHi ctHi

/-- **Homomorphic `SlotToCoeff` bound**: under valid rotation keys, when `diagLo` and `diagHi`
approximate `Δ • slotToCoeffMat m false` and `Δ • slotToCoeffMat m true` within `ε_diag`,
`slotToCoeff` approximates `Δ • (U₀ *ᵥ embedInt msgLo + U₁ *ᵥ embedInt msgHi)` within the stated
additive error. -/
theorem slotToCoeff_phase_and_error_le {m q : ℕ} [NeZero q] (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    {ε_diag B_lo B_hi B_errLo B_errHi : ℝ}
    (happroxLo : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo k) j -
        (Δ : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi k) j -
        (Δ : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_diag)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase s = castPoly (msgLo + errLo))
    (hphHi : ctHi.phase s = castPoly (msgHi + errHi))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hBerrLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errLo j‖ ≤ B_errLo)
    (hBerrHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errHi j‖ ≤ B_errHi) :
    let hd := pow_ne_zero m two_ne_zero
    let h := ((2 ^ m / 2 : ℕ) : ℝ)
    let B_ks := ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (slotToCoeff ks.b rotPow diagLo diagHi ctLo ctHi).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd v_out j -
            (Δ : ℂ) * ((slotToCoeffMat m false).mulVec (embedInt hd msgLo) +
              (slotToCoeffMat m true).mulVec (embedInt hd msgHi)) j‖ ≤
          h * ε_diag * (B_lo + B_hi) +
            (|Δ| * h + h * ε_diag) * (B_errLo + B_errHi + 2 * B_ks) := by
  let hd := pow_ne_zero m two_ne_zero
  obtain ⟨vLo, hLo, hbdLo⟩ := diagLinear_approx_phase_and_error_le ks s rotPow hrk diagLo
    ((Δ : ℂ) • slotToCoeffMat m false) happroxLo ctLo msgLo errLo hphLo hmsgLo hBerrLo
  obtain ⟨vHi, hHi, hbdHi⟩ := diagLinear_approx_phase_and_error_le ks s rotPow hrk diagHi
    ((Δ : ℂ) • slotToCoeffMat m true) happroxHi ctHi msgHi errHi hphHi hmsgHi hBerrHi
  refine ⟨vLo + vHi, ?_, fun j => ?_⟩
  · rw [slotToCoeff, Ciphertext.phase_add, hLo, hHi, ← map_add]
  · have h1 := hbdLo j
    have h2 := hbdHi j
    rw [sum_norm_smul_row Δ _ j (fun i => by simp [slotToCoeffMat, norm_root]),
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [map_add, Pi.add_apply]
    set zLo := (slotToCoeffMat m false).mulVec (embedInt hd msgLo) j
    set zHi := (slotToCoeffMat m true).mulVec (embedInt hd msgHi) j
    rw [show embedInt hd vLo j + embedInt hd vHi j - (Δ : ℂ) * (zLo + zHi) =
        (embedInt hd vLo j - (Δ : ℂ) * zLo) + (embedInt hd vHi j - (Δ : ℂ) * zHi) by ring]
    linarith [norm_add_le (embedInt hd vLo j - (Δ : ℂ) * zLo)
      (embedInt hd vHi j - (Δ : ℂ) * zHi)]

/-! ### 5. Boundary and Non-Vacuity Witnesses -/

-- Concrete modulus raising with nontrivial wrap-around `I = -X ≠ 0` at `d = 2, q₀ = 17, Q = 257`:
-- `s = 1 + X`, `ct = (7 + 6X, 5 + 4X)`, `v = 4 + 8X`, `I = -X` with `|I_i| ≤ 1 = (2*1 + 1)/2`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let ct : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![7, 6], Negacyclic.ofCoeffs ![5, 4]⟩
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![4, 8]
    let I : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    ct.phase (castPoly s) = castPoly v ∧
      (modRaise 17 257 ct).phase (castPoly s) = castPoly (v + (17 : ℤ) • I) ∧
      I ≠ 0 ∧ (∀ i : Fin 2, |I.coeffs i| ≤ 1) := by
  decide

-- Concrete `m = 1` (`d = 2, h = 1`) Vandermonde inversion check evaluated directly from
-- `(root 2 0)^2 = -1` and `star (root 2 0) = -root 2 0`, without invoking
-- `coeffToSlot_canonicalEmbedReal`.
private example :
    let ζ := root 2 ⟨0, by decide⟩
    let a : Negacyclic ℝ 2 := Negacyclic.ofCoeffs ![3, -2]
    let w := (3 : ℂ) + (-2 : ℂ) * ζ
    slotToCoeffMat 1 false ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
      slotToCoeffMat 1 true ⟨0, by decide⟩ ⟨0, by decide⟩ = ζ ∧
      canonicalEmbedReal 2 (by decide) a ⟨0, by decide⟩ = w ∧
      star (1 : ℂ) * w + star (star (1 : ℂ) * w) = 6 ∧
      star ζ * w + star (star ζ * w) = -4 := by
  have hsq : root 2 ⟨0, by decide⟩ ^ 2 = -1 := root_pow_d (by decide) _
  have hst : star (root 2 ⟨0, by decide⟩) = -root 2 ⟨0, by decide⟩ := by
    rw [star_root_eq_pow (by decide), show 2 * 2 - 1 = 2 + 1 by decide, pow_add, hsq, pow_one,
      neg_one_mul]
  refine ⟨by simp [slotToCoeffMat], by simp [slotToCoeffMat], ?_, ?_, ?_⟩
  · simp only [canonicalEmbedReal_apply, canonicalEmbed_apply, coeffs_mapPoly,
      Complex.ofRealHom_eq_coe, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
    push_cast
    ring
  · simp only [star_one, one_mul, star_add, star_mul', star_neg, star_ofNat, hst]
    ring
  · simp only [star_add, star_mul', star_neg, star_ofNat, hst]
    linear_combination 4 * hsq

end Cslib.Crypto.RLWE.CKKS
