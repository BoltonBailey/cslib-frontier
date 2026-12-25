/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# CKKS Slot-Ordered Canonical Embedding and Approximate Encoding

Formalizes the slot-ordered complex canonical embedding and approximate encoding/decoding layer of
the Cheon–Kim–Kim–Song (CKKS) homomorphic encryption scheme [CheonKimKimSong2017] over the
power-of-two negacyclic ring `R = ℝ[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`), built on the Galois
automorphism API in `CslibFrontier.Crypto.Computational.RLWE.Automorphism`:

1. **Slot-ordered primitive `2d`-th roots (`root`, `canonicalEmbed`)**: the `d / 2` roots
   `ζ_j = exp(i * π * 5^j / d)` satisfy `ζ_j ^ d = -1`, are pairwise distinct and never mutually
   conjugate (`root_injective`, `root_ne_star`), and induce a ring homomorphism
   `canonicalEmbed d hd : Negacyclic ℂ d →+* (Fin (d / 2) → ℂ)`.
2. **Galois slot actions (`canonicalEmbed_automorph_five`, `canonicalEmbed_automorph_five_pow`,
   `canonicalEmbed_automorph_neg_one`)**: the Galois automorphism `τ_5` cyclically rotates the
   `d / 2` slots by `+1 mod (d / 2)` (`τ_{5^r}` rotates by `+r`), while `τ_{2d - 1}` performs
   slotwise complex conjugation on real polynomials.
3. **Parseval scaling isometry (`sum_oddRoot_eval_norm_sq`, `parseval`,
   `abs_coeffs_le_of_canonicalEmbed`, `canonicalEmbedRealEquiv`)**: for `d = 2^m` (`1 ≤ m`),
   `d * ∑ k, (p.coeffs k)^2 = 2 * ∑ j, ‖σ(p) j‖^2`, yielding both the coefficient bound
   `‖p‖_∞ ≤ ‖σ(p)‖_∞` and the `ℝ`-linear equivalence
   `canonicalEmbedRealEquiv : Negacyclic ℝ (2 ^ m) ≃ₗ[ℝ] (Fin (2 ^ m / 2) → ℂ)`.
4. **Approximate encode/decode (`embedInt`, `encode`, `decode`, `decode_encode_error_le`)**:
   inverting `canonicalEmbedRealEquiv`, scaling by `Δ > 0`, and rounding coefficients to `ℤ`
   achieves `‖decode hd Δ (encode hm Δ z) j - z j‖ ≤ d / (2 * Δ)`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.root`, `Cslib.Crypto.RLWE.CKKS.canonicalEmbed`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbedReal`, `Cslib.Crypto.RLWE.CKKS.canonicalEmbedRealEquiv`.
* `Cslib.Crypto.RLWE.CKKS.embedInt`, `Cslib.Crypto.RLWE.CKKS.encode`,
  `Cslib.Crypto.RLWE.CKKS.decode`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_automorph_five`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_automorph_five_pow`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_automorph_neg_one`.
* `Cslib.Crypto.RLWE.CKKS.oddRoot_orthog`, `Cslib.Crypto.RLWE.CKKS.sum_oddRoot_eval_norm_sq`,
  `Cslib.Crypto.RLWE.CKKS.parseval`, `Cslib.Crypto.RLWE.CKKS.abs_coeffs_le_of_canonicalEmbed`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbedReal_coeff_eq`.
* `Cslib.Crypto.RLWE.CKKS.embedInt_eq_canonicalEmbedReal`,
  `Cslib.Crypto.RLWE.CKKS.embedInt_automorph_neg_one`,
  `Cslib.Crypto.RLWE.CKKS.decode_encode_error_le`,
  `Cslib.Crypto.RLWE.CKKS.norm_embedInt_encode_sub_le`.
* `Cslib.Crypto.RLWE.CKKS.abs_coeffs_int_le_of_approx`,
  `Cslib.Crypto.RLWE.CKKS.norm_mul_approx_add_le`, `Cslib.Crypto.RLWE.CKKS.norm_decode_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.exists_rescale_real_error_le`: coefficient, slotwise product, decoding,
  and rescaling error estimates shared by the single-key, RNS, and multi-key CKKS modules.

## Scope

* `[CheonKimKimSong2017]` is cited as background context; no internal section or lemma locators
  have been independently verified against the published PDF, and no `register_result` claim is
  made.
* `encode` uses deterministic coefficientwise rounding `round (Δ * (σ⁻¹ z)_k)` rather than the
  coordinate-wise random rounding in `σ(R)` described in `[CheonKimKimSong2017]`.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Slot-Ordered Primitive `2d`-th Roots and Canonical Embedding -/

/-- For `1 ≤ m`, `2 * (2 ^ m / 2) = 2 ^ m`. -/
private theorem two_mul_halfDim {m : ℕ} (hm : 1 ≤ m) : 2 * (2 ^ m / 2) = 2 ^ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.mul_div_right _ (by decide)]

/-- The `j`-th CKKS slot-ordered primitive `2d`-th root of unity
`ζ_j = exp(i * π * 5^j / d)`. -/
noncomputable def root (d : ℕ) (j : Fin (d / 2)) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d)

private theorem root_eq_exp_real_mul_I (d : ℕ) (j : Fin (d / 2)) :
    root d j =
      Complex.exp ((((Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  unfold root
  congr 1
  push_cast
  ring

/-- Every CKKS root lies on the complex unit circle: `‖root d j‖ = 1`. -/
@[simp] theorem norm_root (d : ℕ) (j : Fin (d / 2)) : ‖root d j‖ = 1 := by
  rw [root_eq_exp_real_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every CKKS root satisfies `ζ_j ^ d = -1` for `d ≠ 0` (since `5^j` is odd). -/
theorem root_pow_d {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) : (root d j) ^ d = -1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [root, ← Complex.exp_natCast_mul,
    show (d : ℂ) * (Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d) =
      ((5 ^ (j : ℕ) : ℕ) : ℂ) * (Real.pi * Complex.I) by field_simp [hdC],
    Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  exact (Odd.pow odd_five).neg_one_pow

/-- Every CKKS root satisfies `ζ_j ^ (2 * d) = 1` for `d ≠ 0`. -/
theorem root_pow_two_mul_d {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    (root d j) ^ (2 * d) = 1 := by
  rw [mul_comm, pow_mul, root_pow_d hd]
  norm_num

/-- Complex conjugation sends `root d j` to `exp(-i * π * 5^j / d)`. -/
private theorem star_root_eq_exp (d : ℕ) (j : Fin (d / 2)) :
    star (root d j) =
      Complex.exp (-(Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d)) := by
  rw [root_eq_exp_real_mul_I, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  push_cast
  ring

/-- Complex conjugation acts as `(2 * d - 1)`-th powering on `root d j` for `d ≠ 0`. -/
theorem star_root_eq_pow {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    star (root d j) = (root d j) ^ (2 * d - 1) := by
  have hmul : root d j * (root d j) ^ (2 * d - 1) = 1 := by
    rw [← pow_succ', show 2 * d - 1 + 1 = 2 * d by omega, root_pow_two_mul_d hd]
  have hmul' : root d j * star (root d j) = 1 := by
    rw [star_root_eq_exp, root, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul'.trans hmul.symm)

private theorem exp_eq_of_int_modEq {d : ℕ} {a b : ℤ} (hd : d ≠ 0)
    (hmod : (a : ZMod (2 * d)) = (b : ZMod (2 * d))) :
    Complex.exp (Complex.I * Real.pi * (a : ℂ) / d) =
      Complex.exp (Complex.I * Real.pi * (b : ℂ) / d) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  obtain ⟨k, hk⟩ : ((2 * d : ℕ) : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  have hkC : (a : ℂ) - (b : ℂ) = (2 * (d : ℂ)) * (k : ℂ) := by
    have hk' : ((a - b : ℤ) : ℂ) = (((2 * d : ℕ) : ℤ) * k : ℂ) := by exact_mod_cast hk
    push_cast at hk'
    exact hk'
  have hdiff : Complex.I * Real.pi * (a : ℂ) / d =
      Complex.I * Real.pi * (b : ℂ) / d + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsub : Complex.I * Real.pi * (a : ℂ) / d - Complex.I * Real.pi * (b : ℂ) / d =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc _ = Complex.I * Real.pi * ((a : ℂ) - (b : ℂ)) / d := by ring
        _ = Complex.I * Real.pi * (2 * (d : ℂ) * (k : ℂ)) / d := by rw [hkC]
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hdC]
    linear_combination hsub
  rw [hdiff, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Raising `root (2 ^ m) j` to the `5 ^ r`-th power advances the slot index by `r`
modulo `2 ^ m / 2`. -/
theorem root_pow_five_pow {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (j : Fin (2 ^ m / 2)) :
    (root (2 ^ m) j) ^ (5 ^ r) =
      root (2 ^ m) ⟨(j.val + r) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
  unfold root
  rw [← Complex.exp_natCast_mul]
  rw [show ((5 ^ r : ℕ) : ℂ) * (Complex.I * Real.pi * ((5 ^ j.val : ℕ) : ℂ) / (2 ^ m : ℕ)) =
      Complex.I * Real.pi * (((5 ^ (j.val + r) : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ) by
        rw [pow_add]; push_cast; ring,
    show Complex.exp (Complex.I * Real.pi * ((5 ^ ((j.val + r) % (2 ^ m / 2)) : ℕ) : ℂ) /
        (2 ^ m : ℕ)) = Complex.exp (Complex.I * Real.pi *
          (((5 ^ ((j.val + r) % (2 ^ m / 2)) : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ)) by push_cast; rfl]
  apply exp_eq_of_int_modEq (pow_ne_zero m two_ne_zero)
  conv_lhs => rw [← Nat.div_add_mod (j.val + r) (2 ^ m / 2)]
  push_cast [pow_add, pow_mul]
  rw [zmod_five_pow_halfDim_eq_one hm, one_pow, one_mul]

private noncomputable def rootLift {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    AdjoinRoot ((Polynomial.X : Polynomial ℂ) ^ d + 1) →+* ℂ :=
  AdjoinRoot.lift (RingHom.id ℂ) (root d j) (by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      root_pow_d hd, neg_add_cancel])

private theorem rootLift_negacyclicEquiv {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2))
    (p : Negacyclic ℂ d) :
    rootLift hd j (Cslib.Crypto.negacyclicEquiv hd p) =
      ∑ k : Fin d, p.coeffs k * (root d j) ^ (k : ℕ) := by
  rw [Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rootLift, map_mul, map_pow, AdjoinRoot.lift_root]
  congr 1
  exact AdjoinRoot.lift_of _

/-- CKKS slot-ordered canonical embedding: evaluates `p ∈ Negacyclic ℂ d` at the `d / 2`
slot-ordered primitive `2d`-th roots `root d j`, forming a ring homomorphism via
`Cslib.Crypto.negacyclicEquiv` and `(root d j) ^ d = -1`. -/
noncomputable def canonicalEmbed (d : ℕ) (hd : d ≠ 0) :
    Negacyclic ℂ d →+* (Fin (d / 2) → ℂ) where
  toFun p j := ∑ k : Fin d, p.coeffs k * (root d j) ^ (k : ℕ)
  map_one' := by
    funext j
    rw [← rootLift_negacyclicEquiv hd j, map_one, map_one, Pi.one_apply]
  map_mul' p q := by
    funext j
    simp only [Pi.mul_apply, ← rootLift_negacyclicEquiv hd j, map_mul]
  map_zero' := by
    funext j
    simp
  map_add' p q := by
    funext j
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem canonicalEmbed_apply (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d)
    (j : Fin (d / 2)) :
    canonicalEmbed d hd p j = ∑ k : Fin d, p.coeffs k * (root d j) ^ (k : ℕ) := by rfl

theorem canonicalEmbed_smul (d : ℕ) (hd : d ≠ 0) (c : ℂ) (p : Negacyclic ℂ d) :
    canonicalEmbed d hd (c • p) = c • canonicalEmbed d hd p := by
  funext j
  simp only [canonicalEmbed_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

/-- `canonicalEmbed` evaluates the monomial `X^e mod (X^d + 1)` to `(root d j) ^ e`. -/
theorem canonicalEmbed_negacyclicMonomial (d : ℕ) (hd : d ≠ 0) (e : ℕ) (j : Fin (d / 2)) :
    canonicalEmbed d hd (negacyclicMonomial e) j = (root d j) ^ e := by
  have h1 : 1 < d := by have := j.isLt; omega
  have hX : canonicalEmbed d hd negacyclicX j = root d j := by
    rw [canonicalEmbed_apply, Finset.sum_eq_single ⟨1, h1⟩]
    · simp [negacyclicX, coeffs_negacyclicMonomial, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1]
    · intro k _ hk
      have hne : 1 % d ≠ k.val := by
        rw [Nat.mod_eq_of_lt h1]
        exact fun h => hk (Fin.ext h.symm)
      simp [negacyclicX, coeffs_negacyclicMonomial, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [negacyclicMonomial_eq_pow, map_pow, Pi.pow_apply, hX]

/-- General Galois automorphism action on `canonicalEmbed`: `σ(τ_k(p)) j` evaluates `p` at
`(root d j) ^ k`. -/
theorem canonicalEmbed_galoisAutomorph (d : ℕ) (hd : d ≠ 0) (k : ℕ) (hk : Odd k)
    (p : Negacyclic ℂ d) (j : Fin (d / 2)) :
    canonicalEmbed d hd (galoisAutomorph k hk p) j =
      ∑ i : Fin d, p.coeffs i * ((root d j) ^ k) ^ (i : ℕ) := by
  rw [galoisAutomorph_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [canonicalEmbed_smul, Pi.smul_apply, smul_eq_mul, canonicalEmbed_negacyclicMonomial,
    mul_comm i.val k, pow_mul]

/-- Cyclic slot rotation (`τ_5`): under `canonicalEmbed`, the Galois automorphism `τ_5`
cyclically rotates the `d / 2` slots by `1` (`j ↦ (j + 1) % (d / 2)`). -/
theorem canonicalEmbed_automorph_five {m : ℕ} (hm : 1 ≤ m) (p : Negacyclic ℂ (2 ^ m))
    (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
        (galoisAutomorph 5 odd_five p) j =
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p
        ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
  rw [canonicalEmbed_galoisAutomorph, canonicalEmbed_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (root (2 ^ m) j) ^ 5 =
        root (2 ^ m) ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ from by
      simpa only [pow_one] using root_pow_five_pow hm 1 j]

/-- Iterated cyclic slot rotation (`τ_{5^r}`): `τ_{5^r}` rotates the `d / 2` slots by `r`
modulo `d / 2`. -/
theorem canonicalEmbed_automorph_five_pow {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    (p : Negacyclic ℂ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
        (galoisAutomorph (5 ^ r) (Odd.pow odd_five) p) j =
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p
        ⟨(j.val + r) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
  rw [canonicalEmbed_galoisAutomorph, canonicalEmbed_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [root_pow_five_pow hm]

/-- Slotwise complex conjugation (`τ_{2d - 1}`): on real polynomials `p : Negacyclic ℝ d`,
the Galois automorphism `τ_{2d - 1}` conjugates every canonical-embedding slot. -/
theorem canonicalEmbed_automorph_neg_one (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℝ d)
    (j : Fin (d / 2)) :
    canonicalEmbed d hd
        (mapPoly Complex.ofRealHom (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) p)) j =
      star (canonicalEmbed d hd (mapPoly Complex.ofRealHom p) j) := by
  rw [mapPoly_galoisAutomorph, canonicalEmbed_galoisAutomorph, canonicalEmbed_apply,
    Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, map_mul, map_pow, Complex.conj_ofReal,
    ← Complex.star_def, ← star_root_eq_pow hd]

/-- `ℓ₁`-norm bound on `canonicalEmbed`: `‖σ(p) j‖ ≤ ∑ k, ‖p.coeffs k‖`. -/
theorem norm_canonicalEmbed_le_sum (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d) (j : Fin (d / 2)) :
    ‖canonicalEmbed d hd p j‖ ≤ ∑ k : Fin d, ‖p.coeffs k‖ := by
  rw [canonicalEmbed_apply]
  calc _ ≤ ∑ k : Fin d, ‖p.coeffs k * (root d j) ^ (k : ℕ)‖ := norm_sum_le _ _
    _ = ∑ k : Fin d, ‖p.coeffs k‖ := Finset.sum_congr rfl fun k _ => by
          rw [norm_mul, norm_pow, norm_root, one_pow, mul_one]

/-- `ℓ_∞`-to-canonical-embedding bound: if `∀ k, ‖p.coeffs k‖ ≤ B`, then `‖σ(p) j‖ ≤ d * B`. -/
theorem norm_canonicalEmbed_le (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d) {B : ℝ}
    (hp : ∀ k : Fin d, ‖p.coeffs k‖ ≤ B) (j : Fin (d / 2)) :
    ‖canonicalEmbed d hd p j‖ ≤ (d : ℝ) * B := by
  calc _ ≤ ∑ k : Fin d, ‖p.coeffs k‖ := norm_canonicalEmbed_le_sum d hd p j
    _ ≤ ∑ _k : Fin d, B := Finset.sum_le_sum fun k _ => hp k
    _ = (d : ℝ) * B := by simp

/-- The `ℝ`-linear restriction of `canonicalEmbed` to real polynomials `Negacyclic ℝ d`. -/
noncomputable def canonicalEmbedReal (d : ℕ) (hd : d ≠ 0) :
    Negacyclic ℝ d →ₗ[ℝ] (Fin (d / 2) → ℂ) where
  toFun p := canonicalEmbed d hd (mapPoly Complex.ofRealHom p)
  map_add' p q := by rw [map_add, map_add]
  map_smul' r p := by
    rw [mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul]
    funext j
    simp [Complex.real_smul]

@[simp] theorem canonicalEmbedReal_apply (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℝ d)
    (j : Fin (d / 2)) :
    canonicalEmbedReal d hd p j = canonicalEmbed d hd (mapPoly Complex.ofRealHom p) j := by rfl

private theorem allRoots_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      if p.2.val = 0 then root (2 ^ m) p.1 else star (root (2 ^ m) p.1)) := by
  have hdC : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m two_ne_zero)
  let sf : Fin (2 ^ m / 2) × Fin 2 → ℤ := fun p => (5 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val
  have hrep : ∀ p : Fin (2 ^ m / 2) × Fin 2,
      (if p.2.val = 0 then root (2 ^ m) p.1 else star (root (2 ^ m) p.1)) =
        Complex.exp (Complex.I * Real.pi * (sf p : ℂ) / (2 ^ m : ℕ)) := fun ⟨e, s⟩ => by
    fin_cases s
    · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte, root, sf, pow_zero, mul_one,
        Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte, star_root_eq_exp, sf,
        pow_one, mul_neg_one, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1
      ring
  intro p₁ p₂ heq
  dsimp only at heq
  rw [hrep p₁, hrep p₂] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ => z * ((2 ^ m : ℕ) : ℂ) / (Complex.I * Real.pi)) hk
  rw [show Complex.I * Real.pi * (sf p₁ : ℂ) / (2 ^ m : ℕ) * (2 ^ m : ℕ) /
        (Complex.I * Real.pi) = (sf p₁ : ℂ) by field_simp [hdC, Complex.I_ne_zero, hpi],
      show (Complex.I * Real.pi * (sf p₂ : ℂ) / (2 ^ m : ℕ) + (k : ℂ) * (2 * Real.pi * Complex.I)) *
        (2 ^ m : ℕ) / (Complex.I * Real.pi) = (sf p₂ : ℂ) + (2 * ((2 ^ m : ℕ) : ℂ)) * (k : ℂ) by
        field_simp [hdC, Complex.I_ne_zero, hpi]] at hmul
  have hint : sf p₁ - sf p₂ = ((2 * 2 ^ m : ℕ) : ℤ) * k := by
    have hdiff : ((sf p₁ : ℂ) - (sf p₂ : ℂ)) = ((2 * 2 ^ m : ℕ) : ℂ) * (k : ℂ) := by
      push_cast at hmul ⊢
      linear_combination hmul
    exact_mod_cast hdiff
  have hzmod : (sf p₁ : ZMod (2 * 2 ^ m)) = (sf p₂ : ZMod (2 * 2 ^ m)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨k, hint⟩
  exact (zmodTwoMulPowUnitsEquiv hm).injective (Units.ext (by
    rw [coe_zmodTwoMulPowUnitsEquiv, coe_zmodTwoMulPowUnitsEquiv]
    simpa only [sf, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one] using
      hzmod))

/-- The `d / 2` CKKS roots `root (2 ^ m) j` are pairwise distinct for `1 ≤ m`. -/
theorem root_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (root (2 ^ m)) := fun j₁ j₂ h =>
  congrArg Prod.fst (allRoots_injective hm (a₁ := (j₁, 0)) (a₂ := (j₂, 0)) (by simpa using h))

/-- No CKKS root equals the complex conjugate of another CKKS root (reflecting `5^j ≡ 1 (mod 4)`
versus `-5^{j'} ≡ 3 (mod 4)`). -/
theorem root_ne_star {m : ℕ} (hm : 1 ≤ m) (j₁ j₂ : Fin (2 ^ m / 2)) :
    root (2 ^ m) j₁ ≠ star (root (2 ^ m) j₂) := fun h =>
  absurd (show (0 : Fin 2) = 1 from congrArg Prod.snd
    (allRoots_injective hm (a₁ := (j₁, 0)) (a₂ := (j₂, 1)) (by simpa using h))) (by decide)

/-! ### Parseval Scaling Isometry and Real Linear Equivalence -/

/-- The `r`-th odd primitive `2d`-th root `exp(i * π * (2 * r + 1) / d)`. -/
noncomputable def oddRoot (d : ℕ) (r : Fin d) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)

/-- Discrete orthogonality of the `d` odd primitive `2d`-th roots of unity:
`∑ r, (oddRoot d r)^k₁ * star ((oddRoot d r)^k₂) = if k₁ = k₂ then d else 0`. -/
theorem oddRoot_orthog {d : ℕ} (hd : d ≠ 0) (k₁ k₂ : Fin d) :
    (∑ r : Fin d, (oddRoot d r) ^ k₁.val * star ((oddRoot d r) ^ k₂.val)) =
      if k₁ = k₂ then (d : ℂ) else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let diff : ℤ := (k₁.val : ℤ) - (k₂.val : ℤ)
  let α : ℂ := Complex.exp (Complex.I * Real.pi * (diff : ℂ) / d)
  let ζ : ℂ := Complex.exp (2 * Complex.I * Real.pi * (diff : ℂ) / d)
  have hterm : ∀ r : Fin d,
      (oddRoot d r) ^ k₁.val * star ((oddRoot d r) ^ k₂.val) = α * ζ ^ r.val := fun r => by
    have hconj : star (oddRoot d r) =
        Complex.exp (-(Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) := by
      rw [oddRoot, show Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d =
        (((Real.pi * ((2 * r.val + 1 : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [star_pow, hconj, oddRoot, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    simp only [diff, Int.cast_sub, Int.cast_natCast]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with heq
  · subst heq
    simp [α, ζ, diff]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul := congrArg (fun z : ℂ => z * (d : ℂ) / (2 * Real.pi * Complex.I)) hn
      rw [show 2 * Complex.I * Real.pi * (diff : ℂ) / d * d / (2 * Real.pi * Complex.I) =
            (diff : ℂ) by field_simp [hdC, hpi, Complex.I_ne_zero],
          show (n : ℂ) * (2 * Real.pi * Complex.I) * d / (2 * Real.pi * Complex.I) =
            (n : ℂ) * (d : ℂ) by field_simp [hpi, Complex.I_ne_zero]] at hmul
      have hint : diff = n * (d : ℤ) := by exact_mod_cast hmul
      have hne_val : k₁.val ≠ k₂.val := fun h => heq (Fin.ext h)
      have hlt1 := k₁.isLt
      have hlt2 := k₂.isLt
      have hn0 : n = 0 := by nlinarith
      simp only [diff, hn0, zero_mul] at hint
      omega
    have hζ_pow : ζ ^ d = 1 := by
      rw [← Complex.exp_natCast_mul,
        show (d : ℂ) * (2 * Complex.I * Real.pi * (diff : ℂ) / d) =
          (diff : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hdC],
        Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n), geom_sum_eq hζ_ne, hζ_pow, sub_self,
      zero_div, mul_zero]

/-- Negacyclic DFT Parseval identity over all `d` odd primitive `2d`-th roots (valid for every
`d ≠ 0`): `d * ∑ k, (p.coeffs k)^2 = ∑ r, ‖∑ k, (p.coeffs k : ℂ) * oddRoot d r ^ k‖^2`. -/
theorem sum_oddRoot_eval_norm_sq {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℝ d) :
    (d : ℝ) * ∑ k : Fin d, (p.coeffs k) ^ 2 =
      ∑ r : Fin d, ‖∑ k : Fin d, (p.coeffs k : ℂ) * (oddRoot d r) ^ (k : ℕ)‖ ^ 2 := by
  let ev : ℂ → ℂ := fun z => ∑ k : Fin d, (p.coeffs k : ℂ) * z ^ (k : ℕ)
  apply Complex.ofReal_injective
  push_cast
  calc (d : ℂ) * ∑ k : Fin d, (p.coeffs k : ℂ) ^ 2
      = ∑ k₁ : Fin d, ∑ k₂ : Fin d, (p.coeffs k₁ : ℂ) * (p.coeffs k₂ : ℂ) *
          (if k₁ = k₂ then (d : ℂ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_eq_single k₁]
        · simp; ring
        · intro k₂ _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ k₁ : Fin d, ∑ k₂ : Fin d, (p.coeffs k₁ : ℂ) * (p.coeffs k₂ : ℂ) *
          ∑ r : Fin d, (oddRoot d r) ^ k₁.val * star ((oddRoot d r) ^ k₂.val) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
          rw [oddRoot_orthog hd k₁ k₂]
    _ = ∑ r : Fin d, ev (oddRoot d r) * star (ev (oddRoot d r)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [ev, Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_ofReal,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
    _ = ∑ r : Fin d, ((‖ev (oddRoot d r)‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun r _ => by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    _ = _ := by push_cast; rfl

private theorem sum_oddRoot_eq_sum_root_add_star {α : Type*} [AddCommMonoid α]
    {m : ℕ} (hm : 1 ≤ m) (f : ℂ → α) :
    ∑ r : Fin (2 ^ m), f (oddRoot (2 ^ m) r) =
      ∑ j : Fin (2 ^ m / 2), (f (root (2 ^ m) j) + f (star (root (2 ^ m) j))) := by
  have hd := pow_ne_zero m two_ne_zero
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  let toUnit : Fin (2 ^ m) → (ZMod (2 * 2 ^ m))ˣ := fun j =>
    ZMod.unitOfCoprime (2 * j.val + 1) (by
      rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ']]
      exact (Nat.coprime_two_right.mpr ⟨j.val, rfl⟩).pow_right (m + 1))
  have htoUnit_bij : Function.Bijective toUnit :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
      have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) h
      simp only [toUnit, ZMod.coe_unitOfCoprime] at hcoe
      exact fin_eq_of_two_mul_add_one_zmod hcoe, by
      rw [Fintype.card_fin, ZMod.card_units_eq_totient,
        show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ'],
        Nat.totient_prime_pow_succ Nat.prime_two]; simp⟩
  let eOdd : Fin (2 ^ m / 2) × Fin 2 ≃ Fin (2 ^ m) :=
    (zmodTwoMulPowUnitsEquiv hm).trans (Equiv.ofBijective toUnit htoUnit_bij).symm
  have hω_eOdd : ∀ q : Fin (2 ^ m / 2) × Fin 2,
      oddRoot (2 ^ m) (eOdd q) =
        if q.2.val = 0 then root (2 ^ m) q.1 else star (root (2 ^ m) q.1) := by
    intro ⟨j, s⟩
    have hunit : toUnit (eOdd (j, s)) = zmodTwoMulPowUnitsEquiv hm (j, s) :=
      Equiv.apply_symm_apply (Equiv.ofBijective toUnit htoUnit_bij) _
    have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) hunit
    rw [coe_zmodTwoMulPowUnitsEquiv] at hcoe
    have hexp := exp_eq_of_int_modEq hd (by
      simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
        Int.cast_one]
      simpa only [toUnit, ZMod.coe_unitOfCoprime] using hcoe :
        (((2 * (eOdd (j, s)).val + 1 : ℕ) : ℤ) : ZMod (2 * 2 ^ m)) =
          (((5 : ℤ) ^ j.val * (-1 : ℤ) ^ s.val : ℤ) : ZMod (2 * 2 ^ m)))
    fin_cases s
    · simpa only [oddRoot, root, Fin.zero_eta, Fin.val_zero, ↓reduceIte, pow_zero, mul_one,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hexp
    · simp only [Fin.mk_one, pow_one, mul_neg_one] at hexp
      simp only [oddRoot, Fin.mk_one, one_ne_zero, ↓reduceIte, star_root_eq_exp]
      rw [show Complex.exp (Complex.I * Real.pi * ((2 * (eOdd (j, 1)).val + 1 : ℕ) : ℂ) /
          (2 ^ m : ℕ)) = Complex.exp (Complex.I * Real.pi *
            (((2 * (eOdd (j, 1)).val + 1 : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ)) by push_cast; rfl, hexp]
      congr 1
      simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      ring
  rw [← eOdd.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_two, hω_eOdd, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]

/-- CKKS Parseval scaling isometry: for `d = 2 ^ m` (`1 ≤ m`) and any real polynomial
`p : Negacyclic ℝ d`, `d * ∑ k, (p.coeffs k)^2 = 2 * ∑ j, ‖σ(p) j‖^2`. -/
theorem parseval {m : ℕ} (hm : 1 ≤ m) (p : Negacyclic ℝ (2 ^ m)) :
    ((2 ^ m : ℕ) : ℝ) * ∑ k : Fin (2 ^ m), (p.coeffs k) ^ 2 =
      2 * ∑ j : Fin (2 ^ m / 2),
        ‖canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) p j‖ ^ 2 := by
  have hd := pow_ne_zero m two_ne_zero
  let ev : ℂ → ℂ := fun z => ∑ k : Fin (2 ^ m), (p.coeffs k : ℂ) * z ^ (k : ℕ)
  rw [sum_oddRoot_eval_norm_sq hd p, sum_oddRoot_eq_sum_root_add_star hm (fun z => ‖ev z‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : ev (root (2 ^ m) j) = canonicalEmbedReal (2 ^ m) hd p j := by
    simp [ev, canonicalEmbedReal_apply, canonicalEmbed_apply]
  have h1 : ev (star (root (2 ^ m) j)) = star (canonicalEmbedReal (2 ^ m) hd p j) := by
    simp only [ev, canonicalEmbedReal_apply, canonicalEmbed_apply, coeffs_mapPoly,
      Complex.ofRealHom_eq_coe, Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  change ‖ev (root (2 ^ m) j)‖ ^ 2 + ‖ev (star (root (2 ^ m) j))‖ ^ 2 = _
  rw [h0, h1, norm_star]
  ring

/-- Coefficient `ℓ_∞` bound from canonical embedding: for `d = 2 ^ m` (`1 ≤ m`), every
coefficient of a real negacyclic polynomial is bounded by its canonical-embedding `ℓ_∞` norm:
`‖p‖_∞ ≤ ‖σ(p)‖_∞`. -/
theorem abs_coeffs_le_of_canonicalEmbed {m : ℕ} (hm : 1 ≤ m) (p : Negacyclic ℝ (2 ^ m))
    {B : ℝ}
    (hp : ∀ j : Fin (2 ^ m / 2),
      ‖canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) p j‖ ≤ B)
    (i : Fin (2 ^ m)) :
    |p.coeffs i| ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp ⟨0, halfDim_pos hm⟩)
  have hparseval := parseval hm p
  have hd_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero m two_ne_zero))
  have hle_sum : (p.coeffs i) ^ 2 ≤ ∑ k : Fin (2 ^ m), (p.coeffs k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (p.coeffs k)) (Finset.mem_univ i)
  have hsum_bd : ∑ j : Fin (2 ^ m / 2),
      ‖canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) p j‖ ^ 2 ≤
        ((2 ^ m / 2 : ℕ) : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun j _ => by
      have hnn := norm_nonneg (canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) p j)
      exact sq_le_sq' (by linarith [hp j]) (hp j)).trans_eq (by simp)
  have h2d : (2 : ℝ) * ((2 ^ m / 2 : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast two_mul_halfDim hm
  exact (sq_le_sq.mp (by nlinarith : (p.coeffs i) ^ 2 ≤ B ^ 2)).trans_eq (abs_of_nonneg hB)

/-- `canonicalEmbedReal` is injective for `d = 2 ^ m` (`1 ≤ m`), immediate from `parseval`. -/
theorem canonicalEmbedReal_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext i
  exact abs_nonpos_iff.mp (abs_coeffs_le_of_canonicalEmbed hm p (fun j => by
    rw [congrFun hp j, Pi.zero_apply, norm_zero]) i)

/-- `canonicalEmbedReal` is bijective for `d = 2 ^ m` (`1 ≤ m`), by equal `ℝ`-dimensions. -/
theorem canonicalEmbedReal_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero)) := by
  have : FiniteDimensional ℝ (Negacyclic ℝ (2 ^ m)) :=
    (Negacyclic.coeffsLinearEquiv ℝ).symm.finiteDimensional
  have hfin : Module.finrank ℝ (Negacyclic ℝ (2 ^ m)) =
      Module.finrank ℝ (Fin (2 ^ m / 2) → ℂ) := by
    rw [(Negacyclic.coeffsLinearEquiv ℝ).finrank_eq, Module.finrank_pi, Module.finrank_pi_fintype,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Complex.finrank_real_complex, mul_comm, two_mul_halfDim hm]
  exact ⟨canonicalEmbedReal_injective hm,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
      (canonicalEmbedReal_injective hm)⟩

/-- CKKS real canonical embedding equivalence: for `d = 2 ^ m` (`1 ≤ m`), `canonicalEmbed`
restricts to an `ℝ`-linear equivalence `Negacyclic ℝ d ≃ₗ[ℝ] (Fin (d / 2) → ℂ)`. -/
noncomputable def canonicalEmbedRealEquiv {m : ℕ} (hm : 1 ≤ m) :
    Negacyclic ℝ (2 ^ m) ≃ₗ[ℝ] (Fin (2 ^ m / 2) → ℂ) :=
  LinearEquiv.ofBijective (canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero))
    (canonicalEmbedReal_bijective hm)

@[simp] theorem canonicalEmbedRealEquiv_apply {m : ℕ} (hm : 1 ≤ m)
    (p : Negacyclic ℝ (2 ^ m)) :
    canonicalEmbedRealEquiv hm p =
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (mapPoly Complex.ofRealHom p) := by rfl

/-- Explicit inverse of `canonicalEmbedReal`: for `d = 2 ^ m` (`1 ≤ m`) and `k : Fin d`,
`∑ j, star ((root d j) ^ k) * σ(a) j + star (∑ j, star ((root d j) ^ k) * σ(a) j) = d * a_k`. -/
theorem canonicalEmbedReal_coeff_eq {m : ℕ} (hm : 1 ≤ m) (a : Negacyclic ℝ (2 ^ m))
    (k : Fin (2 ^ m)) :
    let w := canonicalEmbedReal (2 ^ m) (pow_ne_zero m two_ne_zero) a
    (∑ j : Fin (2 ^ m / 2), star ((root (2 ^ m) j) ^ k.val) * w j) +
      star (∑ j : Fin (2 ^ m / 2), star ((root (2 ^ m) j) ^ k.val) * w j) =
        ((2 ^ m : ℕ) : ℂ) * (a.coeffs k : ℂ) := by
  have hd := pow_ne_zero m two_ne_zero
  let ev : ℂ → ℂ := fun z => ∑ i : Fin (2 ^ m), (a.coeffs i : ℂ) * z ^ i.val
  have hsum : ∑ r : Fin (2 ^ m), star ((oddRoot (2 ^ m) r) ^ k.val) * ev (oddRoot (2 ^ m) r) =
      ((2 ^ m : ℕ) : ℂ) * (a.coeffs k : ℂ) := by
    simp only [ev, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ i : Fin (2 ^ m), (a.coeffs i : ℂ) *
            ∑ r : Fin (2 ^ m),
              (oddRoot (2 ^ m) r) ^ i.val * star ((oddRoot (2 ^ m) r) ^ k.val) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i : Fin (2 ^ m), (a.coeffs i : ℂ) * (if i = k then ((2 ^ m : ℕ) : ℂ) else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [oddRoot_orthog hd i k]
      _ = _ := by simp [mul_comm]
  rw [← hsum, sum_oddRoot_eq_sum_root_add_star hm (fun z => star (z ^ k.val) * ev z),
    Finset.sum_add_distrib]
  congr 1
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ev, canonicalEmbedReal_apply, canonicalEmbed_apply, coeffs_mapPoly,
    Complex.ofRealHom_eq_coe, star_mul', star_sum, star_pow, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-! ### CKKS Approximate Encoding and Decoding -/

/-- Ring homomorphism embedding integer negacyclic polynomials into `d / 2` complex slots. -/
noncomputable def embedInt {d : ℕ} (hd : d ≠ 0) :
    Negacyclic ℤ d →+* (Fin (d / 2) → ℂ) :=
  (canonicalEmbed d hd).comp (mapPoly (Int.castRingHom ℂ))

@[simp] theorem embedInt_apply {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) (j : Fin (d / 2)) :
    embedInt hd p j = canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j := by rfl

/-- `embedInt` equals `canonicalEmbedReal` on the integer polynomial cast to `ℝ`. -/
theorem embedInt_eq_canonicalEmbedReal {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) :
    embedInt hd p = canonicalEmbedReal d hd (mapPoly (Int.castRingHom ℝ) p) := by
  funext j
  have hcast : mapPoly (Int.castRingHom ℂ) p =
      mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) := by
    ext i
    simp
  simp only [embedInt_apply, canonicalEmbedReal_apply, hcast]

/-- Galois conjugation `τ_{2d - 1}` acts as slotwise complex conjugation on `embedInt`. -/
theorem embedInt_automorph_neg_one {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) (j : Fin (d / 2)) :
    embedInt hd (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) p) j =
      star (embedInt hd p j) := by
  rw [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, mapPoly_galoisAutomorph,
    canonicalEmbed_automorph_neg_one d hd, ← canonicalEmbedReal_apply,
    ← embedInt_eq_canonicalEmbedReal]

/-- Canonical-embedding norm bound for integer polynomials with `ℓ_∞` bound `B`. -/
theorem norm_embedInt_le {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) {B : ℝ}
    (hp : ∀ i : Fin d, |(p.coeffs i : ℝ)| ≤ B) (j : Fin (d / 2)) :
    ‖embedInt hd p j‖ ≤ (d : ℝ) * B := by
  refine norm_canonicalEmbed_le d hd (mapPoly (Int.castRingHom ℂ) p) (fun k => ?_) j
  rw [show (mapPoly (Int.castRingHom ℂ) p).coeffs k = ((p.coeffs k : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs]
  exact hp k

/-- Integer-polynomial corollary of `abs_coeffs_le_of_canonicalEmbed`. -/
theorem abs_coeffs_int_le_of_embedInt {m : ℕ} (hm : 1 ≤ m) (p : Negacyclic ℤ (2 ^ m))
    {B : ℝ}
    (hp : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) p j‖ ≤ B)
    (i : Fin (2 ^ m)) :
    |(p.coeffs i : ℝ)| ≤ B := by
  simpa only [coeffs_mapPoly, eq_intCast] using
    abs_coeffs_le_of_canonicalEmbed hm (mapPoly (Int.castRingHom ℝ) p) (fun j => by
      simpa only [embedInt_eq_canonicalEmbedReal] using hp j) i

/-- CKKS approximate encoding: maps `z : Fin (2 ^ m / 2) → ℂ` via
`(canonicalEmbedRealEquiv hm).symm`, scales by `Δ`, and rounds each coefficient to `ℤ`. -/
noncomputable def encode {m : ℕ} (hm : 1 ≤ m) (Δ : ℝ)
    (z : Fin (2 ^ m / 2) → ℂ) : Negacyclic ℤ (2 ^ m) :=
  Negacyclic.ofCoeffs fun k => round (Δ * ((canonicalEmbedRealEquiv hm).symm z).coeffs k)

@[simp] theorem coeffs_encode {m : ℕ} (hm : 1 ≤ m) (Δ : ℝ) (z : Fin (2 ^ m / 2) → ℂ)
    (k : Fin (2 ^ m)) :
    (encode hm Δ z).coeffs k = round (Δ * ((canonicalEmbedRealEquiv hm).symm z).coeffs k) := by rfl

/-- CKKS approximate decoding: evaluates `p` via `canonicalEmbed` and scales by `Δ⁻¹`. -/
noncomputable def decode {d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (p : Negacyclic ℤ d) : Fin (d / 2) → ℂ :=
  fun j => ((Δ : ℂ)⁻¹) * canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j

@[simp] theorem decode_apply {d : ℕ} (hd : d ≠ 0) (Δ : ℝ) (p : Negacyclic ℤ d)
    (j : Fin (d / 2)) :
    decode hd Δ p j = ((Δ : ℂ)⁻¹) * canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j := by
  rfl

theorem decode_add {d : ℕ} (hd : d ≠ 0) (Δ : ℝ) (p₁ p₂ : Negacyclic ℤ d) (j : Fin (d / 2)) :
    decode hd Δ (p₁ + p₂) j = decode hd Δ p₁ j + decode hd Δ p₂ j := by
  simp only [decode_apply, map_add, Pi.add_apply, mul_add]

theorem decode_mul {d : ℕ} (hd : d ≠ 0) (Δ₁ Δ₂ : ℝ) (p₁ p₂ : Negacyclic ℤ d) (j : Fin (d / 2)) :
    decode hd (Δ₁ * Δ₂) (p₁ * p₂) j = decode hd Δ₁ p₁ j * decode hd Δ₂ p₂ j := by
  simp only [decode_apply, map_mul, Pi.mul_apply, Complex.ofReal_mul, mul_inv]
  ring

theorem decode_automorph_five {m : ℕ} (hm : 1 ≤ m) (Δ : ℝ)
    (p : Negacyclic ℤ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    decode (pow_ne_zero m two_ne_zero) Δ (galoisAutomorph 5 odd_five p) j =
      decode (pow_ne_zero m two_ne_zero) Δ p
        ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
  simp only [decode_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm]

theorem decode_automorph_neg_one {d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (p : Negacyclic ℤ d) (j : Fin (d / 2)) :
    decode hd Δ (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) p) j =
      star (decode hd Δ p j) := by
  rw [decode_apply, decode_apply, ← embedInt_apply, ← embedInt_apply,
    embedInt_automorph_neg_one, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    mul_comm]

/-- CKKS encode-decode approximation bound: for `Δ > 0`, encoding and immediately decoding `z`
incurs slotwise error at most `d / (2 * Δ)`. -/
theorem decode_encode_error_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) Δ (encode hm Δ z) j - z j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / (2 * Δ) := by
  let r : Negacyclic ℝ (2 ^ m) := (canonicalEmbedRealEquiv hm).symm z
  let p : Negacyclic ℤ (2 ^ m) := encode hm Δ z
  let err : Negacyclic ℝ (2 ^ m) := mapPoly (Int.castRingHom ℝ) p - Δ • r
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hr : canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
      (mapPoly Complex.ofRealHom r) j = z j :=
    congrFun ((canonicalEmbedRealEquiv hm).apply_symm_apply z) j
  have hsub : decode (pow_ne_zero m two_ne_zero) Δ p j - z j = ((Δ : ℂ)⁻¹) *
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (mapPoly Complex.ofRealHom err) j := by
    rw [decode_apply, ← embedInt_apply, embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply]
    simp only [err, map_sub, mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr]
    field_simp [hΔC]
  have herr_coeff : ∀ k : Fin (2 ^ m), ‖(mapPoly Complex.ofRealHom err).coeffs k‖ ≤ 1 / 2 :=
    fun k => by
      rw [show (mapPoly Complex.ofRealHom err).coeffs k =
          ((((round (Δ * r.coeffs k) : ℤ) : ℝ) - Δ * r.coeffs k : ℝ) : ℂ) by
            simp [err, p, encode, r],
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact abs_sub_round (Δ * r.coeffs k)
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (mul_le_mul_of_nonneg_left (norm_canonicalEmbed_le _ _ _ herr_coeff j)
    (inv_nonneg.mpr hΔ.le)).trans_eq (by ring)

/-- Unscaled encode-embedding approximation bound: `‖σ(encode hm Δ z) j - Δ * z j‖ ≤ d / 2`. -/
theorem norm_embedInt_encode_sub_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z) j - (Δ : ℂ) * z j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [show embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z) j - (Δ : ℂ) * z j =
      (Δ : ℂ) * (decode (pow_ne_zero m two_ne_zero) Δ (encode hm Δ z) j - z j) by
        simp only [decode_apply, embedInt_apply]; field_simp [hΔC],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (mul_le_mul_of_nonneg_left (decode_encode_error_le hm hΔ z j) hΔ.le).trans_eq
    (by field_simp [hΔ.ne'])

/-! ### Shared Error Estimates -/

/-- Coefficient bound from a slotwise approximation: for `d = 2 ^ m` (`1 ≤ m`) and `0 ≤ Δ`,
if `‖z j‖ ≤ M` and `‖σ(v) j - Δ * z j‖ ≤ E` in every slot `j`, then every coefficient of `v`
satisfies `|(v.coeffs k : ℝ)| ≤ Δ * M + E`. -/
theorem abs_coeffs_int_le_of_approx {m : ℕ} (hm : 1 ≤ m) {Δ M E : ℝ} (hΔ : 0 ≤ Δ)
    (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hM : ∀ j, ‖z j‖ ≤ M)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤ E)
    (k : Fin (2 ^ m)) : |(v.coeffs k : ℝ)| ≤ Δ * M + E := by
  refine abs_coeffs_int_le_of_embedInt hm v (fun j => ?_) k
  have hpl : ‖(Δ : ℂ) * z j‖ ≤ Δ * M := by
    simpa [abs_of_nonneg hΔ] using mul_le_mul_of_nonneg_left (hM j) hΔ
  calc ‖embedInt (pow_ne_zero m two_ne_zero) v j‖
      = ‖(embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j) + (Δ : ℂ) * z j‖ := by
        rw [sub_add_cancel]
    _ ≤ E + Δ * M := (norm_add_le _ _).trans (add_le_add (hE j) hpl)
    _ = Δ * M + E := add_comm _ _

/-- Product estimate in one slot: if `x, y` are within `E₁, E₂` of `a, b` with `‖a‖ ≤ M₁`,
`‖b‖ ≤ M₂` and `‖k‖ ≤ K`, then `‖x * y + k - a * b‖` is at most `M₁ E₂ + M₂ E₁ + E₁ E₂ + K`. -/
theorem norm_mul_approx_add_le {a b x y k : ℂ} {M₁ M₂ E₁ E₂ K : ℝ}
    (hM₁ : ‖a‖ ≤ M₁) (hM₂ : ‖b‖ ≤ M₂) (hE₁ : ‖x - a‖ ≤ E₁) (hE₂ : ‖y - b‖ ≤ E₂)
    (hK : ‖k‖ ≤ K) : ‖x * y + k - a * b‖ ≤ M₁ * E₂ + M₂ * E₁ + E₁ * E₂ + K := by
  rw [show x * y + k - a * b = a * (y - b) + b * (x - a) + (x - a) * (y - b) + k by ring]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le hM₁ hE₂) (norm_mul_le_of_le hM₂ hE₁))
    (norm_mul_le_of_le hE₁ hE₂)) hK

/-- Decoding estimate in one slot: for `Δ > 0`, if `‖σ(v) j - Δ * target j‖ ≤ B`, then
`‖decode hd Δ v j - target j‖` is at most `B / Δ`. -/
theorem norm_decode_sub_le {d : ℕ} (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (v : Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {B : ℝ} (j : Fin (d / 2))
    (herr : ‖embedInt hd v j - (Δ : ℂ) * target j‖ ≤ B) :
    ‖decode hd Δ v j - target j‖ ≤ B / Δ := by
  rw [show decode hd Δ v j - target j = ((Δ : ℂ)⁻¹) * (embedInt hd v j - (Δ : ℂ) * target j) by
      rw [decode_apply, ← embedInt_apply, mul_sub,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hΔ.ne')],
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right herr hΔ.le

/-- Real form of a rescaling error: if every coefficient of `e'` is within `B` of `q' / q` times
the corresponding coefficient of `v`, then `e' = (q' / q) • v + e_rs` over `ℝ` with
`‖e_rs‖_∞ ≤ B` and canonical-embedding error at most `d * B`. -/
theorem exists_rescale_real_error_le {d : ℕ} (hd : d ≠ 0) (q q' : ℕ) (e' v : Negacyclic ℤ d)
    {B : ℚ} (hnear : ∀ i, |(e'.coeffs i : ℚ) - (q' : ℚ) / q * v.coeffs i| ≤ B) :
    ∃ e_rs : Negacyclic ℝ d,
      mapPoly (Int.castRingHom ℝ) e' = ((q' : ℝ) / q) • mapPoly (Int.castRingHom ℝ) v + e_rs ∧
      (∀ i, |e_rs.coeffs i| ≤ (B : ℝ)) ∧
      ∀ j, ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤ d * (B : ℝ) := by
  let e_rs : Negacyclic ℝ d :=
    mapPoly (Int.castRingHom ℝ) e' - ((q' : ℝ) / q) • mapPoly (Int.castRingHom ℝ) v
  have he (i : Fin d) : |e_rs.coeffs i| ≤ (B : ℝ) := by
    rw [show e_rs.coeffs i = (((e'.coeffs i : ℚ) - (q' : ℚ) / q * v.coeffs i : ℚ) : ℝ) by
      simp [e_rs], ← Rat.cast_abs]
    exact_mod_cast hnear i
  exact ⟨e_rs, by simp [e_rs], he,
    fun j => norm_canonicalEmbed_le d hd _ (fun k => by simpa using he k) j⟩

end Cslib.Crypto.RLWE.CKKS
