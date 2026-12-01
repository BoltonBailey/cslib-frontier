/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Degree Bound from Approximate Degree via Spectral Sensitivity

Proves that the exact polynomial degree of any total Boolean function on the hypercube is bounded
quadratically by its `ε`-approximate degree for every error parameter `0 ≤ ε < 1/2`, following
[AaronsonBenDavidKothariRaoTal2021] (`arXiv:2010.12629v1`, Theorems 4 and 18 and §4.3).

The proof proceeds in three steps:
1. Establish M. Riesz's trigonometric interpolation identity for trigonometric polynomials of
   degree at most `D` (M. Riesz, "Formule d'interpolation pour la dérivée d'un polynôme
   trigonométrique", *C. R. Acad. Sci. Paris* 158 (1914), pp. 1152–1154), giving an explicit
   `ℓ¹`-norm-`D` quadrature representation of the derivative.
2. Apply Riesz's identity to the one-parameter family of single-coordinate hypercube rotations to
   bound the bilinear commutator form of the hypercube adjacency operator with any degree-`D`
   polynomial `p` by `2 D ‖p‖_∞`, giving `λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)`.
3. Combine with Huang's spectral sensitivity theorem `deg(f) ≤ λ(f)²` to conclude
   `deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²`, and in particular
   `deg(f) ≤ 4 · adeg_{1/6}(f)²`.

## Scaling convention vs. [AaronsonBenDavidKothariRaoTal2021]

`Cslib.QueryComplexity.approxDegree` approximates `{0, 1}`-valued Boolean functions with
symmetric error `ε` (`|p₀(x) - bitVal f x| ≤ ε`), whereas [AaronsonBenDavidKothariRaoTal2021]
(§4.3, Theorem 18) uses signed approximants bounded in `[-1, 1]` with one-sided error at each
output. Setting `q(x) = (2 p₀(x) - 1) / (1 + 2ε)` produces a signed approximant bounded in
`[-1, 1]` with parameter `η = 2ε / (1 + 2ε)`, whose signed deviation from `2f - 1` is at most
`2η` (i.e., `q(x) ∈ [1 - 2η, 1]` when `f(x) = true` and `q(x) ∈ [-1, -1 + 2η]` when
`f(x) = false`). The resulting factor `(1 - 2η)⁻¹ = (1 + 2ε) / (1 - 2ε)` accounts for the
displayed constant (and for `ε = 1/6`, `η = 1/4`, so the squared factor is `4`).

## Main results

* `Cslib.QueryComplexity.spectralSensitivity_le_approxDegree`:
  `λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)` for `0 ≤ ε < 1/2`
  ([AaronsonBenDavidKothariRaoTal2021], Theorem 18 / §4.3).
* `Cslib.QueryComplexity.degree_le_approxDegree_sq`:
  `deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²` for `0 ≤ ε < 1/2`
  ([AaronsonBenDavidKothariRaoTal2021], Theorem 4).
* `Cslib.QueryComplexity.degree_le_four_mul_approxDegree_sq`:
  `deg(f) ≤ 4 · adeg_{1/6}(f)²`.
-/

public section

namespace Cslib.QueryComplexity

open scoped NNReal Matrix.Norms.L2Operator
open Cslib Cslib.BitString Finset Matrix

/-! ### M. Riesz's trigonometric interpolation identity -/

section RieszIdentity

/-- Sample angles `t_m = (2m + 1) π / (2D)` for `m ∈ {0, …, 2D - 1}`. -/
private noncomputable def rieszAngle (D : ℕ) (m : Fin (2 * D)) : ℝ :=
  ((2 * m.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (D : ℝ))

/-- M. Riesz interpolation weights `w_m = (-1)^m / (4 D sin²(t_m / 2))`. -/
private noncomputable def rieszWeight (D : ℕ) (m : Fin (2 * D)) : ℝ :=
  (-1 : ℝ) ^ m.val / (4 * (D : ℝ) * Real.sin (rieszAngle D m / 2) ^ 2)

private theorem sin_rieszAngle_half_pos {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    0 < Real.sin (rieszAngle D m / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold rieszAngle
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  · unfold rieszAngle
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hm : ((2 * m.val + 1 : ℕ) : ℝ) < 4 * (D : ℝ) := by
      have : m.val < 2 * D := m.isLt
      exact_mod_cast (show 2 * m.val + 1 < 4 * D by omega)
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

private theorem exp_rieszAngle_ne_one {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    Complex.exp (Complex.I * (rieszAngle D m : ℂ)) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [show Complex.I * (rieszAngle D m : ℂ) = (rieszAngle D m : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hsin := sin_rieszAngle_half_pos hD m
  have hcos : Real.cos (rieszAngle D m) = 1 - 2 * Real.sin (rieszAngle D m / 2) ^ 2 := by
    have := Real.cos_two_mul' (rieszAngle D m / 2)
    rw [show 2 * (rieszAngle D m / 2) = rieszAngle D m by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (rieszAngle D m / 2)]
  nlinarith

private theorem exp_D_mul_rieszAngle {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    Complex.exp (Complex.I * (D : ℂ) * (rieszAngle D m : ℂ)) =
      Complex.I * ((-1 : ℂ) ^ m.val) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (D : ℝ) * rieszAngle D m = (m.val : ℝ) * Real.pi + Real.pi / 2 := by
    unfold rieszAngle
    push_cast
    field_simp [hDne]
  have hargC : Complex.I * (D : ℂ) * (rieszAngle D m : ℂ) =
      (m.val : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((Real.pi : ℂ) / 2) * Complex.I := by
    have : ((D : ℝ) * rieszAngle D m : ℂ) =
        (((m.val : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by exact_mod_cast harg
    push_cast at this
    linear_combination Complex.I * this
  rw [hargC, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, mul_comm]

private theorem normSq_exp_sub_one (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem fejer_double_sum_riesz {D : ℕ} (hD : 1 ≤ D) (m : Fin (2 * D)) :
    ((2 * Real.sin (rieszAngle D m / 2) ^ 2)⁻¹ : ℂ) =
      ∑ a : Fin D, ∑ b : Fin D,
        Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (rieszAngle D m : ℂ)) := by
  set θ := rieszAngle D m
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz1 : z ≠ 1 := by
    simpa only [z, mul_comm Complex.I] using exp_rieszAngle_ne_one hD m
  have hconj : starRingEnd ℂ z = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [show z = Complex.exp ((θ : ℂ) * Complex.I) from rfl, ← Complex.exp_conj]
    simp [mul_comm]
  have hprod : (∑ a : Fin D, z ^ a.val) * (∑ b : Fin D, (starRingEnd ℂ z) ^ b.val) =
      ∑ a : Fin D, ∑ b : Fin D,
        Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hconj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hprod, Fin.sum_univ_eq_sum_range (fun k => z ^ k),
    Fin.sum_univ_eq_sum_range (fun k => (starRingEnd ℂ z) ^ k)]
  have hbar : ∑ k ∈ Finset.range D, (starRingEnd ℂ z) ^ k =
      starRingEnd ℂ (∑ k ∈ Finset.range D, z ^ k) := by
    simp [map_sum]
  rw [hbar, Complex.mul_conj, geom_sum_eq hz1, map_div₀]
  have hpow : z ^ D = Complex.I * ((-1 : ℂ) ^ m.val) := by
    rw [show z ^ D = Complex.exp ((D : ℂ) * ((θ : ℂ) * Complex.I)) by
      rw [← Complex.exp_natCast_mul]]
    have hmul : (D : ℂ) * ((θ : ℂ) * Complex.I) = Complex.I * (D : ℂ) * (θ : ℂ) := by ring
    rw [hmul]
    exact exp_D_mul_rieszAngle hD m
  have hnum : Complex.normSq (z ^ D - 1) = 2 := by
    rw [hpow, Complex.normSq_apply]
    rcases Nat.even_or_odd m.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (-1 : ℂ) ^ m.val = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      rw [this]; norm_num
    · have : (-1 : ℂ) ^ m.val = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      rw [this]; norm_num
  rw [hnum, normSq_exp_sub_one θ]
  have hsin : Real.sin (θ / 2) ≠ 0 := (sin_rieszAngle_half_pos hD m).ne'
  push_cast
  field_simp [hsin]
  ring

private theorem sum_exp_int_mul_rieszAngle {D : ℕ} (hD : 1 ≤ D) (r : ℤ) :
    ∑ m : Fin (2 * D), Complex.exp (Complex.I * (r : ℂ) * (rieszAngle D m : ℂ)) =
      if (2 * (D : ℤ)) ∣ r then (2 * (D : ℂ)) * (-1 : ℂ) ^ (r / (2 * (D : ℤ))).natAbs else 0 := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDneC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (m : Fin (2 * D)) :
      Complex.exp (Complex.I * (r : ℂ) * (rieszAngle D m : ℂ)) =
        Complex.exp (Complex.I * (r : ℂ) * ((Real.pi / (2 * (D : ℝ)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (r : ℂ) * ((Real.pi / (D : ℝ) : ℝ) : ℂ))) ^ m.val := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    unfold rieszAngle
    push_cast
    field_simp [hDneC]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  set ω : ℂ := Complex.exp (Complex.I * (r : ℂ) * ((Real.pi / (D : ℝ) : ℝ) : ℂ))
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hω : ω = 1 := by
      have harg : Complex.I * ((2 * (D : ℤ) * q : ℤ) : ℂ) * ((Real.pi / (D : ℝ) : ℝ) : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hDneC]
      dsimp only [ω]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hpref : Complex.exp (Complex.I * ((2 * (D : ℤ) * q : ℤ) : ℂ) *
        ((Real.pi / (2 * (D : ℝ)) : ℝ) : ℂ)) = (-1 : ℂ) ^ q.natAbs := by
      have harg : Complex.I * ((2 * (D : ℤ) * q : ℤ) : ℂ) *
          ((Real.pi / (2 * (D : ℝ)) : ℝ) : ℂ) = (q : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hDneC]
      rw [harg, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      rcases q with k | k
      · simp
      · simp only [zpow_negSucc, Int.natAbs_negSucc, ← inv_pow, inv_neg, inv_one]
    have hqdiv : 2 * (D : ℤ) * q / (2 * (D : ℤ)) = q :=
      Int.mul_ediv_cancel_left q (by omega)
    rw [hω, hpref, hqdiv]
    simp [mul_comm]
  · have hω1 : ω ≠ 1 := by
      intro h1
      rw [show ω = Complex.exp ((((r : ℝ) * Real.pi / (D : ℝ) : ℝ) : ℂ) * Complex.I) by
        dsimp only [ω]; congr 1; push_cast; ring] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : (r : ℝ) * Real.pi / (D : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re,
          Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
        linarith
      have hr : (r : ℝ) = 2 * (D : ℝ) * (k : ℝ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hDne] at hre
        nlinarith
      have hrz : r = 2 * (D : ℤ) * k := by exact_mod_cast hr
      exact hdiv ⟨k, hrz⟩
    have hωpow : ω ^ (2 * D) = 1 := by
      rw [show ω ^ (2 * D) = Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) by
        dsimp only [ω]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; field_simp [hDneC]]
      exact Complex.exp_int_mul_two_pi_mul_I r
    rw [geom_sum_eq hω1, hωpow, sub_self, zero_div, mul_zero]

/-- **M. Riesz's interpolation identity**: for `D ≥ 1` and every integer `k ∈ [-D, D]`,
`∑_{m < 2D} w_m e^{i k t_m} = i k`. -/
private theorem sum_rieszWeight_mul_exp {D : ℕ} (hD : 1 ≤ D) {k : ℤ}
    (hklo : -(D : ℤ) ≤ k) (hkhi : k ≤ D) :
    ∑ m : Fin (2 * D),
        (rieszWeight D m : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ)) =
      Complex.I * (k : ℂ) := by
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (m : Fin (2 * D)) :
      (rieszWeight D m : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ)) =
        (-Complex.I / (2 * (D : ℂ))) *
          ∑ a : Fin D, ∑ b : Fin D,
            Complex.exp (Complex.I * (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k : ℤ) : ℂ) *
              (rieszAngle D m : ℂ)) := by
    have hm1 : ((-1 : ℂ) ^ m.val) =
        -Complex.I * Complex.exp (Complex.I * (D : ℂ) * (rieszAngle D m : ℂ)) := by
      rw [exp_D_mul_rieszAngle hD m, ← mul_assoc]
      simp
    have hcast : (rieszWeight D m : ℂ) =
        ((-1 : ℂ) ^ m.val) / (2 * (D : ℂ)) * ((2 * Real.sin (rieszAngle D m / 2) ^ 2)⁻¹ : ℂ) := by
      simp only [rieszWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [hcast, fejer_double_sum_riesz hD m, hm1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hexp : Complex.exp (Complex.I * (D : ℂ) * (rieszAngle D m : ℂ)) *
        Complex.exp (Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (rieszAngle D m : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (rieszAngle D m : ℂ)) =
        Complex.exp (Complex.I * (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k : ℤ) : ℂ) *
          (rieszAngle D m : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination (-Complex.I / (2 * (D : ℂ))) * hexp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ a : Fin D, ∑ m : Fin (2 * D), ∑ b : Fin D,
      Complex.exp (Complex.I * (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k : ℤ) : ℂ) *
        (rieszAngle D m : ℂ))) =
      ∑ a : Fin D, ∑ b : Fin D, ∑ m : Fin (2 * D),
        Complex.exp (Complex.I * (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k : ℤ) : ℂ) *
          (rieszAngle D m : ℂ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  simp_rw [sum_exp_int_mul_rieszAngle hD]
  -- Evaluate the inner count by cases on `k < 0`, `k = 0`, `k > 0`.
  have hcount :
      (∑ a : Fin D, ∑ b : Fin D,
        if (2 * (D : ℤ)) ∣ ((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k) then
          (2 * (D : ℂ)) *
            (-1 : ℂ) ^ (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k) / (2 * (D : ℤ))).natAbs
        else 0) = -(2 * (D : ℂ)) * (k : ℂ) := by
    have hcases (a b : Fin D) :
        (if (2 * (D : ℤ)) ∣ ((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k) then
          (2 * (D : ℂ)) *
            (-1 : ℂ) ^ (((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k) / (2 * (D : ℤ))).natAbs
        else 0) =
        (if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 0 then (2 * (D : ℂ)) else 0) +
        (if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 2 * (D : ℤ) then -(2 * (D : ℂ)) else 0) := by
      have ha : (0 : ℤ) ≤ a.val ∧ (a.val : ℤ) < D := ⟨by omega, by omega⟩
      have hb : (0 : ℤ) ≤ b.val ∧ (b.val : ℤ) < D := ⟨by omega, by omega⟩
      by_cases h0 : (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 0
      · have hne : (0 : ℤ) ≠ 2 * (D : ℤ) := by omega
        simp only [h0, dvd_zero, Int.zero_ediv, Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte,
          hne, add_zero]
      · by_cases h2 : (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 2 * (D : ℤ)
        · have hq : (2 * (D : ℤ)) / (2 * (D : ℤ)) = 1 := Int.ediv_self (by omega)
          simp only [h2, dvd_refl, hq, Int.natAbs_one, pow_one, mul_neg, mul_one, ↓reduceIte]
          simp only [h2] at h0
          simp [h0]
        · have hndiv : ¬ (2 * (D : ℤ)) ∣ ((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k) := by
            rintro ⟨q, hq⟩
            have hq0 : 0 ≤ q := by nlinarith
            have hq1 : q ≤ 1 := by nlinarith
            have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl <;> omega
          simp [h0, h2, hndiv]
    simp_rw [hcases, Finset.sum_add_distrib]
    have hsum_zero (r : ℤ) (hrlo : -(D : ℤ) ≤ r) (hrhi : r ≤ D) :
        (∑ a : Fin D, ∑ b : Fin D,
          if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + r = 0 then (2 * (D : ℂ)) else 0) =
        if r < 0 then (2 * (D : ℂ)) * (-r : ℂ) else 0 := by
      split_ifs with hr
      · have hinner (a : Fin D) :
            (∑ b : Fin D,
              if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + r = 0 then (2 * (D : ℂ)) else 0) =
              if a.val < (-r).toNat then (2 * (D : ℂ)) else 0 := by
          split_ifs with ha
          · have hbval : a.val + (D - (-r).toNat) < D := by omega
            rw [Finset.sum_eq_single ⟨a.val + (D - (-r).toNat), hbval⟩]
            · have heq : (D : ℤ) + (a.val : ℤ) - ((a.val + (D - (-r).toNat) : ℕ) : ℤ) + r = 0 := by
                omega
              dsimp only
              rw [heq]; simp
            · intro b _ hbne
              have : (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + r ≠ 0 := by
                intro heq
                apply hbne; apply Fin.ext; dsimp; omega
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact Finset.sum_eq_zero fun b _ => by
              have : (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + r ≠ 0 := by omega
              simp [this]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard :
            (Finset.univ.filter fun a : Fin D => a.val < (-r).toNat).card = (-r).toNat := by
          have hle : (-r).toNat ≤ D := by omega
          have heq : (Finset.univ.filter fun a : Fin D => a.val < (-r).toNat) =
              (Finset.range (-r).toNat).attach.map
                ⟨fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) hle⟩,
                 fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Fin.ext_iff]
            constructor
            · intro ha; exact ⟨⟨a.val, Finset.mem_range.mpr ha⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
          rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
        rw [hcard, mul_comm]
        congr 1
        have : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          have : (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + r ≠ 0 := by omega
          simp [this]
    have hsum0 := hsum_zero k hklo hkhi
    have hsum2 : (∑ a : Fin D, ∑ b : Fin D,
        if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 2 * (D : ℤ) then -(2 * (D : ℂ)) else 0) =
        if 0 < k then -(2 * (D : ℂ)) * (k : ℂ) else 0 := by
      have hneg : (∑ a : Fin D, ∑ b : Fin D,
          if (D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 2 * (D : ℤ) then -(2 * (D : ℂ)) else 0) =
          -(∑ b : Fin D, ∑ a : Fin D,
            if (D : ℤ) + (b.val : ℤ) - (a.val : ℤ) + (-k) = 0 then (2 * (D : ℂ)) else 0) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hiff : ((D : ℤ) + (a.val : ℤ) - (b.val : ℤ) + k = 2 * (D : ℤ)) ↔
            ((D : ℤ) + (b.val : ℤ) - (a.val : ℤ) + (-k) = 0) := by omega
        by_cases h : (D : ℤ) + (b.val : ℤ) - (a.val : ℤ) + (-k) = 0 <;>
          simp [hiff, h]
      rw [hneg, hsum_zero (-k) (by omega) (by omega)]
      by_cases hk : 0 < k
      · have hnk : -k < 0 := by omega
        simp only [hk, hnk, ↓reduceIte, Int.cast_neg, neg_neg, neg_mul]
      · simp [hk]
    rw [hsum0, hsum2]
    rcases lt_trichotomy k 0 with hklt | rfl | hkgt
    · have hnot : ¬ 0 < k := by omega
      simp only [hklt, hnot, ↓reduceIte, add_zero]
      ring
    · simp
    · have hnot : ¬ k < 0 := by omega
      simp only [hnot, hkgt, ↓reduceIte, zero_add]
  rw [hcount]
  field_simp [hDne]

private theorem sum_abs_rieszWeight {D : ℕ} (hD : 1 ≤ D) :
    ∑ m : Fin (2 * D), |rieszWeight D m| = (D : ℝ) := by
  have h := sum_rieszWeight_mul_exp hD (k := D) (by omega) le_rfl
  have hterm (m : Fin (2 * D)) :
      (rieszWeight D m : ℂ) * Complex.exp (Complex.I * (D : ℂ) * (rieszAngle D m : ℂ)) =
        Complex.I * ((|rieszWeight D m| : ℝ) : ℂ) := by
    rw [exp_D_mul_rieszAngle hD m]
    have hsin : 0 < 4 * (D : ℝ) * Real.sin (rieszAngle D m / 2) ^ 2 := by
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have hs := sin_rieszAngle_half_pos hD m
      positivity
    have habs : |rieszWeight D m| = (4 * (D : ℝ) * Real.sin (rieszAngle D m / 2) ^ 2)⁻¹ := by
      unfold rieszWeight
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hsin, one_div]
    rw [habs]
    simp only [rieszWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_inv]
    have hsq : (-1 : ℂ) ^ m.val * (-1 : ℂ) ^ m.val = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination
      (Complex.I / (4 * (D : ℂ) * (Real.sin (rieszAngle D m / 2) : ℂ) ^ 2)) * hsq
  simp only [Int.cast_natCast] at h
  simp_rw [hterm] at h
  rw [← Finset.mul_sum] at h
  have hcancel : (∑ m : Fin (2 * D), ((|rieszWeight D m| : ℝ) : ℂ)) = (D : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero h
  have hre := congrArg Complex.re hcancel
  simpa [Complex.re_sum] using hre

end RieszIdentity

/-! ### Hypercube commutator bound `‖K P - P K‖ ≤ 2 D ‖p‖_∞` -/

section HypercubeCommutator

variable {n : ℕ}

/-- Single-coordinate bit-flip permutation bundled from `BitString.flipOn_involutive`. -/
private def flipPerm (j : Fin n) : Equiv.Perm (BitString n) :=
  (BitString.flipOn_involutive {j}).toPerm

private theorem flipPerm_apply (j : Fin n) (x : BitString n) :
    flipPerm j x = Function.update x j (!x j) :=
  BitString.flipOn_singleton j x

private theorem flipPerm_mul_self (j : Fin n) : flipPerm j * flipPerm j = 1 :=
  Equiv.ext fun x => BitString.flipOn_flipOn {j} x

private theorem flipPerm_inv (j : Fin n) : (flipPerm j)⁻¹ = flipPerm j :=
  inv_eq_of_mul_eq_one_right (flipPerm_mul_self j)

private theorem flipPerm_comm (j k : Fin n) :
    flipPerm j * flipPerm k = flipPerm k * flipPerm j := by
  refine Equiv.ext fun x => funext fun i => ?_
  simp only [Equiv.Perm.mul_apply, flipPerm, Function.Involutive.coe_toPerm, BitString.flipOn]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; simp
  · subst hij; simp [hik]
  · subst hik; simp [hij]
  · simp [hij, hik]

/-- Bit-flip unitary `F_j` on `ℂ^{{0, 1}^n}` as the permutation matrix of `BitString.flipOn {j}`. -/
private def flipMat (j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  (flipPerm j).permMatrix ℂ

private theorem flipMat_apply (j : Fin n) (x y : BitString n) :
    flipMat j x y = if y = Function.update x j (!x j) then 1 else 0 := by
  simp only [flipMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, flipPerm_apply, eq_comm]

/-- Diagonal coordinate sign matrix `X_j = diag((-1)^{x_j})`. -/
private def signMat (j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (signVal (x j) : ℂ)

/-- Character diagonal matrix `X_S = diag(χ_S(x))`. -/
private def chiMat (S : Finset (Fin n)) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (chi ℝ S x : ℂ)

/-- Hypercube adjacency matrix `K = ∑_j F_j`. -/
private def cubeAdjMat (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ j : Fin n, flipMat j

/-- Single-coordinate rotation unitary `V_j(θ) = cos(θ) I + i sin(θ) F_j`. -/
private noncomputable def rotMat (j : Fin n) (θ : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) +
    (Complex.I * (Real.sin θ : ℂ)) • flipMat j

private theorem flipMat_mul_self (j : Fin n) : flipMat j * flipMat j = 1 := by
  rw [flipMat, ← Matrix.permMatrix_mul, flipPerm_mul_self, Matrix.permMatrix_one]

private theorem flipMat_conjTranspose (j : Fin n) : (flipMat j)ᴴ = flipMat j := by
  rw [flipMat, Matrix.conjTranspose_permMatrix, flipPerm_inv]

private theorem flipMat_comm (j k : Fin n) : flipMat j * flipMat k = flipMat k * flipMat j := by
  rw [flipMat, flipMat, ← Matrix.permMatrix_mul, flipPerm_comm, Matrix.permMatrix_mul]

private theorem flipMat_mul_signMat_self (j : Fin n) :
    flipMat j * signMat j = -(signMat j * flipMat j) := by
  ext x y
  simp only [Matrix.mul_apply, flipMat_apply, signMat, Matrix.diagonal_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single (Function.update x j (!x j)), Finset.sum_eq_single x]
  · by_cases h : y = Function.update x j (!x j)
    · subst h; simp [signVal_not]
    · simp [h, Ne.symm h]
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem flipMat_mul_signMat_ne {j k : Fin n} (hjk : j ≠ k) :
    flipMat j * signMat k = signMat k * flipMat j := by
  ext x y
  simp only [Matrix.mul_apply, flipMat_apply, signMat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Function.update x j (!x j)), Finset.sum_eq_single x]
  · by_cases h : y = Function.update x j (!x j)
    · subst h; simp [Function.update_of_ne hjk.symm]
    · simp [h, Ne.symm h]
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem rotMat_conjTranspose (j : Fin n) (θ : ℝ) :
    (rotMat j θ)ᴴ = (Real.cos θ : ℂ) • (1 : Matrix (BitString n) (BitString n) ℂ) -
      (Complex.I * (Real.sin θ : ℂ)) • flipMat j := by
  unfold rotMat
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, flipMat_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, neg_smul,
    sub_eq_add_neg]

private theorem rotMat_mul_conjTranspose (j : Fin n) (θ : ℝ) :
    rotMat j θ * (rotMat j θ)ᴴ = 1 := by
  rw [rotMat_conjTranspose]
  unfold rotMat
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, flipMat_mul_self]
  have hsc : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) -
      (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) = 1 := by
    have h1C : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination h1C - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (BitString n) (BitString n) ℂ) x y * hsc

private theorem rotMat_comm (j k : Fin n) (θ : ℝ) :
    rotMat j θ * rotMat k θ = rotMat k θ * rotMat j θ := by
  unfold rotMat
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_add, smul_smul, flipMat_comm j k]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rotMat_conj_signMat_ne {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) :
    rotMat j θ * signMat k * (rotMat j θ)ᴴ = signMat k := by
  have hcomm : rotMat j θ * signMat k = signMat k * rotMat j θ := by
    unfold rotMat
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, flipMat_mul_signMat_ne hjk]
  rw [hcomm, Matrix.mul_assoc, rotMat_mul_conjTranspose, Matrix.mul_one]

private theorem rotMat_conj_signMat_self (j : Fin n) (t : ℝ) :
    rotMat j (t / 2) * signMat j * (rotMat j (t / 2))ᴴ =
      Complex.exp (Complex.I * (t : ℂ)) •
          (((2⁻¹ : ℂ) • (1 + flipMat j)) * signMat j) +
      Complex.exp (-(Complex.I * (t : ℂ))) •
          (((2⁻¹ : ℂ) • (1 - flipMat j)) * signMat j) := by
  have hswap : signMat j * (rotMat j (t / 2))ᴴ = rotMat j (t / 2) * signMat j := by
    rw [rotMat_conjTranspose]
    unfold rotMat
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, flipMat_mul_signMat_self, smul_neg,
      sub_eq_add_neg]
  rw [Matrix.mul_assoc, hswap, ← Matrix.mul_assoc]
  unfold rotMat
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, flipMat_mul_self, smul_smul]
  have hcos : (Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) +
      (Complex.I * (Real.sin (t / 2) : ℂ)) * (Complex.I * (Real.sin (t / 2) : ℂ)) =
      (Real.cos t : ℂ) := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    have hC : (Real.cos t : ℂ) = 2 * (Real.cos (t / 2) : ℂ) ^ 2 - 1 := by
      exact_mod_cast h
    have hsc : (Real.sin (t / 2) : ℂ) ^ 2 + (Real.cos (t / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (t / 2)
    linear_combination -hC - hsc + (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_sq
  have hsin : (Real.cos (t / 2) : ℂ) * (Complex.I * (Real.sin (t / 2) : ℂ)) +
      (Complex.I * (Real.sin (t / 2) : ℂ)) * (Real.cos (t / 2) : ℂ) =
      Complex.I * (Real.sin t : ℂ) := by
    have h := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    have hC : (Real.sin t : ℂ) = 2 * (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) := by
      exact_mod_cast h
    linear_combination -Complex.I * hC
  have he1 : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm Complex.I]
  have he2 : Complex.exp (-(Complex.I * (t : ℂ))) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
    rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [he1, he2]
  simp only [Matrix.sub_mul, Matrix.one_mul, smul_add, smul_sub, smul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination signMat j x y * hcos + (flipMat j * signMat j) x y * hsin

private theorem pairwise_commute_rotMat (S : Finset (Fin n)) (θ : ℝ) :
    (S : Set (Fin n)).Pairwise (Function.onFun Commute fun j => rotMat j θ) :=
  fun a _ b _ _ => rotMat_comm a b θ

/-- Product of the commuting rotations `V_S(θ) = ∏_{j ∈ S} V_j(θ)`. -/
private noncomputable def prodRotMat (S : Finset (Fin n)) (θ : ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  S.noncommProd (fun j => rotMat j θ) (pairwise_commute_rotMat S θ)

private theorem prodRotMat_mul_conjTranspose (S : Finset (Fin n)) (θ : ℝ) :
    prodRotMat S θ * (prodRotMat S θ)ᴴ = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [prodRotMat]
  | insert j S hj ih =>
    have hstep : prodRotMat (insert j S) θ = rotMat j θ * prodRotMat S θ :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj
    rw [hstep, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (prodRotMat S θ),
      ih, Matrix.one_mul, rotMat_mul_conjTranspose]

private theorem prodRotMat_conj_signMat_of_notMem {S : Finset (Fin n)} {k : Fin n}
    (hk : k ∉ S) (θ : ℝ) :
    prodRotMat S θ * signMat k * (prodRotMat S θ)ᴴ = signMat k := by
  induction S using Finset.induction_on with
  | empty => simp [prodRotMat]
  | insert j S hj ih =>
    have hjk : j ≠ k := fun h => hk (h ▸ Finset.mem_insert_self j S)
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    unfold prodRotMat
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, Matrix.conjTranspose_mul]
    calc rotMat j θ * prodRotMat S θ * signMat k * ((prodRotMat S θ)ᴴ * (rotMat j θ)ᴴ)
        = rotMat j θ * (prodRotMat S θ * signMat k * (prodRotMat S θ)ᴴ) * (rotMat j θ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = rotMat j θ * signMat k * (rotMat j θ)ᴴ := by rw [ih hkS]
      _ = signMat k := rotMat_conj_signMat_ne hjk θ

private theorem prodRotMat_conj_signMat_of_mem {S : Finset (Fin n)} {k : Fin n}
    (hk : k ∈ S) (θ : ℝ) :
    prodRotMat S θ * signMat k * (prodRotMat S θ)ᴴ =
      rotMat k θ * signMat k * (rotMat k θ)ᴴ := by
  have hsplit : prodRotMat S θ = rotMat k θ * prodRotMat (S.erase k) θ := by
    conv_lhs => rw [← Finset.insert_erase hk]
    unfold prodRotMat
    exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase k S)
  rw [hsplit, Matrix.conjTranspose_mul]
  calc rotMat k θ * prodRotMat (S.erase k) θ * signMat k *
        ((prodRotMat (S.erase k) θ)ᴴ * (rotMat k θ)ᴴ)
      = rotMat k θ * (prodRotMat (S.erase k) θ * signMat k * (prodRotMat (S.erase k) θ)ᴴ) *
          (rotMat k θ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = rotMat k θ * signMat k * (rotMat k θ)ᴴ := by
        rw [prodRotMat_conj_signMat_of_notMem (Finset.notMem_erase k S) θ]

private theorem signMat_comm (j k : Fin n) : signMat j * signMat k = signMat k * signMat j := by
  simp only [signMat, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; exact mul_comm _ _

private theorem pairwise_commute_signMat (S : Finset (Fin n)) :
    (S : Set (Fin n)).Pairwise (Function.onFun Commute signMat) :=
  fun a _ b _ _ => signMat_comm a b

private theorem chiMat_eq_prod_signMat (S : Finset (Fin n)) :
    chiMat S = S.noncommProd signMat (pairwise_commute_signMat S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    ext x y
    simp [chiMat, Matrix.diagonal_apply, Matrix.one_apply]
  | insert j S hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ← ih]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [chiMat, signMat, chi_eq_prod_signVal, Finset.prod_insert hj]
    · simp [chiMat, signMat, hxy]

/-- The full hypercube rotation `V(θ) = ∏_j V_j(θ)`. -/
private noncomputable def fullRotMat (n : ℕ) (θ : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
  prodRotMat Finset.univ θ

private theorem fullRotMat_mul_conjTranspose (n : ℕ) (θ : ℝ) :
    fullRotMat n θ * (fullRotMat n θ)ᴴ = 1 :=
  prodRotMat_mul_conjTranspose Finset.univ θ

private theorem fullRotMat_conjTranspose_mul (n : ℕ) (θ : ℝ) :
    (fullRotMat n θ)ᴴ * fullRotMat n θ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (fullRotMat_mul_conjTranspose n θ)

private noncomputable def rieszE (j : Fin n) (b : Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  if b then ((2⁻¹ : ℂ) • (1 + flipMat j)) * signMat j
  else ((2⁻¹ : ℂ) • (1 - flipMat j)) * signMat j

private theorem rieszE_comm (a b : Fin n) (hab : a ≠ b) (sa sb : Bool) :
    Commute (rieszE a sa) (rieszE b sb) := by
  change rieszE a sa * rieszE b sb = rieszE b sb * rieszE a sa
  have hff : flipMat a * flipMat b = flipMat b * flipMat a := flipMat_comm a b
  have hss : signMat a * signMat b = signMat b * signMat a := signMat_comm a b
  have hfs1 : flipMat a * signMat b = signMat b * flipMat a := flipMat_mul_signMat_ne hab
  have hfs2 : flipMat b * signMat a = signMat a * flipMat b := flipMat_mul_signMat_ne hab.symm
  have h_fs_comm : (flipMat a * signMat a) * (flipMat b * signMat b) =
      (flipMat b * signMat b) * (flipMat a * signMat a) := by
    calc flipMat a * signMat a * (flipMat b * signMat b)
        = (flipMat a * flipMat b) * (signMat a * signMat b) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (signMat a), ← hfs2]
          simp only [Matrix.mul_assoc]
      _ = (flipMat b * flipMat a) * (signMat b * signMat a) := by rw [hff, hss]
      _ = (flipMat b * signMat b) * (flipMat a * signMat a) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (flipMat a), hfs1]
          simp only [Matrix.mul_assoc]
  have h_s_fs : signMat a * (flipMat b * signMat b) = (flipMat b * signMat b) * signMat a := by
    rw [← Matrix.mul_assoc, ← hfs2, Matrix.mul_assoc, hss, ← Matrix.mul_assoc]
  have h_fs_s : (flipMat a * signMat a) * signMat b = signMat b * (flipMat a * signMat a) := by
    rw [Matrix.mul_assoc, hss, ← Matrix.mul_assoc, hfs1, Matrix.mul_assoc]
  cases sa <;> cases sb <;>
    simp only [rieszE, ↓reduceIte, Bool.false_eq_true, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      smul_add, smul_sub, smul_smul, hss, h_fs_comm, h_s_fs, h_fs_s]
  all_goals abel

private theorem rieszE_add (j : Fin n) : rieszE j true + rieszE j false = signMat j := by
  ext x y
  simp only [rieszE, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  trans ∑ k, (1 : Matrix (BitString n) (BitString n) ℂ) x k * signMat j k y
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← Matrix.mul_apply, Matrix.one_mul]

private theorem rieszE_sub (j : Fin n) :
    rieszE j true - rieszE j false = flipMat j * signMat j := by
  ext x y
  simp only [rieszE, ↓reduceIte, Bool.false_eq_true, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def rieszProdE (U : Finset (Fin n)) (σ : ↥U → Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  U.noncommProd (fun k => rieszE k (if hk : k ∈ U then σ ⟨k, hk⟩ else false))
    (fun a _ b _ hab => rieszE_comm a b hab _ _)

private theorem rieszProdE_empty (σ : ↥(∅ : Finset (Fin n)) → Bool) : rieszProdE ∅ σ = 1 := by
  simp [rieszProdE]

private theorem rieszProdE_insert (a : Fin n) (U : Finset (Fin n)) (ha : a ∉ U)
    (σ : ↥(insert a U) → Bool) :
    rieszProdE (insert a U) σ =
      rieszE a (σ ⟨a, Finset.mem_insert_self a U⟩) *
        rieszProdE U (fun k => σ ⟨k.val, Finset.mem_insert_of_mem k.property⟩) := by
  unfold rieszProdE
  rw [Finset.noncommProd_insert_of_notMem U a
    (fun k => rieszE k (if hk : k ∈ insert a U then σ ⟨k, hk⟩ else false))
    (fun x _ y _ hxy => rieszE_comm x y hxy _ _) ha]
  simp only [Finset.mem_insert_self, ↓reduceDIte]
  congr 1
  refine Finset.noncommProd_congr rfl (fun k hk => ?_) _
  simp [hk, Finset.mem_insert_of_mem hk]

private def insertBoolEquiv {j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T) :
    (↥(insert j T) → Bool) ≃ Bool × (↥T → Bool) where
  toFun σ := (σ ⟨j, Finset.mem_insert_self j T⟩,
    fun k => σ ⟨k.val, Finset.mem_insert_of_mem k.property⟩)
  invFun p k := if h : k.val = j then p.1
    else p.2 ⟨k.val, (Finset.mem_insert.mp k.property).resolve_left h⟩
  left_inv σ := by
    funext k
    by_cases h : k.val = j
    · have hk : k = ⟨j, Finset.mem_insert_self j T⟩ := Subtype.ext h
      subst hk; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i k
      have hk : k.val ≠ j := fun h => hj (h ▸ k.property)
      simp [hk]

private theorem rieszProdE_insert_symm {j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T)
    (b : Bool) (τ : ↥T → Bool) :
    rieszProdE (insert j T) ((insertBoolEquiv hj).symm (b, τ)) = rieszE j b * rieszProdE T τ := by
  rw [rieszProdE_insert j T hj]
  have hhead : (insertBoolEquiv hj).symm (b, τ) ⟨j, Finset.mem_insert_self j T⟩ = b := by
    simp [insertBoolEquiv]
  have htail :
      (fun k : ↥T =>
        (insertBoolEquiv hj).symm (b, τ) ⟨k.val, Finset.mem_insert_of_mem k.property⟩) = τ := by
    funext k
    have hk : k.val ≠ j := fun h => hj (h ▸ k.property)
    simp [insertBoolEquiv, hk]
  rw [hhead, htail]

/-- Exact Riesz-weighted rotation formula for a single character `χ_S` (`|S| ≤ D`, `D ≥ 1`). -/
private theorem sum_rieszWeight_conj_chiMat {D : ℕ} (hD : 1 ≤ D)
    {S : Finset (Fin n)} (hS : S.card ≤ D) :
    ∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
        (fullRotMat n (rieszAngle D m / 2) * chiMat S * (fullRotMat n (rieszAngle D m / 2))ᴴ) =
      (Complex.I / 2) • (cubeAdjMat n * chiMat S - chiMat S * cubeAdjMat n) := by
  -- Expand `V(t/2) X_S V(t/2)ᴴ` over `σ : S → Bool` of `e^{i (∑ (±1)) t} ∏ E_j(σ_j)`.
  have hexpand : ∀ (T : Finset (Fin n)) (t : ℝ),
      fullRotMat n (t / 2) * chiMat T * (fullRotMat n (t / 2))ᴴ =
        ∑ σ : T → Bool,
          Complex.exp (Complex.I * ((∑ j : T, if σ j then (1 : ℤ) else -1 : ℤ) : ℂ) * (t : ℂ)) •
            rieszProdE T σ := by
    intro T t
    induction T using Finset.induction_on with
    | empty =>
      simp [chiMat, rieszProdE_empty, Matrix.diagonal_one, fullRotMat_mul_conjTranspose]
    | insert j T hj ih =>
      have hchi : chiMat (insert j T) = signMat j * chiMat T := by
        rw [chiMat_eq_prod_signMat, Finset.noncommProd_insert_of_notMem _ _ _ _ hj,
          ← chiMat_eq_prod_signMat]
      have hconj_mul : fullRotMat n (t / 2) * (signMat j * chiMat T) * (fullRotMat n (t / 2))ᴴ =
          (fullRotMat n (t / 2) * signMat j * (fullRotMat n (t / 2))ᴴ) *
            (fullRotMat n (t / 2) * chiMat T * (fullRotMat n (t / 2))ᴴ) := by
        calc fullRotMat n (t / 2) * (signMat j * chiMat T) * (fullRotMat n (t / 2))ᴴ
            = fullRotMat n (t / 2) * signMat j * ((fullRotMat n (t / 2))ᴴ * fullRotMat n (t / 2)) *
                chiMat T * (fullRotMat n (t / 2))ᴴ := by
              rw [fullRotMat_conjTranspose_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hchi, hconj_mul, ih]
      have hsingle : fullRotMat n (t / 2) * signMat j * (fullRotMat n (t / 2))ᴴ =
          Complex.exp (Complex.I * (t : ℂ)) • rieszE j true +
            Complex.exp (-(Complex.I * (t : ℂ))) • rieszE j false := by
        rw [fullRotMat, prodRotMat_conj_signMat_of_mem (Finset.mem_univ j),
          rotMat_conj_signMat_self]
        rfl
      rw [hsingle, ← Fintype.sum_equiv (insertBoolEquiv hj).symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.add_mul, Finset.mul_sum, Finset.mul_sum]
      have hbranch (b : Bool) (c : ℂ)
          (hc : c = if b then Complex.I * (t : ℂ) else -(Complex.I * (t : ℂ))) :
          (∑ τ : ↥T → Bool, (c.exp • rieszE j b) *
            (Complex.exp (Complex.I *
                ((∑ k : ↥T, if τ k then (1 : ℤ) else -1 : ℤ) : ℂ) * (t : ℂ)) •
              rieszProdE T τ)) =
          ∑ τ : ↥T → Bool,
            Complex.exp (Complex.I *
                ((∑ k : ↥(insert j T),
                  if (insertBoolEquiv hj).symm (b, τ) k then (1 : ℤ) else -1 : ℤ) : ℂ) *
                (t : ℂ)) •
            rieszProdE (insert j T) ((insertBoolEquiv hj).symm (b, τ)) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
        have hsum_ins : (∑ k : ↥(insert j T),
            if (insertBoolEquiv hj).symm (b, τ) k then (1 : ℤ) else -1) =
            (if b then (1 : ℤ) else -1) + ∑ k : ↥T, if τ k then (1 : ℤ) else -1 := by
          let f : Fin n → ℤ := fun k =>
            if hk : k ∈ insert j T then
              if (insertBoolEquiv hj).symm (b, τ) ⟨k, hk⟩ then 1 else -1
            else 0
          have h1 : (∑ k : ↥(insert j T),
              if (insertBoolEquiv hj).symm (b, τ) k then (1 : ℤ) else -1) =
              ∑ k ∈ insert j T, f k := by
            rw [← Finset.sum_coe_sort (insert j T) f]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk' : k.val ∈ insert j T := k.property
            simp only [f, hk', ↓reduceDIte]
          rw [h1, Finset.sum_insert hj]
          congr 1
          · simp [f, insertBoolEquiv]
          · rw [← Finset.sum_coe_sort T f]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : k.val ≠ j := fun h => hj (h ▸ k.property)
            have hk' : k.val ∈ insert j T := Finset.mem_insert_of_mem k.property
            have hval : (insertBoolEquiv hj).symm (b, τ) ⟨k.val, hk'⟩ = τ k := by
              simp [insertBoolEquiv, hk]
            simp only [f, hk', ↓reduceDIte, hval]
        have hexp_eq :
            (if b then Complex.I * (t : ℂ) else -(Complex.I * (t : ℂ))) +
              Complex.I * ((∑ k : ↥T, if τ k then (1 : ℤ) else -1 : ℤ) : ℂ) * (t : ℂ) =
            Complex.I *
              (((if b then (1 : ℤ) else -1) +
                ∑ k : ↥T, if τ k then (1 : ℤ) else -1 : ℤ) : ℂ) * (t : ℂ) := by
          cases b <;> simp <;> ring
        rw [rieszProdE_insert_symm hj b τ, hsum_ins, hc, hexp_eq]
      exact congrArg₂ (· + ·) (hbranch true _ rfl) (hbranch false _ rfl)
  -- Now apply Riesz's identity term by term in the sum over `σ : S → Bool`!
  simp_rw [hexpand S, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hriesz_term (σ : S → Bool) :
      (∑ m : Fin (2 * D), ((rieszWeight D m : ℂ) *
        Complex.exp (Complex.I * ((∑ j : S, if σ j then (1 : ℤ) else -1 : ℤ) : ℂ) *
          (rieszAngle D m : ℂ))) • rieszProdE S σ) =
      (Complex.I * ((∑ j : S, if σ j then (1 : ℤ) else -1 : ℤ) : ℂ)) • rieszProdE S σ := by
    rw [← Finset.sum_smul]
    congr 1
    set k : ℤ := ∑ j : S, if σ j then (1 : ℤ) else -1
    have hlo : -(D : ℤ) ≤ k := by
      calc -(D : ℤ) ≤ -(S.card : ℤ) := by omega
        _ = ∑ _j : S, (-1 : ℤ) := by simp
        _ ≤ k := Finset.sum_le_sum fun j _ => by cases σ j <;> norm_num
    have hhi : k ≤ D := by
      calc k ≤ ∑ _j : S, (1 : ℤ) := Finset.sum_le_sum fun j _ => by cases σ j <;> norm_num
        _ = (S.card : ℤ) := by simp
        _ ≤ D := by omega
    exact sum_rieszWeight_mul_exp hD hlo hhi
  simp_rw [hriesz_term]
  -- Evaluate the sum over `σ : S → Bool` algebraically as `i • ∑_{j ∈ S} F_j X_S`.
  have hsum_sig :
      (∑ σ : S → Bool, (Complex.I * ((∑ j : S, if σ j then (1 : ℤ) else -1 : ℤ) : ℂ)) •
        rieszProdE S σ) = Complex.I • ∑ j ∈ S, flipMat j * chiMat S := by
    simp_rw [Int.cast_sum, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm, ← Finset.sum_attach S, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsum_all : ∀ (U : Finset (Fin n)), (∑ τ : ↥U → Bool, rieszProdE U τ) = chiMat U := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp [chiMat, rieszProdE_empty, Matrix.diagonal_one]
      | insert a U ha ihU =>
        rw [← Fintype.sum_equiv (insertBoolEquiv ha).symm _ _ (fun _ => rfl),
          Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [rieszProdE_insert_symm ha, ← Finset.mul_sum, ihU, ← Matrix.add_mul,
          rieszE_add a, chiMat_eq_prod_signMat, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hpull_ins : ∀ (j₀ : Fin n) (T' : Finset (Fin n)) (hj₀' : j₀ ∉ T'),
        (∑ σ : ↥(insert j₀ T') → Bool,
          (Complex.I * ((if σ ⟨j₀, Finset.mem_insert_self j₀ T'⟩ then (1 : ℤ) else -1 : ℤ) : ℂ)) •
          rieszProdE (insert j₀ T') σ) =
        Complex.I • (flipMat j₀ * chiMat (insert j₀ T')) := by
      intro j₀ T' hj₀'
      rw [← Fintype.sum_equiv (insertBoolEquiv hj₀').symm _ _ (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hhead (b : Bool) (τ : ↥T' → Bool) :
          (insertBoolEquiv hj₀').symm (b, τ) ⟨j₀, Finset.mem_insert_self j₀ T'⟩ = b := by
        simp [insertBoolEquiv]
      simp_rw [rieszProdE_insert_symm hj₀', hhead]
      simp only [↓reduceIte, Bool.false_eq_true, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
        neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, ← Finset.mul_sum, hsum_all T',
        ← sub_eq_add_neg, ← smul_sub, ← Matrix.sub_mul, rieszE_sub j₀, Matrix.mul_assoc]
      congr 2
      rw [chiMat_eq_prod_signMat (insert j₀ T'),
        Finset.noncommProd_insert_of_notMem _ _ _ _ hj₀', ← chiMat_eq_prod_signMat]
    have hT : S = insert j.val (S.erase j.val) := (Finset.insert_erase j.property).symm
    have hpull_S : ∀ (T : Finset (Fin n)) (hT : T = insert j.val (S.erase j.val)) (hjT : j.val ∈ T),
        (∑ σ : ↥T → Bool, (Complex.I * ((if σ ⟨j.val, hjT⟩ then (1 : ℤ) else -1 : ℤ) : ℂ)) •
          rieszProdE T σ) =
        Complex.I • (flipMat j.val * chiMat T) := by
      rintro _ rfl _
      exact hpull_ins j.val (S.erase j.val) (Finset.notMem_erase j.val S)
    exact hpull_S S hT j.property
  rw [hsum_sig]
  -- Finally, `K X_S - X_S K = 2 ∑_{j ∈ S} F_j X_S`.
  have hcomm_chi (j : Fin n) :
      flipMat j * chiMat S - chiMat S * flipMat j =
        if j ∈ S then (2 : ℂ) • (flipMat j * chiMat S) else 0 := by
    have hanticomm : flipMat j * chiMat S =
        (if j ∈ S then (-1 : ℂ) else 1) • (chiMat S * flipMat j) := by
      ext x y
      simp only [Matrix.mul_apply, flipMat_apply, chiMat, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_eq_single (Function.update x j (!x j)), Finset.sum_eq_single x]
      · by_cases h : y = Function.update x j (!x j)
        · subst h
          have hnot (b : Bool) : (-1 : ℝ) ^ (!b).toNat = -((-1 : ℝ) ^ b.toNat) := by
            cases b <;> norm_num
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte, chi_update_of_mem hjS, hnot]
            have hxe : chi ℝ S x = (-1 : ℝ) ^ (x j).toNat * chi ℝ (S.erase j) x := by
              rw [chi, ← Finset.mul_prod_erase S _ hjS, ← chi]
            rw [hxe]; push_cast; ring
          · simp [hjS, chi_update_of_notMem hjS]
        · simp [h, Ne.symm h]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    split_ifs with hjS
    · simp only [hjS, ↓reduceIte, neg_smul, one_smul] at hanticomm
      have h2 : chiMat S * flipMat j = -(flipMat j * chiMat S) := by
        rw [hanticomm, neg_neg]
      rw [h2, sub_neg_eq_add, two_smul]
    · simp only [hjS, ↓reduceIte, one_smul] at hanticomm
      rw [hanticomm, sub_self]
  unfold cubeAdjMat
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hcomm_chi]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.smul_sum, smul_smul, div_mul_cancel₀ _ two_ne_zero]

/-- **Hypercube commutator norm bound**: for any real polynomial `p` of degree at most `D`,
`‖K P - P K‖ ≤ 2 D ‖p‖_∞`, where `K` is the hypercube adjacency matrix and `P = diag(p)`. -/
private theorem abs_bilinear_commutator_le {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ x, |p x| ≤ M)
    (u v : BitString n → ℝ) (hu : ∑ x, u x ^ 2 = 1) (hv : ∑ x, v x ^ 2 = 1) :
    |∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
        (p (Function.update x j (!x j)) - p x)| ≤ 2 * (D : ℝ) * M := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · -- Degree 0: `p` is constant, so `p (update x j (!x j)) - p x = 0`.
    have hconst : ∀ x y, p x = p y := fun x y => by
      rw [← sum_fourierCoeff_mul_chi p x, ← sum_fourierCoeff_mul_chi p y]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases Finset.eq_empty_or_nonempty S with rfl | hne
      · simp
      · rw [fourierCoeff_eq_zero_of_mem_lowDegree hp (Finset.card_pos.mpr hne)]
        simp
    have h0 (x : BitString n) (j : Fin n) : p (Function.update x j (!x j)) - p x = 0 :=
      sub_eq_zero.mpr (hconst _ _)
    simp [h0]
  · let P : Matrix (BitString n) (BitString n) ℂ := Matrix.diagonal fun x => (p x : ℂ)
    have hP_exp : P = ∑ S : Finset (Fin n), (fourierCoeff p S : ℂ) • chiMat S := by
      ext x y
      simp only [P, Matrix.sum_apply, Matrix.smul_apply, chiMat, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have := (sum_fourierCoeff_mul_chi p x).symm
        exact_mod_cast this
      · simp [hxy]
    -- Apply the Riesz rotation identity to `P`.
    have hriesz_P :
        (Complex.I / 2) • (cubeAdjMat n * P - P * cubeAdjMat n) =
          ∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
            (fullRotMat n (rieszAngle D m / 2) * P * (fullRotMat n (rieszAngle D m / 2))ᴴ) := by
      rw [hP_exp]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S.card ≤ D
      · rw [smul_comm (Complex.I / 2), sum_rieszWeight_conj_chiMat hD hS |> Eq.symm,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_comm]
      · have h0 : fourierCoeff p S = 0 := fourierCoeff_eq_zero_of_mem_lowDegree hp (not_le.mp hS)
        simp [h0]
    -- Bound each rotated bilinear form `|⟨u, V(θ) P V(θ)ᴴ v⟩| ≤ M` via the L2 operator norm.
    have hrot_le (θ : ℝ) :
        ‖∑ x, ∑ y, (u x : ℂ) * (fullRotMat n θ * P * (fullRotMat n θ)ᴴ) x y * (v y : ℂ)‖ ≤ M := by
      let A : Matrix (BitString n) (BitString n) ℂ :=
        fullRotMat n θ * P * (fullRotMat n θ)ᴴ
      let uE : EuclideanSpace ℂ (BitString n) := WithLp.toLp 2 fun x => (u x : ℂ)
      let vE : EuclideanSpace ℂ (BitString n) := WithLp.toLp 2 fun y => (v y : ℂ)
      have hnorm_vec (z : BitString n → ℝ) (hz : ∑ x, z x ^ 2 = 1) :
          ‖(WithLp.toLp 2 fun x => (z x : ℂ) : EuclideanSpace ℂ (BitString n))‖ = 1 := by
        have hsq :
            ‖(WithLp.toLp 2 fun x => (z x : ℂ) : EuclideanSpace ℂ (BitString n))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hz
        nlinarith [norm_nonneg (WithLp.toLp 2 fun x => (z x : ℂ) : EuclideanSpace ℂ (BitString n))]
      have hinner :
          (∑ x, ∑ y, (u x : ℂ) * A x y * (v y : ℂ)) =
            inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hmul (x : BitString n) :
            (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE).ofLp x = ∑ y, A x y * (v y : ℂ) := rfl
        simp only [dotProduct, hmul, uE, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hU_mem : fullRotMat n θ ∈ unitary (Matrix (BitString n) (BitString n) ℂ) :=
        ⟨fullRotMat_conjTranspose_mul n θ, fullRotMat_mul_conjTranspose n θ⟩
      have hA_norm : ‖A‖ ≤ M := by
        have hconj : ‖A‖ = ‖P‖ := by
          change ‖(⟨fullRotMat n θ, hU_mem⟩ : unitary _) * P *
              (star (⟨fullRotMat n θ, hU_mem⟩ : unitary _))‖ = ‖P‖
          rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
        rw [hconj, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg hM).mpr fun x => by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hpM x
      rw [hinner]
      calc ‖inner ℂ uE (Matrix.toEuclideanCLM (𝕜 := ℂ) A vE)‖
          ≤ ‖uE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vE‖ := norm_inner_le_norm _ _
        _ ≤ ‖uE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖vE‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖A‖ := by
            rw [hnorm_vec u hu, hnorm_vec v hv, one_mul, mul_one]
            rfl
        _ ≤ M := hA_norm
    -- Compute the LHS bilinear form of `K P - P K`.
    have hlhs :
        (∑ x, ∑ y, (u x : ℂ) * (cubeAdjMat n * P - P * cubeAdjMat n) x y * (v y : ℂ)) =
          ((∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
            (p (Function.update x j (!x j)) - p x) : ℝ) : ℂ) := by
      have hentry (x y : BitString n) :
          (cubeAdjMat n * P - P * cubeAdjMat n) x y =
            (∑ j : Fin n, if y = Function.update x j (!x j) then (1 : ℂ) else 0) *
              ((p y : ℂ) - (p x : ℂ)) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, P, Matrix.diagonal_apply, mul_ite, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          cubeAdjMat, Matrix.sum_apply, flipMat_apply]
        ring
      simp_rw [hentry]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    -- Apply `hriesz_P` inside the bilinear form.
    have hform :
        (Complex.I / 2) *
          (∑ x, ∑ y, (u x : ℂ) * (cubeAdjMat n * P - P * cubeAdjMat n) x y * (v y : ℂ)) =
        ∑ m : Fin (2 * D), (rieszWeight D m : ℂ) *
          (∑ x, ∑ y, (u x : ℂ) *
            (fullRotMat n (rieszAngle D m / 2) * P * (fullRotMat n (rieszAngle D m / 2))ᴴ) x y *
            (v y : ℂ)) := by
      have h1 : ∀ x y, ((Complex.I / 2) • (cubeAdjMat n * P - P * cubeAdjMat n)) x y =
          (∑ m : Fin (2 * D), (rieszWeight D m : ℂ) •
            (fullRotMat n (rieszAngle D m / 2) * P * (fullRotMat n (rieszAngle D m / 2))ᴴ)) x y :=
        fun x y => congrFun (congrFun hriesz_P x) y
      calc (Complex.I / 2) *
            (∑ x, ∑ y, (u x : ℂ) * (cubeAdjMat n * P - P * cubeAdjMat n) x y * (v y : ℂ))
          = ∑ x, ∑ y, (u x : ℂ) * ((Complex.I / 2) • (cubeAdjMat n * P - P * cubeAdjMat n)) x y *
              (v y : ℂ) := by
            simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x, ∑ y, (u x : ℂ) *
              (∑ m : Fin (2 * D), (rieszWeight D m : ℂ) *
                (fullRotMat n (rieszAngle D m / 2) * P *
                  (fullRotMat n (rieszAngle D m / 2))ᴴ) x y) *
              (v y : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [h1 x y]
            simp [Matrix.sum_apply, Matrix.smul_apply]
        _ = _ := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => enter [2, x]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hnorm := congrArg (‖·‖) hform
    rw [hlhs, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at hnorm
    have hbound :
        (1 / 2 : ℝ) * |∑ x : BitString n, ∑ j : Fin n, u x * v (Function.update x j (!x j)) *
          (p (Function.update x j (!x j)) - p x)| ≤ (D : ℝ) * M := by
      rw [hnorm]
      calc ‖∑ m : Fin (2 * D), (rieszWeight D m : ℂ) *
              (∑ x, ∑ y, (u x : ℂ) *
                (fullRotMat n (rieszAngle D m / 2) * P *
                  (fullRotMat n (rieszAngle D m / 2))ᴴ) x y *
                (v y : ℂ))‖
          ≤ ∑ m : Fin (2 * D), ‖(rieszWeight D m : ℂ) *
              (∑ x, ∑ y, (u x : ℂ) *
                (fullRotMat n (rieszAngle D m / 2) * P *
                  (fullRotMat n (rieszAngle D m / 2))ᴴ) x y *
                (v y : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin (2 * D), |rieszWeight D m| * M := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hrot_le (rieszAngle D m / 2)) (abs_nonneg _)
        _ = (∑ m : Fin (2 * D), |rieszWeight D m|) * M := (Finset.sum_mul _ _ _).symm
        _ = (D : ℝ) * M := by rw [sum_abs_rieszWeight hD]
    linarith


/-- Spectral sensitivity is bounded linearly by approximate degree: for any Boolean function
`f : BooleanFunction n` and error budget `ε : ℝ≥0` with `(ε : ℝ) < 1 / 2`,
`λ(f) ≤ ((1 + 2 ε) / (1 - 2 ε)) · adeg_ε(f)`. -/
theorem spectralSensitivity_le_approxDegree {n : ℕ} (f : BooleanFunction n)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    BitString.spectralSensitivity f ≤
      ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) *
        (Cslib.QueryComplexity.approxDegree ε f : ℝ) := by
  set D := Cslib.QueryComplexity.approxDegree ε f
  set δ : ℝ := 2 * (ε : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := by simp only [δ]; linarith
  obtain ⟨p₀, hp₀, hp₀f⟩ :=
    Cslib.QueryComplexity.exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  let p : BitString n → ℝ := fun x => 1 - 2 * p₀ x
  have hp : p ∈ lowDegree ℝ (Fin n) D := by
    have heq : p = (fun _ => (1 : ℝ)) - (2 : ℝ) • p₀ := by funext x; simp [p]
    rw [heq]
    exact Submodule.sub_mem _ (const_mem_lowDegree D 1) (Submodule.smul_mem _ _ hp₀)
  have hpf : ∀ x : BitString n, |signVal (f x) - p x| ≤ δ := by
    intro x
    have hx := hp₀f x
    rw [signVal_eq_one_sub_two_mul_bitVal]
    have hrew : (1 - 2 * bitVal ℝ (f x)) - p x = 2 * (p₀ x - bitVal ℝ (f x)) := by
      simp only [p]; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [δ]; linarith
  have hpM (x : BitString n) : |p x| ≤ 1 + δ := by
    have h1 := abs_le.mp (hpf x)
    cases hx : f x
    · simp only [hx, signVal_false] at h1
      rw [abs_le]; constructor <;> linarith
    · simp only [hx, signVal_true] at h1
      rw [abs_le]; constructor <;> linarith
  have h1e : 0 < 1 - δ := by linarith
  have hK : 0 ≤ ((1 + δ) / (1 - δ)) * (D : ℝ) := by positivity
  refine BitString.spectralSensitivity_le_of_forall_sum_le hK fun u w hu0 hw0 hu1 hw1 => ?_
  -- Shared fiber restriction `z ↦ if f x = b then z x else 0` and unit-norm helpers.
  let fiber (z : BitString n → ℝ) (b : Bool) (x : BitString n) : ℝ := if f x = b then z x else 0
  have hfiber_nonneg (z : BitString n → ℝ) (hz : ∀ x, 0 ≤ z x) (b : Bool) (x : BitString n) :
      0 ≤ fiber z b x := by
    dsimp only [fiber]; split_ifs <;> [exact hz x; exact le_rfl]
  have hfiber_supp (z : BitString n → ℝ) (b : Bool) (x : BitString n) (hx : fiber z b x ≠ 0) :
      f x = b := by
    dsimp only [fiber] at hx; split_ifs at hx with h <;> [exact h; exact absurd rfl hx]
  have hfiber_sum (z : BitString n → ℝ) (hz : ∑ x, z x ^ 2 = 1) :
      (∑ x, fiber z false x ^ 2) + (∑ x, fiber z true x ^ 2) = 1 := by
    rw [← Finset.sum_add_distrib, ← hz]
    refine Finset.sum_congr rfl fun x _ => by cases h : f x <;> simp [fiber, h]
  have hzero_of_sqrt (g : BitString n → ℝ) (hg : √(∑ x, g x ^ 2) = 0) : ∀ x, g x = 0 := fun x => by
    have hsq0 : ∑ y, g y ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun y _ => sq_nonneg (g y))).mp hg
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp hsq0 x (Finset.mem_univ x))
  have hunit_of_sqrt (g : BitString n → ℝ) (hg : 0 < √(∑ x, g x ^ 2)) :
      ∑ x, (g x / √(∑ y, g y ^ 2)) ^ 2 = 1 := by
    simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpos : 0 < ∑ x, g x ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ x, g x ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [h0, Real.sqrt_zero] at hg; exact lt_irrefl _ hg
    exact div_self hpos.ne'
  let u₀ := fiber u false
  let u₁ := fiber u true
  let w₀ := fiber w false
  let w₁ := fiber w true
  have hcross (a b : BitString n → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
      (hsupp : ∀ x, a x ≠ 0 → f x = false) (hsupp' : ∀ y, b y ≠ 0 → f y = true) :
      ∑ x, ∑ j ∈ BitString.sensitiveCoords f x, a x * b (Function.update x j (!x j)) ≤
        ((1 + δ) / (1 - δ)) * (D : ℝ) * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) := by
    set na := √(∑ x, a x ^ 2)
    set nb := √(∑ y, b y ^ 2)
    rcases (Real.sqrt_nonneg (∑ x, a x ^ 2)).eq_or_lt with hna0 | hna
    · simp only [hzero_of_sqrt a hna0.symm, zero_mul, Finset.sum_const_zero]; positivity
    rcases (Real.sqrt_nonneg (∑ y, b y ^ 2)).eq_or_lt with hnb0 | hnb
    · simp only [hzero_of_sqrt b hnb0.symm, mul_zero, Finset.sum_const_zero]; positivity
    have hcomm := abs_bilinear_commutator_le hp (by linarith) hpM
      (fun x => a x / na) (fun y => b y / nb) (hunit_of_sqrt a hna) (hunit_of_sqrt b hnb)
    -- If `a x ≠ 0` and `b (x^{⊕ j}) ≠ 0`, then `j` is sensitive and `p x - p(x^{⊕j}) ≥ 2(1 - δ)`.
    have hlow :
        2 * (1 - δ) * (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
            (a x / na) * (b (Function.update x j (!x j)) / nb)) ≤
          -(∑ x : BitString n, ∑ j : Fin n,
            (a x / na) * (b (Function.update x j (!x j)) / nb) *
              (p (Function.update x j (!x j)) - p x)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      have hfilt : (∑ j ∈ BitString.sensitiveCoords f x,
          2 * (1 - δ) * ((a x / na) * (b (Function.update x j (!x j)) / nb))) =
          ∑ j : Fin n,
            if BitString.IsSensitiveCoord f x j then
              2 * (1 - δ) * ((a x / na) * (b (Function.update x j (!x j)) / nb))
            else 0 := by
        simp [BitString.sensitiveCoords, Finset.sum_filter]
      rw [hfilt]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hax : a x = 0
      · simp [hax]
      by_cases hby : b (Function.update x j (!x j)) = 0
      · simp [hby]
      have hfx : f x = false := hsupp x hax
      have hfy : f (Function.update x j (!x j)) = true := hsupp' _ hby
      have hsens : BitString.IsSensitiveCoord f x j := by
        simp [BitString.IsSensitiveCoord, hfx, hfy]
      have hpx : 1 - δ ≤ p x := by
        have := (abs_le.mp (hpf x)).2
        simp [hfx] at this; linarith
      have hpy : p (Function.update x j (!x j)) ≤ -1 + δ := by
        have := (abs_le.mp (hpf (Function.update x j (!x j)))).1
        simp [hfy] at this; linarith
      have hprod_nn : 0 ≤ (a x / na) * (b (Function.update x j (!x j)) / nb) :=
        mul_nonneg (div_nonneg (ha x) hna.le) (div_nonneg (hb _) hnb.le)
      simp only [hsens, ↓reduceIte]
      nlinarith
    have hbound1 :
        2 * (1 - δ) * (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
            (a x / na) * (b (Function.update x j (!x j)) / nb)) ≤ 2 * (D : ℝ) * (1 + δ) :=
      hlow.trans ((neg_le_abs _).trans hcomm)
    have hfactor :
        (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
          (a x / na) * (b (Function.update x j (!x j)) / nb)) =
        (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, a x * b (Function.update x j (!x j))) /
          (na * nb) := by
      simp_rw [div_mul_div_comm, ← Finset.sum_div]
    rw [hfactor] at hbound1
    have hnab : 0 < na * nb := mul_pos hna hnb
    have hdiv :
        (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, a x * b (Function.update x j (!x j))) /
          (na * nb) ≤ ((1 + δ) / (1 - δ)) * (D : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1e]
      linarith
    have hfin := (div_le_iff₀ hnab).mp hdiv
    linarith
  -- Apply `hcross` to `(u₀, w₁)` and `(w₀, u₁)`.
  have h1 := hcross u₀ w₁ (hfiber_nonneg u hu0 false) (hfiber_nonneg w hw0 true)
    (hfiber_supp u false) (hfiber_supp w true)
  have h2 := hcross w₀ u₁ (hfiber_nonneg w hw0 false) (hfiber_nonneg u hu0 true)
    (hfiber_supp w false) (hfiber_supp u true)
  -- Relate the sum for `(u, w)` to `(u₀, w₁)` plus `(w₀, u₁)`.
  have hsplit :
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, u x * w (Function.update x j (!x j))) =
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, u₀ x * w₁ (Function.update x j (!x j))) +
      (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, w₀ x * u₁ (Function.update x j (!x j))) := by
    have hsym : (∑ x, ∑ j ∈ BitString.sensitiveCoords f x,
          w₀ x * u₁ (Function.update x j (!x j))) =
        ∑ x, ∑ j ∈ BitString.sensitiveCoords f x, u₁ x * w₀ (Function.update x j (!x j)) := by
      have h' := BitString.sum_sum_sensitiveCoords_update f
        (fun j y => u₁ (Function.update y j (!y j)) * w₀ y)
      simp only [Function.update_self, Bool.not_not, Function.update_idem,
        Function.update_eq_self] at h'
      rw [h']
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsens : f (Function.update x j (!x j)) ≠ f x := (BitString.mem_sensitiveCoords.mp hj)
    cases hfx : f x <;> cases hfy : f (Function.update x j (!x j)) <;>
      simp [u₀, u₁, w₀, w₁, fiber, hfx, hfy] at hsens ⊢
  -- Combine via Cauchy–Schwarz on `√(‖u₀‖²)` and `√(‖u₁‖²)`.
  have hu_sum : (∑ x, u₀ x ^ 2) + (∑ x, u₁ x ^ 2) = 1 := hfiber_sum u hu1
  have hw_sum : (∑ x, w₀ x ^ 2) + (∑ x, w₁ x ^ 2) = 1 := hfiber_sum w hw1
  have hcs : √(∑ x, u₀ x ^ 2) * √(∑ y, w₁ y ^ 2) + √(∑ x, w₀ x ^ 2) * √(∑ y, u₁ y ^ 2) ≤ 1 := by
    have hnn1 : 0 ≤ ∑ x, u₀ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ x, u₁ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∑ x, w₀ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn4 : 0 ≤ ∑ x, w₁ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ham1 : 2 * (√(∑ x, u₀ x ^ 2) * √(∑ y, w₁ y ^ 2)) ≤ (∑ x, u₀ x ^ 2) + (∑ y, w₁ y ^ 2) := by
      have := sq_nonneg (√(∑ x, u₀ x ^ 2) - √(∑ y, w₁ y ^ 2))
      nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn4]
    have ham2 : 2 * (√(∑ x, w₀ x ^ 2) * √(∑ y, u₁ y ^ 2)) ≤ (∑ x, w₀ x ^ 2) + (∑ y, u₁ y ^ 2) := by
      have := sq_nonneg (√(∑ x, w₀ x ^ 2) - √(∑ y, u₁ y ^ 2))
      nlinarith [Real.sq_sqrt hnn3, Real.sq_sqrt hnn2]
    linarith
  rw [hsplit]
  calc (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, u₀ x * w₁ (Function.update x j (!x j))) +
        (∑ x, ∑ j ∈ BitString.sensitiveCoords f x, w₀ x * u₁ (Function.update x j (!x j)))
      ≤ ((1 + δ) / (1 - δ)) * (D : ℝ) * √(∑ x, u₀ x ^ 2) * √(∑ y, w₁ y ^ 2) +
        ((1 + δ) / (1 - δ)) * (D : ℝ) * √(∑ x, w₀ x ^ 2) * √(∑ y, u₁ y ^ 2) := add_le_add h1 h2
    _ = ((1 + δ) / (1 - δ)) * (D : ℝ) *
        (√(∑ x, u₀ x ^ 2) * √(∑ y, w₁ y ^ 2) + √(∑ x, w₀ x ^ 2) * √(∑ y, u₁ y ^ 2)) := by ring
    _ ≤ ((1 + δ) / (1 - δ)) * (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hcs hK
    _ = ((1 + δ) / (1 - δ)) * (D : ℝ) := mul_one _


/-- Quadratic upper bound on exact degree in terms of approximate degree: for any Boolean function
`f : BooleanFunction n` and error budget `ε : ℝ≥0` with `(ε : ℝ) < 1 / 2`,
`deg(f) ≤ ((1 + 2 ε) / (1 - 2 ε))² · adeg_ε(f)²`. -/
theorem degree_le_approxDegree_sq {n : ℕ} (f : BooleanFunction n)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (Cslib.QueryComplexity.degree f : ℝ) ≤
      ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) ^ 2 *
        (Cslib.QueryComplexity.approxDegree ε f : ℝ) ^ 2 := by
  have h1 := Cslib.QueryComplexity.degree_le_spectralSensitivity_sq f
  have h2 := spectralSensitivity_le_approxDegree f hε
  calc (Cslib.QueryComplexity.degree f : ℝ)
      ≤ BitString.spectralSensitivity f ^ 2 := h1
    _ ≤ (((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) *
          (Cslib.QueryComplexity.approxDegree ε f : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (BitString.spectralSensitivity_nonneg f) h2 2
    _ = ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) ^ 2 *
          (Cslib.QueryComplexity.approxDegree ε f : ℝ) ^ 2 := by ring

/-- Concrete constant-error specialization: for every Boolean function `f : BooleanFunction n`,
`deg(f) ≤ 4 · adeg_{1/6}(f)²` (corresponding to `η = 2ε / (1 + 2ε) = 1/4` in the normalized
signed convention of [AaronsonBenDavidKothariRaoTal2021], §4.3). -/
theorem degree_le_four_mul_approxDegree_sq {n : ℕ} (f : BooleanFunction n) :
    Cslib.QueryComplexity.degree f ≤
      4 * Cslib.QueryComplexity.approxDegree (1 / 6 : ℝ≥0) f ^ 2 := by
  have h := degree_le_approxDegree_sq f (ε := (1 / 6 : ℝ≥0)) (by norm_num)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  have hreal : (Cslib.QueryComplexity.degree f : ℝ) ≤
      4 * (Cslib.QueryComplexity.approxDegree (1 / 6 : ℝ≥0) f : ℝ) ^ 2 := by linarith
  exact_mod_cast hreal

end HypercubeCommutator

end Cslib.QueryComplexity
