/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/Matrix/SchurStable.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz
public import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Schur-stable matrices and the Stein inequality

A real square matrix `Φ` is *Schur stable* (`Cslib.ForMathlib.Matrix.IsSchurStable`) when every
complex eigenvalue of `Φ`, i.e. every point of the spectrum of `Φ` read over `ℂ`, has modulus less
than `1`. This is the discrete-time counterpart of `Cslib.ForMathlib.Matrix.IsHurwitz`: the
recursion `x (k + 1) = Φ x k` is exponentially stable exactly when `Φ` is Schur stable. This module
proves the quadratic (*Stein*, or discrete Lyapunov) characterization, for every `Φ`,
diagonalizable or not.

* **Energy decay.** If `ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, the energy `V x = xᵀ P x` satisfies
  `V (Φ x) ≤ ρ ^ 2 V x`, hence `V (Φ ^ k x) ≤ ρ ^ (2 k) V x`
  (`Matrix.dotProduct_mulVec_pow_le`). No definiteness of `P` is needed, and the same bound holds
  along a time-varying recursion `x (k + 1) = Φ k x k` whose matrices all satisfy the inequality
  (`Matrix.dotProduct_mulVec_le_of_forall`).
* **Decay, spectrum and spectral radius.** With `P ≻ 0` and `ρ ≥ 0` this gives
  `‖x k‖ ≤ C ρ ^ k ‖x 0‖` in the Euclidean norm, for a constant `C` that depends only on `P`
  (`Matrix.exists_norm_le_pow_of_posDef`), and every eigenvalue `μ` of `Φ` over `ℂ` has
  `‖μ‖ ≤ ρ` (`Matrix.norm_le_of_posSemidef_stein`), so the spectral radius is at most `ρ`
  (`Matrix.spectralRadius_le_of_posSemidef_stein`).
* **The strict inequality.** If `P ≻ 0` and `P - Φᵀ * P * Φ ≻ 0`, some rate `ρ < 1` satisfies the
  inequality above (`Matrix.exists_lt_one_posSemidef_stein`), so `Φ` is Schur stable and decays
  geometrically. Conversely a Schur-stable `Φ` has such a `P`
  (`Matrix.isSchurStable_iff_exists_posDef`), and a rational one has a rational `P`
  (`Cslib.ForMathlib.Matrix.IsSchurStable.exists_posDef_stein_of_map_ratCast`).
* **Polytopes and segments.** With `P ⪰ 0`, the set of `Φ` with `c • P - Φᵀ * P * Φ ⪰ 0` is
  convex (`Matrix.posSemidef_stein_of_mem_convexHull`), so checking the vertices of a polytope
  suffices. For an indefinite `P` the same holds on a segment `[Φ₀, Φ₁]` with
  `(Φ₀ - Φ₁)ᵀ * P * (Φ₀ - Φ₁) ⪰ 0` (`Matrix.posSemidef_stein_of_mem_segment`).
* **Jury conditions.** A Schur-stable `Φ` has `det (1 + Φ) > 0` and `det (1 - Φ) > 0`, the
  conditions `(-1) ^ n D (-1) > 0` and `D (1) > 0` on its characteristic polynomial
  (`Cslib.ForMathlib.Matrix.IsSchurStable.det_one_add_pos`,
  `Cslib.ForMathlib.Matrix.IsSchurStable.det_one_sub_pos`), and a `2 × 2`
  matrix is Schur stable exactly when `|det Φ| < 1` and `|tr Φ| < 1 + det Φ`
  (`Matrix.isSchurStable_fin_two_iff`).
* **Instability.** If `P` is indefinite, `x₀ᵀ P x₀ < 0` and `μ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then
  `-(Φ ^ k x₀)ᵀ P (Φ ^ k x₀) ≥ μ ^ (2 k) (-(x₀ᵀ P x₀))`, so
  `‖Φ ^ k x₀‖ ≥ √(-(x₀ᵀ P x₀) / ‖P‖) μ ^ k` (`Matrix.sqrt_mul_pow_le_norm_pow_mulVec`), and for
  `μ > 0` some eigenvalue has modulus at least `μ`
  (`Matrix.exists_mem_spectrum_le_norm_of_posSemidef_stein`); with `μ ≥ 1`, `Φ` is not Schur
  stable.

## Proof route

*Eigenvalues.* For an eigenvector `v = a + i b` of `Φ` over `ℂ` with eigenvalue `μ`, the real
vectors `a` and `b` satisfy `Φ a = re μ a - im μ b` and `Φ b = im μ a + re μ b`, so
`V (Φ a) + V (Φ b) = ‖μ‖ ^ 2 (V a + V b)` for any `P`, and `V a + V b > 0` when `P ≻ 0`.

*Completeness, through the Cayley transform.* If `Φ` is Schur stable, `-1` is not an eigenvalue,
so `Φ + 1` is invertible, and `A = (Φ - 1) (Φ + 1)⁻¹` is Hurwitz: an eigenvalue `λ` of `A` gives
the eigenvalue `(1 + λ) / (1 - λ)` of `Φ`, of modulus less than `1` exactly when `re λ < 0`. The
solution `P ≻ 0` of `Aᵀ P + P A = -1`
(`Cslib.ForMathlib.Matrix.IsHurwitz.existsUnique_posDef_lyapunov_eq`, and
`Cslib.ForMathlib.Matrix.IsHurwitz.exists_lyapunov_eq_of_map_ratCast` for a rational `Φ`) then
satisfies `P - Φᵀ P Φ = (Φ + 1)ᵀ (Φ + 1) / 2 ≻ 0` (`Matrix.stein_eq_of_lyapunov_eq_cayley`). So
no theory of the discrete Stein equation is needed beyond the continuous one.

*Instability.* If every eigenvalue had modulus less than `μ`, then `μ⁻¹ Φ` would be Schur stable
and decay to `0`, while the energy bound keeps `‖(μ⁻¹ Φ) ^ k x₀‖` away from `0`.

## Main definitions

* `Cslib.ForMathlib.Matrix.IsSchurStable`: every eigenvalue of the real matrix `Φ` over `ℂ` has
  modulus `< 1`.

## Main results

* `Matrix.dotProduct_mulVec_pow_le`, `Matrix.dotProduct_mulVec_le_of_forall`
* `Matrix.exists_norm_le_pow_of_posDef`, `Matrix.norm_le_of_posSemidef_stein`,
  `Matrix.spectralRadius_le_of_posSemidef_stein`
* `Matrix.exists_lt_one_posSemidef_stein`, `Matrix.isSchurStable_of_posDef_stein`,
  `Matrix.isSchurStable_iff_exists_posDef`,
  `Cslib.ForMathlib.Matrix.IsSchurStable.exists_posDef_stein_of_map_ratCast`,
  `Cslib.ForMathlib.Matrix.IsSchurStable.exists_norm_le_pow`,
  `Cslib.ForMathlib.Matrix.IsSchurStable.spectralRadius_lt_one`
* `Matrix.posSemidef_stein_of_mem_segment`, `Matrix.posSemidef_stein_of_mem_convexHull`
* `Cslib.ForMathlib.Matrix.IsSchurStable.det_one_add_pos`,
  `Cslib.ForMathlib.Matrix.IsSchurStable.det_one_sub_pos`,
  `Matrix.isSchurStable_fin_two_iff`
* `Matrix.sqrt_mul_pow_le_norm_pow_mulVec`,
  `Matrix.exists_mem_spectrum_le_norm_of_posSemidef_stein`,
  `Matrix.not_isSchurStable_of_posSemidef_stein`
-/

public section

open Filter Set Topology

namespace Cslib.ForMathlib.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix is **Schur stable** when every eigenvalue over `ℂ`, i.e. every point of
the spectrum of `Φ` read as a complex matrix, has modulus less than `1`. Repeated and defective
eigenvalues are allowed. -/
@[expose] def IsSchurStable (Φ : _root_.Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ < 1

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix (IsHurwitz IsSchurStable)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Energy bounds -/

omit [DecidableEq n] in
/-- **One step of the Stein inequality.** If `c • P - Φᵀ * P * Φ ⪰ 0`, then
`V (Φ x) ≤ c V x` for the energy `V x = xᵀ P x`. `P` need not be definite. -/
theorem dotProduct_mulVec_le_of_posSemidef_stein {Φ P : Matrix n n ℝ} {c : ℝ}
    (h : (c • P - Φᵀ * P * Φ).PosSemidef) (x : n → ℝ) :
    (Φ *ᵥ x) ⬝ᵥ P *ᵥ (Φ *ᵥ x) ≤ c * (x ⬝ᵥ P *ᵥ x) := by
  have h0 := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Cslib.ForMathlib.Matrix.dotProduct_transpose_mul_mul_mulVec] at h0
  linarith

omit [DecidableEq n] in
/-- **Energy decay along a time-varying recursion.** If every matrix `Φ k` satisfies
`ρ ^ 2 • P - (Φ k)ᵀ * P * Φ k ⪰ 0` and `x (k + 1) = Φ k x k`, then
`V (x k) ≤ ρ ^ (2 k) V (x 0)` for the energy `V x = xᵀ P x`. `P` need not be definite. -/
theorem dotProduct_mulVec_le_of_forall {P : Matrix n n ℝ} {ρ : ℝ} {Φ : ℕ → Matrix n n ℝ}
    (hΦ : ∀ k, (ρ ^ 2 • P - (Φ k)ᵀ * P * Φ k).PosSemidef) {x : ℕ → n → ℝ}
    (hx : ∀ k, x (k + 1) = Φ k *ᵥ x k) (k : ℕ) :
    x k ⬝ᵥ P *ᵥ x k ≤ ρ ^ (2 * k) * (x 0 ⬝ᵥ P *ᵥ x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx]
    calc _ ≤ ρ ^ 2 * (x k ⬝ᵥ P *ᵥ x k) := dotProduct_mulVec_le_of_posSemidef_stein (hΦ k) _
      _ ≤ ρ ^ 2 * (ρ ^ (2 * k) * (x 0 ⬝ᵥ P *ᵥ x 0)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      _ = _ := by ring

/-- `x (k + 1) = Φ x k` for the powers `x k = Φ ^ k *ᵥ x₀`. -/
private theorem pow_succ_mulVec (Φ : Matrix n n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    Φ ^ (k + 1) *ᵥ x₀ = Φ *ᵥ (Φ ^ k *ᵥ x₀) := by
  rw [pow_succ', mulVec_mulVec]

/-- **Energy decay of the powers.** If `ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then
`V (Φ ^ k x) ≤ ρ ^ (2 k) V x` for the energy `V x = xᵀ P x`. `P` need not be definite. -/
theorem dotProduct_mulVec_pow_le {Φ P : Matrix n n ℝ} {ρ : ℝ}
    (h : (ρ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) (x : n → ℝ) (k : ℕ) :
    (Φ ^ k *ᵥ x) ⬝ᵥ P *ᵥ (Φ ^ k *ᵥ x) ≤ ρ ^ (2 * k) * (x ⬝ᵥ P *ᵥ x) := by
  simpa using dotProduct_mulVec_le_of_forall (Φ := fun _ => Φ) (fun _ => h)
    (x := fun k => Φ ^ k *ᵥ x) (fun k => pow_succ_mulVec Φ x k) k

/-! ### Coercivity of quadratic forms -/

omit [DecidableEq n] in
/-- An upper coercivity constant: `xᵀ P x ≤ M (x ⬝ᵥ x)` for some `M > 0`. -/
private theorem exists_pos_dotProduct_mulVec_le_mul (P : Matrix n n ℝ) :
    ∃ M > 0, ∀ y : n → ℝ, y ⬝ᵥ P *ᵥ y ≤ M * (y ⬝ᵥ y) := by
  classical
  exact ⟨‖toEuclideanCLM (𝕜 := ℝ) P‖ + 1, by positivity, fun y =>
    (le_abs_self _).trans <| (abs_quad_le_opNorm_mul_dotProduct P y).trans <|
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by rw [← norm_toLp_sq]; positivity)⟩

omit [DecidableEq n] in
/-- A positive definite matrix is coercive: `m (x ⬝ᵥ x) ≤ xᵀ P x` for some `m > 0`. -/
private theorem exists_pos_mul_dotProduct_self_le {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ m > 0, ∀ x : n → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ P *ᵥ x := by
  simpa only [RCLike.re_to_real, star_trivial] using hP.exists_pos_mul_re_dotProduct_self_le

/-! ### Decay, spectrum and spectral radius -/

omit [DecidableEq n] in
/-- **Geometric decay.** For `P ≻ 0` there is a constant `C` such that every time-varying
recursion `x (k + 1) = Φ k x k` whose matrices satisfy `ρ ^ 2 • P - (Φ k)ᵀ * P * Φ k ⪰ 0`, for a
rate `ρ ≥ 0`, decays as `‖x k‖ ≤ C ρ ^ k ‖x 0‖` in the Euclidean norm. The constant is
`√(M / m)` for coercivity constants `m (x ⬝ᵥ x) ≤ xᵀ P x ≤ M (x ⬝ᵥ x)`. -/
theorem exists_norm_le_pow_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ C : ℝ, ∀ (ρ : ℝ) (Φ : ℕ → Matrix n n ℝ) (x : ℕ → n → ℝ), 0 ≤ ρ →
      (∀ k, (ρ ^ 2 • P - (Φ k)ᵀ * P * Φ k).PosSemidef) → (∀ k, x (k + 1) = Φ k *ᵥ x k) →
      ∀ k, ‖WithLp.toLp 2 (x k)‖ ≤ C * ρ ^ k * ‖WithLp.toLp 2 (x 0)‖ := by
  classical
  obtain ⟨m, hm, hlow⟩ := exists_pos_mul_dotProduct_self_le hP
  obtain ⟨M, hM, hup⟩ := exists_pos_dotProduct_mulVec_le_mul P
  refine ⟨Real.sqrt (M / m), fun ρ Φ x hρ hΦ hx k => ?_⟩
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), norm_toLp_sq, norm_toLp_sq, ← pow_mul,
    mul_comm k 2]
  have h1 := hlow (x k)
  have h2 := dotProduct_mulVec_le_of_forall hΦ hx k
  have h3 := hup (x 0)
  have hρk : 0 ≤ ρ ^ (2 * k) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left h3 hρk]

/-- `μ` is an eigenvalue of the square matrix `M` over a field iff some `v ≠ 0` has
`M *ᵥ v = μ • v`. -/
private theorem mem_spectrum_iff_exists_mulVec {K : Type*} [Field K] {M : Matrix n n K} {μ : K} :
    μ ∈ spectrum K M ↔ ∃ v ≠ 0, M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- **The Stein inequality bounds the spectrum.** If `P ≻ 0`, `ρ ≥ 0` and
`ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, every eigenvalue `μ` of `Φ` over `ℂ` has `‖μ‖ ≤ ρ`. -/
theorem norm_le_of_posSemidef_stein {Φ P : Matrix n n ℝ} {ρ : ℝ} (hP : P.PosDef) (hρ : 0 ≤ ρ)
    (h : (ρ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) :
    ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ ρ := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec.1 hμ
  set a : n → ℝ := fun i => (v i).re
  set b : n → ℝ := fun i => (v i).im
  have hcoord : Φ *ᵥ a = μ.re • a - μ.im • b ∧ Φ *ᵥ b = μ.im • a + μ.re • b := by
    constructor <;> funext i <;> have e := congrFun hv i <;>
      simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at e
    · have := congrArg Complex.re e
      simp only [Complex.re_sum, Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at this
      simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
      linarith
    · have := congrArg Complex.im e
      simp only [Complex.im_sum, Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at this
      simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      linarith
  have hE : (Φ *ᵥ a) ⬝ᵥ P *ᵥ (Φ *ᵥ a) + (Φ *ᵥ b) ⬝ᵥ P *ᵥ (Φ *ᵥ b) =
      ‖μ‖ ^ 2 * (a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b) := by
    rw [hcoord.1, hcoord.2, Complex.sq_norm, Complex.normSq_apply]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hS : 0 < a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b := by
    have ha := hP.posSemidef.dotProduct_mulVec_nonneg a
    have hb := hP.posSemidef.dotProduct_mulVec_nonneg b
    simp only [star_trivial] at ha hb
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := fun hb => hv0 (funext fun i => Complex.ext
        (by simpa [a] using congrFun ha0 i) (by simpa [b] using congrFun hb i))
      have := hP.dotProduct_mulVec_pos hb0
      simp only [star_trivial] at this
      linarith
    · simpa only [star_trivial] using add_pos_of_pos_of_nonneg (hP.dotProduct_mulVec_pos ha0) hb
  have hle : ‖μ‖ ^ 2 * (a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b) ≤ ρ ^ 2 * (a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b) := by
    rw [← hE, mul_add]
    exact add_le_add (dotProduct_mulVec_le_of_posSemidef_stein h a)
      (dotProduct_mulVec_le_of_posSemidef_stein h b)
  exact (pow_le_pow_iff_left₀ (norm_nonneg μ) hρ two_ne_zero).1 (le_of_mul_le_mul_right hle hS)

omit [DecidableEq n] in
/-- **The Stein inequality bounds the spectral radius.** If `P ≻ 0`, `ρ ≥ 0` and
`ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, the spectral radius of `Φ` over `ℂ` is at most `ρ`. -/
theorem spectralRadius_le_of_posSemidef_stein {Φ P : Matrix n n ℝ} {ρ : ℝ} (hP : P.PosDef)
    (hρ : 0 ≤ ρ) (h : (ρ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) :
    spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal ρ := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_of_posSemidef_stein hP hρ h μ hμ)

/-- **Schur stability from a rate below `1`.** If `P ≻ 0`, `0 ≤ ρ < 1` and
`ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then `Φ` is Schur stable. -/
theorem isSchurStable_of_posSemidef_stein {Φ P : Matrix n n ℝ} {ρ : ℝ} (hP : P.PosDef)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (h : (ρ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) : IsSchurStable Φ :=
  fun μ hμ => (norm_le_of_posSemidef_stein hP hρ h μ hμ).trans_lt hρ1

omit [DecidableEq n] in
/-- **The strict Stein inequality has a rate below `1`.** If `P ≻ 0` and
`P - Φᵀ * P * Φ ≻ 0`, then `ρ ^ 2 • P - Φᵀ * P * Φ ⪰ 0` for some `0 ≤ ρ < 1`: with
`m (x ⬝ᵥ x) ≤ xᵀ (P - Φᵀ P Φ) x` and `xᵀ P x ≤ M (x ⬝ᵥ x)`, take `ρ ^ 2 = 1 - min (m / M) 1`. -/
theorem exists_lt_one_posSemidef_stein {Φ P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : (P - Φᵀ * P * Φ).PosDef) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ (ρ ^ 2 • P - Φᵀ * P * Φ).PosSemidef := by
  classical
  obtain ⟨m, hm, hlow⟩ := exists_pos_mul_dotProduct_self_le hQ
  obtain ⟨M, hM, hup⟩ := exists_pos_dotProduct_mulVec_le_mul P
  set δ := min (m / M) 1
  have hδ : 0 < δ := lt_min (div_pos hm hM) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨Real.sqrt (1 - δ), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos, one_pow]
    linarith
  rw [Real.sq_sqrt (by linarith)]
  have heq : (1 - δ) • P - Φᵀ * P * Φ = (P - Φᵀ * P * Φ) - δ • P := by module
  rw [heq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hQ.isHermitian.eq,
      hP.isHermitian.eq, star_trivial]) fun x => ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hx := hlow x
  simp only [sub_mulVec, dotProduct_sub] at hx
  have hPx := hup x
  have hP0 : 0 ≤ x ⬝ᵥ P *ᵥ x := by simpa using hP.posSemidef.dotProduct_mulVec_nonneg x
  have hδm : δ * M ≤ m := by
    have := min_le_left (m / M) 1
    rwa [le_div_iff₀ hM] at this
  have hxx : 0 ≤ x ⬝ᵥ x := by rw [← norm_toLp_sq]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hPx hδ.le, mul_le_mul_of_nonneg_right hδm hxx]

/-- **Schur stability from the strict Stein inequality.** If `P ≻ 0` and
`P - Φᵀ * P * Φ ≻ 0`, then `Φ` is Schur stable. -/
theorem isSchurStable_of_posDef_stein {Φ P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : (P - Φᵀ * P * Φ).PosDef) : IsSchurStable Φ :=
  have ⟨_, hρ, hρ1, h⟩ := exists_lt_one_posSemidef_stein hP hQ
  isSchurStable_of_posSemidef_stein hP hρ hρ1 h

/-! ### Completeness, through the Cayley transform -/

/-- A real eigenvector gives a point of the complex spectrum. -/
private theorem ofReal_mem_spectrum_of_mulVec_eq {Φ : Matrix n n ℝ} {v : n → ℝ} {c : ℝ}
    (hv0 : v ≠ 0) (hv : Φ *ᵥ v = c • v) : (c : ℂ) ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)) := by
  refine mem_spectrum_iff_exists_mulVec.2 ⟨fun i => (v i : ℂ), fun h0 => hv0 (funext fun i => by
    simpa using congrFun h0 i), funext fun i => ?_⟩
  have e := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hv i)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul] at e
  simpa only [mulVec, dotProduct, map_apply, Complex.coe_algebraMap, Pi.smul_apply,
    smul_eq_mul] using e

/-- The Cayley transform `(Φ - 1) (Φ + 1)⁻¹` commutes with a field homomorphism applied
entrywise. -/
private theorem mapMatrix_cayley {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (Φ : Matrix n n K) :
    f.mapMatrix ((Φ - 1) * (Φ + 1)⁻¹) = (f.mapMatrix Φ - 1) * (f.mapMatrix Φ + 1)⁻¹ := by
  rw [map_mul, map_sub, map_one]
  simp only [RingHom.mapMatrix_apply]
  rw [Cslib.ForMathlib.Matrix.map_nonsing_inv, ← RingHom.mapMatrix_apply (M := Φ + 1), map_add,
    map_one, RingHom.mapMatrix_apply]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `-1` is not an eigenvalue of a Schur-stable matrix, so `Φ + 1` is invertible. -/
private theorem IsSchurStable.isUnit_det_add_one {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    IsUnit (Φ + 1).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hv' : Φ *ᵥ v = (-1 : ℝ) • v := by
    rw [neg_one_smul]
    rwa [add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg] at hv
  simpa using h _ (ofReal_mem_spectrum_of_mulVec_eq hv0 hv')

/-- **The Cayley transform of a Schur-stable matrix is Hurwitz.** If `Φ` is Schur stable, then
`(Φ - 1) * (Φ + 1)⁻¹` is Hurwitz: an eigenvalue `λ` of it gives the eigenvalue
`(1 + λ) / (1 - λ)` of `Φ`, of modulus less than `1` only when `re λ < 0`. -/
theorem IsSchurStable.isHurwitz_cayley {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    IsHurwitz ((Φ - 1) * (Φ + 1)⁻¹) := by
  intro μ hμ
  set Φc := Φ.map (algebraMap ℝ ℂ)
  have hB : IsUnit (Φc + 1).det := by
    have := (algebraMap ℝ ℂ).isUnit_map h.isUnit_det_add_one
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, _root_.Matrix.map_add _ (map_add _),
      _root_.Matrix.map_one _ (map_zero _) (map_one _)] at this
  have hmap : ((Φ - 1) * (Φ + 1)⁻¹).map (algebraMap ℝ ℂ) = (Φc - 1) * (Φc + 1)⁻¹ :=
    mapMatrix_cayley (algebraMap ℝ ℂ) Φ
  rw [hmap] at hμ
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec.1 hμ
  set w := (Φc + 1)⁻¹ *ᵥ v with hwdef
  have hvw : (Φc + 1) *ᵥ w = v := by rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  have hw0 : w ≠ 0 := fun hw => hv0 (by rw [← hvw, hw, mulVec_zero])
  have heq : (Φc - 1) *ᵥ w = μ • ((Φc + 1) *ᵥ w) := by
    rw [hvw, ← hv, ← mulVec_mulVec]
  simp only [sub_mulVec, add_mulVec, one_mulVec, smul_add] at heq
  have hμ1 : (1 : ℂ) - μ ≠ 0 := by
    intro h1
    rw [← sub_eq_zero.1 h1, one_smul, one_smul] at heq
    apply hw0
    have h2 : (2 : ℂ) • w = 0 := by
      rw [two_smul]
      linear_combination (norm := module) -heq
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hev : Φc *ᵥ w = ((1 + μ) / (1 - μ)) • w := by
    have h3 : (1 - μ) • (Φc *ᵥ w) = (1 + μ) • w := by
      linear_combination (norm := module) heq
    rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hμ1, one_smul]
  have hν := h _ (mem_spectrum_iff_exists_mulVec.2 ⟨w, hw0, hev⟩)
  rw [norm_div, div_lt_one (norm_pos_iff.2 hμ1)] at hν
  have hsq := pow_lt_pow_left₀ hν (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re,
    Complex.sub_im] at hsq
  nlinarith

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix (IsHurwitz IsSchurStable)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Stein equation from the Lyapunov equation of the Cayley transform.** If `Φ + 1` is
invertible and `P` solves `Aᵀ P + P A = -1` for `A = (Φ - 1) (Φ + 1)⁻¹`, then
`P - Φᵀ P Φ = (Φ + 1)ᵀ (Φ + 1) / 2`. -/
theorem stein_eq_of_lyapunov_eq_cayley {K : Type*} [Field K] [NeZero (2 : K)]
    {Φ P : Matrix n n K} (hB : IsUnit (Φ + 1).det)
    (hP : ((Φ - 1) * (Φ + 1)⁻¹)ᵀ * P + P * ((Φ - 1) * (Φ + 1)⁻¹) = -1) :
    P - Φᵀ * P * Φ = (2⁻¹ : K) • ((Φ + 1)ᵀ * (Φ + 1)) := by
  have hAB : (Φ - 1) * (Φ + 1)⁻¹ * (Φ + 1) = Φ - 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]
  have e : (Φ + 1)ᵀ * (((Φ - 1) * (Φ + 1)⁻¹)ᵀ * P + P * ((Φ - 1) * (Φ + 1)⁻¹)) * (Φ + 1) =
      ((Φ - 1) * (Φ + 1)⁻¹ * (Φ + 1))ᵀ * P * (Φ + 1) +
        (Φ + 1)ᵀ * P * ((Φ - 1) * (Φ + 1)⁻¹ * (Φ + 1)) := by
    rw [transpose_mul (_ * _)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hP, hAB] at e
  have h2 : (2 : K) • (P - Φᵀ * P * Φ) = (Φ + 1)ᵀ * (Φ + 1) := by
    simp only [transpose_add, transpose_sub, transpose_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc] at e ⊢
    linear_combination (norm := module) e
  rw [← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A square real matrix with invertible `Φ + 1` gives `(Φ + 1)ᵀ (Φ + 1) / 2 ≻ 0`. -/
private theorem posDef_half_transpose_mul_self {Φ : Matrix n n ℝ} (hB : IsUnit (Φ + 1).det) :
    ((2⁻¹ : ℝ) • ((Φ + 1)ᵀ * (Φ + 1))).PosDef := by
  refine PosDef.smul ?_ (by norm_num)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact PosDef.conjTranspose_mul_self _
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB))

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Completeness of the Stein inequality.** A Schur-stable real matrix `Φ` has `P ≻ 0` with
`P - Φᵀ * P * Φ ≻ 0`: the solution of the Lyapunov equation `Aᵀ P + P A = -1` of the Cayley
transform `A = (Φ - 1) (Φ + 1)⁻¹`. -/
theorem IsSchurStable.exists_posDef {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ (P - Φᵀ * P * Φ).PosDef := by
  obtain ⟨P, ⟨hP, hL⟩, -⟩ := h.isHurwitz_cayley.existsUnique_posDef_lyapunov_eq PosDef.one
  refine ⟨P, hP, ?_⟩
  rw [stein_eq_of_lyapunov_eq_cayley h.isUnit_det_add_one hL]
  exact posDef_half_transpose_mul_self h.isUnit_det_add_one

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix (IsHurwitz IsSchurStable)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Stein characterization of Schur stability.** A real square matrix `Φ` is Schur stable
iff some `P ≻ 0` has `P - Φᵀ * P * Φ ≻ 0`. -/
theorem isSchurStable_iff_exists_posDef {Φ : Matrix n n ℝ} :
    IsSchurStable Φ ↔ ∃ P : Matrix n n ℝ, P.PosDef ∧ (P - Φᵀ * P * Φ).PosDef :=
  ⟨IsSchurStable.exists_posDef, fun ⟨_, hP, hQ⟩ => isSchurStable_of_posDef_stein hP hQ⟩

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Rational data give a rational Stein solution.** If a rational matrix `Φ` is Schur stable
over `ℝ`, some rational `P` has `P ≻ 0` and `P - Φᵀ * P * Φ ≻ 0` over `ℝ`: the rational
solution of the Lyapunov equation of the Cayley transform
(`Cslib.ForMathlib.Matrix.IsHurwitz.exists_lyapunov_eq_of_map_ratCast`). -/
theorem IsSchurStable.exists_posDef_stein_of_map_ratCast {Φ : Matrix n n ℚ}
    (h : IsSchurStable (Φ.map ((↑) : ℚ → ℝ))) :
    ∃ P : Matrix n n ℚ, (P.map ((↑) : ℚ → ℝ)).PosDef ∧
      ((P - Φᵀ * P * Φ).map ((↑) : ℚ → ℝ)).PosDef := by
  set f := Rat.castHom ℝ
  have hmap : ∀ M : Matrix n n ℚ, M.map ((↑) : ℚ → ℝ) = f.mapMatrix M := fun _ => rfl
  have hBℝ := h.isUnit_det_add_one
  have hB : IsUnit (Φ + 1).det := by
    rw [hmap, ← map_one f.mapMatrix, ← map_add, ← RingHom.map_det] at hBℝ
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at hBℝ
  have hA : IsHurwitz (((Φ - 1) * (Φ + 1)⁻¹).map ((↑) : ℚ → ℝ)) := by
    convert h.isHurwitz_cayley using 1
    exact mapMatrix_cayley f Φ
  obtain ⟨P, hP⟩ := hA.exists_lyapunov_eq_of_map_ratCast 1
  have hPℝ := congrArg f.mapMatrix hP
  rw [map_add, map_mul, map_mul, map_neg, map_one] at hPℝ
  simp only [RingHom.mapMatrix_apply] at hPℝ
  rw [transpose_map] at hPℝ
  refine ⟨P, hA.posDef_of_lyapunov_eq PosDef.one hPℝ, ?_⟩
  have e : ((2⁻¹ : ℚ) • ((Φ + 1)ᵀ * (Φ + 1))).map ((↑) : ℚ → ℝ) =
      (2⁻¹ : ℝ) • ((Φ.map ((↑) : ℚ → ℝ) + 1)ᵀ * (Φ.map ((↑) : ℚ → ℝ) + 1)) := by
    rw [_root_.Matrix.map_smul' _ _ _ (fun _ _ => Rat.cast_mul _ _), _root_.Matrix.map_mul_ratCast,
      transpose_map, _root_.Matrix.map_add _ Rat.cast_add,
      _root_.Matrix.map_one _ Rat.cast_zero Rat.cast_one]
    norm_num
  rw [stein_eq_of_lyapunov_eq_cayley hB hP, e]
  exact posDef_half_transpose_mul_self hBℝ

/-- **Geometric decay of a Schur-stable matrix.** If `Φ` is Schur stable, there are `C` and
`0 ≤ ρ < 1` with `‖Φ ^ k x‖ ≤ C ρ ^ k ‖x‖` in the Euclidean norm, for every `k` and `x`. -/
theorem IsSchurStable.exists_norm_le_pow {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (x : n → ℝ),
      ‖WithLp.toLp 2 (Φ ^ k *ᵥ x)‖ ≤ C * ρ ^ k * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨P, hP, hQ⟩ := h.exists_posDef
  obtain ⟨ρ, hρ, hρ1, hR⟩ := exists_lt_one_posSemidef_stein hP hQ
  obtain ⟨C, hC⟩ := exists_norm_le_pow_of_posDef hP
  refine ⟨C, ρ, hρ, hρ1, fun k x => ?_⟩
  simpa using hC ρ (fun _ => Φ) (fun k => Φ ^ k *ᵥ x) hρ (fun _ => hR)
    (fun k => pow_succ_mulVec Φ x k) k

/-- **The spectral radius of a Schur-stable matrix is less than `1`.** -/
theorem IsSchurStable.spectralRadius_lt_one {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ)) < 1 := by
  obtain ⟨P, hP, hQ⟩ := h.exists_posDef
  obtain ⟨ρ, hρ, hρ1, hR⟩ := exists_lt_one_posSemidef_stein hP hQ
  exact (spectralRadius_le_of_posSemidef_stein hP hρ hR).trans_lt
    (ENNReal.ofReal_lt_one.2 hρ1)

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix (IsHurwitz IsSchurStable)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Polytopes and segments -/

omit [DecidableEq n] in
/-- The Stein residual of a convex combination: for `a + b = 1`,
`c P - (a Φ₀ + b Φ₁)ᵀ P (a Φ₀ + b Φ₁)` is `a` times the residual at `Φ₀`, plus `b` times the
residual at `Φ₁`, plus `a b (Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁)`. -/
private theorem stein_convex_comb (P Φ₀ Φ₁ : Matrix n n ℝ) (c a b : ℝ) (hab : a + b = 1) :
    c • P - (a • Φ₀ + b • Φ₁)ᵀ * P * (a • Φ₀ + b • Φ₁) =
      a • (c • P - Φ₀ᵀ * P * Φ₀) + b • (c • P - Φ₁ᵀ * P * Φ₁) +
        (a * b) • ((Φ₀ - Φ₁)ᵀ * P * (Φ₀ - Φ₁)) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [transpose_add, transpose_smul, transpose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  module

omit [DecidableEq n] in
/-- **The Stein inequality on a segment.** If `c • P - Φᵀ * P * Φ ⪰ 0` at `Φ₀` and at `Φ₁`
and `(Φ₀ - Φ₁)ᵀ * P * (Φ₀ - Φ₁) ⪰ 0`, it holds on the whole segment `[Φ₀, Φ₁]`. `P` need not be
definite, so this covers instability certificates. -/
theorem posSemidef_stein_of_mem_segment {P Φ₀ Φ₁ Φ : Matrix n n ℝ} {c : ℝ}
    (hD : ((Φ₀ - Φ₁)ᵀ * P * (Φ₀ - Φ₁)).PosSemidef) (h₀ : (c • P - Φ₀ᵀ * P * Φ₀).PosSemidef)
    (h₁ : (c • P - Φ₁ᵀ * P * Φ₁).PosSemidef) (hΦ : Φ ∈ segment ℝ Φ₀ Φ₁) :
    (c • P - Φᵀ * P * Φ).PosSemidef := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hΦ
  rw [stein_convex_comb P Φ₀ Φ₁ c a b hab]
  exact ((h₀.smul ha).add (h₁.smul hb)).add (hD.smul (mul_nonneg ha hb))

omit [DecidableEq n] in
/-- **The Stein inequality on a polytope.** For `P ⪰ 0`, if `c • P - Φᵀ * P * Φ ⪰ 0` at every
point of `S`, it holds on the convex hull of `S`. -/
theorem posSemidef_stein_of_mem_convexHull {P : Matrix n n ℝ} (hP : P.PosSemidef) {c : ℝ}
    {S : Set (Matrix n n ℝ)} (hS : ∀ Φ ∈ S, (c • P - Φᵀ * P * Φ).PosSemidef) {Φ : Matrix n n ℝ}
    (hΦ : Φ ∈ convexHull ℝ S) : (c • P - Φᵀ * P * Φ).PosSemidef := by
  have hconv : Convex ℝ {X : Matrix n n ℝ | (c • P - Xᵀ * P * X).PosSemidef} := by
    intro Φ₀ h₀ Φ₁ h₁ a b ha hb hab
    exact posSemidef_stein_of_mem_segment (by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.conjTranspose_mul_mul_same _)
      h₀ h₁ ⟨a, b, ha, hb, hab, rfl⟩
  exact convexHull_min (fun X hX => hS X hX) hconv hΦ

/-! ### Instability -/

/-- **Energy growth.** If `μ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then
`μ ^ (2 k) (-(x₀ᵀ P x₀)) ≤ ‖P‖ ‖Φ ^ k x₀‖ ^ 2` in the Euclidean norm, for the `ℓ²` operator norm
of `P`. This is a lower bound when `x₀ᵀ P x₀ < 0`. -/
private theorem pow_mul_neg_le_norm_mul_norm_sq {Φ P : Matrix n n ℝ} {μ : ℝ}
    (h : (μ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) (x₀ : n → ℝ) (k : ℕ) :
    μ ^ (2 * k) * -(x₀ ⬝ᵥ P *ᵥ x₀) ≤
      ‖toEuclideanCLM (𝕜 := ℝ) P‖ * ‖WithLp.toLp 2 (Φ ^ k *ᵥ x₀)‖ ^ 2 := by
  rw [norm_toLp_sq]
  have h1 := dotProduct_mulVec_pow_le h x₀ k
  have h2 := neg_le_of_abs_le (abs_quad_le_opNorm_mul_dotProduct P (Φ ^ k *ᵥ x₀))
  linarith

/-- **Geometric growth.** If `μ ≥ 0`, `x₀ᵀ P x₀ < 0` and `μ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then
`‖Φ ^ k x₀‖ ≥ √(-(x₀ᵀ P x₀) / ‖P‖) μ ^ k` in the Euclidean norm, with a positive constant
(`Matrix.sqrt_div_norm_pos_of_dotProduct_neg`). -/
theorem sqrt_mul_pow_le_norm_pow_mulVec {Φ P : Matrix n n ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (h : (μ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) {x₀ : n → ℝ} (hx₀ : x₀ ⬝ᵥ P *ᵥ x₀ < 0) (k : ℕ) :
    Real.sqrt (-(x₀ ⬝ᵥ P *ᵥ x₀) / ‖toEuclideanCLM (𝕜 := ℝ) P‖) * μ ^ k ≤
      ‖WithLp.toLp 2 (Φ ^ k *ᵥ x₀)‖ := by
  have hP : 0 < ‖toEuclideanCLM (𝕜 := ℝ) P‖ := (div_pos_iff_of_pos_left (neg_pos.2 hx₀)).1
    (Real.sqrt_pos.1 (sqrt_div_norm_pos_of_dotProduct_neg hx₀))
  refine pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero |>.1 ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hP.le), ← pow_mul, mul_comm k 2,
    div_mul_eq_mul_div, div_le_iff₀ hP, mul_comm _ ‖toEuclideanCLM (𝕜 := ℝ) P‖,
    mul_comm (-(x₀ ⬝ᵥ P *ᵥ x₀))]
  exact pow_mul_neg_le_norm_mul_norm_sq h x₀ k

/-- **An eigenvalue of modulus at least the certified rate.** If `μ > 0`, `x₀ᵀ P x₀ < 0` and
`μ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then `Φ` has a complex eigenvalue `ν` with `μ ≤ ‖ν‖`. Otherwise
`μ⁻¹ Φ` would be Schur stable, so `(μ⁻¹ Φ) ^ k x₀ → 0`, against the growth bound. -/
theorem exists_mem_spectrum_le_norm_of_posSemidef_stein {Φ P : Matrix n n ℝ} {μ : ℝ}
    (hμ : 0 < μ) (h : (μ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) {x₀ : n → ℝ}
    (hx₀ : x₀ ⬝ᵥ P *ᵥ x₀ < 0) : ∃ ν ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), μ ≤ ‖ν‖ := by
  by_contra! hlt
  set Ψ := μ⁻¹ • Φ
  have hΨ : IsSchurStable Ψ := by
    intro ν hν
    have h1 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have h2 : ((μ : ℂ))⁻¹ ≠ 0 := inv_ne_zero h1
    have hmap : Ψ.map (algebraMap ℝ ℂ) = Units.mk0 ((μ : ℂ))⁻¹ h2 • Φ.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Ψ, Units.smul_def]
    rw [hmap] at hν
    have hu : Units.mk0 (μ : ℂ) h1 * Units.mk0 ((μ : ℂ))⁻¹ h2 = 1 :=
      Units.ext (by simp [h1])
    have := hlt ((μ : ℂ) • ν) (by
      have h' := (spectrum.smul_mem_smul_iff (r := Units.mk0 (μ : ℂ) h1) (s := ν)
        (a := Units.mk0 ((μ : ℂ))⁻¹ h2 • Φ.map (algebraMap ℝ ℂ))).2 hν
      rwa [smul_smul, hu, one_smul, Units.smul_def, Units.val_mk0] at h')
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ.le] at this
    exact (mul_lt_iff_lt_one_right hμ).1 (by linarith)
  have hR : ((1 : ℝ) ^ 2 • P - Ψᵀ * P * Ψ).PosSemidef := by
    have heq : (1 : ℝ) ^ 2 • P - Ψᵀ * P * Ψ = (μ⁻¹ ^ 2) • (μ ^ 2 • P - Φᵀ * P * Φ) := by
      simp only [Ψ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
      rw [← mul_pow, inv_mul_cancel₀ hμ.ne', one_pow]
      congr 2
      ring
    rw [heq]
    exact h.smul (by positivity)
  obtain ⟨C, ρ, hρ, hρ1, hdec⟩ := hΨ.exists_norm_le_pow
  have hc := sqrt_div_norm_pos_of_dotProduct_neg hx₀
  have hlim : Tendsto (fun k : ℕ => C * ρ ^ k * ‖WithLp.toLp 2 x₀‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul C).mul_const
      ‖WithLp.toLp 2 x₀‖
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  have hg := sqrt_mul_pow_le_norm_pow_mulVec zero_le_one hR hx₀ k
  rw [one_pow, mul_one] at hg
  linarith [hdec k x₀]

/-- **No Schur stability.** If `μ ≥ 1`, `x₀ᵀ P x₀ < 0` and `μ ^ 2 • P - Φᵀ * P * Φ ⪰ 0`, then
`Φ` is not Schur stable. -/
theorem not_isSchurStable_of_posSemidef_stein {Φ P : Matrix n n ℝ} {μ : ℝ} (hμ : 1 ≤ μ)
    (h : (μ ^ 2 • P - Φᵀ * P * Φ).PosSemidef) {x₀ : n → ℝ} (hx₀ : x₀ ⬝ᵥ P *ᵥ x₀ < 0) :
    ¬IsSchurStable Φ := fun hS => by
  obtain ⟨ν, hν, hle⟩ := exists_mem_spectrum_le_norm_of_posSemidef_stein (by linarith) h hx₀
  linarith [hS ν hν]

/-! ### Necessary conditions and the `2 × 2` criterion -/

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The negative of a Schur-stable matrix is Schur stable. -/
theorem IsSchurStable.neg {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) : IsSchurStable (-Φ) := by
  intro μ hμ
  have hm : -μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)) := by
    rw [_root_.Matrix.map_neg _ (map_neg _), ← spectrum.neg_eq] at hμ
    simpa using hμ
  simpa using h _ hm

/-- **The Jury condition at `z = -1`.** A Schur-stable real matrix has `det (1 + Φ) > 0`: on
`t ∈ [0, 1]`, `det (1 + t Φ)` starts at `1` and cannot vanish, since a zero would make `-1 / t`,
of modulus at least `1`, an eigenvalue. For the characteristic polynomial
`D (z) = det (z - Φ)` of an `n × n` matrix this is `(-1) ^ n D (-1) > 0`. -/
theorem IsSchurStable.det_one_add_pos {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    0 < (1 + Φ).det := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t • Φ).det ≠ 0 := by
    intro t ht h0
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp at h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    rw [add_mulVec, one_mulVec, smul_mulVec, add_eq_zero_iff_eq_neg] at hv
    have h1 : t • (Φ *ᵥ v) = -v := neg_eq_iff_eq_neg.mp hv.symm
    have hv' : Φ *ᵥ v = (-t⁻¹) • v := by
      rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    have hm := h _ (ofReal_mem_spectrum_of_mulVec_eq hv0 hv')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos htpos,
      inv_lt_one₀ htpos] at hm
    linarith [ht.2]
  by_contra! hle
  have hcont : ContinuousOn (fun t : ℝ => (1 + t • Φ).det) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det.continuousOn
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Icc ((1 + (1 : ℝ) • Φ).det) ((1 + (0 : ℝ) • Φ).det) by
      simp only [one_smul, zero_smul, add_zero, det_one]
      exact ⟨hle, zero_le_one⟩)
  exact key t ht hz

/-- **The Jury condition at `z = 1`.** A Schur-stable real matrix has `det (1 - Φ) > 0`, that is
`D (1) > 0` for its characteristic polynomial `D (z) = det (z - Φ)`. -/
theorem IsSchurStable.det_one_sub_pos {Φ : Matrix n n ℝ} (h : IsSchurStable Φ) :
    0 < (1 - Φ).det := by
  simpa [sub_eq_add_neg] using h.neg.det_one_add_pos

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix (IsSchurStable)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex spectrum of a real `2 × 2` matrix is the set of roots of
`μ ^ 2 - tr M μ + det M`. -/
private theorem mem_spectrum_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, trace_fin_two, det_fin_two,
    map_apply, Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]

/-- **The Jury criterion for `2 × 2` matrices.** A real `2 × 2` matrix is Schur stable exactly
when `|det M| < 1` and `|tr M| < 1 + det M`. -/
theorem isSchurStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSchurStable M ↔ |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  set t := M.trace
  set d := M.det
  -- the two roots `r₁, r₂` and the factorization of the characteristic polynomial
  have hfac : ∀ r₁ r₂ : ℂ, r₁ + r₂ = t → r₁ * r₂ = d →
      (IsSchurStable M ↔ ‖r₁‖ < 1 ∧ ‖r₂‖ < 1) := by
    intro r₁ r₂ hs hp
    have hroots : ∀ μ, μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ μ = r₁ ∨ μ = r₂ := by
      intro μ
      rw [mem_spectrum_fin_two_iff, ← hs, ← hp,
        show μ ^ 2 - (r₁ + r₂) * μ + r₁ * r₂ = (μ - r₁) * (μ - r₂) by ring, mul_eq_zero,
        sub_eq_zero, sub_eq_zero]
    refine ⟨fun h => ⟨h _ ((hroots _).2 (Or.inl rfl)), h _ ((hroots _).2 (Or.inr rfl))⟩,
      fun ⟨h₁, h₂⟩ μ hμ => ?_⟩
    rcases (hroots μ).1 hμ with rfl | rfl
    exacts [h₁, h₂]
  by_cases hΔ : 0 ≤ t ^ 2 - 4 * d
  · set s := Real.sqrt (t ^ 2 - 4 * d)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hΔ
    have hssC : (s : ℂ) ^ 2 = (t : ℂ) ^ 2 - 4 * (d : ℂ) := by exact_mod_cast hss
    rw [hfac (((t + s) / 2 : ℝ) : ℂ) (((t - s) / 2 : ℝ) : ℂ) (by push_cast; ring)
      (by push_cast; linear_combination (-(1 : ℂ) / 4) * hssC),
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt,
      abs_lt, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have e : d = (t + s) / 2 * ((t - s) / 2) := by nlinarith
      have p1 := mul_pos (sub_pos.2 h2) (sub_pos.2 h4)
      have p2 := mul_pos (neg_lt_iff_pos_add.1 h1) (neg_lt_iff_pos_add.1 h3)
      have p3 := mul_pos (sub_pos.2 h2) (neg_lt_iff_pos_add.1 h3)
      have p4 := mul_pos (neg_lt_iff_pos_add.1 h1) (sub_pos.2 h4)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 : 0 < (2 - t - s) * (2 - t + s) := by nlinarith
      have h6 : 0 < (2 + t - s) * (2 + t + s) := by nlinarith
      have h7 : 0 < 2 - t + s := by linarith
      have h8 : 0 < 2 + t + s := by linarith
      have h9 : 0 < 2 - t - s := by nlinarith
      have h10 : 0 < 2 + t - s := by nlinarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [not_le] at hΔ
    set s := Real.sqrt (4 * d - t ^ 2)
    have hss : s ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
    have hssC : (s : ℂ) ^ 2 = 4 * (d : ℂ) - (t : ℂ) ^ 2 := by exact_mod_cast hss
    have hn : ∀ σ : ℝ, σ ^ 2 = s ^ 2 →
        ‖((t / 2 : ℝ) : ℂ) + ((σ / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = d := by
      intro σ hσ
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      nlinarith
    rw [hfac (((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I)
      (((t / 2 : ℝ) : ℂ) + ((-s / 2 : ℝ) : ℂ) * Complex.I) (by push_cast; ring)
      (by push_cast; linear_combination (-((s : ℂ) / 2) ^ 2) * Complex.I_sq + (1 / 4) * hssC)]
    have hd : 0 < d := by nlinarith
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg _), hn s rfl,
      hn (-s) (by ring), abs_lt, abs_lt]
    constructor
    · rintro ⟨h, -⟩
      refine ⟨⟨by linarith, h⟩, by nlinarith [sq_nonneg (1 - d)], by nlinarith [sq_nonneg (1 - d)]⟩
    · rintro ⟨⟨-, h⟩, -⟩
      exact ⟨h, h⟩

end Matrix
