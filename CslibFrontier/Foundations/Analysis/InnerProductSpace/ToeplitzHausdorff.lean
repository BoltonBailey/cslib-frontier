/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/InnerProductSpace/NumericalRange.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Toeplitz–Hausdorff theorem

This file defines the numerical range (field of values, *Wertvorrat*) of a linear endomorphism on
an inner product space over `𝕜` with `[RCLike 𝕜]` (in particular `ℂ`, and also `ℝ`) and proves the
Toeplitz–Hausdorff theorem: the numerical range is a real-convex subset of `𝕜`.

## Inner-product and source conventions

Mathlib's `inner 𝕜 x y` (`⟪x, y⟫_𝕜`) is conjugate-linear in the first argument and linear in the
second. Accordingly, `Cslib.ForMathlib.InnerProductSpace.numericalRange T` collects the values
`⟪x, T x⟫_𝕜` over unit vectors `‖x‖ = 1`, which in `EuclideanSpace 𝕜 n` equals the standard
sesquilinear quadratic form `star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)` (`xᴴ A x`). The reversed-slot set
`{⟪T x, x⟫_𝕜 | ‖x‖ = 1}` is the entrywise conjugate image of `numericalRange T` and is therefore
also convex (`convex_numericalRange_left`).

In [Toeplitz1918] (§1, p. 190) and [Hausdorff1919] (pp. 314–315), the *Wertvorrat* of a complex
`n × n` matrix `C = (c_{αβ})` is written as `{∑ c_{αβ} x_α x̄_β | ∑ |x_α|² = 1}`. Substituting
`y_α = x̄_α` preserves the unit sphere `∑ |y_α|² = 1` and transforms `∑ c_{αβ} x_α x̄_β` into
`∑ c_{αβ} ȳ_α y_β = star y ⬝ᵥ (C *ᵥ y)`, so `Cslib.ForMathlib.Matrix.numericalRange C` coincides
verbatim with the set studied by Toeplitz and Hausdorff.

Toeplitz proved that the outer boundary is convex ([Toeplitz1918], §4, Satz 8, pp. 194–195) and
resolved the binary case `n = 2` (§5, Satz 10, p. 196); Hausdorff proved convexity in full for
arbitrary finite `n` ([Hausdorff1919], pp. 314–316). The theorem below holds without assuming
finite dimensionality, completeness, continuity of `T`, or definiteness of the seminorm, and works
uniformly for any `[RCLike 𝕜]`.

## Proof idea

Given distinct `z₁ = ⟪u₁, T u₁⟫_𝕜` and `z₂ = ⟪u₂, T u₂⟫_𝕜` with `‖u₁‖ = ‖u₂‖ = 1`, pass to the
affinely normalized operator `S = (z₂ - z₁)⁻¹ • (T - z₁ • id)`, which satisfies `⟪u₁, S u₁⟫_𝕜 = 0`
and `⟪u₂, S u₂⟫_𝕜 = 1`. Multiplying `u₂` by a unit scalar `ζ` kills the imaginary part of the
cross term `⟪u₁, S (ζ • u₂)⟫_𝕜 + ⟪ζ • u₂, S u₁⟫_𝕜`. Along the real segment
`f s = (1 - s) • u₁ + s • (ζ • u₂)` for `s ∈ [0, 1]`, the quadratic form `⟪f s, S (f s)⟫_𝕜` is
real-valued. If `‖f s‖ ≠ 0` everywhere, the intermediate value theorem applied to the normalized
Rayleigh quotient `s ↦ (⟪f s, S (f s)⟫_𝕜).re / ‖f s‖ ^ 2` hits every `t ∈ [0, 1]`; in the
degenerate seminormed case where some `f s` has norm zero, adding a scalar multiple of `f s` to
`u₁` preserves norm `1` and achieves every scalar value directly.

## Main definitions

* `Cslib.ForMathlib.InnerProductSpace.numericalRange`: the numerical range
  `{⟪x, T x⟫_𝕜 | ‖x‖ = 1}` of a linear map `T : E →ₗ[𝕜] E`.
* `Cslib.ForMathlib.Matrix.numericalRange`: the numerical range
  `{star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) | x : EuclideanSpace 𝕜 n, ‖x‖ = 1}` of a square matrix
  `A : Matrix n n 𝕜`.

## Main results

* `Cslib.ForMathlib.InnerProductSpace.convex_numericalRange`: the Toeplitz–Hausdorff theorem for
  any linear map on a seminormed inner product space over `𝕜` (`[RCLike 𝕜]`).
* `Cslib.ForMathlib.InnerProductSpace.convex_numericalRange_left`: the corresponding convexity for
  the reversed-slot convention `{⟪T x, x⟫_𝕜 | ‖x‖ = 1}`.
* `Cslib.ForMathlib.Matrix.numericalRange_eq_toEuclideanLin`: identification of
  `Matrix.numericalRange A` with `InnerProductSpace.numericalRange A.toEuclideanLin`.
* `Cslib.ForMathlib.Matrix.convex_numericalRange`: convexity of the numerical range of any square
  matrix `A : Matrix n n 𝕜` over a finite index type `n`.

## References

* [O. Toeplitz, *Das algebraische Analogon zu einem Satze von Fejér*, Math. Z. 2 (1918),
  187–197][Toeplitz1918]
* [F. Hausdorff, *Der Wertvorrat einer Bilinearform*, Math. Z. 3 (1919), 314–316][Hausdorff1919]
-/

public section

open scoped InnerProductSpace Matrix

namespace Cslib.ForMathlib.InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The numerical range (field of values) of a linear endomorphism `T : E →ₗ[𝕜] E`, defined as
`{⟪x, T x⟫_𝕜 | ‖x‖ = 1}`. With Mathlib's convention (conjugate-linear in the first slot, linear in
the second), this corresponds to the standard sesquilinear form `xᴴ T x`. -/
def numericalRange (T : E →ₗ[𝕜] E) : Set 𝕜 :=
  {z | ∃ x : E, ‖x‖ = 1 ∧ ⟪x, T x⟫_𝕜 = z}

/-- Membership characterization for `numericalRange`. -/
@[simp]
theorem mem_numericalRange {T : E →ₗ[𝕜] E} {z : 𝕜} :
    z ∈ numericalRange T ↔ ∃ x : E, ‖x‖ = 1 ∧ ⟪x, T x⟫_𝕜 = z :=
  Iff.rfl

/-- For any `p q : 𝕜`, there is a unit scalar `ζ` making `ζ * p + conj ζ * q` real. -/
private lemma exists_unit_im_phase_sum_eq_zero (p q : 𝕜) :
    ∃ ζ : 𝕜, ‖ζ‖ = 1 ∧ ∃ r : ℝ, ζ * p + starRingEnd 𝕜 ζ * q = (r : 𝕜) := by
  set d : 𝕜 := p - starRingEnd 𝕜 q
  set ζ : 𝕜 := if d = 0 then 1 else starRingEnd 𝕜 d / (‖d‖ : 𝕜)
  refine ⟨ζ, by by_cases hd : d = 0 <;> simp [ζ, hd], RCLike.re (ζ * p + starRingEnd 𝕜 ζ * q), ?_⟩
  have h1 : starRingEnd 𝕜 ζ * q = starRingEnd 𝕜 (ζ * starRingEnd 𝕜 q) := by simp [map_mul]
  have him : RCLike.im (ζ * p + starRingEnd 𝕜 ζ * q) = 0 := by
    rw [h1, map_add, RCLike.conj_im, ← sub_eq_add_neg, ← map_sub, ← mul_sub]
    change RCLike.im (ζ * d) = 0
    by_cases hd : d = 0
    · simp [hd]
    · have hn : (‖d‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hd
      have hmul : ζ * d = (‖d‖ : 𝕜) := by
        simp only [ζ, hd, ↓reduceIte, div_mul_eq_mul_div, RCLike.conj_mul]
        field_simp [hn]
      rw [hmul, RCLike.ofReal_im]
  simpa [him] using (RCLike.re_add_im (ζ * p + starRingEnd 𝕜 ζ * q)).symm

/-- Core normalized case of the Toeplitz–Hausdorff theorem: if `0` and `1` lie in the numerical
range of `S`, then every `t ∈ [0, 1]` lies in the numerical range of `S`. -/
private lemma ofReal_mem_numericalRange_of_zero_one (S : E →ₗ[𝕜] E)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hS₁ : ⟪u₁, S u₁⟫_𝕜 = 0) (hS₂ : ⟪u₂, S u₂⟫_𝕜 = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : 𝕜) ∈ numericalRange S := by
  obtain ⟨ζ, hζ, r, hr⟩ := exists_unit_im_phase_sum_eq_zero ⟪u₁, S u₂⟫_𝕜 ⟪u₂, S u₁⟫_𝕜
  set v : E := ζ • u₂
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hζ, hu₂]
  have hζ_mul : starRingEnd 𝕜 ζ * ζ = 1 := by simp [RCLike.conj_mul, hζ]
  have hSv : ⟪v, S v⟫_𝕜 = 1 := by
    simp only [v, map_smul, inner_smul_left, inner_smul_right, hS₂, mul_one, mul_comm ζ, hζ_mul]
  let f : ℝ → E := fun s => ((1 - s : ℝ) : 𝕜) • u₁ + (s : 𝕜) • v
  by_cases hdeg : ∃ s : ℝ, ‖f s‖ = 0
  · obtain ⟨s, hs⟩ := hdeg
    have hinner_n : ⟪u₁, S (f s)⟫_𝕜 ≠ 0 := by
      intro hzero
      have hmul : (s : 𝕜) * ⟪u₁, S v⟫_𝕜 = 0 := by
        simpa [f, map_add, map_smul, inner_add_right, inner_smul_right, hS₁] using hzero
      rcases mul_eq_zero.mp hmul with hs0 | huv
      · simp [f, hs0, hu₁] at hs
      · have hfn : ⟪f s, S v⟫_𝕜 = 0 := inner_eq_zero_of_left _ hs
        simp only [f, inner_add_left, inner_smul_left, RCLike.conj_ofReal, huv, hSv,
          mul_zero, mul_one, zero_add] at hfn
        simp [f, hfn, hu₁] at hs
    refine ⟨u₁ + ((t : 𝕜) / ⟪u₁, S (f s)⟫_𝕜) • f s,
      (norm_add_eq_norm_left u₁ (by rw [norm_smul, hs, mul_zero])).trans hu₁, ?_⟩
    rw [inner_add_left, inner_smul_left, inner_eq_zero_of_left _ hs, mul_zero, add_zero,
      map_add, map_smul, inner_add_right, inner_smul_right, hS₁, zero_add,
      div_mul_cancel₀ _ hinner_n]
  · push Not at hdeg
    let g : ℝ → ℝ := fun s => (s ^ 2 + (1 - s) * s * r) / ‖f s‖ ^ 2
    have hg_cont : Continuous g :=
      Continuous.div (by fun_prop) (by fun_prop) fun s => pow_ne_zero 2 (hdeg s)
    have hg0 : g 0 = 0 := by simp [g, f]
    have hg1 : g 1 = 1 := by simp [g, f, hv]
    obtain ⟨s, -, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
      ⟨hg0.symm ▸ ht0, hg1.symm ▸ ht1⟩
    have hfs_quad : ⟪f s, S (f s)⟫_𝕜 = ((s ^ 2 + (1 - s) * s * r : ℝ) : 𝕜) := by
      have hcross : ⟪u₁, S v⟫_𝕜 + ⟪v, S u₁⟫_𝕜 = (r : 𝕜) := by
        simpa [v, map_smul, inner_smul_left, inner_smul_right] using hr
      simp only [f, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, hS₁, hSv]
      push_cast
      linear_combination ((1 : 𝕜) - (s : 𝕜)) * (s : 𝕜) * hcross
    have hn : (‖f s‖ : 𝕜) ≠ 0 := by exact_mod_cast hdeg s
    refine ⟨((‖f s‖⁻¹ : ℝ) : 𝕜) • f s, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hdeg s)]
    · rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hfs_quad, ← hgs]
      simp only [g]
      push_cast
      field_simp [hn]

/-- **Toeplitz–Hausdorff theorem**: the numerical range `{⟪x, T x⟫_𝕜 | ‖x‖ = 1}` of any linear
endomorphism `T : E →ₗ[𝕜] E` is a real-convex subset of `𝕜` ([Toeplitz1918]; [Hausdorff1919]).

For `𝕜 = ℂ` this holds on every complex seminormed inner product space, without assuming finite
dimensionality, completeness, or continuity of `T`; the same proof also covers `𝕜 = ℝ`. -/
theorem convex_numericalRange (T : E →ₗ[𝕜] E) : Convex ℝ (numericalRange T) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  set z₁ := ⟪u₁, T u₁⟫_𝕜
  set z₂ := ⟪u₂, T u₂⟫_𝕜
  by_cases heq : z₁ = z₂
  · exact ⟨u₁, hu₁, (by rw [heq, ← add_smul, hab, one_smul] : z₁ = a • z₁ + b • z₂)⟩
  · have hdiff : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    let S : E →ₗ[𝕜] E := (z₂ - z₁)⁻¹ • (T - z₁ • LinearMap.id)
    have heval (x : E) (hx : ‖x‖ = 1) : ⟪x, S x⟫_𝕜 = (z₂ - z₁)⁻¹ * (⟪x, T x⟫_𝕜 - z₁) := by
      simp only [S, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hx,
        RCLike.ofReal_one, one_pow, mul_one]
    obtain ⟨w, hw, hSw⟩ := ofReal_mem_numericalRange_of_zero_one S hu₁ hu₂
      (by rw [heval u₁ hu₁, sub_self, mul_zero])
      (by rw [heval u₂ hu₂, inv_mul_cancel₀ hdiff]) hb (by linarith)
    refine ⟨w, hw, ?_⟩
    have hTw := congrArg ((z₂ - z₁) * ·) (heval w hw ▸ hSw)
    rw [mul_inv_cancel_left₀ hdiff] at hTw
    rw [show a = 1 - b by linarith, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    linear_combination hTw

/-- **Toeplitz–Hausdorff theorem (reversed inner-product slot)**: the set
`{⟪T x, x⟫_𝕜 | ‖x‖ = 1}` is real-convex, as the conjugate image of `numericalRange T`. -/
theorem convex_numericalRange_left (T : E →ₗ[𝕜] E) :
    Convex ℝ {z | ∃ x : E, ‖x‖ = 1 ∧ ⟪T x, x⟫_𝕜 = z} := by
  let conjLM : 𝕜 →ₗ[ℝ] 𝕜 := (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toLinearEquiv.toLinearMap
  have himg : conjLM '' numericalRange T = {z | ∃ x : E, ‖x‖ = 1 ∧ ⟪T x, x⟫_𝕜 = z} := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (inner_conj_symm _ _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟪x, T x⟫_𝕜, ⟨x, hx, rfl⟩, inner_conj_symm _ _⟩
  rw [← himg]
  exact (convex_numericalRange T).linear_image conjLM

end Cslib.ForMathlib.InnerProductSpace

namespace Cslib.ForMathlib.Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The numerical range (field of values, *Wertvorrat*) of a square matrix `A : Matrix n n 𝕜`,
defined as `{star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) | x : EuclideanSpace 𝕜 n, ‖x‖ = 1}`. -/
def numericalRange (A : _root_.Matrix n n 𝕜) : Set 𝕜 :=
  {z | ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = z}

/-- Membership characterization for `Matrix.numericalRange`. -/
@[simp]
theorem mem_numericalRange {A : _root_.Matrix n n 𝕜} {z : 𝕜} :
    z ∈ numericalRange A ↔
      ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = z :=
  Iff.rfl

/-- `Matrix.numericalRange A` agrees with the operator numerical range of `A.toEuclideanLin`. -/
theorem numericalRange_eq_toEuclideanLin [DecidableEq n] (A : _root_.Matrix n n 𝕜) :
    numericalRange A = InnerProductSpace.numericalRange A.toEuclideanLin := by
  ext z
  simp only [mem_numericalRange, InnerProductSpace.mem_numericalRange,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
    dotProduct_comm (star _)]

/-- **Toeplitz–Hausdorff theorem for matrices**: the numerical range of any square matrix
`A : Matrix n n 𝕜` over a finite index type `n` is a real-convex subset of `𝕜`
([Toeplitz1918], §1 p. 190; [Hausdorff1919], pp. 314–316). -/
theorem convex_numericalRange (A : _root_.Matrix n n 𝕜) : Convex ℝ (numericalRange A) := by
  classical
  rw [numericalRange_eq_toEuclideanLin]
  exact InnerProductSpace.convex_numericalRange A.toEuclideanLin

/-! ### Checked boundary and non-normal witnesses -/

/-- Non-normal `2 × 2` nilpotent Jordan block ([Toeplitz1918], §3, Satz 7, p. 193): `1 / 2` and
`I / 2` lie in the numerical range even though the only eigenvalue is `0`, while `1` does not. -/
private example :
    let J : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    (1 / 2 : ℂ) ∈ numericalRange J ∧ Complex.I / 2 ∈ numericalRange J ∧
      (1 : ℂ) ∉ numericalRange J := by
  intro J
  have hmem : ∀ w : ℂ, ‖w‖ = 1 → w / 2 ∈ numericalRange J := by
    intro w hw
    let c : ℝ := (Real.sqrt 2)⁻¹
    have hc_sq : c ^ 2 = 2⁻¹ := by
      simp [c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨WithLp.toLp 2 ![(c : ℂ), w * (c : ℂ)], ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [hw, hc_sq]
      norm_num
    · simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.star_def, Complex.conj_ofReal, zero_mul, one_mul,
        zero_add, add_zero, mul_zero]
      have hcc : (c : ℂ) * (c : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← sq, hc_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
      calc (c : ℂ) * (w * (c : ℂ)) = w * ((c : ℂ) * (c : ℂ)) := by ring
        _ = w / 2 := by rw [hcc, div_eq_mul_inv]
  refine ⟨hmem 1 (by simp), hmem Complex.I (by simp), ?_⟩
  · rintro ⟨x, hx, hval⟩
    have hnorm : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hx
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      exact this
    have heq : star (x.ofLp 0) * x.ofLp 1 = 1 := by
      simpa [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hval
    have h1 : ‖x.ofLp 0‖ * ‖x.ofLp 1‖ = 1 := by
      have := congrArg norm heq
      simpa [norm_mul] using this
    nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖)]

/-- Orientation witness distinguishing `⟪x, A x⟫_ℂ` from `⟪A x, x⟫_ℂ`: `I ∈ numericalRange !![I]`
and `-I ∉ numericalRange !![I]`. -/
private example :
    Complex.I ∈ numericalRange (!![Complex.I] : _root_.Matrix (Fin 1) (Fin 1) ℂ) ∧
      -Complex.I ∉ numericalRange (!![Complex.I] : _root_.Matrix (Fin 1) (Fin 1) ℂ) := by
  constructor
  · refine ⟨WithLp.toLp 2 ![1], ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq]
    · simp [Matrix.mulVec, dotProduct]
  · rintro ⟨x, hx, hval⟩
    have hnorm : ‖x.ofLp 0‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hx
      simpa [EuclideanSpace.norm_sq_eq] using this
    have heq : (‖x.ofLp 0‖ : ℂ) ^ 2 * Complex.I = -Complex.I := by
      have h' : starRingEnd ℂ (x.ofLp 0) * x.ofLp 0 * Complex.I = -Complex.I := by
        have hv : starRingEnd ℂ (x.ofLp 0) * (Complex.I * x.ofLp 0) = -Complex.I := by
          simpa [Matrix.mulVec, dotProduct, RCLike.star_def] using hval
        linear_combination hv
      rwa [RCLike.conj_mul] at h'
    have hI : Complex.I = -Complex.I := by
      simpa [show ((‖x.ofLp 0‖ : ℂ) ^ 2) = 1 by exact_mod_cast hnorm] using heq
    have := congrArg Complex.im hI
    norm_num at this

/-- Empty-index boundary: `numericalRange` of a `0 × 0` matrix is empty (and hence convex). -/
private example : numericalRange (0 : _root_.Matrix (Fin 0) (Fin 0) ℂ) = ∅ := by
  ext z
  simp only [mem_numericalRange, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx
  have : ‖x‖ = 0 := by simp [EuclideanSpace.norm_eq]
  linarith

end Cslib.ForMathlib.Matrix
