/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Strong.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Strongly convex functions: scaling, quadratic growth and stability

Mathlib defines `m`-strong convexity on a real normed space (`StrongConvexOn`) through the
inequality `f (a • x + b • y) ≤ a • f x + b • f y - a * b * (m / 2 * ‖x - y‖ ^ 2)`. To cover
non-ambient norms such as the `ℓ¹` norm on the simplex or local norms in time-varying FTRL, this
file defines `StrongConvexOnWrt s N m f` with an arbitrary `N : E → ℝ` in place of `‖·‖` (recovering
`StrongConvexOn` when `N = norm`, `strongConvexOn_iff_wrt_norm`), and establishes:

* closure under nonnegative scaling, adding a convex function, and adding a constant;
* *quadratic growth* at a minimizer: if `x` minimizes a function `f` that is `m`-strongly convex on
  `s` with respect to `N`, then `f x + m / 2 * N (x - y) ^ 2 ≤ f y` for `y ∈ s`;
* the *stability bound*: if `F x + m / 2 * N (x - y) ^ 2 ≤ F y` and `ℓ x - ℓ y ≤ L * N (x - y)`
  with `m > 0`, then `F x + ℓ x - (F y + ℓ y) ≤ L ^ 2 / (2 * m)` (`sub_le_of_quad_growth`,
  `StrongConvexOnWrt.sub_le_of_isMinOn`, `StrongConvexOn.sub_le_of_isMinOn`);
* in a real inner product space, `m / 2 * ‖y - x₀‖ ^ 2` is `m`-strongly convex (the Euclidean
  regularizer), so the Tikhonov regularizer `r * ‖y‖ ^ 2` is `2 * r`-strongly convex.

The stability bound is the inequality behind [Orabona2019, Lemma 7.8] (there obtained from
subgradients and the dual norm); here it follows from quadratic growth and the elementary bound
`L d - m / 2 d ² ≤ L ² / (2 m)`.

## Main definitions

* `Cslib.ForMathlib.StrongConvexOnWrt`: `m`-strong convexity on `s` with respect to an arbitrary
  `N : E → ℝ`.

## Main results

* `Cslib.ForMathlib.strongConvexOn_iff_wrt_norm`: equivalence with Mathlib's `StrongConvexOn` for
  `N = norm`.
* `Cslib.ForMathlib.StrongConvexOnWrt.smul`, `Cslib.ForMathlib.StrongConvexOnWrt.add_convexOn`,
  `Cslib.ForMathlib.StrongConvexOnWrt.add_const`, `Cslib.ForMathlib.StrongConvexOn.smul`,
  `Cslib.ForMathlib.StrongConvexOn.add_convexOn`: closure properties.
* `Cslib.ForMathlib.StrongConvexOnWrt.add_le_of_isMinOn`,
  `Cslib.ForMathlib.StrongConvexOn.add_le_of_isMinOn`: quadratic growth at a minimizer.
* `Cslib.ForMathlib.sub_le_of_quad_growth`, `Cslib.ForMathlib.StrongConvexOnWrt.sub_le_of_isMinOn`,
  `Cslib.ForMathlib.StrongConvexOn.sub_le_of_isMinOn`: the stability bound.
* `Cslib.ForMathlib.strongConvexOn_mul_norm_sub_sq`,
  `Cslib.ForMathlib.strongConvexOn_mul_norm_sq`: strong convexity of the squared Euclidean distance
  and of the Tikhonov regularizer.

## References

* [Orabona2019]
-/

public section

open Set

namespace Cslib.ForMathlib

section Wrt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {N : E → ℝ} {f g : E → ℝ} {m : ℝ}

/-- `f` is `m`-strongly convex on `s` with respect to `N : E → ℝ` (for instance a seminorm, the
`ℓ¹` norm on `ι → ℝ`, or a local Mahalanobis norm): for `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`,
`f (a • x + b • y) ≤ a * f x + b * f y - a * b * (m / 2 * N (x - y) ^ 2)`. -/
@[expose] def StrongConvexOnWrt (s : Set E) (N : E → ℝ) (m : ℝ) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ a * f x + b * f y - a * b * (m / 2 * N (x - y) ^ 2)

/-- A function that is `m`-strongly convex with respect to `N` for `m ≥ 0` is convex. -/
theorem StrongConvexOnWrt.convexOn (hf : StrongConvexOnWrt s N m f) (hm : 0 ≤ m) :
    ConvexOn ℝ s f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab => by
    have h := hf.2 hx hy ha hb hab
    have hnn : 0 ≤ a * b * (m / 2 * N (x - y) ^ 2) := by positivity
    simpa only [smul_eq_mul] using h.trans (sub_le_self _ hnn)⟩

/-- Scaling an `m`-strongly convex function (w.r.t. `N`) by `c ≥ 0` gives a `c * m`-strongly convex
function. -/
theorem StrongConvexOnWrt.smul {c : ℝ} (hc : 0 ≤ c) (hf : StrongConvexOnWrt s N m f) :
    StrongConvexOnWrt s N (c * m) fun x => c * f x := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
  linarith

/-- Adding a convex function preserves strong convexity with respect to `N`. -/
theorem StrongConvexOnWrt.add_convexOn (hf : StrongConvexOnWrt s N m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOnWrt s N m (f + g) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h2 ⊢
  linarith

/-- Adding a constant preserves strong convexity with respect to `N`. -/
theorem StrongConvexOnWrt.add_const (hf : StrongConvexOnWrt s N m f) (c : ℝ) :
    StrongConvexOnWrt s N m fun x => f x + c := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hf.2 hx hy ha hb hab
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  dsimp only
  linarith

/-- If `f` is `m`-strongly convex with respect to a positive-definite `N` (`m > 0`), then `f` is
strictly convex on `s`. -/
theorem StrongConvexOnWrt.strictConvexOn (hf : StrongConvexOnWrt s N m f) (hm : 0 < m)
    (hN : ∀ v, N v = 0 → v = 0) : StrictConvexOn ℝ s f := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hN0 : N (x - y) ≠ 0 := fun h0 => hxy (sub_eq_zero.mp (hN _ h0))
  have hpos : 0 < a * b * (m / 2 * N (x - y) ^ 2) := by
    have hsq : 0 < N (x - y) ^ 2 := sq_pos_of_ne_zero hN0
    positivity
  have h := hf.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul]
  linarith

/-- **Quadratic growth at a minimizer (local norm).** If `x` minimizes a function `f` that is
`m`-strongly convex on `s` with respect to `N`, then `f x + m / 2 * N (x - y) ^ 2 ≤ f y` for every
`y ∈ s`. -/
theorem StrongConvexOnWrt.add_le_of_isMinOn (hf : StrongConvexOnWrt s N m f) {x : E} (hx : x ∈ s)
    (hmin : IsMinOn f s x) {y : E} (hy : y ∈ s) :
    f x + m / 2 * N (x - y) ^ 2 ≤ f y := by
  set c := m / 2 * N (x - y) ^ 2 with hc
  set g := f y - f x with hg
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a * (1 - a) * c ≤ a * g := by
    intro a ha0 ha1
    have hconv := hf.2 hx hy (sub_nonneg.mpr ha1) ha0 (by ring)
    have hle : f x ≤ f ((1 - a) • x + a • y) :=
      hmin (hf.1 hx hy (sub_nonneg.mpr ha1) ha0 (by ring))
    rw [hc]
    nlinarith
  have hg0 : 0 ≤ g := sub_nonneg.mpr (hmin hy)
  by_contra hlt
  have hcg : 0 < c - g := by linarith
  have hc0 : 0 < c := by linarith
  have h := key ((c - g) / (2 * c)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hid : ((c - g) / (2 * c)) * (1 - (c - g) / (2 * c)) * c - ((c - g) / (2 * c)) * g =
      (c - g) ^ 2 / (4 * c) := by
    field_simp
    ring
  linarith [show 0 < (c - g) ^ 2 / (4 * c) by positivity]

omit [Module ℝ E] in
/-- **Stability from quadratic growth (local norm)** (compare [Orabona2019, Lemma 7.8]): if `F`
satisfies the quadratic lower bound `F x + m / 2 * N (x - y) ^ 2 ≤ F y` with `m > 0` and the
perturbation `ℓ` satisfies `ℓ x - ℓ y ≤ L * N (x - y)`, then
`F x + ℓ x - (F y + ℓ y) ≤ L ^ 2 / (2 * m)`. -/
theorem sub_le_of_quad_growth {F ℓ : E → ℝ} {L : ℝ} (hm : 0 < m) {x y : E}
    (hq : F x + m / 2 * N (x - y) ^ 2 ≤ F y) (hℓ : ℓ x - ℓ y ≤ L * N (x - y)) :
    F x + ℓ x - (F y + ℓ y) ≤ L ^ 2 / (2 * m) := by
  set d := N (x - y)
  have hsq : L * d - m / 2 * d ^ 2 ≤ L ^ 2 / (2 * m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m * d - L)]
  linarith

/-- **Stability of a strongly convex minimizer (local norm)** (compare [Orabona2019, Lemma 7.8]):
if `x` minimizes a function `f` that is `m`-strongly convex on `s` with respect to `N` (`m > 0`),
and `ℓ x - ℓ y ≤ L * N (x - y)`, then `f x + ℓ x - (f y + ℓ y) ≤ L ^ 2 / (2 * m)`. -/
theorem StrongConvexOnWrt.sub_le_of_isMinOn (hf : StrongConvexOnWrt s N m f) (hm : 0 < m) {x : E}
    (hx : x ∈ s) (hmin : IsMinOn f s x) {y : E} (hy : y ∈ s) {ℓ : E → ℝ} {L : ℝ}
    (hℓ : ℓ x - ℓ y ≤ L * N (x - y)) :
    f x + ℓ x - (f y + ℓ y) ≤ L ^ 2 / (2 * m) :=
  sub_le_of_quad_growth hm (hf.add_le_of_isMinOn hx hmin hy) hℓ

end Wrt

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f g : E → ℝ} {m : ℝ}

/-- Mathlib's `StrongConvexOn` is `StrongConvexOnWrt` with the ambient norm. -/
theorem strongConvexOn_iff_wrt_norm : StrongConvexOn s m f ↔ StrongConvexOnWrt s norm m f := by
  simp only [StrongConvexOn, UniformConvexOn, StrongConvexOnWrt, smul_eq_mul]

/-- Scaling an `m`-strongly convex function by `c ≥ 0` gives a `c * m`-strongly convex function. -/
theorem StrongConvexOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : StrongConvexOn s m f) :
    StrongConvexOn s (c * m) fun x => c • f x :=
  strongConvexOn_iff_wrt_norm.mpr ((strongConvexOn_iff_wrt_norm.mp hf).smul hc)

/-- Adding a convex function to an `m`-strongly convex function keeps it `m`-strongly convex. -/
theorem StrongConvexOn.add_convexOn (hf : StrongConvexOn s m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOn s m (f + g) := by
  simpa only [StrongConvexOn, add_zero] using UniformConvexOn.add hf hg.uniformConvexOn_zero

/-- **Quadratic growth at a minimizer.** If `x` minimizes an `m`-strongly convex function `f` on
`s`, then `f x + m / 2 * ‖y - x‖ ^ 2 ≤ f y` for every `y ∈ s`. -/
theorem StrongConvexOn.add_le_of_isMinOn (hf : StrongConvexOn s m f) {x : E} (hx : x ∈ s)
    (hmin : IsMinOn f s x) {y : E} (hy : y ∈ s) :
    f x + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  rw [norm_sub_rev]
  exact (strongConvexOn_iff_wrt_norm.mp hf).add_le_of_isMinOn hx hmin hy

/-- **Stability of a strongly convex minimizer under a perturbation.** If `x` minimizes an
`m`-strongly convex function `f` on `s` with `m > 0`, and the perturbation `ℓ` satisfies the
one-sided Lipschitz bound `ℓ x - ℓ y ≤ L * ‖x - y‖`, then
`f x + ℓ x - (f y + ℓ y) ≤ L ^ 2 / (2 * m)` (compare [Orabona2019, Lemma 7.8]). -/
theorem StrongConvexOn.sub_le_of_isMinOn (hf : StrongConvexOn s m f) (hm : 0 < m) {x : E}
    (hx : x ∈ s) (hmin : IsMinOn f s x) {y : E} (hy : y ∈ s) {ℓ : E → ℝ} {L : ℝ}
    (hℓ : ℓ x - ℓ y ≤ L * ‖x - y‖) :
    f x + ℓ x - (f y + ℓ y) ≤ L ^ 2 / (2 * m) :=
  (strongConvexOn_iff_wrt_norm.mp hf).sub_le_of_isMinOn hm hx hmin hy hℓ

end Normed

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}

/-- In a real inner product space the squared distance `m / 2 * ‖y - x₀‖ ^ 2` to a fixed point
is `m`-strongly convex on every convex set. -/
theorem strongConvexOn_mul_norm_sub_sq (hK : Convex ℝ K) (m : ℝ) (x₀ : F) :
    StrongConvexOn K m fun y => m / 2 * ‖y - x₀‖ ^ 2 := by
  rw [strongConvexOn_iff_convex]
  refine ⟨hK, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [norm_sub_sq_real, smul_eq_mul, inner_add_left, real_inner_smul_left]
  linear_combination (-(m / 2 * ‖x₀‖ ^ 2)) * hab

/-- In a real inner product space the Tikhonov regularizer `r * ‖y‖ ^ 2` is `2 * r`-strongly
convex on every convex set. -/
theorem strongConvexOn_mul_norm_sq (hK : Convex ℝ K) (r : ℝ) :
    StrongConvexOn K (2 * r) fun y : F => r * ‖y‖ ^ 2 := by
  convert strongConvexOn_mul_norm_sub_sq hK (2 * r) (0 : F) using 2 with y
  rw [sub_zero]
  ring

end InnerProductSpace

end Cslib.ForMathlib
