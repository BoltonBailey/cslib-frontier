/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Deriv.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# First-order conditions for convex functions on normed spaces

A convex function lies above its tangent hyperplanes: if `f` is convex on `K` and differentiable
within `K` at `x ∈ K` with derivative `f'`, then `f x + f' (y - x) ≤ f y` for `y ∈ K` (strictly
when `f` is strictly convex and `y ≠ x`). In a
Hilbert space with gradient `g` this reads `f x + ⟪g, y - x⟫ ≤ f y`, so the gradient is a
subgradient relative to `K`. For `m`-strongly convex functions the bound improves by
`m / 2 * ‖y - x‖ ^ 2`. Mathlib proves
the one-dimensional statements (`ConvexOn.le_slope_of_hasDerivWithinAt_Ioi` and its relatives);
here they are lifted along the segment `s ↦ x + s • (y - x)`.

These are the forms of convexity and strong convexity assumed by online convex optimization
([Hazan2022] §2.1).

## Main results

* `Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt`: the tangent-hyperplane inequality on a
  real normed space, for a derivative within `K` (so boundary points of `K` are allowed);
  `ConvexOn.add_le_of_hasFDerivAt` is the special case of a full derivative, and
  `StrictConvexOn.add_lt_of_hasFDerivWithinAt` / `StrictConvexOn.add_lt_of_hasFDerivAt` are the
  strict inequalities for strictly convex functions.
  `ConcaveOn.le_add_mul_of_hasDerivWithinAt` gives the one-dimensional concave form
  `f y ≤ f x + d * (y - x)`.
* `ConvexOn.add_inner_le_of_hasGradientWithinAt`, `ConvexOn.add_inner_le_of_hasGradientAt`: the
  gradient form in a Hilbert space.
* `StrongConvexOn.add_inner_add_le_of_hasGradientWithinAt`,
  `StrongConvexOn.add_inner_add_le_of_hasGradientAt`: the strongly convex gradient form
  `f x + ⟪g, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y`.
* `convexOn_of_forall_add_le`, `strictConvexOn_of_forall_add_lt`,
  `convexOn_of_forall_add_inner_le`: conversely, a function with a (strict) subgradient relative
  to `K` at every point of `K` is (strictly) convex on `K`.
* `abs_sub_le_of_forall_add_inner_le`: subgradients of norm at most `ρ` make the function
  `ρ`-Lipschitz on `K`.
* `hasDerivWithinAt_nonpos_of_eventually_le`, `eventually_add_mul_nonneg_nhdsGE`,
  `eventually_add_mul_le_nhdsGE`: first-order right-derivative optimality and feasible boundary-ray
  helpers on `[0, ∞)` (used for KKT multiplier extraction on polyhedral domains).
* `ConcaveOn.isMaxOn_Ici_iff`: a concave function on `[0, ∞)` is maximized at `x` iff its
  derivative there is nonpositive, and zero when `x > 0`.
* `ConvexOn.continuousOn_deriv_Ioi`, `ConcaveOn.continuousOn_derivWithin_Ici`: automatic `C¹`
  regularity (continuity of the derivative) for differentiable convex/concave functions on
  `(a, ∞)` and `[a, ∞)`.

## References

* [Hazan2022]
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} {f : F → ℝ}

namespace Cslib.ForMathlib.ConvexOn

/-- A convex function lies above its tangent hyperplane at any point where it is differentiable
within its domain: `f x + f' (y - x) ≤ f y` for `x y ∈ K`. -/
theorem add_le_of_hasFDerivWithinAt (hf : ConvexOn ℝ K f) {x y : F} {f' : F →L[ℝ] ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hd : HasFDerivWithinAt f f' K x) :
    f x + f' (y - x) ≤ f y := by
  let φ : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x y
  have hφK : MapsTo φ (Icc 0 1) K := by
    simpa only [φ, mapsTo_iff_image_subset, ← segment_eq_image_lineMap] using
      hf.1.segment_subset hx hy
  have hφd : HasDerivAt (fun s => φ s) (y - x) 0 := by
    simpa only [φ, AffineMap.lineMap_apply_module', one_smul, id] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
  have h := ((hf.comp_affineMap φ).subset hφK (convex_Icc 0 1)).le_slope_of_hasDerivWithinAt
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    ((show HasFDerivWithinAt f f' K (φ 0) by simpa only [φ, AffineMap.lineMap_apply_zero] using hd)
      |>.comp_hasDerivWithinAt 0 hφd.hasDerivWithinAt hφK)
  simp only [slope_def_field, Function.comp_apply, φ, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] at h
  linarith

end Cslib.ForMathlib.ConvexOn

/-- A convex function lies above its tangent hyperplane at any point of differentiability:
`f x + f' (y - x) ≤ f y` for `x y ∈ K`. -/
theorem ConvexOn.add_le_of_hasFDerivAt (hf : ConvexOn ℝ K f) {x y : F} {f' : F →L[ℝ] ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hd : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y :=
  Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hf hx hy hd.hasFDerivWithinAt

/-- A concave function on `ℝ` lies below its tangent line at any point where it is differentiable
within its domain: `f y ≤ f x + d * (y - x)` for `x y ∈ K`. -/
theorem ConcaveOn.le_add_mul_of_hasDerivWithinAt {K : Set ℝ} {f : ℝ → ℝ} {x y d : ℝ}
    (hf : ConcaveOn ℝ K f) (hx : x ∈ K) (hy : y ∈ K) (hd : HasDerivWithinAt f d K x) :
    f y ≤ f x + d * (y - x) := by
  have h :=
    Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hf.neg hx hy hd.neg.hasFDerivWithinAt
  simp only [Pi.neg_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  linarith

/-- Conversely, a function with a subgradient relative to `K` at every point of a convex set `K`
is convex on `K`: if `f x + g x (y - x) ≤ f y` for all `x y ∈ K`, then `f` is convex on `K`. -/
theorem convexOn_of_forall_add_le (hK : Convex ℝ K) {g : F → F →L[ℝ] ℝ}
    (hsub : ∀ x ∈ K, ∀ y ∈ K, f x + g x (y - x) ≤ f y) : ConvexOn ℝ K f := by
  refine ⟨hK, fun x hx y hy a b ha hb hab => ?_⟩
  set p := a • x + b • y
  have h0 : a • (x - p) + b • (y - p) = 0 := by
    simp only [p, show b = 1 - a by linarith]
    module
  have hlin : a * g p (x - p) + b * g p (y - p) = 0 := by
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (g p) h0
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hsub p (hK hx hy ha hb hab) x hx) ha,
    mul_le_mul_of_nonneg_left (hsub p (hK hx hy ha hb hab) y hy) hb,
    show f p = a * f p + b * f p by rw [← add_mul, hab, one_mul]]

/-- A strictly convex function lies strictly above its tangent hyperplane at any point where it is
differentiable within its domain: `f x + f' (y - x) < f y` for `x y ∈ K` with `y ≠ x`. -/
theorem StrictConvexOn.add_lt_of_hasFDerivWithinAt (hf : StrictConvexOn ℝ K f) {x y : F}
    {f' : F →L[ℝ] ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : y ≠ x)
    (hd : HasFDerivWithinAt f f' K x) :
    f x + f' (y - x) < f y := by
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid := hf.2 hx hy hxy.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hsub := Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hf.convexOn hx hm hd
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) by module,
    map_smul, smul_eq_mul] at hsub
  simp only [smul_eq_mul] at hmid
  linarith

/-- A strictly convex function lies strictly above its tangent hyperplane at any point of
differentiability: `f x + f' (y - x) < f y` for `x y ∈ K` with `y ≠ x`. -/
theorem StrictConvexOn.add_lt_of_hasFDerivAt (hf : StrictConvexOn ℝ K f) {x y : F}
    {f' : F →L[ℝ] ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : y ≠ x) (hd : HasFDerivAt f f' x) :
    f x + f' (y - x) < f y :=
  hf.add_lt_of_hasFDerivWithinAt hx hy hxy hd.hasFDerivWithinAt

/-- Conversely, a function with a strict subgradient relative to `K` at every point of a convex set
`K` is strictly convex on `K`: if `f x + g x (y - x) < f y` for all `x y ∈ K` with `y ≠ x`, then
`f` is strictly convex on `K`. -/
theorem strictConvexOn_of_forall_add_lt (hK : Convex ℝ K) {g : F → F →L[ℝ] ℝ}
    (hsub : ∀ x ∈ K, ∀ y ∈ K, y ≠ x → f x + g x (y - x) < f y) : StrictConvexOn ℝ K f := by
  refine ⟨hK, fun x hx y hy hxy a b ha hb hab => ?_⟩
  set p := a • x + b • y
  have hp_eq : AffineMap.lineMap x y b = p := by
    simp only [p, AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
  have hinj := AffineMap.lineMap_injective ℝ hxy
  have hxp : x ≠ p := by
    simpa only [AffineMap.lineMap_apply_zero, hp_eq] using hinj.ne hb.ne
  have hyp : y ≠ p := by
    simpa only [AffineMap.lineMap_apply_one, hp_eq] using hinj.ne (by linarith : (1 : ℝ) ≠ b)
  have h0 : a • (x - p) + b • (y - p) = 0 := by
    simp only [p, show b = 1 - a by linarith]
    module
  have hlin : a * g p (x - p) + b * g p (y - p) = 0 := by
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (g p) h0
  simp only [smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left (hsub p (hK hx hy ha.le hb.le hab) x hx hxp) ha,
    mul_lt_mul_of_pos_left (hsub p (hK hx hy ha.le hb.le hab) y hy hyp) hb,
    show f p = a * f p + b * f p by rw [← add_mul, hab, one_mul]]

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {f : E → ℝ}

/-- The gradient of a convex function within its domain is a subgradient relative to the domain:
`f x + ⟪g, y - x⟫ ≤ f y` for `x y ∈ K`. -/
theorem ConvexOn.add_inner_le_of_hasGradientWithinAt (hf : ConvexOn ℝ K f) {x y g : E}
    (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientWithinAt f g K x) :
    f x + ⟪g, y - x⟫ ≤ f y := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hf hx hy hg.hasFDerivWithinAt

/-- The gradient of a convex function is a subgradient relative to its domain:
`f x + ⟪g, y - x⟫ ≤ f y` for `x y ∈ K`. -/
theorem ConvexOn.add_inner_le_of_hasGradientAt (hf : ConvexOn ℝ K f) {x y g : E} (hx : x ∈ K)
    (hy : y ∈ K) (hg : HasGradientAt f g x) :
    f x + ⟪g, y - x⟫ ≤ f y :=
  hf.add_inner_le_of_hasGradientWithinAt hx hy
    (hasGradientWithinAt_iff_hasFDerivWithinAt.mpr hg.hasFDerivAt.hasFDerivWithinAt)

omit [CompleteSpace E] in
/-- Conversely, a function with a subgradient relative to `K` at every point of a convex set `K`
is convex on `K`: if `f x + ⟪g x, y - x⟫ ≤ f y` for all `x y ∈ K`, then `f` is convex on `K`. -/
theorem convexOn_of_forall_add_inner_le (hK : Convex ℝ K) {g : E → E}
    (hsub : ∀ x ∈ K, ∀ y ∈ K, f x + ⟪g x, y - x⟫ ≤ f y) : ConvexOn ℝ K f :=
  convexOn_of_forall_add_le (g := fun x => innerSL ℝ (g x)) hK fun x hx y hy => by
    simpa only [innerSL_apply_apply] using hsub x hx y hy

omit [CompleteSpace E] in
/-- Bounded subgradients make a function Lipschitz: if `f x + ⟪g x, y - x⟫ ≤ f y` for `x y ∈ K`
and `‖g x‖ ≤ ρ` on `K`, then `|f x - f y| ≤ ρ * ‖x - y‖` for `x y ∈ K`. -/
theorem abs_sub_le_of_forall_add_inner_le {g : E → E} {ρ : ℝ}
    (hsub : ∀ x ∈ K, ∀ y ∈ K, f x + ⟪g x, y - x⟫ ≤ f y) (hg : ∀ x ∈ K, ‖g x‖ ≤ ρ) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) : |f x - f y| ≤ ρ * ‖x - y‖ := by
  have b1 : |⟪g x, y - x⟫| ≤ ρ * ‖x - y‖ := norm_sub_rev x y ▸
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg x hx) (norm_nonneg _))
  have b2 : |⟪g y, x - y⟫| ≤ ρ * ‖x - y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg y hy) (norm_nonneg _))
  rw [abs_le] at b1 b2 ⊢
  exact ⟨by linarith [hsub y hy x hx], by linarith [hsub x hx y hy]⟩

/-- The first-order bound for an `m`-strongly convex function with a gradient within its domain:
`f x + ⟪g, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y` for `x y ∈ K`. -/
theorem StrongConvexOn.add_inner_add_le_of_hasGradientWithinAt {m : ℝ}
    (hf : StrongConvexOn K m f) {x y g : E} (hx : x ∈ K) (hy : y ∈ K)
    (hg : HasGradientWithinAt f g K x) :
    f x + ⟪g, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt
    (strongConvexOn_iff_convex.mp hf) hx hy
    (hg.hasFDerivWithinAt.sub
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasFDerivWithinAt.const_mul (m / 2)))
  simp only [sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, inner_sub_right, real_inner_comm x y]
  linarith

/-- The first-order bound for an `m`-strongly convex function:
`f x + ⟪g, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y` for `x y ∈ K`. -/
theorem StrongConvexOn.add_inner_add_le_of_hasGradientAt {m : ℝ} (hf : StrongConvexOn K m f)
    {x y g : E} (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientAt f g x) :
    f x + ⟪g, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.add_inner_add_le_of_hasGradientWithinAt hx hy
    (hasGradientWithinAt_iff_hasFDerivWithinAt.mpr hg.hasFDerivAt.hasFDerivWithinAt)

end InnerProduct

section RightBoundary

/-- First-order directional derivative nonpositivity for a right-differentiable function at a local
maximum on `[0, ∞)`: if `φ` has right derivative `d` at `0` within `[0, ∞)` and `φ t ≤ φ 0`
eventually as `t → 0⁺`, then `d ≤ 0`. -/
theorem hasDerivWithinAt_nonpos_of_eventually_le {φ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt φ d (Ici 0) 0) (hmax : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ t ≤ φ 0) :
    d ≤ 0 := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    IsLocalMaxOn.hasFDerivWithinAt_nonpos hmax hd.hasFDerivWithinAt
      (one_mem_posTangentConeAt_iff_frequently.2
        (eventually_of_mem self_mem_nhdsWithin Ioi_subset_Ici_self).frequently)

/-- **First-order optimality on `[0, ∞)`**: if `φ` is concave on `[0, ∞)` with derivative `d`
within `[0, ∞)` at `x ≥ 0`, then `x` maximizes `φ` on `[0, ∞)` iff `d ≤ 0`, with `d = 0` when
`x > 0` (complementary slackness). -/
theorem ConcaveOn.isMaxOn_Ici_iff {φ : ℝ → ℝ} {x d : ℝ} (hφ : ConcaveOn ℝ (Ici 0) φ)
    (hx : 0 ≤ x) (hd : HasDerivWithinAt φ d (Ici 0) x) :
    IsMaxOn φ (Ici 0) x ↔ d ≤ 0 ∧ (0 < x → d = 0) := by
  refine ⟨fun hmax => ⟨?_, fun hx0 =>
    (hmax.isLocalMaxOn.isLocalMax (Ici_mem_nhds hx0)).hasDerivAt_eq_zero
      (hd.hasDerivAt (Ici_mem_nhds hx0))⟩, fun ⟨hle, heq⟩ => isMaxOn_iff.2 fun t ht => ?_⟩
  · simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
        (one_mem_posTangentConeAt_iff_frequently.2
          (eventually_of_mem self_mem_nhdsWithin (Ioi_subset_Ici hx)).frequently)
  · have h := hφ.le_add_mul_of_hasDerivWithinAt hx ht hd
    rcases hx.eq_or_lt with rfl | hx0
    · nlinarith [mem_Ici.1 ht]
    · rwa [heq hx0, zero_mul, add_zero] at h

/-- If `a ≥ 0` and any boundary point `a = 0` moves inward (`b ≥ 0`), then `0 ≤ a + t * b` holds
eventually as `t → 0⁺`. -/
theorem eventually_add_mul_nonneg_nhdsGE {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 ≤ b) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ a + t * b := by
  rcases ha.eq_or_lt with rfl | hapos
  · exact eventually_of_mem self_mem_nhdsWithin fun t ht => by
      simpa only [zero_add] using mul_nonneg ht (hb rfl)
  · have hcont : ContinuousAt (fun t : ℝ => a + t * b) 0 := by fun_prop
    have hlt : ∀ᶠ y in 𝓝 (a + 0 * b), 0 < y := by
      simpa only [zero_mul, add_zero] using eventually_gt_nhds hapos
    exact ((hcont.eventually hlt).filter_mono nhdsWithin_le_nhds).mono fun _ => le_of_lt

/-- If `a ≤ c` and any tight point `a = c` moves weakly downward (`b ≤ 0`), then `a + t * b ≤ c`
holds eventually as `t → 0⁺`. -/
theorem eventually_add_mul_le_nhdsGE {a b c : ℝ} (hac : a ≤ c) (hb : a = c → b ≤ 0) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), a + t * b ≤ c :=
  (eventually_add_mul_nonneg_nhdsGE (sub_nonneg.2 hac) fun h0 =>
    neg_nonneg.2 (hb (sub_eq_zero.1 h0).symm)).mono fun _ ht => by linarith

private lemma ConvexOn.continuousOn_derivWithin {s : Set ℝ} {f : ℝ → ℝ} (hs : s.OrdConnected)
    (hconv : ConvexOn ℝ s f) (hdiff : DifferentiableOn ℝ f s) :
    ContinuousOn (derivWithin f s) s := by
  have hmono := hconv.monotoneOn_derivWithin hdiff
  have hord := hs.image_derivWithin hdiff
  intro x hx
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases h : ∃ z ∈ s, derivWithin f s z ≤ b
    · obtain ⟨z, hz, hzb⟩ := h
      obtain ⟨m, hbm, hmx⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := hord.out ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩ ⟨hzb.trans hbm.le, hmx.le⟩
      have hcx : c < x := lt_of_not_ge fun hxc => (hmono hx hc hxc).not_gt (hcm ▸ hmx)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcx), self_mem_nhdsWithin] with y hy hys
      exact hbm.trans_le (hcm ▸ hmono hc hys hy.le)
    · exact eventually_of_mem self_mem_nhdsWithin fun y hy =>
        lt_of_not_ge fun hle => h ⟨y, hy, hle⟩
  · by_cases h : ∃ z ∈ s, b ≤ derivWithin f s z
    · obtain ⟨z, hz, hbz⟩ := h
      obtain ⟨m, hxm, hmb⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := hord.out ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ ⟨hxm.le, hmb.le.trans hbz⟩
      have hxc : x < c := lt_of_not_ge fun hcx => (hmono hc hx hcx).not_gt (hcm ▸ hxm)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxc), self_mem_nhdsWithin] with y hy hys
      exact (hcm ▸ hmono hys hc hy.le).trans_lt hmb
    · exact eventually_of_mem self_mem_nhdsWithin fun y hy =>
        lt_of_not_ge fun hle => h ⟨y, hy, hle⟩

/-- Every convex function differentiable on `(a, ∞)` has a continuous derivative on `(a, ∞)`: near
`x`, `f'` is squeezed between secant slopes through fixed points `z < x` and `x < z`. -/
theorem ConvexOn.continuousOn_deriv_Ioi {a : ℝ} {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioi a) f) (hdiff : DifferentiableOn ℝ f (Ioi a)) :
    ContinuousOn (deriv f) (Ioi a) :=
  (hconv.continuousOn_derivWithin ordConnected_Ioi hdiff).congr fun _ hx =>
    (derivWithin_of_isOpen isOpen_Ioi hx).symm

/-- Every concave function differentiable within `[a, ∞)` has a continuous derivative within
`[a, ∞)` on `[a, ∞)` (automatic `C¹` regularity on a closed half-line). -/
theorem ConcaveOn.continuousOn_derivWithin_Ici {a : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici a) f) (hdiff : DifferentiableOn ℝ f (Ici a)) :
    ContinuousOn (derivWithin f (Ici a)) (Ici a) :=
  (hconc.neg.continuousOn_derivWithin ordConnected_Ici hdiff.neg).neg.congr fun _ _ => by
    simp only [Pi.neg_apply, derivWithin.neg, neg_neg]

end RightBoundary
