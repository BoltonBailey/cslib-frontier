/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Calculus/MeanValue.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with a Lipschitz derivative

A differentiable function `f : E → ℝ` whose derivative is `β`-Lipschitz (a *`β`-smooth* function
[ShalevShwartzBenDavid2014, Definition 12.8]) lies below its first-order approximation plus
`β/2 ‖y - x‖²`, and when it is nonnegative its derivative is bounded by its value.

## Main results

* `Cslib.ForMathlib.image_le_of_lipschitzOnWith_hasFDerivWithinAt`: the convex-domain quadratic
  upper bound `f y ≤ f x + f' x (y - x) + β/2 ‖y - x‖²` for `HasFDerivWithinAt` and
  `LipschitzOnWith` on a convex set `s`.
* `Cslib.ForMathlib.image_le_of_lipschitzWith_hasFDerivAt`: the global quadratic upper bound
  `f y ≤ f x + f' x (y - x) + β/2 ‖y - x‖²` [ShalevShwartzBenDavid2014, (12.5)].
* `Cslib.ForMathlib.norm_sq_le_of_lipschitzWith_hasFDerivAt`: *self-boundedness*: if moreover
  `f ≥ 0`, then `‖f' x‖² ≤ 2β f x` [ShalevShwartzBenDavid2014, (12.6)].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 12.1.3
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cslib.ForMathlib

/-- **The convex-domain quadratic upper bound for a Lipschitz derivative**: if `s` is convex,
`f` has derivative `f' x` within `s` at every `x ∈ s`, and `f'` is `β`-Lipschitz on `s`, then
`f y ≤ f x + f' x (y - x) + β/2 ‖y - x‖²` for all `x, y ∈ s`. -/
theorem image_le_of_lipschitzOnWith_hasFDerivWithinAt {s : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {β : NNReal} (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hlip : LipschitzOnWith β f' s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + f' x (y - x) + β / 2 * ‖y - x‖ ^ 2 := by
  set h := y - x
  set seg : ℝ → E := fun t => x + t • h
  have hseg : MapsTo seg (Icc (0 : ℝ) 1) s := fun t ht => by
    convert hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
    simp only [seg, h, smul_sub, sub_smul, one_smul]
    abel
  -- Along the segment, `φ t = f (x + t h) - t f' x h` grows at most like `β t² ‖h‖² / 2`.
  set φ : ℝ → ℝ := fun t => f (seg t) - t * f' x h
  set φ' : ℝ → ℝ := fun t => f' (seg t) h - f' x h
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht => by
    have hseg_d : HasDerivWithinAt seg h (Icc (0 : ℝ) 1) t := by
      simpa only [one_smul, seg, id_eq] using
        (((hasDerivAt_id t).smul_const h).const_add x).hasDerivWithinAt
    exact ((hf (seg t) (hseg ht)).comp_hasDerivWithinAt t hseg_d hseg).fun_sub
      (hasDerivAt_mul_const (f' x h)).hasDerivWithinAt
  set B : ℝ → ℝ := fun t => f x + β / 2 * ‖h‖ ^ 2 * t ^ 2
  have hB (t : ℝ) : HasDerivAt B (β * ‖h‖ ^ 2 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul ((β : ℝ) / 2 * ‖h‖ ^ 2)).const_add (f x) using 1
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, φ' t ≤ β * ‖h‖ ^ 2 * t := fun t ht => by
    have hdist : ‖f' (seg t) - f' x‖ ≤ β * (t * ‖h‖) := by
      simpa only [seg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] using
        hlip.dist_le_mul (seg t) (hseg ⟨ht.1, ht.2.le⟩) x hx
    calc φ' t = (f' (seg t) - f' x) h := by simp [φ']
      _ ≤ ‖f' (seg t) - f' x‖ * ‖h‖ :=
        (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ β * (t * ‖h‖) * ‖h‖ := by gcongr
      _ = β * ‖h‖ ^ 2 * t := by ring
  have key := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht => (hφ t ht).continuousWithinAt)
    (fun t ht => (hφ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (by simp [φ, B, seg])
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  simp only [φ, B, seg, one_smul, one_mul, one_pow, mul_one, h, add_sub_cancel] at key
  linarith

/-- **The quadratic upper bound for a Lipschitz derivative** [ShalevShwartzBenDavid2014, (12.5)]:
if `f` has derivative `f' x` at every `x` and `f'` is `β`-Lipschitz, then
`f y ≤ f x + f' x (y - x) + β/2 ‖y - x‖²`. -/
theorem image_le_of_lipschitzWith_hasFDerivAt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {β : NNReal}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hlip : LipschitzWith β f') (x y : E) :
    f y ≤ f x + f' x (y - x) + β / 2 * ‖y - x‖ ^ 2 :=
  image_le_of_lipschitzOnWith_hasFDerivWithinAt convex_univ
    (fun z _ => (hf z).hasFDerivWithinAt) hlip.lipschitzOnWith (mem_univ x) (mem_univ y)

/-- **Self-boundedness** [ShalevShwartzBenDavid2014, (12.6)]: if `f ≥ 0` has derivative `f' x` at
every `x` and `f'` is `β`-Lipschitz, then `‖f' x‖² ≤ 2β f x`. -/
theorem norm_sq_le_of_lipschitzWith_hasFDerivAt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {β : NNReal}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hlip : LipschitzWith β f') (hf0 : ∀ x, 0 ≤ f x)
    (x : E) : ‖f' x‖ ^ 2 ≤ 2 * β * f x := by
  have hfx := hf0 x
  -- In each direction `h`, `0 ≤ f (x + s h) ≤ f x + s f' x h + β/2 s² ‖h‖²` for every `s`, so the
  -- discriminant `(f' x h)² - 2β ‖h‖² f x` of this quadratic in `s` is nonpositive.
  have hdir (h : E) : |f' x h| ≤ √(2 * β * f x) * ‖h‖ := by
    have hq (s : ℝ) : 0 ≤ (β / 2 * ‖h‖ ^ 2) * (s * s) + f' x h * s + f x := by
      have := image_le_of_lipschitzWith_hasFDerivAt hf hlip x (x + s • h)
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at this
      nlinarith [hf0 (x + s • h)]
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hop : ‖f' x‖ ≤ √(2 * β * f x) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h =>
      Real.norm_eq_abs _ ▸ hdir h
  calc ‖f' x‖ ^ 2 ≤ √(2 * β * f x) ^ 2 := by gcongr
    _ = 2 * β * f x := Real.sq_sqrt (by positivity)

end Cslib.ForMathlib
