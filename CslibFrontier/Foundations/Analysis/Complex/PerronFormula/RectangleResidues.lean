/-
Copyright (c) 2026 PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.PerronFormula.Rectangle
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Cauchy rectangle integrals, simple-pole residues, and contour shifts

Unregistered `Cslib.ForMathlib` infrastructure for contour integration along axis-parallel
rectangles (`RectangleIntegral`, `RectangleIntegral'`) and vertical lines (`VerticalIntegral`,
`VerticalIntegral'`), Cauchy-Goursat rectangle vanishing, Cauchy's residue theorem for a single
simple pole on a rectangle (`residueTheoremOnRectangleWithSimplePole`), and truncated vertical
contour shifting through a single simple pole.

Adapted from `ResidueCalcOnRectangles.lean` and the general contour-shift lemmas of
`PerronFormula.lean` in `PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0), using Mathlib's `DifferentiableOn ℂ`
directly and replacing square-shrinking scaffolding with direct evaluation via
`residueTheoremInRectangle`. These declarations are library infrastructure and are not registered
as formalizations of a cited source.

## Main definitions

* `Cslib.ForMathlib.Complex.HIntegral`, `VIntegral`, `RectangleIntegral`, `RectangleIntegral'`:
  horizontal, vertical, and counterclockwise boundary integrals on `Rectangle z w`.
* `Cslib.ForMathlib.Complex.VerticalIntegral`, `VerticalIntegral'`: vertical line integrals
  `I • ∫ t : ℝ, f (σ + t * I)` and `(2 * π * I)⁻¹ • VerticalIntegral f σ`.
* `Cslib.ForMathlib.Complex.RectangleBorderIntegrable`: interval integrability on all four sides.

## Main results

* `Cslib.ForMathlib.Complex.rectangleIntegral_eq_zero_of_differentiableOn`: Cauchy-Goursat
  vanishing on rectangles.
* `Cslib.ForMathlib.Complex.residueTheoremInRectangle`: evaluation of `c / (s - p)` on any
  positively oriented rectangle enclosing `p`.
* `Cslib.ForMathlib.Complex.residueTheoremOnRectangleWithSimplePole`: single-pole residue theorem
  from `(f - fun s => A / (s - p)) =O[𝓝[≠] p] 1`.
* `Cslib.ForMathlib.Complex.tendsto_truncated_vertical_shift_with_simple_pole`: vertical contour
  shift through a single simple pole with symmetric truncation on the left line.
* `Cslib.ForMathlib.Complex.verticalIntegral'_sub_eq_of_simple_pole`: full vertical contour
  shift through a single simple pole when both vertical lines are integrable.

## References

* Adapted from `PrimeNumberTheoremAnd` (commit
  `471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0).
* `[Perron1908]`, §4 (pp. 114–116, Hilfssatz eqs. (19) and (22) for `e^{-λz} / (z - γ)` on a
  half-strip), cited as historical background for rectangle contour shifting; general simple-pole
  rectangle residue theorems do not appear in `[Perron1908]`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Cslib.ForMathlib.Complex

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
  {z w : ℂ} {x x₁ x₂ y y₁ y₂ σ : ℝ}

/-- Integral along the horizontal segment from `x₁ + y * I` to `x₂ + y * I`. -/
@[expose] noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
  ∫ x in x₁..x₂, f (x + y * I)

/-- Integral along the vertical segment from `x + y₁ * I` to `x + y₂ * I`. -/
@[expose] noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
  I • ∫ y in y₁..y₂, f (x + y * I)

/-- Counterclockwise boundary integral of `f` around `Rectangle z w`. -/
@[expose] noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
  HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- Normalized boundary integral `(2 * π * I)⁻¹ • RectangleIntegral f z w`. -/
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
  (1 / (2 * Real.pi * I)) • RectangleIntegral f z w

/-- Vertical line integral `I • ∫ t : ℝ, f (σ + t * I)`. -/
@[expose] noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
  I • ∫ t : ℝ, f (σ + t * I)

/-- Normalized vertical line integral `(2 * π * I)⁻¹ • VerticalIntegral f σ`. -/
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
  (1 / (2 * Real.pi * I)) • VerticalIntegral f σ

/-- Predicate asserting `IntervalIntegrable` along all four sides of `RectangleBorder z w`. -/
@[expose] def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem HIntegral_symm : HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y :=
  intervalIntegral.integral_symm _ _

theorem VIntegral_symm : VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, intervalIntegral.integral_symm y₁ y₂, smul_neg, neg_neg]

/-- Cauchy-Goursat theorem on rectangles: if `f` is complex-differentiable on a domain containing
`Rectangle z w`, its rectangle integral vanishes. -/
theorem rectangleIntegral_eq_zero_of_differentiableOn {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (hf.mono hU)

theorem rectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral HIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine intervalIntegral.integral_congr fun _ _ => h ?_
  · exact Or.inl (Or.inl (Or.inl ⟨by simpa, by simp⟩))
  · exact Or.inl (Or.inr ⟨by simpa, by simp⟩)
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl (Or.inl (Or.inr ⟨by simp, by simpa⟩))

theorem rectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', rectangleIntegral_congr h]

private theorem sub_I_mul_re (x y : ℝ) : ((x : ℂ) - I * (y : ℂ)).re = x := by
  simp

private theorem sub_I_mul_im (x y : ℝ) : ((x : ℂ) - I * (y : ℂ)).im = -y := by
  simp

private theorem add_I_mul_re (x y : ℝ) : ((x : ℂ) + I * (y : ℂ)).re = x := by
  simp

private theorem add_I_mul_im (x y : ℝ) : ((x : ℂ) + I * (y : ℂ)).im = y := by
  simp

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

theorem rectangleIntegral_translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem rectangleIntegral'_translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', rectangleIntegral_translate]

theorem rectangleIntegral_add (hf : RectangleBorderIntegrable f z w)
    (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  module

omit [NormedSpace ℂ E] in
theorem rectangleBorderIntegrable_of_continuousOn (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

end Integrals

section SinglePole

private theorem inv_re_add_im (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

private theorem sq_add_sq_ne_zero {x y : ℝ} (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

private theorem integral_self_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x => Real.log (x ^ 2 + y ^ 2) / 2
  have hd (x : ℝ) : HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    have h1 := (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x)
    convert ((h1.add_const (y ^ 2)).log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have hc : Continuous (deriv F) := by
    have hfun : deriv F = fun x => x / (x ^ 2 + y ^ 2) := funext fun x => (hd x).deriv
    rw [hfun]
    exact continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
      fun _ => sq_add_sq_ne_zero hy
  simp_rw [← (hd _).deriv]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => (hd x).differentiableAt)
    (hc.intervalIntegrable _ _)

private theorem integral_const_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← intervalIntegral.mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  refine intervalIntegral.integral_congr fun x _ => ?_
  field_simp
  ring

private theorem integral_const_div_self_add_im {A : ℂ} {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
        A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have heq (x : ℝ) : A / (x + y * I) =
      A * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - A * I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, inv_re_add_im]
    push_cast
    ring
  have hcont1 : Continuous fun x : ℝ => (x / (x ^ 2 + y ^ 2) : ℝ) :=
    continuous_id.div (continuous_id.pow 2 |>.add continuous_const) fun _ => sq_add_sq_ne_zero hy
  have hcont2 : Continuous fun x : ℝ => (y / (x ^ 2 + y ^ 2) : ℝ) :=
    continuous_const.div (continuous_id.pow 2 |>.add continuous_const) fun _ => sq_add_sq_ne_zero hy
  have hi1 : IntervalIntegrable (fun x : ℝ => A * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume x₁ x₂ :=
    (continuous_const.mul (continuous_ofReal.comp hcont1)).intervalIntegrable _ _
  have hi2 :
      IntervalIntegrable (fun x : ℝ => A * I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) volume x₁ x₂ :=
    (continuous_const.mul (continuous_ofReal.comp hcont2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun x _ => heq x, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
  push_cast
  rfl

private theorem integral_const_div_re_add_self {A : ℂ} {x y₁ y₂ : ℝ} (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
        A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have hrew (y : ℝ) : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have hmul : (x : ℂ) + y * I = I * (↑y + ↑(-x) * I) := by
      calc (x : ℂ) + y * I = ↑y * I - ↑x * (I * I) := by rw [I_mul_I]; ring
        _ = I * (↑y + ↑(-x) * I) := by push_cast; ring
    rw [div_div, hmul]
  rw [intervalIntegral.integral_congr fun y _ => hrew y,
    integral_const_div_self_add_im (neg_ne_zero.mpr hx)]

private theorem residueTheoremAtOrigin {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * Real.pi * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne',
    integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne']
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := Real.arctan_inv_of_neg (mul_neg_of_pos_of_neg h3 (inv_lt_zero.mpr h2))
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := Real.arctan_inv_of_neg (mul_neg_of_neg_of_pos h1 (inv_pos.mpr h4))
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := Real.arctan_inv_of_pos (mul_pos_of_neg_of_neg h1 (inv_lt_zero.mpr h2))
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := Real.arctan_inv_of_pos (mul_pos h3 (inv_pos.mpr h4))
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, Real.arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

/-- Cauchy's residue formula for a pure simple-pole kernel `c / (s - p)` on a positively oriented
rectangle enclosing `p`. -/
theorem residueTheoremInRectangle {z w p c : ℂ} (hzre : z.re ≤ w.re) (hzim : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le hzre, uIoo_of_le hzim, mem_reProdIm,
    mem_Ioo] at hp
  rw [rectangleIntegral'_translate, RectangleIntegral', residueTheoremAtOrigin]
  · simp only [smul_eq_mul]
    field_simp
  all_goals simp [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

private theorem bddAbove_norm_on_nhds_compl_of_isBigO {f : ℂ → ℂ} {p : ℂ}
    (hf : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  obtain ⟨c, hc⟩ := hf.bound
  simp only [Pi.one_apply, norm_one, mul_one, Filter.Eventually, nhdsWithin,
    mem_inf_principal'] at hc
  obtain ⟨U, hU, Uopen, hpU⟩ := mem_nhds_iff.mp hc
  refine ⟨U, Uopen.mem_nhds hpU, c, fun y hy => ?_⟩
  obtain ⟨x, ⟨hxU, hxp⟩, rfl⟩ := hy
  have hfx := hU hxU
  simp only [Set.mem_union, Set.mem_compl_iff, not_not, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hfx
  exact hfx.resolve_left hxp

private theorem bddAbove_norm_on_rectangle_diff {z w p : ℂ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Rectangle z w \ {p})) (hnear : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, hV, hVb⟩ := bddAbove_norm_on_nhds_compl_of_isBigO hnear
  obtain ⟨W, hWV, Wopen, hpW⟩ := mem_nhds_iff.mp hV
  have hsplit : Rectangle z w \ {p} = (Rectangle z w \ W) ∪ ((Rectangle z w ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    exact ⟨fun ⟨hxR, hxp⟩ => by by_cases hxW : x ∈ W <;> tauto,
      fun h => h.elim (fun ⟨hxR, hxW⟩ => ⟨hxR, fun heq => hxW (heq ▸ hpW)⟩)
        (fun ⟨⟨hxR, _⟩, hxp⟩ => ⟨hxR, hxp⟩)⟩
  rw [hsplit, image_union]
  refine BddAbove.union ?_
    (hVb.mono (image_mono (sdiff_subset_sdiff_left (inter_subset_right.trans hWV))))
  exact ((IsCompact.reProdIm isCompact_uIcc isCompact_uIcc).diff Wopen).bddAbove_image
    (hcont.norm.mono (sdiff_subset_sdiff_right (by simpa)))

/-- Cauchy's residue theorem on a positively oriented rectangle for a function with a single
isolated simple pole at `p` in the interior, specified via `(f - A / (· - p)) =O[𝓝[≠] p] 1`. -/
theorem residueTheoremOnRectangleWithSimplePole {f : ℂ → ℂ} {z w p A : ℂ}
    (hzre : z.re ≤ w.re) (hzim : z.im ≤ w.im) (hp : Rectangle z w ∈ 𝓝 p)
    (hf : DifferentiableOn ℂ f (Rectangle z w \ {p}))
    (hnear : (f - fun s => A / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  let g : ℂ → ℂ := f - fun s => A / (s - p)
  have hg : DifferentiableOn ℂ g (Rectangle z w \ {p}) := hf.sub fun s hs =>
    DifferentiableWithinAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hs.2)
  let gExt : ℂ → ℂ := Function.update g p (limUnder (𝓝[{p}ᶜ] p) g)
  have hgExt : DifferentiableOn ℂ gExt (Rectangle z w) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hp hg
      (bddAbove_norm_on_rectangle_diff hg.continuousOn hnear)
  have hpBorder : p ∉ RectangleBorder z w := not_mem_rectangleBorder_of_rectangle_mem_nhds hp
  have hEqBorder : Set.EqOn f (gExt + fun s => A / (s - p)) (RectangleBorder z w) := by
    intro s hs
    have hsp : s ≠ p := fun h => hpBorder (h ▸ hs)
    simp [gExt, Function.update_of_ne hsp, g]
  have hpoleInt : RectangleBorderIntegrable (fun s => A / (s - p)) z w :=
    rectangleBorderIntegrable_of_continuousOn <| by
      refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
      intro s hs hsub
      exact hpBorder (sub_eq_zero.mp hsub ▸ hs)
  have hgInt : RectangleBorderIntegrable gExt z w :=
    rectangleBorderIntegrable_of_continuousOn
      (hgExt.continuousOn.mono (rectangleBorder_subset_rectangle z w))
  rw [rectangleIntegral'_congr hEqBorder, RectangleIntegral',
    rectangleIntegral_add hgInt hpoleInt, smul_add,
    rectangleIntegral_eq_zero_of_differentiableOn hgExt subset_rfl, smul_zero, zero_add]
  exact residueTheoremInRectangle hzre hzim hp

end SinglePole

section VerticalShift

/-- As `T → ∞`, the rectangle integral over `[σ, σ'] × [-T, T]` converges to the difference of
vertical integrals `VerticalIntegral f σ' - VerticalIntegral f σ` when the horizontal integrals
vanish at `±∞` and both vertical lines are integrable. -/
theorem rectangleIntegral_tendsTo_verticalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {σ σ' : ℝ} {f : ℂ → E}
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ => f (σ + y * I))
    (hright : Integrable fun y : ℝ => f (σ' + y * I)) :
    Tendsto (fun T : ℝ => RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_I_mul_re, add_I_mul_re, sub_I_mul_im, add_I_mul_im]
  refine Tendsto.sub ?_
    ((intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I)
  rw [← zero_add (VerticalIntegral f σ'), ← zero_sub_zero]
  exact ((hbot.comp tendsto_neg_atTop_atBot).sub htop).add
    ((intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I)

/-- Contour shift along a holomorphic vertical strip: two vertical integrals agree when `f` is
holomorphic on `[[σ, σ']] ×ℂ univ` and horizontal segments vanish at `±∞`. -/
theorem verticalIntegral_eq_verticalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {σ σ' : ℝ} {f : ℂ → E}
    (hf : DifferentiableOn ℂ f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ => f (σ + y * I))
    (hright : Integrable fun y : ℝ => f (σ' + y * I)) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  have hzero : ∀ T : ℝ, RectangleIntegral f (σ - I * T) (σ' + I * T) = 0 := fun T =>
    rectangleIntegral_eq_zero_of_differentiableOn hf fun z hz => ⟨by simpa using hz.1, trivial⟩
  rw [← zero_add (VerticalIntegral f σ), ← eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun T => (hzero T).symm)
    (rectangleIntegral_tendsTo_verticalIntegral hbot htop hleft hright)

private theorem tendsto_vIntegral'_of_integrable {σ : ℝ} {f : ℂ → ℂ}
    (hf : Integrable fun y : ℝ => f (σ + y * I)) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (VerticalIntegral' f σ)) := by
  simpa [VIntegral, VerticalIntegral', VerticalIntegral] using
    ((intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id).const_smul
      I).const_smul (1 / (2 * Real.pi * I) : ℂ)

/-- Truncated contour shift through a single simple pole: the left vertical integral stays as the
symmetric truncation `(2πi)⁻¹ ∫_{-T}^{T} f(σ + it) i dt`, and only the right line is required
to be Bochner integrable. -/
theorem tendsto_truncated_vertical_shift_with_simple_pole {σ σ' : ℝ} {f : ℂ → ℂ} {p A : ℂ}
    (hσ : σ < p.re ∧ p.re < σ') (hf : DifferentiableOn ℂ f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole : (f - fun s => A / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hright : Integrable fun y : ℝ => f (σ' + y * I)) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (VerticalIntegral' f σ' - A)) := by
  have hrect : ∀ᶠ T : ℝ in atTop,
      RectangleIntegral' f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
    filter_upwards [eventually_gt_atTop (|p.im| + 1)] with T hT
    have hTabs : |p.im| < T := by linarith
    have hTlt : -T < T := by linarith [abs_nonneg p.im]
    refine residueTheoremOnRectangleWithSimplePole
      (by simp only [sub_I_mul_re, add_I_mul_re]; exact (hσ.1.trans hσ.2).le)
      (by simp only [sub_I_mul_im, add_I_mul_im]; exact hTlt.le) ?_ ?_ hpole
    · rw [rectangle_mem_nhds_iff]
      simp only [mem_reProdIm, sub_I_mul_re, add_I_mul_re, sub_I_mul_im, add_I_mul_im,
        uIoo_of_lt (hσ.1.trans hσ.2), uIoo_of_lt hTlt]
      exact ⟨hσ, abs_lt.mp hTabs⟩
    · refine hf.mono (sdiff_subset_sdiff (fun z hz => ?_) subset_rfl)
      rw [Rectangle] at hz
      simp only [sub_I_mul_re, add_I_mul_re, uIcc_of_le (hσ.1.trans hσ.2).le, mem_reProdIm] at hz
      exact ⟨hz.1, trivial⟩
  have hbotT : Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • HIntegral f σ σ' (-T))
      atTop (𝓝 0) := by
    simpa [HIntegral] using
      (hbot.comp tendsto_neg_atTop_atBot).const_smul (1 / (2 * Real.pi * I) : ℂ)
  have htopT : Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • HIntegral f σ σ' T)
      atTop (𝓝 0) := by
    simpa [HIntegral] using htop.const_smul (1 / (2 * Real.pi * I) : ℂ)
  have hlim : Tendsto (fun T : ℝ =>
      (1 / (2 * Real.pi * I) : ℂ) • HIntegral f σ σ' (-T) -
        (1 / (2 * Real.pi * I) : ℂ) • HIntegral f σ σ' T +
        (1 / (2 * Real.pi * I) : ℂ) • VIntegral f σ' (-T) T - A)
      atTop (𝓝 (VerticalIntegral' f σ' - A)) := by
    simpa [sub_zero, zero_add] using
      ((hbotT.sub htopT).add (tendsto_vIntegral'_of_integrable hright)).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hrect] with T hT
  have hT' : (1 / (2 * Real.pi * I) : ℂ) •
      RectangleIntegral f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
    simpa [RectangleIntegral'] using hT
  rw [← hT']
  simp only [RectangleIntegral, sub_I_mul_re, add_I_mul_re, sub_I_mul_im, add_I_mul_im]
  module

/-- Full vertical contour shift through a single simple pole when both vertical lines are
Bochner integrable: `VerticalIntegral' f σ' - VerticalIntegral' f σ = A`, or equivalently
`VerticalIntegral' f σ' = A + VerticalIntegral' f σ`. -/
theorem verticalIntegral'_sub_eq_of_simple_pole {σ σ' : ℝ} {f : ℂ → ℂ} {p A : ℂ}
    (hσ : σ < p.re ∧ p.re < σ') (hf : DifferentiableOn ℂ f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole : (f - fun s => A / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ => f (σ + y * I))
    (hright : Integrable fun y : ℝ => f (σ' + y * I)) :
    VerticalIntegral' f σ' = A + VerticalIntegral' f σ := by
  have hL : Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (VerticalIntegral' f σ)) :=
    tendsto_vIntegral'_of_integrable hleft
  have heq := tendsto_nhds_unique hL
    (tendsto_truncated_vertical_shift_with_simple_pole hσ hf hpole hbot htop hright)
  exact eq_add_of_sub_eq' heq.symm

end VerticalShift

/-! ### Checked boundary and orientation witnesses -/

/-- Single simple pole at `0` inside `[-1 - I, 1 + I]`: `RectangleIntegral' (fun s => 1 / s)`
evaluates to `1`. -/
private example : RectangleIntegral' (fun s : ℂ => 1 / s) (-1 - I) (1 + I) = 1 := by
  have h0 : (fun s : ℂ => (1 : ℂ) / (s - 0)) = fun s : ℂ => 1 / s := by ext s; simp
  rw [← h0]
  exact residueTheoremInRectangle (p := 0) (c := 1) (by norm_num) (by norm_num)
    (by
      rw [rectangle_mem_nhds_iff, uIoo_of_lt (by norm_num), uIoo_of_lt (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)

/-- Reversing the real endpoints flips orientation: `RectangleIntegral' (fun s => 1 / s) (1 - I)
(-1 + I) = -1 ≠ 1`. -/
private example : RectangleIntegral' (fun s : ℂ => 1 / s) (1 - I) (-1 + I) = -1 := by
  have h : RectangleIntegral' (fun s : ℂ => 1 / s) (1 - I) (-1 + I) =
      -RectangleIntegral' (fun s : ℂ => 1 / s) (-1 - I) (1 + I) := by
    rw [RectangleIntegral', RectangleIntegral', ← smul_neg]
    congr 1
    simpa [sub_eq_add_neg] using rectangleIntegral_symm_re (fun s : ℂ => 1 / s) (-1 - I) (1 + I)
  have hpos : RectangleIntegral' (fun s : ℂ => 1 / s) (-1 - I) (1 + I) = 1 := by
    have h0 : (fun s : ℂ => (1 : ℂ) / (s - 0)) = fun s : ℂ => 1 / s := by ext s; simp
    rw [← h0]
    exact residueTheoremInRectangle (p := 0) (c := 1) (by norm_num) (by norm_num)
      (by
        rw [rectangle_mem_nhds_iff, uIoo_of_lt (by norm_num), uIoo_of_lt (by norm_num)]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  rw [h, hpos]

end Cslib.ForMathlib.Complex
