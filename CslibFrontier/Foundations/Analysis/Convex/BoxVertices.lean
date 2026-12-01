/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Analysis/Convex/Hull.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Coordinatewise affine maps send a box into the convex hull of the vertex images

Let `F : (ι → ℝ) → E` be **affine in each coordinate separately**: for every point `θ` and
coordinate `i`, the map `x ↦ F (update θ i x)` sends convex combinations to the same convex
combinations. Polynomials in which no variable occurs to a power above one (multi-affine
polynomials, such as `g c` or `R ℓ`) are of this kind, with values in any real vector space. Then
`F` maps the box `Icc lo hi` into the convex hull of the images of its `2 ^ card ι` vertices
(`mem_convexHull_image_of_update_affine`): split one coordinate at a time, writing `θ i` as a
convex combination of `lo i` and `hi i`.

This is the step from component tolerances to a matrix polytope: a state matrix `A (θ)` that is
multi-affine in the parameters lies, over the whole parameter box, in the convex hull of its values
at the corners. A map that is not affine in some coordinate, such as `θ ↦ 1 / θ` or
`θ ↦ θ₁ θ₂ / (θ₁ + θ₂)`, can leave this hull.

## Main results

* `mem_convexHull_image_of_update_affine`: the box lies in the hull of the vertex images.
-/

public section

open Set Function

variable {ι E : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- **A coordinatewise affine map sends a box into the convex hull of its vertex images.** If
`F` is affine in each coordinate separately, then for every `θ` in the box `Icc lo hi` the value
`F θ` is a convex combination of the values `F v` at the vertices `v` of the box, the points with
`v i = lo i` or `v i = hi i` for every `i`. -/
theorem mem_convexHull_image_of_update_affine {F : (ι → ℝ) → E}
    (hF : ∀ (θ : ι → ℝ) (i : ι) (a b s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      F (update θ i (s * a + t * b)) = s • F (update θ i a) + t • F (update θ i b))
    {lo hi θ : ι → ℝ} (hθ : θ ∈ Icc lo hi) :
    F θ ∈ convexHull ℝ (F '' {v | ∀ i, v i = lo i ∨ v i = hi i}) := by
  have := Fintype.ofFinite ι
  set H := convexHull ℝ (F '' {v | ∀ i, v i = lo i ∨ v i = hi i})
  -- Induction on the set `S` of coordinates that are not yet at a vertex value.
  suffices h : ∀ S : Finset ι, ∀ θ ∈ Icc lo hi, (∀ i ∉ S, θ i = lo i ∨ θ i = hi i) → F θ ∈ H from
    h Finset.univ θ hθ fun i hi => absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun θ _ hv => subset_convexHull ℝ _ ⟨θ, fun i => hv i (Finset.notMem_empty i), rfl⟩
  | insert j S _ ih =>
    intro θ hθ hv
    have hlo : lo j ≤ θ j := hθ.1 j
    have hhi : θ j ≤ hi j := hθ.2 j
    -- Moving coordinate `j` to an end of its interval reaches the induction hypothesis.
    have hend : ∀ x, lo j ≤ x → x ≤ hi j → (x = lo j ∨ x = hi j) → F (update θ j x) ∈ H := by
      intro x h₁ h₂ hx
      refine ih _ ⟨fun i => ?_, fun i => ?_⟩ fun i hi => ?_
      · rcases eq_or_ne i j with rfl | h
        · simpa using h₁
        · simpa [update_of_ne h] using hθ.1 i
      · rcases eq_or_ne i j with rfl | h
        · simpa using h₂
        · simpa [update_of_ne h] using hθ.2 i
      · rcases eq_or_ne i j with rfl | h
        · simpa using hx
        · simpa [update_of_ne h] using hv i (by simp [h, hi])
    rcases (hlo.trans hhi).eq_or_lt with heq | hlt
    · have h := hend (θ j) hlo hhi (Or.inl (le_antisymm (heq ▸ hhi) hlo))
      rwa [update_eq_self] at h
    · have hd : 0 < hi j - lo j := sub_pos.2 hlt
      have hs : 0 ≤ (hi j - θ j) / (hi j - lo j) := div_nonneg (sub_nonneg.2 hhi) hd.le
      have ht : 0 ≤ (θ j - lo j) / (hi j - lo j) := div_nonneg (sub_nonneg.2 hlo) hd.le
      have hst : (hi j - θ j) / (hi j - lo j) + (θ j - lo j) / (hi j - lo j) = 1 := by
        field_simp
        ring
      have hc : (hi j - θ j) / (hi j - lo j) * lo j + (θ j - lo j) / (hi j - lo j) * hi j =
          θ j := by
        field_simp
        ring
      have h := hF θ j (lo j) (hi j) _ _ hs ht hst
      rw [hc, update_eq_self] at h
      rw [h]
      exact convex_convexHull ℝ _ (hend _ le_rfl hlt.le (Or.inl rfl))
        (hend _ hlt.le le_rfl (Or.inr rfl)) hs ht hst
