/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.ProjectionRows

/-!
# Upper convex hulls and finite halfspace models

Defines the upward-closed convex hull `Cslib.Polyhedra.Hirsch.Layer.upperHull` of a finite set of
nonnegative vectors in `Values V`, shows that every extreme point lies among its generators
(`Cslib.Polyhedra.Hirsch.Layer.upper_vertex`), and constructs by iterative Fourier–Motzkin joins a
nonnegative halfspace representation (`Cslib.Polyhedra.Hirsch.Layer.Models`) of bounded size
`Cslib.Polyhedra.Hirsch.Layer.costRows V s.card` (`upper_model`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.upperHull`: upward closure of the convex hull of a finite set in
  `Values V`.
* `Cslib.Polyhedra.Hirsch.Layer.axes`: coordinate-nonnegativity halfspaces `(Pi.single l 1, 0)`.
* `Cslib.Polyhedra.Hirsch.Layer.Models`: certificate that a nonnegative halfspace system containing
  `axes V` cuts out `upperHull s`.
* `Cslib.Polyhedra.Hirsch.Layer.costRows`: iterated quadratic row-count recurrence for upper-hull
  halfspace models.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.upper_mem`, `Cslib.Polyhedra.Hirsch.Layer.upper_bound`,
  `Cslib.Polyhedra.Hirsch.Layer.upper_vertex`: generator membership, monotone linear lower bounds,
  and inclusion of extreme points of `upperHull s` in `s`.
* `Cslib.Polyhedra.Hirsch.Layer.axis_mem`, `Cslib.Polyhedra.Hirsch.Layer.costRows_mono`: membership
  in `axes V` and monotonicity of `costRows V`.
* `Cslib.Polyhedra.Hirsch.Layer.upper_model`: every finite set `s` of nonnegative vectors admits a
  `Models rows s` representation with at most `costRows V s.card` rows.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.UpperHull` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {V : ℕ}

/-- Upward closure `{x | ∃ y ∈ convexHull ℝ s, y ≤ x}` of the convex hull of `s`. -/
def upperHull (s : Finset (Values V)) : Set (Values V) :=
  {x | ∃ y ∈ convexHull ℝ (s : Set (Values V)), y ≤ x}

/-- Every generator `v ∈ s` lies in `upperHull s`. -/
theorem upper_mem {s : Finset (Values V)} {v : Values V} (hv : v ∈ s) : v ∈ upperHull s :=
  ⟨v, subset_convexHull _ _ hv, le_rfl⟩

/-- If `0 ≤ c` and `a ≤ dot c y` for all `y ∈ s`, then `a ≤ dot c x` on all of `upperHull s`. -/
theorem upper_bound {s : Finset (Values V)} {x c : Values V} {a : ℝ}
    (hc : 0 ≤ c) (hs : ∀ y ∈ s, a ≤ dot c y) (hx : x ∈ upperHull s) : a ≤ dot c x := by
  obtain ⟨y, hy, hh⟩ := hx
  exact le_trans
    (convexHull_min (show (s : Set (Values V)) ⊆ {y | a ≤ dot c y} from hs)
      ((convex_Ici a).linear_preimage (dot c)) hy)
    (dot_mono hc hh)

/-- Every extreme point of `upperHull s` belongs to the generating set `s`. -/
theorem upper_vertex {s : Finset (Values V)} {x : Values V}
    (hx : x ∈ (upperHull s).extremePoints ℝ) :
    x ∈ s := by
  obtain ⟨y, hy, hle⟩ := hx.1
  have he : y = x := by
    have hp : x ∈ openSegment ℝ y (x + x - y) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    apply (mem_extremePoints.mp hx).2 y ⟨y, hy, le_rfl⟩ (x + x - y) _ hp |>.1
    exact ⟨y, hy, fun l => by change y l ≤ x l + x l - y l; linarith [hle l]⟩
  subst y
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  exact mem_extremePoints.mpr ⟨hy, fun u hu v hv hh =>
    (mem_extremePoints.mp hx).2 u ⟨u, hu, le_rfl⟩ v ⟨v, hv, le_rfl⟩ hh⟩

/-- Finite set of coordinate-nonnegativity halfspaces `(Pi.single l 1, 0)` for `l : Fin V`. -/
def axes (V : ℕ) : Finset (Halfspace V) := Finset.univ.image (fun l => (Pi.single l 1, 0))

/-- Each coordinate-nonnegativity halfspace `(Pi.single l 1, 0)` lies in `axes V`. -/
theorem axis_mem (l : Fin V) : (Pi.single l 1, 0) ∈ axes V :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Every standard basis vector `Pi.single l 1` is entrywise nonnegative. -/
private theorem axis_nonneg (l : Fin V) : (0 : Values V) ≤ Pi.single l 1 := by
  intro j
  simp only [Pi.zero_apply, Pi.single_apply]
  split <;> norm_num

/-- Certificate that `rows` contains `axes V`, has nonnegative normals, and cuts out
`above rows = upperHull s`. -/
structure Models (rows : Finset (Halfspace V)) (s : Finset (Values V)) : Prop where
  /-- Inclusion of all coordinate-nonnegativity halfspaces `axes V` in `rows`. -/
  proj : axes V ⊆ rows
  /-- Entrywise nonnegativity of every halfspace normal vector in `rows`. -/
  nonneg : ∀ r ∈ rows, 0 ≤ r.1
  /-- Equality `above rows = upperHull s` between the halfspace polyhedron and the upper hull. -/
  body : above rows = upperHull s

/-- Adjoining a nonnegative point `v` via `joinRows rows v` extends `Models rows s` to a model of
`insert v s`. -/
private theorem Models.join {rows : Finset (Halfspace V)} {s : Finset (Values V)} (model
    : Models rows s)
    {v : Values V} (hv : 0 ≤ v) : Models (joinRows rows v) (insert v s) := by
  classical
  have hn := join_nonneg v model.nonneg
  refine ⟨?_, hn, Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨_, model.proj (axis_mem l), ?_⟩
    simp [min_eq_left (show 0 ≤ v l from hv l)]
  · intro x hx
    obtain ⟨t, ⟨ht, ht'⟩, hh⟩ := (join_iff ..).mp hx
    have ins : v ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) := subset_convexHull _ _ (by simp)
    rcases ht'.eq_or_lt with rfl | ht'
    · refine ⟨v, ins, fun l => ?_⟩
      simpa [residual] using hh _ (model.proj (axis_mem l))
    · let y := (1 - t)⁻¹ • (x - t • v)
      have hy : y ∈ above rows := by
        intro r hr
        have hb := hh r hr
        unfold residual at hb
        simp only [y, map_smul, map_sub, smul_eq_mul]
        rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht')]
        linarith
      obtain ⟨z, hz, hzy⟩ := model.body ▸ hy
      have hz' : z ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) :=
        convexHull_mono (by simp) hz
      refine ⟨t • v + (1 - t) • z, convex_convexHull ℝ _ ins hz' ht (by linarith) (by ring),
        fun l => ?_⟩
      have hb : z l ≤ (1 - t)⁻¹ * (x l - t * v l) := hzy l
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht')] at hb
      change t * v l + (1 - t) * z l ≤ x l
      linarith
  · intro x hx r hr
    apply upper_bound (hn _ hr) _ hx
    intro y hy
    suffices y ∈ above (joinRows rows v) from this _ hr
    apply (join_iff ..).mpr
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨1, by simp, by simp⟩
    · have he := model.body.symm ▸ upper_mem hy
      exact ⟨0, by simp, fun q hq => by rw [zero_mul]; exact sub_nonneg.mpr (he q hq)⟩

/-- Iterated quadratic row-count recurrence starting at `V + 1` and mapping `k ↦ k + k ^ 2`. -/
def costRows (V : ℕ) : ℕ → ℕ
  | 0 => V + 1
  | k + 1 => costRows V k + (costRows V k) ^ 2

/-- Monotonicity of `costRows V` in the number of generators. -/
theorem costRows_mono (V : ℕ) : Monotone (costRows V) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right ..)

/-- Every finite set `s` of nonnegative vectors in `Values V` admits a `Models rows s`
representation with `rows.card ≤ costRows V s.card`. -/
theorem upper_model (s : Finset (Values V)) (hs : ∀ v ∈ s, 0 ≤ v) :
    ∃ rows, Models rows s ∧ rows.card ≤ costRows V s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨insert (0, 1) (axes V), ⟨Finset.subset_insert .., ?_, ?_⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
        exact axis_nonneg l
    · ext x
      simp [above, upperHull]
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (Fintype.card_fin _)) 1)
  | @insert v s hv ih =>
    obtain ⟨rows, hm, hc⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    refine ⟨_, hm.join (hs v (by simp)), ?_⟩
    rw [Finset.card_insert_of_notMem hv, costRows]
    exact (join_size ..).trans (Nat.add_le_add hc (Nat.pow_le_pow_left hc _))

end Cslib.Polyhedra.Hirsch.Layer
