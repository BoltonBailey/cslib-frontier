/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.UpperHull

/-!
# Normalized coarse cuts for upper convex hulls

Normalizes positive-threshold halfspaces from `Cslib.Polyhedra.Hirsch.Layer.upper_model` into
unit-threshold cut vectors defining a `region`, proving `Cslib.Polyhedra.Hirsch.Layer.upper_cuts`:
every nonempty finite set of at most `K` nonnegative vectors in `Values V` is realized as
`(region cuts).body = upperHull s` with at most `costRows V K` nonnegative, positively summed cuts
in [OpenAI2026Hirsch].

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.upper_cuts`: constructs at most `costRows V K` nonnegative cuts
  with `0 < dot c 1` whose `region` equals `upperHull s` for any nonempty `s` with `s.card ≤ K`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.StateCuts` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {V : ℕ}

/-- Filters `rows` to halfspaces with `0 < r.2` and rescales each normal vector to `r.2⁻¹ • r.1`.
-/
private def normalized (rows : Finset (Halfspace V)) : Finset (Values V) :=
  (rows.filter (fun r => 0 < r.2)).image (fun r => r.2⁻¹ • r.1)

/-- For `0 < r.2`, the normalized cut inequality `1 ≤ dot (r.2⁻¹ • r.1) x` is equivalent to
`r.2 ≤ dot r.1 x`. -/
private theorem norm_iff (r : Halfspace V) (hr : 0 < r.2) (x : Values V) :
    1 ≤ dot (r.2⁻¹ • r.1) x ↔ r.2 ≤ dot r.1 x := by
  rw [dot_scale, inv_mul_eq_div, le_div_iff₀ hr, one_mul]

/-- Any nonzero, entrywise nonnegative vector `c : Values V` has strictly positive coordinate sum
`0 < dot c 1`. -/
private theorem dot_one_pos {c : Values V} (hn : 0 ≤ c) (hc : c ≠ 0) : 0 < dot c 1 := by
  have hex : ∃ l, 0 < c l := by
    by_contra! hh
    exact hc (le_antisymm hh hn)
  obtain ⟨l, hl⟩ := hex
  simp only [dot, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, mul_one]
  exact Finset.sum_pos' (fun j _ => hn j) ⟨l, Finset.mem_univ _, hl⟩

/-- Normalizing a `Models rows s` representation of a nonempty set `s` realizes `upperHull s` as
`(region (normalized rows)).body` with nonnegative, positively summed cuts. -/
private theorem Models.normalized {rows : Finset (Halfspace V)} {s : Finset (Values V)}
    (model : Models rows s)
    (hs : s.Nonempty) :
    (region (normalized rows)).body = upperHull s ∧
      ∀ c ∈ normalized rows, 0 ≤ c ∧ 0 < dot c 1 := by
  have he : (region (Layer.normalized rows)).body = above rows := by
    ext x
    rw [mem_region]
    constructor
    · intro hh r hr
      by_cases hp : 0 < r.2
      · apply (norm_iff r hp x).mp
        exact hh.2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr, hp⟩))
      · have hle := dot_mono (model.nonneg r hr) (show 0 ≤ x from hh.1)
        rw [map_zero] at hle
        exact (le_of_not_gt hp).trans hle
    · intro hx
      refine ⟨fun l => ?_, fun c hc => ?_⟩
      · simpa using hx _ (model.proj (axis_mem l))
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
        exact (norm_iff r hp x).mpr (hx r hr)
  refine ⟨he.trans model.body, fun c hc => ?_⟩
  have hn : 0 ≤ c := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
    exact fun l => mul_nonneg (inv_nonneg.mpr hp.le) (model.nonneg _ hr l)
  refine ⟨hn, dot_one_pos hn (fun hz => ?_)⟩
  obtain ⟨x, hx⟩ := hs
  have hh := (mem_region.mp ((he.trans model.body).symm ▸ upper_mem hx)).2 c hc
  rw [hz, dot_zero] at hh
  linarith

/-- Any nonempty finite set `s` of at most `K` nonnegative vectors in `Values V` admits a cut
family of size at most `costRows V K` whose `region` equals `upperHull s` and whose cuts satisfy
`0 ≤ c` and `0 < dot c 1`. -/
theorem upper_cuts (s : Finset (Values V)) {K : ℕ} (hn : s.Nonempty) (hh : s.card ≤ K)
    (hs : ∀ v ∈ s, 0 ≤ v) :
    ∃ cuts : Finset (Values V), cuts.card ≤ costRows V K ∧
      (region cuts).body = upperHull s ∧ ∀ c ∈ cuts, 0 ≤ c ∧ 0 < dot c 1 := by
  obtain ⟨rows, hm, hb⟩ := upper_model s hs
  refine ⟨normalized rows, ?_, hm.normalized hn⟩
  exact Finset.card_image_le.trans
    ((Finset.card_filter_le ..).trans (hb.trans (costRows_mono _ hh)))

end Cslib.Polyhedra.Hirsch.Layer
