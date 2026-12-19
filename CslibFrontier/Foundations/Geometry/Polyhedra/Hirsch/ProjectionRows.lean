/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Layers

/-!
# Fourier–Motzkin projection rows for point joins

Formalizes one Fourier–Motzkin elimination step for adjoining a point `v` to a halfspace-described
polyhedron (`Cslib.Polyhedra.Hirsch.Layer.above`) in `Values V`. Defines
`Cslib.Polyhedra.Hirsch.Layer.joinRows`, bounds its quadratic size growth (`join_size`), preserves
nonnegativity of normal vectors (`join_nonneg`), and proves the exact characterization
`Cslib.Polyhedra.Hirsch.Layer.join_iff` used to model upper convex hulls in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Halfspace`, `Cslib.Polyhedra.Hirsch.Layer.above`: linear
  inequalities `(c, b)` and the closed polyhedron `{x | ∀ r ∈ rows, r.2 ≤ dot r.1 x}`.
* `Cslib.Polyhedra.Hirsch.Layer.mix`, `Cslib.Polyhedra.Hirsch.Layer.residual`: linear combinations
  of halfspaces and evaluation slack `dot r.1 v - r.2`.
* `Cslib.Polyhedra.Hirsch.Layer.joinRows`: halfspace system obtained by Fourier–Motzkin elimination
  when joining `above rows` with a point `v`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.dot_scale`: left homogeneity `dot (a • c) x = a * dot c x`.
* `Cslib.Polyhedra.Hirsch.Layer.join_size`, `Cslib.Polyhedra.Hirsch.Layer.join_nonneg`: quadratic
  cardinality bound and normal-vector nonnegativity preservation for `joinRows`.
* `Cslib.Polyhedra.Hirsch.Layer.join_iff`: `x ∈ above (joinRows rows v)` holds iff there exists
  `t ∈ [0, 1]` with `t * residual r v ≤ residual r x` for every `r ∈ rows`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.ProjectionRows` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {V : ℕ}

/-- Halfspace inequality `(c, b)` representing the constraint `b ≤ dot c x` on `Values V`. -/
abbrev Halfspace (V : ℕ) := Values V × ℝ

/-- Polyhedron `{x | ∀ r ∈ rows, r.2 ≤ dot r.1 x}` cut out by a finite set of halfspaces. -/
def above (rows : Finset (Halfspace V)) : Set (Values V) :=
  {x | ∀ r ∈ rows, r.2 ≤ dot r.1 x}

/-- Left additivity `dot (a + b) x = dot a x + dot b x` of `dot`. -/
private theorem dot_add (a b x : Values V) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- Left homogeneity `dot (a • c) x = a * dot c x` of `dot`. -/
theorem dot_scale (a : ℝ) (c x : Values V) : dot (a • c) x = a * dot c x := by
  simp [dot, mul_assoc, Finset.mul_sum]

@[simp] theorem dot_single (l : Fin V) (x : Values V) : dot (Pi.single l 1) x = x l := by
  simp [dot, Pi.single_apply]

@[simp] theorem dot_zero (x : Values V) : dot 0 x = 0 := by simp [dot]

/-- Linear combination `(a • r.1 + b • s.1, a * r.2 + b * s.2)` of two halfspaces. -/
def mix (a b : ℝ) (r s : Halfspace V) : Halfspace V :=
  (a • r.1 + b • s.1, a * r.2 + b * s.2)

/-- Slack `dot r.1 v - r.2` of a halfspace `r` evaluated at `v`. -/
def residual (r : Halfspace V) (v : Values V) := dot r.1 v - r.2

/-- Linearity of `residual` under halfspace combinations `mix`. -/
private theorem residual_mix (a b : ℝ) (r s : Halfspace V) (x : Values V) :
    residual (mix a b r s) x = a * residual r x + b * residual s x := by
  simp only [residual, mix, dot_add, dot_scale]
  ring

/-- Fourier–Motzkin halfspace system obtained by lowering thresholds at `v` and pairing negative-
and positive-residual rows to eliminate the join parameter. -/
def joinRows (rows : Finset (Halfspace V)) (v : Values V) : Finset (Halfspace V) :=
  rows.image (fun r => (r.1, min r.2 (dot r.1 v))) ∪
    ((rows.filter (fun r => residual r v < 0)) ×ˢ (rows.filter (fun r => 0 < residual r v))).image
      (fun p => mix (residual p.2 v) (-residual p.1 v) p.1 p.2)

/-- Bounds `(joinRows rows v).card` by `rows.card + rows.card ^ 2`. -/
theorem join_size (rows : Finset (Halfspace V)) (v : Values V) :
    (joinRows rows v).card ≤ rows.card + rows.card ^ 2 := by
  unfold joinRows
  apply (Finset.card_union_le ..).trans
  refine Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (Finset.card_filter_le ..) (Finset.card_filter_le ..)

/-- Preserves entrywise nonnegativity of halfspace normal vectors under `joinRows`. -/
theorem join_nonneg {rows : Finset (Halfspace V)} (v : Values V) (hn : ∀ r ∈ rows, 0 ≤ r.1) :
    ∀ r ∈ joinRows rows v, 0 ≤ r.1 := by
  simp only [joinRows, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
  rintro _ (⟨r, hr, rfl⟩ | ⟨⟨r, s⟩, ⟨⟨hr, hneg⟩, ⟨hs, hpos⟩⟩, rfl⟩)
  · exact hn r hr
  · exact fun l => add_nonneg (mul_nonneg hpos.le (hn r hr l))
      (mul_nonneg (neg_nonneg.mpr hneg.le) (hn s hs l))

/-- Characterizes `x ∈ above (joinRows rows v)` by existence of `t ∈ [0, 1]` satisfying
`t * residual r v ≤ residual r x` for every `r ∈ rows`. -/
theorem join_iff (rows : Finset (Halfspace V)) (v x : Values V) :
    x ∈ above (joinRows rows v) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ rows, t * residual r v ≤ residual r x := by
  classical
  constructor
  · intro hx
    have basic : ∀ r ∈ rows, min r.2 (dot r.1 v) ≤ dot r.1 x := fun r hr =>
      hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
    have both : ∀ r ∈ rows, ∀ s ∈ rows, residual r v < 0 → 0 < residual s v →
        0 ≤ residual s v * residual r x - residual r v * residual s x := by
      intro r hr s hs hl hu
      let q := mix (residual s v) (-residual r v) r s
      have hq : q ∈ joinRows rows v := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(r, s),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr, hl⟩, Finset.mem_filter.mpr ⟨hs, hu⟩⟩,
            rfl⟩)
      have hh : 0 ≤ residual q x := sub_nonneg.mpr (hx q hq)
      rw [show q = mix _ _ _ _ from rfl, residual_mix] at hh
      linarith
    let ub := fun s : Option ↥rows => s.elim 1 (fun r =>
      if 0 < residual r.val v then residual r.val x / residual r.val v else 1)
    have nonneg : ∀ r ∈ rows, 0 ≤ residual r v → 0 ≤ residual r x := by
      intro r hr h
      exact sub_nonneg.mpr (by simpa [min_eq_left (sub_nonneg.mp h)] using basic r hr)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ub,
      ⟨Finset.le_inf' Finset.univ_nonempty _ ?_,
        Finset.inf'_le (s := Finset.univ) ub (Finset.mem_univ none)⟩, fun r hr => ?_⟩
    · rintro (_ | s) _
      · exact zero_le_one
      · unfold ub
        simp only [Option.elim_some]
        split
        · rename_i h
          exact div_nonneg (nonneg s.val s.property h.le) h.le
        · exact zero_le_one
    · rcases lt_trichotomy (residual r v) 0 with hl | he | hu
      · have hv : residual r v ≤ residual r x := sub_le_sub_right
          (by simpa [min_eq_right (sub_nonpos.mp hl.le)] using basic r hr) _
        obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ub
        rw [hs]
        cases s with
        | none => simpa [ub] using hv
        | some s =>
          simp only [ub, Option.elim_some]
          split
          · rename_i hu
            rw [div_mul_eq_mul_div, div_le_iff₀ hu]
            linarith [both r hr s.val s.property hl hu]
          · simpa
      · rw [he, mul_zero]
        exact nonneg r hr he.ge
      · apply (le_div_iff₀ hu).mp
        exact (Finset.inf'_le (s := Finset.univ) ub (Finset.mem_univ (some ⟨r, hr⟩))).trans_eq
          (by simp [ub, hu])
  · rintro ⟨t, ⟨ht, ht'⟩, hx⟩ r hr
    simp only [joinRows, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_filter] at hr
    rcases hr with ⟨s, hs, rfl⟩ | ⟨⟨q, s⟩, ⟨⟨hq, hl⟩, ⟨hs, hu⟩⟩, rfl⟩
    · have hh := hx s hs
      unfold residual at hh
      change min _ _ ≤ dot s.1 x
      rcases le_total s.2 (dot s.1 v) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    · apply sub_nonneg.mp
      change 0 ≤ residual (mix _ _ q s) x
      rw [residual_mix]
      dsimp only at hl hu ⊢
      linarith [mul_le_mul_of_nonneg_left (hx q hq) hu.le,
        mul_le_mul_of_nonneg_left (hx s hs) (neg_nonneg.mpr hl.le)]

end Cslib.Polyhedra.Hirsch.Layer
