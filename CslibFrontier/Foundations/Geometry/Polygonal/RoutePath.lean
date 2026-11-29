/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Topology.Path
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.LocallyFinite

/-!
# Equal time intervals on a polygonal chain

Each listed segment occupies one equal time interval. Adjacent pieces agree at their common
endpoint, giving a continuous path with an exact evaluation formula for every closed piece.
A simple route's path identifies only equal times or its two end times.
-/

public section

namespace Cslib.Polygonal.Route

open Set

variable (p : Route)

private theorem exists_position {x : ℝ} (hx : x ∈ Icc 0 (p.segments : ℝ)) :
    ∃ i : Fin p.segments, x - (i.val : ℝ) ∈ Icc 0 1 := by
  let i : Fin p.segments := ⟨min ⌊x⌋₊ p.bends, Nat.lt_succ_of_le (min_le_right ..)⟩
  refine ⟨i, ?_, ?_⟩
  · exact sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hx.1))
  · change x - (↑(min ⌊x⌋₊ p.bends) : ℝ) ≤ 1
    by_cases h : ⌊x⌋₊ ≤ p.bends
    · rw [min_eq_left h]
      linarith [Nat.lt_floor_add_one x]
    · rw [min_eq_right (le_of_not_ge h)]
      have h := hx.2
      change x ≤ ((p.bends + 1 : ℕ) : ℝ) at h
      push_cast at h
      linarith

private noncomputable def pointAt (x : Icc 0 (p.segments : ℝ)) : ℂ :=
  let i := (p.exists_position x.property).choose
  p.eval i (x - (i.val : ℝ))

private theorem pointAt_eq (x : Icc 0 (p.segments : ℝ)) (i : Fin p.segments) {t : ℝ}
    (ht : t ∈ Icc 0 1) (h : x.val = p.position i t) : p.pointAt x = p.eval i t := by
  let j := (p.exists_position x.property).choose
  apply p.eval_eq_of_position_eq j i (p.exists_position x.property).choose_spec ht
  change (j.val : ℝ) + (x.val - j.val) = p.position i t
  rwa [add_sub_cancel]

private theorem continuous_pointAt : Continuous p.pointAt := by
  let pieces (i : Fin p.segments) : Set (Icc 0 (p.segments : ℝ)) :=
    Subtype.val ⁻¹' Icc (i.val : ℝ) ((i.val : ℝ) + 1)
  have hcover : ⋃ i, pieces i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := p.exists_position x.property
    exact mem_iUnion.mpr ⟨i, sub_nonneg.mp hi.1, by linarith [hi.2]⟩
  apply (locallyFinite_of_finite pieces).continuous hcover
    (fun _ => isClosed_Icc.preimage continuous_subtypeVal)
  intro i
  have hcont : Continuous fun x : Icc 0 (p.segments : ℝ) =>
      p.eval i (x.val - (i.val : ℝ)) :=
    AffineMap.lineMap_continuous.comp (continuous_subtypeVal.sub continuous_const)
  refine hcont.continuousOn.congr ?_
  intro x hx
  have hpiece : x.val ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := hx
  exact p.pointAt_eq x i ⟨sub_nonneg.mpr hpiece.1, by linarith [hpiece.2]⟩
    (by dsimp only [position]; ring)

private theorem segments_pos : 0 < (p.segments : ℝ) := by positivity

private def scaleTime (t : unitInterval) : Icc 0 (p.segments : ℝ) :=
  ⟨(p.segments : ℝ) * t.val, mul_nonneg p.segments_pos.le t.property.1,
    mul_le_of_le_one_right p.segments_pos.le t.property.2⟩

/-- Traverse each listed segment on an interval of length `1 / p.segments`. -/
noncomputable def toPath : Path p.start p.finish where
  toFun t := p.pointAt (p.scaleTime t)
  continuous_toFun := p.continuous_pointAt.comp
    ((continuous_const.mul continuous_subtypeVal).subtype_mk _)
  source' := by
    have h : (p.scaleTime 0).val = p.position 0 0 := by simp [scaleTime, position]
    exact (p.pointAt_eq _ _ ⟨le_rfl, zero_le_one⟩ h).trans (p.at_eq_start _
      ⟨le_rfl, zero_le_one⟩ (by simp [position]))
  target' := by
    have hpos : p.position (Fin.last p.bends) 1 = (p.segments : ℝ) := by
      simp [position, segments, Nat.cast_add]
    have h : (p.scaleTime 1).val = p.position (Fin.last p.bends) 1 := by
      simpa [scaleTime] using hpos.symm
    exact (p.pointAt_eq _ _ ⟨zero_le_one, le_rfl⟩ h).trans
      (p.at_eq_finish _ ⟨zero_le_one, le_rfl⟩ hpos)

/-- The unnormalized path time `segments * x` agrees with an actual listed segment parameter. -/
theorem exists_eval_toPath (x : unitInterval) :
    ∃ (i : Fin p.segments) (t : ℝ), t ∈ Icc 0 1 ∧
      (p.segments : ℝ) * x.val = p.position i t ∧ p.toPath x = p.eval i t := by
  obtain ⟨i, hi⟩ := p.exists_position (p.scaleTime x).property
  have h : (p.scaleTime x).val = p.position i ((p.scaleTime x).val - (i.val : ℝ)) := by
    dsimp only [position]
    ring
  exact ⟨i, _, hi, h, p.pointAt_eq _ i hi h⟩

/-- The normalized parameter for any listed segment evaluates on that exact segment. -/
theorem toPath_extend_eq_eval (i : Fin p.segments) {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.toPath.extend (p.position i t / (p.segments : ℝ)) = p.eval i t := by
  have h : p.position i t / (p.segments : ℝ) ∈ Icc 0 1 :=
    ⟨div_nonneg (p.position_mem i ht).1 p.segments_pos.le,
      (div_le_one p.segments_pos).mpr (p.position_mem i ht).2⟩
  rw [Path.extend_apply _ h]
  apply p.pointAt_eq _ i ht
  change (p.segments : ℝ) * (p.position i t / (p.segments : ℝ)) = p.position i t
  rw [mul_div_cancel₀ _ p.segments_pos.ne']

/-- Traversal of the unit interval covers the entire route support. -/
theorem image_toPath_extend : p.toPath.extend '' Icc 0 1 = p.support := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, ht, _, h⟩ := p.exists_eval_toPath ⟨x, hx⟩
    rw [Path.extend_apply _ hx, h]
    exact p.at_mem_support i ht
  · intro hz
    obtain ⟨i, t, ht, hz⟩ := (p.mem_support_iff z).mp hz
    have hpos := p.position_mem i ht
    refine ⟨p.position i t / p.segments, ⟨div_nonneg hpos.1 p.segments_pos.le,
      (div_le_one p.segments_pos).mpr hpos.2⟩, ?_⟩
    exact (p.toPath_extend_eq_eval i ht).trans hz

/-- A simple route's traversal identifies only equal times or the two end times. -/
theorem IsSimple.eq_or_ends_of_toPath_extend_eq {p : Route} (hp : p.IsSimple)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (he : p.toPath.extend s = p.toPath.extend t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨i, x, hx, hxi, hxs⟩ := p.exists_eval_toPath ⟨s, hs⟩
  obtain ⟨j, y, hy, hyj, hyt⟩ := p.exists_eval_toPath ⟨t, ht⟩
  rw [Path.extend_apply _ hs, Path.extend_apply _ ht, hxs, hyt] at he
  change (p.segments : ℝ) * s = p.position i x at hxi
  change (p.segments : ℝ) * t = p.position j y at hyj
  have hzero {w : ℝ} (k : Fin p.segments) (z : ℝ)
      (h : (p.segments : ℝ) * w = p.position k z) (hz : p.AtEnd k z false) : w = 0 := by
    change p.position k z = 0 at hz
    exact (mul_eq_zero.mp (h.trans hz)).resolve_left p.segments_pos.ne'
  have hone {w : ℝ} (k : Fin p.segments) (z : ℝ)
      (h : (p.segments : ℝ) * w = p.position k z) (hz : p.AtEnd k z true) : w = 1 := by
    change p.position k z = (p.segments : ℝ) at hz
    apply mul_left_cancel₀ p.segments_pos.ne'
    exact h.trans (hz.trans (mul_one _).symm)
  rcases hp i j x y hx hy he with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact .inl (mul_left_cancel₀ p.segments_pos.ne' (hxi.trans (h.trans hyj.symm)))
  · exact .inr (.inl ⟨hzero _ _ hxi h, hone _ _ hyj k⟩)
  · exact .inr (.inr ⟨hone _ _ hxi h, hzero _ _ hyj k⟩)

end Cslib.Polygonal.Route
