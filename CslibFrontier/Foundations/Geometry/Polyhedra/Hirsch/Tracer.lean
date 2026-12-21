/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Admissibility
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Crossing

/-!
# Convex-hinge tracer blocking systems and base-case crossing lower bounds

Constructs the base-case `Cslib.Polyhedra.Hirsch.Blocking` system (`Tracer.block marks Coord`)
whose inequalities enforce the piecewise-linear convex floor `t ↦ ∑ m ∈ marks, max 0 (t - m)` on
every coordinate:

* `Cslib.Polyhedra.Hirsch.Tracer.no_straddle`: no admissible segment can straddle any breakpoint in
  `marks` (every active hinge forces the segment to stay on one side of the mark).
* `Cslib.Polyhedra.Hirsch.Tracer.crossing`: any polygonal chain in the admissible region spanning
  `[left, right]` has length at least `|marks ∩ (left, right)| + 1`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Tracer.Piece`, `Tracer.cut`, `Tracer.floor`, `Tracer.height`: tangent
  pieces of the convex hinge floor defined by a finite set `marks`.
* `Cslib.Polyhedra.Hirsch.Tracer.block`: blocking system imposing all hinge tangent lines on each
  coordinate.

## Main results

* `Cslib.Polyhedra.Hirsch.Tracer.rhs`, `Tracer.active_iff`: slice right-hand sides and activity
  criterion for `Tracer.block`.
* `Cslib.Polyhedra.Hirsch.Tracer.no_straddle`: admissible segments cannot strictly cross a mark.
* `Cslib.Polyhedra.Hirsch.Tracer.crossing`: base-case crossing lower bound proportional to the
  number of interior marks.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Tracer` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal helpers `hits_mark`, `height_le`, `height_left`, `height_right` are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

private theorem hits_mark {len : ℕ} (time : Fin (len + 1) → ℝ) {mark : ℝ}
    (hspan : mark ∈ Ioo (min (time 0) (time (Fin.last len))) (max (time 0) (time (Fin.last len))))
    (hstep : ∀ idx : Fin len,
      mark ∉ Ioo (min (time idx.castSucc) (time idx.succ))
        (max (time idx.castSucc) (time idx.succ))) :
    mark ∈ (Finset.Ioo 0 (Fin.last len)).image time := by
  have ⟨idx, hi⟩ : ∃ idx, time idx = mark := by
    by_contra! hn
    have hh : ∀ idx, time idx < mark ↔ time 0 < mark := fun idx => by
      induction idx using Fin.induction with
      | zero => rfl
      | succ idx ih => grind [hstep idx, hn idx.castSucc, hn idx.succ]
    grind [hh (Fin.last len)]
  exact Finset.mem_image.mpr ⟨idx, Finset.mem_Ioo.mpr
    ⟨lt_of_le_of_ne (Fin.zero_le idx) (by grind), lt_of_le_of_ne (Fin.le_last idx) (by grind)⟩, hi⟩

namespace Tracer

variable (marks : Finset ℝ) (Coord : Type*)

/-- Index of tangent pieces of the hinge floor: `none` (flat `0`), `some (m, false)` (left tangent
at `m`), and `some (m, true)` (right tangent at `m`). -/
abbrev Piece := Option (marks × Bool)

/-- Subset of `marks` contributing to tangent piece `piece`. -/
def cut : Piece marks → Finset ℝ
  | none => ∅
  | some (mark, false) => marks.filter (· < mark.val)
  | some (mark, true) => marks.filter (· ≤ mark.val)

/-- Convex hinge floor `∑ m ∈ marks, max 0 (time - m)`. -/
def floor (time : ℝ) : ℝ := ∑ mark ∈ marks, max 0 (time - mark)

/-- Affine tangent function for `piece` at `time`. -/
def height (piece : Piece marks) (time : ℝ) : ℝ :=
  ∑ mark ∈ cut marks piece, (time - mark)

private theorem height_le (piece : Piece marks) (time : ℝ) :
    height marks piece time ≤ floor marks time :=
  (Finset.sum_le_sum fun _ _ => le_max_right ..).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg (by rcases piece with _ | ⟨_, _ | _⟩ <;> simp [cut])
      fun _ _ _ => le_max_left ..

private theorem height_left (mark : marks) :
    height marks (some (mark, false)) mark = floor marks mark := by
  simp only [height, floor, cut, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => by split <;> grind

private theorem height_right (mark : marks) (time : ℝ) :
    height marks (some (mark, true)) time =
      time - mark + height marks (some (mark, false)) time := by
  have he : cut marks (some (mark, true)) = insert mark.val (cut marks (some (mark, false))) :=
    Finset.ext fun _ => by
      simp only [cut, Finset.mem_filter, Finset.mem_insert]; grind [mark.property]
  rw [height, he, Finset.sum_insert (by simp [cut]), height]

/-- Blocking system imposing all hinge tangent inequalities on each coordinate independently. -/
def block : Blocking Coord (Coord × Piece marks) where
  coeff row := LinearMap.proj row.1
  slope row := (cut marks row.2).card
  offset row := -∑ mark ∈ cut marks row.2, mark
  monotone row := fun _ _ hh => hh row.1
  positive _ := zero_lt_one
  individual idx := ⟨(idx, none), 1, one_pos, (one_smul _ _).symm⟩

variable {Coord}

/-- The slice right-hand side of `Tracer.block` at `(idx, piece)` is `height marks piece time`. -/
theorem rhs (time : ℝ) (idx : Coord) (piece : Piece marks) :
    ((block marks Coord).slice time).rhs (idx, piece) = height marks piece time := by
  rw [height, Finset.sum_sub_distrib]
  simp [Blocking.slice, block, sub_eq_add_neg]

/-- Row `(idx, piece)` is active at `pt` iff `pt.2 idx = height marks piece pt.1`. -/
theorem active_iff (pt : Timed Coord) (idx : Coord) (piece : Piece marks) :
    (idx, piece) ∈ (block marks Coord).system.active pt ↔ pt.2 idx = height marks piece pt.1 :=
  (Set.ext_iff.mp ((block marks Coord).active_slice pt) _).symm.trans
    (Eq.congr_right (rhs marks pt.1 idx piece))

/-- No admissible segment of `Tracer.block` can strictly straddle a mark in `marks`. -/
theorem no_straddle [Finite Coord] {viable : Set Coord → Prop} {limit : ℕ}
    (hv : ∀ usable, viable usable → limit < usable.ncard) (mark : marks)
    {first last : Timed Coord}
    (hseg : segment ℝ first last ⊆ (block marks Coord).admissible viable limit) :
    mark.val ∉ Ioo (min first.1 last.1) (max first.1 last.1) := by
  intro hm
  obtain ⟨pt, hp, (he : pt.1 = mark.val)⟩ :
      mark.val ∈ (LinearMap.fst ℝ ℝ (Vec Coord)).toAffineMap '' openSegment ℝ first last := by
    rw [image_openSegment]
    exact (openSegment_eq_Ioo' (show first.1 ≠ last.1 by grind)).symm ▸ hm
  have ha := hseg (openSegment_subset_segment _ _ _ hp)
  obtain ⟨⟨idx, piece⟩, hr⟩ := (block marks Coord).exists_tight hv ha
  have heq : pt.2 idx = floor marks mark := le_antisymm
    (((active_iff marks pt idx piece).mp hr).trans_le (he ▸ height_le marks piece mark.val))
    (by simpa only [rhs, he, height_left] using
      (show ((block marks Coord).slice pt.1).rhs (idx, some (mark, false)) ≤ pt.2 idx from
        ((block marks Coord).mem_slice pt).mpr ha.1 (idx, some (mark, false))))
  have ht (side : Bool) : first.2 idx = height marks (some (mark, side)) first.1 :=
    (active_iff marks first idx _).mp
      ((InequalitySystem.active_openSegment (hseg (left_mem_segment ..)).1
        (hseg (right_mem_segment ..)).1 hp ▸ (active_iff marks pt idx (some (mark, side))).mpr (by
          cases side <;> simp [he, heq, height_right, height_left])).1)
  grind [height_right marks mark first.1, ht true, ht false]

/-- Base-case crossing bound: any polygonal chain in the admissible region of `Tracer.block`
spanning `[left, right]` has length at least `|marks ∩ (left, right)| + 1`. -/
theorem crossing [Finite Coord] {viable : Set Coord → Prop} {limit : ℕ}
    (hv : ∀ usable, viable usable → limit < usable.ncard) {left right : ℝ} (hw : left < right) :
    CrossingBound ((block marks Coord).admissible viable limit) left right
      ((marks.filter (· ∈ Ioo left right)).card + 1) := by
  rintro (_ | len) pts hseg hspan
  · simp only [Spans, Fin.last_zero, min_self, max_self] at hspan; linarith
  have hc := (Finset.card_le_card (s := marks.filter (· ∈ Ioo left right))
    (t := (Finset.Ioo 0 (Fin.last (len + 1))).image fun i => (pts i).1) fun mark hm => by
      obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp hm
      exact hits_mark _ ⟨hspan.1.trans_lt hl, hr.trans_le hspan.2⟩
        fun idx => no_straddle marks hv ⟨mark, hm⟩ (hseg idx)).trans Finset.card_image_le
  simp only [Fin.card_Ioo, Fin.val_last, Fin.val_zero, Nat.sub_zero] at hc; omega

end Tracer
end Cslib.Polyhedra.Hirsch
