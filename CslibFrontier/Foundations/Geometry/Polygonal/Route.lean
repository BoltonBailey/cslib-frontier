/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Affine

/-!
# Finite polygonal routes in the plane

A route has a positive finite number of actual straight real segments in the complex plane.
Segment parameters include all real numbers in `[0,1]`. Simplicity identifies only adjacent
segment endpoints and, for a closed route, its first and last parameter. In particular it
excludes degenerate segments, retracing, tangencies and nonadjacent contacts.

This is original finite geometric infrastructure, with no numerical genus certificate or
topological drawing theorem among its data or hypotheses.

## Main definitions

* `Cslib.Polygonal.Route`: a finite nonempty chain of real planar segments.
* `Cslib.Polygonal.Route.IsSimple`: injectivity except for the intended endpoint closure.
* `Cslib.Polygonal.Route.germ`: the actual outgoing first or last segment vector.
-/

public section

namespace Cslib.Polygonal

/-- A nonempty finite segment chain. `bends + 1` is its number of segments; extra collinear
vertices are permitted. `IsSimple` allows closure only between the first and last parameters. -/
structure Route where
  /-- Number of internal listed points. -/
  bends : ℕ
  /-- Listed points, including both ends. -/
  point : Fin (bends + 2) → ℂ

namespace Route

variable (p : Route)

/-- The number of actual segments. -/
abbrev segments : ℕ := p.bends + 1

/-- First listed point. -/
@[expose] def start : ℂ := p.point 0

/-- Last listed point. -/
@[expose] def finish : ℂ := p.point (Fin.last p.segments)

/-- The endpoint selected by a dart's Boolean end tag. -/
@[expose] def endpoint (b : Bool) : ℂ := if b then p.finish else p.start

/-- The actual `i`-th segment, with its full real affine parameter. -/
@[expose] noncomputable def eval (i : Fin p.segments) (t : ℝ) : ℂ :=
  AffineMap.lineMap (p.point i.castSucc) (p.point i.succ) t

/-- The parameter on the entire chain, identifying successive segment endpoints. -/
@[expose] def position (i : Fin p.segments) (t : ℝ) : ℝ := (i.val : ℝ) + t

/-- A parameter is at one of the two ends of the entire chain. -/
@[expose] def AtEnd (i : Fin p.segments) (t : ℝ) (b : Bool) : Prop :=
  p.position i t = if b then (p.segments : ℝ) else 0

/-- All real points on all listed segments. -/
@[expose] noncomputable def support : Set ℂ :=
  ⋃ i : Fin p.segments, segment ℝ (p.point i.castSucc) (p.point i.succ)

/-- The support of a finite polygonal route is compact. -/
theorem isCompact_support : IsCompact p.support := by
  unfold support
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- The support of a finite polygonal route is closed. -/
theorem isClosed_support : IsClosed p.support := p.isCompact_support.isClosed

/-- Every segment parameter belongs to the continuous support. -/
theorem at_mem_support (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.eval i t ∈ p.support :=
  Set.mem_iUnion.mpr ⟨i, lineMap_mem_segment ℝ _ _ ht⟩

/-- Every listed point belongs to the route's continuous support. -/
theorem point_mem_support (k : Fin (p.segments + 1)) : p.point k ∈ p.support := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa only [eval, AffineMap.lineMap_apply_one, Fin.succ_last] using
      p.at_mem_support (Fin.last p.bends) (Set.right_mem_Icc.mpr zero_le_one)
  · simpa only [eval, AffineMap.lineMap_apply_zero] using
      p.at_mem_support i (Set.left_mem_Icc.mpr zero_le_one)

/-- Membership in the support means membership at an actual real segment parameter. -/
theorem mem_support_iff (z : ℂ) : z ∈ p.support ↔
    ∃ (i : Fin p.segments) (t : ℝ), t ∈ Set.Icc 0 1 ∧ p.eval i t = z := by
  simp only [support, Set.mem_iUnion, segment_eq_image_lineMap, Set.mem_image, eval]

/-- The chain parameter stays in its closed global interval. -/
theorem position_mem (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.position i t ∈ Set.Icc 0 (p.segments : ℝ) := by
  have hi : (i.val : ℝ) + 1 ≤ p.segments := by exact_mod_cast i.isLt
  exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1, (add_le_add_right ht.2 _).trans hi⟩

/-- Closed segment parameters at the same chain position evaluate to the same point. -/
theorem eval_eq_of_position_eq (i j : Fin p.segments) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : p.position i s = p.position j t) : p.eval i s = p.eval j t := by
  have equalOfEarlier (a b : Fin p.segments) {u v : ℝ} (hu : u ∈ Set.Icc 0 1)
      (hv : v ∈ Set.Icc 0 1) (hab : a < b)
      (hpos : p.position a u = p.position b v) : p.eval a u = p.eval b v := by
    have hstep : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
    dsimp only [position] at hpos
    have hu1 : u = 1 := by linarith [hu.2, hv.1]
    have hv0 : v = 0 := by linarith [hu.2, hv.1]
    have hk : a.succ = b.castSucc :=
      Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) + 1 = b.val))
    simp only [hu1, hv0, eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hk]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact equalOfEarlier i j hs ht hij h
  · rw [add_left_cancel h]
  · exact (equalOfEarlier j i ht hs hji h.symm).symm

/-- At the first chain parameter the segment point is the first listed point. -/
theorem at_eq_start (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : p.position i t = 0) : p.eval i t = p.start := by
  obtain rfl : t = 0 := by
    linarith [ht.1, Nat.cast_nonneg (α := ℝ) i.val, show (i.val : ℝ) + t = 0 from h]
  have hi : (i.val : ℝ) = 0 := by simpa [position] using h
  obtain rfl : i = 0 := Fin.ext (Nat.cast_eq_zero.mp hi)
  simp [eval, start]

/-- At the last chain parameter the segment point is the last listed point. -/
theorem at_eq_finish (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : p.position i t = p.segments) : p.eval i t = p.finish := by
  have hi : (i.val : ℝ) + 1 ≤ p.segments := by exact_mod_cast i.isLt
  obtain rfl : t = 1 := by
    linarith [ht.2, show (i.val : ℝ) + t = p.segments from h]
  have hib : (i.val : ℝ) = p.bends := by
    push_cast [position, segments] at h
    linarith
  obtain rfl : i = Fin.last p.bends := Fin.ext (Nat.cast_inj.mp hib)
  simp [eval, finish, segments]

/-- The point of a parameter at a selected end is that endpoint. -/
theorem at_eq_endpoint (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (b : Bool) (h : p.AtEnd i t b) : p.eval i t = p.endpoint b := by
  cases b
  · exact p.at_eq_start i ht h
  · exact p.at_eq_finish i ht h

/-- Equal points have equal global parameters, except for the two ends of a closed route.
This tests the actual continuum of each segment, not only the listed points. -/
@[expose] def IsSimple : Prop :=
  ∀ (i j : Fin p.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    p.eval i s = p.eval j t → p.position i s = p.position j t ∨
      (p.AtEnd i s false ∧ p.AtEnd j t true) ∨
      (p.AtEnd i s true ∧ p.AtEnd j t false)

/-- Every actual segment of a simple route is nondegenerate. -/
theorem IsSimple.segment_ne {p : Route} (hp : p.IsSimple) (i : Fin p.segments) :
    p.point i.castSucc ≠ p.point i.succ := by
  intro heq
  have h := hp i i (1 / 3) (2 / 3) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by simp [eval, heq])
  have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  rcases h with h | ⟨h, -⟩ | ⟨-, h⟩ <;> dsimp [position, AtEnd] at h <;> linarith

/-- Outgoing vector of the first segment at the first end, or the reversed last segment
at the last end. Thus loops still have two separately defined geometric germs. -/
@[expose] def germ (b : Bool) : ℂ :=
  if b then p.point (Fin.last p.bends).castSucc - p.finish
  else p.point (0 : Fin p.segments).succ - p.start

/-- A simple route has nonzero outgoing germs at both ends. -/
theorem IsSimple.germ_ne_zero {p : Route} (hp : p.IsSimple) (b : Bool) : p.germ b ≠ 0 := by
  cases b
  · simpa only [germ, Bool.false_eq_true, ↓reduceIte, sub_ne_zero, start, Fin.castSucc_zero] using
      (hp.segment_ne 0).symm
  · simpa only [germ, ↓reduceIte, sub_ne_zero, finish, Fin.succ_last, segments] using
      hp.segment_ne (Fin.last p.bends)

end Route
end Cslib.Polygonal
