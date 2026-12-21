/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import CslibFrontier.Foundations.Algebra.Tropical
import Mathlib.Order.Bounds.Basic

/-!
# Walks, negative cycles and shortest distances over `(min, +)`

Specializes the generic idempotent-semiring path theory of
`CslibFrontier.Algorithms.ShortestPaths.Semiring` to the tropical semiring `MinTropical R`: the
entry `W i j` is the weight of the edge `i → j`, the tropical zero `0 = ⊤` means that there is no
edge, the tropical product `*` adds weights and the tropical sum `+` takes minima.

Over `MinTropical R`, `1 + x = 1 ↔ 1 ≤ x`, so `CycleAbsorbed W` is equivalent to `NoNegCycle W`
(`cycleAbsorbed_iff_noNegCycle`), and `simpleWalkSum W` is the shortest-distance matrix
(`isShortestDistances_simpleWalkSum`). Cycle removal (`exists_nodup_walk`) and short-cycle
sufficiency (`noNegCycle_of_forall_length_le`) follow directly from the semiring theorems.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.NoNegCycle`: every closed walk has nonnegative weight.
* `Cslib.Algorithms.ShortestPaths.IsShortestDistances`: `D` is the shortest-distance matrix.

## Main results

* `Cslib.Algorithms.ShortestPaths.cycleAbsorbed_iff_noNegCycle`: `CycleAbsorbed W ↔ NoNegCycle W`.
* `Cslib.Algorithms.ShortestPaths.exists_nodup_walk`: without negative cycles, every walk can be
  shortened to a walk with the same endpoints, no repeated vertex and no larger weight.
* `Cslib.Algorithms.ShortestPaths.isShortestDistances_simpleWalkSum`: without negative cycles,
  `simpleWalkSum W` is the shortest-distance matrix.
* `Cslib.Algorithms.ShortestPaths.isShortestDistances_of_sound_complete`: soundness/completeness
  criterion.
* `Cslib.Algorithms.ShortestPaths.IsShortestDistances.unique`: shortest distances are unique.
* `Cslib.Algorithms.ShortestPaths.noNegCycle_of_forall_length_le`: short closed walks suffice.
* `Cslib.Algorithms.ShortestPaths.NoNegCycle.submatrix`,
  `Cslib.Algorithms.ShortestPaths.IsShortestDistances.submatrix`: invariance under relabelling.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Chapter 24
  (introduction, on negative-weight cycles and cycle-free shortest paths) and Section 25.1.
-/

public section

open MinTropical
open Cslib.ForMathlib.MinTropical (add_le_right exists_sum_eq)

namespace Cslib.Algorithms.ShortestPaths

instance {R : Type*} [LinearOrder R] : IsAddIdempotent (MinTropical R) where
  add_idem _ := MinTropical.add_eq_left le_rfl

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type*}

private theorem minTropical_add_eq_left_iff {a b : MinTropical R} : a + b = a ↔ a ≤ b :=
  ⟨fun h => h ▸ add_le_right a b, fun h => MinTropical.add_eq_left h⟩

/-- `W` has no negative cycles: every closed walk has weight at least `1`, that is, tropical
weight at least `0` in `R`. -/
@[expose] def NoNegCycle (W : Matrix V V (MinTropical R)) : Prop :=
  ∀ (i : V) (l : List V), l.getLastD i = i → 1 ≤ walkWeight W i l

variable {W : Matrix V V (MinTropical R)}

/-- Over `MinTropical R`, cycle absorption is equivalent to having no negative cycles. -/
theorem cycleAbsorbed_iff_noNegCycle : CycleAbsorbed W ↔ NoNegCycle W :=
  forall₃_congr fun _ _ _ => minTropical_add_eq_left_iff

/-- **Cycle removal.** Without negative cycles, every walk can be replaced by a walk with the
same endpoints, no repeated vertex and no larger weight. -/
theorem exists_nodup_walk (hW : NoNegCycle W) (i : V) (l : List V) :
    ∃ l' : List V, (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      walkWeight W i l' ≤ walkWeight W i l := by
  obtain ⟨l', hnd, hlast, habs⟩ :=
    exists_nodup_walk_absorb (cycleAbsorbed_iff_noNegCycle.mpr hW) i l
  exact ⟨l', hnd, hlast, minTropical_add_eq_left_iff.mp habs⟩

/-- Closed walks are nonnegative as soon as closed walks with at most `card V` edges are. -/
theorem noNegCycle_of_forall_length_le [Fintype V]
    (h : ∀ (i : V) (l : List V), l.length ≤ Fintype.card V → l.getLastD i = i →
      1 ≤ walkWeight W i l) : NoNegCycle W :=
  cycleAbsorbed_iff_noNegCycle.mp <|
    cycleAbsorbed_of_forall_length_le fun i l hlen hl =>
      minTropical_add_eq_left_iff.mpr (h i l hlen hl)

/-- Relabelling the vertices preserves the absence of negative cycles. -/
theorem NoNegCycle.submatrix {U : Type*} (hW : NoNegCycle W) (e : U ≃ V) :
    NoNegCycle (W.submatrix e e) :=
  cycleAbsorbed_iff_noNegCycle.mp ((cycleAbsorbed_iff_noNegCycle.mpr hW).submatrix e)

/-! ### Shortest distances -/

/-- `D` is the shortest-distance matrix of `W`: each `D i j` is the greatest lower bound of the
weights of the walks from `i` to `j` (the tropical `0 = ⊤` if there is no such walk). -/
@[expose] def IsShortestDistances (W D : Matrix V V (MinTropical R)) : Prop :=
  ∀ i j, IsGLB {x | ∃ l : List V, l.getLastD i = j ∧ walkWeight W i l = x} (D i j)

/-- Shortest distances are unique. -/
theorem IsShortestDistances.unique {D₁ D₂ : Matrix V V (MinTropical R)}
    (h₁ : IsShortestDistances W D₁) (h₂ : IsShortestDistances W D₂) : D₁ = D₂ :=
  Matrix.ext fun i j => (h₁ i j).unique (h₂ i j)

/-- **Shortest-distance criterion.** Without negative cycles, `D` is the shortest-distance matrix
as soon as each entry is `0` or the weight of a walk with the right endpoints (soundness), and
each entry lies below the weight of every walk without repeated vertices (completeness). -/
theorem isShortestDistances_of_sound_complete {D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W)
    (hsound : ∀ i j, D i j = 0 ∨ ∃ l : List V, l.getLastD i = j ∧ walkWeight W i l = D i j)
    (hcomplete : ∀ i l, (i :: l).Nodup → D i (l.getLastD i) ≤ walkWeight W i l) :
    IsShortestDistances W D := fun i j =>
  ⟨by rintro _ ⟨l, rfl, rfl⟩
      obtain ⟨l', hnd, hlast, hw⟩ := exists_nodup_walk hW i l
      exact hlast ▸ (hcomplete i l' hnd).trans hw,
    fun b hb => (hsound i j).elim (fun h => h ▸ le_zero b) fun ⟨l, hl, hw⟩ => hw ▸ hb ⟨l, hl, rfl⟩⟩

/-- Without negative cycles, the semiring sum of simple walks is the shortest-distance matrix. -/
theorem isShortestDistances_simpleWalkSum [Fintype V] [DecidableEq V] (hW : NoNegCycle W) :
    IsShortestDistances W (simpleWalkSum W) := fun i j =>
  ⟨by rintro _ ⟨l, hl, rfl⟩
      exact minTropical_add_eq_left_iff.mp
        (simpleWalkSum_absorb_walkWeight (cycleAbsorbed_iff_noNegCycle.mpr hW) l hl),
    fun b hb => by
      by_cases hne : (simpleWalks i j).Nonempty
      · obtain ⟨l, hl, heq⟩ := exists_sum_eq hne (walkWeight W i)
        rw [simpleWalkSum, heq]
        exact hb ⟨l, (mem_simpleWalks.mp hl).2, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [simpleWalkSum, hne, le_zero]⟩

/-- Relabelling the vertices preserves shortest distances. -/
theorem IsShortestDistances.submatrix {U : Type*} {D : Matrix V V (MinTropical R)}
    (h : IsShortestDistances W D) (e : U ≃ V) :
    IsShortestDistances (W.submatrix e e) (D.submatrix e e) := by
  intro u u'
  have hset : {x | ∃ l : List U, l.getLastD u = u' ∧ walkWeight (W.submatrix e e) u l = x} =
      {x | ∃ l : List V, l.getLastD (e u) = e u' ∧ walkWeight W (e u) l = x} := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.map e, by rw [List.getLastD_map, hl], (walkWeight_submatrix W e u l).symm⟩
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l.map e.symm, ?_, ?_⟩
      · apply e.injective
        rw [← List.getLastD_map (f := e), List.map_map, Equiv.self_comp_symm, List.map_id, hl]
      · rw [walkWeight_submatrix, List.map_map, Equiv.self_comp_symm, List.map_id]
  rw [hset]
  exact h (e u) (e u')

end Cslib.Algorithms.ShortestPaths
