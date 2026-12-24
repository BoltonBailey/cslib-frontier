/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Defs.LinearOrder

/-!
# Tightening one arc of a distance matrix

`tightenArc D u v c` lowers the entry from `u` to `v` of a distance matrix to at most `c`. For a
system of difference constraints `t j - t i ≤ D i j`, this adds the constraint `t v - t u ≤ c`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V α : Type*} [DecidableEq V]

/-- The matrix `D` with the entry from `u` to `v` lowered to at most `c`. -/
@[expose] def tightenArc [Min α] (D : V → V → α) (u v : V) (c : α) : V → V → α :=
  fun i j => if i = u ∧ j = v then min (D i j) c else D i j

/-- Tightening does not raise an entry. -/
theorem tightenArc_le [LinearOrder α] (D : V → V → α) (u v : V) (c : α) (i j : V) :
    tightenArc D u v c i j ≤ D i j := by
  unfold tightenArc
  split_ifs
  exacts [min_le_left _ _, le_rfl]

/-- The tightened entry is at most the new bound. -/
theorem tightenArc_apply_le [LinearOrder α] (D : V → V → α) (u v : V) (c : α) :
    tightenArc D u v c u v ≤ c := by
  simp [tightenArc]

/-- A bound on the tightened matrix: one on the old entries, and one on the new one. -/
theorem le_tightenArc_iff [LinearOrder α] {D M : V → V → α} {u v : V} {c : α} :
    (∀ i j, M i j ≤ tightenArc D u v c i j) ↔ (∀ i j, M i j ≤ D i j) ∧ M u v ≤ c := by
  refine ⟨fun h => ⟨fun i j => (h i j).trans (tightenArc_le D u v c i j),
    (h u v).trans (tightenArc_apply_le D u v c)⟩, fun ⟨h, hc⟩ i j => ?_⟩
  unfold tightenArc
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij
    exact le_min (h _ _) hc
  · exact h i j

end Cslib.Algorithms.ShortestPaths
