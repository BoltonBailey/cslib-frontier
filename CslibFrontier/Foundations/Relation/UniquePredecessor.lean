/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Relation

/-!
# Directed reachability with unique predecessors

Keep edges entering the target, even if it is a shared sink. An undirected
walk can stop the first time it visits the target. Before that visit, a
backward step has to undo the last edge of a directed path, provided we
remove edges into the source and all other sinks.

## Main results

* `Cslib.ForMathlib.Relation.reflTransGen_iff_cut_of_unique_predecessor` reduces directed
  reachability to one undirected connectivity test.
-/

public section

namespace Cslib.ForMathlib.Relation

open _root_.Relation

/-- Suppose every vertex with a successor has at most one predecessor. Delete
edges entering the source and those entering any sink other than the target.
Then undirected connectivity from `s` to `t` is equivalent to directed reachability
in the original relation. Cycles are allowed. -/
theorem reflTransGen_iff_cut_of_unique_predecessor {α : Type*} {R : α → α → Prop}
    (uniq : ∀ ⦃a b c d⦄, R a c → R b c → R c d → a = b) (s t : α) :
    ReflTransGen R s t ↔
      EqvGen (fun x y => R x y ∧ y ≠ s ∧ (y = t ∨ ∃ z, R y z)) s t := by
  let cut := fun x y => R x y ∧ y ≠ s ∧ (y = t ∨ ∃ z, R y z)
  have forward {p : α} (h : ReflTransGen R s p) :
      (p = t ∨ ∃ z, R p z) → EqvGen cut s p := by
    induction h with
    | refl => exact fun _ => .refl _
    | @tail x y _ e ih =>
      intro keep
      by_cases hy : y = s
      · subst y
        exact .refl _
      · exact .trans _ x _ (ih (.inr ⟨y, e⟩)) (.rel x y ⟨e, hy, keep⟩)
  -- Once the walk visits the target, later backward steps no longer matter.
  have backward {p : α} (h : EqvGen cut s p) :
      ReflTransGen R s p ∨ ReflTransGen R s t := by
    rw [← reflTransGen_symmGen] at h
    induction h with
    | refl => exact .inl .refl
    | @tail x y _ e ih =>
      rcases ih with path | hit
      · rcases e with e | ⟨e, ne, rfl | ⟨z, f⟩⟩
        · exact .inl (path.tail e.1)
        · exact .inr path
        · obtain h | ⟨w, prev, last⟩ := path.cases_tail
          · exact (ne h).elim
          · exact .inl (uniq last e f ▸ prev)
      · exact .inr hit
  exact ⟨fun h => forward h (.inl rfl), fun h => (backward h).elim id id⟩

end Cslib.ForMathlib.Relation
