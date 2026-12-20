/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Walk/Chord.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Reversing and extending chordless walks

`Cslib.ForMathlib.SimpleGraph.Walk.IsChordless.reverse` reverses a chordless walk.
`Cslib.ForMathlib.SimpleGraph.Walk.IsChordless.cons` prepends an edge when the new initial vertex
has no neighbors in the old support except the old initial vertex. Together with `Walk.IsPath`,
these lemmas support induced-path arguments without a new predicate.
-/

public section

open SimpleGraph.Walk

namespace Cslib.ForMathlib.SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}

/-- Reversing a chordless walk preserves chordlessness. -/
theorem IsChordless.reverse (hp : p.IsChordless) : p.reverse.IsChordless := by
  rw [isChordless_iff_forall_mem_edges] at hp ⊢
  simpa only [support_reverse, List.mem_reverse, edges_reverse] using hp

variable {w : V}

/-- Prepending an edge preserves chordlessness when the new vertex is adjacent to no other
vertex in the walk's support. -/
theorem IsChordless.cons (hp : p.IsChordless) (hwu : G.Adj w u)
    (hadj : ∀ a ∈ p.support, G.Adj w a → a = u) : (p.cons hwu).IsChordless := by
  rw [isChordless_iff_forall_mem_edges]
  intro a b ha hb hab
  simp only [support_cons, List.mem_cons] at ha hb
  simp only [edges_cons, List.mem_cons]
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact (G.ne_of_adj hab rfl).elim
    · left
      rw [hadj _ hb hab]
  · rcases hb with rfl | hb
    · left
      rw [hadj _ ha hab.symm, Sym2.eq_swap]
    · exact Or.inr (hp.mem_edges ha hb hab)

end Cslib.ForMathlib.SimpleGraph.Walk
