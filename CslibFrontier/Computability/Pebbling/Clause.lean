/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Search

/-!
# Identifying the violated pebbling clause

At a target vertex, a true label violates the negative unit clause and a false one can violate
the propagation clause. The original relation below retains this distinction so that a witness
determines the falsifying pattern on a fixed set of variables. In particular, even on the
one-vertex DAG no single clause label works on both inputs.

## Main definitions

* `Cslib.Pebbling.PebblingClause` labels the negative target clause by `none` and the
  propagation clause at each vertex by its corresponding option value.
-/

public section

namespace Cslib.Pebbling

/-- A violated pebbling clause. The source rule requires the source to be true. -/
@[expose] def PebblingClause {V : Type*} (G : Digraph V) (t : V) (z : V → Bool) :
    Option V → Prop
  | none => z t = true
  | some v => z v = false ∧ ∀ u, G.Adj u v → z u = true

/-- Forgetting which of the two clauses at the target was violated recovers vertex search. -/
theorem pebblingSearch_iff_exists_pebblingClause {V : Type*} {G : Digraph V} {t : V}
    {z : V → Bool} {v : V} :
    PebblingSearch G t z v ↔ ∃ i, PebblingClause G t z i ∧ i.getD t = v := by
  constructor
  · rintro (⟨rfl, h⟩ | h)
    · exact ⟨none, h, rfl⟩
    · exact ⟨some v, h, rfl⟩
  · rintro ⟨_ | w, h, rfl⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr h

private example (G : Digraph Unit) :
    ¬ ∃ i, ∀ z, PebblingClause G () z i := by
  rintro ⟨_ | v, hi⟩
  · exact Bool.false_ne_true (hi fun _ => false)
  · exact Bool.false_ne_true (hi fun _ => true).1.symm

end Cslib.Pebbling
