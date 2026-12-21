/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.ModelTheory.Syntax
public import Cslib.Foundations.Relation.Defs
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# First-order terms represented by a shared graph

A row names a variable or a function with an ordered list of arguments.
The list can point to the same vertex more than once. A variable has just one
vertex, but two vertices may represent the same compound term. The graph is a
table. A query selects vertices in that table [DworkKanellakisMitchell1984],
§§2.1–2.2. All queries share the same validity proof and unfolding.

We use the ranked alphabet with names in `S` at every arity. A function symbol
is the name paired with the number of children. Thus the same name can denote
both a constant and a binary constructor. Variable names are separate. This
lets the row determine the symbol without an external arity table. Relating
these terms to an explicitly encoded language requires a translation of symbols.

## Main definitions

* `TermGraph.Valid` checks the table and rules out cycles.
* `TermGraph.Simple` permits sharing only at leaves.
* `TermGraph.Valid.term` unfolds a vertex into a first-order term. Its expansion
  can take exponentially more space than the graph. Use `TermGraph.Valid.term_eq`
  to unfold one in-range row.

## Main results

* `TermGraph.WellFormed.valid_of_lt_child` certifies tables in parent-first order.
* `TermGraph.Valid.induction` supports induction from leaves to parents.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], pp. 37–40.
-/

public section

open FirstOrder
open Cslib.ForMathlib.Relation (acyclic_of_rank)
open Cslib.ForMathlib.Relation.Acyclic (exists_rank)

namespace Cslib.TermRewriting

/-- A row of a term graph. Positions in `args` distinguish parallel arcs. -/
structure TermGraph.Row (S : Type*) where
  /-- Set exactly on variable rows. -/
  isVar : Bool
  /-- Variable or function name. -/
  name : S
  /-- Argument vertices in order, empty for variables and constants. -/
  args : List ℕ
  deriving Inhabited

/-- A table of vertices, numbered from zero. -/
structure TermGraph (S : Type*) where
  /-- The vertex table in any order. -/
  rows : List (TermGraph.Row S)

namespace TermGraph

/-- Ranked alphabet with names from `S` at each arity. -/
@[expose] def language (S : Type*) : FirstOrder.Language :=
  ⟨fun _ => S, fun _ => Empty⟩

instance {S : Type*} [DecidableEq S] (n : ℕ) : DecidableEq ((language S).Functions n) :=
  inferInstanceAs (DecidableEq S)

/-- An unfolded term uses the same names as the graph. -/
abbrev Term (S : Type*) := (language S).Term S

variable {S : Type*} [Inhabited S] (G : TermGraph S)

/-- Row lookup. Only indices below `G.rows.length` denote vertices. -/
@[expose] def row (x : ℕ) : Row S := (G.rows[x]?).getD default

/-- Number of outgoing slots. -/
@[expose] def arity (x : ℕ) : ℕ := (G.row x).args.length

/-- Target of slot `i`, used for `i < G.arity x`. -/
@[expose] def child (x i : ℕ) : ℕ := ((G.row x).args[i]?).getD 0

/-- An arc from a vertex to one of its arguments. -/
@[expose] def Edge (x y : ℕ) : Prop :=
  x < G.rows.length ∧ ∃ i < G.arity x, G.child x i = y

/-- Local validity conditions for a labeled directed graph. -/
@[mk_iff]
structure WellFormed : Prop where
  /-- Variables are leaves. -/
  leaf : ∀ x < G.rows.length, (G.row x).isVar → G.arity x = 0
  /-- Occurrences of one variable share a vertex. -/
  unique : ∀ x < G.rows.length, ∀ y < G.rows.length,
    (G.row x).isVar → (G.row y).isVar → (G.row x).name = (G.row y).name → x = y
  /-- Every argument points into the table. -/
  closed : ∀ x < G.rows.length, ∀ i < G.arity x, G.child x i < G.rows.length

/-- A labeled DAG in the sense of [DworkKanellakisMitchell1984], p. 37. -/
structure Valid : Prop extends G.WellFormed where
  /-- No vertex reaches itself by a nonempty path. -/
  acyclic : Relation.Acyclic G.Edge

/-- Only leaves may have two incoming arcs, even from the same vertex
([DworkKanellakisMitchell1984], p. 38). -/
@[expose] def Simple : Prop :=
  ∀ x < G.rows.length, ∀ i < G.arity x, ∀ y < G.rows.length, ∀ j < G.arity y,
    G.child x i = G.child y j → 0 < G.arity (G.child x i) → x = y ∧ i = j

variable {G}

/-- A row with an argument slot must be a function application. -/
theorem WellFormed.func_of_slot (h : G.WellFormed) {x i : ℕ} (hx : x < G.rows.length)
    (hi : i < G.arity x) : (G.row x).isVar = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  rw [h.leaf x hx hv] at hi
  exact Nat.not_lt_zero _ hi

/-- A well-formed table is acyclic if every argument points to a later row. -/
theorem WellFormed.valid_of_lt_child (h : G.WellFormed)
    (forward : ∀ x < G.rows.length, ∀ i < G.arity x, x < G.child x i) : G.Valid := by
  refine ⟨h, acyclic_of_rank (f := id) ?_⟩
  rintro x _ ⟨hx, i, hi, rfl⟩
  exact forward x hx i hi

/-- The target of an edge is a vertex. -/
private theorem WellFormed.target (h : G.WellFormed) {x y : ℕ} (e : G.Edge x y) :
    y < G.rows.length := by
  obtain ⟨hx, i, hi, rfl⟩ := e
  exact h.closed x hx i hi

namespace Valid

variable (h : G.Valid)

private theorem heights (h : G.Valid) :
    ∃ f : ℕ → ℕ, ∀ x y, G.Edge x y → f y < f x := by
  have rev : Relation.Acyclic (flip G.Edge) :=
    ⟨fun a p => h.acyclic.irrefl a (Relation.transGen_swap.mp p)⟩
  obtain ⟨r, _, lt⟩ := exists_rank rev (Finset.range G.rows.length)
    fun _ _ e => ⟨Finset.mem_range.mpr (h.target e), Finset.mem_range.mpr e.1⟩
  exact ⟨r, fun x y => lt y x⟩

/-- The term at a vertex. This mathematical unfolding can be exponentially large. -/
noncomputable def term (h : G.Valid) (x : ℕ) : Term S :=
  if _hx : x < G.rows.length then
    if (G.row x).isVar then .var (G.row x).name
    else .func (l := G.arity x) (G.row x).name (fun i => h.term (G.child x i))
  else .var default
termination_by h.heights.choose x
decreasing_by exact h.heights.choose_spec x _ ⟨_hx, i, i.isLt, rfl⟩

/-- Unfolding one row preserves its symbol and the order of its arguments. -/
theorem term_eq {x : ℕ} (hx : x < G.rows.length) :
    h.term x = if (G.row x).isVar then .var (G.row x).name
      else .func (l := G.arity x) (G.row x).name (fun i => h.term (G.child x i)) := by
  rw [term, dite_eq_left hx]

/-- Induct over the graph from the leaves up, without assuming a particular row order. -/
@[elab_as_elim] theorem induction (h : G.Valid) {P : ∀ x, x < G.rows.length → Prop}
    (x : ℕ) (hx : x < G.rows.length)
    (step : ∀ y (hy : y < G.rows.length),
      (∀ i (hi : i < G.arity y), P (G.child y i) (h.closed y hy i hi)) → P y hy) : P x hx :=
  step x hx fun i hi => h.induction _ (h.closed x hx i hi) step
termination_by h.heights.choose x
decreasing_by exact h.heights.choose_spec x _ ⟨hx, i, hi, rfl⟩

end Valid
end TermGraph
end Cslib.TermRewriting
