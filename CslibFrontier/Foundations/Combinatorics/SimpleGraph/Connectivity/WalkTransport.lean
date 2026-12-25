/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Transport along graph reachability

Induction-free transport combinators for `SimpleGraph.Reachable`: propagating predicates,
equivalences, function values, generalized reachability maps, connected-fiber lifts, and
closed-set induced lifts across edges without unpacking walks or rewriting to
`Relation.ReflTransGen`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.Reachable.imp_of_adj`: transport an edge-preserved predicate along
  reachability.
* `Cslib.ForMathlib.SimpleGraph.Reachable.lift_of_connected_fibers`: reachability lifts along a
  label map whose fibers are connected and whose source edges lift to reachable pairs.
* `SimpleGraph.Reachable.iff_of_adj`: an edge-invariant predicate has the same truth value at
  reachable vertices.
* `SimpleGraph.Reachable.apply_eq_of_adj`: an edge-invariant function takes the same value at
  reachable vertices.
* `SimpleGraph.Reachable.map_of_adj_reachable`: a map sending edges to reachable pairs preserves
  reachability.
* `SimpleGraph.Reachable.induce_of_closed`: reachability inside an edge-closed vertex set lifts to
  the induced subgraph.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : _root_.SimpleGraph V}

/-- If `P` is preserved across every edge of `G`, then `P` holds at every vertex reachable from a
vertex satisfying `P`. -/
theorem Reachable.imp_of_adj {P : V → Prop} {u v : V} (h : G.Reachable u v)
    (hP : ∀ ⦃a b⦄, G.Adj a b → P a → P b) (hu : P u) : P v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (hP hab hu)

/-- If `label : W → V` has `H`-connected fibers and every edge of `G` lifts to an `H`-reachable
pair over its endpoints, then reachability between `label a` and `label b` in `G` lifts to
`H`-reachability between `a` and `b`. -/
theorem Reachable.lift_of_connected_fibers {W : Type*} {H : _root_.SimpleGraph W} {u v : V}
    (h : G.Reachable u v) (label : W → V) {a b : W} (ha : label a = u) (hb : label b = v)
    (hfiber : ∀ ⦃x y : W⦄, label x = label y → H.Reachable x y)
    (hlift : ∀ ⦃u' v' : V⦄, G.Adj u' v' →
      ∃ x y : W, label x = u' ∧ label y = v' ∧ H.Reachable x y) :
    H.Reachable a b :=
  Reachable.imp_of_adj h (P := fun z => ∀ y : W, label y = z → H.Reachable a y)
    (fun _ _ huv hz _ hy =>
      let ⟨_, _, hx', hy', hxy⟩ := hlift huv
      (hz _ hx').trans (hxy.trans (hfiber (hy'.trans hy.symm))))
    (fun _ hy => hfiber (ha.trans hy.symm))
    b hb

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

variable {V W : Type*} {G : SimpleGraph V}

/-- If `P` is invariant across every edge of `G`, then `P` has the same truth value at any two
reachable vertices. -/
theorem Reachable.iff_of_adj {P : V → Prop} {u v : V} (h : G.Reachable u v)
    (hP : ∀ ⦃a b⦄, G.Adj a b → (P a ↔ P b)) : P u ↔ P v :=
  ⟨imp_of_adj h fun _ _ hab => (hP hab).mp, imp_of_adj h.symm fun _ _ hab => (hP hab).mp⟩

/-- If `f` is constant across every edge of `G`, then `f` takes the same value at any two reachable
vertices. -/
theorem Reachable.apply_eq_of_adj {α : Type*} {f : V → α} {u v : V} (h : G.Reachable u v)
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a = f b) : f u = f v :=
  imp_of_adj h (P := fun x => f u = f x) (fun _ _ hab heq => heq.trans (hf hab)) rfl

/-- If `f` sends every edge of `G` to a reachable pair in `H`, then `f` preserves reachability. -/
theorem Reachable.map_of_adj_reachable {H : SimpleGraph W} {u v : V} (h : G.Reachable u v)
    (f : V → W) (hf : ∀ ⦃a b⦄, G.Adj a b → H.Reachable (f a) (f b)) : H.Reachable (f u) (f v) :=
  imp_of_adj h (P := fun x => H.Reachable (f u) (f x)) (fun _ _ hab hr => hr.trans (hf hab)) .rfl

/-- If `S` is closed under adjacency in `G`, then reachability between vertices of `S` lifts to the
induced subgraph `G.induce S`. -/
theorem Reachable.induce_of_closed {S : Set V} {u v : V} (h : G.Reachable u v)
    (hS : ∀ ⦃a b⦄, G.Adj a b → a ∈ S → b ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  h.elim fun p => ⟨p.induce S fun _ hx =>
    imp_of_adj (p.reachable_of_mem_support p.start_mem_support hx) hS hu⟩

end SimpleGraph
