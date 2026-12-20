/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Antichain
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import CslibFrontier.Foundations.Order.Mirsky
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Perfect graphs and comparability graphs

A simple graph `G` is *perfect* (`Cslib.ForMathlib.SimpleGraph.IsPerfect`) when every finite
induced subgraph `G[S]` has chromatic number equal to its clique number: `χ(G[S]) = ω(G[S])`. Since
`ω ≤ χ` holds for every graph, perfection is equivalent to every finite induced subgraph being
`ω(G[S])`-colorable (`Cslib.ForMathlib.SimpleGraph.isPerfect_iff_forall_colorable`).

The *comparability graph* (`SimpleGraph.comparabilityGraph α`) of a partial order `α` joins
distinct comparable elements (`a < b ∨ b < a`). Its cliques are the chains of `α`
(`SimpleGraph.isClique_comparabilityGraph_iff`), its independent sets are the antichains
(`SimpleGraph.isIndepSet_comparabilityGraph_iff`), its `k`-colorings are coverings by `k`
antichains (`SimpleGraph.colorable_comparabilityGraph_iff`), and the `k`-colorings of its
complement are coverings by `k` chains (`SimpleGraph.colorable_compl_comparabilityGraph_iff`).

By Mirsky's theorem (`Cslib.ForMathlib.exists_antichain_coloring_iff`), every comparability graph
is perfect
(`SimpleGraph.isPerfect_comparabilityGraph`). The complementary theorem—that every cocomparability
graph `(comparabilityGraph α)ᶜ` is perfect, via Dilworth's theorem—lives in
`CslibFrontier.Algorithms.Lean.MaxFlow.GreeneKleitman`
(`Cslib.Algorithms.Lean.MaxFlow.isPerfect_compl_comparabilityGraph`).

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsPerfect`: every finite induced subgraph has
  `χ(G[S]) = ω(G[S])`.
* `SimpleGraph.comparabilityGraph`: the comparability graph of a partial order.

## Main results

* `Cslib.ForMathlib.SimpleGraph.isPerfect_iff_forall_colorable`: perfection via
  `ω(G[S])`-colorability of finite induced subgraphs.
* `Cslib.ForMathlib.SimpleGraph.IsPerfect.chromaticNumber_eq_cliqueNum`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfect.induce`: global `χ = ω` on finite perfect graphs and
  hereditary closure under induced subgraphs.
* `Cslib.ForMathlib.SimpleGraph.induce_compl`,
  `Cslib.ForMathlib.SimpleGraph.card_le_indepNum_mul_of_colorable`: complement commutes with
  induced subgraphs, and `|V| ≤ α(G) * k` for any `k`-colorable finite graph.
* `SimpleGraph.isClique_comparabilityGraph_iff`, `SimpleGraph.isIndepSet_comparabilityGraph_iff`:
  cliques are chains and independent sets are antichains.
* `SimpleGraph.colorable_comparabilityGraph_iff`,
  `SimpleGraph.colorable_compl_comparabilityGraph_iff`: colorings correspond to antichain and chain
  coverings.
* `SimpleGraph.isPerfect_comparabilityGraph`: every comparability graph is perfect (via Mirsky's
  theorem).

## References

* [L. Mirsky, *A dual of Dilworth's decomposition theorem*][Mirsky1971]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Chapter 65
  (locator not verified against primary source)
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

section Perfect

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is *perfect* if every finite induced subgraph `G[S]` has chromatic number
equal to its clique number: `χ(G[S]) = ω(G[S])`. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).chromaticNumber = (G.induce (S : Set V)).cliqueNum

/-- A graph is perfect iff every finite induced subgraph is `ω(G[S])`-colorable. -/
theorem isPerfect_iff_forall_colorable :
    IsPerfect G ↔
      ∀ S : Finset V, (G.induce (S : Set V)).Colorable (G.induce (S : Set V)).cliqueNum :=
  forall_congr' fun _ =>
    ⟨fun h => chromaticNumber_le_iff_colorable.mp h.le,
      fun h => le_antisymm (chromaticNumber_le_iff_colorable.mpr h) cliqueNum_le_chromaticNumber⟩

/-- A finite perfect graph has `χ(G) = ω(G)`. -/
theorem IsPerfect.chromaticNumber_eq_cliqueNum [Finite V] (hG : IsPerfect G) :
    G.chromaticNumber = G.cliqueNum := by
  have := Fintype.ofFinite V
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [← chromaticNumber_congr e, ← e.cliqueNum_eq]
  exact hG Finset.univ

/-- Perfection is hereditary: every induced subgraph of a perfect graph is perfect. -/
theorem IsPerfect.induce (hG : IsPerfect G) (s : Set V) : IsPerfect (G.induce s) := by
  intro T
  let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  let f : ↑(T : Set s) → ↑(S : Set V) :=
    fun x => ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↑(S : Set V) → V) h)),
      fun y => by
        obtain ⟨a, haT, ha⟩ := Finset.mem_map.mp y.property
        exact ⟨⟨a, haT⟩, Subtype.ext ha⟩⟩
  let e : (G.induce s).induce (T : Set s) ≃g G.induce (S : Set V) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := Iff.rfl }
  rw [chromaticNumber_congr e, e.cliqueNum_eq]
  exact hG S

/-- Inducing the complement `Gᶜ` on `s` gives the complement of the induced subgraph
`G.induce s`. -/
theorem induce_compl (G : SimpleGraph V) (s : Set V) :
    Gᶜ.induce s = (G.induce s)ᶜ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [induce_adj, compl_adj, ne_eq, Subtype.mk.injEq]

/-- Every `k`-colorable finite graph satisfies `|V| ≤ α(G) * k`, since each color class is an
independent set of size at most `α(G)`. -/
theorem card_le_indepNum_mul_of_colorable [Fintype V] {k : ℕ} (hc : G.Colorable k) :
    Fintype.card V ≤ G.indepNum * k := by
  classical
  obtain ⟨c⟩ := hc
  have hfib (i : Fin k) : (Finset.univ.filter (c · = i)).card ≤ G.indepNum :=
    IsIndepSet.card_le_indepNum fun _ hu _ hv _ hadj =>
      c.valid hadj ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] using
    (Finset.card_eq_sum_card_fiberwise (f := c) fun _ _ => Finset.mem_univ _).trans_le
      (Finset.sum_le_card_nsmul Finset.univ _ G.indepNum fun i _ => hfib i)

end Perfect

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph
open Cslib.ForMathlib (exists_antichain_coloring_iff)

section Perfect

variable {V : Type*} {G : SimpleGraph V}

theorem isPerfect_iff :
    IsPerfect G ↔
      ∀ S : Finset V, (G.induce (S : Set V)).chromaticNumber = (G.induce (S : Set V)).cliqueNum :=
  by rfl

end Perfect

section Comparability

variable {α : Type*} [PartialOrder α]

/-- The *comparability graph* of a partial order `α`: distinct elements are adjacent when they are
comparable (`a < b ∨ b < a`). -/
def comparabilityGraph (α : Type*) [PartialOrder α] : SimpleGraph α where
  Adj a b := a < b ∨ b < a
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun a h => h.elim (lt_irrefl a) (lt_irrefl a)⟩

@[simp]
theorem comparabilityGraph_adj {a b : α} : (comparabilityGraph α).Adj a b ↔ a < b ∨ b < a := by
  rfl

instance [DecidableLT α] : DecidableRel (comparabilityGraph α).Adj :=
  fun a b => decidable_of_iff (a < b ∨ b < a) comparabilityGraph_adj.symm

/-- Inducing `comparabilityGraph α` on a subset `s` gives the comparability graph of `s`. -/
@[simp]
theorem induce_comparabilityGraph (s : Set α) :
    (comparabilityGraph α).induce s = comparabilityGraph s := by
  ext a b
  rfl

/-- Inducing `(comparabilityGraph α)ᶜ` on `s` gives the complement of `comparabilityGraph s`. -/
@[simp]
theorem induce_compl_comparabilityGraph (s : Set α) :
    (comparabilityGraph α)ᶜ.induce s = (comparabilityGraph s)ᶜ := by
  rw [induce_compl, induce_comparabilityGraph]

/-- Cliques of the comparability graph are chains of the partial order. -/
theorem isClique_comparabilityGraph_iff {s : Set α} :
    (comparabilityGraph α).IsClique s ↔ IsChain (· ≤ ·) s := by
  refine ⟨fun h a ha b hb hab => (comparabilityGraph_adj.mp (h ha hb hab)).imp le_of_lt le_of_lt,
    fun h a ha b hb hab => comparabilityGraph_adj.mpr <|
      (h ha hb hab).imp (fun hle => lt_of_le_of_ne hle hab)
        (fun hle => lt_of_le_of_ne hle hab.symm)⟩

/-- Independent sets of the comparability graph are antichains of the partial order. -/
theorem isIndepSet_comparabilityGraph_iff {s : Set α} :
    (comparabilityGraph α).IsIndepSet s ↔ IsAntichain (· ≤ ·) s := by
  refine ⟨fun h a ha b hb hab hle =>
      h ha hb hab (comparabilityGraph_adj.mpr (.inl (lt_of_le_of_ne hle hab))),
    fun h a ha b hb hab hadj => (comparabilityGraph_adj.mp hadj).elim
      (fun hlt => h ha hb hab hlt.le) (fun hlt => h hb ha hab.symm hlt.le)⟩

/-- Proper `k`-colorings of `comparabilityGraph α` correspond to coverings by `k` antichains. -/
theorem colorable_comparabilityGraph_iff {k : ℕ} :
    (comparabilityGraph α).Colorable k ↔
      ∃ f : α → Fin k, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i}) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C, fun i a ha b hb hab hle =>
      C.valid (comparabilityGraph_adj.mpr (.inl (lt_of_le_of_ne hle hab))) (ha.trans hb.symm)⟩
  · rintro ⟨f, hf⟩
    refine ⟨Coloring.mk f fun {a b} hab heq => (comparabilityGraph_adj.mp hab).elim ?_ ?_⟩
    · exact fun h => hf (f a) rfl heq.symm h.ne h.le
    · exact fun h => hf (f b) rfl heq h.ne h.le

/-- Proper `k`-colorings of `(comparabilityGraph α)ᶜ` correspond to coverings by `k` chains. -/
theorem colorable_compl_comparabilityGraph_iff {k : ℕ} :
    (comparabilityGraph α)ᶜ.Colorable k ↔
      ∃ f : α → Fin k, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C, fun i a ha b hb hab => ?_⟩
    by_contra h
    push Not at h
    exact C.valid ⟨hab, fun hc => (comparabilityGraph_adj.mp hc).elim
      (fun hlt => h.1 hlt.le) (fun hlt => h.2 hlt.le)⟩ (ha.trans hb.symm)
  · rintro ⟨f, hf⟩
    refine ⟨Coloring.mk f fun {a b} hab heq => ?_⟩
    exact (hf (f a) rfl heq.symm hab.1).elim
      (fun h => hab.2 (comparabilityGraph_adj.mpr (.inl (lt_of_le_of_ne h hab.1))))
      (fun h => hab.2 (comparabilityGraph_adj.mpr (.inr (lt_of_le_of_ne h hab.1.symm))))

/-- **Perfection of comparability graphs** (via Mirsky's theorem [Mirsky1971]; [Schrijver2003],
Chapter 65, locator not verified against primary source): the comparability graph of any partial
order `α` is perfect. -/
theorem isPerfect_comparabilityGraph : IsPerfect (comparabilityGraph α) := by
  rw [isPerfect_iff_forall_colorable]
  intro S
  rw [induce_comparabilityGraph, colorable_comparabilityGraph_iff, exists_antichain_coloring_iff]
  intro C hC
  exact (isClique_comparabilityGraph_iff.mpr hC).card_le_cliqueNum

end Comparability

end SimpleGraph
