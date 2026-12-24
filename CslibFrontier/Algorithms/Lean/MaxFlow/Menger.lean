/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Menger's Theorem via Integral Max-Flow/Min-Cut

Derives finite forms of **Menger's theorem** ([Menger1927]) from the integral max-flow/min-cut
theorem `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut` and flow path
decomposition (`Cslib.Algorithms.Lean.MaxFlow.Network.Flow.exists_flowPaths`). Pure graph
notions (`Digraph.IsDipath`, `Digraph.ArcDisjoint`, `Digraph.InternallyDisjoint`,
`Digraph.IsArcCut`, `Digraph.IsVertexCut`, `Digraph.outArcs`, `Cslib.Multidigraph.IsDipath`,
`Cslib.Multidigraph.IsArcCut`, `Cslib.Multidigraph.outArcs`, `SimpleGraph.IsVertexSeparator`,
`SimpleGraph.InternallyDisjoint`, `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) live in
`CslibFrontier.Foundations.Combinatorics`.

## Main results

* **Integral-capacity path packing & directed multidigraphs:**
  `exists_arcCap_eq_cutCapacity`, `exists_arcCap_iff_forall_isCut`,
  `exists_multidigraph_arcDisjoint_eq_outArcs`,
  `exists_multidigraph_arcDisjoint_iff_forall_isArcCut` (cf. [Schrijver2017], §4.1, Corollary 4.1b
  for directed multigraphs and Theorem 4.2 remark for integer capacities).
* **Two-terminal directed forms** (cf. [Schrijver2017], §4.1, Corollaries 4.1b and 4.1a):
  `exists_arcDisjoint_iff_forall_isArcCut`, `exists_arcDisjoint_eq_outArcs`,
  `exists_internallyDisjoint_iff_forall_isVertexCut`, `exists_internallyDisjoint_eq_isVertexCut`.
* **Two-terminal undirected forms** (cf. [Diestel2025], Corollary 3.3.5):
  `isEdgeReachable_iff_exists_edgeDisjoint`, `exists_edgeDisjoint_eq_not_reachable`,
  `exists_internallyDisjoint_iff_forall_isVertexSeparator`,
  `exists_internallyDisjoint_eq_isVertexSeparator`.
* **Set-to-set `A`–`B` vertex Menger** (cf. [Schrijver2017], §4.1, Theorem 4.1; [Diestel2025],
  Theorem 3.3.1): `exists_vertexDisjoint_eq_isSeparator`,
  `exists_vertexDisjoint_iff_forall_isSeparator` (directed), and
  `exists_disjoint_walk_eq_isSeparator`, `exists_disjoint_walk_iff_forall_isSeparator`
  (undirected).
* **Global `k`-connectivity forms** (cf. [Diestel2025], Theorem 3.3.6 and `κ ≤ λ`):
  `isVertexConnected_iff_forall_exists_injective_internallyDisjoint`,
  `isVertexConnected_iff_of_nontrivial`, `isVertexConnected_iff_forall_exists_finset`,
  `isEdgeConnected_iff_forall_exists_edgeDisjoint`,
  `isEdgeConnected_iff_forall_ne_exists_injective_edgeDisjoint`, and
  `isEdgeConnected_of_isVertexConnected`.

## Scope

Finite graphs, finite multidigraphs, and integral capacities only. The unguarded two-terminal
`iff` characterizations index path families by `Fin k` over arbitrary terminal pairs (extending
the distinct-terminal setting of edge/arc results and the distinct-non-adjacent-terminal setting
of vertex results via vacuous cuts and repeated `0`- or `1`-edge paths on degenerate pairs).
Infinite graphs (Erdős–Menger) and executable connectivity solvers are not covered here.

## References

* [K. Menger, *Zur allgemeinen Kurventheorie*][Menger1927]
* [A. Schrijver, *A Course in Combinatorial Optimization*][Schrijver2017], §4.1
* [R. Diestel, *Graph Theory*][Diestel2025], §1.4 and §3.3
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Cslib.ForMathlib.SimpleGraph (IsSeparator IsVertexConnected)

section PathLemmas

variable {V : Type*}

/-- If every list in a family avoids `v` as its head and every arc `(u, v)` lies on at most
`c u v` of the lists, then at most `∑ u, c u v` of the lists visit `v`. -/
private theorem card_filter_mem_le_sum [Fintype V] [DecidableEq V] {k : ℕ} (P : Fin k → List V)
    (v : V) (hhead : ∀ i, (P i).head? ≠ some v) (c : V → V → ℕ)
    (hc : ∀ u, (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ c u v) :
    (Finset.univ.filter fun i => v ∈ P i).card ≤ ∑ u, c u v :=
  Finset.card_le_sum_of_forall_exists
    (fun u => Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs)
    (fun i hi =>
      (List.exists_mem_consecutivePairs_snd_eq (Finset.mem_filter.mp hi).2 (hhead i)).imp
        fun _ hu => ⟨Finset.mem_univ _, by simp [hu]⟩)
    fun u _ => hc u

end PathLemmas

/-! ### Integral-capacity path packing and directed Menger -/

section Directed

variable {V : Type*}

/-- The support digraph of a network: arcs of positive capacity. -/
@[expose] def Network.posCapDigraph (N : Network V) : Digraph V where
  Adj u v := 0 < N.cap u v

instance instDecidableRelPosCapDigraph (N : Network V) : DecidableRel N.posCapDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable (0 < N.cap u v))

section CapAndArc

variable [Fintype V] [DecidableEq V]

/-- Integral max-flow/min-cut packaged as capacity-respecting simple paths without antiparallel
overlap. -/
private theorem exists_cap_flowPaths (N : Network V) (hst : N.s ≠ N.t) :
    ∃ S : Finset V, N.IsCut S ∧
      ∃ P : Fin (N.cutCapacity S) → List V,
        (∀ i, N.posCapDigraph.IsDipath N.s N.t (P i)) ∧
        (∀ u v,
          (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ N.cap u v) ∧
        ∀ i j a b, (a, b) ∈ (P i).consecutivePairs → (b, a) ∉ (P j).consecutivePairs := by
  obtain ⟨f₀, S, -, hScut, hval⟩ := Network.exists_maxFlow_eq_minCut (N := N) hst
  have hval' : f₀.cancel.value = (N.cutCapacity S : ℤ) := by rw [Network.Flow.value_cancel, hval]
  obtain ⟨P, hP, hcount⟩ := f₀.cancel.exists_flowPaths
  have hk : f₀.cancel.value.toNat = N.cutCapacity S := by omega
  refine ⟨S, hScut.1, fun i => P (Fin.cast hk.symm i), fun i => ?_, fun u v => ?_,
    fun i j a b hab hba => (f₀.cancel_eq_zero_or a b).elim
      ((hP _).2.2.2 _ hab).ne' ((hP _).2.2.2 _ hba).ne'⟩
  · obtain ⟨hnd, hs, ht, hpos⟩ := hP (Fin.cast hk.symm i)
    exact ⟨hnd, hs, ht, List.isChain_iff_forall_mem_consecutivePairs.mpr fun e he =>
      lt_of_lt_of_le (hpos e he) (f₀.cancel.le_cap e.1 e.2)⟩
  · exact (Finset.card_le_card_of_injOn (Fin.cast hk.symm) (fun _ hi => by simpa using hi)
      fun _ _ _ _ h => Fin.cast_injective _ h).trans ((hcount u v).trans (f₀.cancel.le_cap u v))

omit [Fintype V] [DecidableEq V] in
/-- **Weak duality for capacity-constrained paths**: if `k` simple `s`–`t` paths use each arc
`(u, v)` at most `N.cap u v` times, then `k` is at most the capacity of any `s`–`t` cut `S`. -/
theorem card_le_cutCapacity_of_cap [Fintype V] [DecidableEq V] {N : Network V} {k : ℕ}
    {P : Fin k → List V} (hP : ∀ i, N.posCapDigraph.IsDipath N.s N.t (P i))
    (hcap : ∀ u v,
      (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ N.cap u v)
    {S : Finset V} (hS : N.IsCut S) : k ≤ N.cutCapacity S := by
  have hbd : ∀ i, ∃ e ∈ (P i).consecutivePairs, e.1 ∈ S ∧ e.2 ∉ S := fun i => by
    obtain ⟨_, hps, hpt, _⟩ := hP i
    exact List.exists_mem_consecutivePairs_boundary (· ∈ S) hps hpt hS.1 hS.2
  choose e he heS heS' using hbd
  refine (Finset.card_fin k).symm.trans_le <| Finset.card_le_sum_of_forall_exists
    (fun u => (Finset.univ \ S).biUnion fun v =>
      Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs)
    (fun i _ => ⟨(e i).1, heS i, Finset.mem_biUnion.mpr
      ⟨(e i).2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heS' i⟩, by simpa using he i⟩⟩)
    fun u _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => hcap u v)

/-- **Integral-capacity path packing** ([Schrijver2017], §4.1/Theorem 4.2 remark): for `N.s ≠ N.t`,
there exist an `s`–`t` cut `S` and `N.cutCapacity S` simple `s`–`t` paths along positive-capacity
arcs using each arc `(u, v)` at most `N.cap u v` times. -/
theorem exists_arcCap_eq_cutCapacity (N : Network V) (hst : N.s ≠ N.t) :
    ∃ S : Finset V, N.IsCut S ∧
      ∃ P : Fin (N.cutCapacity S) → List V,
        (∀ i, N.posCapDigraph.IsDipath N.s N.t (P i)) ∧
        ∀ u v,
          (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ N.cap u v := by
  obtain ⟨S, hS, P, hP, hcap, -⟩ := exists_cap_flowPaths N hst
  exact ⟨S, hS, P, hP, hcap⟩

/-- **Integral-capacity path-packing characterization**: in a finite network `N`, there exists a
`Fin k`-indexed family of simple directed `N.s`–`N.t` paths along positive-capacity arcs using
each arc `(u, v)` at most `N.cap u v` times if and only if every `N.s`–`N.t` cut has capacity at
least `k`.

For context, the integer-capacity remark in [Schrijver2017], §4.1 / Theorem 4.2 considers
distinct terminals (`N.s ≠ N.t`). When `N.s = N.t`, no `N.s`–`N.t` cut exists so the right-hand
side holds vacuously, while the left-hand side holds for every `k` via `k` repeated copies of
the trivial `0`-arc path `[N.s]`. -/
theorem exists_arcCap_iff_forall_isCut (N : Network V) (k : ℕ) :
    (∃ P : Fin k → List V, (∀ i, N.posCapDigraph.IsDipath N.s N.t (P i)) ∧
      ∀ u v, (Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs).card ≤ N.cap u v) ↔
      ∀ S : Finset V, N.IsCut S → k ≤ N.cutCapacity S :=
  ⟨fun ⟨_, hP, hcap⟩ _ hS => card_le_cutCapacity_of_cap hP hcap hS, fun h => by
    by_cases hst : N.s = N.t
    · exact ⟨fun _ => [N.s], fun _ =>
        ⟨List.nodup_singleton _, rfl, by simp [hst], List.isChain_singleton _⟩, fun _ _ => by simp⟩
    · obtain ⟨S, hS, P, hP, hcap⟩ := exists_arcCap_eq_cutCapacity N hst
      have hk : k ≤ N.cutCapacity S := h S hS
      exact ⟨fun i => P (Fin.castLE hk i), fun _ => hP _, fun u v =>
        (Finset.card_le_card_of_injOn (Fin.castLE hk) (fun _ hi => by simpa using hi)
          fun _ _ _ _ h' => Fin.castLE_injective hk h').trans (hcap u v)⟩⟩

end CapAndArc

end Directed

/-! ### Multidigraph arc-disjoint Menger -/

section Multidigraph

variable {V E : Type*} (src tgt : E → V)

private noncomputable def multiNetwork [DecidableEq V] [Fintype E]
    (s t : V) : Network V where
  cap u v := (Finset.univ.filter fun e => src e = u ∧ tgt e = v).card
  s := s
  t := t

private theorem cutCapacity_multiNetwork [Fintype V] [DecidableEq V] [Fintype E] (s t : V)
    (S : Finset V) :
    (multiNetwork src tgt s t).cutCapacity S = (Multidigraph.outArcs src tgt S).card := by
  simp only [Network.cutCapacity, multiNetwork, Multidigraph.outArcs, Finset.card_filter]
  trans ∑ e : E, ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if src e = u ∧ tgt e = v then 1 else 0
  · simp_rw [Finset.sum_comm (s := Finset.univ \ S)]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp [ite_and, Finset.sum_ite_irrel]

/-- **Menger's theorem, directed multidigraph arc-disjoint form, with a matching cut**
([Menger1927]; [Schrijver2017], §4.1, Corollary 4.1b for directed multigraphs): for distinct
`s`, `t` in a finite multidigraph `src tgt : E → V`, there are `(outArcs src tgt S).card`
pairwise arc-disjoint simple directed `s`–`t` paths for some `S` with `s ∈ S`, `t ∉ S`. -/
theorem exists_multidigraph_arcDisjoint_eq_outArcs [Finite V] [DecidableEq V] [Fintype E]
    {s t : V} (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧
      ∃ Q : Fin (Multidigraph.outArcs src tgt S).card → List E,
        (∀ i, Multidigraph.IsDipath src tgt s t (Q i)) ∧
        Pairwise fun i j => (Q i).Disjoint (Q j) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS, P, hP, hcap⟩ := exists_arcCap_eq_cutCapacity (multiNetwork src tgt s t) hst
  have hcard := cutCapacity_multiNetwork src tgt s t S
  let I (u v : V) := Finset.univ.filter fun i => (u, v) ∈ (P i).consecutivePairs
  let A (u v : V) := Finset.univ.filter fun e : E => src e = u ∧ tgt e = v
  let emb (u v : V) : I u v ↪ A u v :=
    (I u v).equivFin.toEmbedding.trans
      ((Fin.castLEEmb (hcap u v)).trans (A u v).equivFin.symm.toEmbedding)
  have hpick (u v : V) (x : I u v) : src (emb u v x).val = u ∧ tgt (emb u v x).val = v :=
    (Finset.mem_filter.mp (emb u v x).property).2
  refine ⟨S, hS.1, hS.2, fun i => (P (Fin.cast hcard.symm i)).consecutivePairs.pmap
      (fun e he => (emb e.1 e.2 ⟨Fin.cast hcard.symm i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩).val)
      (fun _ he => he),
    fun i => by
      obtain ⟨hnd, hps, hpt, _⟩ := hP (Fin.cast hcard.symm i)
      exact (Multidigraph.isDipath_pmap_zip_tail src tgt _
        (fun e he => hpick e.1 e.2 _) hnd hps hpt (fun _ he => he)).1,
    fun i j hij e hei hej => ?_⟩
  obtain ⟨p₁, _, rfl⟩ := List.mem_pmap.mp hei
  obtain ⟨p₂, _, heq⟩ := List.mem_pmap.mp hej
  obtain rfl : p₁ = p₂ := Prod.ext
    ((hpick _ _ _).1.symm.trans (heq ▸ (hpick _ _ _).1))
    ((hpick _ _ _).2.symm.trans (heq ▸ (hpick _ _ _).2))
  exact hij (Fin.cast_injective hcard.symm
    (congrArg Subtype.val ((emb p₁.1 p₁.2).injective (Subtype.ext heq))).symm)

/-- **Directed multidigraph arc-disjoint cut characterization**: in a finite multidigraph
`src tgt : E → V`, there exists a `Fin k`-indexed family of pairwise arc-disjoint simple directed
`s`–`t` paths if and only if every `s`–`t` arc cut has at least `k` arcs.

For context, [Menger1927] and [Schrijver2017], §4.1, Corollary 4.1b (for directed multigraphs)
assume distinct terminals (`s ≠ t`), where each `s`–`t` dipath uses at least one arc so the
path family is automatically injective. Here `s = t` is also permitted: no `s`–`t` arc cut exists
so the right-hand side holds vacuously, while the left-hand side holds for every `k` via `k`
repeated copies of the trivial `0`-arc path `[]`. -/
theorem exists_multidigraph_arcDisjoint_iff_forall_isArcCut [Finite V] [Finite E]
    (s t : V) (k : ℕ) :
    (∃ Q : Fin k → List E, (∀ i, Multidigraph.IsDipath src tgt s t (Q i)) ∧
      Pairwise fun i j => (Q i).Disjoint (Q j)) ↔
      ∀ C : Finset E, Multidigraph.IsArcCut src tgt s t C → k ≤ C.card := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  refine ⟨fun ⟨_, hQ, hdisj⟩ _ hC =>
      Multidigraph.card_le_card_of_disjoint_of_isArcCut src tgt hQ hdisj hC, fun h => ?_⟩
  by_cases hst : s = t
  · subst hst
    exact ⟨fun _ => [], fun _ => ⟨List.isChain_nil, List.nodup_singleton s,
        fun _ h => by simp at h, fun _ => rfl, fun _ h => by simp at h⟩,
      fun _ _ _ _ he => by simp at he⟩
  · obtain ⟨S, hs, ht, Q, hQ, hdisj⟩ := exists_multidigraph_arcDisjoint_eq_outArcs src tgt hst
    have hk := h _ (Multidigraph.isArcCut_outArcs src tgt hs ht)
    exact ⟨fun i => Q (Fin.castLE hk i), fun _ => hQ _,
      fun _ _ hij => hdisj ((Fin.castLE_injective hk).ne hij)⟩

end Multidigraph

section Directed

variable {V : Type*}

section CapAndArc

variable [Fintype V] [DecidableEq V]

/-- The unit-capacity network of `G` with source `s` and sink `t`. -/
private def unitNetwork (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Network V where
  cap u v := if G.Adj u v then 1 else 0
  s := s
  t := t

private theorem cutCapacity_unitNetwork (G : Digraph V) [DecidableRel G.Adj] (s t : V)
    (S : Finset V) : (unitNetwork G s t).cutCapacity S = (G.outArcs S).card := by
  rw [Digraph.outArcs, Finset.card_filter, Finset.sum_product]
  rfl

/-- Unit-capacity max-flow/min-cut packaged for Menger: arc-disjoint `s`–`t` paths, as many as
the arcs leaving some `s`–`t` cut, with no arc used in both directions. -/
private theorem exists_unit_flowPaths (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∃ P : Fin (G.outArcs S).card → List V,
      (∀ i, G.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P ∧
      ∀ i j a b, (a, b) ∈ (P i).consecutivePairs → (b, a) ∉ (P j).consecutivePairs := by
  obtain ⟨S, hScut, P, hP, hcap, hanti⟩ := exists_cap_flowPaths (unitNetwork G s t) hst
  have hk := cutCapacity_unitNetwork G s t S
  have hadj (i) (e) (he : e ∈ (P i).consecutivePairs) : G.Adj e.1 e.2 := by
    have hpos := (List.isChain_iff_forall_mem_consecutivePairs.mp (hP i).2.2.2) e he
    by_contra h
    simp [Network.posCapDigraph, unitNetwork, h] at hpos
  refine ⟨S, hScut.1, hScut.2, fun i => P (Fin.cast hk.symm i),
    fun i => ⟨(hP _).1, (hP _).2.1, (hP _).2.2.1,
      List.isChain_iff_forall_mem_consecutivePairs.mpr (hadj _)⟩,
    fun i j hij e hei hej => hij <| Fin.cast_injective hk.symm <| Finset.card_le_one.mp
      ((hcap e.1 e.2).trans (by simp [unitNetwork, hadj _ e hei]))
      _ (by simpa using hei) _ (by simpa using hej),
    fun i j a b => hanti _ _ a b⟩

private theorem card_multidigraph_outArcs_arcSrc_arcTgt (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (Multidigraph.outArcs (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) S).card =
      (G.outArcs S).card := by
  have himg : (Multidigraph.outArcs (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) S).map
      ⟨Subtype.val, Subtype.val_injective⟩ = G.outArcs S := by
    ext ⟨a, b⟩
    simp [Multidigraph.mem_outArcs, Digraph.mem_outArcs, Multidigraph.arcSrc, Multidigraph.arcTgt,
      and_assoc]
  rw [← himg, Finset.card_map]

omit [Fintype V] [DecidableEq V] in
private theorem digraph_paths_of_multidigraph {G : Digraph V} {s t : V} {k : ℕ}
    {Q : Fin k → List (Subtype fun e : V × V => G.Adj e.1 e.2)}
    (hQ : ∀ i, Multidigraph.IsDipath (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) s t (Q i))
    (hdisj : Pairwise fun i j => (Q i).Disjoint (Q j)) :
    let P : Fin k → List V := fun i => s :: (Q i).map (Multidigraph.arcTgt G)
    (∀ i, G.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P := by
  refine ⟨fun i => ⟨(hQ i).2.1, rfl, (hQ i).getLast?_vertices, by
      have hc := (hQ i).isChain_toDigraph
      rwa [Multidigraph.toDigraph_arcSrc_arcTgt] at hc⟩,
    fun i j hij e hei hej => ?_⟩
  change e ∈ (s :: (Q i).map (Multidigraph.arcTgt G)).consecutivePairs at hei
  change e ∈ (s :: (Q j).map (Multidigraph.arcTgt G)).consecutivePairs at hej
  rw [(hQ i).consecutivePairs_vertices, List.mem_map] at hei
  rw [(hQ j).consecutivePairs_vertices, List.mem_map] at hej
  obtain ⟨a₁, ha₁, rfl⟩ := hei
  obtain ⟨a₂, ha₂, haEq⟩ := hej
  exact hdisj hij ha₁ (Subtype.ext haEq.symm ▸ ha₂)

/-- **Menger's theorem, directed arc-disjoint form, with a matching cut** ([Menger1927];
[Schrijver2017], §4.1, Corollary 4.1b): for distinct `s`, `t` there are `(G.outArcs S).card`
pairwise arc-disjoint directed `s`–`t` paths for some `S` with `s ∈ S`, `t ∉ S`. -/
theorem exists_arcDisjoint_eq_outArcs (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∃ P : Fin (G.outArcs S).card → List V,
      (∀ i, G.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P := by
  obtain ⟨S, hs, ht, Q, hQ, hdisj⟩ :=
    exists_multidigraph_arcDisjoint_eq_outArcs (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) hst
  have hcard := card_multidigraph_outArcs_arcSrc_arcTgt G S
  exact ⟨S, hs, ht, _, digraph_paths_of_multidigraph (Q := fun i => Q (Fin.cast hcard.symm i))
    (fun i => hQ _) fun _ _ hij => hdisj ((Fin.cast_injective _).ne hij)⟩

omit [Fintype V] [DecidableEq V] in
/-- **Directed arc-disjoint cut characterization**: in a finite digraph `G`, there exists a
`Fin k`-indexed family of simple directed `s`–`t` paths satisfying `Digraph.ArcDisjoint` if and
only if every `s`–`t` arc cut has at least `k` arcs.

For context, [Menger1927] and [Schrijver2017], §4.1, Corollary 4.1b assume distinct terminals
(`s ≠ t`), where each `s`–`t` dipath uses at least one arc so `P` is automatically injective.
Here `s = t` is also permitted: no `s`–`t` arc cut exists so the right-hand side holds vacuously,
while the left-hand side holds for every `k` via `k` repeated copies of the trivial `0`-arc path
`[s]`. -/
theorem exists_arcDisjoint_iff_forall_isArcCut [Finite V] (G : Digraph V) (s t : V) (k : ℕ) :
    (∃ P : Fin k → List V, (∀ i, G.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P) ↔
      ∀ C : Finset (V × V), G.IsArcCut s t C → k ≤ C.card := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun ⟨_, hP, hdisj⟩ _ hC => Digraph.card_le_card_of_arcDisjoint_of_isArcCut hP hdisj hC,
    fun h => ?_⟩
  obtain ⟨Q, hQ, hdisj⟩ :=
    (exists_multidigraph_arcDisjoint_iff_forall_isArcCut
      (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) s t k).mpr fun C' hC' => by
        have hCut : G.IsArcCut s t (C'.map ⟨Subtype.val, Subtype.val_injective⟩) := fun p hp => by
          obtain ⟨hq, -, hzip⟩ := Multidigraph.isDipath_pmap_zip_tail
            (Multidigraph.arcSrc G) (Multidigraph.arcTgt G) (fun e he => ⟨e, he⟩)
            (fun _ _ => ⟨rfl, rfl⟩) hp.1 hp.2.1 hp.2.2.1
            (List.isChain_iff_forall_mem_consecutivePairs.mp hp.2.2.2)
          obtain ⟨a, ha, haC'⟩ := hC' _ hq
          exact ⟨a.val, hzip ▸ List.mem_map_of_mem ha, Finset.mem_map_of_mem _ haC'⟩
        simpa using h _ hCut
  exact ⟨_, digraph_paths_of_multidigraph hQ hdisj⟩

end CapAndArc

/-- Vertex splitting of `G`: arcs `(u, true) → (v, false)` of capacity `2` for the arcs of `G`, and
splitting arcs `(v, false) → (v, true)` of capacity `1` for `v ≠ s, t`. -/
private def splitNetwork [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) : Network (V × Bool) where
  cap x y :=
    if x.2 = true ∧ y.2 = false ∧ G.Adj x.1 y.1 then 2
    else if x.2 = false ∧ y.2 = true ∧ x.1 = y.1 ∧ x.1 ≠ s ∧ x.1 ≠ t then 1
    else 0
  s := (s, true)
  t := (t, false)

section Split

variable [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {s t : V}

@[local simp]
private theorem splitNetwork_cap_tf (u v : V) :
    (splitNetwork G s t).cap (u, true) (v, false) = if G.Adj u v then 2 else 0 := by
  simp [splitNetwork]

@[local simp]
private theorem splitNetwork_cap_ft (u v : V) :
    (splitNetwork G s t).cap (u, false) (v, true) =
      if u = v ∧ u ≠ s ∧ u ≠ t then 1 else 0 := by
  simp [splitNetwork]

variable [Fintype V]

private theorem split_flow_eq_zero (f : (splitNetwork G s t).Flow) {x y : V × Bool}
    (h : (splitNetwork G s t).cap x y = 0) : f x y = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ f.le_cap x y)

private theorem split_flow_same (f : (splitNetwork G s t).Flow) (u v : V) (b : Bool) :
    f (u, b) (v, b) = 0 :=
  split_flow_eq_zero f (by cases b <;> simp [splitNetwork])

private theorem split_flow_ft_le (f : (splitNetwork G s t).Flow) (v : V) :
    f (v, false) (v, true) ≤ 1 := by
  have := f.le_cap (v, false) (v, true)
  simp only [splitNetwork_cap_ft] at this
  split_ifs at this <;> omega

private theorem split_flow_ft_ne (f : (splitNetwork G s t).Flow) {u v : V}
    (h : ¬ (u = v ∧ u ≠ s ∧ u ≠ t)) :
    f (u, false) (v, true) = 0 :=
  split_flow_eq_zero f (by simp [h])

private theorem split_flow_tf_zero (f : (splitNetwork G s t).Flow) {u v : V} (h : ¬ G.Adj u v) :
    f (u, true) (v, false) = 0 :=
  split_flow_eq_zero f (by simp [h])

omit [DecidableEq V] in
private theorem sum_split {M : Type*} [AddCommMonoid M] (g : V × Bool → M) :
    ∑ x, g x = ∑ w, g (w, true) + ∑ w, g (w, false) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_bool _

private theorem split_conserve (f : (splitNetwork G s t).Flow) (v : V) (b : Bool)
    (hs : (v, b) ≠ (s, true)) (ht : (v, b) ≠ (t, false)) :
    ∑ w, f (w, !b) (v, b) = ∑ w, f (v, b) (w, !b) := by
  have hc := f.conserve (v, b) hs ht
  cases b <;> simpa only [sum_split, Bool.not_false, Bool.not_true, split_flow_same,
    Finset.sum_const_zero, add_zero, zero_add] using hc

/-- Flow entering the tail copy `(v, false)` all comes from head copies and leaves through the
splitting arc. -/
private theorem split_inflow (f : (splitNetwork G s t).Flow) {v : V} (hvt : v ≠ t) :
    ∑ u, f (u, true) (v, false) = f (v, false) (v, true) := by
  rw [show ∑ u, f (u, true) (v, false) = ∑ w, f (v, false) (w, true) by
    simpa using split_conserve f v false (by simp) (by simp [hvt])]
  exact Finset.sum_eq_single v (fun _ _ hw => split_flow_ft_ne f fun h => hw h.1.symm) (by simp)

/-- Flow leaving the head copy `(u, true)` all goes to tail copies and enters through the
splitting arc. -/
private theorem split_outflow (f : (splitNetwork G s t).Flow) {u : V} (hus : u ≠ s) :
    ∑ v, f (u, true) (v, false) = f (u, false) (u, true) := by
  rw [show ∑ v, f (u, true) (v, false) = ∑ w, f (w, false) (u, true) by
    simpa using (split_conserve f u true (by simp [hus]) (by simp)).symm]
  exact Finset.sum_eq_single u (fun _ _ hw => split_flow_ft_ne f fun h => hw h.1) (by simp)

/-- Each arc of `G` carries at most one unit, except possibly a direct arc `s → t`. -/
private theorem split_thru (f : (splitNetwork G s t).Flow) (hadj : ¬ G.Adj s t) (u v : V) :
    f (u, true) (v, false) ≤ 1 := by
  rcases eq_or_ne v t with rfl | hvt
  · rcases eq_or_ne u s with rfl | hus
    · exact (split_flow_tf_zero f hadj).le.trans (Nat.zero_le 1)
    · exact (Finset.single_le_sum (f := fun w => f (u, true) (w, false))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
        ((split_outflow f hus).le.trans (split_flow_ft_le f u))
  · exact (Finset.single_le_sum (f := fun w => f (w, true) (v, false))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans
      ((split_inflow f hvt).le.trans (split_flow_ft_le f v))

end Split

/-- **Menger's theorem, directed vertex form, with a matching cut** ([Menger1927];
[Schrijver2017], §4.1, Corollary 4.1a): for distinct `s`, `t` with `¬ G.Adj s t`, there are `m`
pairwise internally disjoint directed `s`–`t` paths and an `s`–`t` vertex cut with `m`
vertices. -/
theorem exists_internallyDisjoint_eq_isVertexCut [Finite V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) (hadj : ¬ G.Adj s t) :
    ∃ (m : ℕ) (P : Fin m → List V), (∀ i, G.IsDipath s t (P i)) ∧
      Digraph.InternallyDisjoint s t P ∧ ∃ T : Finset V, G.IsVertexCut s t T ∧ T.card = m := by
  classical
  have := Fintype.ofFinite V
  have hst' : (splitNetwork G s t).s ≠ (splitNetwork G s t).t := by simp [splitNetwork]
  obtain ⟨f, -, hf, -, -⟩ := Network.exists_maxFlow_eq_minCut (splitNetwork G s t) hst'
  have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst').mp hf
  obtain ⟨hsR, htR⟩ : (s, true) ∈ f.reachableCut ∧ (t, false) ∉ f.reachableCut :=
    f.reachableCut_isCut hno
  have hval := f.value_eq_cutCapacity_reachableCut hno
  have hprop {u v} (huv : G.Adj u v) (hu : (u, true) ∈ f.reachableCut) :
      (v, false) ∈ f.reachableCut :=
    (f.mem_reachableCut_iff _).mpr <| ((f.mem_reachableCut_iff _).mp hu).tail <| by
      have := split_thru f hadj u v
      change 0 < ((splitNetwork G s t).cap (u, true) (v, false) - f (u, true) (v, false)) +
        f (v, false) (u, true)
      simp only [splitNetwork_cap_tf, huv, ↓reduceIte]
      omega
  let T : Finset V := Finset.univ.filter fun v =>
    (v, false) ∈ f.reachableCut ∧ (v, true) ∉ f.reachableCut
  have hTcut : G.IsVertexCut s t T := ⟨fun h => (Finset.mem_filter.mp h).2.2 hsR,
    fun h => htR (Finset.mem_filter.mp h).2.1, fun p ⟨_, hps, hpt, hchain⟩ => by
      obtain ⟨e, he, hSe, hSe'⟩ := List.exists_mem_consecutivePairs_boundary
        (fun v => (v, false) ∈ f.reachableCut ∨ v = s) hps hpt (Or.inr rfl)
        (by rintro (h | h); exacts [htR h, hst h.symm])
      have hna : (e.1, true) ∉ f.reachableCut := fun h =>
        hSe' (Or.inl (hprop (List.isChain_iff_forall_mem_consecutivePairs.mp hchain e he) h))
      exact ⟨e.1, List.fst_mem_of_mem_consecutivePairs he, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hSe.elim id fun h => absurd (h ▸ hsR) hna, hna⟩⟩⟩
  have hTcap : T.card ≤ (splitNetwork G s t).cutCapacity f.reachableCut := by
    rw [Network.cutCapacity, ← Finset.sum_product']
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (s := T.image fun v =>
        ((v, false), (v, true))) fun _ hx =>
      let ⟨_, hv, heq⟩ := Finset.mem_image.mp hx
      heq ▸ by simpa using (Finset.mem_filter.mp hv).2)
    rw [Finset.sum_image fun _ _ _ _ h => by simpa using h, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun v hv => by
      simp [splitNetwork_cap_ft, ne_of_mem_of_not_mem hv hTcut.1, ne_of_mem_of_not_mem hv hTcut.2.1]
  let g : (unitNetwork G s t).Flow :=
    { toFun := fun u v => f (u, true) (v, false)
      le_cap := fun u v => by
        dsimp only [unitNetwork]
        split_ifs with huv
        · exact split_thru f hadj u v
        · exact (split_flow_tf_zero f huv).le
      conserve := fun v hvs hvt => (split_inflow f hvt).trans (split_outflow f hvs).symm }
  have hgval : g.value = f.value := by
    have hin := (split_inflow f hst).trans (split_flow_ft_ne f fun h => h.2.1 rfl)
    change (∑ w, (f (s, true) (w, false) : ℤ)) - ∑ u, (f (u, true) (s, false) : ℤ) =
      (∑ y, (f (s, true) y : ℤ)) - ∑ x, (f x (s, true) : ℤ)
    rw [sum_split (fun y => (f (s, true) y : ℤ)), sum_split (fun x => (f x (s, true) : ℤ))]
    simp [split_flow_same, split_flow_ft_ne f (fun h => h.2.1 h.1), ← Nat.cast_sum, hin]
  obtain ⟨P, hP, hcount⟩ := g.exists_flowPaths
  have hPdi (i) : G.IsDipath s t (P i) :=
    ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1,
      List.isChain_iff_forall_mem_consecutivePairs.mpr fun e he =>
        by_contra fun hne => ((hP i).2.2.2 e he).ne' (split_flow_tf_zero f hne)⟩
  have hPdisj : Digraph.InternallyDisjoint s t P := fun i j hij v hvi hvj => by_contra fun hv =>
    let ⟨hvs, hvt⟩ := not_or.mp hv
    hij <| Finset.card_le_one.mp
      ((card_filter_mem_le_sum P v (fun l h => hvs (Option.some.inj (h.symm.trans (hP l).2.1)))
        (fun u w => g u w) (fun u => hcount u v)).trans
        ((split_inflow f hvt).le.trans (split_flow_ft_le f v)))
      i (by simpa using hvi) j (by simpa using hvj)
  have := Digraph.card_le_card_of_internallyDisjoint_of_isVertexCut hPdi hPdisj hTcut
  exact ⟨g.value.toNat, P, hPdi, hPdisj, T, hTcut, by omega⟩

/-- **Directed internally vertex-disjoint cut characterization**: in a finite digraph `G`, there
exists a `Fin k`-indexed family of simple directed `s`–`t` paths satisfying
`Digraph.InternallyDisjoint s t` if and only if every `s`–`t` vertex cut avoiding `s` and `t`
has at least `k` vertices.

For context, [Menger1927] and [Schrijver2017], §4.1, Corollary 4.1a assume distinct non-adjacent
terminals (`s ≠ t` and `¬ G.Adj s t`), on which `P` is automatically injective
(`Cslib.ForMathlib.Digraph.injective_of_internallyDisjoint_of_not_adj`). Here degenerate pairs
are also permitted: when `s = t` or `G.Adj s t`, no `s`–`t` vertex cut avoiding `s` and `t`
exists so the right-hand side holds vacuously, while the left-hand side holds for every `k` via
`k` repeated copies of `[s]` or `[s, t]`. -/
theorem exists_internallyDisjoint_iff_forall_isVertexCut [Finite V] (G : Digraph V) (s t : V)
    (k : ℕ) :
    (∃ P : Fin k → List V, (∀ i, G.IsDipath s t (P i)) ∧ Digraph.InternallyDisjoint s t P) ↔
      ∀ T : Finset V, G.IsVertexCut s t T → k ≤ T.card := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun ⟨_, hP, hdisj⟩ _ hT =>
      Digraph.card_le_card_of_internallyDisjoint_of_isVertexCut hP hdisj hT, fun h => ?_⟩
  by_cases hst : s = t
  · subst hst
    exact ⟨fun _ => [s], fun _ => ⟨List.nodup_singleton s, rfl, rfl, List.isChain_singleton s⟩,
      fun _ _ _ _ hv _ => Or.inl (List.mem_singleton.mp hv)⟩
  by_cases hadj : G.Adj s t
  · exact ⟨fun _ => [s, t], fun _ => ⟨by simp [hst], rfl, rfl, by simp [hadj]⟩,
      fun _ _ _ _ hv _ => by simpa using hv⟩
  obtain ⟨_, P, hP, hdisj, T, hT, hTm⟩ := exists_internallyDisjoint_eq_isVertexCut G hst hadj
  have hk := hTm ▸ h T hT
  exact ⟨fun i => P (Fin.castLE hk i), fun _ => hP _,
    fun _ _ hij => hdisj ((Fin.castLE_injective hk).ne hij)⟩

/-! ### Set-to-set `A`–`B` Menger (directed) -/

/-- Auxiliary supersource/supersink digraph on `Bool ⊕ V`: `inl true` reaches `inr a` (`a ∈ A`),
`inr b` reaches `inl false` (`b ∈ B`), and `inr u` reaches `inr v` along arcs of `G`. -/
private def extDigraph (G : Digraph V) (A B : Set V) : Digraph (Bool ⊕ V) where
  Adj x y := match x, y with
    | .inl true, .inr a => a ∈ A
    | .inr b, .inl false => b ∈ B
    | .inr u, .inr v => G.Adj u v
    | _, _ => False

private theorem unwrap_extDigraph_dipath {G : Digraph V} {A B : Set V} {p : List (Bool ⊕ V)}
    (hp : (extDigraph G A B).IsDipath (Sum.inl true) (Sum.inl false) p) :
    ∃ Q : List V, p = Sum.inl true :: (Q.map Sum.inr ++ [Sum.inl false]) ∧
      ∃ a ∈ A, ∃ b ∈ B, G.IsDipath a b Q := by
  obtain ⟨hnd, hhead, hlast, hchain⟩ := hp
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨hnd_t, hnd_r⟩ := List.nodup_cons.mp hnd
  obtain ⟨mid, rfl⟩ := List.getLast?_eq_some_iff.mp
    (show r.getLast? = some (Sum.inl false) by cases r <;> simp_all)
  have hmid : ∃ Q : List V, mid = Q.map Sum.inr := by
    have hnot : ∀ z ∈ mid, z ≠ Sum.inl true ∧ z ≠ Sum.inl false := fun z hz =>
      ⟨fun h => hnd_t (h ▸ List.mem_append_left _ hz),
        fun h => (List.nodup_append.mp hnd_r).2.2 _ hz _ List.mem_cons_self h⟩
    clear hnd hhead hlast hchain hnd_t hnd_r
    induction mid with
    | nil => exact ⟨[], rfl⟩
    | cons z zs ih => match z with
      | .inl false => exact absurd rfl (hnot _ List.mem_cons_self).2
      | .inl true => exact absurd rfl (hnot _ List.mem_cons_self).1
      | .inr v =>
        let ⟨Q, hQ⟩ := ih fun w hw => hnot w (List.mem_cons_of_mem _ hw)
        exact ⟨v :: Q, hQ ▸ rfl⟩
  obtain ⟨Q, rfl⟩ := hmid
  rw [List.isChain_cons, List.isChain_append, List.isChain_map] at hchain
  obtain ⟨hfirst, hQchain, -, hlast_adj⟩ := hchain
  rcases Q with _ | ⟨a, qs⟩
  · exact absurd (hfirst _ rfl) (by simp [extDigraph])
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil a qs))
  exact ⟨a :: qs, rfl, a, by simpa [extDigraph] using hfirst _ rfl, b,
    by
      simpa [extDigraph] using hlast_adj (Sum.inr b)
        (show ((a :: qs).map Sum.inr).getLast? = some (Sum.inr b) by
          simp only [List.getLast?_map, hb, Option.map_some]) _ rfl,
    List.Nodup.of_map Sum.inr (List.nodup_append.mp hnd_r).1, rfl, hb, hQchain⟩

/-- **Menger's theorem, directed `A`–`B` vertex-disjoint form, with a matching separator**
([Menger1927]; [Schrijver2017], §4.1, Theorem 4.1): in a finite digraph, for any vertex sets
`A, B : Set V`, there exist `m` pairwise vertex-disjoint simple directed `A`–`B` paths and an
`A`–`B` separator `Y : Finset V` of size `m`. -/
theorem exists_vertexDisjoint_eq_isSeparator [Finite V] (G : Digraph V) (A B : Set V) :
    ∃ (m : ℕ) (P : Fin m → List V),
      (∀ i, ∃ a ∈ A, ∃ b ∈ B, G.IsDipath a b (P i)) ∧
      Pairwise (fun i j => (P i).Disjoint (P j)) ∧
      ∃ Y : Finset V, G.IsSeparator A B ↑Y ∧ Y.card = m := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨m, P₀, hP₀, hdisj₀, T, hTcut, hTm⟩ := exists_internallyDisjoint_eq_isVertexCut
    (extDigraph G A B) (by simp : (Sum.inl true : Bool ⊕ V) ≠ Sum.inl false) (by simp [extDigraph])
  choose Q hQeq a ha b hb hQ using fun i => unwrap_extDigraph_dipath (hP₀ i)
  let Y : Finset V := Finset.univ.filter fun v => (Sum.inr v : Bool ⊕ V) ∈ T
  have hYcard : Y.card = m := by
    have hmap : Y.map ⟨Sum.inr, Sum.inr_injective⟩ = T := by
      ext (⟨_ | _⟩ | v) <;> simp [Y, hTcut.1, hTcut.2.1]
    rw [← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hmap, hTm]
  refine ⟨m, Q, fun i => ⟨a i, ha i, b i, hb i, hQ i⟩,
    fun i j hij v hvi hvj => by
      rcases hdisj₀ hij (Sum.inr v) (by simp [hQeq i, hvi]) (by simp [hQeq j, hvj]) with h | h <;>
        simp at h,
    Y, fun u hu v hv p ⟨hpnd, hps, hpt, hpchain⟩ => ?_, hYcard⟩
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hps
  let p' : List (Bool ⊕ V) := Sum.inl true :: ((u :: xs).map Sum.inr ++ [Sum.inl false])
  obtain ⟨z, hz, hzT⟩ := hTcut.2.2 p'
    ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr
        ⟨hpnd.map Sum.inr_injective, List.nodup_singleton _, by simp⟩⟩,
      rfl, by simp [p', List.getLast?_cons], by
        rw [List.isChain_cons, List.isChain_append, List.isChain_map, List.getLast?_map, hpt]
        exact ⟨by simp [extDigraph, hu], hpchain, List.isChain_singleton _,
          by simp [extDigraph, hv]⟩⟩
  simp only [p', List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | ⟨w, hwp, rfl⟩ | rfl
  · exact absurd hzT hTcut.1
  · exact ⟨w, List.mem_cons.mpr hwp, by simpa [Y] using hzT⟩
  · exact absurd hzT hTcut.2.1

/-- **Menger's theorem, directed `A`–`B` vertex-disjoint form** ([Menger1927]; [Schrijver2017],
§4.1, Theorem 4.1): in a finite digraph, there are `k` pairwise vertex-disjoint directed `A`–`B`
paths iff every `A`–`B` separator has at least `k` vertices. -/
theorem exists_vertexDisjoint_iff_forall_isSeparator [Finite V] (G : Digraph V)
    (A B : Set V) (k : ℕ) :
    (∃ P : Fin k → List V,
      (∀ i, ∃ a ∈ A, ∃ b ∈ B, G.IsDipath a b (P i)) ∧
      Pairwise fun i j => (P i).Disjoint (P j)) ↔
      ∀ Y : Finset V, G.IsSeparator A B ↑Y → k ≤ Y.card :=
  ⟨fun ⟨_, hP, hdisj⟩ _ hY => Digraph.card_le_card_of_disjoint_of_isSeparator hP hdisj hY, fun h =>
    let ⟨_, P, hP, hdisj, Y, hY, hYm⟩ := exists_vertexDisjoint_eq_isSeparator G A B
    let hk := hYm ▸ h Y hY
    ⟨fun i => P (Fin.castLE hk i), fun _ => hP _,
      fun _ _ hij => hdisj ((Fin.castLE_injective hk).ne hij)⟩⟩

end Directed

/-! ### Undirected Menger, set-to-set and global `k`-connectivity -/

section Undirected

open SimpleGraph

variable {V : Type*}

/-- The symmetric digraph of a simple graph: each edge becomes two opposite arcs. -/
private def toDigraph (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

private theorem isDipath_support {G : SimpleGraph V} {u v : V} {w : G.Walk u v}
    (hw : w.IsPath) : (toDigraph G).IsDipath u v w.support :=
  ⟨hw.support_nodup, by simp [List.head?_eq_some_head (Walk.support_ne_nil w)],
    by simp [List.getLast?_eq_some_getLast (Walk.support_ne_nil w)], w.isChain_adj_support⟩

private theorem exists_walk_of_isDipath {G : SimpleGraph V} {u v : V} {p : List V}
    (hp : (toDigraph G).IsDipath u v p) : ∃ w : G.Walk u v, w.IsPath ∧ w.support = p := by
  obtain ⟨hnd, hu, hv, hchain⟩ := hp
  have hchain' : p.IsChain G.Adj := hchain
  have hne : p ≠ [] := fun h => by simp [h] at hu
  exact ⟨(Walk.ofSupport p hne hchain').copy
      (Option.some.inj (by rwa [← List.head?_eq_some_head hne]))
      (Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])),
    (Walk.isPath_copy ..).mpr (Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd)),
    by rw [Walk.support_copy, Walk.support_ofSupport]⟩

/-- **Menger's theorem, undirected edge form, with a matching cut** ([Menger1927];
[Diestel2025], Corollary 3.3.5 (ii)): for distinct `u`, `v` there are `m` pairwise edge-disjoint
`u`–`v` paths and a set of `m` edges whose deletion disconnects `u` from `v`. -/
theorem exists_edgeDisjoint_eq_not_reachable [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    ∃ (m : ℕ) (W : Fin m → G.Walk u v), (∀ i, (W i).IsPath) ∧
      (Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges) ∧
      ∃ C : Finset (Sym2 V), C.card = m ∧ ¬ (G.deleteEdges ↑C).Reachable u v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hu, hv, P, hP, hdisj, hanti⟩ := exists_unit_flowPaths (toDigraph G) huv
  choose W hW hWs using fun i => exists_walk_of_isDipath (hP i)
  have hedges : ∀ {x y : V} (w : G.Walk x y),
      w.edges = (w.support.zip w.support.tail).map fun e => s(e.1, e.2) := fun w => by
    induction w with
    | nil => simp
    | cons _ p ih => cases p <;> simp [Walk.edges_cons, Walk.support_cons, *]
  have hWdisj : Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges := fun i j hij e hei hej =>
    let ⟨a, ha, h1⟩ := List.mem_map.mp (hWs i ▸ hedges (W i) ▸ hei)
    let ⟨b, hb, h2⟩ := List.mem_map.mp (hWs j ▸ hedges (W j) ▸ hej)
    (Sym2.eq_iff.mp (h2.trans h1.symm)).elim
      (fun ⟨ha1, ha2⟩ => hdisj hij a ha (Prod.ext ha1 ha2 ▸ hb))
      fun ⟨ha1, ha2⟩ => hanti i j a.1 a.2 ha ((Prod.ext ha1 ha2 : b = (a.2, a.1)) ▸ hb)
  let C : Finset (Sym2 V) := ((toDigraph G).outArcs S).image fun e => s(e.1, e.2)
  have hCreach : ¬ (G.deleteEdges ↑C).Reachable u v :=
    not_reachable_deleteEdges_of_forall_adj (S := ↑S) hu hv fun x hx y hxy hy =>
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Digraph.mem_outArcs.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  exact ⟨_, W, hW, hWdisj, C, le_antisymm Finset.card_image_le (by
    simpa [Set.encard_coe_eq_coe_finsetCard] using
      le_encard_of_edgeDisjoint_of_not_reachable W hWdisj hCreach), hCreach⟩

/-- **Undirected edge-disjoint reachability characterization**: in a finite simple graph `G`,
`u` and `v` are `k`-edge-reachable (`G.IsEdgeReachable k u v`) if and only if there exists a
`Fin k`-indexed family of pairwise edge-disjoint `u`–`v` paths.

For context, [Menger1927] and [Diestel2025], Corollary 3.3.5 (ii) assume distinct terminals
(`u ≠ v`), on which the path family is automatically injective
(`SimpleGraph.injective_of_edgeDisjoint`). Here `u = v` is also permitted, where both sides hold
for every `k` via `k` repeated copies of the trivial walk `Walk.nil`. -/
theorem isEdgeReachable_iff_exists_edgeDisjoint [Finite V] (G : SimpleGraph V) (u v : V)
    (k : ℕ) :
    G.IsEdgeReachable k u v ↔ ∃ W : Fin k → G.Walk u v, (∀ i, (W i).IsPath) ∧
      Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges :=
  ⟨fun h => (by
    by_cases huv : u = v
    · subst huv
      exact ⟨fun _ => Walk.nil, fun _ => Walk.IsPath.nil, fun _ _ _ _ he => by simp at he⟩
    · obtain ⟨_, W, hW, hdisj, C, hCm, hC⟩ := exists_edgeDisjoint_eq_not_reachable G huv
      have hk := not_lt.mp fun hlt =>
        hC (h (by rw [Set.encard_coe_eq_coe_finsetCard, hCm]; exact_mod_cast hlt))
      exact ⟨fun i => W (Fin.castLE hk i), fun _ => hW _,
        fun _ _ hij => hdisj ((Fin.castLE_injective hk).ne hij)⟩),
   fun ⟨W, _, hdisj⟩ _ hs => by_contra fun hreach =>
    absurd hs (not_lt.mpr (le_encard_of_edgeDisjoint_of_not_reachable W hdisj hreach))⟩

private theorem isVertexSeparator_iff_isVertexCut {G : SimpleGraph V} {u v : V} {T : Finset V} :
    G.IsVertexSeparator u v T ↔ (toDigraph G).IsVertexCut u v T :=
  ⟨fun ⟨hu, hv, h⟩ => ⟨hu, hv, fun _ hp =>
      let ⟨w, hw, hws⟩ := exists_walk_of_isDipath hp; hws ▸ h w hw⟩,
   fun ⟨hu, hv, h⟩ => ⟨hu, hv, fun _ hw => h _ (isDipath_support hw)⟩⟩

/-- **Menger's theorem, undirected vertex form, with a matching separator** ([Menger1927];
[Diestel2025], Corollary 3.3.5 (i)): for distinct, non-adjacent `u`, `v` there are `m` pairwise
internally disjoint `u`–`v` paths and a `u`–`v` separator with `m` vertices. -/
theorem exists_internallyDisjoint_eq_isVertexSeparator [Finite V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    ∃ (m : ℕ) (W : Fin m → G.Walk u v), (∀ i, (W i).IsPath) ∧
      SimpleGraph.InternallyDisjoint W ∧
      ∃ T : Finset V, G.IsVertexSeparator u v T ∧ T.card = m := by
  obtain ⟨m, P, hP, hdisj, T, hT, hTm⟩ :=
    exists_internallyDisjoint_eq_isVertexCut (toDigraph G) huv hadj
  choose W hW hWs using fun i => exists_walk_of_isDipath (hP i)
  exact ⟨m, W, hW, fun i j hij x hxi hxj => hdisj hij x (hWs i ▸ hxi) (hWs j ▸ hxj), T,
    isVertexSeparator_iff_isVertexCut.mpr hT, hTm⟩

/-- **Undirected internally vertex-disjoint separator characterization**: in a finite simple
graph `G`, there exists a `Fin k`-indexed family of `u`–`v` paths satisfying
`SimpleGraph.InternallyDisjoint` if and only if every `u`–`v` vertex separator avoiding `u` and
`v` has at least `k` vertices.

For context, [Menger1927] and [Diestel2025], Corollary 3.3.5 (i) assume distinct non-adjacent
terminals (`u ≠ v` and `¬ G.Adj u v`), on which `W` is automatically injective
(`SimpleGraph.injective_of_internallyDisjoint_of_not_adj`). Here degenerate pairs are also
permitted: when `u = v` or `G.Adj u v`, no `u`–`v` separator avoiding `u` and `v` exists so the
right-hand side holds vacuously, while the left-hand side holds for every `k` via `k` repeated
copies of `Walk.nil` or the single-edge walk `[u, v]`. -/
theorem exists_internallyDisjoint_iff_forall_isVertexSeparator [Finite V] (G : SimpleGraph V)
    (u v : V) (k : ℕ) :
    (∃ W : Fin k → G.Walk u v, (∀ i, (W i).IsPath) ∧ SimpleGraph.InternallyDisjoint W) ↔
      ∀ T : Finset V, G.IsVertexSeparator u v T → k ≤ T.card :=
  ⟨fun ⟨_, _, hdisj⟩ _ hT => card_le_card_of_internallyDisjoint_of_isVertexSeparator hdisj hT,
   fun h => by
    obtain ⟨P, hP, hdisj⟩ := (exists_internallyDisjoint_iff_forall_isVertexCut _ u v k).mpr
      fun T hT => h T (isVertexSeparator_iff_isVertexCut.mpr hT)
    choose W hW hWs using fun i => exists_walk_of_isDipath (hP i)
    exact ⟨W, hW, fun i j hij x hxi hxj => hdisj hij x (hWs i ▸ hxi) (hWs j ▸ hxj)⟩⟩

/-! ### Undirected `A`–`B` Menger -/

private theorem isSeparator_simpleGraph_iff_toDigraph {G : SimpleGraph V} {A B Y : Set V} :
    IsSeparator G A B Y ↔ (toDigraph G).IsSeparator A B Y :=
  SimpleGraph.isSeparator_iff_forall_isPath.trans
    ⟨fun h _ ha _ hb _ hp => let ⟨w, hw, hws⟩ := exists_walk_of_isDipath hp; hws ▸ h ha hb w hw,
     fun h _ ha _ hb w hw => h ha hb w.support (isDipath_support hw)⟩

/-- **Menger's theorem, undirected `A`–`B` set form, with a matching separator** ([Menger1927];
[Diestel2025], Theorem 3.3.1): in a finite simple graph, for any `A, B : Set V`, there exist `m`
pairwise vertex-disjoint `A`–`B` paths and an `A`–`B` separator `Y : Finset V` of size `m`.

An `A`–`B` path here starts in `A`, ends in `B` and may pass through further vertices of `A` or
`B` (the endpoint convention of [Schrijver2017], Section 4.1), whereas [Diestel2025], Section 1.3,
lets `A`–`B` paths meet `A` and `B` only at their ends. Single-vertex paths at vertices of `A ∩ B`
are allowed, so every separator meets `A ∩ B`, but such vertices need not appear as single-vertex
paths in the family. -/
theorem exists_disjoint_walk_eq_isSeparator [Finite V] (G : SimpleGraph V) (A B : Set V) :
    ∃ (m : ℕ) (a b : Fin m → V) (W : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (W i).IsPath) ∧
      (Pairwise fun i j => (W i).support.Disjoint (W j).support) ∧
      ∃ Y : Finset V, IsSeparator G A B ↑Y ∧ Y.card = m := by
  obtain ⟨m, P, hP, hdisj, Y, hY, hYm⟩ :=
    exists_vertexDisjoint_eq_isSeparator (toDigraph G) A B
  choose a ha b hb hPi using hP
  choose W hW hWs using fun i => exists_walk_of_isDipath (hPi i)
  exact ⟨m, a, b, W, ha, hb, hW, fun i j hij x hxi hxj =>
    hdisj hij (hWs i ▸ hxi) (hWs j ▸ hxj), Y, isSeparator_simpleGraph_iff_toDigraph.mpr hY, hYm⟩

/-- **Menger's theorem, undirected `A`–`B` set form** ([Menger1927]; [Diestel2025],
Theorem 3.3.1): in a finite simple graph, there exist `k` pairwise vertex-disjoint `A`–`B` paths
if and only if every `A`–`B` separator has at least `k` vertices. The paths follow the endpoint
convention of `exists_disjoint_walk_eq_isSeparator`, not Diestel's: they may pass through further
vertices of `A` or `B`. -/
theorem exists_disjoint_walk_iff_forall_isSeparator [Finite V] (G : SimpleGraph V)
    (A B : Set V) (k : ℕ) :
    (∃ (a b : Fin k → V) (W : ∀ i, G.Walk (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (W i).IsPath) ∧
        Pairwise fun i j => (W i).support.Disjoint (W j).support) ↔
      ∀ Y : Finset V, IsSeparator G A B ↑Y → k ≤ Y.card :=
  ⟨fun ⟨_, _, W, ha, hb, _, hdisj⟩ _ hY =>
      card_le_card_of_disjoint_of_isSeparator ha hb W hdisj hY,
   fun h =>
    let ⟨_, a, b, W, ha, hb, hW, hdisj, Y, hY, hYm⟩ := exists_disjoint_walk_eq_isSeparator G A B
    let hk := hYm ▸ h Y hY
    ⟨fun i => a (Fin.castLE hk i), fun i => b (Fin.castLE hk i), fun i => W (Fin.castLE hk i),
      fun _ => ha _, fun _ => hb _, fun _ => hW _,
      fun _ _ hij => hdisj ((Fin.castLE_injective hk).ne hij)⟩⟩

/-! ### Global `k`-connectivity Menger -/

/-- After deleting a finite set `Z` from a `(k + Z.card)`-vertex-connected graph,
any two surviving sets of at least `k` vertices are joined by `k` vertex-disjoint
paths in the induced graph. The endpoint convention is that of
`exists_disjoint_walk_iff_forall_isSeparator`. -/
theorem exists_disjoint_walk_induce_compl_of_isVertexConnected [Finite V]
    {G : SimpleGraph V} {k : ℕ} {Z : Finset V} (hG : IsVertexConnected G (k + Z.card))
    (A B : Finset ((↑Z : Set V)ᶜ : Set V)) (hA : k ≤ A.card) (hB : k ≤ B.card) :
    ∃ (a b : Fin k → ((↑Z : Set V)ᶜ : Set V))
      (W : ∀ i, (G.induce (↑Z : Set V)ᶜ).Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (W i).IsPath) ∧
        Pairwise fun i j => (W i).support.Disjoint (W j).support := by
  classical
  refine (exists_disjoint_walk_iff_forall_isSeparator (G.induce (↑Z : Set V)ᶜ) ↑A ↑B k).mpr
    fun Y hY => by_contra fun hcard => ?_
  have hcard : Y.card < k := not_le.mp hcard
  obtain ⟨a, haA, haY⟩ := Finset.not_subset.mp
    fun hsub => (not_le_of_gt hcard) (hA.trans (Finset.card_le_card hsub))
  obtain ⟨b, hbB, hbY⟩ := Finset.not_subset.mp
    fun hsub => (not_le_of_gt hcard) (hB.trans (Finset.card_le_card hsub))
  let deleted : Set V := ↑Z ∪ Subtype.val '' (↑Y : Set ((↑Z : Set V)ᶜ : Set V))
  have hdeleted : deleted.encard < (↑(k + Z.card) : ℕ∞) :=
    (Set.encard_union_le _ _).trans_lt <| by
      rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
        Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (show Z.card + Y.card < k + Z.card by omega)
  have survives {u : ((↑Z : Set V)ᶜ : Set V)} (hu : u ∉ Y) : u.val ∈ deletedᶜ :=
    fun h => h.elim u.property fun ⟨_, hw, heq⟩ => hu (Subtype.ext heq ▸ hw)
  exact (isVertexSeparator_iff_not_reachable_induce.mp <|
    isVertexSeparator_iff_forall_walk.mpr ⟨haY, hbY, hY.exists_mem_support haA hbB⟩).2.2
    (((hG.2 deleted hdeleted).preconnected ⟨a.val, survives haY⟩ ⟨b.val, survives hbY⟩).map
      ({ toFun := fun u => ⟨⟨u.val, fun h => u.property (Or.inl h)⟩,
           fun h => u.property (Or.inr ⟨_, h, rfl⟩)⟩
         map_rel' := fun h => h } : G.induce deletedᶜ →g (G.induce (↑Z : Set V)ᶜ).induce (↑Y)ᶜ))

/-- After deleting `Z` from a `(2 + Z.card)`-vertex-connected graph, two distinct surviving
starts can be joined to two distinct surviving finishes by vertex-disjoint paths. The two
paths determine which start is paired with which finish. -/
theorem exists_two_disjoint_walk_induce_compl_of_isVertexConnected [Finite V]
    {G : SimpleGraph V} {Z : Finset V} (hG : IsVertexConnected G (2 + Z.card))
    {a b c d : ((↑Z : Set V)ᶜ : Set V)} (hab : a ≠ b) (hcd : c ≠ d) :
    let H := G.induce (↑Z : Set V)ᶜ
    ∃ c' d', (c' = c ∧ d' = d ∨ c' = d ∧ d' = c) ∧
      ∃ (p : H.Walk a c') (q : H.Walk b d'), p.IsPath ∧ q.IsPath ∧
        p.support.Disjoint q.support := by
  classical
  let H := G.induce (↑Z : Set V)ᶜ
  obtain ⟨s, t, W, hs, ht, hpath, hdisj⟩ :=
    exists_disjoint_walk_induce_compl_of_isVertexConnected hG {a, b} {c, d}
      (by simp [hab]) (by simp [hcd])
  have ordered {i j : Fin 2} (hne : i ≠ j) (hi : s i = a) (hj : s j = b) :
      ∃ c' d', (c' = c ∧ d' = d ∨ c' = d ∧ d' = c) ∧
        ∃ (p : H.Walk a c') (q : H.Walk b d'), p.IsPath ∧ q.IsPath ∧
          p.support.Disjoint q.support :=
    have hfin {k : Fin 2} : t k = c ∨ t k = d := by simpa using ht k
    have hne_t : t i ≠ t j := fun he =>
      hdisj hne (W i).end_mem_support (he.symm ▸ (W j).end_mem_support)
    ⟨t i, t j, hfin.elim (fun hc => .inl ⟨hc, hfin.resolve_left fun he => hne_t (hc.trans he.symm)⟩)
        fun hd => .inr ⟨hd, hfin.resolve_right fun he => hne_t (hd.trans he.symm)⟩,
      (W i).copy hi rfl, (W j).copy hj rfl, by simpa using hpath i, by simpa using hpath j,
      by simpa using hdisj hne⟩
  have hst0 : s 0 = a ∨ s 0 = b := by simpa using hs 0
  have hst1 : s 1 = a ∨ s 1 = b := by simpa using hs 1
  have hne_s : s 0 ≠ s 1 := fun he =>
    hdisj (by decide : (0 : Fin 2) ≠ 1) (W 0).start_mem_support (he.symm ▸ (W 1).start_mem_support)
  exact hst0.elim
    (fun h0 => ordered (by decide : (0 : Fin 2) ≠ 1) h0
      (hst1.resolve_left fun h1 => hne_s (h0.trans h1.symm)))
    fun h0 => ordered (by decide : (1 : Fin 2) ≠ 0)
      (hst1.resolve_right fun h1 => hne_s (h0.trans h1.symm)) h0

/-- **Menger's theorem, global edge-connectivity form** ([Diestel2025], Theorem 3.3.6 (ii)): a
finite simple graph is `k`-edge-connected iff every pair of vertices is joined by `k` pairwise
edge-disjoint paths.

`k`-edge-connectivity is Mathlib's `SimpleGraph.IsEdgeConnected`, which extends the convention of
[Diestel2025], Section 1.4: Diestel requires more than one vertex, whereas `IsEdgeConnected k`
holds for every `k` on empty and one-vertex types. Pairs `u = v` are included, and are joined by
`k` copies of the trivial walk. -/
theorem isEdgeConnected_iff_forall_exists_edgeDisjoint [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsEdgeConnected k ↔
      ∀ u v : V, ∃ W : Fin k → G.Walk u v, (∀ i, (W i).IsPath) ∧
        Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges := by
  simp only [IsEdgeConnected, isEdgeReachable_iff_exists_edgeDisjoint]

/-- **Menger's theorem, global edge-connectivity form on distinct vertices**: a finite simple
graph is `k`-edge-connected iff every pair of distinct vertices is joined by `k` distinct
pairwise edge-disjoint paths. -/
theorem isEdgeConnected_iff_forall_ne_exists_injective_edgeDisjoint [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    G.IsEdgeConnected k ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ W : Fin k → G.Walk u v,
        Function.Injective W ∧ (∀ i, (W i).IsPath) ∧
        Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges :=
  ⟨fun h u v huv =>
      let ⟨W, hW, hdisj⟩ := (isEdgeReachable_iff_exists_edgeDisjoint G u v k).mp (h u v)
      ⟨W, injective_of_edgeDisjoint huv hdisj, hW, hdisj⟩,
   fun h => isEdgeConnected_of_forall_exists_edgeDisjoint fun _ _ huv =>
      let ⟨W, _, _, hdisj⟩ := h huv
      ⟨W, hdisj⟩⟩

/-- Helper for Diestel's edge-deletion argument in Theorem 3.3.6 (i): if `w ∉ T ∪ {a, b}` is not
reachable from `a` in `(G.deleteEdges {s(a, b)}) - T`, then `insert b T` separates `a` from `w` in
`G`. -/
private theorem isVertexSeparator_insert_of_not_reachable [DecidableEq V] {G : SimpleGraph V}
    {a b w : V} {T : Finset V} (hab : a ≠ b) (hbw : b ≠ w) (haT : a ∉ T) (hwT : w ∉ T)
    (hnr : ¬ ((G.deleteEdges {s(a, b)}).induce (T : Set V)ᶜ).Reachable ⟨a, haT⟩ ⟨w, hwT⟩) :
    G.IsVertexSeparator a w (insert b T) :=
  isVertexSeparator_iff_not_reachable_induce.mpr
    ⟨by simp [hab, haT], by simp [hbw.symm, hwT], fun ⟨p⟩ => hnr
      (let q : G.Walk a w := p.map (Embedding.induce (↑(insert b T) : Set V)ᶜ).toHom
      ⟨(q.toDeleteEdge s(a, b) fun he =>
          p.mem_of_mem_support_map_induce (Walk.snd_mem_support_of_mem_edges q he)
            (Finset.mem_insert_self b T)).induce
        (T : Set V)ᶜ fun _ hx h =>
          p.mem_of_mem_support_map_induce (by simpa using hx) (Finset.mem_insert_of_mem h)⟩)⟩

/-- **Menger's theorem, global vertex-connectivity form** ([Menger1927]; [Diestel2025],
Theorem 3.3.6 (i)): a finite simple graph is `k`-vertex-connected iff `|V| > k` and every pair of
distinct vertices is joined by `k` distinct pairwise internally disjoint paths. (The injectivity
condition prevents repeating the single-edge path `[u, v]` when `u` and `v` are adjacent.) -/
theorem isVertexConnected_iff_forall_exists_injective_internallyDisjoint [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    IsVertexConnected G k ↔
      (k : ℕ∞) < ENat.card V ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∃ W : Fin k → G.Walk u v,
          Function.Injective W ∧ (∀ i, (W i).IsPath) ∧ SimpleGraph.InternallyDisjoint W := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun hconn => ⟨hconn.card_gt, fun u v huv => ?_⟩, fun ⟨hcard, hpaths⟩ =>
    isVertexConnected_of_forall_exists_internallyDisjoint hcard fun _ _ huv =>
      let ⟨W, _, hW, hdisj⟩ := hpaths huv
      ⟨W, hW, hdisj⟩⟩
  rcases k with _ | _ | k'
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · obtain ⟨w, hw⟩ := ((hconn.connected le_rfl).preconnected u v).exists_isPath
    exact ⟨fun _ => w, fun _ _ _ => Fin.ext (by omega), fun _ => hw,
      fun _ _ hij => absurd (Fin.ext (by omega)) hij⟩
  · by_cases hadj : G.Adj u v
    · let G₀ := G.deleteEdges {s(u, v)}
      have hadj₀ : ¬ G₀.Adj u v := by simp [G₀]
      have hsep₀ : ∀ T : Finset V, G₀.IsVertexSeparator u v T → k' + 1 ≤ T.card := fun T hT =>
        by_contra fun hTlt => by
          have : k' + 2 < Fintype.card V := by
            have := hconn.card_gt
            rw [ENat.card_eq_coe_fintype_card] at this
            exact_mod_cast this
          have := (Finset.card_insert_le u (insert v T)).trans
            (Nat.add_le_add_right (Finset.card_insert_le v T) 1)
          obtain ⟨w, -, hwins⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := insert u (insert v T)) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
          obtain ⟨hwu, hwv, hwT⟩ : w ≠ u ∧ w ≠ v ∧ w ∉ T := by simpa using hwins
          obtain ⟨huT, hvT, huvnr⟩ := isVertexSeparator_iff_not_reachable_induce.mp hT
          have step {a b : V} (haT : a ∉ T) (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
              (hnr : ¬ ((G.deleteEdges {s(a, b)}).induce (T : Set V)ᶜ).Reachable
                ⟨a, haT⟩ ⟨w, hwT⟩) : False := by
            have := (isVertexConnected_iff_forall_isVertexSeparator.mp hconn).2 haw (insert b T)
              (isVertexSeparator_insert_of_not_reachable hab hbw haT hwT hnr)
            have := Finset.card_insert_le b T
            omega
          by_cases hru : (G₀.induce (T : Set V)ᶜ).Reachable ⟨u, huT⟩ ⟨w, hwT⟩
          · exact step hvT huv.symm hwv.symm hwu.symm
              (by simpa [G₀, Sym2.eq_swap] using fun hrv => huvnr (hru.trans hrv.symm))
          · exact step huT huv hwu.symm hwv.symm hru
      obtain ⟨W₀, hW₀, hdisj₀⟩ :=
        (exists_internallyDisjoint_iff_forall_isVertexSeparator G₀ u v (k' + 1)).mpr hsep₀
      have hinj₀ := injective_of_internallyDisjoint_of_not_adj huv hadj₀ hW₀ hdisj₀
      let W : Fin (k' + 2) → G.Walk u v :=
        Fin.lastCases hadj.toWalk fun j => (W₀ j).mapLe (G.deleteEdges_le _)
      have hlen (j) (h : hadj.toWalk = (W₀ j).mapLe (G.deleteEdges_le _)) : False :=
        hadj₀ (Walk.adj_of_length_eq_one (by simpa using (congrArg Walk.length h).symm))
      refine ⟨W, fun i j hij => ?_, fun i => ?_, fun i j hij x hxi hxj => ?_⟩
      · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp only [W, Fin.lastCases_last, Fin.lastCases_castSucc] at hij ⊢
        exacts [(hlen _ hij).elim, (hlen _ hij.symm).elim, congrArg _ (hinj₀
          (Walk.map_injective_of_injective (f := Hom.ofLE (G.deleteEdges_le _))
            Function.injective_id u v hij))]
      · induction i using Fin.lastCases <;>
          simp only [W, Fin.lastCases_last, Fin.lastCases_castSucc]
        exacts [hadj.isPath_toWalk, (hW₀ _).mapLe _]
      · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp only [W, Fin.lastCases_last, Fin.lastCases_castSucc,
            Walk.support_mapLe_eq_support] at hxi hxj
        exacts [absurd rfl hij, by simpa using hxi, by simpa using hxj,
          hdisj₀ (fun h => hij (congrArg _ h)) x hxi hxj]
    · obtain ⟨W, hW, hdisj⟩ := (exists_internallyDisjoint_iff_forall_isVertexSeparator G u v _).mpr
        ((isVertexConnected_iff_forall_isVertexSeparator.mp hconn).2 huv)
      exact ⟨W, injective_of_internallyDisjoint_of_not_adj huv hadj hW hdisj, hW, hdisj⟩

/-- **Menger's theorem, global vertex-connectivity form for nontrivial graphs**: on a finite
vertex type with at least two vertices, `G` is `k`-vertex-connected iff every pair of distinct
vertices is joined by `k` distinct pairwise internally disjoint paths. -/
theorem isVertexConnected_iff_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (k : ℕ) :
    IsVertexConnected G k ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ W : Fin k → G.Walk u v,
        Function.Injective W ∧ (∀ i, (W i).IsPath) ∧ SimpleGraph.InternallyDisjoint W := by
  refine ⟨fun h => (isVertexConnected_iff_forall_exists_injective_internallyDisjoint G k).mp h |>.2,
    fun h => isVertexConnected_of_nontrivial_of_forall_exists_injective_internallyDisjoint h⟩

/-- **Menger's theorem, global vertex-connectivity form with `Finset` path families**: a finite
simple graph is `k`-vertex-connected iff `|V| > k` and every pair of distinct vertices has a
`k`-element `Finset` of pairwise internally disjoint paths. -/
theorem isVertexConnected_iff_forall_exists_finset [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsVertexConnected G k ↔
      (k : ℕ∞) < ENat.card V ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∃ P : Finset (G.Walk u v), P.card = k ∧
          (∀ w ∈ P, w.IsPath) ∧ (P : Set (G.Walk u v)).Pairwise
            (fun w₁ w₂ => ∀ x ∈ w₁.support, x ∈ w₂.support → x = u ∨ x = v) := by
  rw [isVertexConnected_iff_forall_exists_injective_internallyDisjoint]
  simp only [exists_injective_internallyDisjoint_iff_exists_finset]

/-- Every finite `k`-vertex-connected simple graph is `k`-edge-connected (`κ(G) ≤ λ(G)`,
[Diestel2025], Proposition 1.4.2). -/
theorem isEdgeConnected_of_isVertexConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsVertexConnected G k) : G.IsEdgeConnected k :=
  (isEdgeConnected_iff_forall_ne_exists_injective_edgeDisjoint G k).mpr fun _ _ huv =>
    let ⟨W, hinj, hW, hdisj⟩ :=
      ((isVertexConnected_iff_forall_exists_injective_internallyDisjoint G k).mp h).2 huv
    ⟨W, hinj, hW, edgeDisjoint_of_injective_internallyDisjoint hinj hW hdisj⟩

end Undirected

end Cslib.Algorithms.Lean.MaxFlow
