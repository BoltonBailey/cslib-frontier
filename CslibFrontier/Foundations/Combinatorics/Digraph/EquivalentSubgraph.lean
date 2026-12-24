/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Subgraphs with the same reachability

Some of the arcs of a directed graph can be enough for the same vertices to be reached from each
other. Graphs are given by their arc relation.

## Main definitions

* `Cslib.ForMathlib.Digraph.IsEquivalentSubgraph`: some of the arcs, with the same reachability.

## Main results

* `Cslib.ForMathlib.Digraph.exists_isEquivalentSubgraph_of_cycle`: a cycle through all vertices is
  enough.
* `Cslib.ForMathlib.Digraph.exists_cycle_of_ncard_le`: conversely, if there are at least two
  vertices, and all reach each other by at most as many arcs as there are vertices, then the arcs
  form such a cycle.

## References

* [S. Khuller, B. Raghavachari and N. Young, *Approximating the Minimum Equivalent
  Digraph*][KhullerRaghavachariYoung1995] (background)
-/

public section

namespace Cslib.ForMathlib.Digraph

open Relation

variable {V : Type*}

/-- `B` consists of some of the arcs of `A`, and the same vertices can be reached from each
other. -/
structure IsEquivalentSubgraph (B A : V → V → Prop) : Prop where
  /-- Arcs are not added. -/
  le : ∀ u v, B u v → A u v
  /-- The reachability is the same. -/
  reflTransGen_iff : ∀ u v, ReflTransGen B u v ↔ ReflTransGen A u v

/-- A cycle through all vertices has the same reachability as any graph with its arcs. -/
theorem exists_isEquivalentSubgraph_of_cycle {A : V → V → Prop} {z : V} {l : List V}
    (hl : ∀ v, v ∈ z :: l) (hA : (z :: l ++ [z]).IsChain A) :
    ∃ B, IsEquivalentSubgraph B A ∧ {e : V × V | B e.1 e.2}.ncard ≤ l.length + 1 := by
  classical
  let B : V → V → Prop := fun u v => (u, v) ∈ (z :: l ++ [z]).consecutivePairs
  have hBA : ∀ u v, B u v → A u v := fun u v h =>
    List.isChain_iff_forall_mem_consecutivePairs.mp hA (u, v) h
  have hc : (z :: l ++ [z]).Pairwise (ReflTransGen B) :=
    ((List.isChain_iff_forall_mem_consecutivePairs (r := B)).mpr fun _ h => h).imp
      (fun _ _ => .single) |>.pairwise
  have hz : ∀ v, ReflTransGen B z v ∧ ReflTransGen B v z := fun v => by
    obtain ⟨h₁, -, h₂⟩ := List.pairwise_append.mp hc
    refine ⟨?_, h₂ v (hl v) z (by simp)⟩
    rcases List.mem_cons.mp (hl v) with rfl | hv
    exacts [.refl, List.rel_of_pairwise_cons h₁ hv]
  refine ⟨B, ⟨hBA, fun u v => ⟨ReflTransGen.mono hBA u v, fun _ => (hz u).2.trans (hz v).1⟩⟩, ?_⟩
  have : {e : V × V | B e.1 e.2} = ((z :: l ++ [z]).consecutivePairs.toFinset : Set (V × V)) := by
    ext e
    simp [B]
  rw [this, Set.ncard_coe_finset]
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_consecutivePairs]
  simp

/-- If at least two vertices all reach each other by at most as many arcs as there are vertices,
then the arcs form a cycle through all vertices. -/
theorem exists_cycle_of_ncard_le [Fintype V] [Nontrivial V] {B : V → V → Prop} (z : V)
    (hB : ∀ u v, ReflTransGen B u v) (hn : {e : V × V | B e.1 e.2}.ncard ≤ Fintype.card V) :
    ∃ l : List V, (z :: l).Nodup ∧ (∀ v, v ∈ z :: l) ∧ (z :: l ++ [z]).IsChain B := by
  -- every vertex has an arc to another one, and there are no more arcs
  have hout : ∀ u, ∃ v, B u v := fun u => by
    obtain ⟨v, hv⟩ := exists_ne u
    obtain h | ⟨w, hw, -⟩ := (hB u v).cases_head
    exacts [absurd h.symm hv, ⟨w, hw⟩]
  choose f hf using hout
  have hBf : ∀ u v, B u v → v = f u := fun u v h => by
    have hcard : (Set.range fun u => (u, f u)).ncard = Fintype.card V := by
      rw [Set.ncard_range_of_injective fun _ _ h => (Prod.ext_iff.mp h).1, Nat.card_eq_fintype_card]
    obtain ⟨w, hw⟩ := (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hf)
      (hn.trans hcard.ge) (Set.toFinite _)).ge (show (u, v) ∈ {e : V × V | B e.1 e.2} from h)
    grind
  have hreach : ∀ v, ∃ n, f^[n] (f z) = v := fun v => by
    induction hB (f z) v with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, by rw [hBf _ _ h, Function.iterate_succ_apply']⟩
  have hper : z ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := hreach z
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply]
  have hchain : (Function.periodicOrbit f z).Chain B :=
      (Function.periodicOrbit_chain B).mpr fun n _ => by
    rw [Function.iterate_succ_apply']
    exact hf _
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hper).ne'
  have horb : Function.periodicOrbit f z =
      ((z :: (List.range m).map fun n => f^[n + 1] z : List V) : Cycle V) := by
    rw [Function.periodicOrbit_def, hm, List.range_succ_eq_map]
    simp [Function.comp_def]
  refine ⟨(List.range m).map fun n => f^[n + 1] z, ?_, fun v => ?_, ?_⟩
  · exact Cycle.nodup_coe_iff.mp (horb ▸ Function.nodup_periodicOrbit)
  · obtain ⟨n, hn⟩ := hreach v
    have : v ∈ Function.periodicOrbit f z := (Function.mem_periodicOrbit_iff hper).mpr
      ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    rw [horb] at this
    exact Cycle.mem_coe_iff.mp this
  · rw [horb, Cycle.chain_coe_cons] at hchain
    exact hchain

end Cslib.ForMathlib.Digraph
