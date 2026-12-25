/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import CslibFrontier.Init

import CslibFrontier.Algorithms.Lean.MaximumCardinalitySearch

/-!
# Partial path consistency

A simple temporal network is a matrix `D`, whose entry `D i j` says `t j ≤ t i + D i j`. Making it
path-consistent (`close`) gives the shortest distance between every two time-points, and so fills
the whole matrix. Partial path consistency keeps only the entries on the edges of a chordal graph
`Γ` that contains all constraints. This file proves that it loses nothing on those edges: if the
triangle inequality holds in every triangle of `Γ`, then every entry on an edge is the shortest
distance in the whole network.

## Main definitions

* `IsPartiallyPathConsistent`: all constraints of `D` lie on the edges of `Γ`, no two opposite
  entries have a negative sum, and the triangle inequality holds in every triangle of `Γ`.

## Main results

* `IsPartiallyPathConsistent.exists_isShortestDistanceMatrix`: if `Γ` is chordal, `D` has shortest
  distances, and they agree with `D` on the edges of `Γ`. In particular `D` has a schedule.
* `isPartiallyPathConsistent_of_isDistanceMatrix`, `isPartiallyPathConsistent_iff`: this
  characterizes partial path consistency.
* `IsPartiallyPathConsistent.eq_of_adj`: the entries on the edges are the shortest distances.
* `IsPartiallyPathConsistent.exists_adj_eq_add`: along a perfect elimination order that ends in `a`,
  a shortest path to `a` can start with an arc to a later vertex.

An example shows that `Γ` has to be chordal.

## Comparison with the source

[PlankenDeWeerdtYorkeSmith2010] calls a network partially path-consistent if its graph is chordal
and every edge is labelled by the lengths of the shortest paths between its ends, in both directions
(Section 2). `isPartiallyPathConsistent_iff` shows that the definition here is equivalent for
chordal graphs. The source credits the notion to Bliek and Sam-Haroud, and uses its properties
without proof. It also assumes that the graph is connected, which is not needed here. Its weights
are real numbers; here they lie in any linearly ordered commutative monoid. The
diagonal of `D` is `0`.

## References

* [L. R. Planken, M. M. de Weerdt and N. Yorke-Smith, *Incrementally Solving STNs by Enforcing
  Partial Path Consistency*][PlankenDeWeerdtYorkeSmith2010], Section 2
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths Cslib.ForMathlib.SimpleGraph Cslib.Algorithms.Lean

variable {V G : Type*} {Γ : SimpleGraph V}

/-- The network `D` is partially path-consistent for the graph `Γ`: its constraints lie on the edges
of `Γ`, opposite entries do not contradict each other, and the triangle inequality holds in every
triangle of `Γ`. For chordal `Γ` this means that every edge carries the shortest distances
(`isPartiallyPathConsistent_iff`). -/
structure IsPartiallyPathConsistent [AddCommMonoid G] [LinearOrder G] (Γ : SimpleGraph V)
    (D : V → V → WithTop G) : Prop where
  self : ∀ i, D i i = 0
  eq_top : ∀ i j, i ≠ j → ¬Γ.Adj i j → D i j = ⊤
  nonneg : ∀ i j, Γ.Adj i j → 0 ≤ D i j + D j i
  tri : ∀ i j k, Γ.Adj i j → Γ.Adj i k → Γ.Adj k j → D i j ≤ D i k + D k j

variable [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] {D d : V → V → WithTop G}

omit [IsOrderedAddMonoid G] in
/-- Reversing all arcs keeps partial path consistency. -/
theorem IsPartiallyPathConsistent.flip (h : IsPartiallyPathConsistent Γ D) :
    IsPartiallyPathConsistent Γ fun i j => D j i where
  self := h.self
  eq_top i j hij hadj := h.eq_top j i hij.symm fun h => hadj h.symm
  nonneg i j hij := h.nonneg j i hij.symm
  tri i j k hij hik hkj := (h.tri j i k hij.symm hkj.symm hik.symm).trans_eq (add_comm _ _)

omit [AddCommMonoid G] [IsOrderedAddMonoid G] in
/-- The least value of `g` on the members of a list with the property `p`. -/
private theorem exists_min (g : V → WithTop G) (p : V → Prop) (l : List V) :
    ∃ m, (∀ x ∈ l, p x → m ≤ g x) ∧ (m = ⊤ ∨ ∃ x ∈ l, p x ∧ m = g x) := by
  induction l with
  | nil => exact ⟨⊤, by simp⟩
  | cons y l ih =>
    obtain ⟨m, hle, hm⟩ := ih
    by_cases hy : p y ∧ g y ≤ m
    · refine ⟨g y, fun x hx hpx => ?_, .inr ⟨y, by simp, hy.1, rfl⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [le_rfl, hy.2.trans (hle x hx hpx)]
    · refine ⟨m, fun x hx hpx => ?_, hm.imp_right fun ⟨x, hx, h⟩ => ⟨x, by simp [hx], h⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [(not_le.mp fun h => hy ⟨hpx, h⟩).le, hle x hx hpx]

/-- `f` holds the distances to `a`, among the vertices of the elimination order `T ++ [a]`: it is
`0` at `a`, feasible for the constraints, at least the entry to `a`, and every other value is `⊤` or
attained by an arc to a later vertex of the order. -/
private structure IsColumn (Γ : SimpleGraph V) (D : V → V → WithTop G) (a : V) (T : List V)
    (f : V → WithTop G) : Prop where
  root : f a = 0
  feasible : ∀ u ∈ T ++ [a], ∀ x ∈ T ++ [a], Γ.Adj u x → f u ≤ D u x + f x
  le : ∀ u ∈ T ++ [a], Γ.Adj u a → D u a ≤ f u
  attained : ∀ v T', v :: T' <:+ T → f v = ⊤ ∨ ∃ x ∈ T' ++ [a], Γ.Adj v x ∧ f v = D v x + f x

/-- Distances to `a` can be computed along the order, from its end. -/
private theorem IsPartiallyPathConsistent.exists_isColumn (h : IsPartiallyPathConsistent Γ D)
    (a : V) : ∀ T : List V, IsPerfectEliminationOrder Γ (T ++ [a]) → ∃ f, IsColumn Γ D a T f
  | [], _ => ⟨fun _ => 0, rfl, by simp, by simp, by simp⟩
  | v :: T, hT => by
    classical
    obtain ⟨f, hf⟩ := h.exists_isColumn a T hT.of_cons
    obtain ⟨m, hle, hm⟩ := exists_min (fun x => D v x + f x) (Γ.Adj v) (T ++ [a])
    have hv : v ∉ T ++ [a] := (List.nodup_cons.mp hT.nodup).1
    have hne {x : V} (hx : x ∈ T ++ [a]) : x ≠ v := fun h => hv (h ▸ hx)
    have hf' {x : V} (hx : x ∈ T ++ [a]) : Function.update f v m x = f x :=
      Function.update_of_ne (hne hx) _ _
    have ha : a ∈ T ++ [a] := by simp
    have hmem {x : V} : x ∈ v :: T ++ [a] ↔ x = v ∨ x ∈ T ++ [a] := by simp
    refine ⟨Function.update f v m, (hf' ha).trans hf.root, fun u hu x hx hux => ?_,
      fun u hu hua => ?_, fun u T' hs => ?_⟩
    · rcases hmem.mp hu with rfl | hu' <;> rcases hmem.mp hx with rfl | hx'
      · exact (hux.ne rfl).elim
      · simpa [hf' hx'] using hle x hx' hux
      · rw [hf' hu', Function.update_self]
        obtain rfl | ⟨y, hy, hxy, rfl⟩ := hm
        · simp
        rw [← add_assoc]
        by_cases huy : u = y
        · subst huy
          exact le_add_of_nonneg_left (h.nonneg u x hux)
        · have := hT.adj_of_cons hu' hy huy hux.symm hxy
          exact (hf.feasible u hu' y hy this).trans
            (add_le_add_left (h.tri u y x this hux hxy) _)
      · rw [hf' hu', hf' hx']
        exact hf.feasible u hu' x hx' hux
    · rcases hmem.mp hu with rfl | hu
      · rw [Function.update_self]
        obtain rfl | ⟨y, hy, huy, rfl⟩ := hm
        · exact le_top
        by_cases hya : y = a
        · rw [hya, hf.root, add_zero]
        · have := hT.adj_of_cons hy ha hya huy hua
          exact (h.tri u a y hua huy this).trans (add_le_add_right (hf.le y hy this) _)
      · rw [hf' hu]
        exact hf.le u hu hua
    · rcases List.suffix_cons_iff.mp hs with hs | hs
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hs
        rw [Function.update_self]
        exact hm.imp_right fun ⟨x, hx, hux, h⟩ => ⟨x, hx, hux, by rw [hf' hx, h]⟩
      · have hmem' {x : V} (hx : x ∈ u :: T') : x ∈ T ++ [a] := by simp [hs.subset hx]
        rw [hf' (hmem' (by simp))]
        refine (hf.attained u T' hs).imp_right fun ⟨x, hx, hux, h⟩ => ⟨x, hx, hux, ?_⟩
        rw [hf', h]
        rcases List.mem_append.mp hx with hx | hx
        exacts [hmem' (by simp [hx]), by simp [List.mem_singleton.mp hx]]

omit [IsOrderedAddMonoid G] in
/-- Induction along the arcs that attain the values of a column. -/
private theorem IsColumn.induction {a : V} {T : List V} {f : V → WithTop G}
    (hf : IsColumn Γ D a T f) (hT : ∀ v, v ∈ T ++ [a]) {P : V → Prop} (root : P a)
    (top : ∀ v, f v = ⊤ → P v)
    (step : ∀ v x, Γ.Adj v x → f v = D v x + f x → P x → P v) (v : V) : P v := by
  have key : ∀ T', T' <:+ T → ∀ v ∈ T' ++ [a], P v := by
    intro T' hs
    induction T' with
    | nil => simpa using root
    | cons u T' ih =>
      have ih := ih ((List.suffix_cons _ _).trans hs)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain h | ⟨x, hx, hvx, h⟩ := hf.attained v T' hs
        exacts [top v h, step v x hvx h (ih x hx)]
      · exact ih v hv
  exact key T List.suffix_rfl v (hT v)

/-- The columns together are the shortest distances. -/
private theorem isShortestDistanceMatrix_of_isColumn (h : IsPartiallyPathConsistent Γ D)
    {T : V → List V} (hT : ∀ a v, v ∈ T a ++ [a]) {f : V → V → WithTop G}
    (hf : ∀ a, IsColumn Γ D a (T a) (f a)) : IsShortestDistanceMatrix D fun i j => f j i where
  self i := (hf i).root
  tri i j k := by
    refine (hf k).induction (hT k) (P := fun i => f j i ≤ f k i + f j k) (by simp [(hf k).root])
      (fun v hv => by simp [hv]) (fun v x hvx hv hx => ?_) i
    rw [hv, add_assoc]
    exact ((hf j).feasible v (hT j v) x (hT j x) hvx).trans (add_le_add_right hx _)
  le i j := by
    by_cases hij : i = j
    · subst hij
      rw [(hf i).root, h.self]
    by_cases hadj : Γ.Adj i j
    · simpa [(hf j).root] using (hf j).feasible i (hT j i) j (hT j j) hadj
    · rw [h.eq_top i j hij hadj]
      exact le_top
  walk i j := by
    refine (hf j).induction (hT j) (P := fun i => ∀ w : G, f j i = w →
      ∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p ∧ (distanceGraph D).walkWeight p = w)
      (fun w hw => ⟨[], rfl, ?_⟩) (fun v hv w hw => ?_) (fun v x _ hv hx w hw => ?_) i
    · rw [(hf j).root] at hw
      simpa using WithTop.coe_injective hw
    · simp [hv] at hw
    · rw [hv] at hw
      obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp hw
      obtain ⟨p, hp, rfl⟩ := hx b hb.symm
      refine ⟨⟨(v, x), by simp [← ha]⟩ :: p, ⟨rfl, trivial, hp⟩, ?_⟩
      have := coe_distanceGraph_weight D ⟨(v, x), by simp [← ha]⟩
      rw [ArcGraph.walkWeight_cons]
      congr 1
      exact WithTop.coe_injective (this.trans ha.symm)

/-- In a chordal graph every vertex is the last one of some complete elimination order. -/
private theorem exists_isPerfectEliminationOrder_append [Finite V] (hΓ : IsChordal Γ) (a : V) :
    ∃ T, IsPerfectEliminationOrder Γ (T ++ [a]) ∧ ∀ v, v ∈ T ++ [a] := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨h, ⟨T, hT⟩, hmem⟩ := MaximumCardinalitySearch.isSearchOrder_search (G := Γ) [a]
    (Finset.univ.erase a).toList ⟨by simp, by simp [MaximumCardinalitySearch.count], trivial⟩
    (by simp)
  exact ⟨T, hT ▸ h.isPerfectEliminationOrder hΓ, hT ▸ hmem⟩

/-- **In a chordal graph, partial path consistency gives shortest distances**: `D` has shortest
distances, and they agree with `D` on the edges. -/
theorem IsPartiallyPathConsistent.exists_isShortestDistanceMatrix [Finite V] (hΓ : IsChordal Γ)
    (h : IsPartiallyPathConsistent Γ D) :
    ∃ d, IsShortestDistanceMatrix D d ∧ ∀ i j, Γ.Adj i j → d i j = D i j := by
  choose T hT hmem using exists_isPerfectEliminationOrder_append hΓ
  choose f hf using fun a => h.exists_isColumn a (T a) (hT a)
  have hd := isShortestDistanceMatrix_of_isColumn h hmem hf
  exact ⟨_, hd, fun i j hij => (hd.le i j).antisymm ((hf j).le i (hmem j i) hij)⟩

/-- The entries on the edges are the shortest distances. -/
theorem IsPartiallyPathConsistent.eq_of_adj (h : IsPartiallyPathConsistent Γ D)
    (hΓ : IsChordal Γ) (hd : IsShortestDistanceMatrix D d) {i j : V} (hij : Γ.Adj i j) :
    d i j = D i j := by
  refine (hd.le i j).antisymm ?_
  cases hw : d i j with
  | top => exact le_top
  | coe w =>
    -- a walk of this weight stays in a finite set of vertices
    obtain ⟨p, hp, rfl⟩ := hd.walk i j w hw
    let S : Set V := {v | v ∈ i :: j :: p.map fun a => a.val.2}
    have : Finite S := (List.finite_toSet _).to_subtype
    have hS : IsPartiallyPathConsistent (Γ.induce S) fun u v => D u v :=
      { self := fun u => h.self u
        eq_top := fun u v huv => h.eq_top u v (Subtype.coe_ne_coe.mpr huv)
        nonneg := fun u v => h.nonneg u v
        tri := fun u v k => h.tri u v k }
    obtain ⟨e, he, heD⟩ := hS.exists_isShortestDistanceMatrix (hΓ.induce S)
    rw [← heD ⟨i, by simp [S]⟩ ⟨j, by simp [S]⟩ hij]
    exact he.toIsDistanceMatrix.le_walkWeight_of_mem he.le
      (fun a ha => by simpa [S] using .inr (.inr ⟨a.val.1, a.property, ha⟩)) hp

/-- **The first arc of a shortest path.** Along a perfect elimination order of all vertices that
ends in `a`, every vertex `v ≠ a` is at distance `⊤` from `a`, or it has a shortest path to `a`
whose first arc leads to a later vertex of the order. -/
theorem IsPartiallyPathConsistent.exists_adj_eq_add (h : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d) {T T' : List V} {a v : V}
    (hT : IsPerfectEliminationOrder Γ (T ++ [a])) (hmem : ∀ v, v ∈ T ++ [a])
    (hv : v :: T' <:+ T) : d v a = ⊤ ∨ ∃ x ∈ T' ++ [a], Γ.Adj v x ∧ d v a = D v x + d x a := by
  classical
  have := Finite.of_finite_univ ((T ++ [a]).finite_toSet.subset fun v _ => hmem v)
  choose U hU hmemU using exists_isPerfectEliminationOrder_append (hT.isChordal hmem)
  choose f hf using fun a => h.exists_isColumn a (U a) (hU a)
  obtain ⟨g, hg⟩ := h.exists_isColumn a T hT
  have := isShortestDistanceMatrix_of_isColumn h (T := Function.update U a T)
    (f := Function.update f a g)
    (fun b v => by by_cases hb : b = a <;> [subst hb; skip] <;> simp_all)
    (fun b => by by_cases hb : b = a <;> [subst hb; skip] <;> simp_all)
  obtain rfl := hd.unique this
  simpa using hg.attained v T' hv

omit [IsOrderedAddMonoid G] in
/-- Shortest distances on the edges satisfy the local conditions, in any graph. -/
theorem isPartiallyPathConsistent_of_isDistanceMatrix (self : ∀ i, D i i = 0)
    (eq_top : ∀ i j, i ≠ j → ¬Γ.Adj i j → D i j = ⊤) (hd : IsDistanceMatrix d)
    (hdD : ∀ i j, Γ.Adj i j → d i j = D i j) : IsPartiallyPathConsistent Γ D where
  self := self
  eq_top := eq_top
  nonneg i j hij := by
    rw [← hdD i j hij, ← hdD j i hij.symm, ← hd.self i]
    exact hd.tri i i j
  tri i j k hij hik hkj := by
    rw [← hdD i j hij, ← hdD i k hik, ← hdD k j hkj]
    exact hd.tri i j k

/-- **Partial path consistency means shortest distances on the edges**, for a chordal graph that
contains all constraints. -/
theorem isPartiallyPathConsistent_iff [Finite V] (hΓ : IsChordal Γ) :
    IsPartiallyPathConsistent Γ D ↔
      (∀ i, D i i = 0) ∧ (∀ i j, i ≠ j → ¬Γ.Adj i j → D i j = ⊤) ∧
        ∃ d, IsShortestDistanceMatrix D d ∧ ∀ i j, Γ.Adj i j → d i j = D i j :=
  ⟨fun h => ⟨h.self, h.eq_top, h.exists_isShortestDistanceMatrix hΓ⟩,
    fun ⟨h₁, h₂, _, hd, hdD⟩ =>
      isPartiallyPathConsistent_of_isDistanceMatrix h₁ h₂ hd.toIsDistanceMatrix hdD⟩

/-! ### The graph has to be chordal -/

/-- A cycle of four vertices has no triangles, so the conditions say little. Here the entry `10`
from `0` to `3` is not a shortest distance: the way through `1` and `2` has weight `3`. -/
private def square (i j : Fin 4) : WithTop ℤ :=
  if i = j then 0 else if i = 0 ∧ j = 3 then 10 else
    if (SimpleGraph.cycleGraph 4).Adj i j then 1 else ⊤

private example : IsPartiallyPathConsistent (SimpleGraph.cycleGraph 4) square ∧
    square 0 1 + square 1 2 + square 2 3 < square 0 3 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

end Cslib.Algorithms.TemporalNetworks
