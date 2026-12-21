/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.Internal
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Computable Godsil Path Trees and Matching-Polynomial Divisibility

Defines C. D. Godsil's finite rooted simple-path tree `godsilPathTree G u`, proves acyclicity and
maximum-degree preservation (`godsilPathTree_isAcyclic_and_degree_le`) via
`SimpleGraph.parentGraph_isTree_of_rank`, and proves Godsil's path-tree ratio identity and
connected matching-polynomial divisibility (`godsil_matchingPoly_mul_eq_and_dvd`).

## References

* C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory 5(3), 285–297, 1981.
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Polynomial
open scoped BigOperators

/-- Computable one-step simple-path extension in `G`. -/
@[expose] def extendSimplePaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (List V)) : Finset (List V) :=
  S ∪ S.biUnion fun l =>
    match l.getLast? with
    | none => ∅
    | some x => (univ.filter fun y => G.Adj x y ∧ y ∉ l).image fun y => l ++ [y]

/-- Vertex finset of simple `G`-paths starting at `u`. -/
@[expose] def pathTreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset (List V) :=
  (extendSimplePaths G)^[Fintype.card V] {[u]}

/-- Rooted Godsil path tree `T_u(G)` on `pathTreeFinset G u` (Godsil 1981, Section 2). -/
@[expose] def godsilPathTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    SimpleGraph (pathTreeFinset G u) where
  Adj p q := (p.val.length + 1 = q.val.length ∧ p.val <+: q.val) ∨
             (q.val.length + 1 = p.val.length ∧ q.val <+: p.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega⟩

/-- Decidable adjacency instance for `godsilPathTree G u`. -/
instance instDecidableRelGodsilPathTreeAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel (godsilPathTree G u).Adj := fun p q =>
  inferInstanceAs (Decidable ((p.val.length + 1 = q.val.length ∧ p.val <+: q.val) ∨
    (q.val.length + 1 = p.val.length ∧ q.val <+: p.val)))

section PathTreeStructure

/-- Characterization of simple `G`-paths starting at `u`. -/
private def IsSimplePathFrom {V : Type*} (G : SimpleGraph V) (u : V) (l : List V) : Prop :=
  l.head? = some u ∧ l.Nodup ∧ l.IsChain G.Adj

private theorem IsSimplePathFrom.ne_nil {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l ≠ [] :=
  fun h0 => nomatch ((congrArg List.head? h0).symm.trans h.left)

private theorem IsSimplePathFrom.length_pos {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : 1 ≤ l.length :=
  List.length_pos_iff.mpr h.ne_nil

private theorem IsSimplePathFrom.base {V : Type*} {G : SimpleGraph V} {u : V} :
    IsSimplePathFrom G u [u] :=
  ⟨rfl, List.nodup_singleton u, List.IsChain.singleton u⟩

private theorem IsSimplePathFrom.length_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {l : List V} (h : IsSimplePathFrom G u l) :
    l.length ≤ Fintype.card V := by
  classical exact List.toFinset_card_of_nodup h.right.left ▸ Finset.card_le_univ l.toFinset

private theorem isSimplePathFrom_snoc_iff {V : Type*} {G : SimpleGraph V} {u y : V} {l : List V}
    (hl : l ≠ []) :
    IsSimplePathFrom G u (l ++ [y]) ↔
      ∃ x : V, IsSimplePathFrom G u l ∧ l.getLast? = some x ∧ G.Adj x y ∧ y ∉ l := by
  simp only [IsSimplePathFrom, List.head?_append_of_ne_nil l hl, List.nodup_append,
    List.nodup_singleton, List.mem_singleton, List.isChain_append, List.isChain_singleton,
    List.head?_singleton, Option.mem_def, Option.some.injEq, forall_eq, forall_eq', true_and]
  exact ⟨fun ⟨hhead, ⟨hnd, hdisj⟩, hch, hadj⟩ => ⟨l.getLast hl, ⟨hhead, hnd, hch⟩,
      List.getLast?_eq_some_getLast hl, hadj _ (List.getLast?_eq_some_getLast hl),
      fun hy => hdisj y hy rfl⟩,
    fun ⟨_, ⟨hhead, hnd, hch⟩, hx, hadj, hnot⟩ => ⟨hhead, ⟨hnd, fun _ ha h => hnot (h ▸ ha)⟩,
      hch, fun _ hx' => Option.some.inj (hx.symm.trans hx') ▸ hadj⟩⟩

/-- Non-root simple path decomposes as `l.dropLast ++ [l.getLast _]` with valid parent. -/
private theorem IsSimplePathFrom.dropLast_snoc {V : Type*} {G : SimpleGraph V} {u : V}
    {l : List V} (h : IsSimplePathFrom G u l) (hne : l ≠ [u]) :
    ∃ x : V, IsSimplePathFrom G u l.dropLast ∧ l.dropLast.getLast? = some x ∧
      G.Adj x (l.getLast h.ne_nil) ∧ l.getLast h.ne_nil ∉ l.dropLast := by
  have hne_d : l.dropLast ≠ [] := fun hd => by
    have hsplit : l = [l.getLast h.ne_nil] := by
      simpa [hd] using (List.dropLast_append_getLast h.ne_nil).symm
    exact hne (hsplit.trans
      (congrArg (· :: []) (Option.some.inj ((congrArg List.head? hsplit).symm.trans h.left))))
  exact (isSimplePathFrom_snoc_iff hne_d).mp ((List.dropLast_append_getLast h.ne_nil).symm ▸ h)

private theorem mem_iterate_extendSimplePaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∀ (k : ℕ) (l : List V),
      l ∈ (extendSimplePaths G)^[k] {[u]} ↔ IsSimplePathFrom G u l ∧ l.length ≤ k + 1
  | 0, l => by
    simp only [Function.iterate_zero, id_eq, mem_singleton, zero_add]
    refine ⟨fun h => h ▸ ⟨.base, le_rfl⟩, fun ⟨hp, hlen⟩ => ?_⟩
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hp.ne_nil
    · exact congrArg (· :: []) (Option.some.inj hp.left)
    · exact absurd hlen (by simp)
  | k + 1, l => by
    rw [Function.iterate_succ_apply', extendSimplePaths, mem_union, mem_biUnion]
    have ih := mem_iterate_extendSimplePaths_iff G u k
    constructor
    · rintro (hmem | ⟨l', hl', hstep⟩)
      · exact ⟨((ih l).mp hmem).left, Nat.le_succ_of_le ((ih l).mp hmem).right⟩
      · obtain ⟨hp', hlen'⟩ := (ih l').mp hl'
        obtain ⟨y, ⟨hadj, hnot⟩, rfl⟩ : ∃ y, (G.Adj (l'.getLast hp'.ne_nil) y ∧ y ∉ l') ∧
            l' ++ [y] = l := by
          simpa [List.getLast?_eq_some_getLast hp'.ne_nil] using hstep
        exact ⟨(isSimplePathFrom_snoc_iff hp'.ne_nil).mpr
          ⟨_, hp', List.getLast?_eq_some_getLast hp'.ne_nil, hadj, hnot⟩, by simpa using hlen'⟩
    · rintro ⟨hp, hlen⟩
      by_cases hroot : l = [u]
      · exact Or.inl ((ih l).mpr ⟨hp, by simp [hroot]⟩)
      · obtain ⟨_, hdp, hlast, hadj, hnot⟩ := hp.dropLast_snoc hroot
        refine Or.inr ⟨l.dropLast, (ih _).mpr ⟨hdp,
          List.length_dropLast ▸ Nat.sub_le_of_le_add hlen⟩, by
            simpa [hlast] using ⟨l.getLast hp.ne_nil, ⟨hadj, hnot⟩,
              List.dropLast_append_getLast hp.ne_nil⟩⟩

private theorem mem_pathTreeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (l : List V) :
    l ∈ pathTreeFinset G u ↔ IsSimplePathFrom G u l := by
  rw [pathTreeFinset, mem_iterate_extendSimplePaths_iff]
  exact ⟨And.left, fun h => ⟨h, h.length_le_card.trans (Nat.le_succ _)⟩⟩

private theorem prefix_len_add_one_eq_append {V : Type*} {l₁ l₂ : List V}
    (hlen : l₁.length + 1 = l₂.length) (hpre : l₁ <+: l₂) :
    ∃ y : V, l₂ = l₁ ++ [y] :=
  let ⟨_, ht⟩ := hpre
  let ⟨y, hy⟩ := List.length_eq_one_iff.mp <| Nat.add_left_cancel <|
    List.length_append.symm.trans ((congrArg List.length ht).trans hlen.symm)
  ⟨y, hy ▸ ht.symm⟩

/-- Root vertex `[u]` of `godsilPathTree G u`. -/
private def pathTreeRoot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : pathTreeFinset G u :=
  ⟨[u], (mem_pathTreeFinset_iff G u [u]).mpr .base⟩

/-- Child `[u, v]` of the root in `godsilPathTree G u` for a neighbor `v ∈ G.neighborFinset u`. -/
private def pathTreeChild {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u}) : pathTreeFinset G u :=
  ⟨[u, v.val], (mem_pathTreeFinset_iff G u _).mpr
    ⟨rfl, List.nodup_cons.mpr ⟨by simp [((SimpleGraph.mem_neighborFinset G u v.val).mp
        v.property).ne], List.nodup_singleton _⟩,
      List.isChain_pair.mpr ((SimpleGraph.mem_neighborFinset G u v.val).mp v.property)⟩⟩

/-- Parent function on `pathTreeFinset G u`: drops the last vertex of every non-root path. -/
private def pathTreeParent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (p : pathTreeFinset G u) :
    pathTreeFinset G u :=
  if h : p.val = [u] then p
  else ⟨p.val.dropLast, (mem_pathTreeFinset_iff G u _).mpr
    (((mem_pathTreeFinset_iff G u p.val).mp p.property).dropLast_snoc h).choose_spec.left⟩

private theorem godsilPathTree_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (godsilPathTree G u).IsTree := by
  have hfix : pathTreeParent G u (pathTreeRoot G u) = pathTreeRoot G u := dite_eq_left rfl
  have hpar (p : pathTreeFinset G u) (h : p.val ≠ [u]) :
      (pathTreeParent G u p).val = p.val.dropLast := by simp [pathTreeParent, h]
  have hrk (p : pathTreeFinset G u) (hp : p ≠ pathTreeRoot G u) :
      (pathTreeParent G u p).val.length < p.val.length := by
    rw [hpar p fun h => hp (Subtype.ext h), List.length_dropLast]
    exact Nat.sub_lt ((mem_pathTreeFinset_iff G u p.val).mp p.property).length_pos one_pos
  have hdir (a b : pathTreeFinset G u) :
      (a.val.length + 1 = b.val.length ∧ a.val <+: b.val) ↔
        (b ≠ pathTreeRoot G u ∧ pathTreeParent G u b = a) := by
    constructor
    · rintro ⟨hlen, hpre⟩
      obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
      have hb_ne : b.val ≠ [u] := fun h => Nat.ne_of_gt
        (Nat.succ_lt_succ ((mem_pathTreeFinset_iff G u a.val).mp a.property).length_pos)
        (hlen.trans (congrArg List.length h))
      exact ⟨mt (congrArg Subtype.val) hb_ne,
        Subtype.ext (by rw [hpar b hb_ne, hy, List.dropLast_concat])⟩
    · rintro ⟨hb_ne, rfl⟩
      have hsplit := List.dropLast_append_getLast
        ((mem_pathTreeFinset_iff G u b.val).mp b.property).ne_nil
      exact ⟨by simpa [hpar b fun h => hb_ne (Subtype.ext h)] using congrArg List.length hsplit,
        ⟨_, (hpar b fun h => hb_ne (Subtype.ext h)).symm ▸ hsplit⟩⟩
  suffices godsilPathTree G u = SimpleGraph.parentGraph (pathTreeParent G u) from
    this ▸ SimpleGraph.parentGraph_isTree_of_rank (rk := (·.val.length)) hfix hrk
  ext p q
  rw [SimpleGraph.parentGraph_adj_of_rank (rk := (·.val.length)) hfix hrk, ← hdir, ← hdir, or_comm]
  rfl

/-- Acyclicity and maximum-degree preservation of `godsilPathTree G u`. -/
theorem godsilPathTree_isAcyclic_and_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    (godsilPathTree G u).IsAcyclic ∧
      ∀ p : pathTreeFinset G u, (godsilPathTree G u).degree p ≤ d := by
  refine ⟨(godsilPathTree_isTree G u).isAcyclic, fun p => ?_⟩
  let lastV (q : pathTreeFinset G u) : V :=
    q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil
  have hstep {a b : pathTreeFinset G u} (hlen : a.val.length + 1 = b.val.length)
      (hpre : a.val <+: b.val) : b.val = a.val ++ [lastV b] ∧
        G.Adj (lastV a) (lastV b) ∧ lastV a ∈ b.val ∧ lastV b ∉ a.val := by
    obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
    have ha := (mem_pathTreeFinset_iff G u a.val).mp a.property
    have hly : lastV b = y := by simp [lastV, hy]
    obtain ⟨x', _, hlast', hadj, hnot⟩ := (isSimplePathFrom_snoc_iff ha.ne_nil).mp
      (hy ▸ (mem_pathTreeFinset_iff G u b.val).mp b.property)
    have hx' : x' = lastV a :=
      Option.some.inj (hlast'.symm.trans (List.getLast?_eq_some_getLast ha.ne_nil))
    exact ⟨hly ▸ hy, hx' ▸ hly.symm ▸ hadj,
      hy ▸ List.mem_append_left [y] (hx' ▸ List.mem_of_getLast? hlast'), hly.symm ▸ hnot⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn lastV (fun q hq => (SimpleGraph.mem_neighborFinset G _ _).mpr
    (((SimpleGraph.mem_neighborFinset (godsilPathTree G u) p q).mp hq).elim
      (fun h => (hstep h.left h.right).right.left)
      (fun h => (hstep h.left h.right).right.left.symm))) ?_).trans
    ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans (hdeg (lastV p)))
  intro q₁ hq₁ q₂ hq₂ heq
  rcases (SimpleGraph.mem_neighborFinset _ p q₁).mp hq₁ with ⟨hl₁, hp₁⟩ | ⟨hl₁, hp₁⟩ <;>
    rcases (SimpleGraph.mem_neighborFinset _ p q₂).mp hq₂ with ⟨hl₂, hp₂⟩ | ⟨hl₂, hp₂⟩
  · exact Subtype.ext ((hstep hl₁ hp₁).left.trans (heq ▸ (hstep hl₂ hp₂).left.symm))
  · exact absurd (heq ▸ (hstep hl₂ hp₂).right.right.left) (hstep hl₁ hp₁).right.right.right
  · exact absurd (heq.symm ▸ (hstep hl₁ hp₁).right.right.left) (hstep hl₂ hp₂).right.right.right
  · exact Subtype.ext
      (List.append_cancel_right ((hstep hl₁ hp₁).left.symm.trans (hstep hl₂ hp₂).left))

end PathTreeStructure

section MatchingPolyFibers

/-- Pulling back a matching of `G` along an induced-subgraph embedding yields a matching. -/
private theorem filter_map_mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : Set V) [DecidablePred (· ∈ P)]
    {M : Finset (Sym2 V)} (hM : M ∈ Cslib.Ramanujan.matchingsFinset G) :
    (G.induce P).edgeFinset.filter (fun e => Sym2.map Subtype.val e ∈ M) ∈
      Cslib.Ramanujan.matchingsFinset (G.induce P) :=
  (Cslib.Ramanujan.mem_matchingsFinset (G.induce P)).mpr ⟨filter_subset _ _,
    fun _ he₁ _ he₂ hne w ⟨hw1, hw2⟩ => ((Cslib.Ramanujan.mem_matchingsFinset G).mp hM).right
      _ (mem_filter.mp he₁).right _ (mem_filter.mp he₂).right
      ((Sym2.map.injective Subtype.val_injective).ne hne) w.val
      ⟨Sym2.mem_map.mpr ⟨_, hw1, rfl⟩, Sym2.mem_map.mpr ⟨_, hw2, rfl⟩⟩⟩

private theorem fiber_eq_of_mem_map {V ι : Type*} {π : V → ι} {i j : ι}
    {e₁ : Sym2 {x : V | π x = i}} {e₂ : Sym2 {x : V | π x = j}} {w : V}
    (h1 : w ∈ Sym2.map Subtype.val e₁) (h2 : w ∈ Sym2.map Subtype.val e₂) : i = j := by
  obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp h1
  obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp h2
  exact x.property.symm.trans (hy.symm ▸ y.property)

private theorem fiber_eq_of_map_eq {V ι : Type*} {π : V → ι} {i j : ι}
    {e₁ : Sym2 {x : V | π x = i}} {e₂ : Sym2 {x : V | π x = j}}
    (h : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂) : i = j :=
  Sym2.ind (fun x y h => fiber_eq_of_mem_map (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left x y, rfl⟩)
    (h ▸ Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left x y, rfl⟩)) e₁ h

/-- Disjointness of edges lifted from distinct fibers of `π` and union of fiber matchings. -/
private theorem biUnion_fiber_matchings {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ι)
    (g : (i : ι) → {M // M ∈ Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i})}) :
    (univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)) ∈
      Cslib.Ramanujan.matchingsFinset G ∧
    (univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)).card =
      ∑ i : ι, (g i).val.card := by
  classical
  have hf (i : ι) : (g i).val.image (Sym2.map Subtype.val) ∈ Cslib.Ramanujan.matchingsFinset G :=
    Cslib.Ramanujan.image_map_mem_matchingsFinset Subtype.val Subtype.val_injective
      (G₂ := G) (fun h => h) (g i).property
  refine ⟨(Cslib.Ramanujan.mem_matchingsFinset G).mpr ⟨Finset.biUnion_subset.mpr fun i _ =>
      ((Cslib.Ramanujan.mem_matchingsFinset G).mp (hf i)).left, ?_⟩, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he₁
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hi
    obtain ⟨_, _, rfl⟩ := mem_image.mp hj
    obtain rfl : i = j := fiber_eq_of_mem_map hw1 hw2
    exact ((Cslib.Ramanujan.mem_matchingsFinset G).mp (hf i)).right _ hi _ hj hne w ⟨hw1, hw2⟩
  · rw [Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr fun _ he₁ he₂ =>
      (mem_image.mp he₁).elim fun _ ⟨_, h1⟩ => (mem_image.mp he₂).elim fun _ ⟨_, h2⟩ =>
        hij (fiber_eq_of_map_eq (h1.trans h2.symm))]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

/-- Lift a graph isomorphism to induced subgraphs with equivalent predicates. -/
private def isoInduce {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) {P : Set V} {Q : Set W} (hPQ : ∀ v, v ∈ P ↔ iso v ∈ Q) :
    G.induce P ≃g H.induce Q :=
  ⟨iso.toEquiv.subtypeEquiv hPQ, fun {_ _} => iso.map_rel_iff⟩

/-- Disjoint-fiber product identity for `matchingPoly` when no edge crosses fibers of `π`. -/
private theorem matchingPoly_eq_prod_fibers {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V → ι) (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → π x = π y) :
    Cslib.Ramanujan.matchingPoly G =
      ∏ i : ι, Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x = i}) := by
  classical
  have hcard_V : Fintype.card V = ∑ i : ι, Fintype.card {x : V | π x = i} :=
    (Fintype.card_congr (Equiv.sigmaFiberEquiv π)).symm.trans Fintype.card_sigma
  rw [show ∏ i : ι, Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x = i}) = _ from
      (Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm).trans (Fintype.prod_sum _),
    Cslib.Ramanujan.matchingPoly]
  let toM (g : (i : ι) →
      {M // M ∈ Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i})}) : Finset (Sym2 V) :=
    univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)
  refine (Finset.sum_bij (fun g _ => toM g)
    (fun g _ => (biUnion_fiber_matchings G π g).left) (fun g₁ _ g₂ _ heq => funext fun i =>
      Subtype.ext <| Finset.ext fun e => ?_) (fun M hM => ?_) fun g _ => ?_).symm
  · have hmem (g) : Sym2.map Subtype.val e ∈ toM g ↔ e ∈ (g i).val := by
      simp only [toM, mem_biUnion, mem_univ, true_and, mem_image]
      refine ⟨fun ⟨j, _, he', h12⟩ => ?_, fun he => ⟨i, e, he, rfl⟩⟩
      obtain rfl : j = i := fiber_eq_of_map_eq h12
      exact Sym2.map.injective Subtype.val_injective h12 ▸ he'
    rw [← hmem g₁, heq, hmem g₂]
  · refine ⟨fun i => ⟨(G.induce {x : V | π x = i}).edgeFinset.filter
        (fun e => Sym2.map Subtype.val e ∈ M), filter_map_mem_matchingsFinset _ hM⟩,
      mem_univ _, Finset.ext fun e => ?_⟩
    simp only [toM, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
    refine ⟨fun ⟨_, _, ⟨_, hm⟩, heq⟩ => heq ▸ hm, fun heM =>
      Sym2.ind (fun x y hadj heM => ⟨π x, s(⟨x, rfl⟩, ⟨y, (hclosed hadj).symm⟩),
        ⟨SimpleGraph.mem_edgeFinset.mpr hadj, heM⟩, rfl⟩) e
        (G.mem_edgeFinset.mp (((Cslib.Ramanujan.mem_matchingsFinset G).mp hM).left heM)) heM⟩
  · simp only [Polynomial.smul_eq_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, Finset.sum_tsub_distrib _ (fun i _ =>
        Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset (g i).property),
      ← Finset.mul_sum, ← hcard_V, (biUnion_fiber_matchings G π g).right]

end MatchingPolyFibers

section GodsilDivisibility

/-- Any non-root simple path `l` starting at `u` splits as `u :: v :: t` with `G.Adj u v` and
`u ∉ v :: t`. -/
private theorem isSimplePathFrom_nonRoot_decomp {V : Type*} {G : SimpleGraph V} {u : V}
    {l : List V} (hp : IsSimplePathFrom G u l) (hne : l ≠ [u]) :
    ∃ v t, l = u :: v :: t ∧ G.Adj u v ∧ ∀ w ∈ v :: t, w ≠ u := by
  rcases l with _ | ⟨x, _ | ⟨v, t⟩⟩
  · exact absurd rfl hp.ne_nil
  · exact absurd (congrArg (· :: []) (Option.some.inj hp.left)) hne
  · obtain rfl : x = u := Option.some.inj hp.left
    exact ⟨v, t, rfl, (List.isChain_cons_cons.mp hp.right.right).left,
      fun _ hw hwu => (List.nodup_cons.mp hp.right.left).left (hwu ▸ hw)⟩

private theorem list_map_prefix_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (a b : List α) :
    List.map f a <+: List.map f b ↔ a <+: b := by
  refine ⟨fun ⟨t, ht⟩ => ?_, fun h => h.map f⟩
  have h1 : a = b.take a.length := List.map_injective_iff.mpr hf <| by
    rw [List.map_take, ← ht, ← List.length_map (f := f), List.take_left]
  exact h1 ▸ List.take_prefix a.length b

private theorem list_pmap_subtype_map {α : Type*} {P : α → Prop} :
    ∀ (L : List {x : α // P x}) (H : ∀ x ∈ L.map Subtype.val, P x),
      (L.map Subtype.val).pmap (fun x hx => (⟨x, hx⟩ : {x : α // P x})) H = L
  | [], _ => rfl
  | _ :: t, _ => congrArg (_ :: ·) (list_pmap_subtype_map t _)

private theorem list_map_subtype_pmap {α : Type*} {P : α → Prop} (L : List α)
    (H : ∀ x ∈ L, P x) :
    (L.pmap (fun x hx => (⟨x, hx⟩ : {x : α // P x})) H).map Subtype.val = L := by
  rw [List.map_pmap, List.pmap_eq_map, List.map_id']

private theorem mem_of_isChain_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∈ S) :
    ∀ {q : List V} {v : V}, q.head? = some v → q.IsChain G.Adj → v ∈ S → ∀ z ∈ q, z ∈ S
  | [], _, _, _, _, _, hz => nomatch hz
  | [_], _, h, _, hv, _, hz => List.mem_singleton.mp hz ▸ Option.some.inj h ▸ hv
  | _ :: _ :: _, _, h, hch, hv, _, hz =>
    let ⟨hxy, hch'⟩ := List.isChain_cons_cons.mp hch
    let ha := Option.some.inj h ▸ hv
    (List.mem_cons.mp hz).elim (· ▸ ha) (mem_of_isChain_closed hclosed rfl hch' (hclosed hxy ha) _)

/-- Simple paths in an induced subgraph `G.induce S` correspond via `List.map Subtype.val` to
simple paths in `G`. -/
private theorem isSimplePathFrom_induce_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {v : S} {q : List S} :
    IsSimplePathFrom (G.induce S) v q ↔ IsSimplePathFrom G v.val (q.map Subtype.val) := by
  simp only [IsSimplePathFrom, List.head?_map, List.nodup_map_iff Subtype.val_injective,
    List.isChain_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨v, h1, rfl⟩, h2, h3⟩,
    fun ⟨⟨_, h1, h2⟩, h3, h4⟩ => ⟨Subtype.ext h2 ▸ h1, h3, h4⟩⟩

/-- For an edge-closed subset `S ⊆ V`, the path tree rooted at `v ∈ S` in `G.induce S` is
isomorphic to the path tree rooted at `v` in `G`. -/
private def godsilPathTreeInduceIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]
    (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∈ S) (v : S) :
    godsilPathTree (G.induce S) v ≃g godsilPathTree G v.val where
  toFun q := ⟨q.val.map Subtype.val, (mem_pathTreeFinset_iff G _ _).mpr
    (isSimplePathFrom_induce_iff.mp ((mem_pathTreeFinset_iff _ _ _).mp q.property))⟩
  invFun p :=
    have hp := (mem_pathTreeFinset_iff G _ _).mp p.property
    ⟨p.val.pmap (fun z hz => ⟨z, hz⟩)
      (mem_of_isChain_closed hclosed hp.left hp.right.right v.property),
    (mem_pathTreeFinset_iff _ _ _).mpr (isSimplePathFrom_induce_iff.mpr
      ((list_map_subtype_pmap p.val _).symm ▸ hp))⟩
  left_inv q := Subtype.ext (list_pmap_subtype_map q.val _)
  right_inv p := Subtype.ext (list_map_subtype_pmap p.val _)
  map_rel_iff' := by
    intro _ _
    simp only [Equiv.coe_fn_mk, godsilPathTree, List.length_map,
      list_map_prefix_iff_of_injective Subtype.val_injective]

/-- Prepending `u` identifies simple paths in `G \ {u}` from neighbor `v` with non-root simple
paths in `G` from `u` starting `u :: v :: ...`. -/
private theorem isSimplePathFrom_cons_iff {V : Type*}
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {q : List {w : V | w ≠ u}} (hq_head : q.head? = some ⟨v, huv.ne.symm⟩) :
    IsSimplePathFrom G u (u :: q.map Subtype.val) ↔
      IsSimplePathFrom (G.induce {w : V | w ≠ u}) ⟨v, huv.ne.symm⟩ q := by
  rw [isSimplePathFrom_induce_iff]
  have hne : u ∉ q.map Subtype.val := fun h =>
    (List.mem_map.mp h).elim fun w ⟨_, hw⟩ => w.property hw
  have hhead : (q.map Subtype.val).head? = some v := List.head?_map.trans (hq_head ▸ rfl)
  simp only [IsSimplePathFrom, List.head?_cons, List.nodup_cons, List.isChain_cons, Option.mem_def,
    hne, hhead, Option.some.injEq, forall_eq', huv, true_and, not_false_eq_true]

/-- Non-dependent second-vertex selector on `List V` (`v` on `x :: v :: t`, fallback `u`). -/
private def secondVertD {V : Type*} (u : V) (l : List V) : V :=
  (l.drop 1).headD u

/-- Extract the second vertex `v ∈ G.neighborFinset u` of a non-root path in `pathTreeFinset`. -/
private def nonRootSecondVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (p : {p : pathTreeFinset G u | p.val ≠ [u]}) :
    {v : V // v ∈ G.neighborFinset u} :=
  ⟨secondVertD u p.val.val, by
    obtain ⟨v, t, hEq, hadj, _⟩ :=
      isSimplePathFrom_nonRoot_decomp ((mem_pathTreeFinset_iff G u _).mp p.val.property) p.property
    simpa [secondVertD, hEq] using (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩

private theorem nonRootSecondVert_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    ⦃p₁ p₂ : {p : pathTreeFinset G u | p.val ≠ [u]}⦄
    (hadj : ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}).Adj p₁ p₂) :
    nonRootSecondVert G u p₁ = nonRootSecondVert G u p₂ := by
  have hpre {a b : {p : pathTreeFinset G u | p.val ≠ [u]}} (h : a.val.val <+: b.val.val) :
      secondVertD u a.val.val = secondVertD u b.val.val := by
    obtain ⟨_, _, hEq, _, _⟩ :=
      isSimplePathFrom_nonRoot_decomp ((mem_pathTreeFinset_iff G u _).mp a.val.property) a.property
    obtain ⟨r, hr⟩ := h
    simp [← hr, hEq, secondVertD]
  exact Subtype.ext (hadj.elim (fun h => hpre h.right) (fun h => (hpre h.right).symm))

private theorem godsilFiber_tail_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {p : {p : pathTreeFinset G u | p.val ≠ [u]}} {w : V} (hw : w ∈ p.val.val.tail) : w ≠ u := by
  obtain ⟨_, _, hEq, _, hne⟩ :=
    isSimplePathFrom_nonRoot_decomp ((mem_pathTreeFinset_iff G u _).mp p.val.property) p.property
  exact hne w (by simpa [hEq] using hw)

/-- Cast a neighbor `v ∈ G.neighborFinset u` into `{w : V | w ≠ u}`. -/
private abbrev nbNe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (v : {v : V // v ∈ G.neighborFinset u}) : {w : V | w ≠ u} :=
  ⟨v.val, ((SimpleGraph.mem_neighborFinset G u v.val).mp v.property).ne.symm⟩

private theorem godsilFiber_inv_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u})
    (p : {p : {p : pathTreeFinset G u | p.val ≠ [u]} | nonRootSecondVert G u p = v}) :
    p.val.val.val.tail.pmap (fun w hw => (⟨w, hw⟩ : {w : V | w ≠ u}))
        (fun _ hw => godsilFiber_tail_ne hw) ∈
      pathTreeFinset (G.induce {w : V | w ≠ u}) (nbNe v) := by
  have hp := (mem_pathTreeFinset_iff G u _).mp p.val.val.property
  obtain ⟨y, t, hEq, _, _⟩ := isSimplePathFrom_nonRoot_decomp hp p.val.property
  obtain rfl : y = v.val := by
    simpa [nonRootSecondVert, secondVertD, hEq] using congrArg Subtype.val p.property
  refine (mem_pathTreeFinset_iff _ _ _).mpr (isSimplePathFrom_induce_iff.mpr ?_)
  rw [list_map_subtype_pmap, hEq, List.tail_cons]
  exact ⟨rfl, (List.nodup_cons.mp (hEq ▸ hp).right.left).right,
    (List.isChain_cons_cons.mp (hEq ▸ hp).right.right).right⟩

private theorem godsilFiber_to_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u})
    (q : pathTreeFinset (G.induce {w : V | w ≠ u}) (nbNe v)) :
    secondVertD u (u :: q.val.map Subtype.val) = v.val := by
  have hq := (mem_pathTreeFinset_iff _ _ q.val).mp q.property
  obtain ⟨a, t, hq_eq⟩ := List.exists_cons_of_ne_nil hq.ne_nil
  simp [secondVertD, hq_eq, Option.some.inj (hq_eq ▸ hq.left)]

/-- Isomorphism between the `v`-fiber of `(godsilPathTree G u) \ {[u]}` and
`godsilPathTree (G \ {u}) v`. -/
private def godsilFiberIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u}) :
    godsilPathTree (G.induce {w : V | w ≠ u}) (nbNe v) ≃g
      ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}).induce
        {p | nonRootSecondVert G u p = v} where
  toFun q :=
    have huv := (SimpleGraph.mem_neighborFinset G u v.val).mp v.property
    have hq := (mem_pathTreeFinset_iff _ _ q.val).mp q.property
    ⟨⟨⟨u :: q.val.map Subtype.val, (mem_pathTreeFinset_iff G u _).mpr
        ((isSimplePathFrom_cons_iff huv hq.left).mpr hq)⟩,
      fun h => hq.ne_nil (List.map_eq_nil_iff.mp (List.cons.inj h).right)⟩,
      Subtype.ext (godsilFiber_to_snd G u v q)⟩
  invFun p :=
    ⟨p.val.val.val.tail.pmap (fun w hw => ⟨w, hw⟩) (fun _ hw => godsilFiber_tail_ne hw),
      godsilFiber_inv_mem G u v p⟩
  left_inv q := Subtype.ext (list_pmap_subtype_map q.val _)
  right_inv p := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    (congrArg (u :: ·) (list_map_subtype_pmap _ _)).trans
      (List.cons_head?_tail ((mem_pathTreeFinset_iff G u _).mp p.val.val.property).left)
  map_rel_iff' := by
    intro _ _
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, godsilPathTree, List.length_cons,
      List.length_map, List.cons_prefix_cons, Nat.add_right_cancel_iff, true_and,
      list_map_prefix_iff_of_injective Subtype.val_injective]

/-- Deleting the root `[u]` splits `godsilPathTree G u` into
`∏_{v ~ u} matchingPoly T_v(G \ {u})`. -/
private theorem matchingPoly_godsilPathTree_del_root {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Cslib.Ramanujan.matchingPoly
        ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}) =
      ∏ v : {v : V // v ∈ G.neighborFinset u},
        Cslib.Ramanujan.matchingPoly (godsilPathTree (G.induce {w : V | w ≠ u}) (nbNe v)) := by
  rw [matchingPoly_eq_prod_fibers _ (nonRootSecondVert G u) (nonRootSecondVert_closed G u)]
  exact Finset.prod_congr rfl fun v _ =>
    (Cslib.Ramanujan.matchingPoly_congr_iso (godsilFiberIso G u v)).symm

/-- The neighbors of the root `[w₀]` in `godsilPathTree H w₀` are precisely `pathTreeChild H w₀`. -/
private theorem godsilPathTree_neighborFinset_root {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W) :
    (godsilPathTree H w₀).neighborFinset (pathTreeRoot H w₀) =
      (univ : Finset {v : W // v ∈ H.neighborFinset w₀}).image (pathTreeChild H w₀) := by
  ext p
  simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
  refine ⟨fun hadj => hadj.elim (fun ⟨hlen, hpre⟩ => ?_) (fun ⟨hlen, _⟩ =>
      absurd hlen (Nat.ne_of_gt (Nat.succ_lt_succ
        ((mem_pathTreeFinset_iff H w₀ p.val).mp p.property).length_pos))),
    fun ⟨v, hv⟩ => hv ▸ Or.inl ⟨rfl, ⟨[v.val], rfl⟩⟩⟩
  obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
  have hp := (mem_pathTreeFinset_iff H w₀ p.val).mp p.property
  exact ⟨⟨y, (SimpleGraph.mem_neighborFinset H w₀ y).mpr
    (List.isChain_cons_cons.mp (hy ▸ hp.right.right)).left⟩, Subtype.ext hy.symm⟩

private theorem godsil_matchingPoly_del_root_and_child {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W)
    (v₀ : {v : W // v ∈ H.neighborFinset w₀}) :
    let H' := H.induce {v : W | v ≠ w₀}
    let T' (v : {v : W // v ∈ H.neighborFinset w₀}) := godsilPathTree H' (nbNe v)
    let F' (v : {v : W // v ∈ H.neighborFinset w₀}) := (T' v).induce {q | q.val ≠ [nbNe v]}
    Cslib.Ramanujan.matchingPoly
        ((godsilPathTree H w₀).induce {p | p ≠ pathTreeRoot H w₀ ∧ p ≠ pathTreeChild H w₀ v₀}) =
      Cslib.Ramanujan.matchingPoly (F' v₀) *
        ∏ v ∈ (univ : Finset {v : W // v ∈ H.neighborFinset w₀}).erase v₀,
          Cslib.Ramanujan.matchingPoly (T' v) := by
  classical
  intro H' T' F'
  let G_del2 := (godsilPathTree H w₀).induce
    {p | p ≠ pathTreeRoot H w₀ ∧ p ≠ pathTreeChild H w₀ v₀}
  let π₂ (p : {p : pathTreeFinset H w₀ | p ≠ pathTreeRoot H w₀ ∧ p ≠ pathTreeChild H w₀ v₀}) :=
    nonRootSecondVert H w₀ ⟨p.val, fun h => p.property.left (Subtype.ext h)⟩
  rw [matchingPoly_eq_prod_fibers G_del2 π₂ (fun _ _ hadj => nonRootSecondVert_closed H w₀ hadj),
    ← Finset.mul_prod_erase univ _ (mem_univ v₀)]
  have hfiber_iso (v : {v : W // v ∈ H.neighborFinset w₀}) :
      ((godsilPathTree H w₀).induce {p | p.val ≠ [w₀]} |>.induce
          {p | nonRootSecondVert H w₀ p = v}).induce
        {p | p.val.val ≠ pathTreeChild H w₀ v₀} ≃g G_del2.induce {x | π₂ x = v} :=
    { toFun := fun p => ⟨⟨p.val.val.val, mt (congrArg Subtype.val) p.val.val.property, p.property⟩,
        p.val.property⟩
      invFun := fun p => ⟨⟨⟨p.val.val, fun h => p.val.property.left (Subtype.ext h)⟩, p.property⟩,
        p.val.property.right⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  refine congrArg₂ (· * ·) (Cslib.Ramanujan.matchingPoly_congr_iso <|
    (isoInduce (godsilFiberIso H w₀ v₀) fun q => not_congr ⟨fun h => Subtype.ext (by
      change w₀ :: q.val.map Subtype.val = [w₀, v₀.val]
      simp [h]), fun h => List.map_injective_iff.mpr Subtype.val_injective
        (by simpa using (List.cons.inj (congrArg Subtype.val h)).right)⟩).trans
      (hfiber_iso v₀)).symm (Finset.prod_congr rfl fun v hv =>
    (Cslib.Ramanujan.matchingPoly_congr_iso <| ((godsilFiberIso H w₀ v).trans
      { toFun := fun p => ⟨p, fun (h : p.val.val = pathTreeChild H w₀ v₀) =>
          Finset.ne_of_mem_erase hv <| Subtype.ext <|
            (congrArg Subtype.val p.property).symm.trans
              (congrArg (fun z : pathTreeFinset H w₀ => secondVertD w₀ z.val) h)⟩
        invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_rel_iff' := Iff.rfl }).trans (hfiber_iso v)).symm)

/-- Root vertex-deletion recurrence for `matchingPoly (godsilPathTree H w₀)`. -/
private theorem matchingPoly_godsilPathTree_rec {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W) :
    let H' := H.induce {v : W | v ≠ w₀}
    let T' (v : {v : W // v ∈ H.neighborFinset w₀}) := godsilPathTree H' (nbNe v)
    let F' (v : {v : W // v ∈ H.neighborFinset w₀}) := (T' v).induce {q | q.val ≠ [nbNe v]}
    Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) =
      Polynomial.X * Cslib.Ramanujan.matchingPoly
          ((godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) -
        ∑ v₀ : {v : W // v ∈ H.neighborFinset w₀},
          Cslib.Ramanujan.matchingPoly (F' v₀) *
            ∏ v ∈ (univ : Finset {v : W // v ∈ H.neighborFinset w₀}).erase v₀,
              Cslib.Ramanujan.matchingPoly (T' v) := by
  classical
  intro H' T' F'
  let T_0 := godsilPathTree H w₀
  rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum T_0 (pathTreeRoot H w₀),
    Cslib.Ramanujan.matchingPoly_congr_iso (isoInduce (SimpleGraph.Iso.refl (G := T_0))
      (Q := {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) fun _ => not_congr Subtype.ext_iff),
    godsilPathTree_neighborFinset_root H w₀, Finset.sum_image fun _ _ _ _ h =>
      Subtype.ext (List.cons.inj (List.cons.inj (congrArg Subtype.val h)).right).left]
  exact congrArg (Polynomial.X * _ - ·) (Finset.sum_congr rfl fun v₀ _ => by
    simpa only [T_0, T', F', H'] using godsil_matchingPoly_del_root_and_child H w₀ v₀)

/-- Path-tree ratio identity by strong induction on `|W|`. -/
private theorem godsil_matchingPoly_mul_eq_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
      Fintype.card W = n →
      Cslib.Ramanujan.matchingPoly H *
          Cslib.Ramanujan.matchingPoly
            ((godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) =
        Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ w₀}) *
          Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ w₀ hcard
    classical
    let H' := H.induce {v : W | v ≠ w₀}
    rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum H w₀, ← Finset.sum_coe_sort (H.neighborFinset w₀),
      matchingPoly_godsilPathTree_rec H w₀, sub_mul, mul_sub]
    refine congrArg₂ (· - ·) ((mul_assoc _ _ _).trans (mul_left_comm _ _ _)) ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    have hih := ih _ (hcard ▸ Fintype.card_lt_of_injective_not_surjective Subtype.val
      Subtype.val_injective fun hs => (hs w₀).elim fun x hx => x.property hx) H' (nbNe v₀) rfl
    rw [Internal.matchingPoly_induce_del_del H w₀ (nbNe v₀)] at hih
    dsimp only
    rw [matchingPoly_godsilPathTree_del_root H w₀, ← Finset.mul_prod_erase univ _ (mem_univ v₀),
      ← mul_assoc, ← hih, mul_assoc]

private theorem godsil_matchingPoly_dvd_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
      Fintype.card W = n → H.Connected →
      Cslib.Ramanujan.matchingPoly H ∣
        Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ w₀ hcard hconn
    classical
    let H' := H.induce {v : W | v ≠ w₀}
    let T' (v : {v : W // v ∈ H.neighborFinset w₀}) := godsilPathTree H' (nbNe v)
    let : Fintype H'.ConnectedComponent := Fintype.ofFinite H'.ConnectedComponent
    have hex_nb (c : H'.ConnectedComponent) :
        ∃ v : {v : W // v ∈ H.neighborFinset w₀}, H'.connectedComponentMk (nbNe v) = c :=
      c.ind fun z =>
        let ⟨v, hadj, hr⟩ := (hconn w₀ z.val).exists_adj_reachable_after_delete z.property
        ⟨⟨v.val, (SimpleGraph.mem_neighborFinset H w₀ v.val).mpr hadj⟩,
          SimpleGraph.ConnectedComponent.sound hr⟩
    choose rep_nb hrep_cc using hex_nb
    obtain ⟨Q, hQ⟩ : Cslib.Ramanujan.matchingPoly H' ∣
        Cslib.Ramanujan.matchingPoly
          ((godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) := by
      rw [matchingPoly_eq_prod_fibers H' H'.connectedComponentMk
        (fun _ _ hadj => SimpleGraph.ConnectedComponent.sound hadj.reachable),
        matchingPoly_godsilPathTree_del_root H w₀]
      have hdvd_img := Finset.prod_dvd_prod_of_dvd (s := (univ : Finset H'.ConnectedComponent))
        (fun c => Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c}))
        (fun c => Cslib.Ramanujan.matchingPoly (T' (rep_nb c))) fun c _ => by
          have hdvd := ih _ (hcard ▸ Fintype.card_lt_of_injective_not_surjective
            (fun x : {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c} => x.val.val)
            (fun _ _ h => Subtype.ext (Subtype.ext h))
            fun hs => (hs w₀).elim fun x hx => x.val.property hx)
            (H'.induce {x | H'.connectedComponentMk x = c})
            ⟨nbNe (rep_nb c), hrep_cc c⟩ rfl c.connected_toSimpleGraph
          rwa [Cslib.Ramanujan.matchingPoly_congr_iso (godsilPathTreeInduceIso H'
            (fun _ _ hadj hx => (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hx)
            ⟨nbNe (rep_nb c), hrep_cc c⟩)] at hdvd
      rw [← Finset.prod_image (f := fun v : {v : W // v ∈ H.neighborFinset w₀} =>
          Cslib.Ramanujan.matchingPoly (T' v))
        fun c₁ _ c₂ _ h => by rw [← hrep_cc c₁, ← hrep_cc c₂, h]] at hdvd_img
      exact dvd_trans hdvd_img (Finset.prod_dvd_prod_of_subset _ univ _ (subset_univ _))
    have hmul := godsil_matchingPoly_mul_eq_ind (Fintype.card W) H w₀ rfl
    rw [hQ] at hmul
    exact ⟨Q, (mul_left_cancel₀ (Internal.matchingPoly_monic_and_natDegree H').left.ne_zero
      (by rw [mul_left_comm, hmul])).symm⟩

end GodsilDivisibility

/-- Path-tree ratio identity and connected divisibility (Godsil 1981, Section 2). -/
theorem godsil_matchingPoly_mul_eq_and_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Cslib.Ramanujan.matchingPoly G *
        Cslib.Ramanujan.matchingPoly
          ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}) =
      Cslib.Ramanujan.matchingPoly (G.induce {v : V | v ≠ u}) *
        Cslib.Ramanujan.matchingPoly (godsilPathTree G u) ∧
    (G.Connected →
      Cslib.Ramanujan.matchingPoly G ∣ Cslib.Ramanujan.matchingPoly (godsilPathTree G u)) :=
  ⟨godsil_matchingPoly_mul_eq_ind (Fintype.card V) G u rfl,
   godsil_matchingPoly_dvd_ind (Fintype.card V) G u rfl⟩

end Cslib.InterlacingFamilies
