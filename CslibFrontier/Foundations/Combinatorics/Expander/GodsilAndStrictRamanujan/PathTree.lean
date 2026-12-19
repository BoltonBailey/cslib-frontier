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
import Mathlib.Tactic.Ring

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

/-- Inductive characterization of simple `G`-paths starting at `u`. -/
private inductive IsSimplePathFrom {V : Type*} (G : SimpleGraph V) (u : V) : List V → Prop
  | base : IsSimplePathFrom G u [u]
  | snoc {l : List V} {x y : V} :
      IsSimplePathFrom G u l → l.getLast? = some x → G.Adj x y → y ∉ l →
        IsSimplePathFrom G u (l ++ [y])

private theorem IsSimplePathFrom.ne_nil {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l ≠ [] := by
  cases h <;> simp

private theorem IsSimplePathFrom.length_pos {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : 1 ≤ l.length :=
  List.length_pos_iff.mpr h.ne_nil

private theorem IsSimplePathFrom.nodup {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l.Nodup := by
  induction h with
  | base => exact List.nodup_singleton u
  | snoc _ _ _ hnot ih =>
    exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun _ ha _ hb hab =>
      hnot (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩

private theorem IsSimplePathFrom.length_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {l : List V} (h : IsSimplePathFrom G u l) :
    l.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  exact Finset.card_le_univ l.toFinset

private theorem IsSimplePathFrom.head_eq {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l.head? = some u := by
  induction h with
  | base => rfl
  | @snoc l' _ _ hp _ _ _ ih =>
    cases l' with
    | nil => exact absurd rfl hp.ne_nil
    | cons _ _ => simpa using ih

private theorem mem_iterate_extendSimplePaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∀ (k : ℕ) (l : List V),
      l ∈ (extendSimplePaths G)^[k] {[u]} ↔ IsSimplePathFrom G u l ∧ l.length ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro l
    simp only [Function.iterate_zero, id_eq, mem_singleton, zero_add]
    refine ⟨fun h => h ▸ ⟨.base, le_rfl⟩, fun ⟨hp, hlen⟩ => ?_⟩
    cases hp with
    | base => rfl
    | snoc hp' _ _ _ =>
      have := hp'.length_pos
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  | succ k ih =>
    intro l
    rw [Function.iterate_succ_apply', extendSimplePaths, mem_union, mem_biUnion]
    constructor
    · rintro (hmem | ⟨l', hl', hstep⟩)
      · obtain ⟨hp, hlen⟩ := (ih l).mp hmem
        exact ⟨hp, by omega⟩
      · obtain ⟨hp', hlen'⟩ := (ih l').mp hl'
        cases hlast : l'.getLast? with
        | none => simp [hlast] at hstep
        | some x =>
          simp only [hlast, mem_image, mem_filter, mem_univ, true_and] at hstep
          obtain ⟨y, ⟨hadj, hnot⟩, rfl⟩ := hstep
          exact ⟨.snoc hp' hlast hadj hnot, by
            simp only [List.length_append, List.length_singleton]
            omega⟩
    · rintro ⟨hp, hlen⟩
      cases hp with
      | base => exact Or.inl ((ih [u]).mpr ⟨.base, by simp⟩)
      | @snoc l' x y hp' hlast hadj hnot =>
        simp only [List.length_append, List.length_singleton] at hlen
        refine Or.inr ⟨l', (ih l').mpr ⟨hp', by omega⟩, ?_⟩
        simp only [hlast, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨y, ⟨hadj, hnot⟩, rfl⟩

private theorem mem_pathTreeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (l : List V) :
    l ∈ pathTreeFinset G u ↔ IsSimplePathFrom G u l := by
  rw [pathTreeFinset, mem_iterate_extendSimplePaths_iff]
  exact ⟨fun h => h.left, fun h => ⟨h, h.length_le_card.trans (Nat.le_succ _)⟩⟩

private theorem prefix_len_add_one_eq_append {V : Type*} {l₁ l₂ : List V}
    (hlen : l₁.length + 1 = l₂.length) (hpre : l₁ <+: l₂) :
    ∃ y : V, l₂ = l₁ ++ [y] := by
  obtain ⟨t, rfl⟩ := hpre
  simp only [List.length_append] at hlen
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by omega : t.length = 1)
  exact ⟨y, rfl⟩

private theorem isSimplePathFrom_snoc_inv {V : Type*} {G : SimpleGraph V} {u y : V} {l : List V}
    (h : IsSimplePathFrom G u (l ++ [y])) (hl_ne : l ≠ []) :
    ∃ x : V, IsSimplePathFrom G u l ∧ l.getLast? = some x ∧ G.Adj x y ∧ y ∉ l := by
  generalize hEq : l ++ [y] = m at h
  cases h with
  | base =>
    cases l with
    | nil => exact absurd rfl hl_ne
    | cons _ t =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      exact absurd hEq.right (List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil y []))
  | @snoc l' x y' hp' hlast hadj hnot =>
    obtain ⟨rfl, hy_eq⟩ := List.append_inj' hEq rfl
    obtain rfl := List.singleton_inj.mp hy_eq
    exact ⟨x, hp', hlast, hadj, hnot⟩

/-- Non-root simple path decomposes as `l.dropLast ++ [l.getLast _]` with valid parent
`l.dropLast`. -/
private theorem IsSimplePathFrom.dropLast_snoc {V : Type*} {G : SimpleGraph V} {u : V}
    {l : List V} (h : IsSimplePathFrom G u l) (hne : l ≠ [u]) :
    ∃ x : V, IsSimplePathFrom G u l.dropLast ∧ l.dropLast.getLast? = some x ∧
      G.Adj x (l.getLast h.ne_nil) ∧ l.getLast h.ne_nil ∉ l.dropLast := by
  have hdrop_ne : l.dropLast ≠ [] := by
    intro hd
    have hsplit : l = [l.getLast h.ne_nil] := by
      simpa [hd] using (List.dropLast_append_getLast h.ne_nil).symm
    have hh := h.head_eq
    rw [hsplit, List.head?_cons, Option.some.injEq] at hh
    exact hne (hsplit.trans (congrArg (· :: []) hh))
  exact isSimplePathFrom_snoc_inv ((List.dropLast_append_getLast h.ne_nil).symm ▸ h) hdrop_ne

/-- Root vertex `[u]` of `godsilPathTree G u`. -/
private def pathTreeRoot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : pathTreeFinset G u :=
  ⟨[u], (mem_pathTreeFinset_iff G u [u]).mpr .base⟩

/-- Child `[u, v]` of the root in `godsilPathTree G u` for a neighbor `v ∈ G.neighborFinset u`. -/
private def pathTreeChild {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u}) : pathTreeFinset G u :=
  ⟨[u, v.val], (mem_pathTreeFinset_iff G u _).mpr
    (.snoc .base rfl ((SimpleGraph.mem_neighborFinset G u v.val).mp v.property)
      (by simp [((SimpleGraph.mem_neighborFinset G u v.val).mp v.property).ne.symm]))⟩

/-- Parent function on `pathTreeFinset G u`: drops the last vertex of every non-root path. -/
private def pathTreeParent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (p : pathTreeFinset G u) :
    pathTreeFinset G u :=
  if h : p.val = [u] then p
  else ⟨p.val.dropLast, (mem_pathTreeFinset_iff G u _).mpr
    (((mem_pathTreeFinset_iff G u p.val).mp p.property).dropLast_snoc h).choose_spec.1⟩

private theorem godsilPathTree_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (godsilPathTree G u).IsTree := by
  have hfix : pathTreeParent G u (pathTreeRoot G u) = pathTreeRoot G u := by
    simp [pathTreeParent, pathTreeRoot]
  have hrk : ∀ p : pathTreeFinset G u, p ≠ pathTreeRoot G u →
      (pathTreeParent G u p).val.length < p.val.length := fun p hp => by
    have hne : p.val ≠ [u] := fun h => hp (Subtype.ext h)
    have hpos := ((mem_pathTreeFinset_iff G u p.val).mp p.property).length_pos
    simp only [pathTreeParent, dite_eq_right hne, List.length_dropLast]
    omega
  have hdir : ∀ a b : pathTreeFinset G u,
      (a.val.length + 1 = b.val.length ∧ a.val <+: b.val) ↔
        (b ≠ pathTreeRoot G u ∧ pathTreeParent G u b = a) := fun a b => by
    have ha_pos := ((mem_pathTreeFinset_iff G u a.val).mp a.property).length_pos
    constructor
    · rintro ⟨hlen, hpre⟩
      obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
      have hb_ne : b.val ≠ [u] := fun h => by
        have := congrArg List.length h
        simp only [List.length_singleton] at this
        omega
      refine ⟨fun h => hb_ne (congrArg Subtype.val h), Subtype.ext ?_⟩
      rw [pathTreeParent, dite_eq_right hb_ne]
      simp [hy]
    · rintro ⟨hb_ne, rfl⟩
      have hb_val : b.val ≠ [u] := fun h => hb_ne (Subtype.ext h)
      have hb_path := (mem_pathTreeFinset_iff G u b.val).mp b.property
      simp only [pathTreeParent, dite_eq_right hb_val]
      have hsplit := List.dropLast_append_getLast hb_path.ne_nil
      refine ⟨?_, ⟨[b.val.getLast hb_path.ne_nil], hsplit⟩⟩
      simpa only [List.length_append, List.length_singleton] using congrArg List.length hsplit
  have heq : godsilPathTree G u = SimpleGraph.parentGraph (pathTreeParent G u) := by
    ext p q
    rw [SimpleGraph.parentGraph_adj_of_rank (rk := fun x : pathTreeFinset G u => x.val.length)
      hfix hrk]
    change (p.val.length + 1 = q.val.length ∧ p.val <+: q.val) ∨
        (q.val.length + 1 = p.val.length ∧ q.val <+: p.val) ↔ _
    rw [hdir p q, hdir q p, or_comm]
  exact heq ▸
    SimpleGraph.parentGraph_isTree_of_rank (rk := fun x : pathTreeFinset G u => x.val.length)
      hfix hrk

/-- Acyclicity and maximum-degree preservation of `godsilPathTree G u`. -/
theorem godsilPathTree_isAcyclic_and_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    (godsilPathTree G u).IsAcyclic ∧
      ∀ p : pathTreeFinset G u, (godsilPathTree G u).degree p ≤ d := by
  refine ⟨(godsilPathTree_isTree G u).isAcyclic, fun p => ?_⟩
  have hp : IsSimplePathFrom G u p.val := (mem_pathTreeFinset_iff G u p.val).mp p.property
  let lastV (q : pathTreeFinset G u) : V :=
    q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil
  have hchild : ∀ {q : pathTreeFinset G u},
      p.val.length + 1 = q.val.length → p.val <+: q.val →
      q.val = p.val ++ [lastV q] ∧ G.Adj (lastV p) (lastV q) ∧ lastV q ∉ p.val := by
    intro q hlen hpre
    obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
    have hq_path := (mem_pathTreeFinset_iff G u q.val).mp q.property
    have hly : lastV q = y := by simp [lastV, hy]
    obtain ⟨x', _, hlast', hadj, hnot⟩ := isSimplePathFrom_snoc_inv (hy ▸ hq_path) hp.ne_nil
    have hx' : x' = lastV p :=
      Option.some.inj (hlast'.symm.trans (List.getLast?_eq_some_getLast hp.ne_nil))
    exact ⟨hly ▸ hy, hx' ▸ hly.symm ▸ hadj, hly.symm ▸ hnot⟩
  have hpar : ∀ {q : pathTreeFinset G u},
      q.val.length + 1 = p.val.length → q.val <+: p.val →
      q.val = p.val.dropLast ∧ G.Adj (lastV p) (lastV q) ∧ lastV q ∈ p.val := by
    intro q hlen hpre
    obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
    have hq_path := (mem_pathTreeFinset_iff G u q.val).mp q.property
    obtain ⟨w, _, hlast, hadj, _⟩ := isSimplePathFrom_snoc_inv (hy ▸ hp) hq_path.ne_nil
    have hw : w = lastV q :=
      Option.some.inj (hlast.symm.trans (List.getLast?_eq_some_getLast hq_path.ne_nil))
    have hly : lastV p = y := by simp [lastV, hy]
    have hmem : lastV q ∈ p.val :=
      hy ▸ List.mem_append_left [y] (hw ▸ List.mem_of_getLast? hlast)
    exact ⟨by simp [hy], hly ▸ hw ▸ hadj.symm, hmem⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn lastV ?_ ?_).trans
    ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans (hdeg (lastV p)))
  · intro q hq
    rcases (SimpleGraph.mem_neighborFinset _ p q).mp hq with ⟨hl, hp'⟩ | ⟨hl, hp'⟩
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hchild hl hp').2.1
    · exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hpar hl hp').2.1
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases (SimpleGraph.mem_neighborFinset _ p q₁).mp hq₁ with ⟨hl₁, hp₁⟩ | ⟨hl₁, hp₁⟩ <;>
      rcases (SimpleGraph.mem_neighborFinset _ p q₂).mp hq₂ with ⟨hl₂, hp₂⟩ | ⟨hl₂, hp₂⟩
    · exact Subtype.ext ((hchild hl₁ hp₁).1.trans (heq ▸ (hchild hl₂ hp₂).1.symm))
    · exact absurd (heq ▸ (hpar hl₂ hp₂).2.2) (hchild hl₁ hp₁).2.2
    · exact absurd (heq.symm ▸ (hpar hl₁ hp₁).2.2) (hchild hl₂ hp₂).2.2
    · exact Subtype.ext ((hpar hl₁ hp₁).1.trans (hpar hl₂ hp₂).1.symm)

end PathTreeStructure

section MatchingPolyFibers

/-- Pulling back a matching of `G` along an induced-subgraph embedding yields a matching. -/
private theorem filter_map_mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : Set V) [DecidablePred (· ∈ P)]
    {M : Finset (Sym2 V)} (hM : M ∈ Cslib.Ramanujan.matchingsFinset G) :
    (G.induce P).edgeFinset.filter (fun e => Sym2.map Subtype.val e ∈ M) ∈
      Cslib.Ramanujan.matchingsFinset (G.induce P) := by
  obtain ⟨_, hdisj⟩ := (Cslib.Ramanujan.mem_matchingsFinset G).mp hM
  refine (Cslib.Ramanujan.mem_matchingsFinset (G.induce P)).mpr ⟨filter_subset _ _, ?_⟩
  intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
  exact hdisj _ (mem_filter.mp he₁).2 _ (mem_filter.mp he₂).2
    (fun h => hne (Sym2.map.injective Subtype.val_injective h)) w.val
    ⟨Sym2.mem_map.mpr ⟨_, hw1, rfl⟩, Sym2.mem_map.mpr ⟨_, hw2, rfl⟩⟩

/-- Disjointness of edges lifted from distinct fibers of `π` and union of fiber matchings. -/
private theorem biUnion_fiber_matchings {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ι)
    (g : (i : ι) → {M // M ∈ Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i})}) :
    (univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)) ∈
      Cslib.Ramanujan.matchingsFinset G ∧
    (univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)).card =
      ∑ i : ι, (g i).val.card := by
  classical
  have hmem_pi : ∀ {i : ι} {e : Sym2 {x : V | π x = i}} {w : V},
      w ∈ Sym2.map Subtype.val e → π w = i := fun hw => by
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hw
    exact x.property
  have hdisj_v : ∀ {i j : ι}, i ≠ j → ∀ (e₁ : Sym2 {x : V | π x = i})
      (e₂ : Sym2 {x : V | π x = j}) (w : V),
      ¬ (w ∈ Sym2.map Subtype.val e₁ ∧ w ∈ Sym2.map Subtype.val e₂) := fun hij _ _ _ ⟨h1, h2⟩ =>
    hij ((hmem_pi h1).symm.trans (hmem_pi h2))
  have hf : ∀ i : ι, (g i).val.image (Sym2.map Subtype.val) ∈ Cslib.Ramanujan.matchingsFinset G :=
    fun i => Cslib.Ramanujan.image_map_mem_matchingsFinset Subtype.val Subtype.val_injective
      (G₂ := G) (fun h => h) (g i).property
  have hpw : Set.PairwiseDisjoint (Set.univ : Set ι)
      (fun i : ι => (g i).val.image (Sym2.map Subtype.val)) := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun e he₁ he₂ => by
      obtain ⟨e₁, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨e₂, _, h12⟩ := mem_image.mp he₂
      exact Sym2.ind (fun x y h => hdisj_v hij s(x, y) e₂ x.val
        ⟨Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩,
         h ▸ Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩⟩) e₁ h12
  refine ⟨(Cslib.Ramanujan.mem_matchingsFinset G).mpr ⟨Finset.biUnion_subset.mpr fun i _ =>
      ((Cslib.Ramanujan.mem_matchingsFinset G).mp (hf i)).1, ?_⟩, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne w hw
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he₁
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he₂
    by_cases hij : i = j
    · subst hij
      exact ((Cslib.Ramanujan.mem_matchingsFinset G).mp (hf i)).2 _ hi _ hj hne w hw
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := mem_image.mp hj
      exact hdisj_v hij a b w hw
  · rw [Finset.card_biUnion (fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij)]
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
  have hrhs : ∏ i : ι, Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x = i}) =
      ∑ g : (i : ι) → {M // M ∈ Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i})},
        ∏ i : ι, (-1 : ℝ) ^ (g i).val.card •
          Polynomial.X ^ (Fintype.card {x : V | π x = i} - 2 * (g i).val.card) :=
    (Finset.prod_congr rfl fun i _ =>
      (Finset.sum_coe_sort (Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i}))
        fun M => (-1 : ℝ) ^ M.card •
          Polynomial.X ^ (Fintype.card {x : V | π x = i} - 2 * M.card)).symm).trans
      (Fintype.prod_sum _)
  rw [hrhs, Cslib.Ramanujan.matchingPoly]
  let toM (g : (i : ι) →
      {M // M ∈ Cslib.Ramanujan.matchingsFinset (G.induce {x : V | π x = i})}) : Finset (Sym2 V) :=
    univ.biUnion fun i : ι => (g i).val.image (Sym2.map Subtype.val)
  refine (Finset.sum_bij (fun g _ => toM g)
    (fun g _ => (biUnion_fiber_matchings G π g).1) ?_ ?_ ?_).symm
  · intro g₁ _ g₂ _ heq
    funext i
    refine Subtype.ext (Finset.ext fun e => ?_)
    have hmem : ∀ g, Sym2.map Subtype.val e ∈ toM g ↔ e ∈ (g i).val := fun g => by
      simp only [toM, mem_biUnion, mem_univ, true_and, mem_image]
      refine ⟨fun ⟨j, e', he', h12⟩ => ?_, fun he => ⟨i, e, he, rfl⟩⟩
      have hij : j = i := by
        induction e' using Sym2.ind with
        | _ x _ =>
          have hx : x.val ∈ Sym2.map Subtype.val e :=
            h12 ▸ Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩
          obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hx
          exact x.property.symm.trans (hy.symm ▸ y.property)
      subst hij
      exact Sym2.map.injective Subtype.val_injective h12 ▸ he'
    rw [← hmem g₁, heq, hmem g₂]
  · intro M hM
    refine ⟨fun i => ⟨(G.induce {x : V | π x = i}).edgeFinset.filter
        (fun e => Sym2.map Subtype.val e ∈ M), filter_map_mem_matchingsFinset _ hM⟩,
      mem_univ _, Finset.ext fun e => ?_⟩
    simp only [toM, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
    refine ⟨fun ⟨_, _, ⟨_, hm⟩, heq⟩ => heq ▸ hm, fun heM => ?_⟩
    have hadj := G.mem_edgeFinset.mp (((Cslib.Ramanujan.mem_matchingsFinset G).mp hM).1 heM)
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨π x, s(⟨x, rfl⟩, ⟨y, (hclosed hadj).symm⟩),
        ⟨SimpleGraph.mem_edgeFinset.mpr hadj, heM⟩, rfl⟩
  · intro g _
    simp only [Polynomial.smul_eq_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum,
      Finset.sum_tsub_distrib _
        (fun i _ => Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset (g i).property),
      ← Finset.mul_sum, ← hcard_V, (biUnion_fiber_matchings G π g).2]

end MatchingPolyFibers

section GodsilDivisibility

private theorem isSimplePathFrom_cons_cons_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    {t : List V} (h : IsSimplePathFrom G u (u :: v :: t)) :
    G.Adj u v ∧ ∀ w ∈ v :: t, w ≠ u := by
  have hadj : ∀ t : List V, IsSimplePathFrom G u (u :: v :: t) → G.Adj u v := fun t => by
    induction t using List.reverseRecOn with
    | nil =>
      intro h0
      obtain ⟨x, _, hlast, hadj, _⟩ := isSimplePathFrom_snoc_inv (l := [u]) h0 (by simp)
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rwa [← hlast] at hadj
    | append_singleton t' z ih =>
      intro h0
      obtain ⟨_, hp', _, _, _⟩ :=
        isSimplePathFrom_snoc_inv (l := u :: v :: t') (by simpa using h0) (by simp)
      exact ih hp'
  exact ⟨hadj t h, fun _ hw hwu => (List.nodup_cons.mp h.nodup).1 (hwu ▸ hw)⟩

/-- Any non-root simple path `l` starting at `u` splits as `u :: v :: t` with `G.Adj u v` and
`u ∉ v :: t`. -/
private theorem isSimplePathFrom_nonRoot_decomp {V : Type*} {G : SimpleGraph V} {u : V}
    {l : List V} (hp : IsSimplePathFrom G u l) (hne : l ≠ [u]) :
    ∃ v t, l = u :: v :: t ∧ G.Adj u v ∧ ∀ w ∈ v :: t, w ≠ u := by
  cases l with
  | nil => exact absurd rfl hp.ne_nil
  | cons x rest =>
    have hh := hp.head_eq
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => exact absurd rfl hne
    | cons v t =>
      obtain ⟨hadj, hne_u⟩ := isSimplePathFrom_cons_cons_adj hp
      exact ⟨v, t, rfl, hadj, hne_u⟩

private theorem list_map_prefix_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (a b : List α) :
    List.map f a <+: List.map f b ↔ a <+: b := by
  refine ⟨fun ⟨t, ht⟩ => ?_, fun h => h.map f⟩
  have h1 : a = b.take a.length := by
    apply List.map_injective_iff.mpr hf
    rw [List.map_take, ← ht]
    conv_rhs => rw [← List.length_map (f := f)]
    exact List.take_left.symm
  exact h1 ▸ List.take_prefix a.length b

private theorem list_pmap_subtype_map {α : Type*} {P : α → Prop} (L : List {x : α // P x})
    (H : ∀ x ∈ L.map Subtype.val, P x) :
    (L.map Subtype.val).pmap (fun x hx => (⟨x, hx⟩ : {x : α // P x})) H = L := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.pmap, Subtype.eta, ih]

private theorem list_map_subtype_pmap {α : Type*} {P : α → Prop} (L : List α)
    (H : ∀ x ∈ L, P x) :
    (L.pmap (fun x hx => (⟨x, hx⟩ : {x : α // P x})) H).map Subtype.val = L := by
  rw [List.map_pmap, List.pmap_eq_map, List.map_id']

private theorem IsSimplePathFrom.mem_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∈ S) {v : S} {q : List V}
    (hq : IsSimplePathFrom G v.val q) : ∀ z ∈ q, z ∈ S := by
  induction hq with
  | base => exact fun _ hz => List.mem_singleton.mp hz ▸ v.property
  | @snoc _ x y _ hlast hadj _ ih =>
    intro z hz
    rcases List.mem_append.mp hz with hzl | hzy
    · exact ih z hzl
    · exact List.mem_singleton.mp hzy ▸ hclosed hadj (ih x (List.mem_of_getLast? hlast))

/-- Simple paths in an induced subgraph `G.induce S` correspond via `List.map Subtype.val` to
simple paths in `G`. -/
private theorem isSimplePathFrom_induce_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {v : S} {q : List S} :
    IsSimplePathFrom (G.induce S) v q ↔ IsSimplePathFrom G v.val (q.map Subtype.val) := by
  constructor
  · intro hq
    induction hq with
    | base => exact .base
    | @snoc l' x y _ hlast hadj hnot ih =>
      rw [List.map_append, List.map_singleton]
      exact .snoc ih ((List.getLast?_map ..).trans (hlast ▸ rfl)) hadj fun h =>
        let ⟨_, hz, hv⟩ := List.mem_map.mp h
        hnot (Subtype.ext hv ▸ hz)
  · intro hq
    induction q using List.reverseRecOn with
    | nil => exact absurd rfl hq.ne_nil
    | append_singleton q' z ih =>
      by_cases hq'0 : q' = []
      · subst hq'0
        have hh := hq.head_eq
        simp only [List.nil_append, List.map_singleton, List.head?_cons, Option.some.injEq] at hh
        exact Subtype.ext hh ▸ .base
      · rw [List.map_append, List.map_singleton] at hq
        obtain ⟨x, hq', hlast_m, hadj_xz, hnot_m⟩ :=
          isSimplePathFrom_snoc_inv hq (mt List.map_eq_nil_iff.mp hq'0)
        rw [List.getLast?_map] at hlast_m
        obtain ⟨x', hx'_last, rfl⟩ := Option.map_eq_some_iff.mp hlast_m
        exact .snoc (ih hq') hx'_last hadj_xz fun hz => hnot_m (List.mem_map_of_mem hz)

/-- For an edge-closed subset `S ⊆ V`, the path tree rooted at `v ∈ S` in `G.induce S` is
isomorphic to the path tree rooted at `v` in `G`. -/
private def godsilPathTreeInduceIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]
    (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∈ S) (v : S) :
    godsilPathTree (G.induce S) v ≃g godsilPathTree G v.val where
  toFun q := ⟨q.val.map Subtype.val, (mem_pathTreeFinset_iff G _ _).mpr
    (isSimplePathFrom_induce_iff.mp ((mem_pathTreeFinset_iff _ _ _).mp q.property))⟩
  invFun p := ⟨p.val.pmap (fun z hz => ⟨z, hz⟩)
      (((mem_pathTreeFinset_iff G _ _).mp p.property).mem_of_closed hclosed),
    (mem_pathTreeFinset_iff _ _ _).mpr (isSimplePathFrom_induce_iff.mpr
      ((list_map_subtype_pmap p.val _).symm ▸ (mem_pathTreeFinset_iff G _ _).mp p.property))⟩
  left_inv q := Subtype.ext (list_pmap_subtype_map q.val _)
  right_inv p := Subtype.ext (list_map_subtype_pmap p.val _)
  map_rel_iff' {q₁ q₂} := by
    change (godsilPathTree G v.val).Adj ⟨q₁.val.map Subtype.val, _⟩
        ⟨q₂.val.map Subtype.val, _⟩ ↔ (godsilPathTree (G.induce S) v).Adj q₁ q₂
    dsimp only [godsilPathTree]
    rw [List.length_map, List.length_map,
      list_map_prefix_iff_of_injective Subtype.val_injective,
      list_map_prefix_iff_of_injective Subtype.val_injective]

private theorem getLast?_cons_map_eq {α β : Type*} (u : β) (f : α → β) {l : List α} (hl : l ≠ []) :
    (u :: l.map f).getLast? = (l.getLast?).map f := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map]

/-- Prepending `u` identifies simple paths in `G \ {u}` from neighbor `v` with non-root simple
paths in `G` from `u` starting `u :: v :: ...`. -/
private theorem isSimplePathFrom_cons_iff {V : Type*}
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {q : List {w : V | w ≠ u}} (hq_head : q.head? = some ⟨v, huv.ne.symm⟩) :
    IsSimplePathFrom G u (u :: q.map Subtype.val) ↔
      IsSimplePathFrom (G.induce {w : V | w ≠ u}) ⟨v, huv.ne.symm⟩ q := by
  constructor
  · intro hp
    induction q using List.reverseRecOn with
    | nil => simp at hq_head
    | append_singleton q' z ih =>
      by_cases hq'0 : q' = []
      · subst hq'0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hq_head
        exact hq_head ▸ .base
      · have hq'_head : q'.head? = some ⟨v, huv.ne.symm⟩ := by
          cases q' with
          | nil => exact absurd rfl hq'0
          | cons _ _ => simpa using hq_head
        have hsnoc : IsSimplePathFrom G u ((u :: q'.map Subtype.val) ++ [z.val]) := by
          simpa only [List.map_append, List.map_singleton, List.cons_append] using hp
        obtain ⟨x, hp', hlast_u, hadj_xz, hnot_z⟩ := isSimplePathFrom_snoc_inv hsnoc (by simp)
        rw [getLast?_cons_map_eq u Subtype.val hq'0] at hlast_u
        obtain ⟨x', hx'_last, rfl⟩ := Option.map_eq_some_iff.mp hlast_u
        exact .snoc (ih hq'_head hp') hx'_last hadj_xz
          fun hz => hnot_z (List.mem_cons_of_mem u (List.mem_map_of_mem hz))
  · intro hq
    induction hq with
    | base =>
      exact .snoc .base rfl huv (by simp [huv.ne.symm])
    | @snoc l' x y hq' hlast hadj hnot ih =>
      rw [List.map_append, List.map_singleton, ← List.cons_append]
      refine .snoc (ih hq'.head_eq)
        ((getLast?_cons_map_eq u Subtype.val hq'.ne_nil).trans (hlast ▸ rfl)) hadj (by
          simp only [List.mem_cons, List.mem_map, not_or]
          exact ⟨y.property, fun ⟨z, hz, hv⟩ => hnot (Subtype.ext hv ▸ hz)⟩)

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
  have hlen2 : ∀ p : {p : pathTreeFinset G u | p.val ≠ [u]}, 2 ≤ p.val.val.length := fun p => by
    obtain ⟨_, _, hEq, _, _⟩ :=
      isSimplePathFrom_nonRoot_decomp ((mem_pathTreeFinset_iff G u _).mp p.val.property) p.property
    simp [hEq]
  have hpre_eq : ∀ {a b : List V}, 2 ≤ a.length → a <+: b → secondVertD u a = secondVertD u b := by
    rintro (_ | ⟨x, _ | ⟨y, t⟩⟩) b hlen ⟨r, hr⟩
    · simp at hlen
    · simp at hlen
    · exact hr ▸ rfl
  ext1
  change secondVertD u p₁.val.val = secondVertD u p₂.val.val
  rcases hadj with ⟨_, hpre⟩ | ⟨_, hpre⟩
  · exact hpre_eq (hlen2 p₁) hpre
  · exact (hpre_eq (hlen2 p₂) hpre).symm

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
  have huv := (SimpleGraph.mem_neighborFinset G u v.val).mp v.property
  have hp := (mem_pathTreeFinset_iff G u _).mp p.val.val.property
  obtain ⟨y, t, hEq, _, _⟩ := isSimplePathFrom_nonRoot_decomp hp p.val.property
  have hyv : y = v.val := by
    have := congrArg Subtype.val p.property
    simpa [nonRootSecondVert, secondVertD, hEq] using this
  subst hyv
  let ql : List {w : V | w ≠ u} :=
    p.val.val.val.tail.pmap (fun w hw => ⟨w, hw⟩) (fun _ hw => godsilFiber_tail_ne hw)
  have hmap_q : ql.map Subtype.val = v.val :: t := by
    rw [list_map_subtype_pmap, hEq, List.tail_cons]
  have hhead_q : ql.head? = some (nbNe v) := by
    have h1 := congrArg List.head? hmap_q
    cases hql : ql with
    | nil => simp [hql] at hmap_q
    | cons a _ =>
      rw [hql] at h1
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h1
      exact congrArg some (Subtype.ext h1)
  exact (mem_pathTreeFinset_iff _ _ _).mpr
    ((isSimplePathFrom_cons_iff huv hhead_q).mp (hmap_q.symm ▸ hEq ▸ hp))

private theorem godsilFiber_to_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u})
    (q : pathTreeFinset (G.induce {w : V | w ≠ u}) (nbNe v)) :
    secondVertD u (u :: q.val.map Subtype.val) = v.val := by
  have hq := (mem_pathTreeFinset_iff _ _ q.val).mp q.property
  obtain ⟨a, t, hq_eq⟩ := List.exists_cons_of_ne_nil hq.ne_nil
  have hh := hq.head_eq
  rw [hq_eq, List.head?_cons, Option.some.injEq] at hh
  rw [hq_eq, hh]
  rfl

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
        ((isSimplePathFrom_cons_iff huv hq.head_eq).mpr hq)⟩,
      fun h => hq.ne_nil (List.map_eq_nil_iff.mp (List.cons.inj h).2)⟩,
      Subtype.ext (godsilFiber_to_snd G u v q)⟩
  invFun p :=
    ⟨p.val.val.val.tail.pmap (fun w hw => ⟨w, hw⟩) (fun _ hw => godsilFiber_tail_ne hw),
      godsilFiber_inv_mem G u v p⟩
  left_inv q := Subtype.ext (list_pmap_subtype_map q.val _)
  right_inv p := Subtype.ext (Subtype.ext (Subtype.ext (by
    dsimp only
    rw [list_map_subtype_pmap]
    obtain ⟨_, _, hEq, _, _⟩ := isSimplePathFrom_nonRoot_decomp
      ((mem_pathTreeFinset_iff G u _).mp p.val.val.property) p.val.property
    simp [hEq])))
  map_rel_iff' {q₁ q₂} := by
    change (godsilPathTree G u).Adj ⟨u :: q₁.val.map Subtype.val, _⟩
        ⟨u :: q₂.val.map Subtype.val, _⟩ ↔ (godsilPathTree _ _).Adj q₁ q₂
    dsimp only [godsilPathTree]
    rw [List.length_cons, List.length_cons, List.length_map, List.length_map,
      List.cons_prefix_cons, List.cons_prefix_cons,
      list_map_prefix_iff_of_injective Subtype.val_injective,
      list_map_prefix_iff_of_injective Subtype.val_injective]
    simp only [Nat.add_right_cancel_iff, true_and]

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
  refine ⟨fun hadj => ?_, fun ⟨v, hv⟩ => hv ▸ Or.inl ⟨rfl, ⟨[v.val], rfl⟩⟩⟩
  rcases hadj with ⟨hlen, hpre⟩ | ⟨hlen, _⟩
  · obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
    have hp_path := (mem_pathTreeFinset_iff H w₀ p.val).mp p.property
    dsimp only [pathTreeRoot] at hy
    obtain ⟨x, _, hlast, hadj_xy, _⟩ := isSimplePathFrom_snoc_inv (hy ▸ hp_path) (by simp)
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact ⟨⟨y, (SimpleGraph.mem_neighborFinset H w₀ y).mpr (hlast ▸ hadj_xy)⟩, Subtype.ext hy.symm⟩
  · have := ((mem_pathTreeFinset_iff H w₀ p.val).mp p.property).length_pos
    have : (pathTreeRoot H w₀).val.length = 1 := rfl
    omega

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
  let N_0 := {v : W // v ∈ H.neighborFinset w₀}
  let G_del2 := (godsilPathTree H w₀).induce
    {p | p ≠ pathTreeRoot H w₀ ∧ p ≠ pathTreeChild H w₀ v₀}
  let π₂ (p : {p : pathTreeFinset H w₀ | p ≠ pathTreeRoot H w₀ ∧ p ≠ pathTreeChild H w₀ v₀}) :
      N_0 := nonRootSecondVert H w₀ ⟨p.val, fun h => p.property.1 (Subtype.ext h)⟩
  rw [matchingPoly_eq_prod_fibers G_del2 π₂ (fun _ _ hadj => nonRootSecondVert_closed H w₀ hadj),
    ← Finset.mul_prod_erase univ _ (mem_univ v₀)]
  have hfiber_iso (v : N_0) :
      ((godsilPathTree H w₀).induce {p | p.val ≠ [w₀]} |>.induce
          {p | nonRootSecondVert H w₀ p = v}).induce
        {p | p.val.val ≠ pathTreeChild H w₀ v₀} ≃g G_del2.induce {x | π₂ x = v} :=
    { toFun := fun p => ⟨⟨p.val.val.val,
        fun h => p.val.val.property (congrArg Subtype.val h), p.property⟩, p.val.property⟩
      invFun := fun p => ⟨⟨⟨p.val.val, fun h => p.val.property.1 (Subtype.ext h)⟩, p.property⟩,
        p.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hfirst : Cslib.Ramanujan.matchingPoly (G_del2.induce {x | π₂ x = v₀}) =
      Cslib.Ramanujan.matchingPoly (F' v₀) := by
    symm
    refine Cslib.Ramanujan.matchingPoly_congr_iso ((isoInduce (godsilFiberIso H w₀ v₀)
      (P := {q | q.val ≠ [nbNe v₀]}) (Q := {p | p.val.val ≠ pathTreeChild H w₀ v₀}) fun q =>
        not_congr ⟨fun h => Subtype.ext (by
          change w₀ :: q.val.map Subtype.val = [w₀, v₀.val]
          simp [h]),
         fun h => List.map_injective_iff.mpr Subtype.val_injective
          (by simpa using (List.cons.inj (congrArg Subtype.val h)).2)⟩).trans (hfiber_iso v₀))
  have hrest : ∀ v ∈ (univ : Finset N_0).erase v₀,
      Cslib.Ramanujan.matchingPoly (G_del2.induce {x | π₂ x = v}) =
        Cslib.Ramanujan.matchingPoly (T' v) := fun v hv => by
    symm
    have hp_ne : ∀ p : {p : {p : pathTreeFinset H w₀ | p.val ≠ [w₀]} |
        nonRootSecondVert H w₀ p = v}, p.val.val ≠ pathTreeChild H w₀ v₀ := fun p h =>
      Finset.ne_of_mem_erase hv (Subtype.ext
        ((congrArg Subtype.val p.property).symm.trans
          (congrArg (fun z : pathTreeFinset H w₀ => secondVertD w₀ z.val) h)))
    refine Cslib.Ramanujan.matchingPoly_congr_iso
      (((godsilFiberIso H w₀ v).trans
        { toFun := fun p => ⟨p, hp_ne p⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }).trans (hfiber_iso v))
  rw [hfirst, Finset.prod_congr rfl hrest]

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
  have hT0_del1 : Cslib.Ramanujan.matchingPoly (T_0.induce {p | p ≠ pathTreeRoot H w₀}) =
      Cslib.Ramanujan.matchingPoly (T_0.induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) :=
    Cslib.Ramanujan.matchingPoly_congr_iso
      (isoInduce SimpleGraph.Iso.refl fun _ => not_congr Subtype.ext_iff)
  rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum T_0 (pathTreeRoot H w₀), hT0_del1,
    godsilPathTree_neighborFinset_root H w₀, Finset.sum_image (fun a _ b _ h =>
      Subtype.ext (List.cons.inj (List.cons.inj (congrArg Subtype.val h)).2).1)]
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
    let F_0 := (godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}
    let N_0 := {v : W // v ∈ H.neighborFinset w₀}
    let T' (v : N_0) := godsilPathTree H' (nbNe v)
    let F' (v : N_0) := (T' v).induce {q | q.val ≠ [nbNe v]}
    have hF0_prod : Cslib.Ramanujan.matchingPoly F_0 =
        ∏ v : N_0, Cslib.Ramanujan.matchingPoly (T' v) :=
      matchingPoly_godsilPathTree_del_root H w₀
    have hH_rec : Cslib.Ramanujan.matchingPoly H =
        Polynomial.X * Cslib.Ramanujan.matchingPoly H' -
        ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ v₀.val}) := by
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum H w₀]
      exact congrArg (Polynomial.X * Cslib.Ramanujan.matchingPoly H' - ·)
        (Finset.sum_coe_sort (H.neighborFinset w₀)
          (fun x => Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ x}))).symm
    have hcard_H' : Fintype.card {v : W | v ≠ w₀} < n := by
      change Fintype.card {v : W // ¬ v = w₀} < n
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
      omega
    have hsum_mul :
        (∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ v₀.val})) *
          Cslib.Ramanujan.matchingPoly F_0 =
        Cslib.Ramanujan.matchingPoly H' *
          ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (F' v₀) *
            ∏ v ∈ (univ : Finset N_0).erase v₀, Cslib.Ramanujan.matchingPoly (T' v) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      have hih := ih _ hcard_H' H' (nbNe v₀) rfl
      rw [Internal.matchingPoly_induce_del_del H w₀ (nbNe v₀)] at hih
      change _ = Cslib.Ramanujan.matchingPoly H' * (Cslib.Ramanujan.matchingPoly (F' v₀) * _)
      rw [← mul_assoc, hih, hF0_prod, ← Finset.mul_prod_erase univ _ (mem_univ v₀)]
      ring
    rw [hH_rec, matchingPoly_godsilPathTree_rec H w₀, sub_mul, mul_sub, hsum_mul]
    ring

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
    let N_0 := {v : W // v ∈ H.neighborFinset w₀}
    let T' (v : N_0) := godsilPathTree H' (nbNe v)
    let : Fintype H'.ConnectedComponent := Fintype.ofFinite H'.ConnectedComponent
    have hex_nb : ∀ c : H'.ConnectedComponent, ∃ v : N_0, H'.connectedComponentMk (nbNe v) = c := by
      intro c
      obtain ⟨z, rfl⟩ := c.exists_rep
      obtain ⟨v, hadj, hreach⟩ := (hconn w₀ z.val).exists_adj_reachable_after_delete z.property
      exact ⟨⟨v.val, (SimpleGraph.mem_neighborFinset H w₀ v.val).mpr hadj⟩,
        SimpleGraph.ConnectedComponent.sound hreach⟩
    choose rep_nb hrep_cc using hex_nb
    have hrep_inj : Function.Injective rep_nb := fun c₁ c₂ h => by
      rw [← hrep_cc c₁, ← hrep_cc c₂, h]
    have hcc_dvd : ∀ c : H'.ConnectedComponent,
        Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c}) ∣
          Cslib.Ramanujan.matchingPoly (T' (rep_nb c)) := fun c => by
      have hHc_card : Fintype.card {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective (fun x => x.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext h))
          fun hsurj => by
            obtain ⟨x, hx⟩ := hsurj w₀
            exact x.val.property hx
      have hdvd_c := ih _ hHc_card (H'.induce {x | H'.connectedComponentMk x = c})
        ⟨nbNe (rep_nb c), hrep_cc c⟩ rfl c.connected_toSimpleGraph
      have hiso := godsilPathTreeInduceIso H'
        (S := {x | H'.connectedComponentMk x = c})
        (fun _ _ hadj hx => (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hx)
        ⟨nbNe (rep_nb c), hrep_cc c⟩
      rwa [Cslib.Ramanujan.matchingPoly_congr_iso hiso] at hdvd_c
    have hH'_dvd_F0 : Cslib.Ramanujan.matchingPoly H' ∣
        Cslib.Ramanujan.matchingPoly
          ((godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) := by
      rw [matchingPoly_eq_prod_fibers H' H'.connectedComponentMk
        (fun _ _ hadj => SimpleGraph.ConnectedComponent.sound hadj.reachable),
        matchingPoly_godsilPathTree_del_root H w₀]
      have hdvd_img := Finset.prod_dvd_prod_of_dvd (s := (univ : Finset H'.ConnectedComponent))
        (fun c => Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c}))
        (fun c => Cslib.Ramanujan.matchingPoly (T' (rep_nb c))) fun c _ => hcc_dvd c
      rw [← Finset.prod_image (f := fun v : N_0 => Cslib.Ramanujan.matchingPoly (T' v))
        fun _ _ _ _ h => hrep_inj h] at hdvd_img
      exact dvd_trans hdvd_img (Finset.prod_dvd_prod_of_subset _ univ _ (subset_univ _))
    obtain ⟨Q, hQ⟩ := hH'_dvd_F0
    have hmul := godsil_matchingPoly_mul_eq_ind (Fintype.card W) H w₀ rfl
    rw [hQ] at hmul
    refine ⟨Q, (mul_left_cancel₀ (Internal.matchingPoly_monic_and_natDegree H').1.ne_zero ?_).symm⟩
    calc Cslib.Ramanujan.matchingPoly H' * (Cslib.Ramanujan.matchingPoly H * Q)
        = Cslib.Ramanujan.matchingPoly H * (Cslib.Ramanujan.matchingPoly H' * Q) := by ring
      _ = Cslib.Ramanujan.matchingPoly H' * Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) :=
        hmul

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
