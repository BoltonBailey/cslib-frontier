/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.List.GetD

/-!
# Prüfer's (1918) Constructive Bijection for Labelled Trees

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
constructive formalization of Prüfer's bijection between labelled trees on `Fin (n + 2)` and
Prüfer codes `Fin n → Fin (n + 2)`, together with the exact degree-frequency law
`deg_T(v) = #{j : Fin n | pruferEquiv n T j = v} + 1`.

## Main definitions

* `pruferDecodeEdges`: recursive edge-set decoder from a live vertex set and code suffix.
* `pruferDecode`: computable decoder mapping a Prüfer code `Fin n → Fin (n + 2)` to a simple graph.
* `pruferEncodeList`, `pruferEncode`: computable encoder iteratively peeling the minimum-label leaf.
* `pruferEquiv`: explicit equivalence
  `{T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2))`.

## Main results

* `isTree_pruferDecode`: every decoded graph `pruferDecode n c` is a tree.
* `degree_pruferDecode`: vertex `v` in `pruferDecode n c` has degree `#{j | c j = v} + 1`.
* `pruferEncode_pruferDecode`, `pruferDecode_pruferEncode`: two-sided round-trip identities.
* `pruferEquiv_apply`, `pruferEquiv_symm_apply`: agreement of `pruferEquiv` with the computable
  encoder/decoder.
* `degree_eq_count_pruferEquiv_add_one`: Prüfer degree-frequency law for arbitrary labelled trees.

## Implementation notes

Inductive invariants are stated on a `Prop`-valued `structure IsTreeOn alive H` recording that `H`
is a tree supported on a live vertex subset `alive ⊆ Fin (n + 2)`. Defining the auxiliary
`pruferDecodeGraph` with the same decidable adjacency predicate as `pruferDecode` makes the
full-vertex specialization definitional (`rfl`), and the reusable pendant-leaf degree update lemma
`degree_sup_edge_leaf` serves the base case, the decoding induction, and the encoding induction.

## References

* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
* [A. Cayley, *A theorem on trees*][Cayley1889].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

/-- Recursive Prüfer edge-set decoder on a live vertex set `alive : Finset (Fin (n + 2))` and code
suffix `List (Fin (n + 2))`: repeatedly joins the smallest element of `alive` absent from
`p :: rest` to `p`, finishing with the single edge between the last two live vertices. -/
@[expose] def pruferDecodeEdges {n : ℕ} (alive : Finset (Fin (n + 2))) :
    List (Fin (n + 2)) → Finset (Sym2 (Fin (n + 2)))
  | [] =>
    if h : alive.Nonempty then {s(alive.min' h, alive.max' h)} else ∅
  | p :: rest =>
    let leaves := alive.filter fun v => v ∉ p :: rest
    if h : leaves.Nonempty then
      insert s(leaves.min' h, p) (pruferDecodeEdges (alive.erase (leaves.min' h)) rest)
    else ∅

/-- Computable Prüfer decoder mapping a code `c : Fin n → Fin (n + 2)` to a simple graph on
`Fin (n + 2)`. -/
@[expose] def pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) : SimpleGraph (Fin (n + 2)) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by simpa only [Sym2.eq_swap] using h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `pruferDecode n c`. -/
instance instDecidableRelPruferDecodeAdj (n : ℕ) (c : Fin n → Fin (n + 2)) :
    DecidableRel (pruferDecode n c).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)))

/-- Computable Prüfer encoder on a decidable adjacency relation on `Fin (n + 2)`: iteratively
deletes the minimum-label degree-`1` live vertex and records its unique live neighbor. -/
@[expose] def pruferEncodeList {n : ℕ} (adj : Fin (n + 2) → Fin (n + 2) → Bool) :
    ℕ → Finset (Fin (n + 2)) → List (Fin (n + 2))
  | 0, _ => []
  | k + 1, alive =>
    let deg1 := alive.filter fun v => (alive.filter fun w => adj v w = true).card = 1
    if h1 : deg1.Nonempty then
      let leaf := deg1.min' h1
      let nbrs := alive.filter fun w => adj leaf w = true
      if h2 : nbrs.Nonempty then
        nbrs.min' h2 :: pruferEncodeList adj k (alive.erase leaf)
      else []
    else []

/-- Computable Prüfer code `Fin n → Fin (n + 2)` of a decidable graph on `Fin (n + 2)`. -/
@[expose] def pruferEncode (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (j : Fin n) : Fin (n + 2) :=
  (pruferEncodeList (fun u w => decide (G.Adj u w)) n Finset.univ).getD j.val 0

/-! #### Private helpers for Prüfer's constructive bijection -/

private structure IsTreeOn {N : ℕ} (alive : Finset (Fin N)) (H : SimpleGraph (Fin N)) : Prop where
  adj_mem : ∀ u w : Fin N, H.Adj u w → u ∈ alive ∧ w ∈ alive
  nonempty : alive.Nonempty
  connected_on : ∀ u ∈ alive, ∀ w ∈ alive, H.Reachable u w
  isAcyclic : H.IsAcyclic

private def pruferDecodeGraph {n : ℕ} (alive : Finset (Fin (n + 2)))
    (L : List (Fin (n + 2))) : SimpleGraph (Fin (n + 2)) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges alive L
  symm := ⟨fun _ _ h => ⟨h.left.symm, by simpa only [Sym2.eq_swap] using h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private instance instDecidableRelPruferDecodeGraphAdj {n : ℕ}
    (alive : Finset (Fin (n + 2))) (L : List (Fin (n + 2))) :
    DecidableRel (pruferDecodeGraph alive L).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges alive L))

private def pruferEncodeOn {n : ℕ} (H : SimpleGraph (Fin (n + 2))) [DecidableRel H.Adj]
    (k : ℕ) (alive : Finset (Fin (n + 2))) : List (Fin (n + 2)) :=
  pruferEncodeList (fun u w => decide (H.Adj u w)) k alive

private theorem isTreeOn_univ_iff {n : ℕ} (H : SimpleGraph (Fin (n + 2))) :
    IsTreeOn Finset.univ H ↔ H.IsTree := by
  rw [SimpleGraph.isTree_iff]
  have : Nonempty (Fin (n + 2)) := ⟨0⟩
  exact ⟨fun h => ⟨⟨fun u w => h.connected_on u (Finset.mem_univ u) w (Finset.mem_univ w)⟩,
      h.isAcyclic⟩,
    fun ⟨hconn, hacyc⟩ => ⟨fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ⟨0, Finset.mem_univ 0⟩, fun u _ w _ => hconn u w, hacyc⟩⟩

private theorem live_degree_eq_degree {N : ℕ} {alive : Finset (Fin N)}
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : IsTreeOn alive H) (v : Fin N) :
    (alive.filter fun w => decide (H.Adj v w) = true).card = H.degree v := by
  rw [SimpleGraph.degree]
  congr 1
  ext w
  simp only [Finset.mem_filter, decide_eq_true_eq, SimpleGraph.mem_neighborFinset,
    and_iff_right_iff_imp]
  exact fun hvw => (hH.adj_mem v w hvw).right

private theorem degree_eq_zero_of_notMem {N : ℕ} {alive : Finset (Fin N)}
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : IsTreeOn alive H)
    {v : Fin N} (hv : v ∉ alive) :
    H.degree v = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun w hw => hv (hH.adj_mem v w ((SimpleGraph.mem_neighborFinset ..).mp hw)).left

private theorem degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst hG
  simp only [SimpleGraph.degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset]

private theorem degree_sup_edge_leaf {N : ℕ} {H H₀ : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] [DecidableRel H₀.Adj] {leaf p : Fin N}
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) (hne : leaf ≠ p)
    (hnadj : ∀ w : Fin N, ¬ H₀.Adj leaf w) (v : Fin N) :
    H.degree v = if v = leaf then 1 else if v = p then H₀.degree p + 1 else H₀.degree v := by
  split_ifs with hvl hvp
  · subst hvl
    have hnb : H.neighborFinset v = {p} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hH, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, Finset.mem_singleton]
      grind [hnadj x]
    rw [SimpleGraph.degree, hnb, Finset.card_singleton]
  · subst hvp
    have hnb : H.neighborFinset v = insert leaf (H₀.neighborFinset v) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      grind
    have hnot : leaf ∉ H₀.neighborFinset v := fun h =>
      hnadj v ((SimpleGraph.mem_neighborFinset ..).mp h).symm
    rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hnot, ← SimpleGraph.degree]
  · have hnb : H.neighborFinset v = H₀.neighborFinset v := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      grind
    rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree]

private theorem degree_cons_of_sup_edge {N : ℕ} {alive : Finset (Fin N)}
    {H H₀ : SimpleGraph (Fin N)} [DecidableRel H.Adj] [DecidableRel H₀.Adj]
    {leaf p : Fin N} {rest : List (Fin N)} (hH₀ : IsTreeOn (alive.erase leaf) H₀)
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) (hne : leaf ≠ p) (hnot : leaf ∉ p :: rest)
    (hdeg₀ : ∀ v ∈ alive.erase leaf, H₀.degree v = rest.count v + 1)
    {v : Fin N} (hv : v ∈ alive) :
    H.degree v = (p :: rest).count v + 1 := by
  have hnadj : ∀ w : Fin N, ¬ H₀.Adj leaf w :=
    fun w hw => (Finset.mem_erase.mp (hH₀.adj_mem leaf w hw).1).1 rfl
  rw [degree_sup_edge_leaf hH hne hnadj v]
  split_ifs with hvl hvp
  · subst hvl
    rw [List.count_eq_zero.mpr hnot]
  · subst hvp
    rw [hdeg₀ v (Finset.mem_erase.mpr ⟨hvl, hv⟩), List.count_cons_self]
  · rw [hdeg₀ v (Finset.mem_erase.mpr ⟨hvl, hv⟩), List.count_cons_of_ne (Ne.symm hvp)]

private theorem deg1_eq_notMem_list {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj] {L : List (Fin (n + 2))}
    (hH : IsTreeOn alive H) (hdeg : ∀ v ∈ alive, H.degree v = L.count v + 1) :
    (alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1) =
      alive.filter fun v => v ∉ L := by
  refine Finset.filter_congr fun v hv => ?_
  rw [live_degree_eq_degree hH v, hdeg v hv]
  grind [List.count_eq_zero]

private theorem pruferEncodeList_congr_alive {n : ℕ}
    {adj₁ adj₂ : Fin (n + 2) → Fin (n + 2) → Bool} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))),
      (∀ u ∈ alive, ∀ w ∈ alive, adj₁ u w = adj₂ u w) →
      pruferEncodeList adj₁ k alive = pruferEncodeList adj₂ k alive
  | 0, _, _ => rfl
  | k + 1, alive, h => by
    have hnbr (v : Fin (n + 2)) (hv : v ∈ alive) :
        (alive.filter fun w => adj₁ v w = true) = alive.filter fun w => adj₂ v w = true :=
      Finset.filter_congr fun w hw => by rw [h v hv w hw]
    have hdeg1 : (alive.filter fun v => (alive.filter fun w => adj₁ v w = true).card = 1) =
        alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1 :=
      Finset.filter_congr fun v hv => by rw [hnbr v hv]
    simp only [pruferEncodeList, hdeg1]
    by_cases h1 : (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).Nonempty
    · rw [dite_eq_left h1]
      have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h1)).1
      simp only [hnbr _ hmem]
      split_ifs
      · exact congrArg (_ :: ·) (pruferEncodeList_congr_alive k (alive.erase _) fun u hu w hw =>
          h u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw))
      · rfl
    · rw [dite_eq_right h1, dite_eq_right h1]

private theorem isTreeOn_add_leaf {N : ℕ} {alive : Finset (Fin N)} {leaf p : Fin N}
    {H₀ : SimpleGraph (Fin N)} (hleaf : leaf ∈ alive) (hp : p ∈ alive.erase leaf)
    (hH₀ : IsTreeOn (alive.erase leaf) H₀) :
    IsTreeOn alive (H₀ ⊔ SimpleGraph.edge leaf p) := by
  have ⟨hp_ne, hp_alive⟩ := Finset.mem_erase.mp hp
  have hnadj : ∀ w : Fin N, ¬ H₀.Adj leaf w :=
    fun w hw => (Finset.mem_erase.mp (hH₀.adj_mem leaf w hw).1).1 rfl
  have hnreach : ¬ H₀.Reachable leaf p := fun ⟨walk⟩ => by
    cases walk with
    | nil => exact hp_ne rfl
    | cons hadj _ => exact hnadj _ hadj
  refine ⟨?_, ⟨leaf, hleaf⟩, ?_, hH₀.isAcyclic.sup_edge_of_not_reachable hnreach⟩
  · intro u w huw
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at huw
    rcases huw with huw₀ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact ⟨Finset.mem_of_mem_erase (hH₀.adj_mem u w huw₀).1,
        Finset.mem_of_mem_erase (hH₀.adj_mem u w huw₀).2⟩
    · exact ⟨hleaf, hp_alive⟩
    · exact ⟨hp_alive, hleaf⟩
  · have hreach_p (x : Fin N) (hx : x ∈ alive) :
        (H₀ ⊔ SimpleGraph.edge leaf p).Reachable x p := by
      by_cases hxl : x = leaf
      · subst hxl
        exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.edge_adj, hp_ne.symm])
      · exact (hH₀.connected_on x (Finset.mem_erase.mpr ⟨hxl, hx⟩) p hp).mono le_sup_left
    exact fun u hu w hw => (hreach_p u hu).trans (hreach_p w hw).symm

private theorem finset_card_two_eq_pair_min_max {α : Type*} [LinearOrder α] (s : Finset α)
    (hs : s.card = 2) (hne : s.Nonempty) :
    s.min' hne < s.max' hne ∧ s = {s.min' hne, s.max' hne} := by
  have hlt : s.min' hne < s.max' hne := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have := Finset.min'_le s u hu
    have := Finset.min'_le s v hv
    have := Finset.le_max' s u hu
    have := Finset.le_max' s v hv
    grind
  refine ⟨hlt, (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hlt.ne, hs])).symm⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxb
  · exact Finset.min'_mem s hne
  · exact Finset.mem_singleton.mp hxb ▸ Finset.max'_mem s hne

private theorem decide_sup_edge_eq_on_erase {N : ℕ} {H H₀ : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] [DecidableRel H₀.Adj] {alive : Finset (Fin N)} {leaf p : Fin N}
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) :
    ∀ u ∈ alive.erase leaf, ∀ w ∈ alive.erase leaf,
      decide (H.Adj u w) = decide (H₀.Adj u w) := by
  intro u hu w hw
  have hul : u ≠ leaf := (Finset.mem_erase.mp hu).1
  have hwl : w ≠ leaf := (Finset.mem_erase.mp hw).1
  refine Bool.decide_congr ?_
  simp only [hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  grind

private theorem pruferDecodeGraph_nil {n : ℕ} {alive : Finset (Fin (n + 2))}
    (hne : alive.Nonempty) :
    pruferDecodeGraph alive [] = SimpleGraph.edge (alive.min' hne) (alive.max' hne) := by
  ext u w
  simp only [pruferDecodeGraph, pruferDecodeEdges, dite_eq_left hne,
    Finset.mem_singleton, SimpleGraph.edge_adj, Sym2.eq_iff]
  tauto

private theorem pruferDecodeGraph_cons {n : ℕ} {alive : Finset (Fin (n + 2))}
    {p : Fin (n + 2)} {rest : List (Fin (n + 2))}
    (hne : (alive.filter fun v => v ∉ p :: rest).Nonempty) :
    pruferDecodeGraph alive (p :: rest) =
      pruferDecodeGraph (alive.erase ((alive.filter fun v => v ∉ p :: rest).min' hne)) rest ⊔
        SimpleGraph.edge ((alive.filter fun v => v ∉ p :: rest).min' hne) p := by
  ext u w
  simp only [pruferDecodeGraph, pruferDecodeEdges, dite_eq_left hne, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj, Finset.mem_insert, Sym2.eq_iff]
  tauto

private theorem pruferEncodeOn_succ {n : ℕ} {alive : Finset (Fin (n + 2))} {k : ℕ}
    {H H₀ : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj] [DecidableRel H₀.Adj]
    {leaf p : Fin (n + 2)} (hH : H = H₀ ⊔ SimpleGraph.edge leaf p)
    (h1 : (alive.filter fun v =>
      (alive.filter fun w => decide (H.Adj v w) = true).card = 1).Nonempty)
    (hleaf : (alive.filter fun v =>
      (alive.filter fun w => decide (H.Adj v w) = true).card = 1).min' h1 = leaf)
    (h2 : (alive.filter fun w => decide (H.Adj leaf w) = true).Nonempty)
    (hp : (alive.filter fun w => decide (H.Adj leaf w) = true).min' h2 = p) :
    pruferEncodeOn H (k + 1) alive = p :: pruferEncodeOn H₀ k (alive.erase leaf) := by
  simp only [pruferEncodeOn, pruferEncodeList, dite_eq_left h1, hleaf, dite_eq_left h2, hp]
  exact congrArg (p :: ·) (pruferEncodeList_congr_alive k _ (decide_sup_edge_eq_on_erase hH))

private theorem pruferDecodeEdges_spec {n : ℕ} :
    ∀ (L : List (Fin (n + 2))) (alive : Finset (Fin (n + 2))),
      alive.card = L.length + 2 → (∀ x ∈ L, x ∈ alive) →
      IsTreeOn alive (pruferDecodeGraph alive L) ∧
        (∀ v : Fin (n + 2),
          (pruferDecodeGraph alive L).degree v = if v ∈ alive then L.count v + 1 else 0) ∧
        pruferEncodeOn (pruferDecodeGraph alive L) L.length alive = L
  | [], alive, hcard, _ => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega) hne
    set a := alive.min' hne
    set b := alive.max' hne
    have hH_eq : pruferDecodeGraph alive [] = ⊥ ⊔ SimpleGraph.edge a b :=
      (pruferDecodeGraph_nil hne).trans (bot_sup_eq _).symm
    have htree : IsTreeOn alive (pruferDecodeGraph alive []) := by
      rw [hH_eq, halive_pair]
      exact isTreeOn_add_leaf (Finset.mem_insert_self a {b})
        (Finset.mem_erase.mpr
          ⟨hab_lt.ne.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
        (by
          rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab_lt.ne)]
          exact ⟨fun _ _ h => False.elim h, Finset.singleton_nonempty b,
            fun u hu w hw => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw],
            SimpleGraph.isAcyclic_bot⟩)
    refine ⟨htree, fun v => ?_, rfl⟩
    by_cases hv : v ∈ alive
    · rw [ite_eq_left hv, List.count_nil, zero_add,
        degree_sup_edge_leaf hH_eq hab_lt.ne (fun _ h => h)]
      rw [halive_pair] at hv
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · simp
      · simp [Finset.mem_singleton.mp hvb, hab_lt.ne']
    · rw [ite_eq_right hv]
      exact degree_eq_zero_of_notMem htree hv
  | p :: rest, alive, hcard, hmem => by
    let leaves := alive.filter fun v => v ∉ p :: rest
    have hleaves_ne : leaves.Nonempty := by
      have hlt : (p :: rest).toFinset.card < alive.card :=
        lt_of_le_of_lt (List.toFinset_card_le _) (by omega)
      obtain ⟨v, hv_al, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨v, Finset.mem_filter.mpr ⟨hv_al, List.mem_toFinset.not.mp hv_not⟩⟩
    set leaf := leaves.min' hleaves_ne
    have ⟨hleaf_al, hleaf_not⟩ := Finset.mem_filter.mp (Finset.min'_mem leaves hleaves_ne)
    have hp_ne : leaf ≠ p := fun h => hleaf_not (h ▸ List.mem_cons_self)
    have hp_alive : p ∈ alive := hmem p List.mem_cons_self
    have hcard' : (alive.erase leaf).card = rest.length + 2 := by
      rw [Finset.card_erase_of_mem hleaf_al]
      simp only [List.length_cons] at hcard
      omega
    have hmem' : ∀ x ∈ rest, x ∈ alive.erase leaf := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hleaf_not (by
          rw [show leaves.min' hleaves_ne = x from h.symm]
          exact List.mem_cons_of_mem p hx),
        hmem x (List.mem_cons_of_mem p hx)⟩
    obtain ⟨htree₀, hdeg₀, henc₀⟩ := pruferDecodeEdges_spec rest (alive.erase leaf) hcard' hmem'
    set H₀ := pruferDecodeGraph (alive.erase leaf) rest
    set H := pruferDecodeGraph alive (p :: rest)
    have hH_eq : H = H₀ ⊔ SimpleGraph.edge leaf p := pruferDecodeGraph_cons hleaves_ne
    have htree : IsTreeOn alive H :=
      hH_eq ▸ isTreeOn_add_leaf hleaf_al (Finset.mem_erase.mpr ⟨hp_ne.symm, hp_alive⟩) htree₀
    have hdeg_alive : ∀ v ∈ alive, H.degree v = (p :: rest).count v + 1 :=
      fun _ hv => degree_cons_of_sup_edge htree₀ hH_eq hp_ne hleaf_not
        (fun u hu => by simpa only [ite_eq_left hu] using hdeg₀ u) hv
    have hdeg1_eq := deg1_eq_notMem_list htree hdeg_alive
    have hnbrs : (alive.filter fun w => decide (H.Adj leaf w) = true) = {p} := by
      have hnadj₀ (w : Fin (n + 2)) : ¬ H₀.Adj leaf w :=
        fun hw => (Finset.mem_erase.mp (htree₀.adj_mem leaf w hw).1).1 rfl
      ext w
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton, hH_eq,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      grind [hnadj₀ w]
    refine ⟨htree, fun v => ?_, ?_⟩
    · by_cases hv : v ∈ alive
      · rw [ite_eq_left hv]
        exact hdeg_alive v hv
      · rw [ite_eq_right hv]
        exact degree_eq_zero_of_notMem htree hv
    · rw [List.length_cons, pruferEncodeOn_succ hH_eq (hdeg1_eq.symm ▸ hleaves_ne)
        (by simp only [leaf, leaves, hdeg1_eq]) (hnbrs.symm ▸ Finset.singleton_nonempty p)
        (by simp only [hnbrs, Finset.min'_singleton]), henc₀]

private theorem isTreeOn_erase_leaf {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj]
    (hH : IsTreeOn alive H) {leaf p : Fin (n + 2)} (hp : p ∈ alive)
    (hdeg1 : H.degree leaf = 1) (hadj_lp : H.Adj leaf p) :
    IsTreeOn (alive.erase leaf) (H.deleteEdges {s(leaf, p)}) ∧
      H = H.deleteEdges {s(leaf, p)} ⊔ SimpleGraph.edge leaf p := by
  have huniq_nbr : ∀ w : Fin (n + 2), H.Adj leaf w ↔ w = p := by
    obtain ⟨u, _, huniq⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hdeg1
    exact fun w => ⟨fun hw => (huniq w hw).trans (huniq p hadj_lp).symm, fun hw => hw ▸ hadj_lp⟩
  set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
  have hH_decomp : H = H₀ ⊔ SimpleGraph.edge leaf p := by
    ext u w
    simp only [H₀, SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    grind [hadj_lp.symm, hadj_lp.ne]
  refine ⟨⟨?_, ⟨p, Finset.mem_erase.mpr ⟨hadj_lp.ne.symm, hp⟩⟩, ?_,
      hH.isAcyclic.anti (SimpleGraph.deleteEdges_le _)⟩,
    hH_decomp⟩
  · intro u w huw
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huw
    obtain ⟨hu_al, hw_al⟩ := hH.adj_mem u w huw.1
    exact ⟨Finset.mem_erase.mpr ⟨fun h => huw.2 (Or.inl ⟨h, (huniq_nbr w).mp (h ▸ huw.1)⟩), hu_al⟩,
      Finset.mem_erase.mpr ⟨fun h => huw.2 (Or.inr ⟨(huniq_nbr u).mp (h ▸ huw.1.symm), h⟩), hw_al⟩⟩
  · intro u hu w hw
    obtain ⟨hul, hu_al⟩ := Finset.mem_erase.mp hu
    obtain ⟨hwl, hw_al⟩ := Finset.mem_erase.mp hw
    obtain ⟨q, hq_path⟩ := (hH.connected_on u hu_al w hw_al).exists_isPath
    have hleaf_not_supp : leaf ∉ q.support :=
      hq_path.notMem_support_of_subsingleton_neighborSet hul.symm hwl.symm
        (fun a ha b hb => ((huniq_nbr a).mp ha).trans ((huniq_nbr b).mp hb).symm)
    refine (q.transfer H₀ fun e he => ?_).reachable
    simp only [H₀, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨q.edges_subset_edgeSet he,
      fun heq => hleaf_not_supp (q.fst_mem_support_of_mem_edges (heq ▸ he))⟩

private theorem pruferEncode_decode_tree_roundtrip {n : ℕ} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))) (H : SimpleGraph (Fin (n + 2)))
      [DecidableRel H.Adj],
      alive.card = k + 2 → IsTreeOn alive H →
      (pruferEncodeOn H k alive).length = k ∧
        (∀ x ∈ pruferEncodeOn H k alive, x ∈ alive) ∧
        pruferDecodeGraph alive (pruferEncodeOn H k alive) = H
  | 0, alive, H, _, hcard, hH => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega) hne
    have hadj_ab : H.Adj (alive.min' hne) (alive.max' hne) := by
      obtain ⟨w⟩ := hH.connected_on _ (Finset.min'_mem alive hne) _ (Finset.max'_mem alive hne)
      have haw := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab_lt.ne)
      have hw_al : w.snd ∈ ({alive.min' hne, alive.max' hne} : Finset _) :=
        halive_pair ▸ (hH.adj_mem _ _ haw).2
      have := haw.ne
      grind
    refine ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    change pruferDecodeGraph alive [] = H
    rw [pruferDecodeGraph_nil hne]
    ext u w
    simp only [SimpleGraph.edge_adj]
    refine ⟨fun ⟨h, _⟩ => h.elim (fun ⟨hu, hw⟩ => hu ▸ hw ▸ hadj_ab)
        (fun ⟨hu, hw⟩ => hu ▸ hw ▸ hadj_ab.symm), fun huw => ?_⟩
    have ⟨hu_al, hw_al⟩ := hH.adj_mem u w huw
    have := huw.ne
    rw [halive_pair] at hu_al hw_al
    grind
  | k + 1, alive, H, _, hcard, hH => by
    let deg1 := alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1
    have hdeg1_ne : deg1.Nonempty := by
      let G := H.induce (alive : Set (Fin (n + 2)))
      have : Nonempty {x // x ∈ alive} := hH.nonempty.to_subtype
      have : Nontrivial {x // x ∈ alive} := by
        rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
        omega
      have hwalk_mem : ∀ {a b : Fin (n + 2)} (w : H.Walk a b), a ∈ alive →
          ∀ x ∈ w.support, x ∈ alive := by
        intro a b w
        induction w with
        | nil => exact fun ha _ hx => List.mem_singleton.mp hx ▸ ha
        | cons hadj _ ih =>
          exact fun ha x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (ih (hH.adj_mem _ _ hadj).2 x)
      have hG_tree : G.IsTree :=
        ⟨⟨fun u v => (hH.connected_on u.val u.property v.val v.property).elim fun w =>
            ⟨w.induce (alive : Set (Fin (n + 2))) (hwalk_mem w u.property)⟩⟩,
          hH.isAcyclic.induce _⟩
      obtain ⟨⟨v, hv⟩, hdv⟩ := hG_tree.exists_vert_degree_one_of_nontrivial
      refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
      have hmap : (G.neighborFinset ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
          alive.filter fun w => decide (H.Adj v w) = true := by
        ext w
        simp [G, SimpleGraph.mem_neighborFinset, and_comm]
      rw [← hmap, Finset.card_map]
      exact hdv
    set leaf := deg1.min' hdeg1_ne
    have ⟨hleaf_alive, hnbrs_card⟩ := Finset.mem_filter.mp (Finset.min'_mem deg1 hdeg1_ne)
    let nbrs := alive.filter fun w => decide (H.Adj leaf w) = true
    have hnbrs_ne : nbrs.Nonempty := Finset.card_pos.mp (hnbrs_card.symm ▸ Nat.zero_lt_one)
    set p := nbrs.min' hnbrs_ne
    have ⟨hp_alive, hp_adj⟩ := Finset.mem_filter.mp (Finset.min'_mem nbrs hnbrs_ne)
    have hadj_lp : H.Adj leaf p := of_decide_eq_true hp_adj
    obtain ⟨hH₀_tree, hH_decomp⟩ := isTreeOn_erase_leaf hH hp_alive
      ((live_degree_eq_degree hH leaf).symm.trans hnbrs_card) hadj_lp
    set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
    let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
    have hcard₀ : (alive.erase leaf).card = k + 2 := by
      rw [Finset.card_erase_of_mem hleaf_alive]
      omega
    obtain ⟨hlen₀, hmem₀, hdec₀⟩ :=
      pruferEncode_decode_tree_roundtrip k (alive.erase leaf) H₀ hcard₀ hH₀_tree
    set rest := pruferEncodeOn H₀ k (alive.erase leaf)
    rw [pruferEncodeOn_succ hH_decomp hdeg1_ne rfl hnbrs_ne rfl]
    obtain ⟨_, hdeg_spec₀, _⟩ := pruferDecodeEdges_spec rest (alive.erase leaf)
      (by rw [hcard₀, hlen₀]) hmem₀
    have hnot_cons : leaf ∉ p :: rest := by
      simp only [List.mem_cons, not_or]
      exact ⟨hadj_lp.ne, fun hr => (Finset.mem_erase.mp (hmem₀ leaf hr)).1 rfl⟩
    have hdeg_H : ∀ v ∈ alive, H.degree v = (p :: rest).count v + 1 :=
      fun _ hv => degree_cons_of_sup_edge hH₀_tree hH_decomp hadj_lp.ne hnot_cons
        (fun u hu => by
          rw [degree_congr hdec₀.symm u]
          simpa only [ite_eq_left hu] using hdeg_spec₀ u) hv
    have hleaves_eq := (deg1_eq_notMem_list hH hdeg_H).symm
    have hleaves_ne : (alive.filter fun v => v ∉ p :: rest).Nonempty :=
      hleaves_eq.symm ▸ hdeg1_ne
    refine ⟨List.length_cons.trans (congrArg (· + 1) hlen₀),
      fun x hx => (List.mem_cons.mp hx).elim (· ▸ hp_alive)
        (fun hxr => Finset.mem_of_mem_erase (hmem₀ x hxr)), ?_⟩
    rw [pruferDecodeGraph_cons hleaves_ne, show (alive.filter fun v => v ∉ p :: rest).min'
      hleaves_ne = leaf by simp only [leaf, deg1, hleaves_eq], hdec₀, ← hH_decomp]

private theorem pruferEncode_congr_inst {n : ℕ} (G₁ G₂ : SimpleGraph (Fin (n + 2)))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) :
    pruferEncode n G₁ = pruferEncode n G₂ := by
  funext j
  simp only [pruferEncode]
  congr 1
  exact pruferEncodeList_congr_alive n Finset.univ fun _ _ _ _ => Bool.decide_congr (by rw [hG])

private theorem pruferDecode_spec (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree ∧
      (∀ v : Fin (n + 2),
        (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1) ∧
      pruferEncode n (pruferDecode n c) = c := by
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card = (List.ofFn c).length + 2 := by
    rw [Finset.card_univ, Fintype.card_fin, List.length_ofFn]
  obtain ⟨htreeOn, hdeg_spec, henc_spec⟩ :=
    pruferDecodeEdges_spec (List.ofFn c) Finset.univ hcard fun _ _ => Finset.mem_univ _
  refine ⟨(isTreeOn_univ_iff _).mp htreeOn, fun v => ?_, funext fun j => ?_⟩
  · have hdeg_eq : (pruferDecode n c).degree v = (List.ofFn c).count v + 1 := by
      rw [degree_congr (G₁ := pruferDecode n c)
        (G₂ := pruferDecodeGraph Finset.univ (List.ofFn c)) rfl v]
      simpa only [Finset.mem_univ, ↓reduceIte] using hdeg_spec v
    rw [hdeg_eq, List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 2
    ext j
    simp
  · rw [List.length_ofFn] at henc_spec
    change (pruferEncodeOn (pruferDecodeGraph Finset.univ (List.ofFn c)) n Finset.univ).getD
        j.val 0 = c j
    rw [henc_spec, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getElem_ofFn]

/-- Every decoded graph `pruferDecode n c` is a tree on `Fin (n + 2)`. -/
theorem isTree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree :=
  (pruferDecode_spec n c).left

/-- Every vertex `v` in `pruferDecode n c` has degree `#{j | c j = v} + 1`. -/
theorem degree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) (v : Fin (n + 2)) :
    (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1 :=
  (pruferDecode_spec n c).right.left v

/-- `pruferEncode n` is a left inverse to `pruferDecode n` on all codes `Fin n → Fin (n + 2)`. -/
theorem pruferEncode_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    pruferEncode n (pruferDecode n c) = c :=
  (pruferDecode_spec n c).right.right

/-- `pruferDecode n` is a left inverse to `pruferEncode n` on all trees on `Fin (n + 2)`. -/
theorem pruferDecode_pruferEncode {n : ℕ} (T : SimpleGraph (Fin (n + 2))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    pruferDecode n (pruferEncode n T) = T := by
  obtain ⟨hlen, _, hdec⟩ := pruferEncode_decode_tree_roundtrip n Finset.univ T
    (by rw [Finset.card_univ, Fintype.card_fin]) ((isTreeOn_univ_iff T).mpr hT)
  have hofFn : List.ofFn (pruferEncode n T) = pruferEncodeOn T n Finset.univ := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ 0 hi
  change pruferDecodeGraph Finset.univ (List.ofFn (pruferEncode n T)) = T
  rw [hofFn, hdec]

/-- **Prüfer's Bijection (1918):** explicit equivalence between all labelled trees on `Fin (n + 2)`
and Prüfer codes `Fin n → Fin (n + 2)`, whose inverse is the computable decoder
`pruferDecode n`. -/
@[expose] noncomputable def pruferEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2)) where
  toFun T :=
    letI : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    pruferEncode n T.val
  invFun c := ⟨pruferDecode n c, isTree_pruferDecode n c⟩
  left_inv T := by
    let _ : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    exact Subtype.ext (pruferDecode_pruferEncode T.val T.property)
  right_inv c := by
    dsimp only
    exact (@pruferEncode_congr_inst n (pruferDecode n c) (pruferDecode n c)
      (Classical.decRel (pruferDecode n c).Adj) (instDecidableRelPruferDecodeAdj n c) rfl).trans
      (pruferEncode_pruferDecode n c)

/-- On a tree with any decidable adjacency relation, `pruferEquiv n` agrees with the computable
encoder `pruferEncode n`. -/
theorem pruferEquiv_apply {n : ℕ} (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree})
    [DecidableRel T.val.Adj] :
    pruferEquiv n T = pruferEncode n T.val :=
  @pruferEncode_congr_inst n T.val T.val (Classical.decRel T.val.Adj) _ rfl

/-- The inverse of `pruferEquiv n` is definitionally the computable decoder `pruferDecode n`. -/
@[simp]
theorem pruferEquiv_symm_apply (n : ℕ) (c : Fin n → Fin (n + 2)) :
    ((pruferEquiv n).symm c).val = pruferDecode n c :=
  rfl

/-- **Prüfer degree-frequency law:** for every tree `T` on `Fin (n + 2)` and vertex `v`,
`deg_T(v) = #{j : Fin n | pruferEquiv n T j = v} + 1`. -/
theorem degree_eq_count_pruferEquiv_add_one {n : ℕ}
    (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree}) [DecidableRel T.val.Adj]
    (v : Fin (n + 2)) :
    T.val.degree v = (Finset.univ.filter fun j : Fin n => pruferEquiv n T j = v).card + 1 := by
  have hdec_eq : T.val = pruferDecode n (pruferEquiv n T) := by
    rw [← pruferEquiv_symm_apply, (pruferEquiv n).symm_apply_apply T]
  rw [degree_congr hdec_eq v]
  exact degree_pruferDecode n (pruferEquiv n T) v

end Cslib.Combinatorics.ChaikenAndPrufer
