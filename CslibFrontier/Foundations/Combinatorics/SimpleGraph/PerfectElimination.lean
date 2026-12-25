/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/PerfectElimination.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Perfect elimination orders

A perfect elimination order lists distinct vertices so that each vertex's later neighbors form a
clique. The full-vertex version is the definition on p. 29 of [BrandstadtDraganNicolai1997]. Here
lists may omit vertices: they describe elimination orders of the induced subgraph on the listed
vertices. `IsPerfectEliminationOrder.isChordal_induce` proves that this subgraph is chordal.

The predicate `IsChordal` retains its walk definition. The characterization
`isChordal_iff_not_cycleGraph_isIndContained` connects it to excluded induced cycle graphs. An
induced cycle cannot lie in an elimination order: its first-listed vertex has two later cycle
neighbors which are not adjacent.

Induced paths use Mathlib’s `Walk.IsPath` and `Walk.IsChordless` together.
Closing such a path in a chordal graph forces a chord to an interior vertex.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsChordal`: no cycle of length at least four is chordless
  [Golumbic2004].
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder`: perfect elimination orders of a vertex
  list.

## Main results

* `Cslib.ForMathlib.SimpleGraph.IsChordal.of_embedding`,
  `Cslib.ForMathlib.SimpleGraph.IsChordal.induce`,
  `Cslib.ForMathlib.SimpleGraph.Iso.isChordal_iff`: chordality under induced embeddings and
  isomorphisms.
* `Cslib.ForMathlib.SimpleGraph.cycleGraph_adj_iff_val`: adjacency in a cycle graph via
  consecutive indices and wraparound.
* `Cslib.ForMathlib.SimpleGraph.isChordal_iff_not_cycleGraph_isIndContained`: the excluded-cycle
  characterization.
* `Cslib.ForMathlib.SimpleGraph.isPerfectEliminationOrder_iff_fin`: a decidable form of the order
  predicate.
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.of_cons`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.adj_of_cons`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.cons`: elimination of the first vertex.
* `Cslib.ForMathlib.SimpleGraph.IsChordal.exists_adj_of_isPath_induce`: closing an induced path
  forces an interior chord.
* `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.isChordal_induce`,
  `Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder.isChordal`: elimination orders imply
  chordality.

## References

* [A. Brandstädt, F. F. Dragan and F. Nicolai, *LexBFS-orderings and powers of chordal
  graphs*][BrandstadtDraganNicolai1997], p. 29 (perfect elimination orders).
* [M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*][Golumbic2004]
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Chordal graphs -/

/-- A graph is *chordal* if every cycle of length at least four has a chord. -/
@[expose]
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → 4 ≤ p.length → ¬p.IsChordless

/-- A graph that embeds as an induced subgraph into a chordal graph is chordal. -/
theorem IsChordal.of_embedding (hG : IsChordal G) (f : H ↪g G) : IsChordal H :=
  fun _ p hp hlen hc => hG (p.map f.toHom) (hp.map f.injective)
    ((p.length_map f.toHom).symm ▸ hlen) (Walk.IsChordless.map f hc)

/-- Induced subgraphs of chordal graphs are chordal. -/
theorem IsChordal.induce (hG : IsChordal G) (s : Set V) : IsChordal (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- Chordality is invariant under graph isomorphism. -/
theorem Iso.isChordal_iff (e : G ≃g H) : IsChordal G ↔ IsChordal H :=
  ⟨fun h => h.of_embedding e.symm.toEmbedding, fun h => h.of_embedding e.toEmbedding⟩

/-! ### Cycle graphs -/

/-- Adjacency in a cycle graph expressed by consecutive positions and wraparound. -/
theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
        (v.val = 0 ∧ u.val + 1 = n) := by
  grind [cycleGraph_adj', Fin.coe_int_sub_eq_ite]

/-! ### Chordal graphs -/

/-- Chordality is equivalent to excluding induced cycle graphs of length at least four.
This relates the walk definition to the representation used by elimination-order arguments. -/
theorem isChordal_iff_not_cycleGraph_isIndContained :
    IsChordal G ↔ ∀ n, 4 ≤ n → ¬cycleGraph n ⊴ G := by
  constructor
  · intro hG n hn ⟨f⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hch : (cycleGraph.cycle k).IsChordless :=
      Walk.isChordless_iff_forall_mem_edges.mpr fun a b _ _ hab => by
        have hstep {a b : Fin (k + 3)}
            (h : a.val + 1 = b.val ∨ (b.val = 0 ∧ a.val + 1 = k + 3)) :
            s(a, b) ∈ (cycleGraph.cycle k).edges := by
          let i := if b.val = 0 then 0 else k + 3 - b.val
          have hi : i < k + 3 := by grind
          refine (cycleGraph.cycle k).mk_mem_edges_iff_exists.mpr
            ⟨i, cycleGraph.length_cycle.symm ▸ hi, ?_⟩
          rw [Sym2.eq_swap, cycleGraph.getVert_cycle hi.le, cycleGraph.getVert_cycle hi]
          exact congrArg₂ Sym2.mk (Fin.ext (by
            simp only [show k + 3 - (i + 1) = a.val by grind, Nat.mod_eq_of_lt a.isLt]))
            (Fin.ext (by by_cases h0 : b.val = 0 <;>
              simp [i, h0, Nat.sub_sub_self b.isLt.le, Nat.mod_eq_of_lt b.isLt]))
        rcases (cycleGraph_adj_iff_val (by omega)).mp hab with h | h | h | h <;>
          first | exact hstep (Or.inl h) | exact Sym2.eq_swap ▸ hstep (Or.inl h)
                | exact Sym2.eq_swap ▸ hstep (Or.inr h) | exact hstep (Or.inr h)
    exact hG _ (cycleGraph.isCycle_cycle.map f.injective)
      (by simpa only [Walk.length_map, cycleGraph.length_cycle] using hn)
      (Walk.IsChordless.map f hch)
  · intro hG v p hp hlen hc
    have h3 := hp.three_le_length
    refine hG p.length hlen ⟨{
      toFun := fun i => p.getVert i
      inj' := fun i j h => Fin.ext (hp.getVert_injOn' i.isLt j.isLt h)
      map_rel_iff' := fun {i j} => ⟨fun hadj => ?_, fun hadj => ?_⟩ }⟩
    · obtain ⟨k, hk, he⟩ := p.mk_mem_edges_iff_exists.mp
        (hc.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj)
      have hpair {a b : Fin p.length} (ha : p.getVert k = p.getVert a)
          (hb : p.getVert (k + 1) = p.getVert b) : (cycleGraph p.length).Adj a b :=
        (cycleGraph_adj_iff_val (by omega)).mpr <| by
          have := hp.getVert_injOn' hk a.isLt ha
          by_cases hlt : k + 1 < p.length
          · exact Or.inl (this ▸ hp.getVert_injOn' hlt b.isLt hb)
          · exact Or.inr (Or.inr (Or.inr ⟨(hp.getVert_injOn' (show 0 < p.length by omega) b.isLt
              (p.getVert_zero.trans (by rwa [show k + 1 = p.length by omega,
                Walk.getVert_length] at hb))).symm, by omega⟩))
      rw [Sym2.eq_iff] at he
      exact he.elim (fun ⟨ha, hb⟩ => hpair ha hb) (fun ⟨ha, hb⟩ => (hpair ha hb).symm)
    · have key {a b : Fin p.length} (h : (b - a).val = 1) : G.Adj (p.getVert a) (p.getVert b) := by
        rcases Nat.lt_or_ge b a with hab | hab
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)] at h
          rw [show a.val = p.length - 1 by lia, show b.val = 0 by lia, Walk.getVert_zero]
          exact p.adj_penultimate hp.not_nil
        · grind [Walk.adj_getVert_succ, Fin.sub_val_of_le]
      exact (cycleGraph_adj'.mp hadj).elim (fun h => (key h).symm) key

/-! ### Closing induced paths -/

/-- Closing a chordless path of at least two edges in a chordal induced subgraph forces the
closing vertex to have a neighbor in the interior of the path. Induced paths use Mathlib's
`Walk.IsPath` and `Walk.IsChordless` together. -/
theorem IsChordal.exists_adj_of_isPath_induce {s : Set V} (hG : IsChordal (G.induce s))
    {x y w : V} {p : G.Walk x y} (hp : p.IsPath) (hc : p.IsChordless) (hlen : 2 ≤ p.length)
    (hps : ∀ v ∈ p.support, v ∈ s) (hws : w ∈ s) (hw : w ∉ p.support)
    (hx : G.Adj w x) (hy : G.Adj w y) :
    ∃ v ∈ p.support, v ≠ x ∧ v ≠ y ∧ G.Adj w v := by
  by_contra hcon
  have hxy : x ≠ y := fun h => absurd (hp.getVert_injOn (Nat.zero_le p.length) (le_refl p.length)
      (by simpa only [Walk.getVert_zero, Walk.getVert_length] using h)) (by omega)
  let q : G.Walk w w := (p.concat hy.symm).cons hx
  have hqcycle : q.IsCycle :=
    ((p.concat hy.symm).cons_isCycle_iff hx).mpr ⟨hp.concat hw hy.symm, by
      simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
        Sym2.eq_iff]
      grind [p.fst_mem_support_of_mem_edges, p.end_mem_support]⟩
  have hqchordless : q.IsChordless :=
    Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hab => by
      grind [Walk.support_cons, Walk.support_concat, Walk.edges_cons, Walk.edges_concat,
        hc.mem_edges, Sym2.eq_swap, G.adj_comm]
  have hqs : ∀ v ∈ q.support, v ∈ s := fun v hv => by
    grind [Walk.support_cons, Walk.support_concat]
  exact hG (q.induce s hqs) (Walk.isCycle_induce.mpr hqcycle)
    (by simpa only [Walk.length_induce, q, Walk.length_cons, Walk.length_concat] using
      Nat.succ_le_succ (Nat.succ_le_succ hlen))
    (Walk.IsChordless.of_map (f := (Embedding.induce s).toCopy) (by simpa using hqchordless))

/-! ### Perfect elimination orders -/

/-- A *perfect elimination order* lists distinct vertices of `G` so that the neighbors of each
listed vertex that are listed after it are pairwise adjacent: for `i < j`, `i < k` and `j ≠ k`, if
`σ[i]` is adjacent to `σ[j]` and to `σ[k]` then `σ[j]` is adjacent to `σ[k]`. Equivalently, every
listed vertex is simplicial in the subgraph induced by itself and the vertices after it.

The definition constrains only the listed vertices: `σ` is a perfect elimination order of the
subgraph of `G` induced by them, and of `G` itself when it lists every vertex. -/
structure IsPerfectEliminationOrder (G : SimpleGraph V) (σ : List V) : Prop where
  /-- Every vertex is listed at most once. -/
  nodup : σ.Nodup
  /-- Each vertex's later neighbors form a clique, using Mathlib's `IsClique`. -/
  clique (i : Fin σ.length) :
    G.IsClique {v | ∃ j : Fin σ.length, i < j ∧ σ[j] = v ∧ G.Adj σ[i] v}

/-- Two distinct later neighbors of a vertex in a perfect elimination order are adjacent. -/
theorem IsPerfectEliminationOrder.adj {σ : List V} (h : IsPerfectEliminationOrder G σ)
    (i j k : ℕ) (hj : j < σ.length) (hk : k < σ.length) (hij : i < j) (hik : i < k)
    (hjk : j ≠ k) (hij' : G.Adj (σ[i]'(hij.trans hj)) σ[j])
    (hik' : G.Adj (σ[i]'(hij.trans hj)) σ[k]) : G.Adj σ[j] σ[k] :=
  h.clique ⟨i, hij.trans hj⟩ ⟨⟨j, hj⟩, hij, rfl, hij'⟩ ⟨⟨k, hk⟩, hik, rfl, hik'⟩
    (fun he => hjk (h.nodup.getElem_inj_iff.mp he))

/-- Perfect elimination orders with positions in `Fin σ.length`; with decidable vertex equality
and decidable adjacency, this is a decidable proposition. -/
theorem isPerfectEliminationOrder_iff_fin {σ : List V} :
    IsPerfectEliminationOrder G σ ↔ σ.Nodup ∧ ∀ i j k : Fin σ.length, i < j → i < k → j ≠ k →
      G.Adj σ[i] σ[j] → G.Adj σ[i] σ[k] → G.Adj σ[j] σ[k] :=
  ⟨fun h => ⟨h.nodup, fun i j k hij hik hjk =>
      h.adj i j k j.isLt k.isLt hij hik (Fin.val_ne_of_ne hjk)⟩,
   fun ⟨hnd, h⟩ => ⟨hnd, fun i _ ⟨j, hij, hj, hija⟩ _ ⟨k, hik, hk, hikb⟩ hab =>
      hj ▸ hk ▸ h i j k hij hik
        (fun he => hab (hj ▸ hk ▸ congrArg (fun t : Fin σ.length => σ[t]) he))
        (hj.symm ▸ hija) (hk.symm ▸ hikb)⟩⟩

/-- Dropping the first vertex of a perfect elimination order leaves a perfect elimination order. -/
theorem IsPerfectEliminationOrder.of_cons {v : V} {σ : List V}
    (h : IsPerfectEliminationOrder G (v :: σ)) : IsPerfectEliminationOrder G σ :=
  isPerfectEliminationOrder_iff_fin.mpr
    ⟨(List.nodup_cons.mp h.nodup).2, fun i j k hij hik hjk =>
      h.adj (i.val + 1) (j.val + 1) (k.val + 1) (Nat.succ_lt_succ j.isLt)
        (Nat.succ_lt_succ k.isLt) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hik)
        (Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hjk))⟩

/-- A suffix of a perfect elimination order is a perfect elimination order. -/
theorem IsPerfectEliminationOrder.of_suffix {τ : List V} :
    ∀ {σ : List V}, IsPerfectEliminationOrder G σ → τ <:+ σ → IsPerfectEliminationOrder G τ
  | [], h, hs => List.suffix_nil.mp hs ▸ h
  | _ :: _, h, hs => (List.suffix_cons_iff.mp hs).elim (fun e => e ▸ h) h.of_cons.of_suffix

/-- The later listed neighbors of the first vertex of a perfect elimination order are pairwise
adjacent. -/
theorem IsPerfectEliminationOrder.adj_of_cons {v : V} {σ : List V}
    (h : IsPerfectEliminationOrder G (v :: σ)) {a b : V} (ha : a ∈ σ) (hb : b ∈ σ) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) : G.Adj a b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact h.adj 0 (j + 1) (k + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hk) (Nat.succ_pos j)
    (Nat.succ_pos k) (Nat.succ_ne_succ_iff.mpr fun hjk => hab (hjk ▸ rfl)) hva hvb

/-- A new vertex can be eliminated first when its listed neighbors form a clique. -/
theorem IsPerfectEliminationOrder.cons {v : V} {σ : List V} (h : IsPerfectEliminationOrder G σ)
    (hv : v ∉ σ)
    (hadj : ∀ a ∈ σ, ∀ b ∈ σ, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    IsPerfectEliminationOrder G (v :: σ) := by
  refine isPerfectEliminationOrder_iff_fin.mpr ⟨h.nodup.cons hv, fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    hij hik hjk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hij)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hik)
  simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj hk
  have hjk' : j ≠ k := fun he => hjk (Fin.ext (congrArg (· + 1) he))
  cases i with
  | zero =>
    exact fun ha hb => hadj _ (List.getElem_mem hj) _ (List.getElem_mem hk) ha hb
      (fun he => hjk' (h.nodup.getElem_inj_iff.mp he))
  | succ i => exact h.adj i j k hj hk (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hik) hjk'

/-- No induced cycle of length at least four lies within the vertices of a perfect elimination
order: the vertex of the cycle listed first has two nonadjacent neighbors on the cycle, both
listed after it. -/
private theorem IsPerfectEliminationOrder.not_embedding {σ : List V}
    (h : IsPerfectEliminationOrder G σ) {n : ℕ} (hn : 4 ≤ n) (f : cycleGraph n ↪g G)
    (hf : ∀ x, f x ∈ σ) : False := by
  classical
  let p (x : Fin n) : ℕ := σ.idxOf (f x)
  have hp (x : Fin n) : p x < σ.length := List.idxOf_lt_length_of_mem (hf x)
  have hσ (x : Fin n) : σ[p x]'(hp x) = f x := List.getElem_idxOf (hp x)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne {x y : Fin n} (hxy : x ≠ y) : p x ≠ p y := fun heq =>
    hxy (f.injective ((List.idxOf_inj (hf x)).mp heq))
  have hlt {c : Fin n} (hc : (cycleGraph n).Adj i c) : p i < p c :=
    lt_of_le_of_ne (hi c (Finset.mem_univ _)) (hne ((cycleGraph n).ne_of_adj hc))
  let a : Fin n := ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩
  let b : Fin n := ⟨if i.val + 1 = n then 0 else i.val + 1, by split_ifs <;> omega⟩
  have ⟨hia, hib, hab, hnot⟩ :
      (cycleGraph n).Adj i a ∧ (cycleGraph n).Adj i b ∧ a ≠ b ∧ ¬(cycleGraph n).Adj a b := by
    by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = n <;>
      simp only [cycleGraph_adj_iff_val (by omega : 2 ≤ n), ne_eq, Fin.ext_iff, a, b, h0, h1,
        ↓reduceIte] <;>
      grind
  have key := h.adj (p i) (p a) (p b) (hp a) (hp b) (hlt hia) (hlt hib) (hne hab)
  simp only [hσ] at key
  exact hnot (f.map_adj_iff.mp (key (f.map_adj_iff.mpr hia) (f.map_adj_iff.mpr hib)))

/-- **A perfect elimination order induces a chordal graph.** -/
theorem IsPerfectEliminationOrder.isChordal_induce {σ : List V}
    (h : IsPerfectEliminationOrder G σ) : IsChordal (G.induce {v | v ∈ σ}) :=
  isChordal_iff_not_cycleGraph_isIndContained.mpr fun _ hn ⟨f⟩ =>
    h.not_embedding hn (f.trans (Embedding.induce _)) fun x => (f x).property

/-- **Graphs with a perfect elimination order are chordal.** -/
theorem IsPerfectEliminationOrder.isChordal {σ : List V} (h : IsPerfectEliminationOrder G σ)
    (hσ : ∀ v, v ∈ σ) : IsChordal G :=
  isChordal_iff_not_cycleGraph_isIndContained.mpr fun _ hn ⟨f⟩ =>
    h.not_embedding hn f fun x => hσ (f x)

end Cslib.ForMathlib.SimpleGraph
