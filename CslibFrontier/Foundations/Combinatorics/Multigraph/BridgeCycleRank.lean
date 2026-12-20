/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.FinsetCard

/-!
# Multigraph edge-deletion components, cycle-space rank, and bridge cuts

General finite-multigraph infrastructure for edge-deletion components, `𝔽₂` cycle-space rank,
sub-multigraph restriction, 2-edge-connectivity (bridgelessness), and bridge-cut treewidth bounds,
following [ItsyksonSmirnov2026], [RobertsonSeymour1986], and [CyganEtAl2015]:

1. **Edge-deletion components and cycle-space rank:**
   For `F : Finset E`, `Cslib.Multigraph.graphWithout ends F` removes `F` from `ends : E → Sym2 V`,
   partitioning `V` into connected components (`compOf`, `components`, `numComponents`). Its
   cycle-space rank `cycleRank ends F := #F + numComponents ends ∅ - numComponents ends F`
   satisfies the exact coset-counting identity
   `2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)` on every multigraph
   (`two_pow_cycleRank_mul_card_cycleSpace`).
2. **Induced sub-multigraphs:**
   `subgraphEnds hES` restricts `ends` to a vertex subset `S` and internal edge subset `ES`,
   preserving endpoints (`subgraphEnds_map`), incidence (`mem_incidence_subgraphEnds`), and
   connectivity on edge-deletion components (`connected_subgraphEnds_compOf`).
3. **Bridgeless cycle-rank separator lemma (`lt_three_mul_cycleRank_of_bridgeless`):**
   On a bridgeless (`IsBridgeless`) multigraph, any edge set `F` shattering a
   `(k, 3k + 1)`-inseparable vertex subset `W` satisfies `k < 3 * cycleRank ends F`, proved via
   a spanning-tree weighted centroid (`SimpleGraph.exists_weighted_tree_centroid`) on the component
   quotient graph.
4. **Bridge-cut treewidth bound (`treewidth_le_max_of_bridgeCut`):**
   If `edgeCut ends S = {e}` is a single-edge cut, then
   `(toSimpleGraph ends).treewidth ≤ max (max tw(G[S]) tw(G[Sᶜ])) 1`.

## Main definitions

* `Cslib.Multigraph.graphWithout`, `Cslib.Multigraph.compOf`, `Cslib.Multigraph.components`,
  `Cslib.Multigraph.numComponents`: edge-deletion simple graph and its connected components.
* `Cslib.Multigraph.cycleRank`, `Cslib.Multigraph.cycleSpace`: co-rank in the graphic matroid
  (rank in the cographic matroid) and `𝔽₂` cycle space of `graphWithout ends F`.
* `Cslib.Multigraph.subgraphEnds`: induced sub-multigraph endpoint map on `(S, ES)`.
* `Cslib.Multigraph.IsBridgeless`: 2-edge-connectivity (every nonempty proper cut has size `≥ 2`).

## Main results

* `Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`: exact cycle-space cardinality identity.
* `Cslib.Multigraph.exists_giant_compOf`: deleting fewer than `minBalancedCut ends` edges from a
  multigraph with `2 ≤ |V|` leaves a unique giant connected component of size `> 2 |V| / 3`.
* `Cslib.Multigraph.lt_card_edgeCut_of_isInseparable`: edge-cut lower bound from inseparability.
* `Cslib.Multigraph.lt_three_mul_cycleRank_of_bridgeless`: bridgeless cycle-rank separator bound.
* `Cslib.Multigraph.treewidth_le_max_of_bridgeCut`: bridge-cut treewidth preservation.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [N. Robertson, P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

open Finset

namespace Cslib.Multigraph

section EdgeDeletion

variable {V E : Type*}

/-- The simple graph obtained from multigraph `ends` by deleting all edges in `F`. -/
@[expose] def graphWithout (ends : E → Sym2 V) (F : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∉ F, ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne.symm, e, he, hab.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem graphWithout_empty (ends : E → Sym2 V) :
    graphWithout ends ∅ = toSimpleGraph ends := by
  ext u v
  simp only [graphWithout, toSimpleGraph_adj, notMem_empty, not_false_eq_true, true_and]

theorem graphWithout_mono {ends : E → Sym2 V} {F₁ F₂ : Finset E} (h : F₁ ⊆ F₂) :
    graphWithout ends F₂ ≤ graphWithout ends F₁ :=
  fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne, e, fun h1 => he (h h1), hab⟩

open scoped Classical in
/-- Connected component of vertex `v` in `graphWithout ends F`. -/
@[expose] noncomputable def compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    Finset V :=
  Finset.univ.filter fun w => (graphWithout ends F).Reachable v w

theorem mem_compOf [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V} :
    w ∈ compOf ends F v ↔ (graphWithout ends F).Reachable v w := by
  classical
  simp [compOf]

theorem self_mem_compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    v ∈ compOf ends F v :=
  mem_compOf.2 (SimpleGraph.Reachable.refl v)

theorem compOf_nonempty [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    (compOf ends F v).Nonempty :=
  ⟨v, self_mem_compOf ends F v⟩

theorem compOf_eq_of_mem [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V}
    (h : w ∈ compOf ends F v) : compOf ends F w = compOf ends F v := by
  ext x
  have hr := mem_compOf.1 h
  simp only [mem_compOf]
  exact ⟨hr.trans, hr.symm.trans⟩

theorem compOf_eq_or_disjoint [Fintype V] (ends : E → Sym2 V) (F : Finset E) (u v : V) :
    compOf ends F u = compOf ends F v ∨ Disjoint (compOf ends F u) (compOf ends F v) := by
  by_cases h : (graphWithout ends F).Reachable u v
  · exact .inl (compOf_eq_of_mem (mem_compOf.2 h)).symm
  · exact .inr (Finset.disjoint_left.2 fun _ hwu hwv =>
      h ((mem_compOf.1 hwu).trans (mem_compOf.1 hwv).symm))

theorem compOf_subset_of_subset [Fintype V] {ends : E → Sym2 V} {F₁ F₂ : Finset E}
    (h : F₁ ⊆ F₂) (v : V) :
    compOf ends F₂ v ⊆ compOf ends F₁ v := fun _ hw =>
  mem_compOf.2 ((mem_compOf.1 hw).mono (graphWithout_mono h))

theorem edgeCut_compOf_subset [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (F : Finset E) (v : V) :
    edgeCut ends (compOf ends F v) ⊆ F := by
  intro e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  by_contra heF
  have hne : a ≠ b := fun h => mem_compl.1 hb (h ▸ ha)
  have hadj : (graphWithout ends F).Adj a b := ⟨hne, e, heF, hab⟩
  exact mem_compl.1 hb (mem_compOf.2 ((mem_compOf.1 ha).trans hadj.reachable))

/-- The finite set of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def components [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compOf ends F)

/-- Number of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def numComponents [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  (components ends F).card

theorem numComponents_empty [Fintype V] [DecidableEq V] {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) :
    numComponents ends ∅ = 1 := by
  have : Nonempty V := hG.nonempty
  have huniv : compOf ends ∅ = fun _ => Finset.univ := funext fun _ =>
    eq_univ_iff_forall.2 fun _ => mem_compOf.2 (graphWithout_empty ends ▸ hG.preconnected _ _)
  simp [numComponents, components, huniv, Finset.image_const Finset.univ_nonempty]

/-- **Cycle-space rank (co-rank in the graphic matroid, i.e., rank in the cographic matroid)**:
`#F + numComponents ends ∅ - numComponents ends F`. -/
@[expose] noncomputable def cycleRank [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  F.card + numComponents ends ∅ - numComponents ends F

/-- The `𝔽₂` cycle space of `graphWithout ends F`: assignments vanishing on `F` with even parity
at every vertex. -/
@[expose] def cycleSpace [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) : Finset (E → Bool) :=
  Finset.univ.filter fun τ =>
    (∀ e ∈ F, τ e = false) ∧ (∀ v : V, Cslib.parityOn (incidence ends v) τ = false)

section EdgeDeletionLemmas

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem mem_cycleSpace {ends : E → Sym2 V} {F : Finset E} {τ : E → Bool} :
    τ ∈ cycleSpace ends F ↔
      (∀ e ∈ F, τ e = false) ∧
        (∀ v : V, Cslib.parityOn (incidence ends v) τ = false) := by
  simp [cycleSpace]

theorem zero_mem_cycleSpace (ends : E → Sym2 V) (F : Finset E) :
    (fun _ => false) ∈ cycleSpace ends F := by
  rw [mem_cycleSpace]
  exact ⟨fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩

theorem card_cycleSpace_pos (ends : E → Sym2 V) (F : Finset E) :
    0 < (cycleSpace ends F).card :=
  Finset.card_pos.2 ⟨fun _ => false, zero_mem_cycleSpace ends F⟩

omit [DecidableEq E] in
/-- Parity of an edge cut equals the XOR of vertex parities inside `S`. -/
theorem parityOn_edgeCut_eq_parityOn_incidence (ends : E → Sym2 V) (S : Finset V) (σ : E → Bool) :
    Cslib.parityOn (edgeCut ends S) σ =
      Cslib.parityOn S (fun v => Cslib.parityOn (incidence ends v) σ) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Cslib.parityOn]
  | @insert v S hv ih =>
    have hsd : insert v S = symmDiff {v} S := Finset.ext fun x => by
      by_cases hxv : x = v <;> simp [Finset.mem_symmDiff, hxv, hv]
    rw [hsd, edgeCut_symmDiff, edgeCut_singleton, ← hsd, Cslib.parityOn_symmDiff, ih,
      Cslib.parityOn_insert hv]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Removing an edge `e ∉ F` from `graphWithout ends F` either leaves all components unchanged
(when `e`'s ends remain connected without `e`), or splits their component into two. -/
private theorem walk_without_edge_of_path {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b)) :
    ∀ {x y : V}, (graphWithout ends F).Walk x y →
      (graphWithout ends (insert e F)).Reachable x y ∨
      ((graphWithout ends (insert e F)).Reachable x a ∧
        (graphWithout ends (insert e F)).Reachable b y) ∨
      ((graphWithout ends (insert e F)).Reachable x b ∧
        (graphWithout ends (insert e F)).Reachable a y) := by
  intro x y p
  induction p with
  | nil => exact .inl (.refl _)
  | @cons u v w huv q ih =>
    obtain ⟨hne, e', he'F, he'ends⟩ := huv
    by_cases heq : e' = e
    · subst e'
      have hrr : (graphWithout ends (insert e F)).Reachable u u := .refl u
      rcases Sym2.eq_iff.1 (he'ends.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · have hr : (graphWithout ends (insert e F)).Reachable u v :=
        SimpleGraph.Adj.reachable ⟨hne, e', by simp [heq, he'F], he'ends⟩
      exact ih.imp hr.trans fun h => h.imp (And.imp_left hr.trans) (And.imp_left hr.trans)

omit [Fintype V] in
/-- Flipping an edge `e` with endpoints `s(a, b)` flips the vertex incidence parity at `v` iff
`v` is one of two distinct endpoints `a, b`. -/
private lemma parityOn_incidence_update_not {ends : E → Sym2 V} {e : E} {a b : V}
    (hab : ends e = s(a, b)) (τ : E → Bool) (v : V) :
    Cslib.parityOn (incidence ends v) (Function.update τ e (!τ e)) =
      ((decide (v = a) ^^ decide (v = b)) ^^ Cslib.parityOn (incidence ends v) τ) := by
  by_cases hv : e ∈ incidence ends v <;>
  · first | rw [Cslib.parityOn_update_not hv] | rw [Cslib.parityOn_update_of_notMem hv]
    rw [mem_incidence_of_ends_eq hab] at hv
    rcases eq_or_ne v a with rfl | _ <;> rcases eq_or_ne v b with rfl | _ <;> simp_all

omit [Fintype V] [DecidableEq E] in
/-- A simple path in `graphWithout ends F` yields an edge-indicator vector whose parity is `true`
exactly at the two endpoints (when distinct) and `false` elsewhere. -/
private theorem exists_path_xor_indicator {ends : E → Sym2 V} {F : Finset E} {a b : V}
    (hr : (graphWithout ends F).Reachable a b) :
    ∃ τ : E → Bool, (∀ e ∈ F, τ e = false) ∧
      ∀ v : V, Cslib.parityOn (incidence ends v) τ =
        (decide (v = a) ^^ decide (v = b)) := by
  classical
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨fun _ => false, fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩
  | @cons u v w huv q ih =>
    obtain ⟨_, e, heF, heends⟩ := huv
    obtain ⟨τ, hτF, hτp⟩ := ih
    refine ⟨Function.update τ e (!τ e),
      fun e' he' =>
        (Function.update_of_ne (fun h : e' = e => heF (h ▸ he')) _ _).trans (hτF e' he'),
      fun x => ?_⟩
    rw [parityOn_incidence_update_not heends, hτp]
    cases decide (x = u) <;> cases decide (x = v) <;> cases decide (x = w) <;> rfl

omit [DecidableEq V] [Fintype E] in
/-- Non-bridge edge insertion preserves every connected component of `graphWithout ends F`. -/
theorem compOf_insert_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (hab : ends e = s(a, b)) (hreach : (graphWithout ends (insert e F)).Reachable a b) (v : V) :
    compOf ends (insert e F) v = compOf ends F v := by
  ext w
  rw [mem_compOf, mem_compOf]
  refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
  rcases walk_without_edge_of_path hab p with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact (h1.trans hreach).trans h2
  · exact (h1.trans hreach.symm).trans h2

omit [Fintype E] in
private theorem numComponents_insert_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (hab : ends e = s(a, b)) (hreach : (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F := by
  simp only [numComponents, components, funext (compOf_insert_of_reachable hab hreach)]

/-- Non-bridge edge insertion leaves `numComponents` unchanged and halves `#(cycleSpace)`. -/
theorem insert_edge_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card := by
  classical
  refine ⟨numComponents_insert_of_reachable hab hreach, ?_⟩
  obtain ⟨τp, hτpF, hτpp⟩ := exists_path_xor_indicator hreach
  let τ₀ : E → Bool := Function.update τp e (!τp e)
  have hτ₀_e : τ₀ e = true := by simp [τ₀, hτpF e (Finset.mem_insert_self e F)]
  have hτ₀_mem : τ₀ ∈ cycleSpace ends F := mem_cycleSpace.2
    ⟨fun e' he' => (Function.update_of_ne (fun h : e' = e => he (h ▸ he')) _ _).trans
        (hτpF e' (Finset.mem_insert_of_mem he')),
      fun v => by
        rw [show τ₀ = Function.update τp e (!τp e) from rfl,
          parityOn_incidence_update_not hab, hτpp, Bool.xor_self]⟩
  have hS0 : (cycleSpace ends F).filter (fun τ => τ e = false) = cycleSpace ends (insert e F) := by
    ext τ
    simp only [Finset.mem_filter, mem_cycleSpace, Finset.mem_insert]
    exact ⟨fun ⟨⟨hF, hp⟩, he0⟩ => ⟨fun e' he' => he'.elim (· ▸ he0) (hF e'), hp⟩,
      fun ⟨hF, hp⟩ => ⟨⟨fun e' he' => hF e' (.inr he'), hp⟩, hF e (.inl rfl)⟩⟩
  have hxor_mem {τ} (hτ : τ ∈ cycleSpace ends F) : τ + τ₀ ∈ cycleSpace ends F := by
    rw [mem_cycleSpace] at hτ hτ₀_mem ⊢
    exact ⟨fun e' he' => by simp [Pi.add_apply, Bool.add_eq_xor, hτ.1 e' he', hτ₀_mem.1 e' he'],
      fun v => by simp [Cslib.parityOn_add, hτ.2 v, hτ₀_mem.2 v]⟩
  have hinv (τ : E → Bool) : τ + τ₀ + τ₀ = τ := funext fun e' => by
    simp [Pi.add_apply, Bool.add_eq_xor]
  have hcard_eq : ((cycleSpace ends F).filter fun τ => τ e = false).card =
      ((cycleSpace ends F).filter fun τ => ¬ τ e = false).card :=
    Finset.card_bij (fun τ _ => τ + τ₀)
      (fun _ hτ => Finset.mem_filter.2 ⟨hxor_mem (Finset.mem_filter.1 hτ).1,
        by simp [Pi.add_apply, Bool.add_eq_xor, (Finset.mem_filter.1 hτ).2, hτ₀_e]⟩)
      (fun τ₁ _ τ₂ _ h => by rw [← hinv τ₁, h, hinv τ₂])
      (fun τ hτ => ⟨τ + τ₀, Finset.mem_filter.2 ⟨hxor_mem (Finset.mem_filter.1 hτ).1,
        by simp [Pi.add_apply, Bool.add_eq_xor,
          Bool.eq_true_of_not_eq_false (Finset.mem_filter.1 hτ).2, hτ₀_e]⟩,
        hinv τ⟩)
  have hsplit := Finset.sum_filter_add_sum_filter_not (cycleSpace ends F) (fun τ => τ e = false)
    (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hS0] at hsplit hcard_eq
  omega

omit [DecidableEq V] [Fintype E] in
/-- Deleting an edge `e` with endpoints `s(a, b)` does not alter the component of any vertex
outside `compOf ends F a`. -/
theorem compOf_insert_eq_of_not_mem_compOf {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b v : V} (hab : ends e = s(a, b)) (hvNot : v ∉ compOf ends F a) :
    compOf ends (insert e F) v = compOf ends F v := by
  by_cases heF : e ∈ F
  · rw [Finset.insert_eq_of_mem heF]
  have hreach_ab : (graphWithout ends F).Reachable a b :=
    (eq_or_ne a b).elim (· ▸ .refl a) fun hne => SimpleGraph.Adj.reachable ⟨hne, e, heF, hab⟩
  ext w
  simp only [mem_compOf]
  refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
  rcases walk_without_edge_of_path hab p with h | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h
  · exact absurd (mem_compOf.2 (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm) hvNot
  · exact absurd (mem_compOf.2 (hreach_ab.trans
      (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm)) hvNot

omit [Fintype E] in
/-- Deleting a bridge `e` with endpoints `s(a, b)` partitions `compOf ends F a` into the two
disjoint components `compOf ends (insert e F) a` and `compOf ends (insert e F) b`. -/
theorem compOf_insert_union_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (hab : ends e = s(a, b)) (heF : e ∉ F)
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    compOf ends (insert e F) a ∪ compOf ends (insert e F) b = compOf ends F a ∧
      Disjoint (compOf ends (insert e F) a) (compOf ends (insert e F) b) := by
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨fun h => hreach (h ▸ .refl a), e, heF, hab⟩
  refine ⟨Finset.ext fun v => ?_,
    (compOf_eq_or_disjoint ends (insert e F) a b).resolve_left fun heq =>
      hreach (mem_compOf.1 (heq ▸ self_mem_compOf ends (insert e F) b))⟩
  simp only [Finset.mem_union]
  refine ⟨fun h => h.elim (fun hva => compOf_subset_of_subset (Finset.subset_insert e F) a hva)
      fun hvb => compOf_eq_of_mem (mem_compOf.2 hadj_ab.reachable) ▸
        compOf_subset_of_subset (Finset.subset_insert e F) b hvb, fun hv => ?_⟩
  obtain ⟨p⟩ := mem_compOf.1 hv
  rcases walk_without_edge_of_path hab p with h | ⟨_, h2⟩ | ⟨_, h2⟩
  · exact .inl (mem_compOf.2 h)
  · exact .inr (mem_compOf.2 h2)
  · exact .inl (mem_compOf.2 h2)

omit [Fintype E] in
private theorem numComponents_insert_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F + 1 := by
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨fun h => hreach (h ▸ .refl a), e, he, hab⟩
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  obtain ⟨hunion, hdisj⟩ := compOf_insert_union_of_not_reachable hab he hreach
  have haCa : a ∈ Ca := self_mem_compOf ends (insert e F) a
  have hCa_ne_Cb : Ca ≠ Cb := fun heq =>
    Finset.disjoint_left.1 hdisj haCa (show a ∈ Cb from heq ▸ haCa)
  have hnot_erase {c : V} (hc : c ∈ Cab) :
      compOf ends (insert e F) c ∉ (components ends F).erase Cab := fun hmem => by
    obtain ⟨hne, hmem'⟩ := Finset.mem_erase.1 hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem'
    exact hne (hv.symm.trans
      ((compOf_eq_of_mem (hv ▸ self_mem_compOf ends (insert e F) c)).symm.trans
        (compOf_eq_of_mem hc)))
  have hcomps_eq :
      components ends (insert e F) = insert Ca (insert Cb ((components ends F).erase Cab)) := by
    ext U
    simp only [components, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ?_⟩
    · subst hv
      by_cases hv : v ∈ Cab
      · exact (Finset.mem_union.1 (hunion.symm ▸ hv)).elim
          (fun h => .inl (compOf_eq_of_mem h)) (fun h => .inr (.inl (compOf_eq_of_mem h)))
      · exact .inr (.inr ⟨fun heq => hv (heq ▸ self_mem_compOf ends (insert e F) v),
          v, (compOf_insert_eq_of_not_mem_compOf hab hv).symm⟩)
    · rcases h with rfl | rfl | ⟨hU, v, rfl⟩
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨v, compOf_insert_eq_of_not_mem_compOf hab fun hv => hU (compOf_eq_of_mem hv)⟩
  have hCa_not : Ca ∉ (components ends F).erase Cab := hnot_erase (self_mem_compOf ends F a)
  have hCb_not : Cb ∉ (components ends F).erase Cab := hnot_erase (mem_compOf.2 hadj_ab.reachable)
  have hCab_mem : Cab ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hCa_not' : Ca ∉ insert Cb ((components ends F).erase Cab) := by simp [hCa_ne_Cb, hCa_not]
  finset_card [numComponents, hcomps_eq]

/-- Bridge edge insertion increments `numComponents` by `1` and leaves `#(cycleSpace)` unchanged. -/
theorem insert_edge_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card := by
  classical
  let Ca := compOf ends (insert e F) a
  refine ⟨numComponents_insert_of_not_reachable he hab hreach, congrArg Finset.card ?_⟩
  ext τ
  simp only [mem_cycleSpace, Finset.mem_insert]
  refine ⟨fun ⟨hF, hp⟩ => ⟨fun e' he' => he'.elim (fun h => h ▸ ?_) (hF e'), hp⟩,
    fun ⟨hF, hp⟩ => ⟨fun e' he' => hF e' (.inr he'), hp⟩⟩
  have hcut0 : Cslib.parityOn (edgeCut ends Ca) τ = false := by
    rw [parityOn_edgeCut_eq_parityOn_incidence, Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun v _ => hp v
  have he_in : e ∈ edgeCut ends Ca :=
    (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
      fun _ => self_mem_compOf ends (insert e F) a⟩
  have hsub := edgeCut_compOf_subset ends (insert e F) a
  rw [← Finset.insert_erase he_in, Cslib.parityOn_insert (Finset.notMem_erase e _)] at hcut0
  have herase : Cslib.parityOn ((edgeCut ends Ca).erase e) τ = false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun e'' he'' =>
      let ⟨hne, hmem⟩ := Finset.mem_erase.1 he''
      hF e'' ((Finset.mem_insert.1 (hsub hmem)).resolve_left hne)
  simpa [herase] using hcut0

/-- Step law for `numComponents` and `cycleSpace` when inserting one edge `e ∉ F`:
either `e` is a non-bridge (`numComponents` unchanged, `#(cycleSpace)` halves),
or `e` is a bridge (`numComponents` increases by `1`, `#(cycleSpace)` unchanged). -/
theorem insert_edge_numComponents_and_cycleSpace {ends : E → Sym2 V}
    {F : Finset E} {e : E} (he : e ∉ F) :
    (numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card) ∨
    (numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends e)
  by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
  · exact .inl (insert_edge_of_reachable he hab.symm hreach)
  · exact .inr (insert_edge_of_not_reachable he hab.symm hreach)

omit [Fintype E] [DecidableEq E] in
/-- Deleting `F` increases the number of connected components by at most `F.card`. -/
theorem numComponents_le_card_add_numComponents_empty {ends : E → Sym2 V} (F : Finset E) :
    numComponents ends F ≤ F.card + numComponents ends ∅ := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert e F he ih =>
    rw [Finset.card_insert_of_notMem he]
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends e)
    by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
    · rw [numComponents_insert_of_reachable hab.symm hreach]
      omega
    · rw [numComponents_insert_of_not_reachable he hab.symm hreach]
      omega

omit [Fintype E] [DecidableEq E] in
/-- On any connected multigraph, `numComponents ends F ≤ F.card + 1`. -/
theorem numComponents_le_card_add_one {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (F : Finset E) :
    numComponents ends F ≤ F.card + 1 :=
  numComponents_empty hG ▸ numComponents_le_card_add_numComponents_empty F

/-- **Exact cycle-space cardinality identity**: on any multigraph,
`2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)`. -/
theorem two_pow_cycleRank_mul_card_cycleSpace {ends : E → Sym2 V} (F : Finset E) :
    2 ^ (cycleRank ends F) * (cycleSpace ends F).card = (cycleSpace ends ∅).card := by
  classical
  induction F using Finset.induction with
  | empty => simp [cycleRank]
  | @insert e F he ih =>
    have hle := numComponents_le_card_add_numComponents_empty (ends := ends) F
    have hcard := Finset.card_insert_of_notMem he
    rcases insert_edge_numComponents_and_cycleSpace (ends := ends) he with ⟨hnc, hcs⟩ | ⟨hnc, hcs⟩
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F + 1 := by
        dsimp only [cycleRank]
        omega
      rw [hrk, pow_succ, mul_assoc, ← hcs, ih]
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F := by
        dsimp only [cycleRank]
        omega
      rw [hrk, ← hcs, ih]

omit [DecidableEq E] in
/-- **Unique giant component lemma:** if `F.card < minBalancedCut ends` on a nonempty finite
multigraph, then `graphWithout ends F` has a connected component containing strictly more than
`2 |V| / 3` vertices (so every other component has strictly fewer than `|V| / 3` vertices). -/
theorem exists_giant_compOf (ends : E → Sym2 V) {F : Finset E} [Nonempty V]
    (hF : (F.card : ℕ∞) < minBalancedCut ends) :
    ∃ v₀ : V, 2 * Fintype.card V < 3 * (compOf ends F v₀).card := by
  classical
  have hV : 0 < Fintype.card V := Fintype.card_pos
  by_contra hall
  push Not at hall
  let comps := components ends F
  have hcomps_cover : comps.biUnion id = univ := eq_univ_iff_forall.2 fun u =>
    mem_biUnion.2 ⟨compOf ends F u, mem_image_of_mem _ (mem_univ u), self_mem_compOf ends F u⟩
  let P := comps.powerset.filter fun T => Fintype.card V ≤ 3 * (T.biUnion id).card
  obtain ⟨T, hTP, hTmin⟩ := P.exists_min_image card
    ⟨comps, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, by
      simpa [hcomps_cover] using Nat.le_mul_of_pos_left (Fintype.card V) (by decide : 0 < 3)⟩⟩
  have hTsub : T ⊆ comps := mem_powerset.1 (mem_filter.1 hTP).1
  have hTge : Fintype.card V ≤ 3 * (T.biUnion id).card := (mem_filter.1 hTP).2
  obtain ⟨C, hCT⟩ : T.Nonempty := T.eq_empty_or_nonempty.resolve_left fun h => by
    simp only [h, biUnion_empty, card_empty, mul_zero] at hTge
    omega
  obtain ⟨v, -, rfl⟩ := mem_image.1 (hTsub hCT)
  let T' := T.erase (compOf ends F v)
  have hT'lt : 3 * (T'.biUnion id).card < Fintype.card V := by_contra fun hge =>
    not_lt.2 (hTmin T' (mem_filter.2
      ⟨mem_powerset.2 ((erase_subset _ _).trans hTsub), not_lt.1 hge⟩))
      (card_erase_lt_of_mem hCT)
  have hdisj : Disjoint (compOf ends F v) (T'.biUnion id) :=
    (disjoint_biUnion_right _ _ _).2 fun C' hC' => by
      obtain ⟨u, -, rfl⟩ := mem_image.1 (hTsub (mem_of_mem_erase hC'))
      exact (compOf_eq_or_disjoint ends F v u).resolve_left (mem_erase.1 hC').1.symm
  have hcard_split : (T.biUnion id).card = (T'.biUnion id).card + (compOf ends F v).card := by
    rw [← insert_erase hCT, biUnion_insert, id, card_union_of_disjoint hdisj, add_comm]
  have hTle : 3 * (T.biUnion id).card ≤ 2 * Fintype.card V := by
    by_cases h1 : T.card = 1
    · have hT'0 : T' = ∅ := card_eq_zero.1 (by rw [card_erase_of_mem hCT, h1])
      simpa [hcard_split, hT'0] using hall v
    · have hClt : 3 * (compOf ends F v).card < Fintype.card V := by_contra fun hge =>
        not_lt.2 (hTmin {compOf ends F v} (mem_filter.2
          ⟨mem_powerset.2 (singleton_subset_iff.2 (hTsub hCT)), by simpa using not_lt.1 hge⟩))
          (card_singleton _ ▸ Nat.lt_of_le_of_ne (card_pos.2 ⟨_, hCT⟩) (Ne.symm h1))
      omega
  have hsub : edgeCut ends (T.biUnion id) ⊆ F := fun e he => by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
    obtain ⟨C', hC'T, haC'⟩ := mem_biUnion.1 ha
    obtain ⟨u, -, rfl⟩ := mem_image.1 (hTsub hC'T)
    exact edgeCut_compOf_subset ends F u (mem_edgeCut.2 ⟨a, haC', b,
      mem_compl.2 fun hbC' => mem_compl.1 hb (mem_biUnion.2 ⟨_, hC'T, hbC'⟩), hab⟩)
  exact hF.not_ge ((minBalancedCut_le_card_edgeCut ends (card_pos.mp (by omega)) hTge hTle).trans
    (ENat.natCast_le_natCast.mpr (card_le_card hsub)))

open scoped Classical in
/-- Induced sub-multigraph endpoints on a vertex subset `S` and internal edge subset `ES`. -/
@[expose] noncomputable def subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    {e // e ∈ ES} → Sym2 {v // v ∈ S} := fun ⟨e, he⟩ =>
  let hex : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  let hab : ends e = s(a, b) := Classical.choose_spec (Classical.choose_spec hex)
  s(⟨a, hES e he a (hab ▸ Sym2.mem_mk_left a b)⟩,
    ⟨b, hES e he b (hab ▸ Sym2.mem_mk_right a b)⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem subgraphEnds_map {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (e : {e // e ∈ ES}) :
    (subgraphEnds hES e).map Subtype.val = ends e.val := by
  classical
  rcases e with ⟨e, he⟩
  dsimp only [subgraphEnds]
  exact (Classical.choose_spec (Classical.choose_spec
    (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)))).symm

omit [Fintype V] [DecidableEq E] in
theorem mem_incidence_subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (v : {v // v ∈ S}) (e : {e // e ∈ ES}) :
    e ∈ incidence (subgraphEnds hES) v ↔ e.val ∈ incidence ends v.val := by
  rw [mem_incidence, mem_incidence, ← subgraphEnds_map hES e, Sym2.mem_map]
  refine and_congr
    ⟨fun h => ⟨v, h, rfl⟩, fun ⟨_, hw, hweq⟩ => Subtype.ext hweq ▸ hw⟩
    (not_congr ⟨fun h => h.map, fun hdiag => ?_⟩)
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (subgraphEnds hES e)
  rw [← hxy] at hdiag ⊢
  exact Sym2.mk_isDiag_iff.2 (Subtype.val_injective (Sym2.mk_isDiag_iff.1 hdiag))

open scoped Classical in
/-- The restricted multigraph on a connected component `compOf ends F u₀` with all internal
non-`F` edges is connected. -/
theorem connected_subgraphEnds_compOf {ends : E → Sym2 V} (F : Finset E) (u₀ : V) :
    let U := compOf ends F u₀
    let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
    let hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he =>
      match Finset.mem_filter.1 he with | ⟨_, _, hw⟩ => hw
    (toSimpleGraph (subgraphEnds hEU)).Connected := by
  intro U EU hEU
  let endsU := subgraphEnds hEU
  have : Nonempty {v // v ∈ U} := ⟨⟨u₀, self_mem_compOf ends F u₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  have hclosed : ∀ ⦃a b : V⦄, (graphWithout ends F).Adj a b → a ∈ (U : Set V) → b ∈ (U : Set V) :=
    fun _ _ hab ha => mem_compOf.2 ((mem_compOf.1 ha).trans hab.reachable)
  exact (((mem_compOf.1 hx).symm.trans (mem_compOf.1 hy)).induce_of_closed hclosed hx hy)
    |>.map_of_adj_reachable id fun r s hrs => by
      have ⟨hne, e, heF, heends⟩ := hrs
      have heEU : e ∈ EU := Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => by
        rw [heends, Sym2.mem_iff] at hw
        exact hw.elim (· ▸ r.property) (· ▸ s.property)⟩
      exact SimpleGraph.Adj.reachable <| by
        rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨⟨e, heEU⟩, Sym2.map.injective Subtype.val_injective
          ((subgraphEnds_map hEU ⟨e, heEU⟩).trans heends)⟩, fun h => hne (congrArg Subtype.val h)⟩

end EdgeDeletionLemmas

end EdgeDeletion

/-! ### Bridgeless cycle-rank separator theorem and bridge-cut treewidth bound -/

section BridgelessCycleRank

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A multigraph is **bridgeless** (2-edge-connected) if every nonempty proper vertex cut contains
at least two edges. -/
@[expose] def IsBridgeless (ends : E → Sym2 V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (edgeCut ends S).card

/-- Every nonempty bridgeless multigraph is connected. -/
theorem IsBridgeless.connected [Nonempty V] {ends : E → Sym2 V} (hbr : IsBridgeless ends) :
    (toSimpleGraph ends).Connected :=
  (connected_toSimpleGraph_iff ends).2
    ⟨inferInstance, fun S hne hneU => Finset.card_pos.1 (by have := hbr S hne hneU; omega)⟩

/-- **Inseparable edge-cut lower bound**: if `W` is `(k, 3k + 1)`-inseparable in
`toSimpleGraph ends` and a vertex subset `U` satisfies `k < #(U ∩ W) ≤ 2 * k`, then
`k < #(edgeCut ends U)`. -/
theorem lt_card_edgeCut_of_isInseparable {ends : E → Sym2 V} {k : ℕ} {W U : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W)
    (hlo : k < (U ∩ W).card) (hhi : (U ∩ W).card ≤ 2 * k) :
    k < (edgeCut ends U).card := by
  classical
  let pickEnd (e : E) : V := (Quot.out (ends e)).1
  let S : Finset V := (edgeCut ends U).image pickEnd
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hvS, hvbig⟩ := hW.2 S (Finset.card_image_le.trans hnot)
  let C := SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v
  have hstay : ∀ x ∈ C, x ∈ U ↔ v ∈ U := by
    intro x hx
    obtain ⟨_, hreach⟩ := (SimpleGraph.mem_induceComp hvS).1 hx
    refine (hreach.iff_of_adj (P := fun y => y.val ∈ U) fun r s hrs => ?_).symm
    obtain ⟨⟨e, heends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
    have hnotCut : e ∉ edgeCut ends U := fun hcut => by
      have hpick_mem : pickEnd e ∈ S := Finset.mem_image_of_mem pickEnd hcut
      have hpick_end : pickEnd e ∈ ends e := (Quot.out_eq (ends e)) ▸ Sym2.mem_mk_left _ _
      rw [heends, Sym2.mem_iff] at hpick_end
      dsimp only [Function.Embedding.subtype_apply] at hpick_end
      exact hpick_end.elim (fun h => (Finset.mem_sdiff.1 r.property).2 (by rwa [← h]))
        (fun h => (Finset.mem_sdiff.1 s.property).2 (by rwa [← h]))
    rw [mem_edgeCut_of_ends_eq heends] at hnotCut
    tauto
  by_cases hvU : v ∈ U
  · have hle := Finset.card_le_card (s := C ∩ W) (t := U ∩ W) fun x hx => Finset.mem_inter.2
      ⟨(hstay x (Finset.mem_inter.1 hx).1).2 hvU, (Finset.mem_inter.1 hx).2⟩
    dsimp only [C] at hle
    omega
  · have hsub : C ∩ W ⊆ W \ (U ∩ W) := fun x hx => Finset.mem_sdiff.2
      ⟨(Finset.mem_inter.1 hx).2, fun h =>
        hvU ((hstay x (Finset.mem_inter.1 hx).1).1 (Finset.mem_inter.1 h).1)⟩
    have := hW.1
    finset_card

/-- Component quotient simple graph on `{U // U ∈ components ends F}` induced by `F`. -/
private noncomputable def compQuotient (ends : E → Sym2 V) (F : Finset E) :
    SimpleGraph {U : Finset V // U ∈ components ends F} where
  Adj U₁ U₂ := U₁ ≠ U₂ ∧ ∃ e ∈ F, e ∈ edgeCut ends U₁.val ∧ e ∈ edgeCut ends U₂.val
  symm := ⟨fun _ _ ⟨hne, e, heF, h1, h2⟩ => ⟨hne.symm, e, heF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The component quotient graph of a connected multigraph is connected. -/
private theorem compQuotient_connected {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    (F : Finset E) : (compQuotient ends F).Connected := by
  classical
  let f (x : V) : {U : Finset V // U ∈ components ends F} :=
    ⟨compOf ends F x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have : Nonempty {U : Finset V // U ∈ components ends F} := hG.nonempty.map f
  refine SimpleGraph.Connected.mk fun ⟨_, hU₁⟩ ⟨_, hU₂⟩ => ?_
  obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hU₁
  obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hU₂
  refine (hG.preconnected v₁ v₂).map_of_adj_reachable (H := compQuotient ends F) f
    fun a b hab => ?_
  obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
  by_cases hsame : compOf ends F a = compOf ends F b
  · exact (Subtype.ext hsame : f a = f b) ▸ .rfl
  have heF : e ∈ F := by_contra fun heF' => hsame (compOf_eq_of_mem (mem_compOf.2
    (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hne, e, heF', heends⟩))).symm
  have hdisj := (compOf_eq_or_disjoint ends F a b).resolve_left hsame
  exact SimpleGraph.Adj.reachable (G := compQuotient ends F)
    ⟨mt (congrArg Subtype.val) hsame, e, heF,
      (mem_edgeCut_of_ends_eq heends).2
        ⟨fun _ => Finset.disjoint_right.1 hdisj (self_mem_compOf ends F b),
          fun _ => self_mem_compOf ends F a⟩,
      (mem_edgeCut_of_ends_eq heends).2
        ⟨fun h => absurd h (Finset.disjoint_left.1 hdisj (self_mem_compOf ends F a)),
          fun h => absurd (self_mem_compOf ends F b) h⟩⟩

/-- Every edge in `edgeCut ends U.1` belongs to at most the two components of its endpoints. -/
private theorem eq_compOf_endpoints_of_mem_edgeCut {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b))
    {U : Finset V} (hU : U ∈ components ends F) (heU : e ∈ edgeCut ends U) :
    U = compOf ends F a ∨ U = compOf ends F b := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  rw [mem_edgeCut_of_ends_eq hab] at heU
  by_cases ha : a ∈ compOf ends F x
  · exact .inl (compOf_eq_of_mem ha).symm
  · exact .inr (compOf_eq_of_mem (by tauto)).symm

/-- Handshaking degree bound on components of a bridgeless multigraph: when every component in
`components ends F` is proper, each component has cut degree at most `2 * cycleRank ends F`. -/
private theorem card_edgeCut_le_two_mul_cycleRank {ends : E → Sym2 V} (hbr : IsBridgeless ends)
    {F : Finset E} (hproper : ∀ v : V, compOf ends F v ≠ Finset.univ)
    {U : Finset V} (hU : U ∈ components ends F) :
    (edgeCut ends U).card ≤ 2 * cycleRank ends F := by
  classical
  let 𝒞 := components ends F
  have hdeg_ge2 : ∀ U' ∈ 𝒞, 2 ≤ (edgeCut ends U').card := fun U' hU' =>
    let ⟨v, _, hv⟩ := Finset.mem_image.1 hU'
    hv ▸ hbr _ (compOf_nonempty ends F v) (hproper v)
  have hhandshake : ∑ U' ∈ 𝒞, (edgeCut ends U').card ≤ 2 * F.card := calc
    ∑ U' ∈ 𝒞, (edgeCut ends U').card
        = ∑ U' ∈ 𝒞, ∑ e ∈ F, if e ∈ edgeCut ends U' then 1 else 0 :=
          Finset.sum_congr rfl fun U' hU' => by
            obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 (edgeCut_compOf_subset ends F v)]
    _ = ∑ e ∈ F, ∑ U' ∈ 𝒞, if e ∈ edgeCut ends U' then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ => by
          obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends e)
          rw [← Finset.card_filter]
          refine (Finset.card_le_card (t := {compOf ends F a, compOf ends F b}) fun U' hU' =>
            (eq_compOf_endpoints_of_mem_edgeCut hab.symm (Finset.mem_filter.1 hU').1
              (Finset.mem_filter.1 hU').2).elim
              (fun h => h ▸ Finset.mem_insert_self _ _)
              (fun h => h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans
            Finset.card_le_two
    _ = 2 * F.card := by simp [mul_comm]
  have hrest : 2 * (𝒞.card - 1) ≤ ∑ U' ∈ 𝒞.erase U, (edgeCut ends U').card := by
    simpa [mul_comm, Finset.card_erase_of_mem (s := 𝒞) hU] using
      Finset.sum_le_sum (s := 𝒞.erase U) fun U' hU' => hdeg_ge2 U' (Finset.mem_of_mem_erase hU')
  have hsplit := Finset.add_sum_erase 𝒞 (fun U' => (edgeCut ends U').card) hU
  have hpos : 0 < 𝒞.card := Finset.card_pos.2 ⟨U, hU⟩
  have : Nonempty V := (Finset.mem_image.1 hU).elim fun v _ => ⟨v⟩
  have h0 : numComponents ends ∅ = 1 := numComponents_empty hbr.connected
  dsimp only [cycleRank, numComponents, 𝒞] at *
  omega

open scoped Classical in
/-- Given a spanning tree `T ≤ compQuotient ends F`, there is a witness edge set `FT ⊆ F` whose
elements correspond injectively to `T.edgeFinset` (leaving at most `cycleRank ends F` edges in
`F \ FT`), with every `e ∈ FT` bridging the two components of some edge of `T`. -/
private theorem exists_spanning_tree_edgeSet {ends : E → Sym2 V} {F : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}}
    (hTQ : T ≤ compQuotient ends F) (hT : T.IsTree) :
    ∃ FT : Finset E, FT ⊆ F ∧ (F \ FT).card ≤ cycleRank ends F ∧
      ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val := by
  let ι := {U : Finset V // U ∈ components ends F}
  have htree_edge : ∀ p ∈ T.edgeFinset,
      ∃ e ∈ F, ∀ u v : ι, p = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val := by
    intro p hp
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨-, e, heF, hu, hv⟩ := hTQ (SimpleGraph.mem_edgeFinset.1 hp)
    exact ⟨e, heF, fun _ _ heq =>
      (Sym2.eq_iff.1 heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hu, hv⟩)
        (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hv, hu⟩)⟩
  choose treeEdgeOf htreeEdgeOf_mem htreeEdgeOf_cut using htree_edge
  let FT : Finset E := T.edgeFinset.attach.image fun p => treeEdgeOf p.val p.property
  have hFT_sub : FT ⊆ F := fun e he =>
    (Finset.mem_image.1 he).elim fun p hp => hp.2 ▸ htreeEdgeOf_mem p.val p.property
  have hpair_eq {e : E} {a b : V} (hab : ends e = s(a, b)) {u v : ι}
      (hne : u ≠ v) (hu : e ∈ edgeCut ends u.val) (hv : e ∈ edgeCut ends v.val) :
      s(u.val, v.val) = s(compOf ends F a, compOf ends F b) := by
    rcases eq_compOf_endpoints_of_mem_edgeCut hab u.property hu with hu' | hu' <;>
      rcases eq_compOf_endpoints_of_mem_edgeCut hab v.property hv with hv' | hv'
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
    · rw [hu', hv']
    · rw [hu', hv', Sym2.eq_swap]
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
  have htreeEdge_inj :
      Function.Injective (fun p : {p // p ∈ T.edgeFinset} => treeEdgeOf p.val p.property) := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    obtain ⟨⟨u₁, v₁⟩, rfl⟩ := Quot.exists_rep p₁
    obtain ⟨⟨u₂, v₂⟩, rfl⟩ := Quot.exists_rep p₂
    have h1 := htreeEdgeOf_cut _ hp₁ u₁ v₁ rfl
    have h2 := htreeEdgeOf_cut _ hp₂ u₂ v₂ rfl
    rw [show treeEdgeOf s(u₁, v₁) hp₁ = treeEdgeOf s(u₂, v₂) hp₂ from heq] at h1
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends (treeEdgeOf s(u₂, v₂) hp₂))
    have hpair : s(u₁.val, v₁.val) = s(u₂.val, v₂.val) :=
      (hpair_eq hab.symm (hTQ (SimpleGraph.mem_edgeFinset.1 hp₁)).1 h1.1 h1.2).trans
        (hpair_eq hab.symm (hTQ (SimpleGraph.mem_edgeFinset.1 hp₂)).1 h2.1 h2.2).symm
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective hpair)
  have hFT_card : FT.card = (components ends F).card - 1 := by
    rw [Finset.card_image_of_injective _ htreeEdge_inj, Finset.card_attach]
    have := hT.card_edgeFinset
    rw [Fintype.card_coe] at this
    omega
  refine ⟨FT, hFT_sub, ?_, fun e he => ?_⟩
  · obtain ⟨⟨_, hU⟩⟩ := hT.nonempty
    obtain ⟨v₀, -, _⟩ := Finset.mem_image.1 hU
    have h0_pos : 1 ≤ (components ends ∅).card :=
      Finset.card_pos.2 ⟨compOf ends ∅ v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
    rw [Finset.card_sdiff_of_subset hFT_sub, hFT_card]
    simp only [cycleRank, numComponents]
    omega
  · obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := Quot.exists_rep p
    exact ⟨u₁, u₂, SimpleGraph.mem_edgeFinset.1 hp, htreeEdgeOf_cut _ hp u₁ u₂ rfl⟩

open scoped Classical in
/-- Any cut edge of a union of tree branches `B.biUnion (treeSide · cStar)` around `cStar` lies
either in `edgeCut ends cStar.1` or outside the spanning-tree witness set `FT`. -/
private theorem edgeCut_branch_union_subset {ends : E → Sym2 V} {F FT : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}} (hT : T.IsTree)
    (hFT_adj : ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val)
    (cStar : {U : Finset V // U ∈ components ends F})
    {B : Finset {U : Finset V // U ∈ components ends F}}
    (hB : ∀ u ∈ B, T.Adj cStar u) :
    let side (u : {U : Finset V // U ∈ components ends F}) :=
      Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    edgeCut ends ((B.biUnion side).biUnion Subtype.val) ⊆ edgeCut ends cStar.val ∪ (F \ FT) := by
  intro side e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  obtain ⟨Ua, hUa, haUa⟩ := Finset.mem_biUnion.1 ha
  have hUa_val : Ua.val = compOf ends F a := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 Ua.property
    exact hv ▸ (compOf_eq_of_mem (hv ▸ haUa)).symm
  have heF : e ∈ F := edgeCut_compOf_subset ends F a
    (hUa_val ▸ (mem_edgeCut_of_ends_eq hab).2
      ⟨fun _ hbU => Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨Ua, hUa, hbU⟩), fun _ => haUa⟩)
  by_cases heFT : e ∈ FT
  · refine Finset.mem_union.2 (.inl (by_contra fun hnotC => ?_))
    obtain ⟨u₁, u₂, hadjT, hcut1, hcut2⟩ := hFT_adj e heFT
    have hu1_ne : u₁ ≠ cStar := fun h => hnotC (h ▸ hcut1)
    have hu2_ne : u₂ ≠ cStar := fun h => hnotC (h ▸ hcut2)
    let ca : {U // U ∈ components ends F} :=
      ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    let cb : {U // U ∈ components ends F} :=
      ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have ha_in : ca ∈ B.biUnion side := (Subtype.ext hUa_val : Ua = ca) ▸ hUa
    have hb_not : cb ∉ B.biUnion side := fun hmem =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨cb, hmem, self_mem_compOf ends F b⟩)
    have he_cross : u₁ ∈ B.biUnion side ↔ u₂ ∉ B.biUnion side := by
      rcases eq_compOf_endpoints_of_mem_edgeCut hab u₁.property hcut1 with hu1 | hu1 <;>
        rcases eq_compOf_endpoints_of_mem_edgeCut hab u₂.property hcut2 with hu2 | hu2
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
      · simp [show u₁ = ca from Subtype.ext hu1, show u₂ = cb from Subtype.ext hu2, ha_in, hb_not]
      · simp [show u₁ = cb from Subtype.ext hu1, show u₂ = ca from Subtype.ext hu2, ha_in, hb_not]
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
    have hsame_biUnion : u₁ ∈ B.biUnion side ↔ u₂ ∈ B.biUnion side := by
      simp only [Finset.mem_biUnion, side, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun u => and_congr_right fun hu =>
        ⟨fun h1 => by_contra fun h2 =>
            hu2_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h1 h2 hadjT).2,
          fun h2 => by_contra fun h1 =>
            hu1_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h2 h1 hadjT.symm).2⟩
    tauto
  · exact Finset.mem_union.2 (.inr (Finset.mem_sdiff.2 ⟨heF, heFT⟩))

open scoped Classical in
/-- Around a weighted centroid `cStar` with `w cStar ≤ k` and total weight `3 * k + 1`, some subset
`B` of neighbors of `cStar` has branch union weight strictly between `k` and `2 * k`. -/
private theorem exists_balanced_branch_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} (hT : T.IsTree) {w : ι → ℕ} {k : ℕ} {cStar : ι}
    (htot : ∑ x : ι, w x = 3 * k + 1) (hc_le : w cStar ≤ k)
    (hcent : ∀ u : ι, T.Adj cStar u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u cStar), w x) ≤ ∑ x : ι, w x) :
    let side (u : ι) := Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    ∃ B : Finset ι, (∀ u ∈ B, T.Adj cStar u) ∧
      k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
  intro side
  let nbrs : Finset ι := Finset.univ.filter fun u => T.Adj cStar u
  by_cases hex1 : ∃ u ∈ nbrs, k < ∑ x ∈ side u, w x
  · obtain ⟨u, hu, hgt⟩ := hex1
    have hle := hcent u (Finset.mem_filter.1 hu).2
    refine ⟨{u}, fun v hv => (Finset.mem_singleton.1 hv) ▸ (Finset.mem_filter.1 hu).2,
      by simpa using hgt, ?_⟩
    rw [Finset.singleton_biUnion]
    dsimp only [side]
    omega
  · push Not at hex1
    have hpart : nbrs.biUnion side = Finset.univ.erase cStar := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, nbrs, side,
        Finset.mem_filter, true_and]
      refine ⟨fun ⟨u, hcu, hxu⟩ hxc =>
          (hT.treeSide_compl_of_adj hcu ▸ hxc ▸ hxu) (hT.self_mem_treeSide_of_adj hcu),
        fun hxne => ?_⟩
      have := hT.length_pathTo_parent x hxne.symm
      exact ⟨hT.parent x cStar, hT.adj_parent x hxne.symm, hT.mem_treeSide.2 (by omega)⟩
    have hdisj : (nbrs : Set ι).PairwiseDisjoint side := fun u₁ hu₁ u₂ hu₂ hne =>
      Finset.disjoint_left.2 fun _ hx1 hx2 => Set.disjoint_left.1
        (hT.disjoint_treeSide_of_adj (Finset.mem_filter.1 hu₁).2 (Finset.mem_filter.1 hu₂).2 hne)
        (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
    have htot_nbrs : ∑ x ∈ nbrs.biUnion side, w x = 3 * k + 1 - w cStar := by
      rw [hpart]
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ cStar)
      omega
    have hprefix : ∀ S : Finset ι, S ⊆ nbrs → k < ∑ x ∈ S.biUnion side, w x →
        ∃ B ⊆ S, k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
      intro S
      induction S using Finset.induction with
      | empty => exact fun _ h => by simp at h
      | @insert u S hu ihS =>
        intro hSub hgt
        have hu_nbr : u ∈ nbrs := hSub (Finset.mem_insert_self u S)
        have hS_nbr : S ⊆ nbrs := (Finset.subset_insert u S).trans hSub
        by_cases hSbig : k < ∑ x ∈ S.biUnion side, w x
        · exact (ihS hS_nbr hSbig).imp fun B hB => ⟨hB.1.trans (Finset.subset_insert u S), hB.2⟩
        · have hsum_ins : ∑ x ∈ (insert u S).biUnion side, w x =
              (∑ x ∈ side u, w x) + (∑ x ∈ S.biUnion side, w x) := by
            rw [Finset.biUnion_insert, Finset.sum_union ((Finset.disjoint_biUnion_right _ _ _).2
              fun _ hv => hdisj hu_nbr (hS_nbr hv) (fun h => hu (h ▸ hv)))]
          have := hex1 u hu_nbr
          exact ⟨insert u S, Finset.Subset.rfl, hgt, by omega⟩
    obtain ⟨B, hB, h1, h2⟩ := hprefix nbrs Finset.Subset.rfl (by omega)
    exact ⟨B, fun u hu => (Finset.mem_filter.1 (hB hu)).2, h1, h2⟩

/-- **Bridgeless cycle-rank separator lemma**: on a bridgeless multigraph `ends`, if `W`
is `(k, 3k + 1)`-inseparable in `toSimpleGraph ends` and every connected component `U` of
`graphWithout ends F` satisfies `#(U ∩ W) ≤ 2 * k`, then `k < 3 * cycleRank ends F`. -/
theorem lt_three_mul_cycleRank_of_bridgeless {ends : E → Sym2 V}
    (hbr : IsBridgeless ends) {k : ℕ} {W : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W) {F : Finset E}
    (hshat : ∀ v : V, (compOf ends F v ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends F := by
  classical
  have hWcard := hW.1
  have : Nonempty V := (Finset.card_pos.1 (by omega : 0 < W.card)).elim fun v _ => ⟨v⟩
  have hproper (v : V) : compOf ends F v ≠ Finset.univ := fun huniv => by
    have := hshat v
    rw [huniv, Finset.univ_inter] at this
    omega
  obtain ⟨T, -, hTQ, hT⟩ :=
    (compQuotient_connected hbr.connected F).exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le
      SimpleGraph.isAcyclic_bot
  obtain ⟨FT, _, hnonTree_card, hFT_adj⟩ := exists_spanning_tree_edgeSet hTQ hT
  let ι := {U : Finset V // U ∈ components ends F}
  let w (U : ι) : ℕ := (U.val ∩ W).card
  have hbiUnion_weight (A : Finset ι) : ((A.biUnion Subtype.val) ∩ W).card = ∑ U ∈ A, w U := by
    rw [Finset.biUnion_inter, Finset.card_biUnion]
    exact fun U₁ _ U₂ _ hne =>
      let ⟨v₁, _, hv₁⟩ := Finset.mem_image.1 U₁.property
      let ⟨v₂, _, hv₂⟩ := Finset.mem_image.1 U₂.property
      ((compOf_eq_or_disjoint ends F v₁ v₂).resolve_left fun h =>
        hne (Subtype.ext (hv₁.symm.trans (h.trans hv₂)))).mono
        (hv₁ ▸ Finset.inter_subset_left) (hv₂ ▸ Finset.inter_subset_left)
  have htot_w : ∑ U : ι, w U = 3 * k + 1 := by
    rw [← hbiUnion_weight Finset.univ, show Finset.univ.biUnion (Subtype.val : ι → Finset V) =
      Finset.univ from eq_univ_iff_forall.2 fun v => Finset.mem_biUnion.2
        ⟨⟨compOf ends F v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
          Finset.mem_univ _, self_mem_compOf ends F v⟩, Finset.univ_inter, hW.1]
  obtain ⟨cStar, hcStar⟩ := SimpleGraph.exists_weighted_tree_centroid hT w
  have hdeg_c := card_edgeCut_le_two_mul_cycleRank hbr hproper cStar.property
  by_cases hcbig : k < w cStar
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 cStar.property
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := cStar.val) hcbig (hv ▸ hshat v)
    omega
  · obtain ⟨B, hB, hlo, hhi⟩ := exists_balanced_branch_union hT htot_w (by omega) hcStar
    let A := B.biUnion fun u => Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := A.biUnion Subtype.val)
      (by rwa [hbiUnion_weight]) (by rwa [hbiUnion_weight])
    have hle := (Finset.card_le_card (edgeCut_branch_union_subset hT hFT_adj cStar hB)).trans
      (Finset.card_union_le _ _)
    dsimp only [A] at hgt
    omega

omit [Fintype V] [DecidableEq V] in
/-- If every edge of `G` crossing between `S` and `Sᶜ` has endpoints `a₀ ∈ S` and `b₀ ∉ S`, then
`G.treewidth ≤ max (max (G.induce S).treewidth (G.induce Sᶜ).treewidth) 1`. -/
private theorem treewidth_le_max_of_single_bridge [Finite V] (G : SimpleGraph V) (S : Finset V)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∉ S)
    (hcross : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = a₀ ∧ v = b₀) :
    G.treewidth ≤
      max (max (G.induce (S : Set V)).treewidth (G.induce (Sᶜ : Set V)).treewidth) 1 := by
  classical
  have := Fintype.ofFinite V
  let sideSet (s : Bool) : Set V := if s then (S : Set V) else (Sᶜ : Set V)
  let endPt (s : Bool) : sideSet s :=
    if hs : s then ⟨a₀, by simpa [sideSet, hs] using ha₀⟩
    else ⟨b₀, by simpa [sideSet, hs] using hb₀⟩
  choose n D hDw using fun s => SimpleGraph.exists_width_eq_treewidth (G := G.induce (sideSet s))
  choose root hroot using fun s => (D s).exists_mem_bag (endPt s)
  let Idx := Option (Σ s : Bool, Fin (n s))
  let rk : Idx → ℕ := Option.elim' 0 fun ⟨s, t⟩ => ((D s).isTree.pathTo (root s) t).length + 1
  let p : Idx → Idx := Option.elim' none fun ⟨s, t⟩ =>
    if t = root s then none else some ⟨s, (D s).isTree.parent (root s) t⟩
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x
    | none, hx => absurd rfl hx
    | some ⟨s, t⟩, _ => by
        by_cases ht : t = root s
        · simp [p, rk, ht]
        · have := (D s).isTree.length_pathTo_parent (root s) ht
          simp only [p, rk, Option.elim'_some, ht, ↓reduceIte]
          omega
  let bag : Idx → Finset V
    | none => {a₀, b₀}
    | some ⟨s, t⟩ => ((D s).bag t).map ⟨Subtype.val, Subtype.val_injective⟩
  have hside_mem (v : V) : v ∈ sideSet (decide (v ∈ S)) := by
    by_cases hv : v ∈ S <;> simp [sideSet, hv]
  let TD : G.TreeDecomposition Idx :=
    { tree := SimpleGraph.parentGraph p
      isTree := SimpleGraph.parentGraph_isTree_of_rank rfl hrk
      bag := bag
      exists_mem_bag := fun v =>
        let ⟨t, ht⟩ := (D _).exists_mem_bag ⟨v, hside_mem v⟩
        ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨⟨v, hside_mem v⟩, ht, rfl⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        by_cases hsame : decide (u ∈ S) = decide (v ∈ S)
        · obtain ⟨t, htu, htv⟩ := (D (decide (u ∈ S))).exists_adj_mem_bag
            (u := ⟨u, hside_mem u⟩) (v := ⟨v, hsame ▸ hside_mem v⟩) huv
          exact ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨_, htu, rfl⟩, Finset.mem_map.2 ⟨_, htv, rfl⟩⟩
        · by_cases hu : u ∈ S
          · obtain ⟨rfl, rfl⟩ := hcross u hu v (fun hv => hsame (by simp [hu, hv])) huv
            exact ⟨none, by simp [bag]⟩
          · obtain ⟨rfl, rfl⟩ :=
              hcross v (by_contra fun hv => hsame (by simp [hu, hv])) u hu huv.symm
            exact ⟨none, by simp [bag]⟩
      preconnected_bag := fun v => by
        let sv := decide (v ∈ S)
        let w : sideSet sv := ⟨v, hside_mem v⟩
        have hto : ∀ (x : Idx) (hx : v ∈ bag x), ∃ (t : Fin (n sv)) (ht : w ∈ (D sv).bag t),
            ((SimpleGraph.parentGraph p).induce {y | v ∈ bag y}).Reachable
              ⟨x, hx⟩ ⟨some ⟨sv, t⟩, Finset.mem_map.2 ⟨w, ht, rfl⟩⟩ := by
          rintro (_ | ⟨s, t⟩) hx
          · have hrv : w ∈ (D sv).bag (root sv) :=
              (Subtype.ext (by rcases Finset.mem_insert.1 hx with rfl | hvb
                               · simp [w, sv, ha₀, endPt]
                               · simp [w, Finset.mem_singleton.1 hvb, sv, hb₀, endPt]) :
                w = endPt sv) ▸ hroot sv
            exact ⟨root sv, hrv, SimpleGraph.Adj.reachable <|
              (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2
                (.inr ⟨Option.some_ne_none _, by simp [p]⟩)⟩
          · obtain ⟨⟨u, hu⟩, hut, huv⟩ := Finset.mem_map.1 hx
            dsimp only [Function.Embedding.coeFn_mk] at huv
            subst u
            have hseq : s = sv := by cases s <;> simpa [sv, sideSet] using hu
            subst s
            exact ⟨t, hut, .refl _⟩
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨tx, htx, hrx⟩ := hto x hx
        obtain ⟨ty, hty, hry⟩ := hto y hy
        let hom : (D sv).tree.induce {u | w ∈ (D sv).bag u} →g
            (SimpleGraph.parentGraph p).induce {y | v ∈ bag y} :=
          ⟨fun u => ⟨some ⟨sv, u.val⟩, Finset.mem_map.2 ⟨w, u.property, rfl⟩⟩, fun {u₁ u₂} h =>
            (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2 <|
              (((D sv).isTree.adj_iff_parent (root sv)).1
                (show (D sv).tree.Adj u₁.val u₂.val from h)).imp
                (fun ⟨h1', h1eq⟩ => ⟨Option.some_ne_none _, by simp [p, h1', h1eq]⟩)
                (fun ⟨h2', h2eq⟩ => ⟨Option.some_ne_none _, by simp [p, h2', h2eq]⟩)⟩
        exact (hrx.trans (((D sv).preconnected_bag w ⟨tx, htx⟩ ⟨ty, hty⟩).map hom)).trans hry.symm }
  refine (SimpleGraph.treewidth_le_width TD).trans (TD.width_le_iff.2 fun x => ?_)
  rcases x with _ | ⟨false | true, t⟩
  · exact Finset.card_le_two.trans (by omega)
  · simpa [TD, bag] using (show ((D false).bag t).card ≤ (G.induce (Sᶜ : Set V)).treewidth + 1
      from hDw false ▸ (D false).card_bag_le t).trans (by omega)
  · simpa [TD, bag] using (show ((D true).bag t).card ≤ (G.induce (S : Set V)).treewidth + 1
      from hDw true ▸ (D true).card_bag_le t).trans (by omega)

/-- **Bridge-cut treewidth bound**: if a multigraph has a single-edge cut `edgeCut ends S = {e}`
splitting `V` into nonempty `S` and `Sᶜ`, then `treewidth (toSimpleGraph ends)` is bounded by
`max (max tw(G[S]) tw(G[Sᶜ])) 1`. -/
theorem treewidth_le_max_of_bridgeCut {ends : E → Sym2 V} {S : Finset V} {e : E}
    (hcut : edgeCut ends S = {e}) :
    (toSimpleGraph ends).treewidth ≤
      max (max ((toSimpleGraph ends).induce (S : Set V)).treewidth
               ((toSimpleGraph ends).induce (Sᶜ : Set V)).treewidth) 1 := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends e)
  have he_cut := (mem_edgeCut_of_ends_eq hab.symm).1 (hcut ▸ Finset.mem_singleton_self e)
  have hbridge {a₀ b₀ : V} (hab₀ : ends e = s(a₀, b₀)) (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∉ S)
      (u : V) (hu : u ∈ S) (v : V) (hv : v ∉ S) (huv : (toSimpleGraph ends).Adj u v) :
      u = a₀ ∧ v = b₀ := by
    obtain ⟨⟨e', he'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    have heq : e' = e := Finset.mem_singleton.1
      (hcut ▸ (mem_edgeCut_of_ends_eq he').2 ⟨fun _ => hv, fun _ => hu⟩)
    subst heq
    exact (Sym2.eq_iff.1 (he'.symm.trans hab₀)).resolve_right fun ⟨h1, _⟩ => hb₀ (h1 ▸ hu)
  by_cases ha : a ∈ S
  · exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S ha (he_cut.1 ha)
      (hbridge hab.symm ha (he_cut.1 ha))
  · have hb : b ∈ S := by_contra fun hb => ha (he_cut.2 hb)
    exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S hb ha
      (hbridge (hab.symm.trans Sym2.eq_swap) hb ha)

end BridgelessCycleRank

end Cslib.Multigraph
