/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Basic.Real.Basic
import Cslib.Foundations.Relation.Basic
import CslibFrontier.Foundations.Relation.TopologicalOrder

/-!
# Feedback Morse Matchings, Feedback Morse Orders, and Boundary Restrictions

Establishes the correspondence between feedback Morse matchings and feedback Morse orders on
loopless digraphs, defines weighted optimization objectives (`fmmOpt`, `fmoOpt`, `rfmoOpt`),
and proves `fmmOpt_eq_fmoOpt`.

## Main definitions
* `MorseDigraph.IsLoopless`, `MorseDigraph.IsArcMatching`, `MorseDigraph.reverseArcs`,
  `MorseDigraph.IsFeedbackMorseMatching`, `MorseDigraph.backwardArcs`,
  `MorseDigraph.IsFeedbackMorseOrder`: digraph feedback Morse matchings and orders.
* `digraphTreewidth`, `fmmOpt`, `fmoOpt`, `IsConsistentRFMO`, `rfmoOpt`.

## Main results
* `MorseDigraph.isFeedbackMorseMatching_iff_exists_isFeedbackMorseOrder`: matching/order
  correspondence.
* `fmmOpt_eq_fmoOpt`, `rfmoOpt_empty_eq_fmoOpt`: equality of optimization objectives.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

namespace MorseDigraph

open Cslib.ForMathlib.Relation.Acyclic (of_trans_irrefl exists_strictTotalOrder)

universe u
variable {V : Type u}

/-- A digraph is loopless when no vertex has a self-loop. -/
@[expose] def IsLoopless (D : _root_.Digraph V) : Prop :=
  ∀ v : V, ¬ D.Adj v v

/-- An arc matching of `D` is a loopless subdigraph `M ≤ D` in which every vertex has total degree
(in-degree plus out-degree) at most one. -/
structure IsArcMatching (D M : _root_.Digraph V) : Prop where
  /-- Every matched arc belongs to the ambient digraph. -/
  le : M ≤ D
  /-- Every vertex is the tail of at most one matched arc. -/
  out_unique : ∀ ⦃u v₁ v₂ : V⦄, M.Adj u v₁ → M.Adj u v₂ → v₁ = v₂
  /-- Every vertex is the head of at most one matched arc. -/
  in_unique : ∀ ⦃u₁ u₂ v : V⦄, M.Adj u₁ v → M.Adj u₂ v → u₁ = u₂
  /-- No vertex is simultaneously the head of one matched arc and the tail of another. -/
  no_consecutive : ∀ ⦃u v w : V⦄, M.Adj u v → ¬ M.Adj v w

/-- Every arc matching is loopless. -/
theorem IsArcMatching.isLoopless {D M : _root_.Digraph V} (h : IsArcMatching D M) :
    IsLoopless M :=
  fun _ hvv => h.no_consecutive hvv hvv

/-- The empty digraph is an arc matching of every digraph. -/
theorem IsArcMatching.bot (D : _root_.Digraph V) : IsArcMatching D ⊥ :=
  { le := bot_le
    out_unique := fun _ _ _ h _ => h.elim
    in_unique := fun _ _ _ h _ => h.elim
    no_consecutive := fun _ _ _ h _ => h.elim }

/-- A vertex is matched in `M` if it is incident to an outgoing or incoming arc of `M`. -/
@[expose] def IsMatched (M : _root_.Digraph V) (v : V) : Prop :=
  (∃ w : V, M.Adj v w) ∨ (∃ u : V, M.Adj u v)

/-- Characterization of matched vertices via incident outgoing or incoming arcs. -/
@[simp]
theorem isMatched_iff (M : _root_.Digraph V) (v : V) :
    IsMatched M v ↔ (∃ w : V, M.Adj v w) ∨ (∃ u : V, M.Adj u v) :=
  Iff.rfl

/-- A vertex is unmatched (critical) in `M` if it is incident to no arc of `M`. -/
@[expose] def IsUnmatched (M : _root_.Digraph V) (v : V) : Prop :=
  ¬ IsMatched M v

/-- Characterization of unmatched vertices as the negation of `IsMatched`. -/
@[simp]
theorem isUnmatched_iff_not_isMatched (M : _root_.Digraph V) (v : V) :
    IsUnmatched M v ↔ ¬ IsMatched M v :=
  Iff.rfl

/-- A vertex is matched in `M` iff it is an endpoint of some arc of `M`. -/
theorem isMatched_iff_exists_adj {M : _root_.Digraph V} {v : V} :
    IsMatched M v ↔ ∃ a b, M.Adj a b ∧ (v = a ∨ v = b) := by
  constructor
  · rintro (⟨w, h⟩ | ⟨u, h⟩)
    exacts [⟨v, w, h, Or.inl rfl⟩, ⟨u, v, h, Or.inr rfl⟩]
  · rintro ⟨a, b, h, rfl | rfl⟩
    exacts [Or.inl ⟨b, h⟩, Or.inr ⟨a, h⟩]

/-- A vertex is matched in `M₁ ⊔ M₂` iff it is matched in `M₁` or in `M₂`. -/
theorem isMatched_sup {M₁ M₂ : _root_.Digraph V} {v : V} :
    IsMatched (M₁ ⊔ M₂) v ↔ IsMatched M₁ v ∨ IsMatched M₂ v := by
  simp only [isMatched_iff, Digraph.sup_adj, exists_or]
  tauto

/-- Two arcs of an arc matching that share an endpoint `x` coincide. -/
theorem IsArcMatching.eq_of_adj {D M : _root_.Digraph V} (h : IsArcMatching D M)
    {a b c d x : V} (hab : M.Adj a b) (hcd : M.Adj c d) (hx₁ : x = a ∨ x = b)
    (hx₂ : x = c ∨ x = d) : a = c ∧ b = d := by
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact ⟨rfl, h.out_unique hab hcd⟩
  · exact (h.no_consecutive hcd hab).elim
  · exact (h.no_consecutive hab hcd).elim
  · exact ⟨h.in_unique hab hcd, rfl⟩

/-- A loopless `M ≤ D` whose arcs sharing an endpoint coincide is an arc matching of `D`. -/
theorem IsArcMatching.of_eq_of_adj {D M : _root_.Digraph V} (hle : M ≤ D)
    (hloop : IsLoopless M)
    (heq : ∀ ⦃a b c d x : V⦄, M.Adj a b → M.Adj c d → (x = a ∨ x = b) → (x = c ∨ x = d) →
      a = c ∧ b = d) :
    IsArcMatching D M where
  le := hle
  out_unique _ _ _ h₁ h₂ := (heq h₁ h₂ (Or.inl rfl) (Or.inl rfl)).2
  in_unique _ _ _ h₁ h₂ := (heq h₁ h₂ (Or.inr rfl) (Or.inr rfl)).1
  no_consecutive _ _ _ h₁ h₂ := hloop _ ((heq h₁ h₂ (Or.inr rfl) (Or.inl rfl)).1 ▸ h₁)

/-- The union of arc matchings `M₁` of `D₁` and `M₂` of `D₂` is an arc matching of `D₁ ⊔ D₂`
when every arc of `M₁` sharing an endpoint with an arc of `M₂` coincides with it. -/
theorem IsArcMatching.sup {D₁ D₂ M₁ M₂ : _root_.Digraph V} (h₁ : IsArcMatching D₁ M₁)
    (h₂ : IsArcMatching D₂ M₂)
    (hcross : ∀ ⦃a b c d x : V⦄, M₁.Adj a b → M₂.Adj c d → (x = a ∨ x = b) →
      (x = c ∨ x = d) → a = c ∧ b = d) :
    IsArcMatching (D₁ ⊔ D₂) (M₁ ⊔ M₂) := by
  refine .of_eq_of_adj (sup_le_sup h₁.le h₂.le)
    (fun v hv => hv.elim (h₁.isLoopless v) (h₂.isLoopless v))
    fun a b c d x hab hcd hx₁ hx₂ => ?_
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exact h₁.eq_of_adj hab hcd hx₁ hx₂
  · exact hcross hab hcd hx₁ hx₂
  · exact (hcross hcd hab hx₂ hx₁).imp Eq.symm Eq.symm
  · exact h₂.eq_of_adj hab hcd hx₁ hx₂

/-- The digraph `reverseArcs D M` obtained from `D` by deleting all arcs of `M` in their forward
orientation and inserting their reversals. -/
def reverseArcs (D M : _root_.Digraph V) : _root_.Digraph V where
  Adj u v := (D.Adj u v ∧ ¬ M.Adj u v) ∨ M.Adj v u

@[simp]
theorem reverseArcs_adj (D M : _root_.Digraph V) (u v : V) :
    (reverseArcs D M).Adj u v ↔ (D.Adj u v ∧ ¬ M.Adj u v) ∨ M.Adj v u :=
  Iff.rfl

@[simp]
theorem reverseArcs_bot (D : _root_.Digraph V) : reverseArcs D ⊥ = D := by
  ext u v
  simp [reverseArcs]

/-- A feedback Morse matching of `D` is an arc matching `M` of `D` such that `reverseArcs D M` is
acyclic. -/
structure IsFeedbackMorseMatching (D M : _root_.Digraph V) : Prop where
  /-- The reversed arcs form a vertex-disjoint arc matching of `D`. -/
  isArcMatching : IsArcMatching D M
  /-- Reversing `M` destroys all directed cycles of `D`. -/
  isAcyclic_reverseArcs : Relation.Acyclic (reverseArcs D M).Adj

/-- Only loopless digraphs have feedback Morse matchings, since self-loops cannot belong to an arc
matching and therefore survive in `reverseArcs D M`. -/
theorem IsFeedbackMorseMatching.isLoopless {D M : _root_.Digraph V}
    (h : IsFeedbackMorseMatching D M) : IsLoopless D :=
  fun v hvv =>
    h.isAcyclic_reverseArcs.irrefl v (.single (Or.inl ⟨hvv, h.isArcMatching.isLoopless v⟩))

/-- The subdigraph of `D` consisting of all arcs `(u, v)` of `D` that go backward (`lt v u`) with
respect to a binary relation `lt` on `V`. -/
def backwardArcs (D : _root_.Digraph V) (lt : V → V → Prop) : _root_.Digraph V where
  Adj u v := D.Adj u v ∧ lt v u

@[simp]
theorem backwardArcs_adj (D : _root_.Digraph V) (lt : V → V → Prop) (u v : V) :
    (backwardArcs D lt).Adj u v ↔ D.Adj u v ∧ lt v u :=
  Iff.rfl

/-- A strict total order `lt` on `V` is a feedback Morse order of `D` if its backward arcs form an
arc matching of `D`. -/
structure IsFeedbackMorseOrder (D : _root_.Digraph V) (lt : V → V → Prop) : Prop where
  /-- The relation `lt` is a strict total order on `V`. -/
  isStrictTotalOrder : IsStrictTotalOrder V lt
  /-- The backward arcs of `D` with respect to `lt` form an arc matching. -/
  isArcMatching_backwardArcs : IsArcMatching D (backwardArcs D lt)

/-- On a loopless digraph, every arc of `reverseArcs D (backwardArcs D lt)` goes strictly forward
along `lt`. -/
private theorem reverseArcs_backwardArcs_lt {D : _root_.Digraph V} (hD : IsLoopless D)
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u v : V}
    (h : (reverseArcs D (backwardArcs D lt)).Adj u v) : lt u v := by
  rcases h with ⟨huv, hnot⟩ | ⟨_, hlt⟩
  · rcases trichotomous_of lt u v with hlt | rfl | hgt
    · exact hlt
    · exact (hD u huv).elim
    · exact (hnot ⟨huv, hgt⟩).elim
  · exact hlt

/-- On a loopless digraph, reversing the backward arcs of any strict total order yields an acyclic
digraph. -/
private theorem isAcyclic_reverseArcs_backwardArcs {D : _root_.Digraph V} (hD : IsLoopless D)
    (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    Relation.Acyclic (reverseArcs D (backwardArcs D lt)).Adj :=
  Relation.acyclic_le (fun _ _ h => reverseArcs_backwardArcs_lt hD h)
    of_trans_irrefl

/-- Every feedback Morse order on a loopless digraph induces a feedback Morse matching via its
backward arcs. -/
theorem IsFeedbackMorseOrder.isFeedbackMorseMatching {D : _root_.Digraph V} (hD : IsLoopless D)
    {lt : V → V → Prop} (h : IsFeedbackMorseOrder D lt) :
    IsFeedbackMorseMatching D (backwardArcs D lt) := by
  have := h.isStrictTotalOrder
  exact ⟨h.isArcMatching_backwardArcs, isAcyclic_reverseArcs_backwardArcs hD lt⟩

/-- If a strict order `lt` is a topological extension of `reverseArcs D M` for an arc matching `M`,
then `backwardArcs D lt` coincides identically with `M`. -/
private theorem backwardArcs_eq_of_reverseArcs_lt {D M : _root_.Digraph V} {lt : V → V → Prop}
    [IsStrictOrder V lt] (hstep : ∀ ⦃u v : V⦄, (reverseArcs D M).Adj u v → lt u v)
    (hMD : M ≤ D) : backwardArcs D lt = M := by
  ext u v
  simp only [backwardArcs_adj]
  constructor
  · rintro ⟨huv, hvu_lt⟩
    by_contra hnotM
    have huv_lt : lt u v := hstep (Or.inl ⟨huv, hnotM⟩)
    exact irrefl_of lt u (trans_of lt huv_lt hvu_lt)
  · intro hM
    exact ⟨hMD hM, hstep (Or.inr hM)⟩

/-- Every feedback Morse matching `M` on `D` arises as `backwardArcs D lt` for some feedback Morse
order `lt` on `V`. -/
theorem IsFeedbackMorseMatching.exists_isFeedbackMorseOrder {D M : _root_.Digraph V}
    (h : IsFeedbackMorseMatching D M) :
    ∃ lt : V → V → Prop, IsFeedbackMorseOrder D lt ∧ backwardArcs D lt = M := by
  obtain ⟨lt, hsto, hstep⟩ := exists_strictTotalOrder h.isAcyclic_reverseArcs
  have := hsto
  have heq : backwardArcs D lt = M := backwardArcs_eq_of_reverseArcs_lt hstep h.isArcMatching.le
  refine ⟨lt, ⟨hsto, ?_⟩, heq⟩
  rw [heq]
  exact h.isArcMatching

/-- On a loopless digraph, a subdigraph `M` is a feedback Morse matching if and only if it equals
`backwardArcs D lt` for some feedback Morse order `lt`. -/
theorem isFeedbackMorseMatching_iff_exists_isFeedbackMorseOrder {D M : _root_.Digraph V}
    (hD : IsLoopless D) :
    IsFeedbackMorseMatching D M ↔
      ∃ lt : V → V → Prop, IsFeedbackMorseOrder D lt ∧ backwardArcs D lt = M := by
  refine ⟨IsFeedbackMorseMatching.exists_isFeedbackMorseOrder, ?_⟩
  rintro ⟨lt, hfmo, rfl⟩
  exact hfmo.isFeedbackMorseMatching hD

end MorseDigraph

section UnderlyingTreewidth

variable {V : Type*}

/-- Treewidth of a digraph, measured on its underlying undirected simple graph
`D.toSimpleGraphInclusive`. -/
@[expose] noncomputable def digraphTreewidth (D : _root_.Digraph V) : ℕ :=
  D.toSimpleGraphInclusive.treewidth

end UnderlyingTreewidth

section OrdersAndOptimization

/-- A duplicate-free list `g : List V` is a *total order on a finite vertex set* `X : Finset V` when
its elements are precisely those of `X`. -/
@[expose] def IsVertexOrder {V : Type*} (X : Finset V) (g : List V) : Prop :=
  g.Nodup ∧ ∀ v : V, v ∈ g ↔ v ∈ X

/-- Finite set of all vertex orderings of `X : Finset V`. -/
noncomputable def vertexOrders {V : Type*} [DecidableEq V] (X : Finset V) : Finset (List V) :=
  X.toList.permutations.toFinset

@[simp]
theorem mem_vertexOrders {V : Type*} [DecidableEq V] {X : Finset V} {g : List V} :
    g ∈ vertexOrders X ↔ IsVertexOrder X g := by
  rw [vertexOrders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hperm
    refine ⟨hperm.nodup_iff.mpr (Finset.nodup_toList X), fun v => ?_⟩
    rw [hperm.mem_iff, Finset.mem_toList]
  · rintro ⟨hnodup, hmem⟩
    refine List.perm_of_nodup_nodup_toFinset_eq hnodup (Finset.nodup_toList X) ?_
    ext v
    simp [hmem]

/-- Given a digraph `G` on `V` and an ordering list `π : List V`, the subdigraph of backward arcs
`(u, v)` of `G` with `u, v ∈ π` where `v` precedes `u` in `π` (`u ∈ π` implies `v ∈ π` because
`π.idxOf v < π.idxOf u < π.length`). -/
@[expose] def listBackwardArcs {V : Type*} [DecidableEq V] (G : _root_.Digraph V) (π : List V) :
    _root_.Digraph V where
  Adj u v := G.Adj u v ∧ u ∈ π ∧ π.idxOf v < π.idxOf u

@[simp]
theorem listBackwardArcs_adj {V : Type*} [DecidableEq V] (G : _root_.Digraph V) (π : List V)
    (u v : V) :
    (listBackwardArcs G π).Adj u v ↔ G.Adj u v ∧ u ∈ π ∧ π.idxOf v < π.idxOf u :=
  Iff.rfl

/-- An ordering list `π` of `W : Finset V` is a *feedback Morse order on `(W, G)`* when `π` orders
`W` without duplicates and `listBackwardArcs G π` (which considers only arcs whose endpoints lie in
`W`) is an arc matching of `G`. -/
@[expose] def IsSubgraphFMO {V : Type*} [DecidableEq V] (W : Finset V) (G : _root_.Digraph V)
    (π : List V) : Prop :=
  IsVertexOrder W π ∧ MorseDigraph.IsArcMatching G (listBackwardArcs G π)

/-- Total weight of vertices in `V` that are unmatched (critical) in a subdigraph `M`. -/
noncomputable def unmatchedWeight {V : Type*} [Fintype V] (ω : V → ℝ) (M : _root_.Digraph V) : ℝ :=
  let _ : DecidablePred (MorseDigraph.IsUnmatched M) := Classical.decPred _
  ∑ v ∈ Finset.univ.filter (fun v => MorseDigraph.IsUnmatched M v), ω v

/-- Feedback Morse Matching (FMM) optimum value on a finite digraph `D` with arbitrary real
weights `ω : V → ℝ` (`⊤` if no feedback Morse matching exists). -/
noncomputable def fmmOpt {V : Type*} [Fintype V] (D : _root_.Digraph V) (ω : V → ℝ) : WithTop ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (MorseDigraph.IsFeedbackMorseMatching D) := Classical.decPred _
  (Finset.univ.filter fun M : _root_.Digraph V =>
    MorseDigraph.IsFeedbackMorseMatching D M).inf
    fun M => (unmatchedWeight ω M : WithTop ℝ)

/-- Feedback Morse Order (FMO) optimum value on a finite digraph `D` with weights `ω : V → ℝ`
(`⊤` if infeasible). -/
noncomputable def fmoOpt {V : Type*} [Fintype V] [DecidableEq V] (D : _root_.Digraph V)
    (ω : V → ℝ) : WithTop ℝ :=
  let _ : DecidablePred (IsSubgraphFMO (Finset.univ : Finset V) D) := Classical.decPred _
  ((vertexOrders (Finset.univ : Finset V)).filter fun π =>
    IsSubgraphFMO Finset.univ D π).inf
    fun π => (unmatchedWeight ω (listBackwardArcs D π) : WithTop ℝ)

private theorem exists_vertexOrder_of_strictTotalOrder {V : Type*} [Fintype V] [DecidableEq V]
    (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    ∃ π : List V, IsVertexOrder Finset.univ π ∧
      ∀ u v : V, π.idxOf v < π.idxOf u ↔ lt v u := by
  classical
  let r : V → V → Prop := fun a b => a = b ∨ lt a b
  have _ : Std.Refl r := ⟨fun _ => Or.inl rfl⟩
  have _ : IsTrans V r := ⟨by
    rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (trans_of lt hab hbc)⟩
  have _ : Std.Antisymm r := ⟨by
    rintro a b (hab | hab) (hba | hba)
    · exact hab
    · exact hab
    · exact hba.symm
    · exact (irrefl_of lt a (trans_of lt hab hba)).elim⟩
  have _ : Std.Total r := ⟨fun a b => by
    rcases trichotomous_of lt a b with hab | rfl | hba
    · exact Or.inl (Or.inr hab)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hba)⟩
  let π : List V := (Finset.univ : Finset V).sort r
  have hnodup : π.Nodup := (Finset.univ : Finset V).sort_nodup r
  have hmem : ∀ v : V, v ∈ π ↔ v ∈ (Finset.univ : Finset V) :=
    fun v => (Finset.univ : Finset V).mem_sort r
  have hpair : π.Pairwise r := (Finset.univ : Finset V).pairwise_sort r
  refine ⟨π, ⟨hnodup, hmem⟩, fun u v => ?_⟩
  have hu : u ∈ π := (hmem u).mpr (Finset.mem_univ u)
  have hv : v ∈ π := (hmem v).mpr (Finset.mem_univ v)
  have hu_lt : π.idxOf u < π.length := List.idxOf_lt_length_of_mem hu
  have hv_lt : π.idxOf v < π.length := List.idxOf_lt_length_of_mem hv
  constructor
  · intro hlt_idx
    have hrel : r π[π.idxOf v] π[π.idxOf u] :=
      List.Pairwise.rel_get_of_lt hpair (a := ⟨π.idxOf v, hv_lt⟩) (b := ⟨π.idxOf u, hu_lt⟩) hlt_idx
    simp only [List.getElem_idxOf] at hrel
    rcases hrel with rfl | hvu
    · omega
    · exact hvu
  · intro hvu
    by_contra hnot
    have hle_idx : π.idxOf u ≤ π.idxOf v := not_lt.mp hnot
    rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
    · exact irrefl_of lt u (((List.idxOf_inj hu).mp heq) ▸ hvu)
    · have hrel : r π[π.idxOf u] π[π.idxOf v] :=
        List.Pairwise.rel_get_of_lt hpair (a := ⟨π.idxOf u, hu_lt⟩) (b :=
          ⟨π.idxOf v, hv_lt⟩) hlt_idx
      simp only [List.getElem_idxOf] at hrel
      rcases hrel with rfl | huv
      · exact irrefl_of lt u hvu
      · exact irrefl_of lt u (trans_of lt huv hvu)

/-- Equivalence of the **FMM** and **FMO** optimization problems on loopless finite digraphs. -/
theorem fmmOpt_eq_fmoOpt {V : Type*} [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : MorseDigraph.IsLoopless D) (ω : V → ℝ) :
    fmmOpt D ω = fmoOpt D ω := by
  classical
  unfold fmmOpt fmoOpt
  have hconv : (let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (MorseDigraph.IsFeedbackMorseMatching D) := Classical.decPred _
      (Finset.univ.filter fun M : _root_.Digraph V =>
        MorseDigraph.IsFeedbackMorseMatching D M).inf
        fun M => (unmatchedWeight ω M : WithTop ℝ)) =
      (Finset.univ.filter fun M : _root_.Digraph V =>
        MorseDigraph.IsFeedbackMorseMatching D M).inf
        fun M => (unmatchedWeight ω M : WithTop ℝ) := by
    congr!
  rw [hconv]
  apply le_antisymm
  · refine Finset.le_inf fun π hπ => ?_
    obtain ⟨_, ⟨_, hmem⟩, hmatch⟩ := Finset.mem_filter.mp hπ
    have hinj : Function.Injective (fun v : V => π.idxOf v) := fun a b hab =>
      (List.idxOf_inj ((hmem a).mpr (Finset.mem_univ a))).mp hab
    let lt : V → V → Prop := fun a b => π.idxOf a < π.idxOf b
    have hsto : IsStrictTotalOrder V lt := hinj.isStrictTotalOrder_onFun (· < ·)
    have hback_lt : MorseDigraph.backwardArcs D lt = listBackwardArcs D π := by
      ext u v
      simp [lt, (hmem u).mpr (Finset.mem_univ u)]
    have hfmo : MorseDigraph.IsFeedbackMorseOrder D lt := ⟨hsto, hback_lt ▸ hmatch⟩
    have hfmm : MorseDigraph.IsFeedbackMorseMatching D (listBackwardArcs D π) :=
      hback_lt ▸ hfmo.isFeedbackMorseMatching hD
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfmm⟩)
  · refine Finset.le_inf fun M hM => ?_
    have hfmm : MorseDigraph.IsFeedbackMorseMatching D M := (Finset.mem_filter.mp hM).2
    obtain ⟨lt, hfmo, rfl⟩ := hfmm.exists_isFeedbackMorseOrder
    have := hfmo.isStrictTotalOrder
    obtain ⟨π, hvo, hidx⟩ := exists_vertexOrder_of_strictTotalOrder lt
    have hback : listBackwardArcs D π = MorseDigraph.backwardArcs D lt := by
      ext u v
      simp [hidx, (hvo.2 u).mpr (Finset.mem_univ u)]
    have hπ : π ∈ (vertexOrders (Finset.univ : Finset V)).filter (IsSubgraphFMO Finset.univ D) := by
      refine Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hvo, hvo, ?_⟩
      rw [hback]
      exact hfmo.isArcMatching_backwardArcs
    rw [← hback]
    exact Finset.inf_le hπ

/-- Consistency of a subgraph feedback Morse order `π` on `(W, G)` with a boundary state `(g, U)` on
`X`:
1. `π` is a feedback Morse order on `(W, G)`;
2. `X ⊆ W` and restricting `π` to `X` yields `g`;
3. `U ⊆ X`, and the vertices of `X` matched in `listBackwardArcs G π` are precisely `U`. -/
@[expose] def IsConsistentRFMO {V : Type*} [DecidableEq V] (W : Finset V) (G : _root_.Digraph V)
    (X : Finset V) (g : List V) (U : Finset V) (π : List V) : Prop :=
  IsSubgraphFMO W G π ∧
    X ⊆ W ∧
    π.filter (· ∈ X) = g ∧
    U ⊆ X ∧
    ∀ x ∈ X, x ∈ U ↔ MorseDigraph.IsMatched (listBackwardArcs G π) x

/-- Total weight of vertices in `W \ X` that are unmatched in `listBackwardArcs G π`. -/
@[expose] noncomputable def rfmoCost {V : Type*} [DecidableEq V] (ω : V → ℝ) (W X : Finset V)
    (G : _root_.Digraph V) (π : List V) : ℝ :=
  let _ : DecidablePred (MorseDigraph.IsUnmatched (listBackwardArcs G π)) := Classical.decPred _
  ∑ v ∈ (W \ X).filter (fun v => MorseDigraph.IsUnmatched (listBackwardArcs G π) v), ω v

/-- Summation formula for `rfmoCost` under any decidability instance on `IsUnmatched`. -/
theorem rfmoCost_eq_sum {V : Type*} [DecidableEq V] (ω : V → ℝ) (W X : Finset V)
    (G : _root_.Digraph V) (π : List V)
    [DecidablePred (MorseDigraph.IsUnmatched (listBackwardArcs G π))] :
    rfmoCost ω W X G π =
      ∑ v ∈ (W \ X).filter (fun v => MorseDigraph.IsUnmatched (listBackwardArcs G π) v),
        ω v := by
  unfold rfmoCost
  congr!

/-- *Restricted Feedback
Morse Order (R-FMO)* optimum value on `(W, G, ω)` with boundary `(X, g, U)` (`⊤` if infeasible). -/
@[expose] noncomputable def rfmoOpt {V : Type*} [DecidableEq V] (W : Finset V)
    (G : _root_.Digraph V)
    (ω : V → ℝ) (X : Finset V) (g : List V) (U : Finset V) : WithTop ℝ :=
  let _ : DecidablePred (IsConsistentRFMO W G X g U) := Classical.decPred _
  ((vertexOrders W).filter fun π => IsConsistentRFMO W G X g U π).inf
    fun π => (rfmoCost ω W X G π : WithTop ℝ)

/-- Every consistent R-FMO order witnesses an upper bound on `rfmoOpt`. -/
theorem rfmoOpt_le_of_consistent {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V} {π : List V}
    (hπ : IsConsistentRFMO W G X g U π) :
    rfmoOpt W G ω X g U ≤ (rfmoCost ω W X G π : WithTop ℝ) := by
  classical
  unfold rfmoOpt
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hπ.1.1, hπ⟩)

/-- Lower-bound characterization of `rfmoOpt`: `c ≤ rfmoOpt ...` iff `c` bounds the cost of every
consistent R-FMO order. -/
theorem le_rfmoOpt_iff {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V} {c : WithTop ℝ} :
    c ≤ rfmoOpt W G ω X g U ↔
      ∀ π : List V, IsConsistentRFMO W G X g U π → c ≤ (rfmoCost ω W X G π : WithTop ℝ) := by
  classical
  unfold rfmoOpt
  rw [Finset.le_inf_iff]
  constructor
  · intro h π hπ
    exact h π (Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hπ.1.1, hπ⟩)
  · intro h π hmem
    exact h π (Finset.mem_filter.mp hmem).2

/-- When `rfmoOpt` is not `⊤`, it is attained by some consistent R-FMO order. -/
theorem exists_consistent_eq_rfmoOpt {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V}
    (hne : rfmoOpt W G ω X g U ≠ ⊤) :
    ∃ π : List V, IsConsistentRFMO W G X g U π ∧
      rfmoOpt W G ω X g U = (rfmoCost ω W X G π : WithTop ℝ) := by
  let _ : DecidablePred (IsConsistentRFMO W G X g U) := Classical.decPred _
  unfold rfmoOpt at hne ⊢
  dsimp only at hne ⊢
  set S := (vertexOrders W).filter fun π => IsConsistentRFMO W G X g U π
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hne
    exact hne rfl
  obtain ⟨π, hπ, hmin⟩ :=
    Finset.exists_mem_eq_inf S hSne (fun π => (rfmoCost ω W X G π : WithTop ℝ))
  exact ⟨π, (Finset.mem_filter.mp hπ).2, hmin⟩

/-- `rfmoOpt` equals `⊤` when no consistent R-FMO order exists. -/
theorem rfmoOpt_eq_top_of_forall_not_consistent {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V}
    (hnone : ∀ π : List V, ¬ IsConsistentRFMO W G X g U π) :
    rfmoOpt W G ω X g U = ⊤ :=
  top_unique (le_rfmoOpt_iff.mpr fun π hπ => (hnone π hπ).elim)

/-- At an empty boundary `X = ∅`, `rfmoOpt` on `(Finset.univ, D)` coincides with the global
`fmoOpt D ω`. -/
theorem rfmoOpt_empty_eq_fmoOpt {V : Type*} [Fintype V] [DecidableEq V]
    (D : _root_.Digraph V) (ω : V → ℝ) :
    rfmoOpt Finset.univ D ω ∅ [] ∅ = fmoOpt D ω := by
  classical
  unfold rfmoOpt fmoOpt
  refine Finset.inf_congr ?_ fun π _ => ?_
  · ext π
    simp [IsConsistentRFMO]
  · simp [rfmoCost, unmatchedWeight]

end OrdersAndOptimization

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
