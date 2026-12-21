/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.Digraph.Finite
public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Relation.Acyclic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Degree Layered DAG Partitioning via Edge-Subdivision Cables

This module formalizes the combinatorial rounded cable-construction bounds of Shalunov's
low-degree DAG partitioning construction ([Shalunov2026], §§3.1–3.2; corresponding to §3,
Lemma 15, clauses (1)–(3), and its `d' = 2` specialization in §1, Lemma 5).

Given a finite acyclic digraph `G` (`Relation.Acyclic G.Adj`) on `s = Fintype.card V` vertices of
maximum in-degree at most `d > 0`, target quotient in-degree `d' ≤ d + 1`, and block size `b` with
`d ≤ (d' - 1) * b` (which automatically forces `2 ≤ d'` and `1 ≤ b`), partitioning a topological
order into initial intervals of width `b₀ = ⌊(d' - 1) * b / d⌋` and subdividing long inter-block
edges into `d' - 1` parallel cable chains of bandwidth `b` yields a multi-step edge subdivision
`G'` and partition `P` such that:

* every block has cardinality at most `b`;
* every vertex of the quotient digraph `G' / P` has in-degree at most `d'`;
* `G' / P` is a strictly layered `Cslib.LayeredDigraph` with layers strictly below
  `Cslib.ForMathlib.Digraph.cableNumLayers s d d' b = ⌈s / b₀⌉`.

## Scope and provenance

Relative to [Shalunov2026], §1 Lemma 5 (`< d * s / b`) and §3 Lemma 15
(`≤ (d / (d' - 1)) * (s / b)` plus `O(log s)`-space computability), this purely combinatorial
digraph module establishes the rounded cable-construction bounds of §§3.1–3.2 and explicitly leaves
two parts of the published statements open:

1. **Integer-rounded layer and path-length bounds (unrounded Lemma 5 / Lemma 15(3) bounds open).**
   The main theorems prove the exact rounded layer count
   `Cslib.ForMathlib.Digraph.cableNumLayers s d d' b = ⌈s / ⌊(d' - 1) * b / d⌋⌉` produced by the
   §3.1 cable construction, which is strictly weaker than the unrounded published statements on
   non-divisible parameters (e.g., `s = 4, d = 2, b = 3` gives `< 4` rather than §1 Lemma 5's
   `< 8/3`, and `s = 3, d = d' = 2, b = 3` gives `3` layers rather than §3 Lemma 15(3)'s `2`).
   `Cslib.ForMathlib.Digraph.cableNumLayers_sub_one_lt` and
   `Cslib.ForMathlib.Digraph.cableNumLayers_eq` recover the unrounded rational bound
   `(d / (d' - 1)) * (s / b)` under divisibility (`d ∣ (d' - 1) * b`, and
   `initBlockSize d d' b ∣ s`), while `Cslib.ForMathlib.Digraph.cableNumLayers_le` gives the
   unconditional bound `≤ 2 * d * s / ((d' - 1) * b) + 1`. Proving the unrounded bounds of §1
   Lemma 5 and §3 Lemma 15(3) for non-divisible parameters remains open.
2. **Purely combinatorial scope (`O(log s)`-space computability open).**
   `Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition` and
   `Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition_two` make no `O(log s)`-space
   computability claim for the subdivision/partition construction of §3 Lemma 15 (deliberate
   combinatorial boundary of this graph-theoretic module; the logspace computability clause
   remains open).

Shalunov's separate companion Lean repository
(`Yakov-Shalunov/space-complexity-circuiteval-formalization`) likewise formalizes the
combinatorial clauses with the rounded layer count `⌈s / b₀⌉`, using a custom predecessor-finset
DAG representation assumed topologically sorted and direct subdivision maps. The development here
is an independent formalization built on Mathlib's `Digraph`, `Cslib.LayeredDigraph`,
`Digraph.inNeighbors`/`Digraph.inDegree`, and `Relation.Acyclic`, proving topological ordering
and showing that the explicit multi-step cable subdivision realizes the inductive single-edge
subdivision predicate `Cslib.ForMathlib.Digraph.IsSubdivision`.

## Main definitions

* `Cslib.ForMathlib.Digraph.quotientDigraph`: quotient digraph `G / P` with parallel edges
  collapsed and self-loops removed.
* `Cslib.ForMathlib.Digraph.IsSingleSubdivision`, `Cslib.ForMathlib.Digraph.IsSubdivision`:
  single-step and inductive multi-step edge subdivisions preserving original vertex labels via
  `ι : V ↪ V'`.
* `Cslib.ForMathlib.Digraph.initBlockSize`, `Cslib.ForMathlib.Digraph.cableNumLayers`: initial
  block size `b₀ = ⌊(d' - 1) * b / d⌋` and rounded layer count `⌈s / b₀⌉`.

## Main results

* `Cslib.ForMathlib.Digraph.IsSubdivision.trans`,
  `Cslib.ForMathlib.Digraph.IsSubdivision.transGen_lift`: transitivity and directed path lifting
  for edge subdivisions.
* `Cslib.ForMathlib.Digraph.cableNumLayers_le`,
  `Cslib.ForMathlib.Digraph.cableNumLayers_sub_one_lt`,
  `Cslib.ForMathlib.Digraph.cableNumLayers_eq`: unconditional upper bound and divisibility-case
  bounds relating `cableNumLayers` to `(d / (d' - 1)) * (s / b)`.
* `Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition`: combinatorial rounded
  cable-construction partition ([Shalunov2026], §§3.1–3.2, matching clauses (1)–(2) of §3, Lemma
  15 with rounded layer count `< ⌈s / ⌊(d' - 1) * b / d⌋⌉` in place of the unrounded clause (3)
  bound and without the `O(log s)`-space computability clause).
* `Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition_two`: `d' = 2` specialization of the
  §§3.1–3.2 cable construction with rounded directed path-length bound `< ⌈s / ⌊b / d⌋⌉` (rounded
  form of [Shalunov2026], §1, Lemma 5).

## References

* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*][Shalunov2026],
  §1 (Lemma 5) and §3 (Lemma 15)
-/

public section

namespace Cslib.ForMathlib.Digraph

open _root_.Digraph
open Cslib.ForMathlib.Relation.Acyclic (exists_rank)

universe u

/-! ### Quotients and Topological Sort -/

/-- The quotient digraph `G / P` with respect to a partition map `P : V → Q`: parts
`q₁ ≠ q₂` are connected iff some `u, v` with `P u = q₁`, `P v = q₂` satisfy `G.Adj u v`.
Duplicate edges are collapsed and self-loops are discarded. -/
@[expose] def quotientDigraph {V Q : Type*} (G : Digraph V) (P : V → Q) : Digraph Q where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v, P u = q₁ ∧ P v = q₂ ∧ G.Adj u v

/-- Decidability of adjacency in `quotientDigraph G P`. -/
instance instDecidableRelQuotientDigraph {V Q : Type*} [Fintype V] [DecidableEq Q]
    (G : Digraph V) [DecidableRel G.Adj] (P : V → Q) :
    DecidableRel (quotientDigraph G P).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ ∃ _ _, _))

/-- Every finite acyclic digraph admits a topological ordering `V ≃ Fin (Fintype.card V)`. -/
private theorem exists_topologicalOrder {V : Type*} [Fintype V] {G : Digraph V}
    (hDAG : Relation.Acyclic G.Adj) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, G.Adj u v → e u < e v := by
  classical
  obtain ⟨rk, -, hrk⟩ :=
    exists_rank hDAG Finset.univ fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let e₀ := Fintype.equivFin V
  let n := Fintype.card V
  let key : V → ℕ := fun v ↦ rk v * n + (e₀ v).val
  have hkey_inj : Function.Injective key := fun a b h ↦ by
    have h1 := congrArg (· % n) h
    simp only [key, Nat.mul_add_mod_self_right] at h1
    rw [Nat.mod_eq_of_lt (e₀ a).isLt, Nat.mod_eq_of_lt (e₀ b).isLt] at h1
    exact e₀.injective (Fin.ext h1)
  have hkey_lt : ∀ u v, G.Adj u v → key u < key v := fun u v huv ↦ by
    have := hrk u v huv
    have := (e₀ u).isLt
    dsimp only [key]
    nlinarith
  let img := Finset.univ.image key
  let ord : Fin n ≃o img :=
    img.orderIsoOfFin ((Finset.card_image_of_injective _ hkey_inj).trans (Finset.card_univ))
  let toImg : V ≃ img :=
    Equiv.ofBijective (fun v ↦ ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩)
      ⟨fun _ _ h ↦ hkey_inj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨v, rfl⟩⟩
  refine ⟨toImg.trans ord.symm.toEquiv, fun u v huv ↦ ord.lt_iff_lt.mp ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply]
  exact (ord.apply_symm_apply _).symm ▸ (ord.apply_symm_apply _).symm ▸ hkey_lt u v huv

/-! ### Edge Subdivisions -/

/-- A single edge subdivision step: replace one edge `e = (u₀, v₀)` of `G` by a fresh
vertex `w` and edges `(u₀, w), (w, v₀)`, embedding `V` into `V'` via `ι`. -/
@[expose] def IsSingleSubdivision {V V' : Type*} (G : Digraph V) (G' : Digraph V')
    (ι : V ↪ V') : Prop :=
  ∃ (u₀ v₀ : V) (w : V'),
    G.Adj u₀ v₀ ∧
    (∀ x : V, ι x ≠ w) ∧
    (∀ y : V', y = w ∨ ∃ x : V, ι x = y) ∧
    ∀ a b : V',
      G'.Adj a b ↔
        (∃ x y : V, ι x = a ∧ ι y = b ∧ G.Adj x y ∧ ¬(x = u₀ ∧ y = v₀)) ∨
        (a = ι u₀ ∧ b = w) ∨
        (a = w ∧ b = ι v₀)

/-- A digraph `G'` is a subdivision of `G` preserving original vertex labels via `ι : V ↪ V'`
if `G'` is obtained from `G` by `0` or more single-edge subdivisions (up to vertex relabeling). -/
inductive IsSubdivision : ∀ {V V' : Type u}, Digraph V → Digraph V' → (V ↪ V') → Prop
  /-- Every digraph is a zero-step subdivision of itself. -/
  | refl {V : Type u} (G : Digraph V) : IsSubdivision G G (Function.Embedding.refl V)
  /-- Composing a subdivision with a single-edge subdivision yields a subdivision. -/
  | step {V V₁ V₂ : Type u} {G : Digraph V} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
      {ι₁ : V ↪ V₁} {ι₂ : V₁ ↪ V₂}
      (h₁ : IsSubdivision G G₁ ι₁) (h₂ : IsSingleSubdivision G₁ G₂ ι₂) :
      IsSubdivision G G₂ (ι₁.trans ι₂)
  /-- Relabeling vertices of a subdivision along a digraph isomorphism yields a subdivision. -/
  | iso {V V₁ V₂ : Type u} {G : Digraph V} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
      {ι₁ : V ↪ V₁} (h₁ : IsSubdivision G G₁ ι₁) (e : V₁ ≃ V₂)
      (hadj : ∀ a b : V₁, G₁.Adj a b ↔ G₂.Adj (e a) (e b)) :
      IsSubdivision G G₂ (ι₁.trans e.toEmbedding)

/-- Edge subdivision is transitive along embedding composition. -/
theorem IsSubdivision.trans {A B C : Type u} {DA : Digraph A} {DB : Digraph B} {DC : Digraph C}
    {f : A ↪ B} {g : B ↪ C}
    (h₁ : IsSubdivision DA DB f) (h₂ : IsSubdivision DB DC g) :
    IsSubdivision DA DC (f.trans g) := by
  induction h₂ with
  | refl _ => simpa using h₁
  | step _ hstep ih =>
    rw [← Function.Embedding.trans_assoc]
    exact IsSubdivision.step (ih h₁) hstep
  | iso _ eq hadj ih =>
    rw [← Function.Embedding.trans_assoc]
    exact IsSubdivision.iso (ih h₁) eq hadj

private theorem isSingleSubdivision_transGen_lift {V₁ V₂ : Type u}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {ι : V₁ ↪ V₂}
    (h₂ : IsSingleSubdivision G₁ G₂ ι) {x y : V₁} (hp : Relation.TransGen G₁.Adj x y) :
    Relation.TransGen G₂.Adj (ι x) (ι y) := by
  obtain ⟨u₀, v₀, w, hrest⟩ := h₂
  have hadj := hrest.2.2.2
  refine Relation.TransGen.lift' ι (fun a b hab ↦ ?_) _ _ hp
  by_cases heq : a = u₀ ∧ b = v₀
  · rcases heq with ⟨rfl, rfl⟩
    exact Relation.TransGen.tail
      (Relation.TransGen.single ((hadj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      ((hadj _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Relation.TransGen.single ((hadj _ _).mpr (Or.inl ⟨a, b, rfl, rfl, hab, heq⟩))

/-- Every edge of `G` lifts to a directed path of length `≥ 1` in any subdivision `G'`. -/
theorem IsSubdivision.transGen_lift {V V' : Type u} {G : Digraph V} {G' : Digraph V'}
    {ι : V ↪ V'} (hsub : IsSubdivision G G' ι) :
    ∀ {u v : V}, G.Adj u v → Relation.TransGen G'.Adj (ι u) (ι v) := by
  induction hsub with
  | refl _ => exact fun huv ↦ Relation.TransGen.single huv
  | step _ h₂ ih => exact fun huv ↦ isSingleSubdivision_transGen_lift h₂ (ih huv)
  | iso _ e hadj ih =>
    exact fun huv ↦ Relation.TransGen.lift e (fun a b h ↦ (hadj a b).mp h) _ _ (ih huv)

/-- Helper: adding a single vertex `Option V` to subdivide edge `(u₀, v₀)` yields an
`IsSingleSubdivision` step. -/
private def subdivideOneDigraph {V : Type u} (G : Digraph V) (u₀ v₀ : V) :
    Digraph (Option V) where
  Adj a b :=
    (∃ x y : V, some x = a ∧ some y = b ∧ G.Adj x y ∧ ¬(x = u₀ ∧ y = v₀)) ∨
    (a = some u₀ ∧ b = none) ∨
    (a = none ∧ b = some v₀)

private theorem isSingleSubdivision_subdivideOne {V : Type u} (G : Digraph V) {u₀ v₀ : V}
    (h : G.Adj u₀ v₀) :
    IsSingleSubdivision G (subdivideOneDigraph G u₀ v₀) ⟨Option.some, Option.some_injective V⟩ :=
  ⟨u₀, v₀, none, h, fun _ ↦ Option.some_ne_none _,
    fun y ↦ match y with | none => Or.inl rfl | some x => Or.inr ⟨x, rfl⟩,
    fun _ _ ↦ Iff.rfl⟩

/-! ### Explicit Edge-Subdivision Graph and Proof of `IsSubdivision` -/

/-- Vertex type obtained by replacing each edge `e = (u, v)` of `G` with a directed chain of
`len u v` fresh internal vertices (labeled `len u v, ..., 1` from `u` toward `v`). -/
private inductive MultiSubVertex {V : Type u} (G : Digraph V) (len : V → V → ℕ) : Type u
  | orig (v : V)
  | sub (u v : V) (h : G.Adj u v) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ len u v)

/-- Equivalence between `MultiSubVertex G len` and the disjoint union of original vertices and
subdivision positions along arcs of `G`. -/
private def multiSubVertexEquiv {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    MultiSubVertex G len ≃ V ⊕ Σ e : {p : V × V // G.Adj p.1 p.2}, Fin (len e.val.1 e.val.2) where
  toFun
    | .orig v => .inl v
    | .sub u v h k hk1 hk2 => .inr ⟨⟨(u, v), h⟩, ⟨k - 1, by dsimp only; omega⟩⟩
  invFun
    | .inl v => .orig v
    | .inr ⟨⟨(u, v), h⟩, ⟨k, hk⟩⟩ =>
      .sub u v h (k + 1) (Nat.succ_pos k) (by dsimp only at hk; omega)
  left_inv x := by
    cases x with
    | orig _ => rfl
    | sub u v h k hk1 hk2 =>
      dsimp only
      have hk : k - 1 + 1 = k := by omega
      congr 1
  right_inv x := by
    rcases x with v | ⟨⟨⟨u, v⟩, h⟩, ⟨k, hk⟩⟩
    · rfl
    · simp

private instance instDecidableEqMultiSubVertex {V : Type u} [DecidableEq V]
    (G : Digraph V) (len : V → V → ℕ) : DecidableEq (MultiSubVertex G len) :=
  (multiSubVertexEquiv G len).decidableEq

private instance instFintypeMultiSubVertex {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (len : V → V → ℕ) :
    Fintype (MultiSubVertex G len) :=
  Fintype.ofEquiv _ (multiSubVertexEquiv G len).symm

/-- The digraph obtained by subdividing each edge `(u, v)` of `G` exactly `len u v` times. -/
private def multiSubDigraph {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    Digraph (MultiSubVertex G len) where
  Adj a b :=
    match a, b with
    | .orig u, .orig v => G.Adj u v ∧ len u v = 0
    | .orig u, .sub u' v' _ k _ _ => u = u' ∧ k = len u' v'
    | .sub u v _ k _ _, .sub u' v' _ k' _ _ => u = u' ∧ v = v' ∧ k = k' + 1
    | .sub _ v _ k _ _, .orig v' => v = v' ∧ k = 1

private instance instDecidableRelMultiSubDigraph {V : Type u} [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (len : V → V → ℕ) :
    DecidableRel (multiSubDigraph G len).Adj
  | .orig u, .orig v => inferInstanceAs (Decidable (G.Adj u v ∧ len u v = 0))
  | .orig u, .sub u' v' _ k _ _ => inferInstanceAs (Decidable (u = u' ∧ k = len u' v'))
  | .sub u v _ k _ _, .sub u' v' _ k' _ _ =>
    inferInstanceAs (Decidable (u = u' ∧ v = v' ∧ k = k' + 1))
  | .sub _ v _ k _ _, .orig v' => inferInstanceAs (Decidable (v = v' ∧ k = 1))

/-- Embedding of original vertices into `MultiSubVertex G len`. -/
private def multiSubEmbed {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    V ↪ MultiSubVertex G len :=
  ⟨MultiSubVertex.orig, fun _ _ h ↦ by cases h; rfl⟩

/-- Incrementing `len u₀ v₀` by `1` on an edge `(u₀, v₀)` corresponds to one single-edge
subdivision step (subdividing the first edge leaving `orig u₀`, inserting the new vertex at
index `len u₀ v₀ + 1` so all existing subdivision indices stay unchanged). -/
private theorem isSubdivision_multiSub_step {V : Type u} [DecidableEq V]
    (G : Digraph V) (len : V → V → ℕ) (u₀ v₀ : V) (h₀ : G.Adj u₀ v₀)
    (hsub : IsSubdivision G (multiSubDigraph G len) (multiSubEmbed G len)) :
    let len' : V → V → ℕ := fun u v ↦ if u = u₀ ∧ v = v₀ then len u v + 1 else len u v
    IsSubdivision G (multiSubDigraph G len') (multiSubEmbed G len') := by
  intro len'
  let dst : MultiSubVertex G len :=
    if hlen : 0 < len u₀ v₀ then .sub u₀ v₀ h₀ (len u₀ v₀) hlen le_rfl else .orig v₀
  have horig_dst : ∀ v, MultiSubVertex.orig v = dst ↔ v = v₀ ∧ len u₀ v₀ = 0 := fun v ↦ by
    dsimp only [dst]
    split_ifs with hlen <;> simp [show len u₀ v₀ = 0 ↔ ¬ 0 < len u₀ v₀ by omega, hlen]
  have hsub_dst : ∀ u v h k hk1 hk2,
      MultiSubVertex.sub u v h k hk1 hk2 = dst ↔ u = u₀ ∧ v = v₀ ∧ k = len u₀ v₀ :=
    fun u v h k hk1 hk2 ↦ by
      dsimp only [dst]
      split_ifs with hlen
      · simp
      · exact ⟨fun h' ↦ (nomatch h'), fun ⟨rfl, rfl, hk⟩ ↦ by omega⟩
  have hdst_adj : (multiSubDigraph G len).Adj (.orig u₀) dst := by
    dsimp only [dst]
    split_ifs with hlen <;>
      simp [multiSubDigraph, show ¬ 0 < len u₀ v₀ → len u₀ v₀ = 0 by omega, *]
  have hlen_le : ∀ u v, len u v ≤ len' u v := fun u v ↦ by
    dsimp only [len']
    split_ifs <;> omega
  have hlen'_eq : len' u₀ v₀ = len u₀ v₀ + 1 := by simp [len']
  let e : Option (MultiSubVertex G len) ≃ MultiSubVertex G len' :=
    { toFun := fun
        | none => .sub u₀ v₀ h₀ (len u₀ v₀ + 1) (by omega) (by rw [hlen'_eq])
        | some (.orig v) => .orig v
        | some (.sub u v h k hk1 hk2) => .sub u v h k hk1 (hk2.trans (hlen_le u v))
      invFun := fun
        | .orig v => some (.orig v)
        | .sub u v h k hk1 hk2 =>
          if hk : k ≤ len u v then some (.sub u v h k hk1 hk) else none
      left_inv := fun
        | none => by simp
        | some (.orig _) => rfl
        | some (.sub _ _ _ _ _ hk2) => by simp [hk2]
      right_inv := fun
        | .orig _ => rfl
        | .sub u v h k hk1 hk2 => by
          dsimp only
          split_ifs with hk
          · rfl
          · obtain ⟨rfl, rfl⟩ : u = u₀ ∧ v = v₀ := by_contra fun hne ↦ by
              have : len' u v = len u v := by simp [len', hne]
              omega
            obtain rfl : k = len u v + 1 := by
              rw [hlen'_eq] at hk2
              omega
            rfl }
  have hcomp : ((multiSubEmbed G len).trans ⟨Option.some, Option.some_injective _⟩).trans
      e.toEmbedding = multiSubEmbed G len' := Function.Embedding.ext fun _ ↦ rfl
  rw [← hcomp]
  refine IsSubdivision.iso
    (IsSubdivision.step hsub (isSingleSubdivision_subdivideOne _ hdst_adj)) e fun a b ↦ ?_
  cases a with
  | none =>
    cases b with
    | none => simp [subdivideOneDigraph, e, multiSubDigraph]
    | some y =>
      cases y <;> simp [subdivideOneDigraph, horig_dst, hsub_dst, e, multiSubDigraph, eq_comm]
  | some x =>
    cases b with
    | none =>
      cases x with
      | orig u => simp [subdivideOneDigraph, e, multiSubDigraph, hlen'_eq]
      | sub u v h k hk1 hk2 =>
        refine ⟨fun h' ↦ by simp [subdivideOneDigraph] at h', fun h' ↦ ?_⟩
        obtain ⟨rfl, rfl, hk⟩ : u = u₀ ∧ v = v₀ ∧ k = len u₀ v₀ + 1 + 1 := h'
        omega
    | some y =>
      rw [show (subdivideOneDigraph (multiSubDigraph G len) (.orig u₀) dst).Adj (some x) (some y) ↔
          (multiSubDigraph G len).Adj x y ∧ ¬(x = .orig u₀ ∧ y = dst) by simp [subdivideOneDigraph]]
      cases x with
      | orig u =>
        cases y with
        | orig v =>
          simp only [e, Equiv.coe_fn_mk, multiSubDigraph, MultiSubVertex.orig.injEq,
            horig_dst, len']
          by_cases huv : u = u₀ ∧ v = v₀
          · rcases huv with ⟨rfl, rfl⟩
            simp
          · exact ⟨fun h ↦ by simpa [huv] using h.1,
              fun h ↦ ⟨by simpa [huv] using h, fun ⟨hu, hv, _⟩ ↦ huv ⟨hu, hv⟩⟩⟩
        | sub u' v' h' k' hk1' hk2' =>
          simp only [e, Equiv.coe_fn_mk, multiSubDigraph, MultiSubVertex.orig.injEq,
            hsub_dst, len']
          by_cases huv : u' = u₀ ∧ v' = v₀
          · rcases huv with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            exact ⟨fun ⟨⟨rfl, hk⟩, hne⟩ ↦ absurd ⟨rfl, trivial, trivial, hk⟩ hne,
              fun ⟨_, hk⟩ ↦ by omega⟩
          · simp only [huv, ↓reduceIte]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, hu', hv', _⟩ ↦ huv ⟨hu', hv'⟩⟩⟩
      | sub u v h k hk1 hk2 =>
        cases y <;> simp [e, multiSubDigraph]

/-- For any finite digraph `G` and nonnegative edge-subdivision counts `len : V → V → ℕ`,
`multiSubDigraph G len` is a subdivision of `G` in the inductive multi-step sense. -/
private theorem isSubdivision_multiSubDigraph {V : Type u} [Finite V]
    (G : Digraph V) (len : V → V → ℕ)
    (hzero : ∀ u v, ¬ G.Adj u v → len u v = 0) :
    IsSubdivision G (multiSubDigraph G len) (multiSubEmbed G len) := by
  classical
  let := Fintype.ofFinite V
  suffices h : ∀ N : ℕ, ∀ (f : V → V → ℕ),
      (∀ u v, ¬ G.Adj u v → f u v = 0) → (∑ u : V, ∑ v : V, f u v) = N →
      IsSubdivision G (multiSubDigraph G f) (multiSubEmbed G f) from h _ len hzero rfl
  intro N
  induction N with
  | zero =>
    intro f _ hsum
    have hf0 : ∀ u v, f u v = 0 := fun u v ↦
      Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hsum u (Finset.mem_univ u)) v
        (Finset.mem_univ v)
    let e : V ≃ MultiSubVertex G f :=
      { toFun := MultiSubVertex.orig
        invFun := fun
          | .orig v => v
          | .sub u v _ k hk1 hk2 => absurd (hf0 u v ▸ hk2) (by omega)
        left_inv := fun _ ↦ rfl
        right_inv := fun
          | .orig _ => rfl
          | .sub u v _ k hk1 hk2 => absurd (hf0 u v ▸ hk2) (by omega) }
    rw [show multiSubEmbed G f = (Function.Embedding.refl V).trans e.toEmbedding from
      Function.Embedding.ext fun _ ↦ rfl]
    exact IsSubdivision.iso (IsSubdivision.refl G) e fun _ _ ↦ by simp [e, multiSubDigraph, hf0]
  | succ N ih =>
    intro f hfzero hsum
    have hpos : ∃ u₀ v₀, 0 < f u₀ v₀ := by_contra fun hall ↦ by
      push Not at hall
      have h0 : ∑ u : V, ∑ v : V, f u v = 0 := Finset.sum_eq_zero fun u _ ↦
        Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hall u v)
      omega
    obtain ⟨u₀, v₀, hpos0⟩ := hpos
    have hadj0 : G.Adj u₀ v₀ := by_contra fun hna ↦ absurd (hfzero u₀ v₀ hna) (by omega)
    let f' : V → V → ℕ := fun u v ↦ if u = u₀ ∧ v = v₀ then f u v - 1 else f u v
    have hf'zero : ∀ u v, ¬ G.Adj u v → f' u v = 0 := fun u v hna ↦ by
      dsimp only [f']
      split_ifs <;> simp [hfzero u v hna]
    have hsum' : ∑ u : V, ∑ v : V, f' u v = N := by
      have hf_split : ∀ u v,
          f u v = f' u v + if u = u₀ then (if v = v₀ then 1 else 0) else 0 := fun u v ↦ by
        dsimp only [f']
        by_cases hu : u = u₀ <;> by_cases hv : v = v₀
        · subst hu
          subst hv
          simp only [and_self, ↓reduceIte]
          omega
        · simp [hu, hv]
        · simp [hu]
        · simp [hu]
      simp_rw [hf_split, Finset.sum_add_distrib] at hsum
      have hdelta : (∑ u : V, ∑ v : V, if u = u₀ then (if v = v₀ then 1 else 0) else 0) = 1 := by
        simp [Finset.sum_ite_eq']
      omega
    have hstep := isSubdivision_multiSub_step G f' u₀ v₀ hadj0 (ih f' hf'zero hsum')
    have hfeq : (fun u v ↦ if u = u₀ ∧ v = v₀ then f' u v + 1 else f' u v) = f := by
      funext u v
      dsimp only [f']
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        omega
      · rfl
    rwa [hfeq] at hstep

/-! ### Cable Subdivision and Partition Construction -/

private theorem pos_of_le_sub_one_mul {d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b) :
    2 ≤ d' ∧ 0 < b := by
  have h1 : 0 < d' - 1 := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hd hb)
  exact ⟨by omega, Nat.pos_of_mul_pos_left (lt_of_lt_of_le hd hb)⟩

/-- Initial block size `b₀ = ⌊(d' - 1) * b / d⌋`. -/
@[expose] def initBlockSize (d d' b : ℕ) : ℕ := (d' - 1) * b / d

/-- Layer count `⌈s / b₀⌉` of the cable construction. -/
@[expose] def cableNumLayers (s d d' b : ℕ) : ℕ :=
  let b₀ := initBlockSize d d' b
  (s + b₀ - 1) / b₀

section CableConstruction

variable {s : ℕ} (G : Digraph (Fin s)) [DecidableRel G.Adj]

/-- Incoming-edge rank of `u` among incoming neighbors of `v` in `G`. -/
private def inEdgeRank (u v : Fin s) : ℕ :=
  ((G.inNeighbors v).filter fun w ↦ w < u).card

private theorem inEdgeRank_lt_of_lt {u₁ u₂ v : Fin s} (h₁ : G.Adj u₁ v) (hlt : u₁ < u₂) :
    inEdgeRank G u₁ v < inEdgeRank G u₂ v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u₁, Finset.mem_filter.mpr ⟨mem_inNeighbors.mpr h₁, hlt⟩, by simp⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hlt⟩

private theorem inEdgeRank_lt_inDegree {u v : Fin s} (h : G.Adj u v) :
    inEdgeRank G u v < G.inDegree v := by
  rw [← card_inNeighbors]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨u, mem_inNeighbors.mpr h, by simp⟩

private theorem inEdgeRank_injective {v u₁ u₂ : Fin s} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v)
    (heq : inEdgeRank G u₁ v = inEdgeRank G u₂ v) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (inEdgeRank_lt_of_lt G h₁ hlt))
  · rfl
  · exact absurd heq (Nat.ne_of_gt (inEdgeRank_lt_of_lt G h₂ hgt))

/-- Edge subdivision length in the cable construction: an edge `(u, v)` with `u ∈ B_i`
and `v ∈ B_j` (`i < j`) is subdivided `j - i - 1` times (0 times if `j ≤ i + 1`). -/
private def cableLen (b₀ : ℕ) (u v : Fin s) : ℕ :=
  if G.Adj u v then v.val / b₀ - u.val / b₀ - 1 else 0

/-- The subdivided graph `G'`. -/
private abbrev cableSubdivision (b₀ : ℕ) :
    Digraph (MultiSubVertex G (cableLen G b₀)) :=
  multiSubDigraph G (cableLen G b₀)

/-- Block identifiers of the partition `P`: initial blocks `B_j` (`init j`) and
cable blocks `B_{j, k}^ℓ` (`cable j k ℓ` with `1 ≤ k < j`, `0 ≤ ℓ < d' - 1`). -/
private inductive CableBlock (numLayers d' : ℕ) where
  | init (j : Fin numLayers)
  | cable (j k : Fin numLayers) (ℓ : Fin (d' - 1))

private def cableBlockEquiv (numLayers d' : ℕ) :
    CableBlock numLayers d' ≃ Fin numLayers ⊕ Fin numLayers × Fin numLayers × Fin (d' - 1) where
  toFun
    | .init j => .inl j
    | .cable j k ℓ => .inr (j, k, ℓ)
  invFun
    | .inl j => .init j
    | .inr (j, k, ℓ) => .cable j k ℓ
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with j | ⟨j, k, ℓ⟩ <;> rfl

private instance instDecidableEqCableBlock (numLayers d' : ℕ) :
    DecidableEq (CableBlock numLayers d') :=
  (cableBlockEquiv numLayers d').decidableEq

private instance instFintypeCableBlock (numLayers d' : ℕ) :
    Fintype (CableBlock numLayers d') :=
  Fintype.ofEquiv _ (cableBlockEquiv numLayers d').symm

/-- Layer index of a `CableBlock`: `layer (B_j) = j` and `layer (B_{j, k}^ℓ) = j - k`. -/
private def cableBlockLayer {numLayers d' : ℕ} : CableBlock numLayers d' → ℕ
  | .init j => j.val
  | .cable j k _ => j.val - k.val

/-- The partition map `P` assigning every vertex of `G'` to its initial or cable
block. -/
private def cablePartition (d d' b : ℕ) (hd : 0 < d)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b) :
    MultiSubVertex G (cableLen G (initBlockSize d d' b)) →
      CableBlock (cableNumLayers s d d' b) d' :=
  let b₀ := initBlockSize d d' b
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hdiv_lt : ∀ v : Fin s, v.val / b₀ < cableNumLayers s d d' b :=
    fun v ↦ Nat.div_lt_add_sub_one_div v.isLt hb₀_pos
  fun x ↦
    match x with
    | .orig v => .init ⟨v.val / b₀, hdiv_lt v⟩
    | .sub u v h k hk1 hk2 =>
      have hk_lt : k < cableNumLayers s d d' b := by
        have hle : k ≤ v.val / b₀ - u.val / b₀ - 1 := by
          simpa [cableLen, h, b₀] using hk2
        have hvlt := hdiv_lt v
        have hle2 : k ≤ v.val / b₀ := le_trans hle (le_trans (Nat.sub_le _ 1) (Nat.sub_le _ _))
        exact lt_of_le_of_lt hle2 hvlt
      have hrank : inEdgeRank G u v < d :=
        lt_of_lt_of_le (inEdgeRank_lt_inDegree G h) (hdeg v)
      have hr_lt : (d * (v.val % b₀) + inEdgeRank G u v) / b < d' - 1 := by
        rw [Nat.div_lt_iff_lt_mul (pos_of_le_sub_one_mul hd hb).2]
        have hmod : v.val % b₀ < b₀ := Nat.mod_lt v.val hb₀_pos
        have hmul : d * b₀ ≤ (d' - 1) * b := by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self ((d' - 1) * b) d
        have h1 : d * (v.val % b₀) + inEdgeRank G u v < d * b₀ := by
          have : d * (v.val % b₀) + d ≤ d * b₀ := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left d hmod
          omega
        omega
      .cable ⟨v.val / b₀, hdiv_lt v⟩ ⟨k, hk_lt⟩
        ⟨(d * (v.val % b₀) + inEdgeRank G u v) / b, hr_lt⟩

/-- Size bound: every part of `cablePartition` has cardinality at most `b`. -/
private theorem card_cablePartition_fiber_le {d d' b : ℕ} (hd : 0 < d)
    (hdeg : ∀ v, G.inDegree v ≤ d)
    (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    (Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = B).card ≤ b := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hb₀_le : b₀ ≤ b := by
    rw [hb₀_def, initBlockSize, Nat.div_le_iff_le_mul_add_pred hd]
    have : d' - 1 ≤ d := by omega
    nlinarith
  cases B with
  | init j =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = .init j
    let T := Finset.univ.filter fun v : Fin s ↦ v.val / b₀ = j.val
    let toFin : MultiSubVertex G (cableLen G b₀) → Fin s
      | .orig v => v
      | .sub _ v _ _ _ _ => v
    have hmaps : Set.MapsTo toFin (S : Set _) (T : Set _) := fun x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      cases x with
      | orig v =>
        simp only [cablePartition, CableBlock.init.injEq] at hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hx'⟩
      | sub _ _ _ _ _ _ => simp [cablePartition] at hx'
    have hinj : Set.InjOn toFin (S : Set _) := fun x hx y hy hxy ↦ by
      cases x with
      | sub _ _ _ _ _ _ => exact absurd (Finset.mem_filter.mp hx).2 (by simp [cablePartition])
      | orig _ =>
        cases y with
        | sub _ _ _ _ _ _ => exact absurd (Finset.mem_filter.mp hy).2 (by simp [cablePartition])
        | orig _ => exact congrArg MultiSubVertex.orig hxy
    exact (Finset.card_le_card_of_injOn toFin hmaps hinj).trans
      ((Fin.card_filter_div_eq_le hb₀_pos j.val).trans hb₀_le)
  | cable j k ℓ =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = .cable j k ℓ
    have hb_pos : 0 < b := (pos_of_le_sub_one_mul hd hb).2
    let slot : MultiSubVertex G (cableLen G b₀) → ℕ
      | .orig _ => 0
      | .sub u v _ _ _ _ => (d * (v.val % b₀) + inEdgeRank G u v) % b
    have hinj : Set.InjOn slot (S : Set _) := fun x hx y hy hxy ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      cases x with
      | orig _ => simp [cablePartition] at hx'
      | sub u₁ v₁ h₁ k₁ hk1₁ hk2₁ =>
        cases y with
        | orig _ => simp [cablePartition] at hy'
        | sub u₂ v₂ h₂ k₂ hk1₂ hk2₂ =>
          simp only [cablePartition, CableBlock.cable.injEq, ← hb₀_def] at hx' hy'
          obtain ⟨hv₁, hk₁, hℓ₁⟩ := hx'
          obtain ⟨hv₂, hk₂, hℓ₂⟩ := hy'
          obtain rfl : k₁ = k₂ := (congrArg Fin.val hk₁).trans (congrArg Fin.val hk₂).symm
          have hℓ1v : (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) / b = ℓ.val := congrArg Fin.val hℓ₁
          have hℓ2v : (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) / b = ℓ.val := congrArg Fin.val hℓ₂
          have hreq : d * (v₁.val % b₀) + inEdgeRank G u₁ v₁ =
              d * (v₂.val % b₀) + inEdgeRank G u₂ v₂ := by
            rw [← Nat.div_add_mod (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) b,
              ← Nat.div_add_mod (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) b, hℓ1v, hℓ2v]
            exact congrArg (b * ℓ.val + ·) hxy
          obtain ⟨hmod_v, hrank_eq⟩ := Nat.mul_add_inj_right
            (lt_of_lt_of_le (inEdgeRank_lt_inDegree G h₁) (hdeg v₁))
            (lt_of_lt_of_le (inEdgeRank_lt_inDegree G h₂) (hdeg v₂))
            (by simpa only [Nat.mul_comm d] using hreq)
          have hdv1 : v₁.val / b₀ = j.val := congrArg Fin.val hv₁
          have hdv2 : v₂.val / b₀ = j.val := congrArg Fin.val hv₂
          obtain rfl : v₁ = v₂ := Fin.ext <| by
            rw [← Nat.div_add_mod v₁.val b₀, ← Nat.div_add_mod v₂.val b₀, hdv1, hdv2, hmod_v]
          cases inEdgeRank_injective G h₁ h₂ hrank_eq
          rfl
    have hmaps : Set.MapsTo slot (S : Set _) (Finset.range b : Set ℕ) := fun x _ ↦ by
      cases x with
      | orig _ => exact Finset.mem_range.mpr hb_pos
      | sub _ _ _ _ _ _ => exact Finset.mem_range.mpr (Nat.mod_lt _ hb_pos)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range b)

private theorem nat_sub_sub_eq {a b : ℕ} (h : 1 ≤ a - b - 1) :
    a - (a - b - 1) = b + 1 ∧ 2 ≤ a := by omega

/-- Incoming-block characterization:
every edge in the quotient graph `G' / P` enters either `B_j` from `{B_{j-1}} ∪ {B_{j,1}^ℓ}` or
`B_{j,k}^ℓ` from `{B_{j-k-1}, B_{j,k+1}^ℓ}`, and strictly increases `cableBlockLayer` by `1`. -/
private theorem cableQuotient_adj_cases {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b)
    {A B : CableBlock (cableNumLayers s d d' b) d'}
    (hadj : (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hb)).Adj A B) :
    cableBlockLayer B = cableBlockLayer A + 1 ∧
      match B with
      | .init j =>
        (∃ hj : j.val - 1 < cableNumLayers s d d' b, A = .init ⟨j.val - 1, hj⟩) ∨
        (∃ (h1 : 1 < cableNumLayers s d d' b) (ℓ : Fin (d' - 1)), A = .cable j ⟨1, h1⟩ ℓ)
      | .cable j k ℓ =>
        (∃ hsub : j.val - k.val - 1 < cableNumLayers s d d' b,
          A = .init ⟨j.val - k.val - 1, hsub⟩) ∨
        (∃ hk1 : k.val + 1 < cableNumLayers s d d' b, A = .cable j ⟨k.val + 1, hk1⟩ ℓ) := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  rcases hadj with ⟨hne, x, y, hrest⟩
  rcases hrest with ⟨rfl, rfl, hxy⟩
  cases x with
  | orig u =>
    cases y with
    | orig v =>
      rcases hxy with ⟨huv, hlen0⟩
      have hdiv_le : u.val / b₀ ≤ v.val / b₀ := Nat.div_le_div_right (htop u v huv).le
      have hlen0' : v.val / b₀ - u.val / b₀ - 1 = 0 := by
        simpa [cableLen, huv, ← hb₀_def] using hlen0
      have hne_div : u.val / b₀ ≠ v.val / b₀ := fun heq ↦ hne <| by
        simp only [cablePartition, ← hb₀_def]
        exact congrArg CableBlock.init (Fin.ext heq)
      have hsucc : v.val / b₀ = u.val / b₀ + 1 := by omega
      have hu_lt : u.val / b₀ < cableNumLayers s d d' b := Nat.div_lt_add_sub_one_div u.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def] using hsucc, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      exact Or.inl ⟨by simpa only [hsucc, Nat.add_sub_cancel] using hu_lt,
        congrArg CableBlock.init (Fin.ext (by simp only [hsucc, Nat.add_sub_cancel]))⟩
    | sub u' v' hv' k hk1 hk2 =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [← hb₀_def] at hk1 hk2
      have hk_eq : cableLen G b₀ u v' = v'.val / b₀ - u.val / b₀ - 1 := by simp [cableLen, hv']
      have hlayer : v'.val / b₀ - cableLen G b₀ u v' = u.val / b₀ + 1 := by
        rw [hk_eq]
        exact (nat_sub_sub_eq (hk_eq ▸ hk1)).1
      have hu_lt : u.val / b₀ < cableNumLayers s d d' b := Nat.div_lt_add_sub_one_div u.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def] using hlayer, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      exact Or.inl ⟨by simpa only [hlayer, Nat.add_sub_cancel] using hu_lt,
        congrArg CableBlock.init (Fin.ext (by simp only [hlayer, Nat.add_sub_cancel]))⟩
  | sub u v hv k hk1 hk2 =>
    cases y with
    | orig v' =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [← hb₀_def] at hk2
      have hxv_ge : 2 ≤ v.val / b₀ :=
        (nat_sub_sub_eq (show 1 ≤ v.val / b₀ - u.val / b₀ - 1 by simpa [cableLen, hv] using hk2)).2
      have hv_lt : v.val / b₀ < cableNumLayers s d d' b := Nat.div_lt_add_sub_one_div v.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def] using (by omega :
          v.val / b₀ = (v.val / b₀ - 1) + 1), ?_⟩
      simp only [cablePartition, ← hb₀_def]
      exact Or.inr ⟨by omega, _, rfl⟩
    | sub u' v' hv' k' hk1' hk2' =>
      rcases hxy with ⟨rfl, rfl, rfl⟩
      rw [← hb₀_def] at hk2 hk2'
      have hle_diff : k' + 1 ≤ v.val / b₀ - u.val / b₀ - 1 := by simpa [cableLen, hv] using hk2
      have hxv_ge : k' + 1 ≤ v.val / b₀ :=
        hle_diff.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      have hv_lt : v.val / b₀ < cableNumLayers s d d' b := Nat.div_lt_add_sub_one_div v.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def] using (by omega :
          v.val / b₀ - k' = (v.val / b₀ - (k' + 1)) + 1), ?_⟩
      simp only [cablePartition, ← hb₀_def]
      exact Or.inr ⟨by omega, trivial⟩

/-- The quotient graph `G' / P` is a strict `Cslib.LayeredDigraph` with layers in
`0, ..., ⌈s / b₀⌉ - 1`. -/
private def cableLayeredDigraph (d d' b : ℕ) (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b) :
    Cslib.LayeredDigraph (CableBlock (cableNumLayers s d d' b) d') where
  toDigraph := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hb)
  layer := cableBlockLayer
  layer_adj h := (cableQuotient_adj_cases G hd htop hdeg hb h).1

private theorem cableBlockLayer_lt {numLayers d' : ℕ} (B : CableBlock numLayers d') :
    cableBlockLayer B < numLayers := by
  cases B with
  | init j => exact j.isLt
  | cable j k _ => exact lt_of_le_of_lt (Nat.sub_le j.val k.val) j.isLt

/-- In-degree bound: every block in `G' / P` has in-degree `≤ d'`. -/
private theorem inDegree_cableQuotient_le {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hb)).inDegree B ≤ d' := by
  have hd' : 2 ≤ d' := (pos_of_le_sub_one_mul hd hb).1
  let Q := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hb)
  rw [← card_inNeighbors]
  cases B with
  | init j =>
    let S₁ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : j.val - 1 < cableNumLayers s d d' b then {.init ⟨j.val - 1, h⟩} else ∅
    let S₂ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : 1 < cableNumLayers s d d' b then
        Finset.univ.image fun ℓ : Fin (d' - 1) ↦ CableBlock.cable j ⟨1, h⟩ ℓ
      else ∅
    have hsub : Q.inNeighbors (.init j) ⊆ S₁ ∪ S₂ := fun A hA ↦ by
      rcases (cableQuotient_adj_cases G hd htop hdeg hb (mem_inNeighbors.mp hA)).2 with
        ⟨hj, rfl⟩ | ⟨h1, ℓ, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, hj])
      · exact Finset.mem_union_right _ (by simp [S₂, h1])
    have hc1 : S₁.card ≤ 1 := by
      dsimp only [S₁]
      split_ifs <;> simp
    have hc2 : S₂.card ≤ d' - 1 := by
      dsimp only [S₂]
      split_ifs
      · exact Finset.card_image_le.trans (by simp)
      · simp
    finset_card
  | cable j k ℓ =>
    let S₁ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : j.val - k.val - 1 < cableNumLayers s d d' b then
        {.init ⟨j.val - k.val - 1, h⟩}
      else ∅
    let S₂ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : k.val + 1 < cableNumLayers s d d' b then
        {.cable j ⟨k.val + 1, h⟩ ℓ}
      else ∅
    have hsub : Q.inNeighbors (.cable j k ℓ) ⊆ S₁ ∪ S₂ := fun A hA ↦ by
      rcases (cableQuotient_adj_cases G hd htop hdeg hb (mem_inNeighbors.mp hA)).2 with
        ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, h1])
      · exact Finset.mem_union_right _ (by simp [S₂, h2])
    have hc1 : S₁.card ≤ 1 := by
      dsimp only [S₁]
      split_ifs <;> simp
    have hc2 : S₂.card ≤ 1 := by
      dsimp only [S₂]
      split_ifs <;> simp
    finset_card

end CableConstruction

/-! ### Arithmetic Bounds on Layer Count -/

/-- Unconditional upper bound on the rounded layer count `cableNumLayers s d d' b = ⌈s / b₀⌉`
in terms of `(d / (d' - 1)) * (s / b)`. -/
theorem cableNumLayers_le {s d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b) :
    cableNumLayers s d d' b ≤ 2 * d * s / ((d' - 1) * b) + 1 := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have h2b₀ : (d' - 1) * b < 2 * d * b₀ := by
    have hdiv := Nat.div_add_mod ((d' - 1) * b) d
    have hmod := Nat.mod_lt ((d' - 1) * b) hd
    have h1 : d * b₀ + d > (d' - 1) * b := by
      rw [hb₀_def, initBlockSize]
      omega
    nlinarith
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [cableNumLayers, ← hb₀_def, Nat.zero_add,
      Nat.div_eq_of_lt (by omega : b₀ - 1 < b₀), Nat.zero_le]
  · have hceil : cableNumLayers s d d' b ≤ (s - 1) / b₀ + 1 := by
      simp only [cableNumLayers, ← hb₀_def]
      rw [show s + b₀ - 1 = (s - 1) + b₀ by omega, Nat.add_div_right _ hb₀_pos]
    have hdiv : (s - 1) / b₀ ≤ 2 * d * s / ((d' - 1) * b) := by
      rw [Nat.le_div_iff_mul_le (by nlinarith)]
      have h1 := Nat.div_mul_le_self (s - 1) b₀
      calc (s - 1) / b₀ * ((d' - 1) * b)
          ≤ (s - 1) / b₀ * (2 * d * b₀) := Nat.mul_le_mul_left _ h2b₀.le
        _ = 2 * d * ((s - 1) / b₀ * b₀) := by ring
        _ ≤ 2 * d * s := Nat.mul_le_mul_left (2 * d) (by omega)
    omega

private theorem cableNumLayers_rat_setup {d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b)
    (hdvd : d ∣ (d' - 1) * b) :
    (0 : ℚ) < (d' - 1 : ℚ) ∧ (0 : ℚ) < (b : ℚ) ∧
      (d : ℚ) * (initBlockSize d d' b : ℚ) = (d' - 1 : ℚ) * (b : ℚ) := by
  obtain ⟨hd', hb_pos⟩ := pos_of_le_sub_one_mul hd hb
  have hsub : ((d' - 1 : ℕ) : ℚ) = (d' : ℚ) - 1 := Nat.cast_sub (by omega)
  have hcast := congrArg (Nat.cast (R := ℚ)) (Nat.mul_div_cancel' hdvd)
  push_cast [hsub] at hcast
  refine ⟨by linarith [Nat.one_lt_cast (α := ℚ).mpr (by omega : 1 < d')],
    Nat.cast_pos.mpr hb_pos, hcast⟩

/-- When `d ∣ (d' - 1) * b` and `0 < s`, `cableNumLayers s d d' b - 1` is strictly less than
the unrounded rational `(d / (d' - 1)) * (s / b)` of [Shalunov2026], §3, Lemma 15. -/
theorem cableNumLayers_sub_one_lt {s d d' b : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hb : d ≤ (d' - 1) * b) (hdvd : d ∣ (d' - 1) * b) :
    ((cableNumLayers s d d' b - 1 : ℕ) : ℚ) < ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ)) := by
  obtain ⟨hd'1_pos, hb_q, hq2⟩ := cableNumLayers_rat_setup hd hb hdvd
  set b₀ := initBlockSize d d' b
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hceil_sub : cableNumLayers s d d' b - 1 = (s - 1) / b₀ := by
    simp only [cableNumLayers]
    rw [show s + b₀ - 1 = (s - 1) + b₀ by omega, Nat.add_div_right _ hb₀_pos, Nat.add_sub_cancel]
  rw [hceil_sub, div_mul_div_comm, lt_div_iff₀ (mul_pos hd'1_pos hb_q), ← hq2]
  have hmul_lt : (((s - 1) / b₀ : ℕ) : ℚ) * (b₀ : ℚ) < (s : ℚ) := by
    exact_mod_cast (Nat.div_mul_le_self (s - 1) b₀).trans_lt (Nat.sub_lt hs Nat.one_pos)
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  nlinarith

/-- When `d ∣ (d' - 1) * b` and `initBlockSize d d' b ∣ s`, `cableNumLayers s d d' b` equals the
unrounded rational `(d / (d' - 1)) * (s / b)` of [Shalunov2026], §3, Lemma 15. -/
theorem cableNumLayers_eq {s d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b)
    (hdvd : d ∣ (d' - 1) * b) (hsb₀ : initBlockSize d d' b ∣ s) :
    (cableNumLayers s d d' b : ℚ) = ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ)) := by
  obtain ⟨hd'1_pos, hb_q, hq2⟩ := cableNumLayers_rat_setup hd hb hdvd
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hceil_eq : cableNumLayers s d d' b = s / b₀ := by
    obtain ⟨q, rfl⟩ := hsb₀
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [cableNumLayers, ← hb₀_def, Nat.mul_zero, Nat.zero_add,
        Nat.div_eq_of_lt (by omega : b₀ - 1 < b₀), Nat.zero_div]
    · simp only [cableNumLayers, ← hb₀_def]
      rw [show b₀ * q + b₀ - 1 = (b₀ - 1) + b₀ * q by omega,
        Nat.add_mul_div_left _ _ hb₀_pos,
        Nat.div_eq_of_lt (by omega : b₀ - 1 < b₀), Nat.zero_add,
        Nat.mul_div_right _ hb₀_pos]
  rw [hceil_eq]
  have hq1 : ((s / b₀ : ℕ) : ℚ) * (b₀ : ℚ) = (s : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hsb₀
  field_simp [hd'1_pos.ne', hb_q.ne']
  nlinarith

/-! ### Main Combinatorial Theorems -/

private def multiSubEquiv {V : Type u} {W : Type*} (G : Digraph V) (H : Digraph W)
    (e : V ≃ W) (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (len : W → W → ℕ) :
    MultiSubVertex G (fun u v ↦ len (e u) (e v)) ≃ MultiSubVertex H len where
  toFun
    | .orig v => .orig (e v)
    | .sub u v h k hk1 hk2 => .sub (e u) (e v) ((hadj u v).mp h) k hk1 hk2
  invFun
    | .orig w => .orig (e.symm w)
    | .sub u v h k hk1 hk2 =>
      .sub (e.symm u) (e.symm v) ((hadj _ _).mpr (by simpa using h)) k hk1 (by simpa using hk2)
  left_inv x := by
    cases x with
    | orig v => simp
    | sub u v h k hk1 hk2 => simp
  right_inv y := by
    cases y with
    | orig w => simp
    | sub u v h k hk1 hk2 => simp

private theorem multiSubEquiv_adj {V : Type u} {W : Type*} (G : Digraph V) (H : Digraph W)
    (e : V ≃ W) (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (len : W → W → ℕ)
    (x y : MultiSubVertex G (fun u v ↦ len (e u) (e v))) :
    (multiSubDigraph G (fun u v ↦ len (e u) (e v))).Adj x y ↔
      (multiSubDigraph H len).Adj (multiSubEquiv G H e hadj len x)
        (multiSubEquiv G H e hadj len y) := by
  cases x <;> cases y <;> simp [multiSubEquiv, multiSubDigraph, hadj]

/-- **Low-degree layered DAG partition via the cable construction** ([Shalunov2026], §§3.1–3.2):
for any finite acyclic digraph `G` on `V` of size `s = Fintype.card V` with maximum
in-degree `≤ d` (`0 < d`), target in-degree `d' ≤ d + 1`, and block size `b` with
`d ≤ (d' - 1) * b` (automatically implying `2 ≤ d'` and `1 ≤ b`), there exists a subdivision `G'`
of `G` (preserving labels via `ι : V ↪ V'`), a partition `P : V' → Q`, and a strict layering
`L : Cslib.LayeredDigraph Q` on `quotientDigraph G' P` such that:
1. Every part of `P` has size at most `b`.
2. Every vertex of `G' / P` has in-degree at most `d'`.
3. Every layer of `L` is strictly less than `⌈s / b₀⌉`, where `b₀ = ⌊(d' - 1) * b / d⌋`.

Relative to [Shalunov2026], §3, Lemma 15, this proves the exact rounded layer count `⌈s / b₀⌉`
of the §§3.1–3.2 cable construction rather than the unrounded clause (3) bound
`(d / (d' - 1)) * (s / b)` (see `cableNumLayers_le`, `cableNumLayers_sub_one_lt`, and
`cableNumLayers_eq` for the comparison under divisibility and unconditionally) and makes no
`O(log s)`-space computability claim; both the unrounded bound for non-divisible parameters and
logspace computability remain open. -/
theorem exists_lowDegree_dag_partition {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hDAG : Relation.Acyclic G.Adj) {d d' b : ℕ}
    (hd : 0 < d) (hdeg : ∀ v, G.inDegree v ≤ d)
    (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b) :
    ∃ (V' : Type u) (Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : V ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ d') ∧
      (∀ q : Q, L.layer q < cableNumLayers (Fintype.card V) d d' b) := by
  classical
  obtain ⟨e, he⟩ := exists_topologicalOrder hDAG
  let s := Fintype.card V
  let Gs : Digraph (Fin s) := ⟨fun u v ↦ G.Adj (e.symm u) (e.symm v)⟩
  have hadj : ∀ u v : V, G.Adj u v ↔ Gs.Adj (e u) (e v) := by simp [Gs]
  have htop : ∀ u v : Fin s, Gs.Adj u v → u < v := by
    intro u v huv
    simpa using he (e.symm u) (e.symm v) huv
  have hdeg_s : ∀ v : Fin s, Gs.inDegree v ≤ d := by
    intro v
    have hcard : Gs.inDegree v = G.inDegree (e.symm v) := by
      rw [← card_inNeighbors, ← card_inNeighbors]
      refine Finset.card_bij (fun u _ ↦ e.symm u)
        (fun _ hu ↦ mem_inNeighbors.mpr ((mem_inNeighbors (G := Gs)).mp hu))
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun w hw ↦ ⟨e w, mem_inNeighbors.mpr (by
          simpa [Gs] using mem_inNeighbors.mp hw), e.symm_apply_apply w⟩)
    rw [hcard]
    exact hdeg (e.symm v)
  let b₀ := initBlockSize d d' b
  let lenV : V → V → ℕ := fun u v ↦ cableLen Gs b₀ (e u) (e v)
  let G' := multiSubDigraph G lenV
  let eqV := multiSubEquiv G Gs e hadj (cableLen Gs b₀)
  let Ps := cablePartition Gs d d' b hd hdeg_s hb
  let P := fun x ↦ Ps (eqV x)
  let L := cableLayeredDigraph Gs d d' b hd htop hdeg_s hb
  have hquot : quotientDigraph G' P = quotientDigraph (cableSubdivision Gs b₀) Ps := by
    ext q₁ q₂
    constructor
    · rintro ⟨hne, x, y, hrest⟩
      exact ⟨hne, eqV x, eqV y, hrest.1, hrest.2.1,
        (multiSubEquiv_adj G Gs e hadj _ x y).mp hrest.2.2⟩
    · rintro ⟨hne, x, y, hrest⟩
      refine ⟨hne, eqV.symm x, eqV.symm y, by simpa [P] using hrest.1,
        by simpa [P] using hrest.2.1, ?_⟩
      exact (multiSubEquiv_adj G Gs e hadj _ _ _).mpr (by simpa [eqV] using hrest.2.2)
  have hsub : IsSubdivision G G' (multiSubEmbed G lenV) :=
    isSubdivision_multiSubDigraph G lenV fun u v hna ↦ by
      simp [lenV, cableLen, (hadj u v).not.mp hna]
  have hcard : ∀ q, (Finset.univ.filter fun x ↦ P x = q).card ≤ b := fun q ↦ by
    have heq : (Finset.univ.filter fun x ↦ P x = q).card =
        (Finset.univ.filter fun y ↦ Ps y = q).card :=
      Finset.card_bij (fun x _ ↦ eqV x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ eqV.injective h)
        (fun y hy ↦ ⟨eqV.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [P] using (Finset.mem_filter.mp hy).2⟩, eqV.apply_symm_apply y⟩)
    rw [heq]
    exact card_cablePartition_fiber_le Gs hd hdeg_s hd'_le hb q
  refine ⟨MultiSubVertex G lenV, CableBlock (cableNumLayers s d d' b) d',
    inferInstance, inferInstance, inferInstance, G', inferInstance,
    multiSubEmbed G lenV, P, L, hsub, hquot.symm, hcard, ?_, fun q ↦ cableBlockLayer_lt q⟩
  intro q
  have hnb : (quotientDigraph G' P).inNeighbors q =
      (quotientDigraph (cableSubdivision Gs b₀) Ps).inNeighbors q := by
    ext a
    simp [hquot]
  rw [← card_inNeighbors, hnb, card_inNeighbors]
  exact inDegree_cableQuotient_le Gs hd htop hdeg_s hb q

/-- **Low-degree DAG partition (`d' = 2`) via the cable construction** ([Shalunov2026],
§§3.1–3.2, rounded form of §1, Lemma 5): setting `d' = 2` and `b ≥ d` gives a subdivision `G'`
and partition `P` with part size `≤ b`, quotient in-degree `≤ 2`, and every directed path of
length `< ⌈s / ⌊b / d⌋⌉`. On non-divisible parameters (e.g., `s = 4, d = 2, b = 3`), this rounded
bound is strictly weaker than the unrounded `< d * s / b` stated in §1, Lemma 5, which remains
open (see `cableNumLayers_sub_one_lt` and `cableNumLayers_eq` for the divisible case). -/
theorem exists_lowDegree_dag_partition_two {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hDAG : Relation.Acyclic G.Adj) {d b : ℕ}
    (hd : 0 < d) (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ b) :
    ∃ (V' : Type u) (Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : V ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ 2) ∧
      (∀ (a c : Q) (p : L.Path a c), p.length < cableNumLayers (Fintype.card V) d 2 b) := by
  obtain ⟨V', Q, hFV', hFQ, hrest⟩ :=
    exists_lowDegree_dag_partition G hDAG hd hdeg (d' := 2) (by omega) (by simpa)
  obtain ⟨hDecQ, G', hDecG', ι, hrest⟩ := hrest
  obtain ⟨P, L, hsub, hL, hprops⟩ := hrest
  refine ⟨V', Q, hFV', hFQ, hDecQ, G', hDecG', ι, P, L, hsub, hL, hprops.1, hprops.2.1,
    fun a c p ↦ ?_⟩
  have hend := p.layer_end
  have hc := hprops.2.2 c
  omega

end Cslib.ForMathlib.Digraph
