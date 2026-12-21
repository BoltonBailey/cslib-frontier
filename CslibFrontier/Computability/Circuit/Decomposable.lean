/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Rectangle
public import CslibFrontier.Computability.Communication.MultiPartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Decomposable DAGs: rectangles, multi-partition covers and threshold counting

A *decomposable DAG* (`DecomposableDAG`) represents a set of inputs `ι → U` by nodes of
three kinds, each about a set of coordinates, its *scope*, and accepting a set of assignments of
its scope:

* a *leaf* accepts at most one assignment, as a literal or a constant does;
* a *union* accepts what one of its children accepts, and each child's scope is contained in its
  scope;
* a *product* of two children accepts what both accept, and their scopes split its scope into
  two disjoint parts (decomposability).

A rank decreasing from each node to its children makes the DAG acyclic. Nodes may be shared,
different branches may split the coordinates in different ways, and neither smoothness nor
determinism is built into the structure; instead, they are orthogonal predicates:

* `DecomposableDAG.IsSmooth`: the root covers every coordinate and every child of a union has
  the union's scope;
* `DecomposableDAG.IsDeterministic`: no two distinct children of a union accept a common input.

Over the alphabet `Bool` with literal and constant leaves, decomposable DAGs are the DNNFs of
knowledge compilation, and deterministic decomposable DAGs are the d-DNNFs [Darwiche2001].

**Certificates and rectangles.** A node *occurs* on an accepting certificate of an input `x`
(`DecomposableDAG.Occurs`) when it is the root and accepts `x`, a child of an occurring union that
accepts `x`, or a child of an occurring product. Even without smoothness, if a node occurs for `x`,
then replacing the part of `x` on its scope by any assignment that the node accepts keeps the input
accepted (`DecomposableDAG.Occurs.mem_accepted`). So the assignments accepted by a node and its
*contexts*, the parts outside its scope of the inputs for which it occurs, form a rectangle inside
the accepted set (`DecomposableDAG.rectangle_subset`) [BovaCapelliMengelSlivovsky2016].

**Multi-partition covers.** Over finitely many coordinates (`n ≥ 2`) and an arbitrary alphabet `U`,
walking down an accepting certificate from the root—always to the heavier child at a product and to
an accepting child at a union—stops at a balanced node, a large leaf, or a union edge to a small
child (`DecomposableDAG.exists_isCover_size`, `DecomposableDAG.coverNumber_accepted_le_size`),
covering `accepted` by at most `max 1 size` balanced rectangles. When every union is binary and its
scope is the union of its children's scopes (as in `Cslib.Circuits.NNF`), at most one child of a
large union is small, giving a cover by at most `|N|` balanced rectangles
(`DecomposableDAG.exists_isCover_card`, `DecomposableDAG.coverNumber_accepted_le_card`), which are
pairwise disjoint when the DAG is deterministic (`DecomposableDAG.exists_disjoint_isCover_card`)
[BovaCapelliMengelSlivovsky2016].

**Threshold counting.** For a smooth decomposable DAG whose accepted set is `K`-rectangle-free with
at least `K` elements, descending along a certificate of an accepted input `x` from the root to the
lowest node `v` accepting at least `K` assignments charges at most `(K - 1) ^ 2` inputs to each
union edge and `(K - 1) ^ 3` to each product (`DecomposableDAG.ncard_accepted_le`):

`|accepted| ≤ (K - 1) ^ 2 · #(union edges) + (K - 1) ^ 3 · #(products)`.

For dense rectangle-free sets with small thresholds, every smooth decomposable DAG is therefore
exponentially large.

## Main definitions

* `Cslib.Circuits.DecomposableDAG.Gate`, `Cslib.Circuits.DecomposableDAG`: a decomposable DAG and
  its node gates.
* `Cslib.Circuits.DecomposableDAG.ofAccepts`: construct a decomposable DAG directly from
  scope-invariant node acceptance sets `N → Set (ι → U)`.
* `Cslib.Circuits.DecomposableDAG.accepts`, `Cslib.Circuits.DecomposableDAG.accepted`: the
  inputs accepted by a node and the set represented by the DAG.
* `Cslib.Circuits.DecomposableDAG.IsSmooth`, `Cslib.Circuits.DecomposableDAG.IsDeterministic`:
  smoothness and determinism.
* `Cslib.Circuits.DecomposableDAG.Occurs`, `Cslib.Circuits.DecomposableDAG.contexts`,
  `Cslib.Circuits.DecomposableDAG.SmallSides`, `Cslib.Circuits.DecomposableDAG.stops`: nodes on
  accepting certificates, node contexts, small-side bounds, and threshold stopping nodes.
* `Cslib.Circuits.DecomposableDAG.Gate.weight`, `Cslib.Circuits.DecomposableDAG.unionEdges`,
  `DecomposableDAG.products`, `DecomposableDAG.size`: gate weights and the size of a DAG.

## Main results

* `Cslib.Circuits.DecomposableDAG.mem_domRestrict_image_iff`,
  `Cslib.Circuits.DecomposableDAG.accepts_ofAccepts`,
  `Cslib.Circuits.DecomposableDAG.accepted_ofAccepts`,
  `Cslib.Circuits.DecomposableDAG.isDeterministic_ofAccepts_iff`: scope-invariance bridge and
  semantics/determinism characterization for `DecomposableDAG.ofAccepts`.
* `Cslib.Circuits.DecomposableDAG.size_eq_sum_weight`: `size` as the sum of gate weights.
* `Cslib.Circuits.DecomposableDAG.occurs_eq_rectangle`,
  `Cslib.Circuits.DecomposableDAG.rectangle_subset`: the inputs for which a node occurs are the
  rectangle of its accepted assignments and its contexts, which lies inside the accepted set.
* `Cslib.Circuits.DecomposableDAG.exists_isCover_size`,
  `Cslib.Circuits.DecomposableDAG.coverNumber_accepted_le_size`,
  `Cslib.Circuits.DecomposableDAG.exists_isCover_card`,
  `Cslib.Circuits.DecomposableDAG.exists_disjoint_isCover_card`,
  `Cslib.Circuits.DecomposableDAG.coverNumber_accepted_le_card`: multi-partition balanced
  rectangle covers (and pairwise-disjoint partitions under `IsDeterministic`) for unsmoothed
  decomposable DAGs over arbitrary alphabets.
* `Cslib.Circuits.DecomposableDAG.ncard_accepted_le_of_smallSides`,
  `Cslib.Circuits.DecomposableDAG.ncard_accepted_le`: threshold counting for smooth DAGs.
* `Cslib.Circuits.DecomposableDAG.ncard_accepted_le_size`: threshold counting, charging
  `(K - 1) ^ 3` to every union edge and every product.

## References

* [A. Darwiche, *Decomposable negation normal form*][Darwiche2001]
* [S. Bova, F. Capelli, S. Mengel, F. Slivovsky, *Knowledge compilation meets communication
  complexity*][BovaCapelliMengelSlivovsky2016]
-/

@[expose] public section

namespace Cslib.Circuits

open Set Frontier

variable {ι U : Type*} {K : ℕ}

/-- The gate at a node of a decomposable DAG on the nodes `N`. -/
inductive DecomposableDAG.Gate (N : Type*) where
  /-- A leaf, accepting at most one assignment of its scope. -/
  | leaf
  /-- A union of finitely many children. -/
  | union (children : Finset N)
  /-- A product of two children. -/
  | product (left right : N)

/-- A *decomposable DAG* on the nodes `N`, representing a set of inputs `ι → U`. Each node has a
*scope*, a set of coordinates, and accepts a set of assignments of its scope. The gate at a node is
a leaf, accepting at most one assignment; a union of children, each with scope contained in that of
the node, accepting what one of them accepts; or a product of two children whose scopes split the
scope of the node into two disjoint parts, accepting what both accept. A rank decreasing from each
node to its children makes the DAG acyclic. Smoothness (`IsSmooth`) and determinism
(`IsDeterministic`) are orthogonal predicates rather than fields of the structure. -/
structure DecomposableDAG (ι U N : Type*) where
  /-- The coordinates that a node is about. -/
  scope : N → Set ι
  /-- The root. -/
  root : N
  /-- The gate at a node. -/
  gate : N → DecomposableDAG.Gate N
  /-- A rank that decreases from each node to its children. -/
  rank : N → ℕ
  /-- The assignments of its scope that a node accepts. -/
  values : (v : N) → Set (scope v → U)
  /-- A leaf accepts at most one assignment. -/
  values_subsingleton : ∀ v, gate v = .leaf → (values v).Subsingleton
  /-- The scope of each child of a union is contained in the union's scope. -/
  scope_union : ∀ v c, gate v = .union c → ∀ u ∈ c, scope u ⊆ scope v
  /-- The children of a union have lower rank. -/
  rank_union : ∀ v c, gate v = .union c → ∀ u ∈ c, rank u < rank v
  /-- A union accepts what one of its children accepts. -/
  values_union : ∀ v c, gate v = .union c → ∀ x : ι → U,
    (scope v).domRestrict x ∈ values v ↔ ∃ u ∈ c, (scope u).domRestrict x ∈ values u
  /-- The scope of a product is the union of the scopes of its children. -/
  scope_product : ∀ v l r, gate v = .product l r → scope v = scope l ∪ scope r
  /-- The scopes of the children of a product are disjoint (decomposability). -/
  disjoint_product : ∀ v l r, gate v = .product l r → Disjoint (scope l) (scope r)
  /-- The children of a product have lower rank. -/
  rank_product : ∀ v l r, gate v = .product l r → rank l < rank v ∧ rank r < rank v
  /-- A product accepts what both of its children accept. -/
  values_product : ∀ v l r, gate v = .product l r → ∀ x : ι → U,
    (scope v).domRestrict x ∈ values v ↔
      (scope l).domRestrict x ∈ values l ∧ (scope r).domRestrict x ∈ values r

namespace DecomposableDAG

variable {N : Type*} (P : DecomposableDAG ι U N)

/-- The inputs accepted by a node: those whose part on its scope it accepts. -/
def accepts (v : N) : Set (ι → U) :=
  {x | (P.scope v).domRestrict x ∈ P.values v}

/-- The set represented by the DAG: the inputs accepted by the root. -/
def accepted : Set (ι → U) :=
  P.accepts P.root

/-- A decomposable DAG is *smooth* (over all coordinates `ι`) when the root covers every coordinate
and every child of a union has the same scope as the union. -/
structure IsSmooth : Prop where
  /-- The root is about every coordinate. -/
  scope_root : P.scope P.root = univ
  /-- Every child of a union has the union's scope. -/
  scope_union : ∀ v c, P.gate v = .union c → ∀ u ∈ c, P.scope u = P.scope v

/-- A decomposable DAG is *deterministic* when no two distinct children of any union node accept a
common input. -/
def IsDeterministic : Prop :=
  ∀ v c, P.gate v = .union c → ∀ u₁ ∈ c, ∀ u₂ ∈ c, u₁ ≠ u₂ →
    Disjoint (P.accepts u₁) (P.accepts u₂)

/-- Acceptance at a node `v` depends only on the coordinates in `P.scope v`. -/
theorem accepts_congr {v : N} {x y : ι → U} (h : EqOn x y (P.scope v)) :
    x ∈ P.accepts v ↔ y ∈ P.accepts v :=
  Eq.to_iff (congrArg (· ∈ P.values v) (domRestrict_eq_domRestrict_iff.mpr h))

/-! ### Constructing decomposable DAGs from scope-invariant acceptance sets -/

/-- If membership in `S` depends only on the coordinates in `s`, then `s.domRestrict x` lies in
`s.domRestrict '' S` if and only if `x ∈ S`. -/
theorem mem_domRestrict_image_iff {s : Set ι} {S : Set (ι → U)}
    (h : ∀ x y : ι → U, EqOn x y s → x ∈ S → y ∈ S) {x : ι → U} :
    s.domRestrict x ∈ s.domRestrict '' S ↔ x ∈ S :=
  ⟨fun ⟨_, hy, hxy⟩ => h _ _ (domRestrict_eq_domRestrict_iff.mp hxy) hy,
    fun hx => ⟨x, hx, rfl⟩⟩

section OfAccepts

variable {scope : N → Set ι} {root : N} {gate : N → Gate N} {rank : N → ℕ}
  {accepts : N → Set (ι → U)}
  {accepts_of_eqOn : ∀ v (x y : ι → U), EqOn x y (scope v) → x ∈ accepts v → y ∈ accepts v}
  {leaf_eqOn : ∀ v, gate v = .leaf → ∀ x ∈ accepts v, ∀ y ∈ accepts v, ∀ i ∈ scope v, x i = y i}
  {scope_union : ∀ v c, gate v = .union c → ∀ u ∈ c, scope u ⊆ scope v}
  {rank_union : ∀ v c, gate v = .union c → ∀ u ∈ c, rank u < rank v}
  {accepts_union : ∀ v c, gate v = .union c → ∀ x : ι → U,
    x ∈ accepts v ↔ ∃ u ∈ c, x ∈ accepts u}
  {scope_product : ∀ v l r, gate v = .product l r → scope v = scope l ∪ scope r}
  {disjoint_product : ∀ v l r, gate v = .product l r → Disjoint (scope l) (scope r)}
  {rank_product : ∀ v l r, gate v = .product l r → rank l < rank v ∧ rank r < rank v}
  {accepts_product : ∀ v l r, gate v = .product l r → ∀ x : ι → U,
    x ∈ accepts v ↔ x ∈ accepts l ∧ x ∈ accepts r}

/-- Construct a `DecomposableDAG` from node-indexed sets of accepted inputs
`accepts : N → Set (ι → U)` whose membership depends only on `scope v`. Each node's
scope-assignment set is defined as `(scope v).domRestrict '' accepts v`, so node acceptance
recovers `accepts v` directly (`accepts_ofAccepts`). -/
def ofAccepts (scope : N → Set ι) (root : N) (gate : N → Gate N) (rank : N → ℕ)
    (accepts : N → Set (ι → U))
    (accepts_of_eqOn : ∀ v (x y : ι → U), EqOn x y (scope v) → x ∈ accepts v → y ∈ accepts v)
    (leaf_eqOn : ∀ v, gate v = .leaf → ∀ x ∈ accepts v, ∀ y ∈ accepts v, ∀ i ∈ scope v, x i = y i)
    (scope_union : ∀ v c, gate v = .union c → ∀ u ∈ c, scope u ⊆ scope v)
    (rank_union : ∀ v c, gate v = .union c → ∀ u ∈ c, rank u < rank v)
    (accepts_union : ∀ v c, gate v = .union c → ∀ x : ι → U,
      x ∈ accepts v ↔ ∃ u ∈ c, x ∈ accepts u)
    (scope_product : ∀ v l r, gate v = .product l r → scope v = scope l ∪ scope r)
    (disjoint_product : ∀ v l r, gate v = .product l r → Disjoint (scope l) (scope r))
    (rank_product : ∀ v l r, gate v = .product l r → rank l < rank v ∧ rank r < rank v)
    (accepts_product : ∀ v l r, gate v = .product l r → ∀ x : ι → U,
      x ∈ accepts v ↔ x ∈ accepts l ∧ x ∈ accepts r) :
    DecomposableDAG ι U N where
  scope := scope
  root := root
  gate := gate
  rank := rank
  values v := (scope v).domRestrict '' accepts v
  values_subsingleton v hg := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact domRestrict_eq_domRestrict_iff.mpr fun i hi => leaf_eqOn v hg x hx y hy i hi
  scope_union := scope_union
  rank_union := rank_union
  values_union v c hg x := by
    simp only [mem_domRestrict_image_iff (accepts_of_eqOn _)]
    exact accepts_union v c hg x
  scope_product := scope_product
  disjoint_product := disjoint_product
  rank_product := rank_product
  values_product v l r hg x := by
    simp only [mem_domRestrict_image_iff (accepts_of_eqOn _)]
    exact accepts_product v l r hg x

/-- The scope function of `ofAccepts` is the given `scope`. -/
@[simp] theorem scope_ofAccepts :
    (ofAccepts scope root gate rank accepts accepts_of_eqOn leaf_eqOn scope_union rank_union
      accepts_union scope_product disjoint_product rank_product accepts_product).scope = scope :=
  rfl

/-- The gate function of `ofAccepts` is the given `gate`. -/
@[simp] theorem gate_ofAccepts :
    (ofAccepts scope root gate rank accepts accepts_of_eqOn leaf_eqOn scope_union rank_union
      accepts_union scope_product disjoint_product rank_product accepts_product).gate = gate :=
  rfl

/-- Each node of `ofAccepts` accepts the given set `accepts v`. -/
@[simp] theorem accepts_ofAccepts (v : N) :
    (ofAccepts scope root gate rank accepts accepts_of_eqOn leaf_eqOn scope_union rank_union
      accepts_union scope_product disjoint_product rank_product accepts_product).accepts v =
      accepts v :=
  Set.ext fun _ => mem_domRestrict_image_iff (accepts_of_eqOn v)

/-- The set represented by `ofAccepts` is `accepts root`. -/
@[simp] theorem accepted_ofAccepts :
    (ofAccepts scope root gate rank accepts accepts_of_eqOn leaf_eqOn scope_union rank_union
      accepts_union scope_product disjoint_product rank_product accepts_product).accepted =
      accepts root :=
  accepts_ofAccepts root

/-- A decomposable DAG built with `ofAccepts` is deterministic if and only if distinct children of
each union gate have disjoint `accepts` sets. -/
theorem isDeterministic_ofAccepts_iff :
    (ofAccepts scope root gate rank accepts accepts_of_eqOn leaf_eqOn scope_union rank_union
      accepts_union scope_product disjoint_product rank_product accepts_product).IsDeterministic ↔
      ∀ v c, gate v = .union c → ∀ u₁ ∈ c, ∀ u₂ ∈ c, u₁ ≠ u₂ →
        Disjoint (accepts u₁) (accepts u₂) := by
  simp only [IsDeterministic, gate_ofAccepts, accepts_ofAccepts]

end OfAccepts

/-! ### Certificates and rectangles -/

/-- A node *occurs* on an accepting certificate of the input `x`. -/
inductive Occurs (x : ι → U) : N → Prop
  /-- The root occurs when it accepts `x`. -/
  | root : x ∈ P.accepted → Occurs x P.root
  /-- A child of an occurring union occurs when it accepts `x`. -/
  | union {v u : N} {c : Finset N} : Occurs x v → P.gate v = .union c → u ∈ c →
      x ∈ P.accepts u → Occurs x u
  /-- The left child of an occurring product occurs. -/
  | left {v l r : N} : Occurs x v → P.gate v = .product l r → Occurs x l
  /-- The right child of an occurring product occurs. -/
  | right {v l r : N} : Occurs x v → P.gate v = .product l r → Occurs x r

variable {P}

/-- A node occurring for `x` accepts `x`. -/
theorem Occurs.accepts {x : ι → U} {v : N} (h : P.Occurs x v) : x ∈ P.accepts v :=
  h.rec (fun h => h) (fun _ _ _ h _ => h)
    (fun _ hg ih => ((P.values_product _ _ _ hg x).mp ih).1)
    (fun _ hg ih => ((P.values_product _ _ _ hg x).mp ih).2)

/-- Any node occurring for `x` witnesses that `x` is accepted by the DAG. -/
theorem Occurs.mem_accepted_self {x : ι → U} {v : N} (h : P.Occurs x v) : x ∈ P.accepted := by
  induction h <;> assumption

/-- **Certificate substitution.** If a node occurs for `x`, then it also occurs for any input that
the node accepts and that agrees with `x` outside the scope of the node. -/
theorem Occurs.subst {x : ι → U} {v : N} (h : P.Occurs x v) {y : ι → U}
    (hy : y ∈ P.accepts v) (hout : EqOn y x (P.scope v)ᶜ) : P.Occurs y v := by
  induction h with
  | root _ => exact .root hy
  | @union v u c _ hg hu _ ih =>
    refine .union (ih ((P.values_union v c hg y).mpr ⟨u, hu, hy⟩) ?_) hg hu hy
    exact hout.mono (compl_subset_compl.mpr (P.scope_union v c hg u hu))
  | @left v l r hv hg ih =>
    -- The right part of `y` is that of `x`, which the right child accepts.
    have hr : y ∈ P.accepts r :=
      (P.accepts_congr fun i hi =>
        hout ((P.disjoint_product v l r hg).symm.notMem_of_mem_left hi)).mpr
        ((P.values_product v l r hg x).mp hv.accepts).2
    exact .left (ih ((P.values_product v l r hg y).mpr ⟨hy, hr⟩) fun i hi =>
      hout fun hil => hi (P.scope_product v l r hg ▸ Or.inl hil)) hg
  | @right v l r hv hg ih =>
    have hl : y ∈ P.accepts l :=
      (P.accepts_congr fun i hi =>
        hout ((P.disjoint_product v l r hg).notMem_of_mem_left hi)).mpr
        ((P.values_product v l r hg x).mp hv.accepts).1
    exact .right (ih ((P.values_product v l r hg y).mpr ⟨hl, hy⟩) fun i hi =>
      hout fun hir => hi (P.scope_product v l r hg ▸ Or.inr hir)) hg

/-- **Substitution.** If a node occurs for `x`, then any input that the node accepts and that
agrees with `x` outside the scope of the node is accepted. -/
theorem Occurs.mem_accepted {x : ι → U} {v : N} (h : P.Occurs x v) {y : ι → U}
    (hy : y ∈ P.accepts v) (hout : EqOn y x (P.scope v)ᶜ) : y ∈ P.accepted :=
  (h.subst hy hout).mem_accepted_self

variable (P)

/-- The *contexts* of a node: the parts outside its scope of the inputs for which it occurs. -/
def contexts (v : N) : Set (↥(P.scope v)ᶜ → U) :=
  (P.scope v)ᶜ.domRestrict '' {x | P.Occurs x v}

/-- **The inputs for which a node occurs form a rectangle** when the node occurs for at least one
input: they are the inputs whose part on `P.scope v` lies in `P.values v` and whose part outside
lies in `P.contexts v`. (When `v` never occurs, `P.contexts v` is empty and both sets are empty.) -/
theorem occurs_eq_rectangle (v : N) :
    {x | P.Occurs x v} = rectangle (P.scope v) (P.values v) (P.contexts v) :=
  subset_antisymm (fun x hx => ⟨hx.accepts, x, hx, rfl⟩)
    fun _ ⟨hy, _, hx, hxy⟩ => hx.subst hy (domRestrict_eq_domRestrict_iff.mp hxy).symm

/-- **A node and its contexts form a rectangle** inside the accepted set. -/
theorem rectangle_subset (v : N) :
    rectangle (P.scope v) (P.values v) (P.contexts v) ⊆ P.accepted :=
  P.occurs_eq_rectangle v ▸ fun _ hx => hx.mem_accepted_self

/-- Every node of `P` has fewer than `K` accepted assignments or fewer than `K` contexts, counted
with `Set.encard`. -/
def SmallSides (K : ℕ) : Prop :=
  ∀ v : N, (P.values v).encard < K ∨ (P.contexts v).encard < K

/-- If the accepted set is `K`-rectangle-free, every node has a side smaller than `K`. -/
theorem smallSides_of_rectangleFree (hS : RectangleFree P.accepted K) : P.SmallSides K :=
  fun v => hS _ _ _ (P.rectangle_subset v)

/-- The threshold of `SmallSides` is positive. -/
theorem SmallSides.pos {P : DecomposableDAG ι U N} (h : P.SmallSides K) : 0 < K := by
  rcases h P.root with hr | hr <;>
    exact (Nat.zero_le _).trans_lt (encard_lt_coe_iff_finite_ncard_lt.mp hr).2

/-- When the accepted set is nonempty, `SmallSides K` forces `1 < K`: the root has both a value and
a context. -/
theorem SmallSides.one_lt {P : DecomposableDAG ι U N} (h : P.SmallSides K)
    (hne : P.accepted.Nonempty) : 1 < K := by
  obtain ⟨x, hx⟩ := hne
  rcases h P.root with hr | hr <;> obtain ⟨hfin, hlt⟩ := encard_lt_coe_iff_finite_ncard_lt.mp hr
  · exact (Nat.succ_le_of_lt ((ncard_pos hfin).mpr ⟨_, hx⟩)).trans_lt hlt
  · exact (Nat.succ_le_of_lt ((ncard_pos hfin).mpr ⟨_, x, .root hx, rfl⟩)).trans_lt hlt

/-- A node accepting at least `K` assignments has fewer than `K` contexts under `SmallSides K`. -/
private theorem ncard_contexts_le (hS : P.SmallSides K) {v : N}
    (hv : ↑K ≤ (P.values v).encard) : (P.contexts v).ncard ≤ K - 1 :=
  (hS v).elim (fun h => absurd h (not_lt.mpr hv))
    fun h => Nat.le_sub_one_of_lt (encard_lt_coe_iff_finite_ncard_lt.mp h).2

/-! ### Threshold counting -/

/-- An accepting descent can stop at `v` when `v` occurs for this input and has at least
`K` assignments. At a union some accepting child must be small, even if another is large.
At a product both children must be small. Infinite value sets are always large. -/
def stops (K : ℕ) (v : N) : Set (ι → U) :=
  {x | P.Occurs x v ∧ ↑K ≤ (P.values v).encard ∧
    match P.gate v with
    | .leaf => False
    | .union c => ∃ u ∈ c, x ∈ P.accepts u ∧ (P.values u).encard < K
    | .product l r => (P.values l).encard < K ∧ (P.values r).encard < K}

/-- The threshold budget of a node: `(K - 1) ^ 2` for each child of a union and `(K - 1) ^ 3` for
a product. -/
private def budget (K : ℕ) (v : N) : ℕ :=
  match P.gate v with
  | .leaf => 0
  | .union c => (K - 1) ^ 2 * c.card
  | .product _ _ => (K - 1) ^ 3

private theorem stops_subset_accepted {K : ℕ} {v : N} : P.stops K v ⊆ P.accepted :=
  fun _ hx => hx.1.mem_accepted hx.1.accepts (eqOn_refl _ _)

/-- When the accepted set is finite, so are the pairs of a value and a context of a node: they
make up the rectangle of the node, which lies in the accepted set. -/
private theorem finite_values_prod_contexts (hfin : P.accepted.Finite) (v : N) :
    (P.values v ×ˢ P.contexts v).Finite := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ P.scope v) fun _ => U
  have hrect : rectangle (P.scope v) (P.values v) (P.contexts v) =
      e ⁻¹' (P.values v ×ˢ P.contexts v) := Set.ext fun _ => mem_rectangle
  exact (hrect ▸ hfin.subset (P.rectangle_subset v)).of_preimage e.surjective

private theorem finite_values_of_nonempty_contexts (hfin : P.accepted.Finite) {v : N}
    {c₀ : ↥(P.scope v)ᶜ → U} (hc₀ : c₀ ∈ P.contexts v) : (P.values v).Finite :=
  (P.finite_values_prod_contexts hfin v).of_prod_left ⟨c₀, hc₀⟩

private theorem finite_contexts_of_nonempty_values (hfin : P.accepted.Finite) {v : N}
    {y₀ : ↥(P.scope v) → U} (hy₀ : y₀ ∈ P.values v) : (P.contexts v).Finite :=
  (P.finite_values_prod_contexts hfin v).of_prod_right ⟨y₀, hy₀⟩

/-- **The descent stops.** If the accepted set of a smooth DAG has at least `K > 1` elements, the
descent from the root along a certificate of an accepted input stops at some node. The rank makes
the descent finite, even with shared nodes. -/
theorem exists_mem_stops (hsmooth : P.IsSmooth) (hK : 1 < K) (hS : K ≤ P.accepted.ncard)
    {x : ι → U} (hx : x ∈ P.accepted) : ∃ v, x ∈ P.stops K v := by
  classical
  have hfin : P.accepted.Finite := Set.finite_of_ncard_pos ((Nat.zero_lt_of_lt hK).trans_le hS)
  have hroot : K ≤ (P.values P.root).ncard := hS.trans
    (ncard_le_ncard_of_injOn (P.scope P.root).domRestrict (fun _ hy => hy)
      (fun _ _ _ _ h => funext fun i =>
        domRestrict_eq_domRestrict_iff.mp h (hsmooth.scope_root ▸ mem_univ i))
      (P.finite_values_of_nonempty_contexts hfin ⟨x, .root hx, rfl⟩))
  -- Take an occurring node of least rank among those accepting at least `K` assignments.
  have hex : ∃ k, ∃ v, P.rank v = k ∧ P.Occurs x v ∧ K ≤ (P.values v).ncard :=
    ⟨_, P.root, rfl, .root hx, hroot⟩
  obtain ⟨v, hv, hxv, hlarge⟩ := Nat.find_spec hex
  have hsmall {u : N} (hu : P.rank u < P.rank v) (hxu : P.Occurs x u) :
      (P.values u).encard < K :=
    encard_lt_coe_iff_finite_ncard_lt.mpr
      ⟨P.finite_values_of_nonempty_contexts hfin ⟨x, hxu, rfl⟩,
        not_le.mp fun h => Nat.find_min hex (hv ▸ hu) ⟨u, rfl, hxu, h⟩⟩
  refine ⟨v, hxv, le_of_not_gt fun h =>
    (not_lt.mpr hlarge) (encard_lt_coe_iff_finite_ncard_lt.mp h).2, ?_⟩
  cases hg : P.gate v with
  | leaf =>
    have := (P.finite_values_of_nonempty_contexts hfin ⟨x, hxv, rfl⟩).to_subtype
    have := ncard_le_one_iff_subsingleton.mpr (P.values_subsingleton v hg)
    omega
  | union c =>
    obtain ⟨u, hu, hxu⟩ := (P.values_union v c hg x).mp hxv.accepts
    exact ⟨u, hu, hxu, hsmall (P.rank_union v c hg u hu) (.union hxv hg hu hxu)⟩
  | product l r =>
    exact ⟨hsmall (P.rank_product v l r hg).1 (.left hxv hg),
      hsmall (P.rank_product v l r hg).2 (.right hxv hg)⟩

/-- For a product node `v` with children `l` and `r`, the number of inputs stopping at `v` is at
most `(K - 1) ^ 2 * (P.contexts v).ncard`: an input is determined by its parts on the scopes of
both children and its context. -/
private theorem ncard_stops_product_le (hfin : P.accepted.Finite) {v l r : N}
    (hg : P.gate v = .product l r) :
    (P.stops K v).ncard ≤ (K - 1) ^ 2 * (P.contexts v).ncard := by
  rcases (P.stops K v).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  have hsmall : (P.values l).encard < K ∧ (P.values r).encard < K := by
    have hs := hx₀.2.2
    rw [hg] at hs
    exact hs
  obtain ⟨hvl, hl⟩ := encard_lt_coe_iff_finite_ncard_lt.mp hsmall.1
  obtain ⟨hvr, hr⟩ := encard_lt_coe_iff_finite_ncard_lt.mp hsmall.2
  have hcv := P.finite_contexts_of_nonempty_values hfin hx₀.1.accepts
  calc (P.stops K v).ncard
      ≤ (P.values l ×ˢ P.values r ×ˢ P.contexts v).ncard := by
        refine ncard_le_ncard_of_injOn
          (fun x => ((P.scope l).domRestrict x, (P.scope r).domRestrict x,
            (P.scope v)ᶜ.domRestrict x))
          (fun x ⟨hx, _, _⟩ =>
            let h := (P.values_product v l r hg x).mp hx.accepts
            ⟨h.1, h.2, x, hx, rfl⟩) ?_ (hvl.prod (hvr.prod hcv))
        intro x _ y _ h
        simp only [Prod.mk.injEq, domRestrict_eq_domRestrict_iff] at h
        rcases h with ⟨hl, hr, hc⟩
        exact funext fun i => (Classical.em (i ∈ P.scope v)).elim
          (fun hi => (P.scope_product v l r hg ▸ hi).elim (hl ·) (hr ·)) (hc ·)
    _ ≤ (K - 1) ^ 2 * (P.contexts v).ncard := by
        rw [ncard_prod, ncard_prod, sq, mul_assoc]
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl)

/-- **The charge at a node.** Under `IsSmooth` and `SmallSides K`, the descent stops at a node `v`
for at most the budget of `v` inputs. -/
private theorem ncard_stops_le (hsmooth : P.IsSmooth) (hfin : P.accepted.Finite)
    (hS : P.SmallSides K) (v : N) :
    (P.stops K v).ncard ≤ P.budget K v := by
  by_cases hlarge : ↑K ≤ (P.values v).encard
  swap
  · simp [stops, hlarge]
  have hout := P.ncard_contexts_le hS hlarge
  cases hg : P.gate v with
  | leaf => simp [stops, hg]
  | union c =>
    -- An input is determined by the child through which it stops, its part on the scope of that
    -- child, and its context.
    let T (u : N) := {x | P.Occurs x v ∧ x ∈ P.accepts u ∧ (P.values u).ncard < K}
    have hcover : P.stops K v ⊆ ⋃ u ∈ c, T u := fun x ⟨hx, _, hs⟩ => by
      obtain ⟨u, hu, hxu, hsmall⟩ := hg ▸ hs
      exact mem_iUnion₂.mpr ⟨u, hu, hx, hxu, (encard_lt_coe_iff_finite_ncard_lt.mp hsmall).2⟩
    have hT (u : N) (hu : u ∈ c) : (T u).ncard ≤ (K - 1) ^ 2 := by
      by_cases hsmall : (P.values u).ncard < K
      swap
      · simp [T, hsmall]
      rcases (T u).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀, hxu, _⟩
      · simp [hemp]
      have hvu : (P.values u).Finite :=
        P.finite_values_of_nonempty_contexts hfin ⟨x₀, .union hx₀ hg hu hxu, rfl⟩
      have hcv := P.finite_contexts_of_nonempty_values hfin hx₀.accepts
      calc (T u).ncard
          ≤ (P.values u ×ˢ P.contexts v).ncard :=
            ncard_le_ncard_of_injOn
              (fun x => ((P.scope u).domRestrict x, (P.scope v)ᶜ.domRestrict x))
              (fun x ⟨hx, hxu, _⟩ => ⟨hxu, x, hx, rfl⟩)
              (fun x _ y _ h =>
                domRestrict_prodMk_injective _ (hsmooth.scope_union v c hg u hu ▸ h))
              (hvu.prod hcv)
        _ ≤ (K - 1) ^ 2 := by
            rw [ncard_prod, sq]
            exact Nat.mul_le_mul (by omega) hout
    calc (P.stops K v).ncard
        ≤ (⋃ u ∈ c, T u).ncard := ncard_le_ncard hcover
            (hfin.subset (iUnion₂_subset fun _ _ _ hx =>
              hx.1.mem_accepted hx.1.accepts (eqOn_refl _ _)))
      _ ≤ ∑ u ∈ c, (T u).ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _u ∈ c, (K - 1) ^ 2 := Finset.sum_le_sum hT
      _ = P.budget K v := by simp [budget, hg, mul_comm]
  | product l r =>
    calc (P.stops K v).ncard
        ≤ (K - 1) ^ 2 * (P.contexts v).ncard := P.ncard_stops_product_le hfin hg
      _ ≤ (K - 1) ^ 2 * (K - 1) := Nat.mul_le_mul_left _ hout
      _ = P.budget K v := by rw [budget, hg, pow_succ (K - 1) 2]

/-- The size contribution of a gate: `0` for a leaf, `c.card` for a union of `c`, and `1` for a
product. -/
def Gate.weight : Gate N → ℕ
  | .leaf => 0
  | .union c => c.card
  | .product _ _ => 1

/-- A leaf gate has weight `0`. -/
@[simp] theorem Gate.weight_leaf : (Gate.leaf : Gate N).weight = 0 := rfl

/-- A union gate has weight equal to the number of its children. -/
@[simp] theorem Gate.weight_union (c : Finset N) : (Gate.union c).weight = c.card := rfl

/-- A product gate has weight `1`. -/
@[simp] theorem Gate.weight_product (l r : N) : (Gate.product l r).weight = 1 := rfl

section Size

variable [Fintype N]

/-- The number of union edges: the children of each union, a shared child being counted once
for each of its parents. -/
def unionEdges : ℕ :=
  ∑ v, match P.gate v with
    | .union c => c.card
    | _ => 0

/-- The number of products. -/
def products : ℕ :=
  ∑ v, match P.gate v with
    | .product _ _ => 1
    | _ => 0

/-- The size of the DAG: its union edges and its products. Leaves are free. -/
def size : ℕ :=
  P.unionEdges + P.products

/-- The size of a decomposable DAG is the sum of its gate weights. -/
theorem size_eq_sum_weight : P.size = ∑ v : N, (P.gate v).weight := by
  rw [size, unionEdges, products, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by cases P.gate v <;> rfl

/-- **Threshold counting under `SmallSides`.** If every node of a smooth decomposable DAG has a
side smaller than `K` and the accepted set has at least `K` elements, then

`|accepted| ≤ (K - 1) ^ 2 · #(union edges) + (K - 1) ^ 3 · #(products)`. -/
theorem ncard_accepted_le_of_smallSides (hsmooth : P.IsSmooth) (hsmall : P.SmallSides K)
    (hS : K ≤ P.accepted.ncard) :
    P.accepted.ncard ≤ (K - 1) ^ 2 * P.unionEdges + (K - 1) ^ 3 * P.products := by
  have hK : 1 < K := hsmall.one_lt <| nonempty_of_ncard_ne_zero (by have := hsmall.pos; omega)
  have hfin : P.accepted.Finite := Set.finite_of_ncard_pos (hsmall.pos.trans_le hS)
  calc P.accepted.ncard
      ≤ (⋃ v ∈ (Finset.univ : Finset N), P.stops K v).ncard :=
        ncard_le_ncard
          (fun x hx => (P.exists_mem_stops hsmooth hK hS hx).elim fun v hv =>
            mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hv⟩)
          (hfin.subset (iUnion₂_subset fun _ _ => P.stops_subset_accepted))
    _ ≤ ∑ v, (P.stops K v).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ v, P.budget K v := Finset.sum_le_sum fun v _ => P.ncard_stops_le hsmooth hfin hsmall v
    _ = (K - 1) ^ 2 * P.unionEdges + (K - 1) ^ 3 * P.products := by
      simp only [unionEdges, products, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by cases hg : P.gate v <;> simp [budget, hg]

/-- **Threshold counting for smooth decomposable DAGs.** If the set represented by a smooth
decomposable DAG is `K`-rectangle-free and has at least `K` elements, then

`|accepted| ≤ (K - 1) ^ 2 · #(union edges) + (K - 1) ^ 3 · #(products)`.

Unions need not be disjoint, and different branches may split the coordinates differently. -/
theorem ncard_accepted_le (hsmooth : P.IsSmooth) (hrect : RectangleFree P.accepted K)
    (hS : K ≤ P.accepted.ncard) :
    P.accepted.ncard ≤ (K - 1) ^ 2 * P.unionEdges + (K - 1) ^ 3 * P.products :=
  P.ncard_accepted_le_of_smallSides hsmooth (P.smallSides_of_rectangleFree hrect) hS

/-- **Threshold counting by size.** If the set represented by a smooth decomposable DAG is
`K`-rectangle-free and has at least `K` elements, then `|accepted| ≤ (K - 1) ^ 3 · size`. -/
theorem ncard_accepted_le_size (hsmooth : P.IsSmooth) (hrect : RectangleFree P.accepted K)
    (hS : K ≤ P.accepted.ncard) : P.accepted.ncard ≤ (K - 1) ^ 3 * P.size := by
  have hpow : (K - 1) ^ 2 ≤ (K - 1) ^ 3 :=
    (Nat.eq_zero_or_pos (K - 1)).elim (by simp +contextual) fun h =>
      Nat.pow_le_pow_right h (by omega)
  calc P.accepted.ncard ≤ (K - 1) ^ 2 * P.unionEdges + (K - 1) ^ 3 * P.products :=
        P.ncard_accepted_le hsmooth hrect hS
    _ ≤ (K - 1) ^ 3 * P.unionEdges + (K - 1) ^ 3 * P.products := by gcongr
    _ = (K - 1) ^ 3 * P.size := by rw [size, mul_add]

end Size

/-! ### Multi-partition balanced rectangle covers -/

section MultiPartitionCover

open Function Cslib.Communication.MultiPartition

variable {P} [Fintype ι]

/-- The scope of a node as a `Finset`, using a single fixed classical instance so all lemmas share
one `Fintype` instance. -/
private noncomputable def scopeFinset (P : DecomposableDAG ι U N) (v : N) : Finset ι :=
  open Classical in (P.scope v).toFinset

private theorem mem_scopeFinset {v : N} {i : ι} : i ∈ P.scopeFinset v ↔ i ∈ P.scope v := by
  classical
  simp [scopeFinset]

private theorem scopeFinset_subset_of_union {v : N} {c : Finset N} (hg : P.gate v = .union c)
    {u : N} (hu : u ∈ c) : P.scopeFinset u ⊆ P.scopeFinset v := fun _ hi =>
  P.mem_scopeFinset.mpr (P.scope_union v c hg u hu (P.mem_scopeFinset.mp hi))

private theorem scopeFinset_product {v l r : N} (hg : P.gate v = .product l r) [DecidableEq ι] :
    P.scopeFinset v = P.scopeFinset l ∪ P.scopeFinset r := by
  ext i
  simp only [Finset.mem_union, P.mem_scopeFinset, P.scope_product v l r hg, mem_union]

/-- Whether a node's own heavy-descent fiber is a balanced rectangle: either its scope is balanced,
or it is a leaf whose scope has more than `2n / 3` coordinates. -/
private def IsOwnStop [DecidableEq ι] (P : DecomposableDAG ι U N) (v : N) : Prop :=
  IsBalanced (P.scopeFinset v) ∨
    (P.gate v = .leaf ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset v).card)

/-- The heavier child of a product gate, chosen deterministically by scope cardinality. -/
private noncomputable def heavyChild (P : DecomposableDAG ι U N) (l r : N) : N :=
  if (P.scopeFinset r).card ≤ (P.scopeFinset l).card then l else r

/-- One step of the heavy-child descent from a node with more than `2n / 3` coordinates: to
`heavyChild l r` at a product, or to an accepting child with at least `n / 3` coordinates at a
union. -/
private inductive HeavyStep (P : DecomposableDAG ι U N) (x : ι → U) : N → N → Prop
  | product {v l r : N} : 2 * Fintype.card ι < 3 * (P.scopeFinset v).card →
      P.gate v = .product l r → HeavyStep P x v (P.heavyChild l r)
  | union {v u : N} {cs : Finset N} : 2 * Fintype.card ι < 3 * (P.scopeFinset v).card →
      P.gate v = .union cs → u ∈ cs → x ∈ P.accepts u →
      Fintype.card ι ≤ 3 * (P.scopeFinset u).card → HeavyStep P x v u

/-- A node `v` is reached from `P.root` by the heavy-child descent on an accepted input `x`. -/
private def HeavyOccurs (P : DecomposableDAG ι U N) (x : ι → U) (v : N) : Prop :=
  x ∈ P.accepted ∧ Relation.ReflTransGen (P.HeavyStep x) P.root v

private theorem HeavyOccurs.accepts {x : ι → U} {v : N} (h : P.HeavyOccurs x v) :
    x ∈ P.accepts v := by
  obtain ⟨hx, hp⟩ := h
  induction hp with
  | refl => exact hx
  | @tail u _ _ hs ih =>
    cases hs with
    | product _ hg =>
      have hlr := (P.values_product u _ _ hg x).mp ih
      dsimp only [heavyChild]
      split_ifs
      · exact hlr.1
      · exact hlr.2
    | union _ _ _ hw _ => exact hw

private theorem HeavyOccurs.subst {x : ι → U} {v : N} (h : P.HeavyOccurs x v) {y : ι → U}
    (hy : y ∈ P.accepts v) (hout : EqOn y x (P.scope v)ᶜ) : P.HeavyOccurs y v := by
  obtain ⟨hx, hp⟩ := h
  induction hp with
  | refl => exact ⟨hy, .refl⟩
  | @tail u w hpu hs ih =>
    cases hs with
    | @product l r hbig hg =>
      have hlr := (P.values_product u l r hg x).mp (HeavyOccurs.accepts ⟨hx, hpu⟩)
      have hdisj := P.disjoint_product u l r hg
      have hsc := P.scope_product u l r hg
      have hyu : y ∈ P.accepts u ∧ EqOn y x (P.scope u)ᶜ := by
        dsimp only [heavyChild] at hy hout
        split_ifs at hy hout
        · exact ⟨(P.values_product u l r hg y).mpr
              ⟨hy, (P.accepts_congr (hout.mono hdisj.subset_compl_left)).mpr hlr.2⟩,
            hout.mono (compl_subset_compl.mpr (hsc ▸ subset_union_left))⟩
        · exact ⟨(P.values_product u l r hg y).mpr
              ⟨(P.accepts_congr (hout.mono hdisj.subset_compl_right)).mpr hlr.1, hy⟩,
            hout.mono (compl_subset_compl.mpr (hsc ▸ subset_union_right))⟩
      have hiu := ih hyu.1 hyu.2
      exact ⟨hiu.1, hiu.2.tail (.product hbig hg)⟩
    | union hbig hg hw _ hge =>
      have hiu := ih ((P.values_union u _ hg y).mpr ⟨w, hw, hy⟩)
        (hout.mono (compl_subset_compl.mpr (P.scope_union u _ hg w hw)))
      exact ⟨hiu.1, hiu.2.tail (.union hbig hg hw hy hge)⟩

omit [Fintype ι] in
private theorem IsDeterministic.eq_of_mem_accepts (hdet : P.IsDeterministic)
    {v : N} {cs : Finset N} (hg : P.gate v = .union cs) {u₁ u₂ : N}
    (h₁ : u₁ ∈ cs) (h₂ : u₂ ∈ cs) {x : ι → U}
    (hx₁ : x ∈ P.accepts u₁) (hx₂ : x ∈ P.accepts u₂) : u₁ = u₂ := by
  by_contra hne
  exact (hdet v cs hg u₁ h₁ u₂ h₂ hne).notMem_of_mem_left hx₁ hx₂

private theorem HeavyStep.unique (hdet : P.IsDeterministic) {x : ι → U} {u v₁ v₂ : N}
    (h₁ : P.HeavyStep x u v₁) (h₂ : P.HeavyStep x u v₂) : v₁ = v₂ := by
  cases h₁ with
  | product _ hg₁ =>
    cases h₂ with
    | product _ hg₂ =>
      cases hg₁.symm.trans hg₂
      rfl
    | union _ hg₂ => cases hg₁.symm.trans hg₂
  | union _ hg₁ hm₁ hx₁ _ =>
    cases h₂ with
    | product _ hg₂ => cases hg₁.symm.trans hg₂
    | union _ hg₂ hm₂ hx₂ _ =>
      cases hg₁.symm.trans hg₂
      exact hdet.eq_of_mem_accepts hg₁ hm₁ hm₂ hx₁ hx₂

private theorem HeavyOccurs.eq_of_not_step (hdet : P.IsDeterministic) {x : ι → U}
    {v₁ v₂ : N} (h₁ : P.HeavyOccurs x v₁) (h₂ : P.HeavyOccurs x v₂)
    (ht₁ : ∀ w, ¬ P.HeavyStep x v₁ w) (ht₂ : ∀ w, ¬ P.HeavyStep x v₂ w) : v₁ = v₂ := by
  obtain ⟨-, hp₁⟩ := h₁
  obtain ⟨-, hp₂⟩ := h₂
  generalize P.root = u at hp₁ hp₂
  induction hp₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hp₂.cases_head.elim id fun ⟨w, hs, _⟩ => (ht₁ w hs).elim
  | head hs₁ _ ih =>
    exact hp₂.cases_head.elim (fun h => (ht₂ _ (h ▸ hs₁)).elim)
      fun ⟨_, hs₂, hp₂'⟩ => ih (hs₁.unique hdet hs₂ ▸ hp₂')

private theorem isBalancedRectangle_heavyOccurs_of_isOwnStop [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {v : N} (hv : P.IsOwnStop v) :
    IsBalancedRectangle {z | P.HeavyOccurs z v} := by
  rcases hv with hbal | ⟨hg, hbig⟩
  · refine isBalancedRectangle_of_piecewise_mem hbal fun z₁ hz₁ z₂ hz₂ => ?_
    have hacc : (P.scopeFinset v).piecewise z₁ z₂ ∈ P.accepts v :=
      (P.accepts_congr fun i hi =>
        Finset.piecewise_eq_of_mem _ _ _ (P.mem_scopeFinset.mpr hi)).mpr hz₁.accepts
    exact hz₂.subst hacc fun i hi =>
      Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (P.mem_scopeFinset.mp h)
  · obtain ⟨X, -, hXv, hXb⟩ := exists_isBalanced hn (Finset.empty_subset (P.scopeFinset v))
      (by simp) (by omega)
    refine isBalancedRectangle_of_piecewise_mem hXb fun z₁ hz₁ z₂ hz₂ => ?_
    have heq : X.piecewise z₁ z₂ = z₂ := funext fun i => by
      by_cases hi : i ∈ X
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
        exact congrFun (P.values_subsingleton v hg hz₁.accepts hz₂.accepts)
          ⟨i, P.mem_scopeFinset.mp (hXv hi)⟩
      · exact Finset.piecewise_eq_of_notMem _ _ _ hi
    rwa [heq]

private theorem isBalancedRectangle_heavyOccurs_union_small [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {w c : N} {cs : Finset N} (hg : P.gate w = .union cs) (hc : c ∈ cs)
    (hw : 2 * Fintype.card ι < 3 * (P.scopeFinset w).card)
    (hsmall : 3 * (P.scopeFinset c).card < Fintype.card ι) :
    IsBalancedRectangle {z | P.HeavyOccurs z w ∧ z ∈ P.accepts c} := by
  obtain ⟨X, hcX, hXw, hXb⟩ :=
    exists_isBalanced hn (P.scopeFinset_subset_of_union hg hc) (by omega) (by omega)
  refine isBalancedRectangle_of_piecewise_mem hXb fun z₁ hz₁ z₂ hz₂ => ?_
  have hzc : X.piecewise z₁ z₂ ∈ P.accepts c :=
    (P.accepts_congr fun i hi =>
      Finset.piecewise_eq_of_mem _ _ _ (hcX (P.mem_scopeFinset.mpr hi))).mpr hz₁.2
  exact ⟨hz₂.1.subst ((P.values_union w cs hg _).mpr ⟨c, hc, hzc⟩) fun i hi =>
    Finset.piecewise_eq_of_notMem _ _ _ fun hiX =>
      hi (P.mem_scopeFinset.mp (hXw hiX)), hzc⟩

/-- **Balanced descent step.** Walking down the heavy-child descent for `x` from a non-leaf node
`u` with more than `2n / 3` coordinates in its scope—always to the heavier child at a product and
to an accepting child at a union—must encounter either:
1. a product node whose heavier child is an `IsOwnStop` reached by `HeavyOccurs`;
2. a union node with `> 2n / 3` coordinates and an `IsOwnStop` child reached by `HeavyOccurs`;
3. a union node with `> 2n / 3` coordinates reached by `HeavyOccurs` and an accepting child with
   `< n / 3` coordinates. -/
private theorem exists_balancedStep [DecidableEq ι] {x : ι → U} :
    ∀ u : N, P.HeavyOccurs x u → 2 * Fintype.card ι < 3 * (P.scopeFinset u).card →
      P.gate u ≠ .leaf →
      (∃ w l r, P.gate w = .product l r ∧ P.HeavyOccurs x (P.heavyChild l r) ∧
          P.IsOwnStop (P.heavyChild l r)) ∨
      (∃ w cs c, P.gate w = .union cs ∧ c ∈ cs ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset w).card ∧
          P.HeavyOccurs x c ∧ P.IsOwnStop c) ∨
      (∃ w cs c, P.gate w = .union cs ∧ c ∈ cs ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset w).card ∧
          P.HeavyOccurs x w ∧ x ∈ P.accepts c ∧ 3 * (P.scopeFinset c).card < Fintype.card ι) := by
  set n := Fintype.card ι
  intro u
  induction u using (_root_.measure P.rank).wf.induction with
  | h u ih =>
    intro hu hlarge hne
    cases hg : P.gate u with
    | leaf => exact absurd hg hne
    | product l r =>
      have hcard : (P.scopeFinset u).card ≤ (P.scopeFinset l).card + (P.scopeFinset r).card :=
        P.scopeFinset_product hg ▸ Finset.card_union_le _ _
      set c := P.heavyChild l r with hc_def
      have hxc : P.HeavyOccurs x c := ⟨hu.1, hu.2.tail (.product hlarge hg)⟩
      have hsub : P.rank c < P.rank u ∧ (P.scopeFinset u).card ≤ 2 * (P.scopeFinset c).card := by
        dsimp only [c, heavyChild]
        split_ifs with hlr
        · exact ⟨(P.rank_product u l r hg).1, by omega⟩
        · exact ⟨(P.rank_product u l r hg).2, by omega⟩
      by_cases hbig : 2 * n < 3 * (P.scopeFinset c).card
      · by_cases hleaf : P.gate c = .leaf
        · exact .inl ⟨u, l, r, hg, hxc, .inr ⟨hleaf, hbig⟩⟩
        · exact ih c hsub.1 hxc hbig hleaf
      · exact .inl ⟨u, l, r, hg, hxc,
          .inl (isBalanced_iff.mpr ⟨by rw [← hc_def]; omega, by rw [← hc_def]; omega⟩)⟩
    | union cs =>
      obtain ⟨c, hc, hxc⟩ := (P.values_union u cs hg x).mp hu.accepts
      by_cases hlow : 3 * (P.scopeFinset c).card < n
      · exact .inr (.inr ⟨u, cs, c, hg, hc, hlarge, hu, hxc, hlow⟩)
      have hxo : P.HeavyOccurs x c :=
        ⟨hu.1, hu.2.tail (.union hlarge hg hc hxc (not_lt.mp hlow))⟩
      by_cases hbig : 2 * n < 3 * (P.scopeFinset c).card
      · by_cases hleaf : P.gate c = .leaf
        · exact .inr (.inl ⟨u, cs, c, hg, hc, hlarge, hxo, .inr ⟨hleaf, hbig⟩⟩)
        · exact ih c (P.rank_union u cs hg c hc) hxo hbig hleaf
      · exact .inr (.inl ⟨u, cs, c, hg, hc, hlarge, hxo,
          .inl (isBalanced_iff.mpr ⟨by omega, by omega⟩)⟩)

private theorem isBalancedRectangle_accepted_of_root_small [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) (hroot : 3 * (P.scopeFinset P.root).card < Fintype.card ι) :
    IsBalancedRectangle P.accepted := by
  obtain ⟨X, hX, -, hXb⟩ := exists_isBalanced hn (Finset.subset_univ (P.scopeFinset P.root))
    (by omega) (by simp; omega)
  refine isBalancedRectangle_of_piecewise_mem hXb fun x hx z _ => ?_
  exact (P.accepts_congr fun i hi =>
    Finset.piecewise_eq_of_mem _ _ _ (hX (P.mem_scopeFinset.mpr hi))).mpr hx

/-- **BCMS multi-partition cover by size.** Over `n ≥ 2` coordinates and an arbitrary alphabet `U`,
any (not necessarily smooth or deterministic) decomposable DAG admits a cover of its accepted set
by `max 1 P.size` balanced rectangles [BovaCapelliMengelSlivovsky2016]. -/
theorem exists_isCover_size [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin (max 1 P.size) → Set (ι → U), IsCover P.accepted R := by
  classical
  set n := Fintype.card ι
  obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
    (by simp) (by simp; omega)
  have hpos : 0 < max 1 P.size := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  -- Helper: a single balanced rectangle equal to `P.accepted` fills slot `0`, with `∅` elsewhere.
  have single (hR : IsBalancedRectangle P.accepted) :
      ∃ R : Fin (max 1 P.size) → Set (ι → U), IsCover P.accepted R := by
    refine ⟨fun i => if i.val = 0 then P.accepted else ∅, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hR
      · exact isBalancedRectangle_empty hX₀
    · refine subset_antisymm (iUnion_subset fun i => by split_ifs <;> simp) fun x hx =>
        mem_iUnion.mpr ⟨⟨0, hpos⟩, by simpa using hx⟩
  -- Handle empty accepted set and root-stopping cases with one rectangle.
  rcases P.accepted.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact single (hemp ▸ isBalancedRectangle_empty hX₀)
  by_cases hsmall : 3 * (P.scopeFinset P.root).card < n
  · exact single (P.isBalancedRectangle_accepted_of_root_small hn hsmall)
  have hroot_eq : {z | P.HeavyOccurs z P.root} = P.accepted :=
    subset_antisymm (fun _ hz => hz.1) fun _ hz => ⟨hz, .refl⟩
  by_cases hown : P.IsOwnStop P.root
  · exact single (hroot_eq ▸ P.isBalancedRectangle_heavyOccurs_of_isOwnStop hn hown)
  -- Otherwise `P.root` is a union or product with `> 2n / 3` coordinates, so `1 ≤ P.size`.
  have hbig_root : 2 * n < 3 * (P.scopeFinset P.root).card := by
    by_contra hle
    exact hown (.inl (isBalanced_iff.mpr ⟨by omega, by omega⟩))
  have hne_root : P.gate P.root ≠ .leaf := fun h => hown (.inr ⟨h, hbig_root⟩)
  have hsize_pos : 1 ≤ P.size := by
    rw [P.size_eq_sum_weight]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ P.root))
    cases hg : P.gate P.root with
    | leaf => exact absurd hg hne_root
    | union cs =>
      obtain ⟨u, hu, -⟩ := (P.values_union P.root cs hg x₀).mp hx₀
      exact Finset.card_pos.mpr ⟨u, hu⟩
    | product _ _ => exact le_rfl
  -- Index one rectangle per union edge and one per product node.
  let UnionEdge := Σ v : N, {u : N // ∃ cs, P.gate v = .union cs ∧ u ∈ cs}
  let ProdNode := {v : N // ∃ l r, P.gate v = .product l r}
  have hcard_union : Fintype.card UnionEdge = P.unionEdges := by
    rw [Fintype.card_sigma, unionEdges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_subtype]
    cases P.gate v with
    | leaf | product _ _ => simp
    | union cs =>
      have hfilt : (Finset.univ.filter fun u => ∃ cs', Gate.union cs = .union cs' ∧ u ∈ cs') =
          cs := by ext u; simp
      rw [hfilt]
  have hcard_prod : Fintype.card ProdNode = P.products := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, products]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hg : P.gate v <;> simp
  have hcard_sum : Fintype.card (UnionEdge ⊕ ProdNode) = max 1 P.size := by
    rw [Fintype.card_sum, hcard_union, hcard_prod, ← size, Nat.max_eq_right hsize_pos]
  let slotRect : UnionEdge ⊕ ProdNode → Set (ι → U)
    | .inl ⟨w, ⟨c, _⟩⟩ =>
      if 2 * n < 3 * (P.scopeFinset w).card then
        if 3 * (P.scopeFinset c).card < n then {z | P.HeavyOccurs z w ∧ z ∈ P.accepts c}
        else if P.IsOwnStop c then {z | P.HeavyOccurs z c}
        else ∅
      else ∅
    | .inr ⟨w, hw⟩ =>
      let c := P.heavyChild hw.choose hw.choose_spec.choose
      if P.IsOwnStop c then {z | P.HeavyOccurs z c} else ∅
  have hbal : ∀ s, IsBalancedRectangle (slotRect s) := by
    rintro (⟨w, ⟨c, hc⟩⟩ | ⟨w, hw⟩)
    · dsimp only [slotRect]
      split_ifs with h1 h2 h3
      · exact P.isBalancedRectangle_heavyOccurs_union_small hn
          hc.choose_spec.1 hc.choose_spec.2 h1 h2
      · exact P.isBalancedRectangle_heavyOccurs_of_isOwnStop hn h3
      · exact isBalancedRectangle_empty hX₀
      · exact isBalancedRectangle_empty hX₀
    · dsimp only [slotRect]
      split_ifs with h1
      · exact P.isBalancedRectangle_heavyOccurs_of_isOwnStop hn h1
      · exact isBalancedRectangle_empty hX₀
  have hsub : ∀ s, slotRect s ⊆ P.accepted := by
    rintro (⟨w, ⟨c, _⟩⟩ | ⟨w, hw⟩)
    · dsimp only [slotRect]
      split_ifs
      · exact fun _ hz => hz.1.1
      · exact fun _ hz => hz.1
      · exact empty_subset _
      · exact empty_subset _
    · dsimp only [slotRect]
      split_ifs
      · exact fun _ hz => hz.1
      · exact empty_subset _
  have hcov : ⋃ s, slotRect s = P.accepted := by
    refine subset_antisymm (iUnion_subset hsub) fun x hx => mem_iUnion.mpr ?_
    rcases P.exists_balancedStep P.root ⟨hx, .refl⟩ hbig_root hne_root with
      ⟨w, l, r, hg, hxc, hstop⟩ | ⟨w, cs, c, hg, hc, hbig, hxc, hstop⟩ |
      ⟨w, cs, c, hg, hc, hbig, hxw, hxc, hlow⟩
    · refine ⟨.inr ⟨w, l, r, hg⟩, ?_⟩
      dsimp only [slotRect]
      have hlr : (⟨l, r, hg⟩ : ∃ l r, P.gate w = .product l r).choose = l ∧
          (⟨l, r, hg⟩ : ∃ l r, P.gate w = .product l r).choose_spec.choose = r :=
        Gate.product.inj
          ((⟨l, r, hg⟩ : ∃ l r, P.gate w = .product l r).choose_spec.choose_spec.symm.trans hg)
      have hhc : P.heavyChild (⟨l, r, hg⟩ : ∃ l r, P.gate w = .product l r).choose
          (⟨l, r, hg⟩ : ∃ l r, P.gate w = .product l r).choose_spec.choose = P.heavyChild l r :=
        congrArg₂ P.heavyChild hlr.1 hlr.2
      rw [hhc, ite_eq_left hstop]
      exact hxc
    · refine ⟨.inl ⟨w, c, cs, hg, hc⟩, ?_⟩
      dsimp only [slotRect]
      have hnotlow : ¬3 * (P.scopeFinset c).card < n := by
        rcases hstop with hb | ⟨-, hb⟩
        · have := isBalanced_iff.mp hb; omega
        · omega
      rw [ite_eq_left hbig, ite_eq_right hnotlow, ite_eq_left hstop]
      exact hxc
    · refine ⟨.inl ⟨w, c, cs, hg, hc⟩, ?_⟩
      dsimp only [slotRect]
      rw [ite_eq_left hbig, ite_eq_left hlow]
      exact ⟨hxw, hxc⟩
  let e : Fin (max 1 P.size) ≃ UnionEdge ⊕ ProdNode :=
    (Equiv.cast (congrArg Fin hcard_sum.symm)).trans (Fintype.equivFin _).symm
  exact ⟨fun i => slotRect (e i), fun i => hbal (e i), (e.iSup_comp (g := slotRect)).trans hcov⟩

/-- **BCMS cover-number bound by size.** Over `n ≥ 2` coordinates and an arbitrary alphabet `U`,
the multi-partition rectangle cover number of a decomposable DAG is at most `max 1 P.size`
[BovaCapelliMengelSlivovsky2016]. -/
theorem coverNumber_accepted_le_size [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι) : coverNumber P.accepted ≤ (max 1 P.size : ℕ) :=
  (P.exists_isCover_size hn).elim fun _ hR => hR.coverNumber_le

/-- At most one child of a large binary union whose scope is the union of its children's scopes has
fewer than `n / 3` coordinates. -/
private theorem eq_of_small_union_children
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u)
    {w : N} {cs : Finset N} (hg : P.gate w = .union cs)
    (hw : 2 * Fintype.card ι < 3 * (P.scopeFinset w).card)
    {c₁ c₂ : N} (hc₁ : c₁ ∈ cs) (hc₂ : c₂ ∈ cs)
    (h₁ : 3 * (P.scopeFinset c₁).card < Fintype.card ι)
    (h₂ : 3 * (P.scopeFinset c₂).card < Fintype.card ι) : c₁ = c₂ := by
  classical
  by_contra hne
  have hcs_eq : ({c₁, c₂} : Finset N) = cs :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hc₁, Finset.singleton_subset_iff.mpr hc₂⟩)
      ((hbin w cs hg).1.trans_eq (Finset.card_pair hne).symm)
  have hscope : P.scopeFinset w ⊆ P.scopeFinset c₁ ∪ P.scopeFinset c₂ := fun i hi => by
    have hiw := P.mem_scopeFinset.mp hi
    rw [(hbin w cs hg).2, ← hcs_eq] at hiw
    simpa [P.mem_scopeFinset] using hiw
  finset_card

/-- The balanced rectangle assigned to each node `v` by the heavy-child descent. -/
private noncomputable def nodeRect [DecidableEq ι] (P : DecomposableDAG ι U N) (v : N) :
    Set (ι → U) :=
  open Classical in
  if 3 * (P.scopeFinset P.root).card < Fintype.card ι then
    if v = P.root then P.accepted else ∅
  else if P.IsOwnStop v then {z | P.HeavyOccurs z v}
  else if h : ∃ cs c, P.gate v = .union cs ∧ c ∈ cs ∧
      2 * Fintype.card ι < 3 * (P.scopeFinset v).card ∧
      3 * (P.scopeFinset c).card < Fintype.card ι then
    {z | P.HeavyOccurs z v ∧ z ∈ P.accepts h.choose_spec.choose}
  else ∅

private theorem isCover_nodeRect [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι)
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u) :
    IsCover P.accepted (fun i => P.nodeRect ((Fintype.equivFin N).symm i)) := by
  classical
  obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
    (by simp) (by
      rw [Finset.card_univ]
      omega)
  refine ⟨fun i => ?_, ((Fintype.equivFin N).symm.iSup_comp (g := P.nodeRect)).trans
    (subset_antisymm (iUnion_subset fun v => ?_) fun x hx => mem_iUnion.mpr ?_)⟩
  · dsimp only [nodeRect]
    split_ifs with hroot _ h1 h2
    · exact P.isBalancedRectangle_accepted_of_root_small hn hroot
    · exact isBalancedRectangle_empty hX₀
    · exact P.isBalancedRectangle_heavyOccurs_of_isOwnStop hn h1
    · obtain ⟨hg, hc, hw, hs⟩ := h2.choose_spec.choose_spec
      exact P.isBalancedRectangle_heavyOccurs_union_small hn hg hc hw hs
    · exact isBalancedRectangle_empty hX₀
  · dsimp only [nodeRect]
    split_ifs
    · exact Subset.rfl
    · exact empty_subset _
    · exact fun _ hz => hz.1
    · exact fun _ hz => hz.1.1
    · exact empty_subset _
  · by_cases hroot : 3 * (P.scopeFinset P.root).card < Fintype.card ι
    · exact ⟨P.root, by simpa [nodeRect, hroot] using hx⟩
    have hmem_own : ∀ {v}, P.IsOwnStop v → P.HeavyOccurs x v → x ∈ P.nodeRect v := by
      intro v hv hxv
      rwa [nodeRect, ite_eq_right hroot, ite_eq_left hv]
    by_cases hown : P.IsOwnStop P.root
    · exact ⟨P.root, hmem_own hown ⟨hx, .refl⟩⟩
    have hbig : 2 * Fintype.card ι < 3 * (P.scopeFinset P.root).card := by
      by_contra hle
      exact hown (.inl (isBalanced_iff.mpr ⟨by omega, by omega⟩))
    have hne : P.gate P.root ≠ .leaf := fun h => hown (.inr ⟨h, hbig⟩)
    rcases P.exists_balancedStep P.root ⟨hx, .refl⟩ hbig hne with
      ⟨_, l, r, _, hxc, hstop⟩ | ⟨_, _, c, _, _, _, hxc, hstop⟩ |
      ⟨w, cs, c, hg, hc, hw, hxw, hxc, hlow⟩
    · exact ⟨P.heavyChild l r, hmem_own hstop hxc⟩
    · exact ⟨c, hmem_own hstop hxc⟩
    · refine ⟨w, ?_⟩
      have hnotstop : ¬P.IsOwnStop w := by
        rintro (hb | ⟨hl, -⟩)
        · have := isBalanced_iff.mp hb
          omega
        · exact nomatch hg.symm.trans hl
      have hex : ∃ cs' c', P.gate w = .union cs' ∧ c' ∈ cs' ∧
          2 * Fintype.card ι < 3 * (P.scopeFinset w).card ∧
          3 * (P.scopeFinset c').card < Fintype.card ι := ⟨cs, c, hg, hc, hw, hlow⟩
      have hcs' : hex.choose = cs := Gate.union.inj (hex.choose_spec.choose_spec.1.symm.trans hg)
      have hc' : hex.choose_spec.choose = c :=
        P.eq_of_small_union_children hbin hg hw (hcs' ▸ hex.choose_spec.choose_spec.2.1) hc
          hex.choose_spec.choose_spec.2.2.2 hlow
      rw [nodeRect, ite_eq_right hroot, ite_eq_right hnotstop, dite_eq_left hex]
      exact ⟨hxw, hc' ▸ hxc⟩

/-- **BCMS multi-partition cover by node count** for decomposable DAGs with binary unions whose
scope is the union of their children's scopes (such as `Cslib.Circuits.NNF`): over `n ≥ 2`
coordinates and an arbitrary alphabet `U`, `P.accepted` is covered by `Fintype.card N` balanced
rectangles [BovaCapelliMengelSlivovsky2016]. -/
theorem exists_isCover_card [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι)
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u) :
    ∃ R : Fin (Fintype.card N) → Set (ι → U), IsCover P.accepted R :=
  ⟨_, P.isCover_nodeRect hn hbin⟩

/-- Disjoint multi-partition cover by node count for deterministic decomposable DAGs with binary
unions whose scope is the union of their children's scopes (such as `d-DNNF`s): over `n ≥ 2`
coordinates and an arbitrary alphabet `U`, `P.accepted` is partitioned into `Fintype.card N`
pairwise-disjoint balanced rectangles (following [BovaCapelliMengelSlivovsky2016]). -/
theorem exists_disjoint_isCover_card [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hdet : P.IsDeterministic) (hn : 2 ≤ Fintype.card ι)
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u) :
    ∃ R : Fin (Fintype.card N) → Set (ι → U),
      IsCover P.accepted R ∧ Pairwise (Disjoint on R) := by
  refine ⟨_, P.isCover_nodeRect hn hbin, fun i j hij => ?_⟩
  have hterm : ∀ {v x}, x ∈ P.nodeRect v → P.HeavyOccurs x v ∧ ∀ w, ¬ P.HeavyStep x v w := by
    intro v x hx
    unfold nodeRect at hx
    split_ifs at hx with hroot hv h1 h2
    · subst hv
      exact ⟨⟨hx, .refl⟩, fun _ hs => by cases hs <;> omega⟩
    · exact hx.elim
    · refine ⟨hx, fun _ hs => ?_⟩
      rcases h1 with hb | ⟨hl, -⟩
      · have := isBalanced_iff.mp hb
        cases hs <;> omega
      · cases hs with
        | product _ hg | union _ hg => exact nomatch hl.symm.trans hg
    · obtain ⟨hg, hc, -, hlow⟩ := h2.choose_spec.choose_spec
      refine ⟨hx.1, fun _ hs => ?_⟩
      cases hs with
      | product _ hg' => exact nomatch hg.symm.trans hg'
      | union _ hg' hw hxw hge =>
        cases hg.symm.trans hg'
        have heq := hdet.eq_of_mem_accepts hg hc hw hx.2 hxw
        subst heq
        omega
    · exact hx.elim
  refine Set.disjoint_left.mpr fun x hxi hxj => hij ((Fintype.equivFin N).symm.injective ?_)
  obtain ⟨ho₁, ht₁⟩ := hterm hxi
  obtain ⟨ho₂, ht₂⟩ := hterm hxj
  exact ho₁.eq_of_not_step hdet ho₂ ht₁ ht₂

/-- **BCMS cover-number bound by node count** for binary-union decomposable DAGs over `n ≥ 2`
coordinates and an arbitrary alphabet `U` [BovaCapelliMengelSlivovsky2016]. -/
theorem coverNumber_accepted_le_card [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι)
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u) :
    coverNumber P.accepted ≤ Fintype.card N :=
  (P.exists_isCover_card hn hbin).elim fun _ hR => hR.coverNumber_le

end MultiPartitionCover

end DecomposableDAG

end Cslib.Circuits
