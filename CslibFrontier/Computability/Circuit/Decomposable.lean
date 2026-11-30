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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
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
(`DecomposableDAG.exists_isCover_card`, `DecomposableDAG.coverNumber_accepted_le_card`)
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
* `Cslib.Circuits.DecomposableDAG.accepts`, `Cslib.Circuits.DecomposableDAG.accepted`: the
  inputs accepted by a node and the set represented by the DAG.
* `Cslib.Circuits.DecomposableDAG.IsSmooth`, `Cslib.Circuits.DecomposableDAG.IsDeterministic`:
  smoothness and determinism.
* `Cslib.Circuits.DecomposableDAG.Occurs`, `Cslib.Circuits.DecomposableDAG.contexts`,
  `Cslib.Circuits.DecomposableDAG.SmallSides`, `Cslib.Circuits.DecomposableDAG.stops`: nodes on
  accepting certificates, node contexts, small-side bounds, and threshold stopping nodes.
* `Cslib.Circuits.DecomposableDAG.unionEdges`, `DecomposableDAG.products`,
  `DecomposableDAG.size`: the size of a DAG.

## Main results

* `Cslib.Circuits.DecomposableDAG.occurs_eq_rectangle`,
  `Cslib.Circuits.DecomposableDAG.rectangle_subset`: the inputs for which a node occurs are the
  rectangle of its accepted assignments and its contexts, which lies inside the accepted set.
* `Cslib.Circuits.DecomposableDAG.exists_isCover_size`,
  `Cslib.Circuits.DecomposableDAG.coverNumber_accepted_le_size`,
  `Cslib.Circuits.DecomposableDAG.exists_isCover_card`,
  `Cslib.Circuits.DecomposableDAG.coverNumber_accepted_le_card`: multi-partition balanced
  rectangle covers for unsmoothed decomposable DAGs over arbitrary alphabets.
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
    (hv : K ≤ (P.values v).ncard) : (P.contexts v).ncard ≤ K - 1 :=
  (hS v).elim (fun h => absurd (encard_lt_coe_iff_finite_ncard_lt.mp h).2 (not_lt.mpr hv))
    fun h => Nat.le_sub_one_of_lt (encard_lt_coe_iff_finite_ncard_lt.mp h).2

/-! ### Threshold counting -/

/-- The inputs for which the descent to the threshold `K` stops at the node `v`: the node occurs
for the input and accepts at least `K` assignments, while the children of `v` through which the
input is accepted accept fewer. -/
def stops (K : ℕ) (v : N) : Set (ι → U) :=
  {x | P.Occurs x v ∧ K ≤ (P.values v).ncard ∧
    match P.gate v with
    | .leaf => False
    | .union c => ∃ u ∈ c, x ∈ P.accepts u ∧ (P.values u).ncard < K
    | .product l r => (P.values l).ncard < K ∧ (P.values r).ncard < K}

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

private theorem finite_values_of_disjoint_occurs (hfin : P.accepted.Finite) {v c w : N}
    {x₀ : ι → U} (hx₀ : P.Occurs x₀ v) (hx₀_w : (P.scope w).domRestrict x₀ ∈ P.values w)
    (hsub : P.scope c ⊆ P.scope v) (hdisj : Disjoint (P.scope c) (P.scope w))
    (hacc : ∀ y : ι → U, (P.scope c).domRestrict y ∈ P.values c →
      (P.scope w).domRestrict y ∈ P.values w → y ∈ P.accepts v) : (P.values c).Finite := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ P.scope c) fun _ => U
  let c₀ := (P.scope c)ᶜ.domRestrict x₀
  have hinj : Function.Injective fun a => e.symm (a, c₀) :=
    e.symm.injective.comp (Prod.mk_left_injective c₀)
  refine (hfin.subset ?_).of_finite_image hinj.injOn
  rintro _ ⟨a, ha, rfl⟩
  have h1 : (P.scope c).domRestrict (e.symm (a, c₀)) = a :=
    congrArg Prod.fst (e.apply_symm_apply (a, c₀))
  have hcompl : EqOn (e.symm (a, c₀)) x₀ (P.scope c)ᶜ := fun i hi =>
    congrFun (congrArg Prod.snd (e.apply_symm_apply (a, c₀))) ⟨i, hi⟩
  have hw : (P.scope w).domRestrict (e.symm (a, c₀)) ∈ P.values w := by
    rwa [domRestrict_eq_domRestrict_iff.mpr fun i hi => hcompl (hdisj.notMem_of_mem_right hi)]
  exact hx₀.mem_accepted (hacc _ (by rwa [h1]) hw) fun i hi => hcompl fun hic => hi (hsub hic)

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
      (P.values u).ncard < K :=
    not_le.mp fun h => Nat.find_min hex (hv ▸ hu) ⟨u, rfl, hxu, h⟩
  refine ⟨v, hxv, hlarge, ?_⟩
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
  by_cases hsmall : (P.values l).ncard < K ∧ (P.values r).ncard < K
  swap
  · simp [stops, hg, hsmall]
  rcases (P.stops K v).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  have hprod₀ := (P.values_product v l r hg x₀).mp hx₀.1.accepts
  have hvl : (P.values l).Finite := P.finite_values_of_disjoint_occurs hfin hx₀.1 hprod₀.2
    (P.scope_product v l r hg ▸ subset_union_left) (P.disjoint_product v l r hg)
    fun y hl hr => (P.values_product v l r hg y).mpr ⟨hl, hr⟩
  have hvr : (P.values r).Finite := P.finite_values_of_disjoint_occurs hfin hx₀.1 hprod₀.1
    (P.scope_product v l r hg ▸ subset_union_right) (P.disjoint_product v l r hg).symm
    fun y hr hl => (P.values_product v l r hg y).mpr ⟨hl, hr⟩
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
  by_cases hlarge : K ≤ (P.values v).ncard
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
      exact mem_iUnion₂.mpr ⟨u, hu, hx, hxu, hsmall⟩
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

open Cslib.Communication.MultiPartition

variable {P}

/-- The inputs accepted by `c` whose part outside `X` comes from an input for which `v` occurs. -/
private def certRect (P : DecomposableDAG ι U N) (v c : N) (X : Finset ι) : Set (ι → U) :=
  {z | z ∈ P.accepts c ∧ ∃ y, P.Occurs y v ∧ ∀ i ∉ X, z i = y i}

private theorem piecewise_mem_certRect [DecidableEq ι] {v c : N} {X : Finset ι}
    (hcX : P.scope c ⊆ ↑X) {x z : ι → U} (hx : x ∈ certRect P v c X)
    (hz : z ∈ certRect P v c X) : X.piecewise x z ∈ certRect P v c X := by
  obtain ⟨-, y, hy, hzy⟩ := hz
  exact ⟨(P.accepts_congr fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hcX hi)).mpr hx.1,
    y, hy, fun i hi => (Finset.piecewise_eq_of_notMem _ _ _ hi).trans (hzy i hi)⟩

private theorem certRect_subset {v c : N} {X : Finset ι} (hXv : (X : Set ι) ⊆ P.scope v)
    (hcv : P.accepts c ⊆ P.accepts v) : certRect P v c X ⊆ P.accepted := by
  rintro z ⟨hzc, y, hy, hzy⟩
  exact hy.mem_accepted (hcv hzc) fun i hi => hzy i fun hiX => hi (hXv hiX)

variable [Fintype ι]

/-- The scope of a node as a `Finset`, using a single fixed classical instance so all lemmas share
one `Fintype` instance. -/
private noncomputable def scopeFinset (P : DecomposableDAG ι U N) (v : N) : Finset ι :=
  open Classical in (P.scope v).toFinset

private theorem mem_scopeFinset {v : N} {i : ι} : i ∈ P.scopeFinset v ↔ i ∈ P.scope v := by
  classical simp [scopeFinset]

private theorem coe_scopeFinset (v : N) : (P.scopeFinset v : Set ι) = P.scope v := by
  ext i; exact P.mem_scopeFinset

private theorem scopeFinset_subset_of_union {v : N} {c : Finset N} (hg : P.gate v = .union c)
    {u : N} (hu : u ∈ c) : P.scopeFinset u ⊆ P.scopeFinset v := fun _ hi =>
  P.mem_scopeFinset.mpr (P.scope_union v c hg u hu (P.mem_scopeFinset.mp hi))

private theorem scopeFinset_product {v l r : N} (hg : P.gate v = .product l r) [DecidableEq ι] :
    P.scopeFinset v = P.scopeFinset l ∪ P.scopeFinset r := by
  ext i
  simp only [Finset.mem_union, P.mem_scopeFinset, P.scope_product v l r hg, mem_union]

private theorem isBalanced_iff [DecidableEq ι] {X : Finset ι} :
    IsBalanced X ↔ Fintype.card ι ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card ι := by
  have := X.card_le_univ
  simp only [IsBalanced, Finset.card_compl]
  omega

private theorem isBalancedRectangle_occurs_of_isBalanced [DecidableEq ι] {v : N}
    (hbal : IsBalanced (P.scopeFinset v)) : IsBalancedRectangle {z | P.Occurs z v} := by
  refine isBalancedRectangle_of_piecewise_mem hbal fun z₁ hz₁ z₂ hz₂ => ?_
  have hacc : (P.scopeFinset v).piecewise z₁ z₂ ∈ P.accepts v :=
    (P.accepts_congr fun i hi =>
      Finset.piecewise_eq_of_mem _ _ _ (P.mem_scopeFinset.mpr hi)).mpr hz₁.accepts
  exact hz₂.subst hacc fun i hi =>
    Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (P.mem_scopeFinset.mp h)

private theorem isBalancedRectangle_occurs_of_leaf [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {v : N} (hg : P.gate v = .leaf) (hbig : Fintype.card ι ≤ 3 * (P.scopeFinset v).card) :
    IsBalancedRectangle {z | P.Occurs z v} := by
  obtain ⟨X, -, hXv, hXb⟩ := exists_isBalanced hn (Finset.empty_subset (P.scopeFinset v))
    (by simp) hbig
  refine isBalancedRectangle_of_piecewise_mem hXb fun z₁ hz₁ z₂ hz₂ => ?_
  have heq : X.piecewise z₁ z₂ = z₂ := funext fun i => by
    by_cases hi : i ∈ X
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
      exact congrFun (P.values_subsingleton v hg hz₁.accepts hz₂.accepts)
        ⟨i, P.mem_scopeFinset.mp (hXv hi)⟩
    · exact Finset.piecewise_eq_of_notMem _ _ _ hi
  rwa [heq]

/-- Whether a node's own occurring set `{z | P.Occurs z v}` is a balanced rectangle: either its
scope is balanced, or it is a leaf whose scope has more than `2n / 3` coordinates. -/
private def IsOwnStop [DecidableEq ι] (P : DecomposableDAG ι U N) (v : N) : Prop :=
  IsBalanced (P.scopeFinset v) ∨
    (P.gate v = .leaf ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset v).card)

private theorem isBalancedRectangle_occurs_of_isOwnStop [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {v : N} (hv : P.IsOwnStop v) :
    IsBalancedRectangle {z | P.Occurs z v} :=
  hv.elim P.isBalancedRectangle_occurs_of_isBalanced fun ⟨hg, hbig⟩ =>
    P.isBalancedRectangle_occurs_of_leaf hn hg (by omega)

/-- The heavier child of a product gate, chosen deterministically by scope cardinality. -/
private noncomputable def heavyChild (P : DecomposableDAG ι U N) (l r : N) : N :=
  if (P.scopeFinset r).card ≤ (P.scopeFinset l).card then l else r

/-- **Balanced descent step.** Walking down an accepting certificate for `x` from a non-leaf node
`u` with more than `2n / 3` coordinates in its scope—always to the heavier child at a product and
to an accepting child at a union—must encounter either:
1. a product node whose heavier child is an `IsOwnStop` occurring for `x`;
2. a union node with `> 2n / 3` coordinates and a child that is an `IsOwnStop` occurring for `x`;
3. a union node with `> 2n / 3` coordinates occurring for `x` and an accepting child with `< n / 3`
   coordinates. -/
private theorem exists_balancedStep [DecidableEq ι] {x : ι → U} :
    ∀ u : N, P.Occurs x u → 2 * Fintype.card ι < 3 * (P.scopeFinset u).card →
      P.gate u ≠ .leaf →
      (∃ w l r, P.gate w = .product l r ∧ P.Occurs x (P.heavyChild l r) ∧
          P.IsOwnStop (P.heavyChild l r)) ∨
      (∃ w cs c, P.gate w = .union cs ∧ c ∈ cs ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset w).card ∧
          P.Occurs x c ∧ P.IsOwnStop c) ∨
      (∃ w cs c, P.gate w = .union cs ∧ c ∈ cs ∧ 2 * Fintype.card ι < 3 * (P.scopeFinset w).card ∧
          P.Occurs x w ∧ x ∈ P.accepts c ∧ 3 * (P.scopeFinset c).card < Fintype.card ι) := by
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
      have hsub : P.rank c < P.rank u ∧ P.Occurs x c ∧
          (P.scopeFinset u).card ≤ 2 * (P.scopeFinset c).card := by
        dsimp only [c, heavyChild]
        split_ifs with hlr
        · exact ⟨(P.rank_product u l r hg).1, .left hu hg, by omega⟩
        · exact ⟨(P.rank_product u l r hg).2, .right hu hg, by omega⟩
      by_cases hbig : 2 * n < 3 * (P.scopeFinset c).card
      · by_cases hleaf : P.gate c = .leaf
        · exact .inl ⟨u, l, r, hg, hsub.2.1, .inr ⟨hleaf, hbig⟩⟩
        · exact ih c hsub.1 hsub.2.1 hbig hleaf
      · exact .inl ⟨u, l, r, hg, hsub.2.1,
          .inl (isBalanced_iff.mpr ⟨by rw [← hc_def]; omega, by rw [← hc_def]; omega⟩)⟩
    | union cs =>
      obtain ⟨c, hc, hxc⟩ := (P.values_union u cs hg x).mp hu.accepts
      have hxo : P.Occurs x c := .union hu hg hc hxc
      by_cases hlow : 3 * (P.scopeFinset c).card < n
      · exact .inr (.inr ⟨u, cs, c, hg, hc, hlarge, hu, hxc, hlow⟩)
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

private theorem exists_isBalanced_of_small_child [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {w c : N} {cs : Finset N} (hg : P.gate w = .union cs) (hc : c ∈ cs)
    (hw : 2 * Fintype.card ι < 3 * (P.scopeFinset w).card)
    (hsmall : 3 * (P.scopeFinset c).card < Fintype.card ι) :
    ∃ X, P.scopeFinset c ⊆ X ∧ X ⊆ P.scopeFinset w ∧ IsBalanced X :=
  exists_isBalanced hn (P.scopeFinset_subset_of_union hg hc) (by omega) (by omega)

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
  have hroot_eq : {z | P.Occurs z P.root} = P.accepted :=
    subset_antisymm (fun _ hz => hz.mem_accepted_self) fun _ hz => .root hz
  by_cases hown : P.IsOwnStop P.root
  · exact single (hroot_eq ▸ P.isBalancedRectangle_occurs_of_isOwnStop hn hown)
  -- Otherwise `P.root` is a union or product with `> 2n / 3` coordinates, so `1 ≤ P.size`.
  have hbig_root : 2 * n < 3 * (P.scopeFinset P.root).card := by
    by_contra hle
    exact hown (.inl (isBalanced_iff.mpr ⟨by omega, by omega⟩))
  have hne_root : P.gate P.root ≠ .leaf := fun h => hown (.inr ⟨h, hbig_root⟩)
  have hsize_pos : 1 ≤ P.size := by
    cases hg : P.gate P.root with
    | leaf => exact absurd hg hne_root
    | union cs =>
      obtain ⟨u, hu, -⟩ := (P.values_union P.root cs hg x₀).mp hx₀
      have hcard : 1 ≤ cs.card := Finset.card_pos.mpr ⟨u, hu⟩
      have hle : cs.card ≤ P.unionEdges := by
        rw [unionEdges]
        exact le_trans (by simp [hg]) (Finset.single_le_sum (f := fun v => match P.gate v with
          | .union c => c.card | _ => 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ P.root))
      exact (hcard.trans hle).trans (Nat.le_add_right _ _)
    | product l r =>
      have hle : 1 ≤ P.products := by
        rw [products]
        exact le_trans (by simp [hg]) (Finset.single_le_sum (f := fun v => match P.gate v with
          | .product _ _ => 1 | _ => 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ P.root))
      exact hle.trans (Nat.le_add_left _ _)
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
    | .inl ⟨w, ⟨c, hc⟩⟩ =>
      if hw : 2 * n < 3 * (P.scopeFinset w).card then
        if hs : 3 * (P.scopeFinset c).card < n then
          let hX := P.exists_isBalanced_of_small_child hn hc.choose_spec.1 hc.choose_spec.2 hw hs
          certRect P w c hX.choose
        else if P.IsOwnStop c then {z | P.Occurs z c}
        else ∅
      else ∅
    | .inr ⟨w, hw⟩ =>
      let c := P.heavyChild hw.choose hw.choose_spec.choose
      if P.IsOwnStop c then {z | P.Occurs z c} else ∅
  have hbal : ∀ s, IsBalancedRectangle (slotRect s) := by
    rintro (⟨w, ⟨c, hc⟩⟩ | ⟨w, hw⟩)
    · dsimp only [slotRect]
      split_ifs with h1 h2 h3
      · let hX := P.exists_isBalanced_of_small_child hn hc.choose_spec.1 hc.choose_spec.2 h1 h2
        exact isBalancedRectangle_of_piecewise_mem hX.choose_spec.2.2 fun _ hx _ hz =>
          P.piecewise_mem_certRect (P.coe_scopeFinset c ▸ Finset.coe_subset.mpr hX.choose_spec.1)
            hx hz
      · exact P.isBalancedRectangle_occurs_of_isOwnStop hn h3
      · exact isBalancedRectangle_empty hX₀
      · exact isBalancedRectangle_empty hX₀
    · dsimp only [slotRect]
      split_ifs with h1
      · exact P.isBalancedRectangle_occurs_of_isOwnStop hn h1
      · exact isBalancedRectangle_empty hX₀
  have hsub : ∀ s, slotRect s ⊆ P.accepted := by
    rintro (⟨w, ⟨c, hc⟩⟩ | ⟨w, hw⟩)
    · dsimp only [slotRect]
      split_ifs with h1 h2 h3
      · let hX := P.exists_isBalanced_of_small_child hn hc.choose_spec.1 hc.choose_spec.2 h1 h2
        exact P.certRect_subset (P.coe_scopeFinset w ▸ Finset.coe_subset.mpr hX.choose_spec.2.1)
          fun z hz => (P.values_union w hc.choose hc.choose_spec.1 z).mpr
            ⟨c, hc.choose_spec.2, hz⟩
      · exact fun _ hz => hz.mem_accepted_self
      · exact empty_subset _
      · exact empty_subset _
    · dsimp only [slotRect]
      split_ifs
      · exact fun _ hz => hz.mem_accepted_self
      · exact empty_subset _
  have hcov : ⋃ s, slotRect s = P.accepted := by
    refine subset_antisymm (iUnion_subset hsub) fun x hx => mem_iUnion.mpr ?_
    rcases P.exists_balancedStep P.root (.root hx) hbig_root hne_root with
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
      rw [dite_eq_left hbig, dite_eq_right hnotlow, ite_eq_left hstop]
      exact hxc
    · refine ⟨.inl ⟨w, c, cs, hg, hc⟩, ?_⟩
      dsimp only [slotRect]
      rw [dite_eq_left hbig, dite_eq_left hlow]
      exact ⟨hxc, x, hxw, fun _ _ => rfl⟩
  let e : Fin (max 1 P.size) ≃ UnionEdge ⊕ ProdNode :=
    (Equiv.cast (congrArg Fin hcard_sum.symm)).trans (Fintype.equivFin _).symm
  exact ⟨fun i => slotRect (e i), fun i => hbal (e i), (e.iSup_comp (g := slotRect)).trans hcov⟩

/-- **BCMS cover-number bound by size.** Over `n ≥ 2` coordinates and an arbitrary alphabet `U`,
the multi-partition rectangle cover number of a decomposable DAG is at most `max 1 P.size`
[BovaCapelliMengelSlivovsky2016]. -/
theorem coverNumber_accepted_le_size [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι) : coverNumber P.accepted ≤ max 1 P.size :=
  (P.exists_isCover_size hn).elim fun _ hR => hR.coverNumber_le

/-- **BCMS multi-partition cover by node count** for decomposable DAGs with binary unions whose
scope is the union of their children's scopes (such as `Cslib.Circuits.NNF`): over `n ≥ 2`
coordinates and an arbitrary alphabet `U`, `P.accepted` is covered by `Fintype.card N` balanced
rectangles [BovaCapelliMengelSlivovsky2016]. -/
theorem exists_isCover_card [DecidableEq ι] [Fintype N] (P : DecomposableDAG ι U N)
    (hn : 2 ≤ Fintype.card ι)
    (hbin : ∀ v c, P.gate v = .union c → c.card ≤ 2 ∧ P.scope v = ⋃ u ∈ c, P.scope u) :
    ∃ R : Fin (Fintype.card N) → Set (ι → U), IsCover P.accepted R := by
  classical
  set n := Fintype.card ι
  obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
    (by simp) (by simp; omega)
  -- At most one child of a large binary union has fewer than `n / 3` coordinates.
  have huniq : ∀ w cs, P.gate w = .union cs → 2 * n < 3 * (P.scopeFinset w).card →
      ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, 3 * (P.scopeFinset c₁).card < n → 3 * (P.scopeFinset c₂).card < n →
      c₁ = c₂ := by
    intro w cs hg hw c₁ hc₁ c₂ hc₂ h₁ h₂
    by_contra hne
    have hpair : ({c₁, c₂} : Finset N) ⊆ cs :=
      Finset.insert_subset_iff.mpr ⟨hc₁, Finset.singleton_subset_iff.mpr hc₂⟩
    have hcs_eq : ({c₁, c₂} : Finset N) = cs :=
      Finset.eq_of_subset_of_card_le hpair (by
        rw [Finset.card_pair hne]; exact (hbin w cs hg).1)
    have hscope : P.scopeFinset w ⊆ P.scopeFinset c₁ ∪ P.scopeFinset c₂ := fun i hi => by
      have hiw := P.mem_scopeFinset.mp hi
      rw [(hbin w cs hg).2, ← hcs_eq] at hiw
      obtain ⟨u, hu, hiu⟩ := mem_iUnion₂.mp hiw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_union_left _ (P.mem_scopeFinset.mpr hiu)
      · exact Finset.mem_union_right _ (P.mem_scopeFinset.mpr hiu)
    have hcard := (Finset.card_le_card hscope).trans (Finset.card_union_le _ _)
    omega
  -- Construct one balanced rectangle per node.
  have hnode : ∃ R : N → Set (ι → U), (∀ v, IsBalancedRectangle (R v)) ∧ ⋃ v, R v = P.accepted := by
    by_cases hroot : 3 * (P.scopeFinset P.root).card < n
    · refine ⟨fun v => if v = P.root then P.accepted else ∅, fun v => ?_,
        subset_antisymm (iUnion_subset fun v => by split_ifs <;> simp) fun x hx =>
          mem_iUnion.mpr ⟨P.root, by simpa using hx⟩⟩
      dsimp only
      split_ifs
      · exact P.isBalancedRectangle_accepted_of_root_small hn hroot
      · exact isBalancedRectangle_empty hX₀
    let nodeRect (v : N) : Set (ι → U) :=
      if P.IsOwnStop v then {z | P.Occurs z v}
      else if h : ∃ cs c, P.gate v = .union cs ∧ c ∈ cs ∧
          2 * n < 3 * (P.scopeFinset v).card ∧ 3 * (P.scopeFinset c).card < n then
        let hX := P.exists_isBalanced_of_small_child hn h.choose_spec.choose_spec.1
          h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.1
          h.choose_spec.choose_spec.2.2.2
        certRect P v h.choose_spec.choose hX.choose
      else ∅
    refine ⟨nodeRect, fun v => ?_, subset_antisymm (iUnion_subset fun v => ?_) fun x hx => ?_⟩
    · dsimp only [nodeRect]
      split_ifs with h1 h2
      · exact P.isBalancedRectangle_occurs_of_isOwnStop hn h1
      · let hX := P.exists_isBalanced_of_small_child hn h2.choose_spec.choose_spec.1
          h2.choose_spec.choose_spec.2.1 h2.choose_spec.choose_spec.2.2.1
          h2.choose_spec.choose_spec.2.2.2
        exact isBalancedRectangle_of_piecewise_mem hX.choose_spec.2.2 fun _ hx _ hz =>
          P.piecewise_mem_certRect (P.coe_scopeFinset _ ▸ Finset.coe_subset.mpr hX.choose_spec.1)
            hx hz
      · exact isBalancedRectangle_empty hX₀
    · dsimp only [nodeRect]
      split_ifs with h1 h2
      · exact fun _ hz => hz.mem_accepted_self
      · let hX := P.exists_isBalanced_of_small_child hn h2.choose_spec.choose_spec.1
          h2.choose_spec.choose_spec.2.1 h2.choose_spec.choose_spec.2.2.1
          h2.choose_spec.choose_spec.2.2.2
        exact P.certRect_subset (P.coe_scopeFinset v ▸ Finset.coe_subset.mpr hX.choose_spec.2.1)
          fun z hz => (P.values_union v h2.choose h2.choose_spec.choose_spec.1 z).mpr
            ⟨h2.choose_spec.choose, h2.choose_spec.choose_spec.2.1, hz⟩
      · exact empty_subset _
    · refine mem_iUnion.mpr ?_
      by_cases hown : P.IsOwnStop P.root
      · exact ⟨P.root, by simp only [nodeRect, ite_eq_left hown]; exact .root hx⟩
      have hbig : 2 * n < 3 * (P.scopeFinset P.root).card := by
        by_contra hle; exact hown (.inl (isBalanced_iff.mpr ⟨by omega, by omega⟩))
      have hne : P.gate P.root ≠ .leaf := fun h => hown (.inr ⟨h, hbig⟩)
      rcases P.exists_balancedStep P.root (.root hx) hbig hne with
        ⟨_, l, r, _, hxc, hstop⟩ | ⟨_, _, c, _, _, _, hxc, hstop⟩ |
        ⟨w, cs, c, hg, hc, hw, hxw, hxc, hlow⟩
      · exact ⟨P.heavyChild l r, by simp only [nodeRect, ite_eq_left hstop]; exact hxc⟩
      · exact ⟨c, by simp only [nodeRect, ite_eq_left hstop]; exact hxc⟩
      · refine ⟨w, ?_⟩
        have hnotstop : ¬P.IsOwnStop w := by
          rintro (hb | ⟨hl, -⟩)
          · have := isBalanced_iff.mp hb; omega
          · rw [hg] at hl; cases hl
        have hex : ∃ cs' c', P.gate w = .union cs' ∧ c' ∈ cs' ∧
            2 * n < 3 * (P.scopeFinset w).card ∧ 3 * (P.scopeFinset c').card < n :=
          ⟨cs, c, hg, hc, hw, hlow⟩
        have hcs' : hex.choose = cs := Gate.union.inj (hex.choose_spec.choose_spec.1.symm.trans hg)
        have hc' : hex.choose_spec.choose = c :=
          huniq w cs hg hw hex.choose_spec.choose (hcs' ▸ hex.choose_spec.choose_spec.2.1) c hc
            hex.choose_spec.choose_spec.2.2.2 hlow
        simp only [nodeRect, ite_eq_right hnotstop, dite_eq_left hex]
        exact ⟨hc' ▸ hxc, x, hxw, fun _ _ => rfl⟩
  obtain ⟨R, hR, hU⟩ := hnode
  exact ⟨fun i => R ((Fintype.equivFin N).symm i), fun i => hR _,
    ((Fintype.equivFin N).symm.iSup_comp (g := R)).trans hU⟩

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
