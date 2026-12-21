/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Path
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice

import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sort

/-!
# Bounded-Depth Treewidth and Bounded-Length Pathwidth

This module formalizes bounded-depth treewidth `tw_Δ(G)` and bounded-length pathwidth `pw_Δ(G)` on
top of `SimpleGraph.RootedTreeDecomposition` and the shared `Cslib.SimpleGraph.PathDecomposition`
interface, following Section 3 of [BhargavChenCurticapeanDwivedi2025].

## Conventions and Source Mapping

Following [BhargavChenCurticapeanDwivedi2025, Section 3.1], a rooted tree with a single node has
**height `1`** (`nodeDepth R 0 = 1`), and more generally `nodeDepth R i` counts the number of nodes
on the path from `i` to the root `0`, so `treeHeight R = sup_i (nodeDepth R i) ≥ 1`. Likewise, a
`PathDecomposition G m` has `m + 1` bags, so its underlying path has **length `m + 1 ≥ 1`** (a
single-bag path has length `1`, matching `treeHeight P.toRootedTreeDecomposition = m + 1`).

* **Definition 13** ([BhargavChenCurticapeanDwivedi2025, Section 3.1], `Δ`-treewidth `tw_Δ(G)`):
  formalized in `ℕ∞` by `boundedTreewidth G Δ` (defined as `boundedBagWidth G Δ - 1`, where
  `boundedBagWidth G Δ` takes the infimum in `ℕ∞` over maximum bag sizes of height-`≤ Δ` rooted
  tree decompositions). For finite `V` and `1 ≤ Δ`, the infimum is finite and attained, agreeing
  with the standard width `max_t |X_t| - 1`. At `Δ = 0` (since every rooted tree has height at
  least `1`) or for infinite `V` (since finitely many finite bags cover only finitely many
  vertices), no decomposition exists and both `boundedBagWidth G Δ` and `boundedTreewidth G Δ`
  equal `⊤` (`boundedBagWidth_eq_top_iff`, `boundedTreewidth_eq_top_iff`).
* **Section 3.1 graph-parameter bounds** ([BhargavChenCurticapeanDwivedi2025, Section 3.1]):
  `boundedTreewidth_one` gives `tw_1(G) = |V(G)| - 1` (and `boundedBagWidth_one` gives
  `boundedBagWidth G 1 = |V(G)|`; note the prose of Section 3.1 writes `|V(H)|` for `1`-treewidth
  whereas Section 3.2 uses the standard `max_t |X_t| - 1` width convention, which this module
  follows uniformly); `boundedTreewidth_two_le_of_vertexCover` gives `tw_2(G) ≤ |C|` for any vertex
  cover `C`.
* **Definition 15** ([BhargavChenCurticapeanDwivedi2025, Section 3.1], `Δ`-pathwidth `pw_Δ(G)`):
  formalized in `ℕ∞` by `boundedPathwidth G Δ` (via `boundedPathBagWidth G Δ`) over
  `PathDecomposition G m` with `m + 1 ≤ Δ`, proved equivalent via
  `hasBoundedPathBagWidth_iff_exists_isPathRooted` to path-shaped rooted tree decompositions
  (`IsPathRooted`) of height at most `Δ`, and equal to `⊤` exactly when `Δ = 0` or `V` is infinite.
* **Lemma 18** ([BhargavChenCurticapeanDwivedi2025, Section 3.2]): formalized by
  `subgraph_treewidth_lemma`: for any `Δ : ℕ` (including `Δ = 0` and `Δ = 1`, where `tw_0 = ⊤`), if
  `G` contains `d` pairwise vertex-disjoint connected subgraphs `H_i` with
  `tw_{Δ - 1}(H_i) ≥ d - 1`, then `tw_Δ(G) ≥ d - 1`.
* **Theorem 17** ([BhargavChenCurticapeanDwivedi2025, Section 3.2]): formalized by
  `boundedTreewidth_fullDaryTree` for `1 ≤ d` and `2 ≤ Δ`. Although the paper's theorem statement
  writes "positive integers `Δ, d`", its proof starts its induction at the base case `Δ = 2`: at
  `Δ = 1`, the height-`1` full `d`-ary tree `T_1` is a single isolated vertex (edgeless), so
  `tw_1(T_1) = 0 ≠ 1` (while `tw_0(T_1) = ⊤ ≥ d - 1`).

## Main definitions

* `nodeDepth`, `treeHeight`, `maxBagSize`: root-to-node depth (root at depth `1`), tree height, and
  maximum bag size of a `SimpleGraph.RootedTreeDecomposition`.
* `IsPathRooted`: predicate for path-shaped rooted tree decompositions (each node has at most one
  child).
* `HasBoundedBagWidth`, `HasBoundedPathBagWidth`, `boundedBagWidth`, `boundedTreewidth`,
  `boundedPathBagWidth`, `boundedPathwidth`: bounded-depth treewidth and bounded-length pathwidth.
* `DaryVert`, `daryParent`, `fullDaryTree`: full `d`-ary trees of fixed height `h`.

## Main results

* `IsPathRooted.exists_pathDecomposition` and `hasBoundedPathBagWidth_iff_exists_isPathRooted`:
  equivalence between path-shaped rooted tree decompositions and
  `Cslib.SimpleGraph.PathDecomposition`.
* `boundedBagWidth_le_of_hom`, `boundedTreewidth_eq_of_iso`, `boundedTreewidth_le_boundedPathwidth`:
  monotonicity under injective graph homomorphisms, isomorphism invariance, and comparison with
  bounded-length pathwidth.
* `boundedTreewidth_one`, `boundedTreewidth_two_le_of_vertexCover`: exact height-`1` width and
  vertex-cover height-`2` upper bound.
* `subgraph_treewidth_lemma`: [BhargavChenCurticapeanDwivedi2025, Section 3.2, Lemma 18].
* `boundedTreewidth_fullDaryTree`: [BhargavChenCurticapeanDwivedi2025, Section 3.2, Theorem 17]
  for `1 ≤ d` and `2 ≤ Δ`.

## References

* [C. S. Bhargav, S. Chen, R. Curticapean, and P. Dwivedi, *Monotone Bounded-Depth Complexity of
  Homomorphism Polynomials*, MFCS 2025, Section 3][BhargavChenCurticapeanDwivedi2025]
-/

public section

namespace Cslib.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph _root_.SimpleGraph.RootedTreeDecomposition

section HeightAndWidth

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The depth of node `i` in a rooted tree decomposition `R`, counting the number of vertices on
the path from `i` to the root `0` (so the root has depth `1`). -/
def nodeDepth {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) : ℕ :=
  if hi : i = 0 then 1 else nodeDepth R (R.parent i) + 1
termination_by i.val
decreasing_by exact R.parent_lt i hi

@[simp]
theorem nodeDepth_zero {n : ℕ} (R : G.RootedTreeDecomposition n) : nodeDepth R 0 = 1 := by
  rw [nodeDepth]
  simp

theorem nodeDepth_of_ne_zero {n : ℕ} (R : G.RootedTreeDecomposition n) {i : Fin (n + 1)}
    (hi : i ≠ 0) : nodeDepth R i = nodeDepth R (R.parent i) + 1 := by
  rw [nodeDepth]
  simp [hi]

theorem one_le_nodeDepth {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    1 ≤ nodeDepth R i := by
  rw [nodeDepth]
  split_ifs <;> omega

private theorem nodeDepth_eq_of_step {n : ℕ} (R : G.RootedTreeDecomposition n)
    (f : Fin (n + 1) → ℕ) (h0 : f 0 = 1) (hstep : ∀ i ≠ 0, f i = f (R.parent i) + 1) :
    ∀ i : Fin (n + 1), nodeDepth R i = f i :=
  WellFoundedLT.fix fun i ih => (eq_or_ne i 0).elim (fun h => by rw [h, nodeDepth_zero, h0])
    fun hi => by rw [nodeDepth_of_ne_zero R hi, hstep i hi, ih _ (R.parent_lt i hi)]

private theorem eq_zero_of_nodeDepth_le_one {n : ℕ} (R : G.RootedTreeDecomposition n)
    {i : Fin (n + 1)} (h : nodeDepth R i ≤ 1) : i = 0 := by_contra fun hi => by
  have := nodeDepth_of_ne_zero R hi
  have := one_le_nodeDepth R (R.parent i)
  omega

/-- The height of a rooted tree decomposition `R`: the maximum number of vertices on a root-to-leaf
path. Under this convention, a single-node tree has height `1` (`one_le_treeHeight`). -/
def treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) : ℕ :=
  Finset.univ.sup (nodeDepth R)

theorem nodeDepth_le_treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    nodeDepth R i ≤ treeHeight R :=
  Finset.le_sup (f := nodeDepth R) (Finset.mem_univ i)

theorem treeHeight_le_iff {n : ℕ} (R : G.RootedTreeDecomposition n) {Δ : ℕ} :
    treeHeight R ≤ Δ ↔ ∀ i, nodeDepth R i ≤ Δ := by
  simp [treeHeight]

theorem one_le_treeHeight {n : ℕ} (R : G.RootedTreeDecomposition n) : 1 ≤ treeHeight R :=
  (one_le_nodeDepth R 0).trans (nodeDepth_le_treeHeight R 0)

private theorem nodeDepth_le_val_add_one {n : ℕ} (R : G.RootedTreeDecomposition n) :
    ∀ i : Fin (n + 1), nodeDepth R i ≤ i.val + 1 :=
  WellFoundedLT.fix fun i ih => (eq_or_ne i 0).elim (fun h => by simp [h]) fun hi => by
    have := R.parent_lt i hi
    have := ih _ this
    rw [nodeDepth_of_ne_zero R hi]
    omega

theorem treeHeight_le_succ {n : ℕ} (R : G.RootedTreeDecomposition n) : treeHeight R ≤ n + 1 :=
  (treeHeight_le_iff R).2 fun i => (nodeDepth_le_val_add_one R i).trans (by omega)

/-- The maximum bag size of a rooted tree decomposition `R`. -/
def maxBagSize {n : ℕ} (R : G.RootedTreeDecomposition n) : ℕ :=
  Finset.univ.sup fun i => (R.bag i).card

theorem card_bag_le_maxBagSize {n : ℕ} (R : G.RootedTreeDecomposition n) (i : Fin (n + 1)) :
    (R.bag i).card ≤ maxBagSize R :=
  Finset.le_sup (f := fun j => (R.bag j).card) (Finset.mem_univ i)

theorem maxBagSize_le_iff {n : ℕ} (R : G.RootedTreeDecomposition n) {w : ℕ} :
    maxBagSize R ≤ w ↔ ∀ i, (R.bag i).card ≤ w := by
  simp [maxBagSize]

theorem width_eq_maxBagSize_sub_one {n : ℕ} (R : G.RootedTreeDecomposition n) :
    R.width = maxBagSize R - 1 :=
  le_antisymm
    (R.width_le_iff.2 fun i => by have := card_bag_le_maxBagSize R i; omega)
    (by have := (maxBagSize_le_iff R).2 R.card_bag_le; omega)

theorem one_le_maxBagSize [Nonempty V] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    1 ≤ maxBagSize R :=
  let ⟨v⟩ := ‹Nonempty V›
  let ⟨i, hi⟩ := R.exists_mem_bag v
  (Finset.card_pos.2 ⟨v, hi⟩).trans_le (card_bag_le_maxBagSize R i)

theorem width_add_one_eq_maxBagSize [Nonempty V] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    R.width + 1 = maxBagSize R :=
  width_eq_maxBagSize_sub_one R ▸ Nat.sub_add_cancel (one_le_maxBagSize R)

/-- A rooted tree decomposition is *path-shaped* if every node has at most one child, so its
underlying tree is a path starting at the root `0`. -/
def IsPathRooted {n : ℕ} (R : G.RootedTreeDecomposition n) : Prop :=
  ∀ i : Fin (n + 1), (R.children i).card ≤ 1

theorem isPathRooted_iff {n : ℕ} (R : G.RootedTreeDecomposition n) :
    IsPathRooted R ↔ ∀ i : Fin (n + 1), (R.children i).card ≤ 1 :=
  Iff.rfl

/-- The rooted tree decomposition associated to a `PathDecomposition` is path-shaped. -/
theorem isPathRooted_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    IsPathRooted P.toRootedTreeDecomposition :=
  P.card_children_toRootedTreeDecomposition_le_one

/-- Node `i` in `P.toRootedTreeDecomposition` has depth `i.val + 1`. -/
@[simp]
theorem nodeDepth_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m)
    (i : Fin (m + 1)) : nodeDepth P.toRootedTreeDecomposition i = i.val + 1 :=
  nodeDepth_eq_of_step P.toRootedTreeDecomposition (·.val + 1) rfl (fun j hj => by
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [PathDecomposition.toRootedTreeDecomposition_parent]
    omega) i

/-- A `PathDecomposition G m` induces a rooted tree decomposition of height `m + 1`. -/
@[simp]
theorem treeHeight_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    treeHeight P.toRootedTreeDecomposition = m + 1 :=
  le_antisymm (treeHeight_le_succ _)
    (by simpa using nodeDepth_le_treeHeight P.toRootedTreeDecomposition (Fin.last m))

/-- Converting a `PathDecomposition` to a rooted tree decomposition preserves maximum bag size. -/
@[simp]
theorem maxBagSize_toRootedTreeDecomposition {m : ℕ} (P : PathDecomposition G m) :
    maxBagSize P.toRootedTreeDecomposition = P.maxBagSize :=
  le_antisymm ((maxBagSize_le_iff _).2 fun i => by simpa using P.card_bag_le_maxBagSize i)
    (P.maxBagSize_le_iff.2 fun i => by
      simpa using card_bag_le_maxBagSize P.toRootedTreeDecomposition i)

private theorem IsPathRooted.nodeDepth_injective {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) : Function.Injective (nodeDepth R) :=
  WellFoundedLT.fix (motive := fun a => ∀ b, nodeDepth R a = nodeDepth R b → a = b)
    (fun a ih b hab => by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact (eq_zero_of_nodeDepth_le_one R (by simp [← hab])).symm
    · have hb0 : b ≠ 0 := fun h => ha0 (eq_zero_of_nodeDepth_le_one R (by simp [hab, h]))
      rw [nodeDepth_of_ne_zero R ha0, nodeDepth_of_ne_zero R hb0] at hab
      exact Finset.card_le_one.1 (hP _) a (mem_children.2 ⟨ha0, rfl⟩) b
        (mem_children.2 ⟨hb0, (ih _ (R.parent_lt a ha0) _ (by omega)).symm⟩))

theorem IsPathRooted.treeHeight_eq {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) : treeHeight R = n + 1 := by
  refine le_antisymm (treeHeight_le_succ R) ?_
  have hcard := Finset.card_le_card (s := Finset.univ.image (nodeDepth R))
    (t := Finset.Icc 1 (treeHeight R)) fun d hd =>
      let ⟨i, _, hi⟩ := Finset.mem_image.1 hd
      Finset.mem_Icc.2 ⟨hi ▸ one_le_nodeDepth R i, hi ▸ nodeDepth_le_treeHeight R i⟩
  rw [Finset.card_image_of_injective _ hP.nodeDepth_injective, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc] at hcard
  omega

/-- Every path-shaped rooted tree decomposition reindexes to a `PathDecomposition` on the same
number of nodes with the same bags and maximum bag size. -/
theorem IsPathRooted.exists_pathDecomposition {n : ℕ} {R : G.RootedTreeDecomposition n}
    (hP : IsPathRooted R) :
    ∃ (P : PathDecomposition G n) (e : Fin (n + 1) ≃ Fin (n + 1)),
      (∀ i, P.bag i = R.bag (e i)) ∧ P.maxBagSize = maxBagSize R := by
  classical
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨nodeDepth R i - 1, (Nat.sub_lt (one_le_nodeDepth R i) Nat.one_pos).trans_le
      (hP.treeHeight_eq ▸ nodeDepth_le_treeHeight R i)⟩
  have hfinj : Function.Injective f := fun a b hab => hP.nodeDepth_injective <|
    Nat.pred_inj (one_le_nodeDepth R a) (one_le_nodeDepth R b) (congrArg Fin.val hab)
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)).symm
  have hnd (j : Fin (n + 1)) : nodeDepth R (e j) = j.val + 1 :=
    (Nat.sub_add_cancel (one_le_nodeDepth R (e j))).symm.trans
      (congrArg (· + 1) (congrArg Fin.val (e.symm_apply_apply j)))
  have he0 : e 0 = 0 := hP.nodeDepth_injective (by simp [hnd])
  have hpar (j : Fin n) : R.parent (e j.succ) = e j.castSucc := hP.nodeDepth_injective <|
    Nat.succ.inj <| (nodeDepth_of_ne_zero R fun h =>
      Fin.succ_ne_zero j (e.injective (h.trans he0.symm))).symm.trans (by simp [hnd])
  have hdesc {a b : Fin (n + 1)} (hab : a ≤ b) : R.IsDescendant (e b) (e a) :=
    Fin.induction (fun h => (Fin.le_zero_iff.1 h).symm ▸ R.isDescendant_refl _)
      (fun b ih h => (eq_or_lt_of_le h).elim (fun h => h ▸ R.isDescendant_refl _)
        fun hlt => (hpar b ▸ R.isDescendant_parent _).trans (ih (Nat.lt_succ_iff.1 hlt))) b hab
  let P : PathDecomposition G n :=
    { bag := fun i => R.bag (e i)
      exists_mem_bag := fun v => let ⟨i, hi⟩ := R.exists_mem_bag v; ⟨e.symm i, by simpa using hi⟩
      exists_adj_mem_bag := fun u v huv =>
        let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag huv
        ⟨e.symm i, by simpa using hu, by simpa using hv⟩
      mem_bag_of_le := fun hab hbc ha hc =>
        R.mem_bag_of_isDescendant hc (hdesc hbc) ((hdesc hab).trans (R.isDescendant_top ha)) }
  exact ⟨P, e, fun _ => rfl, le_antisymm
    (P.maxBagSize_le_iff.2 fun i => card_bag_le_maxBagSize R (e i))
    ((maxBagSize_le_iff R).2 fun i => by simpa [P] using P.card_bag_le_maxBagSize (e.symm i))⟩

/-- Pull back a rooted tree decomposition along an injective graph homomorphism `f : H →g G`. -/
private noncomputable def comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) : H.RootedTreeDecomposition n where
  parent := R.parent
  parent_zero := R.parent_zero
  parent_lt := R.parent_lt
  bag i := (R.bag i).preimage f hf.injOn
  exists_mem_bag v := let ⟨i, hi⟩ := R.exists_mem_bag (f v); ⟨i, by simpa using hi⟩
  exists_adj_mem_bag u v huv :=
    let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (f.map_rel huv)
    ⟨i, by simpa using hu, by simpa using hv⟩
  top_unique v i j hi hit hj hjt :=
    R.top_unique (f v) i j (Finset.mem_preimage.1 hi)
      (hit.imp id fun h => mt Finset.mem_preimage.2 h)
      (Finset.mem_preimage.1 hj)
      (hjt.imp id fun h => mt Finset.mem_preimage.2 h)

private theorem nodeDepth_comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) (i : Fin (n + 1)) :
    nodeDepth (comapRooted R f hf) i = nodeDepth R i :=
  nodeDepth_eq_of_step (comapRooted R f hf) (nodeDepth R) (nodeDepth_zero R)
    (fun _ hi => nodeDepth_of_ne_zero R hi) i

private theorem treeHeight_comapRooted {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) :
    treeHeight (comapRooted R f hf) = treeHeight R :=
  Finset.sup_congr rfl fun i _ => nodeDepth_comapRooted R f hf i

private theorem maxBagSize_comapRooted_le {n : ℕ} (R : G.RootedTreeDecomposition n) (f : H →g G)
    (hf : Function.Injective f) :
    maxBagSize (comapRooted R f hf) ≤ maxBagSize R :=
  (maxBagSize_le_iff _).2 fun i =>
    (Finset.card_le_card_of_injOn (s := (R.bag i).preimage f hf.injOn) f
      (fun _ hx => Finset.mem_preimage.1 hx) hf.injOn).trans (card_bag_le_maxBagSize R i)

end HeightAndWidth

section BoundedParameters

variable {V W : Type*}

/-- `G` admits a rooted tree decomposition of height at most `Δ` (with a single-node tree having
height `1`) and maximum bag size at most `w`. -/
def HasBoundedBagWidth (G : SimpleGraph V) (Δ w : ℕ) : Prop :=
  ∃ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ ∧ maxBagSize R ≤ w

theorem hasBoundedBagWidth_iff {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedBagWidth G Δ w ↔
      ∃ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ ∧ maxBagSize R ≤ w :=
  Iff.rfl

/-- `G` admits a `PathDecomposition` of length at most `Δ` (i.e., `m + 1 ≤ Δ` bags) and maximum bag
size at most `w`. -/
def HasBoundedPathBagWidth (G : SimpleGraph V) (Δ w : ℕ) : Prop :=
  ∃ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ ∧ P.maxBagSize ≤ w

theorem hasBoundedPathBagWidth_iff {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedPathBagWidth G Δ w ↔
      ∃ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ ∧ P.maxBagSize ≤ w :=
  Iff.rfl

/-- `HasBoundedPathBagWidth` is equivalent to admitting a path-shaped rooted tree decomposition of
height at most `Δ` and maximum bag size at most `w`. -/
theorem hasBoundedPathBagWidth_iff_exists_isPathRooted {G : SimpleGraph V} {Δ w : ℕ} :
    HasBoundedPathBagWidth G Δ w ↔
      ∃ (n : ℕ) (R : G.RootedTreeDecomposition n),
        IsPathRooted R ∧ treeHeight R ≤ Δ ∧ maxBagSize R ≤ w :=
  ⟨fun ⟨m, P, hm, hW⟩ => ⟨m, P.toRootedTreeDecomposition, isPathRooted_toRootedTreeDecomposition P,
      by simpa using hm, by simpa using hW⟩,
   fun ⟨n, R, hP, hH, hW⟩ =>
     let ⟨P, _, _, hbag⟩ := hP.exists_pathDecomposition
     ⟨n, P, hP.treeHeight_eq ▸ hH, hbag.trans_le hW⟩⟩

theorem HasBoundedPathBagWidth.hasBoundedBagWidth {G : SimpleGraph V} {Δ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ w) : HasBoundedBagWidth G Δ w :=
  let ⟨m, P, hm, hW⟩ := h
  ⟨m, P.toRootedTreeDecomposition, by rwa [treeHeight_toRootedTreeDecomposition],
    by rwa [maxBagSize_toRootedTreeDecomposition]⟩

theorem HasBoundedBagWidth.mono_height {G : SimpleGraph V} {Δ₁ Δ₂ w : ℕ}
    (h : HasBoundedBagWidth G Δ₁ w) (hΔ : Δ₁ ≤ Δ₂) : HasBoundedBagWidth G Δ₂ w :=
  let ⟨n, R, hH, hW⟩ := h; ⟨n, R, hH.trans hΔ, hW⟩

theorem HasBoundedBagWidth.mono_width {G : SimpleGraph V} {Δ w₁ w₂ : ℕ}
    (h : HasBoundedBagWidth G Δ w₁) (hw : w₁ ≤ w₂) : HasBoundedBagWidth G Δ w₂ :=
  let ⟨n, R, hH, hW⟩ := h; ⟨n, R, hH, hW.trans hw⟩

theorem HasBoundedPathBagWidth.mono_length {G : SimpleGraph V} {Δ₁ Δ₂ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ₁ w) (hΔ : Δ₁ ≤ Δ₂) : HasBoundedPathBagWidth G Δ₂ w :=
  let ⟨m, P, hm, hW⟩ := h; ⟨m, P, hm.trans hΔ, hW⟩

theorem HasBoundedPathBagWidth.mono_width {G : SimpleGraph V} {Δ w₁ w₂ : ℕ}
    (h : HasBoundedPathBagWidth G Δ w₁) (hw : w₁ ≤ w₂) : HasBoundedPathBagWidth G Δ w₂ :=
  let ⟨m, P, hm, hW⟩ := h; ⟨m, P, hm, hW.trans hw⟩

private theorem hasBoundedPathBagWidth_of_singleBag [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : HasBoundedPathBagWidth G Δ (Fintype.card V) :=
  ⟨0, PathDecomposition.singleBag G, hΔ, by simp⟩

private theorem hasBoundedBagWidth_of_singleBag [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : HasBoundedBagWidth G Δ (Fintype.card V) :=
  (hasBoundedPathBagWidth_of_singleBag G hΔ).hasBoundedBagWidth

theorem not_hasBoundedBagWidth_zero (G : SimpleGraph V) (w : ℕ) :
    ¬ HasBoundedBagWidth G 0 w :=
  fun ⟨_, R, hH, _⟩ => Nat.not_succ_le_zero 0 ((one_le_treeHeight R).trans hH)

theorem not_hasBoundedPathBagWidth_zero (G : SimpleGraph V) (w : ℕ) :
    ¬ HasBoundedPathBagWidth G 0 w :=
  fun ⟨_, _, hm, _⟩ => Nat.not_succ_le_zero _ hm

theorem HasBoundedBagWidth.comap {G : SimpleGraph V} {H : SimpleGraph W} {Δ w : ℕ}
    (h : HasBoundedBagWidth G Δ w) (f : H →g G) (hf : Function.Injective f) :
    HasBoundedBagWidth H Δ w :=
  let ⟨n, R, hH, hW⟩ := h
  ⟨n, comapRooted R f hf, by rwa [treeHeight_comapRooted],
    (maxBagSize_comapRooted_le R f hf).trans hW⟩

theorem HasBoundedPathBagWidth.comap {G : SimpleGraph V} {H : SimpleGraph W} {Δ w : ℕ}
    (h : HasBoundedPathBagWidth G Δ w) (f : H →g G) (hf : Function.Injective f) :
    HasBoundedPathBagWidth H Δ w :=
  let ⟨m, P, hm, hW⟩ := h
  ⟨m, P.comap f hf, hm, (P.maxBagSize_comap_le f hf).trans hW⟩

/-- The minimum maximum bag size in `ℕ∞` over all height-`≤ Δ` rooted tree decompositions of `G`,
or `⊤` when no such decomposition exists (which holds iff `Δ = 0` or `V` is infinite,
`boundedBagWidth_eq_top_iff`).

For finite `V` and positive height bound `1 ≤ Δ`, the infimum is finite and attained
(`exists_hasBoundedBagWidth_eq`): for nonempty `V` it satisfies
`boundedTreewidth G Δ + 1 = boundedBagWidth G Δ` (`boundedTreewidth_add_one`), and for empty `V` it
is `0` (`boundedBagWidth_of_isEmpty`). -/
noncomputable def boundedBagWidth (G : SimpleGraph V) (Δ : ℕ) : ℕ∞ :=
  ⨅ w : {w : ℕ // HasBoundedBagWidth G Δ w}, (w.val : ℕ∞)

/-- The `Δ`-treewidth `tw_Δ(G)` of `G` in `ℕ∞`
([BhargavChenCurticapeanDwivedi2025, Section 3.1, Definition 13]): the minimum width
`max_t |X_t| - 1` over all rooted tree decompositions of `G` of height at most `Δ` (where a
single-node tree has height `1`), or `⊤` when no such decomposition exists (`Δ = 0` or infinite `V`,
`boundedTreewidth_eq_top_iff`).

For nonempty `V` (even at `Δ = 0` or infinite `V`, where `⊤ + 1 = ⊤`), it satisfies
`boundedTreewidth G Δ + 1 = boundedBagWidth G Δ` (`boundedTreewidth_add_one`). For empty `V` and
`1 ≤ Δ`, both `boundedBagWidth G Δ` and `boundedTreewidth G Δ` are `0`. -/
noncomputable def boundedTreewidth (G : SimpleGraph V) (Δ : ℕ) : ℕ∞ :=
  boundedBagWidth G Δ - 1

/-- The minimum maximum bag size in `ℕ∞` over all length-`≤ Δ` path decompositions of `G`, or `⊤`
when no such decomposition exists (`Δ = 0` or infinite `V`, `boundedPathBagWidth_eq_top_iff`).

For finite `V` and positive length bound `1 ≤ Δ`, the infimum is finite and attained
(`exists_hasBoundedPathBagWidth_eq`): for nonempty `V` it satisfies
`boundedPathwidth G Δ + 1 = boundedPathBagWidth G Δ` (`boundedPathwidth_add_one`), and for empty
`V` it is `0`. -/
noncomputable def boundedPathBagWidth (G : SimpleGraph V) (Δ : ℕ) : ℕ∞ :=
  ⨅ w : {w : ℕ // HasBoundedPathBagWidth G Δ w}, (w.val : ℕ∞)

/-- The `Δ`-pathwidth `pw_Δ(G)` of `G` in `ℕ∞`
([BhargavChenCurticapeanDwivedi2025, Section 3.1, Definition 15]): the minimum width
`max_t |X_t| - 1` over all path decompositions of `G` of length at most `Δ` (where a single-bag
path has length `1`), or `⊤` when no such decomposition exists (`Δ = 0` or infinite `V`,
`boundedPathwidth_eq_top_iff`).

For nonempty `V`, it satisfies `boundedPathwidth G Δ + 1 = boundedPathBagWidth G Δ`
(`boundedPathwidth_add_one`). -/
noncomputable def boundedPathwidth (G : SimpleGraph V) (Δ : ℕ) : ℕ∞ :=
  boundedPathBagWidth G Δ - 1

private theorem HasBoundedBagWidth.finite {G : SimpleGraph V} {Δ w : ℕ}
    (h : HasBoundedBagWidth G Δ w) : Finite V :=
  let ⟨_, R, _, _⟩ := h; R.toTreeDecomposition.finite

theorem boundedBagWidth_le_boundedPathBagWidth (G : SimpleGraph V) (Δ : ℕ) :
    boundedBagWidth G Δ ≤ boundedPathBagWidth G Δ :=
  ENat.iInf_subtype_natCast_mono (d := id) fun _ hw => hw.hasBoundedBagWidth

theorem boundedTreewidth_le_boundedPathwidth (G : SimpleGraph V) (Δ : ℕ) :
    boundedTreewidth G Δ ≤ boundedPathwidth G Δ :=
  tsub_le_tsub_right (boundedBagWidth_le_boundedPathBagWidth G Δ) 1

private theorem zero_or_infinite_of_boundedPathBagWidth_eq_top {G : SimpleGraph V} {Δ : ℕ}
    (h : boundedPathBagWidth G Δ = ⊤) : Δ = 0 ∨ Infinite V := by
  by_contra hne
  obtain ⟨hΔ, hfin⟩ := not_or.1 hne
  have : Finite V := not_infinite_iff_finite.1 hfin
  have := Fintype.ofFinite V
  exact (ENat.iInf_subtype_natCast_ne_top_iff (d := id)).2
    ⟨Fintype.card V, hasBoundedPathBagWidth_of_singleBag G (Nat.pos_of_ne_zero hΔ)⟩ h

theorem boundedBagWidth_eq_top_iff {G : SimpleGraph V} {Δ : ℕ} :
    boundedBagWidth G Δ = ⊤ ↔ Δ = 0 ∨ Infinite V :=
  ⟨fun h => zero_or_infinite_of_boundedPathBagWidth_eq_top
      (top_le_iff.1 (h ▸ boundedBagWidth_le_boundedPathBagWidth G Δ)),
   fun h => by_contra fun hne =>
     let ⟨w, hw⟩ := (ENat.iInf_subtype_natCast_ne_top_iff (d := id)).1 hne
     h.elim (fun h0 => not_hasBoundedBagWidth_zero G w (h0 ▸ hw))
       (fun hinf => not_finite_iff_infinite.2 hinf hw.finite)⟩

theorem boundedTreewidth_eq_top_iff {G : SimpleGraph V} {Δ : ℕ} :
    boundedTreewidth G Δ = ⊤ ↔ Δ = 0 ∨ Infinite V := by
  rw [boundedTreewidth, ENat.sub_eq_top_iff, and_iff_left ENat.one_ne_top,
    boundedBagWidth_eq_top_iff]

theorem boundedPathBagWidth_eq_top_iff {G : SimpleGraph V} {Δ : ℕ} :
    boundedPathBagWidth G Δ = ⊤ ↔ Δ = 0 ∨ Infinite V :=
  ⟨zero_or_infinite_of_boundedPathBagWidth_eq_top, fun h =>
    top_le_iff.1 (boundedBagWidth_eq_top_iff.2 h ▸ boundedBagWidth_le_boundedPathBagWidth G Δ)⟩

theorem boundedPathwidth_eq_top_iff {G : SimpleGraph V} {Δ : ℕ} :
    boundedPathwidth G Δ = ⊤ ↔ Δ = 0 ∨ Infinite V := by
  rw [boundedPathwidth, ENat.sub_eq_top_iff, and_iff_left ENat.one_ne_top,
    boundedPathBagWidth_eq_top_iff]

@[simp]
theorem boundedBagWidth_zero (G : SimpleGraph V) : boundedBagWidth G 0 = ⊤ :=
  boundedBagWidth_eq_top_iff.2 (Or.inl rfl)

@[simp]
theorem boundedTreewidth_zero (G : SimpleGraph V) : boundedTreewidth G 0 = ⊤ :=
  boundedTreewidth_eq_top_iff.2 (Or.inl rfl)

@[simp]
theorem boundedPathBagWidth_zero (G : SimpleGraph V) : boundedPathBagWidth G 0 = ⊤ :=
  boundedPathBagWidth_eq_top_iff.2 (Or.inl rfl)

@[simp]
theorem boundedPathwidth_zero (G : SimpleGraph V) : boundedPathwidth G 0 = ⊤ :=
  boundedPathwidth_eq_top_iff.2 (Or.inl rfl)

theorem exists_hasBoundedBagWidth_eq {G : SimpleGraph V} {Δ : ℕ}
    (h : boundedBagWidth G Δ ≠ ⊤) :
    ∃ w : ℕ, HasBoundedBagWidth G Δ w ∧ (w : ℕ∞) = boundedBagWidth G Δ :=
  ENat.exists_eq_iInf_subtype_natCast (d := id)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := id)).1 h)

theorem boundedBagWidth_le_iff {G : SimpleGraph V} {Δ w : ℕ} :
    boundedBagWidth G Δ ≤ w ↔ HasBoundedBagWidth G Δ w :=
  (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, hw, hle⟩ => hw.mono_width hle, fun hw => ⟨w, hw, le_rfl⟩⟩

theorem le_boundedBagWidth_iff {G : SimpleGraph V} {Δ : ℕ} {k : ℕ∞} :
    k ≤ boundedBagWidth G Δ ↔
      ∀ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ → k ≤ maxBagSize R :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h n R hH => h (maxBagSize R) ⟨n, R, hH, le_rfl⟩,
     fun h _ ⟨n, R, hH, hW⟩ => (h n R hH).trans (ENat.natCast_le_natCast.2 hW)⟩

theorem boundedBagWidth_le_card [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    boundedBagWidth G Δ ≤ Fintype.card V :=
  boundedBagWidth_le_iff.2 (hasBoundedBagWidth_of_singleBag G hΔ)

theorem one_le_boundedBagWidth [Nonempty V] (G : SimpleGraph V) (Δ : ℕ) :
    1 ≤ boundedBagWidth G Δ :=
  le_boundedBagWidth_iff.2 fun _ R _ => ENat.natCast_le_natCast.2 (one_le_maxBagSize R)

theorem boundedTreewidth_add_one [Nonempty V] (G : SimpleGraph V) (Δ : ℕ) :
    boundedTreewidth G Δ + 1 = boundedBagWidth G Δ :=
  tsub_add_cancel_of_le (one_le_boundedBagWidth G Δ)

theorem boundedTreewidth_le_iff {G : SimpleGraph V} {Δ k : ℕ} :
    boundedTreewidth G Δ ≤ k ↔ HasBoundedBagWidth G Δ (k + 1) := by
  rw [boundedTreewidth, tsub_le_iff_right, ← Nat.cast_add_one, boundedBagWidth_le_iff]

theorem le_boundedTreewidth_iff {G : SimpleGraph V} {Δ : ℕ} {k : ℕ∞} :
    k ≤ boundedTreewidth G Δ ↔
      ∀ (n : ℕ) (R : G.RootedTreeDecomposition n), treeHeight R ≤ Δ → k ≤ R.width :=
  ⟨fun h n R hH => h.trans <| by
      rw [boundedTreewidth, width_eq_maxBagSize_sub_one, ENat.natCast_sub]
      exact tsub_le_tsub_right (boundedBagWidth_le_iff.2 ⟨n, R, hH, le_rfl⟩) 1,
   fun h => (eq_or_ne (boundedBagWidth G Δ) ⊤).elim (fun htop => by simp [boundedTreewidth, htop])
      fun htop => let ⟨_, ⟨n, R, hH, hW⟩, heq⟩ := exists_hasBoundedBagWidth_eq htop
        (h n R hH).trans <| by
          rw [boundedTreewidth, ← heq, width_eq_maxBagSize_sub_one, ENat.natCast_sub]
          exact tsub_le_tsub_right (ENat.natCast_le_natCast.2 hW) 1⟩

theorem boundedBagWidth_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) : boundedBagWidth G Δ = 0 := by
  have := Fintype.ofFinite V
  exact le_antisymm ((boundedBagWidth_le_card G hΔ).trans (by simp)) bot_le

theorem boundedBagWidth_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W}
    {Δ : ℕ} (f : H →g G) (hf : Function.Injective f) :
    boundedBagWidth H Δ ≤ boundedBagWidth G Δ :=
  ENat.iInf_subtype_natCast_mono (d := id) fun _ hw => hw.comap f hf

theorem boundedTreewidth_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W}
    {Δ : ℕ} (f : H →g G) (hf : Function.Injective f) :
    boundedTreewidth H Δ ≤ boundedTreewidth G Δ :=
  tsub_le_tsub_right (boundedBagWidth_le_of_hom f hf) 1

theorem boundedBagWidth_anti {G : SimpleGraph V} {Δ₁ Δ₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) :
    boundedBagWidth G Δ₂ ≤ boundedBagWidth G Δ₁ :=
  ENat.iInf_subtype_natCast_mono (d := id) fun _ hw => hw.mono_height hΔ

theorem boundedTreewidth_anti {G : SimpleGraph V} {Δ₁ Δ₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) :
    boundedTreewidth G Δ₂ ≤ boundedTreewidth G Δ₁ :=
  tsub_le_tsub_right (boundedBagWidth_anti hΔ) 1

theorem boundedBagWidth_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Δ : ℕ} : boundedBagWidth G Δ = boundedBagWidth H Δ :=
  le_antisymm (boundedBagWidth_le_of_hom e.toHom e.injective)
    (boundedBagWidth_le_of_hom e.symm.toHom e.symm.injective)

theorem boundedTreewidth_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {Δ : ℕ} : boundedTreewidth G Δ = boundedTreewidth H Δ := by
  simp only [boundedTreewidth, boundedBagWidth_eq_of_iso e]

theorem exists_hasBoundedPathBagWidth_eq {G : SimpleGraph V} {Δ : ℕ}
    (h : boundedPathBagWidth G Δ ≠ ⊤) :
    ∃ w : ℕ, HasBoundedPathBagWidth G Δ w ∧ (w : ℕ∞) = boundedPathBagWidth G Δ :=
  ENat.exists_eq_iInf_subtype_natCast (d := id)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := id)).1 h)

theorem boundedPathBagWidth_le_iff {G : SimpleGraph V} {Δ w : ℕ} :
    boundedPathBagWidth G Δ ≤ w ↔ HasBoundedPathBagWidth G Δ w :=
  (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, hw, hle⟩ => hw.mono_width hle, fun hw => ⟨w, hw, le_rfl⟩⟩

theorem le_boundedPathBagWidth_iff {G : SimpleGraph V} {Δ : ℕ} {k : ℕ∞} :
    k ≤ boundedPathBagWidth G Δ ↔
      ∀ (m : ℕ) (P : PathDecomposition G m), m + 1 ≤ Δ → k ≤ P.maxBagSize :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h m P hm => h P.maxBagSize ⟨m, P, hm, le_rfl⟩,
     fun h _ ⟨m, P, hm, hW⟩ => (h m P hm).trans (ENat.natCast_le_natCast.2 hW)⟩

theorem one_le_boundedPathBagWidth [Nonempty V] (G : SimpleGraph V) (Δ : ℕ) :
    1 ≤ boundedPathBagWidth G Δ :=
  le_boundedPathBagWidth_iff.2 fun _ P _ => ENat.natCast_le_natCast.2 P.one_le_maxBagSize

theorem boundedPathwidth_add_one [Nonempty V] (G : SimpleGraph V) (Δ : ℕ) :
    boundedPathwidth G Δ + 1 = boundedPathBagWidth G Δ :=
  tsub_add_cancel_of_le (one_le_boundedPathBagWidth G Δ)

/-- The height-`1` maximum bag size of a finite graph `G` is `|V(G)|`, because a height-`1` tree
decomposition has a single bag containing all vertices. -/
theorem boundedBagWidth_one [Fintype V] (G : SimpleGraph V) :
    boundedBagWidth G 1 = Fintype.card V :=
  le_antisymm (boundedBagWidth_le_card G le_rfl) <| le_boundedBagWidth_iff.2 fun _ R hH =>
    ENat.natCast_le_natCast.2 <| (Finset.card_univ (α := V) ▸ Finset.card_le_card
      fun v _ => let ⟨i, hi⟩ := R.exists_mem_bag v
        eq_zero_of_nodeDepth_le_one R ((treeHeight_le_iff R).1 hH i) ▸ hi).trans
      (card_bag_le_maxBagSize R 0)

/-- The `1`-treewidth of a finite graph `G` is `|V(G)| - 1`
([BhargavChenCurticapeanDwivedi2025, Section 3.1], using the standard `max_t |X_t| - 1` width
convention). -/
theorem boundedTreewidth_one [Fintype V] (G : SimpleGraph V) :
    boundedTreewidth G 1 = (Fintype.card V - 1 : ℕ) := by
  rw [boundedTreewidth, boundedBagWidth_one, ENat.natCast_sub, Nat.cast_one]

/-- Every edge forces at least one bag of size `≥ 2`, so any graph with an edge has
`boundedTreewidth G Δ ≥ 1` for every `Δ : ℕ`. -/
theorem one_le_boundedTreewidth_of_adj {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (Δ : ℕ) : 1 ≤ boundedTreewidth G Δ := by
  classical
  refine le_boundedTreewidth_iff.2 fun _ R _ => ENat.natCast_le_natCast.2 ?_
  obtain ⟨i, hu, hv⟩ := R.exists_adj_mem_bag huv
  have h2 : 2 ≤ (R.bag i).card := Finset.card_pair huv.ne ▸
    Finset.card_le_card (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
  have := card_bag_le_maxBagSize R i
  rw [width_eq_maxBagSize_sub_one]
  omega

/-- A vertex cover `C` of `G` yields a height-`2` tree decomposition of width at most `|C|`
([BhargavChenCurticapeanDwivedi2025, Section 3.1]). -/
theorem boundedTreewidth_two_le_of_vertexCover [Finite V] {G : SimpleGraph V}
    {C : Finset V} (hC : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ C ∨ v ∈ C) :
    boundedTreewidth G 2 ≤ C.card := by
  classical
  have := Fintype.ofFinite V
  rw [boundedTreewidth_le_iff]
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let bagFn : Fin (Fintype.card V + 1) → Finset V := Fin.cases C fun j => insert (e j) C
  let R : G.RootedTreeDecomposition (Fintype.card V) :=
    { parent := fun _ => 0
      parent_zero := rfl
      parent_lt := fun _ hi => Fin.pos_iff_ne_zero.2 hi
      bag := bagFn
      exists_mem_bag := fun v => ⟨(e.symm v).succ, by simp [bagFn]⟩
      exists_adj_mem_bag := fun u v huv =>
        (hC huv).elim (fun hu => ⟨(e.symm v).succ, by simp [bagFn, hu], by simp [bagFn]⟩)
          (fun hv => ⟨(e.symm u).succ, by simp [bagFn], by simp [bagFn, hv]⟩)
      top_unique := fun v i j hi hit hj hjt => by
        by_cases hv : v ∈ C
        · exact (hit.resolve_right (by simpa [bagFn] using hv)).trans
            (hjt.resolve_right (by simpa [bagFn] using hv)).symm
        · have hloc (k : Fin (Fintype.card V + 1)) (hk : v ∈ bagFn k) : k = (e.symm v).succ :=
            Fin.cases (fun h0 => absurd h0 hv) (fun k hk =>
              congrArg Fin.succ (e.eq_symm_apply.2 (by simpa [bagFn, hv] using hk : v = e k).symm))
              k hk
          exact (hloc i hi).trans (hloc j hj).symm }
  refine ⟨Fintype.card V, R,
    (treeHeight_le_iff R).2 (Fin.cases (by simp) fun j => by
      rw [nodeDepth_of_ne_zero R (Fin.succ_ne_zero j)]
      exact Nat.add_le_add_right (nodeDepth_zero R).le 1),
    (maxBagSize_le_iff R).2 (Fin.cases (by simp [R, bagFn]) fun j => by
      simpa [R, bagFn] using Finset.card_insert_le (e j) C)⟩

end BoundedParameters

section SubgraphTreewidthLemma

variable {V : Type*}

private theorem monoEquivOfFin_zero_eq {α : Type*} [Fintype α] [LinearOrder α] {m : ℕ}
    (hcard : Fintype.card α = m + 1) {r : α} (hr : ∀ x : α, r ≤ x) :
    monoEquivOfFin α hcard 0 = r := by
  let e := monoEquivOfFin α hcard
  have h1 : e.symm r ≤ 0 := e.le_iff_le.1 (by simpa using hr (e 0))
  exact (congrArg e (le_antisymm h1 (Fin.zero_le _))).symm.trans (e.apply_symm_apply r)

/-- If `i` is a strict descendant of `c` in `R`, then `R.parent i` is also a descendant of `c`. -/
private theorem isDescendant_parent_of_ne {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {i c : Fin (n + 1)} (hdesc : R.IsDescendant i c)
    (hne : i ≠ c) : R.IsDescendant (R.parent i) c :=
  (hdesc.total (R.isDescendant_parent i)).elim (fun h => by
    by_cases hcp : c = R.parent i
    · exact hcp ▸ R.isDescendant_refl _
    · rcases exists_mem_children_of_isDescendant h hcp with ⟨d, hd, hcd⟩
      have hi0 : i ≠ 0 := fun h0 => hne (le_antisymm (h0 ▸ Fin.zero_le c) hdesc.le)
      have hid : i = d := eq_of_mem_children (mem_children.2 ⟨hi0, rfl⟩) hd
        (R.isDescendant_refl i) (hdesc.trans hcd)
      exact absurd ((hid ▸ hcd).antisymm hdesc) hne) id

/-- Restricting a rooted tree decomposition `R` whose root bag is empty and whose vertices all
appear inside the subtree rooted at a child `c` of `0` yields a rooted tree decomposition of height
at most `treeHeight R - 1` and no larger maximum bag size. -/
private theorem exists_subtree_rootedTD {W : Type*} {G₁ : SimpleGraph W}
    {n : ℕ} (R : G₁.RootedTreeDecomposition n) (c : Fin (n + 1)) (hc : c ∈ R.children 0)
    (hmiss : ∀ w : W, w ∉ R.bag 0)
    (hsub : ∀ w : W, ∀ i, w ∈ R.bag i → R.IsDescendant i c) :
    ∃ (m : ℕ) (R' : G₁.RootedTreeDecomposition m),
      treeHeight R' + 1 ≤ treeHeight R ∧ maxBagSize R' ≤ maxBagSize R := by
  classical
  let D : Finset (Fin (n + 1)) := Finset.univ.filter (R.IsDescendant · c)
  have hcD : c ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ c, R.isDescendant_refl c⟩
  have hcard : Fintype.card {i : Fin (n + 1) // i ∈ D} = (D.card - 1) + 1 :=
    Fintype.card_coe D ▸ (Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hcD⟩)).symm
  let e : Fin ((D.card - 1) + 1) ≃o {i : Fin (n + 1) // i ∈ D} := monoEquivOfFin _ hcard
  have hc_le (x : {i : Fin (n + 1) // i ∈ D}) : (⟨c, hcD⟩ : {i // i ∈ D}) ≤ x :=
    (Finset.mem_filter.1 x.property).2.le
  have he0 : (e 0).val = c := congrArg Subtype.val (monoEquivOfFin_zero_eq hcard hc_le)
  have hej0 (j : Fin ((D.card - 1) + 1)) : (e j).val ≠ 0 := fun h0 =>
    (mem_children.1 hc).1 (le_antisymm (h0 ▸ hc_le (e j)) (Fin.zero_le _))
  let par' (j : Fin ((D.card - 1) + 1)) : Fin ((D.card - 1) + 1) :=
    if hj : j = 0 then 0 else e.symm ⟨R.parent (e j).val, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isDescendant_parent_of_ne R (Finset.mem_filter.1 (e j).property).2
        fun h => hj (e.injective (Subtype.ext (h.trans he0.symm)))⟩⟩
  let R' : G₁.RootedTreeDecomposition (D.card - 1) :=
    { parent := par'
      parent_zero := by simp [par']
      parent_lt := fun j hj => by
        simp only [par', hj, ↓reduceDIte]
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact R.parent_lt (e j).val (hej0 j)
      bag := fun j => R.bag (e j).val
      exists_mem_bag := fun w =>
        let ⟨i, hi⟩ := R.exists_mem_bag w
        ⟨e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub w i hi⟩⟩, by simpa using hi⟩
      exists_adj_mem_bag := fun u v huv =>
        let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag huv
        ⟨e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub u i hu⟩⟩,
          by simpa using hu, by simpa using hv⟩
      top_unique := fun w i j hi hit hj hjt =>
        let htop (k) (hkt : k = 0 ∨ w ∉ R.bag (e (par' k)).val) :
            (e k).val = 0 ∨ w ∉ R.bag (R.parent (e k).val) :=
          Or.inr <| (eq_or_ne k 0).elim
            (fun hk0 => by simpa [hk0, he0, (mem_children.1 hc).2] using hmiss w)
            (fun hk0 => by simpa [par', hk0] using hkt.resolve_left hk0)
        e.injective (Subtype.ext (R.top_unique w _ _ hi (htop i hit) hj (htop j hjt))) }
  have hdepth : ∀ j, nodeDepth R' j + 1 = nodeDepth R (e j).val :=
    WellFoundedLT.fix fun j ih => (eq_or_ne j 0).elim
      (fun hj0 => by
        rw [hj0, nodeDepth_zero, he0, nodeDepth_of_ne_zero R (mem_children.1 hc).1,
          (mem_children.1 hc).2, nodeDepth_zero])
      fun hj => by
        rw [nodeDepth_of_ne_zero R' hj, ih _ (R'.parent_lt j hj), nodeDepth_of_ne_zero R (hej0 j)]
        simp [R', par', hj]
  refine ⟨D.card - 1, R', ?_, (maxBagSize_le_iff R').2 fun j => card_bag_le_maxBagSize R (e j).val⟩
  have := (treeHeight_le_iff R').2 fun j =>
    Nat.le_sub_of_add_le (hdepth j ▸ nodeDepth_le_treeHeight R (e j).val)
  have := hdepth 0 ▸ nodeDepth_le_treeHeight R (e 0).val
  omega

/-- Subgraph treewidth lower bound ([BhargavChenCurticapeanDwivedi2025, Section 3.2, Lemma 18]):
if a graph `G` contains `d` pairwise disjoint connected subgraphs `G_1, ..., G_d` such that each
`G_i` has `(Δ - 1)`-treewidth at least `d - 1`, then the `Δ`-treewidth of `G` is at least `d - 1`.
At `Δ = 1`, `boundedTreewidth (Hsub i) 0 = ⊤`, so the subgraph premise holds trivially via `le_top`;
at `Δ = 0` or infinite `V`, `boundedTreewidth G Δ = ⊤`. -/
theorem subgraph_treewidth_lemma {G : SimpleGraph V} {d Δ : ℕ}
    {W : Fin d → Type*} {Hsub : ∀ i, SimpleGraph (W i)}
    (φ : ∀ i, Hsub i →g G) (hinj : ∀ i, Function.Injective (φ i))
    (hdisj : Pairwise fun i j => Disjoint (Set.range (φ i)) (Set.range (φ j)))
    (hconn : ∀ i, (Hsub i).Connected)
    (htw : ∀ i, (d - 1 : ℕ) ≤ boundedTreewidth (Hsub i) (Δ - 1)) :
    (d - 1 : ℕ) ≤ boundedTreewidth G Δ := by
  classical
  refine le_boundedTreewidth_iff.2 fun n R hH => ENat.natCast_le_natCast.2 ?_
  by_cases hall : ∀ i : Fin d, ∃ w : W i, φ i w ∈ R.bag 0
  · choose pick hpick using hall
    have hpinj : Function.Injective (fun i => φ i (pick i)) := fun i j hij =>
      by_contra fun hne => Set.disjoint_left.1 (hdisj hne) ⟨pick i, rfl⟩ ⟨pick j, hij.symm⟩
    have hcard : d ≤ (R.bag 0).card := by
      simpa [Finset.card_image_of_injective _ hpinj] using Finset.card_le_card
        (s := Finset.univ.image fun i => φ i (pick i)) (t := R.bag 0)
        fun v hv => let ⟨i, _, hi⟩ := Finset.mem_image.1 hv; hi ▸ hpick i
    have := card_bag_le_maxBagSize R 0
    rw [width_eq_maxBagSize_sub_one]
    omega
  · push Not at hall
    obtain ⟨i₀, hmiss⟩ := hall
    let S := comapRooted R (φ i₀) (hinj i₀)
    have hmissS (w : W i₀) : w ∉ S.bag 0 := by simpa [S, comapRooted] using hmiss w
    obtain ⟨w₀⟩ := (hconn i₀).nonempty
    obtain ⟨t₀, ht₀⟩ := S.exists_mem_bag w₀
    obtain ⟨c, hc, ht₀c⟩ := exists_mem_children_of_isDescendant (S.isDescendant_zero t₀)
      (fun h => hmissS w₀ (h ▸ ht₀))
    have hsubVerts (w : W i₀) : w ∈ S.subtreeVerts c :=
      ((hconn i₀) w₀ w).elim fun p =>
        p.rec (motive := fun {a b} _ => a ∈ S.subtreeVerts c → b ∈ S.subtreeVerts c) id
          (fun hab _ ih ha =>
            ih (mem_subtreeVerts_of_adj ha ((mem_children.1 hc).2.symm ▸ hmissS _) hab))
          (mem_subtreeVerts.2 ⟨t₀, ht₀c, ht₀⟩)
    obtain ⟨m, R', hH', hW'⟩ := exists_subtree_rootedTD S c hc hmissS fun w j hj =>
      isDescendant_of_mem_bag_of_notMem_bag_parent (hsubVerts w)
        ((mem_children.1 hc).2.symm ▸ hmissS w) hj
    rw [treeHeight_comapRooted] at hH'
    have hW'' := hW'.trans (maxBagSize_comapRooted_le R (φ i₀) (hinj i₀))
    have hlb := ENat.natCast_le_natCast.1 (le_boundedTreewidth_iff.1 (htw i₀) m R' (by omega))
    rw [width_eq_maxBagSize_sub_one] at hlb ⊢
    omega

end SubgraphTreewidthLemma

section FullDaryTree

/-- Vertices of the full `d`-ary tree of height `h`: pairs `(k, f)` where `0 ≤ k < h` is the
level and `f : Fin k → Fin d` is the root-to-node address. -/
abbrev DaryVert (d h : ℕ) : Type :=
  Σ k : Fin h, (Fin k.val → Fin d)

/-- The parent map on `DaryVert d h`: drops the last coordinate of the address (and fixes the
root at level `0`). -/
def daryParent {d h : ℕ} (v : DaryVert d h) : DaryVert d h :=
  match v with
  | ⟨⟨0, h0⟩, _⟩ => ⟨⟨0, h0⟩, Fin.elim0⟩
  | ⟨⟨k + 1, hk⟩, f⟩ => ⟨⟨k, Nat.lt_of_succ_lt hk⟩, fun i => f i.castSucc⟩

/-- The full `d`-ary tree of height `h` (`h ≥ 1`, where a single-node tree has height `1`),
defined as the parent graph of `daryParent`. -/
def fullDaryTree (d h : ℕ) : SimpleGraph (DaryVert d h) :=
  parentGraph (daryParent (d := d) (h := h))

theorem fullDaryTree_adj_iff {d h : ℕ} {u v : DaryVert d h} :
    (fullDaryTree d h).Adj u v ↔ u ≠ v ∧ (daryParent u = v ∨ daryParent v = u) :=
  parentGraph_adj

instance instDecidableRelFullDaryTreeAdj (d h : ℕ) : DecidableRel (fullDaryTree d h).Adj :=
  fun _ _ => decidable_of_iff _ fullDaryTree_adj_iff.symm

theorem card_daryVert (d h : ℕ) :
    Fintype.card (DaryVert d h) = ∑ k : Fin h, d ^ k.val := by
  simp [DaryVert]

private def daryRoot (d : ℕ) {h : ℕ} (hh : 1 ≤ h) : DaryVert d h :=
  ⟨⟨0, hh⟩, Fin.elim0⟩

private theorem daryParent_root (d : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    daryParent (daryRoot d hh) = daryRoot d hh :=
  rfl

private theorem daryParent_level_add_one {d h : ℕ} {v : DaryVert d h} (hv : v.1.val ≠ 0) :
    (daryParent v).1.val + 1 = v.1.val := by
  rcases v with ⟨⟨_ | k, hk⟩, f⟩
  · exact absurd rfl hv
  · rfl

private theorem eq_daryRoot_of_level_zero {d h : ℕ} (hh : 1 ≤ h) {v : DaryVert d h}
    (hv : v.1.val = 0) : v = daryRoot d hh := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  dsimp only at hv
  subst hv
  exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))

private theorem fullDaryTree_adj_parent {d h : ℕ} {v : DaryVert d h} (hv : v.1.val ≠ 0) :
    (fullDaryTree d h).Adj v (daryParent v) :=
  fullDaryTree_adj_iff.2 ⟨fun heq =>
    Nat.succ_ne_self _ ((daryParent_level_add_one hv).trans (congrArg (fun x => x.1.val) heq)),
    Or.inl rfl⟩

private theorem fullDaryTree_reachable_root {d h : ℕ} (hh : 1 ≤ h) (v : DaryVert d h) :
    (fullDaryTree d h).Reachable v (daryRoot d hh) := by
  rcases v with ⟨⟨k, hk⟩, f⟩
  induction k with
  | zero => rw [eq_daryRoot_of_level_zero (v := ⟨⟨0, hk⟩, f⟩) hh rfl]
  | succ k ih =>
    exact (fullDaryTree_adj_parent (v := ⟨⟨k + 1, hk⟩, f⟩) (Nat.succ_ne_zero k)).reachable.trans
      (ih (Nat.lt_of_succ_lt hk) fun i => f i.castSucc)

/-- For `h ≥ 1`, `fullDaryTree d h` is connected. -/
theorem fullDaryTree_connected {d h : ℕ} (hh : 1 ≤ h) : (fullDaryTree d h).Connected :=
  have : Nonempty (DaryVert d h) := ⟨daryRoot d hh⟩
  ⟨fun u v => (fullDaryTree_reachable_root hh u).trans (fullDaryTree_reachable_root hh v).symm⟩

private theorem exists_rootedTD_fullDaryTree (d : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ∃ R : (fullDaryTree d h).RootedTreeDecomposition (Fintype.card (DaryVert d h) - 1),
      treeHeight R ≤ h ∧ maxBagSize R ≤ 2 := by
  classical
  let key : DaryVert d h → ℕ ×ₗ Fin (Fintype.card (DaryVert d h)) :=
    fun v => toLex (v.1.val, Fintype.equivFin _ v)
  let _ : LinearOrder (DaryVert d h) :=
    LinearOrder.lift' key fun a b hab =>
      (Fintype.equivFin _).injective (congrArg (fun x => (ofLex x).2) hab)
  set n := Fintype.card (DaryVert d h) - 1
  have hcard : Fintype.card (DaryVert d h) = n + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨daryRoot d hh⟩)).symm
  let e : Fin (n + 1) ≃o DaryVert d h := monoEquivOfFin (DaryVert d h) hcard
  have he0 : e 0 = daryRoot d hh := monoEquivOfFin_zero_eq hcard fun v =>
    (eq_or_ne v.1.val 0).elim (fun h0 => (eq_daryRoot_of_level_zero hh h0).ge)
      fun h0 => (Prod.Lex.toLex_lt_toLex.2 (Or.inl (Nat.pos_of_ne_zero h0))).le
  have he_ne_zero (i : Fin (n + 1)) (hi : i ≠ 0) : (e i).1.val ≠ 0 := fun h0 =>
    hi (e.injective ((eq_daryRoot_of_level_zero hh h0).trans he0.symm))
  let par (i : Fin (n + 1)) : Fin (n + 1) := e.symm (daryParent (e i))
  let R : (fullDaryTree d h).RootedTreeDecomposition n :=
    { parent := par
      parent_zero := show e.symm (daryParent (e 0)) = 0 by
        rw [he0, daryParent_root, ← he0, e.symm_apply_apply]
      parent_lt := fun i hi => e.lt_iff_lt.1 <| by
        rw [e.apply_symm_apply]
        exact Prod.Lex.toLex_lt_toLex.2
          (Or.inl (by have := daryParent_level_add_one (he_ne_zero i hi); omega))
      bag := fun i => {e i, daryParent (e i)}
      exists_mem_bag := fun v => ⟨e.symm v, by simp⟩
      exists_adj_mem_bag := fun u v huv =>
        (fullDaryTree_adj_iff.1 huv).2.elim (fun h => ⟨e.symm u, by simp [h]⟩)
          (fun h => ⟨e.symm v, by simp [h]⟩)
      top_unique := fun v i j hi hit hj hjt =>
        let heq (k) (hk : v ∈ ({e k, daryParent (e k)} : Finset _))
            (hkt : k = 0 ∨ v ∉ ({e (par k), daryParent (e (par k))} : Finset _)) : v = e k :=
          (Finset.mem_insert.1 hk).elim id fun hvp =>
            let hvp := Finset.mem_singleton.1 hvp
            hkt.elim (fun hk0 => by rw [hvp, hk0, he0, daryParent_root])
              (fun hnp => absurd (by simp [par, hvp]) hnp)
        e.injective ((heq i hi hit).symm.trans (heq j hj hjt)) }
  have hdepth : ∀ i, nodeDepth R i = (e i).1.val + 1 :=
    nodeDepth_eq_of_step R (fun i => (e i).1.val + 1) (by simp [he0, daryRoot]) fun i hi => by
      have := daryParent_level_add_one (he_ne_zero i hi)
      simp only [R, par, e.apply_symm_apply]
      omega
  exact ⟨R, (treeHeight_le_iff R).2 fun i => hdepth i ▸ (e i).1.isLt,
    (maxBagSize_le_iff R).2 fun i => Finset.card_insert_le _ _⟩

private def darySubtreeMap {d k : ℕ} (a : Fin d) (v : DaryVert d k) : DaryVert d (k + 1) :=
  ⟨⟨v.1.val + 1, Nat.succ_lt_succ v.1.isLt⟩, Fin.cons a v.2⟩

private theorem darySubtreeMap_eq {d k : ℕ} {a b : Fin d} {u v : DaryVert d k}
    (h : darySubtreeMap a u = darySubtreeMap b v) : a = b ∧ u = v := by
  rcases u with ⟨⟨mu, hmu⟩, fu⟩
  rcases v with ⟨⟨mv, hmv⟩, fv⟩
  have hlen : mu = mv := Nat.succ.inj (congrArg (fun x => x.1.val) h)
  subst hlen
  have hf : (Fin.cons a fu : Fin (mu + 1) → Fin d) = Fin.cons b fv :=
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact ⟨by simpa using congrFun hf 0,
    Sigma.ext rfl (heq_of_eq (funext fun i => by simpa using congrFun hf i.succ))⟩

private theorem daryParent_darySubtreeMap {d k : ℕ} (a : Fin d) {x : DaryVert d k}
    (hne : x.1.val ≠ 0) :
    daryParent (darySubtreeMap a x) = darySubtreeMap a (daryParent x) := by
  rcases x with ⟨⟨_ | m, hm⟩, f⟩
  · exact absurd rfl hne
  · exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.cases rfl (fun _ => rfl) i))

private theorem level_ne_zero_of_daryParent_ne {d k : ℕ} {x y : DaryVert d k}
    (hne : x ≠ y) (hp : daryParent x = y) : x.1.val ≠ 0 := fun h0 => by
  have hx := eq_daryRoot_of_level_zero (Nat.pos_of_ne_zero (by have := x.1.isLt; omega)) h0
  rw [hx, daryParent_root] at hp
  exact hne (hx.trans hp)

private def darySubtreeHom {d k : ℕ} (a : Fin d) :
    fullDaryTree d k →g fullDaryTree d (k + 1) where
  toFun := darySubtreeMap a
  map_rel' {u v} huv :=
    let ⟨hne, hp⟩ := fullDaryTree_adj_iff.1 huv
    fullDaryTree_adj_iff.2 ⟨fun heq => hne (darySubtreeMap_eq heq).2, hp.imp
      (fun h => by rw [daryParent_darySubtreeMap a (level_ne_zero_of_daryParent_ne hne h), h])
      (fun h => by rw [daryParent_darySubtreeMap a (level_ne_zero_of_daryParent_ne hne.symm h), h])⟩

/-- Height-width separation for full `d`-ary trees
([BhargavChenCurticapeanDwivedi2025, Section 3.2, Theorem 17]):
for integers `d ≥ 1` and `Δ ≥ 2`, the full `d`-ary tree `T_Δ` of height `Δ` satisfies
`tw_Δ(T_Δ) = 1` and `tw_{Δ-1}(T_Δ) ≥ d - 1`.

The hypothesis `2 ≤ Δ` is necessary (matching the `Δ = 2` base case of the paper's induction):
at `Δ = 1`, `fullDaryTree d 1` is a single isolated vertex so `tw_1(T_1) = 0 ≠ 1` (while
`tw_0(T_1) = ⊤ ≥ d - 1`). -/
theorem boundedTreewidth_fullDaryTree {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) :
    boundedTreewidth (fullDaryTree d Δ) Δ = 1 ∧
      (d - 1 : ℕ) ≤ boundedTreewidth (fullDaryTree d Δ) (Δ - 1) := by
  constructor
  · obtain ⟨R, hH, hW⟩ := exists_rootedTD_fullDaryTree d (by omega : 1 ≤ Δ)
    exact le_antisymm (by exact_mod_cast boundedTreewidth_le_iff.2 ⟨_, R, hH, hW⟩)
      (one_le_boundedTreewidth_of_adj
        (fullDaryTree_adj_parent (v := ⟨⟨1, by omega⟩, fun _ => ⟨0, hd⟩⟩) (by simp)) Δ)
  · induction Δ, hΔ using Nat.le_induction with
    | base =>
      rw [show 2 - 1 = 1 from rfl, boundedTreewidth_one, card_daryVert, Fin.sum_univ_two,
        ENat.natCast_le_natCast]
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      omega
    | succ Δ hΔ ih =>
      exact subgraph_treewidth_lemma (fun a : Fin d => darySubtreeHom (d := d) (k := Δ) a)
        (fun _ _ _ h => (darySubtreeMap_eq h).2)
        (fun a b hab => Set.disjoint_left.2 fun _ ⟨_, hu⟩ ⟨_, hv⟩ =>
          hab (darySubtreeMap_eq (hu.trans hv.symm)).1)
        (fun _ => fullDaryTree_connected (by omega)) (fun _ => ih)

end FullDaryTree

end Cslib.SimpleGraph.TreeDecomposition
