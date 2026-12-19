/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Motions

/-!
# Depth and ancestor navigation along forest paths

Provides basic path-indexing helpers on `Cslib.Polyhedra.Hirsch.Forest` used throughout the layer
propagation and module-row stages of [OpenAI2026Hirsch]. Defines node depth `Forest.depth` and
the `k`-th ancestor `Forest.node`, establishes their recursive step identities, and bounds
`tree.depth i + 1` by the cardinality of `I`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.depth`: length of `tree.path i`.
* `Cslib.Polyhedra.Hirsch.Forest.node`: `k`-th node along `tree.path i` (`0` gives `i`, `k + 1`
  gives the parent at step `k`).

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.node_next`: `tree.node i (k + 1)` equals `(tree.path i)[k].1` for
  `k < tree.depth i`.
* `Cslib.Polyhedra.Hirsch.Forest.depth_node`: `tree.depth (tree.node i k) = tree.depth i - k` for
  `k ≤ tree.depth i`.
* `Cslib.Polyhedra.Hirsch.Forest.step_node`: unfolds `tree.path (tree.node i k)` into the single
  edge to `tree.node i (k + 1)` followed by its remaining path.
* `Cslib.Polyhedra.Hirsch.Forest.depth_card`: for finite `I`, `tree.depth i + 1 ≤ Fintype.card I`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Route` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

variable {I A : Type*} {h : ℕ} (tree : Forest I A h)

/-- Length of the rootward path `tree.path i` starting from node `i`. -/
def depth (i : I) := (tree.path i).length

/-- The `k`-th node along `tree.path i`, returning `i` for `k = 0` and `(tree.path i)[k - 1].1`
when `1 ≤ k ≤ tree.depth i` (defaulting to `i` past the root). -/
def node (i : I) : ℕ → I
  | 0 => i
  | k + 1 => ((tree.path i)[k]?).elim i Prod.fst

/-- For `k < tree.depth i`, `tree.node i (k + 1)` is the parent node `(tree.path i)[k].1`. -/
theorem node_next (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.node i (k + 1) = (tree.path i)[k].1 := by
  rw [node, List.getElem?_eq_getElem hk]
  rfl

/-- For `k ≤ tree.depth i`, the path from `tree.node i k` is `(tree.path i).drop k`. -/
private theorem path_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.path (tree.node i k) = (tree.path i).drop k := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    have ht := ih (by omega)
    have hl : k < (tree.path i).length := hk
    rw [List.drop_eq_getElem_cons hl] at ht
    rw [node_next tree i hk]
    exact tree.proper _ _ (tree.path i)[k].2 _ ht

/-- For `k ≤ tree.depth i`, stepping `k` ancestors reduces depth by `k`. -/
theorem depth_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.depth (tree.node i k) = tree.depth i - k := by simp [depth, path_node tree i hk]

/-- For `k < tree.depth i`, the path from `tree.node i k` starts with the edge to
`tree.node i (k + 1)` labeled `(tree.path i)[k].2`. -/
theorem step_node (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.path (tree.node i k) = (tree.node i (k + 1), (tree.path i)[k].2) ::
      tree.path (tree.node i (k + 1)) := by
  rw [path_node tree i hk.le, path_node tree i hk, node_next tree i hk]
  exact List.drop_eq_getElem_cons hk

/-- Steps along `tree.path i` visit distinct nodes, so `tree.depth i + 1 ≤ Fintype.card I`. -/
theorem depth_card [Fintype I] (i : I) : tree.depth i + 1 ≤ Fintype.card I := by
  let f := fun k : Fin (tree.depth i + 1) => tree.node i k.val
  have hi : Function.Injective f := by
    intro a b he
    have hh := congrArg tree.depth he
    unfold f at hh
    rw [depth_node tree i (by omega), depth_node tree i (by omega)] at hh
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hi

end Cslib.Polyhedra.Hirsch.Forest
