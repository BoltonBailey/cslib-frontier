/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeBuild

/-!
# Deterministic Subtree-Splicing Construction Based on `Algorithm 4`

This file formalizes an **intermediate pure-model step toward `#5349`**: this formalization's
deterministic subtree-splicing construction based on `Algorithm 4`, lines 6–10 (`Rehash(u)`) under
caller-supplied validated seeds for the subconstant-redundancy dictionary tree of Tianxiao Li,
Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per
Key* ([LiLiangYuZhou2024, Section 5.5, Algorithm 4];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 31 and 34 / printed pp. 30 and
33).

The pre-splice invariant `PreSpliceValid`, the bundled postcondition `SplicePost`, and the factored
local-splice core `rehashSubtreeOfPre` are an **original** formalization construction supporting
direct post-insertion splicing (`rehashSubtreeInsert`) and post-deletion splicing
(`rehashSubtreeDelete` in `TreeModel.lean`). In particular, `rehashSubtreeOfPre` takes the spliced
subtree components from a whole-domain canonical build (`buildTreeFromSeeds`) under `seeds'` and,
when `2 ≤ ℓ₀`, rebuilds the `ℓ₀ - 1` strict ancestor nodes `(j, ancestorAt u₀)` (`1 ≤ j < ℓ₀`) to
reflect reassigned above-`ℓ₀` storage levels — implementation choices of this pure-model
construction that `Algorithm 4`'s pseudocode does not specify. The locality clauses of `SplicePost`
state equality of the returned `TreeState` components (`roots`, `inner`, `leaves`) outside
`InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path.

Randomized uniform seed sampling, failed-seed rejection, recursive `Algorithm 4` resampling,
expected-work bounds, and Word-RAM realization remain out of scope here and are tracked in `#5349`.

## Main definitions

* `TreeSchedule.TreeState.PreSpliceValid`: original pre-splice invariant on pre-splice state `st`
  and target post-update padded dictionary `d` at `(ℓ₀, u₀)`.
* `TreeSchedule.TreeState.SplicePost`: bundled postcondition (sentinel count, installed seeds,
  `WellFormedPadded`, and equality of returned `TreeState` root/inner/leaf components off
  `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path).
* `TreeSchedule.TreeState.rehashSubtreeOfPre`: deterministic subtree-splicing construction based on
  `Algorithm 4`, lines 6–10, from `PreSpliceValid`.
* `TreeSchedule.TreeState.rehashSubtreeInsert`: direct post-insertion subtree-splicing construction
  onto `Function.update d x (some v)` under seeds validated on `Insert.insert x (P.paddedDom d)`.

## Main results

* `TreeSchedule.TreeState.PreSpliceValid.of_singleKey_diff`: discharges the off-subtree,
  off-ancestor `PreSpliceValid` obligations when `(d', storeLvl')` agrees with `(d, storeLvl)` away
  from a single key routed through `(ℓ₀, u₀)`.
* `TreeSchedule.TreeState.rehashSubtreeOfPre_spec`,
  `TreeSchedule.TreeState.rehashSubtreeInsert_spec`: bundled `SplicePost` preservation and
  returned-state-component equality for `rehashSubtreeOfPre` and `rehashSubtreeInsert`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset
open scoped TreeSchedule TreeSchedule.SeedAssignment

namespace TreeSchedule.TreeState

variable {P : TreeSchedule}

/-- Pre-splice invariant connecting the **pre-splice** state `st` (with pre-splice seeds `st.seeds`,
after any prefix deletion above `ℓ₀`) and the **target post-update** padded dictionary `d` and
storage-level map `storeLvl` at splice root `(ℓ₀, u₀)`. It suffices for `rehashSubtreeOfPre` to
produce a `WellFormedPadded` state on `d` whenever replacement seeds `seeds'` agree with
`st.seeds` outside `InSubtree ℓ₀ u₀` and satisfy `seeds'.AllGoodSeeds (P.paddedDom d)`. -/
structure PreSpliceValid
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (d : P.PaddedDict) (storeLvl : Fin P.paddedUniv → ℕ)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀)) : Prop where
  /-- Every key in the target post-update domain `P.paddedDom d` has a valid storage level in
  `[1, P.depth]`. -/
  storeLvl_bounds : ∀ x ∈ P.paddedDom d, 1 ≤ storeLvl x ∧ storeLvl x ≤ P.depth
  /-- Every key outside the target post-update domain `P.paddedDom d` has storage level `0`. -/
  storeLvl_outside : ∀ x ∉ P.paddedDom d, storeLvl x = 0
  /-- Pre-splice subtree count on the target domain `P.paddedDom d` (routed under `st.seeds`):
  when `2 ≤ ℓ₀`, exactly `P.nLow ℓ₀` keys arriving at `(ℓ₀, u₀)` are stored at levels `≥ ℓ₀`. -/
  subtree_card : 2 ≤ ℓ₀ →
    ((st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun w => ℓ₀ ≤ storeLvl w).card =
      P.nLow ℓ₀
  /-- Pre-splice strict-ancestor inner-node count on the target domain `P.paddedDom d` (routed
  under `st.seeds`): each strict inner ancestor `(j, P.ancestorAt _ u₀)` (`2 ≤ j < ℓ₀`) holds
  exactly `P.tableCap j` keys stored at level `j`, preserving full capacity when rebuilt. -/
  inner_card_ancestors : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hjlt : j < ℓ₀),
    ((st.seeds.activeAt (P.paddedDom d) j (hjlt.le.trans hℓ₀) (P.ancestorAt hjlt.le u₀)).filter
      fun x => storeLvl x = j).card = P.tableCap j
  /-- On every node `(j, v)` outside `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path, the
  pre-splice state `st`'s stored-ID domain already matches `storeLvl = j` on `P.paddedDom d`. -/
  dom_eq_off : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) →
      st.nodeDom j hj1 hj v =
        ((st.seeds.activeAt (P.paddedDom d) j hj v).filter fun x => storeLvl x = j).image
          (st.seeds.idAt j hj1 hj)
  /-- On every off-subtree, off-ancestor node `(j, v)`, `st.nodeQuery` already returns the target
  `(quotAt, value)` payload for every key `x` with `d x = some vx` and `storeLvl x = j`. -/
  query_eq_off : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) →
      ∀ x vx, d x = some vx → st.seeds.nodeAt j hj x = v → storeLvl x = j →
        st.nodeQuery scheme j hj1 hj v (st.seeds.idAt j hj1 hj x) =
          some (st.seeds.quotAt j hj1 hj x, vx)
  /-- Every off-subtree, off-ancestor inner node `(j, v)` in pre-splice state `st` has full table
  domain cardinality `P.tableCap j`. -/
  inner_full_off : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) →
      (st.inner j hj2 hlt v).table.tableMeta.dom.card = P.tableCap j
  /-- On every off-subtree, off-ancestor node `(j, v)` (`2 ≤ j`), pre-splice state `st`'s waiting
  list domain already matches `storeLvl < j` on `P.paddedDom d`. -/
  wait_dom_eq_off : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) →
      (st.nodeWait j hj2 hj v).dom =
        ((st.seeds.activeAt (P.paddedDom d) j hj v).filter fun x => storeLvl x < j).image
          (st.seeds.idAt j (by omega) hj)
  /-- On every off-subtree, off-ancestor node `(j, v)` (`2 ≤ j`), pre-splice state `st`'s waiting
  list already maps every active key with `storeLvl x < j` to its parent-level ID. -/
  wait_lookup_eq_off : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) →
      ∀ x, x ∈ st.seeds.activeAt (P.paddedDom d) j hj v → storeLvl x < j →
        (st.nodeWait j hj2 hj v).lookup (st.seeds.idAt j (by omega) hj x) =
          some (st.seeds.idAt (j - 1) (by omega) (by omega) x)

/-- Bundled preservation and returned-state-component locality postcondition for splicing `st` into
`st'` at `(ℓ₀, u₀)` onto `d'` under validated seeds `seeds'`. Locality asserts equality of the
returned `TreeState` components (`roots`, `inner`, `leaves`) outside `InSubtree ℓ₀ u₀`; root and
inner nodes on `u₀`'s strict ancestor path (`1 ≤ ℓ < ℓ₀`) are excluded because rebuilding
`InSubtree ℓ₀ u₀` can permute which waiting-list keys sit above `ℓ₀` (and post-deletion splicing
also updates levels `1 .. ℓ₀ - 1`), requiring those strict ancestor nodes to be rebuilt. -/
structure SplicePost
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st st' : P.TreeState) (d' : P.PaddedDict)
    (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀)) (seeds' : P.SeedAssignment) : Prop where
  /-- Sentinel count is preserved across the splice. -/
  sentCount : st'.sentCount = st.sentCount
  /-- Returned state `st'` installs the supplied replacement seed assignment `seeds'`. -/
  seeds : st'.seeds = seeds'
  /-- Returned state `st'` is `WellFormedPadded` for the post-update padded dictionary `d'`. -/
  wellFormedPadded : ∃ storeLvl' : Fin P.paddedUniv → ℕ, st'.WellFormedPadded scheme d' storeLvl'
  /-- Equality of returned root components `st'.roots u₁ = st.roots u₁` for every root outside
  `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path (`1 < ℓ₀` excludes `u₀`'s root ancestor,
  which may be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_roots : ∀ (u₁ : Fin (P.numNodes 1)),
    ¬ P.InSubtree ℓ₀ u₀ 1 u₁ → (∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le u₀) →
      st'.roots u₁ = st.roots u₁
  /-- Equality of returned inner-node components `st'.inner ℓ _ _ w = st.inner ℓ _ _ w` for every
  inner node outside `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path (`ℓ < ℓ₀` excludes
  strict ancestors of `u₀`, which may be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_inner : ∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (w : Fin (P.numNodes ℓ)),
    ¬ P.InSubtree ℓ₀ u₀ ℓ w → (∀ hlt₀ : ℓ < ℓ₀, w ≠ P.ancestorAt hlt₀.le u₀) →
      st'.inner ℓ h2 hlt w = st.inner ℓ h2 hlt w
  /-- Equality of returned leaf components `st'.leaves w = st.leaves w` for every leaf outside
  `InSubtree ℓ₀ u₀` (leaves at `P.depth ≥ ℓ₀` are never strict ancestors of `u₀`). -/
  untouched_leaves : ∀ (w : Fin (P.numNodes P.depth)),
    ¬ P.InSubtree ℓ₀ u₀ P.depth w → st'.leaves w = st.leaves w

/-! ### Outside-subtree seed agreement helpers -/

section OutsideHelpers

variable {seeds seeds' : P.SeedAssignment} {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)}

private theorem one_le_of_not_inSubtree {ℓ : ℕ} {v : Fin (P.numNodes ℓ)}
    (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ ℓ v) : 1 ≤ ℓ₀ := by
  by_contra h
  obtain rfl : ℓ₀ = 0 := by omega
  exact hnot_sub ⟨Nat.zero_le ℓ, Subsingleton.elim _ u₀⟩

private theorem activeAt_eq_of_outside {S : Finset (Fin P.paddedUniv)}
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = seeds.seed j hj v)
    {j : ℕ} (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hnot : ¬ P.InSubtree ℓ₀ u₀ j v) :
    seeds'.activeAt S j hj v = seeds.activeAt S j hj v :=
  SeedAssignment.activeAt_congr_ancestors S hj v fun i hi =>
    houtside i (hi.le.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi.le hnot)

private theorem activeAt_rehash_root {S : Finset (Fin P.paddedUniv)} (hℓ₀ : ℓ₀ ≤ P.depth)
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = seeds.seed j hj v) :
    seeds'.activeAt S ℓ₀ hℓ₀ u₀ = seeds.activeAt S ℓ₀ hℓ₀ u₀ :=
  SeedAssignment.activeAt_congr_ancestors S hℓ₀ u₀ fun i hi =>
    houtside i (hi.le.trans hℓ₀) _ fun ⟨hge, _⟩ => by omega

private theorem levelCoordEquiv_eq_of_outside
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = seeds.seed j hj v)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    (hnot : ¬ P.InSubtree ℓ₀ u₀ j v) {x : Fin P.paddedUniv} (hnx : seeds'.nodeAt j hj x = v) :
    seeds'.levelCoordEquiv j hj1 hj x = seeds.levelCoordEquiv j hj1 hj x :=
  SeedAssignment.levelCoordEquiv_congr_ancestors hj1 hj v
    (fun i hi => houtside i (hi.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi hnot))
    x hnx

private theorem image_filter_outside_congr {S : Finset (Fin P.paddedUniv)}
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = seeds.seed j hj v)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    {p p' : Fin P.paddedUniv → Prop} [DecidablePred p] [DecidablePred p']
    (hnot : ¬ P.InSubtree ℓ₀ u₀ j v)
    (hp : ∀ x ∈ seeds'.activeAt S j hj v, p x ↔ p' x) :
    ((seeds.activeAt S j hj v).filter p).image (seeds.idAt j hj1 hj) =
      ((seeds'.activeAt S j hj v).filter p').image (seeds'.idAt j hj1 hj) := by
  rw [← activeAt_eq_of_outside houtside hj v hnot, filter_congr hp]
  exact image_congr fun x hx =>
    congrArg TreeSchedule.LevelCoord.id
      (levelCoordEquiv_eq_of_outside houtside hj1 hj v hnot
        (SeedAssignment.mem_activeAt_iff.mp (mem_filter.mp hx).1).2).symm

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}

private theorem query_eq_outside {hℓ₀ : ℓ₀ ≤ P.depth}
    (hpre : PreSpliceValid scheme st d storeLvl ℓ₀ hℓ₀ u₀)
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = st.seeds.seed j hj v)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    {x : Fin P.paddedUniv} {vx : Fin P.valBound} (hnot : ¬ P.InSubtree ℓ₀ u₀ j v)
    (hnot_anc : ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀)
    (hdx : d x = some vx) (hnx : seeds'.nodeAt j hj x = v) (hsl : storeLvl x = j) :
    st.nodeQuery scheme j hj1 hj v (seeds'.idAt j hj1 hj x) =
      some (seeds'.quotAt j hj1 hj x, vx) := by
  have hc := levelCoordEquiv_eq_of_outside houtside hj1 hj v hnot hnx
  have hnx_old : st.seeds.nodeAt j hj x = v := by
    rw [← st.seeds.levelCoordEquiv_node hj1 hj x, ← hc, seeds'.levelCoordEquiv_node hj1 hj x, hnx]
  simpa only [SeedAssignment.idAt, SeedAssignment.quotAt, hc] using
    hpre.query_eq_off j hj1 hj v hnot hnot_anc x vx hdx hnx_old hsl

private theorem wait_lookup_eq_outside {hℓ₀ : ℓ₀ ≤ P.depth}
    (hpre : PreSpliceValid scheme st d storeLvl ℓ₀ hℓ₀ u₀)
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = st.seeds.seed j hj v)
    {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) {x : Fin P.paddedUniv}
    (hnot : ¬ P.InSubtree ℓ₀ u₀ j v)
    (hnot_anc : ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀)
    (hx : x ∈ seeds'.activeAt (P.paddedDom d) j hj v) (hsl : storeLvl x < j) :
    (st.nodeWait j hj2 hj v).lookup (seeds'.idAt j (by omega) hj x) =
      some (seeds'.idAt (j - 1) (by omega) (by omega) x) := by
  have hnx := (SeedAssignment.mem_activeAt_iff.mp hx).2
  have hc := levelCoordEquiv_eq_of_outside houtside (by omega) hj v hnot hnx
  have hc_prev := levelCoordEquiv_eq_of_outside houtside (by omega) (by omega)
    (P.ancestorAt (by omega : j - 1 ≤ j) v)
    (P.not_inSubtree_ancestor_of_not_inSubtree (by omega) hnot)
    (by rw [← hnx, seeds'.ancestorAt_nodeAt])
  simpa only [SeedAssignment.idAt, hc, hc_prev] using
    hpre.wait_lookup_eq_off j hj2 hj v hnot hnot_anc x
      (activeAt_eq_of_outside houtside hj v hnot ▸ hx) hsl

end OutsideHelpers

/-! ### Storage-level assignment `rehashStoreLvlTwo` (`2 ≤ ℓ₀`) -/

section RehashTwo

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
  {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ P.depth} {u₀ : Fin (P.numNodes ℓ₀)}
  (hpre : PreSpliceValid scheme st d storeLvl ℓ₀ hℓ₀ u₀)
  {seeds' : P.SeedAssignment}
  (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = st.seeds.seed j hj v)
  (hgood' : seeds'.AllGoodSeeds (P.paddedDom d))

include h2₀ hpre houtside

private theorem card_wait_rehash_eq :
    let S := P.paddedDom d
    let A₀ := seeds'.activeAt S ℓ₀ hℓ₀ u₀
    let canonLvl := canonicalStoreLvl seeds' S hgood'
    (A₀.filter fun w => storeLvl w < ℓ₀).card = (A₀.filter fun w => canonLvl w < ℓ₀).card := by
  intro S A₀ canonLvl
  have hp1 := card_filter_add_card_filter_not (s := A₀) (p := fun w => storeLvl w < ℓ₀)
  have h1 : (A₀.filter fun w => ¬ storeLvl w < ℓ₀).card = P.nLow ℓ₀ := by
    dsimp only [A₀]
    rw [filter_congr fun _ _ => not_lt, activeAt_rehash_root hℓ₀ houtside]
    exact hpre.subtree_card h2₀
  have h2 : (A₀.filter fun w => canonLvl w < ℓ₀).card + P.nLow ℓ₀ = A₀.card :=
    (validStoreLvl_canonicalStoreLvl seeds' S hgood').card_filter_lt_add_nLow h2₀ hℓ₀ u₀
  omega

private noncomputable def rehashWaitEquiv :
    { w // w ∈ (seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter fun w => storeLvl w < ℓ₀ } ≃
    { w // w ∈ (seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter
      fun w => canonicalStoreLvl seeds' (P.paddedDom d) hgood' w < ℓ₀ } :=
  (((seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter
    fun w => storeLvl w < ℓ₀).orderIsoOfFin rfl).toEquiv.symm.trans
    (((seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter
      fun w => canonicalStoreLvl seeds' (P.paddedDom d) hgood' w < ℓ₀).orderIsoOfFin
      (card_wait_rehash_eq h2₀ hpre houtside hgood').symm).toEquiv

private noncomputable def rehashStoreLvlTwo : Fin P.paddedUniv → ℕ :=
  let S := P.paddedDom d
  let A₀ := seeds'.activeAt S ℓ₀ hℓ₀ u₀
  let canonLvl := canonicalStoreLvl seeds' S hgood'
  let φ := rehashWaitEquiv h2₀ hpre houtside hgood'
  fun x =>
    if hxA : x ∈ A₀ then
      if hlt_c : canonLvl x < ℓ₀ then
        storeLvl (φ.symm ⟨x, mem_filter.mpr ⟨hxA, hlt_c⟩⟩).val
      else canonLvl x
    else storeLvl x

private theorem rehashStoreLvlTwo_ge_iff
    {x : Fin P.paddedUniv} (hxA : x ∈ seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀)
    {j : ℕ} (hj : ℓ₀ ≤ j) :
    (rehashStoreLvlTwo h2₀ hpre houtside hgood' x = j ↔
      canonicalStoreLvl seeds' (P.paddedDom d) hgood' x = j) ∧
    (rehashStoreLvlTwo h2₀ hpre houtside hgood' x < j ↔
      canonicalStoreLvl seeds' (P.paddedDom d) hgood' x < j) := by
  dsimp only [rehashStoreLvlTwo]
  rw [dite_eq_left hxA]
  split_ifs with hlt_c
  · have := (mem_filter.mp ((rehashWaitEquiv h2₀ hpre houtside hgood').symm
      ⟨x, mem_filter.mpr ⟨hxA, hlt_c⟩⟩).property).2
    grind
  · exact ⟨Iff.rfl, Iff.rfl⟩

private theorem card_filter_rehashStoreLvlTwo_lt {j : ℕ} (hj_lt : j < ℓ₀) :
    let A₀ := seeds'.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀
    (A₀.filter fun x => rehashStoreLvlTwo h2₀ hpre houtside hgood' x = j).card =
      (A₀.filter fun y => storeLvl y = j).card := by
  intro A₀
  let φ := rehashWaitEquiv h2₀ hpre houtside hgood'
  have hlt_of {x} (hx : x ∈ A₀.filter fun x => rehashStoreLvlTwo h2₀ hpre houtside hgood' x = j) :
      canonicalStoreLvl seeds' (P.paddedDom d) hgood' x < ℓ₀ := by
    obtain ⟨hxA, hsl⟩ := mem_filter.mp hx
    dsimp only [rehashStoreLvlTwo] at hsl
    rw [dite_eq_left hxA] at hsl
    split_ifs at hsl <;> omega
  refine Finset.card_bij
    (fun x hx => (φ.symm ⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, hlt_of hx⟩⟩).val)
    (fun x hx => mem_filter.mpr ⟨(mem_filter.mp (φ.symm _).property).1, by
      have hsl := (mem_filter.mp hx).2
      dsimp only [rehashStoreLvlTwo] at hsl
      rwa [dite_eq_left (mem_filter.mp hx).1, dite_eq_left (hlt_of hx)] at hsl⟩)
    (fun _ _ _ _ heq => congrArg Subtype.val (φ.symm.injective (Subtype.ext heq)))
    fun y hy => ?_
  let yS : { w // w ∈ A₀.filter fun w => storeLvl w < ℓ₀ } :=
    ⟨y, mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.trans_lt hj_lt⟩⟩
  obtain ⟨hxA, hlt_c⟩ := mem_filter.mp (φ yS).property
  refine ⟨(φ yS).val, mem_filter.mpr ⟨hxA, ?_⟩, congrArg Subtype.val (φ.symm_apply_apply yS)⟩
  dsimp only [rehashStoreLvlTwo]
  rw [dite_eq_left hxA, dite_eq_left hlt_c, φ.symm_apply_apply]
  exact (mem_filter.mp hy).2

private theorem validStoreLvl_rehashStoreLvlTwo :
    ValidStoreLvl seeds' (P.paddedDom d) (rehashStoreLvlTwo h2₀ hpre houtside hgood') := by
  set S := P.paddedDom d
  set A₀ := seeds'.activeAt S ℓ₀ hℓ₀ u₀
  set storeLvl' := rehashStoreLvlTwo h2₀ hpre houtside hgood'
  have hvsl_can := validStoreLvl_canonicalStoreLvl seeds' S hgood'
  have hsub_eq {j} (hj : j ≤ P.depth) {u} (hsub : P.InSubtree ℓ₀ u₀ j u) :
      ((seeds'.activeAt S j hj u).filter (storeLvl' · = j)).card =
        ((seeds'.activeAt S j hj u).filter (canonicalStoreLvl seeds' S hgood' · = j)).card :=
    congrArg card (filter_congr fun x hx => (rehashStoreLvlTwo_ge_iff h2₀ hpre houtside hgood'
      (hsub.2 ▸ seeds'.activeAt_subset_ancestor hsub.1 hj u hx) hsub.1).1)
  have hout_card {j} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (u) (hsub : ¬ P.InSubtree ℓ₀ u₀ j u)
      (hna : ∀ hlt : j < ℓ₀, u ≠ P.ancestorAt hlt.le u₀) :
      ((seeds'.activeAt S j hj u).filter (storeLvl' · = j)).card =
        (st.nodeDom j hj1 hj u).card := by
    rw [hpre.dom_eq_off j hj1 hj u hsub hna,
      image_filter_outside_congr houtside hj1 hj u hsub (p' := (storeLvl' · = j)) fun x hx => by
        dsimp only [storeLvl', rehashStoreLvlTwo]
        rw [dite_eq_right fun hxA => seeds'.nodeAt_ne_of_off_subtree hℓ₀
          (SeedAssignment.mem_activeAt_iff.mp hxA).2 hj hsub hna
          (SeedAssignment.mem_activeAt_iff.mp hx).2],
      card_image_of_injOn ((seeds'.injOn_idAt_activeAt hgood' hj1 hj u).mono (filter_subset _ _))]
  exact
    { bounds := fun x hx => by
        dsimp only [storeLvl', rehashStoreLvlTwo]
        split_ifs with hxA hlt_c
        · exact hpre.storeLvl_bounds _ (SeedAssignment.mem_activeAt_iff.mp
            (mem_filter.mp ((rehashWaitEquiv h2₀ hpre houtside hgood').symm
              ⟨x, mem_filter.mpr ⟨hxA, hlt_c⟩⟩).property).1).1
        · exact hvsl_can.bounds x hx
        · exact hpre.storeLvl_bounds x hx
      outside := fun x hx => by
        dsimp only [storeLvl', rehashStoreLvlTwo]
        rw [dite_eq_right fun hm => hx (SeedAssignment.mem_activeAt_iff.mp hm).1]
        exact hpre.storeLvl_outside x hx
      inner_card := fun j h2 hlt u => by
        by_cases hsub : P.InSubtree ℓ₀ u₀ j u
        · exact (hsub_eq hlt.le hsub).trans (hvsl_can.inner_card j h2 hlt u)
        by_cases hanc : ∃ hj_lt : j < ℓ₀, u = P.ancestorAt hj_lt.le u₀
        · obtain ⟨hj_lt, rfl⟩ := hanc
          set B := seeds'.activeAt S j hlt.le (P.ancestorAt hj_lt.le u₀)
          have hsplit (f : Fin P.paddedUniv → ℕ) : (B.filter (f · = j)).card =
              ((B \ A₀).filter (f · = j)).card + (A₀.filter (f · = j)).card := by
            rw [← card_union_of_disjoint (disjoint_sdiff_self_left.mono (filter_subset _ _)
                (filter_subset _ _)), ← filter_union,
              sdiff_union_of_subset (seeds'.activeAt_subset_ancestor hj_lt.le hℓ₀ u₀)]
          rw [hsplit storeLvl', filter_congr (q := (storeLvl · = j)) fun x hx => by
                dsimp only [storeLvl', rehashStoreLvlTwo]
                rw [dite_eq_right (mem_sdiff.mp hx).2],
            card_filter_rehashStoreLvlTwo_lt h2₀ hpre houtside hgood' hj_lt, ← hsplit storeLvl,
            show B = st.seeds.activeAt S j hlt.le _ from
              activeAt_eq_of_outside houtside hlt.le _ hsub]
          exact hpre.inner_card_ancestors j h2 hj_lt
        · rw [hout_card (by omega) hlt.le u hsub (not_exists.mp hanc),
            nodeDom_inner st (by omega) h2 hlt hlt.le]
          exact hpre.inner_full_off j h2 hlt u hsub (not_exists.mp hanc)
      leaf_card := fun u => by
        by_cases hsub : P.InSubtree ℓ₀ u₀ P.depth u
        · exact (hsub_eq le_rfl hsub).trans (hvsl_can.leaf_card u)
        · rw [hout_card (Nat.one_le_of_lt P.two_le_depth) le_rfl u hsub (fun _ => by omega),
            nodeDom_depth]
          exact (st.leaves u).card_dom }

end RehashTwo

section RehashOfPre

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
  {ℓ₀ : ℕ} {hℓ₀ : ℓ₀ ≤ P.depth} {u₀ : Fin (P.numNodes ℓ₀)}
  (hpre : PreSpliceValid scheme st d storeLvl ℓ₀ hℓ₀ u₀)
  (seeds' : P.SeedAssignment)
  (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = st.seeds.seed j hj v)
  (hgood' : seeds'.AllGoodSeeds (P.paddedDom d))

/-- Intermediate pure-model step toward `#5349`: this formalization's deterministic subtree-splicing
construction based on `Algorithm 4`, lines 6–10, under caller-supplied validated seeds
([LiLiangYuZhou2024, Section 5.5], PDF pp. 31 and 34 / printed pp. 30 and 33). Given
`PreSpliceValid` at `(ℓ₀, u₀)` and replacement seeds `seeds'` agreeing with `st.seeds` outside
`InSubtree ℓ₀ u₀` and validated on `P.paddedDom d`, takes `InSubtree ℓ₀ u₀` components from a
whole-domain canonical `buildTreeFromSeeds` and, when `2 ≤ ℓ₀`, rebuilds the `ℓ₀ - 1` strict
ancestor nodes `(j, ancestorAt u₀)` (`1 ≤ j < ℓ₀`) — choices of this formalization that
`Algorithm 4`'s pseudocode does not specify — while returning identical `TreeState` components at
all other nodes. Uniform seed sampling, failed-seed rejection, and recursive resampling remain out
of scope (`#5349`). -/
noncomputable def rehashSubtreeOfPre : P.TreeState :=
  let st_canon := P.buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
  if _h0 : ℓ₀ = 0 then
    st_canon
  else if _h1 : ℓ₀ = 1 then
    { topSeed := st.topSeed
      roots := fun u₁ => if P.InSubtree ℓ₀ u₀ 1 u₁ then st_canon.roots u₁ else st.roots u₁
      inner := fun ℓ h2 hlt v =>
        if P.InSubtree ℓ₀ u₀ ℓ v then st_canon.inner ℓ h2 hlt v else st.inner ℓ h2 hlt v
      leaves := fun v => if P.InSubtree ℓ₀ u₀ P.depth v then st_canon.leaves v else st.leaves v
      sentCount := st.sentCount }
  else
    have h2₀ : 2 ≤ ℓ₀ := by omega
    have h1lt₀ : 1 < ℓ₀ := by omega
    let storeLvl' := rehashStoreLvlTwo h2₀ hpre houtside hgood'
    let hvsl' := validStoreLvl_rehashStoreLvlTwo h2₀ hpre houtside hgood'
    { topSeed := st.topSeed
      roots := fun u₁ =>
        if u₁ = P.ancestorAt h1lt₀.le u₀ then buildRootOfStoreLvl d seeds' storeLvl' u₁
        else st.roots u₁
      inner := fun ℓ h2 hlt v =>
        if P.InSubtree ℓ₀ u₀ ℓ v then st_canon.inner ℓ h2 hlt v
        else if hlt₀ : ℓ < ℓ₀ then
          if v = P.ancestorAt hlt₀.le u₀ then
            buildInnerOfStoreLvl d seeds' hgood' hvsl' ℓ h2 hlt v
          else st.inner ℓ h2 hlt v
        else st.inner ℓ h2 hlt v
      leaves := fun v => if P.InSubtree ℓ₀ u₀ P.depth v then st_canon.leaves v else st.leaves v
      sentCount := st.sentCount }

private theorem seeds_rehashSubtreeOfPre :
    (st.rehashSubtreeOfPre hpre seeds' houtside hgood').seeds = seeds' := by
  have hsc := P.seeds_buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
  dsimp only [rehashSubtreeOfPre]
  by_cases h0 : ℓ₀ = 0
  · rwa [dite_eq_left h0]
  rw [dite_eq_right h0]
  ext j hj v
  have hc := congrArg (·.seed j hj v) hsc
  have ho := houtside j hj v
  rcases (by omega : j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < P.depth) ∨ j = P.depth) with
    rfl | rfl | ⟨h2, hlt⟩ | rfl <;>
  by_cases h1 : ℓ₀ = 1 <;>
  simp (disch := omega) only [h1, ↓reduceDIte, seeds_zero, seeds_one, seeds_inner, seeds_depth]
    at hc ho ⊢ <;>
  (try split_ifs) <;>
  first | exact hc | exact (ho ‹_›).symm | exact (ho fun ⟨hg, _⟩ => by omega).symm | simp

private theorem rehashSubtreeOfPre_untouched_roots
    (u₁ : Fin (P.numNodes 1)) (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ 1 u₁)
    (hnot_anc : ∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le u₀) :
    (st.rehashSubtreeOfPre hpre seeds' houtside hgood').roots u₁ = st.roots u₁ := by
  have := one_le_of_not_inSubtree hnot_sub
  dsimp only [rehashSubtreeOfPre]
  rw [dite_eq_right (by omega)]
  split_ifs with h1 <;> exact ite_eq_right (by first | exact hnot_sub | exact hnot_anc (by omega))

private theorem rehashSubtreeOfPre_untouched_inner
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (v : Fin (P.numNodes ℓ))
    (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ ℓ v)
    (hnot_anc : ∀ hlt₀ : ℓ < ℓ₀, v ≠ P.ancestorAt hlt₀.le u₀) :
    (st.rehashSubtreeOfPre hpre seeds' houtside hgood').inner ℓ h2 hlt v =
      st.inner ℓ h2 hlt v := by
  have := one_le_of_not_inSubtree hnot_sub
  dsimp only [rehashSubtreeOfPre]
  rw [dite_eq_right (by omega)]
  split_ifs with h1
  · exact ite_eq_right hnot_sub
  · simp only [hnot_sub, ↓reduceIte]
    split_ifs with hlt0 heq <;> first | rfl | exact absurd heq (hnot_anc hlt0)

private theorem rehashSubtreeOfPre_untouched_leaves
    (v : Fin (P.numNodes P.depth)) (hnot_sub : ¬ P.InSubtree ℓ₀ u₀ P.depth v) :
    (st.rehashSubtreeOfPre hpre seeds' houtside hgood').leaves v = st.leaves v := by
  have := one_le_of_not_inSubtree hnot_sub
  dsimp only [rehashSubtreeOfPre]
  rw [dite_eq_right (by omega)]
  split_ifs <;> simp [hnot_sub]

private theorem rehashSubtreeOfPre_node_inSubtree (h1₀ : 1 ≤ ℓ₀) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hsub : P.InSubtree ℓ₀ u₀ j v) :
    let st' := st.rehashSubtreeOfPre hpre seeds' houtside hgood'
    let st_c := P.buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
    st'.nodeDom j hj1 hj v = st_c.nodeDom j hj1 hj v ∧
    (∀ scheme' k, st'.nodeQuery scheme' j hj1 hj v k = st_c.nodeQuery scheme' j hj1 hj v k) ∧
    (∀ hj2 : 2 ≤ j, st'.nodeWait j hj2 hj v = st_c.nodeWait j hj2 hj v) :=
  node_congr (st.rehashSubtreeOfPre hpre seeds' houtside hgood')
    (P.buildTreeFromSeeds scheme d st.sentCount seeds' hgood') hj1 hj v
    (fun h => by
      subst h
      obtain rfl : ℓ₀ = 1 := le_antisymm hsub.1 h1₀
      simp [rehashSubtreeOfPre, hsub])
    (fun _ _ => by
      dsimp only [rehashSubtreeOfPre]
      rw [dite_eq_right (by omega)]
      split_ifs <;> simp [hsub])
    (fun h => by
      subst h
      dsimp only [rehashSubtreeOfPre]
      rw [dite_eq_right (by omega)]
      split_ifs <;> simp [hsub])

private theorem rehashSubtreeOfPre_node_outside {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.depth)
    (v : Fin (P.numNodes j)) (hns : ¬ P.InSubtree ℓ₀ u₀ j v)
    (hna : ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀) :
    let st' := st.rehashSubtreeOfPre hpre seeds' houtside hgood'
    st'.nodeDom j hj1 hj v = st.nodeDom j hj1 hj v ∧
    (∀ scheme' k, st'.nodeQuery scheme' j hj1 hj v k = st.nodeQuery scheme' j hj1 hj v k) ∧
    (∀ hj2 : 2 ≤ j, st'.nodeWait j hj2 hj v = st.nodeWait j hj2 hj v) :=
  node_congr (st.rehashSubtreeOfPre hpre seeds' houtside hgood') st hj1 hj v
    (fun h => by
      subst h
      exact st.rehashSubtreeOfPre_untouched_roots hpre seeds' houtside hgood' v hns hna)
    (fun hj2 hlt => st.rehashSubtreeOfPre_untouched_inner hpre seeds' houtside hgood'
      hj2 hlt v hns hna)
    (fun h => by
      subst h
      exact st.rehashSubtreeOfPre_untouched_leaves hpre seeds' houtside hgood' v hns)

private theorem wellFormedPadded_rehash_pos {storeLvl' : Fin P.paddedUniv → ℕ}
    (h1₀ : 1 ≤ ℓ₀)
    (hbounds : ∀ x ∈ P.paddedDom d, 1 ≤ storeLvl' x ∧ storeLvl' x ≤ P.depth)
    (hstore_out : ∀ x, x ∉ P.paddedDom d → storeLvl' x = 0)
    (hsub_iff : ∀ {j : ℕ} (hj : j ≤ P.depth) {v : Fin (P.numNodes j)}, P.InSubtree ℓ₀ u₀ j v →
      ∀ x ∈ seeds'.activeAt (P.paddedDom d) j hj v,
        (storeLvl' x = j ↔ canonicalStoreLvl seeds' (P.paddedDom d) hgood' x = j) ∧
        (storeLvl' x < j ↔ canonicalStoreLvl seeds' (P.paddedDom d) hgood' x < j))
    (hout_eq : ∀ {j : ℕ} (hj : j ≤ P.depth) {v : Fin (P.numNodes j)},
      ¬ P.InSubtree ℓ₀ u₀ j v → (∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀) →
      ∀ x ∈ seeds'.activeAt (P.paddedDom d) j hj v, storeLvl' x = storeLvl x)
    (hanc : ∀ (h1lt : 1 < ℓ₀), ∃ hvsl' : ValidStoreLvl seeds' (P.paddedDom d) storeLvl',
      (st.rehashSubtreeOfPre hpre seeds' houtside hgood').roots (P.ancestorAt h1lt.le u₀) =
        buildRootOfStoreLvl d seeds' storeLvl' (P.ancestorAt h1lt.le u₀) ∧
      ∀ {j : ℕ} (hj2 : 2 ≤ j) (hlt : j < ℓ₀) (hjd : j < P.depth),
        (st.rehashSubtreeOfPre hpre seeds' houtside hgood').inner j hj2 hjd
            (P.ancestorAt hlt.le u₀) =
          buildInnerOfStoreLvl d seeds' hgood' hvsl' j hj2 hjd (P.ancestorAt hlt.le u₀)) :
    (st.rehashSubtreeOfPre hpre seeds' houtside hgood').WellFormedPadded scheme d storeLvl' := by
  have hwf_c := P.wellFormedPadded_buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
  have hsc := P.seeds_buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
  have hsf := st.seeds_rehashSubtreeOfPre hpre seeds' houtside hgood'
  have hIn {j} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v) (hsub : P.InSubtree ℓ₀ u₀ j v) :=
    st.rehashSubtreeOfPre_node_inSubtree hpre seeds' houtside hgood' h1₀ hj1 hj v hsub
  have hOut {j} (hj1 : 1 ≤ j) (hj : j ≤ P.depth) (v) (hns : ¬ P.InSubtree ℓ₀ u₀ j v)
      (hna : ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀) :=
    st.rehashSubtreeOfPre_node_outside hpre seeds' houtside hgood' hj1 hj v hns hna
  have tri {j : ℕ} (v : Fin (P.numNodes j)) : P.InSubtree ℓ₀ u₀ j v ∨
      (∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀) ∨
      (¬ P.InSubtree ℓ₀ u₀ j v ∧ ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀) := by grind
  exact
    { goodSeeds := by rwa [hsf]
      storeLvl_bounds := hbounds, storeLvl_outside := hstore_out
      dom_eq := fun j hj1 hj v => by
        rw [hsf]
        rcases tri v with hsub | ⟨hlt, rfl⟩ | ⟨hsub, hna⟩
        · rw [(hIn hj1 hj v hsub).1, hwf_c.dom_eq j hj1 hj v, hsc]
          exact congrArg _ (filter_congr fun x hx => (hsub_iff hj hsub x hx).1.symm)
        · obtain ⟨hvsl', hrt, hin⟩ := hanc (by omega)
          rcases eq_or_ne j 1 with rfl | hj1'
          · rw [nodeDom_one, hrt, dom_buildRootOfStoreLvl d seeds' hgood' hvsl']
          · rw [nodeDom_inner _ hj1 (by omega) (hlt.trans_le hℓ₀), hin (by omega) hlt _,
              dom_buildInnerOfStoreLvl]
        · rw [(hOut hj1 hj v hsub hna).1, hpre.dom_eq_off j hj1 hj v hsub hna]
          exact image_filter_outside_congr houtside hj1 hj v hsub fun x hx => by
            rw [hout_eq hj hsub hna x hx]
      query_eq_of_storeLvl := fun j hj1 hj v x vx hdx hnx hsl => by
        rw [hsf] at hnx ⊢
        have hx_act : x ∈ seeds'.activeAt (P.paddedDom d) j hj v :=
          SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdx], hnx⟩
        rcases tri v with hsub | ⟨hlt, rfl⟩ | ⟨hsub, hna⟩
        · rw [(hIn hj1 hj v hsub).2.1]
          simpa only [hsc] using hwf_c.query_eq_of_storeLvl j hj1 hj v x vx hdx (by rwa [hsc])
            ((hsub_iff hj hsub x hx_act).1.mp hsl)
        · obtain ⟨hvsl', hrt, hin⟩ := hanc (by omega)
          rcases eq_or_ne j 1 with rfl | hj1'
          · exact (nodeQuery_one ..).trans
              (hrt ▸ query_buildRootOfStoreLvl hgood' hvsl' _ hdx hnx hsl)
          · rw [nodeQuery_inner _ _ hj1 (by omega) (hlt.trans_le hℓ₀), hin (by omega) hlt _]
            exact query_buildInnerOfStoreLvl hgood' hvsl' hj1 (by omega) _ _ hdx hnx hsl
        · rw [(hOut hj1 hj v hsub hna).2.1]
          exact query_eq_outside hpre houtside hj1 hj v hsub hna hdx hnx
            (hout_eq hj hsub hna x hx_act ▸ hsl)
      inner_full := fun j hj2 hlt v => by
        rcases tri v with hsub | ⟨hlt0, rfl⟩ | ⟨hsub, hna⟩
        · rw [← nodeDom_inner _ (by omega) hj2 hlt hlt.le, (hIn (by omega) hlt.le v hsub).1,
            nodeDom_inner _ (by omega) hj2 hlt hlt.le]
          exact hwf_c.inner_full j hj2 hlt v
        · obtain ⟨_, _, hin⟩ := hanc (by omega)
          exact (congrArg (·.table.tableMeta.dom.card) (hin hj2 hlt0 hlt)).trans
            (card_dom_buildInnerOfStoreLvl ..)
        · rw [st.rehashSubtreeOfPre_untouched_inner hpre seeds' houtside hgood' hj2 hlt v hsub hna]
          exact hpre.inner_full_off j hj2 hlt v hsub hna
      wait_dom_eq := fun j hj2 hj v => by
        rw [hsf]
        rcases tri v with hsub | ⟨hlt, rfl⟩ | ⟨hsub, hna⟩
        · rw [(hIn (by omega) hj v hsub).2.2 hj2, hwf_c.wait_dom_eq j hj2 hj v, hsc]
          exact congrArg _ (filter_congr fun x hx => (hsub_iff hj hsub x hx).2.symm)
        · obtain ⟨_, _, hin⟩ := hanc (by omega)
          rw [nodeWait_inner _ hj2 (hlt.trans_le hℓ₀), hin hj2 hlt _, wait_dom_buildInnerOfStoreLvl]
        · rw [(hOut (by omega) hj v hsub hna).2.2 hj2, hpre.wait_dom_eq_off j hj2 hj v hsub hna]
          exact image_filter_outside_congr houtside (by omega) hj v hsub fun x hx => by
            rw [hout_eq hj hsub hna x hx]
      wait_lookup_eq := fun j hj2 hj v x hx hsl => by
        rw [hsf] at hx ⊢
        rcases tri v with hsub | ⟨hlt, rfl⟩ | ⟨hsub, hna⟩
        · rw [(hIn (by omega) hj v hsub).2.2 hj2]
          simpa only [hsc] using hwf_c.wait_lookup_eq j hj2 hj v x (by rwa [hsc])
            ((hsub_iff hj hsub x hx).2.mp hsl)
        · obtain ⟨hvsl', _, hin⟩ := hanc (by omega)
          rw [nodeWait_inner _ hj2 (hlt.trans_le hℓ₀), hin hj2 hlt _]
          exact wait_lookup_buildInnerOfStoreLvl hgood' hvsl' hj2 (hlt.trans_le hℓ₀) _ hx hsl
        · rw [(hOut (by omega) hj v hsub hna).2.2 hj2]
          exact wait_lookup_eq_outside hpre houtside hj2 hj v hsub hna hx
            (hout_eq hj hsub hna x hx ▸ hsl) }

/-- Intermediate pure-model specification step toward `#5349`: `rehashSubtreeOfPre` satisfies the
bundled `SplicePost` contract on `d`, establishing `WellFormedPadded` preservation and equality of
returned `TreeState` components outside `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path. -/
theorem rehashSubtreeOfPre_spec :
    SplicePost scheme st (st.rehashSubtreeOfPre hpre seeds' houtside hgood') d ℓ₀ u₀ seeds' := by
  refine
    { sentCount := by
        dsimp only [rehashSubtreeOfPre]
        split_ifs <;> simp
      seeds := st.seeds_rehashSubtreeOfPre hpre seeds' houtside hgood'
      wellFormedPadded := ?_
      untouched_roots := st.rehashSubtreeOfPre_untouched_roots hpre seeds' houtside hgood'
      untouched_inner := st.rehashSubtreeOfPre_untouched_inner hpre seeds' houtside hgood'
      untouched_leaves := st.rehashSubtreeOfPre_untouched_leaves hpre seeds' houtside hgood' }
  have hwf_c := P.wellFormedPadded_buildTreeFromSeeds scheme d st.sentCount seeds' hgood'
  by_cases h0 : ℓ₀ = 0
  · refine ⟨canonicalStoreLvl seeds' (P.paddedDom d) hgood', ?_⟩
    dsimp only [rehashSubtreeOfPre]
    rwa [dite_eq_left h0]
  by_cases h1 : ℓ₀ = 1
  · subst h1
    let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    refine ⟨fun x => if seeds'.nodeAt 1 h1d x = u₀ then
        canonicalStoreLvl seeds' (P.paddedDom d) hgood' x else storeLvl x,
      st.wellFormedPadded_rehash_pos hpre seeds' houtside hgood' le_rfl
        (fun x hx => by
          split_ifs
          · exact hwf_c.storeLvl_bounds x hx
          · exact hpre.storeLvl_bounds x hx)
        (fun x hx => by
          split_ifs
          · exact hwf_c.storeLvl_outside x hx
          · exact hpre.storeLvl_outside x hx)
        (fun {j} hj {v} ⟨h1j, hanc⟩ x hx => by
          simp [← seeds'.ancestorAt_nodeAt h1j hj x,
            (SeedAssignment.mem_activeAt_iff.mp hx).2, hanc])
        (fun {j} hj {v} hsub hanc x hx => ite_eq_right fun h =>
          seeds'.nodeAt_ne_of_off_subtree hℓ₀ h hj hsub hanc
            (SeedAssignment.mem_activeAt_iff.mp hx).2)
        (fun hlt => absurd hlt (Nat.lt_irrefl 1))⟩
  · have h2₀ : 2 ≤ ℓ₀ := by omega
    have hvsl' := validStoreLvl_rehashStoreLvlTwo h2₀ hpre houtside hgood'
    refine ⟨rehashStoreLvlTwo h2₀ hpre houtside hgood',
      st.wellFormedPadded_rehash_pos hpre seeds' houtside hgood' (by omega)
        hvsl'.bounds hvsl'.outside
        (fun {j} hj {v} ⟨h0j, hanc⟩ x hx => rehashStoreLvlTwo_ge_iff h2₀ hpre houtside hgood'
          (hanc ▸ seeds'.activeAt_subset_ancestor h0j hj v hx) h0j)
        (fun {j} hj {v} hsub hanc x hx => dite_eq_right fun hxA =>
          seeds'.nodeAt_ne_of_off_subtree hℓ₀ (SeedAssignment.mem_activeAt_iff.mp hxA).2 hj hsub
            hanc (SeedAssignment.mem_activeAt_iff.mp hx).2)
        (fun _ => ⟨hvsl', by simp [rehashSubtreeOfPre, h0, h1], fun {j} hj2 hlt hjd => by
          have hns : ¬ P.InSubtree ℓ₀ u₀ j (P.ancestorAt hlt.le u₀) := fun ⟨hg, _⟩ => by omega
          simp [rehashSubtreeOfPre, h0, h1, hns, hlt]⟩)⟩

end RehashOfPre

/-- Build `PreSpliceValid` on `(st, d', storeLvl')` from `st.WellFormedPadded scheme d storeLvl`
when `(d', storeLvl')` agrees with `(d, storeLvl)` away from a single key `q` routed through
`(ℓ₀, u₀)`. -/
theorem PreSpliceValid.of_singleKey_diff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d d' : P.PaddedDict} {storeLvl storeLvl' : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {q : Fin P.paddedUniv} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ q = u₀)
    (hd_eq : ∀ y, y ≠ q → d' y = d y)
    (hsl_eq : ∀ y, y ≠ q → storeLvl' y = storeLvl y)
    (hq_bounds : q ∈ P.paddedDom d' → 1 ≤ storeLvl' q ∧ storeLvl' q ≤ P.depth)
    (hq_outside : q ∉ P.paddedDom d' → storeLvl' q = 0)
    (hsub : 2 ≤ ℓ₀ →
      ((st.seeds.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).filter fun w => ℓ₀ ≤ storeLvl' w).card =
        P.nLow ℓ₀)
    (hanc_inner : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hjlt : j < ℓ₀),
      ((st.seeds.activeAt (P.paddedDom d') j (hjlt.le.trans hℓ₀) (P.ancestorAt hjlt.le u₀)).filter
        fun x => storeLvl' x = j).card = P.tableCap j) :
    PreSpliceValid scheme st d' storeLvl' ℓ₀ hℓ₀ u₀ := by
  have hdiff : ∀ y, (y ∈ P.paddedDom d' ↔ y ∈ P.paddedDom d) ∨ st.seeds.nodeAt ℓ₀ hℓ₀ y = u₀ :=
    fun y => (eq_or_ne y q).elim (fun h => Or.inr (h ▸ hu₀)) fun hyq =>
      Or.inl (by simp only [P.mem_paddedDom_iff, hd_eq y hyq])
  have hne_q {j : ℕ} (hj : j ≤ P.depth) {w : Fin (P.numNodes j)}
      (hsub_w : ¬ P.InSubtree ℓ₀ u₀ j w) (hanc : ∀ hlt0 : j < ℓ₀, w ≠ P.ancestorAt hlt0.le u₀)
      {y : Fin P.paddedUniv} (hny : st.seeds.nodeAt j hj y = w) : y ≠ q :=
    fun h => st.seeds.nodeAt_ne_of_off_subtree hℓ₀ hu₀ hj hsub_w hanc (h ▸ hny)
  have hfilt_off {j : ℕ} (hj : j ≤ P.depth) (w : Fin (P.numNodes j))
      (hsub_w : ¬ P.InSubtree ℓ₀ u₀ j w) (hanc : ∀ hlt0 : j < ℓ₀, w ≠ P.ancestorAt hlt0.le u₀)
      (p : ℕ → Prop) [DecidablePred p] :
      ((st.seeds.activeAt (P.paddedDom d') j hj w).filter (p ∘ storeLvl')) =
        (st.seeds.activeAt (P.paddedDom d) j hj w).filter (p ∘ storeLvl) := by
    rw [st.seeds.activeAt_eq_of_off_subtree_diff hℓ₀ hdiff hj w hsub_w hanc]
    exact filter_congr fun y hy => by
      simp only [Function.comp,
        hsl_eq y (hne_q hj hsub_w hanc (SeedAssignment.mem_activeAt_iff.mp hy).2)]
  exact
    { storeLvl_bounds := fun y hy => (eq_or_ne y q).elim (fun h => h ▸ hq_bounds (h ▸ hy))
        fun hyq => hsl_eq y hyq ▸
          hwf.storeLvl_bounds y (by simpa only [P.mem_paddedDom_iff, hd_eq y hyq] using hy)
      storeLvl_outside := fun y hy => (eq_or_ne y q).elim (fun h => h ▸ hq_outside (h ▸ hy))
        fun hyq => hsl_eq y hyq ▸
          hwf.storeLvl_outside y (by simpa only [P.mem_paddedDom_iff, hd_eq y hyq] using hy)
      subtree_card := hsub, inner_card_ancestors := hanc_inner
      dom_eq_off := fun j hj1 hj w hsub_w hanc =>
        (hfilt_off hj w hsub_w hanc (· = j)).symm ▸ hwf.dom_eq j hj1 hj w
      query_eq_off := fun j hj1 hj w hsub_w hanc y vy hdy hny hsly =>
        let hyq := hne_q hj hsub_w hanc hny
        hwf.query_eq_of_storeLvl j hj1 hj w y vy (hd_eq y hyq ▸ hdy) hny (hsl_eq y hyq ▸ hsly)
      inner_full_off := fun j hj2 hlt w _ _ => hwf.inner_full j hj2 hlt w
      wait_dom_eq_off := fun j hj2 hj w hsub_w hanc =>
        (hfilt_off hj w hsub_w hanc (· < j)).symm ▸ hwf.wait_dom_eq j hj2 hj w
      wait_lookup_eq_off := fun j hj2 hj w hsub_w hanc y hy hsly =>
        have hy' := st.seeds.activeAt_eq_of_off_subtree_diff hℓ₀ hdiff hj w hsub_w hanc ▸ hy
        hwf.wait_lookup_eq j hj2 hj w y hy'
          (hsl_eq y (hne_q hj hsub_w hanc (SeedAssignment.mem_activeAt_iff.mp hy').2) ▸ hsly) }

private theorem PreSpliceValid.of_insertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {x : Fin P.paddedUniv} (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ x = u₀) :
    PreSpliceValid scheme st (Function.update d x (some v)) (Function.update storeLvl x 1)
      ℓ₀ hℓ₀ u₀ := by
  have hfilt_ge2 {j : ℕ} (hj : j ≤ P.depth) (w : Fin (P.numNodes j))
      (p : ℕ → Prop) [DecidablePred p] (hp1 : ¬ p 1) :
      ((st.seeds.activeAt (P.paddedDom (Function.update d x (some v))) j hj w).filter
        fun y => p (Function.update storeLvl x 1 y)) =
        (st.seeds.activeAt (P.paddedDom d) j hj w).filter fun y => p (storeLvl y) := by
    ext y
    simp only [mem_filter, SeedAssignment.mem_activeAt_iff, P.paddedDom_update_some]
    grind
  exact PreSpliceValid.of_singleKey_diff hwf hℓ₀ hu₀
    (fun _ hy => Function.update_of_ne hy _ d) (fun _ hy => Function.update_of_ne hy _ storeLvl)
    (fun _ => by grind) (fun _ => by grind)
    (fun h2₀ => (congrArg card (hfilt_ge2 hℓ₀ u₀ (ℓ₀ ≤ ·) (by omega))).trans
      (subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀))
    (fun j h2 hjlt => (congrArg card (hfilt_ge2 (hjlt.le.trans hℓ₀) _ (· = j) (by omega))).trans
      ((ValidStoreLvl.of_wellFormedPadded hwf).inner_card j h2 (hjlt.trans_le hℓ₀) _))

section RehashInsert

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
  (hwf : st.WellFormedPadded scheme d storeLvl)
  (x : Fin P.paddedUniv) (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
  {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
  (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ x = u₀)
  (seeds' : P.SeedAssignment)
  (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
  (hgood' : seeds'.AllGoodSeeds (Insert.insert x (P.paddedDom d)))

/-- Intermediate pure-model step toward `#5349`: this formalization's post-insertion
subtree-splicing construction based on `Algorithm 4`, lines 6–10 ([LiLiangYuZhou2024, Section 5.5],
PDF pp. 31 and 34 / printed pp. 30 and 33). Delegates to `rehashSubtreeOfPre` onto
`Function.update d x (some v)` under replacement seeds `seeds'` validated solely on
`Insert.insert x (P.paddedDom d)` (taking `InSubtree ℓ₀ u₀` components from a whole-domain canonical
build and rebuilding the `ℓ₀ - 1` strict ancestor nodes when `2 ≤ ℓ₀`). Uniform seed sampling,
failed-seed rejection, and recursive resampling remain out of scope (`#5349`). -/
noncomputable def rehashSubtreeInsert : P.TreeState :=
  st.rehashSubtreeOfPre (PreSpliceValid.of_insertFresh hwf hx_fresh v hℓ₀ hu₀) seeds' houtside
    ((P.paddedDom_update_some d x v).symm ▸ hgood')

/-- Intermediate pure-model specification step toward `#5349`: `rehashSubtreeInsert` satisfies
`SplicePost` on `Function.update d x (some v)` (preservation and returned-state-component equality
off `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path). -/
theorem rehashSubtreeInsert_spec :
    SplicePost scheme st
      (st.rehashSubtreeInsert hwf x hx_fresh v hℓ₀ u₀ hu₀ seeds' houtside hgood')
      (Function.update d x (some v)) ℓ₀ u₀ seeds' :=
  st.rehashSubtreeOfPre_spec _ seeds' houtside _

end RehashInsert

end TreeSchedule.TreeState

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
