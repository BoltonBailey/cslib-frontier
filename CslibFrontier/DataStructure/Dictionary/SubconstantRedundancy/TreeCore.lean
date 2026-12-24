/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
import CslibFrontier.Tactic.WramOmega

/-!
# Multi-Level Dictionary Tree State, Section 5.6 Metadata, and Subtree Capacity Laws

This file defines the pure multi-level state `TreeState`, uniform node accessors, Section 5.6 DFS
subtree metadata extraction, the `WellFormedPadded` / `WellFormed` representation invariants, and
exact subtree/waiting-list/root capacity laws for the subconstant-redundancy dictionary tree of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Sections 5.2 and 5.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 27–30 and 35–36 /
printed pp. 26–29 and 34–35).

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.takeFinset`: canonical `m`-element prefix
  subset of a `Finset` in `LinearOrder`.
* `LeafNode.dom`, `LeafNode.query`, `LeafNode.ofFinset`, `LeafNode.overwrite`, `LeafNode.replace`:
  typed `(quot, val)` interface over `Minimap.FixedEncoded`.
* `TreeSchedule.TreeState`: multi-level forest state with Section 5.6 `dfsSubtreeMeta` projection.
* `TreeSchedule.TreeState.WellFormedPadded`, `TreeSchedule.TreeState.WellFormed`: multi-level seed,
  capacity, storage-level partition, and waiting-list invariants.
* `TreeSchedule.ValidStoreLvl`: per-key storage-level partition validity across leaf and inner
  node capacities.

## Main results

* `TreeSchedule.TreeState.mem_dfsSubtreeMeta_iff`,
  `TreeSchedule.TreeState.length_dfsSubtreeMeta`: exact descendant coverage (`InSubtree ℓ u`) and
  subtree node count (`∑ j ∈ Icc ℓ depth, numNodes j / numNodes ℓ`) of `dfsSubtreeMeta`.
* `TreeSchedule.ValidStoreLvl.card_filter_lt_add_nLow`,
  `TreeSchedule.ValidStoreLvl.card_filter_eq_one_add`: semantic cardinality characterizations
  partitioning `activeAt ℓ u` (`2 ≤ ℓ`) into above-`ℓ` vs. `nLow ℓ` subtree-stored keys and
  `activeAt 1 u₁` into level-1 vs. child-subtree keys.
* `TreeSchedule.TreeState.subtree_stored_card_eq_nLow`: every level-`ℓ` (`2 ≤ ℓ ≤ depth`) subtree
  stores `nLow ℓ` keys in total.
* `TreeSchedule.TreeState.card_nodeWait_dom_eq`, `TreeSchedule.TreeState.card_root_dom_add_eq`,
  `TreeSchedule.TreeState.rootKeyCount_le_rootValPoolCap`: exact waiting-list and root-pool
  capacity conservation laws.
* `TreeSchedule.TreeState.WellFormedPadded.exists_active_of_waitLookup_some`,
  `TreeSchedule.TreeState.WellFormedPadded.exists_active_of_nodeQuery_some`: active-key
  inversion lemmas for waiting-list and node-query hits.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

open scoped StorageTable TreeSchedule TreeSchedule.SeedAssignment

/-- Canonical `m`-element prefix subset of `A : Finset α` when `m ≤ #A`. -/
noncomputable def takeFinset {α : Type*} [LinearOrder α] (A : Finset α) (m : ℕ) (hm : m ≤ #A) :
    Finset α :=
  (Finset.range m).attach.map
    ⟨fun (i : { x : ℕ // x ∈ Finset.range m }) =>
        (A.orderEmbOfFin rfl) ⟨i.val, (Finset.mem_range.mp i.property).trans_le hm⟩,
      fun _ _ h => Subtype.ext (congrArg Fin.val ((A.orderEmbOfFin rfl).injective h))⟩

theorem takeFinset_subset {α : Type*} [LinearOrder α] (A : Finset α) (m : ℕ) (hm : m ≤ #A) :
    takeFinset A m hm ⊆ A := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact A.orderEmbOfFin_mem rfl _

scoped grind_pattern takeFinset_subset => takeFinset A m hm

@[simp]
theorem card_takeFinset {α : Type*} [LinearOrder α] (A : Finset α) (m : ℕ) (hm : m ≤ #A) :
    #(takeFinset A m hm) = m := by
  simp [takeFinset, card_map, card_attach, Finset.card_range]

namespace TreeSchedule

variable (P : TreeSchedule)

/-! ## Section 1: Typed `(quot, val)` interface on `LeafNode` -/

/-- Active `I_depth`-bit ID set stored in a fixed-capacity `LeafNode`. -/
abbrev LeafNode.dom {P : TreeSchedule} (ln : P.LeafNode) : Finset (Fin (2 ^ P.idBits P.depth)) :=
  Minimap.activeSet ln.toFixedEncoded

theorem LeafNode.card_dom {P : TreeSchedule} (ln : P.LeafNode) :
    ln.dom.card = P.nLow P.depth :=
  Minimap.card_activeSet ln.toFixedEncoded

/-- Look up `(quot, val)` of `k` in a `LeafNode` using `scheme`. -/
@[expose]
def LeafNode.query {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (2 ^ P.idBits P.depth)) :
    Option (Fin (P.quotUniv P.depth) × Fin P.valBound) :=
  (Minimap.queryFin scheme ln.toFixedEncoded k).map finProdFinEquiv.symm

theorem LeafNode.query_eq_none_of_notMem {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) {k : Fin (2 ^ P.idBits P.depth)} (hk : k ∉ ln.dom) :
    ln.query scheme k = none := by
  simp [LeafNode.query, Minimap.queryFin_of_notMem scheme ln.toFixedEncoded hk]

private theorem leafOfFinset_valuesBounded {P : TreeSchedule}
    (S : Finset (Fin (2 ^ P.idBits P.depth)))
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) :
    Dictionary.ValuesBounded (P.quotUniv P.depth * P.valBound)
      (fun k => if k ∈ S then some (finProdFinEquiv (f k)).val else none) := by
  intro k v hkv
  dsimp only at hkv
  split_ifs at hkv
  exact Option.some.inj hkv ▸ (finProdFinEquiv (f k)).isLt

private theorem leafOfFinset_card_dom {P : TreeSchedule}
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) :
    (Dictionary.dom (fun k => if k ∈ S then some (finProdFinEquiv (f k)).val else none)).card =
      P.nLow P.depth := by
  convert hS
  ext k
  by_cases hk : k ∈ S <;> simp [Dictionary.dom, hk]

/-- Bulk-encode a `LeafNode` from an exact `nLow depth`-subset `S` and payload map `f`. -/
def LeafNode.ofFinset {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) : P.LeafNode :=
  LeafNode.ofFixedEncoded P seed wait
    (Minimap.encode le_rfl scheme
      (fun k => if k ∈ S then some (finProdFinEquiv (f k)).val else none)
      (leafOfFinset_valuesBounded S f) (leafOfFinset_card_dom S hS f))

@[simp]
private theorem toFixedEncoded_ofFixedEncoded {P : TreeSchedule} (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (enc : Minimap.FixedEncoded (2 ^ P.idBits P.depth) (P.nLow P.depth)
      (P.quotUniv P.depth * P.valBound)) :
    (LeafNode.ofFixedEncoded P seed wait enc).toFixedEncoded = enc :=
  rfl

private theorem LeafNode.query_eq_of_minimap_query {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (2 ^ P.idBits P.depth))
    (o : Option (Fin (P.quotUniv P.depth) × Fin P.valBound))
    (hq : Minimap.query scheme ln.toFixedEncoded k = o.map fun qv => (finProdFinEquiv qv).val) :
    ln.query scheme k = o := by
  have hfin : Minimap.queryFin scheme ln.toFixedEncoded k = o.map finProdFinEquiv :=
    (Option.map_inj_right fun _ _ => Fin.ext).mp <| by
      simpa only [Minimap.query, Option.map_map, Function.comp_def] using hq
  simp [LeafNode.query, hfin, Function.comp_def]

@[simp]
theorem LeafNode.seed_ofFinset {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) :
    (LeafNode.ofFinset scheme seed wait S hS f).leafMeta.seed = seed := by
  rfl

@[simp]
theorem LeafNode.wait_ofFinset {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) :
    (LeafNode.ofFinset scheme seed wait S hS f).leafMeta.wait = wait := by
  rfl

@[simp]
theorem LeafNode.dom_ofFinset {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound) :
    (LeafNode.ofFinset scheme seed wait S hS f).dom = S := by
  ext k
  by_cases hk : k ∈ S <;>
    simp [LeafNode.dom, LeafNode.ofFinset, Minimap.activeSet_encode, Dictionary.dom, hk]

@[simp]
theorem LeafNode.query_ofFinset {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (S : Finset (Fin (2 ^ P.idBits P.depth))) (hS : S.card = P.nLow P.depth)
    (f : Fin (2 ^ P.idBits P.depth) → Fin (P.quotUniv P.depth) × Fin P.valBound)
    (k : Fin (2 ^ P.idBits P.depth)) :
    (LeafNode.ofFinset scheme seed wait S hS f).query scheme k =
      if k ∈ S then some (f k) else none := by
  refine LeafNode.query_eq_of_minimap_query scheme _ k _ ?_
  by_cases hk : k ∈ S <;> simp [LeafNode.ofFinset, Minimap.query_encode, hk]

/-- Overwrite `(quot, val)` of `k` in place when `k ∈ ln.dom`; an absent key `k ∉ ln.dom` is
never inserted, leaving `ln.dom` and all queries unchanged. -/
@[expose]
def LeafNode.overwrite {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (2 ^ P.idBits P.depth))
    (qv : Fin (P.quotUniv P.depth) × Fin P.valBound) : P.LeafNode :=
  let packed := finProdFinEquiv qv
  LeafNode.ofFixedEncoded P ln.leafMeta.seed ln.leafMeta.wait
    (Minimap.overwrite le_rfl scheme ln.toFixedEncoded k packed.val packed.isLt)

@[simp]
theorem LeafNode.dom_overwrite {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (2 ^ P.idBits P.depth))
    (qv : Fin (P.quotUniv P.depth) × Fin P.valBound) :
    (ln.overwrite scheme k qv).dom = ln.dom := by
  simp [LeafNode.dom, LeafNode.overwrite, Minimap.activeSet_overwrite]

@[simp]
theorem LeafNode.query_overwrite {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (2 ^ P.idBits P.depth))
    (qv : Fin (P.quotUniv P.depth) × Fin P.valBound) (hk : k ∈ ln.dom)
    (k' : Fin (2 ^ P.idBits P.depth)) :
    (ln.overwrite scheme k qv).query scheme k' =
      Function.update (ln.query scheme) k (some qv) k' := by
  refine LeafNode.query_eq_of_minimap_query scheme _ k' _ ?_
  rw [LeafNode.overwrite, toFixedEncoded_ofFixedEncoded, Minimap.query_overwrite _ _ _ _ _ _ hk]
  by_cases heq : k' = k
  · simp [heq]
  · simp only [Function.update_of_ne heq, LeafNode.query, Minimap.query, Option.map_map,
      Function.comp_def, Equiv.apply_symm_apply]

/-- Replace `k_old ∈ ln.dom` with `(k_new, qv_new)` (`Algorithm 3` Branch 2 at a leaf) while
simultaneously updating the leaf's waiting list to `wait'`. -/
@[expose]
def LeafNode.replace {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode)
    (wait' : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (k_old k_new : Fin (2 ^ P.idBits P.depth))
    (qv_new : Fin (P.quotUniv P.depth) × Fin P.valBound)
    (hold : k_old ∈ ln.dom) (hnew : k_new ∉ ln.dom.erase k_old) : P.LeafNode :=
  let packed := finProdFinEquiv qv_new
  LeafNode.ofFixedEncoded P ln.leafMeta.seed wait'
    (Minimap.replace scheme ln.toFixedEncoded k_old k_new packed.val packed.isLt hold hnew)

@[simp]
theorem LeafNode.dom_replace {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode)
    (wait' : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (k_old k_new : Fin (2 ^ P.idBits P.depth))
    (qv_new : Fin (P.quotUniv P.depth) × Fin P.valBound)
    (hold : k_old ∈ ln.dom) (hnew : k_new ∉ ln.dom.erase k_old) :
    (ln.replace scheme wait' k_old k_new qv_new hold hnew).dom =
      Insert.insert k_new (ln.dom.erase k_old) := by
  simp [LeafNode.dom, LeafNode.replace, Minimap.activeSet_replace]

@[simp]
theorem LeafNode.query_replace {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode)
    (wait' : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (k_old k_new : Fin (2 ^ P.idBits P.depth))
    (qv_new : Fin (P.quotUniv P.depth) × Fin P.valBound)
    (hold : k_old ∈ ln.dom) (hnew : k_new ∉ ln.dom.erase k_old)
    (k' : Fin (2 ^ P.idBits P.depth)) :
    (ln.replace scheme wait' k_old k_new qv_new hold hnew).query scheme k' =
      Function.update (Function.update (ln.query scheme) k_old none) k_new (some qv_new) k' := by
  refine LeafNode.query_eq_of_minimap_query scheme _ k' _ ?_
  rw [LeafNode.replace, toFixedEncoded_ofFixedEncoded, Minimap.query_replace]
  by_cases hn : k' = k_new
  · simp [hn]
  · by_cases ho : k' = k_old
    · subst ho
      simp [hn]
    · simp only [Function.update_of_ne hn, Function.update_of_ne ho, LeafNode.query, Minimap.query,
        Option.map_map, Function.comp_def, Equiv.apply_symm_apply]

/-! ## Section 2: `TreeState`, uniform node accessors, and Section 5.6 subtree metadata -/

/-- Pure multi-level forest state of the Section 5 subconstant-redundancy dictionary tree.

Note: `StorageTable` and inline root values here are pure mathematical abstractions of the Section 5
data structure whose layout bit budget is arithmetically bounded by `totalTreeBits` (proved in
`BitBudget.lean`), rather than an explicit Word-RAM bit-packing encoding. -/
structure TreeState (P : TreeSchedule) where
  /-- Top-level (`ℓ = 0`) child-router seed `g_{r_0}`. -/
  topSeed : P.NodeSeed 0
  /-- Level-1 root nodes (`u ∈ Fin (N_1)`). -/
  roots : Fin (P.numNodes 1) → P.RootNode
  /-- Inner-level storage nodes (`2 ≤ ℓ < depth`, `u ∈ Fin (N_ℓ)`). -/
  inner : ∀ (ℓ : ℕ), 2 ≤ ℓ → ℓ < P.depth → Fin (P.numNodes ℓ) → P.InnerNode ℓ
  /-- Leaf minimap nodes (`ℓ = depth`, `u ∈ Fin (N_depth)`). -/
  leaves : Fin (P.numNodes P.depth) → P.LeafNode
  /-- Active sentinel padding count (`#(dom dict) + sentCount ∈ {cap - 1, cap}`). -/
  sentCount : ℕ

namespace TreeState

variable {P : TreeSchedule}

/-- Extract the full-forest `SeedAssignment` stored inside `st : P.TreeState`. -/
def seeds (st : P.TreeState) : P.SeedAssignment where
  seed ℓ hℓ u :=
    if h0 : ℓ = 0 then
      Eq.ndrec (motive := fun m => P.NodeSeed m) st.topSeed h0.symm
    else if h1 : ℓ = 1 then
      Eq.ndrec (motive := fun m => Fin (P.numNodes m) → P.NodeSeed m)
        (fun u' => (st.roots u').seed) h1.symm u
    else if hlt : ℓ < P.depth then
      (st.inner ℓ (by omega) hlt u).seed
    else
      have hd : ℓ = P.depth := by omega
      Eq.ndrec (motive := fun m => Fin (P.numNodes m) → P.NodeSeed m)
        (fun u' => (st.leaves u').leafMeta.seed) hd.symm u

@[simp]
theorem seeds_zero (st : P.TreeState) (hℓ : 0 ≤ P.depth) (u : Fin (P.numNodes 0)) :
    st.seeds.seed 0 hℓ u = st.topSeed := by
  simp [seeds]

@[simp]
theorem seeds_one (st : P.TreeState) (hℓ : 1 ≤ P.depth) (u : Fin (P.numNodes 1)) :
    st.seeds.seed 1 hℓ u = (st.roots u).seed := by
  simp [seeds]

@[simp]
theorem seeds_inner (st : P.TreeState) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    st.seeds.seed ℓ hℓ u = (st.inner ℓ h2 hlt u).seed := by
  simp [seeds, hlt, (Nat.zero_lt_two.trans_le h2).ne', (Nat.one_lt_two.trans_le h2).ne']

@[simp]
theorem seeds_depth (st : P.TreeState) (hℓ : P.depth ≤ P.depth)
    (u : Fin (P.numNodes P.depth)) :
    st.seeds.seed P.depth hℓ u = (st.leaves u).leafMeta.seed := by
  simp [seeds, (Nat.zero_lt_two.trans_le P.two_le_depth).ne',
    (Nat.one_lt_two.trans_le P.two_le_depth).ne']

/-- Two `TreeState`s with identical node seeds at all four level tiers produce the same
`SeedAssignment`. -/
theorem seeds_congr {st₁ st₂ : P.TreeState}
    (htop : st₁.topSeed = st₂.topSeed)
    (hroots : ∀ u, (st₁.roots u).seed = (st₂.roots u).seed)
    (hinner : ∀ ℓ (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) u,
      (st₁.inner ℓ h2 hlt u).seed = (st₂.inner ℓ h2 hlt u).seed)
    (hleaves : ∀ u, (st₁.leaves u).leafMeta.seed = (st₂.leaves u).leafMeta.seed) :
    st₁.seeds = st₂.seeds := by
  ext ℓ hℓ u
  rcases eq_or_ne ℓ 0 with rfl | h0
  · simp [htop]
  rcases eq_or_ne ℓ 1 with rfl | h1
  · simp [hroots]
  rcases lt_or_eq_of_le hℓ with hlt | rfl
  · simp [seeds_inner _ (by omega) hlt hℓ, hinner]
  · simp [hleaves]

@[simp]
theorem seeds_withSentCount (st : P.TreeState) (sc : ℕ) :
    ({ st with sentCount := sc } : P.TreeState).seeds = st.seeds :=
  seeds_congr rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)

/-- Active `I_ℓ`-bit ID domain stored directly at node `(ℓ, u)` (`1 ≤ ℓ ≤ depth`). -/
def nodeDom (st : P.TreeState) (ℓ : ℕ) (_h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) : Finset (Fin (2 ^ P.idBits ℓ)) :=
  if h_one : ℓ = 1 then
    Eq.ndrec (motive := fun m => Fin (P.numNodes m) → Finset (Fin (2 ^ P.idBits m)))
      (fun u' => (st.roots u').table.tableMeta.dom) h_one.symm u
  else if hlt : ℓ < P.depth then
    (st.inner ℓ (by omega) hlt u).table.tableMeta.dom
  else
    have hd : ℓ = P.depth := by omega
    Eq.ndrec (motive := fun m => Fin (P.numNodes m) → Finset (Fin (2 ^ P.idBits m)))
      (fun u' => (st.leaves u').dom) hd.symm u

@[simp]
theorem nodeDom_one (st : P.TreeState) (h1 : 1 ≤ 1) (hℓ : 1 ≤ P.depth)
    (u : Fin (P.numNodes 1)) :
    st.nodeDom 1 h1 hℓ u = (st.roots u).table.tableMeta.dom := by
  simp [nodeDom]

@[simp]
theorem nodeDom_inner (st : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 ≤ ℓ)
    (hlt : ℓ < P.depth) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    st.nodeDom ℓ h1 hℓ u = (st.inner ℓ h2 hlt u).table.tableMeta.dom := by
  simp [nodeDom, hlt, (Nat.one_lt_two.trans_le h2).ne']

@[simp]
theorem nodeDom_depth (st : P.TreeState) (h1 : 1 ≤ P.depth) (hℓ : P.depth ≤ P.depth)
    (u : Fin (P.numNodes P.depth)) :
    st.nodeDom P.depth h1 hℓ u = (st.leaves u).dom := by
  simp [nodeDom, (Nat.one_lt_two.trans_le P.two_le_depth).ne']

/-- Look up `(quot, val)` at node `(ℓ, u)` (`1 ≤ ℓ ≤ depth`) for compressed ID `k`. -/
def nodeQuery (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (ℓ : ℕ) (_h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (k : Fin (2 ^ P.idBits ℓ)) :
    Option (Fin (P.quotUniv ℓ) × Fin P.valBound) :=
  if h_one : ℓ = 1 then
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) → Fin (2 ^ P.idBits m) →
        Option (Fin (P.quotUniv m) × Fin P.valBound))
      (fun u' k' => (st.roots u').table.query k') h_one.symm u k
  else if hlt : ℓ < P.depth then
    (st.inner ℓ (by omega) hlt u).table.query k
  else
    have hd : ℓ = P.depth := by omega
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) → Fin (2 ^ P.idBits m) →
        Option (Fin (P.quotUniv m) × Fin P.valBound))
      (fun u' k' => (st.leaves u').query scheme k') hd.symm u k

@[simp]
theorem nodeQuery_one (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (h1 : 1 ≤ 1) (hℓ : 1 ≤ P.depth) (u : Fin (P.numNodes 1))
    (k : Fin (2 ^ P.idBits 1)) :
    st.nodeQuery scheme 1 h1 hℓ u k = (st.roots u).table.query k := by
  simp [nodeQuery]

@[simp]
theorem nodeQuery_inner (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) (k : Fin (2 ^ P.idBits ℓ)) :
    st.nodeQuery scheme ℓ h1 hℓ u k = (st.inner ℓ h2 hlt u).table.query k := by
  simp [nodeQuery, hlt, (Nat.one_lt_two.trans_le h2).ne']

@[simp]
theorem nodeQuery_depth (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (h1 : 1 ≤ P.depth) (hℓ : P.depth ≤ P.depth)
    (u : Fin (P.numNodes P.depth)) (k : Fin (2 ^ P.idBits P.depth)) :
    st.nodeQuery scheme P.depth h1 hℓ u k = (st.leaves u).query scheme k := by
  simp [nodeQuery, (Nat.one_lt_two.trans_le P.two_le_depth).ne']

theorem nodeQuery_eq_none_of_notMem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) {k : Fin (2 ^ P.idBits ℓ)} (hk : k ∉ st.nodeDom ℓ h1 hℓ u) :
    st.nodeQuery scheme ℓ h1 hℓ u k = none := by
  rcases eq_or_ne ℓ 1 with rfl | h_one
  · rw [nodeDom_one] at hk
    exact Option.not_isSome_iff_eq_none.mp (by grind [nodeQuery_one])
  rcases lt_or_eq_of_le hℓ with hlt | rfl
  · rw [nodeDom_inner st h1 (by omega) hlt hℓ] at hk
    rw [nodeQuery_inner scheme st h1 (by omega) hlt hℓ]
    exact Option.not_isSome_iff_eq_none.mp (by grind)
  · rw [nodeQuery_depth]
    exact LeafNode.query_eq_none_of_notMem scheme (st.leaves u) (nodeDom_depth st h1 hℓ u ▸ hk)

/-- Waiting list at node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`). -/
def nodeWait (st : P.TreeState) (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) : WaitingList (P.idBits ℓ) (P.idBits (ℓ - 1)) (P.waitCap ℓ) :=
  if hlt : ℓ < P.depth then
    (st.inner ℓ h2 hlt u).wait
  else
    have hd : ℓ = P.depth := by omega
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) →
        WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m))
      (fun u' => (st.leaves u').leafMeta.wait) hd.symm u

@[simp]
theorem nodeWait_inner (st : P.TreeState) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth)
    (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    st.nodeWait ℓ h2 hℓ u = (st.inner ℓ h2 hlt u).wait := by
  simp [nodeWait, hlt]

@[simp]
theorem nodeWait_depth (st : P.TreeState) (h2 : 2 ≤ P.depth) (hℓ : P.depth ≤ P.depth)
    (u : Fin (P.numNodes P.depth)) :
    st.nodeWait P.depth h2 hℓ u = (st.leaves u).leafMeta.wait := by
  simp [nodeWait]

/-- If two `TreeState`s agree on the node component at `(ℓ, u)`, they agree on `nodeDom`,
`nodeQuery`, and `nodeWait` at `(ℓ, u)`. -/
theorem node_congr
    (st₁ st₂ : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hrt : ∀ h_eq : ℓ = 1, st₁.roots (h_eq ▸ u) = st₂.roots (h_eq ▸ u))
    (hin : ∀ (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth), st₁.inner ℓ h2 hlt u = st₂.inner ℓ h2 hlt u)
    (hlf : ∀ hd : ℓ = P.depth, st₁.leaves (hd ▸ u) = st₂.leaves (hd ▸ u)) :
    st₁.nodeDom ℓ h1 hℓ u = st₂.nodeDom ℓ h1 hℓ u ∧
    (∀ (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) k,
      st₁.nodeQuery scheme ℓ h1 hℓ u k = st₂.nodeQuery scheme ℓ h1 hℓ u k) ∧
    (∀ h2 : 2 ≤ ℓ, st₁.nodeWait ℓ h2 hℓ u = st₂.nodeWait ℓ h2 hℓ u) := by
  rcases eq_or_ne ℓ 1 with rfl | h_one
  · exact ⟨by simp [hrt rfl], fun _ _ => by simp [hrt rfl], fun h2 => by omega⟩
  rcases lt_or_eq_of_le hℓ with hlt | rfl
  · have := hin (by omega) hlt
    exact ⟨by simp [nodeDom_inner _ h1 (by omega) hlt hℓ, this],
      fun _ _ => by simp [nodeQuery_inner _ _ h1 (by omega) hlt hℓ, this],
      fun h2 => by simp [nodeWait_inner _ h2 hlt hℓ, this]⟩
  · exact ⟨by simp [hlf rfl], fun _ _ => by simp [hlf rfl], fun _ => by simp [hlf rfl]⟩

/-- Changing `sentCount` leaves `nodeDom` unchanged. -/
@[simp]
theorem nodeDom_withSentCount (st : P.TreeState) (sc : ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    ({ st with sentCount := sc } : P.TreeState).nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u :=
  (node_congr { st with sentCount := sc } st h1 hℓ u (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl)).1

/-- Changing `sentCount` leaves `nodeQuery` unchanged. -/
@[simp]
theorem nodeQuery_withSentCount
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (sc : ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (k : Fin (2 ^ P.idBits ℓ)) :
    ({ st with sentCount := sc } : P.TreeState).nodeQuery scheme ℓ h1 hℓ u k =
      st.nodeQuery scheme ℓ h1 hℓ u k :=
  (node_congr { st with sentCount := sc } st h1 hℓ u (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl)).2.1 scheme k

/-- Changing `sentCount` leaves `nodeWait` unchanged. -/
@[simp]
theorem nodeWait_withSentCount (st : P.TreeState) (sc : ℕ) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    ({ st with sentCount := sc } : P.TreeState).nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u :=
  (node_congr { st with sentCount := sc } st (Nat.one_le_of_lt h2) hℓ u (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)).2.2 h2

/-- Update a single root node `u₀` in `st`. -/
@[expose]
def updateRoot (st : P.TreeState) (u₀ : Fin (P.numNodes 1)) (nd : P.RootNode) : P.TreeState :=
  { st with roots := Function.update st.roots u₀ nd }

/-- Update a single inner node `(ℓ₀, u₀)` (`2 ≤ ℓ₀ < depth`) in `st`. -/
@[expose]
def updateInner (st : P.TreeState) (ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hlt₀ : ℓ₀ < P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀) : P.TreeState :=
  { st with
    inner := fun ℓ h2 hlt u =>
      if hℓ : ℓ = ℓ₀ then
        Eq.ndrec (motive := fun m => Fin (P.numNodes m) → P.InnerNode m)
          (Function.update (st.inner ℓ₀ h2₀ hlt₀) u₀ nd) hℓ.symm u
      else st.inner ℓ h2 hlt u }

/-- Update a single leaf node `u₀` in `st`. -/
@[expose]
def updateLeaf (st : P.TreeState) (u₀ : Fin (P.numNodes P.depth)) (ln : P.LeafNode) :
    P.TreeState :=
  { st with leaves := Function.update st.leaves u₀ ln }

/-- Reading back the updated inner node `(ℓ₀, u₀)` after `updateInner` returns `nd`. -/
@[simp]
theorem inner_updateInner_self (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hlt₀ : ℓ₀ < P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).inner ℓ₀ h2₀ hlt₀ u₀ = nd := by
  simp [updateInner]

theorem inner_updateInner_of_ne (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hlt₀ : ℓ₀ < P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = ℓ₀, h_eq ▸ u ≠ u₀) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).inner ℓ h2 hlt u = st.inner ℓ h2 hlt u := by
  rcases eq_or_ne ℓ ℓ₀ with rfl | hℓ_eq
  · simp [updateInner, hdiff rfl]
  · simp [updateInner, hℓ_eq]

theorem seeds_updateRoot_of_seed_eq (st : P.TreeState) (u₀ : Fin (P.numNodes 1))
    (nd : P.RootNode) (hs : nd.seed = (st.roots u₀).seed) :
    (st.updateRoot u₀ nd).seeds = st.seeds :=
  seeds_congr rfl (fun u => by by_cases hu : u = u₀ <;> simp [updateRoot, hu, hs])
    (fun _ _ _ _ => rfl) (fun _ => rfl)

theorem seeds_updateInner_of_seed_eq (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hlt₀ : ℓ₀ < P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀)
    (hs : nd.seed = (st.inner ℓ₀ h2₀ hlt₀ u₀).seed) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).seeds = st.seeds :=
  seeds_congr rfl (fun _ => rfl)
    (fun ℓ h2 hlt u => by
      by_cases hsame : ∃ h_eq : ℓ = ℓ₀, h_eq ▸ u = u₀
      · obtain ⟨rfl, rfl⟩ := hsame
        simp [hs]
      · rw [st.inner_updateInner_of_ne h2₀ hlt₀ u₀ nd h2 hlt u (not_exists.mp hsame)])
    (fun _ => rfl)

theorem seeds_updateLeaf_of_seed_eq (st : P.TreeState) (u₀ : Fin (P.numNodes P.depth))
    (ln : P.LeafNode) (hs : ln.leafMeta.seed = (st.leaves u₀).leafMeta.seed) :
    (st.updateLeaf u₀ ln).seeds = st.seeds :=
  seeds_congr rfl (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun u => by by_cases hu : u = u₀ <;> simp [updateLeaf, hu, hs])

theorem nodeDom_updateRoot_other (st : P.TreeState) (u₀ : Fin (P.numNodes 1))
    (nd : P.RootNode) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = 1, h_eq ▸ u ≠ u₀) :
    (st.updateRoot u₀ nd).nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u :=
  (node_congr (st.updateRoot u₀ nd) st h1 hℓ u (fun h => by simp [updateRoot, hdiff h])
    (fun _ _ => rfl) (fun _ => rfl)).1

theorem nodeQuery_updateRoot_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u₀ : Fin (P.numNodes 1)) (nd : P.RootNode)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k : Fin (2 ^ P.idBits ℓ)) (hdiff : ∀ h_eq : ℓ = 1, h_eq ▸ u ≠ u₀) :
    (st.updateRoot u₀ nd).nodeQuery scheme ℓ h1 hℓ u k = st.nodeQuery scheme ℓ h1 hℓ u k :=
  (node_congr (st.updateRoot u₀ nd) st h1 hℓ u (fun h => by simp [updateRoot, hdiff h])
    (fun _ _ => rfl) (fun _ => rfl)).2.1 scheme k

@[simp]
theorem nodeWait_updateRoot (st : P.TreeState) (u₀ : Fin (P.numNodes 1))
    (nd : P.RootNode) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (st.updateRoot u₀ nd).nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u :=
  (node_congr (st.updateRoot u₀ nd) st (Nat.one_le_of_lt h2) hℓ u
    (fun h => by omega) (fun _ _ => rfl) (fun _ => rfl)).2.2 h2

theorem nodeDom_updateInner_other (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hlt₀ : ℓ₀ < P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = ℓ₀, h_eq ▸ u ≠ u₀) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u :=
  (node_congr (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd) st h1 hℓ u (fun _ => rfl)
    (fun h2 hlt => st.inner_updateInner_of_ne h2₀ hlt₀ u₀ nd h2 hlt u hdiff) (fun _ => rfl)).1

theorem nodeQuery_updateInner_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hlt₀ : ℓ₀ < P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k : Fin (2 ^ P.idBits ℓ)) (hdiff : ∀ h_eq : ℓ = ℓ₀, h_eq ▸ u ≠ u₀) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).nodeQuery scheme ℓ h1 hℓ u k =
      st.nodeQuery scheme ℓ h1 hℓ u k :=
  (node_congr (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd) st h1 hℓ u (fun _ => rfl)
    (fun h2 hlt => st.inner_updateInner_of_ne h2₀ hlt₀ u₀ nd h2 hlt u hdiff)
    (fun _ => rfl)).2.1 scheme k

theorem nodeWait_updateInner_other (st : P.TreeState) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hlt₀ : ℓ₀ < P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (nd : P.InnerNode ℓ₀)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = ℓ₀, h_eq ▸ u ≠ u₀) :
    (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd).nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u :=
  (node_congr (st.updateInner ℓ₀ h2₀ hlt₀ u₀ nd) st (Nat.one_le_of_lt h2) hℓ u (fun _ => rfl)
    (fun h2' hlt => st.inner_updateInner_of_ne h2₀ hlt₀ u₀ nd h2' hlt u hdiff)
    (fun _ => rfl)).2.2 h2

theorem nodeDom_updateLeaf_other (st : P.TreeState) (u₀ : Fin (P.numNodes P.depth))
    (ln : P.LeafNode) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = P.depth, h_eq ▸ u ≠ u₀) :
    (st.updateLeaf u₀ ln).nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u :=
  (node_congr (st.updateLeaf u₀ ln) st h1 hℓ u (fun _ => rfl) (fun _ _ => rfl)
    (fun h => by simp [updateLeaf, hdiff h])).1

theorem nodeQuery_updateLeaf_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u₀ : Fin (P.numNodes P.depth)) (ln : P.LeafNode)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k : Fin (2 ^ P.idBits ℓ)) (hdiff : ∀ h_eq : ℓ = P.depth, h_eq ▸ u ≠ u₀) :
    (st.updateLeaf u₀ ln).nodeQuery scheme ℓ h1 hℓ u k = st.nodeQuery scheme ℓ h1 hℓ u k :=
  (node_congr (st.updateLeaf u₀ ln) st h1 hℓ u (fun _ => rfl) (fun _ _ => rfl)
    (fun h => by simp [updateLeaf, hdiff h])).2.1 scheme k

theorem nodeWait_updateLeaf_other (st : P.TreeState) (u₀ : Fin (P.numNodes P.depth))
    (ln : P.LeafNode) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = P.depth, h_eq ▸ u ≠ u₀) :
    (st.updateLeaf u₀ ln).nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u :=
  (node_congr (st.updateLeaf u₀ ln) st (Nat.one_le_of_lt h2) hℓ u (fun _ => rfl) (fun _ _ => rfl)
    (fun h => by simp [updateLeaf, hdiff h])).2.2 h2

/-- Tagged node metadata item (`Section 5.6`, PDF pp. 35–36 / printed pp. 34–35) for DFS pre-order
subtree metadata packing in Word-RAM M4. -/
inductive NodeMetaItem (P : TreeSchedule) : Type
  | root : P.RootMeta → NodeMetaItem P
  | inner (ℓ : ℕ) : P.InnerMeta ℓ → NodeMetaItem P
  | leaf : P.LeafMeta → NodeMetaItem P
  deriving DecidableEq

/-- Project the Section 5.6 metadata of node `(ℓ, u)` (`1 ≤ ℓ ≤ depth`), excluding inner/root
`(quot, val)` payload arrays and leaf spillover memory slots. -/
def nodeMeta (st : P.TreeState) (ℓ : ℕ) (_h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) : NodeMetaItem P :=
  if h_one : ℓ = 1 then
    .root (st.roots (h_one ▸ u)).toMeta
  else if hlt : ℓ < P.depth then
    .inner ℓ (st.inner ℓ (by omega) hlt u).toMeta
  else
    have hd : ℓ = P.depth := by omega
    .leaf (st.leaves (hd ▸ u)).leafMeta

/-- DFS pre-order metadata traversal of the subtree rooted at `(ℓ, u)` (`1 ≤ ℓ ≤ depth`), matching
`Section 5.6` contiguous subtree metadata blocks (`ℓ ≥ 2`). -/
def dfsSubtreeMeta (st : P.TreeState) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) : List (NodeMetaItem P) :=
  let head := st.nodeMeta ℓ h1 hℓ u
  if hlt : ℓ < P.depth then
    head :: (List.finRange (2 ^ P.branchBits ℓ)).flatMap fun b =>
      st.dfsSubtreeMeta (ℓ + 1) (by omega) hlt (P.childNodeEquiv ℓ (u, b))
  else
    [head]
termination_by P.depth - ℓ

/-- **`dfsSubtreeMeta` covers every descendant in `InSubtree ℓ u` (`Section 5.6`)**: an item
appears in `st.dfsSubtreeMeta ℓ h1 hℓ u` iff it is `st.nodeMeta j hj1 hjd v` for some node `(j, v)`
in the subtree rooted at `(ℓ, u)`. -/
theorem mem_dfsSubtreeMeta_iff (st : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (item : NodeMetaItem P) :
    item ∈ st.dfsSubtreeMeta ℓ h1 hℓ u ↔
      ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
        P.InSubtree ℓ u j v ∧ st.nodeMeta j hj1 hjd v = item := by
  induction hℓ using Nat.decreasingInduction with
  | self =>
    rw [dfsSubtreeMeta, dite_eq_right (lt_irrefl _), List.mem_singleton]
    refine ⟨fun h => h ▸ ⟨P.depth, h1, le_rfl, u, P.inSubtree_refl u, rfl⟩,
      fun ⟨j, _, _, v, ⟨_, hanc⟩, hmeta⟩ => ?_⟩
    obtain rfl : j = P.depth := by omega
    obtain rfl : v = u := by simpa using hanc
    exact hmeta.symm
  | of_succ m hlt ih =>
    rw [dfsSubtreeMeta, dite_eq_left hlt, List.mem_cons, List.mem_flatMap]
    refine ⟨fun h => h.elim (fun h => h ▸ ⟨m, h1, hlt.le, u, P.inSubtree_refl u, rfl⟩)
        fun ⟨b, _, hmem⟩ =>
          let ⟨j, hj1, hjd, v, hsub, hmeta⟩ := (ih (by omega) _).mp hmem
          ⟨j, hj1, hjd, v, (P.inSubtree_step_iff u v).mpr (Or.inr ⟨b, hsub⟩), hmeta⟩,
      fun ⟨j, hj1, hjd, v, hsub, hmeta⟩ => ((P.inSubtree_step_iff u v).mp hsub).elim
        (fun ⟨hj, hv⟩ => Or.inl (by cases hj; cases hv; exact hmeta.symm))
        fun ⟨b, hsub'⟩ => Or.inr ⟨b, List.mem_finRange b,
          (ih (by omega) _).mpr ⟨j, hj1, hjd, v, hsub', hmeta⟩⟩⟩

private theorem numNodes_dvd {m j : ℕ} (hmj : m ≤ j) : P.numNodes m ∣ P.numNodes j := by
  induction j, hmj using Nat.le_induction with
  | base => exact dvd_rfl
  | succ _ _ ih =>
    rw [P.numNodes_succ]
    exact dvd_mul_of_dvd_left ih _

private theorem branchFactor_mul_numNodes_div {m j : ℕ} (hm1 : m + 1 ≤ j) :
    2 ^ P.branchBits m * (P.numNodes j / P.numNodes (m + 1)) =
      P.numNodes j / P.numNodes m := by
  obtain ⟨q, hq⟩ := numNodes_dvd (P := P) hm1
  rw [hq, Nat.mul_div_cancel_left q (P.numNodes_pos (m + 1)), P.numNodes_succ,
    TreeSchedule.branchFactor, Nat.mul_assoc, Nat.mul_div_cancel_left _ (P.numNodes_pos m)]

/-- **Exact subtree node count of `dfsSubtreeMeta` (`Section 5.6`)**: the DFS pre-order metadata
block rooted at `(ℓ, u)` contains `∑ j ∈ Icc ℓ depth, numNodes j / numNodes ℓ` node entries,
matching the per-level multiplicity in `TreeSchedule.subtreeMetaBits`. -/
theorem length_dfsSubtreeMeta (st : P.TreeState) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    (st.dfsSubtreeMeta ℓ h1 hℓ u).length =
      ∑ j ∈ Finset.Icc ℓ P.depth, P.numNodes j / P.numNodes ℓ := by
  induction hℓ using Nat.decreasingInduction with
  | self =>
    rw [dfsSubtreeMeta, dite_eq_right (lt_irrefl _), List.length_singleton, Finset.Icc_self,
      Finset.sum_singleton, Nat.div_self (P.numNodes_pos P.depth)]
  | of_succ m hlt ih =>
    rw [dfsSubtreeMeta, dite_eq_left hlt, List.length_cons, List.length_flatMap]
    simp_rw [ih (by omega), List.map_const', List.sum_replicate, List.length_finRange,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x hx =>
          branchFactor_mul_numNodes_div (P := P) (Finset.mem_Icc.mp hx).1,
        ← Finset.insert_Icc_add_one_left_eq_Icc hlt.le,
        Finset.sum_insert (by simp), Nat.div_self (P.numNodes_pos m), Nat.add_comm]

/-- Total number of keys currently stored in level-1 root tables across all `N_1` roots. -/
@[expose]
def rootKeyCount (st : P.TreeState) : ℕ :=
  ∑ u : Fin (P.numNodes 1), (st.roots u).table.tableMeta.dom.card

/-! ## Section 3: `WellFormedPadded`, `WellFormed`, and exact subtree capacity laws -/

/-- Internal multi-level representation invariant on `st : P.TreeState` with respect to a
sentinel-padded dictionary `d : P.PaddedDict` and per-key storage-level map
`storeLvl : Fin P.paddedUniv → ℕ` (`Sections 5.2–5.5`). -/
structure WellFormedPadded
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (d : P.PaddedDict) (storeLvl : Fin P.paddedUniv → ℕ) : Prop where
  goodSeeds : st.seeds.AllGoodSeeds (P.paddedDom d)
  storeLvl_bounds : ∀ x ∈ P.paddedDom d, 1 ≤ storeLvl x ∧ storeLvl x ≤ P.depth
  storeLvl_outside : ∀ x, x ∉ P.paddedDom d → storeLvl x = 0
  dom_eq : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
    st.nodeDom ℓ h1 hℓ u =
      ((st.seeds.activeAt (P.paddedDom d) ℓ hℓ u).filter fun x => storeLvl x = ℓ).image
        (st.seeds.idAt ℓ h1 hℓ)
  query_eq_of_storeLvl : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (x : Fin P.paddedUniv) (v : Fin P.valBound),
    d x = some v → st.seeds.nodeAt ℓ hℓ x = u → storeLvl x = ℓ →
      st.nodeQuery scheme ℓ h1 hℓ u (st.seeds.idAt ℓ h1 hℓ x) =
        some (st.seeds.quotAt ℓ h1 hℓ x, v)
  inner_full : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
    ((st.inner ℓ h2 hlt u).table.tableMeta.dom).card = P.tableCap ℓ
  wait_dom_eq : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
    (st.nodeWait ℓ h2 hℓ u).dom =
      ((st.seeds.activeAt (P.paddedDom d) ℓ hℓ u).filter fun x => storeLvl x < ℓ).image
        (st.seeds.idAt ℓ (by omega) hℓ)
  wait_lookup_eq : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (x : Fin P.paddedUniv),
    x ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ u → storeLvl x < ℓ →
      (st.nodeWait ℓ h2 hℓ u).lookup (st.seeds.idAt ℓ (by omega) hℓ x) =
        some (st.seeds.idAt (ℓ - 1) (by omega) (by omega) x)

/-- External representation invariant coupling `st : P.TreeState` to
`dict : Dictionary.State P.univ` via sentinel padding (`Section 4, Footnote 5` & `Section 5.2`). -/
@[expose]
def WellFormed (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (dict : Dictionary.State P.univ) : Prop :=
  ∃ (d : P.PaddedDict) (storeLvl : Fin P.paddedUniv → ℕ),
    P.MatchesExternal d st.sentCount dict ∧
    st.WellFormedPadded scheme d storeLvl

theorem WellFormed.valuesBounded
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict) :
    Dictionary.ValuesBounded P.valBound dict := by
  obtain ⟨d, _, hm, _⟩ := hwf
  exact P.matchesExternal_valuesBounded hm

theorem WellFormed.card_dom_le
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict) :
    (Dictionary.dom dict).card ≤ P.cap := by
  obtain ⟨d, _, hm, _⟩ := hwf
  exact P.matchesExternal_card_dom_le hm

/-- Active keys routed to `(ℓ, u)` partition disjointly across its `2 ^ branchBits ℓ` children. -/
theorem activeAt_filter_card_eq_sum_children (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {ℓ : ℕ} (hlt : ℓ < P.depth)
    (u : Fin (P.numNodes ℓ)) (p : Fin P.paddedUniv → Prop) [DecidablePred p] :
    ((seeds.activeAt S ℓ hlt.le u).filter p).card =
      ∑ b : Fin (2 ^ P.branchBits ℓ),
        ((seeds.activeAt S (ℓ + 1) hlt (P.childNodeEquiv ℓ (u, b))).filter p).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x => P.childBranch ℓ (seeds.nodeAt (ℓ + 1) hlt x))
    (t := Finset.univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => congrArg card (Finset.ext fun x => ?_)
  have hp := seeds.parentNode_nodeAt hlt x
  rcases h : (P.childNodeEquiv ℓ).symm (seeds.nodeAt (ℓ + 1) hlt x) with ⟨p, c⟩
  have heq : seeds.nodeAt (ℓ + 1) hlt x = P.childNodeEquiv ℓ (p, c) :=
    (P.childNodeEquiv ℓ).symm_apply_eq.mp h
  simp only [mem_filter, SeedAssignment.mem_activeAt_iff, hp.symm, heq,
    P.parentNode_childNodeEquiv, P.childBranch_childNodeEquiv,
    (P.childNodeEquiv ℓ).injective.eq_iff, Prod.mk.injEq]
  tauto

end TreeState

/-- Per-key storage-level assignment validity on `S` with respect to `seeds`. -/
structure ValidStoreLvl {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (storeLvl : Fin P.paddedUniv → ℕ) : Prop where
  bounds : ∀ x ∈ S, 1 ≤ storeLvl x ∧ storeLvl x ≤ P.depth
  outside : ∀ x, x ∉ S → storeLvl x = 0
  inner_card : ∀ (ℓ : ℕ), 2 ≤ ℓ → (hlt : ℓ < P.depth) → ∀ u : Fin (P.numNodes ℓ),
    ((seeds.activeAt S ℓ hlt.le u).filter fun x => storeLvl x = ℓ).card = P.tableCap ℓ
  leaf_card : ∀ u : Fin (P.numNodes P.depth),
    ((seeds.activeAt S P.depth le_rfl u).filter fun x => storeLvl x = P.depth).card =
      P.nLow P.depth

theorem ValidStoreLvl.of_wellFormedPadded {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) :
    ValidStoreLvl st.seeds (P.paddedDom d) storeLvl where
  bounds := hwf.storeLvl_bounds
  outside := hwf.storeLvl_outside
  inner_card ℓ h2 hlt u := by
    rw [← card_image_of_injOn ((st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hlt.le u).mono
      (filter_subset _ _)), ← hwf.dom_eq ℓ (by omega) hlt.le u,
      TreeState.nodeDom_inner st (by omega) h2 hlt hlt.le, hwf.inner_full ℓ h2 hlt u]
  leaf_card u := by
    have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    rw [← card_image_of_injOn ((st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1d le_rfl u).mono
      (filter_subset _ _)), ← hwf.dom_eq P.depth h1d le_rfl u, TreeState.nodeDom_depth,
      LeafNode.card_dom]

theorem ValidStoreLvl.subtree_card_eq_nLow {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {storeLvl : Fin P.paddedUniv → ℕ}
    (hvsl : ValidStoreLvl seeds S storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    ((seeds.activeAt S ℓ hℓ u).filter fun x => ℓ ≤ storeLvl x).card = P.nLow ℓ := by
  induction hℓ using Nat.decreasingInduction with
  | self =>
    rw [filter_congr (q := fun x => storeLvl x = P.depth) fun x hx => by
      have := hvsl.bounds x (SeedAssignment.mem_activeAt_iff.mp hx).1
      omega, hvsl.leaf_card u]
  | of_succ m hmlt ih =>
    have hpart := card_filter_add_card_filter_not
      (s := (seeds.activeAt S m hmlt.le u).filter fun x => m ≤ storeLvl x)
      (p := fun x => storeLvl x = m)
    simp only [filter_filter] at hpart
    rw [filter_congr (q := fun x => storeLvl x = m) (fun _ _ => by omega),
      hvsl.inner_card m h2 hmlt u,
      filter_congr (q := fun x => m + 1 ≤ storeLvl x) (fun _ _ => by omega),
      TreeState.activeAt_filter_card_eq_sum_children seeds S hmlt u] at hpart
    simp only [ih (by omega), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hpart
    rw [← hpart, ← TreeSchedule.branchFactor, P.tableCap_add_branchFactor_mul_nLow_succ h2 hmlt]

/-- At `(ℓ, u)`, the active keys stored above level `ℓ` and the `nLow ℓ` keys stored in the
subtree partition `activeAt ℓ u`. -/
theorem ValidStoreLvl.card_filter_lt_add_nLow {P : TreeSchedule}
    {seeds : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)} {storeLvl : Fin P.paddedUniv → ℕ}
    (hvsl : ValidStoreLvl seeds S storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    ((seeds.activeAt S ℓ hℓ u).filter fun x => storeLvl x < ℓ).card + P.nLow ℓ =
      (seeds.activeAt S ℓ hℓ u).card := by
  have hpart := card_filter_add_card_filter_not (s := seeds.activeAt S ℓ hℓ u)
    (p := fun x => storeLvl x < ℓ)
  rwa [filter_congr (q := fun x => ℓ ≤ storeLvl x) (fun _ _ => Nat.not_lt),
    hvsl.subtree_card_eq_nLow h2 hℓ u] at hpart

/-- At a root `u₁`, the active keys stored at level `1` and the `nLow 2` keys stored below each of
its children partition `activeAt 1 u₁`. -/
theorem ValidStoreLvl.card_filter_eq_one_add {P : TreeSchedule}
    {seeds : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)} {storeLvl : Fin P.paddedUniv → ℕ}
    (hvsl : ValidStoreLvl seeds S storeLvl) (u₁ : Fin (P.numNodes 1)) :
    ((seeds.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u₁).filter
        fun x => storeLvl x = 1).card + 2 ^ P.branchBits 1 * P.nLow 2 =
      (seeds.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hpart := card_filter_add_card_filter_not (s := seeds.activeAt S 1 h1d u₁)
    (p := fun x => storeLvl x = 1)
  rw [filter_congr (p := fun x => ¬ storeLvl x = 1) (q := fun x => 2 ≤ storeLvl x) fun x hx => by
      have := hvsl.bounds x (SeedAssignment.mem_activeAt_iff.mp hx).1
      omega,
    TreeState.activeAt_filter_card_eq_sum_children seeds S P.two_le_depth u₁
      (fun x => 2 ≤ storeLvl x)] at hpart
  simpa only [hvsl.subtree_card_eq_nLow le_rfl P.two_le_depth, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] using hpart

theorem ValidStoreLvl.wait_card_le {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {storeLvl : Fin P.paddedUniv → ℕ}
    (hgood : seeds.AllGoodSeeds S) (hvsl : ValidStoreLvl seeds S storeLvl)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (((seeds.activeAt S ℓ hℓ u).filter fun x => storeLvl x < ℓ).image
      (seeds.idAt ℓ (by omega) hℓ)).card ≤ P.waitCap ℓ := by
  rw [card_image_of_injOn ((seeds.injOn_idAt_activeAt hgood (by omega) hℓ u).mono
    (filter_subset _ _))]
  have hpart := ValidStoreLvl.card_filter_lt_add_nLow hvsl h2 hℓ u
  have hhi := (seeds.load_bounds_of_allGoodSeeds hgood hℓ u).2
  have hdiff := P.nHigh_sub_nLow (by omega : 1 ≤ ℓ) hℓ
  omega

theorem ValidStoreLvl.root_card_le {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {storeLvl : Fin P.paddedUniv → ℕ}
    (hgood : seeds.AllGoodSeeds S) (hvsl : ValidStoreLvl seeds S storeLvl)
    (u₁ : Fin (P.numNodes 1)) :
    (((seeds.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u₁).filter
      fun x => storeLvl x = 1).image
      (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth))).card ≤ P.tableCap 1 := by
  rw [card_image_of_injOn ((seeds.injOn_idAt_activeAt hgood le_rfl
    (Nat.one_le_of_lt P.two_le_depth) u₁).mono (filter_subset _ _))]
  have := ValidStoreLvl.card_filter_eq_one_add hvsl u₁
  have := seeds.load_bounds_of_allGoodSeeds hgood (Nat.one_le_of_lt P.two_le_depth) u₁
  grind [branchFactor]

namespace TreeState

variable {P : TreeSchedule}

/-- Every node `(ℓ, u)` at level `2 ≤ ℓ ≤ depth` stores **identically `P.nLow ℓ` keys** in its
subtree (`storeLvl x ≥ ℓ`). -/
theorem subtree_stored_card_eq_nLow
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    ((st.seeds.activeAt (P.paddedDom d) ℓ hℓ u).filter fun x => ℓ ≤ storeLvl x).card =
      P.nLow ℓ :=
  (ValidStoreLvl.of_wellFormedPadded hwf).subtree_card_eq_nLow h2 hℓ u

/-- Exact waiting-list cardinality identity at any node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`):
`#(nodeWait ℓ u).dom = #(activeAt ℓ u) - nLow ℓ`. -/
theorem card_nodeWait_dom_eq
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) :
    (st.nodeWait ℓ h2 hℓ u).dom.card =
      (st.seeds.activeAt (P.paddedDom d) ℓ hℓ u).card - P.nLow ℓ := by
  have hinj := st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hℓ u
  rw [hwf.wait_dom_eq ℓ h2 hℓ u, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  have := ValidStoreLvl.card_filter_lt_add_nLow (ValidStoreLvl.of_wellFormedPadded hwf) h2 hℓ u
  omega

/-- Invert a waiting-list hit `(st.nodeWait m h2 hm u).lookup k = some prev` on a
`WellFormedPadded` state into an active key `y` stored below level `m` with `d y = some v`,
level-`m` ID `k`, and parent-level ID `prev`. -/
theorem WellFormedPadded.exists_active_of_waitLookup_some
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ P.depth) (u : Fin (P.numNodes m))
    {k : Fin (2 ^ P.idBits m)} {prev : Fin (2 ^ P.idBits (m - 1))}
    (hlk : (st.nodeWait m h2 hm u).lookup k = some prev) :
    ∃ (y : Fin P.paddedUniv) (v : Fin P.valBound),
      y ∈ st.seeds.activeAt (P.paddedDom d) m hm u ∧ d y = some v ∧ storeLvl y < m ∧
      st.seeds.idAt m (by omega) hm y = k ∧
      st.seeds.idAt (m - 1) (by omega) (by omega) y = prev := by
  have hk_dom : k ∈ (st.nodeWait m h2 hm u).dom :=
    ((st.nodeWait m h2 hm u).isSome_lookup_iff k).mp (Option.isSome_iff_exists.mpr ⟨prev, hlk⟩)
  obtain ⟨y, hy_filt, hy_id⟩ := mem_image.mp (hwf.wait_dom_eq m h2 hm u ▸ hk_dom)
  obtain ⟨hy_act, hsly⟩ := mem_filter.mp hy_filt
  obtain ⟨v, hdy⟩ := Option.isSome_iff_exists.mp
    ((P.mem_paddedDom_iff d y).mp (SeedAssignment.mem_activeAt_iff.mp hy_act).1)
  exact ⟨y, v, hy_act, hdy, hsly, hy_id, Option.some.inj
    ((hwf.wait_lookup_eq m h2 hm u y hy_act hsly).symm.trans (hy_id ▸ hlk))⟩

/-- Decode the popped entry of a nonempty waiting list at `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) on a
`WellFormedPadded` state. -/
theorem WellFormedPadded.nodeWait_pop_spec
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (hne : (st.nodeWait ℓ h2 hℓ u).dom.Nonempty) :
    match (st.nodeWait ℓ h2 hℓ u).pop hne with
    | ((k_pop, prev_pop), _) =>
      ∃ (y : Fin P.paddedUniv) (vy : Fin P.valBound),
        y ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ u ∧ d y = some vy ∧ storeLvl y < ℓ ∧
        st.seeds.idAt ℓ (by omega) hℓ y = k_pop ∧
        st.seeds.idAt (ℓ - 1) (by omega) (by omega) y = prev_pop :=
  hwf.exists_active_of_waitLookup_some h2 hℓ u ((st.nodeWait ℓ h2 hℓ u).lookup_pop_fst hne)

/-- Decode a waiting-list hit for an active key `z` at `(ℓ, u)` into `storeLvl z < ℓ` and its
parent-level ID. -/
theorem WellFormedPadded.nodeWait_lookup_some
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    {u : Fin (P.numNodes ℓ)} {z : Fin P.paddedUniv}
    (hz_act : z ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ u)
    {z_id_prev : Fin (2 ^ P.idBits (ℓ - 1))}
    (hlk : (st.nodeWait ℓ h2 hℓ u).lookup (st.seeds.idAt ℓ (by omega) hℓ z) = some z_id_prev) :
    storeLvl z < ℓ ∧ st.seeds.idAt (ℓ - 1) (by omega) (by omega) z = z_id_prev := by
  have hslz : storeLvl z < ℓ :=
    (st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds (by omega) hℓ hz_act).mp
      (hwf.wait_dom_eq ℓ h2 hℓ u ▸
        ((st.nodeWait ℓ h2 hℓ u).isSome_lookup_iff _).mp
          (Option.isSome_iff_exists.mpr ⟨z_id_prev, hlk⟩))
  exact ⟨hslz, Option.some.inj ((hwf.wait_lookup_eq ℓ h2 hℓ u z hz_act hslz).symm.trans hlk)⟩

/-- A waiting-list miss for an active key `z` at `(ℓ, u)` implies `ℓ ≤ storeLvl z`. -/
theorem WellFormedPadded.nodeWait_lookup_none
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    {u : Fin (P.numNodes ℓ)} {z : Fin P.paddedUniv}
    (hz_act : z ∈ st.seeds.activeAt (P.paddedDom d) ℓ hℓ u)
    (hlk : (st.nodeWait ℓ h2 hℓ u).lookup (st.seeds.idAt ℓ (by omega) hℓ z) = none) :
    ℓ ≤ storeLvl z :=
  Nat.le_of_not_lt fun hlt => nomatch (hwf.wait_lookup_eq ℓ h2 hℓ u z hz_act hlt).symm.trans hlk

/-- When node `(ℓ, u)` has load strictly exceeding `P.nLow ℓ`, its waiting list is nonempty. -/
theorem WellFormedPadded.nodeWait_dom_nonempty
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    {u : Fin (P.numNodes ℓ)}
    (hload : P.nLow ℓ < (st.seeds.activeAt (P.paddedDom d) ℓ hℓ u).card) :
    (st.nodeWait ℓ h2 hℓ u).dom.Nonempty :=
  card_pos.mp (card_nodeWait_dom_eq hwf h2 hℓ u ▸ Nat.sub_pos_of_lt hload)

/-- Invert a node query hit `st.nodeQuery scheme m h1 hm u k = some (q, v)` on a
`WellFormedPadded` state into an active key `y` stored at level `m` with `d y = some v`,
`idAt m y = k`, and `quotAt m y = q`. -/
theorem WellFormedPadded.exists_active_of_nodeQuery_some
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ P.depth) (u : Fin (P.numNodes m))
    {k : Fin (2 ^ P.idBits m)} {q : Fin (P.quotUniv m)} {v : Fin P.valBound}
    (hq : st.nodeQuery scheme m h1 hm u k = some (q, v)) :
    ∃ y ∈ st.seeds.activeAt (P.paddedDom d) m hm u,
      d y = some v ∧ storeLvl y = m ∧
      st.seeds.idAt m h1 hm y = k ∧
      st.seeds.quotAt m h1 hm y = q := by
  have hk_mem : k ∈ st.nodeDom m h1 hm u := by
    by_contra hnot
    exact nomatch hq.symm.trans (st.nodeQuery_eq_none_of_notMem scheme h1 hm u hnot)
  obtain ⟨y, hy_f, hy_id⟩ := mem_image.mp (hwf.dom_eq m h1 hm u ▸ hk_mem)
  obtain ⟨hy_act, hy_sl⟩ := mem_filter.mp hy_f
  obtain ⟨hy_in, hy_u⟩ := SeedAssignment.mem_activeAt_iff.mp hy_act
  obtain ⟨vy, hdy⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d y).mp hy_in)
  obtain ⟨hq_eq, hv_eq⟩ := Prod.mk.inj <| Option.some.inj <|
    hq.symm.trans (hy_id ▸ hwf.query_eq_of_storeLvl m h1 hm u y vy hdy hy_u hy_sl)
  exact ⟨y, hy_act, hv_eq ▸ hdy, hy_sl, hy_id, hq_eq.symm⟩

/-- Exact root storage-table cardinality identity at any root `u₁` (`ℓ = 1`):
`#(roots u₁).table.tableMeta.dom + B_1 * nLow 2 = #(activeAt 1 u₁)`. -/
theorem card_root_dom_add_eq
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (u₁ : Fin (P.numNodes 1)) :
    (st.roots u₁).table.tableMeta.dom.card + P.branchFactor 1 * P.nLow 2 =
      (st.seeds.activeAt (P.paddedDom d) 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  rw [← nodeDom_one st le_rfl h1d u₁, hwf.dom_eq 1 le_rfl h1d u₁,
    card_image_of_injOn ((st.seeds.injOn_idAt_activeAt hwf.goodSeeds le_rfl h1d u₁).mono
      (filter_subset _ _))]
  exact ValidStoreLvl.card_filter_eq_one_add (ValidStoreLvl.of_wellFormedPadded hwf) u₁

/-- Active keys stored across all `N_1` root tables never exceed `P.rootValPoolCap`. -/
theorem rootKeyCount_le_rootValPoolCap
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) :
    st.rootKeyCount ≤ P.rootValPoolCap := by
  have hsum_act : ∑ u₁ : Fin (P.numNodes 1),
      (st.seeds.activeAt (P.paddedDom d) 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card =
      (P.paddedDom d).card :=
    (Finset.card_eq_sum_card_fiberwise (s := P.paddedDom d) (t := Finset.univ)
      (f := st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth)) (fun _ _ => mem_univ _)).symm
  have hsum_roots : st.rootKeyCount + P.numNodes 2 * P.nLow 2 = (P.paddedDom d).card := by
    have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (P.numNodes 1))) = Finset.univ)
      fun u₁ _ => card_root_dom_add_eq hwf u₁
    rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, ← P.numNodes_succ 1, hsum_act] at h1
    exact h1
  have hhi : (P.paddedDom d).card ≤ P.cap := by simpa [nHigh] using hwf.goodSeeds.1.2
  wram_omega

end TreeState

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
