/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeCore

/-!
# Root-to-Leaf Query and In-Place Payload Overwrite

This file formalizes deterministic root-to-leaf lookup (`rawQuery`, `query`) and in-place value
overwrite (`overwriteAtNode`, `rawOverwrite`) for the subconstant-redundancy dictionary tree of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Section 5.3];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 30–31 / printed pp. 29–30).

## Main definitions

* `TreeSchedule.TreeState.rawQuery`, `TreeSchedule.TreeState.query`: iterative root-to-leaf lookup.
* `TreeSchedule.TreeState.overwriteAtNode`, `TreeSchedule.TreeState.rawOverwrite`: in-place payload
  update of an active key.

## Main results

* `TreeSchedule.TreeState.rawQuery_eq`, `TreeSchedule.TreeState.query_eq_apply`: exact query
  correctness (rejecting false-positive ID collisions via global `levelCoordEquiv` bijectivity,
  `Footnote 10`).
* `TreeSchedule.TreeState.overwriteAtNode_one_of_mem`,
  `TreeSchedule.TreeState.overwriteAtNode_inner_of_mem`,
  `TreeSchedule.TreeState.overwriteAtNode_depth_of_mem`: level-specific reduction equations for
  `overwriteAtNode` on present IDs.
* `TreeSchedule.TreeState.rawOverwrite_eq_overwriteAtNode`,
  `TreeSchedule.TreeState.rawOverwrite_eq_self_of_notMem`: exact reduction of `rawOverwrite` under
  `WellFormedPadded` for active and absent keys.
* `TreeSchedule.TreeState.wellFormedPadded_rawOverwrite`: preservation of `WellFormedPadded` under
  in-place value updates.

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

namespace TreeSchedule.TreeState

variable {P : TreeSchedule}

/-! ## Section 1: Iterative root-to-leaf query (`rawQuery` and `query`) -/

/-- Iterative root-to-leaf query loop starting from `c : P.LevelCoord ℓ` (`Section 5.3`). -/
noncomputable def rawQueryLoop
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (c : P.LevelCoord ℓ) :
    Option (Fin P.valBound) :=
  match st.nodeQuery scheme ℓ h1 hℓ c.node c.id with
  | some (q, v) =>
    if q == c.quot then some v
    else if hlt : ℓ < P.depth then
      st.rawQueryLoop scheme (ℓ + 1) (by omega) hlt (st.seeds.stepCoordEquiv h1 hlt c)
    else none
  | none =>
    if hlt : ℓ < P.depth then
      st.rawQueryLoop scheme (ℓ + 1) (by omega) hlt (st.seeds.stepCoordEquiv h1 hlt c)
    else none
termination_by P.depth - ℓ

/-- Look up an internal key `x : Fin P.paddedUniv` along its root-to-leaf coordinate path. -/
noncomputable def rawQuery
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) : Option (Fin P.valBound) :=
  st.rawQueryLoop scheme 1 le_rfl (Nat.one_le_of_lt P.two_le_depth)
    (st.seeds.levelOneCoordEquiv x)

theorem nodeQuery_match_iff
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (x : Fin P.paddedUniv) :
    (match st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x) (st.seeds.idAt ℓ h1 hℓ x) with
      | some (q, v) => if q == st.seeds.quotAt ℓ h1 hℓ x then some v else none
      | none => none) =
      if storeLvl x = ℓ then d x else none := by
  have hx_in : storeLvl x = ℓ → x ∈ P.paddedDom d := fun hsl =>
    by_contra fun hout => by
      have := hwf.storeLvl_outside x hout
      omega
  rcases hq : st.nodeQuery scheme ℓ h1 hℓ (st.seeds.nodeAt ℓ hℓ x)
      (st.seeds.idAt ℓ h1 hℓ x) with _ | ⟨q, v⟩
  · split_ifs with hsl
    · obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d x).mp (hx_in hsl))
      exact nomatch hq.symm.trans (hwf.query_eq_of_storeLvl ℓ h1 hℓ _ x vx hvx rfl hsl)
    · rfl
  · obtain ⟨y, hy_act, hvy, hsl_y, hid_eq, rfl⟩ := hwf.exists_active_of_nodeQuery_some h1 hℓ _ hq
    by_cases hqx : st.seeds.quotAt ℓ h1 hℓ y == st.seeds.quotAt ℓ h1 hℓ x
    · obtain rfl : y = x := (st.seeds.levelCoordEquiv ℓ h1 hℓ).injective <|
        LevelCoord.ext (by grind) hid_eq (eq_of_beq hqx)
      simp [hsl_y, hvy]
    · have hsl_ne : storeLvl x ≠ ℓ := fun hsl => hqx <| by
        rw [st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1 hℓ _ hy_act
          (SeedAssignment.mem_activeAt_iff.mpr ⟨hx_in hsl, rfl⟩) hid_eq, beq_self_eq_true]
      simp [hqx, hsl_ne]

/-- **Internal query correctness**: `st.rawQuery scheme x = d x` for every `x : Fin P.paddedUniv`
(both active and absent, `Section 5.3` & `Footnote 10`, PDF p. 30 / printed p. 29). -/
theorem rawQuery_eq
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (x : Fin P.paddedUniv) :
    st.rawQuery scheme x = d x := by
  have hsl : storeLvl x ≤ P.depth :=
    if hxin : x ∈ P.paddedDom d then (hwf.storeLvl_bounds x hxin).2
    else (hwf.storeLvl_outside x hxin).symm ▸ Nat.zero_le _
  have hgen {m : ℕ} (h1 : 1 ≤ m) (hml : m ≤ P.depth) :
      st.rawQueryLoop scheme m h1 hml (st.seeds.levelCoordEquiv m h1 hml x) =
        if m ≤ storeLvl x then d x else none := by
    induction hml using Nat.decreasingInduction with
    | self =>
      have hm := nodeQuery_match_iff hwf h1 le_rfl x
      rw [rawQueryLoop, st.seeds.levelCoordEquiv_node h1 le_rfl x]
      simp only [lt_irrefl, ↓reduceDIte]
      simp only [SeedAssignment.idAt, SeedAssignment.quotAt] at hm
      exact hm.trans (if_congr (by omega) rfl rfl)
    | of_succ m hlt ih =>
      have hm := nodeQuery_match_iff hwf h1 hlt.le x
      simp only [SeedAssignment.idAt, SeedAssignment.quotAt] at hm
      rw [rawQueryLoop, st.seeds.levelCoordEquiv_node h1 hlt.le x]
      simp only [hlt, ↓reduceDIte, ← Equiv.trans_apply, ← st.seeds.levelCoordEquiv_succ h1 hlt,
        ih (by omega)]
      rcases hq : st.nodeQuery scheme m h1 hlt.le (st.seeds.nodeAt m hlt.le x)
          (st.seeds.levelCoordEquiv m h1 hlt.le x).id with _ | ⟨q, v⟩ <;>
        simp only [hq, beq_iff_eq] at hm ⊢ <;>
        split_ifs at hm ⊢ <;> first | rfl | exact hm | omega
  rw [rawQuery, ← st.seeds.levelCoordEquiv_one, hgen le_rfl _]
  by_cases hxin : x ∈ P.paddedDom d
  · exact ite_eq_left (hwf.storeLvl_bounds x hxin).1
  · rw [ite_eq_right ((hwf.storeLvl_outside x hxin).symm ▸ Nat.not_succ_le_zero 0)]
    exact (Option.not_isSome_iff_eq_none.mp (by grind)).symm

/-- Deterministic external dictionary lookup `u : Fin P.univ → Option ℕ` (`Section 5.3`). -/
noncomputable def query
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) : Option ℕ :=
  (st.rawQuery scheme (P.embedReal u)).map Fin.val

/-- **External query correctness**: under `st.WellFormed scheme dict`, `st.query scheme u = dict u`
for every `u : Fin P.univ`. -/
theorem query_eq_apply
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) :
    st.query scheme u = dict u := by
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwf
  exact (congrArg (Option.map Fin.val) (rawQuery_eq hwfp _)).trans (hm.real_eq u)

/-! ## Section 2: Uniform node overwrite and `rawOverwrite` -/

private def overwriteRootAt (st : P.TreeState) (u : Fin (P.numNodes 1))
    (k : Fin (2 ^ P.idBits 1)) (qv : Fin (P.quotUniv 1) × Fin P.valBound) : P.TreeState :=
  if hk : k ∈ (st.roots u).table.tableMeta.dom then
    st.updateRoot u { (st.roots u) with table := (st.roots u).table.overwrite k qv hk }
  else st

private def overwriteInnerAt (st : P.TreeState) (L : ℕ) (h2 : 2 ≤ L) (hlt : L < P.depth)
    (u : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) : P.TreeState :=
  if hk : k ∈ (st.inner L h2 hlt u).table.tableMeta.dom then
    st.updateInner L h2 hlt u
      { (st.inner L h2 hlt u) with table := (st.inner L h2 hlt u).table.overwrite k qv hk }
  else st

private def overwriteLeafAt
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin (P.numNodes P.depth)) (k : Fin (2 ^ P.idBits P.depth))
    (qv : Fin (P.quotUniv P.depth) × Fin P.valBound) : P.TreeState :=
  if k ∈ (st.leaves u).dom then
    st.updateLeaf u ((st.leaves u).overwrite scheme k qv)
  else st

/-- Overwrite `(quot, val)` of an ID `k` at `(L, uL)` (`1 ≤ L ≤ depth`), acting as identity if
`k ∉ st.nodeDom L h1L hLL uL`. -/
def overwriteAtNode (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (L : ℕ) (_h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) : P.TreeState :=
  if h_one : L = 1 then
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) → Fin (2 ^ P.idBits m) →
        Fin (P.quotUniv m) × Fin P.valBound → P.TreeState)
      (overwriteRootAt st) h_one.symm uL k qv
  else if hlt : L < P.depth then
    overwriteInnerAt st L (by omega) hlt uL k qv
  else
    have hd : L = P.depth := by omega
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) → Fin (2 ^ P.idBits m) →
        Fin (P.quotUniv m) × Fin P.valBound → P.TreeState)
      (overwriteLeafAt scheme st) hd.symm uL k qv

/-- At level `1`, `overwriteAtNode` on a present ID updates root `u`'s storage table. -/
theorem overwriteAtNode_one_of_mem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin (P.numNodes 1)) (k : Fin (2 ^ P.idBits 1))
    (qv : Fin (P.quotUniv 1) × Fin P.valBound)
    (hk : k ∈ (st.roots u).table.tableMeta.dom) :
    st.overwriteAtNode scheme 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) u k qv =
      st.updateRoot u { (st.roots u) with table := (st.roots u).table.overwrite k qv hk } := by
  simp only [overwriteAtNode, ↓reduceDIte, overwriteRootAt, hk]

/-- At an inner level `2 ≤ L < P.depth`, `overwriteAtNode` on a present ID updates inner node
`(L, u)`'s storage table. -/
theorem overwriteAtNode_inner_of_mem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2 : 2 ≤ L) (hlt : L < P.depth)
    (u : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound)
    (hk : k ∈ (st.inner L h2 hlt u).table.tableMeta.dom) :
    st.overwriteAtNode scheme L (Nat.one_le_of_lt h2) hlt.le u k qv =
      st.updateInner L h2 hlt u
        { (st.inner L h2 hlt u) with
          table := (st.inner L h2 hlt u).table.overwrite k qv hk } := by
  simp only [overwriteAtNode, (Nat.one_lt_two.trans_le h2).ne', hlt, ↓reduceDIte,
    overwriteInnerAt, hk]

/-- At the leaf level `P.depth`, `overwriteAtNode` on a present ID updates leaf `u` via
`LeafNode.overwrite`. -/
theorem overwriteAtNode_depth_of_mem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin (P.numNodes P.depth)) (k : Fin (2 ^ P.idBits P.depth))
    (qv : Fin (P.quotUniv P.depth) × Fin P.valBound)
    (hk : k ∈ (st.leaves u).dom) :
    st.overwriteAtNode scheme P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl u k qv =
      st.updateLeaf u ((st.leaves u).overwrite scheme k qv) := by
  simp only [overwriteAtNode, (Nat.one_lt_two.trans_le P.two_le_depth).ne', lt_irrefl,
    ↓reduceDIte, overwriteLeafAt, hk, ↓reduceIte]

private theorem overwriteAtNode_frame
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) :
    let st' := st.overwriteAtNode scheme L h1L hLL uL k qv
    st'.seeds = st.seeds ∧ st'.sentCount = st.sentCount ∧
      (∀ {ℓ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) u, st'.nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u) ∧
      (∀ {ℓ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) u, st'.nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u) ∧
      (∀ {ℓ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) u k', (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) →
        st'.nodeQuery scheme ℓ h1 hℓ u k' = st.nodeQuery scheme ℓ h1 hℓ u k') := by
  have hsplit {Q : ∀ {ℓ}, 1 ≤ ℓ → ℓ ≤ P.depth → Fin (P.numNodes ℓ) → Prop}
      (hs : Q h1L hLL uL) (ho : ∀ {ℓ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) u,
        (∀ e : ℓ = L, e ▸ u ≠ uL) → Q h1 hℓ u)
      {ℓ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) : Q h1 hℓ u := by
    by_cases h : ∃ e : ℓ = L, e ▸ u = uL
    · obtain ⟨rfl, rfl⟩ := h
      exact hs
    · exact ho h1 hℓ u (not_exists.mp h)
  dsimp only [overwriteAtNode]
  rcases eq_or_ne L 1 with rfl | hL1
  · simp only [↓reduceDIte, overwriteRootAt]
    split_ifs with hk
    · exact ⟨st.seeds_updateRoot_of_seed_eq _ _ rfl, rfl,
        hsplit (by simp [updateRoot]) (st.nodeDom_updateRoot_other uL _),
        fun _ _ _ => st.nodeWait_updateRoot .., st.nodeQuery_updateRoot_other scheme uL _⟩
    · exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · simp only [hL1, hLlt, ↓reduceDIte, overwriteInnerAt]
    have h2 : 2 ≤ L := by omega
    split_ifs with hk
    · exact ⟨st.seeds_updateInner_of_seed_eq h2 hLlt _ _ rfl, rfl,
        hsplit (by simp [nodeDom_inner _ h1L h2 hLlt hLL])
          (st.nodeDom_updateInner_other h2 hLlt uL _),
        fun h2' hℓ u => hsplit (Q := fun {ℓ} _ hℓ u => ∀ h2 : 2 ≤ ℓ, _ = st.nodeWait ℓ h2 hℓ u)
          (fun _ => by simp [nodeWait_inner _ h2 hLlt hLL])
          (fun _ hℓ u hd h2' => st.nodeWait_updateInner_other h2 hLlt uL _ h2' hℓ u hd)
          (by omega) hℓ u h2',
        st.nodeQuery_updateInner_other scheme h2 hLlt uL _⟩
    · exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · simp only [hL1, lt_irrefl, ↓reduceDIte, overwriteLeafAt]
    split_ifs with hk
    · exact ⟨st.seeds_updateLeaf_of_seed_eq _ _ rfl, rfl,
        hsplit (by simp [updateLeaf]) (st.nodeDom_updateLeaf_other uL _),
        fun h2 hℓ u => hsplit (Q := fun {ℓ} _ hℓ u => ∀ h2 : 2 ≤ ℓ, _ = st.nodeWait ℓ h2 hℓ u)
          (fun _ => by simp [updateLeaf, LeafNode.overwrite, LeafNode.ofFixedEncoded])
          (fun _ hℓ u hd h2' => st.nodeWait_updateLeaf_other uL _ h2' hℓ u hd) (by omega) hℓ u h2,
        st.nodeQuery_updateLeaf_other scheme uL _⟩
    · exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

@[simp]
theorem seeds_overwriteAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).seeds = st.seeds :=
  (st.overwriteAtNode_frame scheme h1L hLL uL k qv).1

@[simp]
theorem sentCount_overwriteAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).sentCount = st.sentCount :=
  (st.overwriteAtNode_frame scheme h1L hLL uL k qv).2.1

@[simp]
theorem nodeDom_overwriteAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).nodeDom ℓ h1 hℓ u =
      st.nodeDom ℓ h1 hℓ u :=
  (st.overwriteAtNode_frame scheme h1L hLL uL k qv).2.2.1 h1 hℓ u

@[simp]
theorem nodeWait_overwriteAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).nodeWait ℓ h2 hℓ u =
      st.nodeWait ℓ h2 hℓ u :=
  (st.overwriteAtNode_frame scheme h1L hLL uL k qv).2.2.2.1 h2 hℓ u

theorem nodeQuery_overwriteAtNode_same
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k k' : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound) (hk : k ∈ st.nodeDom L h1L hLL uL) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).nodeQuery scheme L h1L hLL uL k' =
      Function.update (st.nodeQuery scheme L h1L hLL uL) k (some qv) k' := by
  dsimp only [overwriteAtNode]
  rcases eq_or_ne L 1 with rfl | hL1
  · rw [nodeDom_one] at hk
    simp [overwriteRootAt, hk, updateRoot, funext (nodeQuery_one scheme st h1L hLL uL)]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · have h2 : 2 ≤ L := by omega
    rw [nodeDom_inner st h1L h2 hLlt hLL] at hk
    simp [hL1, hLlt, overwriteInnerAt, hk, nodeQuery_inner _ _ h1L h2 hLlt hLL,
      funext (nodeQuery_inner scheme st h1L h2 hLlt hLL uL)]
  · rw [nodeDom_depth] at hk
    simp [hL1, overwriteLeafAt, hk, updateLeaf, funext (nodeQuery_depth scheme st h1L hLL uL)]

theorem nodeQuery_overwriteAtNode_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    (qv : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k' : Fin (2 ^ P.idBits ℓ)) (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    (st.overwriteAtNode scheme L h1L hLL uL k qv).nodeQuery scheme ℓ h1 hℓ u k' =
      st.nodeQuery scheme ℓ h1 hℓ u k' :=
  (st.overwriteAtNode_frame scheme h1L hLL uL k qv).2.2.2.2 h1 hℓ u k' hdiff

/-- Overwrite loop scanning root-to-leaf for the stored level of an active key (`Section 5.3`). -/
noncomputable def rawOverwriteLoop
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (v_new : Fin P.valBound) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (c : P.LevelCoord ℓ) : P.TreeState :=
  match st.nodeQuery scheme ℓ h1 hℓ c.node c.id with
  | some (q, _) =>
    if q == c.quot then
      st.overwriteAtNode scheme ℓ h1 hℓ c.node c.id (q, v_new)
    else if hlt : ℓ < P.depth then
      st.rawOverwriteLoop scheme v_new (ℓ + 1) (by omega) hlt
        (st.seeds.stepCoordEquiv h1 hlt c)
    else st
  | none =>
    if hlt : ℓ < P.depth then
      st.rawOverwriteLoop scheme v_new (ℓ + 1) (by omega) hlt
        (st.seeds.stepCoordEquiv h1 hlt c)
    else st
termination_by P.depth - ℓ

/-- Overwrite an active padded key `x ∈ P.paddedDom d` with `v_new : Fin P.valBound`. -/
noncomputable def rawOverwrite
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v_new : Fin P.valBound) : P.TreeState :=
  st.rawOverwriteLoop scheme v_new 1 le_rfl (Nat.one_le_of_lt P.two_le_depth)
    (st.seeds.levelOneCoordEquiv x)

private theorem rawOverwriteLoop_preserves
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (v_new : Fin P.valBound) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (c : P.LevelCoord ℓ) :
    (st.rawOverwriteLoop scheme v_new ℓ h1 hℓ c).sentCount = st.sentCount ∧
    (st.rawOverwriteLoop scheme v_new ℓ h1 hℓ c).seeds = st.seeds ∧
    ∀ {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)),
      (st.rawOverwriteLoop scheme v_new ℓ h1 hℓ c).nodeWait j h2 hj u = st.nodeWait j h2 hj u := by
  induction ℓ using (_root_.measure fun ℓ => P.depth - ℓ).wf.induction with
  | h ℓ ih =>
    rw [rawOverwriteLoop]
    split <;> split_ifs <;> first
      | exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
      | exact ih (ℓ + 1) (show P.depth - (ℓ + 1) < P.depth - ℓ by omega) (by omega) ‹_› _
      | exact ⟨by simp, by simp, fun _ _ _ => by simp⟩

theorem sentCount_rawOverwrite
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v_new : Fin P.valBound) :
    (st.rawOverwrite scheme x v_new).sentCount = st.sentCount :=
  (st.rawOverwriteLoop_preserves scheme v_new 1 le_rfl
    (Nat.one_le_of_lt P.two_le_depth) _).1

theorem seeds_rawOverwrite
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v_new : Fin P.valBound) :
    (st.rawOverwrite scheme x v_new).seeds = st.seeds :=
  (st.rawOverwriteLoop_preserves scheme v_new 1 le_rfl
    (Nat.one_le_of_lt P.two_le_depth) _).2.1

/-- Overwriting a key leaves every waiting list unchanged. -/
@[simp]
theorem nodeWait_rawOverwrite
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v_new : Fin P.valBound)
    {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    (st.rawOverwrite scheme x v_new).nodeWait j h2 hj u = st.nodeWait j h2 hj u :=
  (st.rawOverwriteLoop_preserves scheme v_new 1 le_rfl
    (Nat.one_le_of_lt P.two_le_depth) _).2.2 h2 hj u

private theorem rawOverwriteLoop_of_storeLvl_ne
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (v_new : Fin P.valBound) {m : ℕ} (h1 : 1 ≤ m) (hmd : m ≤ P.depth)
    (hne : storeLvl x ≠ m) :
    st.rawOverwriteLoop scheme v_new m h1 hmd (st.seeds.levelCoordEquiv m h1 hmd x) =
      if hlt : m < P.depth then
        st.rawOverwriteLoop scheme v_new (m + 1) (Nat.le_succ_of_le h1) hlt
          (st.seeds.levelCoordEquiv (m + 1) (Nat.le_succ_of_le h1) hlt x)
      else st := by
  have hnm := nodeQuery_match_iff hwf h1 hmd x
  rw [ite_eq_right hne] at hnm
  simp only [SeedAssignment.idAt, SeedAssignment.quotAt] at hnm
  rw [rawOverwriteLoop, st.seeds.levelCoordEquiv_node h1 hmd x]
  have hstep (hlt : m < P.depth) :
      st.seeds.stepCoordEquiv h1 hlt (st.seeds.levelCoordEquiv m h1 hmd x) =
        st.seeds.levelCoordEquiv (m + 1) (Nat.le_succ_of_le h1) hlt x := by
    rw [st.seeds.levelCoordEquiv_succ h1 hlt, Equiv.trans_apply]
  rcases hqm : st.nodeQuery scheme m h1 hmd (st.seeds.nodeAt m hmd x)
      (st.seeds.levelCoordEquiv m h1 hmd x).id with _ | ⟨q, _⟩
  · by_cases hlt : m < P.depth
    · simp only [hlt, ↓reduceDIte, hstep hlt]
    · simp only [hlt, ↓reduceDIte]
  · simp only [hqm, beq_iff_eq] at hnm ⊢
    have hq : q ≠ (st.seeds.levelCoordEquiv m h1 hmd x).quot := fun he => by
      rw [ite_eq_left he] at hnm
      cases hnm
    by_cases hlt : m < P.depth
    · simp only [hq, ↓reduceIte, hlt, ↓reduceDIte, hstep hlt]
    · simp only [hq, ↓reduceIte, hlt, ↓reduceDIte]

/-- Under `WellFormedPadded`, `rawOverwrite` on an active key `x ∈ P.paddedDom d` reduces to a
single `overwriteAtNode` at `storeLvl x`. -/
theorem rawOverwrite_eq_overwriteAtNode
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∈ P.paddedDom d) (v_new : Fin P.valBound) :
    let L := storeLvl x
    have hb := hwf.storeLvl_bounds x hx
    st.rawOverwrite scheme x v_new =
      st.overwriteAtNode scheme L hb.1 hb.2 (st.seeds.nodeAt L hb.2 x)
        (st.seeds.idAt L hb.1 hb.2 x) (st.seeds.quotAt L hb.1 hb.2 x, v_new) := by
  obtain ⟨hlo_x, hhi_x⟩ := hwf.storeLvl_bounds x hx
  set L := storeLvl x
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d x).mp hx)
  have hgen {m : ℕ} (h1 : 1 ≤ m) (hmL : m ≤ L) :
      st.rawOverwriteLoop scheme v_new m h1 (hmL.trans hhi_x)
        (st.seeds.levelCoordEquiv m h1 (hmL.trans hhi_x) x) =
      st.overwriteAtNode scheme L hlo_x hhi_x (st.seeds.nodeAt L hhi_x x)
        (st.seeds.idAt L hlo_x hhi_x x) (st.seeds.quotAt L hlo_x hhi_x x, v_new) := by
    induction hmL using Nat.decreasingInduction with
    | self =>
      have hcoord : st.seeds.levelCoordEquiv L h1 hhi_x x =
          ⟨st.seeds.nodeAt L hhi_x x, st.seeds.idAt L h1 hhi_x x,
            st.seeds.quotAt L h1 hhi_x x⟩ :=
        LevelCoord.ext (st.seeds.levelCoordEquiv_node h1 hhi_x x) rfl rfl
      rw [rawOverwriteLoop]
      simp only [hcoord, hwf.query_eq_of_storeLvl L h1 hhi_x _ x vx hvx rfl rfl,
        beq_self_eq_true, ↓reduceIte]
    | of_succ m hm_lt ih =>
      rw [rawOverwriteLoop_of_storeLvl_ne hwf v_new h1 (hm_lt.le.trans hhi_x) (by omega),
        dite_eq_left (hm_lt.trans_le hhi_x)]
      exact ih (Nat.le_succ_of_le h1)
  simpa only [rawOverwrite, ← st.seeds.levelCoordEquiv_one] using hgen le_rfl hlo_x

/-- Under `WellFormedPadded`, `rawOverwrite` on an absent key `x ∉ P.paddedDom d` leaves `st`
unchanged. -/
theorem rawOverwrite_eq_self_of_notMem
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∉ P.paddedDom d) (v_new : Fin P.valBound) :
    st.rawOverwrite scheme x v_new = st := by
  have hsl0 := hwf.storeLvl_outside x hx
  have hgen {m : ℕ} (h1 : 1 ≤ m) (hmd : m ≤ P.depth) :
      st.rawOverwriteLoop scheme v_new m h1 hmd (st.seeds.levelCoordEquiv m h1 hmd x) = st := by
    induction hmd using Nat.decreasingInduction with
    | self =>
      rw [rawOverwriteLoop_of_storeLvl_ne hwf v_new h1 le_rfl (by omega),
        dite_eq_right (lt_irrefl _)]
    | of_succ m hm_lt ih =>
      rw [rawOverwriteLoop_of_storeLvl_ne hwf v_new h1 hm_lt.le (by omega),
        dite_eq_left hm_lt]
      exact ih (Nat.le_succ_of_le h1)
  simpa only [rawOverwrite, ← st.seeds.levelCoordEquiv_one] using
    hgen le_rfl (Nat.one_le_of_lt P.two_le_depth)

theorem wellFormedPadded_rawOverwrite
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx : x ∈ P.paddedDom d) (v_new : Fin P.valBound) :
    (st.rawOverwrite scheme x v_new).WellFormedPadded scheme
      (Function.update d x (some v_new)) storeLvl := by
  have hdom_upd : P.paddedDom (Function.update d x (some v_new)) = P.paddedDom d := by
    rw [P.paddedDom_update_some, insert_eq_of_mem hx]
  obtain ⟨hlo_x, hhi_x⟩ := hwf.storeLvl_bounds x hx
  set L := storeLvl x
  let st_target := st.overwriteAtNode scheme L hlo_x hhi_x
    (st.seeds.nodeAt L hhi_x x) (st.seeds.idAt L hlo_x hhi_x x)
    (st.seeds.quotAt L hlo_x hhi_x x, v_new)
  have hmemL :
      st.seeds.idAt L hlo_x hhi_x x ∈ st.nodeDom L hlo_x hhi_x (st.seeds.nodeAt L hhi_x x) := by
    rw [hwf.dom_eq L hlo_x hhi_x]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩, rfl⟩)
  have heq_target : st.rawOverwrite scheme x v_new = st_target :=
    rawOverwrite_eq_overwriteAtNode hwf hx v_new
  rw [heq_target]
  exact
    { goodSeeds := by simpa [st_target, hdom_upd] using hwf.goodSeeds
      storeLvl_bounds := by simpa [hdom_upd] using hwf.storeLvl_bounds
      storeLvl_outside := by simpa [hdom_upd] using hwf.storeLvl_outside
      dom_eq := fun ℓ h1' hℓ' u => by simpa [st_target, hdom_upd] using hwf.dom_eq ℓ h1' hℓ' u
      inner_full := fun ℓ h2' hlt' u => by
        simpa only [← nodeDom_inner _ (by omega) h2' hlt' hlt'.le, st_target,
          nodeDom_overwriteAtNode] using hwf.inner_full ℓ h2' hlt' u
      wait_dom_eq := fun ℓ h2' hℓ' u => by
        simpa [st_target, hdom_upd] using hwf.wait_dom_eq ℓ h2' hℓ' u
      wait_lookup_eq := fun ℓ h2' hℓ' u y hy hsly => by
        simp only [st_target, seeds_overwriteAtNode, hdom_upd] at hy
        simpa [st_target] using hwf.wait_lookup_eq ℓ h2' hℓ' u y hy hsly
      query_eq_of_storeLvl := fun ℓ h1' hℓ' u y vy hdy hny hsly => by
        simp only [st_target, seeds_overwriteAtNode] at hny ⊢
        rcases eq_or_ne y x with rfl | hyx
        · obtain rfl : ℓ = L := hsly.symm
          obtain ⟨rfl, rfl⟩ : vy = v_new ∧ u = st.seeds.nodeAt L hhi_x y :=
            ⟨Option.some.inj (Function.update_self y (some v_new) d ▸ hdy).symm, hny.symm⟩
          rw [st.nodeQuery_overwriteAtNode_same _ _ _ _ _ _ _ hmemL, Function.update_self]
        · rw [Function.update_of_ne hyx] at hdy
          have hy_old := hwf.query_eq_of_storeLvl ℓ h1' hℓ' u y vy hdy hny hsly
          by_cases hsame : ∃ h_eq : ℓ = L, h_eq ▸ u = st.seeds.nodeAt L hhi_x x
          · obtain ⟨rfl, rfl⟩ := hsame
            have hid_ne := (st.seeds.injOn_idAt_activeAt hwf.goodSeeds hlo_x hhi_x _).ne
              (SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdy], hny⟩)
              (SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩) hyx
            rw [st.nodeQuery_overwriteAtNode_same _ _ _ _ _ _ _ hmemL,
              Function.update_of_ne hid_ne, hy_old]
          · rw [st.nodeQuery_overwriteAtNode_other _ _ _ _ _ _ h1' hℓ' u _
              (not_exists.mp hsame), hy_old] }

end TreeSchedule.TreeState

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
