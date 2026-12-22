/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.Foundations.Data.Finset.Rank
import CslibFrontier.Tactic.StrideOmega

/-!
# Bitstream Waiting-List Extraction and Canonical Rebuild `WaitEntries`

Word-RAM bitstream waiting-list extraction and canonical leaf-order rebuild transitions toward
`#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5), building directly on the pure
scheme-independent waiting-list tracking API (`WaitEntries`, `waitEntriesOf`,
`leafDomOfWaitEntries`, `storeLvlOfWaitEntries`, `stepWaitNormalInsert`, `stepWaitDeleteAt`, and
normal-path / prefix-delete / frame transitions) in
`CslibFrontier/DataStructure/Dictionary/SubconstantRedundancy/BridgeMath.lean`:

1. **Bitstream waiting-list extraction (`extractWaitList`, `extractWaitEntries`)**: reads raw
   `(id_cur, id_prev)` entry lists directly from the packed bitstream (`WaitingListRep`), proves
   slice congruence (`extractWaitList_congr`), and proves representation recovery
   (`extractWaitList_of_rep`, `extractWaitEntries_of_treeMemRep`).
2. **Canonical leaf ordering and rebuild `WaitEntries` (`canonLeafKey`, `canonLeafSortedList`,
   `canonUnplacedDown`, `rawWaitFromSorted`, `canonSubtreeWaitEntries`, `canonFullWait`,
   `canonDrainedExtLvl`, `stepWaitSubtreeRehash`)**: orders leaf-routed active keys
   lexicographically by `(nodeAt depth, idAt depth)`, proves strict ordering and uniqueness of
   leaf-key-sorted listings (`pairwise_canonLeafSortedList`, `list_ofFn_eq_canonLeafSortedList`),
   bottom-up overflow monotonicity and empty-overflow capacity bounds (`canonUnplacedDown_antitone`,
   `canonUnplacedDown_eq_empty_of_card_le`), waiting-list membership, length, and zero-overflow
   vanishing (`mem_rawWaitFromSorted_iff`, `length_rawWaitFromSorted`,
   `canonSubtreeWaitEntries_eq_rawWaitFromSorted`, `canonFullWait_eq_nil_of_card_le`), drained
   external-level recovery (`canonDrainedExtLvl_of_getElem?`), and frame / strict-ancestor
   characterizations for `stepWaitSubtreeRehash` (`stepWaitSubtreeRehash_outside`,
   `mem_stepWaitSubtreeRehash_strictAncestor_iff`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.extractWaitList`,
  `extractWaitEntries`: bitstream waiting-list extractors into raw `(id_cur, id_prev)` lists.
* `canonLeafKey`, `canonLeafSortedList`: lexicographic leaf ordering key and canonical sorted item
  list.
* `canonUnplacedDown`, `rawWaitFromSorted`: canonical bottom-up overflow placement via
  `Finset.orderedRank` and per-node waiting-list recovery.
* `canonSubtreeWaitEntries`, `canonFullWait`, `canonDrainedExtLvl`, `stepWaitSubtreeRehash`:
  scheme-independent waiting-list snapshots for full-tree and localized subtree rebuilds.

## Main results

* `extractWaitList_congr`, `extractWaitList_of_rep`, `extractWaitEntries_of_treeMemRep`: bitstream
  congruence and exact `WaitingListRep` / `TreeMemRep` recovery into `waitEntriesOf`.
* `canonLeafKey_le_iff`, `canonLeafKey_injOn`, `pairwise_canonLeafSortedList`,
  `list_ofFn_eq_canonLeafSortedList`: lexicographic comparison, injectivity, strict leaf-key
  ordering, and uniqueness of canonical leaf-sorted listings.
* `canonUnplacedDown_antitone`, `canonUnplacedDown_eq_empty_of_card_le`: monotonicity and
  under-capacity vanishing of bottom-up overflow sets.
* `mem_rawWaitFromSorted_iff`, `length_rawWaitFromSorted`,
  `canonSubtreeWaitEntries_eq_rawWaitFromSorted`, `canonFullWait_eq_nil_of_card_le`: exact
  waiting-list membership and length, canonical snapshot invariance, and full-tree vanishing under
  a single-node capacity bound.
* `canonDrainedExtLvl_of_getElem?`, `stepWaitSubtreeRehash_outside`,
  `mem_stepWaitSubtreeRehash_strictAncestor_iff`: drained external-level recovery, outside-subtree
  frame preservation, and strict-ancestor membership characterization for `stepWaitSubtreeRehash`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-! ## Section 1: Bitstream `WaitEntries` Extraction -/

/-- Extract the raw `(id_cur, id_prev)` entry list of a waiting list represented at `e` in `mem`. -/
@[expose] def extractWaitList (e : WaitListEnv) (mem : ℕ → ℕ) : List (ℕ × ℕ) :=
  let cnt := readBitsAt e.streamBase e.waitBitOff e.cntBits e.w mem
  let keys := readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem
  let vals := readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w mem
  (List.range cnt).map fun j =>
    (laneGet (e.idCurBits + 4) keys j - 1, laneGet e.idPrevBits vals j)

/-- Extract raw waiting-list entry lists for all tree levels `2 ≤ ℓ ≤ P.depth` and nodes
`u < P.numNodes ℓ` from `mem` (returning `[]` out of range). -/
@[expose] def extractWaitEntries (P : TreeSchedule) (w streamBase : ℕ) (mem : ℕ → ℕ) :
    WaitEntries := fun ℓ u =>
  if 2 ≤ ℓ ∧ ℓ ≤ P.depth ∧ u < P.numNodes ℓ then
    extractWaitList (nodeWaitEnv P w streamBase ℓ u) mem
  else []

/-- `extractWaitList` depends only on the slice `[e.waitBitOff, e.waitBitOff + waitSliceBits e)`. -/
theorem extractWaitList_congr {e : WaitListEnv} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ off wd, e.waitBitOff ≤ off → off + wd ≤ e.waitBitOff + waitSliceBits e →
      readBitsAt e.streamBase off wd e.w mem₁ = readBitsAt e.streamBase off wd e.w mem₂) :
    extractWaitList e mem₁ = extractWaitList e mem₂ := by
  obtain ⟨hc, hk1, hk2, hv1, hv2⟩ :
      e.waitBitOff + e.cntBits ≤ e.waitBitOff + waitSliceBits e ∧
      e.waitBitOff ≤ waitKeysOff e ∧
      waitKeysOff e + e.cap * (e.idCurBits + 4) ≤ e.waitBitOff + waitSliceBits e ∧
      e.waitBitOff ≤ waitValsOff e ∧
      waitValsOff e + e.cap * e.idPrevBits ≤ e.waitBitOff + waitSliceBits e := by
    dsimp only [waitKeysOff, waitValsOff, waitSliceBits]
    omega
  dsimp only [extractWaitList]
  rw [heq e.waitBitOff e.cntBits le_rfl hc,
    heq (waitKeysOff e) (e.cap * (e.idCurBits + 4)) hk1 hk2,
    heq (waitValsOff e) (e.cap * e.idPrevBits) hv1 hv2]

/-- `extractWaitList` recovers the raw `(id_cur, id_prev)` entries of `wl` whenever
`WaitingListRep e wl mem` holds. -/
theorem extractWaitList_of_rep {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (hrep : WaitingListRep e wl mem) :
    extractWaitList e mem = wl.entries.map fun p => (p.1.val, p.2.val) := by
  dsimp only [extractWaitList]
  rw [hrep.cnt_eq]
  refine List.ext_getElem ?_ fun j hj1 _ => ?_
  · rw [List.length_map, List.length_range, List.length_map]
  · have hj : j < wl.entries.length := by
      rwa [List.length_map, List.length_range] at hj1
    rw [List.getElem_map, List.getElem_range, List.getElem_map,
      hrep.key_lane_eq j hj, hrep.val_lane_eq j hj]
    exact Prod.ext (Nat.add_sub_cancel _ 1) rfl

/-- Under `TreeMemRep`, `extractWaitEntries` equals `waitEntriesOf`. -/
theorem extractWaitEntries_of_treeMemRep {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem) :
    extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase mem =
      waitEntriesOf (canonicalSchedule h) st := by
  funext ℓ u
  dsimp only [extractWaitEntries, waitEntriesOf]
  split_ifs with hc
  · exact extractWaitList_of_rep (hrep.waitRep ℓ hc.1 hc.2.1 ⟨u, hc.2.2⟩)
  · rfl

/-! ## Section 2: Canonical Leaf Ordering and Rebuild `WaitEntries` -/

/-- Lexicographic integer key `(nodeAt depth x, idAt depth x)` ordering leaf-routed items. -/
@[expose] noncomputable def canonLeafKey (P : TreeSchedule) (g : P.SeedAssignment)
    (x : Fin P.paddedUniv) : ℕ :=
  (g.nodeAt P.depth le_rfl x).val * 2 ^ P.idBits P.depth +
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val

/-- `canonLeafKey` compares lexicographically on `(nodeAt depth, idAt depth)`. -/
theorem canonLeafKey_le_iff (P : TreeSchedule) (g : P.SeedAssignment)
    (x y : Fin P.paddedUniv) :
    canonLeafKey P g x ≤ canonLeafKey P g y ↔
      (g.nodeAt P.depth le_rfl x).val < (g.nodeAt P.depth le_rfl y).val ∨
        ((g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val ∧
         (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val ≤
           (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val) := by
  dsimp only [canonLeafKey]
  have hix := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).isLt
  have hiy := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).isLt
  rcases lt_trichotomy (g.nodeAt P.depth le_rfl x).val (g.nodeAt P.depth le_rfl y).val with
    hlt | heq | hgt
  · exact ⟨fun _ => Or.inl hlt, fun _ => by stride_omega⟩
  · rw [heq]
    exact ⟨fun h => Or.inr ⟨rfl, by omega⟩, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
  · exact ⟨fun h => absurd h (by stride_omega), fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩

/-- Under good leaf-ID injectivity on every leaf under `(lvl0, u₀)`, `canonLeafKey` is injective on
`g.activeAt S lvl0 hlvl0 u₀`. -/
theorem canonLeafKey_injOn {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)}
    (hinj_leaf : ∀ u : Fin (P.numNodes P.depth), P.InSubtree lvl0 u₀ P.depth u →
      Set.InjOn (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)
        (g.activeAt S P.depth le_rfl u)) :
    Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀) := by
  intro x hx y hy hkeq
  have h1 := (canonLeafKey_le_iff P g x y).mp hkeq.le
  have h2 := (canonLeafKey_le_iff P g y x).mp hkeq.ge
  have hne : (g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val := by omega
  have hie : (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val =
      (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val := by omega
  let u := g.nodeAt P.depth le_rfl x
  have hsub : P.InSubtree lvl0 u₀ P.depth u := by
    refine ⟨hlvl0, ?_⟩
    rw [g.ancestorAt_nodeAt hlvl0 le_rfl x]
    exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2
  have hx_u : x ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1, rfl⟩
  have hy_u : y ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy).1, (Fin.ext hne).symm⟩
  exact hinj_leaf u hsub hx_u hy_u (Fin.ext hie)

/-- Canonical list of `g.activeAt S lvl0 hlvl0 u₀` sorted in strictly increasing order of
`canonLeafKey`. When `canonLeafKey` is not injective on that active set, it selects one
`Classical.choose` representative per distinct `canonLeafKey` value; under injectivity it lists
every active key uniquely. -/
@[expose] noncomputable def canonLeafSortedList (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : List (Fin P.paddedUniv) :=
  let A := g.activeAt S lvl0 hlvl0 u₀
  ((A.image (canonLeafKey P g)).sort (· ≤ ·)).filterMap fun k =>
    if h : ∃ x ∈ A, canonLeafKey P g x = k then some h.choose else none

/-- Every element of `canonLeafSortedList` belongs to `g.activeAt S lvl0 hlvl0 u₀`. -/
theorem mem_activeAt_of_mem_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {x : Fin P.paddedUniv}
    (hx : x ∈ canonLeafSortedList P g S lvl0 hlvl0 u₀) :
    x ∈ g.activeAt S lvl0 hlvl0 u₀ := by
  obtain ⟨_, _, hpk⟩ := List.mem_filterMap.mp hx
  split_ifs at hpk with hex
  cases hpk
  exact hex.choose_spec.1

/-- `canonLeafSortedList` is strictly increasing with respect to `canonLeafKey`. -/
theorem pairwise_canonLeafSortedList (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) :
    (canonLeafSortedList P g S lvl0 hlvl0 u₀).Pairwise
      fun a b => canonLeafKey P g a < canonLeafKey P g b := by
  refine ((g.activeAt S lvl0 hlvl0 u₀).image (canonLeafKey P g)).sortedLT_sort.pairwise.filterMap
    _ fun k₁ k₂ hlt a ha b hb => ?_
  split_ifs at ha with h1
  split_ifs at hb with h2
  cases ha
  cases hb
  exact h1.choose_spec.2.symm ▸ h2.choose_spec.2.symm ▸ hlt

/-- Any injective listing `xk : Fin len → Fin P.paddedUniv` of `g.activeAt S lvl0 hlvl0 u₀` that is
monotone in `canonLeafKey` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`. -/
theorem list_ofFn_eq_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂)) :
    List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀ := by
  let A := g.activeAt S lvl0 hlvl0 u₀
  have hmem_ofFn : ∀ x, x ∈ List.ofFn xk ↔ x ∈ A := fun x => by
    dsimp only [A]
    rw [List.mem_ofFn, ← hxk_img, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  have hp_ofFn :
      (List.ofFn xk).Pairwise fun a b => canonLeafKey P g a < canonLeafKey P g b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hle := hxk_mono ⟨i, hi⟩ ⟨j, hj⟩ hij.le
    have hne : xk ⟨i, hi⟩ ≠ xk ⟨j, hj⟩ := fun he =>
      Nat.ne_of_lt hij (congrArg Fin.val (hxk_inj he))
    have hkne : canonLeafKey P g (xk ⟨i, hi⟩) ≠ canonLeafKey P g (xk ⟨j, hj⟩) := fun hke =>
      hne (hinj_key ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
        ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩)) hke)
    omega
  have hmem_can : ∀ x, x ∈ canonLeafSortedList P g S lvl0 hlvl0 u₀ ↔ x ∈ A := fun x => by
    refine ⟨mem_activeAt_of_mem_canonLeafSortedList, fun hx => ?_⟩
    rw [canonLeafSortedList, List.mem_filterMap]
    refine ⟨canonLeafKey P g x, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hx), ?_⟩
    have hex : ∃ y ∈ A, canonLeafKey P g y = canonLeafKey P g x := ⟨x, hx, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg some (hinj_key hex.choose_spec.1 hx hex.choose_spec.2)
  have hp_can := pairwise_canonLeafSortedList P g S lvl0 hlvl0 u₀
  have hperm : (List.ofFn xk).Perm (canonLeafSortedList P g S lvl0 hlvl0 u₀) :=
    (List.perm_ext_iff_of_nodup (hp_ofFn.imp fun h he => Nat.ne_of_lt h (congrArg _ he))
      (hp_can.imp fun h he => Nat.ne_of_lt h (congrArg _ he))).mpr fun x =>
      (hmem_ofFn x).trans (hmem_can x).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (Nat.lt_asymm h1 h2).elim) hp_ofFn hp_can

/-- Canonical bottom-up overflow set after placing the first `rem` levels from `P.depth` upward. -/
@[expose] noncomputable def canonUnplacedDown (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) : (rem : ℕ) → rem ≤ P.depth → Finset (Fin len)
  | 0, _ => Finset.univ
  | rem + 1, hrem =>
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let m := P.depth - rem
    have hm : m ≤ P.depth := Nat.sub_le _ _
    U.filter fun k =>
      P.tableCap m ≤ (U.filter fun i => g.nodeAt m hm (xk i) = g.nodeAt m hm (xk k)).orderedRank k

/-- Bottom-up overflow sets shrink monotonically as more levels are placed (`rem₁ ≤ rem₂`). -/
theorem canonUnplacedDown_antitone (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) {rem₁ rem₂ : ℕ} (hle : rem₁ ≤ rem₂)
    (hrem₂ : rem₂ ≤ P.depth) :
    canonUnplacedDown P g xk rem₂ hrem₂ ⊆
      canonUnplacedDown P g xk rem₁ (hle.trans hrem₂) := by
  revert hrem₂
  induction rem₂, hle using Nat.le_induction with
  | base => exact fun _ => Finset.Subset.rfl
  | succ r _ ih => exact fun h => (Finset.filter_subset _ _).trans (ih (Nat.le_of_succ_le h))

/-- If every node at level `m = P.depth - rem` has at most `P.tableCap m` indices remaining in
`canonUnplacedDown P g xk rem _`, then `canonUnplacedDown P g xk (rem + 1) hrem` is empty. -/
theorem canonUnplacedDown_eq_empty_of_card_le {P : TreeSchedule} {g : P.SeedAssignment} {len : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {rem : ℕ} (hrem : rem + 1 ≤ P.depth)
    (hcap : ∀ u : Fin (P.numNodes (P.depth - rem)),
      ((canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
        g.nodeAt (P.depth - rem) (Nat.sub_le _ _) (xk i) = u).card ≤
        P.tableCap (P.depth - rem)) :
    canonUnplacedDown P g xk (rem + 1) hrem = ∅ := by
  rw [canonUnplacedDown, Finset.filter_eq_empty_iff]
  intro k hk
  set F := (canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
    g.nodeAt (P.depth - rem) (Nat.sub_le _ _) (xk i) =
      g.nodeAt (P.depth - rem) (Nat.sub_le _ _) (xk k)
  have hlt : F.orderedRank k < F.card :=
    Finset.mem_range.mp (Finset.image_orderedRank F ▸
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk, rfl⟩))
  exact Nat.not_le.mpr (hlt.trans_le (hcap (g.nodeAt (P.depth - rem) (Nat.sub_le _ _) (xk k))))

/-- Canonical waiting-list entry list produced for node `(j, u)` on a sorted item function `xk`. -/
@[expose] noncomputable def rawWaitFromSorted (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) : List (ℕ × ℕ) :=
  let hrem : P.depth - j + 1 ≤ P.depth :=
    Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
      (Nat.lt_of_lt_of_le Nat.zero_lt_two h2j))
  let U_j1 := canonUnplacedDown P g xk (P.depth - j + 1) hrem
  let OV_u := U_j1.filter fun i => g.nodeAt j hj (xk i) = u
  ((List.finRange len).filter fun i => decide (i ∈ OV_u)).reverse.map fun i =>
    ((g.idAt j (Nat.one_le_of_lt h2j) hj (xk i)).val,
      (g.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk i)).val)

/-- Exact membership characterization of `rawWaitFromSorted`. -/
theorem mem_rawWaitFromSorted_iff {P : TreeSchedule} {g : P.SeedAssignment} {len : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) {idCur idPrev : ℕ} :
    (idCur, idPrev) ∈ rawWaitFromSorted P g xk j h2j hj u ↔
      ∃ i ∈ canonUnplacedDown P g xk (P.depth - j + 1)
          (Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two h2j))),
        g.nodeAt j hj (xk i) = u ∧
        (g.idAt j (Nat.one_le_of_lt h2j) hj (xk i)).val = idCur ∧
        (g.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk i)).val =
          idPrev := by
  dsimp only [rawWaitFromSorted]
  simp only [List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨i, ⟨hi, hu⟩, h1, h2⟩ => ⟨i, hi, hu, h1, h2⟩,
    fun ⟨i, hi, hu, h1, h2⟩ => ⟨i, ⟨hi, hu⟩, h1, h2⟩⟩

/-- The length of `rawWaitFromSorted` at `(j, u)` equals the number of overflow indices routing to
`(j, u)`. -/
theorem length_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment} {len : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) :
    (rawWaitFromSorted P g xk j h2j hj u).length =
      ((canonUnplacedDown P g xk (P.depth - j + 1)
          (Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (Nat.lt_of_lt_of_le Nat.zero_lt_two h2j)))).filter
        fun i => g.nodeAt j hj (xk i) = u).card := by
  dsimp only [rawWaitFromSorted]
  rw [List.length_map, List.length_reverse]
  set OV := (canonUnplacedDown P g xk (P.depth - j + 1) _).filter fun i => g.nodeAt j hj (xk i) = u
  have hnd : ((List.finRange len).filter fun i => decide (i ∈ OV)).Nodup :=
    (List.nodup_finRange len).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Canonical waiting-list entries produced from `canonLeafSortedList P g S lvl0 hlvl0 u₀`,
evaluated via `rawWaitFromSorted` at every in-range node `(j, v)` (`2 ≤ j ≤ P.depth`, including
`j < lvl0`) and returning `[]` out of range. -/
@[expose] noncomputable def canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : WaitEntries :=
  let xs := canonLeafSortedList P g S lvl0 hlvl0 u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      let ⟨h2, hj, hv⟩ := hc
      rawWaitFromSorted P g xk j h2 hj ⟨v, hv⟩
    else []

/-- For any injective `canonLeafKey`-monotone listing `xk` of `g.activeAt S lvl0 hlvl0 u₀`,
`canonSubtreeWaitEntries` at every in-range node `(j, u)` equals `rawWaitFromSorted` on `xk`. -/
theorem canonSubtreeWaitEntries_eq_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂))
    {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    canonSubtreeWaitEntries P g S lvl0 hlvl0 u₀ j u.val =
      rawWaitFromSorted P g xk j h2j hj u := by
  dsimp only [canonSubtreeWaitEntries]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩]
  exact congrArg (fun ⟨_, f⟩ => rawWaitFromSorted P g f j h2j hj u)
    (List.ofFn_inj'.mp (List.ofFn_getElem.trans
      (list_ofFn_eq_canonLeafSortedList hinj_key hxk_inj hxk_img hxk_mono).symm))

/-- Full-tree canonical waiting-list snapshot after initialization or global rehash (`lvl0 = 1` on
every level-`1` root subtree). Completely determined by `(P, g, S)` without `scheme` or history. -/
@[expose] noncomputable def canonFullWait (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) : WaitEntries := fun j v =>
  if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
    let ⟨h2, _, hv⟩ := hc
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2) ⟨v, hv⟩
    canonSubtreeWaitEntries P g S 1 (Nat.one_le_of_lt P.two_le_depth) u₁ j v
  else []

/-- At every in-range node `(j, u)` (`2 ≤ j ≤ P.depth`), `canonFullWait` restricts to the
canonical waiting-list snapshot of `u`'s level-`1` root subtree. -/
theorem canonFullWait_eq_canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) :
    canonFullWait P g S j u.val =
      canonSubtreeWaitEntries P g S 1 (Nat.one_le_of_lt P.two_le_depth)
        (P.ancestorAt (Nat.one_le_of_lt h2j) u) j u.val := by
  dsimp only [canonFullWait]
  exact dite_eq_left ⟨h2j, hj, u.isLt⟩

/-- If node `(j, u)` (`2 ≤ j ≤ P.depth`) has at most `P.tableCap j` active keys, then
`canonFullWait P g S j u.val = []`. -/
theorem canonFullWait_eq_nil_of_card_le {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) (hcap : (g.activeAt S j hj u).card ≤ P.tableCap j) :
    canonFullWait P g S j u.val = [] := by
  rw [canonFullWait_eq_canonSubtreeWaitEntries P g S h2j hj u]
  dsimp only [canonSubtreeWaitEntries]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩]
  set u₁ := P.ancestorAt (Nat.one_le_of_lt h2j) u
  set xs := canonLeafSortedList P g S 1 (Nat.one_le_of_lt P.two_le_depth) u₁
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  have hnd : xs.Nodup :=
    (pairwise_canonLeafSortedList P g S 1 (Nat.one_le_of_lt P.two_le_depth) u₁).imp
      fun h he => Nat.ne_of_lt h (congrArg _ he)
  have hxk_inj : Function.Injective xk := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  refine List.eq_nil_of_length_eq_zero ?_
  rw [length_rawWaitFromSorted h2j hj u, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rw [canonUnplacedDown] at hk
  obtain ⟨hkU, hrank⟩ := Finset.mem_filter.mp hk
  intro hku
  set U := canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)
  have hle : ∀ (m : ℕ) (hm : m ≤ P.depth), j = m →
      (U.filter fun i => g.nodeAt m hm (xk i) = g.nodeAt m hm (xk k)).orderedRank k <
        P.tableCap m := by
    rintro m hm rfl
    set F := U.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)
    have hlt : F.orderedRank k < F.card :=
      Finset.mem_range.mp (Finset.image_orderedRank F ▸
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hkU, rfl⟩))
    have hF_le : F.card ≤ (g.activeAt S j hj u).card := by
      rw [← Finset.card_image_of_injective F hxk_inj]
      refine Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi => ?_)
      have hact1 := mem_activeAt_of_mem_canonLeafSortedList (List.getElem_mem i.isLt)
      exact TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
        ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hact1).1,
          (Finset.mem_filter.mp hi).2.trans hku⟩
    exact hlt.trans_le (hF_le.trans hcap)
  exact Nat.not_le.mpr (hle (P.depth - (P.depth - j)) (Nat.sub_le _ _) (Nat.sub_sub_self hj).symm)
    hrank

/-- Canonical external-slot level `extLvl r` drained from `(we_pre ℓ₀ u₀)` during localized subtree
rehash for `1 ≤ ℓ₀ ≤ P.depth`. Returns `1` on an unmatched `some` entry or when the `r`-th lookup
is `none` with `opMode = 1`, and falls back to `0` when the lookup is `none` with `opMode ≠ 1`. -/
@[expose] noncomputable def canonDrainedExtLvl (P : TreeSchedule) (g_old : P.SeedAssignment)
    (S_pre : Finset (Fin P.paddedUniv)) (we_pre : WaitEntries) (opMode ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀)) (r : ℕ) : ℕ :=
  let A_pre := g_old.activeAt S_pre ℓ₀ hℓ₀ u₀
  match (we_pre ℓ₀ u₀.val)[r]? with
  | some (idVal, _) =>
    if h : ∃ y ∈ A_pre, (g_old.idAt ℓ₀ h1₀ hℓ₀ y).val = idVal then
      storeLvlOfWaitEntries P g_old we_pre h.choose
    else 1
  | none => if opMode = 1 then 1 else 0

/-- When `(we_pre ℓ₀ u₀.val)[r]?` records an active key `y` at `(ℓ₀, u₀)` and `g_old.idAt ℓ₀` is
injective on `g_old.activeAt S_pre ℓ₀ hℓ₀ u₀`, `canonDrainedExtLvl` recovers
`storeLvlOfWaitEntries P g_old we_pre y`. -/
theorem canonDrainedExtLvl_of_getElem? {P : TreeSchedule} {g_old : P.SeedAssignment}
    {S_pre : Finset (Fin P.paddedUniv)} {we_pre : WaitEntries} {opMode ℓ₀ r idVal prev : ℕ}
    {h1₀ : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ P.depth} {u₀ : Fin (P.numNodes ℓ₀)} {y : Fin P.paddedUniv}
    (hget : (we_pre ℓ₀ u₀.val)[r]? = some (idVal, prev))
    (hinj : Set.InjOn (g_old.idAt ℓ₀ h1₀ hℓ₀) (g_old.activeAt S_pre ℓ₀ hℓ₀ u₀))
    (hy : y ∈ g_old.activeAt S_pre ℓ₀ hℓ₀ u₀)
    (hid : (g_old.idAt ℓ₀ h1₀ hℓ₀ y).val = idVal) :
    canonDrainedExtLvl P g_old S_pre we_pre opMode ℓ₀ h1₀ hℓ₀ u₀ r =
      storeLvlOfWaitEntries P g_old we_pre y := by
  simp only [canonDrainedExtLvl, hget]
  have hex : ∃ w ∈ g_old.activeAt S_pre ℓ₀ hℓ₀ u₀, (g_old.idAt ℓ₀ h1₀ hℓ₀ w).val = idVal :=
    ⟨y, hy, hid⟩
  rw [dite_eq_left hex]
  exact congrArg (storeLvlOfWaitEntries P g_old we_pre)
    (hinj hex.choose_spec.1 hy (Fin.ext (hex.choose_spec.2.trans hid.symm)))

/-- Scheme-independent waiting-list transition for a localized subtree rehash at
`(ℓ₀, g_old.nodeAt ℓ₀ hℓ₀ key)`. Uses the Word-RAM register-tag convention `opMode = 1` (insert)
and `opMode = 2` (delete, erasing `key` from `S_old` and applying `stepWaitDeleteAt` when
`2 ≤ ℓ₀`); any other `opMode` tag falls back to keeping `we_old` and `S_old`. -/
@[expose] noncomputable def stepWaitSubtreeRehash (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) : WaitEntries :=
  let u₀ := g_old.nodeAt ℓ₀ hℓ₀ key
  let we_pre :=
    if opMode = 2 ∧ 2 ≤ ℓ₀ then
      stepWaitDeleteAt P we_old ℓ₀ u₀.val (g_old.idAt ℓ₀ h1₀ hℓ₀ key).val
    else we_old
  let S_pre := if opMode = 2 then S_old.erase key else S_old
  let xs := canonLeafSortedList P g_new S_new ℓ₀ hℓ₀ u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      let ⟨h2, hj, hv⟩ := hc
      let u : Fin (P.numNodes j) := ⟨v, hv⟩
      if P.InSubtree ℓ₀ u₀ j u then
        rawWaitFromSorted P g_new xk j h2 hj u
      else if hlt : j < ℓ₀ then
        if u = P.ancestorAt hlt.le u₀ then
          let hrem : P.depth - ℓ₀ + 1 ≤ P.depth :=
            Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) h1₀)
          let U_ext := canonUnplacedDown P g_new xk (P.depth - ℓ₀ + 1) hrem
          let extLvl := canonDrainedExtLvl P g_old S_pre we_pre opMode ℓ₀ h1₀ hℓ₀ u₀
          let pushed := ((List.finRange xs.length).filter fun i =>
            decide (i ∈ U_ext ∧ extLvl (U_ext.orderedRank i) < j)).reverse.map
            fun i => ((g_new.idAt j (Nat.one_le_of_lt h2) hj (xk i)).val,
              (g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj)
                (xk i)).val)
          let dropIds := (g_old.activeAt S_pre ℓ₀ hℓ₀ u₀).image
            fun y => (g_old.idAt j (Nat.one_le_of_lt h2) hj y).val
          pushed ++ (we_pre j v).filter fun p => decide (p.1 ∉ dropIds)
        else we_pre j v
      else we_pre j v
    else []

/-- Inside the rebuilt subtree `P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u`,
`stepWaitSubtreeRehash` equals `canonSubtreeWaitEntries` on the new seeds and domain. -/
theorem stepWaitSubtreeRehash_inSubtree (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) (hsub : P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u) :
    stepWaitSubtreeRehash P g_old g_new S_old S_new we_old opMode ℓ₀ h1₀ hℓ₀ key j u.val =
      canonSubtreeWaitEntries P g_new S_new ℓ₀ hℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u.val := by
  have hc : 2 ≤ j ∧ j ≤ P.depth ∧ u.val < P.numNodes j := ⟨h2j, hj, u.isLt⟩
  simp only [stepWaitSubtreeRehash, canonSubtreeWaitEntries, dite_eq_left hc, Fin.eta,
    ite_eq_left hsub]

/-- Outside the rebuilt subtree and off the strict ancestor path of `u₀ = g_old.nodeAt ℓ₀ hℓ₀ key`,
`stepWaitSubtreeRehash` preserves `we_old` at every in-range node `(j, u)`. -/
theorem stepWaitSubtreeRehash_outside (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j))
    (hnot_sub : ¬ P.InSubtree ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key) j u)
    (hnot_anc : ∀ hlt : j < ℓ₀, u ≠ P.ancestorAt hlt.le (g_old.nodeAt ℓ₀ hℓ₀ key)) :
    stepWaitSubtreeRehash P g_old g_new S_old S_new we_old opMode ℓ₀ h1₀ hℓ₀ key j u.val =
      we_old j u.val := by
  have hne_anc : ∀ hle : j ≤ ℓ₀, u ≠ P.ancestorAt hle (g_old.nodeAt ℓ₀ hℓ₀ key) := fun hle => by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hnot_anc hlt
    · intro hu
      exact hnot_sub ⟨le_rfl, (P.ancestorAt_refl u).trans (hu.trans (P.ancestorAt_refl _))⟩
  have hpre :
      (if opMode = 2 ∧ 2 ≤ ℓ₀ then
        stepWaitDeleteAt P we_old ℓ₀ (g_old.nodeAt ℓ₀ hℓ₀ key).val
          (g_old.idAt ℓ₀ h1₀ hℓ₀ key).val
      else we_old) j u.val = we_old j u.val := by
    split_ifs
    · exact stepWaitDeleteAt_eq_of_ne_ancestor we_old (g_old.nodeAt ℓ₀ hℓ₀ key) _ u hne_anc
    · rfl
  dsimp only [stepWaitSubtreeRehash]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩, Fin.eta, ite_eq_right hnot_sub]
  by_cases hlt : j < ℓ₀
  · rw [dite_eq_left hlt, ite_eq_right (hnot_anc hlt)]
    exact hpre
  · rw [dite_eq_right hlt]
    exact hpre

/-- Exact membership characterization of `stepWaitSubtreeRehash` on a strict ancestor
`(j, P.ancestorAt hlt.le (g_old.nodeAt ℓ₀ hℓ₀ key))` (`2 ≤ j < ℓ₀`): an entry `(idCur, idPrev)`
appears iff it is pushed from the drained overflow set `U_ext` (`extLvl (U_ext.orderedRank i) < j`)
or retained from `we_pre` with `idCur ∉ dropIds`. -/
theorem mem_stepWaitSubtreeRehash_strictAncestor_iff (P : TreeSchedule)
    (g_old g_new : P.SeedAssignment) (S_old S_new : Finset (Fin P.paddedUniv))
    (we_old : WaitEntries) (opMode ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (key : Fin P.paddedUniv) {j : ℕ} (h2j : 2 ≤ j) (hlt : j < ℓ₀) {idCur idPrev : ℕ} :
    let u₀ := g_old.nodeAt ℓ₀ hℓ₀ key
    let u := P.ancestorAt hlt.le u₀
    let hj : j ≤ P.depth := hlt.le.trans hℓ₀
    let we_pre :=
      if opMode = 2 then
        stepWaitDeleteAt P we_old ℓ₀ u₀.val (g_old.idAt ℓ₀ h1₀ hℓ₀ key).val
      else we_old
    let S_pre := if opMode = 2 then S_old.erase key else S_old
    let xs := canonLeafSortedList P g_new S_new ℓ₀ hℓ₀ u₀
    let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
    let hrem : P.depth - ℓ₀ + 1 ≤ P.depth :=
      Nat.succ_le_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth) h1₀)
    let U_ext := canonUnplacedDown P g_new xk (P.depth - ℓ₀ + 1) hrem
    let extLvl := canonDrainedExtLvl P g_old S_pre we_pre opMode ℓ₀ h1₀ hℓ₀ u₀
    let dropIds := (g_old.activeAt S_pre ℓ₀ hℓ₀ u₀).image
      fun y => (g_old.idAt j (Nat.one_le_of_lt h2j) hj y).val
    (idCur, idPrev) ∈
        stepWaitSubtreeRehash P g_old g_new S_old S_new we_old opMode ℓ₀ h1₀ hℓ₀ key j u.val ↔
      (∃ i ∈ U_ext, extLvl (U_ext.orderedRank i) < j ∧
        (g_new.idAt j (Nat.one_le_of_lt h2j) hj (xk i)).val = idCur ∧
        (g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk i)).val =
          idPrev) ∨
      ((idCur, idPrev) ∈ we_pre j u.val ∧ idCur ∉ dropIds) := by
  intro u₀ u hj we_pre S_pre xs xk hrem U_ext extLvl dropIds
  have hnot_sub : ¬ P.InSubtree ℓ₀ u₀ j u := fun ⟨hle, _⟩ => Nat.not_le.mpr hlt hle
  have h2₀ : 2 ≤ ℓ₀ := Nat.le_of_lt (lt_of_le_of_lt h2j hlt)
  dsimp only [stepWaitSubtreeRehash]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩, Fin.eta, ite_eq_right hnot_sub, dite_eq_left hlt,
    ite_eq_left rfl]
  simp only [h2₀, and_true, List.mem_append, List.mem_map, List.mem_reverse, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun h => h.imp (fun ⟨i, ⟨hi, hlt'⟩, h1, h2⟩ => ⟨i, hi, hlt', h1, h2⟩) id,
    fun h => h.imp (fun ⟨i, hi, hlt', h1, h2⟩ => ⟨i, ⟨hi, hlt'⟩, h1, h2⟩) id⟩

/-! ## Section 3: Non-Vacuity Witness -/

/-- Closed non-vacuity witness exercising bitstream waiting-list extraction (`WaitingListRep`,
`extractWaitList`, `extractWaitList_of_rep`, `extractWaitList_congr` on distinct memories
`mem₁ ≠ mem₂`, and in-range `extractWaitEntries`) and canonical leaf-sorted rebuild theorems on a
depth-`3` schedule (`canonLeafKey_le_iff`, `canonLeafKey_injOn`, `canonUnplacedDown_antitone`,
`canonUnplacedDown_eq_empty_of_card_le`, `length_rawWaitFromSorted`,
`canonSubtreeWaitEntries_eq_rawWaitFromSorted`, `canonFullWait_eq_nil_of_card_le`,
`canonDrainedExtLvl_of_getElem?` at in-range `ℓ₀ = 2`, `stepWaitSubtreeRehash_outside`, and
`mem_stepWaitSubtreeRehash_strictAncestor_iff` at `j = 2 < ℓ₀ = 3`). Full `TreeMemRep` is not
instantiated here. -/
private example :
    ∃ (e : WaitListEnv) (wl : WaitingList e.idCurBits e.idPrevBits e.cap)
      (mem₁ mem₂ : ℕ → ℕ),
      mem₁ ≠ mem₂ ∧
      WaitingListRep e wl mem₁ ∧
      extractWaitList e mem₁ = [(3, 5)] ∧
      extractWaitList e mem₁ = extractWaitList e mem₂ ∧
      ∃ (P : TreeSchedule) (h3 : 3 ≤ P.depth),
        let g : P.SeedAssignment := ⟨fun _ _ _ => default⟩
        let x : Fin P.paddedUniv :=
          ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
        let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
        let u₁ := g.nodeAt 1 h1d x
        let u₂ := g.nodeAt 2 P.two_le_depth x
        let u₂' : Fin (P.numNodes 2) :=
          ⟨(u₂.val + 1) % P.numNodes 2, Nat.mod_lt _ (P.numNodes_pos 2)⟩
        let xk : Fin 1 → Fin P.paddedUniv := fun _ => x
        let we_hit : WaitEntries := fun ℓ v =>
          if ℓ = 2 ∧ v = u₂.val then [((g.idAt 2 (by decide) P.two_le_depth x).val, 0)] else []
        let we_anc : WaitEntries := fun ℓ v => if ℓ = 2 ∧ v = u₂.val then [(99, 0)] else []
        canonLeafKey P g x ≤ canonLeafKey P g x ∧
        canonUnplacedDown P g xk 1 h1d = ∅ ∧
        (rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂).length = 0 ∧
        canonSubtreeWaitEntries P g {x} 1 h1d u₁ 2 u₂.val =
          rawWaitFromSorted P g xk 2 le_rfl P.two_le_depth u₂ ∧
        canonFullWait P g {x} 2 u₂.val = [] ∧
        canonDrainedExtLvl P g {x} we_hit 1 2 (by decide) P.two_le_depth u₂ 0 =
          storeLvlOfWaitEntries P g we_hit x ∧
        stepWaitSubtreeRehash P g g {x} {x} we_hit 2 2 (by decide) P.two_le_depth x 2 u₂'.val =
          we_hit 2 u₂'.val ∧
        (99, 0) ∈ stepWaitSubtreeRehash P g g ∅ ∅ we_anc 1 3 (by decide) h3 x 2 u₂.val ∧
        extractWaitEntries P 64 0 (fun _ => 0) 2 u₂.val = [] := by
  let e : WaitListEnv := ⟨64, 0, 0, 2, 2, 4, 4⟩
  let wl : WaitingList 4 4 2 := ⟨[(⟨3, by decide⟩, ⟨5, by decide⟩)], by decide, by decide⟩
  let mem₁ : ℕ → ℕ := fun a => if a = 0 then 1 + 4 * 2 ^ 2 + 5 * 2 ^ 18 else 0
  have hrep : WaitingListRep e wl mem₁ := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    fun | 0, _ => (by decide : laneGet 8 (readBitsAt 0 (waitKeysOff e) 16 64 mem₁) 0 = 4)
        | _ + 1, h => absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _))),
    fun | 0, _ => (by decide : laneGet 4 (readBitsAt 0 (waitValsOff e) 8 64 mem₁) 0 = 5)
        | _ + 1, h => absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _)))⟩
  let P : TreeSchedule := ⟨16, 2, 16, 3, fun _ => 1, fun | 0 => 16 | 1 => 8 | 2 => 4 | _ => 2,
    fun _ => 1, fun | 1 => 4 | 2 => 3 | _ => 2, 2, 12, 2, by decide, by decide, by decide,
    by decide, rfl, fun ℓ h => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    fun _ _ => le_rfl,
    fun ℓ h1 h2 => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    fun ℓ h => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    fun ℓ h1 h2 => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide, by decide,
    fun ℓ h1 h2 => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    fun ℓ h1 h2 => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide, by decide⟩
  refine ⟨e, wl, mem₁, writeBitsAt 0 32 8 64 mem₁ 7, fun h => (by decide : readBitsAt 0 32 8 64
      mem₁ ≠ 7) ((congrArg (readBitsAt 0 32 8 64) h).trans (readBitsAt_writeBitsAt_self 0 32 8 64
      mem₁ (by decide))), hrep, extractWaitList_of_rep hrep,
    extractWaitList_congr fun off wd _ hhi => (readBitsAt_writeBitsAt_of_disjoint (by decide)
      (Or.inr (Nat.le_trans hhi (by decide : e.waitBitOff + waitSliceBits e ≤ 32))) mem₁ 7).symm,
    P, le_rfl, ?_⟩
  intro g x h1d u₁ u₂ u₂' xk we_hit we_anc
  have hmemx {ℓ hℓ u w} (hw : w ∈ g.activeAt {x} ℓ hℓ u) : w = x :=
    Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hw).1
  have hu1 : canonUnplacedDown P g xk 1 h1d = ∅ := canonUnplacedDown_eq_empty_of_card_le h1d
    fun _ => (Finset.card_filter_le _ _).trans (by decide : (Finset.univ : Finset (Fin 1)).card ≤ 1)
  have h23 : P.ancestorAt (Nat.le_succ 2) (g.nodeAt 3 le_rfl x) = u₂ := g.ancestorAt_nodeAt _ _ x
  refine ⟨(canonLeafKey_le_iff P g x x).mpr (Or.inr ⟨rfl, le_rfl⟩), hu1,
    (length_rawWaitFromSorted le_rfl P.two_le_depth u₂).trans (by
      rw [show canonUnplacedDown P g xk (P.depth - 2 + 1) _ = ∅ from Finset.subset_empty.mp
        ((canonUnplacedDown_antitone P g xk (by decide) P.two_le_depth).trans hu1.subset),
        Finset.filter_empty, Finset.card_empty]),
    canonSubtreeWaitEntries_eq_rawWaitFromSorted
      (canonLeafKey_injOn fun _ _ _ ha _ hb _ => (hmemx ha).trans (hmemx hb).symm)
      (fun a b _ => Subsingleton.elim a b) ((Finset.image_const Finset.univ_nonempty x).trans
        (Finset.filter_true_of_mem fun y hy => congrArg (g.nodeAt 1 h1d) (Finset.mem_singleton.mp
          hy)).symm) (fun _ _ _ => le_rfl) le_rfl P.two_le_depth u₂,
    canonFullWait_eq_nil_of_card_le le_rfl P.two_le_depth u₂
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_singleton x)),
    canonDrainedExtLvl_of_getElem? (congrArg (·[0]?) (ite_eq_left ⟨rfl, rfl⟩ : we_hit 2 u₂.val = _))
      (fun _ ha _ hb _ => (hmemx ha).trans (hmemx hb).symm)
      (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨Finset.mem_singleton_self x, rfl⟩) rfl,
    stepWaitSubtreeRehash_outside P g g {x} {x} we_hit 2 2 (by decide) P.two_le_depth x le_rfl
      P.two_le_depth u₂' (fun ⟨_, h⟩ => (by decide : ∀ a : Fin 4, (a.val + 1) % 4 ≠ a.val) u₂
        (congrArg Fin.val ((P.ancestorAt_refl u₂').symm.trans h))) (fun h => absurd h (by decide)),
    by
      rw [← h23]
      exact (mem_stepWaitSubtreeRehash_strictAncestor_iff P g g ∅ ∅ we_anc 1 3 (by decide) le_rfl x
        (le_rfl : 2 ≤ 2) (by decide : 2 < 3)).mpr (Or.inr ⟨Eq.mpr (congrArg ((99, 0) ∈ ·)
          (ite_eq_left (And.intro (rfl : 2 = 2) (congrArg Fin.val h23)) : we_anc 2 _ = [(99, 0)]))
          List.mem_cons_self, fun hm => (Finset.mem_image.mp hm).elim fun _ h =>
          Finset.notMem_empty _ (Finset.mem_filter.mp h.1).1⟩), ?_⟩
  dsimp only [extractWaitEntries, extractWaitList, readBitsAt]
  rw [ite_eq_left ⟨le_rfl, P.two_le_depth, u₂.isLt⟩, WordRAM.BitPackedArray.readBitSlice_zero
    (k := (nodeWaitEnv P 64 0 2 u₂.val).cntBits) rfl rfl, List.range_zero, List.map_nil]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
