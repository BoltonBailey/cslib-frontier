/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Single-Key Strict-Ancestor Drain Primitives (`SubtreePrePass.DrainAnc`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the three single-key Word-RAM subroutines and supporting
waiting-list invariants used to drain a rebuilt subtree root's waiting list at level
`2 ≤ ℓ₀ ≤ depth`, each with its own minimal precondition and frame:

1. **Active waiting-list invariants**: `WaitListActiveInv` (with `WaitListActiveInv.remove`),
   `AncWaitAt` (with `AncWaitAt.congr`, `AncWaitAt.congr_of_wait_ne`, and `AncWaitAt.of_empty`),
   and `AncWaitDisj` (with `AncWaitDisj.of_outside`) track filtered strict-ancestor waiting lists
   in exact `List.filter` order relative to an entry memory `mem_in`.
2. **Early-exit strict-ancestor waiting-list walk (`drainAncWalkGenProg`)**: a `Realizes.while₀`
   loop walking a popped key `y` (`1 ≤ sl y < ℓ₀`) from `ℓ₀ - 1` down to `sl y`, removing `y` from
   every intermediate waiting list `sl y < m < ℓ₀` and stopping on the first miss or at level `1`
   (`cost ≤ 170 * (ℓ₀ - 1)`, pre-forest frontier and frame, no `TreeMemRep`, `ClmulTabRep`, or
   `V ≤ 2 ^ w` bound, no dummy reads).
3. **Read-only strict-ancestor slot locator (`drainLocateAncGenProg`)**: defines the `67`-word
   `DrainWaitEnv`, `mkDrainWaitEnv`, `canonicalDrainWaitEnv`, and `DrainBaseCtx` (with
   `DrainBaseCtx.of_frame`), and locates `(sExt, quot, val)` for `y` at level `m = 1` (via
   `mkRootSliceEnvGenProg`, `btreeLookupGenProg`, `RootStorage.readRootQuotGenProg`, and
   `poolReadValGenProg`, transporting root metadata across `[fe.forestBitOff, rootPoolOff fe)` via
   `RootStorage.pool_write_frame`) or `2 ≤ m < ℓ₀` (via `buildNodeInnerEnvGenProg`,
   `innerLocateGenProg`, and `innerQueryGenProg`), with empty frame `∅`, `cost ≤ 270`, and
   unconditional `1 ≤ memoryCost`.
4. **External-slot write, downward step, and item emit (`drainWriteAndEmitGenProg`)**: writes
   `⟨m, sExt, 1, if m = 1 then idM else 0⟩` at `extTab[idxExt]` (where `hasOld = 1` marks any
   previously occupied, vacated external slot, as opposed to `0` for a freshly appended slot, and
   `oldId1` is read only when `jExt = 1 ∧ hasOld = 1`), packs the external slot code
   `packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idxExt`, steps `y`'s coordinate from `m` down to
   `ℓ₀` via `stepCoordDownLoopGenProg`, and emits `y` at `buf[emitIdx]` via `emitCoordItemGenProg`
   (`cost ≤ 136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P m ℓ₀`, deriving
   `idxExt < workMaxSubtreeItems P` from `SubtreeHarvest.canonical_extBound_le_workMax`, with no
   `TreeMemRep` or `V ≤ 2 ^ w` bound).

## Main definitions

* `SubtreePrePass.WaitListActiveInv`, `SubtreePrePass.AncWaitAt`, `SubtreePrePass.AncWaitDisj`:
  active waiting-list domain/lookup invariant modulo a drained set `D`, strict-ancestor filtered
  waiting-list invariant, and disjointness from all strict-ancestor waiting-list slices.
* `SubtreePrePass.DrainWalkOut`, `SubtreePrePass.encDrainWalkOut`,
  `SubtreePrePass.drainAncWalkGenProg`, `SubtreePrePass.DrainAncWalkPre`,
  `SubtreePrePass.DrainWalkPost`: 3-word walk output record, faithful register encoding,
  non-exposed early-exit walk program, non-exposed safety precondition, and framed postcondition.
* `SubtreePrePass.DrainWaitEnv`, `SubtreePrePass.encDrainWaitEnv`,
  `SubtreePrePass.mkDrainWaitEnv`, `SubtreePrePass.canonicalDrainWaitEnv`: 67-word shared drain
  environment, faithful register encoding, layout projection, and canonical constructor.
* `SubtreePrePass.DrainLocOut`, `SubtreePrePass.encDrainLocOut`,
  `SubtreePrePass.drainLocateAncGenProg`, `SubtreePrePass.DrainLocateAncPre`,
  `SubtreePrePass.DrainBaseCtx`, `SubtreePrePass.DrainLocPost`: 3-word locator output record,
  faithful register encoding, non-exposed read-only locator program, non-exposed safety
  precondition, base-state root/payload context, and framed postcondition.
* `SubtreePrePass.DrainEmitArg`, `SubtreePrePass.encDrainEmitArg`,
  `SubtreePrePass.drainStepDownCost`, `SubtreePrePass.drainWriteAndEmitGenProg`,
  `SubtreePrePass.DrainWriteAndEmitPre`, `SubtreePrePass.DrainWriteEmitPost`: 8-word emit argument
  record, faithful register encoding, worst-case memory-cost bound sum for the downward step,
  non-exposed write-and-emit program, non-exposed safety precondition, and framed postcondition
  (reusing `Ops.queryModSet` as the modifies footprint).

## Main results

* `WaitListActiveInv.remove`, `AncWaitAt.congr`, `AncWaitAt.congr_of_wait_ne`,
  `AncWaitAt.of_empty`, `AncWaitDisj.of_outside`: single-key removal, bitstream-slice and
  distinct-level waiting-list congruence, empty-drained-set initialization, and
  outside-region disjointness for waiting-list invariants.
* `realizes_drainAncWalkGen`, `drainAncWalk_spec`: `Realizes .exact` (`work = 0`) and canonical
  pre-forest `Memory.FramedTriple` (`cost ≤ 170 * (ℓ₀ - 1)`) for `drainAncWalkGenProg`.
* `realizes_drainLocateAncGen`, `memoryCost_drainLocateAnc_pos`, `DrainBaseCtx.of_frame`,
  `drainLocateAnc_spec`: `Realizes .exact` (`work = 0`), unconditional positive memory cost,
  context transport across pre-forest writes, and read-only `Memory.FramedTriple` (`cost ≤ 270`)
  for `drainLocateAncGenProg`.
* `realizes_drainWriteAndEmitGen`, `drainWriteAndEmit_spec`: `Realizes .exact` (`work = 0`) and
  canonical `Memory.FramedTriple`
  (`cost ≤ 136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P m ℓ₀`) for
  `drainWriteAndEmitGenProg`.

## Implementation notes

* Separating the `boundedWhile` waiting-list walk from the single post-loop locate and
  write-and-emit avoids both a dummy read on already-finished iterations and a potential function
  for the inner loop, and keeps `drainAncWalkGenProg` and `drainWriteAndEmitGenProg` free of
  `TreeMemRep` and `V ≤ 2 ^ w`.
* `DrainBaseCtx.vals_agree` states agreement against `readPoolSlot` of `s_base.mem` (which uniquely
  determines any `RootPoolRep` value array via `RootPool.poolSlotOf_spec`), avoiding
  `Classical.choose` in public statements.
* `drainLocateAncGenProg` calls `RootStorage.readRootQuotGenProg` in the root branch and
  `innerLocateGenProg` followed by `innerQueryGenProg` in the inner branch, reusing their existing
  `Realizes .exact` and `Memory.FramedTriple` certificates (avoiding manual inner-slot offset
  arithmetic) and providing `memoryCost_readRootQuotGenProg` for `memoryCost_drainLocateAnc_pos`.
* Section 5 records two unconditional closed `private example` witnesses built from
  `SubtreeHarvest.exists_canonical_desc_witness`: the first runs `rootInitAllGenProg_framedTriple`
  and `poolPushBack_framedTriple` to exercise `RootStorage.pool_write_frame`,
  `SubtreeHarvest.decodePoolSlotOff_lowBits_of_rep`, `RootStorage.readRootQuot_framedTriple`, and
  `memoryCost_drainLocateAnc_pos`; the second runs `initClmulTabGenProg_framedTriple` to exercise
  `drainAncWalk_spec` (at the `ℓ₀ = 2`, `sl y = 1` zero-iteration boundary) and
  `drainWriteAndEmit_spec` (at `ℓ₀ = 2`, `m = 1`, performing one downward coordinate step).
  `drainLocateAnc_spec` and `DrainBaseCtx.of_frame` require `TreeMemRep` via `DrainBaseCtx` and are
  not instantiated by those witnesses.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.Tactic

variable {U V n R p_min q_min p_max q_max : ℕ}

/-! ## Section 1: Active Waiting-List Invariants -/

/-- Domain and parent-ID lookup invariant for node `(m, u)`'s waiting list after removing the
drained key set `D` from the keys of `activeAt S_dom m hmd u` stored strictly above level `m`. -/
structure WaitListActiveInv {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S_dom : Finset (Fin P.paddedUniv)) (sl : Fin P.paddedUniv → ℕ)
    (m : ℕ) (h2m : 2 ≤ m) (hmd : m ≤ P.depth) (u : Fin (P.numNodes m))
    (D : Finset (Fin P.paddedUniv))
    (wl : WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m)) : Prop where
  /-- Active waiting-list domain equals the `idAt m` image of remaining waiting keys. -/
  dom_eq : wl.dom =
    (((seeds.activeAt S_dom m hmd u).filter fun x => sl x < m) \ D).image
      (seeds.idAt m (Nat.one_le_of_lt h2m) hmd)
  /-- Every remaining waiting key maps to its level-`(m - 1)` ID. -/
  lookup_eq : ∀ x ∈ (seeds.activeAt S_dom m hmd u).filter (fun x => sl x < m), x ∉ D →
    wl.lookup (seeds.idAt m (Nat.one_le_of_lt h2m) hmd x) =
      some (seeds.idAt (m - 1) (Nat.le_sub_one_of_lt h2m) ((Nat.sub_le m 1).trans hmd) x)

section WaitListInv

variable {P : TreeSchedule} {seeds : P.SeedAssignment} {S_dom D : Finset (Fin P.paddedUniv)}
  {sl : Fin P.paddedUniv → ℕ} {m : ℕ} {h2m : 2 ≤ m} {hmd : m ≤ P.depth} {u : Fin (P.numNodes m)}
  {wl : WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m)}

/-- Removing `seeds.idAt m _ _ y` for an active key `y` at `(m, u)` advances `WaitListActiveInv`
from `D` to `insert y D` under `idAt m` injectivity on `activeAt S_dom m hmd u`. -/
theorem WaitListActiveInv.remove
    (hinv : WaitListActiveInv seeds S_dom sl m h2m hmd u D wl)
    (hinj : Set.InjOn (seeds.idAt m (Nat.one_le_of_lt h2m) hmd) (seeds.activeAt S_dom m hmd u))
    {y : Fin P.paddedUniv} (hy_act : y ∈ seeds.activeAt S_dom m hmd u) :
    WaitListActiveInv seeds S_dom sl m h2m hmd u (insert y D)
      (wl.remove (seeds.idAt m (Nat.one_le_of_lt h2m) hmd y)) where
  dom_eq := by
    rw [wl.dom_remove, hinv.dom_eq]
    ext k
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨fun ⟨hne, x, ⟨hxf, hxD⟩, hxk⟩ =>
        ⟨x, ⟨hxf, fun hxy => hxy.elim (fun (he : x = y) => hne (hxk ▸ he ▸ rfl)) hxD⟩, hxk⟩,
      fun ⟨x, ⟨hxf, hxD⟩, hxk⟩ => ⟨fun he => hxD (Or.inl
          (hinj (Finset.mem_filter.mp hxf).1 hy_act (hxk.trans he))),
        x, ⟨hxf, fun hd => hxD (Or.inr hd)⟩, hxk⟩⟩
  lookup_eq x hx hxD := by
    have hid_ne : seeds.idAt m (Nat.one_le_of_lt h2m) hmd x ≠
        seeds.idAt m (Nat.one_le_of_lt h2m) hmd y := fun he =>
      hxD (hinj (Finset.mem_filter.mp hx).1 hy_act he ▸ Finset.mem_insert_self y D)
    rw [wl.lookup_remove, Function.update_of_ne hid_ne]
    exact hinv.lookup_eq x hx fun hd => hxD (Finset.mem_insert_of_mem hd)

private theorem WaitListActiveInv.notMem_of_le
    (hinv : WaitListActiveInv seeds S_dom sl m h2m hmd u D wl)
    (hinj : Set.InjOn (seeds.idAt m (Nat.one_le_of_lt h2m) hmd) (seeds.activeAt S_dom m hmd u))
    {y : Fin P.paddedUniv} (hy_act : y ∈ seeds.activeAt S_dom m hmd u) (hle : m ≤ sl y) :
    seeds.idAt m (Nat.one_le_of_lt h2m) hmd y ∉ wl.dom := by
  rw [hinv.dom_eq]
  intro hmem
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hx_act, hx_lt⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
  exact Nat.not_lt.mpr hle (hinj hx_act hy_act heq ▸ hx_lt)

end WaitListInv

/-- Representation, `WaitListActiveInv`, and exact `List.filter` order relative to entry memory
`mem_in` for the waiting list at strict ancestor `(m, P.ancestorAt hm_lt.le u₀)` (`2 ≤ m < ℓ₀`). -/
@[expose] def AncWaitAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀)
    (D : Finset (Fin (canonicalSchedule h).paddedUniv)) (mem_in mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let uM := P.ancestorAt hm_lt.le u₀
  let wem := nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase m uM.val
  ∃ wl : WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m),
    WaitingListRep wem wl mem ∧
    WaitListActiveInv seeds S_dom sl m h2m (hm_lt.le.trans hℓ₀) uM D wl ∧
    ∀ wl_in : WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m),
      WaitingListRep wem wl_in mem_in →
      wl.entries = wl_in.entries.filter fun p =>
        decide (p.1 ∉ D.image (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀)))

/-- Ordered disjointness of `[off, off + width)` from every strict-ancestor waiting-list slice
`(m, P.ancestorAt hm_lt.le u₀)` with `2 ≤ m < ℓ₀`. -/
@[expose] def AncWaitDisj (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (off width : ℕ) : Prop :=
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  ∀ (m : ℕ) (_ : 2 ≤ m) (hm_lt : m < ℓ₀),
    let wem := nodeWaitEnv P w sb m (P.ancestorAt hm_lt.le u₀).val
    off + width ≤ wem.waitBitOff ∨ wem.waitBitOff + waitSliceBits wem ≤ off

section AncWait

variable {w base ℓ₀ m : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
  {S_dom D : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {h2m : 2 ≤ m} {hm_lt : m < ℓ₀} {mem_in mem mem' : ℕ → ℕ}

/-- Transport `AncWaitAt` across memory updates preserving node `(m, uM)`'s waiting-list slice. -/
theorem AncWaitAt.congr
    (ha : AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem)
    (heq : ∀ off width,
      let P := canonicalSchedule h
      let wem := nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase m
        (P.ancestorAt hm_lt.le u₀).val
      wem.waitBitOff ≤ off → off + width ≤ wem.waitBitOff + waitSliceBits wem →
      readBitsAt wem.streamBase off width w mem' = readBitsAt wem.streamBase off width w mem) :
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem' :=
  let ⟨wl, hrep, hinv, hent⟩ := ha
  ⟨wl, hrep.congr heq, hinv, hent⟩

/-- Transport `AncWaitAt` at level `m` across a write confined to node `(ℓ, u)`'s waiting-list
slice at any distinct level `ℓ ≠ m` (`2 ≤ ℓ ≤ depth`). -/
theorem AncWaitAt.congr_of_wait_ne {ℓ : ℕ} (h2ℓ : 2 ≤ ℓ) (hℓd : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) (hne : m ≠ ℓ)
    (ha : AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem)
    (hfrm : ∀ off width,
      let we := nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val
      (off + width ≤ we.waitBitOff ∨ we.waitBitOff + waitSliceBits we ≤ off) →
      readBitsAt we.streamBase off width w mem' = readBitsAt we.streamBase off width w mem) :
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem' :=
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  ha.congr fun o wd hlo hhi => hfrm o wd
    (level_slot_disj (baseOf := waitBaseOffOf P) (strideOf := nodeWaitSliceBits P)
      (fun hlt => waitSlice_end_le P w sb h2m (hm_lt.le.trans hℓ₀) hlt _)
      (fun hgt => waitSlice_end_le P w sb h2ℓ hℓd hgt u)
      (fun heq => absurd heq hne) hlo hhi)

/-- Initialize `AncWaitAt` at `D = ∅` and `mem = mem_in` from `WaitingListRep` and
`WaitListActiveInv`, using uniqueness of `WaitingList.entries` under `WaitingListRep`. -/
theorem AncWaitAt.of_empty
    {wl : WaitingList ((canonicalSchedule h).idBits m) ((canonicalSchedule h).idBits (m - 1))
      ((canonicalSchedule h).waitCap m)}
    (hrep : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase m
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val) wl mem_in)
    (hinv : WaitListActiveInv seeds S_dom sl m h2m (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀) ∅ wl) :
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt ∅ mem_in mem_in := by
  refine ⟨wl, hrep, hinv, fun wl_in hrin => ?_⟩
  rw [List.filter_eq_self.mpr fun _ _ => by
    simp only [Finset.image_empty, Finset.notMem_empty, not_false_eq_true, decide_true]]
  exact List.ext_getElem (hrep.cnt_eq.symm.trans hrin.cnt_eq) fun j hj₁ hj₂ =>
    Prod.ext (Fin.ext (Nat.succ.inj ((hrep.key_lane_eq j hj₁).symm.trans
      (hrin.key_lane_eq j hj₂))))
      (Fin.ext ((hrep.val_lane_eq j hj₁).symm.trans (hrin.val_lane_eq j hj₂)))

private theorem ancWaitAt_of_remove
    {wl : WaitingList ((canonicalSchedule h).idBits m) ((canonicalSchedule h).idBits (m - 1))
      ((canonicalSchedule h).waitCap m)} {y : Fin (canonicalSchedule h).paddedUniv}
    (hinv : WaitListActiveInv seeds S_dom sl m h2m (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀) D wl)
    (hent : ∀ wl_in : WaitingList ((canonicalSchedule h).idBits m)
        ((canonicalSchedule h).idBits (m - 1)) ((canonicalSchedule h).waitCap m),
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase m
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val) wl_in mem_in →
      wl.entries = wl_in.entries.filter fun p =>
        decide (p.1 ∉ D.image (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀))))
    (hinj : Set.InjOn (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀))
      (seeds.activeAt S_dom m (hm_lt.le.trans hℓ₀)
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀)))
    (hy_m : y ∈ seeds.activeAt S_dom m (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀))
    (hrep' : WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase m
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val)
      (wl.remove (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀) y)) mem') :
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt (insert y D) mem_in mem' := by
  refine ⟨_, hrep', hinv.remove hinj hy_m, fun wl_in hrin => ?_⟩
  rw [WaitingList.entries_remove, hent wl_in hrin, List.filter_filter, Finset.image_insert]
  refine List.filter_congr fun p _ => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Finset.mem_insert, not_or]

/-- Any bitstream slice outside `[waitRegionOffOf P, metaRegionOffOf P)` is disjoint from every
strict-ancestor waiting-list slice of `(ℓ₀, u₀)`. -/
theorem AncWaitDisj.of_outside {off width : ℕ} (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hd : off + width ≤ waitRegionOffOf (canonicalSchedule h) ∨
      metaRegionOffOf (canonicalSchedule h) ≤ off) :
    AncWaitDisj h w base ℓ₀ u₀ off width := fun j h2j hj =>
  let hb := waitSlice_bounds_canonical (canonicalSchedule h) w
    (canonicalTreeLayout h w base).mm.streamBase j h2j (hj.le.trans hℓ₀)
    ((canonicalSchedule h).ancestorAt hj.le u₀)
  hd.imp (fun hlo => hlo.trans hb.1) (fun hhi => hb.2.trans hhi)

end AncWait

/-! ## Section 2: Early-Exit Strict-Ancestor Waiting-List Walk (`drainAncWalkGenProg`) -/

/-- Three-word output of `drainAncWalkGenProg` (and locator input to `drainLocateAncGenProg`):
reached storage level `lvl`, key ID `idVal` at `lvl`, and ancestor node index `node` (populated
whenever `2 ≤ lvl`). -/
structure DrainWalkOut where
  /-- Reached strict-ancestor storage level `1 ≤ lvl < ℓ₀`. -/
  lvl : ℕ
  /-- Key ID at level `lvl`. -/
  idVal : ℕ
  /-- Ancestor node index at level `lvl` when `2 ≤ lvl` (`0` when `lvl = 1`). -/
  node : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `DrainWalkOut`. -/
word_enc_structure encDrainWalkOut : DrainWalkOut where
  lvl : wordWords, idVal : wordWords, node : wordWords

instance : WordEncoding DrainWalkOut := ⟨3, encDrainWalkOut⟩

private structure DrainWalkState where
  active : ℕ
  one : ℕ
  lvl : ℕ
  idVal : ℕ
  node : ℕ
  deriving DecidableEq

private word_enc_structure encDrainWalkState : DrainWalkState where
  active : wordWords, one : wordWords, lvl : wordWords, idVal : wordWords, node : wordWords

private instance : WordEncoding DrainWalkState := ⟨5, encDrainWalkState⟩

private def drainWalkGuard (_ : WaitEnvParams × ℕ) (st : DrainWalkState) : Prop :=
  st.active = st.one

private instance (env : WaitEnvParams × ℕ) (st : DrainWalkState) :
    Decidable (drainWalkGuard env st) :=
  inferInstanceAs (Decidable (st.active = st.one))

private def drainAncWalkStepProg :
    (WaitEnvParams × ℕ) × DrainWalkState → Memory.Prog DrainWalkState
  | ((wp, wpOff), st) => do
    let uM ← readWorkPathNarrowProg (⟨wp.streamBase, wpOff, wp.descFieldBits, wp.w⟩, (st.lvl, 0))
    let wem ← buildNodeWaitEnvGenProg ((wp, st.lvl), uM)
    let r ← waitLookupGenProg (wem, st.idVal)
    if r.1 = 0 then
      pure ⟨0, st.one, st.lvl, st.idVal, uM⟩
    else
      waitRemoveGenProg (wem, st.idVal)
      let prev := st.lvl - 1
      pure ⟨if prev = 1 then 0 else 1, st.one, prev, r.2, 0⟩

private def DrainAncWalkStepPre (w : ℕ) :
    (WaitEnvParams × ℕ) × DrainWalkState → Memory.State → Prop
  | ((wp, wpOff), st), s =>
    let p_rw := readWorkPathNarrowProg
      (⟨wp.streamBase, wpOff, wp.descFieldBits, wp.w⟩, (st.lvl, 0))
    let uM := (Memory.spec 0).clientResult s p_rw
    let s₁ := (Memory.spec 0).clientState s p_rw
    let p_bw := buildNodeWaitEnvGenProg ((wp, st.lvl), uM)
    let wem := (Memory.spec 0).clientResult s₁ p_bw
    let s₂ := (Memory.spec 0).clientState s₁ p_bw
    let s₃ := (Memory.spec 0).clientState s₂ (waitLookupGenProg (wem, st.idVal))
    2 ≤ st.lvl ∧
    ReadWorkPathNarrowPre w ⟨wp.streamBase, wpOff, wp.descFieldBits, wp.w⟩ st.lvl 0 s ∧
    BuildNodeWaitEnvPre w ((wp, st.lvl), uM) s₁ ∧
    WaitKeyPre w (wem, st.idVal) s₂ ∧
    WaitKeyPre w (wem, st.idVal) s₃

private theorem realizes_drainAncWalkStep :
    Realizes .exact drainAncWalkStepProg WordEncoding.encode WordEncoding.encode
      DrainAncWalkStepPre (fun _ _ => 0) := by
  realize [realizes_readWorkPathNarrow, realizes_buildNodeWaitEnvGen,
    realizes_waitLookupGen, realizes_waitRemoveGen]
  all_goals
    rcases d with ⟨⟨wp, wpOff⟩, st⟩
    obtain ⟨h2l, hrw, hbw, hlk, hrm⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hrw.three_le_w))
    first
    | exact hrw | exact hbw | exact hlk | exact hrm | exact Nat.one_le_of_lt h2l | wram_omega

private def drainAncWalkLoopProg :
    (WaitEnvParams × ℕ) × DrainWalkState → Memory.Prog DrainWalkState :=
  fun (env, st) => boundedWhile drainWalkGuard drainAncWalkStepProg env st.lvl st

private theorem realizes_drainAncWalkLoop :
    Realizes .exact drainAncWalkLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, st) s =>
        whileSafe drainWalkGuard drainAncWalkStepProg DrainAncWalkStepPre w env st.lvl st s)
      (fun _ _ => 0) := by
  let k := WordEncoding.width (WaitEnvParams × ℕ)
  let c : Cond (k + WordEncoding.width DrainWalkState) :=
    Cond.eq (Fin.natAdd k 0) (Fin.natAdd k 1)
  have hcond (env : WaitEnvParams × ℕ) (st : DrainWalkState) :
      Realization.test c (appendWords (WordEncoding.encode (α := WaitEnvParams × ℕ))
        (WordEncoding.encode (α := DrainWalkState)) (env, st)) ↔ drainWalkGuard env st := by
    simp only [c, k, Realization.test, Cond.holds_eq, appendWords, Function.Embedding.trans_apply,
      Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
      Equiv.coe_fn_mk, Fin.append_right]
    exact iff_of_eq (congrArg₂ Eq (encDrainWalkState_coord_0 st) (encDrainWalkState_coord_1 st))
  refine ((Realizes.while₀ (WordEncoding.encode (α := WaitEnvParams × ℕ))
    (WordEncoding.encode (α := DrainWalkState)) c (fun (_, st) => st.lvl)
    realizes_drainAncWalkStep fun ⟨⟨wp, wpOff⟩, st⟩ s => ?_).congr
    fun ⟨env, st⟩ => boundedWhile_congr _ _ (hcond env) (fun _ => rfl) st.lvl st).consequence
    (fun _ ⟨env, st⟩ _ _ _ hs => whileSafe_imp _ _ (fun a => (hcond env a).symm)
      (fun _ => rfl) (fun _ _ _ hp => hp) hs) (fun _ _ => le_rfl)
  obtain ⟨_, hmc, _⟩ := readWorkPathNarrow_state_and_cost
    ⟨wp.streamBase, wpOff, wp.descFieldBits, wp.w⟩ st.lvl 0 s
  dsimp only [drainAncWalkStepProg]
  prog_cost

/-- Non-exposed early-exit strict-ancestor waiting-list walk: given `((wp, wpOff), (startLvl,
startId))`, repeatedly reads ancestor node `uM` from `workPath` field `0`, looks up `idVal` in
`WaitingList(lvl, uM)`, removes it and steps to `lvl - 1` on hit, and halts on the first miss or
at `lvl = 1` (`cost ≤ 170 * (ℓ₀ - 1)` canonically). -/
def drainAncWalkGenProg : (WaitEnvParams × ℕ) × (ℕ × ℕ) → Memory.Prog DrainWalkOut
  | (env, (startLvl, startId)) => do
    let res ← drainAncWalkLoopProg
      (env, ⟨if startLvl = 1 then 0 else 1, 1, startLvl, startId, 0⟩)
    pure ⟨res.lvl, res.idVal, res.node⟩

/-- Non-exposed safety precondition for `drainAncWalkGenProg`, discharged canonically by
`drainAncWalk_spec`. -/
def DrainAncWalkPre (w : ℕ) : (WaitEnvParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (env, (startLvl, startId)), s =>
    1 ≤ w ∧ whileSafe drainWalkGuard drainAncWalkStepProg DrainAncWalkStepPre w env startLvl
      ⟨if startLvl = 1 then 0 else 1, 1, startLvl, startId, 0⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `drainAncWalkGenProg`. -/
theorem realizes_drainAncWalkGen :
    Realizes .exact drainAncWalkGenProg WordEncoding.encode WordEncoding.encode
      DrainAncWalkPre (fun _ _ => 0) := by
  realize [realizes_drainAncWalkLoop]
  all_goals
    rcases d with ⟨env, startLvl, startId⟩
    obtain ⟨hw1, hws⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp hw1)
    first | exact hws | wram_omega

private structure DrainWalkInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (S_dom D_prev : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (y : Fin (canonicalSchedule h).paddedUniv) (hsl1 : 1 ≤ sl y)
    (mem_in : ℕ → ℕ) (s₀ : Memory.State) (st : DrainWalkState) (t : Memory.State) : Prop where
  one_eq : st.one = 1
  sl_le : sl y ≤ st.lvl
  lvl_lt : st.lvl < ℓ₀
  id_eq : st.idVal = (seeds.idAt st.lvl (hsl1.trans sl_le) (lvl_lt.le.trans hℓ₀) y).val
  active_ge : st.active = 1 → 2 ≤ st.lvl
  stopped : st.active ≠ 1 → st.lvl = sl y ∧
    (2 ≤ st.lvl → st.node = ((canonicalSchedule h).ancestorAt lvl_lt.le u₀).val)
  fr_eq : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  anc_ok : ∀ (j : ℕ) (h2j : 2 ≤ j) (hj_lt : j < ℓ₀),
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ j h2j hj_lt
      (if st.lvl < j then insert y D_prev else D_prev) mem_in t.mem
  outside_eq : ∀ off width, AncWaitDisj h w base ℓ₀ u₀ off width →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₀.mem

/-- Postcondition of `drainAncWalk_spec` after walking `y` from `ℓ₀ - 1` down to `sl y`. -/
structure DrainWalkPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (seeds : (canonicalSchedule h).SeedAssignment)
    (S_dom D_prev : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (y : Fin (canonicalSchedule h).paddedUniv) (hsl1 : 1 ≤ sl y) (hsl_lt : sl y < ℓ₀)
    (mem_in : ℕ → ℕ) (s₀ : Memory.State) (out : DrainWalkOut) (t : Memory.State) : Prop where
  /-- Returned level equals `y`'s storage level `sl y`. -/
  result_lvl : out.lvl = sl y
  /-- Returned key ID equals `y`'s ID at `sl y`. -/
  result_id : out.idVal = (seeds.idAt (sl y) hsl1 (hsl_lt.le.trans hℓ₀) y).val
  /-- When `2 ≤ sl y`, returned node index equals the ancestor of `u₀` at `sl y`. -/
  result_node : 2 ≤ sl y → out.node = ((canonicalSchedule h).ancestorAt hsl_lt.le u₀).val
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Every strict-ancestor waiting list `2 ≤ m < ℓ₀` now has `insert y D_prev` drained. -/
  anc_ok : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt (insert y D_prev) mem_in t.mem
  /-- Every bitstream slice disjoint from all strict-ancestor waiting lists matches `s₀`. -/
  outside_eq : ∀ off width, AncWaitDisj h w base ℓ₀ u₀ off width →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₀.mem

section WalkSpec

variable {w base ℓ₀ : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {seeds : (canonicalSchedule h).SeedAssignment}
  {S_dom D_prev : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ} {mem_in : ℕ → ℕ} {s₀ : Memory.State}

private theorem DrainWalkInv.mk_step {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {y : Fin (canonicalSchedule h).paddedUniv}
    {hsl1 : 1 ≤ sl y} {k one : ℕ} {t : Memory.State} (hone : one = 1) (hslk : sl y ≤ k)
    (hk_lt : k < ℓ₀) (hfr : t.frontier = s₀.frontier) (hwf : Memory.WellFormed w t)
    (hanc : ∀ (j : ℕ) (h2j : 2 ≤ j) (hj_lt : j < ℓ₀),
      AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ j h2j hj_lt
        (if k < j then insert y D_prev else D_prev) mem_in t.mem)
    (hout : ∀ off width, AncWaitDisj h w base ℓ₀ u₀ off width →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₀.mem) :
    DrainWalkInv h w base ℓ₀ hℓ₀ seeds S_dom D_prev sl u₀ y hsl1 mem_in s₀
      ⟨if k = 1 then 0 else 1, one, k,
        (seeds.idAt k (hsl1.trans hslk) (hk_lt.le.trans hℓ₀) y).val, 0⟩ t := by
  refine ⟨hone, hslk, hk_lt, rfl, fun ha => ?_, fun hna => ?_, hfr, hwf, hanc, hout⟩
  · dsimp only at ha ⊢
    split_ifs at ha
    omega
  · dsimp only at hna ⊢
    exact ⟨by split_ifs at hna <;> omega, fun h2 => absurd h2 (by split_ifs at hna <;> omega)⟩

private theorem drainAncWalkStep_spec {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {y : Fin (canonicalSchedule h).paddedUniv}
    {hsl1 : 1 ≤ sl y} {t : Memory.State} {act one m idV nd : ℕ} (hU : U ≤ 2 ^ w)
    (hro : RegionOrder h) (hpf : CanonicalPreForestCtx h w)
    (hfr_t : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ t.frontier)
    (hdesc₀ : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hwp : ∀ (m : ℕ) (_ : 2 ≤ m) (hm_lt : m < ℓ₀),
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) m 0)
        (descFieldBits (canonicalSchedule h)) w s₀.mem =
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val)
    (hinj : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
      Set.InjOn (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀))
        (seeds.activeAt S_dom m (hm_lt.le.trans hℓ₀)
          ((canonicalSchedule h).ancestorAt hm_lt.le u₀)))
    (hy_act : y ∈ seeds.activeAt S_dom ℓ₀ hℓ₀ u₀) (hy_not_D : y ∉ D_prev)
    (hi : DrainWalkInv h w base ℓ₀ hℓ₀ seeds S_dom D_prev sl u₀ y hsl1 mem_in s₀
      ⟨act, one, m, idV, nd⟩ t) (hact : act = 1) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env := (waitParamsOf tl, workPathOffOf P)
    DrainAncWalkStepPre w (env, ⟨act, one, m, idV, nd⟩) t ∧
    Memory.FramedTriple w t (drainAncWalkStepProg (env, ⟨act, one, m, idV, nd⟩)) 170
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun st' t' =>
        DrainWalkInv h w base ℓ₀ hℓ₀ seeds S_dom D_prev sl u₀ y hsl1 mem_in s₀ st' t' ∧
        (if st'.active = 1 then st'.lvl else 0) < (if act = 1 then m else 0)) := by
  intro P tl env
  have ⟨h2m, hm_lt⟩ : 2 ≤ m ∧ m < ℓ₀ := ⟨hi.active_ge hact, hi.lvl_lt⟩
  have hmd : m ≤ P.depth := hm_lt.le.trans hℓ₀
  have hdesc_t := hdesc₀.congr fun o _ hb => hi.outside_eq o _
    (.of_outside hℓ₀ (.inl (hb.trans hpf.desc_le_wait)))
  let uM := P.ancestorAt hm_lt.le u₀
  have hu_t := (hi.outside_eq _ (descFieldBits P) (.of_outside hℓ₀ (.inr (hro.m_s3.trans
    (hro.s3_l2.trans (hro.l2_lsh.trans (hro.lsh_lt_wth.le.trans ((Nat.le_add_right _ _).trans
      (workPathBitOff_bounds h w base hmd (fld := 0) (by decide)).1)))))))).trans (hwp m h2m hm_lt)
  obtain ⟨hrw_pre, hrw_ft⟩ := readWorkPathNarrow_canonical_spec (fld := 0) hU hfr_t hmd (by decide)
  rw [hu_t] at hrw_ft
  obtain ⟨_, _, hr₁, hs₁, _, _, hr₁', ht₁⟩ := hrw_ft.exists_eq
  obtain ⟨hbw_pre, hbw_ft, hwbd⟩ := buildNodeWaitEnv_raw_spec hU hfr_t hdesc_t h2m hmd uM
  obtain ⟨_, _, hr₂, hs₂, _, _, hr₂', ht₂⟩ := hbw_ft.exists_eq
  have hwbd_f := hwbd.trans hpf.wth_lt_fbo
  obtain ⟨wl, hrep_m, hinv_m, hent_m⟩ : AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt
      D_prev mem_in t.mem := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hi.anc_ok m h2m hm_lt
  let idM := seeds.idAt m (Nat.one_le_of_lt h2m) hmd y
  obtain rfl : idV = idM.val := hi.id_eq
  have hwk_pre : WaitKeyPre w (nodeWaitEnv P w tl.mm.streamBase m uM.val, idM.val) t :=
    ⟨forestBitOffOf P, wl, rfl, idM.isLt, hrep_m, hwbd_f, hpf.fit_fbo, hfr_t⟩
  obtain ⟨_, _, _, hs₃, hlk_eq, _, ht₃, hout₃⟩ :=
    (waitLookup_framedTriple (w := w) rfl hrep_m hwbd_f hfr_t idM).exists_eq
  rw [ht₃] at hlk_eq
  dsimp only [nodeWaitEnv] at hout₃
  have hy_m := seeds.activeAt_subset_ancestor hm_lt.le hℓ₀ u₀ hy_act
  refine ⟨?_, ?_⟩
  · have hh : (⟨(waitParamsOf tl).streamBase, workPathOffOf P, (waitParamsOf tl).descFieldBits,
        (waitParamsOf tl).w⟩ : BitAccess) = ⟨tl.mm.streamBase, _, tl.dfs.descFieldBits, w⟩ := rfl
    dsimp only [DrainAncWalkStepPre, env]
    rw [hh, hr₁.trans hr₁', hs₁.trans ht₁, hr₂.trans hr₂', hs₂.trans ht₂, hs₃.trans ht₃]
    exact ⟨h2m, hrw_pre, hbw_pre, hwk_pre, hwk_pre⟩
  · dsimp only [drainAncWalkStepProg, env]
    refine hrw_ft.call_eq (c₂ := 168) (Set.empty_subset _) (hbw_ft.call_eq (c₂ := 24)
      (Set.empty_subset _) (hlk_eq.call_eq (c₂ := 18) (Set.empty_subset _) ?_))
    by_cases hsl : sl y < m
    · rw [hinv_m.lookup_eq y (Finset.mem_filter.mpr ⟨hy_m, hsl⟩) hy_not_D] at hout₃
      simp only [hout₃, Nat.one_ne_zero, ↓reduceIte]
      obtain ⟨⟨⟩, _, _, _, hrm_eq, _, ⟨hfr₄, hrep₄, hfrm₄⟩, hwf₄⟩ := ((waitRemove_framedTriple
        (w := w) rfl hi.wf hrep_m hwbd_f hfr_t idM).wellFormed hi.wf).exists_eq
      framed_walk
      refine ⟨.mk_step hi.one_eq (Nat.le_sub_one_of_lt hsl)
        ((Nat.sub_le m 1).trans_lt hm_lt) (hfr₄.trans hi.fr_eq) hwf₄ (fun j h2j hj_lt => ?_)
        (fun o wd hd => (hfrm₄ o wd (hd m h2m hm_lt)).trans (hi.outside_eq o wd hd)), by
          dsimp only
          split_ifs <;> omega⟩
      rcases eq_or_ne j m with rfl | hjm
      · simpa only [show j - 1 < j by omega, ↓reduceIte] using
          ancWaitAt_of_remove hinv_m hent_m (hinj j h2j hj_lt) hy_m hrep₄
      · simpa only [show (m - 1 < j) ↔ (m < j) by omega] using
          (hi.anc_ok j h2j hj_lt).congr_of_wait_ne h2m hmd uM hjm hfrm₄
    · rw [Option.not_isSome_iff_eq_none.mp (mt (wl.isSome_lookup_iff idM).mp
        (hinv_m.notMem_of_le (hinj m h2m hm_lt) hy_m (Nat.le_of_not_lt hsl)))] at hout₃
      simp only [hout₃, ↓reduceIte]
      exact .pure ⟨⟨hi.one_eq, hi.sl_le, hm_lt, rfl, (absurd · Nat.zero_ne_one),
        fun _ => ⟨Nat.le_antisymm (Nat.le_of_not_lt hsl) hi.sl_le, fun _ => rfl⟩,
        hi.fr_eq, hi.wf, hi.anc_ok, hi.outside_eq⟩,
        lt_of_lt_of_eq (Nat.zero_lt_of_lt h2m) (ite_eq_left hact).symm⟩

/-- Canonical specification for `drainAncWalkGenProg` (no `TreeMemRep`, `ClmulTabRep`, or
`V ≤ 2 ^ w` bound required): establishes `DrainAncWalkPre` and a pre-forest `Memory.FramedTriple`
(`cost ≤ 170 * (ℓ₀ - 1)`) walking `y` from `ℓ₀ - 1` down to `sl y`. -/
theorem drainAncWalk_spec (hU : U ≤ 2 ^ w)
    (hfr₀ : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdesc₀ : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hwp : ∀ (m : ℕ) (_ : 2 ≤ m) (hm_lt : m < ℓ₀),
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (workPathBitOff (nodeSubEnvOf (canonicalTreeLayout h w base)) m 0)
        (descFieldBits (canonicalSchedule h)) w s₀.mem =
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val)
    (hinj : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
      Set.InjOn (seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀))
        (seeds.activeAt S_dom m (hm_lt.le.trans hℓ₀)
          ((canonicalSchedule h).ancestorAt hm_lt.le u₀)))
    (hanc₀ : ∀ (m : ℕ) (h2m : 2 ≤ m) (hm_lt : m < ℓ₀),
      AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D_prev mem_in s₀.mem)
    {y : Fin (canonicalSchedule h).paddedUniv}
    (hy_act : y ∈ seeds.activeAt S_dom ℓ₀ hℓ₀ u₀) (hy_not_D : y ∉ D_prev)
    (hsl1 : 1 ≤ sl y) (hsl_lt : sl y < ℓ₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env := (waitParamsOf tl, workPathOffOf P)
    let startId := (seeds.idAt (ℓ₀ - 1) (hsl1.trans (Nat.le_sub_one_of_lt hsl_lt))
      ((Nat.sub_le ℓ₀ 1).trans hℓ₀) y).val
    DrainAncWalkPre w (env, (ℓ₀ - 1, startId)) s₀ ∧
    Memory.FramedTriple w s₀ (drainAncWalkGenProg (env, (ℓ₀ - 1, startId))) (170 * (ℓ₀ - 1))
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (DrainWalkPost h w base ℓ₀ hℓ₀ seeds S_dom D_prev sl u₀ y hsl1 hsl_lt mem_in s₀) := by
  intro P tl env startId
  let init : DrainWalkState := ⟨if ℓ₀ - 1 = 1 then 0 else 1, 1, ℓ₀ - 1, startId, 0⟩
  let I := DrainWalkInv h w base ℓ₀ hℓ₀ seeds S_dom D_prev sl u₀ y hsl1 mem_in s₀
  have hinv₀ : I init s₀ := DrainWalkInv.mk_step rfl (Nat.le_sub_one_of_lt hsl_lt) (by omega) rfl
    hwf₀ (fun j h2j hj => by
      simpa only [show ¬ ℓ₀ - 1 < j by omega, ↓reduceIte] using hanc₀ j h2j hj) (fun _ _ _ => rfl)
  have hrk₀ : (if init.active = 1 then init.lvl else 0) ≤ ℓ₀ - 1 := by
    split_ifs <;> simp only [init, le_refl, Nat.zero_le]
  have hpf := canonical_preForest_ctx h hU
  obtain ⟨hsafe, hvh, hng, hi_end, hmod, hcost⟩ := boundedWhile_spec drainWalkGuard
    drainAncWalkStepProg DrainAncWalkStepPre w env 170 I
    (fun a _ => if a.active = 1 then a.lvl else 0) _
    (fun _ _ hi hr hg => Nat.not_lt.mpr ((ite_eq_left (hg.trans hi.one_eq)).symm.trans_le hr.le)
      (Nat.zero_lt_of_lt (hi.active_ge (hg.trans hi.one_eq))))
    (fun ⟨_, _, _, _, _⟩ _ hi hg => by
      obtain ⟨hsp, hft⟩ := drainAncWalkStep_spec hU (canonical_region_order h) hpf
        (hfr₀.trans_eq hi.fr_eq.symm) hdesc₀ hwp hinj hy_act hy_not_D hi (hg.trans hi.one_eq)
      exact ⟨hsp, framedTriple_iff_realization.mp hft⟩)
    (ℓ₀ - 1) init s₀ hinv₀ hrk₀
  refine ⟨⟨hpf.w_pos, hsafe⟩, ?_⟩
  simp only [drainAncWalkGenProg, drainAncWalkLoopProg, bind_pure_comp]
  refine FramedTriple.map (fun r : DrainWalkState => DrainWalkOut.mk r.lvl r.idVal r.node)
    (Memory.FramedTriple.mono ((framedTriple_iff_realization (c := 170 * (ℓ₀ - 1))
      (Q := fun r t' => I r t' ∧ ¬ drainWalkGuard env r)).mpr
      ⟨hvh, hcost.trans (by omega), hmod, hi_end, hng⟩) le_rfl
      fun ⟨act, _, m, _, _⟩ _ ⟨hi, hng'⟩ => ?_)
  have hna : act ≠ 1 := fun ha => hng' (ha.trans hi.one_eq.symm)
  obtain rfl : m = sl y := (hi.stopped hna).1
  refine ⟨rfl, hi.id_eq, (hi.stopped hna).2, hi.fr_eq, hi.wf, fun j h2j hj => ?_, hi.outside_eq⟩
  by_cases hlt : sl y < j
  · simpa only [hlt, ↓reduceIte] using hi.anc_ok j h2j hj
  · obtain ⟨wl, hrep, hinv, hent⟩ : AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ j h2j hj
        D_prev mem_in _ := by simpa only [hlt, ↓reduceIte] using hi.anc_ok j h2j hj
    have hy_j := seeds.activeAt_subset_ancestor hj.le hℓ₀ u₀ hy_act
    let idJ := seeds.idAt j (Nat.one_le_of_lt h2j) (hj.le.trans hℓ₀) y
    have hnm := hinv.notMem_of_le (hinj j h2j hj) hy_j (Nat.le_of_not_lt hlt)
    have he := (wl.entries_remove idJ).trans (List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr
      fun (e : p.1 = idJ) => hnm ((wl.mem_dom_iff idJ).mpr (e ▸ List.mem_map_of_mem hp)))
    have hrm : wl.remove idJ = wl := Eq.mpr (WaitingList.mk.injEq ..) he
    exact ancWaitAt_of_remove hinv hent (hinj j h2j hj) hy_j (hrm.symm ▸ hrep)

end WalkSpec

/-! ## Section 3: `DrainWaitEnv` and Read-Only Ancestor Locator (`drainLocateAncGenProg`) -/

/-- `67`-word shared runtime environment for subtree-root waiting-list draining (`RootForestEnv`
[14] + `WaitEnvParams` [5] + `InnerEnvParams` [6] + `workPathOff` [1] + `SlotDecodeCfg` [24] +
`EmitCoordEnv` [17]). -/
structure DrainWaitEnv where
  /-- Level-1 root storage forest environment. -/
  fe : RootForestEnv
  /-- Waiting-list environment-builder parameters. -/
  wp : WaitEnvParams
  /-- Inner-table environment-builder parameters. -/
  ip : InnerEnvParams
  /-- Starting bit offset of the staged `workPath` scratch stack. -/
  workPathOff : ℕ
  /-- Compact slot-decoder configuration for the rebuilt subtree. -/
  dec : SlotDecodeCfg
  /-- Coordinate-to-item emitter environment for the rebuilt subtree. -/
  emitEnv : EmitCoordEnv
  deriving DecidableEq

/-- Faithful `67`-word register encoding of `DrainWaitEnv`. -/
word_enc_structure encDrainWaitEnv : DrainWaitEnv where
  fe : encRootForestEnv, wp : encWaitEnvParams, ip : encInnerEnvParams,
  workPathOff : wordWords, dec : encSlotDecodeCfg, emitEnv : encEmitCoordEnv

instance : WordEncoding DrainWaitEnv := ⟨67, encDrainWaitEnv⟩

/-- Project `DrainWaitEnv` from `(tl, wpOff, dec, emitEnv)`. -/
@[expose] def mkDrainWaitEnv (tl : TreeLayout) (wpOff : ℕ) (dec : SlotDecodeCfg)
    (emitEnv : EmitCoordEnv) : DrainWaitEnv :=
  ⟨tl.fe, waitParamsOf tl, innerParamsOf tl, wpOff, dec, emitEnv⟩

/-- Canonical `DrainWaitEnv` for subtree `(ℓ₀, u₀)` (`1 ≤ ℓ₀`) on `canonicalTreeLayout h w base`. -/
@[expose] def canonicalDrainWaitEnv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : DrainWaitEnv :=
  let P := canonicalSchedule h
  mkDrainWaitEnv (canonicalTreeLayout h w base) (workPathOffOf P)
    (mkCanonicalSlotDecodeCfg h w base ℓ₀ (P.ancestorAt h1₀ u₀).val u₀.val)
    (canonicalEmitCoordEnv h w base ℓ₀ u₀.val)

/-- Three-word result of `drainLocateAncGenProg`: external slot index, stored quotient, and stored
full value at the strict-ancestor storage level. -/
structure DrainLocOut where
  /-- Logical slot index inside the ancestor root table (`m = 1`) or inner table (`2 ≤ m`). -/
  sExt : ℕ
  /-- Stored level-`m` quotient. -/
  quot : ℕ
  /-- Stored full dictionary value. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `DrainLocOut`. -/
word_enc_structure encDrainLocOut : DrainLocOut where
  sExt : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding DrainLocOut := ⟨3, encDrainLocOut⟩

private def drainLocateRootProg : DrainWaitEnv × ℕ → Memory.Prog DrainLocOut
  | (env, id1) => do
    let se ← mkRootSliceEnvGenProg (env.fe, env.dec.rootU1)
    let lk ← btreeLookupGenProg (se, id1)
    let q1 ← readRootQuotGenProg (env.fe, (env.dec.rootU1, lk.2))
    let v1 ← poolReadValGenProg (env.dec.pool, (env.dec.rootU1, lk.2))
    pure ⟨lk.2, q1, v1⟩

private def DrainLocateRootPre (w : ℕ) : DrainWaitEnv × ℕ → Memory.State → Prop
  | (env, id1), s =>
    let p_se := mkRootSliceEnvGenProg (env.fe, env.dec.rootU1)
    let se := (Memory.spec 0).clientResult s p_se
    let s₁ := (Memory.spec 0).clientState s p_se
    let p_bt := btreeLookupGenProg (se, id1)
    let lk := (Memory.spec 0).clientResult s₁ p_bt
    let s₂ := (Memory.spec 0).clientState s₁ p_bt
    let s₃ := (Memory.spec 0).clientState s₂
      (readRootQuotGenProg (env.fe, (env.dec.rootU1, lk.2)))
    MkRootSliceEnvPre w (env.fe, env.dec.rootU1) s ∧
    BTreeQueryPre w (se, id1) s₁ ∧
    RootLocalSlotPre w (env.fe, (env.dec.rootU1, lk.2)) s₂ ∧
    PoolPointPre w (env.dec.pool, (env.dec.rootU1, lk.2)) s₃

private theorem realizes_drainLocateRoot :
    Realizes .exact drainLocateRootProg WordEncoding.encode WordEncoding.encode
      DrainLocateRootPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen,
    realizes_readRootQuotGen, realizes_poolReadValGen]
  all_goals
    rcases d with ⟨env, id1⟩
    obtain ⟨hse, hbt, hrq, hpv⟩ := h
    first | exact hse | exact hbt | exact hrq | exact hpv

private def drainLocateInnerProg : DrainWaitEnv × DrainWalkOut → Memory.Prog DrainLocOut
  | (env, loc) => do
    let ie ← buildNodeInnerEnvGenProg ((env.ip, loc.lvl), loc.node)
    let lk ← innerLocateGenProg (ie, loc.idVal)
    let (_, qv) ← innerQueryGenProg (ie, loc.idVal)
    pure ⟨lk.2, qv.1, qv.2⟩

private def DrainLocateInnerPre (w : ℕ) : DrainWaitEnv × DrainWalkOut → Memory.State → Prop
  | (env, loc), s =>
    let p_ie := buildNodeInnerEnvGenProg ((env.ip, loc.lvl), loc.node)
    let ie := (Memory.spec 0).clientResult s p_ie
    let s₁ := (Memory.spec 0).clientState s p_ie
    let s₂ := (Memory.spec 0).clientState s₁ (innerLocateGenProg (ie, loc.idVal))
    BuildNodeInnerEnvPre w ((env.ip, loc.lvl), loc.node) s ∧
    InnerLocatePre w (ie, loc.idVal) s₁ ∧
    InnerQueryPre w (ie, loc.idVal) s₂

private theorem realizes_drainLocateInner :
    Realizes .exact drainLocateInnerProg WordEncoding.encode WordEncoding.encode
      DrainLocateInnerPre (fun _ _ => 0) := by
  realize [realizes_buildNodeInnerEnvGen, realizes_innerLocateGen, realizes_innerQueryGen]
  all_goals
    rcases d with ⟨env, loc⟩
    obtain ⟨hie, hlk, hq⟩ := h
    first | exact hie | exact hlk | exact hq

/-- Non-exposed read-only strict-ancestor slot locator: dispatches on `loc.lvl = 1` to look up
`(sExt, quot, val)` in root `env.dec.rootU1` or inner table `(loc.lvl, loc.node)`
(`cost ≤ 270` canonically). -/
def drainLocateAncGenProg : DrainWaitEnv × DrainWalkOut → Memory.Prog DrainLocOut
  | (env, loc) =>
    if loc.lvl = 1 then drainLocateRootProg (env, loc.idVal)
    else drainLocateInnerProg (env, loc)

/-- Non-exposed safety precondition for `drainLocateAncGenProg`, discharged canonically by
`drainLocateAnc_spec`. -/
def DrainLocateAncPre (w : ℕ) : DrainWaitEnv × DrainWalkOut → Memory.State → Prop
  | (env, loc), s =>
    1 ≤ w ∧
    (loc.lvl = 1 → DrainLocateRootPre w (env, loc.idVal) s) ∧
    (¬ loc.lvl = 1 → DrainLocateInnerPre w (env, loc) s)

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`drainLocateAncGenProg`. -/
theorem realizes_drainLocateAncGen :
    Realizes .exact drainLocateAncGenProg WordEncoding.encode WordEncoding.encode
      DrainLocateAncPre (fun _ _ => 0) := by
  realize [realizes_drainLocateRoot, realizes_drainLocateInner]
  all_goals
    rcases d with ⟨env, loc⟩
    obtain ⟨hw1, hr, hi⟩ := h
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.mp hw1)
    first | exact hr (by assumption) | exact hi (by assumption) | wram_omega

/-- `drainLocateAncGenProg` unconditionally performs at least `1` memory operation in both
branches (used to discharge `Realizes.iterate₀` in the outer waiting-list drain loop). -/
theorem memoryCost_drainLocateAnc_pos (d : DrainWaitEnv × DrainWalkOut) (s : Memory.State) :
    1 ≤ memoryCost (drainLocateAncGenProg d) s := by
  rcases d with ⟨env, loc⟩
  dsimp only [drainLocateAncGenProg]
  split_ifs
  · dsimp only [drainLocateRootProg]
    rw [mkRootSliceEnvGenProg_eq, pure_bind]
    prog_cost [memoryCost_readRootQuotGenProg]
  · obtain ⟨_, hmc, _⟩ := buildNodeInnerEnv_state_and_cost env.ip loc.lvl loc.node s
    dsimp only [drainLocateInnerProg]
    prog_cost

/-- Base-state and evolving-state context for locating strict-ancestor slots of subtree `(ℓ₀, u₀)`
against a `TreeMemRep` snapshot `s_base`, allowing the shared root value pool in `s` to have been
extended beyond `readRootCount tl.fe s_base.mem u₁.val` (e.g. by a prior `poolPushBack`). -/
structure DrainBaseCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base padCard ℓ₀ : ℕ) (h1₀ : 1 ≤ ℓ₀)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st_base : (canonicalSchedule h).TreeState) (counts_pre : ℕ → ℕ) (vals_pre : ℕ → ℕ → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (s_base s : Memory.State) : Prop where
  /-- Key universe fits weakly in one machine word. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe fits weakly in one machine word. -/
  v_le : V ≤ 2 ^ w
  /-- Base frontier covers the full canonical layout. -/
  fr_base : base + totalSpaceWords h w ≤ s_base.frontier
  /-- Full tree representation holds on `s_base.mem`. -/
  rep_base : TreeMemRep h w base scheme st_base padCard s_base.mem
  /-- Current state agrees with `s_base` on frontier, well-formedness, and static regions. -/
  agrees : AgreesStaticWith h w base s_base s
  /-- Inner-node payload region `[payloadBaseOffOf h, leafSlotsBaseOffOf h)` matches `s_base`. -/
  pay_eq : ∀ off wd, payloadBaseOffOf h ≤ off → off + wd ≤ leafSlotsBaseOffOf h →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s_base.mem
  /-- Root-forest metadata region `[forestBitOffOf P, rootPoolOff fe)` matches `s_base`. -/
  forest_eq : ∀ off wd, forestBitOffOf (canonicalSchedule h) ≤ off →
    off + wd ≤ rootPoolOff (canonicalTreeLayout h w base).fe →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s_base.mem
  /-- Shared root value pool in `s` represents `(counts_pre, vals_pre)`. -/
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
    counts_pre vals_pre s.mem
  /-- Root `u₁`'s base active count is at most `counts_pre u₁.val`. -/
  cnt_le :
    let u₁ := (canonicalSchedule h).ancestorAt h1₀ u₀
    readRootCount (canonicalTreeLayout h w base).fe s_base.mem u₁.val ≤ counts_pre u₁.val
  /-- Every base-active slot of root `u₁` keeps its base pool value in `vals_pre`. -/
  vals_agree :
    let tl := canonicalTreeLayout h w base
    let pe := rootPoolEnv tl.fe
    let u₁ := (canonicalSchedule h).ancestorAt h1₀ u₀
    ∀ idx < readRootCount tl.fe s_base.mem u₁.val,
      vals_pre u₁.val idx = readPoolSlot pe s_base.mem (poolSlotOf pe s_base.mem u₁.val idx)

/-- Postcondition of `drainLocateAnc_spec` for a key `y` stored at strict-ancestor level `m`. -/
structure DrainLocPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ m : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (h1m : 1 ≤ m) (hm_lt : m < ℓ₀)
    (st_base : (canonicalSchedule h).TreeState) (vals_pre : ℕ → ℕ → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (y : Fin (canonicalSchedule h).paddedUniv) (vy : Fin (canonicalSchedule h).valBound)
    (mem_base : ℕ → ℕ) (s : Memory.State) (out : DrainLocOut) (t : Memory.State) : Prop where
  /-- Memory state is completely unchanged. -/
  state_eq : t = s
  /-- Returned quotient equals `y`'s quotient at level `m`. -/
  quot_eq : out.quot = (st_base.seeds.quotAt m h1m (hm_lt.le.trans hℓ₀) y).val
  /-- Returned value equals `vy.val`. -/
  val_eq : out.val = vy.val
  /-- Root (`m = 1`) slot witness against `mem_base` and `vals_pre`. -/
  lvl1_case : m = 1 →
    let tl := canonicalTreeLayout h w base
    let u₁ := (canonicalSchedule h).ancestorAt (h1m.trans hm_lt.le) u₀
    out.sExt < readRootCount tl.fe mem_base u₁.val ∧
      rootMapOf tl.fe mem_base u₁.val
        (st_base.seeds.idAt 1 le_rfl (h1m.trans (hm_lt.le.trans hℓ₀)) y).val = some out.sExt ∧
      vals_pre u₁.val out.sExt = vy.val
  /-- Inner (`2 ≤ m < ℓ₀`) slot witness and base-memory low-bit readback. -/
  inner_case : ∀ h2m : 2 ≤ m,
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let uM := P.ancestorAt hm_lt.le u₀
    let ie := nodeInnerTableEnv h w tl.mm.streamBase m uM.val
    ∃ hsExt : out.sExt < P.tableCap m,
      (st_base.inner m h2m (hm_lt.trans_le hℓ₀) uM).table.tableMeta.slots ⟨out.sExt, hsExt⟩ =
        some (st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y) ∧
      readBitsAt tl.mm.streamBase (ie.payloadBitOff + out.sExt * innerSlotBits ie + ie.quotBits)
        (valLowBitsOf h) w mem_base = vy.val % 2 ^ valLowBitsOf h

section LocateSpec

variable {w base padCard ℓ₀ : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme
    (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st_base : (canonicalSchedule h).TreeState} {counts_pre : ℕ → ℕ} {vals_pre : ℕ → ℕ → ℕ}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s_base s : Memory.State}

/-- Transport `DrainBaseCtx` across a transition preserving `AgreesStaticWith` and all bitstream
slices starting at or above `forestBitOffOf P`. -/
theorem DrainBaseCtx.of_frame {h1₀ : 1 ≤ ℓ₀} {t : Memory.State}
    (hctx : DrainBaseCtx h w base padCard ℓ₀ h1₀ scheme st_base counts_pre vals_pre u₀ s_base s)
    (hagr : AgreesStaticWith h w base s t)
    (hhi : ∀ off wd, forestBitOffOf (canonicalSchedule h) ≤ off →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w t.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem) :
    DrainBaseCtx h w base padCard ℓ₀ h1₀ scheme st_base counts_pre vals_pre u₀ s_base t := by
  obtain ⟨h01, h12, h23, h34, _⟩ := rootOff_le (canonicalTreeLayout h w base).fe
  exact { hctx with
    agrees := hctx.agrees.trans hagr
    pay_eq := fun o wd ha hb =>
      (hhi o wd ((canonical_region_order h).fbo_pay.trans ha)).trans (hctx.pay_eq o wd ha hb)
    forest_eq := fun o wd ha hb => (hhi o wd ha).trans (hctx.forest_eq o wd ha hb)
    pool_rep := rootPool_mem_congr hctx.pool_rep fun o wd ha =>
      hhi o wd ((h01.trans (h12.trans (h23.trans h34))).trans ha) }

private theorem drainLocateRoot_spec {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {h1_lt : 1 < ℓ₀}
    (hctx : DrainBaseCtx h w base padCard ℓ₀ h1_lt.le scheme st_base counts_pre vals_pre u₀
      s_base s)
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hq_y : st_base.nodeQuery scheme 1 le_rfl (h1_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt h1_lt.le u₀)
      (st_base.seeds.idAt 1 le_rfl (h1_lt.le.trans hℓ₀) y) =
      some (st_base.seeds.quotAt 1 le_rfl (h1_lt.le.trans hℓ₀) y, vy)) :
    let env := canonicalDrainWaitEnv h w base ℓ₀ h1_lt.le u₀
    let id1 := st_base.seeds.idAt 1 le_rfl (h1_lt.le.trans hℓ₀) y
    DrainLocateRootPre w (env, id1.val) s ∧
    Memory.FramedTriple w s (drainLocateRootProg (env, id1.val)) 270 ∅
      (DrainLocPost h w base ℓ₀ 1 hℓ₀ le_rfl h1_lt st_base vals_pre u₀ y vy s_base.mem s) := by
  intro env id1
  let u₁ := (canonicalSchedule h).ancestorAt h1_lt.le u₀
  have hu₁ : u₁.val < (canonicalTreeLayout h w base).fe.numRoots := u₁.isLt
  have hv_rf := canonical_rootForestEnvValid (base := base) h hctx.u_le hctx.v_le
    (hctx.fr_base.trans_eq hctx.agrees.fr_eq.symm)
  obtain ⟨_, hcore_b, hq_tbl⟩ := hctx.rep_base.rootRep
  obtain ⟨_, _, hsl_eq, hkq_eq⟩ := pool_write_frame hv_rf.w_eq hctx.forest_eq
  rw [TreeSchedule.TreeState.nodeQuery_one] at hq_y
  have hqm := hq_tbl u₁ id1
  rw [hq_y] at hqm
  obtain ⟨sExt, hmap, hqv⟩ := Option.map_eq_some_iff.mp hqm.symm
  obtain ⟨hq_b, hv_b⟩ := Prod.mk.inj hqv
  have hs_cnt := ((rootMapPrefix_eq_some_iff (hcore_b.key_inj u₁.val hu₁)).mp hmap).1
  have hs_tc := hs_cnt.trans_le (rootCount_le_tc hcore_b hu₁)
  have hs_cp := hs_cnt.trans_le hctx.cnt_le
  obtain ⟨_, hrd_b, _⟩ := poolSlotOf_spec hcore_b.pool hu₁
    (by simpa only [rootCountsOf, ite_eq_left hu₁] using hs_cnt)
  have hv_eq := (hctx.vals_agree sExt hs_cnt).trans (hrd_b.trans hv_b)
  have hsl_rep := validRootSlice_toBTreeSliceRep u₁.val hcore_b.fe_eq
    (hcore_b.insCount_le u₁.val hu₁) ((hsl_eq u₁.val hu₁).symm ▸ hcore_b.slice_valid u₁.val hu₁)
  obtain ⟨_, _, hr₁, hs₁, hbt_eq, _, ht₁, hr₁'⟩ :=
    (btreeLookupGenProg_framedTriple (hv_rf.slice hu₁) hsl_rep id1.isLt).exists_eq
  simp only [ht₁, hr₁', hmap] at hbt_eq
  have hrq_ft := readRootQuot_framedTriple hv_rf hu₁ hs_tc
  have hs₂ := (clientState_width w _ s).symm.trans hrq_ft.post.2
  have hpv_ft := poolReadVal_framedTriple hv_rf.pool hv_rf.frontier_le hctx.pool_rep hu₁ hs_cp
  refine ⟨?_, ?_⟩
  · dsimp only [DrainLocateRootPre, env, canonicalDrainWaitEnv, mkDrainWaitEnv,
      mkCanonicalSlotDecodeCfg]
    rw [clientResult_mkRootSliceEnvGenProg, clientState_mkRootSliceEnvGenProg,
      hr₁.trans hr₁', hs₁.trans ht₁, hmap]
    dsimp only
    rw [hs₂]
    exact ⟨⟨_, _, hv_rf, hu₁⟩, ⟨_, _, _, hv_rf.slice hu₁, hsl_rep, id1.isLt⟩,
      ⟨_, _, hv_rf, hu₁, hs_tc⟩,
      ⟨_, _, _, _, hv_rf.pool, hv_rf.frontier_le, hctx.pool_rep, hu₁, hs_cp⟩⟩
  · dsimp only [drainLocateRootProg]
    rw [mkRootSliceEnvGenProg_eq, pure_bind]
    framed_walk
    exact ⟨rfl, (hkq_eq u₁.val hu₁ sExt hs_tc).2.trans hq_b, hv_eq,
      fun _ => ⟨hs_cnt, hmap, hv_eq⟩, fun h2 => absurd h2 (by decide)⟩

private theorem drainLocateInner_spec {m : ℕ} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {h2m : 2 ≤ m} {hm_lt : m < ℓ₀}
    (hctx : DrainBaseCtx h w base padCard ℓ₀ ((Nat.one_le_of_lt h2m).trans hm_lt.le)
      scheme st_base counts_pre vals_pre u₀ s_base s)
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hq_y : st_base.nodeQuery scheme m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀)
      (st_base.seeds.idAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀) y) =
      some (st_base.seeds.quotAt m (Nat.one_le_of_lt h2m) (hm_lt.le.trans hℓ₀) y, vy)) :
    let h1m := Nat.one_le_of_lt h2m
    let env := canonicalDrainWaitEnv h w base ℓ₀ (h1m.trans hm_lt.le) u₀
    let uM := (canonicalSchedule h).ancestorAt hm_lt.le u₀
    let idM := st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y
    DrainLocateInnerPre w (env, ⟨m, idM.val, uM.val⟩) s ∧
    Memory.FramedTriple w s (drainLocateInnerProg (env, ⟨m, idM.val, uM.val⟩)) 270 ∅
      (DrainLocPost h w base ℓ₀ m hℓ₀ h1m hm_lt st_base vals_pre u₀ y vy s_base.mem s) := by
  intro h1m env uM idM
  let tl := canonicalTreeLayout h w base
  have hmlt_d := hm_lt.trans_le hℓ₀
  have hro := canonical_region_order h
  have hfr_st : tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s.frontier :=
    (canonical_streamBase_add_eq h).trans_le (hctx.fr_base.trans_eq hctx.agrees.fr_eq.symm)
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hctx.u_le hctx.v_le
  obtain ⟨hm_lo, hm_hi⟩ := innerMeta_bounds h w tl.mm.streamBase h2m hmlt_d uM
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w tl.mm.streamBase m h2m hmlt_d uM
  have hs3_wth := hro.s3_l2.trans (hro.l2_lsh.trans hro.lsh_lt_wth.le)
  have hmbd := ((Nat.le_add_right _ _).trans (hm_hi.trans hs3_wth)).trans_lt
    ((canonical_preForest_ctx h hctx.u_le).wth_lt_fbo.trans (forestBitOff_lt_layoutTotalBits h))
  have hir_b := hctx.rep_base.innerRep m h2m hmlt_d uM
  have hir_s := hir_b.congr (hctx.agrees.mid_bits _ _ hm_lo (hm_hi.trans hs3_wth))
    fun o wd ha hb => hctx.pay_eq o wd (hp_lo.trans ha) (hb.trans hp_hi)
  rw [TreeSchedule.TreeState.nodeQuery_inner scheme st_base h1m h2m hmlt_d hmlt_d.le] at hq_y
  obtain ⟨i₀, hloc, hqv⟩ := Option.map_eq_some_iff.mp
    ((StorageTable.query_eq_map_payload _ idM).symm.trans hq_y)
  have hsl_i := (StorageTableMeta.locateSlot_eq_some_iff _ idM i₀).mp hloc
  obtain ⟨hie_pre, hie_ft⟩ := buildNodeInnerEnv_of_base hctx.u_le hctx.v_le hctx.fr_base
    hctx.rep_base hctx.agrees h2m hmlt_d uM
  obtain ⟨_, _, _, hs₂, hlk_eq, _, ht₂, hr₂'⟩ :=
    (innerLocate_framedTriple (w := w) rfl hir_s.metaRep hmbd hfr_st idM).exists_eq
  dsimp only [nodeInnerTableEnv] at hr₂'
  rw [hloc] at hr₂'
  simp only [ht₂, hr₂'] at hlk_eq
  have hq_eq := (innerQuery_framedTriple (w := w) rfl hir_s hmbd (hp_hi.trans_lt hro.sl_lt_tb)
    hfr_st idM).mono le_rfl fun r _ ⟨ht, hr⟩ => And.intro (show r =
      (1, ((st_base.seeds.quotAt m h1m hmlt_d.le y).val, vy.val)) by
        dsimp only [nodeInnerTableEnv] at hr
        rwa [hq_y] at hr) ht
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, hr₁, hs₁, _, _, hr₁', ht₁⟩ := hie_ft.exists_eq
    dsimp only [DrainLocateInnerPre, env, canonicalDrainWaitEnv, mkDrainWaitEnv]
    rw [hr₁.trans hr₁', hs₁.trans ht₁, hs₂.trans ht₂]
    exact ⟨hie_pre, ⟨_, _, rfl, idM.isLt, hir_s.metaRep, hmbd, hfr_st⟩,
      ⟨_, _, rfl, idM.isLt, hir_s.metaRep, hir_s.quotBits_le_w, hir_s.valBits_le_w,
        hmbd, hp_hi.trans_lt hro.sl_lt_tb, hfit_tb, hfr_st⟩⟩
  · dsimp only [drainLocateInnerProg]
    framed_walk
    exact ⟨rfl, rfl, rfl, fun h1 => absurd h1 (Nat.ne_of_gt h2m), fun _ => ⟨i₀.isLt, hsl_i,
      (readBitsAt_low_bits (valLowBitsOf_le h).1 hir_b.valBits_le_w).trans
        (congrArg (· % 2 ^ valLowBitsOf h) ((hir_b.val_eq i₀
          (Option.isSome_iff_exists.mpr ⟨idM, hsl_i⟩)).trans (congrArg (fun p => p.2.val) hqv)))⟩⟩

/-- Canonical read-only specification for `drainLocateAncGenProg`: establishes `DrainLocateAncPre`
and an empty-frame `Memory.FramedTriple` (`cost ≤ 270`) for any key `y` stored at strict-ancestor
level `1 ≤ m < ℓ₀`. -/
theorem drainLocateAnc_spec {m : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (h1m : 1 ≤ m) (hm_lt : m < ℓ₀)
    (hctx : DrainBaseCtx h w base padCard ℓ₀ (h1m.trans hm_lt.le) scheme st_base counts_pre vals_pre
      u₀ s_base s)
    {y : Fin (canonicalSchedule h).paddedUniv} {vy : Fin (canonicalSchedule h).valBound}
    (hq_y : st_base.nodeQuery scheme m h1m (hm_lt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hm_lt.le u₀)
      (st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y) =
      some (st_base.seeds.quotAt m h1m (hm_lt.le.trans hℓ₀) y, vy))
    {loc : DrainWalkOut} (hlvl : loc.lvl = m)
    (hid : loc.idVal = (st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y).val)
    (hnode : 2 ≤ m → loc.node = ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val) :
    let env := canonicalDrainWaitEnv h w base ℓ₀ (h1m.trans hm_lt.le) u₀
    DrainLocateAncPre w (env, loc) s ∧
    Memory.FramedTriple w s (drainLocateAncGenProg (env, loc)) 270 ∅
      (DrainLocPost h w base ℓ₀ m hℓ₀ h1m hm_lt st_base vals_pre u₀ y vy s_base.mem s) := by
  intro env
  have hw1 : 1 ≤ w := (canonical_preForest_ctx h hctx.u_le).w_pos
  rcases eq_or_ne m 1 with rfl | hm1
  · obtain ⟨hpre, hft⟩ := drainLocateRoot_spec hctx hq_y
    refine ⟨⟨hw1, fun _ => hid.symm ▸ hpre, fun hn => absurd hlvl hn⟩, ?_⟩
    simpa only [drainLocateAncGenProg, hlvl, hid, ↓reduceIte] using hft
  · have h2m : 2 ≤ m := Nat.lt_of_le_of_ne h1m (Ne.symm hm1)
    obtain ⟨hpre, hft⟩ := drainLocateInner_spec (h2m := h2m) hctx hq_y
    have hloc : loc = ⟨m, (st_base.seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y).val,
        ((canonicalSchedule h).ancestorAt hm_lt.le u₀).val⟩ := by rw [← hid, ← hnode h2m, ← hlvl]
    rw [hloc]
    refine ⟨⟨hw1, fun h1 => absurd h1 hm1, fun _ => hpre⟩, ?_⟩
    simpa only [drainLocateAncGenProg, hm1, ↓reduceIte] using hft

end LocateSpec

/-! ## Section 4: External-Slot Write, Downward Step, and Emit (`drainWriteAndEmitGenProg`) -/

/-- Eight-word per-item argument record for `drainWriteAndEmitGenProg` (`5` scalar words plus
`LevelCoordWord` [3]). -/
structure DrainEmitArg where
  /-- Target index in the external strict-ancestor slot table `dec.extTabBitOff`. -/
  idxExt : ℕ
  /-- Target record index in the subtree item buffer `emitEnv.buf`. -/
  emitIdx : ℕ
  /-- Strict-ancestor storage level `1 ≤ lvl < emitEnv.lvl0`. -/
  lvl : ℕ
  /-- Logical slot index inside the ancestor storage table. -/
  sExt : ℕ
  /-- Full dictionary value of the drained item. -/
  val : ℕ
  /-- Level-`lvl` coordinate `(node, id, quot)` of the drained item. -/
  coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `8`-word register encoding of `DrainEmitArg`. -/
word_enc_structure encDrainEmitArg : DrainEmitArg where
  idxExt : wordWords, emitIdx : wordWords, lvl : wordWords,
  sExt : wordWords, val : wordWords, coord : encLevelCoordWord

instance : WordEncoding DrainEmitArg := ⟨8, encDrainEmitArg⟩

/-- Worst-case memory-cost bound sum for stepping one coordinate forward from level `m` to `ℓ₀`
via `SubtreeHarvest.stepCoordDownLoopGenProg`. -/
@[expose] def drainStepDownCost (P : TreeSchedule) (m ℓ₀ : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico m ℓ₀,
    (96 + (routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap))

/-- Non-exposed parameter-free `Memory.Prog` recording a vacated external strict-ancestor slot at
`extTab[a.idxExt]` (setting `hasOld = 1` for any previously occupied slot, with `oldId1` populated
and read only when `jExt = 1 ∧ hasOld = 1`), packing its external slot code, stepping `a.coord`
down from `a.lvl` to `emitEnv.lvl0`, and emitting the primitive item tuple at `buf[a.emitIdx]`,
returning `a.emitIdx + 1`
(`cost ≤ 136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P m ℓ₀` canonically). -/
def drainWriteAndEmitGenProg : (SlotDecodeCfg × EmitCoordEnv) × DrainEmitArg → Memory.Prog ℕ
  | ((dec, emitEnv), a) => do
    writeExtEntryGenProg
      ((dec, a.idxExt), ⟨a.lvl, a.sExt, 1, if a.lvl = 1 then a.coord.id else 0⟩)
    let code ← packSlotCodeGenProg ⟨dec.shiftBits, dec.depth + 1, 0, a.idxExt⟩
    let c0 ← stepCoordDownLoopGenProg (⟨emitEnv.de, a.lvl, a.coord⟩, emitEnv.lvl0 - a.lvl)
    emitCoordItemGenProg (emitEnv, ⟨a.emitIdx, c0.id, c0.quot, code, a.val⟩)

/-- Non-exposed safety precondition for `drainWriteAndEmitGenProg`, discharged canonically by
`drainWriteAndEmit_spec`. -/
def DrainWriteAndEmitPre (w : ℕ) :
    (SlotDecodeCfg × EmitCoordEnv) × DrainEmitArg → Memory.State → Prop
  | ((dec, emitEnv), a), s =>
    let s₁ := (Memory.spec 0).clientState s (writeExtEntryGenProg
      ((dec, a.idxExt), ⟨a.lvl, a.sExt, 1, if a.lvl = 1 then a.coord.id else 0⟩))
    let p_pk := packSlotCodeGenProg ⟨dec.shiftBits, dec.depth + 1, 0, a.idxExt⟩
    let code := (Memory.spec 0).clientResult s₁ p_pk
    let s₂ := (Memory.spec 0).clientState s₁ p_pk
    let p_sd := stepCoordDownLoopGenProg (⟨emitEnv.de, a.lvl, a.coord⟩, emitEnv.lvl0 - a.lvl)
    let c0 := (Memory.spec 0).clientResult s₂ p_sd
    let s₃ := (Memory.spec 0).clientState s₂ p_sd
    a.lvl ≤ emitEnv.lvl0 ∧
    Fits w (dec.depth + 1) ∧
    Fits w (packSlotCode dec.shiftBits (dec.depth + 1) 0 a.idxExt) ∧
    WriteExtEntryPre w dec a.idxExt s ∧
    StepCoordDownLoopPre w (⟨emitEnv.de, a.lvl, a.coord⟩, emitEnv.lvl0 - a.lvl) s₂ ∧
    EmitCoordItemPre w emitEnv ⟨a.emitIdx, c0.id, c0.quot, code, a.val⟩ s₃

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`drainWriteAndEmitGenProg`. -/
theorem realizes_drainWriteAndEmitGen :
    Realizes .exact drainWriteAndEmitGenProg WordEncoding.encode WordEncoding.encode
      DrainWriteAndEmitPre (fun _ _ => 0) := by
  realize [realizes_writeExtEntryGen, realizes_packSlotCodeGen,
    realizes_stepCoordDownLoopGen, realizes_emitCoordItemGen]
  all_goals
    rcases d with ⟨⟨dec, emitEnv⟩, a⟩
    obtain ⟨hlvl, hdep, hpk, hwe, hsd, hem⟩ := h
    first | exact hlvl | exact hwe | exact hpk | exact hsd | exact hem | wram_omega

/-- Postcondition of `drainWriteAndEmit_spec` after writing `extTab[idxExt]` and emitting `y` at
`buf[emitIdx]`. -/
structure DrainWriteEmitPost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ m idxExt emitIdx sExt : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (h1m : 1 ≤ m) (hm_lt : m < ℓ₀)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (y : Fin (canonicalSchedule h).paddedUniv) (vy : Fin (canonicalSchedule h).valBound)
    (s₀ : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Returned index is `emitIdx + 1`, frontier and `Memory.WellFormed w` hold, and
  `SeedsAndDescReady` is preserved. -/
  coord : SeedsCoordPost h w base seeds s₀ (emitIdx + 1) res s'
  /-- Item record `emitIdx` stores `y`'s primitive tuple tagged with its external slot code. -/
  emitted :
    let P := canonicalSchedule h
    EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ s'.mem emitIdx y
      (packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idxExt) vy
  /-- External-table entry `idxExt` stores `⟨m, sExt, 1, if m = 1 then idM else 0⟩`, where
  `hasOld = 1` marks any previously occupied external slot and `oldId1` is read only when
  `jExt = 1 ∧ hasOld = 1`. -/
  ext_eq :
    let P := canonicalSchedule h
    let dec :=
      mkCanonicalSlotDecodeCfg h w base ℓ₀ (P.ancestorAt (h1m.trans hm_lt.le) u₀).val u₀.val
    readExtEntry dec s'.mem idxExt =
      ⟨m, sExt, 1, if m = 1 then (seeds.idAt m h1m (hm_lt.le.trans hℓ₀) y).val else 0⟩
  /-- Every bitstream slice disjoint from both `buf[emitIdx]` and `extTab[idxExt]` matches `s₀`. -/
  outside_eq : ∀ off width,
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let extOff := workRootOverflowSlotsOffOf P
    (off + width ≤ itemSlotBitOff buf emitIdx ∨ itemDoneBitOff buf emitIdx ≤ off) →
    (off + width ≤ extOff + idxExt * (4 * descFieldBits P) ∨
      extOff + (idxExt + 1) * (4 * descFieldBits P) ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s'.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₀.mem

private theorem drainWrite_entry_bounds {w ℓ₀ m idxExt emitIdx sExt idV : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h1m : 1 ≤ m) (hm_lt : m < ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hsExt : sExt < (canonicalSchedule h).tableCap m)
    (hidx_dl : idxExt < 2 * (canonicalSchedule h).delta ℓ₀ + 2)
    (hemit : emitIdx < workMaxSubtreeItems (canonicalSchedule h))
    (hidV : idV < 2 ^ (canonicalSchedule h).idBits m) :
    let P := canonicalSchedule h
    let fb := 2 ^ descFieldBits P
    let code := packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 idxExt
    Fits w (P.depth + 1) ∧ m < fb ∧ sExt < fb ∧ 1 < fb ∧
      (if m = 1 then idV else 0) < fb ∧ code < fb ∧ Fits w code ∧
      workSubtreeItemsOffOf P + emitIdx * (6 * descFieldBits P + 1) + 6 * descFieldBits P ≤
        workRootOverflowSlotsOffOf P ∧
      altSeedRegionOffOf P ≤ workRootOverflowSlotsOffOf P := by
  intro P fb code
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  have hp0 := canonical_slotCode_parts_lt_shiftBits h (h1m.trans hm_lt.le) hℓ₀
  have hpm := canonical_slotCode_parts_lt_shiftBits h h1m (hm_lt.le.trans hℓ₀)
  have hidm_fb := (canonical_idBits_le_descFieldBits h h1m (hm_lt.le.trans hℓ₀)).2
  have hqbm_fb : 2 ^ (P.idBits m / 4) ≤ fb :=
    Nat.pow_le_pow_right Nat.two_pos ((Nat.div_le_self _ 4).trans hidm_fb)
  have hdep_fb : P.depth + 1 < fb := hpm.depth_succ_lt.trans_le hqbm_fb
  obtain ⟨hcode_fb, hcode_fit⟩ := packSlotCode_canonical_bounds h hU (h1m.trans hm_lt.le) hℓ₀
    hp0.depth_succ_lt (Nat.two_pow_pos _) (hidx_dl.trans hp0.extBound_lt)
  have hwo := canonical_prePassWorkOrder h
  obtain ⟨_, _, haw, hwa⟩ := seedRegion_le_waitRegion P
  have hit_ext := hwo.items_bucket.trans hwo.bucket_ext
  refine ⟨hdep_fb.trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w),
    (hm_lt.trans_le hℓ₀).trans ((Nat.lt_succ_self _).trans hdep_fb),
    (hsExt.trans (hpm.tableCap_lt m le_rfl (hm_lt.trans_le hℓ₀))).trans_le hqbm_fb,
    Nat.one_lt_two_pow (Nat.ne_of_gt hfb1), ?_, hcode_fb, hcode_fit,
    ((Nat.add_le_add_left (Nat.le_succ _) _).trans ((Nat.add_assoc _ _ _).le.trans
      (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt hemit) _))).trans hit_ext,
    haw.trans (hwa.trans (hwo.radix_items.trans ((Nat.le_add_right _ _).trans hit_ext)))⟩
  split_ifs
  · exact hidV.trans_le (Nat.pow_le_pow_right Nat.two_pos hidm_fb)
  · exact Nat.two_pow_pos _

/-- Canonical specification for `drainWriteAndEmitGenProg` (no `TreeMemRep` or `V ≤ 2 ^ w` bound
required): establishes `DrainWriteAndEmitPre` and a `Memory.FramedTriple`
(`cost ≤ 136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P m ℓ₀`) over
`Ops.queryModSet h w base`. -/
theorem drainWriteAndEmit_spec {w base ℓ₀ m idxExt emitIdx sExt : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (h1m : 1 ≤ m) (hm_lt : m < ℓ₀)
    {y : Fin (canonicalSchedule h).paddedUniv} (hy_node : seeds.nodeAt ℓ₀ hℓ₀ y = u₀)
    (vy : Fin (canonicalSchedule h).valBound)
    (hsExt : sExt < (canonicalSchedule h).tableCap m)
    (hidx_dl : idxExt < 2 * (canonicalSchedule h).delta ℓ₀ + 2)
    (hemit : emitIdx < workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let h1₀ := h1m.trans hm_lt.le
    let hmd := hm_lt.le.trans hℓ₀
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ (P.ancestorAt h1₀ u₀).val u₀.val
    let emitEnv := canonicalEmitCoordEnv h w base ℓ₀ u₀.val
    let arg : DrainEmitArg := ⟨idxExt, emitIdx, m, sExt, vy.val,
      ⟨(P.ancestorAt hm_lt.le u₀).val, (seeds.idAt m h1m hmd y).val,
        (seeds.quotAt m h1m hmd y).val⟩⟩
    DrainWriteAndEmitPre w ((dec, emitEnv), arg) s₀ ∧
    Memory.FramedTriple w s₀ (drainWriteAndEmitGenProg ((dec, emitEnv), arg))
      (136 + idCompressorCostBound P ℓ₀ P.cap + drainStepDownCost P m ℓ₀)
      (queryModSet h w base)
      (DrainWriteEmitPost h w base ℓ₀ m idxExt emitIdx sExt hℓ₀ h1m hm_lt seeds u₀ y vy s₀) := by
  intro P h1₀ hmd dec emitEnv arg
  let tl := canonicalTreeLayout h w base
  obtain ⟨hdep_fit, hm_fb, hs_fb, h1_fb, hid_fb, hcode_fb, hcode_fit, hdone_ext, halt_ext⟩ :=
    drainWrite_entry_bounds h hU h1m hm_lt hℓ₀ hsExt hidx_dl hemit (seeds.idAt m h1m hmd y).isLt
  obtain ⟨hwe_pre, hwe_ft⟩ := writeExtEntry_canonical_spec (ℓ₀ := ℓ₀)
    (rootU1 := (P.ancestorAt h1₀ u₀).val) (subRoot := u₀.val) hU (canonical_forest_frontier hfr)
    hwf₀ (hidx_dl.trans_le (canonical_extBound_le_workMax h h1₀ hℓ₀))
    ⟨m, sExt, 1, if m = 1 then (seeds.idAt m h1m hmd y).val else 0⟩ hm_fb hs_fb h1_fb hid_fb
  obtain ⟨⟨⟩, s₁, _, hs₁, hwe_eq, hmod₁, hp₁⟩ := hwe_ft.exists_eq
  have hsd₁ := hsd₀.congr hU (clmul_of_stream_modifies hU hfr hsd₀.clmulRep hmod₁)
    fun o wd hb => hp₁.outside_eq o wd (Or.inl (hb.trans (halt_ext.trans (Nat.le_add_right _ _))))
  have hfr₁ := hfr.trans_eq hp₁.frontier_eq.symm
  have hnode_m : (seeds.levelCoordEquiv m h1m hmd y).node.val = (P.ancestorAt hm_lt.le u₀).val :=
    congrArg Fin.val ((seeds.levelCoordEquiv_node h1m hmd y).trans
      ((seeds.ancestorAt_nodeAt hm_lt.le hℓ₀ y).symm.trans (congrArg _ hy_node)))
  obtain ⟨hsd_pre, hsd_ft⟩ := stepCoordDownLoop_seeds_spec hU hfr₁ hp₁.wf hsd₁ h1m hm_lt.le hℓ₀ y
  rw [hnode_m] at hsd_pre hsd_ft
  rw [← Finset.sum_Ico_eq_sum_range (fun j => 96 + (routerRoundCostBound (canonicalSchedule h) j
    (canonicalSchedule h).cap + idCompressorCostBound (canonicalSchedule h) (j + 1)
    (canonicalSchedule h).cap)) m ℓ₀] at hsd_ft
  obtain ⟨_, s₂, hr₂, hs₂, hsd_eq, _, hp₂⟩ := hsd_ft.exists_eq
  have hmem₂ : ∀ a, tl.mm.streamBase ≤ a → s₂.mem a = s₁.mem a := fun a ha => by
    rw [← (clientState_width w _ s₁).trans hs₂]
    exact hsd_ft.mem_eq_of_frontier_eq hsd_ft.post.frontier_eq a fun haS => Nat.not_le.mpr
      ((Set.mem_Ico.mp haS).2.trans_le
        (show base + scratchWords P w ≤ tl.mm.streamBase from Nat.le_add_right _ _)) ha
  have hrd₂ (o wd : ℕ) : readBitsAt tl.mm.streamBase o wd w s₂.mem =
      readBitsAt tl.mm.streamBase o wd w s₁.mem := readBitsAt_congr_ge hmem₂
  obtain ⟨hem_pre, hem_ft⟩ := emitCoordItem_canonical_spec hU (hfr₁.trans_eq hp₂.frontier_eq.symm)
    hp₂.wf hp₂.ready h1₀ hℓ₀ hy_node vy hcode_fb hemit
  obtain ⟨_, _, _, _, hem_eq, _, hp₃⟩ := hem_ft.exists_eq
  refine ⟨?_, ?_⟩
  · dsimp only [DrainWriteAndEmitPre, arg, dec]
    rw [hs₁, packSlotCodeGenProg_eq_pure, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure]
    dsimp only [emitEnv, canonicalEmitCoordEnv, TreeSchedule.SeedAssignment.idAt,
      TreeSchedule.SeedAssignment.quotAt, P]
    rw [hr₂.trans hp₂.result_eq, hs₂]
    exact ⟨hm_lt.le, hdep_fit, hcode_fit, hwe_pre, hsd_pre, hem_pre⟩
  · have hwe_S := hwe_eq.frame_mono (S' := queryModSet h w base) Set.subset_union_right
    have hsd_S := hsd_eq.frame_mono (S' := queryModSet h w base) Set.subset_union_left
    have hem_S := hem_eq.frame_mono (S' := queryModSet h w base) subset_rfl
    rw [hp₂.result_eq] at hsd_S
    clear hwe_ft hwe_eq hsd_ft hsd_eq hem_ft hem_eq
    dsimp only [drainWriteAndEmitGenProg, arg, drainStepDownCost, P]
    simp only [packSlotCodeGenProg_eq_pure, pure_bind]
    framed_walk
    exact ⟨⟨hp₃.coord.result_eq,
        hp₃.coord.frontier_eq.trans (hp₂.frontier_eq.trans hp₁.frontier_eq),
        hp₃.coord.wf, hp₃.coord.ready⟩, hp₃.emitted,
      (readExtEntry_congr fun o wd ha _ =>
        (hp₃.outside_eq o wd (Or.inr (hdone_ext.trans ((Nat.le_add_right _ _).trans ha)))).trans
          (hrd₂ o wd)).trans hp₁.read_eq,
      fun o wd hb he => (hp₃.outside_eq o wd hb).trans ((hrd₂ o wd).trans (hp₁.outside_eq o wd he))⟩

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s₁ s₂ : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₀ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
      let env := canonicalDrainWaitEnv h w 0 2 (by decide) u₀
      extractBTreeSlice (rootSliceEnv tl.fe 0) tl.fe.nSlice s₂.mem =
        extractBTreeSlice (rootSliceEnv tl.fe 0) tl.fe.nSlice s₁.mem ∧
      readRootQuot tl.fe s₂.mem 0 0 = readRootQuot tl.fe s₁.mem 0 0 ∧
      readBitsAt tl.mm.streamBase
        (decodePoolSlotOff (rootPoolEnv tl.fe) 0 0 s₂.mem) (valLowBitsOf h) w s₂.mem =
        1 % 2 ^ valLowBitsOf h ∧
      (Memory.spec w).clientResult s₂ (readRootQuotGenProg (tl.fe, (0, 0))) =
        readRootQuot tl.fe s₂.mem 0 0 ∧
      1 ≤ memoryCost (drainLocateAncGenProg (env, ⟨1, 0, 0⟩)) s₂ ∧
      1 ≤ memoryCost (drainLocateAncGenProg (env, ⟨2, 0, 0⟩)) s₂ := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, _, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  have hv₀ := canonical_rootForestEnvValid (base := 0) h le_rfl le_rfl hfr₀
  obtain ⟨_, s₁, _, _, _, _, hwf₁, hfr₁, _, hrep₁, _⟩ :=
    (rootInitAllGenProg_framedTriple hv₀ hwf₀ rfl).exists_eq
  have hv₁ := hv₀.of_frontier hfr₁.ge
  have ⟨_, hcore₁, _⟩ := hrep₁
  have hcnt0 : ∀ u : ℕ, rootCountsOf (canonicalTreeLayout h (2 * L) 0).fe s₁.mem u = 0 :=
    fun u => by
      by_cases hu : u < (canonicalTreeLayout h (2 * L) 0).fe.numRoots
      · rw [rootCountsOf, ite_eq_left hu, hrep₁.count_eq_card_dom ⟨u, hu⟩,
          StorageTable.dom_empty, Finset.card_empty]
      · rw [rootCountsOf, ite_eq_right hu]
  obtain ⟨htc1, hpc1⟩ := canonical_root_caps_pos h
  have hw_pos : 0 < w := pos_of_packedWords_le hwf₀ hv₀.frontier_le
  obtain ⟨_, s₂, _, _, _, _, hfr₂, _, _, hpool₂, hout₂⟩ :=
    (poolPushBack_framedTriple (u₁ := 0) (count_b := 0) (val := 1)
      hv₁.pool hwf₁ hv₁.frontier_le (rootPoolPtrBounds_of_valid hv₁) hcore₁.pool
      (P.numNodes_pos 1) (hcnt0 0).symm htc1
      (by
        simp only [hcnt0, Finset.sum_const_zero, Nat.zero_add]
        exact hpc1)
      (Nat.one_lt_two_pow hw_pos.ne')).exists_eq
  have hlow := decodePoolSlotOff_lowBits_of_rep (u := 0) (sExt := 0) le_rfl hpool₂
    (P.numNodes_pos 1) (by simpa only [Function.update_self] using Nat.zero_lt_one)
  simp only [Function.update_self] at hlow
  have hrq := readRootQuot_framedTriple (hv₁.of_frontier hfr₂.ge) (P.numNodes_pos 1) htc1
  obtain ⟨_, _, hsl_eq, hkq_eq⟩ :=
    pool_write_frame hv₁.w_eq fun o wd _ hb => hout₂ o wd (Or.inl hb)
  exact ⟨L, h, s₁, s₂, hsl_eq 0 (P.numNodes_pos 1), (hkq_eq 0 (P.numNodes_pos 1) 0 htc1).2,
    hlow, hrq.post.1,
    memoryCost_drainLocateAnc_pos _ s₂, memoryCost_drainLocateAnc_pos _ s₂⟩

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s_wk s_we : Memory.State) (seeds : (canonicalSchedule h).SeedAssignment)
      (x : Fin (canonicalSchedule h).paddedUniv) (val : Fin (canonicalSchedule h).valBound)
      (out : DrainWalkOut),
      let w := 2 * L
      let P := canonicalSchedule h
      let h2 : 2 ≤ P.depth := P.two_le_depth
      let u₀ := seeds.nodeAt 2 h2 x
      DrainWalkPost h w 0 2 h2 seeds {x} ∅ (fun _ => 1) u₀ x le_rfl Nat.one_lt_two s.mem s
        out s_wk ∧
      DrainWriteEmitPost h w 0 2 1 0 0 0 h2 le_rfl Nat.one_lt_two seeds u₀ x val s 1 s_we := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hsb_fr : tl.mm.streamBase ≤ s₀.frontier :=
    (Nat.le_add_right _ _).trans ((canonical_streamBase_add_eq h).trans_le hfr₀)
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := s₀) hwf₀ hsb_fr
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  let s := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  have hmem₁ : ∀ a, tl.mm.streamBase ≤ a → s.mem a = s₀.mem a := fun a ha =>
    hinit.mem_eq_of_frontier_eq hfr₁ a fun haS =>
      Nat.not_le.mpr (show a < tl.mm.streamBase from (Set.mem_Ico.mp haS).2) ha
  have hdesc₁ := hdesc₀.congr fun _ _ _ => readBitsAt_congr_ge hmem₁
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s.mem
  have hsd : SeedsAndDescReady h w 0 seeds s.mem := ⟨hcl₁, hdesc₁, rfl⟩
  have hfr : 0 + totalSpaceWords h w ≤ s.frontier := hfr₀.trans_eq hfr₁.symm
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  let val : Fin P.valBound := ⟨0, P.val_pos⟩
  have h2 : 2 ≤ P.depth := P.two_le_depth
  have hwm : 0 < workMaxSubtreeItems P := (canonical_preForest_ctx h (le_refl (2 ^ w))).wm_pos
  obtain ⟨_, hwk_ft⟩ := drainAncWalk_spec (S_dom := {x}) (D_prev := ∅) (sl := fun _ => 1)
    (mem_in := s.mem) le_rfl (canonical_forest_frontier hfr) hwf₁ hdesc₁ h2 (seeds.nodeAt 2 h2 x)
    (fun _ h2m hm => absurd hm (Nat.not_lt.mpr h2m))
    (fun _ h2m hm => absurd hm (Nat.not_lt.mpr h2m))
    (fun _ h2m hm => absurd hm (Nat.not_lt.mpr h2m))
    (TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨Finset.mem_singleton_self x, rfl⟩)
    (Finset.notMem_empty x) le_rfl Nat.one_lt_two
  obtain ⟨_, hwe_ft⟩ := drainWriteAndEmit_spec (idxExt := 0) (emitIdx := 0) (sExt := 0)
    le_rfl hfr hwf₁ hsd h2 (seeds.nodeAt 2 h2 x) le_rfl Nat.one_lt_two rfl val
    (canonical_root_caps_pos h).1 (Nat.add_pos_right _ Nat.two_pos) hwm
  exact ⟨L, h, s, _, _, seeds, x, val, _, hwk_ft.post,
    hwe_ft.post.coord.result_eq ▸ hwe_ft.post⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
