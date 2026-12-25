/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Mirror
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.StrideOmega

/-!
# Deletion Path-Stack Scratch Helpers and Non-Root Node Primitives

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.3, Algorithm 3, `DeleteAndGetQuotient`, with level-3 DFS metadata mirroring from
Section 5.6 and workspace scratch reuse toward Section 5.5, Algorithm 4). Provides:

1. **Path-stack scratch helpers (`workPathOff`):** `readWorkPathFieldGenProg` (`cost ≤ 2`,
   read-only) and `writeWorkPathFieldGenProg` (`cost ≤ 4`, pre-forest frame) accessing the four
   `descFieldBits`-wide fields per level `0 ≤ ℓ ≤ depth` inside
   `[workPathOffOf P, workRadixArrOffOf P)`, together with bounds, slot disjointness, and
   `treeMemRep_of_workPath_write` for any `writeBitsAt` inside
   `[workTmpHdrOffOf P, forestBitOffOf P)`. All canonical lemmas here require only `U ≤ 2 ^ w` (no
   `V` bound).
2. **Waiting-list head peek and uniform removal:** `waitPeekPrevGenProg` (`cost ≤ 2`, read-only,
   reusing `InnerStorageWait.WaitPopPre`) returning the parent ID of the head entry of a nonempty
   `WaitingList`, and `nodeRemoveWaitSubGenProg` (`cost ≤ 162`, pre-forest frame, `U ≤ 2 ^ w` only)
   refining `TreeState.removeWaitAtNode` with `UpdateOps.PreWorkUpdatePost` (preserving slices at or
   above `workTmpHdrOffOf P`).
3. **Uniform non-root pop-and-replace:** `nodeReplaceSubGenProg` (requiring `U ≤ 2 ^ w` and
   `V < 2 ^ w`, full-bitstream frame) popping the head of `(ℓ, u)`'s nonempty waiting list and
   replacing `kOld` with `(yCur, (qNew, vNew))`, refining `TreeState.replaceAtNode` at cost `≤ 280`
   for `2 ≤ ℓ < depth` (via `innerReplaceGenProg` and `mirrorSub3InnerMetaGenProg`) and
   `≤ 112 * DynamicMatching.rounds scheme (st.leaves u).dom + 388` for `ℓ = depth` (via
   `stageLeafHdrGenProg`, `minimapReplaceGenProg`, and `commitLeafHdrGenProg`), while preserving
   `rootForestPot` and every bitstream slice contained in `[workPathOffOf P, forestBitOffOf P)`.

## Main definitions

* `WorkPathFieldArgs`, `encWorkPathFieldArgs`: `35`-word argument record `(env, level, field)` and
  its register encoding for `workPathOff` scratch-stack accesses.
* `workPathBitOff`: bit offset of field `fld` at level `ℓ` in the `workPathOff` scratch stack.
* `WorkPathFieldPre`: shared safety domain for `readWorkPathFieldGenProg` and
  `writeWorkPathFieldGenProg`.
* `readWorkPathFieldGenProg`, `writeWorkPathFieldGenProg`: parameter-free `Memory.Prog` field
  reader and writer on the `workPathOff` scratch stack.
* `waitPeekPrevGenProg`: read-only `Memory.Prog` reading the head parent ID of a `WaitingList`.
* `nodeRemoveWaitSubGenProg`, `NodeRemoveWaitSubPre`: uniform non-root waiting-list removal program
  (reusing `Ops.NodeKeySubArgs`) and its safety domain.
* `NodeReplaceSubArgs`, `encNodeReplaceSubArgs`: `43`-word argument record
  `(env, mmRep, level, node, kOld, qNew, vNew)` and its register encoding for
  `nodeReplaceSubGenProg`.
* `nodeReplaceSubGenProg`, `NodeReplaceSubPre`: uniform non-root waiting-list pop-and-replace
  program and its safety domain.

## Main results

* `clientState_readWorkPathFieldGenProg`, `memoryCost_readWorkPathFieldGenProg`,
  `clientState_writeWorkPathFieldGenProg`: exact post-state equations for the `workPathOff` reader
  and writer, and the exact `2`-call memory cost of `readWorkPathFieldGenProg`.
* `workPathFieldPre_arith`: word-fit arithmetic bounds (`4 < 2 ^ w`, slot index, and expanded
  `workPathBitOff`) extracted from `WorkPathFieldPre`.
* `realizes_readWorkPathFieldGen`, `realizes_writeWorkPathFieldGen`: exact Word-RAM realization
  certificates under `WorkPathFieldPre`.
* `workPathBitOff_bounds`, `workPathBitOff_disjoint`: canonical containment inside
  `[workPathOffOf P, workRadixArrOffOf P) ⊆ [workPathOffOf P, forestBitOffOf P)` and pairwise
  disjointness of distinct `(ℓ, fld)` slots.
* `readWorkPathField_spec`, `writeWorkPathField_spec`: canonical `WorkPathFieldPre` and
  `Memory.FramedTriple` specifications (costs `2` and `4`) without `TreeMemRep`.
* `treeMemRep_of_workPath_write`: preservation of `TreeMemRep` and `rootForestPot` across any
  `writeBitsAt` inside `[workTmpHdrOffOf P, forestBitOffOf P)`.
* `clientState_waitPeekPrevGenProg`, `realizes_waitPeekPrevGen`, `waitPeekPrev_framedTriple`:
  post-state equation, exact realization under `WaitPopPre`, and cost-`2` read-only
  `Memory.FramedTriple` for `waitPeekPrevGenProg`.
* `realizes_nodeRemoveWaitSubGen`, `nodeRemoveWaitSub_spec`: exact realization and canonical
  cost-`162` `Memory.FramedTriple` for `nodeRemoveWaitSubGenProg` returning `PreWorkUpdatePost`.
* `realizes_nodeReplaceSubGen`, `nodeReplaceSub_spec`: exact realization and canonical
  `Memory.FramedTriple` for `nodeReplaceSubGenProg` returning `CanonicalCoordPost` plus
  preservation of slices in `[workPathOffOf P, forestBitOffOf P)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
  (nodeWait_inner nodeWait_depth inner_updateInner_self inner_updateInner_of_ne)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
  (LevelDescAccessPre readLevelDescPure readLevelDescPure_eq_of_enc encLevelDesc_readLevelDescPure
   readLevelDesc_state_and_cost)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

/-! ## Section 1: `workPathOff` Scratch-Stack Helpers -/

/-- `35`-word argument record `(env, level, field)` for `readWorkPathFieldGenProg` and
`writeWorkPathFieldGenProg`. -/
structure WorkPathFieldArgs where
  /-- Compact non-root node environment (`33` words). -/
  env : NodeSubEnv
  /-- Stack level index `ℓ` (`0 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- Per-level slot index `fld` (`fld < 4`). -/
  field : ℕ
  deriving DecidableEq

/-- Faithful `35`-word register encoding of `WorkPathFieldArgs`. -/
word_enc_structure encWorkPathFieldArgs : WorkPathFieldArgs where
  env : encNodeSubEnv, level : wordWords, field : wordWords

instance : WordEncoding WorkPathFieldArgs := ⟨35, encWorkPathFieldArgs⟩

/-- Bit offset of field `fld` at level `ℓ` in the `workPathOff` scratch stack starting immediately
after the staged leaf header `[workTmpHdrOff, workTmpHdrOff + hdrBits)`. -/
@[expose] def workPathBitOff (ns : NodeSubEnv) (ℓ fld : ℕ) : ℕ :=
  ns.ls.workTmpHdrOff + ns.ls.mm.hdrBits + (ℓ * 4 + fld) * ns.ip.descFieldBits

/-- Shared safety domain for `readWorkPathFieldGenProg` and `writeWorkPathFieldGenProg`, enforcing
`3 ≤ w`, positive `descFieldBits`, `a.level ≤ a.env.ls.depth`, `a.field < 4`, word-fit of
`workPathBitOff`, and `BitAccessPre` on the addressed field. -/
structure WorkPathFieldPre (w : ℕ) (a : WorkPathFieldArgs) (s : Memory.State) : Prop where
  /-- Word width holds the stride constant `4` (`4 < 2 ^ w`). -/
  three_le_w : 3 ≤ w
  /-- Descriptor field width is positive, bounding `level * 4 + field` by the offset. -/
  fieldBits_pos : 0 < a.env.ip.descFieldBits
  /-- Stack level lies within `0..depth`. -/
  level_le_depth : a.level ≤ a.env.ls.depth
  /-- Per-level field index lies in `0..3`. -/
  field_lt_four : a.field < 4
  /-- Computed field bit offset fits in a `w`-bit word. -/
  fit_off : Fits w (workPathBitOff a.env a.level a.field)
  /-- Underlying `descFieldBits`-wide bitstream access precondition. -/
  access : BitAccessPre w ⟨a.env.ip.streamBase, workPathBitOff a.env a.level a.field,
    a.env.ip.descFieldBits, a.env.ip.w⟩ s

/-- Read the `descFieldBits`-wide field at `workPathBitOff a.env a.level a.field` (`35`-word input,
`cost ≤ 2`). -/
def readWorkPathFieldGenProg (a : WorkPathFieldArgs) : Memory.Prog ℕ :=
  let off := a.env.ls.workTmpHdrOff + a.env.ls.mm.hdrBits +
    (a.level * 4 + a.field) * a.env.ip.descFieldBits
  readBitsAtGenProg ⟨a.env.ip.streamBase, off, a.env.ip.descFieldBits, a.env.ip.w⟩

/-- Write `val` into the `descFieldBits`-wide field at `workPathBitOff a.env a.level a.field`
(`36`-word input, `cost ≤ 4`). -/
def writeWorkPathFieldGenProg : WorkPathFieldArgs × ℕ → Memory.Prog Unit
  | (a, val) =>
    let off := a.env.ls.workTmpHdrOff + a.env.ls.mm.hdrBits +
      (a.level * 4 + a.field) * a.env.ip.descFieldBits
    writeBitsAtGenProg (⟨a.env.ip.streamBase, off, a.env.ip.descFieldBits, a.env.ip.w⟩, val)

/-- `readWorkPathFieldGenProg` leaves the memory state unchanged. -/
theorem clientState_readWorkPathFieldGenProg (a : WorkPathFieldArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (readWorkPathFieldGenProg a) = s :=
  clientState_readBitsAtGenProg _ s

/-- `readWorkPathFieldGenProg` issues exactly `2` memory operations. -/
theorem memoryCost_readWorkPathFieldGenProg (a : WorkPathFieldArgs) (s : Memory.State) :
    memoryCost (readWorkPathFieldGenProg a) s = 2 :=
  memoryCost_readBitsAtGenProg _ s

/-- `writeWorkPathFieldGenProg` updates memory via `writeBitsAt` at `workPathBitOff` and preserves
`s.frontier`. -/
theorem clientState_writeWorkPathFieldGenProg (a : WorkPathFieldArgs) (val : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (writeWorkPathFieldGenProg (a, val)) =
      { mem := writeBitsAt a.env.ip.streamBase (workPathBitOff a.env a.level a.field)
          a.env.ip.descFieldBits a.env.ip.w s.mem val
        frontier := s.frontier } :=
  clientState_writeBitsAtGenProg _ val s

/-- Word-fit arithmetic bounds extracted from `WorkPathFieldPre`: `4 < 2 ^ w`, the linear slot
index `a.level * 4 + a.field < 2 ^ w`, and the expanded `workPathBitOff` sum `< 2 ^ w`. -/
theorem workPathFieldPre_arith {w : ℕ} {a : WorkPathFieldArgs} {s : Memory.State}
    (h : WorkPathFieldPre w a s) :
    4 < 2 ^ w ∧
    a.level * 4 + a.field < 2 ^ w ∧
    a.env.ls.workTmpHdrOff + a.env.ls.mm.hdrBits +
      (a.level * 4 + a.field) * a.env.ip.descFieldBits < 2 ^ w := by
  have h4 : 4 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos h.three_le_w)
  have hidx : a.level * 4 + a.field ≤ (a.level * 4 + a.field) * a.env.ip.descFieldBits :=
    Nat.le_mul_of_pos_right _ h.fieldBits_pos
  have hoff : a.env.ls.workTmpHdrOff + a.env.ls.mm.hdrBits +
      (a.level * 4 + a.field) * a.env.ip.descFieldBits < 2 ^ w := h.fit_off
  exact ⟨h4, by omega, hoff⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `readWorkPathFieldGenProg`. -/
theorem realizes_readWorkPathFieldGen :
    Realizes .exact readWorkPathFieldGenProg WordEncoding.encode WordEncoding.encode
      WorkPathFieldPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨h4, hidx, hoff⟩ := workPathFieldPre_arith h
    first
    | exact h.access
    | (change _ < 2 ^ w
       omega)

/-- Uniform parameter-free `Realizes .exact` certificate for `writeWorkPathFieldGenProg`. -/
theorem realizes_writeWorkPathFieldGen :
    Realizes .exact writeWorkPathFieldGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => WorkPathFieldPre w a s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨a, _⟩
    obtain ⟨h4, hidx, hoff⟩ := workPathFieldPre_arith h
    first
    | exact h.access
    | (change _ < 2 ^ w
       omega)

/-- Every in-range canonical `workPathOff` field `(ℓ, fld)` (`ℓ ≤ depth`, `fld < 4`) lies inside
`[workPathOffOf P, workRadixArrOffOf P)`, and `workRadixArrOffOf P ≤ forestBitOffOf P`. -/
theorem workPathBitOff_bounds {U V n R p_min q_min p_max q_max ℓ fld : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hfld : fld < 4) :
    let P := canonicalSchedule h
    let ns := nodeSubEnvOf (canonicalTreeLayout h w base)
    workPathOffOf P ≤ workPathBitOff ns ℓ fld ∧
    workPathBitOff ns ℓ fld + descFieldBits P ≤ workRadixArrOffOf P ∧
    workRadixArrOffOf P ≤ forestBitOffOf P := by
  intro P ns
  have hmul : (ℓ * 4 + fld) * descFieldBits P + descFieldBits P ≤
      (P.depth + 1) * (4 * descFieldBits P) := by
    rw [← Nat.mul_assoc]
    dsimp only [P]
    stride_omega
  obtain ⟨hat, htc, hrf⟩ := workRadixArr_le_forest P
  have hcr : workRadixCntOffOf P ≤ workRootPrefOffOf P := by
    dsimp only [workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf]
    omega
  exact ⟨Nat.le_add_right _ _,
    (Nat.add_assoc (workPathOffOf P) _ _).le.trans (Nat.add_le_add_left hmul _),
    hat.trans (htc.trans (hcr.trans hrf))⟩

/-- Distinct `(ℓ, fld)` pairs with `fld, fld' < 4` occupy disjoint `descFieldBits`-wide slices in
the `workPathOff` scratch stack. -/
theorem workPathBitOff_disjoint (ns : NodeSubEnv) {ℓ fld ℓ' fld' : ℕ}
    (hfld : fld < 4) (hfld' : fld' < 4) (hne : ℓ ≠ ℓ' ∨ fld ≠ fld') :
    workPathBitOff ns ℓ fld + ns.ip.descFieldBits ≤ workPathBitOff ns ℓ' fld' ∨
      workPathBitOff ns ℓ' fld' + ns.ip.descFieldBits ≤ workPathBitOff ns ℓ fld :=
  level_slot_disj (baseOf := fun _ => ns.ls.workTmpHdrOff + ns.ls.mm.hdrBits)
    (strideOf := fun _ => ns.ip.descFieldBits) (j := 0) (ℓ := 0)
    (fun h => absurd h (lt_irrefl 0)) (fun h => absurd h (lt_irrefl 0))
    (fun _ => by omega) le_rfl le_rfl

private theorem canonical_three_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) : 3 ≤ w := by
  have hL : 300 ≤ Nat.log 2 n := h.three_hundred_le_log_log.trans (Nat.log_le_self 2 _)
  have hLw : Nat.log 2 n ≤ w := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt h.two_le_n).ne').trans
      ((Nat.le_mul_of_pos_left n Nat.two_pos).trans (h.two_mul_n_le_univ.trans hU)))
  omega

private theorem canonical_workPathField_pre {U V n R p_min q_min p_max q_max w base ℓ fld : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hfld : fld < 4) :
    let P := canonicalSchedule h
    let ns := nodeSubEnvOf (canonicalTreeLayout h w base)
    WorkPathFieldPre w ⟨ns, ℓ, fld⟩ s ∧ 0 < w ∧ descFieldBits P ≤ w ∧
      workPathBitOff ns ℓ fld < forestBitOffOf P := by
  intro P ns
  have hw3 := canonical_three_le_w h hU
  obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨_, hhi, hrf⟩ := workPathBitOff_bounds h w base hℓ hfld
  obtain ⟨_, _, hfbo_U⟩ := forestBitOff_slack_and_lt h
  have hlt : workPathBitOff ns ℓ fld < forestBitOffOf P := by
    dsimp only [P, ns]
    omega
  exact ⟨⟨hw3, hfb_pos, hℓ, hfld, hlt.trans (hfbo_U.trans_le hU),
      ⟨forestBitOffOf P, rfl, by omega, hfb_w, hlt, hfr⟩⟩,
    by omega, hfb_w, hlt⟩

/-- Canonical specification for `readWorkPathFieldGenProg` (no `TreeMemRep` or `V` bound required):
establishes `WorkPathFieldPre` and a cost-`2` read-only `Memory.FramedTriple` returning the stored
`descFieldBits`-wide value. -/
theorem readWorkPathField_spec {U V n R p_min q_min p_max q_max w base ℓ fld : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hfld : fld < 4) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : WorkPathFieldArgs := ⟨nodeSubEnvOf tl, ℓ, fld⟩
    WorkPathFieldPre w arg s ∧
    Memory.FramedTriple w s (readWorkPathFieldGenProg arg) 2 ∅ fun r t =>
      r = readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) ℓ fld)
        (descFieldBits P) w s.mem ∧ t = s := by
  intro P tl arg
  obtain ⟨hpre, hw_pos, _, hlt⟩ := canonical_workPathField_pre hU hfr hℓ hfld
  exact ⟨hpre, readBitsAtGenProg_framedTriple (w := w) (totalBits := forestBitOffOf P)
    (a := ⟨tl.mm.streamBase, workPathBitOff (nodeSubEnvOf tl) ℓ fld, descFieldBits P, w⟩)
    rfl hw_pos hlt hfr⟩

/-- Canonical specification for `writeWorkPathFieldGenProg` (no `TreeMemRep` or `V` bound required):
establishes `WorkPathFieldPre` and a cost-`4` `Memory.FramedTriple` confined to the pre-forest
bitstream word slice whose post-state updates memory via `writeBitsAt` and keeps `s.frontier`. -/
theorem writeWorkPathField_spec {U V n R p_min q_min p_max q_max w base ℓ fld : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hfld : fld < 4) (val : ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : WorkPathFieldArgs := ⟨nodeSubEnvOf tl, ℓ, fld⟩
    WorkPathFieldPre w arg s ∧
    Memory.FramedTriple w s (writeWorkPathFieldGenProg (arg, val)) 4
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)) fun _ t =>
      t = { mem := writeBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) ℓ fld)
              (descFieldBits P) w s.mem val
            frontier := s.frontier } := by
  intro P tl arg
  obtain ⟨hpre, _, hfb_w, hlt⟩ := canonical_workPathField_pre hU hfr hℓ hfld
  exact ⟨hpre, writeBitsAtGenProg_framedTriple (w := w) (totalBits := forestBitOffOf P)
    (a := ⟨tl.mm.streamBase, workPathBitOff (nodeSubEnvOf tl) ℓ fld, descFieldBits P, w⟩)
    rfl hfb_w hlt hwf hfr⟩

/-- Any `writeBitsAt` contained in the workspace interval `[workTmpHdrOffOf P, forestBitOffOf P)`
(in particular every `workPathOff` slot write) preserves both `TreeMemRep` and `rootForestPot`. -/
theorem treeMemRep_of_workPath_write
    {U V n R p_min q_min p_max q_max w base padCard off width val : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hlo : workTmpHdrOffOf (canonicalSchedule h) ≤ off)
    (hhi : off + width ≤ forestBitOffOf (canonicalSchedule h)) :
    let tl := canonicalTreeLayout h w base
    let mem' := writeBitsAt tl.mm.streamBase off width w mem val
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot tl.fe mem' = rootForestPot tl.fe mem := by
  intro tl mem'
  have hw_pos : 0 < w := Nat.zero_lt_of_lt (canonical_three_le_w h hU)
  have hpos : off < layoutTotalBits h :=
    ((Nat.le_add_right off width).trans hhi).trans_lt (forestBitOff_lt_layoutTotalBits h)
  have hcl := hrep.clmulRep.congr (mem' := mem') hw_pos fun _ _ ha2 =>
    writeBitsAt_outside (base := tl.mm.streamBase) (k := width) hw_pos hpos mem val
      fun hs => Nat.not_le.mpr ha2 hs.1
  exact ⟨congrTreeMemRep_nonwork hU hrep hcl
      (fun _ _ hb => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (hb.trans hlo)) mem val)
      (fun _ _ ha _ => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (hhi.trans ha)) mem val),
    (root_and_pot_congr (mem' := mem') hrep.rootRep fun _ _ ha _ =>
      readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (hhi.trans ha)) mem val).2⟩

/-! ## Section 2: Waiting-List Head Peek and Uniform Removal -/

/-- Read the parent-level ID (lane `0` of `valsWord` at `waitValsOff e`) of a `WaitingList` without
mutating memory (`7`-word input, `cost ≤ 2`). -/
def waitPeekPrevGenProg (e : WaitListEnv) : Memory.Prog ℕ := do
  let valsWord ← readBitsAtGenProg ⟨e.streamBase,
    e.waitBitOff + e.cntBits + e.cap * (e.idCurBits + 4), e.cap * e.idPrevBits, e.w⟩
  laneGetGenProg ((e.idPrevBits, valsWord), 0)

/-- `waitPeekPrevGenProg` leaves the memory state unchanged. -/
theorem clientState_waitPeekPrevGenProg (e : WaitListEnv) (s : Memory.State) :
    (Memory.spec 0).clientState s (waitPeekPrevGenProg e) = s := by
  dsimp only [waitPeekPrevGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientState_laneGetGenProg]

/-- Uniform parameter-free `Realizes .exact` certificate for `waitPeekPrevGenProg`, reusing
`InnerStorageWait.WaitPopPre` (nonemptiness ensures `1 ≤ e.cap`, hence `e.idPrevBits < w`). -/
theorem realizes_waitPeekPrevGen :
    Realizes .exact waitPeekPrevGenProg (WordEncoding.encode (α := WaitListEnv))
      (WordEncoding.encode (α := ℕ)) WaitPopPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_laneGetGen.toRealizes]
  all_goals
    obtain ⟨totalBits, wl, rfl, hne, hrep, hbd, hfit_tb, hfr⟩ := h
    have hcnt_pos : 0 < wl.entries.length :=
      List.length_pos_of_ne_nil (mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty)
    have hcap1 : 1 ≤ d.cap := hcnt_pos.trans_le wl.len_le
    have hip_pos : 1 ≤ d.idPrevBits := hrep.idPrev_pos
    have h2ip : 2 * d.idPrevBits ≤ d.w :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ d.cap + 1)).trans hrep.cap_vals_le_w
    have hvw : d.cap * d.idPrevBits ≤ d.w :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hrep.cap_vals_le_w
    have hic4 : d.idCurBits + 4 ≤ d.w :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.two_pos (Nat.succ_pos d.cap))).trans
        hrep.two_cap_keys_le_w
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    dsimp only [waitSliceBits, Fits] at hbd hfit_tb
    have hw_pos : 0 < d.w := by omega
    have hvo_lt : d.waitBitOff + d.cntBits + d.cap * (d.idCurBits + 4) < totalBits := by omega
    first
    | exact ⟨totalBits, rfl, hw_pos, hvw, hvo_lt, hfr⟩
    | exact (Nat.zero_mul _).symm ▸ Nat.two_pow_pos d.w
    | omega
    | (change _ < 2 ^ d.w
       omega)

/-- Read-only cost-`2` `Memory.FramedTriple` for `waitPeekPrevGenProg` on a nonempty `WaitingList`,
returning the parent ID of the entry returned by `wl.pop hne` and leaving `s` unchanged. (The
bound `waitValsOff e < totalBits` follows from `e.waitBitOff + waitSliceBits e < totalBits`.) -/
theorem waitPeekPrev_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hrep : WaitingListRep e wl s.mem)
    (hbd : waitValsOff e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hne : wl.dom.Nonempty) :
    Memory.FramedTriple w s (waitPeekPrevGenProg e) 2 ∅ fun out t =>
      match wl.pop hne with
      | ((_, vPop), _) => out = vPop.val ∧ t = s := by
  subst hew
  have hw_pos : 0 < e.w :=
    (Nat.mul_pos (Nat.succ_pos e.cap) hrep.idPrev_pos).trans_le hrep.cap_vals_le_w
  have hcnt_pos : 0 < wl.entries.length :=
    List.length_pos_of_ne_nil (mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty)
  have hhd : (wl.pop hne).1 = wl.entries[0] := by
    rw [WaitingList.pop_eq_head_remove, List.head_eq_getElem]
  rcases hpop : wl.pop hne with ⟨⟨kPop, vPop⟩, wl'⟩
  rw [hpop] at hhd
  dsimp only [waitPeekPrevGenProg] at hhd ⊢
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw_pos e.streamBase (waitValsOff e)
    (e.cap * e.idPrevBits) hbd hfr ?_
  rw [laneGetGenProg_eq_pure, hrep.val_lane_eq 0 hcnt_pos, ← hhd]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform non-root (`2 ≤ ℓ ≤ depth`) waiting-list removal `⟨env, ℓ, u, k⟩ ↦ ()` (`36`-word
`NodeKeySubArgs` input, `cost ≤ 162`). -/
def nodeRemoveWaitSubGenProg (a : NodeKeySubArgs) : Memory.Prog Unit := do
  let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node)
  waitRemoveGenProg (we, a.key)

/-- Safety domain for `nodeRemoveWaitSubGenProg`, enforcing `2 ≤ a.level ≤ a.env.ls.depth`,
`BuildNodeWaitEnvPre`, and `WaitKeyPre` on the decoded `WaitListEnv`. -/
structure NodeRemoveWaitSubPre (w : ℕ) (a : NodeKeySubArgs) (s : Memory.State) : Prop where
  /-- Target level is a non-root level (`2 ≤ a.level`). -/
  two_le_level : 2 ≤ a.level
  /-- Target level is at most the leaf level (`a.level ≤ a.env.ls.depth`). -/
  level_le_depth : a.level ≤ a.env.ls.depth
  /-- Precondition for decoding `(a.level, a.node)`'s `WaitListEnv`. -/
  build_wait : BuildNodeWaitEnvPre w ((waitParamsOfSub a.env, a.level), a.node) s
  /-- Precondition for removing `a.key` from the decoded `WaitListEnv`. -/
  remove_pre :
    WaitKeyPre w ((Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node)), a.key) s

/-- Uniform parameter-free `Realizes .exact` certificate for `nodeRemoveWaitSubGenProg`. -/
theorem realizes_nodeRemoveWaitSubGen :
    Realizes .exact nodeRemoveWaitSubGenProg WordEncoding.encode WordEncoding.encode
      NodeRemoveWaitSubPre (fun _ _ => 0) := by
  realize [realizes_buildNodeWaitEnvGen, realizes_waitRemoveGen]
  all_goals
    first
    | exact h.build_wait
    | (rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1]
       exact h.remove_pre)

private theorem canonical_buildWait_step
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let we := nodeWaitEnv P w tl.mm.streamBase ℓ u.val
    BuildNodeWaitEnvPre w ((waitParamsOf tl, ℓ), u.val) s ∧
    (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub (nodeSubEnvOf tl), ℓ), u.val)) = we ∧
    Memory.FramedTriple w s (buildNodeWaitEnvGenProg ((waitParamsOf tl, ℓ), u.val)) 144 ∅
      (fun r t => r = we ∧ t = s) ∧
    we.waitBitOff + waitSliceBits we < workTmpHdrOffOf P ∧
    we.waitBitOff + waitSliceBits we < forestBitOffOf P ∧
    SeedEvalReady P w (forestBitOffOf P) tl.mm.streamBase tl.dfs.sc.clmulBase base P.cap s := by
  intro P tl we
  obtain ⟨hpre, hst, hvh, hmc, hres, hbd⟩ :=
    buildNodeWaitEnv_canonical_spec hU hfr hrep h2 hℓ u
  have hbd_f : we.waitBitOff + waitSliceBits we < forestBitOffOf P :=
    (hbd.trans_le (Nat.le_add_right _ _)).trans
      (workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf P)
  exact ⟨hpre, hres, FramedTriple.of_readOnly hvh hst hres hmc.le, hbd, hbd_f,
    canonical_seedEvalReady_forest h hU hfr hrep.clmulRep⟩

private abbrev canonWaitEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ u : ℕ) : WaitListEnv :=
  nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase ℓ u

private abbrev postPopState {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ u : ℕ)
    (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (waitPopGenProg (canonWaitEnv h w base ℓ u))

private theorem preWork_of_inner_wait_write
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ))
    (hbd : (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) <
      workTmpHdrOffOf (canonicalSchedule h))
    (hfr_t : t.frontier = s.frontier) (hwf_t : Memory.WellFormed w t)
    (hmod : Memory.Modifies (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
      ((canonicalTreeLayout h w base).mm.streamBase +
        packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) s t)
    (hwr : WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) wait' t.mem)
    (hfrm : ∀ off width,
      (off + width ≤ (nodeWaitEnv (canonicalSchedule h) w
          (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff ∨
        (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff +
          waitSliceBits (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem) :
    PreWorkUpdatePost h w base padCard scheme
      (st.updateInner ℓ h2 hlt u { st.inner ℓ h2 hlt u with wait := wait' }) s.mem s t := by
  let nd' := { st.inner ℓ h2 hlt u with wait := wait' }
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_wait_write hU hrep
    (clmul_of_stream_modifies hU hfr hrep.clmulRep hmod) h2 hlt.le u
    (st.seeds_updateInner_of_seed_eq h2 hlt u nd' rfl) rfl rfl
    (fun j h2j hltj v => by
      by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
      · obtain ⟨rfl, rfl⟩ := hs
        rw [st.inner_updateInner_self]
      · rw [st.inner_updateInner_of_ne h2 hlt u nd' h2j hltj v (not_exists.mp hs)])
    (fun _ => rfl)
    (by rwa [nodeWait_inner _ h2 hlt, st.inner_updateInner_self])
    (fun _ h2j hj v hd => st.nodeWait_updateInner_other h2 hlt u nd' h2j hj v hd) hfrm
  exact ⟨hfr_t, hwf_t, hrep', hpot', fun o wd ho => hfrm o wd (Or.inr (hbd.le.trans ho))⟩

private theorem preWork_of_leaf_wait_write
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (wait' : WaitingList ((canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).idBits ((canonicalSchedule h).depth - 1))
      ((canonicalSchedule h).waitCap (canonicalSchedule h).depth))
    (hbd : (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).depth u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).depth u.val) <
      workTmpHdrOffOf (canonicalSchedule h))
    (hfr_t : t.frontier = s.frontier) (hwf_t : Memory.WellFormed w t)
    (hmod : Memory.Modifies (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
      ((canonicalTreeLayout h w base).mm.streamBase +
        packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) s t)
    (hwr : WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).depth u.val) wait' t.mem)
    (hfrm : ∀ off width,
      (off + width ≤ (nodeWaitEnv (canonicalSchedule h) w
          (canonicalTreeLayout h w base).mm.streamBase
          (canonicalSchedule h).depth u.val).waitBitOff ∨
        (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase
            (canonicalSchedule h).depth u.val).waitBitOff +
          waitSliceBits (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase
            (canonicalSchedule h).depth u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem) :
    PreWorkUpdatePost h w base padCard scheme
      (st.updateLeaf u
        { st.leaves u with leafMeta := { (st.leaves u).leafMeta with wait := wait' } })
      s.mem s t := by
  let ln' := { st.leaves u with leafMeta := { (st.leaves u).leafMeta with wait := wait' } }
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_wait_write hU hrep
    (clmul_of_stream_modifies hU hfr hrep.clmulRep hmod)
    (canonicalSchedule h).two_le_depth le_rfl u
    (st.seeds_updateLeaf_of_seed_eq u ln' rfl) rfl rfl (fun _ _ _ _ => rfl)
    (fun v => by
      dsimp only [TreeSchedule.TreeState.updateLeaf]
      rcases eq_or_ne v u with rfl | hv
      · rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne hv])
    (by
      rw [nodeWait_depth]
      dsimp only [TreeSchedule.TreeState.updateLeaf]
      rwa [Function.update_self])
    (fun _ h2j hj v hd => st.nodeWait_updateLeaf_other u ln' h2j hj v hd) hfrm
  exact ⟨hfr_t, hwf_t, hrep', hpot', fun o wd ho => hfrm o wd (Or.inr (hbd.le.trans ho))⟩

/-- Canonical specification for `nodeRemoveWaitSubGenProg` at any non-root node `(ℓ, u)`
(`2 ≤ ℓ ≤ depth`, no `V` bound required): establishes `NodeRemoveWaitSubPre` and a cost-`162`
`Memory.FramedTriple` confined to the pre-forest bitstream word slice returning
`PreWorkUpdatePost` for `st.removeWaitAtNode ℓ h2 hℓ u k` (preserving `rootForestPot` and every
bitstream slice starting at or above `workTmpHdrOffOf P`). -/
theorem nodeRemoveWaitSub_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (k : Fin (2 ^ (canonicalSchedule h).idBits ℓ)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeKeySubArgs := ⟨nodeSubEnvOf tl, ℓ, u.val, k.val⟩
    NodeRemoveWaitSubPre w arg s ∧
    Memory.FramedTriple w s (nodeRemoveWaitSubGenProg arg) 162
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => PreWorkUpdatePost h w base padCard scheme
        (st.removeWaitAtNode ℓ h2 hℓ u k) s.mem s t := by
  intro P tl arg
  obtain ⟨hbw_pre, hbw_res, hbw_ft, hbd, hbd_f, hrdy⟩ :=
    canonical_buildWait_step hU hfr hrep h2 hℓ u
  refine ⟨⟨h2, hℓ, hbw_pre, ?_⟩, ?_⟩
  · dsimp only [arg]
    rw [hbw_res]
    exact ⟨forestBitOffOf P, st.nodeWait ℓ h2 hℓ u, rfl, k.isLt, hrep.waitRep ℓ h2 hℓ u,
      hbd_f, hrdy.hfit_tb, hrdy.hfr_st⟩
  · dsimp only [nodeRemoveWaitSubGenProg, arg]
    refine hbw_ft.call_eq (c₂ := 18) (Set.empty_subset _) ?_
    refine ((waitRemove_framedTriple rfl hwf (hrep.waitRep ℓ h2 hℓ u) hbd_f hrdy.hfr_st
      k).wellFormed hwf).weaken subset_rfl fun _ _ ⟨⟨hfr_t, hwr, hfrm⟩, hwf_t⟩ hmod => ?_
    by_cases hlt : ℓ < P.depth
    · rw [st.removeWaitAtNode_inner h2 hlt u k]
      rw [nodeWait_inner _ h2 hlt] at hwr
      exact preWork_of_inner_wait_write hU hfr hrep h2 hlt u _ hbd hfr_t hwf_t hmod hwr hfrm
    · have hd : ℓ = P.depth := Nat.le_antisymm hℓ (Nat.not_lt.mp hlt)
      subst hd
      rw [st.removeWaitAtNode_depth u k]
      rw [nodeWait_depth] at hwr
      exact preWork_of_leaf_wait_write hU hfr hrep u _ hbd hfr_t hwf_t hmod hwr hfrm

/-! ## Section 3: Uniform Non-Root Pop-and-Replace (`nodeReplaceSubGenProg`) -/

/-- `43`-word argument record `(env, mmRep, level, node, kOld, qNew, vNew)` for
`nodeReplaceSubGenProg` (carrying `mmRep : MinimapReplaceLayout` alongside `NodeSubEnv` for the
leaf `minimapReplaceGenProg` branch). -/
structure NodeReplaceSubArgs where
  /-- Compact non-root node environment (`33` words). -/
  env : NodeSubEnv
  /-- Shared leaf minimap transition and relocation sub-table layout (`5` words). -/
  mmRep : MinimapReplaceLayout
  /-- Target tree level `ℓ` (`2 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- Node index `u` at level `ℓ`. -/
  node : ℕ
  /-- Existing local key ID `kOld < 2 ^ idBits ℓ` to replace. -/
  kOld : ℕ
  /-- Replacement quotient `qNew < quotUniv ℓ`. -/
  qNew : ℕ
  /-- Replacement value `vNew < valBound`. -/
  vNew : ℕ
  deriving DecidableEq

/-- Faithful `43`-word register encoding of `NodeReplaceSubArgs`. -/
word_enc_structure encNodeReplaceSubArgs : NodeReplaceSubArgs where
  env : encNodeSubEnv, mmRep : encMinimapReplaceLayout, level : wordWords, node : wordWords,
  kOld : wordWords, qNew : wordWords, vNew : wordWords

instance : WordEncoding NodeReplaceSubArgs := ⟨43, encNodeReplaceSubArgs⟩

/-- Uniform non-root (`2 ≤ ℓ ≤ depth`) waiting-list pop and key replacement (`43`-word input):
pops `(yCur, _)` from `(a.level, a.node)`'s waiting list, then replaces `a.kOld` with
`(yCur, (a.qNew, a.vNew))` via `innerReplaceGenProg` + `mirrorSub3InnerMetaGenProg` when
`a.level < a.env.ls.depth`, or via `stageLeafHdrGenProg` + `minimapReplaceGenProg` +
`commitLeafHdrGenProg` otherwise. -/
def nodeReplaceSubGenProg (a : NodeReplaceSubArgs) : Memory.Prog Unit := do
  let we ← buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node)
  let pr ← waitPopGenProg we
  if a.level < a.env.ls.depth then do
    let ie ← buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node)
    innerReplaceGenProg (ie, ⟨a.kOld, pr.1, a.qNew, a.vNew⟩)
    mirrorSub3InnerMetaGenProg ⟨a.env, a.level, a.node⟩
  else do
    stageLeafHdrGenProg (a.env.ls, a.node)
    let slotsOff := a.env.ls.leafSlotsBaseOff + a.node * (a.env.ls.mm.nLeaf * a.env.sp.memBits)
    minimapReplaceGenProg
      (⟨⟨a.env.ls.mm, a.env.sp, ⟨a.env.ls.workTmpHdrOff, slotsOff⟩⟩, a.mmRep⟩,
        (a.kOld, ⟨pr.1, a.qNew, a.vNew⟩))
    commitLeafHdrGenProg (a.env.ls, a.node)

/-- Safety domain for `nodeReplaceSubGenProg`, enforcing `2 ≤ a.level ≤ a.env.ls.depth`,
`BuildNodeWaitEnvPre`, `WaitPopPre`, and the inner- or leaf-branch callee preconditions after
`waitPopGenProg`. -/
structure NodeReplaceSubPre (w : ℕ) (a : NodeReplaceSubArgs) (s : Memory.State) : Prop where
  /-- Target level is a non-root level (`2 ≤ a.level`). -/
  two_le_level : 2 ≤ a.level
  /-- Target level is at most the leaf level (`a.level ≤ a.env.ls.depth`). -/
  level_le_depth : a.level ≤ a.env.ls.depth
  /-- Precondition for decoding `(a.level, a.node)`'s `WaitListEnv`. -/
  build_wait : BuildNodeWaitEnvPre w ((waitParamsOfSub a.env, a.level), a.node) s
  /-- Precondition for popping the head entry of the decoded `WaitListEnv`. -/
  pop_pre :
    WaitPopPre w ((Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node))) s
  /-- Inner-branch (`a.level < depth`) obligations for `buildNodeInnerEnvGenProg`,
  `innerReplaceGenProg`, and `mirrorSub3InnerMetaGenProg`. -/
  inner_pre : a.level < a.env.ls.depth →
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node))
    let s₁ := (Memory.spec 0).clientState s (waitPopGenProg we)
    let yCur := ((Memory.spec 0).clientResult s (waitPopGenProg we)).1
    let ie := (Memory.spec 0).clientResult s₁
      (buildNodeInnerEnvGenProg ((a.env.ip, a.level), a.node))
    let rarg : InnerReplaceArgs := ⟨a.kOld, yCur, a.qNew, a.vNew⟩
    BuildNodeInnerEnvPre w ((a.env.ip, a.level), a.node) s₁ ∧
    InnerReplacePre w (ie, rarg) s₁ ∧
    MirrorSub3InnerMetaPre w ⟨a.env, a.level, a.node⟩
      ((Memory.spec 0).clientState s₁ (innerReplaceGenProg (ie, rarg)))
  /-- Leaf-branch (`¬ a.level < depth`) obligations for `stageLeafHdrGenProg`, slot-offset
  word-fit, `minimapReplaceGenProg`, and `commitLeafHdrGenProg`. -/
  leaf_pre : ¬ a.level < a.env.ls.depth →
    let we := (Memory.spec 0).clientResult s
      (buildNodeWaitEnvGenProg ((waitParamsOfSub a.env, a.level), a.node))
    let s₁ := (Memory.spec 0).clientState s (waitPopGenProg we)
    let yCur := ((Memory.spec 0).clientResult s (waitPopGenProg we)).1
    let s₂ := (Memory.spec 0).clientState s₁ (stageLeafHdrGenProg (a.env.ls, a.node))
    let slotsOff := leafSlotsBitOff a.env.ls a.env.sp.memBits a.node
    let ctx : MinimapReplaceCtx :=
      ⟨⟨a.env.ls.mm, a.env.sp, ⟨a.env.ls.workTmpHdrOff, slotsOff⟩⟩, a.mmRep⟩
    let marg := (ctx, (a.kOld, (⟨yCur, a.qNew, a.vNew⟩ : LeafEntry)))
    StageLeafHdrPre w (a.env.ls, a.node) s₁ ∧
    Fits w (a.env.ls.mm.nLeaf * a.env.sp.memBits) ∧
    Fits w slotsOff ∧
    MinimapReplacePre w marg s₂ ∧
    CommitLeafHdrPre w (a.env.ls, a.node)
      ((Memory.spec 0).clientState s₂ (minimapReplaceGenProg marg))

/-- Uniform parameter-free `Realizes .exact` certificate for `nodeReplaceSubGenProg`. -/
theorem realizes_nodeReplaceSubGen :
    Realizes .exact nodeReplaceSubGenProg WordEncoding.encode WordEncoding.encode
      NodeReplaceSubPre (fun _ _ => 0) := by
  realize [realizes_buildNodeWaitEnvGen, realizes_waitPopGen, realizes_buildNodeInnerEnvGen,
    realizes_innerReplaceGen, realizes_mirrorSub3InnerMetaGen, realizes_stageLeafHdrGen,
    realizes_minimapReplaceGen, realizes_commitLeafHdrGen]
  all_goals
    first
    | exact h.build_wait
    | (obtain ⟨_, hfit_sl, hfit_off, _, _⟩ := h.leaf_pre ‹_›
       dsimp only [leafSlotsBitOff, Fits] at hfit_sl hfit_off ⊢
       omega)
    | (rw [(buildNodeWaitEnv_state_and_cost _ _ _ _).1]
       first
       | exact h.pop_pre
       | (obtain ⟨hbi, hir, hmr⟩ := h.inner_pre ‹_›
          first
          | exact hbi
          | (rw [(buildNodeInnerEnv_state_and_cost _ _ _ _).1]
             first | exact hir | exact hmr))
       | (obtain ⟨hst, _, _, hmr, hcm⟩ := h.leaf_pre ‹_›
          dsimp only [leafSlotsBitOff] at hmr hcm
          first | exact hst | exact hmr | exact hcm))

private structure WaitPopStep
    {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ : ℕ)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (yCur : Fin (2 ^ (canonicalSchedule h).idBits ℓ))
    (yPrev : Fin (2 ^ (canonicalSchedule h).idBits (ℓ - 1)))
    (wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ))
    (s : Memory.State) : Prop where
  bw_pre : BuildNodeWaitEnvPre w ((waitParamsOf (canonicalTreeLayout h w base), ℓ), u.val) s
  bw_res : (Memory.spec 0).clientResult s
    (buildNodeWaitEnvGenProg
      ((waitParamsOfSub (nodeSubEnvOf (canonicalTreeLayout h w base)), ℓ), u.val)) =
    canonWaitEnv h w base ℓ u.val
  bw_ft : Memory.FramedTriple w s
    (buildNodeWaitEnvGenProg ((waitParamsOf (canonicalTreeLayout h w base), ℓ), u.val)) 144 ∅
    fun r t => r = canonWaitEnv h w base ℓ u.val ∧ t = s
  pop_pre : WaitPopPre w (canonWaitEnv h w base ℓ u.val) s
  pop_res : (Memory.spec 0).clientResult s (waitPopGenProg (canonWaitEnv h w base ℓ u.val)) =
    (yCur.val, yPrev.val)
  pop_ft : Memory.FramedTriple w s (waitPopGenProg (canonWaitEnv h w base ℓ u.val)) 18
    (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
      ((canonicalTreeLayout h w base).mm.streamBase +
        packedWords (forestBitOffOf (canonicalSchedule h)) 1 w))
    fun out t => out = (yCur.val, yPrev.val) ∧ t = postPopState h w base ℓ u.val s
  bd_wth : (canonWaitEnv h w base ℓ u.val).waitBitOff +
    waitSliceBits (canonWaitEnv h w base ℓ u.val) < workTmpHdrOffOf (canonicalSchedule h)
  fr_eq : (postPopState h w base ℓ u.val s).frontier = s.frontier
  wf₁ : Memory.WellFormed w (postPopState h w base ℓ u.val s)
  mod₁ : Memory.Modifies (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
    ((canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) s
    (postPopState h w base ℓ u.val s)
  wait₁ : WaitingListRep (canonWaitEnv h w base ℓ u.val) wait'
    (postPopState h w base ℓ u.val s).mem
  frame₁ : ∀ off width,
    (off + width ≤ (canonWaitEnv h w base ℓ u.val).waitBitOff ∨
      (canonWaitEnv h w base ℓ u.val).waitBitOff +
        waitSliceBits (canonWaitEnv h w base ℓ u.val) ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w
        (postPopState h w base ℓ u.val s).mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem
  fr₁ : base + totalSpaceWords h w ≤ (postPopState h w base ℓ u.val s).frontier
  r : RegionOrder h

private theorem canonical_waitPop_step
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hne : (st.nodeWait ℓ h2 hℓ u).dom.Nonempty)
    {yCur : Fin (2 ^ (canonicalSchedule h).idBits ℓ)}
    {yPrev : Fin (2 ^ (canonicalSchedule h).idBits (ℓ - 1))}
    {wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ)}
    (hpop : (st.nodeWait ℓ h2 hℓ u).pop hne = ((yCur, yPrev), wait')) :
    WaitPopStep h w base ℓ u yCur yPrev wait' s := by
  obtain ⟨hbw_pre, hbw_res, hbw_ft, hbd, hbd_f, hrdy⟩ :=
    canonical_buildWait_step hU hfr hrep h2 hℓ u
  have hwp := (waitPop_framedTriple (w := w) rfl hwf (hrep.waitRep ℓ h2 hℓ u) hbd_f hrdy.hfr_st
    hne).wellFormed hwf
  obtain ⟨_, _, hmod, hpost, hwf₁⟩ := framedTriple_iff_realization.mp hwp
  dsimp only [nodeWaitEnv] at hpost
  rw [hpop] at hpost
  obtain ⟨hfr₁, hout, hwr₁, hfrm₁⟩ := hpost
  exact ⟨hbw_pre, hbw_res, hbw_ft,
    ⟨forestBitOffOf (canonicalSchedule h), st.nodeWait ℓ h2 hℓ u, rfl, hne,
      hrep.waitRep ℓ h2 hℓ u, hbd_f, hrdy.hfit_tb, hrdy.hfr_st⟩,
    hout, (framedTriple_with_realization hwp).mono le_rfl fun _ _ ⟨hr, ht, _⟩ =>
      ⟨hr.trans hout, ht⟩,
    hbd, hfr₁, hwf₁, hmod, hwr₁, hfrm₁, hfr.trans_eq hfr₁.symm, canonical_region_order h⟩

private theorem WaitPopStep.finish
    {U V n R p_min q_min p_max q_max w base padCard ℓ kOld qNew vNew cBody c : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st_w st_mid st' : (canonicalSchedule h).TreeState}
    {u : Fin ((canonicalSchedule h).numNodes ℓ)}
    {yCur : Fin (2 ^ (canonicalSchedule h).idBits ℓ)}
    {yPrev : Fin (2 ^ (canonicalSchedule h).idBits (ℓ - 1))}
    {wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ)}
    {s s_mid : Memory.State} {mem_mid : ℕ → ℕ}
    (wp : WaitPopStep h w base ℓ u yCur yPrev wait' s)
    (hp₁ : PreWorkUpdatePost h w base padCard scheme st_w s.mem s (postPopState h w base ℓ u.val s))
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hinner : ℓ < (canonicalSchedule h).depth →
      let tl := canonicalTreeLayout h w base
      let s₁ := postPopState h w base ℓ u.val s
      let ie := (Memory.spec 0).clientResult s₁
        (buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val))
      let rarg : InnerReplaceArgs := ⟨kOld, yCur.val, qNew, vNew⟩
      (BuildNodeInnerEnvPre w ((innerParamsOf tl, ℓ), u.val) s₁ ∧
        InnerReplacePre w (ie, rarg) s₁ ∧
        MirrorSub3InnerMetaPre w ⟨nodeSubEnvOf tl, ℓ, u.val⟩
          ((Memory.spec 0).clientState s₁ (innerReplaceGenProg (ie, rarg)))) ∧
      Memory.FramedTriple w s₁
        (do
          let ie' ← buildNodeInnerEnvGenProg ((innerParamsOf tl, ℓ), u.val)
          innerReplaceGenProg (ie', rarg)
          mirrorSub3InnerMetaGenProg ⟨nodeSubEnvOf tl, ℓ, u.val⟩)
        cBody (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
        fun _ t => PreWorkUpdatePost h w base padCard scheme st_mid mem_mid s_mid t)
    (hleaf : ¬ ℓ < (canonicalSchedule h).depth →
      let tl := canonicalTreeLayout h w base
      let s₁ := postPopState h w base ℓ u.val s
      let s₂ := (Memory.spec 0).clientState s₁ (stageLeafHdrGenProg (tl.leafStageEnv, u.val))
      let slotsOff := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val
      let marg : MinimapReplaceCtx × (ℕ × LeafEntry) :=
        (⟨⟨tl.mm, tl.sp, ⟨tl.wl.workTmpHdrOff, slotsOff⟩⟩, tl.mmRep⟩,
          (kOld, ⟨yCur.val, qNew, vNew⟩))
      (StageLeafHdrPre w (tl.leafStageEnv, u.val) s₁ ∧
        Fits w (tl.mm.nLeaf * tl.sp.memBits) ∧ Fits w slotsOff ∧
        MinimapReplacePre w marg s₂ ∧
        CommitLeafHdrPre w (tl.leafStageEnv, u.val)
          ((Memory.spec 0).clientState s₂ (minimapReplaceGenProg marg))) ∧
      Memory.FramedTriple w s₁
        (do
          stageLeafHdrGenProg (tl.leafStageEnv, u.val)
          minimapReplaceGenProg marg
          commitLeafHdrGenProg (tl.leafStageEnv, u.val))
        cBody (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
        fun _ t => PreWorkUpdatePost h w base padCard scheme st_mid mem_mid s_mid t)
    (hfr_mid : s_mid.frontier = (postPopState h w base ℓ u.val s).frontier)
    (hpot_mid : rootForestPot (canonicalTreeLayout h w base).fe mem_mid =
      rootForestPot (canonicalTreeLayout h w base).fe (postPopState h w base ℓ u.val s).mem)
    (hst_eq : st_mid = st')
    (hwp_mid : ∀ o wd, workPathOffOf (canonicalSchedule h) ≤ o →
      o + wd ≤ forestBitOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s_mid.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w
          (postPopState h w base ℓ u.val s).mem)
    (hcost : 144 + (18 + cBody) ≤ c) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeReplaceSubArgs :=
      ⟨nodeSubEnvOf tl, tl.mmRep, ℓ, u.val, kOld, qNew, vNew⟩
    NodeReplaceSubPre w arg s ∧
    Memory.FramedTriple w s (nodeReplaceSubGenProg arg) c
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t =>
        CanonicalCoordPost h w base padCard scheme st' s () () t ∧
        ∀ off width, workPathOffOf P ≤ off → off + width ≤ forestBitOffOf P →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem := by
  refine ⟨⟨h2, hℓ, wp.bw_pre, ?_, fun hlt => ?_, fun hge => ?_⟩, ?_⟩
  · dsimp only
    exact wp.bw_res.symm ▸ wp.pop_pre
  · dsimp only
    rw [wp.bw_res, wp.pop_res]
    exact (hinner hlt).1
  · dsimp only
    rw [wp.bw_res, wp.pop_res]
    exact (hleaf hge).1
  · dsimp only [nodeReplaceSubGenProg]
    refine (wp.bw_ft.call_eq (c₂ := 18 + cBody) (Set.empty_subset _)
      (wp.pop_ft.call_eq (c₂ := cBody) (forest_ico_subset_stream h) ?_)).mono
      (Q := fun _ t => PreWorkUpdatePost h w base padCard scheme st_mid mem_mid s_mid t) hcost ?_
    · by_cases hlt : ℓ < (nodeSubEnvOf (canonicalTreeLayout h w base)).ls.depth
      · rw [ite_eq_left hlt]
        exact (hinner hlt).2
      · rw [ite_eq_right hlt]
        exact (hleaf hlt).2
    · exact fun _ _ hp =>
        ⟨⟨rfl, (hp.frontier_eq.trans hfr_mid).trans wp.fr_eq, hp.wf, hst_eq ▸ hp.rep,
          (hp.pot_eq.trans hpot_mid).trans hp₁.pot_eq⟩, fun o wd ho hhi =>
          (hp.post_work o wd ((Nat.le_add_right _ _).trans ho)).trans
            ((hwp_mid o wd ho hhi).trans (hp₁.post_work o wd ((Nat.le_add_right _ _).trans ho)))⟩

private theorem nodeReplaceSub_inner_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hne : (st.nodeWait ℓ h2 hlt.le u).dom.Nonempty)
    {yCur : Fin (2 ^ (canonicalSchedule h).idBits ℓ)}
    {yPrev : Fin (2 ^ (canonicalSchedule h).idBits (ℓ - 1))}
    {wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ)}
    (hpop : (st.nodeWait ℓ h2 hlt.le u).pop hne = ((yCur, yPrev), wait'))
    (kOld : Fin (2 ^ (canonicalSchedule h).idBits ℓ))
    (hold : kOld ∈ st.nodeDom ℓ (Nat.one_le_of_lt h2) hlt.le u)
    (hnew : yCur ∉ (st.nodeDom ℓ (Nat.one_le_of_lt h2) hlt.le u).erase kOld)
    (qNew : Fin ((canonicalSchedule h).quotUniv ℓ))
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeReplaceSubArgs :=
      ⟨nodeSubEnvOf tl, tl.mmRep, ℓ, u.val, kOld.val, qNew.val, vNew.val⟩
    NodeReplaceSubPre w arg s ∧
    Memory.FramedTriple w s (nodeReplaceSubGenProg arg) 280
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t =>
        CanonicalCoordPost h w base padCard scheme
          (st.replaceAtNode scheme ℓ h2 hlt.le u wait' kOld yCur (qNew, vNew)) s () () t ∧
        ∀ off width, workPathOffOf P ≤ off → off + width ≤ forestBitOffOf P →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem := by
  intro _ tl _
  have wp := canonical_waitPop_step hU hfr hwf hrep h2 hlt.le u hne hpop
  have hp₁ := preWork_of_inner_wait_write hU hfr hrep h2 hlt u wait' wp.bd_wth wp.fr_eq
    wp.wf₁ wp.mod₁ wp.wait₁ wp.frame₁
  have hrdy₁ := canonical_seedEvalReady h hU hV wp.fr₁ hp₁.rep.clmulRep
  obtain ⟨hbi_p, hbi_s, hbi_v, hbi_m, hbi_r, hmbd, hpbd⟩ :=
    buildNodeInnerEnv_canonical_spec hU hV wp.fr₁ hp₁.rep h2 hlt u
  have hir₁ := hp₁.rep.innerRep ℓ h2 hlt u
  rw [st.inner_updateInner_self] at hir₁
  rw [st.nodeDom_inner (Nat.one_le_of_lt h2) h2 hlt hlt.le u] at hold hnew
  have hmbd_tb := (Nat.le_add_right _ _).trans_lt ((hmbd.trans_le (Nat.le_add_right _ _)).trans
    (wp.r.wth_fbo.trans (forestBitOff_lt_layoutTotalBits h)))
  have hir_ft := (innerReplace_framedTriple (tbl := (st.inner ℓ h2 hlt u).table) rfl hp₁.wf hir₁
    hmbd_tb hpbd hrdy₁.hfr_st kOld yCur qNew vNew hold hnew).wellFormed hp₁.wf
  obtain ⟨_, _, hm₂, ⟨hfr₂, hir₂, hfm₂⟩, hwf₂⟩ := framedTriple_iff_realization.mp hir_ft
  let nd' := { st.inner ℓ h2 hlt u with
    wait := wait', table := (st.inner ℓ h2 hlt u).table.replace kOld yCur (qNew, vNew) hold hnew }
  obtain ⟨hmr_p, hmr_ft⟩ := mirrorSub3InnerMeta_canonical_spec hU (wp.fr₁.trans_eq hfr₂.symm) hwf₂
    hp₁.rep (clmul_of_stream_modifies hU wp.fr₁ hp₁.rep.clmulRep hm₂) h2 hlt u nd'
    (by rw [st.inner_updateInner_self]) (by rw [st.inner_updateInner_self]) hir₂ hfm₂
  refine wp.finish (cBody := 118) hp₁ h2 hlt.le (fun _ => ⟨?_,
      (FramedTriple.of_readOnly hbi_v hbi_s hbi_r hbi_m.le).call_eq (c₂ := 70) (Set.empty_subset _)
        (hir_ft.seq (c₂ := 54) subset_rfl (hmr_ft.frame_mono (forest_ico_subset_stream h)))⟩)
    (fun hge => absurd hlt hge) hfr₂ rfl ?_ (fun o wd ho hhi => hfm₂ o wd
      (Or.inr (hmbd.le.trans ((Nat.le_add_right _ _).trans ho))) (Or.inl (hhi.trans
        (wp.r.fbo_pay.trans (innerPayload_bounds_canonical h w tl.mm.streamBase ℓ h2 hlt u).1))))
    le_rfl
  · rw [hbi_r]
    exact ⟨hbi_p, ⟨layoutTotalBits h, _, rfl, kOld.isLt, yCur.isLt, hir₁.metaRep,
      hir₁.quotBits_le_w, hir₁.valBits_le_w, hmbd_tb, hpbd, hrdy₁.hfit_tb, hrdy₁.hfr_st⟩, hmr_p⟩
  · rw [st.replaceAtNode_inner_of_mem scheme h2 hlt u wait' kOld yCur (qNew, vNew) hold hnew]
    refine congrArg (fun f => { st with inner := f })
      (a₁ := ((st.updateInner ℓ h2 hlt u { st.inner ℓ h2 hlt u with wait := wait' }).updateInner
        ℓ h2 hlt u nd').inner) (a₂ := (st.updateInner ℓ h2 hlt u nd').inner) (by
      funext j h2j hltj v
      by_cases hs : ∃ heq : j = ℓ, heq ▸ v = u
      · obtain ⟨rfl, rfl⟩ := hs
        rw [inner_updateInner_self, inner_updateInner_self]
      · simp only [inner_updateInner_of_ne _ h2 hlt u _ h2j hltj v (not_exists.mp hs)])

private theorem nodeReplaceSub_leaf_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hne : (st.nodeWait (canonicalSchedule h).depth (canonicalSchedule h).two_le_depth
      le_rfl u).dom.Nonempty)
    {yCur : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)}
    {yPrev : Fin (2 ^ (canonicalSchedule h).idBits ((canonicalSchedule h).depth - 1))}
    {wait' : WaitingList ((canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).idBits ((canonicalSchedule h).depth - 1))
      ((canonicalSchedule h).waitCap (canonicalSchedule h).depth)}
    (hpop : (st.nodeWait (canonicalSchedule h).depth (canonicalSchedule h).two_le_depth
      le_rfl u).pop hne = ((yCur, yPrev), wait'))
    (kOld : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth))
    (hold : kOld ∈ st.nodeDom (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl u)
    (hnew : yCur ∉ (st.nodeDom (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl u).erase kOld)
    (qNew : Fin ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth))
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeReplaceSubArgs :=
      ⟨nodeSubEnvOf tl, tl.mmRep, P.depth, u.val, kOld.val, qNew.val, vNew.val⟩
    NodeReplaceSubPre w arg s ∧
    Memory.FramedTriple w s (nodeReplaceSubGenProg arg)
      (112 * DynamicMatching.rounds scheme (st.leaves u).dom + 388)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t =>
        CanonicalCoordPost h w base padCard scheme
          (st.replaceAtNode scheme P.depth P.two_le_depth le_rfl u wait' kOld yCur (qNew, vNew))
          s () () t ∧
        ∀ off width, workPathOffOf P ≤ off → off + width ≤ forestBitOffOf P →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem := by
  intro P tl _
  have wp := canonical_waitPop_step hU hfr hwf hrep P.two_le_depth le_rfl u hne hpop
  have hp₁ := preWork_of_leaf_wait_write hU hfr hrep u wait' wp.bd_wth wp.fr_eq
    wp.wf₁ wp.mod₁ wp.wait₁ wp.frame₁
  obtain ⟨hsl_p, hst_ft, hp₂, hc⟩ := canonical_stageLeaf_ctx hU hV wp.fr₁ hp₁.wf hp₁.rep u
  have hfr₂ := wp.fr₁.trans_eq hp₂.frontier_eq.symm
  have hrdy₂ := canonical_seedEvalReady h hU hV.le hfr₂ hp₂.rep.clmulRep
  let sl := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val
  let ln_w := { st.leaves u with leafMeta := { (st.leaves u).leafMeta with wait := wait' } }
  have hlu : (st.updateLeaf u ln_w).leaves u = ln_w := by
    simp only [TreeSchedule.TreeState.updateLeaf, Function.update_self]
  rw [hlu] at hc
  rw [st.nodeDom_depth (Nat.one_le_of_lt P.two_le_depth) le_rfl u] at hold hnew
  obtain ⟨hds, hsa, haw, hww⟩ := seedRegion_le_waitRegion (canonicalSchedule h)
  obtain ⟨_, _, hrf⟩ := workPathBitOff_bounds h w base (Nat.zero_le _) (by decide : 0 < 4)
  have htab_f : mmTablesEndOff tl.mm tl.mmRep ≤ forestBitOffOf P := by
    change chooseTabOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h)
    dsimp only [descBaseOffOf, mmBufOffOf, mmActOffOf, elemTabOffOf] at hds
    omega
  have hf_sl : forestBitOffOf P ≤ sl :=
    wp.r.fbo_pay.trans (wp.r.pay_sl.trans (Nat.le_add_right _ _))
  have htab_tb := htab_f.trans (forestBitOff_lt_layoutTotalBits h).le
  have hmr_ft := minimapReplace_framedTriple (enc := (st.leaves u).toFixedEncoded)
    (ctx := ⟨⟨tl.mm, tl.sp, ⟨tl.wl.workTmpHdrOff, sl⟩⟩, tl.mmRep⟩) hc hp₂.rep.mmTransRep htab_tb
    (Or.inl (wp.r.wth_fbo.le.trans hf_sl)) (Or.inr (htab_f.trans hf_sl))
    hp₂.wf kOld yCur hold hnew qNew vNew
  obtain ⟨_, _, hm₃, hfr₃, hwf₃, hleaf, hfm₃⟩ := framedTriple_iff_realization.mp hmr_ft
  have hfv : (finProdFinEquiv (qNew, vNew)).val =
      qNew.val * (canonicalSchedule h).valBound + vNew.val := by
    rw [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  simp only [← hfv] at hleaf
  let ln' := (st.leaves u).replace scheme wait' kOld yCur (qNew, vNew) hold hnew
  obtain ⟨hcm_p, hcm_ft⟩ := commitLeaf_canonical_spec hU (hfr₂.trans_eq hfr₃.symm) hwf₃ hp₂.rep
    (clmul_of_stream_modifies hU hfr₂ hp₂.rep.clmulRep hm₃) u ln'
    (congrArg (·.leafMeta.seed) hlu.symm) (congrArg (·.leafMeta.wait) hlu.symm) hleaf
    (fun o wd hwd _ _ hds' => hfm₃ o wd (hwd.imp id wp.r.wth_fbo.le.trans) hds')
  let rnd := 112 * DynamicMatching.rounds scheme (st.leaves u).dom
  refine wp.finish (cBody := 10 + ((rnd + 204) + 12)) hp₁ P.two_le_depth le_rfl
    (fun hlt => absurd hlt (lt_irrefl _)) (fun _ => ⟨⟨hsl_p,
      ((Nat.le_add_left _ _).trans hc.slots_bd).trans_lt hrdy₂.hfit_tb,
      ((Nat.le_add_right _ _).trans hc.slots_bd).trans_lt hrdy₂.hfit_tb,
      ⟨layoutTotalBits h, P.quotUniv P.depth, scheme, (st.leaves u).toFixedEncoded, hc,
        hp₂.rep.mmTransRep, htab_tb, Or.inr (htab_f.trans hf_sl), qNew.isLt, vNew.isLt,
        kOld.isLt, yCur.isLt, hrdy₂.hfit_tb, fun _ _ _ => hnew⟩, hcm_p⟩,
      hst_ft.seq (c₂ := (rnd + 204) + 12) (forest_ico_subset_stream h)
        (hmr_ft.seq (c₂ := 12) subset_rfl (hcm_ft.frame_mono (forest_ico_subset_stream h)))⟩)
    (hfr₃.trans hp₂.frontier_eq) hp₂.pot_eq
    ((congrArg (fun f => { st with leaves := f }) (Function.update_idem ..)).trans
      (st.replaceAtNode_depth_of_mem scheme u wait' kOld yCur (qNew, vNew) hold hnew).symm)
    (fun o wd ho hhi => (hfm₃ o wd (Or.inr ho) (Or.inl (hhi.trans hf_sl))).trans ?_) (by omega)
  rw [clientState_stageLeafHdrGenProg]
  exact readBitsAt_writeBitsAt_of_disjoint (Nat.zero_lt_of_lt hrdy₂.h2bTri_lt) (Or.inl ho) _ _

/-- Canonical specification for `nodeReplaceSubGenProg` at any non-root node `(ℓ, u)`
(`2 ≤ ℓ ≤ depth`) with nonempty waiting list, present `kOld`, and popped head key `yCur` absent from
`(st.nodeDom ...).erase kOld`: establishes `NodeReplaceSubPre` and a `Memory.FramedTriple` confined
to the full bitstream word slice `[tl.mm.streamBase, tl.mm.streamBase + packedWords
(layoutTotalBits h) 1 w)` with cost `≤ 280` when `ℓ < depth` and
`≤ 112 * DynamicMatching.rounds scheme (st.leaves u).dom + 388` when `ℓ = depth`, returning
`CanonicalCoordPost` for `st.replaceAtNode` and preserving every bitstream slice contained in
`[workPathOffOf P, forestBitOffOf P)` (staging modifies `[workTmpHdrOffOf P, workPathOffOf P)` and
payload/slot writes occur above `forestBitOffOf P`). -/
theorem nodeReplaceSub_spec
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hne : (st.nodeWait ℓ h2 hℓ u).dom.Nonempty)
    {yCur : Fin (2 ^ (canonicalSchedule h).idBits ℓ)}
    {yPrev : Fin (2 ^ (canonicalSchedule h).idBits (ℓ - 1))}
    {wait' : WaitingList ((canonicalSchedule h).idBits ℓ)
      ((canonicalSchedule h).idBits (ℓ - 1)) ((canonicalSchedule h).waitCap ℓ)}
    (hpop : (st.nodeWait ℓ h2 hℓ u).pop hne = ((yCur, yPrev), wait'))
    (kOld : Fin (2 ^ (canonicalSchedule h).idBits ℓ))
    (hold : kOld ∈ st.nodeDom ℓ (Nat.one_le_of_lt h2) hℓ u)
    (hnew : yCur ∉ (st.nodeDom ℓ (Nat.one_le_of_lt h2) hℓ u).erase kOld)
    (qNew : Fin ((canonicalSchedule h).quotUniv ℓ))
    (vNew : Fin (canonicalSchedule h).valBound) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : NodeReplaceSubArgs :=
      ⟨nodeSubEnvOf tl, tl.mmRep, ℓ, u.val, kOld.val, qNew.val, vNew.val⟩
    NodeReplaceSubPre w arg s ∧
    Memory.FramedTriple w s (nodeReplaceSubGenProg arg)
      (if hlt : ℓ < P.depth then 280
       else 112 * DynamicMatching.rounds scheme
         (st.leaves (Nat.le_antisymm hℓ (Nat.not_lt.mp hlt) ▸ u)).dom + 388)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t =>
        CanonicalCoordPost h w base padCard scheme
          (st.replaceAtNode scheme ℓ h2 hℓ u wait' kOld yCur (qNew, vNew)) s () () t ∧
        ∀ off width, workPathOffOf P ≤ off → off + width ≤ forestBitOffOf P →
          readBitsAt tl.mm.streamBase off width w t.mem =
            readBitsAt tl.mm.streamBase off width w s.mem := by
  by_cases hlt : ℓ < (canonicalSchedule h).depth
  · simpa only [dite_eq_left hlt] using
      nodeReplaceSub_inner_spec hU hV.le hfr hwf hrep h2 hlt u hne hpop kOld hold hnew qNew vNew
  · have hd : ℓ = (canonicalSchedule h).depth := Nat.le_antisymm hℓ (Nat.not_lt.mp hlt)
    subst hd
    simpa only [dite_eq_right (lt_irrefl (canonicalSchedule h).depth)] using
      nodeReplaceSub_leaf_spec hU hV hfr hwf hrep u hne hpop kOld hold hnew qNew vNew

/-! ## Section 4: Non-Vacuity Checks -/

private theorem exists_sample_pushed_wait {off tb : ℕ} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed 64 s₀) (hbd : off + 18 < tb)
    (hfr₀ : 0 + packedWords tb 1 64 ≤ s₀.frontier) :
    ∃ (s₂ : Memory.State) (wl₁ : WaitingList 2 2 2) (hne : wl₁.dom.Nonempty)
        (wl' : WaitingList 2 2 2),
      s₂.frontier = s₀.frontier ∧ Memory.WellFormed 64 s₂ ∧
      WaitingListRep ⟨64, 0, off, 2, 2, 2, 2⟩ wl₁ s₂.mem ∧
      wl₁.pop hne = ((⟨1, by decide⟩, ⟨2, by decide⟩), wl') ∧
      ∀ o wd, (o + wd ≤ off ∨ off + 18 ≤ o) →
        readBitsAt 0 o wd 64 s₂.mem = readBitsAt 0 o wd 64 s₀.mem := by
  let e : WaitListEnv := ⟨64, 0, off, 2, 2, 2, 2⟩
  let wl₀ := WaitingList.empty 2 2 2
  have ⟨s₁, hfr₁, hrep₁, hfm₁, hwf₁⟩ : ∃ s₁ : Memory.State,
      s₁.frontier = s₀.frontier ∧ WaitingListRep e wl₀ s₁.mem ∧
      (∀ o wd, (o + wd ≤ off ∨ off + 18 ≤ o) →
        readBitsAt 0 o wd 64 s₁.mem = readBitsAt 0 o wd 64 s₀.mem) ∧
      Memory.WellFormed 64 s₁ := by
    obtain ⟨_, _, _, ⟨ha, hb, hf⟩, hc⟩ := framedTriple_iff_realization.mp
      ((waitClear_framedTriple (w := 64) (totalBits := tb) (e := e) rfl hwf₀
        (show 2 < 2 ^ 2 by decide) (show 1 ≤ 2 by decide) (show 2 ≤ 64 by decide)
        (show 2 * (2 + 1) * (2 + 4) ≤ 64 by decide) (show (2 + 1) * 2 ≤ 64 by decide)
        hbd hfr₀).wellFormed hwf₀)
    exact ⟨_, ha, hb, hf, hc⟩
  have hlen : wl₀.entries.length + 1 ≤ 2 := by
    rw [wl₀.entries_eq_nil_iff_dom_empty.mpr WaitingList.dom_empty]
    decide
  let k : Fin (2 ^ 2) := ⟨1, by decide⟩
  let prev : Fin (2 ^ 2) := ⟨2, by decide⟩
  have hk : k ∉ wl₀.dom := by
    rw [WaitingList.dom_empty]
    exact Finset.notMem_empty k
  let wl₁ := wl₀.push k prev hlen hk
  obtain ⟨_, _, _, ⟨hfr₂, hrep₂, hfm₂⟩, hwf₂⟩ := framedTriple_iff_realization.mp
    ((waitPush_framedTriple (w := 64) (totalBits := tb) (e := e) rfl hwf₁ hrep₁
      hbd (hfr₀.trans_eq hfr₁.symm) k prev hlen hk).wellFormed hwf₁)
  have hne : wl₁.dom.Nonempty := ⟨k, by
    rw [WaitingList.dom_push]
    exact Finset.mem_insert_self k wl₀.dom⟩
  have hhd : (wl₁.pop hne).1 = (k, prev) := by
    rw [WaitingList.pop_eq_head_remove]
    simp only [wl₁, WaitingList.entries_push, List.head_cons]
  rcases hpop : wl₁.pop hne with ⟨pr, wl'⟩
  rw [hpop] at hhd
  dsimp only at hhd
  subst hhd
  exact ⟨_, wl₁, hne, wl', hfr₂.trans hfr₁, hwf₂, hrep₂, hpop,
    fun o wd ho => (hfm₂ o wd ho).trans (hfm₁ o wd ho)⟩

/-- Unconditional `Memory.Prog`-level witness (not a compiled native Word-RAM run) bundling all five
`Realizes .exact` certificates and running `waitClear_framedTriple`, `waitPush_framedTriple`
(pushing `(1, 2)` onto `WaitingList.empty 2 2 2` at `w = 64`), and `waitPeekPrev_framedTriple` to
witness `WaitPopPre`, return value `2`, and unchanged state. -/
private example :
    Realizes .exact readWorkPathFieldGenProg WordEncoding.encode WordEncoding.encode
      WorkPathFieldPre (fun _ _ => 0) ∧
    Realizes .exact writeWorkPathFieldGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => WorkPathFieldPre w a s) (fun _ _ => 0) ∧
    Realizes .exact waitPeekPrevGenProg (WordEncoding.encode (α := WaitListEnv))
      (WordEncoding.encode (α := ℕ)) WaitPopPre (fun _ _ => 0) ∧
    Realizes .exact nodeRemoveWaitSubGenProg WordEncoding.encode WordEncoding.encode
      NodeRemoveWaitSubPre (fun _ _ => 0) ∧
    Realizes .exact nodeReplaceSubGenProg WordEncoding.encode WordEncoding.encode
      NodeReplaceSubPre (fun _ _ => 0) ∧
    ∃ (e : WaitListEnv) (s₂ : Memory.State),
      WaitPopPre 64 e s₂ ∧
      (Memory.spec 0).clientResult s₂ (waitPeekPrevGenProg e) = 2 ∧
      (Memory.spec 0).clientState s₂ (waitPeekPrevGenProg e) = s₂ := by
  let e : WaitListEnv := ⟨64, 0, 0, 2, 2, 2, 2⟩
  have hwf₀ : Memory.WellFormed 64 ⟨fun _ => 0, 4⟩ :=
    ⟨show 4 < 2 ^ 64 by decide, fun _ => Nat.two_pow_pos 64⟩
  have hfr0 : 0 + packedWords 32 1 64 ≤ 4 := by decide
  obtain ⟨s₂, wl₁, hne, _, hfr₂, _, hrep₂, hpop, _⟩ :=
    exists_sample_pushed_wait (off := 0) (tb := 32) hwf₀ (by decide) hfr0
  have hfr₂' : e.streamBase + packedWords 32 1 64 ≤ s₂.frontier := hfr0.trans_eq hfr₂.symm
  obtain ⟨_, _, _, hpk⟩ := framedTriple_iff_realization.mp
    (waitPeekPrev_framedTriple (w := 64) (totalBits := 32) (e := e) rfl hrep₂
      (by decide) hfr₂' hne)
  rw [hpop] at hpk
  exact ⟨realizes_readWorkPathFieldGen, realizes_writeWorkPathFieldGen, realizes_waitPeekPrevGen,
    realizes_nodeRemoveWaitSubGen, realizes_nodeReplaceSubGen, e, s₂,
    ⟨32, wl₁, rfl, hne, hrep₂, by decide, show 32 < 2 ^ 64 by decide, hfr₂'⟩,
    hpk.1, clientState_waitPeekPrevGenProg e s₂⟩

private def sampleNodeMem : ℕ → ℕ
  | 52 => 2 | 68 => 8018
  | 75 => 2 | 76 => 2 | 79 => 1 | 90 => 8000 | 91 => 1 | 92 => 8192
  | 114 => 8018 | 128 => 1 | _ => 0

private def sampleNodeEnv (depth : ℕ) : NodeSubEnv :=
  ⟨⟨⟨64, 0, 1, 1, 1, 1, 1, 0, 0⟩, depth, 0, 0, 8320, 6, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨64, 1, 0, 0, 0⟩, ⟨0, 64, 0, 64, 8256, 1⟩⟩

private theorem sample_desc_congr {m₁ m₂ : ℕ → ℕ} {ℓ : ℕ} (hℓ : ℓ ≤ 4)
    (hf : ∀ o wd, o + wd ≤ 8000 → readBitsAt 0 o wd 64 m₁ = readBitsAt 0 o wd 64 m₂) :
    readLevelDescPure ⟨0, 0, 64, 64, ℓ⟩ m₁ = readLevelDescPure ⟨0, 0, 64, 64, ℓ⟩ m₂ :=
  readLevelDescPure_eq_of_enc fun k =>
    (hf _ _ (by
      have hk := k.isLt
      dsimp only
      omega)).trans (encLevelDesc_readLevelDescPure ⟨0, 0, 64, 64, ℓ⟩ m₂ k).symm

private theorem sample_loc_pre {s : Memory.State} {ℓ : ℕ} (hℓ : ℓ ≤ 4)
    (hfr : s.frontier = 200) : LevelDescAccessPre 64 ⟨0, 0, 64, 64, ℓ⟩ s :=
  have hbd : 0 + (ℓ + 1) * (24 * 64) ≤ 10000 := by omega
  ⟨10000, rfl, show 0 < 64 by decide, le_rfl, hbd,
    Nat.lt_of_le_of_lt hbd (by decide : 10000 < 2 ^ 64),
    Nat.le_trans (by decide : 0 + packedWords 10000 1 64 ≤ 200) (Nat.le_of_eq hfr.symm)⟩

private theorem sample_node_wait_state :
    ∃ (s₂ : Memory.State) (wl₁ : WaitingList 2 2 2) (hne : wl₁.dom.Nonempty)
        (wl' : WaitingList 2 2 2),
      s₂.frontier = 200 ∧ Memory.WellFormed 64 s₂ ∧
      WaitingListRep ⟨64, 0, 8000, 2, 2, 2, 2⟩ wl₁ s₂.mem ∧
      wl₁.pop hne = ((⟨1, by decide⟩, ⟨2, by decide⟩), wl') ∧
      (∀ o wd, (o + wd ≤ 8000 ∨ 8000 + 18 ≤ o) →
        readBitsAt 0 o wd 64 s₂.mem = readBitsAt 0 o wd 64 sampleNodeMem) ∧
      ∀ d, d = 3 ∨ d = 4 →
        BuildNodeWaitEnvPre 64 ((waitParamsOfSub (sampleNodeEnv d), 3), 0) s₂ ∧
        (Memory.spec 0).clientResult s₂
          (buildNodeWaitEnvGenProg ((waitParamsOfSub (sampleNodeEnv d), 3), 0)) =
          ⟨64, 0, 8000, 2, 2, 2, 2⟩ := by
  have hwf₀ : Memory.WellFormed 64 ⟨sampleNodeMem, 200⟩ :=
    ⟨show 200 < 2 ^ 64 by decide, fun a => by
      dsimp only
      unfold sampleNodeMem
      split <;> decide⟩
  obtain ⟨s₂, wl₁, hne, wl', hfr₂, hwf₂, hrep₂, hpop, hfm₂⟩ :=
    exists_sample_pushed_wait (off := 8000) (tb := 10000) hwf₀ (by decide) (by decide)
  have h2 := sample_desc_congr (ℓ := 2) (by decide) fun o wd ho => hfm₂ o wd (Or.inl ho)
  have h3 := sample_desc_congr (ℓ := 3) (by decide) fun o wd ho => hfm₂ o wd (Or.inl ho)
  have h4 := sample_desc_congr (ℓ := 4) (by decide) fun o wd ho => hfm₂ o wd (Or.inl ho)
  refine ⟨s₂, wl₁, hne, wl', hfr₂, hwf₂, hrep₂, hpop, hfm₂, fun d hd => ?_⟩
  obtain ⟨_, _, hres⟩ := buildNodeWaitEnv_state_and_cost (waitParamsOfSub (sampleNodeEnv d)) 3 0 s₂
  refine ⟨⟨by decide, sample_loc_pre (by decide) hfr₂, sample_loc_pre (by decide) hfr₂,
    fun _ => ⟨by decide, sample_loc_pre (by decide) hfr₂⟩,
    fun _ => ⟨by decide, sample_loc_pre (by decide) hfr₂⟩, ?_⟩, ?_⟩
  · dsimp only [waitParamsOfSub, sampleNodeEnv]
    simp only [Nat.reduceSub, Nat.reduceAdd, h2, h3, h4]
    rcases hd with rfl | rfl <;> decide
  · rw [hres]
    dsimp only [waitParamsOfSub, sampleNodeEnv]
    simp only [Nat.reduceSub, Nat.reduceAdd, h2, h3, h4]
    rcases hd with rfl | rfl <;> rfl

/-- Unconditional `Memory.Prog`-level witness (not a compiled native Word-RAM run, and without
`TreeMemRep`) of `NodeRemoveWaitSubPre` at `w = 64` on an explicit word-aligned `LevelDesc` table
(`fieldBits = 64`) and a nonempty waiting list holding `(1, 2)`. Covers both the inner branch
`level = 3 < depth = 4` (reading row `4`'s `waitBaseOff`) and the leaf-level branch
`level = 3 = depth` (reading row `2`'s `metaBaseOff`), for both present key `1` and absent key
`0`. -/
private example :
    ∃ s : Memory.State,
      Memory.WellFormed 64 s ∧
      NodeRemoveWaitSubPre 64 ⟨sampleNodeEnv 4, 3, 0, 1⟩ s ∧
      NodeRemoveWaitSubPre 64 ⟨sampleNodeEnv 4, 3, 0, 0⟩ s ∧
      NodeRemoveWaitSubPre 64 ⟨sampleNodeEnv 3, 3, 0, 1⟩ s ∧
      NodeRemoveWaitSubPre 64 ⟨sampleNodeEnv 3, 3, 0, 0⟩ s := by
  obtain ⟨s₂, wl₁, _, _, hfr₂, hwf₂, hrep₂, _, _, hbw⟩ := sample_node_wait_state
  have hfr₂' : 0 + packedWords 10000 1 64 ≤ s₂.frontier :=
    Nat.le_trans (by decide : 0 + packedWords 10000 1 64 ≤ 200) (Nat.le_of_eq hfr₂.symm)
  have mk (d k : ℕ) (hd : d = 3 ∨ d = 4) (hk : k < 2 ^ 2) :
      NodeRemoveWaitSubPre 64 ⟨sampleNodeEnv d, 3, 0, k⟩ s₂ := by
    obtain ⟨hpre, hres⟩ := hbw d hd
    have hle : 3 ≤ d := by omega
    refine ⟨show 2 ≤ 3 by decide, hle, hpre, ?_⟩
    dsimp only
    rw [hres]
    exact ⟨10000, wl₁, rfl, hk, hrep₂, by decide, by decide, hfr₂'⟩
  exact ⟨s₂, hwf₂, mk 4 1 (Or.inr rfl) (by decide), mk 4 0 (Or.inr rfl) (by decide),
    mk 3 1 (Or.inl rfl) (by decide), mk 3 0 (Or.inl rfl) (by decide)⟩

/-- Unconditional `Memory.Prog`-level witness (not a compiled native Word-RAM run, and without
`TreeMemRep`) of `NodeReplaceSubPre` at `w = 64` on the active mirrored inner branch
`level = 3 < depth = 4`, using an explicit word-aligned `LevelDesc` table (`fieldBits = 64`), a
nonempty waiting list holding `(1, 2)`, and a 1-slot inner `StorageTable` holding `kOld = 0`
replaced by popped `yCur = 1` with `(qNew, vNew) = (1, 1)` (exercising
`MirrorSub3InnerMetaPre.active` since `3 ≤ 3`). The `level = 2` no-mirror inner branch and the
leaf branch (`level = depth`, requiring `MinimapReplacePre`) remain witnessed conditionally on
`TreeMemRep` in the canonical `ValidRegime` example below. -/
private example :
    ∃ s : Memory.State,
      Memory.WellFormed 64 s ∧
      NodeReplaceSubPre 64 ⟨sampleNodeEnv 4, ⟨0, 0, 0, 0, 0⟩, 3, 0, 0, 1, 1⟩ s := by
  let we : WaitListEnv := ⟨64, 0, 8000, 2, 2, 2, 2⟩
  let ie : InnerTableEnv := ⟨64, 0, 8192, 8256, 1, 2, 1, 1⟩
  have hfr0 : 0 + packedWords 10000 1 64 ≤ 200 := by decide
  obtain ⟨s₂, wl₁, hne, _, hfr₂, hwf₂, hrep₂, hpop, hfm₂, hbw⟩ := sample_node_wait_state
  obtain ⟨hbw_pre, hbw_res⟩ := hbw 4 (Or.inr rfl)
  obtain ⟨_, _, _, hpost, hwf₃⟩ := framedTriple_iff_realization.mp
    ((waitPop_framedTriple (w := 64) (totalBits := 10000) (e := we) rfl hwf₂ hrep₂
      (by decide) (hfr0.trans_eq hfr₂.symm) hne).wellFormed hwf₂)
  rw [hpop] at hpost
  obtain ⟨hfr_p, hout, _, hfm_p⟩ := hpost
  let s₃ := (Memory.spec 0).clientState s₂ (waitPopGenProg we)
  have hfr₃ : s₃.frontier = 200 := hfr_p.trans hfr₂
  have hfm₃ (o wd : ℕ) (ho : o + wd ≤ 8000 ∨ 8000 + 18 ≤ o) := (hfm_p o wd ho).trans (hfm₂ o wd ho)
  let tbl : StorageTable 2 1 2 2 := ⟨⟨fun _ => some ⟨0, by decide⟩,
    fun i j _ _ _ => Subsingleton.elim i j⟩, fun _ => (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
  have hrep₃ : InnerTableRep ie 2 2 tbl s₃.mem :=
    (⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
      Or.inl (by decide), by decide, by decide⟩ : InnerTableRep ie 2 2 tbl sampleNodeMem).congr
      (hfm₃ _ _ (Or.inr (by decide))) fun o wd ho _ =>
        hfm₃ o wd (Or.inr (Nat.le_trans (by decide : 8000 + 18 ≤ 8256) ho))
  have hnew : (⟨1, by decide⟩ : Fin (2 ^ 2)) ∉ tbl.tableMeta.dom.erase ⟨0, by decide⟩ := fun hm =>
    let ⟨_, hi⟩ := (tbl.tableMeta.mem_dom_iff _).mp (Finset.mem_of_mem_erase hm)
    absurd (congrArg Fin.val (Option.some.inj hi)) (show (0 : ℕ) ≠ 1 by decide)
  obtain ⟨_, _, _, hfr_r, _, hfm₄⟩ := framedTriple_iff_realization.mp
    (innerReplace_framedTriple (w := 64) (totalBits := 10000) (e := ie) (tbl := tbl) rfl hwf₃ hrep₃
      (by decide) (by decide) (hfr0.trans_eq hfr₃.symm) ⟨0, by decide⟩ ⟨1, by decide⟩
      ⟨1, by decide⟩ ⟨1, by decide⟩ ((tbl.tableMeta.mem_dom_iff _).mpr ⟨0, rfl⟩) hnew)
  have hfr₄ := hfr_r.trans hfr₃
  have hfr₄' := hfr0.trans_eq hfr₄.symm
  have hd₃ := sample_desc_congr (ℓ := 3) (by decide) fun o wd ho => hfm₃ o wd (Or.inl ho)
  have hd₄ := (sample_desc_congr (ℓ := 3) (by decide) fun o wd ho => hfm₄ o wd
    (Or.inl (Nat.le_trans ho (by decide))) (Or.inl (Nat.le_trans ho (by decide)))).trans hd₃
  obtain ⟨_, _, hld⟩ := readLevelDesc_state_and_cost ⟨0, 0, 64, 64, 3⟩ s₃
  obtain ⟨_, _, hbi⟩ := buildNodeInnerEnv_state_and_cost ⟨0, 64, 0, 64, 8256, 1⟩ 3 0 s₃
  have hie : (Memory.spec 0).clientResult s₃
      (buildNodeInnerEnvGenProg ((⟨0, 64, 0, 64, 8256, 1⟩, 3), 0)) = ie := by
    rw [hbi, hld, hd₃]
    rfl
  refine ⟨s₂, hwf₂, by decide, by decide, hbw_pre, ?_, fun _ => ?_,
    fun hge => absurd (by decide : 3 < 4) hge⟩
  · dsimp only
    rw [hbw_res]
    exact ⟨10000, wl₁, rfl, hne, hrep₂, by decide, by decide, hfr0.trans_eq hfr₂.symm⟩
  · dsimp only
    rw [hbw_res, hout]
    dsimp only [sampleNodeEnv]
    rw [hie]
    refine ⟨⟨sample_loc_pre (by decide) hfr₃, ?_⟩,
      ⟨10000, tbl.tableMeta, rfl, by decide, by decide, hrep₃.metaRep, by decide, by decide,
        by decide, by decide, by decide, hfr0.trans_eq hfr₃.symm⟩,
      ⟨by decide, by decide, by decide, fun _ => ?_⟩⟩
    · dsimp only
      rw [hld, hd₃]
      decide
    · dsimp only
      rw [hd₄]
      exact ⟨sample_loc_pre (by decide) hfr₄, by decide, by decide, by decide, by decide,
        by decide, by decide, ⟨10000, rfl, by decide, by decide, by decide, hfr₄'⟩,
        ⟨10000, rfl, by decide, by decide, by decide, hfr₄'⟩⟩

/-- Canonical `ValidRegime` (`4 ≤ depth`) `Memory.Prog`-level witness (not a compiled native run).
Unconditionally instantiates `workPathBitOff_bounds`, `writeWorkPathField_spec` (writing `1` to slot
`(1, 2)` on zero memory), and `readWorkPathField_spec` (reading back `1` at `(1, 2)` and `0` at
`(1, 3)` via `workPathBitOff_disjoint`). Conditionally on an assumed `TreeMemRep` state (and, for
`nodeReplaceSub_spec`, a nonempty waiting list with `hpop`, `hold`, and `hnew`), instantiates
`treeMemRep_of_workPath_write`, `nodeRemoveWaitSub_spec` at `ℓ = 2` and `ℓ = depth`, and
`nodeReplaceSub_spec` at every `2 ≤ ℓ ≤ depth` (including `ℓ = 2`, `ℓ = 3`, and `ℓ = depth` since
`4 ≤ depth`). -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1) (s₁ : Memory.State),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let ns := nodeSubEnvOf tl
      let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h w⟩
      let o12 := workPathBitOff ns 1 2
      4 ≤ P.depth ∧ U ≤ 2 ^ w ∧ V < 2 ^ w ∧
      WorkPathFieldPre w ⟨ns, 1, 2⟩ s₀ ∧
      (Memory.spec 0).clientState s₀ (writeWorkPathFieldGenProg (⟨ns, 1, 2⟩, 1)) = s₁ ∧
      (Memory.spec 0).clientResult s₁ (readWorkPathFieldGenProg ⟨ns, 1, 2⟩) = 1 ∧
      (Memory.spec 0).clientResult s₁ (readWorkPathFieldGenProg ⟨ns, 1, 3⟩) = 0 ∧
      ∀ scheme st padCard s,
        0 + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w 0 scheme st padCard s.mem →
        TreeMemRep h w 0 scheme st padCard
          (writeBitsAt tl.mm.streamBase o12 (descFieldBits P) w s.mem 1) ∧
        NodeRemoveWaitSubPre w ⟨ns, 2, 0, 0⟩ s ∧
        NodeRemoveWaitSubPre w ⟨ns, P.depth, 0, 0⟩ s ∧
        (∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth),
          let u : Fin (P.numNodes ℓ) := ⟨0, P.numNodes_pos ℓ⟩
          ∀ (hne : (st.nodeWait ℓ h2 hℓ u).dom.Nonempty) yCur yPrev wait',
            (st.nodeWait ℓ h2 hℓ u).pop hne = ((yCur, yPrev), wait') →
            ∀ kOld, kOld ∈ st.nodeDom ℓ (Nat.one_le_of_lt h2) hℓ u →
              yCur ∉ (st.nodeDom ℓ (Nat.one_le_of_lt h2) hℓ u).erase kOld →
              ∀ (q : Fin (P.quotUniv ℓ)) (v : Fin P.valBound),
                NodeReplaceSubPre w ⟨ns, tl.mmRep, ℓ, 0, kOld.val, q.val, v.val⟩ s ∧
                Memory.FramedTriple w s
                  (nodeReplaceSubGenProg ⟨ns, tl.mmRep, ℓ, 0, kOld.val, q.val, v.val⟩)
                  (if hlt : ℓ < P.depth then 280
                   else 112 * DynamicMatching.rounds scheme
                     (st.leaves (Nat.le_antisymm hℓ (Nat.not_lt.mp hlt) ▸ u)).dom + 388)
                  (Set.Ico tl.mm.streamBase
                    (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
                  fun _ t =>
                    CanonicalCoordPost h w 0 padCard scheme
                      (st.replaceAtNode scheme ℓ h2 hℓ u wait' kOld yCur (q, v)) s () () t ∧
                    ∀ off width, workPathOffOf P ≤ off → off + width ≤ forestBitOffOf P →
                      readBitsAt tl.mm.streamBase off width w t.mem =
                        readBitsAt tl.mm.streamBase off width w s.mem) := by
  obtain ⟨L, h, hL1, h4⟩ := exists_validRegime_four_le_depth
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h (2 * L) 0
  let ns := nodeSubEnvOf tl
  have hV : 2 < 2 ^ (2 * L) :=
    Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  obtain ⟨_, _, hsp⟩ := fits_layoutTotalBits_and_space h le_rfl hV.le
  have hfr0 : tl.mm.streamBase + packedWords (forestBitOffOf P) 1 (2 * L) ≤
      totalSpaceWords h (2 * L) :=
    (Nat.add_le_add_left (packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl)
      _).trans_eq ((canonical_streamBase_add_eq (w := 2 * L) (base := 0) h).trans (Nat.zero_add _))
  let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h (2 * L)⟩
  have hwf₀ : Memory.WellFormed (2 * L) s₀ :=
    ⟨hsp.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h le_rfl), fun _ => Nat.two_pow_pos _⟩
  obtain ⟨hfb_pos, _⟩ := canonical_descFieldBits_bounds h (w := 2 * L) le_rfl
  obtain ⟨hlo, hhi, hrf⟩ := workPathBitOff_bounds h (2 * L) 0 (ℓ := 1) (fld := 2)
    (by omega) (by decide)
  obtain ⟨hwr_pre, hwr_ft⟩ := writeWorkPathField_spec (h := h) (base := 0) le_rfl hfr0 hwf₀
    (ℓ := 1) (fld := 2) (by omega) (by decide) 1
  obtain ⟨_, _, _, hs₁⟩ := framedTriple_iff_realization.mp hwr_ft
  let s₁ : Memory.State :=
    ⟨writeBitsAt tl.mm.streamBase (workPathBitOff ns 1 2) (descFieldBits (canonicalSchedule h))
      (2 * L) s₀.mem 1, s₀.frontier⟩
  obtain ⟨_, hrd12⟩ := readWorkPathField_spec (h := h) (base := 0) (s := s₁) le_rfl hfr0
    (ℓ := 1) (fld := 2) (by omega) (by decide)
  obtain ⟨_, hrd13⟩ := readWorkPathField_spec (h := h) (base := 0) (s := s₁) le_rfl hfr0
    (ℓ := 1) (fld := 3) (by omega) (by decide)
  obtain ⟨_, _, _, hr12, _⟩ := framedTriple_iff_realization.mp hrd12
  obtain ⟨_, _, _, hr13, _⟩ := framedTriple_iff_realization.mp hrd13
  have h1_lt : 1 < 2 ^ descFieldBits (canonicalSchedule h) := Nat.one_lt_two_pow (by omega)
  have hdisj := workPathBitOff_disjoint ns (ℓ := 1) (fld := 2) (ℓ' := 1) (fld' := 3)
    (by decide) (by decide) (Or.inr (by decide))
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, h, s₁, h4, le_rfl, hV, hwr_pre, hs₁,
    hr12.trans (readBitsAt_writeBitsAt_self tl.mm.streamBase (workPathBitOff ns 1 2)
      (descFieldBits (canonicalSchedule h)) (2 * L) s₀.mem h1_lt), ?_,
    fun _ _ _ _ hfr hwf hrep => ⟨(treeMemRep_of_workPath_write (val := 1) le_rfl hrep
        ((Nat.le_add_right _ _).trans hlo) (hhi.trans hrf)).1,
      (nodeRemoveWaitSub_spec (ℓ := 2) le_rfl hfr hwf hrep le_rfl (by omega)
        ⟨0, P.numNodes_pos 2⟩ ⟨0, Nat.two_pow_pos _⟩).1,
      (nodeRemoveWaitSub_spec (ℓ := P.depth) le_rfl hfr hwf hrep P.two_le_depth le_rfl
        ⟨0, P.numNodes_pos P.depth⟩ ⟨0, Nat.two_pow_pos _⟩).1,
      fun ℓ h2 hℓ hne _ _ _ hpop kOld hold hnew q v =>
        nodeReplaceSub_spec le_rfl hV hfr hwf hrep h2 hℓ ⟨0, P.numNodes_pos ℓ⟩
          hne hpop kOld hold hnew q v⟩⟩
  refine hr13.trans ((readBitsAt_writeBitsAt_of_disjoint (base := tl.mm.streamBase) (w := 2 * L)
    (by omega) hdisj s₀.mem 1).trans ?_)
  exact readBitSlice_zero rfl rfl

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps

end
