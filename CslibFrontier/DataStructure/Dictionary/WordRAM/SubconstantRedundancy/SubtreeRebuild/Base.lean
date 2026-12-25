/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Mirror
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecode
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopEnv
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Primitives and Pass-1a Initialization for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5, with level-3 DFS seed mirroring supporting Section 5.6).
Provides the shared, `TreeMemRep`-free Word-RAM primitives used across subtree-rebuild passes,
together with canonical SWAR lane-width bounds, contiguous waiting-list clearing, and Pass-1a
initialization (`pass1InitLeafWaitProg`).

Every exported `Memory.Prog` ships with a uniform parameter-free `Realizes .exact` certificate
(`work = 0`) and a `Memory.FramedTriple` specification. Canonical specifications require only the
weak word-width bound `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` bound and no `TreeMemRep` or `ClmulTabRep`),
confining all writes to the pre-forest bitstream word slice
`[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`.

## Main definitions

* `SubtreeRebuild.DescCbbCap`, `SubtreeRebuild.encDescCbbCap`: `3`-word descriptor projection
  `(cumBranchBits, tableCap, idBits)` and its faithful register encoding.
* `SubtreeRebuild.readDescCbbCapProg`: parameter-free `48`-op reader projecting `DescCbbCap` from
  a `LevelDesc` row (reusing `LevelDescLoc` and `LevelDescAccessPre`).
* `SubtreeRebuild.SubtreeRangeArgs`, `SubtreeRebuild.encSubtreeRangeArgs`,
  `SubtreeRebuild.SubtreeRangeCap`, `SubtreeRebuild.encSubtreeRangeCap`: compact `7`-word argument
  record and `3`-word result `(baseU, subCnt, tableCap)` with faithful register encodings.
* `SubtreeRebuild.readSubtreeRangeCapProg`, `SubtreeRebuild.ReadSubtreeRangeCapPre`:
  parameter-free `96`-op subtree-range and table-capacity reader and its safety domain.
* `SubtreeRebuild.ExtEntry`, `SubtreeRebuild.encExtEntry`, `SubtreeRebuild.readExtEntry`: `4`-word
  external strict-ancestor table entry `(jExt, sExt, hasOld, oldId1)`, its faithful encoding, and
  its pure reader (reusing `ValPerm.readExtSlotLvl` and `ValPerm.readExtSlotIdx`).
* `SubtreeRebuild.readExtEntryGenProg`, `SubtreeRebuild.ReadExtEntryPre`: parameter-free `8`-op
  external-table entry reader and its safety domain.
* `SubtreeRebuild.PackSlotCodeArgs`, `SubtreeRebuild.encPackSlotCodeArgs`,
  `SubtreeRebuild.packSlotCodeGenProg`: `4`-word argument record, faithful encoding, and `0`-op
  Horner-form packer for `ValPerm.packSlotCode`.
* `SubtreeRebuild.SlotCodeParts`, `SubtreeRebuild.encSlotCodeParts`,
  `SubtreeRebuild.unpackSlotCodeGenProg`: `3`-word decoded slot-code record `(level, relNode,
  slot)`, faithful encoding, and `0`-op unpacker.
* `SubtreeRebuild.writeItemNewCodeGenProg`, `SubtreeRebuild.WriteItemNewCodePost`: parameter-free
  `4`-op writer updating field `f1` (`newCode`) of a packed `ItemTuple` (reusing
  `ReadItemTuplePre`) and its postcondition.
* `SubtreeRebuild.CanonicalPreForestCtx`: bundled canonical pre-forest width, `Fits`,
  region-order, workspace-positivity, item-stride fit, `ItemBufValid`, and `numNodes` bounds under
  `U ≤ 2 ^ w`.
* `SubtreeRebuild.mirrorSub3SeedGenProg`, `SubtreeRebuild.MirrorSub3SeedPre`,
  `SubtreeRebuild.MirrorSub3SeedPost`: unified parameter-free `54`-op level-3 DFS seed mirror for
  both inner and leaf nodes (`ℓ ≤ depth`, no-op for `ℓ < 3`, reusing `UpdateOps.MirrorSub3Args`),
  its safety domain, and its postcondition.
* `SubtreeRebuild.CanonicalSwarWidths`: bundled SWAR lane-width and count-width bounds for level
  `2 ≤ ℓ ≤ depth` of a `TreeSchedule`.
* `SubtreeRebuild.ClearWaitRangeEnv`, `SubtreeRebuild.encClearWaitRangeEnv`,
  `SubtreeRebuild.clearWaitRangeLoopProg`, `SubtreeRebuild.ClearWaitRangePre`,
  `SubtreeRebuild.ClearWaitRangePost`: `7`-word loop environment, faithful encoding,
  `forRangeProg`-backed contiguous waiting-list clearer (`156 * cnt` ops), safety domain, and
  postcondition.
* `SubtreeRebuild.Pass1InitLeafWaitArgs`, `SubtreeRebuild.encPass1InitLeafWaitArgs`,
  `SubtreeRebuild.pass1InitLeafWaitProg`, `SubtreeRebuild.Pass1InitLeafWaitPre`,
  `SubtreeRebuild.Pass1InitLeafWaitPost`: compact `10`-word argument record, faithful encoding,
  Pass-1a initializer zeroing item `f1` fields and clearing subtree leaf waiting lists
  (`4 * len + 156 * cntLeaf + 48` ops), safety domain, and postcondition.

## Main results

* `SubtreeRebuild.realizes_readDescCbbCap`, `SubtreeRebuild.readDescCbbCap_state_and_cost`,
  `SubtreeRebuild.readDescCbbCap_spec`: realization, exact state/cost/result equations, and
  cost-`48` `Memory.FramedTriple` specification for `readDescCbbCapProg`.
* `SubtreeRebuild.realizes_readSubtreeRangeCap`,
  `SubtreeRebuild.readSubtreeRangeCap_state_and_cost`, `SubtreeRebuild.readSubtreeRangeCap_spec`:
  realization, exact state/cost/result equations, and cost-`96` `Memory.FramedTriple`
  specification for `readSubtreeRangeCapProg`.
* `SubtreeRebuild.realizes_readExtEntryGen`, `SubtreeRebuild.readExtEntry_state_and_cost`,
  `SubtreeRebuild.readExtEntry_spec`: realization, exact state/cost/result equations, and cost-`8`
  `Memory.FramedTriple` specification for `readExtEntryGenProg`.
* `SubtreeRebuild.packSlotCodeGenProg_eq_pure`, `SubtreeRebuild.packSlotCode_framedTriple`,
  `SubtreeRebuild.realizes_packSlotCodeGen`: pure-value identity, cost-`0` `Memory.FramedTriple`,
  and realization for `packSlotCodeGenProg`.
* `SubtreeRebuild.unpackSlotCodeGenProg_eq_pure`, `SubtreeRebuild.unpackSlotCode_framedTriple`,
  `SubtreeRebuild.realizes_unpackSlotCodeGen`: pure-value identity, cost-`0` `Memory.FramedTriple`,
  and realization for `unpackSlotCodeGenProg`.
* `SubtreeRebuild.realizes_writeItemNewCodeGen`, `SubtreeRebuild.writeItemNewCode_framedTriple`:
  realization and cost-`4` `Memory.FramedTriple` specification for `writeItemNewCodeGenProg`.
* `SubtreeRebuild.canonical_preForest_ctx`, `SubtreeRebuild.canonical_packSlotCode_lt`,
  `SubtreeRebuild.readBitsAt_congr_ge`: canonical `CanonicalPreForestCtx` from `ValidRegime` and
  `U ≤ 2 ^ w`, `descFieldBits` width bound for `packSlotCode`, and `readBitsAt` congruence above a
  stream base.
* `SubtreeRebuild.realizes_mirrorSub3SeedGen`, `SubtreeRebuild.mirrorSub3Seed_raw_spec`:
  realization and raw canonical cost-`54` `Memory.FramedTriple` specification for
  `mirrorSub3SeedGenProg`.
* `SubtreeRebuild.canonical_swar_width_bounds`: unconditional `CanonicalSwarWidths` for
  `canonicalSchedule h` at every `2 ≤ ℓ ≤ depth` under `U ≤ 2 ^ w`.
* `SubtreeRebuild.realizes_clearWaitRangeLoop`, `SubtreeRebuild.clearWaitRange_raw_spec`:
  realization and raw canonical `156 * cnt`-op `Memory.FramedTriple` specification for
  `clearWaitRangeLoopProg`.
* `SubtreeRebuild.realizes_pass1InitLeafWait`, `SubtreeRebuild.pass1InitLeafWait_raw_spec`:
  realization and raw canonical `Memory.FramedTriple` specification for `pass1InitLeafWaitProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Descriptor Projection and Subtree Range -/

/-- Three-word projection `(cumBranchBits, tableCap, idBits)` of a `24`-word `LevelDesc` row. -/
structure DescCbbCap where
  /-- Cumulative branching bit width up to the level. -/
  cumBranchBits : ℕ
  /-- Per-node storage-table capacity (`0` at level `0`). -/
  tableCap : ℕ
  /-- Per-level key-ID bit width (`0` at level `0`). -/
  idBits : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `DescCbbCap`. -/
word_enc_structure encDescCbbCap : DescCbbCap where
  cumBranchBits : wordWords, tableCap : wordWords, idBits : wordWords

instance : WordEncoding DescCbbCap := ⟨3, encDescCbbCap⟩

/-- Read `(cumBranchBits, tableCap, idBits)` from the `LevelDesc` row at `loc` (`48` memory calls),
avoiding keeping all `24` descriptor words live across downstream binds. -/
def readDescCbbCapProg (loc : LevelDescLoc) : Memory.Prog DescCbbCap := do
  let d ← readLevelDescGenProg loc
  pure ⟨d.cumBranchBits, d.tableCap, d.idBits⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `readDescCbbCapProg`. -/
theorem realizes_readDescCbbCap :
    Realizes .exact readDescCbbCapProg WordEncoding.encode WordEncoding.encode
      LevelDescAccessPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  exact h

/-- Exact `Memory.spec 0` state, cost (`48`), and result equations for `readDescCbbCapProg`. -/
theorem readDescCbbCap_state_and_cost (loc : LevelDescLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (readDescCbbCapProg loc) = s ∧
    memoryCost (readDescCbbCapProg loc) s = 48 ∧
    (Memory.spec 0).clientResult s (readDescCbbCapProg loc) =
      let d := readLevelDescPure loc s.mem
      ⟨d.cumBranchBits, d.tableCap, d.idBits⟩ := by
  obtain ⟨hst, hcost, hres⟩ := readLevelDesc_state_and_cost loc s
  dsimp only [readDescCbbCapProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hst, StateTransitionSpec.clientState_pure]
  · prog_cost [hst, hcost]
  · rw [StateTransitionSpec.clientResult_bind, hres, hst, StateTransitionSpec.clientResult_pure]

/-- `LevelDescAccessPre` and cost-`48` read-only `Memory.FramedTriple` specification for
`readDescCbbCapProg` against `LevelDescTableRep`. -/
theorem readDescCbbCap_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {n_clmul w totalBits : ℕ} {loc : LevelDescLoc} {s : Memory.State}
    (hw_eq : loc.wordBits = w) (hfb_w : loc.fieldBits ≤ w)
    (hdesc : LevelDescTableRep P lo loc.streamBase loc.descBaseOff loc.fieldBits w n_clmul s.mem)
    (hdesc_bd : loc.descBaseOff + (P.depth + 1) * (24 * loc.fieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : loc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hℓ : loc.level ≤ P.depth) :
    LevelDescAccessPre w loc s ∧
    Memory.FramedTriple w s (readDescCbbCapProg loc) 48 ∅ fun r t =>
      r = ⟨P.cumBranchBits loc.level,
        if 1 ≤ loc.level then P.tableCap loc.level else 0,
        if 1 ≤ loc.level then P.idBits loc.level else 0⟩ ∧ t = s := by
  rcases loc with ⟨sb, dbo, fb, wb, ℓ⟩
  dsimp only at hw_eq hfb_w hdesc hdesc_bd hfr hℓ ⊢
  subst wb
  have hfb_pos : 0 < fb := hdesc.fieldBits_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  obtain ⟨hbd, hpre⟩ := levelDesc_access_of_le rfl hfb_pos hfb_w hdesc_bd hfit_tb hfr hℓ
  refine ⟨hpre, ?_⟩
  dsimp only [readDescCbbCapProg]
  refine (readLevelDesc_framedTriple (loc := ⟨sb, dbo, fb, w, ℓ⟩)
    rfl hfb_pos hbd hw_pos hfr).call_eq (c₂ := 0) subset_rfl ?_
  rw [hdesc ℓ hℓ]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Compact `7`-word argument record for `readSubtreeRangeCapProg`. -/
structure SubtreeRangeArgs where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Root level `ℓ₀` of the subtree. -/
  lvl0 : ℕ
  /-- Root node index `u₀` at level `ℓ₀`. -/
  subRoot : ℕ
  /-- Target descendant level `j` (`ℓ₀ ≤ j ≤ depth`). -/
  j : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `SubtreeRangeArgs`. -/
word_enc_structure encSubtreeRangeArgs : SubtreeRangeArgs where
  streamBase : wordWords, descBaseOff : wordWords, descFieldBits : wordWords,
  w : wordWords, lvl0 : wordWords, subRoot : wordWords, j : wordWords

instance : WordEncoding SubtreeRangeArgs := ⟨7, encSubtreeRangeArgs⟩

/-- Three-word result `(baseU, subCnt, tableCap)` describing level `j` of a subtree. -/
structure SubtreeRangeCap where
  /-- First level-`j` node index `subtreeBase P lvl0 subRoot j`. -/
  baseU : ℕ
  /-- Number of level-`j` nodes `subtreeCount P lvl0 j` in the subtree. -/
  subCnt : ℕ
  /-- Per-node storage-table capacity at level `j` (`0` when `j = 0`). -/
  tableCap : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `SubtreeRangeCap`. -/
word_enc_structure encSubtreeRangeCap : SubtreeRangeCap where
  baseU : wordWords, subCnt : wordWords, tableCap : wordWords

instance : WordEncoding SubtreeRangeCap := ⟨3, encSubtreeRangeCap⟩

/-- Read `(baseU, subCnt, tableCap)` for level `a.j` inside subtree `(a.lvl0, a.subRoot)` via two
`readDescCbbCapProg` calls (`96` memory calls). Unlike `SubtreeSample.readSubtreeLevelSpanProg`,
this takes a compact `7`-word header and returns `tableCap` instead of an inner-level flag. -/
def readSubtreeRangeCapProg (a : SubtreeRangeArgs) : Memory.Prog SubtreeRangeCap := do
  let r0 ← readDescCbbCapProg ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.lvl0⟩
  let rj ← readDescCbbCapProg ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.j⟩
  let cb := rj.cumBranchBits - r0.cumBranchBits
  pure ⟨a.subRoot <<< cb, 1 <<< cb, rj.tableCap⟩

private structure ReadSubtreeRangeCapPreBody (w : ℕ) (a : SubtreeRangeArgs)
    (s : Memory.State) : Prop where
  pre0 : LevelDescAccessPre w ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.lvl0⟩ s
  prej : LevelDescAccessPre w ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.j⟩ s
  shifts :
    let r0 := (Memory.spec 0).clientResult s
      (readDescCbbCapProg ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.lvl0⟩)
    let rj := (Memory.spec 0).clientResult s
      (readDescCbbCapProg ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.j⟩)
    r0.cumBranchBits ≤ rj.cumBranchBits ∧
    rj.cumBranchBits - r0.cumBranchBits < w ∧
    Fits w (a.subRoot <<< (rj.cumBranchBits - r0.cumBranchBits))

/-- Safety domain for `readSubtreeRangeCapProg`, discharged by `readSubtreeRangeCap_spec`. -/
def ReadSubtreeRangeCapPre (w : ℕ) (a : SubtreeRangeArgs) (s : Memory.State) : Prop :=
  ReadSubtreeRangeCapPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`readSubtreeRangeCapProg`. -/
theorem realizes_readSubtreeRangeCap :
    Realizes .exact readSubtreeRangeCapProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeRangeCapPre (fun _ _ => 0) := by
  realize [realizes_readDescCbbCap]
  all_goals
    obtain ⟨hp0, hpj, hle, hlt_w, hfit_b⟩ := h
    obtain ⟨hst0, _, _⟩ := readDescCbbCap_state_and_cost
      ⟨d.streamBase, d.descBaseOff, d.descFieldBits, d.w, d.lvl0⟩ s
    try rw [hst0]
    first
    | exact hp0
    | exact hpj
    | exact hle
    | exact hfit_b
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two hlt_w)

/-- Exact `Memory.spec 0` state, cost (`96`), and result equations for
`readSubtreeRangeCapProg`. -/
theorem readSubtreeRangeCap_state_and_cost (a : SubtreeRangeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (readSubtreeRangeCapProg a) = s ∧
    memoryCost (readSubtreeRangeCapProg a) s = 96 ∧
    (Memory.spec 0).clientResult s (readSubtreeRangeCapProg a) =
      let d0 := readLevelDescPure ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.lvl0⟩ s.mem
      let dj := readLevelDescPure ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.j⟩ s.mem
      let cb := dj.cumBranchBits - d0.cumBranchBits
      ⟨a.subRoot <<< cb, 1 <<< cb, dj.tableCap⟩ := by
  obtain ⟨hst0, hc0, hr0⟩ := readDescCbbCap_state_and_cost
    ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.lvl0⟩ s
  obtain ⟨hstj, hcj, hrj⟩ := readDescCbbCap_state_and_cost
    ⟨a.streamBase, a.descBaseOff, a.descFieldBits, a.w, a.j⟩ s
  dsimp only [readSubtreeRangeCapProg]
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hst0,
      StateTransitionSpec.clientState_bind, hstj, StateTransitionSpec.clientState_pure]
  · prog_cost [hst0, hc0, hstj, hcj]
  · rw [StateTransitionSpec.clientResult_bind, hr0, hst0,
      StateTransitionSpec.clientResult_bind, hrj, hstj, StateTransitionSpec.clientResult_pure]

private theorem subtree_shift_bounds (P : TreeSchedule) {w lvl0 subRoot j : ℕ}
    (h0j : lvl0 ≤ j) (hr : subRoot < P.numNodes lvl0) (hfit_nn : Fits w (P.numNodes j)) :
    P.cumBranchBits lvl0 ≤ P.cumBranchBits j ∧
    P.cumBranchBits j - P.cumBranchBits lvl0 < w ∧
    subRoot <<< (P.cumBranchBits j - P.cumBranchBits lvl0) = subtreeBase P lvl0 subRoot j ∧
    1 <<< (P.cumBranchBits j - P.cumBranchBits lvl0) = subtreeCount P lvl0 j ∧
    Fits w (subRoot <<< (P.cumBranchBits j - P.cumBranchBits lvl0)) ∧
    subtreeBase P lvl0 subRoot j + subtreeCount P lvl0 j ≤ P.numNodes j := by
  have hcb_w : P.cumBranchBits j - P.cumBranchBits lvl0 < w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)).trans_lt hfit_nn)
  have hbase_eq : subRoot <<< (P.cumBranchBits j - P.cumBranchBits lvl0) =
      subtreeBase P lvl0 subRoot j := Nat.shiftLeft_eq _ _
  have hbd := subtreeBase_add_count_le P h0j ⟨subRoot, hr⟩
  have hfit_b : Fits w (subRoot <<< (P.cumBranchBits j - P.cumBranchBits lvl0)) :=
    lt_of_eq_of_lt hbase_eq (((Nat.le_add_right _ _).trans hbd).trans_lt hfit_nn)
  exact ⟨P.cumBranchBits_mono h0j, hcb_w, hbase_eq, Nat.one_shiftLeft _, hfit_b, hbd⟩

/-- `ReadSubtreeRangeCapPre` and cost-`96` read-only `Memory.FramedTriple` specification for
`readSubtreeRangeCapProg` against `LevelDescTableRep`. -/
theorem readSubtreeRangeCap_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {n_clmul w totalBits : ℕ} {a : SubtreeRangeArgs} {s : Memory.State}
    (hw_eq : a.w = w) (hfb_w : a.descFieldBits ≤ w)
    (hdesc : LevelDescTableRep P lo a.streamBase a.descBaseOff a.descFieldBits w n_clmul s.mem)
    (hdesc_bd : a.descBaseOff + (P.depth + 1) * (24 * a.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : a.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h0j : a.lvl0 ≤ a.j) (hjd : a.j ≤ P.depth) (hr_lt : a.subRoot < P.numNodes a.lvl0) :
    ReadSubtreeRangeCapPre w a s ∧
    Memory.FramedTriple w s (readSubtreeRangeCapProg a) 96 ∅ fun r t =>
      r = ⟨subtreeBase P a.lvl0 a.subRoot a.j, subtreeCount P a.lvl0 a.j,
        if 1 ≤ a.j then P.tableCap a.j else 0⟩ ∧ t = s := by
  rcases a with ⟨sb, dbo, fb, wb, lvl0, subRoot, j⟩
  dsimp only at hw_eq hfb_w hdesc hdesc_bd hfr h0j hjd hr_lt ⊢
  subst wb
  have hcap_lt : P.cap < 2 ^ fb := by
    have hn := congrArg LevelDesc.nHigh (hdesc 0 (Nat.zero_le P.depth))
    dsimp only [readLevelDescPure, mkCanonicalLevelDesc, TreeSchedule.nHigh] at hn
    rw [ite_eq_left rfl] at hn
    exact lt_of_eq_of_lt hn.symm (readBitsAt_lt _ _ _ _ _)
  have hfit_nn : Fits w (P.numNodes j) :=
    ((P.numNodes_le_cap hjd).trans_lt hcap_lt).trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w)
  obtain ⟨hcb_le, hcb_w, hbase_eq, hcnt_eq, hfit_b, _⟩ :=
    subtree_shift_bounds P h0j hr_lt hfit_nn
  obtain ⟨hp0, hft0⟩ := readDescCbbCap_spec (w := w) (loc := ⟨sb, dbo, fb, w, lvl0⟩)
    rfl hfb_w hdesc hdesc_bd hfit_tb hfr (h0j.trans hjd)
  obtain ⟨hpj, hftj⟩ := readDescCbbCap_spec (w := w) (loc := ⟨sb, dbo, fb, w, j⟩)
    rfl hfb_w hdesc hdesc_bd hfit_tb hfr hjd
  obtain ⟨_, _, _, hr0_res, _⟩ := framedTriple_iff_realization.mp hft0
  obtain ⟨_, _, _, hrj_res, _⟩ := framedTriple_iff_realization.mp hftj
  refine ⟨⟨hp0, hpj, ?_⟩, ?_⟩
  · dsimp only
    rw [hr0_res, hrj_res]
    exact ⟨hcb_le, hcb_w, hfit_b⟩
  · dsimp only [readSubtreeRangeCapProg]
    change Memory.FramedTriple w s _ (48 + (48 + 0)) ∅ _
    framed_triple_step
    framed_triple_step
    exact Memory.FramedTriple.pure
      ⟨congrArg₂ (fun b c => SubtreeRangeCap.mk b c _) hbase_eq hcnt_eq, rfl⟩

/-! ## Section 2: External-Table Reader and Compact Slot-Code Codec -/

/-- Four-word record stored at each slot of the external strict-ancestor table `dec.extTabBitOff`.
-/
structure ExtEntry where
  /-- Strict-ancestor level `jExt` holding the external slot. -/
  jExt : ℕ
  /-- Logical slot index `sExt` inside that ancestor's storage table. -/
  sExt : ℕ
  /-- Flag recording whether the external slot previously held a level-1 key ID. -/
  hasOld : ℕ
  /-- Previous level-1 key ID stored when `hasOld = 1`. -/
  oldId1 : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `ExtEntry`. -/
word_enc_structure encExtEntry : ExtEntry where
  jExt : wordWords, sExt : wordWords, hasOld : wordWords, oldId1 : wordWords

instance : WordEncoding ExtEntry := ⟨4, encExtEntry⟩

/-- Pure reader for entry `idx` of `dec`'s external strict-ancestor table, reusing
`ValPerm.readExtSlotLvl` and `ValPerm.readExtSlotIdx` for the first two fields. -/
@[expose] def readExtEntry (dec : SlotDecodeCfg) (mem : ℕ → ℕ) (idx : ℕ) : ExtEntry :=
  let fb := dec.descFieldBits
  let b := dec.extTabBitOff + idx * (4 * fb)
  { jExt := readExtSlotLvl dec mem idx
    sExt := readExtSlotIdx dec mem idx
    hasOld := readBitsAt dec.streamBase (b + 2 * fb) fb dec.w mem
    oldId1 := readBitsAt dec.streamBase (b + 3 * fb) fb dec.w mem }

/-- Parameter-free `Memory.Prog` reading entry `idx` of `dec`'s external strict-ancestor table
(`8` memory calls). -/
def readExtEntryGenProg : SlotDecodeCfg × ℕ → Memory.Prog ExtEntry
  | (dec, idx) => do
    let fb := dec.descFieldBits
    let b := dec.extTabBitOff + idx * (4 * fb)
    let jExt ← readBitsAtGenProg ⟨dec.streamBase, b, fb, dec.w⟩
    let sExt ← readBitsAtGenProg ⟨dec.streamBase, b + fb, fb, dec.w⟩
    let hasOld ← readBitsAtGenProg ⟨dec.streamBase, b + 2 * fb, fb, dec.w⟩
    let oldId1 ← readBitsAtGenProg ⟨dec.streamBase, b + 3 * fb, fb, dec.w⟩
    pure ⟨jExt, sExt, hasOld, oldId1⟩

/-- Safety domain for `readExtEntryGenProg`, discharged by `readExtEntry_spec`. -/
def ReadExtEntryPre (w : ℕ) : SlotDecodeCfg × ℕ → Memory.State → Prop
  | (dec, idx), s =>
    ∃ totalBits,
      dec.w = w ∧ 1 ≤ dec.descFieldBits ∧ dec.descFieldBits ≤ w ∧
      dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits) ≤ totalBits ∧
      Fits w (dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits)) ∧
      dec.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `readExtEntryGenProg`. -/
theorem realizes_readExtEntryGen :
    Realizes .exact readExtEntryGenProg WordEncoding.encode WordEncoding.encode
      ReadExtEntryPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨dec, idx⟩
    obtain ⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd, hfit, hfr⟩ := h
    rw [Nat.succ_mul] at hbd hfit
    repeat rw [clientState_readBitsAtGenProg]
    first
    | wram_omega
    | (dsimp only [BitAccessPre]
       exact ⟨totalBits, hw_eq, lt_of_lt_of_le hfb_pos hfb_w, hfb_w, by omega, hfr⟩)

/-- Exact `Memory.spec 0` state, cost (`8`), and result equations for `readExtEntryGenProg`. -/
theorem readExtEntry_state_and_cost (dec : SlotDecodeCfg) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readExtEntryGenProg (dec, idx)) = s ∧
    memoryCost (readExtEntryGenProg (dec, idx)) s = 8 ∧
    (Memory.spec 0).clientResult s (readExtEntryGenProg (dec, idx)) =
      readExtEntry dec s.mem idx := by
  dsimp only [readExtEntryGenProg, readExtEntry, readExtSlotLvl, readExtSlotIdx]
  refine ⟨?_, ?_, ?_⟩
  · simp only [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
      clientState_readBitsAtGenProg]
  · prog_cost [clientState_readBitsAtGenProg, memoryCost_readBitsAtGenProg]
  · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
      clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]

/-- `ReadExtEntryPre` and cost-`8` read-only `Memory.FramedTriple` specification for
`readExtEntryGenProg`. -/
theorem readExtEntry_spec {w totalBits idx : ℕ} {dec : SlotDecodeCfg} {s : Memory.State}
    (hw_eq : dec.w = w) (hfb_pos : 1 ≤ dec.descFieldBits) (hfb_w : dec.descFieldBits ≤ w)
    (hbd : dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits) ≤ totalBits)
    (hfit : Fits w (dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits)))
    (hfr : dec.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    ReadExtEntryPre w (dec, idx) s ∧
    Memory.FramedTriple w s (readExtEntryGenProg (dec, idx)) 8 ∅ fun r t =>
      r = readExtEntry dec s.mem idx ∧ t = s := by
  refine ⟨⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd, hfit, hfr⟩, ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  rw [Nat.succ_mul] at hbd
  dsimp only [readExtEntryGenProg, readExtEntry, readExtSlotLvl, readExtSlotIdx]
  rw [hw_eq]
  change Memory.FramedTriple w s _ (2 + (2 + (2 + (2 + 0)))) ∅ _
  iterate 4
    refine readBitsAtGenProg_framedTriple_bind hw_pos _ _ _ (by omega) hfr ?_
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Four-word argument record `(qB, level, relNode, slot)` for `packSlotCodeGenProg`. -/
structure PackSlotCodeArgs where
  /-- Per-component bit width `qB`. -/
  qB : ℕ
  /-- Tree level component (or `depth + 1` for external strict-ancestor slots). -/
  level : ℕ
  /-- Relative node index component inside the rebuilt subtree. -/
  relNode : ℕ
  /-- Slot index component inside the node (or external table). -/
  slot : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `PackSlotCodeArgs`. -/
word_enc_structure encPackSlotCodeArgs : PackSlotCodeArgs where
  qB : wordWords, level : wordWords, relNode : wordWords, slot : wordWords

instance : WordEncoding PackSlotCodeArgs := ⟨4, encPackSlotCodeArgs⟩

/-- Pack `(a.level, a.relNode, a.slot)` into `ValPerm.packSlotCode` in Horner form using two
shifts by `a.qB` (`0` memory calls). -/
def packSlotCodeGenProg (a : PackSlotCodeArgs) : Memory.Prog ℕ :=
  pure ((((a.level <<< a.qB) + a.relNode) <<< a.qB) + a.slot)

private theorem packSlotCode_horner (qB ℓ r s : ℕ) :
    (((ℓ <<< qB) + r) <<< qB) + s = packSlotCode qB ℓ r s := by
  dsimp only [packSlotCode]
  simp only [Nat.shiftLeft_eq, Nat.two_mul, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
  omega

/-- `packSlotCodeGenProg` equals `pure (packSlotCode a.qB a.level a.relNode a.slot)`. -/
theorem packSlotCodeGenProg_eq_pure (a : PackSlotCodeArgs) :
    packSlotCodeGenProg a = pure (packSlotCode a.qB a.level a.relNode a.slot) :=
  congrArg pure (packSlotCode_horner a.qB a.level a.relNode a.slot)

/-- Cost-`0` read-only `Memory.FramedTriple` specification for `packSlotCodeGenProg`. -/
theorem packSlotCode_framedTriple {w : ℕ} (a : PackSlotCodeArgs) (s : Memory.State) :
    Memory.FramedTriple w s (packSlotCodeGenProg a) 0 ∅ fun r t =>
      r = packSlotCode a.qB a.level a.relNode a.slot ∧ t = s := by
  rw [packSlotCodeGenProg_eq_pure]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `packSlotCodeGenProg`
whenever `Fits w (packSlotCode a.qB a.level a.relNode a.slot)` (in particular when `3 * a.qB ≤ w`
and each component is strictly below `2 ^ a.qB`, via `ValPerm.packSlotCode_lt`). -/
theorem realizes_packSlotCodeGen :
    Realizes .exact packSlotCodeGenProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => Fits w (packSlotCode a.qB a.level a.relNode a.slot)) (fun _ _ => 0) := by
  realize
  have hfit : Fits w (packSlotCode d.qB d.level d.relNode d.slot) := h
  have heq := packSlotCode_horner d.qB d.level d.relNode d.slot
  wram_omega

/-- Three-word decoded slot-code record `(level, relNode, slot)`. -/
structure SlotCodeParts where
  /-- Decoded level `slotCodeLevel qB code`. -/
  level : ℕ
  /-- Decoded relative node index `slotCodeRelNode qB code`. -/
  relNode : ℕ
  /-- Decoded slot index `slotCodeSlot qB code`. -/
  slot : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `SlotCodeParts`. -/
word_enc_structure encSlotCodeParts : SlotCodeParts where
  level : wordWords, relNode : wordWords, slot : wordWords

instance : WordEncoding SlotCodeParts := ⟨3, encSlotCodeParts⟩

/-- Unpack a compact slot code `code` with per-component width `qB` into `(level, relNode, slot)`
using mask `(1 <<< qB) - 1` and two right shifts by `qB` (`0` memory calls). -/
def unpackSlotCodeGenProg : ℕ × ℕ → Memory.Prog SlotCodeParts
  | (qB, code) =>
    let m := (1 <<< qB) - 1
    let hi := code >>> qB
    pure ⟨hi >>> qB, hi &&& m, code &&& m⟩

/-- `unpackSlotCodeGenProg (qB, code)` equals
`pure ⟨slotCodeLevel qB code, slotCodeRelNode qB code, slotCodeSlot qB code⟩`. -/
theorem unpackSlotCodeGenProg_eq_pure (qB code : ℕ) :
    unpackSlotCodeGenProg (qB, code) =
      pure ⟨slotCodeLevel qB code, slotCodeRelNode qB code, slotCodeSlot qB code⟩ := by
  dsimp only [unpackSlotCodeGenProg, slotCodeLevel, slotCodeRelNode, slotCodeSlot]
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.two_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

/-- Cost-`0` read-only `Memory.FramedTriple` specification for `unpackSlotCodeGenProg`. -/
theorem unpackSlotCode_framedTriple {w : ℕ} (qB code : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (unpackSlotCodeGenProg (qB, code)) 0 ∅ fun r t =>
      r = ⟨slotCodeLevel qB code, slotCodeRelNode qB code, slotCodeSlot qB code⟩ ∧ t = s := by
  rw [unpackSlotCodeGenProg_eq_pure]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `unpackSlotCodeGenProg`
under the exact mask-shift bound `qB < w`. -/
theorem realizes_unpackSlotCodeGen :
    Realizes .exact unpackSlotCodeGenProg WordEncoding.encode WordEncoding.encode
      (fun w (qB, _) _ => qB < w) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨qB, _⟩
    have hqw : qB < w := h
    have h1 : 1 ≤ 2 ^ qB := Nat.one_le_two_pow
    have hpow : 2 ^ qB < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hqw
    rw [Nat.one_shiftLeft]
    wram_omega

/-! ## Section 3: Item-Buffer `newCode` (`f1`) Write -/

/-- Overwrite field `f1` (`newCode`) of packed item record `idx` in `e` (`4` memory calls). -/
def writeItemNewCodeGenProg : (ItemBufEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, idx), newCode) =>
    writeBitsAtGenProg (⟨e.streamBase, itemSlotBitOff e idx + e.fieldBits, e.fieldBits, e.w⟩,
      newCode)

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`writeItemNewCodeGenProg`, reusing `SubtreeSample.ReadItemTuplePre`. -/
theorem realizes_writeItemNewCodeGen :
    Realizes .exact writeItemNewCodeGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, idx), _) s => ReadItemTuplePre w (e, idx) s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, idx⟩, _⟩
    obtain ⟨totalBits, hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := h
    dsimp only [itemSlotBitOff] at *
    rw [Nat.succ_mul] at hbd
    first
    | wram_omega
    | (dsimp only [BitAccessPre]
       exact ⟨totalBits, hew, lt_of_lt_of_le hfb_pos hfb_w, hfb_w, by omega, hfr⟩)

/-- Postcondition of `writeItemNewCode_framedTriple` after writing `newCode` into field `f1` of
item record `idx`. -/
structure WriteItemNewCodePost (w : ℕ) (e : ItemBufEnv) (idx newCode : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Record `idx` has field `f1` replaced by `newCode` and all other five fields unchanged. -/
  self_eq : readItemTuple e t.mem idx = { readItemTuple e s.mem idx with f1 := newCode }
  /-- Every distinct item record `j ≠ idx` is unchanged. -/
  other_eq : ∀ j, j ≠ idx → readItemTuple e t.mem j = readItemTuple e s.mem j
  /-- Every bitstream slice disjoint from
  `[itemSlotBitOff e idx + e.fieldBits, itemSlotBitOff e idx + 2 * e.fieldBits)` is unchanged. -/
  outside_eq : ∀ off width,
    (off + width ≤ itemSlotBitOff e idx + e.fieldBits ∨
      itemSlotBitOff e idx + 2 * e.fieldBits ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem

/-- `ReadItemTuplePre` and cost-`4` `Memory.FramedTriple` specification for
`writeItemNewCodeGenProg`. -/
theorem writeItemNewCode_framedTriple {w totalBits cap idx newCode : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hval : ItemBufValid w totalBits cap e s) (hidx : idx < cap)
    (hwf : Memory.WellFormed w s) (hcode : newCode < 2 ^ e.fieldBits) :
    ReadItemTuplePre w (e, idx) s ∧
    Memory.FramedTriple w s (writeItemNewCodeGenProg ((e, idx), newCode)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
        WriteItemNewCodePost w e idx newCode s t := by
  obtain ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hval
  have hbd1 : e.itemsBitOff + (idx + 1) * e.stride ≤ totalBits := by stride_omega
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  have hpos : itemSlotBitOff e idx + e.fieldBits < totalBits := by
    dsimp only [itemSlotBitOff]
    stride_omega
  refine ⟨⟨totalBits, hew, hfb_pos, hfb_w, hst, hbd1, hfit, hfr⟩, ?_⟩
  dsimp only [writeItemNewCodeGenProg]
  refine (writeBitsAtGenProg_framedTriple
    (a := ⟨e.streamBase, itemSlotBitOff e idx + e.fieldBits, e.fieldBits, e.w⟩)
    hew hfb_w hpos hwf hfr).mono le_rfl fun _ t ht => ?_
  subst ht
  have hout : ∀ off width,
      (off + width ≤ itemSlotBitOff e idx + e.fieldBits ∨
        itemSlotBitOff e idx + 2 * e.fieldBits ≤ off) →
      readBitsAt e.streamBase off width w
        (writeBitsAt e.streamBase (itemSlotBitOff e idx + e.fieldBits) e.fieldBits w s.mem
          newCode) =
        readBitsAt e.streamBase off width w s.mem :=
    fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega) _ _
  refine ⟨rfl, hwf.writeBitsAt hfb_w _, ?_, fun j hne => ?_, hout⟩
  · dsimp only [readItemTuple]
    rw [hew]
    congr 1 <;> first
      | exact readBitsAt_writeBitsAt_self _ _ _ _ _ hcode
      | exact hout _ _ (by omega)
  · refine readItemTuple_congr fun off width hlo hhi => ?_
    rw [hew]
    have hslot := itemSlot_disjoint_of_ne hst hne
    dsimp only [itemSlotBitOff, itemDoneBitOff] at hlo hhi hslot hout
    exact hout off width (by omega)

private def zeroItemNewCodeStepProg : ItemBufEnv × ℕ → Memory.Prog Unit
  | (e, idx) => writeItemNewCodeGenProg ((e, idx), 0)

private theorem realizes_zeroItemNewCodeStep :
    Realizes .exact zeroItemNewCodeStepProg WordEncoding.encode WordEncoding.encode
      ReadItemTuplePre (fun _ _ => 0) := by
  realize [realizes_writeItemNewCodeGen]
  rcases d with ⟨e, idx⟩
  exact h

private def zeroItemNewCodeLoopProg : ItemBufEnv × ℕ → Memory.Prog Unit
  | (e, len) => forRangeProg zeroItemNewCodeStepProg e len

private theorem realizes_zeroItemNewCodeLoop :
    Realizes .exact zeroItemNewCodeLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (e, len) s => forRangeSafe zeroItemNewCodeStepProg ReadItemTuplePre w e len s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_zeroItemNewCodeStep fun ⟨_, _⟩ _ => by
    dsimp only [zeroItemNewCodeStepProg, writeItemNewCodeGenProg]
    rw [memoryCost_writeBitsAtGenProg]
    decide

private structure ZeroItemNewCodePost (w : ℕ) (e : ItemBufEnv) (k : ℕ)
    (s t : Memory.State) : Prop where
  frontier_eq : t.frontier = s.frontier
  wf : Memory.WellFormed w t
  items_zeroed : ∀ j < k, readItemTuple e t.mem j = { readItemTuple e s.mem j with f1 := 0 }
  outside_eq : ∀ off width,
    (off + width ≤ e.itemsBitOff ∨ e.itemsBitOff + k * e.stride ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem

private theorem zeroItemNewCodeLoop_spec {w totalBits len : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hval : ItemBufValid w totalBits len e s)
    (hwf : Memory.WellFormed w s) :
    forRangeSafe zeroItemNewCodeStepProg ReadItemTuplePre w e len s ∧
    Memory.FramedTriple w s (zeroItemNewCodeLoopProg (e, len)) (4 * len)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
        ZeroItemNewCodePost w e len s t := by
  obtain ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hval
  refine forRangeProg_framed (fun k t => ZeroItemNewCodePost w e k s t)
    ⟨rfl, hwf, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t hinv _ => ?_) (fun _ hinv _ => hinv)
  have hval_t : ItemBufValid w totalBits len e t :=
    ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr.trans_eq hinv.frontier_eq.symm⟩
  obtain ⟨hpre, hft⟩ := writeItemNewCode_framedTriple hval_t hk hinv.wf (Nat.two_pow_pos _)
  refine ⟨hpre, hft.mono le_rfl fun _ t' hp => ?_⟩
  refine ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf, fun j hj => ?_, fun off width hd => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact (hp.other_eq j hlt.ne).trans (hinv.items_zeroed j hlt)
    · have hk_eq : readItemTuple e t.mem k = readItemTuple e s.mem k :=
        readItemTuple_congr fun off width hlo _ => by
          rw [hew]
          exact hinv.outside_eq off width (Or.inr hlo)
      rw [heq, hp.self_eq, hk_eq]
  · rw [Nat.succ_mul] at hd
    have h1 := hp.outside_eq off width (by
      dsimp only [itemSlotBitOff]
      omega)
    exact h1.trans (hinv.outside_eq off width (by omega))

/-! ## Section 4: Unified Level-3 DFS Seed Mirroring -/

/-- `readBitsAt` depends only on memory words at or above `sb`. -/
theorem readBitsAt_congr_ge {sb off width w : ℕ} {mem' mem : ℕ → ℕ}
    (heq : ∀ a, sb ≤ a → mem' a = mem a) :
    readBitsAt sb off width w mem' = readBitsAt sb off width w mem :=
  readBitSlice_congr (heq _ (Nat.le_add_right _ _))
    (heq _ ((Nat.le_add_right _ _).trans (Nat.le_succ _)))

/-- At any canonical level `1 ≤ ℓ₀ ≤ depth`, a slot code whose three components are each below
`2 ^ (P.idBits ℓ₀ / 4)` fits strictly inside a `descFieldBits P`-bit field. -/
theorem canonical_packSlotCode_lt {U V n R p_min q_min p_max q_max ℓ₀ ℓ r sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hℓ : ℓ < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hr : r < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hsl : sl < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4)) :
    packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ r sl <
      2 ^ descFieldBits (canonicalSchedule h) := by
  have hid := (canonical_idBits_le_descFieldBits h h1₀ hℓ₀).2
  exact (packSlotCode_lt hℓ hr hsl).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- Bundled canonical pre-forest word-width, descriptor-field, region-order, workspace-positivity,
item-stride fit, pre-forest `ItemBufValid`, and per-level node-count bounds for
`canonicalSchedule h` under `U ≤ 2 ^ w`. -/
structure CanonicalPreForestCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop where
  /-- Machine word width is at least `2`. -/
  two_le_w : 2 ≤ w
  /-- Descriptor field width is positive. -/
  fb_pos : 1 ≤ descFieldBits (canonicalSchedule h)
  /-- Descriptor field width fits in a machine word. -/
  fb_le_w : descFieldBits (canonicalSchedule h) ≤ w
  /-- Pre-forest bitstream offset `forestBitOffOf` fits in a `w`-bit word. -/
  fit_fbo : Fits w (forestBitOffOf (canonicalSchedule h))
  /-- The full `LevelDesc` table ends at or before `waitRegionOffOf`. -/
  desc_le_wait : descBaseOffOf (canonicalSchedule h) +
    ((canonicalSchedule h).depth + 1) * (24 * descFieldBits (canonicalSchedule h)) ≤
    waitRegionOffOf (canonicalSchedule h)
  /-- The alternate-seed region starts at or before `leafSub2BaseOffOf`. -/
  alt_le_l2 : altSeedRegionOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h)
  /-- `leafSub2BaseOffOf` lies strictly before `forestBitOffOf`. -/
  l2_lt_fbo : leafSub2BaseOffOf (canonicalSchedule h) < forestBitOffOf (canonicalSchedule h)
  /-- The full `LevelDesc` table ends at or before `forestBitOffOf`. -/
  desc_le_fbo : descBaseOffOf (canonicalSchedule h) +
    ((canonicalSchedule h).depth + 1) * (24 * descFieldBits (canonicalSchedule h)) ≤
    forestBitOffOf (canonicalSchedule h)
  /-- Maximum subtree-rebuild item capacity is positive. -/
  wm_pos : 1 ≤ workMaxSubtreeItems (canonicalSchedule h)
  /-- Every level's node count fits in a `w`-bit word. -/
  numNodes_fit : ∀ m ≤ (canonicalSchedule h).depth, Fits w ((canonicalSchedule h).numNodes m)
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- The `chooseTab` end offset `elemTabOffOf` precedes `workRadixArrOffOf`. -/
  elem_le_arr : elemTabOffOf (canonicalSchedule h) ≤ workRadixArrOffOf (canonicalSchedule h)
  /-- Staged leaf-header scratch `workTmpHdrOffOf` precedes `workRadixArrOffOf`. -/
  wth_le_arr : workTmpHdrOffOf (canonicalSchedule h) ≤ workRadixArrOffOf (canonicalSchedule h)
  /-- Staged leaf-header scratch `workTmpHdrOffOf` lies strictly before `forestBitOffOf`. -/
  wth_lt_fbo : workTmpHdrOffOf (canonicalSchedule h) < forestBitOffOf (canonicalSchedule h)
  /-- Primary radix-sort array starts at or before `workSubtreeItemsOffOf`. -/
  arr_le_items :
    workRadixArrOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  /-- Bucket-counter workspace starts at or before `forestBitOffOf`. -/
  bc_le_fbo : workBucketCntOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h)
  /-- Packed subtree-item stride `6 * descFieldBits + 1` fits in a `w`-bit word. -/
  fits_stride : Fits w (6 * descFieldBits (canonicalSchedule h) + 1)
  /-- Pre-forest `ItemBufValid` for any `cap ≤ workMaxSubtreeItems P` and stream base `sb` whose
  pre-forest bitstream prefix lies below `s.frontier`. -/
  itemBuf_valid :
    let P := canonicalSchedule h
    ∀ {sb cap : ℕ} {s : Memory.State},
      sb + packedWords (forestBitOffOf P) 1 w ≤ s.frontier →
      cap ≤ workMaxSubtreeItems P →
      ItemBufValid w (forestBitOffOf P) cap
        ⟨w, sb, workSubtreeItemsOffOf P, descFieldBits P, 6 * descFieldBits P + 1⟩ s

/-- Establish `CanonicalPreForestCtx h w` unconditionally from `ValidRegime` and `U ≤ 2 ^ w`. -/
theorem canonical_preForest_ctx {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    CanonicalPreForestCtx h w := by
  let P := canonicalSchedule h
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hw2 : 2 ≤ w := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (show 2 ^ 2 ≤ 2 ^ w by omega)
  obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  obtain ⟨ds, sa, aw, hwa⟩ := seedRegion_le_waitRegion P
  obtain ⟨hat, htc, hrf⟩ := workRadixArr_le_forest P
  have r := canonical_region_order h
  have hfbo_fit : Fits w (forestBitOffOf P) := hfbo_lt.trans_le hU
  have hdw := ds.trans (sa.trans aw)
  have hwl2 := r.w_m.trans (r.m_s3.trans r.s3_l2)
  have hwth_fbo : workTmpHdrOffOf P < forestBitOffOf P := (Nat.le_add_right _ _).trans_lt r.wth_fbo
  have hl2 := (r.l2_lsh.trans r.lsh_lt_wth.le).trans_lt hwth_fbo
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hwm : 1 ≤ workMaxSubtreeItems P :=
    ((P.nLow_pos h1d).trans (P.nLow_le_nHigh 1)).trans (nHigh_le_workMax P le_rfl h1d)
  have hbc : workBucketCntOffOf P ≤ forestBitOffOf P := (Nat.le_add_right _ _).trans hrf
  have hel_desc : elemTabOffOf P ≤ descBaseOffOf P :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  exact ⟨hw2, hfb_pos, hfb_w, hfbo_fit, hdw, r.alt_w.trans hwl2, hl2,
    hdw.trans (hwl2.trans hl2.le), hwm,
    fun m hm => ((P.numNodes_le_cap hm).trans_eq (canonicalSchedule_cap h)).trans_lt (by omega),
    lt_of_lt_of_le Nat.zero_lt_two hw2,
    hel_desc.trans ((Nat.le_add_right _ _).trans (hdw.trans hwa)),
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), hwth_fbo,
    hat.trans (htc.trans (Nat.le_add_right _ _)), hbc,
    (((Nat.le_mul_of_pos_left _ hwm).trans (Nat.le_add_left _ _)).trans
      ((workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P le_rfl).trans hbc)).trans_lt hfbo_fit,
    fun hfr hcap => ⟨rfl, hfb_pos, hfb_w, rfl,
      (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hcap).trans hbc, hfbo_fit, hfr⟩⟩

/-- Copy node `(a.level, a.node)`'s `nodeHashSeedBits`-bit hash seed from its primary
`seedBaseOff` slot into its mirrored slot at the start of its `sub3` node entry when
`3 ≤ a.level`, and return `()` immediately when `a.level < 3` (`35`-word input, `cost ≤ 54`).
Branches on `a.level < a.env.ls.depth` so inner nodes use `tableCap * (idBits + 4)` and leaves use
`a.env.ls.subBits` without evaluating the inner-table stride at the leaf level. -/
def mirrorSub3SeedGenProg (a : MirrorSub3Args) : Memory.Prog Unit :=
  if a.level < 3 then
    pure ()
  else do
    let dℓ ← readLevelDescGenProg
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, a.env.ip.w, a.level⟩
    let sBits := dℓ.nodeHashSeedBits
    let seedWord ← readBitsAtGenProg
      ⟨a.env.ip.streamBase, dℓ.seedBaseOff + a.node * sBits, sBits, a.env.ip.w⟩
    let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
    let rowOff := a.env.ls.sub3BaseOff + (a.node >>> cb3) * a.env.ls.sub3TotalBits + dℓ.sub3RelOff
    let vRel := a.node &&& ((1 <<< cb3) - 1)
    if a.level < a.env.ls.depth then
      writeBitsAtGenProg (⟨a.env.ip.streamBase,
        rowOff + vRel * (sBits + dℓ.tableCap * (dℓ.idBits + 4)), sBits, a.env.ip.w⟩, seedWord)
    else
      writeBitsAtGenProg (⟨a.env.ip.streamBase,
        rowOff + vRel * (sBits + a.env.ls.subBits), sBits, a.env.ip.w⟩, seedWord)

private abbrev seedTailBits (a : MirrorSub3Args) (dℓ : LevelDesc) : ℕ :=
  if a.level < a.env.ls.depth then dℓ.tableCap * (dℓ.idBits + 4) else a.env.ls.subBits

private abbrev seedDstOf (a : MirrorSub3Args) (dℓ : LevelDesc) : ℕ :=
  let cb3 := dℓ.cumBranchBits - a.env.ls.cumBranchBits3
  a.env.ls.sub3BaseOff + (a.node / 2 ^ cb3) * a.env.ls.sub3TotalBits + dℓ.sub3RelOff +
    (a.node % 2 ^ cb3) * (dℓ.nodeHashSeedBits + seedTailBits a dℓ)

private structure MirrorSub3SeedPreBody (w : ℕ) (a : MirrorSub3Args) (s : Memory.State) : Prop where
  two_le_w : 2 ≤ w
  level_le_depth : a.level ≤ a.env.ls.depth
  active : 3 ≤ a.level →
    let loc : LevelDescLoc :=
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, a.env.ip.w, a.level⟩
    let dℓ := readLevelDescPure loc s.mem
    let sBits := dℓ.nodeHashSeedBits
    let srcOff := dℓ.seedBaseOff + a.node * sBits
    let dstOff := seedDstOf a dℓ
    LevelDescAccessPre w loc s ∧
    (a.level < a.env.ls.depth → Fits w (dℓ.idBits + 4)) ∧
    Fits w (sBits + seedTailBits a dℓ) ∧
    a.env.ls.cumBranchBits3 ≤ dℓ.cumBranchBits ∧
    dℓ.cumBranchBits - a.env.ls.cumBranchBits3 < w ∧
    Fits w srcOff ∧
    Fits w dstOff ∧
    BitAccessPre w ⟨a.env.ip.streamBase, srcOff, sBits, a.env.ip.w⟩ s ∧
    BitAccessPre w ⟨a.env.ip.streamBase, dstOff, sBits, a.env.ip.w⟩ s

/-- Safety domain for `mirrorSub3SeedGenProg` (enforcing `2 ≤ w` and `a.level ≤ a.env.ls.depth`),
discharged by `mirrorSub3Seed_raw_spec`. -/
def MirrorSub3SeedPre (w : ℕ) (a : MirrorSub3Args) (s : Memory.State) : Prop :=
  MirrorSub3SeedPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`mirrorSub3SeedGenProg`. -/
theorem realizes_mirrorSub3SeedGen :
    Realizes .exact mirrorSub3SeedGenProg WordEncoding.encode WordEncoding.encode
      MirrorSub3SeedPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    obtain ⟨hw2, _, hact⟩ := h
    have h3_lt : 3 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw2)
    first
    | wram_omega
    | (obtain ⟨hrd_p, hib_f, hsn_f, hcb_le, hcb_w, hsrc_f, hdst_f, hr_p, hw_p⟩ :=
         hact (by omega)
       obtain ⟨hrd_st, _, hrd_res⟩ := readLevelDesc_state_and_cost
         ⟨d.env.ip.streamBase, d.env.ip.descBaseOff, d.env.ip.descFieldBits,
           d.env.ip.w, d.level⟩ s
       try rw [clientState_readBitsAtGenProg]
       try rw [hrd_st]
       try rw [hrd_res]
       try rw [Nat.one_shiftLeft]
       try rw [Nat.shiftRight_eq_div_pow]
       try rw [Nat.and_two_pow_sub_one_eq_mod]
       first
       | exact hrd_p
       | exact hr_p
       | exact hcb_le
       | exact Nat.one_le_two_pow
       | exact Nat.pow_lt_pow_right Nat.one_lt_two hcb_w
       | (dsimp only [seedDstOf, seedTailBits] at hsn_f hdst_f hw_p
          split_ifs at hsn_f hdst_f hw_p <;> first
          | exact hw_p
          | exact hib_f (by omega)
          | wram_omega))

/-- Postcondition of `mirrorSub3Seed_raw_spec` after running `mirrorSub3SeedGenProg` on node
`(ℓ, u)` (`ℓ ≤ P.depth`) from state `s`. -/
structure MirrorSub3SeedPost (P : TreeSchedule) (w sb ℓ u : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- When `3 ≤ ℓ`, the mirrored seed slice lies inside
  `[sub3BaseOffOf P, leafSub2BaseOffOf P)`. -/
  dst_bounds : 3 ≤ ℓ →
    let cb := cumBranchFrom P 3 ℓ
    let dst := sub3NodeOff P (u / 2 ^ cb) ℓ (u % 2 ^ cb)
    sub3BaseOffOf P ≤ dst ∧ dst + P.nodeHashSeedBits ℓ ≤ leafSub2BaseOffOf P
  /-- When `3 ≤ ℓ`, the mirrored `P.nodeHashSeedBits ℓ`-bit slice in `t.mem` equals the primary
  hash seed read from `s.mem`. -/
  copied : 3 ≤ ℓ →
    let cb := cumBranchFrom P 3 ℓ
    let dst := sub3NodeOff P (u / 2 ^ cb) ℓ (u % 2 ^ cb)
    readBitsAt sb dst (P.nodeHashSeedBits ℓ) w t.mem =
      readBitsAt sb (seedBaseOffOf P ℓ + u * P.nodeHashSeedBits ℓ) (P.nodeHashSeedBits ℓ) w s.mem
  /-- Every bitstream slice is unchanged from `s.mem` when `ℓ < 3`, or when it is disjoint from
  the mirrored seed slice. -/
  outside_eq : ∀ off width,
    let cb := cumBranchFrom P 3 ℓ
    let dst := sub3NodeOff P (u / 2 ^ cb) ℓ (u % 2 ^ cb)
    (ℓ < 3 ∨ off + width ≤ dst ∨ dst + P.nodeHashSeedBits ℓ ≤ off) →
    readBitsAt sb off width w t.mem = readBitsAt sb off width w s.mem

private theorem mirrorSub3Seed_exec_ge3 {w totalBits : ℕ} {a : MirrorSub3Args}
    {dℓ : LevelDesc} {s : Memory.State}
    (h3 : 3 ≤ a.level) (hw_eq : a.env.ip.w = w) (hfb_pos : 0 < a.env.ip.descFieldBits)
    (hbd : a.env.ip.descBaseOff + (a.level + 1) * (24 * a.env.ip.descFieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hwf : Memory.WellFormed w s)
    (hfr : a.env.ip.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hdesc : readLevelDescPure
      ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, w, a.level⟩
      s.mem = dℓ)
    (hs_w : dℓ.nodeHashSeedBits ≤ w)
    (hsrc : dℓ.seedBaseOff + a.node * dℓ.nodeHashSeedBits < totalBits)
    (hdst : seedDstOf a dℓ < totalBits) :
    let sb := a.env.ip.streamBase
    let sBits := dℓ.nodeHashSeedBits
    let dst := seedDstOf a dℓ
    Memory.FramedTriple w s (mirrorSub3SeedGenProg a) 54
      (Set.Ico sb (sb + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readBitsAt sb dst sBits w t.mem =
        readBitsAt sb (dℓ.seedBaseOff + a.node * sBits) sBits w s.mem ∧
      ∀ off width, (off + width ≤ dst ∨ dst + sBits ≤ off) →
        readBitsAt sb off width w t.mem = readBitsAt sb off width w s.mem := by
  intro sb sBits dst
  dsimp only [mirrorSub3SeedGenProg]
  rw [ite_eq_right (Nat.not_lt.mpr h3), hw_eq]
  refine (readLevelDesc_framedTriple
    (loc := ⟨a.env.ip.streamBase, a.env.ip.descBaseOff, a.env.ip.descFieldBits, w, a.level⟩)
    rfl hfb_pos hbd hw_pos hfr).call_eq (c₂ := 6) (Set.empty_subset _) ?_
  rw [hdesc]
  dsimp only
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos sb
    (dℓ.seedBaseOff + a.node * sBits) sBits hsrc hfr ?_
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  dsimp only [dst, seedDstOf, seedTailBits] at hdst ⊢
  split_ifs at hdst ⊢ <;>
    exact (writeBitsAtGenProg_framedTriple (a := ⟨sb, _, sBits, w⟩)
      rfl hs_w hdst hwf hfr).mono le_rfl fun _ t ht => by
        subst ht
        exact ⟨rfl, hwf.writeBitsAt hs_w _,
          readBitsAt_writeBitsAt_self _ _ _ _ _ (readBitsAt_lt _ _ _ _ _),
          fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm _ _⟩

/-- Raw canonical specification for `mirrorSub3SeedGenProg` on any node `(ℓ, u)` (`ℓ ≤ depth`,
covering both inner and leaf levels, with `ℓ < 3` a no-op), without `TreeMemRep` or
`ClmulTabRep`. -/
theorem mirrorSub3Seed_raw_spec
    {U V n R p_min q_min p_max q_max w base ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hdesc : 3 ≤ ℓ →
      readLevelDescPure
        ⟨(canonicalTreeLayout h w base).mm.streamBase,
          (canonicalTreeLayout h w base).dfs.descBaseOff,
          (canonicalTreeLayout h w base).dfs.descFieldBits, w, ℓ⟩ s.mem =
        mkCanonicalLevelDesc (canonicalSchedule h)
          (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : MirrorSub3Args := ⟨nodeSubEnvOf tl, ℓ, u.val⟩
    MirrorSub3SeedPre w arg s ∧
    Memory.FramedTriple w s (mirrorSub3SeedGenProg arg) 54
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => MirrorSub3SeedPost P w tl.mm.streamBase ℓ u.val s t := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h hU
  by_cases hlt3 : ℓ < 3
  · have hno {α : Prop} (h3 : 3 ≤ ℓ) : α := absurd h3 (Nat.not_le.mpr hlt3)
    refine ⟨⟨hctx.two_le_w, hℓ, hno⟩, ?_⟩
    rw [mirrorSub3SeedGenProg, ite_eq_left (show arg.level < 3 from hlt3)]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, hno, hno, fun _ _ _ => rfl⟩
  · have h3 : 3 ≤ ℓ := Nat.le_of_not_lt hlt3
    have h1 : 1 ≤ ℓ := by omega
    obtain ⟨hdesc_bd, hdesc_pre⟩ := levelDesc_access_of_le (wordBits := w) rfl
      hctx.fb_pos hctx.fb_le_w hctx.desc_le_fbo hctx.fit_fbo hfr hℓ
    obtain ⟨htot_w, hid3_w⟩ := canonical_sub3_width_bounds h hU (h3.trans hℓ)
    let cb := cumBranchFrom P 3 ℓ
    let dst := sub3NodeOff P (u.val / 2 ^ cb) ℓ (u.val % 2 ^ cb)
    obtain ⟨hsn_tot, hdst_lo, hdst_end⟩ := sub3_node_bounds P h3 hℓ u
    have hs_sn : P.nodeHashSeedBits ℓ ≤ sub3NodeBits P (leafSubBitsOf P) ℓ := Nat.le_add_right _ _
    have hsn_w : sub3NodeBits P (leafSubBitsOf P) ℓ ≤ w := hsn_tot.trans htot_w
    have hs_w : P.nodeHashSeedBits ℓ ≤ w := hs_sn.trans hsn_w
    have hdst_hi : dst + P.nodeHashSeedBits ℓ ≤ leafSub2BaseOffOf P :=
      (Nat.add_le_add_left hs_sn _).trans hdst_end
    have hdst_lt := ((Nat.le_add_right _ _).trans hdst_hi).trans_lt hctx.l2_lt_fbo
    have hsrc_lt := ((Nat.le_add_right _ _).trans
      ((seedBaseOffOf_add_nodeHashSeedBits_le P hℓ u.isLt).1.trans hctx.alt_le_l2)).trans_lt
      hctx.l2_lt_fbo
    have hcb_w : P.cumBranchBits ℓ - P.cumBranchBits 3 < w := (Nat.sub_le _ _).trans_lt
      ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hctx.numNodes_fit ℓ hℓ))
    have hid_w := (Nat.add_le_add_right (idBits_anti_of_le P (by decide) h3 hℓ) 4).trans hid3_w
    let dℓ := mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ
    have hsn_eq : dℓ.nodeHashSeedBits + seedTailBits arg dℓ =
        sub3NodeBits P (leafSubBitsOf P) ℓ :=
      congrArg (fun t => P.nodeHashSeedBits ℓ + if ℓ < P.depth then t else leafSubBitsOf P)
        (congrArg₂ (fun c i => c * (i + 4)) (ite_eq_left h1 : dℓ.tableCap = P.tableCap ℓ)
          (ite_eq_left h1 : dℓ.idBits = P.idBits ℓ))
    have hdst_eq : seedDstOf arg dℓ = dst :=
      congrArg₂ (fun rel sn => sub3BaseOffOf P + (u.val / 2 ^ cb) *
          sub3TotalBits P (leafSubBitsOf P) + rel + (u.val % 2 ^ cb) * sn)
        (ite_eq_left h3 : dℓ.sub3RelOff = sub3RelOff P (leafSubBitsOf P) ℓ) hsn_eq
    have hd : readLevelDescPure ⟨arg.env.ip.streamBase, arg.env.ip.descBaseOff,
        arg.env.ip.descFieldBits, arg.env.ip.w, arg.level⟩ s.mem = dℓ := hdesc h3
    refine ⟨⟨hctx.two_le_w, hℓ, fun _ => ?_⟩, ?_⟩
    · dsimp only
      rw [hd, hdst_eq, hsn_eq]
      exact ⟨hdesc_pre, fun _ => lt_of_eq_of_lt
          (congrArg (· + 4) (ite_eq_left h1 : dℓ.idBits = P.idBits ℓ))
          (hid_w.trans_lt Nat.lt_two_pow_self),
        hsn_w.trans_lt Nat.lt_two_pow_self, P.cumBranchBits_mono h3, hcb_w,
        hsrc_lt.trans hctx.fit_fbo, hdst_lt.trans hctx.fit_fbo,
        ⟨forestBitOffOf P, rfl, hctx.w_pos, hs_w, hsrc_lt, hfr⟩,
        ⟨forestBitOffOf P, rfl, hctx.w_pos, hs_w, hdst_lt, hfr⟩⟩
    · refine (mirrorSub3Seed_exec_ge3 (w := w) (a := arg) (dℓ := dℓ) h3 rfl hctx.fb_pos hdesc_bd
        hctx.w_pos hwf hfr (hdesc h3) hs_w hsrc_lt (lt_of_eq_of_lt hdst_eq hdst_lt)).mono le_rfl
        fun _ _ ⟨hfr', hwf', hcp, hout⟩ => ?_
      rw [hdst_eq] at hcp hout
      exact ⟨hfr', hwf', fun _ => ⟨hdst_lo, hdst_hi⟩, fun _ => hcp,
        fun o wd hd' => hout o wd (hd'.resolve_left hlt3)⟩

/-! ## Section 5: Canonical SWAR Widths, Waiting-List Range Clear, and Pass 1a -/

/-- Bundled SWAR lane-width and count-width bounds at level `ℓ` of schedule `P` in word width `w`.
-/
structure CanonicalSwarWidths (P : TreeSchedule) (w ℓ : ℕ) : Prop where
  /-- Double waiting-list key-lane span fits in `w` bits. -/
  two_wait_keys_le_w : 2 * (P.waitCap ℓ + 1) * (P.idBits ℓ + 4) ≤ w
  /-- Waiting-list parent-ID lane span plus one spare lane fits in `w` bits. -/
  wait_vals_le_w : (P.waitCap ℓ + 1) * P.idBits (ℓ - 1) ≤ w
  /-- Waiting-list count field width fits in `w` bits. -/
  wait_cnt_le_w : Nat.clog 2 (P.waitCap ℓ + 1) ≤ w
  /-- Double storage-table key-lane span fits in `w` bits. -/
  two_table_keys_le_w : 2 * (P.tableCap ℓ + 1) * (P.idBits ℓ + 4) ≤ w

private theorem canonical_idBits1_and_nFloor2_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let t := Nat.log 2 (Nat.log 2 n)
    P.idBits 1 ≤ 72 * t + 80 ∧ 2 * (P.nFloor 2 + 1) * (72 * t + 84) ≤ Nat.log 2 n := by
  intro P t
  let L := Nat.log 2 n
  let r := redundancyRatio n R
  let k := treeDepth U r
  have hL4 : 4 ≤ L := h.four_le_log
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hL_lt : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hlogU : Nat.log 2 U ≤ 2 ^ (2 * t + 2) :=
    h.log_univ_le_sq_log.trans ((Nat.pow_le_pow_left hL_lt.le 2).trans_eq
      (by rw [← Nat.pow_mul, show (t + 1) * 2 = 2 * t + 2 by omega]))
  have h2k : 2 ≤ k := two_le_treeDepth U r
  have h1k : 1 ≤ k := Nat.le_of_succ_le h2k
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  obtain ⟨hlo1, hhi1⟩ := targetSize_le_nFloor_and_lt (hT_pos 1 h1k) (hT_le 1 h1k)
  have hnf1_pos : 1 ≤ nFloor n U r k 1 := (hT_pos 1 h1k).trans hlo1
  rw [targetSize_eq_levelScale_pow le_rfl, levelScale, ite_eq_left (by omega : 1 < k)] at hhi1
  change nFloor n U r k 1 < 2 * (Nat.log 2 U) ^ 9 at hhi1
  have hpow1 : 2 * nFloor n U r k 1 ≤ 2 ^ (18 * t + 20) := calc
    2 * nFloor n U r k 1 ≤ 2 ^ 2 * (Nat.log 2 U) ^ 9 := by omega
    _ ≤ 2 ^ 2 * (2 ^ (2 * t + 2)) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogU 9)
    _ = 2 ^ (18 * t + 20) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, show 2 + (2 * t + 2) * 9 = 18 * t + 20 by omega]
  have hid1 : P.idBits 1 ≤ 72 * t + 80 := by
    change (canonicalSchedule h).idBits 1 ≤ 72 * t + 80
    rw [canonicalSchedule_idBits_eq h 1, idBits, max_eq_left hnf1_pos]
    exact (Nat.mul_le_mul_left 4 (Nat.clog_le_of_le_pow hpow1)).trans (by omega)
  let s := t / 10
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 30 ≤ s by omega)
  have hbig : 2 * (72 * t + 84) ≤ 2 ^ (18 + d) := calc
    2 * (72 * t + 84) ≤ 2 ^ 18 * (d + 1) := by omega
    _ ≤ 2 ^ 18 * 2 ^ d := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt d.lt_two_pow_self)
    _ = 2 ^ (18 + d) := (Nat.pow_add 2 18 d).symm
  have hls2 : levelScale U r k 2 ≤ 2 ^ (s + 1) := by
    dsimp only [levelScale]
    split_ifs
    · have hit : Nat.iterLog 2 U ≤ 2 * t + 2 :=
        (Nat.log_mono_right hlogU).trans_eq (Nat.log_pow Nat.one_lt_two _)
      exact (show Nat.iterLog 2 U ≤ 2 * (72 * t + 84) by omega).trans
        (hbig.trans (Nat.pow_le_pow_right Nat.two_pos (show 18 + d ≤ s + 1 by omega)))
    · obtain ⟨_, _, hr10⟩ := h.redundancyRatio_bounds
      refine (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp ?_
      exact (hr10.trans hL_lt.le).trans ((Nat.pow_le_pow_right Nat.two_pos
        (show t + 1 ≤ (s + 1) * 10 by omega)).trans_eq (Nat.pow_mul 2 (s + 1) 10))
  have hhi2 := (targetSize_le_nFloor_and_lt (hT_pos 2 h2k) (hT_le 2 h2k)).2
  rw [targetSize_eq_levelScale_pow (by decide : 1 ≤ 2)] at hhi2
  have hnf2_lt : P.nFloor 2 < 2 ^ (9 * s + 10) := calc
    P.nFloor 2 < 2 * (levelScale U r k 2) ^ 9 :=
      lt_of_eq_of_lt (canonicalSchedule_nFloor_eq h 2) hhi2
    _ ≤ 2 * (2 ^ (s + 1)) ^ 9 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hls2 9)
    _ = 2 ^ (9 * s + 10) := by
      rw [← Nat.pow_mul, ← Nat.pow_succ', show ((s + 1) * 9).succ = 9 * s + 10 by omega]
  refine ⟨hid1, ?_⟩
  calc 2 * (P.nFloor 2 + 1) * (72 * t + 84)
      = (P.nFloor 2 + 1) * (2 * (72 * t + 84)) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
    _ ≤ 2 ^ (9 * s + 10) * 2 ^ (18 + d) := Nat.mul_le_mul hnf2_lt hbig
    _ = 2 ^ (9 * s + 10 + (18 + d)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by omega)
    _ ≤ L := Nat.pow_log_le_self 2 (by omega)

/-- Unconditional SWAR lane-width and count-width bounds for `canonicalSchedule h` across every
level `2 ≤ ℓ ≤ depth` under `U ≤ 2 ^ w`. -/
theorem canonical_swar_width_bounds {U V n R p_min q_min p_max q_max w ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    CanonicalSwarWidths (canonicalSchedule h) w ℓ := by
  let P := canonicalSchedule h
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL_w : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
  obtain ⟨hid1, hmain⟩ := canonical_idBits1_and_nFloor2_le h
  have hmain_w := hmain.trans hL_w
  have hid_cur := (idBits_anti_of_le P le_rfl (by omega) hℓ).trans hid1
  have hid_prev := (idBits_anti_of_le P le_rfl (by omega : 1 ≤ ℓ - 1)
    ((Nat.sub_le ℓ 1).trans hℓ)).trans hid1
  have hnf_le : P.nFloor ℓ ≤ P.nFloor 2 := P.nFloor_antitone h2 hℓ
  have hwc_le : P.waitCap ℓ ≤ P.nFloor 2 :=
    (canonicalSchedule_two_mul_delta_le_nFloor h hℓ).trans hnf_le
  have hnl_le : P.nLow ℓ ≤ P.nFloor ℓ :=
    (ite_eq_right (by omega : ℓ ≠ 0) : P.nLow ℓ = P.nFloor ℓ - P.delta ℓ).le.trans (Nat.sub_le _ _)
  have htc_le : P.tableCap ℓ ≤ P.nFloor 2 :=
    (P.tableCap_le_nLow h2 hℓ).trans (hnl_le.trans hnf_le)
  have hwc1_w : P.waitCap ℓ + 1 ≤ w :=
    (show P.waitCap ℓ + 1 ≤ 2 * (P.nFloor 2 + 1) * 1 by omega).trans
      ((Nat.mul_le_mul_left _ (show 1 ≤ 72 * Nat.log 2 (Nat.log 2 n) + 84 by omega)).trans hmain_w)
  exact ⟨(Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hwc_le 1))
      (Nat.add_le_add_right hid_cur 4)).trans hmain_w,
    (Nat.mul_le_mul ((Nat.add_le_add_right hwc_le 1).trans (Nat.le_mul_of_pos_left _ Nat.two_pos))
      (hid_prev.trans (Nat.le_add_right _ 4))).trans hmain_w,
    Nat.clog_le_of_le_pow (hwc1_w.trans Nat.lt_two_pow_self.le),
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right htc_le 1))
      (Nat.add_le_add_right hid_cur 4)).trans hmain_w⟩

/-- Seven-word loop environment for `clearWaitRangeLoopProg`. -/
structure ClearWaitRangeEnv where
  /-- Five-word waiting-list environment parameters (`waitParamsOf tl`). -/
  wp : WaitEnvParams
  /-- Target level `ℓ` (`2 ≤ ℓ ≤ depth`). -/
  level : ℕ
  /-- First node index `baseU` in the cleared range `[baseU, baseU + cnt)`. -/
  baseU : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `ClearWaitRangeEnv`. -/
word_enc_structure encClearWaitRangeEnv : ClearWaitRangeEnv where
  wp : encWaitEnvParams, level : wordWords, baseU : wordWords

instance : WordEncoding ClearWaitRangeEnv := ⟨7, encClearWaitRangeEnv⟩

private def clearWaitRangeStepProg : ClearWaitRangeEnv × ℕ → Memory.Prog Unit
  | (e, r) => do
    let we ← buildNodeWaitEnvGenProg ((e.wp, e.level), e.baseU + r)
    waitClearGenProg we

private def ClearWaitRangeStepPre (w : ℕ) : ClearWaitRangeEnv × ℕ → Memory.State → Prop
  | (e, r), s =>
    Fits w (e.baseU + r) ∧
    BuildNodeWaitEnvPre w ((e.wp, e.level), e.baseU + r) s ∧
    WaitClearPre w
      ((Memory.spec 0).clientResult s (buildNodeWaitEnvGenProg ((e.wp, e.level), e.baseU + r))) s

private theorem realizes_clearWaitRangeStep :
    Realizes .exact clearWaitRangeStepProg WordEncoding.encode WordEncoding.encode
      ClearWaitRangeStepPre (fun _ _ => 0) := by
  realize [realizes_buildNodeWaitEnvGen, realizes_waitClearGen]
  all_goals
    rcases d with ⟨e, r⟩
    obtain ⟨hfit_u, hbw_pre, hwc_pre⟩ := h
    obtain ⟨hbw_st, _, _⟩ := buildNodeWaitEnv_state_and_cost e.wp e.level (e.baseU + r) s
    try rw [hbw_st]
    first
    | exact hfit_u
    | exact hbw_pre
    | exact hwc_pre

/-- Clear the waiting lists of nodes `e.baseU, …, e.baseU + cnt - 1` at level `e.level`
(`156 * cnt` memory calls). -/
def clearWaitRangeLoopProg : ClearWaitRangeEnv × ℕ → Memory.Prog Unit
  | (e, cnt) => forRangeProg clearWaitRangeStepProg e cnt

/-- Safety domain for `clearWaitRangeLoopProg`, discharged by `clearWaitRange_raw_spec`. -/
def ClearWaitRangePre (w : ℕ) : ClearWaitRangeEnv × ℕ → Memory.State → Prop
  | (e, cnt), s => forRangeSafe clearWaitRangeStepProg ClearWaitRangeStepPre w e cnt s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`clearWaitRangeLoopProg`. -/
theorem realizes_clearWaitRangeLoop :
    Realizes .exact clearWaitRangeLoopProg WordEncoding.encode WordEncoding.encode
      ClearWaitRangePre (fun _ _ => 0) :=
  realizes_forRangeProg realizes_clearWaitRangeStep fun ⟨e, r⟩ t => by
    obtain ⟨_, hcost, _⟩ := buildNodeWaitEnv_state_and_cost e.wp e.level (e.baseU + r) t
    dsimp only [clearWaitRangeStepProg]
    rw [memoryCost_bind', hcost]
    omega

/-- Postcondition of `clearWaitRange_raw_spec` after clearing waiting lists
`[baseU, baseU + cnt)` at level `ℓ`. -/
structure ClearWaitRangePost (P : TreeSchedule) (w sb ℓ baseU cnt : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Every waiting list at `(ℓ, baseU + r)` for `r < cnt` encodes `WaitingList.empty`. -/
  cleared : ∀ r < cnt,
    let we := nodeWaitEnv P w sb ℓ (baseU + r)
    WaitingListRep we (WaitingList.empty we.idCurBits we.idPrevBits we.cap) t.mem
  /-- Every bitstream slice disjoint from the contiguous cleared waiting-list range is unchanged
  from `s.mem`. -/
  outside_eq : ∀ off width,
    (off + width ≤ waitBaseOffOf P ℓ + baseU * nodeWaitSliceBits P ℓ ∨
      waitBaseOffOf P ℓ + (baseU + cnt) * nodeWaitSliceBits P ℓ ≤ off) →
    readBitsAt sb off width w t.mem = readBitsAt sb off width w s.mem

/-- Raw canonical specification for `clearWaitRangeLoopProg` clearing `[baseU, baseU + cnt)` at
level `2 ≤ ℓ ≤ depth` in `≤ 156 * cnt` memory operations, without `TreeMemRep` or
`ClmulTabRep`. -/
theorem clearWaitRange_raw_spec
    {U V n R p_min q_min p_max q_max w base ℓ baseU cnt : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hcnt : baseU + cnt ≤ (canonicalSchedule h).numNodes ℓ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env : ClearWaitRangeEnv := ⟨waitParamsOf tl, ℓ, baseU⟩
    ClearWaitRangePre w (env, cnt) s ∧
    Memory.FramedTriple w s (clearWaitRangeLoopProg (env, cnt)) (156 * cnt)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => ClearWaitRangePost P w tl.mm.streamBase ℓ baseU cnt s t := by
  intro P tl env
  change ℓ ≤ P.depth at hℓ
  change baseU + cnt ≤ P.numNodes ℓ at hcnt
  have hctx := canonical_preForest_ctx h hU
  have hsw := canonical_swar_width_bounds h hU h2 hℓ
  have hk1_w : (P.waitCap ℓ + 1) * (P.idBits ℓ + 4) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans hsw.two_wait_keys_le_w
  have hip_pos : 1 ≤ P.idBits (ℓ - 1) :=
    (P.branchBits_pos (ℓ - 1) (by omega)).trans
      ((Nat.le_add_right _ _).trans (P.idBits_step_le (ℓ - 1) (by omega) (by omega)))
  have hcap_cnt : P.waitCap ℓ < 2 ^ Nat.clog 2 (P.waitCap ℓ + 1) :=
    Nat.le_pow_clog Nat.one_lt_two (P.waitCap ℓ + 1)
  have hdesc_lo : tl.dfs.descBaseOff + (P.depth + 1) * (24 * tl.dfs.descFieldBits) ≤
      waitBaseOffOf P ℓ + baseU * nodeWaitSliceBits P ℓ :=
    hctx.desc_le_wait.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine forRangeProg_framed (fun k t => ClearWaitRangePost P w tl.mm.streamBase ℓ baseU k s t)
    ⟨rfl, hwf, fun _ hr => absurd hr (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t hinv _ => ?_) (fun _ hinv _ => hinv)
  have hu_lt : baseU + k < P.numNodes ℓ := by omega
  have hfr_t := hfr.trans_eq hinv.frontier_eq.symm
  have hdesc_t := hdesc.congr fun off _ hhi => hinv.outside_eq off _ (Or.inl (hhi.trans hdesc_lo))
  obtain ⟨hbw_pre, hbw_ft, hwbd⟩ :=
    buildNodeWaitEnv_raw_spec hU hfr_t hdesc_t h2 hℓ ⟨baseU + k, hu_lt⟩
  obtain ⟨_, _, _, hbw_res, _⟩ := framedTriple_iff_realization.mp hbw_ft
  have hbd_fbo := hwbd.trans hctx.wth_lt_fbo
  have hwc_ft := Memory.FramedTriple.wellFormed hinv.wf
    (waitClear_framedTriple (w := w) (e := nodeWaitEnv P w tl.mm.streamBase ℓ (baseU + k))
      rfl hinv.wf hcap_cnt hip_pos hsw.wait_cnt_le_w hsw.two_wait_keys_le_w hsw.wait_vals_le_w
      hbd_fbo hfr_t)
  refine ⟨⟨hu_lt.trans (hctx.numNodes_fit ℓ hℓ), hbw_pre, ?_⟩, ?_⟩
  · dsimp only [env]
    rw [hbw_res]
    exact ⟨forestBitOffOf P, rfl, hsw.wait_cnt_le_w, hk1_w, hsw.wait_vals_le_w,
      hbd_fbo, hctx.fit_fbo, hfr_t⟩
  · dsimp only [clearWaitRangeStepProg, env]
    refine hbw_ft.call_eq (c₂ := 12) (Set.empty_subset _) ?_
    refine hwc_ft.mono le_rfl fun _ t' ⟨⟨hfr', hrep', hout'⟩, hwf'⟩ => ?_
    change ∀ off width,
      (off + width ≤ waitBaseOffOf P ℓ + (baseU + k) * nodeWaitSliceBits P ℓ ∨
        waitBaseOffOf P ℓ + (baseU + k) * nodeWaitSliceBits P ℓ + nodeWaitSliceBits P ℓ ≤ off) →
      readBitsAt tl.mm.streamBase off width w t'.mem =
        readBitsAt tl.mm.streamBase off width w t.mem at hout'
    refine ⟨hfr'.trans hinv.frontier_eq, hwf', fun r hr => ?_, fun off width hd => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · refine (hinv.cleared r hlt).congr fun off width _ hhi => ?_
        change off + width ≤ waitBaseOffOf P ℓ + (baseU + r) * nodeWaitSliceBits P ℓ +
          nodeWaitSliceBits P ℓ at hhi
        exact hout' off width (Or.inl (by stride_omega))
      · exact hrep'
    · rw [← Nat.add_assoc, Nat.succ_mul] at hd
      have hlo_k := Nat.mul_le_mul_right (nodeWaitSliceBits P ℓ) (Nat.le_add_right baseU k)
      exact (hout' off width (by omega)).trans (hinv.outside_eq off width (by omega))

/-- Compact `10`-word argument record for `pass1InitLeafWaitProg`. -/
structure Pass1InitLeafWaitArgs where
  /-- Five-word waiting-list environment parameters (`waitParamsOf tl`). -/
  wp : WaitEnvParams
  /-- Starting bit offset of the packed subtree-item scratch buffer. -/
  itemsOff : ℕ
  /-- Cumulative branching bits `P.cumBranchBits P.depth` at the leaf level. -/
  cbbDepth : ℕ
  /-- Root level `ℓ₀ ≤ depth` of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Root node index `u₀ < P.numNodes ℓ₀` of the rebuilt subtree. -/
  subRoot : ℕ
  /-- Number of packed item records in the buffer (`len ≤ workMaxSubtreeItems P`). -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `Pass1InitLeafWaitArgs`. -/
word_enc_structure encPass1InitLeafWaitArgs : Pass1InitLeafWaitArgs where
  wp : encWaitEnvParams, itemsOff : wordWords, cbbDepth : wordWords,
  lvl0 : wordWords, subRoot : wordWords, len : wordWords

instance : WordEncoding Pass1InitLeafWaitArgs := ⟨10, encPass1InitLeafWaitArgs⟩

/-- Pass-1a subtree-rebuild initialization: zero field `f1` (`newCode`) across the first `a.len`
packed item records at `a.itemsOff`, read `cumBranchBits a.lvl0`, and clear all leaf waiting lists
in subtree `(a.lvl0, a.subRoot)` (`4 * len + 156 * cntLeaf + 48` memory calls). -/
def pass1InitLeafWaitProg (a : Pass1InitLeafWaitArgs) : Memory.Prog Unit := do
  let buf : ItemBufEnv :=
    ⟨a.wp.w, a.wp.streamBase, a.itemsOff, a.wp.descFieldBits, 6 * a.wp.descFieldBits + 1⟩
  zeroItemNewCodeLoopProg (buf, a.len)
  let r0 ← readDescCbbCapProg
    ⟨a.wp.streamBase, a.wp.descBaseOff, a.wp.descFieldBits, a.wp.w, a.lvl0⟩
  let cbD := a.cbbDepth - r0.cumBranchBits
  clearWaitRangeLoopProg (⟨a.wp, a.wp.depth, a.subRoot <<< cbD⟩, 1 <<< cbD)

private structure Pass1InitLeafWaitPreBody (w : ℕ) (a : Pass1InitLeafWaitArgs)
    (s : Memory.State) : Prop where
  fb_pos : 1 ≤ a.wp.descFieldBits
  stride_fit : Fits w (6 * a.wp.descFieldBits + 1)
  steps :
    let buf : ItemBufEnv :=
      ⟨a.wp.w, a.wp.streamBase, a.itemsOff, a.wp.descFieldBits, 6 * a.wp.descFieldBits + 1⟩
    let s1 := (Memory.spec 0).clientState s (zeroItemNewCodeLoopProg (buf, a.len))
    let loc0 : LevelDescLoc :=
      ⟨a.wp.streamBase, a.wp.descBaseOff, a.wp.descFieldBits, a.wp.w, a.lvl0⟩
    let r0 := (Memory.spec 0).clientResult s1 (readDescCbbCapProg loc0)
    let cbD := a.cbbDepth - r0.cumBranchBits
    forRangeSafe zeroItemNewCodeStepProg ReadItemTuplePre w buf a.len s ∧
    LevelDescAccessPre w loc0 s1 ∧
    r0.cumBranchBits ≤ a.cbbDepth ∧
    cbD < w ∧
    Fits w (a.subRoot <<< cbD) ∧
    ClearWaitRangePre w (⟨a.wp, a.wp.depth, a.subRoot <<< cbD⟩, 1 <<< cbD) s1

/-- Safety domain for `pass1InitLeafWaitProg`, discharged by `pass1InitLeafWait_raw_spec`. -/
def Pass1InitLeafWaitPre (w : ℕ) (a : Pass1InitLeafWaitArgs) (s : Memory.State) : Prop :=
  Pass1InitLeafWaitPreBody w a s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`pass1InitLeafWaitProg`. -/
theorem realizes_pass1InitLeafWait :
    Realizes .exact pass1InitLeafWaitProg WordEncoding.encode WordEncoding.encode
      Pass1InitLeafWaitPre (fun _ _ => 0) := by
  realize [realizes_zeroItemNewCodeLoop, realizes_readDescCbbCap, realizes_clearWaitRangeLoop]
  all_goals
    obtain ⟨hfb_pos, hst_fit, hz_pre, hr0_pre, hcb_le, hcb_w, hbl_fit, hcw_pre⟩ := h
    obtain ⟨hr0_st, _, _⟩ := readDescCbbCap_state_and_cost
      ⟨d.wp.streamBase, d.wp.descBaseOff, d.wp.descFieldBits, d.wp.w, d.lvl0⟩
      ((Memory.spec 0).clientState s (zeroItemNewCodeLoopProg
        (⟨d.wp.w, d.wp.streamBase, d.itemsOff, d.wp.descFieldBits, 6 * d.wp.descFieldBits + 1⟩,
          d.len)))
    try rw [hr0_st]
    first
    | exact hz_pre
    | exact hr0_pre
    | exact hcb_le
    | exact hbl_fit
    | exact hcw_pre
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two hcb_w)
    | wram_omega

/-- Postcondition of `pass1InitLeafWait_raw_spec` after zeroing `f1` across the first `len` items
in `workSubtreeItemsOffOf P` and clearing all leaf waiting lists in subtree `(lvl0, subRoot)`. -/
structure Pass1InitLeafWaitPost (P : TreeSchedule) (w sb lvl0 subRoot len : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Every item record `k < len` has field `f1` zeroed and its other five fields preserved. -/
  items_zeroed : ∀ k < len,
    let buf : ItemBufEnv :=
      ⟨w, sb, workSubtreeItemsOffOf P, descFieldBits P, 6 * descFieldBits P + 1⟩
    readItemTuple buf t.mem k = { readItemTuple buf s.mem k with f1 := 0 }
  /-- Every leaf waiting list in subtree `(lvl0, subRoot)` encodes `WaitingList.empty`. -/
  waits_empty : ∀ r < subtreeCount P lvl0 P.depth,
    let we := nodeWaitEnv P w sb P.depth (subtreeBase P lvl0 subRoot P.depth + r)
    WaitingListRep we (WaitingList.empty we.idCurBits we.idPrevBits we.cap) t.mem
  /-- Every bitstream slice disjoint from both the cleared leaf waiting-list range and the first
  `len` packed item slots is unchanged from `s.mem`. -/
  outside_eq : ∀ off width,
    let baseLeaf := subtreeBase P lvl0 subRoot P.depth
    let cntLeaf := subtreeCount P lvl0 P.depth
    (off + width ≤ waitBaseOffOf P P.depth + baseLeaf * nodeWaitSliceBits P P.depth ∨
      waitBaseOffOf P P.depth + (baseLeaf + cntLeaf) * nodeWaitSliceBits P P.depth ≤ off) →
    (off + width ≤ workSubtreeItemsOffOf P ∨
      workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
    readBitsAt sb off width w t.mem = readBitsAt sb off width w s.mem

/-- Raw canonical specification for `pass1InitLeafWaitProg` in
`≤ 4 * len + 156 * subtreeCount P lvl0 P.depth + 48` memory operations, without `TreeMemRep` or
`ClmulTabRep`. -/
theorem pass1InitLeafWait_raw_spec
    {U V n R p_min q_min p_max q_max w base lvl0 subRoot len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (hlvl0 : lvl0 ≤ (canonicalSchedule h).depth)
    (hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass1InitLeafWaitArgs :=
      ⟨waitParamsOf tl, tl.wl.workSubtreeItemsOff, tl.dl.cumBranchBitsDepth, lvl0, subRoot, len⟩
    Pass1InitLeafWaitPre w arg s ∧
    Memory.FramedTriple w s (pass1InitLeafWaitProg arg)
      (4 * len + 156 * subtreeCount P lvl0 P.depth + 48)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => Pass1InitLeafWaitPost P w tl.mm.streamBase lvl0 subRoot len s t := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h hU
  obtain ⟨_, _, _, hwa⟩ := seedRegion_le_waitRegion P
  let buf : ItemBufEnv :=
    ⟨w, tl.mm.streamBase, workSubtreeItemsOffOf P, descFieldBits P, 6 * descFieldBits P + 1⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroItemNewCodeLoop_spec (w := w) (e := buf)
    (hctx.itemBuf_valid hfr hlen) hwf
  let s1 := (Memory.spec 0).clientState s (zeroItemNewCodeLoopProg (buf, len))
  obtain ⟨_, _, _, hz_post⟩ := framedTriple_iff_realization.mp hz_ft
  have hfr1 := hfr.trans_eq hz_post.frontier_eq.symm
  have hdesc1 := hdesc.congr fun off _ hhi => hz_post.outside_eq off _
    (Or.inl (hhi.trans (hctx.desc_le_wait.trans (hwa.trans hctx.arr_le_items))))
  obtain ⟨hr0_pre, hr0_ft⟩ := readDescCbbCap_spec (w := w)
    (loc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, lvl0⟩)
    rfl hctx.fb_le_w hdesc1 hctx.desc_le_fbo hctx.fit_fbo hfr1 hlvl0
  obtain ⟨_, _, _, hr0_res, _⟩ := framedTriple_iff_realization.mp hr0_ft
  obtain ⟨hcb_le, hcb_w, hbase_eq, hcnt_eq, hbl_fit, hsub_le⟩ :=
    subtree_shift_bounds P hlvl0 hu₀ (hctx.numNodes_fit P.depth le_rfl)
  obtain ⟨hcw_pre, hcw_ft⟩ := clearWaitRange_raw_spec hU hfr1 hz_post.wf hdesc1
    P.two_le_depth le_rfl hsub_le
  have hw_end := (canonical_waitLevel_bounds (w := w) (streamBase := tl.mm.streamBase)
    h P.two_le_depth le_rfl ⟨0, P.numNodes_pos P.depth⟩).2
  have hwHi_it : waitBaseOffOf P P.depth +
      (subtreeBase P lvl0 subRoot P.depth + subtreeCount P lvl0 P.depth) *
        nodeWaitSliceBits P P.depth ≤ workSubtreeItemsOffOf P :=
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub_le) _).trans hw_end.le).trans
      (hctx.wth_le_arr.trans hctx.arr_le_items)
  refine ⟨⟨hctx.fb_pos, hctx.fits_stride, hz_pre, hr0_pre, ?_⟩, ?_⟩
  · have hgo : ∀ c, c = P.cumBranchBits lvl0 → c ≤ P.cumBranchBits P.depth ∧
        P.cumBranchBits P.depth - c < w ∧ Fits w (subRoot <<< (P.cumBranchBits P.depth - c)) ∧
        ClearWaitRangePre w (⟨waitParamsOf tl, P.depth, subRoot <<< (P.cumBranchBits P.depth - c)⟩,
          1 <<< (P.cumBranchBits P.depth - c)) s1 := by
      rintro _ rfl
      exact ⟨hcb_le, hcb_w, hbl_fit, by rwa [hbase_eq, hcnt_eq]⟩
    exact hgo _ (congrArg DescCbbCap.cumBranchBits hr0_res)
  · dsimp only [pass1InitLeafWaitProg]
    refine (hz_ft.seq (c₂ := 48 + 156 * subtreeCount P lvl0 P.depth) subset_rfl
      (hr0_ft.call_eq (c₂ := 156 * subtreeCount P lvl0 P.depth) (Set.empty_subset _) ?_)).mono
      (by omega) fun _ _ => id
    change Memory.FramedTriple w s1 (clearWaitRangeLoopProg (⟨waitParamsOf tl, P.depth,
      subRoot <<< (P.cumBranchBits P.depth - P.cumBranchBits lvl0)⟩,
      1 <<< (P.cumBranchBits P.depth - P.cumBranchBits lvl0))) _ _ _
    rw [hbase_eq, hcnt_eq]
    exact hcw_ft.mono le_rfl fun _ _ hcw =>
      ⟨hcw.frontier_eq.trans hz_post.frontier_eq, hcw.wf, fun k hk =>
        (readItemTuple_congr fun o wd hlo _ => hcw.outside_eq o wd
          (Or.inr (hwHi_it.trans (le_trans (Nat.le_add_right _ _) hlo)))).trans
          (hz_post.items_zeroed k hk),
        hcw.cleared, fun o wd hdw hdi =>
          (hcw.outside_eq o wd hdw).trans (hz_post.outside_eq o wd hdi)⟩

/-! ## Section 6: Closed Non-Vacuity Witnesses -/

/-- Unconditional concrete non-vacuity check at `w = 16` exercising `packSlotCodeGenProg`,
`unpackSlotCodeGenProg` (with round-trip decoding of `(2, 3, 5)` at `qB = 4`),
`readExtEntry_spec`, and `writeItemNewCode_framedTriple`. -/
private example :
    let s : Memory.State := { mem := fun _ => 0, frontier := 64 }
    let dec : SlotDecodeCfg :=
      ⟨4, 3, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 1, 1, ⟨16, 0, 0, 0, 1, 1, 1, 1, 4, 4⟩⟩
    let buf : ItemBufEnv := ⟨16, 0, 0, 4, 25⟩
    let code := packSlotCode 4 2 3 5
    Fits 16 code ∧
    Memory.FramedTriple 16 s (packSlotCodeGenProg ⟨4, 2, 3, 5⟩) 0 ∅
      (fun r t => r = code ∧ t = s) ∧
    Memory.FramedTriple 16 s (unpackSlotCodeGenProg (4, code)) 0 ∅
      (fun r t => r = ⟨2, 3, 5⟩ ∧ t = s) ∧
    ReadExtEntryPre 16 (dec, 1) s ∧
    Memory.FramedTriple 16 s (readExtEntryGenProg (dec, 1)) 8 ∅
      (fun r t => r = readExtEntry dec s.mem 1 ∧ t = s) ∧
    ReadItemTuplePre 16 (buf, 1) s ∧
    Memory.FramedTriple 16 s (writeItemNewCodeGenProg ((buf, 1), 7)) 4
      (Set.Ico 0 (0 + packedWords 50 1 16))
      (fun _ t => WriteItemNewCodePost 16 buf 1 7 s t) := by
  intro s dec buf code
  have hwf : Memory.WellFormed 16 s := ⟨by decide, fun _ => Nat.two_pow_pos 16⟩
  obtain ⟨hs, hr, hℓ⟩ := slotCode_packSlotCode (qB := 4) (ℓ := 2) (r := 3) (s := 5)
    (by decide) (by decide)
  have hfit : Fits 16 code :=
    (packSlotCode_lt (qB := 4) (ℓ := 2) (r := 3) (s := 5)
      (by decide) (by decide) (by decide)).trans_le (by decide)
  have hunp : Memory.FramedTriple 16 s (unpackSlotCodeGenProg (4, code)) 0 ∅
      (fun r t => r = ⟨2, 3, 5⟩ ∧ t = s) :=
    (unpackSlotCode_framedTriple (w := 16) 4 (packSlotCode 4 2 3 5) s).mono le_rfl
      fun _ _ ⟨hreq, ht⟩ => ⟨by rw [hreq, hℓ, hr, hs], ht⟩
  obtain ⟨he_pre, he_ft⟩ := readExtEntry_spec (w := 16) (totalBits := 32) (idx := 1)
    (dec := dec) (s := s) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hw_pre, hw_ft⟩ := writeItemNewCode_framedTriple (w := 16) (totalBits := 50)
    (cap := 2) (idx := 1) (newCode := 7) (e := buf) (s := s)
    ⟨rfl, by decide, by decide, rfl, by decide, by decide, by decide⟩
    (by decide) hwf (by decide)
  exact ⟨hfit, packSlotCode_framedTriple ⟨4, 2, 3, 5⟩ s, hunp, he_pre, he_ft, hw_pre, hw_ft⟩

/-- Closed, unconditional canonical non-vacuity witness at the weak boundary `U = 2 ^ w` over
`SubtreeHarvest.exists_canonical_desc_witness`, instantiating `canonical_swar_width_bounds` and
both the safety predicates and `Memory.FramedTriple` specs of `readDescCbbCap_spec`,
`readSubtreeRangeCap_spec`, `mirrorSub3Seed_raw_spec` (no-op `ℓ = 2`, inner `ℓ = 3`, and leaf
`ℓ = depth`), `clearWaitRange_raw_spec`, and `pass1InitLeafWait_raw_spec`. -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1) (s : Memory.State),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let modS := Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
      let loc2 : LevelDescLoc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2⟩
      let ra : SubtreeRangeArgs :=
        ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, 2, 0, 3⟩
      let pa : Pass1InitLeafWaitArgs :=
        ⟨waitParamsOf tl, tl.wl.workSubtreeItemsOff, tl.dl.cumBranchBitsDepth, 2, 0, 1⟩
      let mOk (ℓ : ℕ) := MirrorSub3SeedPre w ⟨nodeSubEnvOf tl, ℓ, 0⟩ s ∧
        Memory.FramedTriple w s (mirrorSub3SeedGenProg ⟨nodeSubEnvOf tl, ℓ, 0⟩) 54 modS
          (fun _ t => MirrorSub3SeedPost P w tl.mm.streamBase ℓ 0 s t)
      U ≤ 2 ^ w ∧ 4 ≤ P.depth ∧ 1 ≤ workMaxSubtreeItems P ∧ Memory.WellFormed w s ∧
      CanonicalSwarWidths P w 2 ∧ CanonicalSwarWidths P w P.depth ∧
      (LevelDescAccessPre w loc2 s ∧
        Memory.FramedTriple w s (readDescCbbCapProg loc2) 48 ∅
          (fun r t => r = ⟨P.cumBranchBits 2, P.tableCap 2, P.idBits 2⟩ ∧ t = s)) ∧
      (ReadSubtreeRangeCapPre w ra s ∧
        Memory.FramedTriple w s (readSubtreeRangeCapProg ra) 96 ∅
          (fun r t => r = ⟨subtreeBase P 2 0 3, subtreeCount P 2 3, P.tableCap 3⟩ ∧ t = s)) ∧
      mOk 2 ∧ mOk 3 ∧ mOk P.depth ∧
      (ClearWaitRangePre w (⟨waitParamsOf tl, 2, 0⟩, 1) s ∧
        Memory.FramedTriple w s (clearWaitRangeLoopProg (⟨waitParamsOf tl, 2, 0⟩, 1)) (156 * 1)
          modS (fun _ t => ClearWaitRangePost P w tl.mm.streamBase 2 0 1 s t)) ∧
      (Pass1InitLeafWaitPre w pa s ∧
        Memory.FramedTriple w s (pass1InitLeafWaitProg pa)
          (4 * 1 + 156 * subtreeCount P 2 P.depth + 48) modS
          (fun _ t => Pass1InitLeafWaitPost P w tl.mm.streamBase 2 0 1 s t)) := by
  obtain ⟨L, h, s, hd4, _, hfr_tot, hwf, hdesc, _⟩ :=
    SubtreeHarvest.exists_canonical_desc_witness
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h (2 * L) 0
  have hU : (2 : ℕ) ^ (2 * L) ≤ 2 ^ (2 * L) := le_rfl
  have hctx := canonical_preForest_ctx h hU
  have h3d : 3 ≤ P.depth := Nat.le_of_succ_le hd4
  have hfr : tl.mm.streamBase + packedWords (forestBitOffOf P) 1 (2 * L) ≤ s.frontier :=
    ((Nat.add_le_add_left (packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl)
      tl.mm.streamBase).trans_eq (canonical_streamBase_add_eq (w := 2 * L) (base := 0) h)).trans
      hfr_tot
  exact ⟨2 ^ (2 * L), 2 ^ (2 * L), 2 ^ L, 2 ^ L, 2 * L, h, s, hU, hd4, hctx.wm_pos, hwf,
    canonical_swar_width_bounds h hU le_rfl P.two_le_depth,
    canonical_swar_width_bounds h hU P.two_le_depth le_rfl,
    readDescCbbCap_spec
      (loc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, 2 * L, 2⟩)
      rfl hctx.fb_le_w hdesc hctx.desc_le_fbo hctx.fit_fbo hfr P.two_le_depth,
    readSubtreeRangeCap_spec
      (a := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, 2 * L, 2, 0, 3⟩)
      rfl hctx.fb_le_w hdesc hctx.desc_le_fbo hctx.fit_fbo hfr (Nat.le_succ 2) h3d
      (P.numNodes_pos 2),
    mirrorSub3Seed_raw_spec hU hfr hwf P.two_le_depth ⟨0, P.numNodes_pos 2⟩
      (fun h3 => absurd h3 (by decide)),
    mirrorSub3Seed_raw_spec hU hfr hwf h3d ⟨0, P.numNodes_pos 3⟩ (fun _ => hdesc 3 h3d),
    mirrorSub3Seed_raw_spec hU hfr hwf le_rfl ⟨0, P.numNodes_pos P.depth⟩
      (fun _ => hdesc P.depth le_rfl),
    clearWaitRange_raw_spec hU hfr hwf hdesc le_rfl P.two_le_depth (P.numNodes_pos 2),
    pass1InitLeafWait_raw_spec hU hfr hwf hdesc P.two_le_depth (P.numNodes_pos 2) hctx.wm_pos⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
