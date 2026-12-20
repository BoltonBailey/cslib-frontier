/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Level-3 DFS Lookup Table Initialization (`initDfsLookupTabGenProg`)

Word-RAM realization of the Section 5.6 level-3 DFS lookup table builder toward `#5349`
([LiLiangYuZhou2024], Section 5.6, `arXiv:2310.20536v1`) over `DfsTabStep`:

* **Level-search loop (`dfsLevelStepGenProg`, `dfsLevelLoopProg`)**: steps from level `3` through
  `depth`, latching the first hit level tag `j - 2` and relative packed coordinate
  `packRelCoord cb3 idBits vRel idJ rqJ` while passing later iterations through via a unit-cost
  dummy read so `Realizes.iterate₀` applies directly.
* **Entry initialization loop (`initDfsTabEntryStepProg`, `initDfsTabEntryLoopProg`)**: enumerates
  all `2 ^ (sub3TotalBits + idBits 3)` pairs `(M, id3)`, writes `M` to `dfsScratchOff`, executes
  `dfsLevelLoopProg`, and stores `hitTag + (hitPacked <<< tagBits)` into `dfsTabOff`.
* **Top-level table builder (`initDfsLookupTabGenProg`, `initDfsLookupTab_spec`)**: runs the entry
  loop when `3 ≤ depth` (no-op for `depth = 2`) and proves `InitDfsLookupTabPre`, worst-case cost
  `initDfsTabCostBound`, `Memory.FramedTriple`, `DfsLookupTabRep`, `InitDfsTabValid` /
  `WellFormed` preservation, and intra-stream slice preservation outside `dfsScratchOff` and
  `dfsTabOff`.

## Main definitions

* `InitDfsTabValid`: level-3 DFS table validity, width, and pairwise disjointness bundle extending
  `InitDfsTabValid3`.
* `dfsStepMaxCost`, `initDfsTabCostBound`: per-level and full-table `memoryCost` upper bounds.
* `initDfsLookupTabGenProg`, `InitDfsLookupTabPre`: parameter-free `2 ^ (sub3TotalBits + idBits 3)`
  table builder and its `Realizes .exact` safety domain.

## Main results

* `realizes_initDfsLookupTabGen`: uniform parameter-free `Realizes .exact` certificate for
  `initDfsLookupTabGenProg`.
* `initDfsLookupTab_spec`: paired `InitDfsLookupTabPre` and `Memory.FramedTriple` specification
  establishing `DfsLookupTabRep`, preserved `InitDfsTabValid`/`WellFormed`, and intra-stream
  non-interference for `initDfsLookupTabGenProg`.

## Implementation notes

* `InitDfsTabValid.congr_ready`, `DfsLevelState` (`6`-word `WordEncoding` instance),
  `dfsLevelStepGenProg`, `dfsLevelLoopProg`, `initDfsTabEntryStepProg`, `initDfsTabEntryLoopProg`,
  and their `realizes_*` certificates remain module-private behind `initDfsLookupTabGenProg`.
* Derivable bounds (`0 < tagBits`, `0 < dfsEntryBits`, `0 < descFieldBits`, `0 < leafSubEntryBits`,
  `Fits w (leafChooseUn * leafU)`, `e.sub3TotalBits + P.idBits 3 < w`,
  `2 * P.tableCap j * (P.idBits j + 4) ≤ w` for `4 ≤ j < P.depth`, and `0 < tableCap j`) are
  omitted from `InitDfsTabValid` and derived internally (`dfsInnerProbeProg` already handles
  `tableCap = 0` cleanly).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabInit

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep
open Finset

/-! ## Section 1: Level-search and entry-loop programs (`realizes_*`) -/

/-- `6`-word level-search loop state `(j, hitTag, vRel, idJ, rqJ, hitPacked)`. -/
private structure DfsLevelState where
  /-- Current DFS tree level `j`. -/ j : ℕ
  /-- Hit flag / level tag (`0` while active; `j₀ - 2 ≥ 1` on hit). -/ hitTag : ℕ
  /-- Subtree-relative node index `vRel`. -/ vRel : ℕ
  /-- Compressed ID `idJ` at level `j`. -/ idJ : ℕ
  /-- Relative Feistel remainder `rqJ` at level `j`. -/ rqJ : ℕ
  /-- Packed coordinate payload `(vRel, idJ, rqJ)` once `hitTag ≠ 0`. -/ hitPacked : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `DfsLevelState`. -/
private word_enc_structure encDfsLevelState : DfsLevelState where
  j : wordWords, hitTag : wordWords, vRel : wordWords,
  idJ : wordWords, rqJ : wordWords, hitPacked : wordWords

private instance : WordEncoding DfsLevelState := ⟨6, encDfsLevelState⟩

/-- Single level-`j` step of the DFS search loop over a fixed `dfsScratchOff` snapshot. -/
private def dfsLevelStepGenProg : DfsEnv × DfsLevelState → Memory.Prog DfsLevelState
  | (e, st) =>
    if st.hitTag = 0 then do
      let dj ← readLevelDescGenProg
        ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, st.j⟩
      let cb3 := dj.cumBranchBits - e.cumBranchBits3
      if st.j < e.depth then do
        let found ← dfsInnerProbeProg ⟨e, dj, st.vRel, st.idJ⟩
        if found = 1 then
          let packed := st.vRel + (st.idJ <<< cb3) + (st.rqJ <<< (cb3 + dj.idBits))
          pure ⟨st.j + 1, st.j - 2, st.vRel, st.idJ, st.rqJ, packed⟩
        else do
          let cNext ← dfsAdvanceCoordProg ⟨e, dj, st.j, ⟨st.vRel, st.idJ, st.rqJ⟩⟩
          pure ⟨st.j + 1, 0, cNext.node, cNext.id, cNext.quot, 0⟩
      else do
        let found ← dfsLeafProbeProg ⟨e, dj, st.vRel, st.idJ⟩
        if found = 1 then
          let packed := st.vRel + (st.idJ <<< cb3) + (st.rqJ <<< (cb3 + dj.idBits))
          pure ⟨st.j + 1, st.j - 2, st.vRel, st.idJ, st.rqJ, packed⟩
        else
          pure ⟨st.j + 1, 0, st.vRel, st.idJ, st.rqJ, 0⟩
    else do
      let _ ← Memory.read e.sc.streamBase
      pure ⟨st.j + 1, st.hitTag, st.vRel, st.idJ, st.rqJ, st.hitPacked⟩

/-- Safety precondition for `dfsLevelStepGenProg`. -/
private def DfsLevelStepPre (w : ℕ) : DfsEnv × DfsLevelState → Memory.State → Prop
  | (e, st), s =>
    2 ≤ w ∧ e.sc.streamBase < s.frontier ∧ Fits w (st.j + 1) ∧
    (st.hitTag = 0 →
      2 ≤ st.j ∧
      LevelDescAccessPre w ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, st.j⟩ s ∧
      let dj := (Memory.spec 0).clientResult s
        (readLevelDescGenProg ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, st.j⟩)
      let cb3 := dj.cumBranchBits - e.cumBranchBits3
      e.cumBranchBits3 ≤ dj.cumBranchBits ∧ cb3 + dj.idBits < w ∧
      Fits w (st.vRel + (st.idJ <<< cb3) + (st.rqJ <<< (cb3 + dj.idBits))) ∧
      (st.j < e.depth →
        DfsInnerProbePre w ⟨e, dj, st.vRel, st.idJ⟩ s ∧
        DfsAdvanceCoordPre w ⟨e, dj, st.j, ⟨st.vRel, st.idJ, st.rqJ⟩⟩ s) ∧
      (¬ st.j < e.depth → DfsLeafProbePre w ⟨e, dj, st.vRel, st.idJ⟩ s))

/-- Uniform `Realizes .exact` certificate for `dfsLevelStepGenProg`. -/
private theorem realizes_dfsLevelStepGen :
    Realizes .exact dfsLevelStepGenProg WordEncoding.encode WordEncoding.encode
      DfsLevelStepPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_dfsInnerProbe,
    realizes_dfsAdvanceCoord, realizes_dfsLeafProbe]
  all_goals
    rcases d with ⟨e, st⟩
    dsimp only at *
    obtain ⟨hw2, hsb_fr, hj1_fit, h0_imp⟩ := h
    have h2_lt : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos hw2)
    try rw [(readLevelDesc_state_and_cost _ s).1] at *
    try rw [clientState_dfsInnerProbeProg] at *
  all_goals first
    | fits
    | ( have ht0 : st.hitTag = 0 := by assumption
        obtain ⟨hj2, hld_pre, hcb_le, hcb_lt, hpack_fit, hin_imp, hlf_imp⟩ := h0_imp ht0
        first
        | exact hld_pre | exact hcb_le | omega
        | exact (hin_imp (by assumption)).1
        | exact (hin_imp (by assumption)).2
        | exact hlf_imp (by assumption) )

/-- Bounded iteration of `dfsLevelStepGenProg` across `fuel` tree levels. -/
private def dfsLevelLoopProg : (DfsEnv × DfsLevelState) × ℕ → Memory.Prog DfsLevelState :=
  fun ((e, st₀), fuel) => iterate dfsLevelStepGenProg e fuel st₀

private theorem realizes_dfsLevelLoop :
    Realizes .exact dfsLevelLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, st₀), fuel) s =>
        iterationSafe dfsLevelStepGenProg DfsLevelStepPre w e fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_dfsLevelStepGen
    fun ⟨e, st⟩ s => by
      obtain ⟨_, hrl, _⟩ := readLevelDesc_state_and_cost
        ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, st.j⟩ s
      prog_cost [dfsLevelStepGenProg, hrl]

/-- Single `idx` step writing `M` to `dfsScratchOff`, running `dfsLevelLoopProg`, and storing
the resulting packed entry `hitTag + (hitPacked <<< e.tagBits)` at index `idx` in `dfsTabOff`. -/
private def initDfsTabEntryStepProg : DfsEnv × ℕ → Memory.Prog ℕ
  | (e, idx) => do
    let maskId3 := (1 <<< e.idBits3) - 1
    let id3 := idx &&& maskId3
    let M := idx >>> e.idBits3
    writeBitsAtGenProg (⟨e.sc.streamBase, e.dfsScratchOff, e.sub3TotalBits, e.sc.w⟩, M)
    let res ← dfsLevelLoopProg ((e, ⟨3, 0, 0, id3, 0, 0⟩), e.depth - 2)
    let entry := res.hitTag + (res.hitPacked <<< e.tagBits)
    writeBitsAtGenProg
      (⟨e.sc.streamBase, e.dfsTabOff + idx * e.dfsEntryBits, e.dfsEntryBits, e.sc.w⟩, entry)
    pure (idx + 1)

/-- Safety precondition for `initDfsTabEntryStepProg`. -/
private def InitDfsTabEntryStepPre (w : ℕ) : DfsEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    e.sc.w = w ∧ 2 ≤ w ∧ 3 ≤ e.depth ∧ e.idBits3 < w ∧ e.tagBits < w ∧ Fits w (idx + 1) ∧
    let id3 := idx &&& ((1 <<< e.idBits3) - 1)
    let M := idx >>> e.idBits3
    BitAccessPre w ⟨e.sc.streamBase, e.dfsScratchOff, e.sub3TotalBits, w⟩ s ∧
    let s1 := (Memory.spec 0).clientState s
      (writeBitsAtGenProg (⟨e.sc.streamBase, e.dfsScratchOff, e.sub3TotalBits, w⟩, M))
    iterationSafe dfsLevelStepGenProg DfsLevelStepPre w e (e.depth - 2)
      ⟨3, 0, 0, id3, 0, 0⟩ s1 ∧
    let res := (Memory.spec 0).clientResult s1
      (dfsLevelLoopProg ((e, ⟨3, 0, 0, id3, 0, 0⟩), e.depth - 2))
    let s2 := (Memory.spec 0).clientState s1
      (dfsLevelLoopProg ((e, ⟨3, 0, 0, id3, 0, 0⟩), e.depth - 2))
    Fits w (res.hitTag + (res.hitPacked <<< e.tagBits)) ∧
    Fits w (e.dfsTabOff + idx * e.dfsEntryBits) ∧
    BitAccessPre w
      ⟨e.sc.streamBase, e.dfsTabOff + idx * e.dfsEntryBits, e.dfsEntryBits, w⟩ s2

/-- Uniform `Realizes .exact` certificate for `initDfsTabEntryStepProg`. -/
private theorem realizes_initDfsTabEntryStep :
    Realizes .exact initDfsTabEntryStepProg WordEncoding.encode WordEncoding.encode
      InitDfsTabEntryStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen, realizes_dfsLevelLoop]
  all_goals
    rcases d with ⟨e, idx⟩
    dsimp only at *
    obtain ⟨hw_eq, hw2, h3_le, hid3_w, htag_lt, hidx1_fit,
      hwb1_pre, hsafe_loop, hent_fit, hoff_fit, hwb2_pre⟩ := h
    subst hw_eq
    have hpow_id3 : 1 <<< e.idBits3 < 2 ^ e.sc.w := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right Nat.one_lt_two hid3_w
    have h3_lt : 3 < 2 ^ e.sc.w := Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos hw2)
    have hM_fit : Fits e.sc.w (idx >>> e.idBits3) :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.lt_trans (Nat.lt_succ_self idx) hidx1_fit)
    have hid3_fit : Fits e.sc.w (idx &&& ((1 <<< e.idBits3) - 1)) :=
      Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_trans (Nat.lt_succ_self idx) hidx1_fit)
    first
    | exact hwb1_pre | exact hsafe_loop | exact hwb2_pre
    | omega
    | ( rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.one_le_two_pow )
    | fits [hpow_id3, h3_lt, hM_fit, hid3_fit, hent_fit, hoff_fit, hidx1_fit, hid3_w, htag_lt]

/-- Bounded iteration of `initDfsTabEntryStepProg` across `fuel` entries starting from `idx₀`. -/
private def initDfsTabEntryLoopProg : (DfsEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((e, idx₀), fuel) => iterate initDfsTabEntryStepProg e fuel idx₀

private theorem realizes_initDfsTabEntryLoop :
    Realizes .exact initDfsTabEntryLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, idx₀), fuel) s =>
        iterationSafe initDfsTabEntryStepProg InitDfsTabEntryStepPre w e fuel idx₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_initDfsTabEntryStep
    fun ⟨e, idx⟩ s => by
      prog_cost [initDfsTabEntryStepProg, memoryCost_writeBitsAtGenProg]

/-- Precompute the Section 5.6 `2 ^ (sub3TotalBits + idBits 3)`-entry DFS subtree lookup table at
`e.dfsTabOff` (no-op when `e.depth < 3`). -/
def initDfsLookupTabGenProg : DfsEnv → Memory.Prog Unit
  | e =>
    if 3 ≤ e.depth then do
      let totalEntries := 1 <<< (e.sub3TotalBits + e.idBits3)
      let _ ← initDfsTabEntryLoopProg ((e, 0), totalEntries)
      pure ()
    else
      pure ()

/-- Safety domain for `initDfsLookupTabGenProg` (omits `Memory.WellFormed`). -/
def InitDfsLookupTabPre (w : ℕ) : DfsEnv → Memory.State → Prop
  | e, s =>
    2 ≤ w ∧
    (3 ≤ e.depth →
      e.sub3TotalBits + e.idBits3 < w ∧
      iterationSafe initDfsTabEntryStepProg InitDfsTabEntryStepPre w e
        (2 ^ (e.sub3TotalBits + e.idBits3)) 0 s)

/-- Uniform parameter-free `Realizes .exact` certificate for `initDfsLookupTabGenProg`. -/
theorem realizes_initDfsLookupTabGen :
    Realizes .exact initDfsLookupTabGenProg WordEncoding.encode WordEncoding.encode
      InitDfsLookupTabPre (fun _ _ => 0) := by
  realize [realizes_initDfsTabEntryLoop]
  all_goals
    obtain ⟨hw2, h3_imp⟩ := h
    have h3_lt : 3 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos hw2)
    simp only [Nat.shiftLeft_eq, one_mul] at *
    first
    | fits [h3_lt]
    | ( have h3 : 3 ≤ d.depth := by omega
        obtain ⟨hsum_lt, hsafe⟩ := h3_imp h3
        have hpow_lt : 2 ^ (d.sub3TotalBits + d.idBits3) < 2 ^ w :=
          Nat.pow_lt_pow_right Nat.one_lt_two hsum_lt
        first
        | exact hsafe
        | fits [h3_lt, hpow_lt, hsum_lt] )

/-! ## Section 2: Level-3 table validity, level-loop invariant, and `dfsLevelLoop_spec` -/

/-- Extended validity, word-width, and pairwise slice disjointness bundle for initializing the
Section 5.6 level-3 DFS lookup table when `3 ≤ P.depth`. Drops derivable `0 < w`,
`0 < e.tagBits`, `0 < e.dfsEntryBits`, `0 < e.descFieldBits`, `0 < e.leafSubEntryBits`,
`e.sub3TotalBits + P.idBits 3 < w`, `2 * P.tableCap j * (P.idBits j + 4) ≤ w` for `4 ≤ j`,
`0 < P.tableCap j`, and `Fits w (e.leafChooseUn * e.leafU)`. -/
structure InitDfsTabValid (P : TreeSchedule) (lo : LayoutOffsets)
    (w totalBits n_clmul : ℕ) (e : DfsEnv) (s : Memory.State) : Prop where
  /-- Level-3 descriptor and leaf subset validity bundle from `DfsTabStep`. -/
  hvalid3 : InitDfsTabValid3 P lo w totalBits n_clmul e s
  /-- Stored cumulative branching bits at level `3`. -/
  he_cb3 : e.cumBranchBits3 = P.cumBranchBits 3
  /-- Stored level-3 ID bit width. -/
  he_id3 : e.idBits3 = P.idBits 3
  /-- Total DFS entry bit width `tagBits + idBits 3`. -/
  he_ent : e.dfsEntryBits = e.tagBits + P.idBits 3
  /-- Tag bit width strictly bounds `P.depth - 2`. -/
  hd_lt_tag : P.depth - 2 < 2 ^ e.tagBits
  /-- Tag bit width fits strictly below `w` (needed when `P.idBits 3 = 0`). -/
  htag_lt_w : e.tagBits < w
  /-- DFS entry width fits in a machine word. -/
  hent_w : e.dfsEntryBits ≤ w
  /-- Leaf subset index width is positive. -/
  hlsb_pos : 0 < e.leafSubBits
  /-- Leaf subset entry width fits in a machine word. -/
  hlse_w : e.leafSubEntryBits ≤ w
  /-- Level-3 SWAR metadata fits doubled inside `w` bits when `3 < P.depth`. -/
  h2_meta_w : 3 < P.depth → 2 * P.tableCap 3 * (P.idBits 3 + 4) ≤ w
  /-- DFS lookup table slice lies inside `[0, totalBits)`. -/
  htab_bd : e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ totalBits
  /-- `clmul` lookup table words are disjoint from `[streamBase, streamBase + packedWords)`. -/
  hdisj_cl_st :
    e.sc.clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤
      e.sc.streamBase ∨
    e.sc.streamBase + packedWords totalBits 1 w ≤ e.sc.clmulBase
  /-- Scratch `sub3` slice is bit-disjoint from `dfsTabOff`. -/
  hdisj_st_tab :
    e.dfsScratchOff + e.sub3TotalBits ≤ e.dfsTabOff ∨
    e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ e.dfsScratchOff
  /-- Scratch `sub3` slice is bit-disjoint from `descBaseOff`. -/
  hdisj_st_desc :
    e.dfsScratchOff + e.sub3TotalBits ≤ e.descBaseOff ∨
    e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ e.dfsScratchOff
  /-- `dfsTabOff` is bit-disjoint from `descBaseOff`. -/
  hdisj_tab_desc :
    e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ e.descBaseOff ∨
    e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ e.dfsTabOff
  /-- Scratch `sub3` slice is bit-disjoint from `leafSubTabOff`. -/
  hdisj_st_lst :
    e.dfsScratchOff + e.sub3TotalBits ≤ e.leafSubTabOff ∨
    e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ e.dfsScratchOff
  /-- `dfsTabOff` is bit-disjoint from `leafSubTabOff`. -/
  hdisj_tab_lst :
    e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ e.leafSubTabOff ∨
    e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ e.dfsTabOff

private theorem InitDfsTabValid.tagBits_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (h3 : 3 ≤ P.depth) : 0 < e.tagBits :=
  Nat.pos_of_ne_zero fun h0 => absurd (h0 ▸ hv.hd_lt_tag) (by omega)

private theorem InitDfsTabValid.dfsEntryBits_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (h3 : 3 ≤ P.depth) :
    0 < e.dfsEntryBits :=
  hv.he_ent ▸ Nat.lt_of_lt_of_le (hv.tagBits_pos h3) (Nat.le_add_right _ _)

private theorem InitDfsTabValid.idxBits_lt_w {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (h3 : 3 ≤ P.depth) :
    e.sub3TotalBits + P.idBits 3 < w := by
  have hpow : 2 ^ (e.sub3TotalBits + P.idBits 3) < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ (hv.dfsEntryBits_pos h3)).trans_lt
      ((Nat.le_add_left _ _).trans_lt (hv.htab_bd.trans_lt hv.hvalid3.hready.hfit_tb))
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow

private theorem InitDfsTabValid.two_meta_le_w {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (h3 : 3 ≤ P.depth)
    (j : ℕ) (hj3 : 3 ≤ j) (hjd : j < P.depth) :
    2 * P.tableCap j * (P.idBits j + 4) ≤ w := by
  by_cases hj3_eq : j = 3
  · exact hj3_eq ▸ hv.h2_meta_w (hj3_eq ▸ hjd)
  · have hcb1 : 1 ≤ cumBranchFrom P 3 j := by
      have h4 : P.cumBranchBits 4 ≤ P.cumBranchBits j := P.cumBranchBits_mono (by omega)
      have hb3 : 1 ≤ P.branchBits 3 := P.branchBits_pos 3 (by omega)
      have h4eq : P.cumBranchBits 4 = P.cumBranchBits 3 + P.branchBits 3 := rfl
      dsimp only [cumBranchFrom]
      omega
    have h2le : 2 ≤ P.numNodes j / P.numNodes 3 := by
      rw [numNodes_div_eq_two_pow_cumBranchFrom P hj3]
      exact Nat.le_self_pow (by omega : cumBranchFrom P 3 j ≠ 0) 2
    have hst : 2 * sub3NodeBits P lo.leafSubBits j ≤ e.sub3TotalBits := by
      have := Nat.mul_le_mul_right (sub3NodeBits P lo.leafSubBits j) h2le
      have := sub3RelOff_add_level_le_total P lo.leafSubBits hj3 hjd.le
      rw [hv.hvalid3.he_sub3]
      omega
    have hsub_j : sub3NodeBits P lo.leafSubBits j =
        P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) := by
      dsimp only [sub3NodeBits]
      rw [ite_eq_left hjd]
    have hidx_w := hv.idxBits_lt_w h3
    rw [hsub_j] at hst
    rw [Nat.mul_assoc]
    omega

private theorem valid3_leafSubEntryBits_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 0 < e.leafSubEntryBits := by
  have := P.two_le_depth
  have hnh : P.nHigh P.depth ≤ 2 ^ P.idBits P.depth := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right (by omega)]
    exact P.nHigh_le_two_pow_idBits P.depth (by omega) le_rfl
  let subIdx : Fin ((2 ^ P.idBits P.depth).choose (P.nLow P.depth)) :=
    ⟨0, Nat.choose_pos ((P.nLow_le_nHigh P.depth).trans hnh)⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (((Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth)
    (P.nLow P.depth)).symm subIdx).property.symm ▸ P.nLow_pos (le_rfl (a := P.depth)))
  have hrb := readBitsAt_lt e.sc.streamBase
    (e.leafSubTabOff + (subIdx.val * (2 ^ P.idBits P.depth) + u.val) * e.leafSubEntryBits)
    e.leafSubEntryBits w s.mem
  exact Nat.pos_of_ne_zero fun h0 => by
    have hpos := (hv.hsub_tab subIdx u).mpr hu
    rw [h0] at hrb hpos
    rw [pow_zero] at hrb
    exact absurd hpos (by omega)

private theorem valid3_levelDesc_pre {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul j : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) (hj : j ≤ P.depth) :
    e.descBaseOff + (j + 1) * (24 * e.descFieldBits) ≤ totalBits ∧
    LevelDescAccessPre w ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, j⟩ s := by
  have hbd : e.descBaseOff + (j + 1) * (24 * e.descFieldBits) ≤ totalBits := by
    have := hv.hdesc_bd
    stride_omega
  have hfit_tb := hv.hready.hfit_tb
  exact ⟨hbd, totalBits, hv.w_eq, hv.hdesc_rep.fieldBits_pos, hv.hfb_w, hbd, by fits,
    hv.hready.hfr_st⟩

private theorem valid3_readLevelDesc_pure {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul j : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) (hj : j ≤ P.depth) :
    readLevelDescPure ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, w, j⟩ s.mem =
      mkCanonicalLevelDesc P lo n_clmul j ∧
    (Memory.spec 0).clientResult s
      (readLevelDescGenProg ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, j⟩) =
      mkCanonicalLevelDesc P lo n_clmul j :=
  ⟨hv.hdesc_rep j hj, by
    obtain ⟨_, _, hres⟩ := readLevelDesc_state_and_cost
      ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, j⟩ s
    rw [hres, hv.w_eq]
    exact hv.hdesc_rep j hj⟩

private theorem InitDfsTabValid.congr_ready {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s s' : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hready' : SeedEvalReady P w totalBits e.sc.streamBase e.sc.clmulBase
      e.sc.scratchBase n_clmul s')
    (hdesc_eq : ∀ off, e.descBaseOff ≤ off →
      off + e.descFieldBits ≤ e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) →
      readBitsAt e.sc.streamBase off e.descFieldBits w s'.mem =
        readBitsAt e.sc.streamBase off e.descFieldBits w s.mem)
    (hlst_eq : ∀ off, e.leafSubTabOff ≤ off →
      off + e.leafSubEntryBits ≤
        e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits →
      readBitsAt e.sc.streamBase off e.leafSubEntryBits w s'.mem =
        readBitsAt e.sc.streamBase off e.leafSubEntryBits w s.mem) :
    InitDfsTabValid P lo w totalBits n_clmul e s' :=
  { hv with hvalid3 := hv.hvalid3.congr_ready hready' hdesc_eq hlst_eq }

/-- Worst-case `memoryCost` upper bound for a single level step of `dfsLevelStepGenProg`. -/
@[expose] def dfsStepMaxCost (P : TreeSchedule) (n_clmul : ℕ) : ℕ :=
  100 + ∑ m ∈ Finset.Ico 3 P.depth,
    (routerRoundCostBound P m n_clmul + idCompressorCostBound P (m + 1) n_clmul)

/-- Invariant maintained across `k ∈ [0, depth - 2]` iterations of `dfsLevelStepGenProg`. -/
private def DfsLevelLoopInv (P : TreeSchedule) (lo : LayoutOffsets)
    (w totalBits n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (s1 : Memory.State)
    (k : ℕ) (stL : DfsLevelState) (s : Memory.State) : Prop :=
  k ≤ P.depth - 2 ∧ stL.j = 3 + k ∧ Memory.WellFormed w s ∧ s.frontier = s1.frontier ∧
  InitDfsTabValid P lo w totalBits n_clmul e s ∧
  (∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
    s.mem a = s1.mem a) ∧
  (∀ a, a < e.sc.scratchBase → s.mem a = s1.mem a) ∧
  ((stL.hitTag = 0 ∧ stL.hitPacked = 0 ∧
      (3 + k ≤ P.depth → stL.vRel < 2 ^ cumBranchFrom P 3 (3 + k) ∧
        stL.idJ < 2 ^ P.idBits (3 + k) ∧ stL.rqJ < 2 ^ cumRemFrom P 3 (3 + k)) ∧
      DfsLevelActiveSem P lo w n_clmul e h3 M id3 k stL.vRel stL.idJ stL.rqJ) ∨
    (1 ≤ stL.hitTag ∧ stL.hitTag + 2 < 3 + k ∧ stL.hitPacked < 2 ^ P.idBits 3 ∧
      DfsLevelHitSem P lo w n_clmul e h3 M id3 stL.hitTag stL.hitPacked))

private theorem dfsLevelLoop_inv0 {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} (h3 : 3 ≤ P.depth) (M : ℕ) (id3 : Fin (2 ^ P.idBits 3))
    {s1 : Memory.State} (hwf1 : Memory.WellFormed w s1)
    (hv1 : InitDfsTabValid P lo w totalBits n_clmul e s1) :
    DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 0 ⟨3, 0, 0, id3.val, 0, 0⟩ s1 := by
  refine ⟨Nat.zero_le _, rfl, hwf1, rfl, hv1, fun _ _ _ => rfl, fun _ _ => rfl, Or.inl ?_⟩
  refine ⟨rfl, rfl, fun _ => ?_, fun st u₃ q₃ _ => ⟨fun m h3m hm3 => by omega, fun h3d => ?_⟩⟩
  · simp only [Nat.add_zero, cumBranchFrom, Nat.sub_self, pow_zero, cumRemFrom,
      Finset.Ico_self, Finset.sum_empty]
    exact ⟨Nat.zero_lt_one, id3.isLt, Nat.zero_lt_one⟩
  · simp only [Nat.add_zero, cumBranchFrom, Nat.sub_self, Nat.shiftLeft_zero,
      cumRemFrom, Finset.Ico_self, Finset.sum_empty]
    have hx_eq : st.seeds.levelCoordEquiv 3 (by decide) h3d
        ((st.seeds.levelCoordEquiv 3 (by decide) h3).symm ⟨u₃, id3, q₃⟩) = ⟨u₃, id3, q₃⟩ :=
      Equiv.apply_symm_apply _ _
    exact ⟨by rw [← st.seeds.levelCoordEquiv_node (by decide) h3d, hx_eq],
      congrArg (fun c => c.id.val) hx_eq, congrArg (fun c => c.quot.val) hx_eq⟩

private theorem dfsLevelStep_active_bounds {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_ge : 3 ≤ 3 + k) (hj_le : 3 + k ≤ P.depth)
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) :
    let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
    e.cumBranchBits3 ≤ dj.cumBranchBits ∧
    (dj.cumBranchBits - e.cumBranchBits3) + dj.idBits < w ∧
    Fits w (vRel + (idJ <<< (dj.cumBranchBits - e.cumBranchBits3)) +
      (rqJ <<< ((dj.cumBranchBits - e.cumBranchBits3) + dj.idBits))) ∧
    packRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k)) vRel idJ rqJ < 2 ^ P.idBits 3 ∧
    2 ^ P.idBits 3 < 2 ^ w := by
  have hcb_eq : (mkCanonicalLevelDesc P lo n_clmul (3 + k)).cumBranchBits - e.cumBranchBits3 =
      cumBranchFrom P 3 (3 + k) := hv.he_cb3 ▸ rfl
  have hdj_id : (mkCanonicalLevelDesc P lo n_clmul (3 + k)).idBits = P.idBits (3 + k) :=
    ite_eq_left (by omega)
  have htele := telescoping_coord_bits P (by decide : 1 ≤ 3) hj_ge hj_le
  have hid3_lt_w : P.idBits 3 < w := by
    have := hv.idxBits_lt_w (hj_ge.trans hj_le)
    omega
  have hid3_pow : 2 ^ P.idBits 3 < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hid3_lt_w
  have hpack_lt : packRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k))
      vRel idJ rqJ < 2 ^ P.idBits 3 := htele ▸ packRelCoord_lt hvRel_lt hidJ_lt hrqJ_lt
  refine ⟨hv.he_cb3 ▸ P.cumBranchBits_mono hj_ge, ?_, ?_, hpack_lt, hid3_pow⟩
  · rw [hcb_eq, hdj_id]
    omega
  · rw [hcb_eq, hdj_id]
    exact hpack_lt.trans hid3_pow

private theorem readLevelDesc_eq_ft {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul j : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s) (hj_le : j ≤ P.depth) :
    Memory.FramedTriple w s
      (readLevelDescGenProg ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, j⟩)
      48 ∅ (fun r t => r = mkCanonicalLevelDesc P lo n_clmul j ∧ t = s) := by
  obtain ⟨hld_bd, _⟩ := valid3_levelDesc_pre hv_s.hvalid3 hj_le
  obtain ⟨hdj_pure, _⟩ := valid3_readLevelDesc_pure hv_s.hvalid3 hj_le
  exact (readLevelDesc_framedTriple hv_s.hvalid3.w_eq hv_s.hvalid3.hdesc_rep.fieldBits_pos
    hld_bd hv_s.hvalid3.w_pos hv_s.hvalid3.hready.hfr_st).mono le_rfl fun _ _ h =>
    ⟨h.1.trans (by
      rw [hv_s.hvalid3.w_eq]
      exact hdj_pure), h.2⟩

private theorem dfsLevelStep_pass_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth} {M : ℕ}
    {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State} {stL : DfsLevelState}
    (hk : k < P.depth - 2) (hj_eq : stL.j = 3 + k) (hwf_s : Memory.WellFormed w s)
    (hfr_s : s.frontier = s1.frontier) (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hst_mem : ∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
      s.mem a = s1.mem a)
    (hlow_mem : ∀ a, a < e.sc.scratchBase → s.mem a = s1.mem a)
    (hj1_fit : Fits w (stL.j + 1)) (ht_pos : 1 ≤ stL.hitTag) (ht_lt : stL.hitTag + 2 < 3 + k)
    (hp_lt : stL.hitPacked < 2 ^ P.idBits 3)
    (hhit_sem : DfsLevelHitSem P lo w n_clmul e h3 M id3 stL.hitTag stL.hitPacked) :
    DfsLevelStepPre w (e, stL) s ∧
    Memory.FramedTriple w s (dfsLevelStepGenProg (e, stL)) (dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1)) := by
  have ht_ne : stL.hitTag ≠ 0 := by omega
  have hsb_fr : e.sc.streamBase < s.frontier := by
    have : 0 < packedWords totalBits 1 w := Nat.succ_pos _
    have := hv_s.hvalid3.hready.hfr_st
    omega
  have hw2 : 2 ≤ w := le_trans (by decide) hv_s.hvalid3.three_le_w
  refine ⟨⟨hw2, hsb_fr, hj1_fit, fun h0 => absurd h0 ht_ne⟩, ?_⟩
  dsimp only [dfsLevelStepGenProg]
  rw [ite_eq_right ht_ne]
  framed_triple
  · dsimp only [DfsLevelLoopInv]
    exact ⟨by omega, by omega, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
      Or.inr ⟨ht_pos, by omega, hp_lt, hhit_sem⟩⟩
  · exact le_add_of_le_of_nonneg (by decide : 1 ≤ 100) (Nat.zero_le _)

private theorem dfsLeafProbe_pre_of_valid {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_ge : 3 ≤ 3 + k) (hj_le : 3 + k ≤ P.depth) (hj_lt : ¬ 3 + k < P.depth)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k)) :
    e.dfsScratchOff + (mkCanonicalLevelDesc P lo n_clmul (3 + k)).sub3RelOff +
      (vRel + 1) * ((mkCanonicalLevelDesc P lo n_clmul (3 + k)).nodeHashSeedBits + e.leafSubBits) ≤
        totalBits ∧
    DfsLeafProbePre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩ s := by
  have hj_eq_d : 3 + k = P.depth := by omega
  have hp_bd : e.dfsScratchOff + (mkCanonicalLevelDesc P lo n_clmul (3 + k)).sub3RelOff +
      (vRel + 1) * ((mkCanonicalLevelDesc P lo n_clmul (3 + k)).nodeHashSeedBits + e.leafSubBits) ≤
        totalBits := by
    rw [mkCanonicalLevelDesc_sub3RelOff P lo n_clmul _ hj_ge, hv_s.hvalid3.he_lsb]
    have hsb := (sub3_node_bd hv_s.hvalid3 hj_ge hj_le hvRel_lt).1
    dsimp only [sub3NodeBits] at hsb
    rw [ite_eq_right hj_lt] at hsb
    exact hsb
  have hlsb_w : e.leafSubBits ≤ w := by
    have := hv_s.idxBits_lt_w (hj_ge.trans hj_le)
    have := hv_s.hvalid3.he_sub3
    have hsb0 := (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((numNodes_div_eq_two_pow_cumBranchFrom P hj_ge).symm ▸ Nat.two_pow_pos _)) _).trans
      (sub3RelOff_add_level_le_total P lo.leafSubBits hj_ge hj_le)
    have hst : sub3NodeBits P lo.leafSubBits (3 + k) =
        P.nodeHashSeedBits (3 + k) + lo.leafSubBits := by
      dsimp only [sub3NodeBits]
      rw [ite_eq_right hj_lt]
    rw [hv_s.hvalid3.he_lsb]
    omega
  have hfit_tb := hv_s.hvalid3.hready.hfit_tb
  have hlb := hv_s.hvalid3.hlst_bd
  refine ⟨hp_bd, ?_⟩
  dsimp only [DfsLeafProbePre]
  exact ⟨totalBits, hv_s.hvalid3.w_eq, hv_s.hlsb_pos, hlsb_w,
    valid3_leafSubEntryBits_pos hv_s.hvalid3, hv_s.hlse_w, hv_s.hvalid3.he_lu ▸ hj_eq_d ▸ hidJ_lt,
    hp_bd, by fits, hlb, by fits, hv_s.hvalid3.hready.hfr_st⟩

private theorem dfsLevelStep_leaf_miss_sem {P : TreeSchedule} {lo : LayoutOffsets}
    {w n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth} {M : ℕ}
    {id3 : Fin (2 ^ P.idBits 3)} (hj_le : 3 + k ≤ P.depth) (hj_lt : ¬ 3 + k < P.depth)
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ)
    (hnot : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
        hj_le x).val = idJ →
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le x ∉
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le
          (st.seeds.nodeAt (3 + k) hj_le x)) :
    DfsLevelActiveSem P lo w n_clmul e h3 M id3 (k + 1) vRel idJ rqJ := by
  intro st u₃ q₃ hm
  obtain ⟨hprev, hcur⟩ := hsem st u₃ q₃ hm
  obtain ⟨hn, hid, _⟩ := hcur hj_le
  dsimp only
  generalize (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩ = x at *
  refine ⟨fun m h3m hm_lt hmd => ?_, fun hle => by omega⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt) with rfl | hlt_prev
  · exact Subsingleton.elim hmd hj_le ▸ hnot st u₃ x hm hn hid
  · exact hprev m h3m hlt_prev hmd

private theorem dfsLevelStep_readDesc_call {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ c : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State}
    (hj_le : 3 + k ≤ P.depth) (hc : 48 + c ≤ dfsStepMaxCost P n_clmul)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hk : Memory.FramedTriple w s
      (let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
       let cb3 := dj.cumBranchBits - e.cumBranchBits3
       if 3 + k < e.depth then do
         let found ← dfsInnerProbeProg ⟨e, dj, vRel, idJ⟩
         if found = 1 then
           let packed := vRel + (idJ <<< cb3) + (rqJ <<< (cb3 + dj.idBits))
           pure ⟨3 + k + 1, 3 + k - 2, vRel, idJ, rqJ, packed⟩
         else do
           let cNext ← dfsAdvanceCoordProg ⟨e, dj, 3 + k, ⟨vRel, idJ, rqJ⟩⟩
           pure ⟨3 + k + 1, 0, cNext.node, cNext.id, cNext.quot, 0⟩
       else do
         let found ← dfsLeafProbeProg ⟨e, dj, vRel, idJ⟩
         if found = 1 then
           let packed := vRel + (idJ <<< cb3) + (rqJ <<< (cb3 + dj.idBits))
           pure ⟨3 + k + 1, 3 + k - 2, vRel, idJ, rqJ, packed⟩
         else pure ⟨3 + k + 1, 0, vRel, idJ, rqJ, 0⟩)
      c {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1))) :
    Memory.FramedTriple w s (dfsLevelStepGenProg (e, ⟨3 + k, 0, vRel, idJ, rqJ, 0⟩))
      (dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1)) := by
  dsimp only [dfsLevelStepGenProg]
  rw [ite_eq_left rfl]
  exact (FramedTriple.call_eq (readLevelDesc_eq_ft hv_s hj_le) (Set.empty_subset _) hk).mono
    hc fun _ _ => id

private theorem dfsLevelLoop_step_leaf {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State}
    (hk : k < P.depth - 2) (hj_lt : ¬ 3 + k < P.depth) (hj1_fit : Fits w (3 + k + 1))
    (hwf_s : Memory.WellFormed w s) (hfr_s : s.frontier = s1.frontier)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hst_mem : ∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
      s.mem a = s1.mem a)
    (hlow_mem : ∀ a, a < e.sc.scratchBase → s.mem a = s1.mem a)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k))
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ) :
    let stL : DfsLevelState := ⟨3 + k, 0, vRel, idJ, rqJ, 0⟩
    DfsLevelStepPre w (e, stL) s ∧
    Memory.FramedTriple w s (dfsLevelStepGenProg (e, stL)) (dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1)) := by
  intro stL
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hj_le : 3 + k ≤ P.depth := by omega
  have hj_eq_d : 3 + k = P.depth := by omega
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  obtain ⟨_, hld_pre⟩ := valid3_levelDesc_pre hv_s.hvalid3 hj_le
  obtain ⟨_, hdj_res⟩ := valid3_readLevelDesc_pure hv_s.hvalid3 hj_le
  obtain ⟨hcb_le, hcb_lt, hpack_fit, hpack_lt, _⟩ :=
    dfsLevelStep_active_bounds hj_ge hj_le hv_s hvRel_lt hidJ_lt hrqJ_lt
  have hcb_eq : dj.cumBranchBits - e.cumBranchBits3 = cumBranchFrom P 3 (3 + k) := hv_s.he_cb3 ▸ rfl
  have hdj_id : dj.idBits = P.idBits (3 + k) := ite_eq_left (by omega)
  obtain ⟨hp_bd, hlp_pre⟩ := dfsLeafProbe_pre_of_valid hj_ge hj_le hj_lt hv_s hvRel_lt hidJ_lt
  have hsb_fr : e.sc.streamBase < s.frontier := by
    have : 0 < packedWords totalBits 1 w := Nat.succ_pos _
    have := hv_s.hvalid3.hready.hfr_st
    omega
  have hj_not_e : ¬ 3 + k < e.depth := by
    rw [hv_s.hvalid3.he_depth]
    omega
  have hw2 : 2 ≤ w := le_trans (by decide) hv_s.hvalid3.three_le_w
  refine ⟨⟨hw2, hsb_fr, hj1_fit, fun _ => ?_⟩, ?_⟩
  · dsimp only [stL]
    rw [hdj_res]
    exact ⟨by omega, hld_pre, hcb_le, hcb_lt, hpack_fit,
      fun hlt => absurd hlt hj_not_e, fun _ => hlp_pre⟩
  · refine dfsLevelStep_readDesc_call (c := 4 + 0) hj_le (by
      dsimp only [dfsStepMaxCost]
      omega) hv_s ?_
    rw [ite_eq_right hj_not_e]
    set found := (Memory.spec 0).clientResult s (dfsLeafProbeProg ⟨e, dj, vRel, idJ⟩)
    refine FramedTriple.call_eq (r := found) ((dfsLeafProbe_framedTriple (a := ⟨e, dj, vRel, idJ⟩)
      hv_s.hvalid3.w_eq hv_s.hvalid3.w_pos
      (hv_s.hvalid3.he_lu ▸ hj_eq_d ▸ hidJ_lt) hv_s.hlsb_pos
      (valid3_leafSubEntryBits_pos hv_s.hvalid3)
      hp_bd hv_s.hvalid3.hlst_bd hv_s.hvalid3.hready.hfr_st).mono le_rfl fun _ _ h =>
      ⟨h.2.trans (by
        dsimp only [found]
        rw [clientResult_dfsLeafProbeProg, hv_s.hvalid3.w_eq]), h.1⟩)
      (Set.empty_subset _) ?_
    have hmem_iff := dfsLeafProbe_mem_iff M hj_eq_d hv_s.hvalid3 hM_s hvRel_lt (idJ := idJ)
    by_cases hf1 : found = 1
    · rw [ite_eq_left hf1]
      refine FramedTriple.pure ?_
      dsimp only [DfsLevelLoopInv]
      rw [hcb_eq, hdj_id]
      exact ⟨by omega, by omega, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
        Or.inr ⟨by omega, by omega, hpack_lt, dfsLevelHitSem_of_active h3 M id3 hj_le
          hvRel_lt hsem fun st u₃ x hm hn hid => (hmem_iff st u₃ x hm hn hid).mp hf1⟩⟩
    · rw [ite_eq_right hf1]
      refine FramedTriple.pure ?_
      dsimp only [DfsLevelLoopInv]
      exact ⟨by omega, by omega, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
        Or.inl ⟨rfl, rfl, fun _ => by omega, dfsLevelStep_leaf_miss_sem hj_le hj_lt hsem
          fun st u₃ x hm hn hid hmem => hf1 ((hmem_iff st u₃ x hm hn hid).mpr hmem)⟩⟩

private theorem dfsLevelLoop_step_inner_pre {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_ge : 3 ≤ 3 + k) (hj_lt : 3 + k < P.depth)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k)) :
    DfsInnerProbePre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩ s := by
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  dsimp only [DfsInnerProbePre]
  refine ⟨hv_s.hvalid3.w_eq, fun hcap => ?_⟩
  have hid_dj : dj.idBits = P.idBits (3 + k) := ite_eq_left (by omega)
  have hcap_dj : dj.tableCap = P.tableCap (3 + k) := ite_eq_left (by omega)
  have hp_bd := (sub3_node_bd hv_s.hvalid3 hj_ge hj_lt.le hvRel_lt).1
  rw [← mkCanonicalLevelDesc_sub3RelOff P lo n_clmul _ hj_ge,
    ← mkCanonicalLevelDesc_stride_inner P lo n_clmul _ (by omega) hj_lt] at hp_bd
  have hfit_tb := hv_s.hvalid3.hready.hfit_tb
  exact ⟨totalBits, hid_dj ▸ hidJ_lt,
    hcap_dj ▸ hid_dj ▸ hv_s.two_meta_le_w (hj_ge.trans hj_lt.le) (3 + k) hj_ge hj_lt,
    hp_bd, Nat.lt_of_le_of_lt hp_bd hfit_tb, hv_s.hvalid3.hready.hfr_st⟩

private theorem dfsLevelLoop_step_inner {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State}
    (hk : k < P.depth - 2) (hj_lt : 3 + k < P.depth) (hj1_fit : Fits w (3 + k + 1))
    (hwf_s : Memory.WellFormed w s) (hfr_s : s.frontier = s1.frontier)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hst_mem : ∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
      s.mem a = s1.mem a)
    (hlow_mem : ∀ a, a < e.sc.scratchBase → s.mem a = s1.mem a)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k))
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ) :
    let stL : DfsLevelState := ⟨3 + k, 0, vRel, idJ, rqJ, 0⟩
    DfsLevelStepPre w (e, stL) s ∧
    Memory.FramedTriple w s (dfsLevelStepGenProg (e, stL)) (dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1)) := by
  intro stL
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  obtain ⟨hcb_le, hcb_lt, hpack_fit, hpack_lt, _⟩ :=
    dfsLevelStep_active_bounds hj_ge hj_lt.le hv_s hvRel_lt hidJ_lt hrqJ_lt
  have hcb_eq : dj.cumBranchBits - e.cumBranchBits3 = cumBranchFrom P 3 (3 + k) := hv_s.he_cb3 ▸ rfl
  have hdj_id : dj.idBits = P.idBits (3 + k) := ite_eq_left (by omega)
  have hip_pre := dfsLevelLoop_step_inner_pre hj_ge hj_lt hv_s hvRel_lt hidJ_lt
  obtain ⟨hac_pre, hac_ft⟩ := dfsAdvanceCoord_step_spec M id3 hj_lt hwf_s hv_s.hvalid3
    hM_s hvRel_lt hidJ_lt hrqJ_lt
  have hj_lt_e : 3 + k < e.depth := hv_s.hvalid3.he_depth.symm ▸ hj_lt
  refine ⟨⟨le_trans (by decide) hv_s.hvalid3.three_le_w, Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hv_s.hvalid3.hready.hfr_st, hj1_fit,
      fun _ => ?_⟩, ?_⟩
  · dsimp only [stL]
    rw [(valid3_readLevelDesc_pure hv_s.hvalid3 hj_lt.le).2]
    exact ⟨by omega, (valid3_levelDesc_pre hv_s.hvalid3 hj_lt.le).2, hcb_le, hcb_lt, hpack_fit,
      fun _ => ⟨hip_pre, hac_pre⟩, fun hn => absurd hj_lt_e hn⟩
  · have hterm_le := Finset.single_le_sum (f := fun m => routerRoundCostBound P m n_clmul +
      idCompressorCostBound P (m + 1) n_clmul) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr ⟨hj_ge, hj_lt⟩)
    refine dfsLevelStep_readDesc_call
      (c := 2 + (48 + routerRoundCostBound P (3 + k) n_clmul +
        idCompressorCostBound P (3 + k + 1) n_clmul + 0)) hj_lt.le (by
      dsimp only [dfsStepMaxCost]
      omega) hv_s ?_
    rw [ite_eq_left hj_lt_e]
    set found := (Memory.spec 0).clientResult s (dfsInnerProbeProg ⟨e, dj, vRel, idJ⟩)
    refine FramedTriple.call_eq (r := found) ((dfsInnerProbe_framedTriple (a := ⟨e, dj, vRel, idJ⟩)
      hv_s.hvalid3.w_eq (fun _ => hv_s.hvalid3.w_pos)
      (fun _ => by
        rw [mkCanonicalLevelDesc_sub3RelOff P lo n_clmul _ hj_ge,
          mkCanonicalLevelDesc_stride_inner P lo n_clmul _ (by omega) hj_lt]
        exact (sub3_node_bd hv_s.hvalid3 hj_ge hj_lt.le hvRel_lt).1)
      (fun _ => hv_s.hvalid3.hready.hfr_st)).mono le_rfl fun _ _ h =>
      ⟨h.2.trans (by
        dsimp only [found]
        rw [clientResult_dfsInnerProbeProg, hv_s.hvalid3.w_eq]), h.1⟩)
      (Set.empty_subset _) ?_
    have hmem_iff := dfsInnerProbe_mem_iff (n_clmul := n_clmul) (idJ := idJ) M hj_lt
      hv_s.hvalid3.w_eq hM_s hvRel_lt
    by_cases hf1 : found = 1
    · rw [ite_eq_left hf1]
      refine (FramedTriple.pure ?_).mono (Nat.zero_le _) fun _ _ => id
      dsimp only [DfsLevelLoopInv]
      rw [hcb_eq, hdj_id]
      exact ⟨by omega, by omega, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
        Or.inr ⟨by omega, by omega, hpack_lt, dfsLevelHitSem_of_active h3 M id3 hj_lt.le
          hvRel_lt hsem fun st u₃ x hm hn hid => (hmem_iff st u₃ x hm hn hid).mp hf1⟩⟩
    · rw [ite_eq_right hf1]
      obtain ⟨resAdv, sAdv, _, _, hac_eq_ft, _, hfr_a, hwf_a, hv3_a, hst_a, hlow_a,
        hv_lt, hid_lt, hrq_lt, hmiss_a⟩ := hac_ft.exists_eq
      refine FramedTriple.call_eq hac_eq_ft Set.Subset.rfl (FramedTriple.pure ?_)
      dsimp only [DfsLevelLoopInv]
      exact ⟨by omega, by omega, hwf_a, hfr_a.trans hfr_s, { hv_s with hvalid3 := hv3_a },
        fun a h1 h2 => (hst_a a h1 h2).trans (hst_mem a h1 h2),
        fun a ha => (hlow_a a ha).trans (hlow_mem a ha),
        Or.inl ⟨rfl, rfl, fun _ => ⟨hv_lt, hid_lt, hrq_lt⟩,
          hmiss_a (fun st u₃ x hm hn hid hmem =>
            hf1 ((hmem_iff st u₃ x hm hn hid).mpr hmem)) hsem⟩⟩

/-- Bounded-iteration specification for `dfsLevelLoopProg` from level `3` through `P.depth`. -/
private theorem dfsLevelLoop_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv}
    (h3 : 3 ≤ P.depth) (M : ℕ) (id3 : Fin (2 ^ P.idBits 3))
    {s1 : Memory.State} (hwf1 : Memory.WellFormed w s1)
    (hv1 : InitDfsTabValid P lo w totalBits n_clmul e s1)
    (hM_mem : readBitsAt e.sc.streamBase e.dfsScratchOff
      (sub3TotalBits P lo.leafSubBits) w s1.mem = M) :
    let st₀ : DfsLevelState := ⟨3, 0, 0, id3.val, 0, 0⟩
    let prog := dfsLevelLoopProg ((e, st₀), e.depth - 2)
    iterationSafe dfsLevelStepGenProg DfsLevelStepPre w e (e.depth - 2) st₀ s1 ∧
    Memory.FramedTriple w s1 prog ((P.depth - 2) * dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      fun res s2 =>
        s2.frontier = s1.frontier ∧ Memory.WellFormed w s2 ∧
        InitDfsTabValid P lo w totalBits n_clmul e s2 ∧
        (∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
          s2.mem a = s1.mem a) ∧
        (∀ a, a < e.sc.scratchBase → s2.mem a = s1.mem a) ∧
        res.hitTag ≤ P.depth - 2 ∧ res.hitPacked < 2 ^ P.idBits 3 ∧
        (∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
          Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
          let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
          (res.hitTag = 0 ∧
            ∀ (m : ℕ) (h3m : 3 ≤ m) (hmd : m ≤ P.depth),
              st.seeds.idAt m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd x ∉
                st.nodeDom m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd
                  (st.seeds.nodeAt m hmd x)) ∨
          (1 ≤ res.hitTag ∧
            let j₀ := res.hitTag + 2
            ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
              let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) res.hitPacked
              (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
              (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
              (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
                (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧
              st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
                st.nodeDom j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
                  (st.seeds.nodeAt j₀ hjd x))) := by
  intro st₀ prog
  dsimp only [prog, dfsLevelLoopProg]
  rw [hv1.hvalid3.he_depth, Nat.mul_comm]
  exact FramedTriple.iterate (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1)
    (dfsLevelLoop_inv0 h3 M id3 hwf1 hv1) (fun k hk stL s hinv _ => by
      obtain ⟨_, hj_eq, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem, hor⟩ := hinv
      have hfb_pos := hv_s.hvalid3.hdesc_rep.fieldBits_pos
      have hj1_le_tb : stL.j + 1 ≤ (P.depth + 1) * (24 * e.descFieldBits) := by
        rw [hj_eq]
        stride_omega
      have hdb := hv_s.hvalid3.hdesc_bd
      have hfit_tb := hv_s.hvalid3.hready.hfit_tb
      have hj1_fit : Fits w (stL.j + 1) := by fits
      rcases hor with ⟨ht0, hp0, hbds, hsem⟩ | ⟨ht_pos, ht_lt, hp_lt, hhit_sem⟩
      · have hst_eq : stL = ⟨3 + k, 0, stL.vRel, stL.idJ, stL.rqJ, 0⟩ := by
          cases stL
          simp only at hj_eq ht0 hp0
          subst hj_eq ht0 hp0
          rfl
        rw [hst_eq]
        rw [hst_eq] at hj1_fit
        obtain ⟨hv_lt, hid_lt, hrq_lt⟩ := hbds (by omega)
        have hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits)
            w s.mem = M := by
          rw [← hM_mem]
          exact readBitsAt_congr_of_add_le hv_s.hvalid3.w_pos
            (hv_s.hvalid3.he_sub3 ▸ hv_s.hvalid3.hscratch_bd) hst_mem
        by_cases hj_lt : 3 + k < P.depth
        · exact dfsLevelLoop_step_inner hk hj_lt hj1_fit hwf_s hfr_s hv_s hst_mem hlow_mem hM_s
            hv_lt hid_lt hrq_lt hsem
        · exact dfsLevelLoop_step_leaf hk hj_lt hj1_fit hwf_s hfr_s hv_s hst_mem hlow_mem hM_s
            hv_lt hid_lt hrq_lt hsem
      · exact dfsLevelStep_pass_spec hk hj_eq hwf_s hfr_s hv_s hst_mem hlow_mem hj1_fit
          ht_pos ht_lt hp_lt hhit_sem)
    fun res s2 hend _ => by
      obtain ⟨_, _, hwf2, hfr2, hv2, hst2, hlow2, hor_end⟩ := hend
      refine ⟨hfr2, hwf2, hv2, hst2, hlow2, ?_, ?_, fun st u₃ q₃ hm => ?_⟩
      · rcases hor_end with ⟨ht0, _⟩ | ⟨_, ht_lt, _⟩
        · omega
        · omega
      · rcases hor_end with ⟨_, hp0, _⟩ | ⟨_, _, hp_lt, _⟩
        · rw [hp0]
          exact Nat.two_pow_pos _
        · exact hp_lt
      · rcases hor_end with ⟨ht0, _, _, hsem⟩ | ⟨ht_pos, _, _, hhit_sem⟩
        · exact Or.inl ⟨ht0, fun m h3m hmd => (hsem st u₃ q₃ hm).1 m h3m (by omega) hmd⟩
        · exact Or.inr ⟨ht_pos, hhit_sem st u₃ q₃ hm⟩

/-! ## Section 3: Entry-loop initialization and `initDfsLookupTab_spec` -/

/-- Worst-case `memoryCost` upper bound for `initDfsLookupTabGenProg`. -/
@[expose] def initDfsTabCostBound (P : TreeSchedule) (leafSubBits n_clmul : ℕ) : ℕ :=
  2 ^ (sub3TotalBits P leafSubBits + P.idBits 3) * (8 + (P.depth - 2) * dfsStepMaxCost P n_clmul)

private def DfsEntryAtRep (P : TreeSchedule) (e : DfsEnv) (n_clmul : ℕ)
    (h3 : 3 ≤ P.depth) (i : ℕ) (mem : ℕ → ℕ) : Prop :=
  DfsLookupEntrySpec P e n_clmul h3
    ⟨i &&& (2 ^ P.idBits 3 - 1), by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (i >>> P.idBits 3)
    (readBitsAt e.sc.streamBase (e.dfsTabOff + i * e.dfsEntryBits) e.dfsEntryBits e.sc.w mem)

private theorem initDfsTab_valid_congr_writeBits {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul off len val : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (hoff : off < totalBits)
    (hdisj_desc : off + len ≤ e.descBaseOff ∨
      e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ off)
    (hdisj_lst : off + len ≤ e.leafSubTabOff ∨
      e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ off) :
    let s' : Memory.State :=
      { mem := writeBitsAt e.sc.streamBase off len w s.mem val
        frontier := s.frontier }
    InitDfsTabValid P lo w totalBits n_clmul e s' := by
  have hw_pos := hv.hvalid3.w_pos
  exact hv.congr_ready
    (hv.hvalid3.hready.congr_outside le_rfl fun a ha1 ha2 =>
      writeBitsAt_outside hw_pos hoff _ _
        (hv.hdisj_cl_st.elim (fun _ => by omega) (fun _ => by omega)))
    (fun o _ _ => readBitsAt_writeBitsAt_of_disjoint hw_pos
      (hdisj_desc.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))) _ _)
    (fun o _ _ => readBitsAt_writeBitsAt_of_disjoint hw_pos
      (hdisj_lst.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))) _ _)

private def InitDfsTabEntryInv (P : TreeSchedule) (lo : LayoutOffsets)
    (w totalBits n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth) (s₀ : Memory.State)
    (k idx : ℕ) (s : Memory.State) : Prop :=
  idx = k ∧ k ≤ 2 ^ (e.sub3TotalBits + P.idBits 3) ∧
  Memory.WellFormed w s ∧ s.frontier = s₀.frontier ∧
  InitDfsTabValid P lo w totalBits n_clmul e s ∧
  (∀ off width, off + width ≤ totalBits →
    (off + width ≤ e.dfsScratchOff ∨ e.dfsScratchOff + e.sub3TotalBits ≤ off) →
    (off + width ≤ e.dfsTabOff ∨
      e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ off) →
    readBitsAt e.sc.streamBase off width w s.mem =
      readBitsAt e.sc.streamBase off width w s₀.mem) ∧
  (∀ i < k, DfsEntryAtRep P e n_clmul h3 i s.mem)

private theorem initDfsTabEntry_pack_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (hitTag hitPacked : ℕ)
    (htag_le : hitTag ≤ P.depth - 2) (hp_lt : hitPacked < 2 ^ P.idBits 3)
    (hsem : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
      (hitTag = 0 ∧ ∀ (m : ℕ) (h3m : 3 ≤ m) (hmd : m ≤ P.depth),
        st.seeds.idAt m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd x ∉
          st.nodeDom m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd (st.seeds.nodeAt m hmd x)) ∨
      (1 ≤ hitTag ∧ let j₀ := hitTag + 2
        ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
          let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) hitPacked
          (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
          (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
          (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
            (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧
          st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
            st.nodeDom j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
              (st.seeds.nodeAt j₀ hjd x))) :
    let entry := hitTag + (hitPacked <<< e.tagBits)
    entry < 2 ^ e.dfsEntryBits ∧ Fits w entry ∧
    DfsLookupEntrySpec P e n_clmul h3 id3 M entry := by
  intro entry
  have htag_lt : hitTag < 2 ^ e.tagBits := Nat.lt_of_le_of_lt htag_le hv.hd_lt_tag
  have hent_lt : entry < 2 ^ e.dfsEntryBits := by
    dsimp only [entry]
    rw [hv.he_ent, Nat.shiftLeft_eq, Nat.add_comm e.tagBits, Nat.pow_add]
    stride_omega
  obtain ⟨htag_eq, hpay_eq⟩ :
      entry &&& (2 ^ e.tagBits - 1) = hitTag ∧ entry >>> e.tagBits = hitPacked := by
    dsimp only [entry]
    rw [Nat.add_comm]
    exact pack_unpack_roundtrip htag_lt
  refine ⟨hent_lt, hent_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.hent_w), ?_⟩
  clear_value entry
  subst htag_eq hpay_eq
  dsimp only [DfsLookupEntrySpec]
  rw [hv.hvalid3.w_eq, hv.hvalid3.he_lsb]
  exact ⟨htag_le, hsem⟩

private theorem initDfsTabEntry_step_pre {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth} {s s1 s2 : Memory.State}
    {res : DfsLevelState} (hk : k < 2 ^ (e.sub3TotalBits + P.idBits 3))
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hv2 : InitDfsTabValid P lo w totalBits n_clmul e s2)
    (hs1 : s1 = (Memory.spec 0).clientState s (writeBitsAtGenProg
      (⟨e.sc.streamBase, e.dfsScratchOff, e.sub3TotalBits, w⟩, k >>> P.idBits 3)))
    (hs2 : s2 = (Memory.spec 0).clientState s1 (dfsLevelLoopProg
      ((e, ⟨3, 0, 0, k &&& ((1 <<< P.idBits 3) - 1), 0, 0⟩), e.depth - 2)))
    (hres : res = (Memory.spec 0).clientResult s1 (dfsLevelLoopProg
      ((e, ⟨3, 0, 0, k &&& ((1 <<< P.idBits 3) - 1), 0, 0⟩), e.depth - 2)))
    (hl_safe : iterationSafe dfsLevelStepGenProg DfsLevelStepPre w e (e.depth - 2)
      ⟨3, 0, 0, k &&& ((1 <<< P.idBits 3) - 1), 0, 0⟩ s1)
    (hent_fit : Fits w (res.hitTag + (res.hitPacked <<< e.tagBits))) :
    InitDfsTabEntryStepPre w (e, k) s := by
  have hw_pos := hv_s.hvalid3.w_pos
  have hid3_w : P.idBits 3 < w := by
    have := hv_s.idxBits_lt_w h3
    omega
  have hsub3_w : e.sub3TotalBits ≤ w := by
    have := hv_s.idxBits_lt_w h3
    omega
  have hN_lt_w : 2 ^ (e.sub3TotalBits + P.idBits 3) < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (hv_s.idxBits_lt_w h3)
  have htag_lt_w : e.tagBits < w := hv_s.htag_lt_w
  have htb_k : e.dfsTabOff + (k + 1) * e.dfsEntryBits ≤ totalBits := by
    have := hv_s.htab_bd
    stride_omega
  have hent_pos := hv_s.dfsEntryBits_pos h3
  have hfit_tb := hv_s.hvalid3.hready.hfit_tb
  have hsc_bd := hv_s.hvalid3.hscratch_bd
  have hsub3_pos : 0 < e.sub3TotalBits :=
    hv_s.hvalid3.he_sub3 ▸ sub3TotalBits_pos P lo.leafSubBits h3
  have hw2 : 2 ≤ w := le_trans (by decide) hv_s.hvalid3.three_le_w
  have htb_lt : e.dfsTabOff + k * e.dfsEntryBits < totalBits := by stride_omega
  refine ⟨hv_s.hvalid3.w_eq, hw2, hv_s.hvalid3.he_depth.symm ▸ h3, hv_s.he_id3 ▸ hid3_w,
    htag_lt_w, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk) hN_lt_w,
    ⟨totalBits, rfl, hw_pos, hsub3_w, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsub3_pos) hsc_bd,
      hv_s.hvalid3.hready.hfr_st⟩, ?_⟩
  dsimp only
  rw [hv_s.he_id3, ← hs1, ← hs2, ← hres]
  exact ⟨hl_safe, hent_fit, by fits,
    ⟨totalBits, rfl, hw_pos, hv_s.hent_w, htb_lt, hv2.hvalid3.hready.hfr_st⟩⟩

private theorem initDfsTabEntry_step_preserves {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k entry : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {s₀ s s1 s2 : Memory.State} (hk : k < 2 ^ (e.sub3TotalBits + P.idBits 3))
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hent_lt : entry < 2 ^ e.dfsEntryBits) (hspec_entry : DfsLookupEntrySpec P e n_clmul h3
      ⟨k &&& ((1 <<< P.idBits 3) - 1), by
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (k >>> P.idBits 3) entry)
    (hs1 : s1 =
      { mem := writeBitsAt e.sc.streamBase e.dfsScratchOff e.sub3TotalBits w s.mem
          (k >>> P.idBits 3)
        frontier := s.frontier })
    (hl_st : ∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
      s2.mem a = s1.mem a)
    (hkeep_st : ∀ off width, off + width ≤ totalBits →
      (off + width ≤ e.dfsScratchOff ∨ e.dfsScratchOff + e.sub3TotalBits ≤ off) →
      (off + width ≤ e.dfsTabOff ∨
        e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ off) →
      readBitsAt e.sc.streamBase off width w s.mem =
        readBitsAt e.sc.streamBase off width w s₀.mem)
    (hprev : ∀ i < k, DfsEntryAtRep P e n_clmul h3 i s.mem) :
    let s3 : Memory.State :=
      { mem := writeBitsAt e.sc.streamBase (e.dfsTabOff + k * e.dfsEntryBits)
          e.dfsEntryBits w s2.mem entry
        frontier := s2.frontier }
    (∀ off width, off + width ≤ totalBits →
      (off + width ≤ e.dfsScratchOff ∨ e.dfsScratchOff + e.sub3TotalBits ≤ off) →
      (off + width ≤ e.dfsTabOff ∨
        e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ off) →
      readBitsAt e.sc.streamBase off width w s3.mem =
        readBitsAt e.sc.streamBase off width w s₀.mem) ∧
    (∀ i < k + 1, DfsEntryAtRep P e n_clmul h3 i s3.mem) := by
  have hw_pos := hv_s.hvalid3.w_pos
  have hw_eq := hv_s.hvalid3.w_eq
  have htb_bd := hv_s.htab_bd
  have hk_succ :
      (k + 1) * e.dfsEntryBits ≤ 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits := by
    stride_omega
  have hk_mul : (k + 1) * e.dfsEntryBits = k * e.dfsEntryBits + e.dfsEntryBits := Nat.succ_mul _ _
  refine ⟨fun off width hbd hdis_sc hdis_tb => ?_, fun i hi => ?_⟩
  · have hdis_k : e.dfsTabOff + k * e.dfsEntryBits + e.dfsEntryBits ≤ off ∨
        off + width ≤ e.dfsTabOff + k * e.dfsEntryBits :=
      hdis_tb.elim (fun _ => Or.inr (by omega)) (fun _ => Or.inl (by omega))
    have hs2_rd : readBitsAt e.sc.streamBase off width w s2.mem =
        readBitsAt e.sc.streamBase off width w s1.mem :=
      readBitsAt_congr_of_add_le hw_pos hbd hl_st
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos hdis_k _ _, hs2_rd, hs1,
      readBitsAt_writeBitsAt_of_disjoint hw_pos
        (hdis_sc.elim (fun _ => Or.inr (by omega)) (fun _ => Or.inl (by omega))) _ _,
      hkeep_st off width hbd hdis_sc hdis_tb]
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hi_lt
    · dsimp only [DfsEntryAtRep]
      rw [hw_eq, readBitsAt_writeBitsAt_self _ _ _ _ _ hent_lt]
      have hid_fin : (⟨i &&& (2 ^ P.idBits 3 - 1), by
          rw [Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ P.idBits 3)) =
          ⟨i &&& ((1 <<< P.idBits 3) - 1), by
            rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
        Fin.ext (by simp only [Nat.shiftLeft_eq, one_mul])
      rw [hid_fin]
      exact hspec_entry
    · have hent_pos := hv_s.dfsEntryBits_pos h3
      have hi_lt_tb : e.dfsTabOff + i * e.dfsEntryBits < totalBits := by stride_omega
      have hk_le : e.dfsTabOff + i * e.dfsEntryBits + e.dfsEntryBits ≤
          e.dfsTabOff + k * e.dfsEntryBits := by stride_omega
      have hi_end : e.dfsTabOff + i * e.dfsEntryBits + e.dfsEntryBits ≤
          e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits := by stride_omega
      have hrd_s2 : readBitsAt e.sc.streamBase (e.dfsTabOff + i * e.dfsEntryBits)
          e.dfsEntryBits e.sc.w s2.mem =
          readBitsAt e.sc.streamBase (e.dfsTabOff + i * e.dfsEntryBits)
            e.dfsEntryBits e.sc.w s1.mem := by
        rw [hw_eq]
        exact readBitsAt_congr hw_pos hi_lt_tb hl_st
      dsimp only [DfsEntryAtRep]
      rw [hw_eq, readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hk_le) _ _,
        ← hw_eq, hrd_s2, hs1, hw_eq,
        readBitsAt_writeBitsAt_of_disjoint hw_pos
          (hv_s.hdisj_st_tab.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))) _ _]
      exact hw_eq ▸ hprev i hi_lt

private theorem initDfsTabEntry_step_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth} {s₀ : Memory.State}
    {k idx : ℕ} {s : Memory.State} (hk : k < 2 ^ (e.sub3TotalBits + P.idBits 3))
    (hinv : InitDfsTabEntryInv P lo w totalBits n_clmul e h3 s₀ k idx s) :
    InitDfsTabEntryStepPre w (e, idx) s ∧
    Memory.FramedTriple w s (initDfsTabEntryStepProg (e, idx))
      (8 + (P.depth - 2) * dfsStepMaxCost P n_clmul)
      (Set.Ico e.sc.streamBase (e.sc.streamBase + packedWords totalBits 1 w) ∪
        Set.Ici e.sc.scratchBase)
      (InitDfsTabEntryInv P lo w totalBits n_clmul e h3 s₀ (k + 1)) := by
  obtain ⟨rfl, _, hwf_s, hfr_s, hv_s, hkeep_st, hprev⟩ := hinv
  have hw_pos := hv_s.hvalid3.w_pos
  have hw_eq := hv_s.hvalid3.w_eq
  have hsub3_pos : 0 < e.sub3TotalBits :=
    hv_s.hvalid3.he_sub3 ▸ sub3TotalBits_pos P lo.leafSubBits h3
  have hsub3_w : e.sub3TotalBits ≤ w :=
    Nat.le_trans (Nat.le_add_right _ _) (hv_s.idxBits_lt_w h3).le
  set id3_val := idx &&& ((1 <<< P.idBits 3) - 1)
  set M := idx >>> P.idBits 3
  have hid3_lt : id3_val < 2 ^ P.idBits 3 := by
    dsimp only [id3_val]
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hM_lt : M < 2 ^ e.sub3TotalBits := by
    dsimp only [M]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_comm])
  have hsc_bd := hv_s.hvalid3.hscratch_bd
  have hsc_lt : e.dfsScratchOff < totalBits := by omega
  have hwb1_ft := writeBitsAtGenProg_framedTriple_unit hsub3_w hsc_lt hwf_s
    hv_s.hvalid3.hready.hfr_st (val := M)
  set s1 : Memory.State :=
    { mem := writeBitsAt e.sc.streamBase e.dfsScratchOff e.sub3TotalBits w s.mem M
      frontier := s.frontier }
  have hwf1 : Memory.WellFormed w s1 := hwf_s.writeBitsAt hsub3_w M
  have hv1 := initDfsTab_valid_congr_writeBits (val := M) hv_s hsc_lt
    hv_s.hdisj_st_desc hv_s.hdisj_st_lst
  have hM_s1 :
      readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s1.mem = M :=
    hv_s.hvalid3.he_sub3 ▸ readBitsAt_writeBitsAt_self _ _ _ _ _ hM_lt
  obtain ⟨hl_safe, hl_ft⟩ := dfsLevelLoop_spec h3 M ⟨id3_val, hid3_lt⟩ hwf1 hv1 hM_s1
  obtain ⟨res, s2, hres_eq, hs2_eq, hl_eq_ft, _, hl_fr, hl_wf, hv2, hl_st, _,
    htag_le, hp_lt, hl_sem⟩ := hl_ft.exists_eq
  obtain ⟨hent_lt, hent_fit, hspec_entry⟩ :=
    initDfsTabEntry_pack_spec hv_s M ⟨id3_val, hid3_lt⟩ res.hitTag res.hitPacked
      htag_le hp_lt hl_sem
  have hent_pos := hv_s.dfsEntryBits_pos h3
  have htb_k : e.dfsTabOff + (idx + 1) * e.dfsEntryBits ≤ totalBits := by
    have := hv_s.htab_bd
    stride_omega
  have hk_end_N : e.dfsTabOff + idx * e.dfsEntryBits + e.dfsEntryBits ≤
      e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits := by stride_omega
  have htb_idx_lt : e.dfsTabOff + idx * e.dfsEntryBits < totalBits := by stride_omega
  have hwb2_ft := writeBitsAtGenProg_framedTriple_unit hv_s.hent_w htb_idx_lt
    hl_wf hv2.hvalid3.hready.hfr_st (val := res.hitTag + (res.hitPacked <<< e.tagBits))
  refine ⟨initDfsTabEntry_step_pre (h3 := h3) hk hv_s hv2
      (clientState_writeBitsAtGenProg _ _ _).symm hs2_eq.symm hres_eq.symm hl_safe hent_fit, ?_⟩
  dsimp only [initDfsTabEntryStepProg]
  rw [hv_s.he_id3, hw_eq, show 8 + (P.depth - 2) * dfsStepMaxCost P n_clmul =
      4 + ((P.depth - 2) * dfsStepMaxCost P n_clmul + (4 + 0)) by omega]
  refine FramedTriple.call_eq hwb1_ft Set.subset_union_left ?_
  refine FramedTriple.call_eq hl_eq_ft (fun _ ha => Or.inr ha.2) ?_
  refine FramedTriple.call_eq hwb2_ft Set.subset_union_left ?_
  obtain ⟨hkeep_s3, hentries_s3⟩ := initDfsTabEntry_step_preserves hk hv_s hent_lt hspec_entry rfl
    hl_st hkeep_st hprev
  exact FramedTriple.pure ⟨rfl, hk, hl_wf.writeBitsAt hv_s.hent_w _, hl_fr.trans hfr_s,
    initDfsTab_valid_congr_writeBits hv2 htb_idx_lt
      (hv2.hdisj_tab_desc.imp hk_end_N.trans (·.trans (Nat.le_add_right _ _)))
      (hv2.hdisj_tab_lst.imp hk_end_N.trans (·.trans (Nat.le_add_right _ _))),
    hkeep_s3, hentries_s3⟩

private theorem dfsLookupTabRep_of_entries {P : TreeSchedule} {e : DfsEnv} {n_clmul : ℕ}
    (h3 : 3 ≤ P.depth) {mem : ℕ → ℕ}
    (hall : ∀ i < 2 ^ (e.sub3TotalBits + P.idBits 3), DfsEntryAtRep P e n_clmul h3 i mem) :
    DfsLookupTabRep P e n_clmul mem := by
  intro h3' M hM id3
  obtain rfl : h3' = h3 := Subsingleton.elim _ _
  set i := (M <<< P.idBits 3) + id3.val
  have hi_lt : i < 2 ^ (e.sub3TotalBits + P.idBits 3) := by
    dsimp only [i]
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    stride_omega
  obtain ⟨hi_and, hi_shr⟩ := (pack_unpack_roundtrip id3.isLt :
    i &&& (2 ^ P.idBits 3 - 1) = id3.val ∧ i >>> P.idBits 3 = M)
  have h_i := hall i hi_lt
  dsimp only [DfsEntryAtRep] at h_i
  have hid_fin : (⟨i &&& (2 ^ P.idBits 3 - 1), by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ P.idBits 3)) = id3 := Fin.ext hi_and
  rwa [hi_shr, hid_fin] at h_i

/-- Full functional, frame, safety, and cost specification for `initDfsLookupTabGenProg` across all
`2 ≤ P.depth` (both `P.depth = 2` and `3 ≤ P.depth`). -/
theorem initDfsLookupTab_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s₀ : Memory.State}
    (hw2 : 2 ≤ w) (hwf₀ : Memory.WellFormed w s₀) (he_depth : e.depth = P.depth)
    (hv_imp : 3 ≤ P.depth → InitDfsTabValid P lo w totalBits n_clmul e s₀) :
    let prog := initDfsLookupTabGenProg e
    let S : Set ℕ :=
      Set.Ico e.sc.streamBase (e.sc.streamBase + packedWords totalBits 1 w) ∪
        Set.Ici e.sc.scratchBase
    InitDfsLookupTabPre w e s₀ ∧
    Memory.FramedTriple w s₀ prog (initDfsTabCostBound P lo.leafSubBits n_clmul) S fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (3 ≤ P.depth → InitDfsTabValid P lo w totalBits n_clmul e s') ∧
      DfsLookupTabRep P e n_clmul s'.mem ∧
      (∀ off width, off + width ≤ totalBits →
        (3 ≤ P.depth →
          (off + width ≤ e.dfsScratchOff ∨ e.dfsScratchOff + e.sub3TotalBits ≤ off) ∧
          (off + width ≤ e.dfsTabOff ∨
            e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ off)) →
        readBitsAt e.sc.streamBase off width w s'.mem =
          readBitsAt e.sc.streamBase off width w s₀.mem) := by
  intro prog S
  by_cases h3 : 3 ≤ P.depth
  · have hv0 := hv_imp h3
    have h3_e : 3 ≤ e.depth := he_depth.symm ▸ h3
    have hN_eq : 1 <<< (e.sub3TotalBits + e.idBits3) = 2 ^ (e.sub3TotalBits + P.idBits 3) := by
      rw [hv0.he_id3, Nat.shiftLeft_eq, one_mul]
    have hinv0 : InitDfsTabEntryInv P lo w totalBits n_clmul e h3 s₀ 0 0 s₀ :=
      ⟨rfl, Nat.zero_le _, hwf₀, rfl, hv0, fun _ _ _ _ _ => rfl, fun _ hi => by omega⟩
    obtain ⟨hsafe, hiter_ft⟩ := FramedTriple.iterate
      (InitDfsTabEntryInv P lo w totalBits n_clmul e h3 s₀) hinv0
      (fun k hk idx s hinv _ => initDfsTabEntry_step_spec hk hinv)
      fun _ _ hend _ => hend
    refine ⟨⟨hw2, fun _ => ?_⟩, ?_⟩
    · rw [hv0.he_id3]
      exact ⟨hv0.idxBits_lt_w h3, hsafe⟩
    · unfold prog initDfsLookupTabGenProg initDfsTabEntryLoopProg
      rw [ite_eq_left h3_e, hN_eq]
      refine (FramedTriple.call hiter_ft Set.Subset.rfl fun _ s'
          ⟨_, _, hwf', hfr', hv', hkeep', hall⟩ _ =>
        FramedTriple.pure ⟨hfr', hwf', fun _ => hv',
          dfsLookupTabRep_of_entries h3 hall, fun off width hbd hcond =>
          hkeep' off width hbd (hcond h3).1 (hcond h3).2⟩).mono (by
        dsimp only [initDfsTabCostBound]
        rw [← hv0.hvalid3.he_sub3, Nat.mul_comm, Nat.add_zero]) fun _ _ => id
  · have h3_not_e : ¬ 3 ≤ e.depth := he_depth.symm ▸ h3
    refine ⟨⟨hw2, fun h3e => absurd h3e h3_not_e⟩, ?_⟩
    unfold prog initDfsLookupTabGenProg
    rw [ite_eq_right h3_not_e]
    exact ((FramedTriple.pure ⟨rfl, hwf₀, fun h3' => absurd h3' h3,
      fun h3' => absurd h3' h3, fun _ _ _ _ => rfl⟩).mono
      (Nat.zero_le _) fun _ _ => id).frame_mono (Set.empty_subset _)

/-! ## Section 4: Non-vacuity witnesses (`initDfsLookupTab_spec`, `dfsLevelStepGenProg`) -/

private example :
    ∃ (P : TreeSchedule) (w totalBits n_clmul : ℕ) (e : DfsEnv) (s : Memory.State),
      3 ≤ P.depth ∧ InitDfsLookupTabPre w e s ∧
      Memory.FramedTriple w s (initDfsLookupTabGenProg e)
        (initDfsTabCostBound P e.leafSubBits n_clmul)
        (Set.Ico e.sc.streamBase (e.sc.streamBase + packedWords totalBits 1 w) ∪
          Set.Ici e.sc.scratchBase)
        fun _ s' => DfsLookupTabRep P e n_clmul s'.mem := by
  obtain ⟨P, lo, B, W, s, hd4, hcap32, hid3, hid4, hn4, hmeta3, _, hB_bd, hs3_le, hBW,
    hpk_st, hwf, hv3, _⟩ := InitDfsTabValid3.exists_witness
  let e := mkCanonicalDfsEnv P W 0 (B + 4) (B + 8) 1 0 W 0 (120 * W) (123 * W) 1 (121 * W) W
  have hs3_eq : e.sub3TotalBits = sub3TotalBits P 1 :=
    hv3.he_sub3.trans (congrArg (sub3TotalBits P) hv3.he_lsb.symm)
  have htag_eq : Nat.clog 2 (P.cap + P.depth + 2) = 6 := hcap32 ▸ hd4 ▸ (by decide)
  have hent_eq : Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3 = 8 :=
    htag_eq ▸ hid3 ▸ (by decide)
  have htab_bd : e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ B * W := by
    dsimp only [e, mkCanonicalDfsEnv]
    rw [htag_eq, hid3]
    have := Nat.mul_le_mul_right W hB_bd
    have := Nat.mul_le_mul_left (2 ^ (sub3TotalBits P 1 + 2)) (by omega : 8 ≤ W)
    stride_omega
  have hch_eq : e.leafChooseUn * e.leafU = 2 := by
    rw [show e.leafChooseUn * e.leafU =
        (2 ^ P.idBits P.depth).choose (P.nLow P.depth) * 2 ^ P.idBits P.depth from rfl,
      hd4, hid4, hn4]
    decide
  have hv : InitDfsTabValid P lo W (B * W) 1 e s :=
    { hvalid3 := hv3, he_cb3 := rfl, he_id3 := rfl, he_ent := rfl,
      hd_lt_tag := (hd4 ▸ (by decide : 4 - 2 < 2 ^ 6) : P.depth - 2 < 2 ^ 6).trans_eq
        (congrArg (2 ^ ·) htag_eq.symm),
      htag_lt_w := htag_eq.trans_lt (by omega), hent_w := hent_eq.trans_le (by omega),
      hlsb_pos := Nat.one_pos, hlse_w := le_rfl,
      h2_meta_w := fun _ => hmeta3,
      htab_bd := htab_bd, hdisj_cl_st := Or.inr (le_of_eq_of_le (Nat.zero_add _) hpk_st),
      hdisj_st_tab := Or.inl (hs3_eq.symm ▸ (by omega : 120 * W + sub3TotalBits P 1 ≤ 123 * W)),
      hdisj_st_desc := Or.inr (hd4.symm ▸ (by omega : 0 + (4 + 1) * (24 * W) ≤ 120 * W)),
      hdisj_tab_desc := Or.inr (hd4.symm ▸ (by omega : 0 + (4 + 1) * (24 * W) ≤ 123 * W)),
      hdisj_st_lst := Or.inl (hs3_eq.symm ▸ (by omega : 120 * W + sub3TotalBits P 1 ≤ 121 * W)),
      hdisj_tab_lst := Or.inr (hch_eq ▸ (by omega : 121 * W + 2 * W ≤ 123 * W)) }
  obtain ⟨hpre, hft⟩ := initDfsLookupTab_spec (by omega : 2 ≤ W) hwf rfl fun _ => hv
  exact ⟨P, W, B * W, 1, e, s, by omega, hpre,
    hv3.he_lsb ▸ hft.mono le_rfl fun _ _ ⟨_, _, _, hrep, _⟩ => hrep⟩

private example :
    ∃ (w : ℕ) (e2 e3 : DfsEnv) (s0 s3 : Memory.State),
      InitDfsLookupTabPre w e2 s0 ∧
      (Memory.spec 0).clientState s0 (initDfsLookupTabGenProg e2) = s0 ∧
      memoryCost (initDfsLookupTabGenProg e2) s0 = 0 ∧
      DfsLevelStepPre w (e3, ⟨3, 0, 0, 1, 0, 0⟩) s3 ∧
      (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨3, 0, 0, 1, 0, 0⟩)) =
        ⟨4, 1, 0, 1, 0, 1 <<< 2⟩ ∧
      DfsLevelStepPre w (e3, ⟨4, 1, 0, 1, 0, 4⟩) s3 ∧
      (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨4, 1, 0, 1, 0, 4⟩)) =
        ⟨5, 1, 0, 1, 0, 4⟩ := by
  let e2 : DfsEnv := ⟨⟨64, 0, 0, 0, 1, 0, 0⟩, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let e3 : DfsEnv := ⟨⟨64, 0, 0, 0, 1, 0, 0⟩, 3, 128, 64, 0, 2, 0, 1, 0, 0, 2, 4, 1, 3, 4, 64, 1⟩
  let s3 : Memory.State :=
    ⟨fun a => if a = 0 then 1 else if a = 1 then 1 <<< 5 else if a = 74 then 2 else
      if a = 78 then 2 else 0, 128⟩
  have hdj : (Memory.spec 0).clientResult s3 (readLevelDescGenProg ⟨0, 128, 64, 64, 3⟩) =
      ⟨2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    obtain ⟨_, _, hres⟩ := readLevelDesc_state_and_cost ⟨0, 128, 64, 64, 3⟩ s3
    rw [hres]
    dsimp only [readLevelDescPure]
    congr 1
    all_goals decide
  have hstep3 : (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨3, 0, 0, 1, 0, 0⟩)) =
      ⟨4, 1, 0, 1, 0, 1 <<< 2⟩ := by
    dsimp only [dfsLevelStepGenProg]
    rw [ite_eq_left rfl, StateTransitionSpec.clientResult_bind, hdj,
      (readLevelDesc_state_and_cost _ s3).1, ite_eq_right (by decide : ¬ 3 < e3.depth),
      StateTransitionSpec.clientResult_bind, clientResult_dfsLeafProbeProg,
      clientState_dfsLeafProbeProg]
    have hl : (if readBitsAt 0 0 1 64 s3.mem < 3 then
        if 0 < readBitsAt 0 (64 + (readBitsAt 0 0 1 64 s3.mem * 4 + 1) * 1) 1 64 s3.mem
        then 1 else 0 else 0) = 1 := by decide
    simp only [e3, Nat.zero_add, Nat.add_zero, Nat.zero_mul]
    rw [hl, ite_eq_left rfl, StateTransitionSpec.clientResult_pure]
    decide
  have hstep4 : (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨4, 1, 0, 1, 0, 4⟩)) =
      ⟨5, 1, 0, 1, 0, 4⟩ := by
    dsimp only [dfsLevelStepGenProg]
    rw [ite_eq_right (by decide), StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  have he2_noop : initDfsLookupTabGenProg e2 = pure () := by
    dsimp only [initDfsLookupTabGenProg]
    exact ite_eq_right (by decide)
  refine ⟨64, e2, e3, ⟨fun _ => 0, 1⟩, s3, ⟨by decide, fun h => absurd h (by decide)⟩,
    he2_noop ▸ rfl, he2_noop ▸ memoryCost_pure () _,
    ⟨by decide, by decide, by decide, fun _ => ?_⟩, hstep3,
    ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩, hstep4⟩
  · rw [hdj]
    refine ⟨by decide, ⟨6272, rfl, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, fun h => absurd h (by decide),
      fun _ => ⟨128, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabInit
end
