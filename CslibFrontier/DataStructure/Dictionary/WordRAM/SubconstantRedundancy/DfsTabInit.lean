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

private abbrev DfsLevelTuple := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private abbrev DfsLevelState.toTuple (s : DfsLevelState) : DfsLevelTuple :=
  (((s.j, s.hitTag), (s.vRel, s.idJ)), (s.rqJ, s.hitPacked))

/-- Faithful `6`-word register encoding of `DfsLevelState`. -/
private def encDfsLevelState : DfsLevelState ↪ (Fin 6 → ℕ) :=
  ⟨fun s => WordEncoding.encode s.toTuple, fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
    have := WordEncoding.encode.injective h
    simp only [DfsLevelState.toTuple, Prod.mk.injEq] at this
    rcases this with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    rfl⟩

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
    obtain ⟨hw2, _, hj1_fit, h0_imp⟩ := h
    have h2_lt : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos hw2)
    try rw [(readLevelDesc_state_and_cost _ s).1] at *
    try rw [clientState_dfsInnerProbeProg] at *
  all_goals first
    | exact hj1_fit
    | exact Nat.lt_of_succ_lt h2_lt
    | ( have ht0 : st.hitTag = 0 := by assumption
        obtain ⟨hj2, hld_pre, hcb_le, hcb_lt, hpack_fit, hin_imp, hlf_imp⟩ := h0_imp ht0
        have hcb_fit := hcb_lt.trans Nat.lt_two_pow_self
        first
        | exact hld_pre | exact hcb_le | exact hpack_fit | exact hcb_fit
        | omega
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
    fun ⟨_, st⟩ s => Decidable.byCases (p := st.hitTag = 0)
      (fun h => by
        rw [dfsLevelStepGenProg, ite_eq_left h, memoryCost_bind',
          (readLevelDesc_state_and_cost _ s).2.1]
        exact Nat.le_add_right_of_le (by decide))
      fun h => by
        rw [dfsLevelStepGenProg, ite_eq_right h]
        exact one_le_memoryCost_liftBind ..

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
  · exact h.1 ▸ h.2.2.2.2.2.2.1
  · exact Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos h.2.1)
  · exact Nat.shiftLeft_eq 1 _ ▸ (Nat.one_mul _).symm ▸ Nat.one_le_two_pow
  · exact Nat.shiftLeft_eq 1 _ ▸ (Nat.one_mul _).symm ▸
      Nat.pow_lt_pow_right Nat.one_lt_two h.2.2.2.1
  · exact Nat.le_of_succ_le h.2.2.1
  · exact h.1 ▸ h.2.2.2.2.2.2.2.1
  · exact h.1 ▸ h.2.2.2.2.2.2.2.2.2.1
  · exact h.1 ▸ h.2.2.2.2.2.2.2.2.1
  · exact h.1 ▸ h.2.2.2.2.2.2.2.2.2.2
  · exact h.2.2.2.2.2.1

/-- Bounded iteration of `initDfsTabEntryStepProg` across `fuel` entries starting from `idx₀`. -/
private def initDfsTabEntryLoopProg : (DfsEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((e, idx₀), fuel) => iterate initDfsTabEntryStepProg e fuel idx₀

private theorem realizes_initDfsTabEntryLoop :
    Realizes .exact initDfsTabEntryLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, idx₀), fuel) s =>
        iterationSafe initDfsTabEntryStepProg InitDfsTabEntryStepPre w e fuel idx₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_initDfsTabEntryStep
    fun ⟨_, _⟩ _ => by
      rw [initDfsTabEntryStepProg, memoryCost_bind', memoryCost_writeBitsAtGenProg]
      exact Nat.le_add_right_of_le (by decide)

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
  · exact Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos h.1)
  · exact Nat.shiftLeft_eq 1 _ ▸ (Nat.one_mul _).symm ▸
      Nat.pow_lt_pow_right Nat.one_lt_two (h.2 (Nat.not_lt.mp hc)).1
  · exact (h.2 (Nat.not_lt.mp hc)).1.trans Nat.lt_two_pow_self
  · exact Nat.shiftLeft_eq 1 _ ▸ (Nat.one_mul _).symm ▸ (h.2 (Nat.not_lt.mp hc)).2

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
    e.sub3TotalBits + P.idBits 3 < w :=
  (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_mul_of_pos_right _ (hv.dfsEntryBits_pos h3)).trans_lt
      ((Nat.le_add_left _ _).trans_lt (hv.htab_bd.trans_lt hv.hvalid3.hready.hfit_tb)))

private theorem InitDfsTabValid.two_meta_le_w {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (h3 : 3 ≤ P.depth)
    (j : ℕ) (hj3 : 3 ≤ j) (hjd : j < P.depth) :
    2 * P.tableCap j * (P.idBits j + 4) ≤ w := by
  rcases eq_or_lt_of_le hj3 with rfl | hj4
  · exact hv.h2_meta_w hjd
  · have hcb : cumBranchFrom P 3 j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (P.branchBits_pos 3 (by omega)))
        (P.cumBranchBits_mono (by omega : 4 ≤ j))))
    have hst := (Nat.mul_le_mul_right (sub3NodeBits P lo.leafSubBits j)
      ((numNodes_div_eq_two_pow_cumBranchFrom P hj3).symm ▸ Nat.le_self_pow hcb 2)).trans
      ((Nat.le_add_left _ _).trans (sub3RelOff_add_level_le_total P lo.leafSubBits hj3 hjd.le))
    rw [sub3NodeBits, ite_eq_left hjd, ← hv.hvalid3.he_sub3] at hst
    exact (Nat.mul_assoc _ _ _ ▸ Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)).trans
      (hst.trans ((Nat.le_add_right _ _).trans (hv.idxBits_lt_w h3).le))

private theorem valid3_leafSubEntryBits_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 0 < e.leafSubEntryBits := by
  have hd2 := P.two_le_depth
  have hnh : P.nHigh P.depth ≤ 2 ^ P.idBits P.depth := by
    rw [TreeSchedule.nHigh, ite_eq_right (by omega)]
    exact P.nHigh_le_two_pow_idBits P.depth (by omega) le_rfl
  let subIdx : Fin ((2 ^ P.idBits P.depth).choose (P.nLow P.depth)) :=
    ⟨0, Nat.choose_pos ((P.nLow_le_nHigh P.depth).trans hnh)⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (((Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth)
    (P.nLow P.depth)).symm subIdx).property.symm ▸ P.nLow_pos (le_rfl (a := P.depth)))
  exact Nat.pos_of_ne_zero fun h0 => Nat.not_lt.mpr
    (Nat.succ_le_of_lt (h0 ▸ (hv.hsub_tab subIdx u).mpr hu))
    (Nat.lt_of_lt_of_eq (h0 ▸ readBitsAt_lt e.sc.streamBase
      (e.leafSubTabOff + (subIdx.val * (2 ^ P.idBits P.depth) + u.val) * e.leafSubEntryBits)
      e.leafSubEntryBits w s.mem) (pow_zero 2))

private theorem valid3_levelDesc_pre {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul j : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) (hj : j ≤ P.depth) :
    e.descBaseOff + (j + 1) * (24 * e.descFieldBits) ≤ totalBits ∧
    LevelDescAccessPre w ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, j⟩ s :=
  have hbd := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)) _).trans
    hv.hdesc_bd
  ⟨hbd, totalBits, hv.w_eq, hv.hdesc_rep.fieldBits_pos, hv.hfb_w, hbd,
    hbd.trans_lt hv.hready.hfit_tb, hv.hready.hfr_st⟩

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
  refine ⟨Nat.zero_le _, rfl, hwf1, rfl, hv1, fun _ _ _ => rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl,
    fun _ => ?_, fun st u₃ q₃ _ => ⟨fun _ _ _ => by omega, fun h3d => ?_⟩⟩⟩
  · simp only [Nat.add_zero, cumBranchFrom, Nat.sub_self, pow_zero, cumRemFrom, Ico_self, sum_empty]
    exact ⟨Nat.zero_lt_one, id3.isLt, Nat.zero_lt_one⟩
  · simp only [Nat.add_zero, cumBranchFrom, Nat.sub_self, Nat.shiftLeft_zero, cumRemFrom,
      Ico_self, sum_empty]
    have hx := Equiv.apply_symm_apply (st.seeds.levelCoordEquiv 3 (by decide) h3d) ⟨u₃, id3, q₃⟩
    exact ⟨by rw [← st.seeds.levelCoordEquiv_node (by decide) h3d, hx],
      congrArg (·.id.val) hx, congrArg (·.quot.val) hx⟩

private theorem dfsLeafProbe_pre_of_valid {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_ge : 3 ≤ 3 + k) (hj_le : 3 + k ≤ P.depth) (hj_lt : ¬ 3 + k < P.depth)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k)) :
    e.dfsScratchOff + (mkCanonicalLevelDesc P lo n_clmul (3 + k)).sub3RelOff +
      (vRel + 1) * ((mkCanonicalLevelDesc P lo n_clmul (3 + k)).nodeHashSeedBits + e.leafSubBits) ≤
        totalBits ∧
    DfsLeafProbePre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩ s := by
  have hp_bd := (sub3_node_bd hv_s.hvalid3 hj_ge hj_le hvRel_lt).1
  rw [sub3NodeBits, ite_eq_right hj_lt, ← mkCanonicalLevelDesc_sub3RelOff P lo n_clmul _ hj_ge,
    ← hv_s.hvalid3.he_lsb] at hp_bd
  have hsb0 := (Nat.le_mul_of_pos_left _ ((numNodes_div_eq_two_pow_cumBranchFrom P hj_ge).symm ▸
    Nat.two_pow_pos _)).trans ((Nat.le_add_left _ _).trans
    (sub3RelOff_add_level_le_total P lo.leafSubBits hj_ge hj_le))
  rw [sub3NodeBits, ite_eq_right hj_lt, ← hv_s.hvalid3.he_sub3, ← hv_s.hvalid3.he_lsb] at hsb0
  exact ⟨hp_bd, totalBits, hv_s.hvalid3.w_eq, hv_s.hlsb_pos,
    (Nat.le_add_left _ _).trans (hsb0.trans ((Nat.le_add_right _ _).trans
      (hv_s.idxBits_lt_w (hj_ge.trans hj_le)).le)),
    valid3_leafSubEntryBits_pos hv_s.hvalid3, hv_s.hlse_w,
    hv_s.hvalid3.he_lu ▸ (Nat.le_antisymm hj_le (Nat.not_lt.mp hj_lt)) ▸ hidJ_lt,
    hp_bd, hp_bd.trans_lt hv_s.hvalid3.hready.hfit_tb, hv_s.hvalid3.hlst_bd,
    hv_s.hvalid3.hlst_bd.trans_lt hv_s.hvalid3.hready.hfit_tb, hv_s.hvalid3.hready.hfr_st⟩

private theorem dfsLevelStep_active_branch {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State}
    (hk : k < P.depth - 2) (hj_le : 3 + k ≤ P.depth) (hj1_fit : Fits w (3 + k + 1))
    (hwf_s : Memory.WellFormed w s) (hfr_s : s.frontier = s1.frontier)
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hst_mem : ∀ a, e.sc.streamBase ≤ a → a < e.sc.streamBase + packedWords totalBits 1 w →
      s.mem a = s1.mem a)
    (hlow_mem : ∀ a, a < e.sc.scratchBase → s.mem a = s1.mem a)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k))
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ)
    (hin : 3 + k < e.depth →
      DfsInnerProbePre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩ s ∧
      DfsAdvanceCoordPre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), 3 + k,
        ⟨vRel, idJ, rqJ⟩⟩ s)
    (hlf : ¬ 3 + k < e.depth →
      DfsLeafProbePre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩ s)
    {probe : Memory.Prog ℕ} {missP : Memory.Prog DfsLevelState} {cP cM : ℕ}
    (hc : 48 + (cP + cM) ≤ dfsStepMaxCost P n_clmul)
    (hbranch_eq :
      let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
      let cb3 := dj.cumBranchBits - e.cumBranchBits3
      ((if 3 + k < e.depth then do
          let found ← dfsInnerProbeProg ⟨e, dj, vRel, idJ⟩
          if found = 1 then
            pure ⟨3 + k + 1, 3 + k - 2, vRel, idJ, rqJ,
              vRel + (idJ <<< cb3) + (rqJ <<< (cb3 + dj.idBits))⟩
          else do
            let cNext ← dfsAdvanceCoordProg ⟨e, dj, 3 + k, ⟨vRel, idJ, rqJ⟩⟩
            pure ⟨3 + k + 1, 0, cNext.node, cNext.id, cNext.quot, 0⟩
        else do
          let found ← dfsLeafProbeProg ⟨e, dj, vRel, idJ⟩
          if found = 1 then
            pure ⟨3 + k + 1, 3 + k - 2, vRel, idJ, rqJ,
              vRel + (idJ <<< cb3) + (rqJ <<< (cb3 + dj.idBits))⟩
          else pure ⟨3 + k + 1, 0, vRel, idJ, rqJ, 0⟩) : Memory.Prog DfsLevelState) =
      (do
        let found ← probe
        if found = 1 then
          pure ⟨3 + k + 1, 3 + k - 2, vRel, idJ, rqJ,
            vRel + (idJ <<< cb3) + (rqJ <<< (cb3 + dj.idBits))⟩
        else missP))
    (hP_ft : Memory.FramedTriple w s probe cP ∅
      fun r t => r = (Memory.spec 0).clientResult s probe ∧ t = s)
    (hiff : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
        hj_le x).val = idJ →
      ((Memory.spec 0).clientResult s probe = 1 ↔
        st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_le x ∈ st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
            hj_le (st.seeds.nodeAt (3 + k) hj_le x)))
    (hmiss : (Memory.spec 0).clientResult s probe ≠ 1 →
      Memory.FramedTriple w s missP cM
        {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
          e.sc.scratchBase ≤ a}
        (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1))) :
    let stL : DfsLevelState := ⟨3 + k, 0, vRel, idJ, rqJ, 0⟩
    DfsLevelStepPre w (e, stL) s ∧
    Memory.FramedTriple w s (dfsLevelStepGenProg (e, stL)) (dfsStepMaxCost P n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1)) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  obtain ⟨hld_bd, hld_pre⟩ := valid3_levelDesc_pre hv_s.hvalid3 hj_le
  have hcb_eq : dj.cumBranchBits - e.cumBranchBits3 = cumBranchFrom P 3 (3 + k) := hv_s.he_cb3 ▸ rfl
  have hdj_id : dj.idBits = P.idBits (3 + k) := ite_eq_left (by omega)
  have htele := telescoping_coord_bits P (by decide : 1 ≤ 3) hj_ge hj_le
  have hpack_lt := htele ▸ packRelCoord_lt hvRel_lt hidJ_lt hrqJ_lt
  have hid3_w := (Nat.le_add_left _ _).trans_lt (hv_s.idxBits_lt_w h3)
  refine ⟨⟨le_trans (by decide) hv_s.hvalid3.three_le_w,
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hv_s.hvalid3.hready.hfr_st,
      hj1_fit, fun _ => by
        dsimp only
        rw [(readLevelDesc_state_and_cost _ s).2.2, hv_s.hvalid3.w_eq,
          hv_s.hvalid3.hdesc_rep (3 + k) hj_le]
        exact ⟨by omega, hv_s.hvalid3.w_eq ▸ hld_pre, hv_s.he_cb3 ▸ P.cumBranchBits_mono hj_ge,
          hcb_eq.symm ▸ hdj_id.symm ▸ (Nat.le_add_right _ _).trans_lt (htele.symm ▸ hid3_w),
          hcb_eq.symm ▸ hdj_id.symm ▸ hpack_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two hid3_w),
          hin, hlf⟩⟩, ?_⟩
  dsimp only [dfsLevelStepGenProg]
  rw [ite_eq_left rfl]
  refine (FramedTriple.call_eq ((readLevelDesc_framedTriple hv_s.hvalid3.w_eq
    hv_s.hvalid3.hdesc_rep.fieldBits_pos hld_bd hv_s.hvalid3.w_pos
    hv_s.hvalid3.hready.hfr_st).mono le_rfl fun _ _ h =>
      ⟨h.1.trans (hv_s.hvalid3.w_eq.symm ▸ hv_s.hvalid3.hdesc_rep (3 + k) hj_le), h.2⟩)
    (Set.empty_subset _) ?_).mono hc fun _ _ => id
  rw [hbranch_eq]
  refine FramedTriple.call_eq hP_ft (Set.empty_subset _) (Decidable.byCases (fun hf1 => by
      rw [ite_eq_left hf1]
      refine FramedTriple.pure ?_
      dsimp only [DfsLevelLoopInv]
      rw [hcb_eq, hdj_id]
      exact ⟨hk, rfl, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem, Or.inr ⟨by omega, by omega, hpack_lt,
        dfsLevelHitSem_of_active h3 M id3 hj_le hvRel_lt hsem
          fun st u₃ x hm hn hid => (hiff st u₃ x hm hn hid).mp hf1⟩⟩)
    fun hf1 => (ite_eq_right hf1).symm ▸ hmiss hf1)

private theorem dfsLevelLoop_step_active {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)} {s1 s : Memory.State}
    (hk : k < P.depth - 2) (hj1_fit : Fits w (3 + k + 1)) (hwf_s : Memory.WellFormed w s)
    (hfr_s : s.frontier = s1.frontier) (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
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
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hj_le : 3 + k ≤ P.depth := by omega
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  by_cases hj_lt : 3 + k < P.depth
  · have hp_bd := (sub3_node_bd hv_s.hvalid3 hj_ge hj_lt.le hvRel_lt).1
    rw [← mkCanonicalLevelDesc_sub3RelOff P lo n_clmul _ hj_ge,
      ← mkCanonicalLevelDesc_stride_inner P lo n_clmul _ (by omega) hj_lt] at hp_bd
    obtain ⟨hac_pre, hac_ft⟩ := dfsAdvanceCoord_step_spec M id3 hj_lt hwf_s hv_s.hvalid3
      hM_s hvRel_lt hidJ_lt hrqJ_lt
    have hdj_id : dj.idBits = P.idBits (3 + k) := ite_eq_left (by omega)
    have hmem_iff := dfsInnerProbe_mem_iff (n_clmul := n_clmul) (idJ := idJ) M hj_lt
      hv_s.hvalid3.w_eq hM_s hvRel_lt
    exact dfsLevelStep_active_branch hk hj_le hj1_fit hwf_s hfr_s hv_s hst_mem hlow_mem
      hvRel_lt hidJ_lt hrqJ_lt hsem
      (fun _ => ⟨⟨hv_s.hvalid3.w_eq, fun _ => ⟨totalBits, hdj_id ▸ hidJ_lt,
        show 2 * dj.tableCap * (dj.idBits + 4) ≤ w from
          (show dj.tableCap = P.tableCap (3 + k) from ite_eq_left (by omega)) ▸ hdj_id ▸
            hv_s.two_meta_le_w h3 (3 + k) hj_ge hj_lt,
        hp_bd, hp_bd.trans_lt hv_s.hvalid3.hready.hfit_tb, hv_s.hvalid3.hready.hfr_st⟩⟩, hac_pre⟩)
      (fun hn => absurd (hv_s.hvalid3.he_depth.symm ▸ hj_lt) hn)
      ((show 48 + (2 + (48 + routerRoundCostBound P (3 + k) n_clmul +
        idCompressorCostBound P (3 + k + 1) n_clmul + 0)) ≤ 100 +
        (routerRoundCostBound P (3 + k) n_clmul + idCompressorCostBound P (3 + k + 1) n_clmul)
        by omega).trans (Nat.add_le_add_left (single_le_sum (f := fun m =>
          routerRoundCostBound P m n_clmul + idCompressorCostBound P (m + 1) n_clmul)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨hj_ge, hj_lt⟩)) 100))
      (ite_eq_left (hv_s.hvalid3.he_depth.symm ▸ hj_lt))
      ((dfsInnerProbe_framedTriple (a := ⟨e, dj, vRel, idJ⟩) hv_s.hvalid3.w_eq
        (fun _ => hv_s.hvalid3.w_pos) (fun _ => hp_bd) (fun _ => hv_s.hvalid3.hready.hfr_st)).mono
        le_rfl fun _ _ h =>
        ⟨h.2.trans (hv_s.hvalid3.w_eq ▸ (clientResult_dfsInnerProbeProg _ s).symm), h.1⟩)
      hmem_iff fun hf1 => by
        obtain ⟨_, _, _, _, hac_eq_ft, _, hfr_a, hwf_a, hv3_a, hst_a, hlow_a,
          hv_lt, hid_lt, hrq_lt, hmiss_a⟩ := hac_ft.exists_eq
        exact FramedTriple.call_eq hac_eq_ft Set.Subset.rfl (FramedTriple.pure
          ⟨hk, rfl, hwf_a, hfr_a.trans hfr_s, { hv_s with hvalid3 := hv3_a },
            fun a h1 h2 => (hst_a a h1 h2).trans (hst_mem a h1 h2),
            fun a ha => (hlow_a a ha).trans (hlow_mem a ha),
            Or.inl ⟨rfl, rfl, fun _ => ⟨hv_lt, hid_lt, hrq_lt⟩, hmiss_a (fun st u₃ x hm hn hid
              hmem => hf1 ((hmem_iff st u₃ x hm hn hid).mpr hmem)) hsem⟩⟩)
  · have hj_eq_d : 3 + k = P.depth := Nat.le_antisymm hj_le (Nat.not_lt.mp hj_lt)
    obtain ⟨hp_bd, hlp_pre⟩ := dfsLeafProbe_pre_of_valid hj_ge hj_le hj_lt hv_s hvRel_lt hidJ_lt
    have hmem_iff := dfsLeafProbe_mem_iff M hj_eq_d hv_s.hvalid3 hM_s hvRel_lt (idJ := idJ)
    exact dfsLevelStep_active_branch hk hj_le hj1_fit hwf_s hfr_s hv_s hst_mem hlow_mem
      hvRel_lt hidJ_lt hrqJ_lt hsem (fun hlt => absurd hlt (hv_s.hvalid3.he_depth.symm ▸ hj_lt))
      (fun _ => hlp_pre) (le_add_of_le_of_nonneg (by decide : 48 + (4 + 0) ≤ 100) (Nat.zero_le _))
      (ite_eq_right (hv_s.hvalid3.he_depth.symm ▸ hj_lt))
      ((dfsLeafProbe_framedTriple (a := ⟨e, dj, vRel, idJ⟩) hv_s.hvalid3.w_eq
        hv_s.hvalid3.w_pos (hv_s.hvalid3.he_lu ▸ hj_eq_d ▸ hidJ_lt) hv_s.hlsb_pos
        (valid3_leafSubEntryBits_pos hv_s.hvalid3) hp_bd hv_s.hvalid3.hlst_bd
        hv_s.hvalid3.hready.hfr_st).mono le_rfl fun _ _ h =>
        ⟨h.2.trans (hv_s.hvalid3.w_eq ▸ (clientResult_dfsLeafProbeProg _ s).symm), h.1⟩)
      hmem_iff fun hf1 => FramedTriple.pure ⟨hk, rfl, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
        Or.inl ⟨rfl, rfl, fun _ => by omega, fun st u₃ q₃ hm =>
          ⟨fun m h3m hm_lt hmd => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt)).elim
            (fun hm_eq => by
              subst hm_eq
              exact fun hmem => hf1 ((hmem_iff st u₃ _ hm ((hsem st u₃ q₃ hm).2 hj_le).1
                ((hsem st u₃ q₃ hm).2 hj_le).2.1).mpr hmem))
            (fun hlt_prev => (hsem st u₃ q₃ hm).1 m h3m hlt_prev hmd), fun _ => by omega⟩⟩⟩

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
  dsimp only [dfsLevelLoopProg]
  rw [hv1.hvalid3.he_depth, Nat.mul_comm]
  exact FramedTriple.iterate (DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1)
    (dfsLevelLoop_inv0 h3 M id3 hwf1 hv1)
    (fun k hk stL s ⟨_, hj_eq, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem, hor⟩ _ => by
      have hj1_fit : Fits w (stL.j + 1) := ((show stL.j + 1 ≤ P.depth + 1 by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide)
          hv_s.hvalid3.hdesc_rep.fieldBits_pos))).trans_lt
        ((Nat.le_add_left _ _).trans_lt
          (hv_s.hvalid3.hdesc_bd.trans_lt hv_s.hvalid3.hready.hfit_tb))
      rcases hor with ⟨ht0, hp0, hbds, hsem⟩ | ⟨ht_pos, ht_lt, hp_lt, hhit_sem⟩
      · rcases stL with ⟨j, ht, v, idJ, rq, hp⟩
        subst hj_eq ht0 hp0
        obtain ⟨hv_lt, hid_lt, hrq_lt⟩ := hbds (by omega)
        exact dfsLevelLoop_step_active hk hj1_fit hwf_s hfr_s hv_s hst_mem hlow_mem
          (hM_mem ▸ readBitsAt_congr_of_add_le hv_s.hvalid3.w_pos
            (hv_s.hvalid3.he_sub3 ▸ hv_s.hvalid3.hscratch_bd) hst_mem)
          hv_lt hid_lt hrq_lt hsem
      · have hsb_fr : e.sc.streamBase < s.frontier :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hv_s.hvalid3.hready.hfr_st
        refine ⟨⟨le_trans (by decide) hv_s.hvalid3.three_le_w, hsb_fr, hj1_fit,
          fun h0 => absurd h0 (Nat.ne_of_gt ht_pos)⟩, ?_⟩
        dsimp only [dfsLevelStepGenProg]
        rw [ite_eq_right (Nat.ne_of_gt ht_pos)]
        exact (FramedTriple.read_bind hsb_fr (FramedTriple.pure (c := 0)
          (a := { stL with j := stL.j + 1 })
          (Q := DfsLevelLoopInv P lo w totalBits n_clmul e h3 M id3 s1 (k + 1))
          ⟨hk, congrArg (· + 1) hj_eq, hwf_s, hfr_s, hv_s, hst_mem, hlow_mem,
            Or.inr ⟨ht_pos, Nat.lt_succ_of_lt ht_lt, hp_lt, hhit_sem⟩⟩)).mono
          (le_add_of_le_of_nonneg (by decide : 0 + 1 ≤ 100) (Nat.zero_le _)) fun _ _ => id)
    fun _ _ ⟨_, _, hwf2, hfr2, hv2, hst2, hlow2, hor⟩ _ =>
      ⟨hfr2, hwf2, hv2, hst2, hlow2,
        hor.elim (fun h => h.1.symm ▸ Nat.zero_le _) fun h => by omega,
        hor.elim (fun h => h.2.1.symm ▸ Nat.two_pow_pos _) fun h => h.2.2.1,
        fun st u₃ q₃ hm => hor.elim
          (fun h => Or.inl ⟨h.1, fun m h3m hmd => (h.2.2.2 st u₃ q₃ hm).1 m h3m (by omega) hmd⟩)
          fun h => Or.inr ⟨h.1, h.2.2.2 st u₃ q₃ hm⟩⟩

/-! ## Section 3: Entry-loop initialization and `initDfsLookupTab_spec` -/

/-- Worst-case `memoryCost` upper bound for `initDfsLookupTabGenProg`. -/
@[expose] def initDfsTabCostBound (P : TreeSchedule) (leafSubBits n_clmul : ℕ) : ℕ :=
  2 ^ (sub3TotalBits P leafSubBits + P.idBits 3) * (8 + (P.depth - 2) * dfsStepMaxCost P n_clmul)

private def entryId3 (P : TreeSchedule) (i : ℕ) : Fin (2 ^ P.idBits 3) :=
  ⟨i &&& (2 ^ P.idBits 3 - 1),
    Nat.and_two_pow_sub_one_eq_mod _ _ ▸ Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private def DfsEntryAtRep (P : TreeSchedule) (e : DfsEnv) (n_clmul : ℕ)
    (h3 : 3 ≤ P.depth) (i : ℕ) (mem : ℕ → ℕ) : Prop :=
  DfsLookupEntrySpec P e n_clmul h3 (entryId3 P i) (i >>> P.idBits 3)
    (readBitsAt e.sc.streamBase (e.dfsTabOff + i * e.dfsEntryBits) e.dfsEntryBits e.sc.w mem)

private theorem initDfsTab_valid_congr_writeBits {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul off len val : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid P lo w totalBits n_clmul e s) (hoff : off < totalBits)
    (hdisj_desc : off + len ≤ e.descBaseOff ∨
      e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ off)
    (hdisj_lst : off + len ≤ e.leafSubTabOff ∨
      e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ off) :
    InitDfsTabValid P lo w totalBits n_clmul e
      { mem := writeBitsAt e.sc.streamBase off len w s.mem val, frontier := s.frontier } :=
  hv.congr_ready
    (hv.hvalid3.hready.congr_outside le_rfl fun _ _ _ => writeBitsAt_outside hv.hvalid3.w_pos hoff
      _ _ (hv.hdisj_cl_st.elim (fun _ => by omega) fun _ => by omega))
    (fun _ _ _ => readBitsAt_writeBitsAt_of_disjoint hv.hvalid3.w_pos
      (hdisj_desc.elim (fun _ => Or.inl (by omega)) fun _ => Or.inr (by omega)) _ _)
    (fun _ _ _ => readBitsAt_writeBitsAt_of_disjoint hv.hvalid3.w_pos
      (hdisj_lst.elim (fun _ => Or.inl (by omega)) fun _ => Or.inr (by omega)) _ _)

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
    hitTag + (hitPacked <<< e.tagBits) < 2 ^ e.dfsEntryBits ∧
    Fits w (hitTag + (hitPacked <<< e.tagBits)) ∧
    DfsLookupEntrySpec P e n_clmul h3 id3 M (hitTag + (hitPacked <<< e.tagBits)) := by
  have htag_lt : hitTag < 2 ^ e.tagBits := Nat.lt_of_le_of_lt htag_le hv.hd_lt_tag
  have hent_lt : hitTag + (hitPacked <<< e.tagBits) < 2 ^ e.dfsEntryBits :=
    hv.he_ent ▸ Nat.add_comm e.tagBits _ ▸ Nat.pow_add 2 _ _ ▸ Nat.add_comm hitTag _ ▸
      Nat.shiftLeft_eq hitPacked _ ▸
        (Nat.add_lt_add_left htag_lt _).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hp_lt)
  obtain ⟨htag_eq, hpay_eq⟩ :=
    Nat.add_comm hitTag _ ▸ pack_unpack_roundtrip (q := hitPacked) htag_lt
  refine ⟨hent_lt, hent_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.hent_w), ?_⟩
  generalize hitTag + (hitPacked <<< e.tagBits) = entry at htag_eq hpay_eq ⊢
  subst htag_eq hpay_eq
  dsimp only [DfsLookupEntrySpec]
  rw [hv.hvalid3.w_eq, hv.hvalid3.he_lsb]
  exact ⟨htag_le, hsem⟩

private theorem initDfsTabEntry_step_preserves {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k entry : ℕ} {e : DfsEnv} {h3 : 3 ≤ P.depth}
    {s₀ s s1 s2 : Memory.State} (hk : k < 2 ^ (e.sub3TotalBits + P.idBits 3))
    (hv_s : InitDfsTabValid P lo w totalBits n_clmul e s)
    (hent_lt : entry < 2 ^ e.dfsEntryBits)
    (hspec_entry : DfsLookupEntrySpec P e n_clmul h3 (entryId3 P k) (k >>> P.idBits 3) entry)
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
  subst hs1
  have hstep {off width} (hbd : off + width ≤ totalBits)
      (hd1 : e.dfsScratchOff + e.sub3TotalBits ≤ off ∨ off + width ≤ e.dfsScratchOff)
      (hd2 : e.dfsTabOff + k * e.dfsEntryBits + e.dfsEntryBits ≤ off ∨
        off + width ≤ e.dfsTabOff + k * e.dfsEntryBits) :=
    (readBitsAt_writeBitsAt_of_disjoint hv_s.hvalid3.w_pos hd2 s2.mem entry).trans
      ((readBitsAt_congr_of_add_le hv_s.hvalid3.w_pos hbd hl_st).trans
        (readBitsAt_writeBitsAt_of_disjoint hv_s.hvalid3.w_pos hd1 s.mem (k >>> P.idBits 3)))
  refine ⟨fun off width hbd hdis_sc hdis_tb =>
      (hstep hbd hdis_sc.symm (hdis_tb.imp (·.trans (Nat.le_add_right _ _))
        ((Nat.add_assoc e.dfsTabOff _ _ ▸
          Nat.add_le_add_left (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hk) e.dfsTabOff).trans
            ·)).symm).trans
        (hkeep_st off width hbd hdis_sc hdis_tb), fun i hi => ?_⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hi_lt
  · rw [DfsEntryAtRep, hv_s.hvalid3.w_eq, readBitsAt_writeBitsAt_self _ _ _ _ _ hent_lt]
    exact hspec_entry
  · have hi_end := Nat.add_assoc e.dfsTabOff _ _ ▸ Nat.add_le_add_left
      (Nat.succ_mul _ e.dfsEntryBits ▸ Nat.mul_le_mul_right _ (hi_lt.trans hk)) e.dfsTabOff
    rw [DfsEntryAtRep, hv_s.hvalid3.w_eq, hstep (hi_end.trans hv_s.htab_bd)
      (hv_s.hdisj_st_tab.imp (·.trans (Nat.le_add_right _ _)) (hi_end.trans ·))
      (Or.inr (Nat.add_assoc e.dfsTabOff _ _ ▸
        Nat.add_le_add_left (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hi_lt) _))]
    exact hv_s.hvalid3.w_eq ▸ hprev i hi_lt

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
  have hidx_w := hv_s.idxBits_lt_w h3
  have hsub3_w : e.sub3TotalBits ≤ w := (Nat.le_add_right _ _).trans hidx_w.le
  set M := idx >>> P.idBits 3
  have hsc_lt := (Nat.lt_add_of_pos_right (hv_s.hvalid3.he_sub3 ▸
    sub3TotalBits_pos P lo.leafSubBits h3)).trans_le hv_s.hvalid3.hscratch_bd
  obtain ⟨hl_safe, hl_ft⟩ := dfsLevelLoop_spec h3 M (entryId3 P idx) (hwf_s.writeBitsAt hsub3_w M)
    (initDfsTab_valid_congr_writeBits (val := M) hv_s hsc_lt hv_s.hdisj_st_desc hv_s.hdisj_st_lst)
    (hv_s.hvalid3.he_sub3 ▸ readBitsAt_writeBitsAt_self _ _ _ _ _
      (show idx >>> P.idBits 3 < _ from Nat.shiftRight_eq_div_pow idx _ ▸ Nat.div_lt_of_lt_mul
        (Nat.pow_add 2 _ _ ▸ Nat.add_comm e.sub3TotalBits _ ▸ hk)))
  obtain ⟨res, s2, hres_eq, hs2_eq, hl_eq_ft, _, hl_fr, hl_wf, hv2, hl_st, _,
    htag_le, hp_lt, hl_sem⟩ := hl_ft.exists_eq
  obtain ⟨hent_lt, hent_fit, hspec_entry⟩ :=
    initDfsTabEntry_pack_spec hv_s M (entryId3 P idx) res.hitTag res.hitPacked htag_le hp_lt hl_sem
  have hk_end_N := Nat.add_assoc e.dfsTabOff _ _ ▸
    Nat.add_le_add_left (Nat.succ_mul _ e.dfsEntryBits ▸ Nat.mul_le_mul_right _ hk) e.dfsTabOff
  have htb_idx_lt :=
    (Nat.lt_add_of_pos_right (hv_s.dfsEntryBits_pos h3)).trans_le (hk_end_N.trans hv_s.htab_bd)
  refine ⟨⟨hv_s.hvalid3.w_eq, le_trans (by decide) hv_s.hvalid3.three_le_w,
      hv_s.hvalid3.he_depth.symm ▸ h3, hv_s.he_id3 ▸ (Nat.le_add_left _ _).trans_lt hidx_w,
      hv_s.htag_lt_w, (Nat.succ_le_of_lt hk).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hidx_w),
      ⟨totalBits, rfl, hv_s.hvalid3.w_pos, hsub3_w, hsc_lt, hv_s.hvalid3.hready.hfr_st⟩, by
        dsimp only
        rw [hv_s.he_id3, Nat.shiftLeft_eq, one_mul, clientState_writeBitsAtGenProg]
        dsimp only
        rw [show idx &&& (2 ^ P.idBits 3 - 1) = (entryId3 P idx).val from rfl,
          show idx >>> P.idBits 3 = M from rfl, hs2_eq, hres_eq]
        exact ⟨hl_safe, hent_fit, htb_idx_lt.trans hv_s.hvalid3.hready.hfit_tb,
          totalBits, rfl, hv_s.hvalid3.w_pos, hv_s.hent_w, htb_idx_lt, hv2.hvalid3.hready.hfr_st⟩⟩,
    ?_⟩
  dsimp only [initDfsTabEntryStepProg]
  rw [hv_s.he_id3, Nat.shiftLeft_eq, one_mul, hv_s.hvalid3.w_eq,
    show 8 + (P.depth - 2) * dfsStepMaxCost P n_clmul =
      4 + ((P.depth - 2) * dfsStepMaxCost P n_clmul + (4 + 0)) by omega]
  have ⟨hkeep_s3, hentries_s3⟩ := initDfsTabEntry_step_preserves hk hv_s hent_lt hspec_entry rfl
    hl_st hkeep_st hprev
  exact FramedTriple.call_eq
    (writeBitsAtGenProg_framedTriple_unit hsub3_w hsc_lt hwf_s hv_s.hvalid3.hready.hfr_st)
    Set.subset_union_left (FramedTriple.call_eq hl_eq_ft (fun _ ha => Or.inr ha.2)
      (FramedTriple.call_eq (writeBitsAtGenProg_framedTriple_unit hv_s.hent_w htb_idx_lt hl_wf
        hv2.hvalid3.hready.hfr_st (val := res.hitTag + (res.hitPacked <<< e.tagBits)))
        Set.subset_union_left (FramedTriple.pure ⟨rfl, hk, hl_wf.writeBitsAt hv_s.hent_w _,
          hl_fr.trans hfr_s, initDfsTab_valid_congr_writeBits hv2 htb_idx_lt
            (hv2.hdisj_tab_desc.imp hk_end_N.trans (·.trans (Nat.le_add_right _ _)))
            (hv2.hdisj_tab_lst.imp hk_end_N.trans (·.trans (Nat.le_add_right _ _))),
          hkeep_s3, hentries_s3⟩)))

private theorem dfsLookupTabRep_of_entries {P : TreeSchedule} {e : DfsEnv} {n_clmul : ℕ}
    (h3 : 3 ≤ P.depth) {mem : ℕ → ℕ}
    (hall : ∀ i < 2 ^ (e.sub3TotalBits + P.idBits 3), DfsEntryAtRep P e n_clmul h3 i mem) :
    DfsLookupTabRep P e n_clmul mem := by
  intro h3' M hM id3
  obtain rfl : h3' = h3 := Subsingleton.elim _ _
  obtain ⟨hi_and, hi_shr⟩ := pack_unpack_roundtrip (q := M) id3.isLt
  have h_i := hall ((M <<< P.idBits 3) + id3.val) (Nat.shiftLeft_eq M _ ▸ Nat.pow_add 2 _ _ ▸
    (Nat.add_lt_add_left id3.isLt _).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hM))
  rw [DfsEntryAtRep, show entryId3 P _ = id3 from Fin.ext hi_and, hi_shr] at h_i
  exact h_i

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
  by_cases h3 : 3 ≤ P.depth
  · have hv0 := hv_imp h3
    obtain ⟨hsafe, hiter_ft⟩ := FramedTriple.iterate
      (InitDfsTabEntryInv P lo w totalBits n_clmul e h3 s₀)
      ⟨rfl, Nat.zero_le _, hwf₀, rfl, hv0, fun _ _ _ _ _ => rfl,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      (fun _ hk _ _ hinv _ => initDfsTabEntry_step_spec hk hinv) fun _ _ hend _ => hend
    refine ⟨⟨hw2, fun _ => hv0.he_id3.symm ▸ ⟨hv0.idxBits_lt_w h3, hsafe⟩⟩, ?_⟩
    dsimp only [initDfsLookupTabGenProg, initDfsTabEntryLoopProg]
    rw [ite_eq_left (he_depth.symm ▸ h3), hv0.he_id3, Nat.shiftLeft_eq, one_mul]
    exact (FramedTriple.call hiter_ft Set.Subset.rfl fun _ _
        ⟨_, _, hwf', hfr', hv', hkeep', hall⟩ _ =>
      FramedTriple.pure ⟨hfr', hwf', fun _ => hv', dfsLookupTabRep_of_entries h3 hall,
        fun off width hbd hcond => hkeep' off width hbd (hcond h3).1 (hcond h3).2⟩).mono
      (by rw [initDfsTabCostBound, ← hv0.hvalid3.he_sub3, Nat.mul_comm, Nat.add_zero])
      fun _ _ => id
  · refine ⟨⟨hw2, fun h3e => absurd (he_depth ▸ h3e) h3⟩, ?_⟩
    dsimp only [initDfsLookupTabGenProg]
    rw [ite_eq_right (he_depth.symm ▸ h3)]
    exact FramedTriple.pure ⟨rfl, hwf₀, fun h3' => absurd h3' h3,
      fun h3' => absurd h3' h3, fun _ _ _ _ => rfl⟩

/-! ## Section 4: Non-vacuity witnesses (`initDfsLookupTab_spec`, `dfsLevelStepGenProg`) -/

private example :
    ∃ (P : TreeSchedule) (w totalBits n_clmul : ℕ) (e : DfsEnv) (s : Memory.State),
      3 ≤ P.depth ∧ InitDfsLookupTabPre w e s ∧
      Memory.FramedTriple w s (initDfsLookupTabGenProg e)
        (initDfsTabCostBound P e.leafSubBits n_clmul)
        (Set.Ico e.sc.streamBase (e.sc.streamBase + packedWords totalBits 1 w) ∪
          Set.Ici e.sc.scratchBase)
        fun _ s' => DfsLookupTabRep P e n_clmul s'.mem := by
  have hle {a b : ℕ} (h : a - b = 0) : a ≤ b := Nat.sub_eq_zero_iff_le.mp h
  have hlt {a b : ℕ} (h : (a + 1) - b = 0) : a < b := Nat.sub_eq_zero_iff_le.mp h
  obtain ⟨P, lo, B, W, s, hd4, hcap32, hid3, hid4, hn4, hmeta3, h248, hB_bd, hs3_le, hBW,
    hpk_st, hwf, hv3, _⟩ := InitDfsTabValid3.exists_witness
  let e := mkCanonicalDfsEnv P W 0 (B + 4) (B + 8) 1 0 W 0 (120 * W) (123 * W) 1 (121 * W) W
  have hs3_eq : e.sub3TotalBits = sub3TotalBits P 1 :=
    hv3.he_sub3.trans (congrArg (sub3TotalBits P) hv3.he_lsb.symm)
  have htag_eq : Nat.clog 2 (P.cap + P.depth + 2) = 6 := hcap32 ▸ hd4 ▸ (by decide)
  have h8W : 8 ≤ W := (hle rfl : 8 ≤ 248).trans h248
  have h120_121 : 120 * W + sub3TotalBits P 1 ≤ 121 * W :=
    (Nat.add_le_add_left (hs3_le.trans hBW.le) _).trans_eq (Nat.succ_mul 120 W).symm
  have h120_desc : 0 + (4 + 1) * (24 * W) ≤ 120 * W :=
    le_of_eq ((Nat.zero_add _).trans (Nat.mul_assoc 5 24 W).symm)
  have htab_bd : e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ B * W := by
    dsimp only [e, mkCanonicalDfsEnv]
    rw [htag_eq, hid3]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h8W) _).trans
      ((Nat.add_mul 123 _ W).symm.le.trans (Nat.mul_le_mul_right W hB_bd))
  have hch_eq : e.leafChooseUn * e.leafU = 2 := by
    change (2 ^ P.idBits P.depth).choose (P.nLow P.depth) * 2 ^ P.idBits P.depth = 2
    rw [hd4, hid4, hn4]
    rfl
  have hv : InitDfsTabValid P lo W (B * W) 1 e s :=
    { hvalid3 := hv3, he_cb3 := rfl, he_id3 := rfl, he_ent := rfl,
      hd_lt_tag := (hd4 ▸ (hlt rfl : 4 - 2 < 2 ^ 6) : P.depth - 2 < 2 ^ 6).trans_eq
        (congrArg (2 ^ ·) htag_eq.symm),
      htag_lt_w := htag_eq.trans_lt (Nat.lt_of_lt_of_le (hlt rfl : 6 < 248) h248),
      hent_w := (congrArg₂ (· + ·) htag_eq hid3).trans_le h8W,
      hlsb_pos := Nat.one_pos, hlse_w := le_rfl, h2_meta_w := fun _ => hmeta3,
      htab_bd := htab_bd, hdisj_cl_st := Or.inr (le_of_eq_of_le (Nat.zero_add _) hpk_st),
      hdisj_st_tab := Or.inl (hs3_eq.symm ▸ h120_121.trans (Nat.mul_le_mul_right W (hle rfl))),
      hdisj_st_desc := Or.inr (hd4.symm ▸ h120_desc),
      hdisj_tab_desc := Or.inr (hd4.symm ▸ h120_desc.trans (Nat.mul_le_mul_right W (hle rfl))),
      hdisj_st_lst := Or.inl (hs3_eq.symm ▸ h120_121),
      hdisj_tab_lst := Or.inr (hch_eq ▸ le_of_eq (Nat.add_mul 121 2 W).symm) }
  obtain ⟨hpre, hft⟩ := initDfsLookupTab_spec ((hle rfl : 2 ≤ 248).trans h248) hwf rfl fun _ => hv
  exact ⟨P, W, B * W, 1, e, s, hd4.symm ▸ hle rfl, hpre,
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
  have hle {a b : ℕ} (h : a - b = 0) : a ≤ b := Nat.sub_eq_zero_iff_le.mp h
  have hlt {a b : ℕ} (h : (a + 1) - b = 0) : a < b := Nat.sub_eq_zero_iff_le.mp h
  let e2 : DfsEnv := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let e3 : DfsEnv := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 3, 32, 16, 0, 2, 0, 1, 0, 0, 2, 4, 1, 3, 4, 16, 1⟩
  let s3 : Memory.State :=
    ⟨fun a => if a = 0 then 1 else if a = 1 then 32 else if a = 74 then 2 else
      if a = 78 then 2 else 0, 128⟩
  have hite {p : Prop} [Decidable p] {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
      (if p then a else b) < 2 ^ 16 :=
    Decidable.byCases (fun h => (ite_eq_left h).symm ▸ ha) (fun h => (ite_eq_right h).symm ▸ hb)
  have hrb (k : ℕ) :
      readBitsAt 0 (32 + 3 * (24 * 16) + k * 16) 16 16 s3.mem = s3.mem (74 + k) := by
    have ha : s3.mem (74 + k) < 2 ^ 16 :=
      hite (hlt rfl) (hite (hlt rfl) (hite (hlt rfl) (hite (hlt rfl) (hlt rfl))))
    rw [show 32 + 3 * (24 * 16) + k * 16 = (74 + k) * 16 by omega]
    simp only [readBitsAt, readBitSlice, Nat.mul_div_cancel _ (hlt rfl : 0 < 16),
      Nat.mul_mod_left, Nat.sub_zero, min_self, Nat.sub_self, pow_zero, Nat.and_zero,
      Nat.zero_shiftLeft, Nat.xor_zero, Nat.shiftRight_zero, Nat.zero_add,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
  have hdj : (Memory.spec 0).clientResult s3 (readLevelDescGenProg ⟨0, 32, 16, 16, 3⟩) =
      ⟨2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [(readLevelDesc_state_and_cost ⟨0, 32, 16, 16, 3⟩ s3).2.2]
    dsimp only [readLevelDescPure]
    simp only [hrb]
    rfl
  have hstep3 : (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨3, 0, 0, 1, 0, 0⟩)) =
      ⟨4, 1, 0, 1, 0, 1 <<< 2⟩ := by
    dsimp only [dfsLevelStepGenProg]
    rw [ite_eq_left rfl, StateTransitionSpec.clientResult_bind, hdj,
      (readLevelDesc_state_and_cost _ s3).1, ite_eq_right (Nat.not_lt.mpr le_rfl),
      StateTransitionSpec.clientResult_bind, clientResult_dfsLeafProbeProg,
      clientState_dfsLeafProbeProg]
    have hl : (if readBitsAt 0 0 1 16 s3.mem < 3 then
        if 0 < readBitsAt 0 (16 + (readBitsAt 0 0 1 16 s3.mem * 4 + 1) * 1) 1 16 s3.mem
        then 1 else 0 else 0) = 1 := by decide
    simp only [e3, Nat.zero_add, Nat.add_zero, Nat.zero_mul]
    rw [hl, ite_eq_left rfl, StateTransitionSpec.clientResult_pure]
    rfl
  have hstep4 : (Memory.spec 0).clientResult s3 (dfsLevelStepGenProg (e3, ⟨4, 1, 0, 1, 0, 4⟩)) =
      ⟨5, 1, 0, 1, 0, 4⟩ := by
    dsimp only [dfsLevelStepGenProg]
    rw [ite_eq_right Nat.one_ne_zero, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  have he2_noop : initDfsLookupTabGenProg e2 = pure () := by
    dsimp only [initDfsLookupTabGenProg]
    exact ite_eq_right (Nat.not_le.mpr (hlt rfl))
  refine ⟨16, e2, e3, ⟨fun _ => 0, 1⟩, s3, ⟨hle rfl, fun h => absurd h (Nat.not_le.mpr (hlt rfl))⟩,
    he2_noop ▸ rfl, he2_noop ▸ memoryCost_pure () _,
    ⟨hle rfl, Nat.zero_lt_succ _, hlt rfl, fun _ => ?_⟩, hstep3,
    ⟨hle rfl, Nat.zero_lt_succ _, hlt rfl, fun h => absurd h Nat.one_ne_zero⟩, hstep4⟩
  · rw [hdj]
    dsimp only [e3, s3]
    refine ⟨hle rfl, ⟨1568, rfl, hlt rfl, le_rfl, hle rfl, hlt rfl, hle rfl⟩,
      Nat.zero_le _, hlt rfl, hlt rfl, fun h => absurd h (Nat.not_lt.mpr le_rfl),
      fun _ => ⟨32, rfl, Nat.one_pos, hle rfl, Nat.one_pos, hle rfl, hlt rfl,
        hle rfl, hlt rfl, hle rfl, hlt rfl, hle rfl⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabInit
end
