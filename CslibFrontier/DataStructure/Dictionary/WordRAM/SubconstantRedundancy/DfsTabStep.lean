/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe

/-!
# Subtree Probing and Single-Edge Advance for DFS Table Initialization

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.6,
`arXiv:2310.20536v1`). Implements the `O(1)` per-level probing and single-edge coordinate
advance subroutines over `DfsProbe` and `DfsLevelDesc`:

* **SWAR inner probe (`dfsInnerProbeProg`)**: reads `metaWord` at `(vRel, idJ)` in `dfsScratchOff`,
  clears high metadata bits per lane so arbitrary scratch patterns satisfy `SwarFindEqPre`, and
  delegates to `swarFindEqGenProg` (`cost ≤ 2`, read-only `∅`).
* **Leaf probe (`dfsLeafProbeProg`)**: reads the ranked leaf subset index in `dfsScratchOff` and
  checks membership in `leafSubTabOff` (`cost ≤ 4`, read-only `∅`).
* **Single-edge advance (`dfsAdvanceCoordProg`)**: reads the successor `LevelDesc`, builds
  `StepCoordParams` via `buildStepCoordGenProg`, and executes `stepCoordFwdGenProg`.
* **Validity & semantic invariants (`InitDfsTabValid3`, `DfsLevelActiveSem`, `DfsLevelHitSem`)**:
  level-3 disjointness bundle, semantic active/hit predicates, and `dfsAdvanceCoord_step_spec`.

## Main definitions

* `DfsNodeProbeArgs`, `DfsInnerProbePre`, `dfsInnerProbeProg`: `49`-word probe arguments,
  precondition, and `O(1)` SWAR inner-node lookup program.
* `DfsLeafProbePre`, `dfsLeafProbeProg`: safety domain and `O(1)` leaf membership probe program.
* `DfsAdvanceArgs`, `DfsAdvanceCoordPre`, `dfsAdvanceCoordProg`: `51`-word advance arguments,
  precondition, and single-edge forward coordinate step.
* `InitDfsTabValid3`, `DfsLevelActiveSem`, `DfsLevelHitSem`: level-3 validity bundle and
  semantic invariants for `3 ≤ P.depth`.

## Main results

* `dfsInnerProbe_framedTriple`, `realizes_dfsInnerProbe`, `dfsInnerProbe_mem_iff`: framed spec
  (`cost ≤ 2`, frame `∅`), `Realizes .exact`, and `nodeDom` iff over `Sub3SubtreeMatches`.
* `dfsLeafProbe_framedTriple`, `realizes_dfsLeafProbe`, `dfsLeafProbe_mem_iff`: framed spec
  (`cost ≤ 4`, frame `∅`), `Realizes .exact`, and `nodeDom` iff over `Sub3SubtreeMatches`.
* `realizes_dfsAdvanceCoord`, `dfsAdvanceCoord_step_spec`: `Realizes .exact` certificate and
  framed semantic step spec for `dfsAdvanceCoordProg`.
* `InitDfsTabValid3.congr_ready`, `dfsLevelHitSem_of_active`: state-congruence transport and
  active-to-hit invariant bridge.

## Implementation notes

* `InitDfsTabValid3.exists_witness`: depth-4 non-vacuity witness for `InitDfsTabValid3`.
* `InitDfsTabValid3.w_eq`, `InitDfsTabValid3.three_le_w`, `InitDfsTabValid3.w_pos`,
  `mkCanonicalLevelDesc_sub3RelOff`, `mkCanonicalLevelDesc_stride_inner`, `sub3_node_bd`: width,
  canonical descriptor, and global `totalBits` slice bounds from `InitDfsTabValid3`.
* Unconditional `clientState_*`, `memoryCost_*_le`, and `clientResult_*` equations are exported
  for the read-only probe programs `dfsInnerProbeProg` and `dfsLeafProbeProg` (`cost ≤ 2` and
  `≤ 4`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.Probability
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.BitString (swarOnes swarOnes_eq_sum swarOnes_lt)
open Finset

/-! ## Section 1: `O(1)` inner/leaf subtree probes and single-edge advance -/

/-- `49`-word argument record `(env, desc, vRel, idJ)` passed to `dfsInnerProbeProg` and
`dfsLeafProbeProg`. -/
structure DfsNodeProbeArgs where
  /-- Level-3 DFS runtime environment. -/ env : DfsEnv
  /-- Runtime descriptor for the queried tree level `j`. -/ desc : LevelDesc
  /-- Subtree-relative node index `vRel`. -/ vRel : ℕ
  /-- Compressed ID `idJ` at level `j`. -/ idJ : ℕ
  deriving DecidableEq

/-- Faithful `49`-word register encoding of `DfsNodeProbeArgs`. -/
word_enc_structure encDfsNodeProbeArgs : DfsNodeProbeArgs where
  env : encDfsEnv, desc : encLevelDesc, vRel : wordWords, idJ : wordWords

instance : WordEncoding DfsNodeProbeArgs := ⟨49, encDfsNodeProbeArgs⟩

/-- `O(1)` (`cost ≤ 2`) parameter-free inner-node membership probe reading `metaWord` at
`(vRel, idJ)` in `dfsScratchOff`, masking high lane bits, and delegating to
`swarFindEqGenProg`. -/
def dfsInnerProbeProg (a : DfsNodeProbeArgs) : Memory.Prog ℕ :=
  if a.desc.tableCap = 0 then pure 0
  else do
    let laneW := a.desc.idBits + 4
    let metaBits := a.desc.tableCap * laneW
    let pStride := a.desc.nodeHashSeedBits + metaBits
    let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff + a.vRel * pStride
    let metaWord ← readBitsAtGenProg
      ⟨a.env.sc.streamBase, nodeOff + a.desc.nodeHashSeedBits, metaBits, a.env.sc.w⟩
    let maskW := (1 <<< laneW) - 1
    let onesM := ((1 <<< (a.desc.tableCap * laneW)) - 1) / maskW
    let cleanMask := onesM * ((1 <<< (a.desc.idBits + 2)) - 1)
    let cleanMeta := metaWord &&& cleanMask
    let res ← swarFindEqGenProg ⟨a.desc.idBits + 2, a.desc.tableCap, a.idJ + 1, cleanMeta⟩
    pure res.1

/-- Safety domain for `dfsInnerProbeProg` without any `Fits w totalBits` assumption. -/
@[expose] def DfsInnerProbePre (w : ℕ) (a : DfsNodeProbeArgs) (s : Memory.State) : Prop :=
  a.env.sc.w = w ∧
  (0 < a.desc.tableCap → ∃ totalBits,
      a.idJ < 2 ^ a.desc.idBits ∧ 2 * a.desc.tableCap * (a.desc.idBits + 4) ≤ w ∧
      a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)) ≤
        totalBits ∧
      Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))) ∧
      a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)

private theorem cleanMask_lt (idBits cap : ℕ) :
    swarOnes (idBits + 4) cap * (2 ^ (idBits + 2) - 1) < 2 ^ (cap * (idBits + 4)) :=
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos
    (Nat.add_le_add_left (Nat.le_add_right 2 2) idBits)) 1)).trans_lt
    ((Nat.div_mul_le_self _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos))

private theorem laneGet_cleanMask_and (idBits cap word j : ℕ) :
    laneGet (idBits + 4) (word &&& (swarOnes (idBits + 4) cap * (2 ^ (idBits + 2) - 1))) j =
      if j < cap then laneGet (idBits + 4) word j % 2 ^ (idBits + 2) else 0 := by
  rw [laneGet_and, Nat.mul_comm, swarOnes_eq_sum (Nat.le_add_left 1 (idBits + 3)) cap, mul_sum,
    laneGet_sum_mul_pow (f := fun _ => 2 ^ (idBits + 2) - 1) fun _ _ =>
      (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.add_lt_add_left (by decide) idBits))]
  split_ifs <;> simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.and_zero]

private theorem inner_bounds_of_pre {w : ℕ} {d : DfsNodeProbeArgs} {s : Memory.State}
    (h : DfsInnerProbePre w d s) (h0 : d.desc.tableCap ≠ 0) :
    let W := d.desc.idBits + 4
    let capW := d.desc.tableCap * W
    let nodeOff := d.env.dfsScratchOff + d.desc.sub3RelOff +
      d.vRel * (d.desc.nodeHashSeedBits + capW) + d.desc.nodeHashSeedBits
    Fits w nodeOff ∧ Fits w (d.desc.nodeHashSeedBits + capW) ∧
    W < w ∧ capW < w ∧
    BitAccessPre w ⟨d.env.sc.streamBase, nodeOff, capW, d.env.sc.w⟩ s ∧
    d.idJ + 1 < 2 ^ (d.desc.idBits + 2) ∧ 2 * d.desc.tableCap * W ≤ w := by
  have hpos := Nat.pos_of_ne_zero h0
  obtain ⟨totalBits, hidJ, h2, hbd, hbd_fit, hfr⟩ := h.2 hpos
  have := Nat.mul_pos hpos (Nat.add_pos_right d.desc.idBits (by decide : 0 < 4))
  have hcapW_lt : d.desc.tableCap * (d.desc.idBits + 4) < w := by
    rw [Nat.mul_assoc] at h2
    omega
  rw [Nat.add_one_mul] at hbd hbd_fit
  exact ⟨hbd_fit.of_le (by omega), hbd_fit.of_le (by omega),
    (Nat.le_mul_of_pos_left _ hpos).trans_lt hcapW_lt, hcapW_lt,
    ⟨totalBits, h.1, Nat.zero_lt_of_lt hcapW_lt, hcapW_lt.le, by
      dsimp only
      omega, hfr⟩,
    (Nat.pow_add 2 d.desc.idBits 2).symm ▸ by omega, h2⟩

/-- Unconditional state-preservation for `dfsInnerProbeProg`. -/
theorem clientState_dfsInnerProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (dfsInnerProbeProg a) = s := by
  dsimp only [dfsInnerProbeProg]
  split_ifs <;> simp only [StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientState_swarFindEqGenProg]

/-- Unconditional memory-cost upper bound (`≤ 2`) for `dfsInnerProbeProg`. -/
theorem memoryCost_dfsInnerProbeProg_le (a : DfsNodeProbeArgs) (s : Memory.State) :
    memoryCost (dfsInnerProbeProg a) s ≤ 2 := by
  dsimp only [dfsInnerProbeProg]
  split_ifs <;> simp only [memoryCost_bind', memoryCost_readBitsAtGenProg,
    clientState_readBitsAtGenProg, memoryCost_swarFindEqGenProg, clientState_swarFindEqGenProg,
    memoryCost_pure, Nat.zero_le, Nat.add_zero, le_refl]

/-- Unconditional pure `clientResult` formula for `dfsInnerProbeProg`. -/
theorem clientResult_dfsInnerProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dfsInnerProbeProg a) =
      if a.desc.tableCap = 0 then 0 else
        let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
          a.vRel * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))
        let word := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
          (a.desc.tableCap * (a.desc.idBits + 4)) a.env.sc.w s.mem
        let cleanMeta := word &&& (swarOnes (a.desc.idBits + 4) a.desc.tableCap *
          (2 ^ (a.desc.idBits + 2) - 1))
        (swarFindEq (a.desc.idBits + 2) a.desc.tableCap (a.idJ + 1) cleanMeta).1 := by
  dsimp only [dfsInnerProbeProg]
  split_ifs <;> simp only [StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg, clientResult_swarFindEqGenProg, clientState_swarFindEqGenProg,
    Nat.shiftLeft_eq, one_mul]
  rfl

/-- `Memory.FramedTriple` specification for `dfsInnerProbeProg` (`cost ≤ 2`, read-only `∅`). -/
theorem dfsInnerProbe_framedTriple {w totalBits : ℕ} {a : DfsNodeProbeArgs} {s : Memory.State}
    (hw_eq : a.env.sc.w = w) (hw_pos : 0 < a.desc.tableCap → 0 < w)
    (hbd : 0 < a.desc.tableCap → a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)) ≤
        totalBits)
    (hfr : 0 < a.desc.tableCap → a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (dfsInnerProbeProg a) 2 ∅ fun out t =>
      t = s ∧
      out = (if a.desc.tableCap = 0 then 0 else
        let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
          a.vRel * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))
        let word := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
          (a.desc.tableCap * (a.desc.idBits + 4)) w s.mem
        let cleanMeta := word &&& (swarOnes (a.desc.idBits + 4) a.desc.tableCap *
          (2 ^ (a.desc.idBits + 2) - 1))
        (swarFindEq (a.desc.idBits + 2) a.desc.tableCap (a.idJ + 1) cleanMeta).1) := by
  dsimp only [dfsInnerProbeProg]
  split_ifs with h0
  · exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ => id
  · have hpos := Nat.pos_of_ne_zero h0
    have := Nat.mul_pos hpos (Nat.add_pos_right a.desc.idBits (by decide : 0 < 4))
    have := Nat.add_one_mul a.vRel _ ▸ hbd hpos
    rw [hw_eq]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) (hw_pos hpos) a.env.sc.streamBase _
      (a.desc.tableCap * (a.desc.idBits + 4)) (by omega) (hfr hpos) ?_
    simp only [Nat.shiftLeft_eq, one_mul, pure_bind, swarFindEqGenProg_eq_pure]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsInnerProbeProg`. -/
theorem realizes_dfsInnerProbe :
    Realizes .exact dfsInnerProbeProg WordEncoding.encode WordEncoding.encode
      DfsInnerProbePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarFindEqGen.toRealizes]
  all_goals try simp only [Nat.shiftLeft_eq, Nat.one_mul]
  all_goals try exact Nat.two_pow_pos _
  all_goals try exact (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))).ne'
  all_goals obtain ⟨h1, h2, hW, hcapW, hba, hid1, htwo⟩ := inner_bounds_of_pre h ‹_›
  · exact h1
  · exact h2
  · exact hW.trans Nat.lt_two_pow_self
  · exact hcapW.trans Nat.lt_two_pow_self
  · exact hba
  · exact ((Nat.add_lt_add_left (by decide) _).trans hW).trans Nat.lt_two_pow_self
  · exact hid1.trans
      (Nat.pow_lt_pow_right Nat.one_lt_two ((Nat.add_lt_add_left (by decide) _).trans hW))
  · exact (cleanMask_lt _ _).trans (Nat.pow_lt_pow_right Nat.one_lt_two hcapW)
  · exact Nat.pow_lt_pow_right Nat.one_lt_two hcapW
  · exact Nat.pow_lt_pow_right Nat.one_lt_two hW
  · exact Nat.pow_lt_pow_right Nat.one_lt_two ((Nat.add_lt_add_left (by decide) _).trans hW)
  · rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    refine ⟨htwo, hid1, Nat.and_le_right.trans_lt (cleanMask_lt _ _), fun j hj => ?_⟩
    change laneGet (d.desc.idBits + 4) (_ &&& (swarOnes _ _ * _)) j < _
    rw [laneGet_cleanMask_and, ite_eq_left hj]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `O(1)` (`cost ≤ 4`) parameter-free leaf membership probe reading the ranked subset index in
`dfsScratchOff` and querying `leafSubTabOff`. -/
def dfsLeafProbeProg (a : DfsNodeProbeArgs) : Memory.Prog ℕ := do
  let pStride := a.desc.nodeHashSeedBits + a.env.leafSubBits
  let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff + a.vRel * pStride
  let subIdx ← readBitsAtGenProg
    ⟨a.env.sc.streamBase, nodeOff + a.desc.nodeHashSeedBits, a.env.leafSubBits, a.env.sc.w⟩
  if subIdx < a.env.leafChooseUn then do
    let subRow := subIdx * a.env.leafU + a.idJ
    let subEntry ← readBitsAtGenProg
      ⟨a.env.sc.streamBase, a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits,
        a.env.leafSubEntryBits, a.env.sc.w⟩
    pure (if 0 < subEntry then 1 else 0)
  else pure 0

/-- Safety precondition for `dfsLeafProbeProg` (omits any `Fits w totalBits` assumption). -/
@[expose] def DfsLeafProbePre (w : ℕ) (a : DfsNodeProbeArgs) (s : Memory.State) : Prop :=
  ∃ totalBits, a.env.sc.w = w ∧ 0 < a.env.leafSubBits ∧ a.env.leafSubBits ≤ w ∧
    0 < a.env.leafSubEntryBits ∧ a.env.leafSubEntryBits ≤ w ∧ a.idJ < a.env.leafU ∧
    a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits) ≤ totalBits ∧
    Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits)) ∧
    a.env.leafSubTabOff + a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits ≤ totalBits ∧
    Fits w (a.env.leafSubTabOff + a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits) ∧
    a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Unconditional state-preservation for `dfsLeafProbeProg`. -/
theorem clientState_dfsLeafProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (dfsLeafProbeProg a) = s := by
  dsimp only [dfsLeafProbeProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs <;> simp only [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    StateTransitionSpec.clientState_pure]

/-- Unconditional memory-cost upper bound (`≤ 4`) for `dfsLeafProbeProg`. -/
theorem memoryCost_dfsLeafProbeProg_le (a : DfsNodeProbeArgs) (s : Memory.State) :
    memoryCost (dfsLeafProbeProg a) s ≤ 4 := by
  dsimp only [dfsLeafProbeProg]
  rw [memoryCost_bind', memoryCost_readBitsAtGenProg, clientState_readBitsAtGenProg]
  split_ifs <;> simp only [memoryCost_bind', memoryCost_readBitsAtGenProg,
    clientState_readBitsAtGenProg, memoryCost_pure] <;> decide

/-- Unconditional pure `clientResult` formula for `dfsLeafProbeProg`. -/
theorem clientResult_dfsLeafProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dfsLeafProbeProg a) =
      let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits)
      let subIdx := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
        a.env.leafSubBits a.env.sc.w s.mem
      if subIdx < a.env.leafChooseUn then
        let subRow := subIdx * a.env.leafU + a.idJ
        if 0 < readBitsAt a.env.sc.streamBase
            (a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits)
            a.env.leafSubEntryBits a.env.sc.w s.mem then 1 else 0
      else 0 := by
  dsimp only [dfsLeafProbeProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg]
  by_cases hsub : readBitsAt a.env.sc.streamBase (a.env.dfsScratchOff + a.desc.sub3RelOff +
      a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits) + a.desc.nodeHashSeedBits)
      a.env.leafSubBits a.env.sc.w s.mem < a.env.leafChooseUn <;>
    simp only [hsub, ↓reduceIte, StateTransitionSpec.clientResult_bind,
      clientResult_readBitsAtGenProg, StateTransitionSpec.clientResult_pure]

/-- `Memory.FramedTriple` specification for `dfsLeafProbeProg` (`cost ≤ 4`, read-only `∅`). -/
theorem dfsLeafProbe_framedTriple {w totalBits : ℕ} {a : DfsNodeProbeArgs} {s : Memory.State}
    (hw_eq : a.env.sc.w = w) (hw_pos : 0 < w)
    (hid_lt : a.idJ < a.env.leafU) (hlsb_pos : 0 < a.env.leafSubBits)
    (hlse_pos : 0 < a.env.leafSubEntryBits)
    (hbd : a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits) ≤ totalBits)
    (hlst_bd : a.env.leafSubTabOff +
      a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits ≤ totalBits)
    (hfr : a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (dfsLeafProbeProg a) 4 ∅ fun out t => t = s ∧
      let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits)
      let subIdx := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
        a.env.leafSubBits w s.mem
      out = if subIdx < a.env.leafChooseUn then
        let subRow := subIdx * a.env.leafU + a.idJ
        if 0 < readBitsAt a.env.sc.streamBase
            (a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits)
            a.env.leafSubEntryBits w s.mem then 1 else 0
      else 0 := by
  dsimp only [dfsLeafProbeProg]
  have := Nat.add_one_mul a.vRel _ ▸ hbd
  rw [hw_eq]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw_pos a.env.sc.streamBase _
    a.env.leafSubBits (by omega) hfr ?_
  generalize readBitsAt a.env.sc.streamBase _ a.env.leafSubBits w s.mem = subIdx
  by_cases hsub : subIdx < a.env.leafChooseUn
  · simp only [ite_eq_left hsub]
    exact readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw_pos a.env.sc.streamBase _
      a.env.leafSubEntryBits ((Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
        ((Nat.add_lt_add_left hid_lt _).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hsub))
        hlse_pos) _).trans_le hlst_bd) hfr
      (Memory.FramedTriple.pure ⟨rfl, rfl⟩)
  · simp only [ite_eq_right hsub]
    exact (Memory.FramedTriple.pure (Q := fun out t => t = s ∧ out = 0) ⟨rfl, rfl⟩).mono
      (Nat.zero_le 2) fun _ _ => id

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsLeafProbeProg`. -/
theorem realizes_dfsLeafProbe :
    Realizes .exact dfsLeafProbeProg WordEncoding.encode WordEncoding.encode
      DfsLeafProbePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals obtain ⟨totalBits, hw_eq, hlsb_pos, hlsb_w, hlse_pos, hlse_w, hid_lt,
    hbd, hbd_fit, hlst_bd, htab_fit, hfr⟩ := h
  · exact (Nat.add_one_mul _ _ ▸ hbd_fit).of_le (by omega)
  · exact (Nat.add_one_mul _ _ ▸ hbd_fit).of_le (by omega)
  · have := Nat.add_one_mul d.vRel _ ▸ hbd
    exact ⟨totalBits, hw_eq, Nat.lt_of_lt_of_le hlsb_pos hlsb_w, hlsb_w, by
      dsimp only
      omega, hfr⟩
  · exact htab_fit.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.add_lt_add_left hid_lt _).trans_le
        (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ ‹_›)).le) _)
  · exact htab_fit.of_le (((Nat.add_lt_add_left hid_lt _).trans_le
      (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ ‹_›)).le.trans
      ((Nat.le_mul_of_pos_right _ hlse_pos).trans (Nat.le_add_left _ _)))
  · exact clientState_readBitsAtGenProg _ _ ▸ ⟨totalBits, hw_eq,
      Nat.lt_of_lt_of_le hlsb_pos hlsb_w, hlse_w, (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right ((Nat.add_lt_add_left hid_lt _).trans_le
          (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ ‹_›)) hlse_pos) _).trans_le hlst_bd, hfr⟩
  · exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le hlsb_pos hlsb_w).ne'

/-- `51`-word argument bundle `(env, desc, j, coord)` for single-edge coordinate advance
`dfsAdvanceCoordProg`. -/
structure DfsAdvanceArgs where
  /-- Level-3 DFS runtime environment. -/ env : DfsEnv
  /-- Current-level `LevelDesc` record. -/ desc : LevelDesc
  /-- Current tree level `j`. -/ j : ℕ
  /-- Subtree-relative level-`j` coordinate `(vRel, idJ, rqJ)`. -/ coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `51`-word register encoding of `DfsAdvanceArgs`. -/
word_enc_structure encDfsAdvanceArgs : DfsAdvanceArgs where
  env : encDfsEnv, desc : encLevelDesc, j : wordWords, coord : encLevelCoordWord

instance : WordEncoding DfsAdvanceArgs := ⟨51, encDfsAdvanceArgs⟩

/-- Advance relative coordinate `a.coord` along edge `a.j → a.j + 1` inside `dfsScratchOff`. -/
def dfsAdvanceCoordProg (a : DfsAdvanceArgs) : Memory.Prog LevelCoordWord := do
  let dsucc ← readLevelDescGenProg
    ⟨a.env.sc.streamBase, a.env.descBaseOff, a.env.descFieldBits, a.env.sc.w, a.j + 1⟩
  let cMetaBits :=
    if a.j + 1 < a.env.depth then dsucc.tableCap * (dsucc.idBits + 4) else a.env.leafSubBits
  let pStride := a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)
  let cStride := dsucc.nodeHashSeedBits + cMetaBits
  let pBase := a.env.dfsScratchOff + a.desc.sub3RelOff
  let cBase := a.env.dfsScratchOff + dsucc.sub3RelOff
  let sp ← buildStepCoordGenProg
    ⟨a.env.sc, a.desc.toStepParent, dsucc.toStepChild, pBase, pStride, cBase, cStride⟩
  stepCoordFwdGenProg (sp, a.coord)

/-- Safety precondition for `dfsAdvanceCoordProg` (omits any `Fits w totalBits` assumption). -/
@[expose] def DfsAdvanceCoordPre (w : ℕ) (a : DfsAdvanceArgs) (s : Memory.State) : Prop :=
  let ldLoc : LevelDescLoc :=
    ⟨a.env.sc.streamBase, a.env.descBaseOff, a.env.descFieldBits, a.env.sc.w, a.j + 1⟩
  let dsucc := (Memory.spec 0).clientResult s (readLevelDescGenProg ldLoc)
  let cMetaBits :=
    if a.j + 1 < a.env.depth then dsucc.tableCap * (dsucc.idBits + 4) else a.env.leafSubBits
  let pStride := a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)
  let cStride := dsucc.nodeHashSeedBits + cMetaBits
  let bsArg : BuildStepCoordArgs :=
    ⟨a.env.sc, a.desc.toStepParent, dsucc.toStepChild, a.env.dfsScratchOff + a.desc.sub3RelOff,
      pStride, a.env.dfsScratchOff + dsucc.sub3RelOff, cStride⟩
  Fits w (a.j + 1) ∧ LevelDescAccessPre w ldLoc s ∧
  Fits w (a.desc.idBits + 4) ∧ Fits w pStride ∧ Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff) ∧
  (a.j + 1 < a.env.depth → Fits w (dsucc.idBits + 4)) ∧
  Fits w cStride ∧ Fits w (a.env.dfsScratchOff + dsucc.sub3RelOff) ∧
  BuildStepCoordPre w bsArg s ∧
  StepCoordFwdPre w ((Memory.spec 0).clientResult s (buildStepCoordGenProg bsArg), a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsAdvanceCoordProg`. -/
theorem realizes_dfsAdvanceCoord :
    Realizes .exact dfsAdvanceCoordProg WordEncoding.encode WordEncoding.encode
      DfsAdvanceCoordPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_buildStepCoordGen, realizes_stepCoordFwdGen]
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · simpa only [ite_eq_left ‹_›] using h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.1 ‹_›
  · simpa only [ite_eq_right ‹_›] using h.2.2.2.2.2.2.1
  · rw [(readLevelDesc_state_and_cost _ s).1]
    exact h.2.2.2.2.2.2.2.2.1
  · rw [(readLevelDesc_state_and_cost _ s).1, clientState_buildStepCoordGenProg]
    exact h.2.2.2.2.2.2.2.2.2

/-! ## Section 2: Level-3 validity bundle, invariants, and single-edge semantic step -/

/-- Level-3 validity and slice-representation bundle for DFS probe and edge-advance steps at
`3 ≤ P.depth`. Drops derived `0 < w`, `0 < descFieldBits`, `0 < leafSubEntryBits`, and
`2 ^ P.idBits 3 < 2 ^ w`. -/
structure InitDfsTabValid3 (P : TreeSchedule) (lo : LayoutOffsets)
    (w totalBits n_clmul : ℕ) (e : DfsEnv) (s : Memory.State) : Prop where
  /-- Seed evaluation and `clmul` readiness at `(streamBase, clmulBase, scratchBase)`. -/
  hready : SeedEvalReady P w totalBits e.sc.streamBase e.sc.clmulBase e.sc.scratchBase n_clmul s
  /-- Runtime evaluation scalars agree with `mkCanonicalScalars`. -/
  he_sc : e.sc = mkCanonicalScalars P w e.sc.streamBase e.sc.clmulBase e.sc.scratchBase n_clmul
  /-- Environment depth matches `P.depth`. -/ he_depth : e.depth = P.depth
  /-- Level-3 subtree slice bit width. -/ he_sub3 : e.sub3TotalBits = sub3TotalBits P lo.leafSubBits
  /-- Leaf ranked-subset bit width. -/ he_lsb : e.leafSubBits = lo.leafSubBits
  /-- Leaf subset binomial count `(2 ^ idBits depth).choose (nLow depth)`. -/
  he_cu : e.leafChooseUn = (2 ^ P.idBits P.depth).choose (P.nLow P.depth)
  /-- Leaf ID universe `2 ^ idBits depth`. -/ he_lu : e.leafU = 2 ^ P.idBits P.depth
  /-- Descriptor field width fits in one machine word. -/ hfb_w : e.descFieldBits ≤ w
  /-- Descriptor table lies within `[0, totalBits)`. -/
  hdesc_bd : e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ totalBits
  /-- Level-3 scratch slice lies within `[0, totalBits)`. -/
  hscratch_bd : e.dfsScratchOff + e.sub3TotalBits ≤ totalBits
  /-- Leaf subset lookup table lies within `[0, totalBits)`. -/
  hlst_bd : e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ totalBits
  /-- Descriptor table holds canonical `mkCanonicalLevelDesc` records. -/
  hdesc_rep : LevelDescTableRep P lo e.sc.streamBase e.descBaseOff e.descFieldBits w n_clmul s.mem
  /-- Leaf subset table characterizes membership in `subsetEquiv`-ranked `nLow`-subsets. -/
  hsub_tab :
    ∀ (subIdx : Fin ((2 ^ P.idBits P.depth).choose (P.nLow P.depth)))
      (u : Fin (2 ^ P.idBits P.depth)),
      let S := (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)).symm subIdx
      (0 < readBitsAt e.sc.streamBase
        (e.leafSubTabOff + (subIdx.val * (2 ^ P.idBits P.depth) + u.val) * e.leafSubEntryBits)
        e.leafSubEntryBits w s.mem ↔ u ∈ S.val)

/-- Extract `e.sc.w = w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.w_eq {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : e.sc.w = w := congrArg (·.w) hv.he_sc

/-- Derive `3 ≤ w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.three_le_w {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 3 ≤ w :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (clmulChunkBits_pos n_clmul))
    hv.hready.h2bTri_lt)

/-- Derive `0 < w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.w_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide) hv.three_le_w

/-- Transport `InitDfsTabValid3` to a state `s'` with updated `SeedEvalReady` whose descriptor
and leaf subtable slices match `s`. -/
theorem InitDfsTabValid3.congr_ready
    {P : TreeSchedule} {lo : LayoutOffsets} {w totalBits n_clmul : ℕ}
    {e : DfsEnv} {s s' : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s)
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
    InitDfsTabValid3 P lo w totalBits n_clmul e s' :=
  { hv with
    hready := hready'
    hdesc_rep := hv.hdesc_rep.congr hdesc_eq
    hsub_tab := fun subIdx u => by
      have hrd := hlst_eq _ (Nat.le_add_right _ _) ((Nat.add_assoc _ _ _).symm ▸
        Nat.add_le_add_left (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _
          ((Nat.add_lt_add_left (u.isLt.trans_eq hv.he_lu.symm) _).trans_le
            (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _
              (subIdx.isLt.trans_eq hv.he_cu.symm)))) _)
      rw [hv.he_lu] at hrd
      exact hrd.symm ▸ hv.hsub_tab subIdx u }

/-- Canonical `sub3RelOff` field for `3 ≤ j`. -/
theorem mkCanonicalLevelDesc_sub3RelOff (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 3 ≤ j) :
    (mkCanonicalLevelDesc P lo n_clmul j).sub3RelOff = sub3RelOff P lo.leafSubBits j :=
  ite_eq_left hj

/-- Canonical inner-level node stride equation for `1 ≤ j < P.depth`. -/
theorem mkCanonicalLevelDesc_stride_inner (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 1 ≤ j) (hj_lt : j < P.depth) :
    let d := mkCanonicalLevelDesc P lo n_clmul j
    d.nodeHashSeedBits + d.tableCap * (d.idBits + 4) = sub3NodeBits P lo.leafSubBits j := by
  dsimp only [sub3NodeBits, mkCanonicalLevelDesc]
  simp only [ite_eq_left hj_lt, ite_eq_left hj]

private noncomputable def scratchDummySeeds (P : TreeSchedule)
    (streamBase scratchBitOff leafSubBits n_clmul w : ℕ) (mem : ℕ → ℕ) : P.SeedAssignment where
  seed ℓ _ u :=
    if 3 ≤ ℓ then
      let off := scratchBitOff + sub3RelOff P leafSubBits ℓ +
        (u.val % 2 ^ cumBranchFrom P 3 ℓ) * sub3NodeBits P leafSubBits ℓ
      extractNodeSeed P ℓ streamBase off n_clmul w mem
    else extractNodeSeed P ℓ streamBase 0 n_clmul w mem

/-- Active semantic invariant before encountering a hit at level `3 + k`. -/
@[expose] def DfsLevelActiveSem (P : TreeSchedule) (lo : LayoutOffsets)
    (w n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (k vRel idJ rqJ : ℕ) : Prop :=
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    (∀ (m : ℕ) (h3m : 3 ≤ m), m < 3 + k → ∀ (hmd : m ≤ P.depth),
      st.seeds.idAt m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd x ∉
        st.nodeDom m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd (st.seeds.nodeAt m hmd x)) ∧
    (∀ (hkd : 3 + k ≤ P.depth),
      (st.seeds.nodeAt (3 + k) hkd x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel ∧
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
        hkd x).val = idJ ∧ (st.seeds.quotAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
        (Nat.le_add_right 3 k)) hkd x).val = (q₃.val <<< cumRemFrom P 3 (3 + k)) + rqJ)

/-- Hit semantic invariant once a lookup table entry has found a match at level `hitTag + 2`. -/
@[expose] def DfsLevelHitSem (P : TreeSchedule) (lo : LayoutOffsets)
    (w n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (hitTag hitPacked : ℕ) : Prop :=
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    let j₀ := hitTag + 2
    ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
      let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) hitPacked
      (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
      (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
      (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
        (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧ st.seeds.idAt j₀
        (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈ st.nodeDom j₀
        (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd (st.seeds.nodeAt j₀ hjd x)

/-- Convert active level state with membership at `3 + k` into `DfsLevelHitSem`. -/
theorem dfsLevelHitSem_of_active {P : TreeSchedule} {lo : LayoutOffsets}
    {w n_clmul : ℕ} {e : DfsEnv} (h3 : 3 ≤ P.depth) (M : ℕ) (id3 : Fin (2 ^ P.idBits 3))
    {k vRel idJ rqJ : ℕ} (hj_le : 3 + k ≤ P.depth)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ)
    (hmem : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_le x).val = idJ →
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le x ∈
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le
          (st.seeds.nodeAt (3 + k) hj_le x)) :
    DfsLevelHitSem P lo w n_clmul e h3 M id3 (3 + k - 2)
      (packRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k)) vRel idJ rqJ) := by
  intro st u₃ q₃ hmatch
  obtain ⟨hn_x, hid_x, hq_x⟩ := (hsem st u₃ q₃ hmatch).2 hj_le
  have hj0 : 3 + k - 2 + 2 = 3 + k := by omega
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  generalize_proofs hp1 hp2
  revert hp1 hp2
  generalize 3 + k - 2 + 2 = j₀ at hj0 ⊢
  subst hj0
  intro _ _
  rw [unpackRelCoord_packRelCoord hvRel_lt (hid_x ▸ (st.seeds.idAt _ (by omega) hj_le _).isLt)]
  exact ⟨hn_x, hid_x, hq_x, hmem st u₃ _ hmatch hn_x hid_x⟩

/-- SWAR inner-node membership iff over `Sub3SubtreeMatches` via `swarFindEq_inner_iff_mem_dom`. -/
theorem dfsInnerProbe_mem_iff {P : TreeSchedule} {lo : LayoutOffsets}
    {w n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (hj_lt : 3 + k < P.depth) (hw_eq : e.sc.w = w)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv)
    (hmatch : Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M)
    (hn_x : (st.seeds.nodeAt (3 + k) hj_lt.le x).val =
      (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel)
    (hid_x : (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
      hj_lt.le x).val = idJ) :
    (Memory.spec 0).clientResult s
        (dfsInnerProbeProg ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩) = 1 ↔
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le x ∈
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_lt.le (st.seeds.nodeAt (3 + k) hj_lt.le x) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hidJ_lt : idJ < 2 ^ P.idBits (3 + k) := hid_x ▸ (st.seeds.idAt _ (by omega) hj_lt.le x).isLt
  have hm_node := (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k) hj_ge hj_lt.le vRel hvRel_lt).2
  rw [dite_eq_left hj_lt] at hm_node
  have hst : P.nodeHashSeedBits (3 + k) + P.tableCap (3 + k) * (P.idBits (3 + k) + 4) =
      sub3NodeBits P lo.leafSubBits (3 + k) :=
    congrArg (P.nodeHashSeedBits (3 + k) + ·) (ite_eq_left hj_lt).symm
  rw [st.nodeDom_inner (by omega) (by omega) hj_lt hj_lt.le,
    show st.seeds.nodeAt (3 + k) hj_lt.le x = ⟨_, hn_x ▸ (st.seeds.nodeAt _ _ x).isLt⟩ from
      Fin.ext hn_x,
    show st.seeds.idAt (3 + k) (by omega) hj_lt.le x = ⟨idJ, hidJ_lt⟩ from Fin.ext hid_x,
    clientResult_dfsInnerProbeProg, hw_eq]
  dsimp only [mkCanonicalLevelDesc]
  simp only [ite_eq_left (show 1 ≤ 3 + k by omega), ite_eq_left hj_ge, hst]
  by_cases h0 : P.tableCap (3 + k) = 0
  · exact ⟨fun h => absurd ((ite_eq_left h0).symm.trans h) Nat.zero_ne_one, fun hmem =>
      let ⟨i, _⟩ := (StorageTableMeta.mem_dom_iff _ _).mp hmem
      Fin.elim0 (h0 ▸ i)⟩
  · rw [ite_eq_right h0]
    let eMeta : InnerTableEnv := ⟨w, e.sc.streamBase, e.dfsScratchOff +
      sub3RelOff P lo.leafSubBits (3 + k) + vRel * sub3NodeBits P lo.leafSubBits (3 + k) +
      P.nodeHashSeedBits (3 + k), 0, P.tableCap (3 + k), P.idBits (3 + k), 0, 0⟩
    have hclean : readBitsAt eMeta.streamBase eMeta.metaBitOff (innerMetaBits eMeta) eMeta.w
        s.mem &&& (swarOnes (P.idBits (3 + k) + 4) (P.tableCap (3 + k)) *
        (2 ^ (P.idBits (3 + k) + 2) - 1)) =
        readBitsAt eMeta.streamBase eMeta.metaBitOff (innerMetaBits eMeta) eMeta.w s.mem := by
      refine eq_of_forall_laneGet_eq_of_lt (Nat.and_le_left.trans_lt (readBitsAt_lt ..))
        (readBitsAt_lt ..) fun j hj => ?_
      rw [laneGet_cleanMask_and, ite_eq_left hj, Nat.mod_eq_of_lt]
      rw [hm_node.lane_eq ⟨j, hj⟩]
      cases (st.inner (3 + k) (by omega) hj_lt _).table.tableMeta.slots ⟨j, hj⟩ with
      | none => exact Nat.two_pow_pos _
      | some idK =>
        exact (Nat.add_lt_add_right idK.isLt 1).trans_le
          (show 2 ^ P.idBits (3 + k) + 1 ≤ 2 ^ (P.idBits (3 + k) + 2) from
            Nat.pow_add 2 _ 2 ▸ by omega)
    dsimp only [innerMetaBits, eMeta] at hclean
    rw [hclean]
    exact swarFindEq_inner_iff_mem_dom (e := eMeta) hm_node ⟨idJ, hidJ_lt⟩

private theorem dfsLevelLoop_inner_miss_sem {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ vNext idNext : ℕ} {e : DfsEnv} {s : Memory.State}
    {rem_j : Fin (2 ^ P.remBits (3 + k))} {h3 : 3 ≤ P.depth} {M : ℕ} {id3 : Fin (2 ^ P.idBits 3)}
    (h1j : 1 ≤ 3 + k) (hj_lt : 3 + k < P.depth) (hwf_s : Memory.WellFormed w s)
    (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hp_bd : ∀ v < 2 ^ cumBranchFrom P 3 (3 + k),
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k) +
        v * sub3NodeBits P lo.leafSubBits (3 + k) + P.nodeHashSeedBits (3 + k) ≤ totalBits)
    (hc_bd : ∀ v' < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k),
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1) +
        v' * sub3NodeBits P lo.leafSubBits (3 + k + 1) +
        P.nodeHashSeedBits (3 + k + 1) ≤ totalBits)
    (hq_fit : Fits w ((rqJ <<< P.remBits (3 + k)) +
      (idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1))))
    (hnot_dom : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_lt.le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) h1j hj_lt.le x).val = idJ →
      st.seeds.idAt (3 + k) h1j hj_lt.le x ∉
        st.nodeDom (3 + k) h1j hj_lt.le (st.seeds.nodeAt (3 + k) hj_lt.le x))
    (hd_res : (Memory.spec 0).clientResult s (stepCoordFwdGenProg
      (mkStepCoordParams P (3 + k) w e.sc.streamBase
        (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k))
        (sub3NodeBits P lo.leafSubBits (3 + k))
        (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1))
        (sub3NodeBits P lo.leafSubBits (3 + k + 1))
        e.sc.clmulBase e.sc.scratchBase n_clmul, ⟨vRel, idJ, rqJ⟩)) =
      ⟨vNext, idNext, (rqJ <<< P.remBits (3 + k)) + rem_j.val⟩)
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ) :
    DfsLevelActiveSem P lo w n_clmul e h3 M id3 (k + 1) vNext idNext
      ((rqJ <<< P.remBits (3 + k)) + rem_j.val) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  intro st u₃ q₃ hmatch
  obtain ⟨hprev_miss, hcur_x⟩ := hsem st u₃ q₃ hmatch
  obtain ⟨hn_x, hid_x, hq_x⟩ := hcur_x hj_lt.le
  set x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
  refine ⟨fun m h3m hm_lt hmd => ?_, fun hkd => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt) with rfl | hlt
    · exact hnot_dom st u₃ x hmatch hn_x hid_x
    · exact hprev_miss m h3m hlt hmd
  have hu_mul : u₃.val * 2 ^ cumBranchFrom P 3 (3 + k) + vRel < P.numNodes (3 + k) :=
    Nat.shiftLeft_eq u₃.val _ ▸ hn_x ▸ (st.seeds.nodeAt (3 + k) hj_lt.le x).isLt
  obtain ⟨_, _, _, h_eq, hq_eq, hft_step⟩ := (stepCoordFwdProg_spec (seeds := st.seeds)
    hv_s.hready hwf_s h1j hj_lt u₃.val hp_bd hc_bd
    (fun v hv _ => by simpa only [Nat.shiftLeft_eq] using
      (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k) hj_ge hj_lt.le v hv).1)
    (fun v' hv' _ => by simpa only [cumBranchFrom_succ P hj_ge, Nat.pow_add, Nat.shiftLeft_eq] using
      (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k + 1) (by omega) hj_lt v'
        (cumBranchFrom_succ P hj_ge ▸ Nat.pow_add 2 _ _ ▸ hv')).1)
    vRel hvRel_lt hu_mul ⟨idJ, hidJ_lt⟩ rqJ (st.seeds.quotAt (3 + k) h1j hj_lt.le x) hq_fit).2
  have hres_eq := LevelCoordWord.mk.inj
    ((hd_res.symm.trans (clientResult_width w _ s).symm).trans hft_step.post.1)
  have hcj : (⟨⟨u₃.val * 2 ^ cumBranchFrom P 3 (3 + k) + vRel, hu_mul⟩, ⟨idJ, hidJ_lt⟩,
      st.seeds.quotAt (3 + k) h1j hj_lt.le x⟩ : P.LevelCoord (3 + k)) =
      st.seeds.levelCoordEquiv (3 + k) h1j hj_lt.le x :=
    TreeSchedule.LevelCoord.ext (Fin.ext (by simp only [st.seeds.levelCoordEquiv_node, hn_x,
      Nat.shiftLeft_eq])) (Fin.ext hid_x.symm) rfl
  have hc_succ_eq := (Equiv.congr_fun (st.seeds.levelCoordEquiv_succ h1j hj_lt) x).symm
  rw [hcj] at h_eq hq_eq hres_eq
  refine ⟨?_, (congrArg (·.id.val) hc_succ_eq).symm.trans hres_eq.2.1.symm, ?_⟩
  · change (st.seeds.nodeAt (3 + k + 1) hkd x).val = u₃.val <<< cumBranchFrom P 3 (3 + k + 1) + _
    rw [← st.seeds.levelCoordEquiv_node (ℓ := 3 + k + 1) (by omega) hkd, ← hc_succ_eq,
      Equiv.trans_apply, h_eq, hres_eq.1, cumBranchFrom_succ P hj_ge, Nat.shiftLeft_eq, Nat.pow_add]
  · change (st.seeds.levelCoordEquiv (3 + k + 1) (by omega) hkd x).quot.val =
      q₃.val <<< cumRemFrom P 3 (3 + k + 1) + _
    rw [← hc_succ_eq, Equiv.trans_apply, hq_eq, TreeSchedule.SeedAssignment.val_quotMergeEquiv,
      hq_x, Nat.add_left_cancel hres_eq.2.2.symm, cumRemFrom_succ P hj_ge]
    simp only [Nat.shiftLeft_eq, Nat.pow_add]
    ring

/-- Leaf probe membership iff over `Sub3SubtreeMatches` via `InitDfsTabValid3.hsub_tab`. -/
theorem dfsLeafProbe_mem_iff {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (hj_eq_d : 3 + k = P.depth) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv)
    (hmatch : Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M)
    (hn_x : (st.seeds.nodeAt (3 + k) hj_eq_d.le x).val =
      (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel)
    (hid_x : (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
      hj_eq_d.le x).val = idJ) :
    (Memory.spec 0).clientResult s
        (dfsLeafProbeProg ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩) = 1 ↔
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_eq_d.le x ∈ st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
          (Nat.le_add_right 3 k)) hj_eq_d.le (st.seeds.nodeAt (3 + k) hj_eq_d.le x) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  generalize_proofs hp1 hp2 at hn_x hid_x ⊢
  revert hp1 hp2 hvRel_lt hn_x hid_x
  generalize 3 + k = j at hj_eq_d hj_ge ⊢
  subst hj_eq_d
  intro hvRel_lt hp1 hn_x hp2 hid_x
  have hidJ_lt : idJ < 2 ^ P.idBits P.depth := hid_x ▸ (st.seeds.idAt P.depth hp2 hp1 x).isLt
  let subFin := Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
    ⟨(st.leaves (st.seeds.nodeAt P.depth hp1 x)).dom,
      (st.leaves (st.seeds.nodeAt P.depth hp1 x)).card_dom⟩
  have hm_node := (hmatch.2 e.dfsScratchOff s.mem hM_s P.depth hj_ge le_rfl vRel hvRel_lt).2
  rw [dite_eq_right (lt_irrefl _)] at hm_node
  replace hm_node : readBitsAt e.sc.streamBase (e.dfsScratchOff +
      sub3RelOff P lo.leafSubBits P.depth + vRel * sub3NodeBits P lo.leafSubBits P.depth +
      P.nodeHashSeedBits P.depth) lo.leafSubBits w s.mem = subFin.val :=
    hm_node.trans (congrArg (fun u : Fin (P.numNodes P.depth) => (Cslib.BitString.subsetEquiv
      (2 ^ P.idBits P.depth) (P.nLow P.depth) ⟨(st.leaves u).dom, (st.leaves u).card_dom⟩).val)
      (Fin.ext hn_x.symm))
  have hst_lf : P.nodeHashSeedBits P.depth + lo.leafSubBits =
      sub3NodeBits P lo.leafSubBits P.depth :=
    congrArg (P.nodeHashSeedBits P.depth + ·) (ite_eq_right (lt_irrefl _)).symm
  rw [clientResult_dfsLeafProbeProg, hv_s.w_eq]
  dsimp only [mkCanonicalLevelDesc]
  simp only [ite_eq_left hj_ge, hv_s.he_lsb, hst_lf, hm_node,
    ite_eq_left (subFin.isLt.trans_eq hv_s.he_cu.symm), hv_s.he_lu, st.nodeDom_depth hp2 hp1,
    show st.seeds.idAt P.depth hp2 hp1 x = ⟨idJ, hidJ_lt⟩ from Fin.ext hid_x]
  simpa only [subFin, Equiv.symm_apply_apply, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
    not_not] using hv_s.hsub_tab subFin ⟨idJ, hidJ_lt⟩

private theorem cumRemFrom_step_lt {P : TreeSchedule} {k rqJ rem : ℕ} (hj_ge : 3 ≤ 3 + k)
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) (hrem_lt : rem < 2 ^ P.remBits (3 + k)) :
    (rqJ <<< P.remBits (3 + k)) + rem < 2 ^ cumRemFrom P 3 (3 + k + 1) := by
  rw [cumRemFrom_succ P hj_ge, Nat.pow_add, Nat.shiftLeft_eq]
  exact (Nat.add_lt_add_left hrem_lt _).trans_le (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ hrqJ_lt)

/-- Global `totalBits` node and seed bounds inside `dfsScratchOff` from `InitDfsTabValid3`. -/
theorem sub3_node_bd {P : TreeSchedule} {lo : LayoutOffsets} {w totalBits n_clmul j v : ℕ}
    {e : DfsEnv} {s : Memory.State} (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hj_ge : 3 ≤ j) (hj_le : j ≤ P.depth) (hv : v < 2 ^ cumBranchFrom P 3 j) :
    e.dfsScratchOff + sub3RelOff P lo.leafSubBits j +
      (v + 1) * sub3NodeBits P lo.leafSubBits j ≤ totalBits ∧
    e.dfsScratchOff + sub3RelOff P lo.leafSubBits j +
      v * sub3NodeBits P lo.leafSubBits j + P.nodeHashSeedBits j ≤ totalBits := by
  have h1 : e.dfsScratchOff + sub3RelOff P lo.leafSubBits j +
      (v + 1) * sub3NodeBits P lo.leafSubBits j ≤ totalBits :=
    (Nat.add_assoc _ _ _).symm ▸ (Nat.add_le_add_left ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((numNodes_div_eq_two_pow_cumBranchFrom P hj_ge).symm ▸ hv)) _).trans
      (sub3RelOff_add_level_le_total P lo.leafSubBits hj_ge hj_le)) e.dfsScratchOff).trans
      (hv_s.he_sub3 ▸ hv_s.hscratch_bd)
  exact ⟨h1, (Nat.add_le_add_left (Nat.le_add_right (P.nodeHashSeedBits j) _) _).trans
    ((Nat.add_assoc _ _ _).symm ▸ Nat.add_one_mul v _ ▸ h1)⟩

private theorem mkCanonicalLevelDesc_childStride {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} (j : ℕ) {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) (hj : 1 ≤ j) :
    let d := mkCanonicalLevelDesc P lo n_clmul j
    d.nodeHashSeedBits + (if j < e.depth then d.tableCap * (d.idBits + 4) else e.leafSubBits) =
      sub3NodeBits P lo.leafSubBits j := by
  dsimp only [mkCanonicalLevelDesc, sub3NodeBits]
  rw [hv.he_depth, hv.he_lsb]
  simp only [ite_eq_left hj]

private theorem scratchDummySeeds_eq (P : TreeSchedule) (sb off lsb n_clmul w : ℕ) (mem : ℕ → ℕ)
    {j m v : ℕ} (h3 : 3 ≤ j) (hjd : j ≤ P.depth) (hv : v < 2 ^ cumBranchFrom P 3 j)
    (hu : 0 * m + v < P.numNodes j) :
    (scratchDummySeeds P sb off lsb n_clmul w mem).seed j hjd ⟨0 * m + v, hu⟩ =
      extractNodeSeed P j sb (off + sub3RelOff P lsb j + v * sub3NodeBits P lsb j)
        n_clmul w mem := by
  simp only [scratchDummySeeds, ite_eq_left h3, zero_mul, zero_add, Nat.mod_eq_of_lt hv]

private theorem dfsAdvance_hbs_eq {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_lt : 3 + k < P.depth) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s) :
    let pB := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k)
    let pS := sub3NodeBits P lo.leafSubBits (3 + k)
    let cB := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1)
    let cS := sub3NodeBits P lo.leafSubBits (3 + k + 1)
    let bs : BuildStepCoordArgs := ⟨e.sc, (mkCanonicalLevelDesc P lo n_clmul (3 + k)).toStepParent,
      (mkCanonicalLevelDesc P lo n_clmul (3 + k + 1)).toStepChild, pB, pS, cB, cS⟩
    BuildStepCoordPre w bs s ∧ (Memory.spec 0).clientResult s (buildStepCoordGenProg bs) =
      mkStepCoordParams P (3 + k) w e.sc.streamBase pB pS cB cS
        e.sc.clmulBase e.sc.scratchBase n_clmul := by
  have hbs := buildStepCoord_canonical_eq P lo (streamBase := e.sc.streamBase)
    (clmulBase := e.sc.clmulBase) (scratchBase := e.sc.scratchBase) (n_clmul := n_clmul) (s := s)
    (pBase := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k))
    (pStride := sub3NodeBits P lo.leafSubBits (3 + k))
    (cBase := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1))
    (cStride := sub3NodeBits P lo.leafSubBits (3 + k + 1))
    (Nat.lt_of_lt_of_le (by decide) hv_s.three_le_w) (by omega) hj_lt fun hdt => by
      obtain ⟨hc1, _, hcd_le, _⟩ := routerSeedBits_dt_bounds P hdt
      have hv0 := (sub3_node_bd hv_s (Nat.le_add_right 3 k) hj_lt.le (Nat.two_pow_pos _)).2
      simp only [TreeSchedule.nodeHashSeedBits, ite_eq_right (show 3 + k ≠ 0 by omega),
        ite_eq_left hj_lt] at hv0
      exact hv_s.hready.hfit_tb.of_le ((Nat.le_mul_of_pos_left _ hc1).trans
        (((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hcd_le).trans
          ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hv0))))
  rwa [← hv_s.he_sc] at hbs

private theorem dfsAdvanceCoord_pre_helper {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_lt : 3 + k < P.depth) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hld_bd : e.descBaseOff + (3 + k + 1 + 1) * (24 * e.descFieldBits) ≤ totalBits)
    (hsp_pre : StepCoordFwdPre w (mkStepCoordParams P (3 + k) w e.sc.streamBase
      (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k))
      (sub3NodeBits P lo.leafSubBits (3 + k))
      (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1))
      (sub3NodeBits P lo.leafSubBits (3 + k + 1))
      e.sc.clmulBase e.sc.scratchBase n_clmul, ⟨vRel, idJ, rqJ⟩) s) :
    DfsAdvanceCoordPre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), 3 + k, ⟨vRel, idJ, rqJ⟩⟩
      s := by
  have hw_lt : w + 3 < 2 ^ w :=
    Nat.le_induction (by decide) (fun n _ ih => Nat.pow_succ 2 n ▸ by omega) w hv_s.three_le_w
  have hid_fit (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ P.depth) :
      Fits w ((mkCanonicalLevelDesc P lo n_clmul j).idBits + 4) :=
    (congrArg (· + 4) (ite_eq_left (e := 0) h1)).symm ▸
      (Nat.add_le_add_right (hv_s.hready.idBits_lt h1 hj) 3).trans_lt hw_lt
  have hsub (j : ℕ) (h3 : 3 ≤ j) (hj : j ≤ P.depth) :
      Fits w (sub3NodeBits P lo.leafSubBits j) ∧
      Fits w (e.dfsScratchOff + sub3RelOff P lo.leafSubBits j) := by
    have h0 := (sub3_node_bd hv_s h3 hj (Nat.two_pow_pos _)).1
    rw [Nat.zero_add, Nat.one_mul] at h0
    exact ⟨hv_s.hready.hfit_tb.of_le ((Nat.le_add_left _ _).trans h0),
      hv_s.hready.hfit_tb.of_le ((Nat.le_add_right _ _).trans h0)⟩
  have ⟨hbs_pre, hbs_eq⟩ := dfsAdvance_hbs_eq hj_lt hv_s
  refine ⟨hv_s.hready.hfit_tb.of_le ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide) hv_s.hdesc_rep.fieldBits_pos)).trans
    ((Nat.le_add_left _ _).trans hld_bd))), ⟨totalBits, hv_s.w_eq, hv_s.hdesc_rep.fieldBits_pos,
    hv_s.hfb_w, hld_bd, hv_s.hready.hfit_tb.of_le hld_bd, hv_s.hready.hfr_st⟩, ?_⟩
  dsimp only
  rw [hv_s.w_eq, (readLevelDesc_state_and_cost _ s).2.2, hv_s.hdesc_rep (3 + k + 1) hj_lt,
    mkCanonicalLevelDesc_sub3RelOff _ _ _ _ (Nat.le_add_right 3 k),
    mkCanonicalLevelDesc_stride_inner _ _ _ _ (by omega) hj_lt,
    mkCanonicalLevelDesc_sub3RelOff _ _ _ _ (by omega),
    mkCanonicalLevelDesc_childStride (3 + k + 1) hv_s (by omega)]
  exact ⟨hid_fit _ (by omega) hj_lt.le, (hsub _ (Nat.le_add_right 3 k) hj_lt.le).1,
    (hsub _ (Nat.le_add_right 3 k) hj_lt.le).2,
    fun h => hid_fit _ (by omega) (hv_s.he_depth ▸ h.le),
    (hsub _ (by omega) hj_lt).1, (hsub _ (by omega) hj_lt).2, hbs_pre, hbs_eq.symm ▸ hsp_pre⟩

/-- Framed semantic step specification for `dfsAdvanceCoordProg` along edge `3 + k → 3 + k + 1`,
preserving `InitDfsTabValid3`, `SeedEvalReady`, and `DfsLevelActiveSem`. -/
theorem dfsAdvanceCoord_step_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (hj_lt : 3 + k < P.depth)
    (hwf_s : Memory.WellFormed w s) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) :
    let h3 : 3 ≤ P.depth := Nat.le_trans (Nat.le_add_right 3 k) hj_lt.le
    let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
    let arg : DfsAdvanceArgs := ⟨e, dj, 3 + k, ⟨vRel, idJ, rqJ⟩⟩
    DfsAdvanceCoordPre w arg s ∧ Memory.FramedTriple w s (dfsAdvanceCoordProg arg)
      (48 + routerRoundCostBound P (3 + k) n_clmul + idCompressorCostBound P (3 + k + 1) n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      fun resAdv sAdv => sAdv.frontier = s.frontier ∧ Memory.WellFormed w sAdv ∧
        InitDfsTabValid3 P lo w totalBits n_clmul e sAdv ∧ (∀ a, e.sc.streamBase ≤ a →
          a < e.sc.streamBase + packedWords totalBits 1 w → sAdv.mem a = s.mem a) ∧
        (∀ a, a < e.sc.scratchBase → sAdv.mem a = s.mem a) ∧
        resAdv.node < 2 ^ cumBranchFrom P 3 (3 + k + 1) ∧ resAdv.id < 2 ^ P.idBits (3 + k + 1) ∧
        resAdv.quot < 2 ^ cumRemFrom P 3 (3 + k + 1) ∧
        ((∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
            Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
            (st.seeds.nodeAt (3 + k) hj_lt.le x).val =
              (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
            (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
              hj_lt.le x).val = idJ → st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
              (Nat.le_add_right 3 k)) hj_lt.le x ∉ st.nodeDom (3 + k) (Nat.le_trans
              (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le
              (st.seeds.nodeAt (3 + k) hj_lt.le x)) →
          DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ →
          DfsLevelActiveSem P lo w n_clmul e h3 M id3 (k + 1)
            resAdv.node resAdv.id resAdv.quot) := by
  intro h3 dj arg
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hp_bd (v : ℕ) (hv : v < 2 ^ cumBranchFrom P 3 (3 + k)) :=
    (sub3_node_bd hv_s hj_ge hj_lt.le hv).2
  have hc_bd (v' : ℕ) (hv' : v' < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k)) :=
    (sub3_node_bd hv_s (by omega) hj_lt (cumBranchFrom_succ P hj_ge ▸ Nat.pow_add 2 _ _ ▸ hv')).2
  have hbs_eq := dfsAdvance_hbs_eq hj_lt hv_s
  have hrem : idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1) < 2 ^ P.remBits (3 + k) := by
    simpa only [TreeSchedule.idCompRightUniv, ite_eq_right (show ¬ 3 + k + 1 ≤ 1 by omega),
      Nat.add_sub_cancel] using stepCoord_primR_lt (by omega : 1 ≤ 3 + k) hj_lt ⟨idJ, hidJ_lt⟩
  have hq_fit : Fits w ((rqJ <<< P.remBits (3 + k)) +
      (idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1))) :=
    (cumRemFrom_step_lt hj_ge hrqJ_lt hrem).trans_le ((Nat.pow_le_pow_right Nat.two_pos
      ((Nat.le_add_left _ _).trans (telescoping_coord_bits P (ℓ₀ := 3) (j := 3 + k + 1)
        (by decide) (by omega) hj_lt).le)).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two (hv_s.hready.idBits_lt (by decide) (by omega))).le)
  set dummy := scratchDummySeeds P e.sc.streamBase e.dfsScratchOff lo.leafSubBits n_clmul w s.mem
  obtain ⟨hsp_pre, vNext, hvNext_lt, rem_j, _, _, hft_step⟩ :=
    stepCoordFwdProg_spec (seeds := dummy) hv_s.hready hwf_s (by omega) hj_lt 0 hp_bd hc_bd
      (fun v hv hu => scratchDummySeeds_eq P _ _ _ _ _ _ hj_ge hj_lt.le hv hu)
      (fun v' hv' hu' => scratchDummySeeds_eq P _ _ _ _ _ _ (by omega) hj_lt
        (cumBranchFrom_succ P hj_ge ▸ Nat.pow_add 2 _ _ ▸ hv') hu')
      vRel hvRel_lt ((Nat.zero_mul _).symm ▸ (Nat.zero_add _).symm ▸
        hvRel_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)))
      ⟨idJ, hidJ_lt⟩ rqJ ⟨0, P.quotUniv_pos (3 + k)⟩ hq_fit
  have hld_bd : e.descBaseOff + (3 + k + 1 + 1) * (24 * e.descFieldBits) ≤ totalBits :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.succ_lt_succ hj_lt)))
      _).trans hv_s.hdesc_bd
  refine ⟨dfsAdvanceCoord_pre_helper hj_lt hv_s hld_bd hsp_pre, ?_⟩
  dsimp only [arg, dfsAdvanceCoordProg]
  rw [Nat.add_assoc 48, ← Nat.zero_add (routerRoundCostBound P (3 + k) n_clmul + _)]
  refine ((readLevelDesc_framedTriple hv_s.w_eq hv_s.hdesc_rep.fieldBits_pos hld_bd hv_s.w_pos
    hv_s.hready.hfr_st).mono le_rfl fun _ _ h1 => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [h1.1, h1.2, hv_s.w_eq, hv_s.hdesc_rep (3 + k + 1) hj_lt,
    mkCanonicalLevelDesc_sub3RelOff _ _ _ _ hj_ge,
    mkCanonicalLevelDesc_stride_inner _ _ _ _ (by omega) hj_lt,
    mkCanonicalLevelDesc_sub3RelOff _ _ _ _ (by omega),
    mkCanonicalLevelDesc_childStride (3 + k + 1) hv_s (by omega)]
  refine ((buildStepCoord_framedTriple w _ s).mono le_rfl fun _ _ h2 => ?_).bind.frame_mono
    (Set.empty_union _).subset
  rw [h2.1, h2.2, hbs_eq.2]
  obtain ⟨hres_s, hfr_s, hwf_s', hready_s', hst_s', hlow_s'⟩ := hft_step.post
  refine Memory.framedTriple_iff.mpr ⟨hft_step.validHistory, hft_step.cost_le,
    ⟨hfr_s.symm.le, fun a _ ha =>
      if hst : e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w then
        hst_s' a hst.1 hst.2
      else hlow_s' a (lt_of_not_ge fun hge => ha ⟨hst, hge⟩)⟩,
    hfr_s, hwf_s', hv_s.congr_ready hready_s'
      (fun _ _ hbd => readBitsAt_congr_of_add_le hv_s.w_pos (hbd.trans hv_s.hdesc_bd) hst_s')
      (fun _ _ hbd => readBitsAt_congr_of_add_le hv_s.w_pos (hbd.trans hv_s.hlst_bd) hst_s'),
    hst_s', hlow_s', ?_⟩
  rw [hres_s]
  exact ⟨cumBranchFrom_succ P hj_ge ▸ Nat.pow_add 2 _ _ ▸ hvNext_lt,
    (dummy.stepCoordEquiv (by omega) hj_lt _).id.isLt, cumRemFrom_step_lt hj_ge hrqJ_lt rem_j.isLt,
    fun hnd hsem => dfsLevelLoop_inner_miss_sem (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_lt
      hwf_s hv_s hM_s hvRel_lt hidJ_lt hp_bd hc_bd hq_fit hnd
      ((clientResult_width w _ s).symm.trans hres_s) hsem⟩

/-! ## Section 3: Non-vacuity witnesses -/

private example : ∃ (w : ℕ) (aIn0 aIn1 : DfsNodeProbeArgs) (sIn : Memory.State)
      (aLf0 aLf1 : DfsNodeProbeArgs) (sLf : Memory.State),
      DfsInnerProbePre w aIn1 sIn ∧ (Memory.spec 0).clientResult sIn (dfsInnerProbeProg aIn1) = 1 ∧
      DfsInnerProbePre w aIn0 sIn ∧ (Memory.spec 0).clientResult sIn (dfsInnerProbeProg aIn0) = 0 ∧
      DfsLeafProbePre w aLf1 sLf ∧ (Memory.spec 0).clientResult sLf (dfsLeafProbeProg aLf1) = 1 ∧
      DfsLeafProbePre w aLf0 sLf ∧
      (Memory.spec 0).clientResult sLf (dfsLeafProbeProg aLf0) = 0 := by
  let e1 : DfsEnv := ⟨⟨8, 0, 0, 0, 1, 0, 0⟩, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 8, 1⟩
  let d1 : LevelDesc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  let sIn : Memory.State := ⟨fun a => if a = 0 then 1 else 0, 8⟩
  let sLf : Memory.State := ⟨fun a => if a = 1 then 1 else 0, 8⟩
  have ⟨h1_8, h4_8, h1_16, h8_16, h9_16, hf1, hf4, hf8, hf9, hp8, hp16⟩ :
      1 ≤ 8 ∧ 4 ≤ 8 ∧ 1 ≤ 16 ∧ 8 ≤ 16 ∧ 9 ≤ 16 ∧ 1 < 2 ^ 8 ∧ 4 < 2 ^ 8 ∧ 8 < 2 ^ 8 ∧ 9 < 2 ^ 8 ∧
      packedWords 8 1 8 ≤ 8 ∧ packedWords 16 1 8 ≤ 8 := by decide
  have h1 : readBitsAt 0 0 4 8 sIn.mem = 1 := by decide
  have h2 : readBitsAt 0 0 1 8 sLf.mem = 0 := by decide
  have h3 : readBitsAt 0 8 1 8 sLf.mem = 1 := by decide
  refine ⟨8, ⟨e1, { d1 with tableCap := 0 }, 0, 0⟩, ⟨e1, d1, 0, 0⟩, sIn,
    ⟨{ e1 with leafChooseUn := 0 }, d1, 0, 0⟩, ⟨e1, d1, 0, 0⟩, sLf,
    ⟨rfl, fun _ => ⟨8, Nat.zero_lt_one, le_rfl, h4_8, hf4, hp8⟩⟩, ?_,
    ⟨rfl, fun h => absurd h (lt_irrefl 0)⟩, (clientResult_dfsInnerProbeProg _ _).trans rfl,
    ⟨16, rfl, Nat.zero_lt_one, h1_8, Nat.zero_lt_one, h1_8, Nat.zero_lt_one,
      h1_16, hf1, h9_16, hf9, hp16⟩, ?_,
    ⟨16, rfl, Nat.zero_lt_one, h1_8, Nat.zero_lt_one, h1_8, Nat.zero_lt_one,
      h1_16, hf1, h8_16, hf8, hp16⟩, (clientResult_dfsLeafProbeProg _ _).trans rfl⟩
  · rw [clientResult_dfsInnerProbeProg]
    dsimp only [e1, d1]
    rw [ite_eq_right Nat.one_ne_zero, h1]
    decide
  · rw [clientResult_dfsLeafProbeProg]
    dsimp only [e1, d1]
    rw [h2, ite_eq_left Nat.zero_lt_one, Nat.zero_mul, Nat.add_zero, h3]
    rfl

private def stepSched : TreeSchedule :=
  { univ := 1, valBound := 2, cap := 32, depth := 4, branchBits := fun _ => 1,
    nFloor := fun ℓ => 2 ^ (5 - ℓ), delta := fun _ => 0, idBits := fun ℓ => 5 - ℓ,
    quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := Nat.zero_lt_two, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := Nat.zero_lt_two, nFloor_zero := rfl,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    inner_cap_le := fun ℓ _ hℓ => by
      rw [Nat.sub_zero, Nat.sub_zero, pow_one, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right Nat.two_pos (by omega),
    nFloor_pos := fun _ _ => Nat.two_pow_pos _,
    delta_lt_nFloor := fun _ _ _ => Nat.two_pow_pos _,
    nFloor_step_le := fun ℓ hℓ => by
      rw [pow_one, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right Nat.two_pos (by omega),
    idBits_step_le := fun _ _ _ => by omega,
    nHigh_le_two_pow_idBits := fun _ _ _ => le_rfl }

private def stepLo : LayoutOffsets :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 1⟩

private def descField (d : LevelDesc) (k : ℕ) : ℕ :=
  match k with
  | 0 => d.cumBranchBits | 1 => d.branchBits | 2 => d.nLow | 3 => d.nHigh
  | 4 => d.idBits | 5 => d.remBits | 6 => d.cumRemFrom3 | 7 => d.quotBits
  | 8 => d.nodeHashSeedBits | 9 => d.idSeedBits | 10 => d.usesDoubleTab | 11 => d.dtCharBits
  | 12 => d.triRouterCeff | 13 => d.triRouterHalfLimbs | 14 => d.triRouterKdeg | 15 => d.triIdCeff
  | 16 => d.triIdHalfLimbs | 17 => d.seedBaseOff | 18 => d.waitBaseOff | 19 => d.tableCap
  | 20 => d.metaBaseOff | 21 => d.cumPayloadQuotBits | 22 => d.cumPayloadSlots | _ => d.sub3RelOff

private def stepBaseMem (a : ℕ) : ℕ :=
  if a < 120 then descField (mkCanonicalLevelDesc stepSched stepLo 1 (a / 24)) (a % 24)
  else if a = 121 ∨ a = 122 then 1 else 0

private theorem step_pk_le3 {W N k : ℕ} (h248 : 248 ≤ W) (h : N * k ≤ 42) :
    packedWords N k W ≤ 3 :=
  Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) 2

private theorem step_pk_st {B W : ℕ} (h248 : 248 ≤ W) : packedWords (B * W) 1 W ≤ B + 2 := by
  unfold packedWords
  rw [Nat.mul_one, Nat.add_sub_assoc (by omega : 1 ≤ W), Nat.mul_comm B W,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem step_safe {B W U M : ℕ} (h248 : 248 ≤ W) (hU : U ≤ 32) (hM : M ≤ 4)
    (s : Memory.State) (hfr : s.frontier = B + 16) :
    ScratchSafeAt W (B * W) 0 (B + 4) (B + 8) (clmulChunkBits 1)
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s := by
  have ht : trinomialTargetBits U M ≤ 5 :=
    max_le ((Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)) (by omega)
  have h3 : 2 * 3 ^ trinomialStep U M ≤ 15 :=
    (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)
  have hhm := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
  have hhalf : effHalfLimbs 1 (trinomialStep U M) ≤ 7 :=
    (Nat.le_mul_of_pos_right _ (effChunkBits_pos 1 (trinomialStep U M))).trans (by omega)
  have := step_pk_le3 h248
    (((Nat.mul_assoc _ _ _).trans (congrArg (6 * ·) hhm)).trans_le (by omega))
  have := step_pk_le3 h248 (by decide : 2 ^ (2 * clmulChunkBits 1) * (2 * clmulChunkBits 1) ≤ 42)
  have := step_pk_st (B := B) h248
  exact ⟨((Nat.mul_le_mul_left 6 hhalf).trans (by omega : 42 ≤ W)).trans_lt Nat.lt_two_pow_self,
    by omega, Or.inl (by omega), Or.inl (by omega)⟩

private theorem step_ready {B W : ℕ} (hW : W = B + B + 2) (h248 : 248 ≤ W) (s : Memory.State)
    (hfr : s.frontier = B + 16) (htab : ClmulTabRep (B + 4) (clmulChunkBits 1) W s.mem) :
    SeedEvalReady stepSched W (B * W) 0 (B + 4) (B + 8) 1 s :=
  have hW_lt : W < 2 ^ (B + 2) := by
    have := Nat.lt_two_pow_self (n := B)
    rw [hW, Nat.pow_add]
    omega
  { h2bTri_lt := lt_of_eq_of_lt rfl (by omega : 2 < W), htab := htab,
    hid1_lt := lt_of_eq_of_lt rfl (by omega : 4 < W),
    hfit_tb := ((Nat.mul_le_mul_right W (Nat.lt_two_pow_self (n := B)).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hW_lt (Nat.two_pow_pos B))).trans_eq
      (by rw [← Nat.pow_add, ← Nat.add_assoc, ← hW]),
    hfr_st := (Nat.zero_add _).symm ▸ (step_pk_st (B := B) h248).trans (by omega),
    hfr_cl := (Nat.add_le_add_left (step_pk_le3 h248 (by decide)) (B + 4)).trans (by omega),
    hnumNodes_fit := (by decide : stepSched.numNodes 4 < 248).trans
      (h248.trans_lt Nat.lt_two_pow_self),
    hid_tri_ready := fun ℓ h1 hℓ => step_safe h248
      ((by decide : ∀ ℓ ≤ 4, stepSched.idCompRightUniv ℓ ≤ 32) ℓ hℓ)
      (Nat.sub_le_sub_left h1 5) s hfr,
    hrouter_tri_ready := fun ℓ hℓ _ => step_safe h248
      ((by decide : ∀ ℓ < 4, stepSched.routerRightUniv ℓ ≤ 32) ℓ hℓ)
      (Nat.succ_le_succ (Nat.zero_le 3)) s hfr }

private theorem step_readWord {B W : ℕ} (hBW : B < W) (hbd : ∀ a, stepBaseMem a ≤ B)
    {mem : ℕ → ℕ} (hs : ∀ a ≤ 122, mem a = stepBaseMem a) {a : ℕ} (ha : a ≤ 122) :
    readBitsAt 0 (a * W) W W mem = stepBaseMem a := by
  simp only [readBitsAt, readBitSlice, Nat.mul_div_cancel _ (by omega : 0 < W), Nat.mul_mod_left,
    Nat.sub_zero, min_self, Nat.sub_self, pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.shiftRight_zero, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, hs a ha,
    Nat.mod_eq_of_lt ((hbd a).trans_lt (Nat.lt_of_le_of_lt hBW.le Nat.lt_two_pow_self))]

private theorem readLevelDescPure_eq_of_fields {loc : LevelDescLoc} {mem : ℕ → ℕ} {d : LevelDesc}
    (h : ∀ k < 24, readBitsAt loc.streamBase (loc.descBaseOff + loc.level * (24 * loc.fieldBits) +
      k * loc.fieldBits) loc.fieldBits loc.wordBits mem = descField d k) :
    readLevelDescPure loc mem = d := by
  cases d
  dsimp only [readLevelDescPure]
  congr 1 <;> exact h _ (by decide)

private theorem step_base_exists : ∃ (B W : ℕ), 123 + 2 ^ (sub3TotalBits stepSched 1 + 2) ≤ B ∧
    W = B + B + 2 ∧ sub3TotalBits stepSched 1 ≤ B ∧ ∀ a, stepBaseMem a ≤ B := by
  let B := 123 + 2 ^ (sub3TotalBits stepSched 1 + 2) + sub3TotalBits stepSched 1 +
    ∑ k ∈ range 120, descField (mkCanonicalLevelDesc stepSched stepLo 1 (k / 24)) (k % 24)
  refine ⟨B, B + B + 2, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), rfl,
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), fun a => ?_⟩
  dsimp only [stepBaseMem]
  split_ifs with ha
  · exact (single_le_sum (f := fun k => descField
      (mkCanonicalLevelDesc stepSched stepLo 1 (k / 24)) (k % 24))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr ha)).trans (Nat.le_add_left _ _)
  · exact (by decide : 1 ≤ 123).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · exact Nat.zero_le _

/-- Non-vacuity witness for `InitDfsTabValid3` and `DfsAdvanceCoordPre` at `depth = 4`, placing
`dfsTabOff = 123 * W` with room `2 ^ (sub3TotalBits P 1 + 2) * W` before `B * W` and
`packedWords (B * W) 1 W ≤ B + 4` disjoint from `clmulBase = B + 4`. -/
theorem InitDfsTabValid3.exists_witness :
    ∃ (P : TreeSchedule) (lo : LayoutOffsets) (B W : ℕ) (s : Memory.State),
      P.depth = 4 ∧ P.cap = 32 ∧ P.idBits 3 = 2 ∧ P.idBits 4 = 1 ∧ P.nLow 4 = 2 ∧
      2 * P.tableCap 3 * (P.idBits 3 + 4) ≤ W ∧ 248 ≤ W ∧
      123 + 2 ^ (sub3TotalBits P 1 + 2) ≤ B ∧ sub3TotalBits P 1 ≤ B ∧ B < W ∧
      packedWords (B * W) 1 W ≤ B + 4 ∧ Memory.WellFormed W s ∧
      let e := mkCanonicalDfsEnv P W 0 (B + 4) (B + 8) 1 0 W 0 (120 * W) (123 * W) 1 (121 * W) W
      InitDfsTabValid3 P lo W (B * W) 1 e s ∧
      DfsAdvanceCoordPre W ⟨e, mkCanonicalLevelDesc P lo 1 3, 3, ⟨0, 0, 0⟩⟩ s := by
  obtain ⟨B, W, hB_bd, hW_eq, hs3_le, hbd⟩ := step_base_exists
  have hB123 : 123 ≤ B := (Nat.le_add_right 123 _).trans hB_bd
  have ⟨h248, hBW⟩ : 248 ≤ W ∧ B < W := by omega
  have hcl := initClmulTabGenProg_framedTriple (w := W) (clmulBase := B + 4)
    (b_tri := clmulChunkBits 1) (s₀ := ⟨stepBaseMem, B + 16⟩)
    ⟨(by omega : B + 16 < W).trans Nat.lt_two_pow_self,
      fun a => (hbd a).trans_lt (hBW.le.trans_lt Nat.lt_two_pow_self)⟩
    ((Nat.add_le_add_left (step_pk_le3 h248 (by decide)) (B + 4)).trans
      (show B + 4 + 3 ≤ B + 16 by omega))
  set s₀ := (Memory.spec W).clientState ⟨stepBaseMem, B + 16⟩
    (initClmulTabGenProg (clmulChunkBits 1, clmulLayout (B + 4) (clmulChunkBits 1) W))
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := hcl.post
  have hs₀_eq (a : ℕ) (ha : a ≤ 122) : s₀.mem a = stepBaseMem a :=
    hcl.modifies.2 a (show a < B + 16 by omega) fun hm => absurd hm.1 (by omega)
  let e := mkCanonicalDfsEnv stepSched W 0 (B + 4) (B + 8) 1 0 W 0 (120 * W) (123 * W) 1 (121 * W) W
  have hv₀ : InitDfsTabValid3 stepSched stepLo W (B * W) 1 e s₀ :=
    ⟨step_ready hW_eq h248 s₀ hfr₀ htab₀, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
      le_of_eq_of_le ((Nat.zero_add _).trans (Nat.mul_assoc 5 24 W).symm)
        (Nat.mul_le_mul_right W (by omega)),
      (Nat.add_le_add_left (hs3_le.trans hBW.le) _).trans
        (le_of_eq_of_le (Nat.succ_mul 120 W).symm (Nat.mul_le_mul_right W (by omega))),
      le_of_eq_of_le ((congrArg (121 * W + · * W) (by decide :
        (2 ^ stepSched.idBits stepSched.depth).choose (stepSched.nLow stepSched.depth) *
          2 ^ stepSched.idBits stepSched.depth = 2)).trans (Nat.add_mul 121 2 W).symm)
        (Nat.mul_le_mul_right W hB123),
      fun ℓ hℓ => readLevelDescPure_eq_of_fields fun k hk => by
        dsimp only [stepSched] at hℓ
        dsimp only [e, mkCanonicalDfsEnv, mkCanonicalScalars]
        rw [show 0 + ℓ * (24 * W) + k * W = (24 * ℓ + k) * W by ring,
          step_readWord hBW hbd hs₀_eq (by omega), stepBaseMem,
          ite_eq_left (by omega : 24 * ℓ + k < 120), Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk],
      fun subIdx u => by
        have hsu : subIdx.val = 0 := Nat.lt_one_iff.mp (subIdx.isLt.trans_eq (by decide))
        have hu2 : u.val < 2 := u.isLt
        dsimp only [e, mkCanonicalDfsEnv, mkCanonicalScalars]
        rw [show 121 * W + (subIdx.val * 2 ^ stepSched.idBits stepSched.depth + u.val) * W =
          (121 + u.val) * W from (congrArg (121 * W + · * W)
            (by rw [hsu, zero_mul, zero_add])).trans (Nat.add_mul 121 u.val W).symm,
          step_readWord hBW hbd hs₀_eq (by omega), stepBaseMem,
          ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ⟨fun _ => (eq_univ_of_card _ (((Cslib.BitString.subsetEquiv _ _).symm
          subIdx).property.trans (by decide))) ▸ mem_univ u, fun _ => Nat.one_pos⟩⟩
  exact ⟨stepSched, stepLo, B, W, s₀, rfl, rfl, rfl, rfl, rfl, Nat.zero_le W, h248, hB_bd,
    hs3_le, hBW, (step_pk_st h248).trans (Nat.add_le_add_left (by decide) B), hwf₀, hv₀,
    (dfsAdvanceCoord_step_spec (k := 0) (vRel := 0) (idJ := 0) (rqJ := 0) _
      ⟨0, Nat.two_pow_pos _⟩ (by decide) hwf₀ hv₀ rfl (Nat.two_pow_pos _)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep
end
