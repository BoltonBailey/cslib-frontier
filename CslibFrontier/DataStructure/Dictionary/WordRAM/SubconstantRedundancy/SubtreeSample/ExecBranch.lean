/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecInv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopCanonical
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Compiled Step Blocks for Subtree Seed Sampling (`SubtreeSample.ExecBranch`)

Original formalization infrastructure toward `#5349` (Algorithm 4 in [LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5](https://arxiv.org/html/2310.20536v1#S5)). Wires the realized
environment builders of `SubtreeSample.LoopCanonical` and the canonical per-node step contracts of
`SubtreeSample.ExecSteps` into width-free (`¬ReadsWidth`) `Code .standard` step blocks over a
shared `12 + wBuf + nSub` scratch-register bank, targeting the invariants of
`SubtreeSample.ExecInv`:

1. **Input bundle and register layout (`§1`)**: the `24`-word `SubtreeSampleInput` record
   (`lvl0, rootNode, len, useAlt, cfg, rsBases`) with `encSubtreeSampleInput`, `LoopRegLayout`,
   `SubtreeBranchPre`, and `ScanRegsInv` (extending `InnerLoopRegs` with slots `7..10` for
   `curNode`, `lo`, `hi`, and `lenR`). Unlike `NodeSeedStepArgs` (`25` words), `SubtreeSampleInput`
   omits the per-node slice offset `lo` because the subtree buffer always starts at index `0`.
   Scratch slots `0..10` hold loop and scan scalars, slot `11` holds the scan flag and
   `EmitNodeSeedSpec`'s `oneReg`, slots `[12, 12 + wBuf)` hold prepared runtime environments
   (`62 ≤ wBuf` covers `NodeSeedTrialInput` of width `62`, `RouteNodeSliceEnv` of width `49`, and
   `CompressLeafEnv` of width `18`), and slots `[12 + wBuf, 12 + wBuf + nSub)` hold callee scratch.
2. **Per-node cost unit, step law, and scratch monotonicity (`§2`)**: `subtreeNodeCost` (stated in
   terms of `nodeHashSeedBits`, `nFloor`, `idCompressorCostBound`, and `routerRoundCostBound`,
   matching `ExecSteps`), `nFloor_le_subtreeNodeCost`, `subtreeNodeStepLaw`, `InnerBranchPost`, and
   `RadixScratchValid.mono` (shrinking a single root-level scratch placement along
   `Ops.idBits_anti_of_le` and `packedWords_mono`).
3. **Level-span, slice-scan, and branch blocks (`§3–§4`)**: `emitSpanCode`, `emitScanCode`,
   `emitInnerBranchPosCode`, and `emitInnerBranchNegCode`, with `¬ReadsWidth` proofs and execution
   theorems `canonical_outerSpan_step`, `canonical_scanSlice_step`, `canonical_innerBranchPos`, and
   `canonical_innerBranchNeg`. In the leaf branch (`j = depth`), `compressLeafLoopProg` reads its
   initial loop counter `0` directly from slot `5` (`isInner = 0`) and its length from slot `10`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SubtreeSampleInput`,
  `encSubtreeSampleInput`: `24`-word top-level subtree-sampling input record and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopRegLayout`:
  injectivity of `tmp` and pairwise disjointness among `frontier`, `src`, and `tmp` (`src`
  registers may alias each other, matching `Realizes.Spec`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SubtreeBranchPre`:
  shared regime-width, frontier, and encoded-input premises for the four compiled step blocks.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ScanRegsInv`:
  post-scan register invariant extending `InnerLoopRegs` with slots `7..10`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.subtreeNodeCost`,
  `nFloor_le_subtreeNodeCost`: per-node schedule cost unit at level `j` and its lower bound
  `P.nFloor j ≤ subtreeNodeCost P j`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.subtreeNodeStepLaw`,
  `InnerBranchPost`: single-node seed-row update kernel and distributional branch postcondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.emitSpanCode`,
  `emitScanCode`, `emitInnerBranchPosCode`, `emitInnerBranchNegCode`: compiled `Code .standard`
  step-block emitters for level-span lookup, slice scanning, inner-level sampling/routing, and
  leaf-level sampling/compression.

## Main results

* `RadixScratchValid.mono`: monotonicity of `canonicalRadixSortEnv.workReg` and `RadixScratchValid`
  under deeper levels (`1 ≤ j₀ ≤ j ≤ depth`) and smaller slice lengths (`lenR ≤ maxLen`).
* `emitSpanCode_not_readsWidth`, `emitScanCode_not_readsWidth`,
  `emitInnerBranchPosCode_not_readsWidth`, `emitInnerBranchNegCode_not_readsWidth`: width-freedom
  (`¬ReadsWidth`) of the four emitted `Code .standard` step blocks.
* `canonical_outerSpan_step`: executes `emitSpanCode` in `≤ cSp * 97` steps, producing the closing
  cutoff `c.len` and `InnerLoopInv` at `rIdx = 0` after zeroing slots `6` and `8`.
* `canonical_scanSlice_step`: executes `add rCurNode rBaseJ rR` followed by `emitScanCode` in
  `≤ (cChk * 3 + 3) * (hi - lo + 1) + 2` steps, preserving memory and establishing `ScanRegsInv`.
* `canonical_innerBranchPos`, `canonical_innerBranchNeg`: establish `InnerBranchPost` for the
  inner-level (`1 ≤ j < depth`) and leaf-level (`j = depth`) sample-and-advance branch blocks.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open scoped ENNReal

/-! ## Section 1: Input Bundle, Register Layout, and Shared Wiring -/

/-- Compact `24`-word input record for top-down subtree seed sampling: the four scalar call
parameters (`lvl0`, `rootNode`, `len`, `useAlt`) followed by the `17`-word `SubtreeLoopCfg` and
`3`-word external `RadixScratchBases`. -/
structure SubtreeSampleInput where
  /-- Subtree root level `ℓ₀`. -/
  lvl0 : ℕ
  /-- Subtree root node index at level `lvl0`. -/
  rootNode : ℕ
  /-- Number of active items stored in `workSubtreeItemsOff` starting at slot `0`. -/
  len : ℕ
  /-- Seed-region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  /-- Compact `17`-word subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- External word-aligned radix-sort scratch bases (`3` words). -/
  rsBases : RadixScratchBases
  deriving DecidableEq

/-- Faithful `24`-word register encoding of `SubtreeSampleInput`. -/
word_enc_structure encSubtreeSampleInput : SubtreeSampleInput where
  lvl0 : wordWords, rootNode : wordWords, len : wordWords, useAlt : wordWords,
  cfg : encSubtreeLoopCfg, rsBases : encRadixScratchBases

instance : WordEncoding SubtreeSampleInput := ⟨24, encSubtreeSampleInput⟩

/-- Injectivity of the `nTmp`-word scratch bank `tmp` and pairwise disjointness among `frontier`,
the `24`-word `SubtreeSampleInput` source bank `src`, and `tmp`. Source registers in `src` may
alias each other, matching `Realizes.Spec`. -/
structure LoopRegLayout {r nTmp : ℕ} (frontier : Fin r)
    (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (tmp : Fin nTmp → Fin r) : Prop where
  /-- Scratch registers are pairwise distinct. -/
  tmp_inj : Function.Injective tmp
  /-- Source registers are disjoint from scratch registers. -/
  src_ne_tmp : ∀ i j, src i ≠ tmp j
  /-- Scratch registers are distinct from `frontier`. -/
  tmp_ne_fr : ∀ j, tmp j ≠ frontier
  /-- Source registers are distinct from `frontier`. -/
  src_ne_fr : ∀ i, src i ≠ frontier

section

variable {U V n R p_min q_min p_max q_max : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Shared regime-width, frontier, and encoded-input premises for all four compiled step blocks. -/
structure SubtreeBranchPre {r : ℕ} (c : SubtreeLoopCtx h) (rsBases : RadixScratchBases)
    (frontier : Fin r) (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (x : Data r) : Prop where
  /-- Universe size fits within `2 ^ c.w`. -/
  u_le : U ≤ 2 ^ c.w
  /-- Value-alphabet size fits within `2 ^ c.w`. -/
  v_le : V ≤ 2 ^ c.w
  /-- The canonical dictionary block lies within the initial frontier. -/
  fr_le : c.base + totalSpaceWords h c.w ≤ x.regs frontier
  /-- The source bank of `x` encodes the canonical `SubtreeSampleInput` for `(c, rsBases)`. -/
  input_eq : x.regs ∘ src = WordEncoding.encode
    (⟨c.lvl0, c.u₀.val, c.len, c.useAlt,
      toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), rsBases⟩ : SubtreeSampleInput)

/-- Post-scan register invariant extending `InnerLoopRegs` (slots `0..6`) with the active node
index `curNode` (slot `7`), slice start `lo` (slot `8`), slice end `hi` (slot `9`), and slice
length `hi - lo` (slot `10`). -/
structure ScanRegsInv {r nTmp : ℕ} (c : SubtreeLoopCtx h) (frontier : Fin r) (h11 : 11 ≤ nTmp)
    (tmp : Fin nTmp → Fin r) (x : Data r) (j rIdx lo hi : ℕ) (z : Data r) : Prop
    extends InnerLoopRegs c frontier (by omega) tmp x j rIdx z where
  /-- Slot `7` holds `subtreeBase P c.lvl0 c.u₀.val j + rIdx`. -/
  r_curNode : z.regs (tmp ⟨7, by omega⟩) =
    subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx
  /-- Slot `8` holds the slice start `lo`. -/
  r_lo : z.regs (tmp ⟨8, by omega⟩) = lo
  /-- Slot `9` holds the slice end `hi`. -/
  r_hi : z.regs (tmp ⟨9, by omega⟩) = hi
  /-- Slot `10` holds the slice length `hi - lo`. -/
  r_lenR : z.regs (tmp ⟨10, h11⟩) = hi - lo

private abbrev tmpSlice {r nTmp : ℕ} (tmp : Fin nTmp → Fin r) (off m : ℕ) (hm : off + m ≤ nTmp) :
    Fin m → Fin r :=
  fun i => tmp ⟨off + i.val, by omega⟩

private abbrev outSubSlot {r nTmp : ℕ} (tmp : Fin nTmp → Fin r) (off₁ l off₂ n : ℕ)
    (h1 : off₁ + l ≤ off₂) (h2 : off₂ + (n + 1) ≤ nTmp) : Fin (l + n + 1) → Fin r :=
  show Fin (l + (n + 1)) → Fin r from
    Fin.append (tmpSlice tmp off₁ l (by omega)) (tmpSlice tmp off₂ (n + 1) h2)

private abbrev snocReg {r k : ℕ} (u : Fin k → Fin r) (reg : Fin r) : Fin (k + 1) → Fin r :=
  Fin.append u (fun _ : Fin 1 => reg)

private abbrev srcCfg {r : ℕ} (src : Fin 24 → Fin r) : Fin 17 → Fin r :=
  fun i => src (Fin.castAdd 3 (Fin.natAdd 4 i))

private abbrev srcRs {r : ℕ} (src : Fin 24 → Fin r) : Fin 3 → Fin r :=
  fun i => src (Fin.natAdd 21 i)

private abbrev spanArgSrc {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Fin 20 → Fin r :=
  snocReg (snocReg (snocReg (srcCfg src) (src 0)) (src 1)) (tmp ⟨2, by omega⟩)

private abbrev chkArgSrc {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Fin 20 → Fin r :=
  snocReg (snocReg (snocReg (srcCfg src) (src 2)) (tmp ⟨7, by omega⟩)) (tmp ⟨9, by omega⟩)

private abbrev routeArgSrc {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Fin 22 → Fin r :=
  snocReg (snocReg (snocReg (snocReg (snocReg (srcCfg src)
    (tmp ⟨2, by omega⟩)) (tmp ⟨7, by omega⟩)) (tmp ⟨8, by omega⟩)) (tmp ⟨10, by omega⟩)) (src 3)

private abbrev nodeSeedArgSrc {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Fin 25 → Fin r :=
  snocReg (snocReg (snocReg (snocReg (snocReg (Fin.append (srcCfg src) (srcRs src))
    (tmp ⟨2, by omega⟩)) (tmp ⟨7, by omega⟩)) (tmp ⟨8, by omega⟩)) (tmp ⟨10, by omega⟩)) (src 3)

private abbrev compressArgSrc {r wBuf nSub : ℕ} (tmp : Fin (12 + wBuf + nSub) → Fin r)
    (hwBuf : 62 ≤ wBuf) : Fin 20 → Fin r :=
  snocReg (snocReg (tmpSlice tmp 12 18 (by omega)) (tmp ⟨5, by omega⟩)) (tmp ⟨10, by omega⟩)

private abbrev innerTailOps {r wBuf nSub : ℕ} (tmp : Fin (12 + wBuf + nSub) → Fin r) :
    Code .standard r :=
  .seq (.op (.copy (tmp ⟨8, by omega⟩) (tmp ⟨9, by omega⟩)))
    (.op (.bin .add (tmp ⟨6, by omega⟩) (tmp ⟨6, by omega⟩) (tmp ⟨0, by omega⟩)))

private def RegBelow {r nTmp : ℕ} (src : Fin 24 → Fin r) (tmp : Fin nTmp → Fin r)
    (bound : ℕ) (reg : Fin r) : Prop :=
  (∃ k, reg = src k) ∨ ∃ idx : Fin nTmp, idx.val < bound ∧ reg = tmp idx

private theorem regBelow_append {r nTmp k l bound : ℕ} {src : Fin 24 → Fin r}
    {tmp : Fin nTmp → Fin r} {u : Fin k → Fin r} {v : Fin l → Fin r}
    (hu : ∀ i, RegBelow src tmp bound (u i)) (hv : ∀ j, RegBelow src tmp bound (v j)) :
    ∀ i, RegBelow src tmp bound (Fin.append u v i) :=
  Fin.addCases (fun a => (Fin.append_left u v a).symm ▸ hu a)
    (fun b => (Fin.append_right u v b).symm ▸ hv b)

private theorem regBelow_snoc {r nTmp k bound : ℕ} {src : Fin 24 → Fin r}
    {tmp : Fin nTmp → Fin r} {u : Fin k → Fin r} {reg : Fin r}
    (hu : ∀ i, RegBelow src tmp bound (u i)) (hr : RegBelow src tmp bound reg) :
    ∀ i, RegBelow src tmp bound (snocReg u reg i) :=
  regBelow_append hu (fun _ => hr)

private theorem regBelow_tmp {r nTmp bound : ℕ} {src : Fin 24 → Fin r}
    {tmp : Fin nTmp → Fin r} (k : ℕ) {hk : k < nTmp} (hb : k < bound) :
    RegBelow src tmp bound (tmp ⟨k, hk⟩) :=
  Or.inr ⟨⟨k, hk⟩, hb, rfl⟩

private theorem regBelow_slice {r nTmp off m bound : ℕ} {src : Fin 24 → Fin r}
    {tmp : Fin nTmp → Fin r} {hm : off + m ≤ nTmp} (hb : off + m ≤ bound) :
    ∀ i, RegBelow src tmp bound (tmpSlice tmp off m hm i) :=
  fun i => Or.inr ⟨⟨off + i.val, by omega⟩, show off + i.val < bound by omega, rfl⟩

private theorem spanArgSrc_below {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) :
    ∀ i, RegBelow src tmp 3 (spanArgSrc src tmp i) :=
  regBelow_snoc (regBelow_snoc (regBelow_snoc (fun _ => Or.inl ⟨_, rfl⟩)
    (Or.inl ⟨0, rfl⟩)) (Or.inl ⟨1, rfl⟩)) (regBelow_tmp 2 (by decide))

private theorem chkArgSrc_below {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) :
    ∀ i, RegBelow src tmp 11 (chkArgSrc src tmp i) :=
  regBelow_snoc (regBelow_snoc (regBelow_snoc (fun _ => Or.inl ⟨_, rfl⟩)
    (Or.inl ⟨2, rfl⟩)) (regBelow_tmp 7 (by decide))) (regBelow_tmp 9 (by decide))

private theorem routeArgSrc_below {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) :
    ∀ i, RegBelow src tmp 12 (routeArgSrc src tmp i) :=
  regBelow_snoc (regBelow_snoc (regBelow_snoc (regBelow_snoc (regBelow_snoc
    (fun _ => Or.inl ⟨_, rfl⟩) (regBelow_tmp 2 (by decide))) (regBelow_tmp 7 (by decide)))
    (regBelow_tmp 8 (by decide))) (regBelow_tmp 10 (by decide))) (Or.inl ⟨3, rfl⟩)

private theorem nodeSeedArgSrc_below {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) :
    ∀ i, RegBelow src tmp 12 (nodeSeedArgSrc src tmp i) :=
  regBelow_snoc (regBelow_snoc (regBelow_snoc (regBelow_snoc (regBelow_snoc
    (regBelow_append (u := srcCfg src) (v := srcRs src)
      (fun _ => Or.inl ⟨_, rfl⟩) (fun _ => Or.inl ⟨_, rfl⟩))
    (regBelow_tmp 2 (by decide))) (regBelow_tmp 7 (by decide)))
    (regBelow_tmp 8 (by decide))) (regBelow_tmp 10 (by decide))) (Or.inl ⟨3, rfl⟩)

private theorem compressArgSrc_below {r wBuf nSub : ℕ} (src : Fin 24 → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) (hwBuf : 62 ≤ wBuf) :
    ∀ i, RegBelow src tmp (12 + wBuf) (compressArgSrc tmp hwBuf i) :=
  regBelow_snoc (regBelow_snoc (regBelow_slice (by omega))
    (regBelow_tmp 5 (by omega))) (regBelow_tmp 10 (by omega))

private theorem outSubSlot_idx {r nTmp off₁ l off₂ n : ℕ} {tmp : Fin nTmp → Fin r}
    (h1 : off₁ + l ≤ off₂) (h2 : off₂ + (n + 1) ≤ nTmp) (j : Fin (l + n + 1)) :
    ∃ idx : Fin nTmp, off₁ ≤ idx.val ∧ outSubSlot tmp off₁ l off₂ n h1 h2 j = tmp idx :=
  Fin.addCases (m := l) (n := n + 1)
    (fun a => ⟨⟨off₁ + a.val, by omega⟩, Nat.le_add_right _ _, Fin.append_left _ _ a⟩)
    (fun b => ⟨⟨off₂ + b.val, by omega⟩, show off₁ ≤ off₂ + b.val by omega,
      Fin.append_right _ _ b⟩) j

private theorem outSubSlot_disj {r nTmp k off₁ l off₂ n : ℕ} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin nTmp → Fin r} {s : Fin k → Fin r}
    (hreg : LoopRegLayout frontier src tmp) (h1 : off₁ + l ≤ off₂)
    (h2 : off₂ + (n + 1) ≤ nTmp) (hs : ∀ i, RegBelow src tmp off₁ (s i)) :
    let t := outSubSlot tmp off₁ l off₂ n h1 h2
    Function.Injective t ∧ (∀ i j, s i ≠ t j) ∧ (∀ j, t j ≠ frontier) ∧ (∀ i, s i ≠ frontier) := by
  refine ⟨?_, fun i j => ?_, fun j => ?_, fun i => ?_⟩
  · change Function.Injective
      (Fin.append (tmpSlice tmp off₁ l (by omega)) (tmpSlice tmp off₂ (n + 1) h2))
    exact Fin.append_injective_iff.mpr
      ⟨fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hreg.tmp_inj he))),
        fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hreg.tmp_inj he))),
        fun i j => hreg.tmp_inj.ne
          (Fin.ne_of_val_ne (show off₁ + i.val ≠ off₂ + j.val by omega))⟩
  · obtain ⟨idx, hge, heq⟩ := outSubSlot_idx h1 h2 j
    rw [heq]
    rcases hs i with ⟨m, hm⟩ | ⟨idx', hlt, hm⟩
    · exact hm ▸ hreg.src_ne_tmp m idx
    · exact hm ▸ hreg.tmp_inj.ne (Fin.ne_of_val_ne (show idx'.val ≠ idx.val by omega))
  · obtain ⟨idx, -, heq⟩ := outSubSlot_idx h1 h2 j
    exact heq ▸ hreg.tmp_ne_fr idx
  · rcases hs i with ⟨m, hm⟩ | ⟨idx, -, hm⟩
    · exact hm ▸ hreg.src_ne_fr m
    · exact hm ▸ hreg.tmp_ne_fr idx

private theorem outSubSlot_not_readsWidth {B : Basis} {δ α : Type}
    [WordEncoding δ] [WordEncoding α] {r nTmp off₁ off₂ n C : ℕ}
    {p : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width δ) → Fin r) →
      (Fin (WordEncoding.width α + n + 1) → Fin r) → Code B r}
    (hspec : Realizes.Spec B p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0) n C emit)
    {frontier : Fin r} {src : Fin 24 → Fin r} {tmp : Fin nTmp → Fin r}
    {s : Fin (WordEncoding.width δ) → Fin r} (hreg : LoopRegLayout frontier src tmp)
    (h1 : off₁ + WordEncoding.width α ≤ off₂) (h2 : off₂ + (n + 1) ≤ nTmp)
    (hs : ∀ i, RegBelow src tmp off₁ (s i)) :
    ¬ (emit frontier s (outSubSlot tmp off₁ (WordEncoding.width α) off₂ n h1 h2)).ReadsWidth := by
  obtain ⟨hinj, hst, htf, hsf⟩ := outSubSlot_disj hreg h1 h2 hs
  exact (hspec frontier s _ hinj hst htf hsf).1

private theorem run_outSub_framed {B : Basis} {δ α : Type}
    [WordEncoding δ] [WordEncoding α] {r nTmp w off₁ off₂ n C cost : ℕ}
    {p : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width δ) → Fin r) →
      (Fin (WordEncoding.width α + n + 1) → Fin r) → Code B r}
    (hspec : Realizes.Spec B p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0) n C emit)
    {frontier : Fin r} {src : Fin 24 → Fin r} {tmp : Fin nTmp → Fin r}
    {s : Fin (WordEncoding.width δ) → Fin r} (hreg : LoopRegLayout frontier src tmp)
    (h1 : off₁ + WordEncoding.width α ≤ off₂) (h2 : off₂ + (n + 1) ≤ nTmp)
    (hs : ∀ i, RegBelow src tmp off₁ (s i)) {d : δ} {z : Data r}
    {S : Set ℕ} {Q : α → Memory.State → Prop}
    (hz_b : z.Bounded w) (hin : z.regs ∘ s = WordEncoding.encode d)
    (hsafe : safe w d (memoryState frontier z))
    (hft : Memory.FramedTriple w (memoryState frontier z) (p d) cost S Q) :
    ∃ (y : Data r) (res : α),
      ExecWithin w (emit frontier s (outSubSlot tmp off₁ (WordEncoding.width α) off₂ n h1 h2))
        z y (C * (cost + 1)) ∧
      y.Bounded w ∧
      Memory.Modifies S (memoryState frontier z) (memoryState frontier y) ∧
      Q res (memoryState frontier y) ∧
      y.regs ∘ tmpSlice tmp off₁ (WordEncoding.width α) (by omega) = WordEncoding.encode res ∧
      ∀ i, i ≠ frontier → (∀ idx : Fin nTmp, off₁ ≤ idx.val → tmp idx ≠ i) →
        y.regs i = z.regs i := by
  obtain ⟨hinj, hst, htf, hsf⟩ := outSubSlot_disj hreg h1 h2 hs
  obtain ⟨hvh, hcost, hmod, hpost⟩ := Memory.framedTriple_iff.mp hft
  obtain ⟨y, hex, hms, hout, hfr⟩ :=
    (hspec frontier s _ hinj hst htf hsf).2 w d z hz_b hin hsafe hvh
  have hmc : memoryCost (p d) (memoryState frontier z) ≤ cost :=
    (memoryCost_eq_totalCost w (p d) (memoryState frontier z)).le.trans hcost
  rw [← hms] at hmod hpost
  refine ⟨y, (Memory.spec w).clientResult (memoryState frontier z) (p d),
    hex.mono (Nat.mul_le_mul_left C (Nat.add_le_add_right hmc 1)), hex.bounded hz_b, hmod, hpost,
    funext fun i => (congrArg y.regs
      (Fin.append_left _ (tmpSlice tmp off₂ (n + 1) h2) i)).symm.trans (hout i),
    fun i hif hnt => hfr i hif fun j hj => ?_⟩
  obtain ⟨idx, hge, heq⟩ := outSubSlot_idx h1 h2 j
  exact hnt idx hge (heq.symm.trans hj)

private theorem run_outSub_readOnly {B : Basis} {δ α : Type}
    [WordEncoding δ] [WordEncoding α] {r nTmp w off₁ off₂ n C cost : ℕ}
    {p : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width δ) → Fin r) →
      (Fin (WordEncoding.width α + n + 1) → Fin r) → Code B r}
    (hspec : Realizes.Spec B p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0) n C emit)
    {frontier : Fin r} {src : Fin 24 → Fin r} {tmp : Fin nTmp → Fin r}
    {s : Fin (WordEncoding.width δ) → Fin r} (hreg : LoopRegLayout frontier src tmp)
    (h1 : off₁ + WordEncoding.width α ≤ off₂) (h2 : off₂ + (n + 1) ≤ nTmp)
    (hs : ∀ i, RegBelow src tmp off₁ (s i)) {d : δ} {z : Data r} {val : α}
    (hz_b : z.Bounded w) (hin : z.regs ∘ s = WordEncoding.encode d)
    (hsafe : safe w d (memoryState frontier z))
    (hft : Memory.FramedTriple w (memoryState frontier z) (p d) cost ∅ fun res t =>
      t = memoryState frontier z ∧ res = val) :
    ∃ y : Data r,
      ExecWithin w (emit frontier s (outSubSlot tmp off₁ (WordEncoding.width α) off₂ n h1 h2))
        z y (C * (cost + 1)) ∧
      y.Bounded w ∧
      memoryState frontier y = memoryState frontier z ∧
      y.regs ∘ tmpSlice tmp off₁ (WordEncoding.width α) (by omega) = WordEncoding.encode val ∧
      ∀ i, i ≠ frontier → (∀ idx : Fin nTmp, off₁ ≤ idx.val → tmp idx ≠ i) →
        y.regs i = z.regs i := by
  obtain ⟨y, _, hex, hb, -, ⟨hms, rfl⟩, hout, hfr⟩ :=
    run_outSub_framed hspec hreg h1 h2 hs hz_b hin hsafe hft
  exact ⟨y, hex, hb, hms, hout, hfr⟩

private theorem emitNS_disj {r wBuf nSub nNs : ℕ} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    (hreg : LoopRegLayout frontier src tmp) (hwBuf : 62 ≤ wBuf) (hsNs : nNs + 2 ≤ nSub) :
    let oneReg := tmp ⟨11, by omega⟩
    let s := tmpSlice tmp 12 62 (by omega)
    let t := tmpSlice tmp (12 + wBuf) (1 + nNs + 1) (by omega)
    Function.Injective t ∧ (∀ i j, s i ≠ t j) ∧ (∀ j, t j ≠ frontier) ∧ (∀ i, s i ≠ frontier) ∧
      oneReg ≠ frontier ∧ (∀ i, s i ≠ oneReg) ∧ (∀ j, t j ≠ oneReg) :=
  ⟨fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hreg.tmp_inj he))),
    fun i j => hreg.tmp_inj.ne (Fin.ne_of_val_ne (show 12 + i.val ≠ 12 + wBuf + j.val by omega)),
    fun _ => hreg.tmp_ne_fr _, fun _ => hreg.tmp_ne_fr _, hreg.tmp_ne_fr _,
    fun i => hreg.tmp_inj.ne (Fin.ne_of_val_ne (show 12 + i.val ≠ 11 by omega)),
    fun j => hreg.tmp_inj.ne (Fin.ne_of_val_ne (show 12 + wBuf + j.val ≠ 11 by omega))⟩

private theorem regs_comp_snoc {r k : ℕ} {δ : Type} {z : Data r}
    {u : Fin k → Fin r} {reg : Fin r} {e : δ ↪ (Fin k → ℕ)} {d : δ} {v : ℕ}
    (hu : z.regs ∘ u = e d) (hr : z.regs reg = v) :
    z.regs ∘ snocReg u reg = appendWords e wordWords (d, v) :=
  regs_comp_append_eq_appendWords e wordWords (congrFun hu) (fun _ => hr)

private theorem src_eq_of_regs {r nTmp : ℕ} {frontier : Fin r} {src : Fin 24 → Fin r}
    {tmp : Fin nTmp → Fin r} {x z : Data r} (hreg : LoopRegLayout frontier src tmp)
    (hregs : ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → z.regs i = x.regs i) (k : Fin 24) :
    z.regs (src k) = x.regs (src k) :=
  hregs (src k) (hreg.src_ne_fr k) fun j' hj' => hreg.src_ne_tmp k j' hj'.symm

private theorem srcCfg_encode {r : ℕ} {c : SubtreeLoopCtx h} {rsBases : RadixScratchBases}
    {frontier : Fin r} {src : Fin 24 → Fin r} {x z : Data r}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hsrc : ∀ k, z.regs (src k) = x.regs (src k)) :
    z.regs ∘ srcCfg src = encSubtreeLoopCfg (toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base)) :=
  funext fun i =>
    (hsrc _).trans ((congrFun hpre.input_eq (Fin.castAdd 3 (Fin.natAdd 4 i))).trans
      (encSubtreeSampleInput_cfg _ i))

private theorem ScanRegsInv.of_frame_ge {r nTmp j rIdx lo hi off : ℕ} {c : SubtreeLoopCtx h}
    {frontier : Fin r} {h11 : 11 ≤ nTmp} {src : Fin 24 → Fin r} {tmp : Fin nTmp → Fin r}
    {x z y : Data r} (hreg : LoopRegLayout frontier src tmp) (hoff : 11 ≤ off)
    (hs : ScanRegsInv c frontier h11 tmp x j rIdx lo hi z)
    (hy_b : y.Bounded c.w) (hy_fr : y.regs frontier = z.regs frontier)
    (hkeep : ∀ i, i ≠ frontier → (∀ idx : Fin nTmp, off ≤ idx.val → tmp idx ≠ i) →
      y.regs i = z.regs i) :
    ScanRegsInv c frontier h11 tmp x j rIdx lo hi y := by
  have hk (k : ℕ) (hlt : k < 11) : y.regs (tmp ⟨k, by omega⟩) = z.regs (tmp ⟨k, by omega⟩) :=
    hkeep _ (hreg.tmp_ne_fr _) fun idx hge =>
      hreg.tmp_inj.ne (Fin.ne_of_val_ne (show idx.val ≠ k by omega))
  exact ⟨⟨hy_b, hy_fr.trans hs.frontier_eq,
      fun i hif hnt => (hkeep i hif fun idx _ => hnt idx).trans (hs.regs_eq i hif hnt),
      (hk 0 (by decide)).trans hs.r_one, (hk 1 (by decide)).trans hs.r_depth1,
      (hk 2 (by decide)).trans hs.r_j, (hk 3 (by decide)).trans hs.r_baseJ,
      (hk 4 (by decide)).trans hs.r_subCnt, (hk 5 (by decide)).trans hs.r_isInner,
      (hk 6 (by decide)).trans hs.r_idx⟩,
    (hk 7 (by decide)).trans hs.r_curNode, (hk 8 (by decide)).trans hs.r_lo,
    (hk 9 (by decide)).trans hs.r_hi, (hk 10 (by decide)).trans hs.r_lenR⟩

private theorem sliceTail_encode {r k wBuf nSub j rIdx lo hi : ℕ} {δ : Type}
    {c : SubtreeLoopCtx h} {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r} {x z : Data r}
    {u : Fin k → Fin r} {e : δ ↪ (Fin k → ℕ)} {d : δ}
    (hpre : SubtreeBranchPre c rsBases frontier src x) (hreg : LoopRegLayout frontier src tmp)
    (hs : ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi z) (hu : z.regs ∘ u = e d) :
    z.regs ∘ snocReg (snocReg (snocReg (snocReg (snocReg u (tmp ⟨2, by omega⟩))
      (tmp ⟨7, by omega⟩)) (tmp ⟨8, by omega⟩)) (tmp ⟨10, by omega⟩)) (src 3) =
      appendWords (appendWords (appendWords (appendWords (appendWords e wordWords) wordWords)
        wordWords) wordWords) wordWords
        (((((d, j), subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx), lo), hi - lo),
          c.useAlt) :=
  regs_comp_snoc (regs_comp_snoc (regs_comp_snoc (regs_comp_snoc (regs_comp_snoc
    hu hs.r_j) hs.r_curNode) hs.r_lo) hs.r_lenR)
    ((src_eq_of_regs hreg hs.regs_eq 3).trans
      ((congrFun hpre.input_eq 3).trans (encSubtreeSampleInput_coord_3 _)))

private theorem routeArgSrc_encode {r wBuf nSub j rIdx lo hi : ℕ} {c : SubtreeLoopCtx h}
    {rsBases : RadixScratchBases} {frontier : Fin r} {src : Fin 24 → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x z : Data r}
    (hpre : SubtreeBranchPre c rsBases frontier src x) (hreg : LoopRegLayout frontier src tmp)
    (hs : ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi z) :
    z.regs ∘ routeArgSrc src tmp = WordEncoding.encode
      (⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), j,
        subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, lo, hi - lo, c.useAlt⟩ :
        RouteSliceStepArgs) :=
  sliceTail_encode hpre hreg hs (srcCfg_encode hpre (src_eq_of_regs hreg hs.regs_eq))

private theorem nodeSeedArgSrc_encode {r wBuf nSub j rIdx lo hi : ℕ} {c : SubtreeLoopCtx h}
    {rsBases : RadixScratchBases} {frontier : Fin r} {src : Fin 24 → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x z : Data r}
    (hpre : SubtreeBranchPre c rsBases frontier src x) (hreg : LoopRegLayout frontier src tmp)
    (hs : ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi z) :
    z.regs ∘ nodeSeedArgSrc src tmp = WordEncoding.encode
      (⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), rsBases, j,
        subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, lo, hi - lo, c.useAlt⟩ :
        NodeSeedStepArgs) :=
  sliceTail_encode hpre hreg hs (regs_comp_append_eq_appendWords
    encSubtreeLoopCfg encRadixScratchBases (env := srcCfg src) (st := srcRs src)
    (congrFun (srcCfg_encode hpre (src_eq_of_regs hreg hs.regs_eq)))
    (fun i => (src_eq_of_regs hreg hs.regs_eq (Fin.natAdd 21 i)).trans
      ((congrFun hpre.input_eq (Fin.natAdd 21 i)).trans (encSubtreeSampleInput_rsBases _ i))))

/-! ## Section 2: Per-Node Cost Unit, Step Law, and Scratch Monotonicity -/

/-- Per-node expected-cost unit at level `j` of `P`, expressed in terms of `P.nodeHashSeedBits`,
`P.nFloor`, `idCompressorCostBound`, and (at inner levels `j < P.depth`)
`routerRoundCostBound`. -/
@[expose] def subtreeNodeCost (P : TreeSchedule) (j : ℕ) : ℕ :=
  P.nodeHashSeedBits j +
    P.nFloor j * (idCompressorCostBound P j P.cap +
      (if j < P.depth then routerRoundCostBound P j P.cap else 0) + 1)

/-- The per-node cost unit dominates `P.nFloor j` at every level `j`. -/
theorem nFloor_le_subtreeNodeCost (P : TreeSchedule) (j : ℕ) :
    P.nFloor j ≤ subtreeNodeCost P j :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

/-- Single-node Markov kernel resampling coordinate `baseJ + rIdx` of a level-`j` seed row from
`P.goodSeedLaw hcr` on `gEntry.primSetAt S j hjd` when in bounds, and returning `f` otherwise. -/
@[expose] noncomputable def subtreeNodeStepLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) {j : ℕ} (hjd : j ≤ P.depth)
    (gEntry : P.SeedAssignment) (baseJ rIdx : ℕ)
    (f : Fin (P.numNodes j) → P.NodeSeed j) :
    PMF (Fin (P.numNodes j) → P.NodeSeed j) :=
  if hr : baseJ + rIdx < P.numNodes j then
    (Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb j hjd (gEntry.primSetAt S j hjd ⟨baseJ + rIdx, hr⟩))).map
      fun a => Function.update f ⟨baseJ + rIdx, hr⟩ a
  else PMF.pure f

/-- Distributional postcondition of a compiled inner-loop branch or full node step executing `code`
from `zStart` into `μ` within expected cost `cost`, updating the level-`j` seed row of `z` by
`subtreeNodeStepLaw` and advancing `InnerLoopInv` to `rIdx + 1`. -/
structure InnerBranchPost {r nTmp j : ℕ} (c : SubtreeLoopCtx h)
    (hjd : j ≤ (canonicalSchedule h).depth) (rIdx : ℕ)
    (frontier : Fin r) (h9 : 9 ≤ nTmp) (tmp : Fin nTmp → Fin r)
    (x zLv z zStart : Data r) (σ₀ : Equiv.Perm (Fin c.len))
    (code : Code .standard r) (cost : ℕ) (μ : PMF (Data r)) : Prop where
  /-- `code` executes from `zStart` with exit law `μ` and expected cost at most `cost`. -/
  exec : ExecCodeDist c.w code zStart μ (cost : ℝ≥0∞)
  /-- The extracted level-`j` seed row follows `subtreeNodeStepLaw` from `z`'s row. -/
  law : μ.map (fun y => (c.seeds y.mem).seed j hjd) =
    subtreeNodeStepLaw (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
      c.S hjd (c.seeds zLv.mem) (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j) rIdx
      ((c.seeds z.mem).seed j hjd)
  /-- Every supported outcome satisfies `InnerLoopInv` at `rIdx + 1`. -/
  supp : ∀ y ∈ μ.support, InnerLoopInv c frontier h9 tmp x zLv σ₀ hjd (rIdx + 1) y

/-- External radix-sort scratch valid at `(j₀, maxLen)` remains valid, with a contained working
region, at every deeper level `j` (`1 ≤ j₀ ≤ j ≤ depth`) and smaller slice length
`lenR ≤ maxLen`. -/
theorem RadixScratchValid.mono {w base j₀ j lenR maxLen frontier : ℕ}
    {rsBases : RadixScratchBases}
    (hrs : RadixScratchValid h w base j₀ maxLen frontier rsBases)
    (h1 : 1 ≤ j₀) (hj0 : j₀ ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hlen : lenR ≤ maxLen) :
    (canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases).workReg ⊆
      (canonicalRadixSortEnv (canonicalSchedule h) w j₀ maxLen rsBases).workReg ∧
    RadixScratchValid h w base j lenR frontier rsBases := by
  let P := canonicalSchedule h
  let rs := canonicalRadixSortEnv P w j lenR rsBases
  let rs₀ := canonicalRadixSortEnv P w j₀ maxLen rsBases
  have hid : P.idBits j ≤ P.idBits j₀ := Ops.idBits_anti_of_le P h1 hj0 hjd
  have hkw : packedWords lenR (P.idBits j) w ≤ packedWords maxLen (P.idBits j₀) w :=
    packedWords_mono hlen hid
  have hcw : packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w ≤
      packedWords (2 ^ ((P.idBits j₀ + 3) / 4)) (ptrBitsOf P) w :=
    packedWords_mono (Nat.pow_le_pow_right Nat.two_pos (by omega)) le_rfl
  have hk : rs.keysReg ⊆ rs₀.keysReg := Set.Ico_subset_Ico_right (Nat.add_le_add_left hkw _)
  have ht : rs.tmpKeysReg ⊆ rs₀.tmpKeysReg := Set.Ico_subset_Ico_right (Nat.add_le_add_left hkw _)
  have hc : rs.cntReg ⊆ rs₀.cntReg := Set.Ico_subset_Ico_right (Nat.add_le_add_left hcw _)
  have hwork : rs.workReg ⊆ rs₀.workReg := fun a ha => by
    simp only [RadixSortEnv.workReg, RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg,
      rs, rs₀, canonicalRadixSortEnv, Nat.lt_irrefl, ite_false, Set.union_empty,
      Set.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inl (hk ha))
    · exact Or.inl (Or.inr (ht ha))
    · exact Or.inr (hc ha)
  have hd := hrs.disj
  dsimp only at hd
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies,
    implies_true, forall_eq_or_imp, List.Pairwise.nil, and_true] at hd
  obtain ⟨⟨hkt, hkc⟩, htc⟩ := hd
  refine ⟨hwork, ⟨fun a ha => hrs.work_lt a (hwork ha), ?_, hrs.disj_block.mono_left hwork⟩⟩
  dsimp only
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies,
    implies_true, forall_eq_or_imp, List.Pairwise.nil, and_true]
  exact ⟨⟨hkt.mono hk ht, hkc.mono hk hc⟩, htc.mono ht hc⟩

private theorem slice_cost_setup {j lenR : ℕ} (hjd : j ≤ (canonicalSchedule h).depth)
    (hlen : lenR ≤ (canonicalSchedule h).nHigh j) :
    let P := canonicalSchedule h
    1 ≤ P.nFloor j ∧ 1 ≤ subtreeNodeCost P j ∧ lenR ≤ 2 * P.nFloor j ∧
      (j < P.depth → 2 ^ P.branchBits j ≤ P.nFloor j) := by
  have hF1 := (canonicalSchedule h).nFloor_pos j hjd
  exact ⟨hF1, hF1.trans (nFloor_le_subtreeNodeCost _ j),
    hlen.trans ((canonicalSchedule h).nHigh_le_two_mul_nFloor hjd),
    fun hlt => (Nat.le_mul_of_pos_right _ ((canonicalSchedule h).nFloor_pos (j + 1) hlt)).trans
      ((canonicalSchedule h).nFloor_step_le j hlt)⟩

private theorem sampleTrial_cost_le {w j lenR : ℕ} {rsBases : RadixScratchBases}
    {env : NodeSeedCheckEnv} (hU : U ≤ 2 ^ w) (hjd : j ≤ (canonicalSchedule h).depth)
    (hlen : lenR ≤ (canonicalSchedule h).nHigh j)
    (hrs : env.rs = canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases) :
    (canonicalSchedule h).nodeHashSeedBits j * 7 +
      checkNodeSeedCost (canonicalSchedule h) j (canonicalSchedule h).cap env + 2 ≤
      372 * subtreeNodeCost (canonicalSchedule h) j := by
  let P := canonicalSchedule h
  obtain ⟨hF1, -, hlen2, hbf⟩ := slice_cost_setup hjd hlen
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  have hid : P.idBits j = 4 * Nat.clog 2 (2 * P.nFloor j) := by
    rw [canonicalSchedule_idBits_eq h j, idBits, ← canonicalSchedule_nFloor_eq h j, max_eq_left hF1]
  have hrad : 2 ^ ((P.idBits j + 3) / 4) ≤ 4 * P.nFloor j := by
    rw [show (P.idBits j + 3) / 4 = Nat.clog 2 (2 * P.nFloor j) by omega]
    exact (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.mul_pos Nat.two_pos hF1).ne').trans_eq
      (Nat.mul_assoc 2 2 _).symm
  have hcw : packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w ≤ 6 * P.nFloor j := by
    have hm := Nat.mul_le_mul_left (2 ^ ((P.idBits j + 3) / 4)) hpbw
    have hdiv := (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le hpb1 hpbw)).mpr
      (show 2 ^ ((P.idBits j + 3) / 4) * ptrBitsOf P + w - 1 <
        (2 ^ ((P.idBits j + 3) / 4) + 1) * w by
        dsimp only [P] at hm ⊢
        rw [Nat.add_one_mul]
        omega)
    dsimp only [packedWords, P] at hrad hdiv ⊢
    omega
  have hli := Nat.mul_le_mul_right (idCompressorCostBound P j P.cap + 114) hlen2
  dsimp only [checkNodeSeedCost, subtreeNodeCost]
  rw [hrs]
  dsimp only [canonicalRadixSortEnv, P] at hrad hcw hli ⊢
  by_cases hlt : j < (canonicalSchedule h).depth
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    nlinarith only [hF1, hrad, hcw, hli, hbf hlt,
      Nat.mul_le_mul_right (routerRoundCostBound (canonicalSchedule h) j
        (canonicalSchedule h).cap + 8) hlen2]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    nlinarith only [hF1, hrad, hcw, hli]

/-! ## Section 3: Compiled Step-Block Emitters and Width-Freedom -/

/-- Emit the `Code .standard` level-span lookup block reading `(cfg, lvl0, rootNode, j)` into
scratch slots `3..5` (`baseJ, subCnt, isInner`) with callee scratch at `[12 + wBuf, ...)`. -/
def emitSpanCode {r wBuf nSub nSp : ℕ}
    (emitSp : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width ReadSubtreeLevelSpanArgs) → Fin r) →
      (Fin (WordEncoding.width SubtreeSpanResult + nSp + 1) → Fin r) → Code .standard r)
    (hsSp : nSp + 1 ≤ nSub) (frontier : Fin r)
    (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Code .standard r :=
  emitSp frontier (spanArgSrc src tmp) (outSubSlot tmp 3 3 (12 + wBuf) nSp (by omega) (by omega))

/-- Emit the `Code .standard` slice-scan block lifting `scanSliceCode` along `.exactStandard`,
writing `hi` to slot `9`, `hi - lo` to slot `10`, and using slot `11` plus `[12 + wBuf, ...)` for
`checkItemNodeEqProg`. -/
def emitScanCode {r wBuf nSub nChk : ℕ}
    (emitChk : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width CheckItemNodeEqArgs) → Fin r) →
      (Fin (WordEncoding.width ℕ + nChk + 1) → Fin r) → Code .exact r)
    (hsChk : nChk + 1 ≤ nSub) (frontier : Fin r)
    (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Code .standard r :=
  (scanSliceCode (tmp ⟨0, by omega⟩) (tmp ⟨8, by omega⟩) (tmp ⟨9, by omega⟩)
    (tmp ⟨10, by omega⟩) (tmp ⟨11, by omega⟩)
    (emitChk frontier (chkArgSrc src tmp)
      (outSubSlot tmp 11 1 (12 + wBuf) nChk (by omega) (by omega)))).mapSimulates .exactStandard

/-- Emit the `Code .standard` inner-level (`j < depth`) branch block: prepare
`NodeSeedTrialInput`, sample a good node seed, prepare `RouteNodeSliceEnv`, route the active slice,
and advance `rLo := rHi`, `rR := rR + 1`. -/
def emitInnerBranchPosCode {r wBuf nSub nPi nNs nPr nRt : ℕ}
    (emitPI : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width NodeSeedStepArgs) → Fin r) →
      (Fin (WordEncoding.width NodeSeedTrialInput + nPi + 1) → Fin r) → Code .standard r)
    (emitNS : ∀ {r : ℕ}, Fin r → Fin r → (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
      (Fin (1 + nNs + 1) → Fin r) → Code .standard r)
    (emitPR : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width RouteSliceStepArgs) → Fin r) →
      (Fin (WordEncoding.width RouteNodeSliceEnv + nPr + 1) → Fin r) → Code .standard r)
    (emitRt : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width RouteNodeSliceEnv) → Fin r) →
      (Fin (WordEncoding.width Unit + nRt + 1) → Fin r) → Code .standard r)
    (hwBuf : 62 ≤ wBuf) (hsPi : nPi + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPr : nPr + 1 ≤ nSub) (hsRt : nRt + 1 ≤ nSub) (frontier : Fin r)
    (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Code .standard r :=
  .seq (emitPI frontier (nodeSeedArgSrc src tmp)
      (outSubSlot tmp 12 62 (12 + wBuf) nPi (by omega) (by omega)))
    (.seq (emitNS frontier (tmp ⟨11, by omega⟩) (tmpSlice tmp 12 62 (by omega))
        (tmpSlice tmp (12 + wBuf) (1 + nNs + 1) (by omega)))
      (.seq (emitPR frontier (routeArgSrc src tmp)
          (outSubSlot tmp 12 49 (12 + wBuf) nPr (by omega) (by omega)))
        (.seq (emitRt frontier (tmpSlice tmp 12 49 (by omega))
            (outSubSlot tmp (12 + wBuf) 0 (12 + wBuf) nRt (by omega) (by omega)))
          (innerTailOps tmp))))

/-- Emit the `Code .standard` leaf-level (`j = depth`) branch block: prepare `NodeSeedTrialInput`,
sample a good node seed, prepare `CompressLeafEnv`, run `compressLeafLoopProg` (reading initial
counter `0` from slot `5` and length from slot `10`), and advance `rLo := rHi`, `rR := rR + 1`. -/
def emitInnerBranchNegCode {r wBuf nSub nPl nNs nPc nCl : ℕ}
    (emitPL : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width NodeSeedStepArgs) → Fin r) →
      (Fin (WordEncoding.width NodeSeedTrialInput + nPl + 1) → Fin r) → Code .standard r)
    (emitNS : ∀ {r : ℕ}, Fin r → Fin r → (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
      (Fin (1 + nNs + 1) → Fin r) → Code .standard r)
    (emitPC : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width RouteSliceStepArgs) → Fin r) →
      (Fin (WordEncoding.width CompressLeafEnv + nPc + 1) → Fin r) → Code .standard r)
    (emitCL : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width ((CompressLeafEnv × ℕ) × ℕ)) → Fin r) →
      (Fin (WordEncoding.width ℕ + nCl + 1) → Fin r) → Code .standard r)
    (hwBuf : 62 ≤ wBuf) (hsPl : nPl + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPc : nPc + 1 ≤ nSub) (hsCl : nCl + 2 ≤ nSub) (frontier : Fin r)
    (src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r)
    (tmp : Fin (12 + wBuf + nSub) → Fin r) : Code .standard r :=
  .seq (emitPL frontier (nodeSeedArgSrc src tmp)
      (outSubSlot tmp 12 62 (12 + wBuf) nPl (by omega) (by omega)))
    (.seq (emitNS frontier (tmp ⟨11, by omega⟩) (tmpSlice tmp 12 62 (by omega))
        (tmpSlice tmp (12 + wBuf) (1 + nNs + 1) (by omega)))
      (.seq (emitPC frontier (routeArgSrc src tmp)
          (outSubSlot tmp 12 18 (12 + wBuf) nPc (by omega) (by omega)))
        (.seq (emitCL frontier (compressArgSrc tmp hwBuf)
            (outSubSlot tmp (12 + wBuf) 1 (12 + wBuf + 1) nCl (by omega) (by omega)))
          (innerTailOps tmp))))

/-- `emitSpanCode` does not read the machine word width. -/
theorem emitSpanCode_not_readsWidth {r wBuf nSub nSp cSp : ℕ}
    {emitSp : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width ReadSubtreeLevelSpanArgs) → Fin r) →
      (Fin (WordEncoding.width SubtreeSpanResult + nSp + 1) → Fin r) → Code .standard r}
    (hSp : Realizes.Spec .standard readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeLevelSpanPre (fun _ _ => 0) nSp cSp emitSp)
    (hsSp : nSp + 1 ≤ nSub) {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} (hreg : LoopRegLayout frontier src tmp) :
    ¬ (emitSpanCode emitSp hsSp frontier src tmp).ReadsWidth :=
  outSubSlot_not_readsWidth hSp hreg (by omega : 3 + 3 ≤ 12 + wBuf) (by omega)
    (spanArgSrc_below src tmp)

/-- `emitScanCode` does not read the machine word width. -/
theorem emitScanCode_not_readsWidth {r wBuf nSub nChk cChk : ℕ}
    {emitChk : ∀ {r : ℕ}, Fin r → (Fin (WordEncoding.width CheckItemNodeEqArgs) → Fin r) →
      (Fin (WordEncoding.width ℕ + nChk + 1) → Fin r) → Code .exact r}
    (hChk : Realizes.Spec .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) nChk cChk emitChk)
    (hsChk : nChk + 1 ≤ nSub) {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} (hreg : LoopRegLayout frontier src tmp) :
    ¬ (emitScanCode emitChk hsChk frontier src tmp).ReadsWidth :=
  fun hr => scanSliceCode_not_readsWidth
    (outSubSlot_not_readsWidth hChk hreg (by omega : 11 + 1 ≤ 12 + wBuf) (by omega)
      (chkArgSrc_below src tmp))
    (Code.readsWidth_of_mapSimulates .exactStandard hr)

private theorem innerBranch_not_readsWidth {r wBuf nSub nNs cNs : ℕ}
    {c₁ c₃ c₄ : Code .standard r}
    {emitNS : ∀ {r : ℕ}, Fin r → Fin r → (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
      (Fin (1 + nNs + 1) → Fin r) → Code .standard r}
    (hNS : EmitNodeSeedSpec nNs cNs emitNS) (hwBuf : 62 ≤ wBuf) (hsNs : nNs + 2 ≤ nSub)
    {frontier : Fin r} {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    (hreg : LoopRegLayout frontier src tmp)
    (h1 : ¬ c₁.ReadsWidth) (h3 : ¬ c₃.ReadsWidth) (h4 : ¬ c₄.ReadsWidth) :
    ¬ (Code.seq c₁ (.seq (emitNS frontier (tmp ⟨11, by omega⟩) (tmpSlice tmp 12 62 (by omega))
        (tmpSlice tmp (12 + wBuf) (1 + nNs + 1) (by omega)))
      (.seq c₃ (.seq c₄ (innerTailOps tmp))))).ReadsWidth := by
  obtain ⟨hinj, hst, htf, hsf, hof, hso, hto⟩ := emitNS_disj hreg hwBuf hsNs
  simp only [Code.ReadsWidth, not_or]
  exact ⟨h1, (hNS frontier _ _ _ hinj hst htf hsf hof hso hto).1, h3, h4,
    False.elim, Op.readsWidth_bin _ _ _ _⟩

/-- `emitInnerBranchPosCode` does not read the machine word width. -/
theorem emitInnerBranchPosCode_not_readsWidth {r wBuf nSub nPi nNs nPr nRt cPi cNs cPr cRt : ℕ}
    {emitPI emitNS emitPR emitRt}
    (hPI : Realizes.Spec .standard prepNodeSeedInnerProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedInnerPre (fun _ _ => 0) nPi cPi emitPI)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (hPR : Realizes.Spec .standard prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 0) nPr cPr emitPR)
    (hRt : Realizes.Spec .standard routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) nRt cRt emitRt)
    (hwBuf : 62 ≤ wBuf) (hsPi : nPi + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPr : nPr + 1 ≤ nSub) (hsRt : nRt + 1 ≤ nSub) {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} (hreg : LoopRegLayout frontier src tmp) :
    ¬ (emitInnerBranchPosCode emitPI emitNS emitPR emitRt hwBuf hsPi hsNs hsPr hsRt
        frontier src tmp).ReadsWidth :=
  innerBranch_not_readsWidth hNS hwBuf hsNs hreg
    (outSubSlot_not_readsWidth hPI hreg (by omega : 12 + 62 ≤ 12 + wBuf) (by omega)
      (nodeSeedArgSrc_below src tmp))
    (outSubSlot_not_readsWidth hPR hreg (by omega : 12 + 49 ≤ 12 + wBuf) (by omega)
      (routeArgSrc_below src tmp))
    (outSubSlot_not_readsWidth hRt hreg (by omega : 12 + wBuf + 0 ≤ 12 + wBuf) (by omega)
      (regBelow_slice (by omega : 12 + 49 ≤ 12 + wBuf)))

/-- `emitInnerBranchNegCode` does not read the machine word width. -/
theorem emitInnerBranchNegCode_not_readsWidth {r wBuf nSub nPl nNs nPc nCl cPl cNs cPc cCl : ℕ}
    {emitPL emitNS emitPC emitCL}
    (hPL : Realizes.Spec .standard prepNodeSeedLeafProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedLeafPre (fun _ _ => 0) nPl cPl emitPL)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (hPC : Realizes.Spec .standard prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) nPc cPc emitPC)
    (hCL : Realizes.Spec .standard compressLeafLoopProg WordEncoding.encode WordEncoding.encode
      CompressLeafLoopPre (fun _ _ => 0) nCl cCl emitCL)
    (hwBuf : 62 ≤ wBuf) (hsPl : nPl + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPc : nPc + 1 ≤ nSub) (hsCl : nCl + 2 ≤ nSub) {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} (hreg : LoopRegLayout frontier src tmp) :
    ¬ (emitInnerBranchNegCode emitPL emitNS emitPC emitCL hwBuf hsPl hsNs hsPc hsCl
        frontier src tmp).ReadsWidth :=
  innerBranch_not_readsWidth hNS hwBuf hsNs hreg
    (outSubSlot_not_readsWidth hPL hreg (by omega : 12 + 62 ≤ 12 + wBuf) (by omega)
      (nodeSeedArgSrc_below src tmp))
    (outSubSlot_not_readsWidth hPC hreg (by omega : 12 + 18 ≤ 12 + wBuf) (by omega)
      (routeArgSrc_below src tmp))
    (outSubSlot_not_readsWidth hCL hreg (le_refl (12 + wBuf + 1)) (by omega)
      (compressArgSrc_below src tmp hwBuf))

/-! ## Section 4: Step-Block Execution Specifications -/

/-- Executes `emitSpanCode` from an outer-loop entry state `zLv` at level `j` (`c.lvl0 ≤ j ≤ depth`)
in at most `cSp * 97` steps, returning the closing cutoff `c.len` and `InnerLoopInv` at `rIdx = 0`
once slots `6` and `8` are zeroed. -/
theorem canonical_outerSpan_step {r wBuf nSub nSp cSp j : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv : Data r}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0j : c.lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    {emitSp}
    (hSp : Realizes.Spec .standard readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeLevelSpanPre (fun _ _ => 0) nSp cSp emitSp)
    (hsSp : nSp + 1 ≤ nSub) (σ₀ : Equiv.Perm (Fin c.len))
    (himg₀ : Finset.univ.image c.origKey =
      (c.seeds x.mem).activeAt c.S c.lvl0 (h0j.trans hjd) c.u₀)
    (hOuter : OuterLoopInv c frontier (by omega) tmp x j zLv) :
    ∃ zSp : Data r,
      ExecWithin c.w (emitSpanCode emitSp hsSp frontier src tmp) zLv zSp (cSp * 97) ∧
      zSp.mem = zLv.mem ∧
      c.levelCut zLv.mem σ₀ hjd (subtreeCount (canonicalSchedule h) c.lvl0 j) = c.len ∧
      InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd 0
        ((zSp.set (tmp ⟨6, by omega⟩) 0).set (tmp ⟨8, by omega⟩) 0) := by
  have hsrc := src_eq_of_regs hreg hOuter.regs_eq
  have h0 := (hsrc 0).trans ((congrFun hpre.input_eq 0).trans (encSubtreeSampleInput_coord_0 _))
  have h1 := (hsrc 1).trans ((congrFun hpre.input_eq 1).trans (encSubtreeSampleInput_coord_1 _))
  have hin : zLv.regs ∘ spanArgSrc src tmp = WordEncoding.encode
      (⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), c.lvl0, c.u₀.val, j⟩ :
        ReadSubtreeLevelSpanArgs) :=
    regs_comp_snoc (regs_comp_snoc (regs_comp_snoc (srcCfg_encode hpre hsrc) h0) h1) hOuter.r_j
  obtain ⟨hsp_pre, hsp_ft⟩ := readSubtreeLevelSpan_canonical_spec
    (s := memoryState frontier zLv) h hpre.u_le hpre.v_le
    (hpre.fr_le.trans_eq hOuter.frontier_eq.symm)
    (levelDescTableRep_of_subtreeBitFrame h hpre.u_le hdesc hOuter.bit_frame) h0j hjd c.u₀.isLt
  obtain ⟨zSp, hex, hb, hms, hout, hkeep⟩ := run_outSub_readOnly hSp hreg
    (by omega : 3 + 3 ≤ 12 + wBuf) (by omega) (spanArgSrc_below src tmp)
    hOuter.bounded hin hsp_pre hsp_ft
  have hmem : zSp.mem = zLv.mem := congrArg Memory.State.mem hms
  obtain ⟨hcut, hI0⟩ := outerSpan_init_inv c h0j hjd (by omega) hreg.tmp_inj hreg.tmp_ne_fr
    σ₀ himg₀ hOuter hb hmem ((congrArg Memory.State.frontier hms).trans hOuter.frontier_eq)
    (fun i hif hnt => hkeep i hif fun idx _ => hnt idx)
    (fun k hk => hkeep _ (hreg.tmp_ne_fr _) fun idx hge =>
      hreg.tmp_inj.ne (Fin.ne_of_val_ne (show idx.val ≠ k by omega)))
    ((congrFun hout 0).trans (encSubtreeSpanResult_coord_0 _))
    ((congrFun hout 1).trans (encSubtreeSpanResult_coord_1 _))
    ((congrFun hout 2).trans (encSubtreeSpanResult_coord_2 _))
  exact ⟨zSp, hex, hmem, hcut, hI0⟩

private theorem checkItem_scan_step {r wBuf nSub nChk cChk j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    {x zLv z zQ : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hreg : LoopRegLayout frontier src tmp) (hjd : j ≤ (canonicalSchedule h).depth)
    {emitChk}
    (hChk : Realizes.Spec .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) nChk cChk emitChk)
    (hsChk : nChk + 1 ≤ nSub)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₂))).val)
    (htup_lv : EntryTupInv c hjd σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z)
    (hzq_b : zQ.Bounded c.w) (hzq_m : zQ.mem = z.mem)
    (hq_lo : c.levelCut zLv.mem σ₀ hjd rIdx ≤ zQ.regs (tmp ⟨9, by omega⟩))
    (hzq_fr : ∀ i, i ≠ tmp ⟨9, by omega⟩ →
      ¬ (∃ idx : Fin (12 + wBuf + nSub), 11 ≤ idx.val ∧ tmp idx = i) →
      zQ.regs i = (z.set (tmp ⟨7, by omega⟩)
        (subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx)).regs i) :
    ∃ zQ' : Data r,
      ExecWithin c.w (emitChk frontier (chkArgSrc src tmp)
        (outSubSlot tmp 11 1 (12 + wBuf) nChk (by omega) (by omega))) zQ zQ' (cChk * 3) ∧
      zQ'.mem = zQ.mem ∧
      zQ'.regs (tmp ⟨11, by omega⟩) =
        (if zQ.regs (tmp ⟨9, by omega⟩) < c.levelCut zLv.mem σ₀ hjd (rIdx + 1) then 1 else 0) ∧
      ∀ i, ¬ (∃ idx : Fin (12 + wBuf + nSub), 11 ≤ idx.val ∧ tmp idx = i) →
        zQ'.regs i = zQ.regs i := by
  let cur := subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx
  have hset_ne {i : Fin r} (hne : i ≠ tmp ⟨7, by omega⟩) :
      (z.set (tmp ⟨7, by omega⟩) cur).regs i = z.regs i := by update_simp
  have hzq_f : zQ.regs frontier = x.regs frontier :=
    (hzq_fr _ (hreg.tmp_ne_fr _).symm fun ⟨idx, _, he⟩ => hreg.tmp_ne_fr idx he).trans
      ((hset_ne (hreg.tmp_ne_fr _).symm).trans hInv.regs.frontier_eq)
  have hzq_src (k : Fin 24) : zQ.regs (src k) = x.regs (src k) :=
    (hzq_fr _ (hreg.src_ne_tmp k _) fun ⟨idx, _, he⟩ => hreg.src_ne_tmp k idx he.symm).trans
      ((hset_ne (hreg.src_ne_tmp k _)).trans (src_eq_of_regs hreg hInv.regs.regs_eq k))
  have hzq_cur : zQ.regs (tmp ⟨7, by omega⟩) = cur :=
    (hzq_fr (tmp ⟨7, by omega⟩) (hreg.tmp_inj.ne (Fin.ne_of_val_ne (show 7 ≠ 9 by decide)))
      fun ⟨idx, hge, he⟩ => absurd (congrArg Fin.val (hreg.tmp_inj he))
        (show idx.val ≠ 7 by omega)).trans (by update_simp)
  obtain ⟨hck_pre, hck_ft⟩ := checkItemNodeEq_canonical_spec
    (s := memoryState frontier zQ) (curNode := cur) (hi := zQ.regs (tmp ⟨9, by omega⟩))
    h hpre.u_le hpre.v_le (hpre.fr_le.trans_eq hzq_f.symm) hlen_max
  have hlen_q := (hzq_src 2).trans
    ((congrFun hpre.input_eq 2).trans (encSubtreeSampleInput_coord_2 _))
  have hin : zQ.regs ∘ chkArgSrc src tmp = WordEncoding.encode
      (⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), c.len, cur,
        zQ.regs (tmp ⟨9, by omega⟩)⟩ : CheckItemNodeEqArgs) :=
    regs_comp_snoc (regs_comp_snoc (regs_comp_snoc (srcCfg_encode hpre hzq_src)
      hlen_q) hzq_cur) rfl
  obtain ⟨zQ', hexQ, -, hmsQ, houtQ, hkeepQ⟩ := run_outSub_readOnly hChk hreg
    (by omega : 11 + 1 ≤ 12 + wBuf) (by omega) (chkArgSrc_below src tmp) hzq_b
    hin hck_pre hck_ft
  refine ⟨zQ', hexQ, congrArg Memory.State.mem hmsQ, ?_, fun reg hnr => ?_⟩
  · have henc (v : ℕ) : (WordEncoding.encode v : Fin 1 → ℕ) 0 = v := rfl
    have hfl := (congrFun houtQ 0).trans (henc _)
    simp only [memoryState, hzq_m] at hfl
    have hval := checkItemNodeEq_val_eq_lt_hi (buf := canonicalItemBuf h c.w c.base)
      (mem := z.mem) (curNode := cur) (hiCur := zQ.regs (tmp ⟨9, by omega⟩))
      (f := fun k => ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k))).val)
      hmono hq_lo fun hlt =>
        (congrArg ItemTuple.f3 (hInv.rem_tup ⟨_, hlt⟩ hq_lo)).trans (htup_lv ⟨_, hlt⟩).f3_eq
    simp only [canonicalItemBuf] at hval
    exact hfl.trans (Eq.trans (by congr) hval)
  · by_cases hrf : reg = frontier
    · subst hrf
      exact congrArg Memory.State.frontier hmsQ
    · exact hkeepQ reg hrf fun idx hge he => hnr ⟨idx, hge, he⟩

/-- Computes `curNode := baseJ + rIdx` into slot `7` and executes `emitScanCode` from an inner-loop
state `z` in at most `(cChk * 3 + 3) * (hi - lo + 1) + 2` steps, preserving memory and establishing
`ScanRegsInv` for `[c.levelCut ... rIdx, c.levelCut ... (rIdx + 1))`. -/
theorem canonical_scanSlice_step {r wBuf nSub nChk cChk j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv z : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hreg : LoopRegLayout frontier src tmp)
    (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    {emitChk}
    (hChk : Realizes.Spec .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) nChk cChk emitChk)
    (hsChk : nChk + 1 ≤ nSub)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt j hjd (c.origKey (σ₀ k₂))).val)
    (htup_lv : EntryTupInv c hjd σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z) :
    let lo := c.levelCut zLv.mem σ₀ hjd rIdx
    let hi := c.levelCut zLv.mem σ₀ hjd (rIdx + 1)
    ∃ zSc : Data r,
      ExecWithin c.w
        (.seq (.op (.bin .add (tmp ⟨7, by omega⟩) (tmp ⟨3, by omega⟩) (tmp ⟨6, by omega⟩)))
          (emitScanCode emitChk hsChk frontier src tmp))
        z zSc ((cChk * 3 + 3) * (hi - lo + 1) + 2) ∧
      zSc.mem = z.mem ∧
      ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi zSc := by
  intro lo hi
  let cur := subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx
  have hfit_cur : Fits c.w cur := by
    have hnn := ((canonicalSchedule h).numNodes_le_cap hjd).trans_eq (canonicalSchedule_cap h)
    have ⟨h2nU, hU⟩ := And.intro h.two_mul_n_le_univ hpre.u_le
    exact show cur < 2 ^ c.w by omega
  have hadd : (Op.bin .add (tmp ⟨7, by omega⟩) (tmp ⟨3, by omega⟩) (tmp ⟨6, by omega⟩)).eval c.w z =
      some (z.set (tmp ⟨7, by omega⟩) cur) := by
    rw [Op.eval_bin, hInv.regs.r_baseJ, hInv.regs.r_idx]
    exact Data.put_of_fits hfit_cur
  let zC := z.set (tmp ⟨7, by omega⟩) cur
  have hzc_ne {i : Fin r} (hne : i ≠ tmp ⟨7, by omega⟩) : zC.regs i = z.regs i := by update_simp
  have hz_len : z.regs (src 2) = c.len := (src_eq_of_regs hreg hInv.regs.regs_eq 2).trans
    ((congrFun hpre.input_eq 2).trans (encSubtreeSampleInput_coord_2 _))
  have hfit_hi : Fits c.w hi :=
    Fits.of_le (lt_of_eq_of_lt hz_len.symm (hInv.regs.bounded.1 (src 2))) (sliceCut_le_len _ _)
  let sMod : Fin r → Prop := fun reg => ∃ idx : Fin (12 + wBuf + nSub), 11 ≤ idx.val ∧ tmp idx = reg
  have hnm (k : ℕ) (hk : k < 11) : ¬ sMod (tmp ⟨k, by omega⟩) :=
    fun ⟨idx, hge, heq⟩ => absurd (congrArg Fin.val (hreg.tmp_inj heq)) (show idx.val ≠ k by omega)
  have htn (a b : ℕ) (h : a < 12 ∧ b < 12 ∧ a ≠ b) :
      tmp ⟨a, by omega⟩ ≠ tmp ⟨b, by omega⟩ :=
    hreg.tmp_inj.ne (Fin.ne_of_val_ne (show a ≠ b by omega))
  obtain ⟨zSc, hexSc, hzs_b, hzs_m, hzs_hi, hzs_len, hzs_fr⟩ :=
    execWithin_scanSliceCode (T_chk := cChk * 3) (lo := lo) (hiEnd := hi) (S_mod := sMod) (x₀ := zC)
      (r1 := tmp ⟨0, by omega⟩) (rLo := tmp ⟨8, by omega⟩) (rHi := tmp ⟨9, by omega⟩)
      (rLenR := tmp ⟨10, by omega⟩) (rFlag := tmp ⟨11, by omega⟩)
      (checkCode := emitChk frontier (chkArgSrc src tmp)
        (outSubSlot tmp 11 1 (12 + wBuf) nChk (by omega) (by omega)))
      (sliceCut_mono _ (Nat.add_le_add_left (Nat.le_succ rIdx) _)) hfit_hi
      (htn 0 9 (by decide)) (htn 8 9 (by decide)) (htn 9 10 (by decide))
      (hnm 0 (by decide)) (hnm 8 (by decide)) (hnm 9 (by decide)) (hInv.regs.bounded.set hfit_cur)
      ((hzc_ne (htn 0 7 (by decide))).trans hInv.regs.r_one)
      ((hzc_ne (htn 8 7 (by decide))).trans hInv.r_lo)
      (fun _ hb hm _ _ hq _ hfr => checkItem_scan_step c hpre hlen_max hreg hjd hChk hsChk
        hmono htup_lv hInv hb hm hq hfr)
  have hk (k : ℕ) (h : k < 9 ∧ k ≠ 7) : zSc.regs (tmp ⟨k, by omega⟩) = z.regs (tmp ⟨k, by omega⟩) :=
    (hzs_fr _ (htn k 9 (by omega)) (htn k 10 (by omega)) (hnm k (by omega))).trans
      (hzc_ne (htn k 7 (by omega)))
  have hr := hInv.regs
  refine ⟨zSc, ((ExecWithin.op hadd).seq (hexSc.mapSimulates .exactStandard)).mono (by omega),
    hzs_m, ⟨⟨hzs_b,
      (hzs_fr _ (hreg.tmp_ne_fr _).symm (hreg.tmp_ne_fr _).symm
        fun ⟨idx, _, he⟩ => hreg.tmp_ne_fr idx he).trans
        ((hzc_ne (hreg.tmp_ne_fr _).symm).trans hr.frontier_eq),
      fun i hif hnt => (hzs_fr i (fun he => hnt _ he.symm) (fun he => hnt _ he.symm)
        fun ⟨idx, _, he⟩ => hnt idx he).trans
        ((hzc_ne fun he => hnt _ he.symm).trans (hr.regs_eq i hif hnt)),
      (hk 0 (by decide)).trans hr.r_one, (hk 1 (by decide)).trans hr.r_depth1,
      (hk 2 (by decide)).trans hr.r_j, (hk 3 (by decide)).trans hr.r_baseJ,
      (hk 4 (by decide)).trans hr.r_subCnt, (hk 5 (by decide)).trans hr.r_isInner,
      (hk 6 (by decide)).trans hr.r_idx⟩,
    (hzs_fr _ (htn 7 9 (by decide)) (htn 7 10 (by decide)) (hnm 7 (by decide))).trans
      (by update_simp),
    (hk 8 (by decide)).trans hInv.r_lo, hzs_hi, hzs_len⟩⟩

private theorem run_prep_and_body {E δ₂ α₂ : Type}
    [WordEncoding E] [WordEncoding δ₂] [WordEncoding α₂]
    {r wBuf nSub j rIdx lo hi n₁ c₁ cost₁ n₂ c₂ cost₂ : ℕ}
    {c : SubtreeLoopCtx h} {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r} {x z y₁ : Data r}
    {p₁ : RouteSliceStepArgs → Memory.Prog E}
    {safe₁ : ℕ → RouteSliceStepArgs → Memory.State → Prop}
    {p₂ : δ₂ → Memory.Prog α₂} {safe₂ : ℕ → δ₂ → Memory.State → Prop}
    {emit₁ emit₂}
    (h₁ : Realizes.Spec .standard p₁ WordEncoding.encode WordEncoding.encode
      safe₁ (fun _ _ => 0) n₁ c₁ emit₁)
    (h₂ : Realizes.Spec .standard p₂ WordEncoding.encode WordEncoding.encode
      safe₂ (fun _ _ => 0) n₂ c₂ emit₂)
    (hpre : SubtreeBranchPre c rsBases frontier src x) (hreg : LoopRegLayout frontier src tmp)
    (hl₁ : 12 + WordEncoding.width E ≤ 12 + wBuf) (hs₁ : 12 + wBuf + (n₁ + 1) ≤ 12 + wBuf + nSub)
    (hs₂ : 12 + wBuf + WordEncoding.width α₂ + (n₂ + 1) ≤ 12 + wBuf + nSub)
    {s₂ : Fin (WordEncoding.width δ₂) → Fin r} (hs₂_b : ∀ i, RegBelow src tmp (12 + wBuf) (s₂ i))
    {eOut : E} {d₂ : δ₂} {Q : Memory.State → Prop}
    (hy_regs : ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi y₁)
    (hy_mem : ∀ a < x.regs frontier, a ∉ c.modSet → y₁.mem a = z.mem a)
    (hstep_mod : subtreeStepModSet h c.w c.base ⊆ c.modSet)
    (hsafe₁ : safe₁ c.w ⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), j,
      subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, lo, hi - lo, c.useAlt⟩
      (memoryState frontier y₁))
    (hft₁ : Memory.FramedTriple c.w (memoryState frontier y₁)
      (p₁ ⟨toSubtreeLoopCfg (canonicalTreeLayout h c.w c.base), j,
        subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx, lo, hi - lo, c.useAlt⟩)
      cost₁ ∅ fun res t => t = memoryState frontier y₁ ∧ res = eOut)
    (hsafe₂ : safe₂ c.w d₂ (memoryState frontier y₁))
    (hft₂ : Memory.FramedTriple c.w (memoryState frontier y₁) (p₂ d₂) cost₂
      (subtreeStepModSet h c.w c.base) fun _ t => Q t)
    (hQ_fr : ∀ t, Q t → t.frontier = y₁.regs frontier)
    (hin₂ : ∀ zPr : Data r, ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi zPr →
      zPr.regs ∘ tmpSlice tmp 12 (WordEncoding.width E) (by omega) = WordEncoding.encode eOut →
      zPr.regs ∘ s₂ = WordEncoding.encode d₂) :
    ∃ zPr z₂ : Data r,
      ExecWithin c.w (emit₁ frontier (routeArgSrc src tmp)
        (outSubSlot tmp 12 (WordEncoding.width E) (12 + wBuf) n₁ hl₁ hs₁))
        y₁ zPr (c₁ * (cost₁ + 1)) ∧
      ExecWithin c.w (emit₂ frontier s₂
        (outSubSlot tmp (12 + wBuf) (WordEncoding.width α₂)
          (12 + wBuf + WordEncoding.width α₂) n₂ le_rfl hs₂))
        zPr z₂ (c₂ * (cost₂ + 1)) ∧
      Q (memoryState frontier z₂) ∧
      (∀ a < x.regs frontier, a ∉ c.modSet → z₂.mem a = z.mem a) ∧
      ScanRegsInv c frontier (by omega) tmp x j rIdx lo hi z₂ := by
  obtain ⟨zPr, hex₁, hb₁, hms₁, hout₁, hkeep₁⟩ := run_outSub_readOnly h₁ hreg hl₁ hs₁
    (routeArgSrc_below src tmp) hy_regs.bounded (routeArgSrc_encode hpre hreg hy_regs) hsafe₁ hft₁
  have hregs₁ := hy_regs.of_frame_ge hreg (by decide : 11 ≤ 12) hb₁
    (congrArg Memory.State.frontier hms₁) hkeep₁
  obtain ⟨z₂, _, hex₂, hb₂, hmod₂, hQ₂, -, hkeep₂⟩ := run_outSub_framed h₂ hreg le_rfl hs₂ hs₂_b
    hb₁ (hin₂ zPr hregs₁ hout₁) (hms₁.symm ▸ hsafe₂) (hms₁.symm ▸ hft₂)
  rw [hms₁] at hmod₂
  have hfr₂ : z₂.regs frontier = zPr.regs frontier :=
    (hQ_fr _ hQ₂).trans (congrArg Memory.State.frontier hms₁).symm
  exact ⟨zPr, z₂, hex₁, hex₂, hQ₂,
    fun a ha hna => (hmod₂.2 a (ha.trans_eq hy_regs.frontier_eq.symm)
      (fun hm => hna (hstep_mod hm))).trans (hy_mem a ha hna),
    hregs₁.of_frame_ge hreg (by omega : 11 ≤ 12 + wBuf) hb₂ hfr₂ hkeep₂⟩

private abbrev canonicalCheckEnv (c : SubtreeLoopCtx h) (rsBases : RadixScratchBases)
    (rp : RouterEvalParams) (j cur lo lenR : ℕ) : NodeSeedCheckEnv :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h c.w c.base
  let stride := 6 * descFieldBits P + 1
  { tp := mkIdTriParams P j c.w tl.mm.streamBase (seedNodeBitOff P c.useAlt j cur)
      tl.dfs.sc.clmulBase c.base P.cap
    rs := canonicalRadixSortEnv P c.w j lenR rsBases, rp := rp
    cnt := ⟨c.w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P,
      if j < P.depth then 2 ^ P.branchBits j else 0⟩
    w := c.w, streamBase := tl.mm.streamBase, isInner := if j < P.depth then 1 else 0
    itemsBitOff := workSubtreeItemsOffOf P + lo * stride, itemStride := stride
    xRRelOff := descFieldBits P, xLBits := P.idBits j, xRBits := descFieldBits P
    branchBits := if j < P.depth then P.branchBits j else 0
    maskBranch := if j < P.depth then 2 ^ P.branchBits j - 1 else 0
    nLowNext := if j < P.depth then P.nLow (j + 1) else 0
    nHighNext := if j < P.depth then P.nHigh (j + 1) else 0 }

private structure PostSampleState {r wBuf nSub j rIdx : ℕ} (c : SubtreeLoopCtx h)
    (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (frontier : Fin r) (tmp : Fin (12 + wBuf + nSub) → Fin r)
    (x zLv z y₁ : Data r) (σ₀ : Equiv.Perm (Fin c.len)) : Prop where
  regs : ScanRegsInv c frontier (by omega) tmp x j rIdx
    (c.levelCut zLv.mem σ₀ hjd rIdx) (c.levelCut zLv.mem σ₀ hjd (rIdx + 1)) y₁
  clmul : ClmulTabRep (canonicalTreeLayout h c.w c.base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) c.w y₁.mem
  props : PostSampleProps c hjd rIdx hcur σ₀ x.mem zLv.mem z.mem y₁.mem
  desc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h c.w c.base).mm.streamBase
    (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
    (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w (canonicalSchedule h).cap y₁.mem
  lo_len : c.levelCut zLv.mem σ₀ hjd rIdx +
    (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx) ≤
    workMaxSubtreeItems (canonicalSchedule h)
  good :
    let P := canonicalSchedule h
    let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
    P.IsGoodNodeSeed j
      (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
        (seedNodeBitOff P c.useAlt j cur) P.cap c.w y₁.mem)
      ((c.seeds zLv.mem).primSetAt c.S j hjd ⟨cur, hcur⟩)
  mem_eq : ∀ a < x.regs frontier, a ∉ c.modSet → y₁.mem a = z.mem a

private abbrev PostStepGoal {r wBuf nSub j rIdx : ℕ} (c : SubtreeLoopCtx h)
    (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (frontier : Fin r) (tmp : Fin (12 + wBuf + nSub) → Fin r)
    (x zLv z y₁ : Data r) (σ₀ : Equiv.Perm (Fin c.len))
    (postCode : Code .standard r) (kPost : ℕ) : Prop :=
  let P := canonicalSchedule h
  let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
  ∃ yEnd : Data r,
    ExecWithin c.w postCode y₁ yEnd (kPost * subtreeNodeCost P j) ∧
    (c.seeds yEnd.mem).seed j hjd =
      Function.update ((c.seeds z.mem).seed j hjd) ⟨cur, hcur⟩
        (extractNodeSeed P j (canonicalTreeLayout h c.w c.base).mm.streamBase
          (seedNodeBitOff P c.useAlt j cur) P.cap c.w y₁.mem) ∧
    InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd (rIdx + 1) yEnd

private theorem canonical_postRt_step {r wBuf nSub nPr nRt cPr cRt j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    {x zLv z y₁ : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hreg : LoopRegLayout frontier src tmp) (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val j + rIdx <
      (canonicalSchedule h).numNodes j)
    (hwBuf : 62 ≤ wBuf) (hsPr : nPr + 1 ≤ nSub) (hsRt : nRt + 1 ≤ nSub)
    {emitPR emitRt}
    (hPR : Realizes.Spec .standard prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 0) nPr cPr emitPR)
    (hRt : Realizes.Spec .standard routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) nRt cRt emitRt)
    (hstep_mod : subtreeStepModSet h c.w c.base ⊆ c.modSet)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hlt.le rIdx z)
    (hy : PostSampleState c hlt.le hcur frontier tmp x zLv z y₁ σ₀)
    (hlen_hi : c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) -
      c.levelCut zLv.mem σ₀ hlt.le rIdx ≤ (canonicalSchedule h).nHigh j) :
    PostStepGoal c hlt.le hcur frontier tmp x zLv z y₁ σ₀
      (.seq (emitPR frontier (routeArgSrc src tmp)
          (outSubSlot tmp 12 49 (12 + wBuf) nPr (by omega) (by omega)))
        (.seq (emitRt frontier (tmpSlice tmp 12 49 (by omega))
            (outSubSlot tmp (12 + wBuf) 0 (12 + wBuf) nRt (by omega) (by omega)))
          (innerTailOps tmp)))
      (193 * cPr + 379 * cRt + 2) := by
  let P := canonicalSchedule h
  let s₁ := memoryState frontier y₁
  have hfr_y : c.base + totalSpaceWords h c.w ≤ s₁.frontier :=
    hpre.fr_le.trans_eq hy.regs.frontier_eq.symm
  obtain ⟨hpr_pre, hpr_ft⟩ := prepRouteNodeSlice_canonical_spec (s := s₁)
    (lo := c.levelCut zLv.mem σ₀ hlt.le rIdx)
    (lenR := c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) - c.levelCut zLv.mem σ₀ hlt.le rIdx)
    (useAlt := c.useAlt) h hpre.u_le hpre.v_le hfr_y hy.desc h1j hlt hcur
  obtain ⟨hrt_pre, hrt_ft⟩ := canonical_routeNodeSlice_step (s₀ := s₁) (useAlt := c.useAlt)
    h hpre.u_le hpre.v_le (wellFormed_memoryState hy.regs.bounded) hfr_y hy.clmul h1j hlt hcur
    hy.lo_len _ hy.props.slice_node fun i =>
      ⟨(hy.props.slice_tup i).f0_eq, (hy.props.slice_tup i).f1_eq, (hy.props.slice_tup i).f2_eq⟩
  obtain ⟨_, _, hex₁, hex₂, hrt, hmem, hregs⟩ := run_prep_and_body hPR hRt hpre hreg
    (by omega : 12 + 49 ≤ 12 + wBuf) (by omega)
    (by omega : 12 + wBuf + 0 + (nRt + 1) ≤ 12 + wBuf + nSub)
    (regBelow_slice (by omega : 12 + 49 ≤ 12 + wBuf)) hy.regs hy.mem_eq hstep_mod
    hpr_pre hpr_ft hrt_pre hrt_ft (fun _ hq => hq.frontier_eq) (fun _ _ hout => hout)
  have hfin := finishInnerStep_pos (s₁ := s₁) c hpre.u_le hlen_max h1j hlt hcur (by omega)
    hreg.tmp_inj hreg.tmp_ne_fr hInv hy.props hy.good hrt hmem hregs.toInnerLoopRegs hregs.r_hi
  refine ⟨_, (hex₁.seq (hex₂.seq hfin.exec)).mono ?_, hfin.seed_row, hfin.inv⟩
  obtain ⟨hF1, hB1, hlen2, hbf⟩ := slice_cost_setup hlt.le hlen_hi
  have hb := hbf hlt
  have hlr := Nat.mul_le_mul_right
    (idCompressorCostBound P j P.cap + routerRoundCostBound P j P.cap + 184) hlen2
  have hrt_c : 10 * 2 ^ P.branchBits j +
      (c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) - c.levelCut zLv.mem σ₀ hlt.le rIdx) *
        (idCompressorCostBound P j P.cap + routerRoundCostBound P j P.cap + 184) + 1 ≤
      379 * subtreeNodeCost P j := by
    dsimp only [subtreeNodeCost]
    rw [ite_eq_left hlt]
    nlinarith only [hF1, hb, hlr]
  nlinarith only [hB1, hrt_c, Nat.mul_le_mul_left cRt hrt_c,
    Nat.le_mul_of_pos_right (193 * cPr) hB1]

private theorem canonical_postCl_step {r wBuf nSub nPc nCl cPc cCl rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    {x zLv z y₁ : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hreg : LoopRegLayout frontier src tmp)
    (hcur : subtreeBase (canonicalSchedule h) c.lvl0 c.u₀.val (canonicalSchedule h).depth + rIdx <
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hwBuf : 62 ≤ wBuf) (hsPc : nPc + 1 ≤ nSub) (hsCl : nCl + 2 ≤ nSub)
    {emitPC emitCL}
    (hPC : Realizes.Spec .standard prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) nPc cPc emitPC)
    (hCL : Realizes.Spec .standard compressLeafLoopProg WordEncoding.encode WordEncoding.encode
      CompressLeafLoopPre (fun _ _ => 0) nCl cCl emitCL)
    (hstep_mod : subtreeStepModSet h c.w c.base ⊆ c.modSet)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₂))).val)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ le_rfl rIdx z)
    (hy : PostSampleState c le_rfl hcur frontier tmp x zLv z y₁ σ₀)
    (hlen_hi : c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) -
      c.levelCut zLv.mem σ₀ le_rfl rIdx ≤
      (canonicalSchedule h).nHigh (canonicalSchedule h).depth) :
    PostStepGoal c le_rfl hcur frontier tmp x zLv z y₁ σ₀
      (.seq (emitPC frontier (routeArgSrc src tmp)
          (outSubSlot tmp 12 18 (12 + wBuf) nPc (by omega) (by omega)))
        (.seq (emitCL frontier (compressArgSrc tmp hwBuf)
            (outSubSlot tmp (12 + wBuf) 1 (12 + wBuf + 1) nCl (by omega) (by omega)))
          (innerTailOps tmp)))
      (145 * cPc + 29 * cCl + 2) := by
  let P := canonicalSchedule h
  have h2d := P.two_le_depth
  have hfr_y := hpre.fr_le.trans_eq hy.regs.frontier_eq.symm
  obtain ⟨hpc_pre, hpc_ft⟩ := prepCompressLeaf_canonical_spec (s := memoryState frontier y₁)
    (lo := c.levelCut zLv.mem σ₀ le_rfl rIdx)
    (lenR := c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) - c.levelCut zLv.mem σ₀ le_rfl rIdx)
    (useAlt := c.useAlt) h hpre.u_le hpre.v_le hfr_y hy.desc h2d le_rfl hcur
  obtain ⟨hcl_pre, hcl_ft⟩ := canonical_compressLeaf_step (s₀ := memoryState frontier y₁)
    (useAlt := c.useAlt) h hpre.u_le hpre.v_le (wellFormed_memoryState hy.regs.bounded)
    hfr_y hy.clmul hcur hy.lo_len _ hy.props.slice_node fun i =>
      let ht := hy.props.slice_tup i
      ⟨ht.f0_eq, ht.f1_eq, ht.f2_eq h2d⟩
  obtain ⟨_, _, hex₁, hex₂, hcl, hmem, hregs⟩ := run_prep_and_body hPC hCL hpre hreg
    (by omega : 12 + 18 ≤ 12 + wBuf) (by omega)
    (by omega : 12 + wBuf + 1 + (nCl + 1) ≤ 12 + wBuf + nSub)
    (compressArgSrc_below src tmp hwBuf) hy.regs hy.mem_eq hstep_mod hpc_pre hpc_ft hcl_pre hcl_ft
    (fun _ hq => hq.frontier_eq) fun _ hr hout => regs_comp_snoc
      (regs_comp_snoc hout (hr.r_isInner.trans (ite_eq_right (Nat.lt_irrefl _)))) hr.r_lenR
  have hfin := finishInnerStep_neg (s₁ := memoryState frontier y₁) c hpre.u_le hlen_max hcur
    (by omega) hreg.tmp_inj hreg.tmp_ne_fr hmono hInv hy.props hy.good hcl hmem
    hregs.toInnerLoopRegs hregs.r_hi
  refine ⟨_, (hex₁.seq (hex₂.seq hfin.exec)).mono ?_, hfin.seed_row, hfin.inv⟩
  obtain ⟨hF1, hB1, hlen2, -⟩ := slice_cost_setup le_rfl hlen_hi
  have hli := Nat.mul_le_mul_right (idCompressorCostBound P P.depth P.cap + 14) hlen2
  have hcl_c : (c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) - c.levelCut zLv.mem σ₀ le_rfl rIdx) *
      (idCompressorCostBound P P.depth P.cap + 14) + 1 ≤ 29 * subtreeNodeCost P P.depth := by
    dsimp only [subtreeNodeCost, P] at hli ⊢
    rw [ite_eq_right (Nat.lt_irrefl _)]
    nlinarith only [hF1, hli]
  nlinarith only [hB1, Nat.mul_le_mul_left cCl hcl_c, Nat.le_mul_of_pos_right (145 * cPc) hB1]

private theorem canonical_innerBranch_common {r wBuf nSub nP nNs cP cNs kPrep kPost j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {rp : RouterEvalParams}
    {frontier : Fin r} {src : Fin 24 → Fin r} {tmp : Fin (12 + wBuf + nSub) → Fin r}
    {x zLv z zSc : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    {prepProg : NodeSeedStepArgs → Memory.Prog NodeSeedTrialInput}
    {prepSafe : ℕ → NodeSeedStepArgs → Memory.State → Prop}
    {emitP emitNS} {postCode : Code .standard r}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0j : c.lvl0 ≤ j) (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hwBuf : 62 ≤ wBuf) (hsP : nP + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hP : Realizes.Spec .standard prepProg WordEncoding.encode WordEncoding.encode
      prepSafe (fun _ _ => 0) nP cP emitP)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (htup_lv : EntryTupInv c hjd σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hjd rIdx z)
    (hslice : SliceItemsProps c hjd rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le _ h0j c.u₀))
      σ₀ zLv.mem z.mem)
    (hrs : RadixScratchValid h c.w c.base j
      (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx)
      (x.regs frontier) rsBases)
    (hmod : subtreeStepModSet h c.w c.base ∪
      (canonicalRadixSortEnv (canonicalSchedule h) c.w j
        (c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - c.levelCut zLv.mem σ₀ hjd rIdx) rsBases).workReg ⊆
      c.modSet)
    (hzs_mem : zSc.mem = z.mem)
    (hzs_regs : ScanRegsInv c frontier (by omega) tmp x j rIdx
      (c.levelCut zLv.mem σ₀ hjd rIdx) (c.levelCut zLv.mem σ₀ hjd (rIdx + 1)) zSc)
    (hrp : j < (canonicalSchedule h).depth →
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h c.w c.base
      rp = mkRouterEvalParams P j c.w tl.mm.streamBase
        (seedNodeBitOff P c.useAlt j (subtreeBase P c.lvl0 c.u₀.val j + rIdx) +
          FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
        tl.dfs.sc.clmulBase c.base P.cap)
    (hprep :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h c.w c.base
      let cur := subtreeBase P c.lvl0 c.u₀.val j + rIdx
      let lo := c.levelCut zLv.mem σ₀ hjd rIdx
      let lenR := c.levelCut zLv.mem σ₀ hjd (rIdx + 1) - lo
      let d : NodeSeedStepArgs := ⟨toSubtreeLoopCfg tl, rsBases, j, cur, lo, lenR, c.useAlt⟩
      cur < P.numNodes j → c.base + totalSpaceWords h c.w ≤ zSc.regs frontier →
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits c.w P.cap zSc.mem → lo ≤ workMaxSubtreeItems P →
      prepSafe c.w d (memoryState frontier zSc) ∧
      Memory.FramedTriple c.w (memoryState frontier zSc) (prepProg d) kPrep ∅ fun res t =>
        t = memoryState frontier zSc ∧
        res = ⟨canonicalCheckEnv c rsBases rp j cur lo lenR, ⟨tl.mm.streamBase, c.w, 1⟩,
          seedNodeBitOff P c.useAlt j cur, P.nodeHashSeedBits j⟩)
    (hpost :
      let hcur := (Nat.add_lt_add_left hr_lt _).trans_le
        (subtreeBase_add_count_le (canonicalSchedule h) h0j c.u₀)
      ∀ y₁ : Data r, PostSampleState c hjd hcur frontier tmp x zLv z y₁ σ₀ →
        PostStepGoal c hjd hcur frontier tmp x zLv z y₁ σ₀ postCode kPost) :
    ∃ μ : PMF (Data r),
      InnerBranchPost c hjd rIdx frontier (by omega) tmp x zLv z zSc σ₀
        (.seq (emitP frontier (nodeSeedArgSrc src tmp)
            (outSubSlot tmp 12 62 (12 + wBuf) nP (by omega) (by omega)))
          (.seq (emitNS frontier (tmp ⟨11, by omega⟩) (tmpSlice tmp 12 62 (by omega))
              (tmpSlice tmp (12 + wBuf) (1 + nNs + 1) (by omega)))
            postCode))
        (((kPrep + 1) * cP + 744 * cNs + kPost + 8) *
          subtreeNodeCost (canonicalSchedule h) j) μ := by
  let P := canonicalSchedule h
  let lo := c.levelCut zLv.mem σ₀ hjd rIdx
  let hi := c.levelCut zLv.mem σ₀ hjd (rIdx + 1)
  have hcur := (Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le P h0j c.u₀)
  have hlo_len : lo + (hi - lo) ≤ workMaxSubtreeItems P := (Nat.add_sub_of_le (sliceCut_mono _
    (Nat.add_le_add_left (Nat.le_succ _) _))).le.trans ((sliceCut_le_len _ _).trans hlen_max)
  obtain ⟨hp_safe, hp_ft⟩ := hprep hcur (hpre.fr_le.trans_eq hzs_regs.frontier_eq.symm)
    (hzs_mem.symm ▸ levelDescTableRep_of_subtreeBitFrame h hpre.u_le hdesc hInv.bit_frame)
    ((Nat.le_add_right _ _).trans hlo_len)
  obtain ⟨zP, hexP, hbP, hmP, houtP, hkP⟩ := run_outSub_readOnly hP hreg
    (by omega : 12 + 62 ≤ 12 + wBuf) (by omega) (nodeSeedArgSrc_below src tmp)
    hzs_regs.bounded (nodeSeedArgSrc_encode hpre hreg hzs_regs) hp_safe hp_ft
  have hrP := hzs_regs.of_frame_ge hreg (by decide : 11 ≤ 12) hbP (congrArg (·.frontier) hmP) hkP
  have hmemP : zP.mem = z.mem := (congrArg Memory.State.mem hmP).trans hzs_mem
  obtain ⟨hinj, hst, htf, hsf, hof, hso, hto⟩ := emitNS_disj hreg hwBuf hsNs
  obtain ⟨μNs, hexNs, hlawNs, hsupNs⟩ :=
    (hNS frontier _ _ _ hinj hst htf hsf hof hso hto).2 (lo := lo) (useAlt := c.useAlt)
      (rsBases := rsBases) (rp := rp) h hpre.u_le hpre.v_le h1j hjd hcur hlo_len
      hslice.nLow_le hslice.le_nHigh _ hslice.items_inj zP hbP
      (hpre.fr_le.trans_eq hrP.frontier_eq.symm) (hmemP.symm ▸ hInv.clmul)
      (hrP.frontier_eq.symm ▸ hrs) hrp houtP (fun i => hmemP.symm ▸ hslice.items_read i)
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hpre.u_le
  have hstep (y₁ : Data r) (hy₁ : y₁ ∈ μNs.support) :=
    let hs := hsupNs y₁ hy₁
    let hpr := postSample_canonical_props c hpre.u_le h0j hjd hr_lt hlen_max hInv.bit_frame
      hInv.seed_ne hInv.rem_tup htup_lv hslice.node_eq fun pos hp hsn hbc =>
        (hs.bit_frame pos 1 hp (hpb1.trans hpbw) hsn hbc).trans (by rw [hmemP])
    hpost y₁ ⟨hrP.of_frame_ge hreg le_rfl hs.bounded hs.frontier_eq fun i hif hnt =>
        hs.regs_eq i hif (fun he => hnt ⟨11, by omega⟩ le_rfl he.symm)
          (fun j' => hnt ⟨12 + wBuf + j'.val, by omega⟩ (show 11 ≤ 12 + wBuf + j'.val by omega)),
      hs.clmul, hpr, levelDescTableRep_of_subtreeBitFrame h hpre.u_le hdesc hpr.bit_frame,
      hlo_len, Eq.mp (congrArg (P.IsGoodNodeSeed j _) hslice.items_image) hs.good,
      fun a ha hna => (hs.mem_frame a (ha.trans_eq hrP.frontier_eq.symm)
        (fun hm => hna (hmod hm))).trans (congrFun hmemP a)⟩
  classical
  let fPost (y₁ : Data r) : Data r := if hy₁ : y₁ ∈ μNs.support then (hstep y₁ hy₁).choose else y₁
  have hf (y₁) (hy₁ : y₁ ∈ μNs.support) : fPost y₁ = (hstep y₁ hy₁).choose := dite_eq_left hy₁
  let B := subtreeNodeCost P j
  refine ⟨μNs.bind fun y₁ => PMF.pure (fPost y₁), ((ExecCodeDist.of_execWithin hexP).seq_pure
    (hexNs.seq_const (μ₂ := fun y₁ => PMF.pure (fPost y₁))
      (T₂ := fun _ => ((kPost * B : ℕ) : ℝ≥0∞)) (B₂ := ((kPost * B : ℕ) : ℝ≥0∞))
      (fun y₁ hy₁ => (hf y₁ hy₁).symm ▸ ExecCodeDist.of_execWithin (hstep y₁ hy₁).choose_spec.1)
      (fun _ _ => le_rfl))).mono ?_, ?_, fun y hy => ?_⟩
  · have htr := sampleTrial_cost_le (env := canonicalCheckEnv c rsBases rp j
        (subtreeBase P c.lvl0 c.u₀.val j + rIdx) lo (hi - lo)) hpre.u_le hjd hslice.le_nHigh rfl
    obtain ⟨-, hB1, -, -⟩ := slice_cost_setup hjd hslice.le_nHigh
    dsimp only [canonicalCheckEnv, B, P, lo, hi] at htr ⊢
    rw [← Nat.cast_add, ← Nat.cast_add]
    refine Nat.cast_le.mpr ?_
    nlinarith only [hB1, Nat.mul_le_mul_left cNs htr,
      Nat.le_mul_of_pos_right ((kPrep + 1) * cP) hB1]
  · rw [subtreeNodeStepLaw, PMF.map_bind, dite_eq_left hcur, ← hslice.items_image, ← hlawNs,
      PMF.map_comp, ← PMF.bind_pure_comp]
    exact Cslib.Probability.PMF.bind_congr_on_support μNs _ _ fun y₁ hy₁ => by
      obtain ⟨-, hrow, -⟩ := (hstep y₁ hy₁).choose_spec
      rw [PMF.pure_map, hf y₁ hy₁, hrow]
      rfl
  · supp_cases hy with ⟨y₁, hy₁, rfl⟩
    obtain ⟨-, -, hinv⟩ := (hstep y₁ hy₁).choose_spec
    rwa [hf y₁ hy₁]

/-- Inner-level (`1 ≤ j < depth`) compiled branch step: `emitInnerBranchPosCode` satisfies
`InnerBranchPost` with expected cost at most
`(145 * cPi + 744 * cNs + 193 * cPr + 379 * cRt + 10) * subtreeNodeCost P j`. -/
theorem canonical_innerBranchPos {r wBuf nSub nPi nNs nPr nRt cPi cNs cPr cRt j rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv z zSc : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0j : c.lvl0 ≤ j) (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 j)
    (hwBuf : 62 ≤ wBuf) (hsPi : nPi + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPr : nPr + 1 ≤ nSub) (hsRt : nRt + 1 ≤ nSub)
    {emitPI emitNS emitPR emitRt}
    (hPI : Realizes.Spec .standard prepNodeSeedInnerProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedInnerPre (fun _ _ => 0) nPi cPi emitPI)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (hPR : Realizes.Spec .standard prepRouteNodeSliceProg WordEncoding.encode WordEncoding.encode
      PrepRouteNodeSlicePre (fun _ _ => 0) nPr cPr emitPR)
    (hRt : Realizes.Spec .standard routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) nRt cRt emitRt)
    (htup_lv : EntryTupInv c hlt.le σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ hlt.le rIdx z)
    (hslice : SliceItemsProps c hlt.le rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le _ h0j c.u₀))
      σ₀ zLv.mem z.mem)
    (hrs : RadixScratchValid h c.w c.base j
      (c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) - c.levelCut zLv.mem σ₀ hlt.le rIdx)
      (x.regs frontier) rsBases)
    (hmod : subtreeStepModSet h c.w c.base ∪
      (canonicalRadixSortEnv (canonicalSchedule h) c.w j
        (c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) - c.levelCut zLv.mem σ₀ hlt.le rIdx)
        rsBases).workReg ⊆ c.modSet)
    (hzs_mem : zSc.mem = z.mem)
    (hzs_regs : ScanRegsInv c frontier (by omega) tmp x j rIdx
      (c.levelCut zLv.mem σ₀ hlt.le rIdx) (c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1)) zSc) :
    ∃ μ : PMF (Data r),
      InnerBranchPost c hlt.le rIdx frontier (by omega) tmp x zLv z zSc σ₀
        (emitInnerBranchPosCode emitPI emitNS emitPR emitRt hwBuf hsPi hsNs hsPr hsRt
          frontier src tmp)
        ((145 * cPi + 744 * cNs + 193 * cPr + 379 * cRt + 10) *
          subtreeNodeCost (canonicalSchedule h) j) μ := by
  obtain ⟨μ, hpost⟩ := canonical_innerBranch_common (kPrep := 144) c hpre hlen_max hdesc hreg h0j
    h1j hlt.le hr_lt hwBuf hsPi hsNs hPI hNS htup_lv hInv hslice hrs hmod hzs_mem hzs_regs
    (fun _ => rfl)
    (fun hcur hfr hd hlo => by
      obtain ⟨hs, hft⟩ := prepNodeSeedInner_canonical_spec (s := memoryState frontier zSc)
        (lenR := c.levelCut zLv.mem σ₀ hlt.le (rIdx + 1) - c.levelCut zLv.mem σ₀ hlt.le rIdx)
        (useAlt := c.useAlt) (rsBases := rsBases) h hpre.u_le hpre.v_le hfr hd h1j hlt hcur hlo
      exact ⟨hs, hft.mono le_rfl fun _ _ ⟨ht, hr⟩ => ⟨ht, by
        rw [hr]
        dsimp only [canonicalCheckEnv, canonicalRadixSortEnv]
        simp only [ite_eq_left hlt]⟩⟩)
    (fun _ hy => canonical_postRt_step c hpre hlen_max hreg h1j hlt _ hwBuf hsPr hsRt hPR hRt
      (fun _ ha => hmod (Or.inl ha)) hInv hy hslice.le_nHigh)
  exact ⟨μ, hpost.exec.mono (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))),
    hpost.law, hpost.supp⟩

/-- Leaf-level (`j = depth`) compiled branch step: `emitInnerBranchNegCode` satisfies
`InnerBranchPost` with expected cost at most
`(97 * cPl + 744 * cNs + 145 * cPc + 29 * cCl + 10) * subtreeNodeCost P P.depth`. -/
theorem canonical_innerBranchNeg {r wBuf nSub nPl nNs nPc nCl cPl cNs cPc cCl rIdx : ℕ}
    (c : SubtreeLoopCtx h) {rsBases : RadixScratchBases} {frontier : Fin r}
    {src : Fin (WordEncoding.width SubtreeSampleInput) → Fin r}
    {tmp : Fin (12 + wBuf + nSub) → Fin r} {x zLv z zSc : Data r} {σ₀ : Equiv.Perm (Fin c.len)}
    (hpre : SubtreeBranchPre c rsBases frontier src x)
    (hlen_max : c.len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h c.w c.base).mm.streamBase
      (canonicalTreeLayout h c.w c.base).dfs.descBaseOff
      (canonicalTreeLayout h c.w c.base).dfs.descFieldBits c.w
      (canonicalSchedule h).cap x.mem)
    (hreg : LoopRegLayout frontier src tmp)
    (h0d : c.lvl0 ≤ (canonicalSchedule h).depth)
    (hr_lt : rIdx < subtreeCount (canonicalSchedule h) c.lvl0 (canonicalSchedule h).depth)
    (hwBuf : 62 ≤ wBuf) (hsPl : nPl + 1 ≤ nSub) (hsNs : nNs + 2 ≤ nSub)
    (hsPc : nPc + 1 ≤ nSub) (hsCl : nCl + 2 ≤ nSub)
    {emitPL emitNS emitPC emitCL}
    (hPL : Realizes.Spec .standard prepNodeSeedLeafProg WordEncoding.encode WordEncoding.encode
      PrepNodeSeedLeafPre (fun _ _ => 0) nPl cPl emitPL)
    (hNS : EmitNodeSeedSpec nNs cNs emitNS)
    (hPC : Realizes.Spec .standard prepCompressLeafProg WordEncoding.encode WordEncoding.encode
      PrepCompressLeafPre (fun _ _ => 0) nPc cPc emitPC)
    (hCL : Realizes.Spec .standard compressLeafLoopProg WordEncoding.encode WordEncoding.encode
      CompressLeafLoopPre (fun _ _ => 0) nCl cCl emitCL)
    (hmono : ∀ k₁ k₂ : Fin c.len, k₁.val ≤ k₂.val →
      ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₁))).val ≤
        ((c.seeds zLv.mem).nodeAt (canonicalSchedule h).depth le_rfl (c.origKey (σ₀ k₂))).val)
    (htup_lv : EntryTupInv c le_rfl σ₀ zLv.mem)
    (hInv : InnerLoopInv c frontier (by omega) tmp x zLv σ₀ le_rfl rIdx z)
    (hslice : SliceItemsProps c le_rfl rIdx
      ((Nat.add_lt_add_left hr_lt _).trans_le (subtreeBase_add_count_le _ h0d c.u₀))
      σ₀ zLv.mem z.mem)
    (hrs : RadixScratchValid h c.w c.base (canonicalSchedule h).depth
      (c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) - c.levelCut zLv.mem σ₀ le_rfl rIdx)
      (x.regs frontier) rsBases)
    (hmod : subtreeStepModSet h c.w c.base ∪
      (canonicalRadixSortEnv (canonicalSchedule h) c.w (canonicalSchedule h).depth
        (c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) - c.levelCut zLv.mem σ₀ le_rfl rIdx)
        rsBases).workReg ⊆ c.modSet)
    (hzs_mem : zSc.mem = z.mem)
    (hzs_regs : ScanRegsInv c frontier (by omega) tmp x (canonicalSchedule h).depth rIdx
      (c.levelCut zLv.mem σ₀ le_rfl rIdx) (c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1)) zSc) :
    ∃ μ : PMF (Data r),
      InnerBranchPost c le_rfl rIdx frontier (by omega) tmp x zLv z zSc σ₀
        (emitInnerBranchNegCode emitPL emitNS emitPC emitCL hwBuf hsPl hsNs hsPc hsCl
          frontier src tmp)
        ((97 * cPl + 744 * cNs + 145 * cPc + 29 * cCl + 10) *
          subtreeNodeCost (canonicalSchedule h) (canonicalSchedule h).depth) μ := by
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  obtain ⟨μ, hpost⟩ := canonical_innerBranch_common (kPrep := 96)
    (rp := { usesDoubleTab := 0, dt := ⟨0, 0, 0, 0, 0, 0, 0⟩,
             tri := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ })
    c hpre hlen_max hdesc hreg h0d h1d le_rfl hr_lt hwBuf hsPl hsNs hPL hNS htup_lv hInv hslice
    hrs hmod hzs_mem hzs_regs (fun hlt => (Nat.lt_irrefl _ hlt).elim)
    (fun hcur hfr hd hlo =>
      let ⟨hs, hft⟩ := prepNodeSeedLeaf_canonical_spec (s := memoryState frontier zSc)
        (lenR := c.levelCut zLv.mem σ₀ le_rfl (rIdx + 1) - c.levelCut zLv.mem σ₀ le_rfl rIdx)
        (useAlt := c.useAlt) (rsBases := rsBases) h hpre.u_le hpre.v_le hfr hd h1d le_rfl hcur hlo
      ⟨hs, hft.mono le_rfl fun _ _ ⟨ht, hr⟩ => ⟨ht, by
        rw [hr]
        dsimp only [canonicalCheckEnv, canonicalRadixSortEnv]
        simp only [Nat.lt_irrefl, ite_false]⟩⟩)
    (fun _ hy => canonical_postCl_step c hpre hlen_max hreg _ hwBuf hsPc hsCl hPC hCL
      (fun _ ha => hmod (Or.inl ha)) hmono hInv hy hslice.le_nHigh)
  exact ⟨μ, hpost.exec.mono (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))),
    hpost.law, hpost.supp⟩

end

/-! ## Section 5: Non-Vacuity Witness

Closed unconditional check on a `ValidRegime` instance at `w = 2 * thresholdLogN 1 1 + 3`
verifying `WordEncoding.width SubtreeSampleInput = 24`, positivity of `subtreeNodeCost`,
`RadixScratchValid` at `(1, workMaxSubtreeItems P)` and its restriction via
`RadixScratchValid.mono` to `(P.depth, P.nLow P.depth)` below a `w`-bit frontier `4 * sp`, and a
concrete `LoopRegLayout` paired with a realized, width-free `emitSpanCode` block. All four
step-block emitters are composed and checked width-free in `SubtreeSample.ExecLoop`; this example
does not populate `LevelDescTableRep` or a `P.nLow`-item buffer to execute the step-block bodies. -/

private example :
    let L := thresholdLogN 1 1
    let w := 2 * L + 3
    WordEncoding.width SubtreeSampleInput = 24 ∧
    (∃ (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (fr : ℕ) (rb : RadixScratchBases),
      let P := canonicalSchedule h
      0 < subtreeNodeCost P 1 ∧ Fits w fr ∧
      RadixScratchValid h w 0 1 (workMaxSubtreeItems P) fr rb ∧
      RadixScratchValid h w 0 P.depth (P.nLow P.depth) fr rb) ∧
    ∃ (nSp cSp : ℕ) (eSp : ∀ {r : ℕ}, Fin r →
        (Fin (WordEncoding.width ReadSubtreeLevelSpanArgs) → Fin r) →
        (Fin (WordEncoding.width SubtreeSpanResult + nSp + 1) → Fin r) → Code .standard r),
      Realizes.Spec .standard readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
        ReadSubtreeLevelSpanPre (fun _ _ => 0) nSp cSp eSp ∧
      ¬ (emitSpanCode (r := 25 + (12 + 62 + (nSp + 1))) (wBuf := 62) (nSub := nSp + 1) eSp le_rfl
        0 (fun i : Fin 24 => ⟨1 + i.val, by omega⟩)
        (fun j => ⟨25 + j.val, by omega⟩)).ReadsWidth := by
  intro L w
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hsq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hsq.le, hsq.ge, Nat.two_pow_pos L, le_rfl, by
      rw [Nat.log_pow Nat.one_lt_two L]
      exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hU : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ _)
  have hV : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ w by omega)
  obtain ⟨-, -, hsp_8⟩ := fits_layoutTotalBits_and_space h hU hV
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow (w := 2 * L) h le_rfl
  obtain ⟨-, -, hpf⟩ := workRadixArr_le_forest P
  have htb := hpf.trans (forestBitOff_lt_layoutTotalBits h).le
  dsimp only [workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
    workRadixCntOffOf, workRadixTmpOffOf, maxRadBitsOf] at htb
  set sp := totalSpaceWords h w
  have hpw (N k : ℕ) (hle : N * k ≤ layoutTotalBits h) : packedWords N k w ≤ sp :=
    (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2 :
      packedWords N k w ≤ packedWords (layoutTotalBits h) 1 w).trans (Nat.le_add_left _ _)
  have hkw := hpw (workMaxSubtreeItems P) (P.idBits 1)
    ((Nat.mul_le_mul_left _ (Nat.le_add_right _ (ptrBitsOf P))).trans (by omega))
  have hcw := hpw (2 ^ ((P.idBits 1 + 3) / 4)) (ptrBitsOf P) (by omega)
  have hwk (a : ℕ) (ha : a ∈ (canonicalRadixSortEnv P w 1 (workMaxSubtreeItems P)
      ⟨sp, 2 * sp, 3 * sp⟩).workReg) : sp ≤ a ∧ a < 4 * sp := by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      canonicalRadixSortEnv, Nat.lt_irrefl, ite_false, Set.union_empty, Set.mem_union,
      Set.mem_Ico] at ha
    omega
  have hrs : RadixScratchValid h w 0 1 (workMaxSubtreeItems P) (4 * sp) ⟨sp, 2 * sp, 3 * sp⟩ :=
    ⟨fun a ha => (hwk a ha).2, by
      simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.cntReg,
        RadixSortEnv.reg, canonicalRadixSortEnv, List.pairwise_cons, List.mem_cons,
        List.mem_nil_iff, false_implies, implies_true, forall_eq_or_imp, List.Pairwise.nil,
        and_true, Set.Ico_disjoint_Ico]
      dsimp only [P] at hkw hcw ⊢
      omega,
      Set.disjoint_left.mpr fun a h1 h2 =>
        Nat.not_lt_of_ge (hwk a h1).1 (h2.2.trans_eq (Nat.zero_add sp))⟩
  have hfit : Fits w (4 * sp) := by
    change 4 * sp < 2 ^ w
    rw [show 2 ^ w = 2 ^ (2 * L) * 8 from Nat.pow_add 2 (2 * L) 3]
    have hw2 := Nat.mul_le_mul_left (8 * 2 ^ L) (show w ≤ 2 * (2 * L) by omega)
    nlinarith only [hsp_8, h8, hw2]
  obtain ⟨nSp, cSp, eSp, hSp⟩ := realizes_readSubtreeLevelSpan.mapSimulates .exactStandard
  exact ⟨rfl, ⟨h, 4 * sp, ⟨sp, 2 * sp, 3 * sp⟩,
      (P.nFloor_pos 1 h1d).trans (nFloor_le_subtreeNodeCost P 1), hfit, hrs,
      (hrs.mono le_rfl h1d le_rfl
        ((P.nLow_le_nHigh _).trans (nHigh_le_workMax P h1d le_rfl))).2⟩,
    nSp, cSp, eSp, hSp, emitSpanCode_not_readsWidth hSp le_rfl
      ⟨fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)),
        fun (i : Fin 24) j he =>
          absurd (congrArg Fin.val he) (show 1 + i.val ≠ 25 + j.val by omega),
        fun j he => absurd (congrArg Fin.val he) (show 25 + j.val ≠ 0 by omega),
        fun i he => absurd (congrArg Fin.val he) (show 1 + i.val ≠ 0 by omega)⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
