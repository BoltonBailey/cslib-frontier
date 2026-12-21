/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Memory Layout, Pure Tree Extraction, and `nodeFirstZeroProg` for `RadixFreeTree`

This module defines the 13-word `FreeTreeParams` layout descriptor, pure height-`5`
`FreeSlotTree p.B 5` bitmap extraction (`extractFreeTreeAt`, `extractFreeTree`), and the
shared least-`0`-bit chunk scanner (`nodeFirstZeroProg`) and power literal helper (`powLitProg`)
used by height-`5` `B`-ary free-slot radix tree operations.

## Main definitions

* `FreeTreeParams`, `freeTreeParamsWords`, `FreeTreeParams.Valid`: 13-word tree descriptor and
  disjointness/fit validity predicate with explicit `nodeChunks` bound (`B ≤ nodeChunks * frp.b`).
* `extractFreeTreeAt`, `extractFreeTree`: pure `FreeSlotTree p.B h` view of complement occupancy
  bitmaps (`memBit = false` indicates a free slot).
* `nodeFirstZeroProg`, `powLitProg`: shared `Memory.Prog` building blocks for scanning a node's
  `B`-bit bitmap via `FourRussiansProg` and computing `p.B ^ k`.

## Main results

* `extractFreeTreeAt_congr`, `extractFreeTree_congr`, `isFree_extractFreeTree`,
  `valid_extractFreeTree_of_zero`: pure tree extraction and frame bridges.
* `realizesBounded_nodeFirstZero`, `nodeFirstZero_framedTriple`: `RealizesBounded .exact` and
  `Memory.FramedTriple` specifications for `nodeFirstZeroProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ## Section 1: Pure `FreeSlotTree` Extraction and Bitmap Bridges -/

/-- Read bit `idx` from a contiguous `w`-bit word array starting at `base`. -/
@[expose] def memBit (base w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : Bool :=
  (mem (base + idx / w)).testBit (idx % w)

/-- 13-word runtime descriptor for a height-5 (6-level) `B`-ary free-slot radix tree stored in
six strided `regWords`-word regions starting at `frp.base + offTree`. -/
structure FreeTreeParams where
  /-- Four-Russians table parameters (`frp.b` chunk width). -/
  frp : FRTablesParams
  /-- Branching factor `B` per node (`1 ≤ B ≤ nodeChunks * frp.b`). -/
  B : ℕ
  /-- Number of `frp.b`-bit chunks covering `B` (`B ≤ nodeChunks * frp.b`). -/
  nodeChunks : ℕ
  /-- Word offset of the level-`0` (leaf) bitmap region relative to `frp.base`. -/
  offTree : ℕ
  /-- Word stride between consecutive levels `0 .. 5`. -/
  regWords : ℕ
  /-- Maximum level-`0` node index (`numCubbies * B ^ 5 - 1`). -/
  maxNodeIdx : ℕ
  deriving DecidableEq, Repr

/-- Explicit 13-word encoding of `FreeTreeParams`. -/
word_enc_structure freeTreeParamsWords : FreeTreeParams where
  frp : frTablesParamsWords,
  B : wordWords,
  nodeChunks : wordWords,
  offTree : wordWords,
  regWords : wordWords,
  maxNodeIdx : wordWords

/-- Memory region `[frp.base + offTree + lvl * regWords, + regWords)` for level `lvl`. -/
@[expose, region_simps] def FreeTreeParams.levelRegion (p : FreeTreeParams)
    (lvl : ℕ) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree + lvl * p.regWords)
    (p.frp.base + p.offTree + (lvl + 1) * p.regWords)

/-- Full 6-level memory region `[frp.base + offTree, + 6 * regWords)`. -/
@[expose, region_simps] def FreeTreeParams.treeRegion (p : FreeTreeParams) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree) (p.frp.base + p.offTree + 6 * p.regWords)

/-- Validity of `FreeTreeParams` against `frontier`: valid Four-Russians tables, positive branching
factor `B ≤ nodeChunks * frp.b` with `nodeChunks * frp.b < 2 ^ w`, capacity/stride fit bounds,
frontier containment, and disjointness from `frp.allRegion`. -/
structure FreeTreeParams.Valid (p : FreeTreeParams) (frontier : ℕ) : Prop where
  /-- Underlying Four-Russians tables are valid. -/
  frp_valid : p.frp.Valid frontier
  /-- Branching factor is positive. -/
  B_pos : 0 < p.B
  /-- Branching factor fits inside `nodeChunks` chunks of width `frp.b`. -/
  B_le_chunks : p.B ≤ p.nodeChunks * p.frp.b
  /-- Chunk scan bit offset fits in a machine word. -/
  chunks_fit : p.nodeChunks * p.frp.b < 2 ^ p.frp.w
  /-- Single tree slot count `B ^ 6` fits in a machine word. -/
  B6_lt : p.B ^ 6 < 2 ^ p.frp.w
  /-- Total leaf index range `(maxNodeIdx + 1) * B` fits in a machine word. -/
  maxNode_fit : (p.maxNodeIdx + 1) * p.B < 2 ^ p.frp.w
  /-- Level stride covers `(maxNodeIdx + 1) * B` bits with 2-word slice padding. -/
  regWords_ge : ((p.maxNodeIdx + 1) * p.B) / p.frp.w + 2 ≤ p.regWords
  /-- All 6 level regions lie below `frontier`. -/
  tree_in_bounds : p.frp.base + p.offTree + 6 * p.regWords ≤ frontier
  /-- Tree regions are disjoint from the Four-Russians table regions. -/
  disj_tree_fr : Disjoint p.treeRegion p.frp.allRegion

/-- Extract the height-`h` `FreeSlotTree p.B h` rooted at `nodeIdx` (`memBit = false` = free). -/
@[expose] def extractFreeTreeAt (p : FreeTreeParams) (mem : ℕ → ℕ) :
    (h : ℕ) → ℕ → FreeSlotTree p.B h
  | 0, nodeIdx =>
    .leaf (fun i : Fin p.B => !memBit (p.frp.base + p.offTree) p.frp.w mem (nodeIdx * p.B + i.val))
  | h + 1, nodeIdx =>
    .node h
      (fun i : Fin p.B =>
        !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem
          (nodeIdx * p.B + i.val))
      (fun i : Fin p.B => extractFreeTreeAt p mem h (nodeIdx * p.B + i.val))

/-- Height-`5` `FreeSlotTree p.B 5` view rooted at `treeIdx`. -/
@[expose] def extractFreeTree (p : FreeTreeParams) (mem : ℕ → ℕ) (treeIdx : ℕ) :
    FreeSlotTree p.B 5 :=
  extractFreeTreeAt p mem 5 treeIdx

/-- Upper frontier bound for any level `lvl < 6`. -/
theorem level_bound_of_valid {p : FreeTreeParams} {frontier lvl : ℕ}
    (hv : p.Valid frontier) (hlvl : lvl < 6) :
    p.frp.base + p.offTree + (lvl + 1) * p.regWords ≤ frontier := by
  have h2 := hv.tree_in_bounds
  stride_omega

/-- Strict upper bound `nodeIdx * p.B + off < (p.maxNodeIdx + 1) * p.B`. -/
theorem node_bit_lt_total {p : FreeTreeParams} {nodeIdx off : ℕ}
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    nodeIdx * p.B + off < (p.maxNodeIdx + 1) * p.B :=
  (Nat.add_lt_add_left hoff _).trans_le ((Nat.add_one_mul nodeIdx p.B).symm.trans_le hbd)

private theorem memBit_idx_in_level {p : FreeTreeParams} {frontier h nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    p.frp.base + p.offTree + h * p.regWords + (nodeIdx * p.B + off) / p.frp.w <
      p.frp.base + p.offTree + (h + 1) * p.regWords := by
  have := Nat.div_le_div_right (c := p.frp.w) (node_bit_lt_total hbd hoff).le
  have := hv.regWords_ge
  rw [Nat.succ_mul]
  omega

/-- Any in-bounds node bit word address lies in `p.levelRegion h`. -/
theorem mem_level_of_in_bounds {p : FreeTreeParams} {frontier h nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    p.frp.base + p.offTree + h * p.regWords + (nodeIdx * p.B + off) / p.frp.w ∈
      p.levelRegion h :=
  ⟨Nat.le_add_right _ _, memBit_idx_in_level hv hbd hoff⟩

private theorem levelRegion_subset_treeRegion (p : FreeTreeParams) {lvl : ℕ} (hlvl : lvl < 6) :
    p.levelRegion lvl ⊆ p.treeRegion := fun addr ha => by
  simp only [FreeTreeParams.levelRegion, FreeTreeParams.treeRegion, Set.mem_Ico] at ha ⊢
  exact ⟨by omega, by stride_omega⟩

private theorem mul_B_le_of_mul_pow_le {p : FreeTreeParams} {h nd : ℕ} (hB : 0 < p.B)
    (hbd : (nd + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
    (nd + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B :=
  (Nat.le_mul_of_pos_right _ (Nat.one_le_pow h p.B hB)).trans
    (by rwa [Nat.mul_assoc, ← Nat.pow_succ'])

/-- Child subtree node index bound inherited from a parent node bound. -/
theorem child_bd_le {p : FreeTreeParams} {h nd : ℕ} (i : Fin p.B)
    (hnd : (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    (nd * p.B + i.val + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B := by
  have hi : nd * p.B + i.val + 1 ≤ (nd + 1) * p.B := by
    rw [Nat.add_one_mul]
    omega
  exact (Nat.mul_le_mul_right _ hi).trans (by rwa [Nat.mul_assoc, ← Nat.pow_succ'])

/-- `extractFreeTreeAt` depends only on words inside levels `0 .. h`. -/
theorem extractFreeTreeAt_congr_levels {p : FreeTreeParams} {frontier : ℕ}
    (hv : p.Valid frontier) {m₁ m₂ : ℕ → ℕ} :
    ∀ {h nodeIdx : ℕ}, h < 6 → (∀ l ≤ h, ∀ a ∈ p.levelRegion l, m₁ a = m₂ a) →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx
  | 0, nodeIdx, _, heq, hbd => by
    refine congrArg FreeSlotTree.leaf (funext fun i => ?_)
    have heqi := heq 0 le_rfl _ (mem_level_of_in_bounds hv (h := 0) (Nat.pow_one p.B ▸ hbd) i.isLt)
    simp only [Nat.zero_mul, Nat.add_zero] at heqi
    simp only [memBit, heqi]
  | h + 1, nodeIdx, hh, heq, hbd => by
    have hnode := mul_B_le_of_mul_pow_le hv.B_pos hbd
    refine congrArg₂ (FreeSlotTree.node h) (funext fun i => ?_) (funext fun i =>
      extractFreeTreeAt_congr_levels hv (by omega) (fun l hl => heq l (by omega))
        (child_bd_le i hbd))
    simp only [memBit, heq (h + 1) le_rfl _ (mem_level_of_in_bounds hv hnode i.isLt)]

/-- `extractFreeTreeAt` depends only on words inside `p.treeRegion`. -/
theorem extractFreeTreeAt_congr {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier)
    {m₁ m₂ : ℕ → ℕ} (heq : ∀ a ∈ p.treeRegion, m₁ a = m₂ a) :
    ∀ {h nodeIdx : ℕ}, h < 6 →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx :=
  fun hh hbd => extractFreeTreeAt_congr_levels hv hh
    (fun _ hl a ha => heq a (levelRegion_subset_treeRegion p (by omega) ha)) hbd

/-- `extractFreeTree` depends only on words inside `p.treeRegion`. -/
theorem extractFreeTree_congr {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier)
    {m₁ m₂ : ℕ → ℕ} {treeIdx : ℕ}
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (heq : ∀ a ∈ p.treeRegion, m₁ a = m₂ a) :
    extractFreeTree p m₁ treeIdx = extractFreeTree p m₂ treeIdx :=
  extractFreeTreeAt_congr hv heq (by decide) htree

/-- Leaf occupancy equivalence for `extractFreeTreeAt`. -/
theorem isFree_extractFreeTreeAt (p : FreeTreeParams) (hB : 0 < p.B) (mem : ℕ → ℕ) :
    ∀ (h nodeIdx idx : ℕ),
      (extractFreeTreeAt p mem h nodeIdx).isFree idx =
        (decide (idx < p.B ^ (h + 1)) &&
          !memBit (p.frp.base + p.offTree) p.frp.w mem (nodeIdx * p.B ^ (h + 1) + idx))
  | 0, nodeIdx, idx => by
    simp only [extractFreeTreeAt, FreeSlotTree.isFree]
    split_ifs with hlt <;> simp [hlt]
  | h + 1, nodeIdx, idx => by
    have hpow : 0 < p.B ^ (h + 1) := Nat.pow_pos hB
    have hlt_iff : idx / p.B ^ (h + 1) < p.B ↔ idx < p.B ^ (h + 2) := by
      rw [Nat.pow_succ p.B (h + 1), Nat.mul_comm, Nat.div_lt_iff_lt_mul hpow]
    simp only [extractFreeTreeAt, FreeSlotTree.isFree, hpow.ne', ↓reduceIte]
    split_ifs with hc
    · rw [isFree_extractFreeTreeAt p hB mem h _ (idx % p.B ^ (h + 1))]
      simp only [hlt_iff.mp hc, Nat.mod_lt _ hpow, decide_true, Bool.true_and]
      congr 2
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc,
        Nat.mul_comm (idx / _), Nat.div_add_mod]
    · simp [mt hlt_iff.mpr hc]

/-- Leaf occupancy equivalence for `extractFreeTree`. -/
theorem isFree_extractFreeTree {p : FreeTreeParams} (hB : 0 < p.B) (mem : ℕ → ℕ)
    (treeIdx slot : ℕ) :
    (extractFreeTree p mem treeIdx).isFree slot =
      (decide (slot < p.B ^ 6) &&
        !memBit (p.frp.base + p.offTree) p.frp.w mem (treeIdx * p.B ^ 6 + slot)) :=
  isFree_extractFreeTreeAt p hB mem 5 treeIdx slot

/-- Zeroed `p.treeRegion` yields valid, completely free `extractFreeTreeAt` subtrees. -/
theorem valid_extractFreeTreeAt_of_zero {p : FreeTreeParams} (hB : 0 < p.B)
    {mem : ℕ → ℕ} (hz : ∀ a ∈ p.treeRegion, mem a = 0) {frontier : ℕ} (hv : p.Valid frontier) :
    ∀ {h nodeIdx : ℕ}, h < 6 →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      (extractFreeTreeAt p mem h nodeIdx).Valid ∧
        (extractFreeTreeAt p mem h nodeIdx).hasFree = true
  | 0, nodeIdx, hh, hbd => by
    have hmem := levelRegion_subset_treeRegion p hh
      (mem_level_of_in_bounds hv (h := 0) (Nat.pow_one p.B ▸ hbd) hB)
    simp only [Nat.zero_mul, Nat.add_zero] at hmem
    exact ⟨trivial, List.any_eq_true.mpr ⟨true, List.mem_ofFn.mpr ⟨⟨0, hB⟩, by
      simp [memBit, hz _ hmem]⟩, rfl⟩⟩
  | h + 1, nodeIdx, hh, hbd => by
    have hch := fun i : Fin p.B =>
      valid_extractFreeTreeAt_of_zero hB hz hv (by omega) (child_bd_le i hbd)
    have hall (i : Fin p.B) : !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords)
        p.frp.w mem (nodeIdx * p.B + i.val) = true := by
      have hmem := levelRegion_subset_treeRegion p hh
        (mem_level_of_in_bounds hv (mul_B_le_of_mul_pow_le hB hbd) i.isLt)
      simp [memBit, hz _ hmem]
    exact ⟨⟨fun i => (hch i).1, fun i => (hall i).trans (hch i).2.symm⟩,
      List.any_eq_true.mpr ⟨true, List.mem_ofFn.mpr ⟨⟨0, hB⟩, hall ⟨0, hB⟩⟩, rfl⟩⟩

/-- Zeroed `p.treeRegion` yields a valid, completely free `extractFreeTree p mem treeIdx`. -/
theorem valid_extractFreeTree_of_zero {p : FreeTreeParams} {mem : ℕ → ℕ} {frontier treeIdx : ℕ}
    (hv : p.Valid frontier) (hz : ∀ a ∈ p.treeRegion, mem a = 0)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) :
    (extractFreeTree p mem treeIdx).Valid ∧ (extractFreeTree p mem treeIdx).hasFree = true :=
  valid_extractFreeTreeAt_of_zero hv.B_pos hz hv (by decide) htree

/-! ## Section 2: Least `0`-Bit Chunk Scan (`nodeFirstZeroProg`) and Shared Tree Helpers -/

/-- Single chunk-scan step for `nodeFirstZeroProg`. -/
@[expose] def nodeFirstZeroStepProg (d : ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let (((p, lvl), nodeIdx), (c, best)) := d
  let _ ← Memory.read p.frp.base
  if c < p.nodeChunks then
    if best < p.B then
      pure (c + 1, best)
    else if lvl < 6 then
      if nodeIdx ≤ p.maxNodeIdx then
        let bitOff ← pure (c * p.frp.b)
        if bitOff < p.B then
          let rem ← pure (p.B - bitOff)
          let len ← pure (if p.frp.b ≤ rem then p.frp.b else rem)
          let regBase ← pure (p.frp.base + p.offTree + lvl * p.regWords)
          let bitIdx ← pure (nodeIdx * p.B + bitOff)
          let slice ← readBitSliceGenProg
            ((regBase, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (len, p.frp.w))
          let pos ← lookupFirstZeroSliceProg (p.frp, (slice, len))
          if pos < len then
            pure (c + 1, bitOff + pos)
          else
            pure (c + 1, best)
        else pure (c + 1, best)
      else pure (c + 1, best)
    else pure (c + 1, best)
  else pure (c, best)

private theorem one_le_memoryCost_nodeFirstZeroStep (d : ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (nodeFirstZeroStepProg d) s :=
  one_le_memoryCost_liftBind _ _ s

/-- Core Word-RAM word/width arithmetic facts implied by `FreeTreeParams.Valid`. -/
theorem valid_arith {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier) :
    0 < p.frp.w ∧ p.frp.base < frontier ∧ p.frp.b ≤ p.frp.w ∧
      p.B < 2 ^ p.frp.w ∧ p.maxNodeIdx + 1 < 2 ^ p.frp.w ∧
      p.nodeChunks < 2 ^ p.frp.w := by
  have h2b := hv.frp_valid.two_le_b
  have h4b := hv.frp_valid.four_b_lt_w
  have hp := hv.frp_valid.pop_in_bounds
  have hdiv_pos : 0 < packedWords p.frp.powB p.frp.b p.frp.w := by simp [packedWords]
  exact ⟨by omega, by omega, by omega,
    (Nat.pow_one p.B ▸ Nat.pow_le_pow_right hv.B_pos (by decide : 1 ≤ 6)).trans_lt hv.B6_lt,
    (Nat.le_mul_of_pos_right _ hv.B_pos).trans_lt hv.maxNode_fit,
    (Nat.le_mul_of_pos_right _ (by omega : 0 < p.frp.b)).trans_lt hv.chunks_fit⟩

/-- `ReadBitSlicePre` validity for reading or writing a node bit slice `(nodeIdx * p.B + bitOff,
len)` at level `lvl`. -/
theorem nodeReadBitSlicePre {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx bitOff len : ℕ} (hv : p.Valid s.frontier) (hlvl : lvl < 6)
    (hnd : nodeIdx ≤ p.maxNodeIdx) (hbo : bitOff < p.B) (hlen : len ≤ p.frp.b) :
    ReadBitSlicePre p.frp.w
      ((p.frp.base + p.offTree + lvl * p.regWords,
        ((nodeIdx * p.B + bitOff) / p.frp.w, (nodeIdx * p.B + bitOff) % p.frp.w)),
       (len, p.frp.w)) s := by
  have ha := valid_arith hv
  have hlt_lt := node_bit_lt_total (Nat.mul_le_mul_right p.B (Nat.add_le_add_right hnd 1)) hbo
  have hdiv2 := (Nat.add_le_add_right (Nat.div_le_div_right (c := p.frp.w) hlt_lt.le) 2).trans
    hv.regWords_ge
  have hlt := level_bound_of_valid hv hlvl
  rw [Nat.succ_mul] at hlt
  exact ⟨ha.1, rfl, hlen.trans ha.2.2.1, Nat.mod_lt _ ha.1, by omega⟩

private theorem firstZeroSliceEntry_eq_find? (b len x : ℕ) :
    firstZeroSliceEntry b len x = ((List.range len).find? (fun j => !x.testBit j)).getD b := by
  have hfn : (fun i : Fin len => !((BitString.equivFin len).symm
      ⟨x % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos len)⟩ i)) =
      (fun i : Fin len => !x.testBit i.val) :=
    funext fun i => by simp [BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow, i.isLt]
  simp only [firstZeroSliceEntry, FourRussians.select0, ← List.head?_eq_getElem?,
    BitString.positions, hfn, List.head?_filter, ← List.map_coe_finRange_eq_range, List.find?_map]
  rfl

private theorem firstZeroSliceEntry_le {b len x : ℕ} (hlen : len ≤ b) :
    firstZeroSliceEntry b len x ≤ b :=
  (firstZeroSliceEntry_eq_select1 hlen).trans_le (select1Entry_le b _ 0)

private theorem clientResult_lookupFirstZero_le {p : FRTablesParams} {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    (Memory.spec 0).clientResult s (lookupFirstZeroSliceProg (p, (x, len))) ≤ p.b := by
  have hfz := framedTriple_lookupFirstZeroSlice (x := x) hv hrep hlen
  rw [← clientResult_width p.w, hfz.post.2]
  exact firstZeroSliceEntry_le hlen

private theorem realizesBounded_nodeFirstZeroStep :
    RealizesBounded .exact nodeFirstZeroStepProg
      (appendWords (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
        (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => d.1.1.1.frp.w = w ∧ d.1.1.1.Valid s.frontier ∧
        FRTablesRep d.1.1.1.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_readBitSliceGen, realizesBounded_lookupFirstZeroSlice]
    cases ⟨⟨⟨p, lvl⟩, nodeIdx⟩, c, best⟩
  all_goals
    obtain ⟨rfl, hv, hrep⟩ := h
    have ha := valid_arith hv
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    have h2b := hv.frp_valid.two_le_b
    have h4b := hv.frp_valid.four_b_lt_w
    have h26 : 6 < 2 ^ p.frp.w := (show 6 < p.frp.w by omega).trans Nat.lt_two_pow_self
    try unfold Fits
  all_goals first
    | omega
    | (split_ifs <;> omega)
    | exact (Nat.mul_le_mul_right _ (Nat.le_of_lt ‹c < p.nodeChunks›)).trans_lt hv.chunks_fit
    | (have := hv.tree_in_bounds
       stride_omega)
    | exact (node_bit_lt_total (Nat.mul_le_mul_right p.B
        (Nat.add_le_add_right (by omega) 1)) ‹c * p.frp.b < p.B›).trans hv.maxNode_fit
    | exact nodeReadBitSlicePre hv ‹_› (by omega) ‹_› (by split_ifs <;> omega)
    | (rw [clientState_readBitSliceGenProg]
       exact hv.frp_valid)
    | (rw [clientState_readBitSliceGenProg]
       have hmul : c * p.frp.b + p.frp.b ≤ p.nodeChunks * p.frp.b := by stride_omega
       exact ((Nat.add_le_add_left
         (clientResult_lookupFirstZero_le hv.frp_valid hrep (by split_ifs <;> omega)) _).trans
         hmul).trans_lt hv.chunks_fit)

/-- Bounded `iterate` loop wrapper for `nodeFirstZeroStepProg`. -/
@[expose] def nodeFirstZeroIterProg :
    (((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d, st), fuel) => iterate nodeFirstZeroStepProg d fuel st

/-- Loop-body safety predicate for `nodeFirstZeroStepProg`. -/
@[expose] def NodeFirstZeroSafe (w : ℕ) :
    ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((p, _), _), _), s => p.frp.w = w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem

private theorem realizesBounded_nodeFirstZeroIter :
    RealizesBounded .exact nodeFirstZeroIterProg
      (appendWords (appendWords (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
    (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_nodeFirstZeroStep one_le_memoryCost_nodeFirstZeroStep

/-- Scan up to `p.nodeChunks` chunks of width `p.frp.b` to find the least `0` bit in node
`nodeIdx` at level `lvl`, returning `p.B` if none is `0`. -/
@[expose] def nodeFirstZeroProg : (FreeTreeParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, lvl), nodeIdx) => do
    let res ← nodeFirstZeroIterProg ((((p, lvl), nodeIdx), (0, p.B)), p.nodeChunks)
    pure res.2

/-- Frontier-bounded `RealizesBounded .exact` certificate for `nodeFirstZeroProg`. -/
theorem realizesBounded_nodeFirstZero :
    RealizesBounded .exact nodeFirstZeroProg
      (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w ((p, lvl), nodeIdx) s =>
        iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe
          w ((p, lvl), nodeIdx) p.nodeChunks (0, p.B) s ∧
        p.frp.w = w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_nodeFirstZeroIter]
  rcases d with ⟨⟨p, lvl⟩, nodeIdx⟩
  obtain ⟨hsafe, hwEq, _⟩ := h
  subst hwEq
  exact hsafe

/-- Pure least `0`-bit index in `[0, min lim p.B)` of node `nodeIdx` at level `lvl`
(`p.B` if none). -/
@[expose] def firstZeroNodePure (p : FreeTreeParams) (lvl nodeIdx lim : ℕ) (mem : ℕ → ℕ) : ℕ :=
  match (List.range (min lim p.B)).find?
      (fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i)) with
  | some j => j
  | none => p.B

private theorem find?_range_add {len a : ℕ} (pred : ℕ → Bool) :
    (List.range (a + len)).find? pred =
      ((List.range a).find? pred).or
        (((List.range len).find? (fun j => pred (a + j))).map (a + ·)) := by
  rw [List.range_add, List.find?_append, List.find?_map]
  rfl

private theorem firstZeroNodePure_step {p : FreeTreeParams} {lvl nodeIdx c : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < p.frp.w) (hbw : p.frp.b ≤ p.frp.w) (hc : c * p.frp.b < p.B) :
    let rem := p.B - c * p.frp.b
    let len := min p.frp.b rem
    let slice := readBitSlice (p.frp.base + p.offTree + lvl * p.regWords)
      ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
      len p.frp.w mem
    firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) mem =
      if firstZeroNodePure p lvl nodeIdx (c * p.frp.b) mem < p.B then
        firstZeroNodePure p lvl nodeIdx (c * p.frp.b) mem
      else
        let pos := firstZeroSliceEntry p.frp.b len slice
        if pos < len then c * p.frp.b + pos else p.B := by
  intro rem len slice
  have hmin1 : min (c * p.frp.b) p.B = c * p.frp.b := Nat.min_eq_left hc.le
  have hmin2 : min ((c + 1) * p.frp.b) p.B = c * p.frp.b + len := by
    rw [Nat.succ_mul]
    dsimp only [len, rem]
    omega
  set pred := fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
    (nodeIdx * p.B + i)
  have hslice_eq : (List.range len).find? (fun j => !slice.testBit j) =
      (List.range len).find? (fun j => pred (c * p.frp.b + j)) := by
    refine List.find?_congr rfl fun j hj => ?_
    have hdiv : ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) * p.frp.w +
        (nodeIdx * p.B + c * p.frp.b) % p.frp.w + j = nodeIdx * p.B + (c * p.frp.b + j) := by
      stride_omega
    dsimp only [slice, pred, memBit]
    rw [BitPackedArray.testBit_readBitSlice (Nat.mod_lt _ hw)
      ((Nat.min_le_left _ _).trans hbw) mem (List.mem_range.mp hj), hdiv]
  simp only [firstZeroNodePure, firstZeroSliceEntry_eq_find?, hmin1, hmin2, find?_range_add,
    hslice_eq]
  cases hf1 : (List.range (c * p.frp.b)).find? pred with
  | some j =>
    have hj := (List.mem_range.mp (List.mem_of_find?_eq_some hf1)).trans hc
    simp [hj]
  | none =>
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.none_or]
    cases hf2 : (List.range len).find? (fun j => pred (c * p.frp.b + j)) with
    | none =>
      have := Nat.min_le_left p.frp.b rem
      simp [show ¬(p.frp.b < len) by omega]
    | some j => simp [List.mem_range.mp (List.mem_of_find?_eq_some hf2)]

private theorem firstZeroNodePure_le_B {p : FreeTreeParams} {lvl nodeIdx k : ℕ} {mem : ℕ → ℕ} :
    firstZeroNodePure p lvl nodeIdx k mem ≤ p.B := by
  unfold firstZeroNodePure
  cases h : (List.range (min k p.B)).find? _ with
  | none => exact le_rfl
  | some j =>
    exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le.trans (Nat.min_le_right _ _)

private theorem nodeFirstZeroStep_pos_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx c best : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) (hc : c < p.nodeChunks)
    (hcB : c * p.frp.b < p.B) (hbest : ¬best < p.B)
    (hst2 : best = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem) :
    Memory.FramedTriple p.frp.w s
        (nodeFirstZeroStepProg (((p, lvl), nodeIdx), (c, best))) 5 ∅ fun st' u =>
      u = s ∧ st'.1 = c + 1 ∧
        st'.2 = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
  have hft_arith := valid_arith hv
  have hbase_lt : p.frp.base < s.frontier := hft_arith.2.1
  have hst_eq := firstZeroNodePure_step (lvl := lvl) (nodeIdx := nodeIdx) (mem := s.mem)
    hft_arith.1 hft_arith.2.2.1 hcB
  have hb_not_lt : ¬firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem < p.B := hst2 ▸ hbest
  have hbe : best = p.B :=
    Nat.le_antisymm (hst2 ▸ firstZeroNodePure_le_B) (Nat.le_of_not_lt hbest)
  let len := min p.frp.b (p.B - c * p.frp.b)
  let slice := readBitSlice (p.frp.base + p.offTree + lvl * p.regWords)
    ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
    len p.frp.w s.mem
  have hlen_le : len ≤ p.frp.b := Nat.min_le_left _ _
  have hps := (framedTriple_readBitSliceGen (w := p.frp.w)
    (nodeReadBitSlicePre hv hlvl hnd hcB hlen_le).2.2.2.2).mono
    (Q' := fun res u => res = slice ∧ u = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hfz := (framedTriple_lookupFirstZeroSlice hv.frp_valid hrep hlen_le (x := slice)).mono
    (Q' := fun res u => res = firstZeroSliceEntry p.frp.b len slice ∧ u = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hlen_min :
      (if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b) = len := by
    split_ifs <;> omega
  unfold nodeFirstZeroStepProg
  framed_triple [hc, hbest, hlvl, hnd, hcB, hlen_min, pure_bind]
  all_goals
    rw [hst_eq]
    simp only [hb_not_lt, ↓reduceIte]
    grind

private theorem nodeFirstZeroStep_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx c best : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) (hc : c < p.nodeChunks)
    (hst2 : best = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem) :
    Memory.FramedTriple p.frp.w s
        (nodeFirstZeroStepProg (((p, lvl), nodeIdx), (c, best))) 5 ∅ fun st' u =>
      u = s ∧ st'.1 = c + 1 ∧
        st'.2 = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
  have hft_arith := valid_arith hv
  have hbase_lt : p.frp.base < s.frontier := hft_arith.2.1
  by_cases hcB : c * p.frp.b < p.B
  · by_cases hbest : best < p.B
    · have hst_eq := firstZeroNodePure_step (lvl := lvl) (nodeIdx := nodeIdx) (mem := s.mem)
        hft_arith.1 hft_arith.2.2.1 hcB
      unfold nodeFirstZeroStepProg
      framed_triple [hc, hbest]
      refine ⟨rfl, rfl, ?_⟩
      simp only [hst2, hst_eq, hst2 ▸ hbest, ↓reduceIte]
    · exact nodeFirstZeroStep_pos_framedTriple hv hrep hlvl hnd hc hcB hbest hst2
  · have hge : best = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
      simp only [hst2, firstZeroNodePure, Nat.succ_mul,
        Nat.min_eq_right ((Nat.le_of_not_lt hcB).trans (Nat.le_add_right _ _)),
        Nat.min_eq_right (Nat.le_of_not_lt hcB)]
    unfold nodeFirstZeroStepProg
    framed_triple [hc, hlvl, hnd, hcB, pure_bind]

/-- `Memory.FramedTriple` and `iterationSafe` specification for `nodeFirstZeroProg`. -/
theorem nodeFirstZero_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) :
    (iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe
        p.frp.w ((p, lvl), nodeIdx) p.nodeChunks (0, p.B) s ∧
      p.frp.w = p.frp.w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem) ∧
      Memory.FramedTriple p.frp.w s (nodeFirstZeroProg ((p, lvl), nodeIdx))
        (5 * p.nodeChunks) ∅ fun res t =>
          t = s ∧ res = firstZeroNodePure p lvl nodeIdx p.B s.mem := by
  have hit := Memory.FramedTriple.iterate (w := p.frp.w) (S := ∅) (c := 5)
    (body := nodeFirstZeroStepProg) (safe := NodeFirstZeroSafe) (d := ((p, lvl), nodeIdx))
    (n := p.nodeChunks) (a₀ := (0, p.B))
    (Q := fun (st : ℕ × ℕ) (t : Memory.State) =>
      t = s ∧ st.2 = firstZeroNodePure p lvl nodeIdx p.B s.mem)
    (fun (c : ℕ) (st : ℕ × ℕ) (t : Memory.State) =>
      t = s ∧ st.1 = c ∧ st.2 = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem)
    ⟨rfl, rfl, by simp [firstZeroNodePure]⟩
    (by
      rintro c hc ⟨c', best⟩ t ⟨rfl, rfl, hst2⟩ _
      exact ⟨⟨rfl, hv, hrep⟩, nodeFirstZeroStep_framedTriple hv hrep hlvl hnd hc hst2⟩)
    (fun _ _ ⟨ht, _, hst2⟩ _ => ⟨ht, by
      simp [hst2, firstZeroNodePure, Nat.min_eq_right hv.B_le_chunks]⟩)
  refine ⟨⟨hit.1, rfl, hv, hrep⟩, ?_⟩
  obtain ⟨res, t, -, -, hiter', -, ht, hst2⟩ := hit.2.exists_eq
  unfold nodeFirstZeroProg
  framed_triple

/-- Express `firstZeroNodePure` via `(BitString.positions ...).head?`. -/
theorem firstZeroNodePure_eq_head? {p : FreeTreeParams}
    {lvl nodeIdx : ℕ} {mem : ℕ → ℕ} :
    firstZeroNodePure p lvl nodeIdx p.B mem =
      match (BitString.positions fun i : Fin p.B =>
          !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
            (nodeIdx * p.B + i.val)).head? with
      | some c => c.val
      | none => p.B := by
  simp only [firstZeroNodePure, Nat.min_self, BitString.positions, List.head?_filter,
    ← List.map_coe_finRange_eq_range, List.find?_map, Function.comp_def]
  cases (List.finRange p.B).find? _ <;> rfl

/-- Zero-cost `Memory.Prog` computing `b ^ k`. -/
@[expose] def powLitProg : ℕ → ℕ → Memory.Prog ℕ
  | 0, _ => pure 1
  | k + 1, b => do
    let p ← powLitProg k b
    pure (p * b)

/-- `Memory.FramedTriple` specification for `powLitProg`. -/
theorem powLitProg_framedTriple (w : ℕ) (k b : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (powLitProg k b) 0 ∅ fun res t => t = s ∧ res = b ^ k := by
  induction k with
  | zero => exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ k ih =>
    have ih' := ih.mono (Q' := fun res t => res = b ^ k ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    dsimp only [powLitProg]
    framed_triple

/-- `RealizesBounded .exact` certificate for `powLitProg k`. -/
theorem realizesBounded_powLit : ∀ k : ℕ,
    RealizesBounded .exact (powLitProg k) wordWords (WordEncoding.encode (α := ℕ))
      (fun w b _ => 0 < w ∧ b ^ k < 2 ^ w) (fun _ _ => 0)
  | 0 => by
    rw [show powLitProg 0 = fun _ => pure 1 from rfl]
    realize
    exact Nat.one_lt_two_pow h.1.ne'
  | k + 1 => by
    have ih := realizesBounded_powLit k
    rw [show powLitProg (k + 1) = fun b => (do let p ← powLitProg k b; pure (p * b)) from rfl]
    realize [ih]
    all_goals obtain ⟨hw0, hb0⟩ := h
    all_goals first
      | exact hw0
      | (rw [← clientResult_width w, (powLitProg_framedTriple w k d s).post.2]
         exact hb0)
      | (rcases eq_or_ne d 0 with rfl | hd0
         · by_cases hk0 : k = 0 <;> simp [hk0, Nat.one_lt_two_pow hw0.ne']
         · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd0)).trans_lt
             (Nat.pow_succ d k ▸ hb0))

/-- `powLitProg` leaves memory unchanged. -/
theorem powLit_clientState_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (powLitProg k base) = s := by
  rw [← clientState_width w]
  exact (powLitProg_framedTriple w k base s).post.1

/-- `powLitProg` computes `base ^ k`. -/
theorem powLit_clientResult_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (powLitProg k base) = base ^ k := by
  rw [← clientResult_width w]
  exact (powLitProg_framedTriple w k base s).post.2

/-- Root node index `nodeIdx` stays at most `p.maxNodeIdx`. -/
theorem node_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx : ℕ} (hB : 0 < p.B)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
    nodeIdx ≤ p.maxNodeIdx := by
  have := Nat.le_of_mul_le_mul_right (mul_B_le_of_mul_pow_le hB hbd) hB
  omega

/-- Child node index `nodeIdx * p.B + c` stays at most `p.maxNodeIdx`. -/
theorem child_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx c : ℕ}
    (hB : 0 < p.B) (hc : c < p.B)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    nodeIdx * p.B + c ≤ p.maxNodeIdx :=
  node_le_maxNodeIdx hB (child_bd_le ⟨c, hc⟩ hbd)

/-- Word-fit bounds `p.B ^ (k + 1) < 2 ^ p.frp.w`, `p.B ^ (k + 2) < 2 ^ p.frp.w`, and
`6 < 2 ^ p.frp.w` for `k + 1 < 6`. -/
theorem freeTreeAt_w_bounds {p : FreeTreeParams} {frontier k : ℕ}
    (hv : p.Valid frontier) (hk : k + 1 < 6) :
    p.B ^ (k + 1) < 2 ^ p.frp.w ∧ p.B ^ (k + 2) < 2 ^ p.frp.w ∧ 6 < 2 ^ p.frp.w := by
  have := hv.frp_valid.four_b_lt_w
  have := hv.frp_valid.two_le_b
  exact ⟨(Nat.pow_le_pow_right hv.B_pos (by omega : k + 1 ≤ 6)).trans_lt hv.B6_lt,
    (Nat.pow_le_pow_right hv.B_pos (by omega : k + 2 ≤ 6)).trans_lt hv.B6_lt,
    (show 6 < p.frp.w by omega).trans Nat.lt_two_pow_self⟩

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
