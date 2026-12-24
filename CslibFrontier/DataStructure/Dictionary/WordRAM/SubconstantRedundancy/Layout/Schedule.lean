/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Params
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.Env
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pre-Forest Bitstream Schedule, Word-Fit Bounds, and Subtree Budgets

Intermediate Word-RAM layout module toward `#5349` ([LiLiangYuZhou2024, Section 5]), consumed by
`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds`:

1. **Unconditional universe-gap and width bounds**: proves `validRegime_poly_mul_n_le_univ`
   (`16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10 ≤ U`), `canonical_idBits_le_mul_log`, and
   `routerRightUniv_le_paddedUniv`.
2. **Contiguous pre-forest bitstream prefix (`forestBitOffOf`)**: aligns
   `canonicalMinimapEnv` (`LeafMinimap.MinimapEnv`), `canonicalMinimapReplaceLayout`
   (`LeafMinimapReplace.MinimapReplaceLayout`), and `canonicalMinimapBaseSubEnv`
   (`MinimapInit.BaseSubtables`) with per-level descriptors, hash seeds, waiting lists,
   level-3 subtree metadata, leaf spillover headers, and pre-forest rehashing and path workspace up
   to `forestBitOffOf` (bounded in `Layout.Bounds`, which also verifies that the duplicated
   level-`3+` subtree hash-seed and inner-metadata allocations fit inside the `O(R)` budget;
   excluding the root-forest and `V`-scaled payload/leaf-slot arrays, though `P.valBound` enters
   `leafX` and spillover/header widths).
3. **Leaf-scale and DFS subtree slack bounds**: proves `canonical_leaf_scale_bounds`,
   `canonical_sub3TotalBits_add_idBits3_le` (`sub3TotalBits + idBits 3 ≤ Nat.log 2 n / 4`),
   `sum_levelSeedSliceBits_eq`, and `sub3_region_decomp`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.canonicalMinimapEnv`,
  `canonicalMinimapReplaceLayout`, `canonicalMinimapBaseSubEnv`, `descBaseOffOf`,
  `forestBitOffOf`: pre-forest minimap, metadata, shared-table, and workspace bitstream schedule
  (validity and `O(R)` / `< U` bounds proved in `Layout.Bounds`).

## Main results

* `Layout.validRegime_poly_mul_n_le_univ`, `canonical_idBits_le_mul_log`,
  `routerRightUniv_le_paddedUniv`: polynomial universe-gap and per-level width/universe bounds.
* `workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf`: strict bound placing the staged minimap
  header scratch slot below `forestBitOffOf` for every `TreeSchedule`.
* `canonical_leaf_scale_bounds`, `canonical_sub3TotalBits_add_idBits3_le`: leaf-scale and level-3
  DFS bit-budget bounds.

## Implementation notes

* `sum_levelSeedSliceBits_eq` and `sub3_region_decomp` provide structural region decompositions
  consumed by `Layout.Bounds`.
* `schemeElemBitsOf P` is set to `P.idBits P.depth + 1` to match `MinimapScanEnv.schemeEndBit`
  definitionally (`n_leaf ≤ 2 ^ idBits depth` ensures every permutation element `< U_leaf + n_leaf`
  fits in `idBits depth + 1` bits).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Probability
open Finset
open scoped BigOperators

/-! ## Section 1: `ValidRegime` Universe-Gap and Width Bounds -/

/-- Across `ValidRegime`, the polynomial universe gap `n ^ (1 + p_min / q_min) ≤ U` dominates
`16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10`. -/
theorem validRegime_poly_mul_n_le_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10 ≤ U := by
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have hpoly : 2560000 * (max q_min 1 + p_max + 4) ^ 4 ≤ L := h.poly_le_log
  have hbase_p : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  set u := Nat.log 2 L
  have hu300 : 300 ≤ u := h.three_hundred_le_log_log
  have hu_pow : 2 ^ u ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_u : L < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hu1_sq_le_L : (u + 1) ^ 2 ≤ L := by
    have hm_ge : 150 ≤ u / 2 := by omega
    have hsq : (u / 2) ^ 2 ≤ 2 ^ (u / 2) := Nat.sq_le_two_pow (by omega)
    have hlin : u + 1 ≤ (u / 2) ^ 2 := by
      have : 4 * (u / 2) ≤ (u / 2) * (u / 2) := Nat.mul_le_mul_right _ (by omega)
      rw [← sq] at this
      omega
    have := hlin.trans hsq
    nat_log
  set D := 11 * q_min
  have hD_sq_le_L : D ^ 2 ≤ L := by
    have hqm2 : q_min ^ 2 ≤ (max q_min 1 + p_max + 4) ^ 2 :=
      Nat.pow_le_pow_left ((le_max_left q_min 1).trans (by omega)) 2
    have hp2_4 : (max q_min 1 + p_max + 4) ^ 2 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have h121 : D ^ 2 = 121 * q_min ^ 2 := by
      dsimp only [D]
      ring
    nlinarith
  have hDu_le_L : D * (u + 1) ≤ L :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      ((Nat.mul_pow D (u + 1) 2).symm ▸ (sq L).symm ▸ Nat.mul_le_mul hD_sq_le_L hu1_sq_le_L)
  have hLD_le_n : L ^ D ≤ n := by
    have : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    nat_log
  have h16_le_L : 16 * (p_max + 2) ≤ L := by omega
  have hbase_L11 : 16 * (p_max + 2) * L ^ 10 ≤ L ^ 11 :=
    (Nat.mul_le_mul_right _ h16_le_L).trans_eq (pow_succ' L 10).symm
  have hpow_q : (16 * (p_max + 2) * n * L ^ 10) ^ q_min ≤ U ^ q_min := by
    calc (16 * (p_max + 2) * n * L ^ 10) ^ q_min
        = (16 * (p_max + 2) * L ^ 10) ^ q_min * n ^ q_min := by
          rw [show 16 * (p_max + 2) * n * L ^ 10 = (16 * (p_max + 2) * L ^ 10) * n by ring,
            Nat.mul_pow]
      _ ≤ (L ^ 11) ^ q_min * n ^ q_min :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_L11 q_min)
      _ = L ^ D * n ^ q_min := by rw [← Nat.pow_mul]
      _ ≤ n * n ^ q_min := Nat.mul_le_mul_right _ hLD_le_n
      _ = n ^ (q_min + 1) := (pow_succ' n q_min).symm
      _ ≤ U ^ q_min := h.n_pow_succ_le_univ_pow
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt h.q_min_pos)).mp hpow_q

/-- Level-`ℓ` ID bit width is at most `8 * Nat.log 2 n` (`O(log n)`) across `ValidRegime`. -/
theorem canonical_idBits_le_mul_log {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits ℓ ≤ 8 * Nat.log 2 n := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have hL4 : 4 ≤ L := h.four_le_log
  have hnf_le_n : P.nFloor ℓ ≤ n :=
    (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans
      ((P.numNodes_mul_nFloor_le_cap hℓ).trans_eq (canonicalSchedule_cap h))
  rw [canonicalSchedule_idBits_eq h ℓ]
  dsimp only [idBits]
  rw [← canonicalSchedule_nFloor_eq h ℓ]
  change 4 * Nat.clog 2 (2 * max (P.nFloor ℓ) 1) ≤ 8 * L
  rw [max_eq_left (P.nFloor_pos ℓ hℓ)]
  have hcl : Nat.clog 2 (2 * P.nFloor ℓ) ≤ L + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    calc 2 * P.nFloor ℓ ≤ 2 * 2 ^ (L + 1) := by omega
      _ = 2 ^ (L + 2) := (pow_succ' 2 _).symm
  calc 4 * Nat.clog 2 (2 * P.nFloor ℓ) ≤ 4 * (L + 2) := Nat.mul_le_mul_left 4 hcl
    _ ≤ 8 * L := by omega

/-- Router right-hand universe fits inside `P.paddedUniv`. -/
theorem routerRightUniv_le_paddedUniv (P : TreeSchedule) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) :
    P.routerRightUniv ℓ ≤ P.paddedUniv := by
  dsimp only [TreeSchedule.routerRightUniv]
  by_cases h0 : ℓ = 0
  · subst h0
    rw [ite_eq_left rfl]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl (Nat.one_le_of_lt P.two_le_depth)
    dsimp only [TreeSchedule.quotUniv] at heq
    calc 2 ^ P.idBits 1 * P.quotOne
        ≤ P.numNodes 1 * (2 ^ P.idBits 1 * P.quotOne) :=
          Nat.le_mul_of_pos_left _ (P.numNodes_pos 1)
      _ = P.paddedUniv := by rw [← Nat.mul_assoc, heq]
  · rw [ite_eq_right h0]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv (by omega : 1 ≤ ℓ) hℓ
    have hpos : 1 ≤ P.numNodes ℓ * P.quotUniv ℓ :=
      Nat.mul_pos (P.numNodes_pos ℓ) (P.quotUniv_pos ℓ)
    calc 2 ^ (P.idBits ℓ - P.branchBits ℓ) ≤ 2 ^ P.idBits ℓ :=
          Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)
      _ ≤ (P.numNodes ℓ * P.quotUniv ℓ) * 2 ^ P.idBits ℓ := Nat.le_mul_of_pos_left _ hpos
      _ = P.numNodes ℓ * 2 ^ P.idBits ℓ * P.quotUniv ℓ := by ring
      _ = P.paddedUniv := heq

/-! ## Section 2: Pre-Forest Bitstream Prefix Schedule -/

/-- Bit width of every `LevelDesc` field (`⌈log₂ P.univ⌉`). -/
@[expose] def descFieldBits (P : TreeSchedule) : ℕ :=
  Nat.clog 2 P.univ

/-- Combined leaf `(quot, val)` universe `Q_depth * V`. -/
@[expose] def leafX (P : TreeSchedule) : ℕ :=
  P.quotUniv P.depth * P.valBound

/-- Leaf ID universe `U_leaf = 2 ^ idBits depth`. -/
@[expose] def leafU (P : TreeSchedule) : ℕ :=
  2 ^ P.idBits P.depth

/-- Leaf capacity `n_leaf = nLow depth`. -/
@[expose] def leafN (P : TreeSchedule) : ℕ :=
  P.nLow P.depth

/-- Leaf subset count `chooseUn = C(U_leaf, n_leaf)`. -/
@[expose] def leafChooseUn (P : TreeSchedule) : ℕ :=
  (leafU P).choose (leafN P)

/-- Leaf subset index bit width `⌈log₂(chooseUn + 1)⌉`. -/
@[expose] def leafSubBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (leafChooseUn P + 1)

/-- Leaf spillover radix `Spillover.spillUniv (leafX P) n_leaf`. -/
@[expose] def leafSpillRadix (P : TreeSchedule) : ℕ :=
  Spillover.spillUniv (leafX P) (leafN P)

/-- Logical `Minimap` header bit width `max 1 ⌈log₂(headerUniv)⌉`. -/
@[expose] def leafHdrBits (P : TreeSchedule) : ℕ :=
  max 1 (Minimap.headerBits (leafU P) (leafN P) (leafX P) (leafN P))

/-- Per-leaf spillover-vector header bit width `max 1 ⌈log₂(spillRadix ^ n_leaf)⌉`. -/
@[expose] def leafSpillHdrBitsOf (P : TreeSchedule) : ℕ :=
  max 1 (Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)))

/-- Slot index bit width `⌈log₂(2 * n_leaf + 2)⌉` for `MinimapEnv`. -/
@[expose] def leafSlotBits (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (2 * leafN P + 2)

/-- `subTab` entry bit width `max 1 ⌈log₂(1 + n_leaf ^ 2)⌉`. -/
@[expose] def leafSubEntryBitsOf (P : TreeSchedule) : ℕ :=
  max 1 (Nat.clog 2 (1 + leafN P * leafN P))

/-- Element bit width `idBits depth + 1` for Fisher–Yates leaf permutations (`MinimapScanEnv`). -/
@[expose] def schemeElemBitsOf (P : TreeSchedule) : ℕ :=
  P.idBits P.depth + 1

/-- Pointer/counter bit width `⌈log₂(cap + 2)⌉`. -/
@[expose] def ptrBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (P.cap + 2)

/-- Sentinel count bit width `⌈log₂(cap + 1)⌉` at offset `0`. -/
@[expose] def sentCountBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (P.cap + 1)

/-- Bit offset of the Fisher–Yates leaf permutation schemes following the sentinel counter
and 1-bit pad-cardinality flag (`sentCountBitsOf P + 1`). -/
@[expose] def schemeBitOffOf (P : TreeSchedule) : ℕ :=
  sentCountBitsOf P + 1

/-- Bit offset of the leaf `Minimap` lookup table following `schemeBitOffOf`. -/
@[expose] def mmTabBitOffOf (P : TreeSchedule) : ℕ :=
  schemeBitOffOf P + leafU P * ((leafU P + leafN P) * schemeElemBitsOf P)

/-- Canonical lookup `MinimapEnv` at `streamBase` and `mmTabBitOffOf P`. -/
@[expose] def canonicalMinimapEnv (P : TreeSchedule) (w streamBase : ℕ) : MinimapEnv :=
  let mbo := mmTabBitOffOf P
  { w := w
    streamBase := streamBase
    uLeaf := leafU P
    nLeaf := leafN P
    spillRadix := leafSpillRadix P
    hdrBits := leafHdrBits P
    subEntryBits := leafSubEntryBitsOf P
    mmTabBitOff := mbo
    subTabOff := mbo + (leafN P + 1) * leafHdrBits P }

/-- Canonical transition and relocation layout `MinimapReplaceLayout` directly following
`canonicalMinimapEnv P 0 0`. -/
@[expose] def canonicalMinimapReplaceLayout (P : TreeSchedule) : MinimapReplaceLayout :=
  let mm := canonicalMinimapEnv P 0 0
  let sbb := leafSubBitsOf P
  let slb := leafSlotBits P
  let tso := mmLookupEndOff mm
  let l₀ : MinimapReplaceLayout := ⟨sbb, slb, tso, 0, 0⟩
  { subBits := sbb
    slotBits := slb
    transSubOff := tso
    transMetaOff := mmTransMetaOff mm l₀
    relocOff := mmRelocOff mm l₀ }

/-- Bit offset of the minimap subset-choice table `chooseTab`. -/
@[expose] def chooseTabOffOf (P : TreeSchedule) : ℕ :=
  mmTablesEndOff (canonicalMinimapEnv P 0 0) (canonicalMinimapReplaceLayout P)

/-- Bit offset of the minimap subset-element table `elemTab`. -/
@[expose] def elemTabOffOf (P : TreeSchedule) : ℕ :=
  chooseTabOffOf P + (leafU P + 1) * (leafN P + 1) * leafSubBitsOf P

/-- Bit offset of the Fisher–Yates active-element scratch table `actTab`. -/
@[expose] def mmActOffOf (P : TreeSchedule) : ℕ :=
  elemTabOffOf P + leafChooseUn P * leafN P * P.idBits P.depth

/-- Bit offset of the minimap slot-decoding scratch buffer. -/
@[expose] def mmBufOffOf (P : TreeSchedule) : ℕ :=
  mmActOffOf P + (leafU P + leafN P)

/-- Base bit offset of the per-level `LevelDesc` records (`0..depth`). -/
@[expose] def descBaseOffOf (P : TreeSchedule) : ℕ :=
  mmBufOffOf P + leafN P * leafSlotBits P

/-- Canonical `MinimapBaseSubEnv` wiring `canonicalMinimapEnv`, `canonicalMinimapReplaceLayout`,
and all shared minimap initialization offsets (`chooseOff`, `elemOff`, `schemeOff`, `actOff`,
`bufOff`). -/
@[expose] def canonicalMinimapBaseSubEnv (P : TreeSchedule) (w streamBase : ℕ) :
    MinimapBaseSubEnv :=
  let ctx : MinimapTablesCtx :=
    ⟨canonicalMinimapEnv P w streamBase, canonicalMinimapReplaceLayout P⟩
  let initEnv : MinimapInitEnv := ⟨ctx, leafChooseUn P, chooseTabOffOf P⟩
  let elemEnv : MinimapElemEnv := ⟨initEnv, P.idBits P.depth, elemTabOffOf P⟩
  let scanEnv : MinimapScanEnv := ⟨elemEnv, schemeBitOffOf P, mmActOffOf P⟩
  ⟨scanEnv, mmBufOffOf P⟩

/-- Bit width of the DFS initialization scratch buffer (nonzero when `3 ≤ P.depth`). -/
@[expose] def dfsScratchBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then sub3TotalBits P (leafSubBitsOf P) else 0

/-- Bit offset of the DFS initialization scratch buffer after the `LevelDesc` table. -/
@[expose] def dfsScratchOffOf (P : TreeSchedule) : ℕ :=
  descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P)

/-- Bit width of the shared level-3 DFS lookup table (nonzero when `3 ≤ P.depth`). -/
@[expose] def dfsTabBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then
    let tagB := Nat.clog 2 (P.cap + P.depth + 2)
    2 ^ (sub3TotalBits P (leafSubBitsOf P) + P.idBits 3) * (tagB + P.idBits 3)
  else 0

/-- Bit offset of the shared level-3 DFS lookup table. -/
@[expose] def dfsTabOffOf (P : TreeSchedule) : ℕ :=
  dfsScratchOffOf P + dfsScratchBitsOf P

/-- Per-level hash-seed slice bit width (`routerSeedBits 0` at `0`, `N_ℓ * nodeHashSeedBits ℓ` for
`1 ≤ ℓ ≤ depth`). -/
@[expose] def levelSeedSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then P.routerSeedBits 0
  else if ℓ ≤ P.depth then P.numNodes ℓ * P.nodeHashSeedBits ℓ
  else 0

/-- For every level `ℓ ≤ P.depth`, `levelSeedSliceBits P ℓ = P.numNodes ℓ * P.nodeHashSeedBits ℓ`.
-/
theorem levelSeedSliceBits_eq (P : TreeSchedule) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    levelSeedSliceBits P ℓ = P.numNodes ℓ * P.nodeHashSeedBits ℓ := by
  dsimp only [levelSeedSliceBits]
  by_cases h0 : ℓ = 0
  · subst h0
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_left rfl, ite_eq_left rfl, P.numNodes_zero, one_mul]
  · rw [ite_eq_right h0, ite_eq_left hℓ]

/-- Base bit offset of the primary per-level hash-seed region. -/
@[expose] def seedRegionOffOf (P : TreeSchedule) : ℕ :=
  dfsTabOffOf P + dfsTabBitsOf P

/-- Base bit offset of the alternate (global-rehash) hash-seed region. -/
@[expose] def altSeedRegionOffOf (P : TreeSchedule) : ℕ :=
  seedRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j

/-- Per-node `WaitListEnv` slice bit width at level `2 ≤ ℓ ≤ depth`. -/
@[expose] def nodeWaitSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  Nat.clog 2 (P.waitCap ℓ + 1) +
    P.waitCap ℓ * (P.idBits ℓ + 4) +
    P.waitCap ℓ * P.idBits (ℓ - 1)

/-- Total waiting-list bit width across all `numNodes ℓ` nodes at level `2 ≤ ℓ ≤ depth`. -/
@[expose] def levelWaitSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if 2 ≤ ℓ ∧ ℓ ≤ P.depth then P.numNodes ℓ * nodeWaitSliceBits P ℓ else 0

/-- Base bit offset of the waiting-list region. -/
@[expose] def waitRegionOffOf (P : TreeSchedule) : ℕ :=
  altSeedRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j

/-- Per-node SWAR `metaWord` bit width `tableCap ℓ * (idBits ℓ + 4)` at `2 ≤ ℓ < depth`. -/
@[expose] def nodeInnerMetaBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  P.tableCap ℓ * (P.idBits ℓ + 4)

/-- Total SWAR `metaWord` bit width across all nodes at inner level `2 ≤ ℓ < depth`. -/
@[expose] def levelInnerMetaSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if 2 ≤ ℓ ∧ ℓ < P.depth then P.numNodes ℓ * nodeInnerMetaBits P ℓ else 0

/-- Base bit offset of the inner-node metadata region. -/
@[expose] def metaRegionOffOf (P : TreeSchedule) : ℕ :=
  waitRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j

/-- Total bit width of the DFS-indexed level-3 subtree metadata region (when `3 ≤ depth`). -/
@[expose] def sub3RegionBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) else 0

/-- Base bit offset of the level-3 subtree metadata region. -/
@[expose] def sub3BaseOffOf (P : TreeSchedule) : ℕ :=
  metaRegionOffOf P + ∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j

/-- Leaf subset-index bit width when `depth < 3` (not folded into `sub3RegionBitsOf`). -/
@[expose] def leafSub2BitsOf (P : TreeSchedule) : ℕ :=
  if P.depth < 3 then P.numNodes P.depth * leafSubBitsOf P else 0

/-- Base bit offset of the depth-`< 3` leaf subset-index slice. -/
@[expose] def leafSub2BaseOffOf (P : TreeSchedule) : ℕ :=
  sub3BaseOffOf P + sub3RegionBitsOf P

/-- Base bit offset of the per-leaf spillover header array. -/
@[expose] def leafSpillHdrBaseOffOf (P : TreeSchedule) : ℕ :=
  leafSub2BaseOffOf P + leafSub2BitsOf P

/-! ### Pre-forest rehashing and path workspace (bounded in `Layout.Bounds`) -/

/-- Maximum item count in any level-1 subtree during subtree/global rehashing. -/
@[expose] def workMaxSubtreeItems (P : TreeSchedule) : ℕ :=
  P.nHigh 1 + 2 * P.delta 1

/-- Maximum radix pass bit width for sorting level-1 subtree IDs. -/
@[expose] def maxRadBitsOf (P : TreeSchedule) : ℕ :=
  (P.idBits 1 + 3) / 4

/-- Seed bit width for the temporary root bridge router using `bridgeStepBits`. -/
@[expose] def bridgeSeedBitsOf (P : TreeSchedule) : ℕ :=
  2 * FeistelPerm.childRouterHalfInd (P.nHigh 0) *
    trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P)

/-- Bit offset of the temporary minimap spillover-header scratch slot. -/
@[expose] def workTmpHdrOffOf (P : TreeSchedule) : ℕ :=
  leafSpillHdrBaseOffOf P + P.numNodes P.depth * leafSpillHdrBitsOf P

/-- Bit offset of the `depth + 1` path descriptor stack in workspace. -/
@[expose] def workPathOffOf (P : TreeSchedule) : ℕ :=
  workTmpHdrOffOf P + leafHdrBits P

/-- Bit offset of the primary radix-sort array for subtree rehashing. -/
@[expose] def workRadixArrOffOf (P : TreeSchedule) : ℕ :=
  workPathOffOf P + (P.depth + 1) * (4 * descFieldBits P)

/-- Bit offset of the auxiliary radix-sort scratch array. -/
@[expose] def workRadixTmpOffOf (P : TreeSchedule) : ℕ :=
  workRadixArrOffOf P + workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P)

/-- Bit offset of the radix-sort histogram count array. -/
@[expose] def workRadixCntOffOf (P : TreeSchedule) : ℕ :=
  workRadixTmpOffOf P + workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P)

/-- Bit offset of the packed subtree-items scratch buffer. -/
@[expose] def workSubtreeItemsOffOf (P : TreeSchedule) : ℕ :=
  workRadixCntOffOf P + 2 ^ maxRadBitsOf P * ptrBitsOf P

/-- Length of the workspace bucket-count array `max N₁ workMaxSubtreeItems`. -/
@[expose] def workBucketCntLenOf (P : TreeSchedule) : ℕ :=
  max (P.numNodes 1) (workMaxSubtreeItems P)

/-- Bit offset of the workspace bucket-count array. -/
@[expose] def workBucketCntOffOf (P : TreeSchedule) : ℕ :=
  workSubtreeItemsOffOf P + workMaxSubtreeItems P * (6 * descFieldBits P + 1)

/-- Bit offset of the root-bucket prefix-sum array during global rehash. -/
@[expose] def workRootPrefOffOf (P : TreeSchedule) : ℕ :=
  workBucketCntOffOf P + workBucketCntLenOf P * ptrBitsOf P

/-- Bit offset of the temporary bridge-router seed buffer during global rehash. -/
@[expose] def workBridgeSeedOffOf (P : TreeSchedule) : ℕ :=
  workRootPrefOffOf P + (P.numNodes 1 + 1) * ptrBitsOf P

/-- Bit offset of the per-root-bucket overflow count array during global rehash. -/
@[expose] def workRootOverflowCntOffOf (P : TreeSchedule) : ℕ :=
  workBridgeSeedOffOf P + bridgeSeedBitsOf P

/-- Bit offset of the root overflow-slot scratch buffer during global rehash. -/
@[expose] def workRootOverflowSlotsOffOf (P : TreeSchedule) : ℕ :=
  workRootOverflowCntOffOf P + P.numNodes 1 * ptrBitsOf P

/-- Bit offset of the global-rehash root-key scratch array following overflow slots. -/
@[expose] def workRKeysOffOf (P : TreeSchedule) : ℕ :=
  workRootOverflowSlotsOffOf P +
    P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))

/-- Starting bit offset of the level-1 root storage forest (end of the pre-forest metadata,
shared-table, and workspace prefix). -/
@[expose] def forestBitOffOf (P : TreeSchedule) : ℕ :=
  workRKeysOffOf P + P.numNodes 1 * (2 * descFieldBits P + 1)

/-- For every `TreeSchedule`, the staged minimap header slot
`[workTmpHdrOffOf P, workTmpHdrOffOf P + leafHdrBits P)` ends strictly before
`forestBitOffOf P`. -/
theorem workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf (P : TreeSchedule) :
    workTmpHdrOffOf P + leafHdrBits P < forestBitOffOf P := by
  have hrk_pos : 0 < P.numNodes 1 * (2 * descFieldBits P + 1) :=
    Nat.mul_pos (P.numNodes_pos 1) (Nat.succ_pos _)
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
    workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
    workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
  omega

/-! ## Section 3: Leaf-Scale and DFS Subtree Slack Bounds -/

/-- Sum of `levelSeedSliceBits P j` over `0 ≤ j ≤ depth` equals `P.allHashSeedsBits`. -/
theorem sum_levelSeedSliceBits_eq (P : TreeSchedule) :
    (∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j) = P.allHashSeedsBits := by
  have hr : Finset.range (P.depth + 1) = insert 0 (Finset.Icc 1 P.depth) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 P.depth := by
    simp only [Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert h0]
  dsimp only [TreeSchedule.allHashSeedsBits]
  rw [show levelSeedSliceBits P 0 = P.routerSeedBits 0 from ite_eq_left rfl]
  congr 1
  exact Finset.sum_congr rfl fun j hj => levelSeedSliceBits_eq P (Finset.mem_Icc.mp hj).2

/-- When `3 ≤ P.depth`, `sub3RegionBitsOf P` decomposes into level `3..depth` node hash seeds,
level `3..(depth - 1)` inner metadata, and `N_depth * leafSubBitsOf P`. -/
theorem sub3_region_decomp (P : TreeSchedule) (h3 : 3 ≤ P.depth) :
    P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) =
      (∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j) +
      (∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j) +
      P.numNodes P.depth * leafSubBitsOf P := by
  dsimp only [sub3TotalBits]
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Icc 3 P.depth,
      P.numNodes 3 * ((P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j) =
        P.numNodes j * P.nodeHashSeedBits j +
          if j < P.depth then P.numNodes j * nodeInnerMetaBits P j
          else P.numNodes P.depth * leafSubBitsOf P := by
    intro j hj
    obtain ⟨hj3, hjd⟩ := Finset.mem_Icc.mp hj
    have hcbb : P.cumBranchBits 3 ≤ P.cumBranchBits j := P.cumBranchBits_mono hj3
    have hdiv : P.numNodes 3 * (P.numNodes j / P.numNodes 3) = P.numNodes j := by
      dsimp only [TreeSchedule.numNodes]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hcbb)
    rw [← Nat.mul_assoc, hdiv]
    dsimp only [sub3NodeBits, nodeInnerMetaBits]
    by_cases hjlt : j < P.depth
    · rw [ite_eq_left hjlt, ite_eq_left hjlt, Nat.mul_add]
    · have hjeq : j = P.depth := by omega
      subst hjeq
      rw [ite_eq_right hjlt, ite_eq_right hjlt, Nat.mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsplit : Finset.Icc 3 P.depth = insert P.depth (Finset.Ico 3 P.depth) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hico : ∑ x ∈ Finset.Ico 3 P.depth,
      (if x < P.depth then P.numNodes x * nodeInnerMetaBits P x
       else P.numNodes P.depth * leafSubBitsOf P) =
      ∑ x ∈ Finset.Ico 3 P.depth, P.numNodes x * nodeInnerMetaBits P x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact ite_eq_left (Finset.mem_Ico.mp hx).2
  have hsub : (∑ x ∈ Finset.Icc 3 P.depth,
      if x < P.depth then P.numNodes x * nodeInnerMetaBits P x
      else P.numNodes P.depth * leafSubBitsOf P) =
      P.numNodes P.depth * leafSubBitsOf P +
        ∑ x ∈ Finset.Ico 3 P.depth, P.numNodes x * nodeInnerMetaBits P x := by
    rw [hsplit, Finset.sum_insert Finset.right_notMem_Ico, ite_eq_right (lt_irrefl _), hico]
  rw [hsub]
  ring

/-- Shared leaf-scale bounds across `ValidRegime` (`L = Nat.log 2 n`, `t = Nat.log 2 L`,
`s = t / 10`): `r ≤ 2 ^ (s + 1)`, `P.nFloor P.depth ≤ 2 ^ (9 * s + 10)`, and
`P.idBits P.depth ≤ 36 * s + 44`. -/
theorem canonical_leaf_scale_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let r := redundancyRatio n R
    let s := Nat.log 2 (Nat.log 2 n) / 10
    r ≤ 2 ^ (s + 1) ∧ P.nFloor P.depth ≤ 2 ^ (9 * s + 10) ∧
      P.idBits P.depth ≤ 36 * s + 44 := by
  let P := canonicalSchedule h
  let r := redundancyRatio n R
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  set s := t / 10
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hL4 : 4 ≤ L := h.four_le_log
  have hL_lt : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hr10 := h.redundancyRatio_bounds.2.2
  have hr_2s : r ≤ 2 ^ (s + 1) := by
    have hpow10 : r ^ 10 ≤ (2 ^ (s + 1)) ^ 10 := by
      calc r ^ 10 ≤ L := hr10
        _ ≤ 2 ^ (t + 1) := hL_lt.le
        _ ≤ 2 ^ (10 * (s + 1)) := Nat.pow_le_pow_right Nat.two_pos (by omega)
        _ = (2 ^ (s + 1)) ^ 10 := by rw [Nat.mul_comm 10, Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp hpow10
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hnf_k_le : P.nFloor P.depth ≤ 2 * r ^ 9 := by
    have hhi := (targetSize_le_nFloor_and_lt (hT_pos _ le_rfl) (hT_le _ le_rfl)).2
    have hTk : targetSize n U r (treeDepth U r) (treeDepth U r) = r ^ 9 := by
      rw [targetSize_eq_levelScale_pow (Nat.one_le_of_lt (two_le_treeDepth U r))]
      simp only [levelScale, lt_self_iff_false, ↓reduceIte]
    rw [hTk] at hhi
    rw [canonicalSchedule_nFloor_eq h _,
      show P.depth = treeDepth U r from canonicalSchedule_depth h]
    exact hhi.le
  have hnf_s : P.nFloor P.depth ≤ 2 ^ (9 * s + 10) := by nat_log
  have hid_k_le : P.idBits P.depth ≤ 36 * s + 44 := by
    have hcl : Nat.clog 2 (2 * max (P.nFloor P.depth) 1) ≤ 9 * s + 11 := by
      rw [max_eq_left (P.nFloor_pos P.depth le_rfl)]
      nat_log
    rw [canonicalSchedule_idBits_eq h P.depth]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h P.depth]
    change 4 * Nat.clog 2 (2 * max (P.nFloor P.depth) 1) ≤ 36 * s + 44
    omega
  exact ⟨hr_2s, hnf_s, hid_k_le⟩

private theorem canonical_sub3NodeBits_le {U V n R p_min q_min p_max q_max j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hj3 : 3 ≤ j) (hjk : j ≤ (canonicalSchedule h).depth) :
    sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j ≤
      (Nat.log 2 (Nat.log 2 n)) ^ 15 := by
  let P := canonicalSchedule h
  set t := Nat.log 2 (Nat.log 2 n)
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  obtain ⟨hpred_j, hnf_j, hid_j, _⟩ := (canonical_sub3_level_bounds h).2 j hj3 hjk
  change P.idBits (j - 1) ≤ 444 * t at hpred_j
  change P.nFloor j ≤ t ^ 11 at hnf_j
  change P.idBits j ≤ 444 * t at hid_j
  change j ≤ P.depth at hjk
  have ht_pos : 0 < t := by omega
  have hr_part : (if j < P.depth then P.routerSeedBits j else 0) ≤ t ^ 11 := by
    split_ifs with hlt
    · exact (Nat.le_self_pow two_ne_zero _).trans ((routerSeedBits_sq_le_nFloor h hlt).trans hnf_j)
    · exact Nat.zero_le _
  have hseed : P.nodeHashSeedBits j ≤ 7111 * t ^ 11 := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (by omega)]
    have h_ic := P.idCompressorSeedBits_le_of_two_le (by omega : 2 ≤ j) hjk
    have ht11 : t ≤ t ^ 11 := Nat.le_self_pow (by decide) t
    omega
  have h8000 : 8000 ≤ t ^ 2 :=
    (by norm_num : 8000 ≤ 300 ^ 2).trans (Nat.pow_le_pow_left ht_ge 2)
  have ht11_12 : t ^ 11 ≤ t ^ 12 := Nat.pow_le_pow_right ht_pos (by decide)
  have ht14 : t ^ 2 * t ^ 12 ≤ t ^ 15 :=
    (Nat.pow_add t 2 12).symm ▸ Nat.pow_le_pow_right ht_pos (by decide)
  dsimp only [sub3NodeBits]
  split_ifs with hlt
  · have htc : P.tableCap j ≤ t ^ 11 :=
      (P.tableCap_le_nLow (by omega : 2 ≤ j) hjk).trans
        ((P.nLow_le (by omega : 1 ≤ j) hjk).1.trans hnf_j)
    have hmeta : P.tableCap j * (P.idBits j + 4) ≤ 448 * t ^ 12 :=
      (Nat.mul_le_mul htc (by omega : P.idBits j + 4 ≤ 448 * t)).trans_eq (by ring)
    exact ((by nlinarith : P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) ≤
      8000 * t ^ 12).trans (Nat.mul_le_mul_right _ h8000)).trans ht14
  · obtain rfl : j = P.depth := Nat.le_antisymm hjk (Nat.not_lt.mp hlt)
    have hnl : leafN P ≤ t ^ 11 :=
      (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_j
    have hlsb : leafSubBitsOf P ≤ 445 * t ^ 12 := by
      have hcl : Nat.clog 2 (leafChooseUn P) ≤ 444 * t ^ 12 :=
        Nat.clog_le_of_le_pow <| by
          calc leafChooseUn P ≤ (leafU P) ^ (leafN P) := (leafU P).choose_le_pow (leafN P)
            _ = 2 ^ (P.idBits P.depth * leafN P) := (Nat.pow_mul 2 _ _).symm
            _ ≤ 2 ^ (444 * t ^ 12) := Nat.pow_le_pow_right Nat.two_pos
                ((Nat.mul_le_mul hid_j hnl).trans_eq (by ring))
      have h1 : 1 ≤ t ^ 12 := Nat.one_le_pow 12 t ht_pos
      exact (Nat.clog_succ_le 2 _).trans ((Nat.add_le_add_right hcl 1).trans (by omega))
    exact ((by nlinarith : P.nodeHashSeedBits P.depth + leafSubBitsOf P ≤ 8000 * t ^ 12).trans
      (Nat.mul_le_mul_right _ h8000)).trans ht14

/-- Level-3 subtree metadata + `idBits 3` fits inside `Nat.log 2 n / 4`. -/
theorem canonical_sub3TotalBits_add_idBits3_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) +
      (canonicalSchedule h).idBits 3 ≤ Nat.log 2 n / 4 := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hL4 : 4 ≤ L := h.four_le_log
  have ht_pow : 2 ^ t ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h1024 : 1024 * t ^ 31 ≤ L := by
    have hd : t / 32 - 9 < 2 ^ (t / 32 - 9) := Nat.lt_two_pow_self
    have ht_2m : t ≤ 2 ^ 9 * 2 ^ (t / 32 - 9) := by omega
    nat_log
  obtain ⟨hk_3t, hb⟩ := canonical_sub3_level_bounds h
  change P.depth ≤ 3 * t at hk_3t
  have hterm : ∀ j ∈ Finset.Icc 3 P.depth,
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j ≤ t ^ 26 := by
    intro j hj
    obtain ⟨hj3, hjk⟩ := Finset.mem_Icc.mp hj
    exact (Nat.mul_le_mul (hb j hj3 hjk).2.2.2 (canonical_sub3NodeBits_le h hj3 hjk)).trans_eq
      (Nat.pow_add t 11 15).symm
  have hcard : (Finset.Icc 3 P.depth).card ≤ 3 * t := by
    rw [Nat.card_Icc]
    omega
  have hsum : sub3TotalBits P (leafSubBitsOf P) ≤ 3 * t ^ 27 := by
    dsimp only [sub3TotalBits]
    calc ∑ j ∈ Finset.Icc 3 P.depth,
          (P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j
        ≤ ∑ _j ∈ Finset.Icc 3 P.depth, t ^ 26 := Finset.sum_le_sum hterm
      _ = (Finset.Icc 3 P.depth).card * t ^ 26 := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * t) * t ^ 26 := Nat.mul_le_mul_right _ hcard
      _ = 3 * t ^ 27 := by rw [Nat.mul_assoc, ← pow_succ']
  have hid3 := (hb 3 le_rfl h3).2.2.1
  have hsum_id : sub3TotalBits P (leafSubBitsOf P) + P.idBits 3 ≤ t ^ 31 := by
    have h447 : 447 ≤ t ^ 4 :=
      (by norm_num : 447 ≤ 300 ^ 4).trans (Nat.pow_le_pow_left ht_ge 4)
    have ht27 : t ≤ t ^ 27 := Nat.le_self_pow (by decide) t
    calc sub3TotalBits P (leafSubBitsOf P) + P.idBits 3
        ≤ 3 * t ^ 27 + 444 * t ^ 27 := Nat.add_le_add hsum (by nlinarith)
      _ = 447 * t ^ 27 := by ring
      _ ≤ t ^ 4 * t ^ 27 := Nat.mul_le_mul_right _ h447
      _ = t ^ 31 := (Nat.pow_add t 4 27).symm
  have hdiv : t ^ 31 * 4 ≤ L := by omega
  exact hsum_id.trans ((Nat.le_div_iff_mul_le (by decide)).mpr hdiv)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
end
