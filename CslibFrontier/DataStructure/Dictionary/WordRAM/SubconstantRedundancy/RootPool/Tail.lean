/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Base
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Root Value Pool: Generalized Tail Invariant and `O(1)` Insert/Remove

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, building on `RootPool.Base`). Introduces the generalized
tail-bijection invariant `PoolRawTailRep`, bridges between `RootPoolRep` and `PoolRawTailRep`, and
compiles `O(1)` worst-case tail append (`poolRawTailInsertGenProg`, `cost ≤ 22`) and
swap-with-last removal (`poolRawTailRemoveGenProg`, `cost ≤ 32`) into parameter-free
(`¬ReadsWidth`) `Memory.Prog` subroutines certified with `Memory.FramedTriple` and
`Realizes .exact`.

Full-slab promotion, amortized push-back, and amortized pop-back with slab demotion are deferred
to subsequent `RootPool` layers.

## Main definitions

* `PoolRawTailRep`: generalized tail-bijection invariant parameterized by a lower protected slot
  boundary `lowBound` and active-ordinal predicate `active`, unifying `O(1)` tail updates with
  multi-step slab promotion and demotion.
* `poolRawTailInsertGenProg`, `PoolRawTailInsertPre`: parameter-free `O(1)` worst-case tail
  insertion program appending `(u₁, ord) ↦ val` at `t_new = T_used`.
* `poolRawTailRemoveGenProg`, `PoolRawTailRemovePre`: parameter-free `O(1)` worst-case tail
  removal program returning `tVals u₁ ord` and swapping the last entry `T_used - 1` into `tRem`.

## Main results

* `PoolRawTailRep.tUsed_lt`, `PoolRawTailRep.congr`, `PoolRawTailRep.relabel`,
  `RootPoolRep.toPoolRawTailRep`: derived tail-capacity slack, tail-region congruence/relabeling,
  and `RootPoolRep` projection.
* `poolRawTailInsert_framedTriple`, `realizes_poolRawTailInsertGen`: `Memory.FramedTriple` and
  `Realizes .exact` certificates for `poolRawTailInsertGenProg`.
* `poolRawTailRemove_framedTriple`, `realizes_poolRawTailRemoveGen`: `Memory.FramedTriple` and
  `Realizes .exact` certificates for `poolRawTailRemoveGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Finset

attribute [local wram_arith] tailDirCap poolDirFields dirTailOwnerOrdOff dirTailOwnerRootOff
  dirRootTailPosOff dirSlabOwnerOrdOff dirSlabOwnerRootOff dirRootSlabOff dirSUsedIdx dirTUsedIdx
  dirRootTailPosIdx dirTailOwnerRootIdx dirTailOwnerOrdIdx

/-! ## Section 1: `PoolRawTailRep`, Bridges, and Shared Directory Helpers -/

/-- Generalized tail-bijection invariant parameterized by an active-ordinal predicate
`active : ℕ → ℕ → Prop` and lower protected slot boundary `lowBound`, unifying `O(1)` tail updates
with `K`-step slab promotion and demotion. -/
structure PoolRawTailRep (V : ℕ) (e : RootPoolEnv) (lowBound : ℕ)
    (active : ℕ → ℕ → Prop) (tVals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Protected lower slab slots plus allocated tail slots fit in `e.poolCap`. -/
  low_le : lowBound + readDirField e mem dirTUsedIdx ≤ e.poolCap
  /-- Active tail pairs have valid root, ordinal, and value bounds. -/
  active_bounds : ∀ u ord, active u ord → u < e.numRoots ∧ ord < 2 * e.slabSize ∧ tVals u ord < V
  /-- Forward bijection from active `(u, ord)` pairs to physical tail slots `[0, T_used)`. -/
  tail_fwd : ∀ u ord, active u ord →
    readDirField e mem (dirRootTailPosIdx e u ord) < readDirField e mem dirTUsedIdx ∧
    readDirField e mem (dirTailOwnerRootIdx e (readDirField e mem (dirRootTailPosIdx e u ord))) =
      u ∧
    readDirField e mem (dirTailOwnerOrdIdx e (readDirField e mem (dirRootTailPosIdx e u ord))) =
      ord ∧
    readPoolSlot e mem (e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u ord)) =
      tVals u ord
  /-- Backward bijection from physical tail slots `[0, T_used)` to active `(u, ord)` pairs. -/
  tail_bwd : ∀ t < readDirField e mem dirTUsedIdx,
    active (readDirField e mem (dirTailOwnerRootIdx e t))
      (readDirField e mem (dirTailOwnerOrdIdx e t)) ∧
    readDirField e mem
      (dirRootTailPosIdx e (readDirField e mem (dirTailOwnerRootIdx e t))
        (readDirField e mem (dirTailOwnerOrdIdx e t))) = t

/-- Tail slots inject into `(root, ord)` pairs, so `T_used + 1 < tailDirCap e` unconditionally. -/
theorem PoolRawTailRep.tUsed_lt {V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem) :
    readDirField e mem dirTUsedIdx + 1 < tailDirCap e := by
  let f : Fin (readDirField e mem dirTUsedIdx) → Fin e.numRoots × Fin (2 * e.slabSize) := fun t =>
    let hab := hraw.active_bounds _ _ (hraw.tail_bwd t.val t.isLt).1
    (⟨_, hab.1⟩, ⟨_, hab.2.1⟩)
  have hle : readDirField e mem dirTUsedIdx ≤ e.numRoots * (2 * e.slabSize) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using
      Fintype.card_le_of_injective f fun t₁ t₂ heq => Fin.ext <| by
        grind [hraw.tail_bwd t₁.val t₁.isLt, hraw.tail_bwd t₂.val t₂.isLt]
  wram_omega [show e.numRoots * (2 * e.slabSize) = 2 * e.numRoots * e.slabSize by grind]

private theorem rootPool_tail_valid_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) (hu_pos : 0 < e.numRoots) :
    maxRootSlabs e ≤ e.numRoots * maxRootSlabs e ∧
    2 * e.slabSize ≤ e.numRoots * (2 * e.slabSize) ∧
    e.numRoots ≤ e.numRoots * (2 * e.slabSize) ∧
    2 * e.numRoots ≤ 2 * e.numRoots * e.slabSize ∧
    e.numRoots * (2 * e.slabSize) = 2 * e.numRoots * e.slabSize ∧
    maxRootSlabs e = e.tableCap1 / e.slabSize + 1 ∧
    maxPoolSlabs e = e.poolCap / e.slabSize + 1 ∧
    poolDirFields e < 2 ^ w ∧ 1 ≤ e.slabSize ∧ V ≤ 2 ^ e.valBits ∧ e.valBits ≤ w :=
  ⟨Nat.le_mul_of_pos_left _ hu_pos, Nat.le_mul_of_pos_left _ hu_pos,
    Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos hv.hslab), Nat.le_mul_of_pos_right _ hv.hslab,
    by grind, by simp only [maxRootSlabs, max_eq_left hv.hslab],
    by simp only [maxPoolSlabs, max_eq_left hv.hslab],
    rootPool_dirFields_lt_pow hv, hv.hslab, hv.hV_vb, hv.hval_w⟩

/-- Expanded arithmetic form of `dirRootTailPosOff e` when `1 ≤ e.slabSize`. -/
theorem dirRootTailPosOff_eq {e : RootPoolEnv} (hK : 1 ≤ e.slabSize) :
    2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
      2 * (e.poolCap / e.slabSize + 1) = dirRootTailPosOff e := by
  simp only [dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff,
    maxRootSlabs, maxPoolSlabs, max_eq_left hK]
  omega

private theorem clientState_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State)
    {w totalBits V : ℕ} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    (Memory.spec 0).clientState s (readPoolSlotGenProg (e, p)) = s := by
  rw [← clientState_width w]
  exact (readPoolSlot_framedTriple hv hfr hp).post.2

private theorem clientResult_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State)
    {w totalBits V : ℕ} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    (Memory.spec 0).clientResult s (readPoolSlotGenProg (e, p)) = readPoolSlot e s.mem p := by
  rw [← clientResult_width w]
  exact (readPoolSlot_framedTriple hv hfr hp).post.1

/-- Tail-region congruence for `PoolRawTailRep`: agreement on `dirTUsedIdx`, tail directory
fields `≥ dirRootTailPosOff e`, and pool slots `≥ lowBound` suffices. -/
theorem PoolRawTailRep.congr {V : ℕ} {e : RootPoolEnv} {lowBound : ℕ}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem)
    (hd1 : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hdir : ∀ idx, dirRootTailPosOff e ≤ idx → idx < poolDirFields e →
      readDirField e mem' idx = readDirField e mem idx)
    (hval : ∀ p, lowBound ≤ p → p < e.poolCap → readPoolSlot e mem' p = readPoolSlot e mem p) :
    PoolRawTailRep V e lowBound active tVals mem' := by
  refine ⟨hd1.symm ▸ hraw.low_le, hraw.active_bounds, fun u ord hao => ?_, fun t ht => ?_⟩
  · obtain ⟨hu, hord, _⟩ := hraw.active_bounds u ord hao
    obtain ⟨ht_lt, htor, htoo, hpv⟩ := hraw.tail_fwd u ord hao
    have hm : u * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
    rw [hdir _ (by wram_omega) (by wram_omega [hm]), hd1,
      hdir _ (by wram_omega) (by wram_omega [hraw.tUsed_lt]),
      hdir _ (by wram_omega) (by wram_omega [hraw.tUsed_lt]),
      hval _ (by wram_omega [hraw.low_le]) (by wram_omega [hraw.low_le])]
    exact ⟨ht_lt, htor, htoo, hpv⟩
  · rw [hd1] at ht
    obtain ⟨hao, htp⟩ := hraw.tail_bwd t ht
    obtain ⟨hu, hord, _⟩ := hraw.active_bounds _ _ hao
    have hm : readDirField e mem (dirTailOwnerRootIdx e t) * (2 * e.slabSize) +
        readDirField e mem (dirTailOwnerOrdIdx e t) < e.numRoots * (2 * e.slabSize) := by
      stride_omega
    rw [hdir _ (by wram_omega) (by wram_omega [hraw.tUsed_lt]),
      hdir _ (by wram_omega) (by wram_omega [hraw.tUsed_lt]),
      hdir _ (by wram_omega) (by wram_omega [hm])]
    exact ⟨hao, htp⟩

/-- Transfer `PoolRawTailRep` across a weaker lower bound `lowBound' ≤ lowBound` and equivalent
`active'` / `tVals'` predicates. -/
theorem PoolRawTailRep.relabel {V : ℕ} {e : RootPoolEnv} {lowBound lowBound' : ℕ}
    {active active' : ℕ → ℕ → Prop} {tVals tVals' : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem) (hlow : lowBound' ≤ lowBound)
    (hact : ∀ u o, active u o ↔ active' u o)
    (hval : ∀ u o, active' u o → tVals u o = tVals' u o) :
    PoolRawTailRep V e lowBound' active' tVals' mem :=
  ⟨Nat.le_trans (Nat.add_le_add_right hlow _) hraw.low_le,
    fun u o hao =>
      let ⟨hu, ho, hv⟩ := hraw.active_bounds u o ((hact u o).mpr hao)
      ⟨hu, ho, hval u o hao ▸ hv⟩,
    fun u o hao =>
      let ⟨ht_lt, htor, htoo, hpv⟩ := hraw.tail_fwd u o ((hact u o).mpr hao)
      ⟨ht_lt, htor, htoo, hpv.trans (hval u o hao)⟩,
    fun t ht => ⟨(hact _ _).mp (hraw.tail_bwd t ht).1, (hraw.tail_bwd t ht).2⟩⟩

private theorem framed_readDir {w totalBits V cost : ℕ} {e : RootPoolEnv} {idx : ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hidx : idx < poolDirFields e)
    (hk : Memory.FramedTriple w s (k (readDirField e s.mem idx)) cost
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (readDirFieldGenProg (e, idx) >>= k) (2 + cost)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q :=
  ((readDirField_framedTriple hv hfr hidx).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
    ht ▸ hr ▸ hk).bind.frame_mono (Set.empty_union _).subset

private theorem framed_readPool {w totalBits V cost : ℕ} {e : RootPoolEnv} {p : ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap)
    (hk : Memory.FramedTriple w s (k (readPoolSlot e s.mem p)) cost
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (readPoolSlotGenProg (e, p) >>= k) (2 + cost)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q :=
  ((readPoolSlot_framedTriple hv hfr hp).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
    ht ▸ hr ▸ hk).bind.frame_mono (Set.empty_union _).subset

private theorem framed_writeDir {w totalBits V cost : ℕ} {e : RootPoolEnv} {idx val : ℕ}
    {s : Memory.State} {α : Type} {k : Unit → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hidx : idx < poolDirFields e) (hval : val < 2 ^ e.ptrBits)
    (hk : ∀ t, Memory.WellFormed w t → t.frontier = s.frontier → readDirField e t.mem idx = val →
      (∀ idx', idx' ≠ idx → readDirField e t.mem idx' = readDirField e s.mem idx') →
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) →
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) →
      Memory.FramedTriple w t (k ()) cost
        (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (writeDirFieldGenProg (e, (idx, val)) >>= k) (4 + cost)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q :=
  (((writeDirField_framedTriple hv hwf hfr hidx hval).wellFormed hwf).mono le_rfl
    fun _ t ⟨⟨h1, h2, h3, h4, h5⟩, hwft⟩ => hk t hwft h1 h2 h3 h4 h5).bind_same

private theorem PoolRawTailRep.tailPos_ne {V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem)
    {u o u₁ o₁ : ℕ} (hao : active u o) (hao₁ : active u₁ o₁) (hne : ¬(u = u₁ ∧ o = o₁)) :
    readDirField e mem (dirRootTailPosIdx e u o) ≠
      readDirField e mem (dirRootTailPosIdx e u₁ o₁) := fun heq =>
  hne ⟨(hraw.tail_fwd u o hao).2.1.symm.trans (heq ▸ (hraw.tail_fwd u₁ o₁ hao₁).2.1),
    (hraw.tail_fwd u o hao).2.2.1.symm.trans (heq ▸ (hraw.tail_fwd u₁ o₁ hao₁).2.2.1)⟩

/-- Extract `PoolRawTailRep` from `RootPoolRep` with `lowBound = sUsed * slabSize + extraSlack`. -/
theorem RootPoolRep.toPoolRawTailRep {V extraSlack : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem)
    (hsum_slack : (∑ u₁ ∈ range e.numRoots, counts u₁) + extraSlack ≤ e.poolCap) :
    let qOf := fun u => readDirField e mem (dirSlabCntIdx u)
    PoolRawTailRep V e (readDirField e mem dirSUsedIdx * e.slabSize + extraSlack)
      (fun u ord => u < e.numRoots ∧ ord < counts u - qOf u * e.slabSize)
      (fun u ord => vals u (qOf u * e.slabSize + ord)) mem := by
  intro qOf
  have hst := hrep.st_eq
  refine ⟨by omega, fun u ord ⟨hu, hord⟩ => ?_,
    fun u ord ⟨hu, hord⟩ => hrep.tail_fwd u hu ord hord,
    fun t ht => ⟨⟨(hrep.tail_bwd t ht).1, (hrep.tail_bwd t ht).2.1⟩, (hrep.tail_bwd t ht).2.2⟩⟩
  dsimp only [qOf] at hord ⊢
  obtain ⟨_, hqK, h2K, hval_bd⟩ := hrep.root_bounds u hu
  exact ⟨hu, by omega, hval_bd _ (by omega)⟩

/-- Reconstruct `RootPoolRep` from slab invariants together with `PoolRawTailRep`. -/
theorem RootPoolRep.of_rawTail {V lowBound : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hsum_le : (∑ u₁ ∈ range e.numRoots, counts u₁) ≤ e.poolCap)
    (hst_eq :
      readDirField e mem dirSUsedIdx * e.slabSize + readDirField e mem dirTUsedIdx =
        ∑ u₁ ∈ range e.numRoots, counts u₁)
    (hroots : ∀ u₁ < e.numRoots,
      counts u₁ ≤ e.tableCap1 ∧
      readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ≤ counts u₁ ∧
      counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize ∧
      (∀ idx < counts u₁, vals u₁ idx < V))
    (hslab_f : ∀ u₁ < e.numRoots, ∀ j < readDirField e mem (dirSlabCntIdx u₁),
      let s := readDirField e mem (dirRootSlabIdx e u₁ j)
      s < readDirField e mem dirSUsedIdx ∧
      readDirField e mem (dirSlabOwnerRootIdx e s) = u₁ ∧
      readDirField e mem (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem (s * e.slabSize + off) = vals u₁ (j * e.slabSize + off))
    (hslab_b : ∀ s < readDirField e mem dirSUsedIdx,
      let u₁ := readDirField e mem (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem (dirSlabOwnerOrdIdx e s)
      u₁ < e.numRoots ∧ j < readDirField e mem (dirSlabCntIdx u₁) ∧
      readDirField e mem (dirRootSlabIdx e u₁ j) = s)
    (hraw : PoolRawTailRep V e lowBound
      (fun u ord => u < e.numRoots ∧
        ord < counts u - readDirField e mem (dirSlabCntIdx u) * e.slabSize)
      (fun u ord => vals u (readDirField e mem (dirSlabCntIdx u) * e.slabSize + ord)) mem) :
    RootPoolRep V e counts vals mem :=
  ⟨hsum_le, hst_eq, hroots, hslab_f, hslab_b,
    fun u₁ hu₁ ord hord => hraw.tail_fwd u₁ ord ⟨hu₁, hord⟩,
    fun t ht => ⟨(hraw.tail_bwd t ht).1.1, (hraw.tail_bwd t ht).1.2, (hraw.tail_bwd t ht).2⟩⟩

/-! ## Section 2: Shared Tail-Entry Writer and `poolRawTailInsertGenProg` -/

private def writeTailEntryProg (e : RootPoolEnv) (tSlot u ord val newTUsed : ℕ) :
    Memory.Prog Unit := do
  let mrs ← pure (e.tableCap1 / e.slabSize + 1)
  let mps ← pure (e.poolCap / e.slabSize + 1)
  let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
  let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
  let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
  writePoolSlotGenProg (e, (e.poolCap - 1 - tSlot, val))
  writeDirFieldGenProg (e, (offTP + u * (2 * e.slabSize) + ord, tSlot))
  writeDirFieldGenProg (e, (offTR + tSlot, u))
  writeDirFieldGenProg (e, (offTO + tSlot, ord))
  writeDirFieldGenProg (e, (1, newTUsed))

private theorem writeTailEntry_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv}
    {tSlot u ord val newTUsed : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hu : u < e.numRoots) (hord : ord < 2 * e.slabSize) (hval : val < V)
    (ht_pc : tSlot < e.poolCap) (ht_tc : tSlot < tailDirCap e)
    (hnew_tc : newTUsed < tailDirCap e) :
    Memory.FramedTriple w s (writeTailEntryProg e tSlot u ord val newTUsed) 20
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readPoolSlot e t.mem (e.poolCap - 1 - tSlot) = val ∧
      (∀ p' < e.poolCap, p' ≠ e.poolCap - 1 - tSlot →
        readPoolSlot e t.mem p' = readPoolSlot e s.mem p') ∧
      readDirField e t.mem (dirRootTailPosIdx e u ord) = tSlot ∧
      readDirField e t.mem (dirTailOwnerRootIdx e tSlot) = u ∧
      readDirField e t.mem (dirTailOwnerOrdIdx e tSlot) = ord ∧
      readDirField e t.mem dirTUsedIdx = newTUsed ∧
      (∀ u' < e.numRoots, ∀ o' < 2 * e.slabSize, ¬(u' = u ∧ o' = ord) →
        readDirField e t.mem (dirRootTailPosIdx e u' o') =
          readDirField e s.mem (dirRootTailPosIdx e u' o')) ∧
      (∀ t' < tailDirCap e, t' ≠ tSlot →
        readDirField e t.mem (dirTailOwnerRootIdx e t') =
          readDirField e s.mem (dirTailOwnerRootIdx e t') ∧
        readDirField e t.mem (dirTailOwnerOrdIdx e t') =
          readDirField e s.mem (dirTailOwnerOrdIdx e t')) ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  obtain ⟨_, hm2, hm3, _, hmul, _, _, _, _, _, _⟩ := rootPool_tail_valid_bounds hv (by omega)
  have hm : u * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
  dsimp only [writeTailEntryProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, dirRootTailPosOff_eq hv.hslab]
  change Memory.FramedTriple w s (writePoolSlotGenProg (e, (e.poolCap - 1 - tSlot, val)) >>=
    fun _ => writeDirFieldGenProg (e, (dirRootTailPosIdx e u ord, tSlot)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTailOwnerRootIdx e tSlot, u)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTailOwnerOrdIdx e tSlot, ord)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTUsedIdx, newTUsed))) (4 + (4 + (4 + (4 + 4)))) _ _
  refine (((writePoolSlot_framedTriple hv hwf hfr (by omega) hval).wellFormed hwf).mono le_rfl
    fun _ t₁ ⟨⟨hfr1, hp0, hp_oth, hd_0, hdis0⟩, hwf1⟩ => ?_).bind_same
  refine framed_writeDir hv hwf1 (hfr1 ▸ hfr) (by wram_omega) (by wram_omega)
    fun t₂ hwf2 hfr2 htp2 hd_2 hp_2 hdis2 => ?_
  refine framed_writeDir hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) (by wram_omega) (by wram_omega)
    fun t₃ hwf3 hfr3 htr3 hd_3 hp_3 hdis3 => ?_
  refine framed_writeDir hv hwf3 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) (by wram_omega) (by wram_omega)
    fun t₄ hwf4 hfr4 hto4 hd_4 hp_4 hdis4 => ?_
  refine (writeDirField_framedTriple hv hwf4 (hfr4 ▸ hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) (by wram_omega)
    (by wram_omega)).mono le_rfl fun _ t₅ ⟨hfr5, htu5, hd_5, hp_5, hdis5⟩ => ?_
  have hd_oth : ∀ fidx < poolDirFields e, fidx ≠ dirRootTailPosIdx e u ord →
      fidx ≠ dirTailOwnerRootIdx e tSlot → fidx ≠ dirTailOwnerOrdIdx e tSlot →
      fidx ≠ dirTUsedIdx → readDirField e t₅.mem fidx = readDirField e s.mem fidx :=
    fun fidx hf h1 h2 h3 h4 => by rw [hd_5 _ h4, hd_4 _ h3, hd_3 _ h2, hd_2 _ h1, hd_0 fidx hf]
  refine ⟨by rw [hfr5, hfr4, hfr3, hfr2, hfr1],
    by rw [hp_5 _ (by omega), hp_4 _ (by omega), hp_3 _ (by omega), hp_2 _ (by omega), hp0],
    fun p' hp' hne => by rw [hp_5 p' hp', hp_4 p' hp', hp_3 p' hp', hp_2 p' hp', hp_oth p' hne],
    by rw [hd_5 _ (by wram_omega), hd_4 _ (by wram_omega), hd_3 _ (by wram_omega), htp2],
    by rw [hd_5 _ (by wram_omega), hd_4 _ (by wram_omega), htr3],
    by rw [hd_5 _ (by wram_omega), hto4], htu5,
    fun u' hu' o' ho' hne =>
      have hm' : u' * (2 * e.slabSize) + o' < e.numRoots * (2 * e.slabSize) := by stride_omega
      hd_oth _ (by wram_omega) (fun h => hne (dirRootTailPosIdx_inj ho' hord h))
        (by wram_omega) (by wram_omega) (by wram_omega),
    fun t' ht' hne =>
      ⟨hd_oth _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega),
       hd_oth _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)⟩,
    fun fidx hf hne => hd_oth fidx (by wram_omega) (by wram_omega) (by wram_omega)
      (by wram_omega) hne,
    fun off width hdis => ?_⟩
  have hdv := hv.hdir_val
  rw [hdis5 _ _ (by omega), hdis4 _ _ (by omega), hdis3 _ _ (by omega), hdis2 _ _ (by omega),
    hdis0 _ _ (by omega)]

/-- Parameter-free `O(1)` worst-case tail append `(u₁, ord) ↦ val` at `t_new = T_used`. -/
def poolRawTailInsertGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (ord, val))) => do
    let tNew ← readDirFieldGenProg (e, 1)
    writeTailEntryProg e tNew u₁ ord val (tNew + 1)

/-- Admissibility domain for `poolRawTailInsertGenProg`. -/
@[expose] def PoolRawTailInsertPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (ord, val))), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      u₁ < e.numRoots ∧
      ord < 2 * e.slabSize ∧
      val < V ∧
      readDirField e s.mem dirTUsedIdx < e.poolCap ∧
      readDirField e s.mem dirTUsedIdx + 1 < tailDirCap e

/-- `Memory.FramedTriple` specification for `poolRawTailInsertGenProg`. -/
theorem poolRawTailInsert_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord val : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e (lowBound + 1) active tVals s.mem)
    (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize) (hval : val < V)
    (hnot : ¬active u₁ ord) :
    Memory.FramedTriple w s (poolRawTailInsertGenProg (e, (u₁, (ord, val)))) 22
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      PoolRawTailRep V e lowBound
        (fun u o => active u o ∨ (u = u₁ ∧ o = ord))
        (Function.update tVals u₁ (Function.update (tVals u₁) ord val)) t.mem ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx + 1 ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  dsimp only [poolRawTailInsertGenProg]
  rw [show (22 : ℕ) = 2 + 20 from rfl]
  refine framed_readDir hv hfr (by wram_omega) ?_
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  refine (writeTailEntry_framedTriple hv hwf hfr htd_ptr hu hord hval
    (tSlot := readDirField e s.mem dirTUsedIdx) (newTUsed := readDirField e s.mem dirTUsedIdx + 1)
    (by omega) (by omega) (by omega)).mono le_rfl fun _ t
    ⟨hfr_t, hp_new, hp_oth, htp_new, htr_new, hto_new, htu_t, hrt_oth, htor_oth, hf_oth, hdis⟩ => ?_
  refine ⟨hfr_t, ⟨by omega, ?_, ?_, ?_⟩, htu_t, hf_oth, fun p hp => hp_oth p (by omega) (by omega),
    hdis⟩
  · rintro u o (hao | ⟨rfl, rfl⟩)
    · obtain ⟨hu', hord', hv'⟩ := hraw.active_bounds u o hao
      simp only [Function.update_apply]
      split_ifs <;> grind
    · simp only [Function.update_self]
      exact ⟨hu, hord, hval⟩
  · rintro u o (hao | ⟨rfl, rfl⟩)
    · obtain ⟨hu', hord', _⟩ := hraw.active_bounds u o hao
      obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
      have hne : ¬(u = u₁ ∧ o = ord) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hao)
      rw [hrt_oth u hu' o hord' hne, htu_t, (htor_oth _ (by omega) (by omega)).1,
        (htor_oth _ (by omega) (by omega)).2, hp_oth _ (by omega) (by omega), hpv_old]
      refine ⟨by omega, htr_old, hto_old, ?_⟩
      simp only [Function.update_apply]
      split_ifs <;> grind
    · rw [htp_new, htu_t, htr_new, hto_new, hp_new, Function.update_self, Function.update_self]
      exact ⟨Nat.lt_succ_self _, rfl, rfl, rfl⟩
  · intro t' ht'
    rw [htu_t] at ht'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
    · obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' hlt
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds _ _ hao
      rw [(htor_oth t' (by omega) (by omega)).1, (htor_oth t' (by omega) (by omega)).2,
        hrt_oth _ hu' _ hord' fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hao)]
      exact ⟨Or.inl hao, htp_old⟩
    · rw [htr_new, hto_new, htp_new]
      exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolRawTailInsertGenProg`. -/
theorem realizes_poolRawTailInsertGen :
    Realizes .exact poolRawTailInsertGenProg WordEncoding.encode WordEncoding.encode
      PoolRawTailInsertPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writePoolSlotGen, realizes_writeDirFieldGen]
    cases ⟨e, u₁, ord, val⟩
  all_goals
    obtain ⟨totalBits, V, hv, hfr, htd_ptr, hu, hord, hval, ht_pc, ht_cap⟩ := h
    obtain ⟨_, _, _, _, _, hm1, hm2, _, _, _, _⟩ := rootPool_tail_valid_bounds hv (by omega)
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 := rootPool_coord_fit hwords 6
      rwa [encRootPoolEnv_coord_6] at h6
    have hm_t : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
    try rw [dirRootTailPosOff_eq hv.hslab] at *
    simp only [← hm1, ← hm2] at *
    try simp only [ReadDirFieldPre, WritePoolSlotPre, WriteDirFieldPre,
      clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by first | omega | wram_omega⟩
    | (refine ⟨totalBits, V, hv, ?_, by wram_omega⟩
       repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)))
    | omega
    | wram_omega

/-! ## Section 3: `rawTailSwapTopGenProg` and `poolRawTailRemoveGenProg` -/

private structure RawTailSwapArgs where
  env : RootPoolEnv
  vRem : ℕ
  tRem : ℕ
  tTop : ℕ

private word_enc_structure encRawTailSwapArgs : RawTailSwapArgs where
  env : encRootPoolEnv, vRem : wordWords, tRem : wordWords, tTop : wordWords

private instance : WordEncoding RawTailSwapArgs := ⟨13, encRawTailSwapArgs⟩

private def rawTailSwapTopGenProg : RawTailSwapArgs → Memory.Prog ℕ
  | ⟨e, vRem, tRem, tTop⟩ => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
    let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
    let uTop ← readDirFieldGenProg (e, offTR + tTop)
    let oTop ← readDirFieldGenProg (e, offTO + tTop)
    let vTop ← readPoolSlotGenProg (e, e.poolCap - 1 - tTop)
    writeTailEntryProg e tRem uTop oTop vTop tTop
    pure vRem

private def RawTailSwapTopPre (w : ℕ) : RawTailSwapArgs → Memory.State → Prop
  | ⟨e, vRem, tRem, tTop⟩, s =>
    ∃ (totalBits V lowBound : ℕ) (active : ℕ → ℕ → Prop) (tVals : ℕ → ℕ → ℕ),
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      PoolRawTailRep V e lowBound active tVals s.mem ∧
      vRem < 2 ^ w ∧
      tRem < tTop ∧
      tTop + 1 = readDirField e s.mem dirTUsedIdx

private theorem rawTailSwapTop_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord vRem tRem tTop : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e lowBound active tVals s.mem)
    (hact : active u₁ ord) (ht_rem : readDirField e s.mem (dirRootTailPosIdx e u₁ ord) = tRem)
    (hlt : tRem < tTop) (htop : tTop + 1 = readDirField e s.mem dirTUsedIdx) :
    Memory.FramedTriple w s (rawTailSwapTopGenProg ⟨e, vRem, tRem, tTop⟩) 26
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = vRem ∧
      t.frontier = s.frontier ∧
      PoolRawTailRep V e (lowBound + 1) (fun u o => active u o ∧ ¬(u = u₁ ∧ o = ord)) tVals
        t.mem ∧
      readDirField e t.mem dirTUsedIdx + 1 = readDirField e s.mem dirTUsedIdx ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound + 1, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  obtain ⟨hact_top, htp_top⟩ := hraw.tail_bwd tTop (by omega)
  obtain ⟨hu_top, ho_top, hval_top⟩ := hraw.active_bounds _ _ hact_top
  obtain ⟨_, _, _, hpv_top⟩ := hraw.tail_fwd _ _ hact_top
  rw [htp_top] at hpv_top
  dsimp only [rawTailSwapTopGenProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, dirRootTailPosOff_eq hv.hslab,
    show (26 : ℕ) = 2 + (2 + (2 + (20 + 0))) from rfl]
  refine framed_readDir hv hfr (by wram_omega) (framed_readDir hv hfr (by wram_omega)
    (framed_readPool hv hfr (by omega) ?_))
  refine ((writeTailEntry_framedTriple hv hwf hfr htd_ptr hu_top ho_top
    (hpv_top ▸ hval_top) (by omega) (by omega) (by omega)).mono le_rfl
    fun _ t ⟨hfr_t, hp_new, hp_oth, htp_new, htr_new, hto_new, htu_t', hrt_oth, htor_oth, hf_oth,
      hdis⟩ => FramedTriple.pure ?_).bind.frame_mono (Set.union_empty _).subset
  refine ⟨rfl, hfr_t, ⟨by omega, fun _ _ ⟨hao, _⟩ => hraw.active_bounds _ _ hao, ?_, ?_⟩,
    by omega, hf_oth, fun p hp => hp_oth p (by omega) (by omega), hdis⟩
  · rintro u o ⟨hao, hne⟩
    obtain ⟨hu', hord', _⟩ := hraw.active_bounds u o hao
    obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
    by_cases htop_uo : u = readDirField e s.mem (dirTailOwnerRootIdx e tTop) ∧
        o = readDirField e s.mem (dirTailOwnerOrdIdx e tTop)
    · rcases htop_uo with ⟨rfl, rfl⟩
      rw [htp_new, htu_t', htr_new, hto_new, hp_new, hpv_top]
      exact ⟨hlt, rfl, rfl, rfl⟩
    · have hne_tRem := ht_rem ▸ hraw.tailPos_ne hao hact hne
      have hne_tTop := htp_top ▸ hraw.tailPos_ne hao hact_top htop_uo
      rw [hrt_oth u hu' o hord' htop_uo, htu_t', (htor_oth _ (by omega) hne_tRem).1,
        (htor_oth _ (by omega) hne_tRem).2, hp_oth _ (by omega) (by omega), hpv_old]
      exact ⟨by omega, htr_old, hto_old, rfl⟩
  · intro t' ht'
    rw [htu_t'] at ht'
    rcases eq_or_ne t' tRem with rfl | hne_rem
    · rw [htr_new, hto_new, htp_new]
      exact ⟨⟨hact_top, fun ⟨h1, h2⟩ =>
        absurd (htp_top.symm.trans (by rw [h1, h2, ht_rem])) (by omega)⟩, rfl⟩
    · obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' (by omega)
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds _ _ hao
      rw [(htor_oth t' (by omega) hne_rem).1, (htor_oth t' (by omega) hne_rem).2,
        hrt_oth _ hu' _ hord' fun ⟨h1, h2⟩ =>
          absurd (htp_old.symm.trans (by rw [h1, h2, htp_top])) (by omega)]
      exact ⟨⟨hao, fun ⟨h1, h2⟩ => hne_rem (by rw [← htp_old, h1, h2, ht_rem])⟩, htp_old⟩

private theorem realizes_rawTailSwapTopGen :
    Realizes .exact rawTailSwapTopGenProg WordEncoding.encode WordEncoding.encode
      RawTailSwapTopPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_readPoolSlotGen,
    realizes_writePoolSlotGen, realizes_writeDirFieldGen] cases ⟨e, vRem, tRem, tTop⟩
  all_goals
    obtain ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw, hvRem_w, hlt_top,
      htTop_eq⟩ := h
    obtain ⟨hact_top, htp_top⟩ := hraw.tail_bwd tTop (by omega)
    obtain ⟨hu_top, ho_top, hval_top⟩ := hraw.active_bounds _ _ hact_top
    obtain ⟨_, _, _, hpv_top⟩ := hraw.tail_fwd _ _ hact_top
    obtain ⟨_, _, _, _, _, hm1, hm2, _, _, _, _⟩ := rootPool_tail_valid_bounds hv (by omega)
    have htu_lt_cap := hraw.tUsed_lt
    have hlow := hraw.low_le
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 : Fits w (encRawTailSwapArgs ⟨e, vRem, tRem, tTop⟩ 6) := hwords 6
      rwa [encRawTailSwapArgs_coord_6] at h6
    have hm_top : readDirField e s.mem (dirTailOwnerRootIdx e tTop) * (2 * e.slabSize) +
        readDirField e s.mem (dirTailOwnerOrdIdx e tTop) < e.numRoots * (2 * e.slabSize) := by
      stride_omega
    have hvTop_lt : readPoolSlot e s.mem (e.poolCap - 1 - tTop) < V := htp_top ▸ hpv_top ▸ hval_top
    try rw [dirRootTailPosOff_eq hv.hslab] at *
    simp only [← hm1, ← hm2] at *
    try simp only [ReadDirFieldPre, ReadPoolSlotPre, WritePoolSlotPre, WriteDirFieldPre,
      clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg,
      clientState_readPoolSlotGenProg e (e.poolCap - 1 - tTop) s hv hfr (by omega),
      clientResult_readPoolSlotGenProg e (e.poolCap - 1 - tTop) s hv hfr (by omega)] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by first | omega | wram_omega⟩
    | (refine ⟨totalBits, V, hv, ?_, by wram_omega⟩
       repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)))
    | omega
    | wram_omega

/-- Parameter-free `O(1)` worst-case tail removal returning `tVals u₁ ord` and swapping the last
tail entry `T_used - 1` into `tRem` when `tRem < T_used - 1`. -/
def poolRawTailRemoveGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, ord)) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let tU ← readDirFieldGenProg (e, 1)
    let tTop ← pure (tU - 1)
    let tRem ← readDirFieldGenProg (e, offTP + u₁ * (2 * e.slabSize) + ord)
    let vRem ← readPoolSlotGenProg (e, e.poolCap - 1 - tRem)
    if tRem < tTop then
      rawTailSwapTopGenProg ⟨e, vRem, tRem, tTop⟩
    else
      writeDirFieldGenProg (e, (1, tTop))
      pure vRem

/-- Admissibility domain for `poolRawTailRemoveGenProg`. -/
@[expose] def PoolRawTailRemovePre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, ord)), s =>
    ∃ totalBits V lowBound active tVals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      PoolRawTailRep V e lowBound active tVals s.mem ∧
      active u₁ ord

/-- `Memory.FramedTriple` specification for `poolRawTailRemoveGenProg`. -/
theorem poolRawTailRemove_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e lowBound active tVals s.mem) (hact : active u₁ ord) :
    Memory.FramedTriple w s (poolRawTailRemoveGenProg (e, (u₁, ord))) 32
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = tVals u₁ ord ∧
      t.frontier = s.frontier ∧
      PoolRawTailRep V e (lowBound + 1) (fun u o => active u o ∧ ¬(u = u₁ ∧ o = ord)) tVals
        t.mem ∧
      readDirField e t.mem dirTUsedIdx + 1 = readDirField e s.mem dirTUsedIdx ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound + 1, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  obtain ⟨hu, hord, _⟩ := hraw.active_bounds u₁ ord hact
  obtain ⟨ht_rem, _, _, hpv_rem⟩ := hraw.tail_fwd u₁ ord hact
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  have hm : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
  dsimp only [poolRawTailRemoveGenProg]
  rw [pure_bind, pure_bind, pure_bind, dirRootTailPosOff_eq hv.hslab,
    show readDirFieldGenProg (e, 1) = readDirFieldGenProg (e, dirTUsedIdx) from rfl,
    show dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord = dirRootTailPosIdx e u₁ ord from rfl,
    show (32 : ℕ) = 2 + (2 + (2 + 26)) from rfl]
  refine framed_readDir hv hfr (by wram_omega) ?_
  rw [pure_bind]
  refine framed_readDir hv hfr (by wram_omega) (framed_readPool hv hfr (by omega) ?_)
  rw [hpv_rem]
  refine Memory.FramedTriple.ite
    (fun hlt => rawTailSwapTop_framedTriple hv hwf hfr htd_ptr hraw hact rfl hlt (by omega))
    fun hlt => ?_
  refine FramedTriple.mono (c := 4 + 0) ?_ (by omega) fun _ _ h => h
  refine framed_writeDir (idx := dirTUsedIdx) (val := readDirField e s.mem dirTUsedIdx - 1)
    hv hwf hfr (by wram_omega) (by wram_omega)
    fun t _ hfr_t htu_t hd_oth hp_oth hdis => FramedTriple.pure ?_
  have hdv := hv.hdir_val
  refine ⟨rfl, hfr_t, ⟨by omega, fun _ _ ⟨hao, _⟩ => hraw.active_bounds _ _ hao, ?_, ?_⟩,
    by omega, fun fidx hf hne => hd_oth fidx hne, fun p hp => hp_oth p (by omega),
    fun off width hd => hdis off width (by omega)⟩
  · rintro u o ⟨hao, hne⟩
    obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
    rw [hd_oth _ (by wram_omega), htu_t, hd_oth _ (by wram_omega), hd_oth _ (by wram_omega),
      hp_oth _ (by omega), hpv_old]
    have hne_rem := hraw.tailPos_ne hao hact hne
    exact ⟨by omega, htr_old, hto_old, rfl⟩
  · intro t' ht'
    rw [htu_t] at ht'
    obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' (by omega)
    rw [hd_oth _ (by wram_omega), hd_oth _ (by wram_omega), hd_oth _ (by wram_omega)]
    exact ⟨⟨hao, fun ⟨h1, h2⟩ =>
      absurd (htp_old.symm.trans (by rw [h1, h2])) (by omega)⟩, htp_old⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolRawTailRemoveGenProg`. -/
theorem realizes_poolRawTailRemoveGen :
    Realizes .exact poolRawTailRemoveGenProg WordEncoding.encode WordEncoding.encode
      PoolRawTailRemovePre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_readPoolSlotGen, realizes_rawTailSwapTopGen,
    realizes_writeDirFieldGen] cases ⟨e, u₁, ord⟩
  all_goals
    obtain ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw, hact⟩ := h
    obtain ⟨hu, hord, hval_rem⟩ := hraw.active_bounds u₁ ord hact
    obtain ⟨ht_rem, _, _, hpv_rem⟩ := hraw.tail_fwd u₁ ord hact
    obtain ⟨_, _, _, _, _, hm1, hm2, _, _, _, _⟩ := rootPool_tail_valid_bounds hv (by omega)
    have htu_lt_cap := hraw.tUsed_lt
    have hlow := hraw.low_le
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 := rootPool_coord_fit hwords 6
      rwa [encRootPoolEnv_coord_6] at h6
    have hm_t : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
    try rw [dirRootTailPosOff_eq hv.hslab] at *
    simp only [← hm1, ← hm2] at *
    try simp only [ReadDirFieldPre, ReadPoolSlotPre, RawTailSwapTopPre, WriteDirFieldPre,
      clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg,
      clientState_readPoolSlotGenProg e
        (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord))
        s hv hfr (by omega),
      clientResult_readPoolSlotGenProg e
        (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord))
        s hv hfr (by omega)] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by first | omega | wram_omega⟩
    | exact ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw,
        by
          rw [show dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord = dirRootTailPosIdx e u₁ ord
            from rfl, hpv_rem]
          wram_omega,
        by assumption, by first | omega | wram_omega⟩
    | omega
    | wram_omega

/-! ## Section 4: Non-vacuity witness -/

private def sampleTailEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 100, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 2, ptrBits := 4, valBits := 4 }

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolRawTailInsertPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (e, (0, (0, 9))))
        PoolRawTailRemovePre 64 (e, (0, 0)) s1 ∧
          s1.mem ≠ s0.mem ∧
          ((Memory.spec 64).clientState s1 (poolRawTailRemoveGenProg (e, (0, 0)))).mem 4 = 77 ∧
          (Memory.spec 64).clientResult s1 (poolRawTailRemoveGenProg (e, (0, 0))) = 9 := by
  let s0 : Memory.State := { mem := fun a => if a = 4 then 77 else 0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun a => by
    dsimp only [s0]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 112 16 sampleTailEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : sampleTailEnv.streamBase + packedWords 112 1 64 ≤ s0.frontier := by decide
  have htd0 : tailDirCap sampleTailEnv ≤ 2 ^ sampleTailEnv.ptrBits := by decide
  have hd1 : readDirField sampleTailEnv s0.mem dirTUsedIdx = 0 := by decide
  have hraw0 : PoolRawTailRep 16 sampleTailEnv 1 (fun _ _ => False) (fun _ _ => 0) s0.mem :=
    { low_le := by decide
      active_bounds := fun _ _ h => False.elim h
      tail_fwd := fun _ _ h => False.elim h
      tail_bwd := fun t ht => by omega }
  have hft_ins := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 9)
    hv0 hwf0 hfr0 htd0 hraw0 (by decide) (by decide) (by decide) (fun h => h)
  obtain ⟨hfr1, hraw1, htu1, _, _, hdis1⟩ := hft_ins.post
  have hwf1 : Memory.WellFormed 64
      ((Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9))))) :=
    (hft_ins.wellFormed hwf0).post.2
  have hfr1_le : sampleTailEnv.streamBase + packedWords 112 1 64 ≤
      ((Memory.spec 64).clientState s0
        (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9))))).frontier := hfr1 ▸ hfr0
  have hft_rem := poolRawTailRemove_framedTriple hv0 hwf1 hfr1_le htd0 hraw1
    (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hres, hfr2, _, _, _, _, _⟩ := hft_rem.post
  have hpres : ((Memory.spec 64).clientState
      ((Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9)))))
      (poolRawTailRemoveGenProg (sampleTailEnv, (0, 0)))).mem 4 = 77 := by
    rw [Memory.FramedTriple.mem_eq_of_frontier_eq hft_rem hfr2 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq hft_ins hfr1 4 (by decide)]
    decide
  refine ⟨sampleTailEnv, s0, ⟨112, 16, hv0, hfr0, htd0, by decide, by decide, by decide,
    by decide, by decide⟩, hwf0,
    ⟨112, 16, 0, _, _, hv0, hfr1_le, htd0, hraw1, Or.inr ⟨rfl, rfl⟩⟩, fun hm => ?_, hpres,
    hres.trans (by rw [Function.update_self, Function.update_self])⟩
  rw [hm, hd1] at htu1
  exact absurd htu1 (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end

