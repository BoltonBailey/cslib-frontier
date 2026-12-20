/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CircularWindow
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Block-Pool Allocator State and Address Bijection

All definitions and theorems in this module are **original**. They develop the pure combinatorial
state machine `BlockPoolState` and two-sided physical-slot address bijection for an `M`-bucket
slab/tail block-pool allocator as an intermediate step toward the resizable succinct dictionary
endpoints tracked by `#3167` and `#5356` (motivated by [BenderFarachColtonKuszmaulKuszmaul2024],
Sections 4–6; no Word-RAM running-time, metadata-space, or dictionary theorem is proved here).

Each bucket `b < M` owns a contiguous logical array `[0, bktCount b)` (`bktCount b = q b * K + r b`)
mapped bijectively onto the dense slot prefix `[0, nSide)` by `(toPhys, ownerOf)` under `CoreValid`,
reusing `Cslib.DataStructure.circOffset` for modular tail-ring indexing and
`Cslib.DataStructure.WordRAM.Resizable.PhysSwap` / `applySwaps` / `swap_apply_2d` for physical slot
swaps and 2D coordinate transpositions.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BlockPoolState`: pure allocator state
  over `M` buckets, slab size `K`, and live slot prefix `[0, nSide)`.
* `BlockPoolState.bFull`, `BlockPoolState.rem`, `BlockPoolState.bktCount`, `BlockPoolState.actCur`,
  `BlockPoolState.effBlk`, `BlockPoolState.physOfTail`, `BlockPoolState.toPhys`,
  `BlockPoolState.ownerOfTail`, `BlockPoolState.ownerOf`, `BlockPoolState.empty`,
  `BlockPoolState.actBucketCount`: accessors, initial empty state, and two-sided coordinate maps.
* `BlockPoolState.TbAllocInv`, `BlockPoolState.CoreValid`, `BlockPoolState.LiveTail`,
  `BlockPoolState.SwapTailCoordsFrame`, `BlockPoolState.AllocTbForFrame`: tail-block ID allocator
  invariant, structural bijection invariant, live tail-coordinate predicate, and named frame
  structures.
* `BlockPoolState.findPromoteIdx`, `BlockPoolState.findTopSwapIdx`,
  `BlockPoolState.bindTailSlot`, `BlockPoolState.swapTailCoords`, `BlockPoolState.unresRemoveAt`,
  `BlockPoolState.unresPush`, `BlockPoolState.freeTb`, `BlockPoolState.allocTbFor`,
  `BlockPoolState.promoteMidState`, `BlockPoolState.promoteCommitState`,
  `BlockPoolState.demoteStepBase`, `BlockPoolState.actStepOne`,
  `BlockPoolState.maybeStartPromoteState`, `BlockPoolState.maybeStartDemoteState`,
  `BlockPoolState.maybeStartBktJob`, `BlockPoolState.startTopSwap`,
  `BlockPoolState.commitTopSwap`, `BlockPoolState.topSwapStepOne`, `BlockPoolState.topCleanOne`:
  deterministic finders and single-step rebalancing primitives (at most `1` physical swap each).

## Main results

* `BlockPoolState.empty_coreValid`: `empty M K maxSlabs` satisfies `CoreValid`.
* `BlockPoolState.CoreValid.effBlk_lt_bFull`, `BlockPoolState.CoreValid.effBlk_bFull`,
  `BlockPoolState.CoreValid.unresLen_le_bFull`, `BlockPoolState.CoreValid.freeTbTop_le_max`,
  `BlockPoolState.CoreValid.liveTail_lt`, `BlockPoolState.CoreValid.bFull_lt_maxBlks`,
  `BlockPoolState.toPhys_tailRing`, `BlockPoolState.CoreValid.toPhys_lt`,
  `BlockPoolState.CoreValid.ownerOf_toPhys`,
  `BlockPoolState.CoreValid.ownerOf_bounds_and_toPhys`, `BlockPoolState.CoreValid.toPhys_inj`:
  effective-block bounds, live-tail lookup rewrite, and two-sided bijection between
  `{(b, loc) | b < M ∧ loc < bktCount b}` and `[0, nSide)`.
* `BlockPoolState.CoreValid.sum_bktCount_eq_nSide`, `BlockPoolState.CoreValid.sum_r_eq_tail_supply`:
  exact slot accounting and tail-slot conservation.
* `BlockPoolState.findPromoteIdx_eq_of_first`, `BlockPoolState.findPromoteIdx_eq_fallback`,
  `BlockPoolState.findTopSwapIdx_eq_of_first`, `BlockPoolState.findTopSwapIdx_eq_fallback`,
  `BlockPoolState.CoreValid.findPromoteIdx_spec`, `BlockPoolState.CoreValid.findTopSwapIdx_spec`,
  `BlockPoolState.swapTailCoords_self`, `BlockPoolState.swapTailCoords_snd`,
  `BlockPoolState.swapTailCoords_unchanged`, `BlockPoolState.CoreValid.liveTail_owner_ring_eq`,
  `BlockPoolState.CoreValid.swapTailCoords_coreValid`,
  `BlockPoolState.CoreValid.swapTailCoords_spec`, `BlockPoolState.CoreValid.startTopSwap_coreValid`:
  minimum-index and fallback finder laws, pigeonhole unreserved-block finders, shared top-swap
  startup lemma, and `CoreValid`-preserving tail-coordinate swaps.
* `BlockPoolState.CoreValid.unresRemoveAt_unres`,
  `BlockPoolState.CoreValid.unresRemoveAt_blkMeta1_ne0`, `BlockPoolState.CoreValid.unresPush_unres`,
  `BlockPoolState.CoreValid.freeTb_inv`, `BlockPoolState.CoreValid.allocTbFor_inv`,
  `BlockPoolState.allocTbFor_unchanged`, `BlockPoolState.CoreValid.tb_inv_of_same_tag02`,
  `BlockPoolState.CoreValid.tbHighWater_lt_of_freeTbTop_zero`,
  `BlockPoolState.CoreValid.freeTbStack_top_lt`, `BlockPoolState.CoreValid.freeTb_push_lt`,
  `BlockPoolState.CoreValid.allocTbFor_tbPhysBlk_pres`,
  `BlockPoolState.allocTbFor_meta2_top`, `BlockPoolState.CoreValid.allocTbFor_tb_ne`:
  shared unreserved-stack and tail-block ID allocator invariant lemmas.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

open scoped BigOperators

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset

/-- Pure state of the `M`-bucket slab/tail block pool over dense virtual slots `[0, nSide)`. -/
structure BlockPoolState where
  /-- Number of buckets (`1 ≤ M` under `CoreValid`). -/
  M : ℕ
  /-- Slab block size (`64 ≤ K` under `CoreValid`). -/
  K : ℕ
  /-- Per-bucket slab directory capacity. -/
  maxSlabs : ℕ
  /-- Total live slots across all `M` buckets. -/
  nSide : ℕ
  /-- Number of committed pure-slab blocks (`blkTag = 1`) owned by bucket `b`. -/
  q : ℕ → ℕ
  /-- Number of non-slab tail items owned by bucket `b` (`< 6 * K`). -/
  r : ℕ → ℕ
  /-- Circular head index (`< 6 * K`) into `tailRing b`. -/
  head : ℕ → ℕ
  /-- Active job code for bucket `b`: `0` idle; `1 + cur` (`0 ≤ cur < K`) promote;
  `K + cur` (`1 ≤ cur ≤ K`) demote. -/
  actCode : ℕ → ℕ
  /-- Physical block `< bFull` currently undergoing promotion or demotion for bucket `b`. -/
  actBlk : ℕ → ℕ
  /-- Physical block `< bFull` of bucket `b`'s `vp`-th pure slab (`vp < q b`). -/
  slabOf : ℕ → ℕ → ℕ
  /-- Tail-coordinate directory `tailRing b rk < 8 * M * K` (`b < M`, `rk < 6 * K`). -/
  tailRing : ℕ → ℕ → ℕ
  /-- Physical block tag (`0` unreserved tail, `1` pure slab, `2` active block). -/
  blkTag : ℕ → ℕ
  /-- First block metadata field (`unresPos` for `tag = 0`, `bkt` for `tag ∈ {1, 2}`). -/
  blkMeta1 : ℕ → ℕ
  /-- Second block metadata field (`tb` for `tag ∈ {0, 2}`, `vp` for `tag = 1`). -/
  blkMeta2 : ℕ → ℕ
  /-- Count of full unreserved tail blocks `< bFull`. -/
  unresLen : ℕ
  /-- Dense stack of full unreserved tail blocks `< bFull` (`i < unresLen`). -/
  unresStack : ℕ → ℕ
  /-- High-water mark (`≤ 8 * M`) of allocated tail-block IDs `tb`. -/
  tbHighWater : ℕ
  /-- Stack pointer (`≤ tbHighWater`) of recycled tail-block IDs. -/
  freeTbTop : ℕ
  /-- Free-list stack of recycled tail-block IDs `< tbHighWater`. -/
  freeTbStack : ℕ → ℕ
  /-- Physical block `P ≤ bFull` currently owning tail-block ID `tb`. -/
  tbPhysBlk : ℕ → ℕ
  /-- Owner bucket `b < M` of tail coordinate `tIdx < 8 * M * K`. -/
  tailOwnerBkt : ℕ → ℕ
  /-- Owner ring slot `rk < 6 * K` of tail coordinate `tIdx < 8 * M * K`. -/
  tailOwnerRing : ℕ → ℕ
  /-- `1` when a top-boundary block swap is active; `0` otherwise. -/
  topSwapAct : ℕ
  /-- Source block `< bFull` of an active top-boundary swap. -/
  topSwapSrc : ℕ
  /-- Destination unreserved tail block `< bFull` (`blkTag = 0`) of an active top-boundary swap. -/
  topSwapDst : ℕ
  /-- Intra-block swap cursor `< K` of an active top-boundary swap. -/
  topSwapCur : ℕ

namespace BlockPoolState

/-- Number of full `K`-item physical blocks `nSide / K`. -/
@[expose] def bFull (bp : BlockPoolState) : ℕ :=
  bp.nSide / bp.K

/-- Partial top-block item count `nSide % K`. -/
@[expose] def rem (bp : BlockPoolState) : ℕ :=
  bp.nSide % bp.K

/-- Total live items `q b * K + r b` in bucket `b`. -/
@[expose] def bktCount (bp : BlockPoolState) (b : ℕ) : ℕ :=
  bp.q b * bp.K + bp.r b

/-- Number of prefix items of `actBlk b` currently mapped directly by `actBlk b`. -/
@[expose] def actCur (bp : BlockPoolState) (b : ℕ) : ℕ :=
  if bp.actCode b = 0 then 0
  else if bp.actCode b ≤ bp.K then bp.actCode b - 1
  else bp.actCode b - bp.K

/-- `actCur b` never exceeds `K` whenever `actCode b ≤ 2 * K`. -/
theorem actCur_le_K {bp : BlockPoolState} {b : ℕ} (hc : bp.actCode b ≤ 2 * bp.K) :
    bp.actCur b ≤ bp.K := by
  unfold actCur; split_ifs <;> omega

/-- Any `k < actCur b` witnesses `actCode b ≠ 0`. -/
theorem actCode_ne_zero_of_lt_actCur {bp : BlockPoolState} {b k : ℕ} (hk : k < bp.actCur b) :
    bp.actCode b ≠ 0 := by
  intro hz; unfold actCur at hk; rw [ite_eq_left hz] at hk; exact Nat.not_lt_zero k hk

/-- Congruence for `actCur` when `K` and `actCode b'` agree. -/
theorem actCur_of_eq {bp' bp : BlockPoolState} {b' : ℕ}
    (hK : bp'.K = bp.K) (hac : bp'.actCode b' = bp.actCode b') :
    bp'.actCur b' = bp.actCur b' := by
  simp only [actCur, hK, hac]

/-- Evaluation of `actCur b` given `actCode b = v`. -/
theorem actCur_of_val {bp' : BlockPoolState} {b v : ℕ} (hac : bp'.actCode b = v) :
    bp'.actCur b = if v = 0 then 0 else if v ≤ bp'.K then v - 1 else v - bp'.K := by
  simp only [actCur, hac]

/-- Effective physical block under an in-progress top-boundary swap involution at offset `off`. -/
@[expose] def effBlk (bp : BlockPoolState) (P off : ℕ) : ℕ :=
  if bp.topSwapAct = 1 ∧ off < bp.topSwapCur then
    Equiv.swap bp.topSwapSrc bp.topSwapDst P
  else P

/-- `effBlk` is an involution on physical block indices for every fixed intra-block offset `off`. -/
@[simp] theorem effBlk_involutive (bp : BlockPoolState) (P off : ℕ) :
    bp.effBlk (bp.effBlk P off) off = P := by
  unfold effBlk
  split_ifs
  · exact Equiv.swap_apply_self ..
  · rfl

/-- Physical slot of tail coordinate `tIdx`. -/
@[expose] def physOfTail (bp : BlockPoolState) (tIdx : ℕ) : ℕ :=
  bp.effBlk (bp.tbPhysBlk (tIdx / bp.K)) (tIdx % bp.K) * bp.K + tIdx % bp.K

/-- Forward translation `(b, loc) ↦ p < nSide` from logical bucket coordinates to physical slots. -/
@[expose] def toPhys (bp : BlockPoolState) (b loc : ℕ) : ℕ :=
  let K := bp.K
  if loc < bp.q b * K then
    bp.effBlk (bp.slabOf b (loc / K)) (loc % K) * K + loc % K
  else
    let k := loc - bp.q b * K
    if k < bp.actCur b then
      bp.effBlk (bp.actBlk b) k * K + k
    else
      bp.physOfTail (bp.tailRing b ((bp.head b + k) % (6 * K)))

/-- For any tail index `k ≥ actCur b`, `toPhys b (q b * K + k)` evaluates via `physOfTail` on the
circular tail-ring slot `(head b + k) % (6 * K)`. -/
theorem toPhys_tailRing (bp : BlockPoolState) {b k : ℕ} (hk : bp.actCur b ≤ k) :
    bp.toPhys b (bp.q b * bp.K + k) =
      bp.physOfTail (bp.tailRing b ((bp.head b + k) % (6 * bp.K))) := by
  unfold toPhys
  dsimp only
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_right (not_lt.mpr hk)]

/-- Pointwise congruence for `toPhys b' loc'` when bucket `b'`'s local layout, `effBlk`, and
evaluated tail slot agree. -/
theorem toPhys_eq_of_bkt_eq {bp bp' : BlockPoolState} {b' loc' : ℕ}
    (hK : bp'.K = bp.K := by rfl) (hq : bp'.q b' = bp.q b' := by rfl)
    (hact : bp'.actCur b' = bp.actCur b' := by rfl)
    (hsl : loc' < bp.q b' * bp.K → bp'.slabOf b' (loc' / bp.K) = bp.slabOf b' (loc' / bp.K) :=
      by exact fun _ => rfl)
    (hab : ¬loc' < bp.q b' * bp.K → loc' - bp.q b' * bp.K < bp.actCur b' →
      bp'.actBlk b' = bp.actBlk b' := by exact fun _ _ => rfl)
    (heff : ∀ P o, bp'.effBlk P o = bp.effBlk P o := by exact fun _ _ => rfl)
    (htail : ¬loc' < bp.q b' * bp.K → ¬loc' - bp.q b' * bp.K < bp.actCur b' →
      bp'.physOfTail (bp'.tailRing b' ((bp'.head b' + (loc' - bp.q b' * bp.K)) % (6 * bp.K))) =
        bp.physOfTail (bp.tailRing b' ((bp.head b' + (loc' - bp.q b' * bp.K)) % (6 * bp.K))) :=
      by exact fun _ _ => rfl) :
    bp'.toPhys b' loc' = bp.toPhys b' loc' := by
  unfold toPhys
  dsimp only
  rw [hq, hK, hact]
  split_ifs with h1 h2
  · rw [hsl h1, heff]
  · rw [hab h1 h2, heff]
  · exact htail h1 h2

/-- Congruence for `toPhys` when layout fields and `actCur b'` agree (and `actBlk b'` agrees
whenever `loc'` lies in the active prefix). -/
theorem toPhys_eq_of_same_layout {bp bp' : BlockPoolState} {b' loc' : ℕ}
    (hact : bp'.actCur b' = bp.actCur b')
    (hab : loc' - bp.q b' * bp.K < bp.actCur b' → bp'.actBlk b' = bp.actBlk b')
    (hq : bp'.q = bp.q := by rfl) (hK : bp'.K = bp.K := by rfl)
    (hsl : bp'.slabOf = bp.slabOf := by rfl) (hhd : bp'.head = bp.head := by rfl)
    (htr : bp'.tailRing = bp.tailRing := by rfl) (heff : bp'.effBlk = bp.effBlk := by rfl)
    (hpot : bp'.physOfTail = bp.physOfTail := by rfl) :
    bp'.toPhys b' loc' = bp.toPhys b' loc' :=
  toPhys_eq_of_bkt_eq hK (congrFun hq b') hact (fun _ => congrFun (congrFun hsl b') _)
    (fun _ h2 => hab h2) (fun P o => congrFun (congrFun heff P) o)
    (fun _ _ => by rw [hpot, htr, hhd])

/-- Logical pair `(b, loc)` decoded from tail coordinate `tIdx` via `circOffset`. -/
@[expose] def ownerOfTail (bp : BlockPoolState) (tIdx : ℕ) : ℕ × ℕ :=
  let b := bp.tailOwnerBkt tIdx
  let rk := bp.tailOwnerRing tIdx
  (b, bp.q b * bp.K + circOffset (6 * bp.K) (bp.head b) rk)

/-- Inverse translation `p ↦ (b, loc)` from physical slots to logical bucket coordinates. -/
@[expose] def ownerOf (bp : BlockPoolState) (p : ℕ) : ℕ × ℕ :=
  let K := bp.K
  let off := p % K
  let P := bp.effBlk (p / K) off
  let tag := bp.blkTag P
  if tag = 1 then
    (bp.blkMeta1 P, bp.blkMeta2 P * K + off)
  else if tag = 2 then
    let b := bp.blkMeta1 P
    if off < bp.actCur b then
      (b, bp.q b * K + off)
    else
      bp.ownerOfTail (bp.blkMeta2 P * K + off)
  else
    bp.ownerOfTail (bp.blkMeta2 P * K + off)

/-- Empty `BlockPoolState` with `nSide = 0` and `tb = 0` assigned to partial top block `0`. -/
@[expose] def empty (M K maxSlabs : ℕ) : BlockPoolState where
  M := M
  K := K
  maxSlabs := maxSlabs
  nSide := 0
  q _ := 0
  r _ := 0
  head _ := 0
  actCode _ := 0
  actBlk _ := 0
  slabOf _ _ := 0
  tailRing _ _ := 0
  blkTag _ := 0
  blkMeta1 _ := 0
  blkMeta2 _ := 0
  unresLen := 0
  unresStack _ := 0
  tbHighWater := 1
  freeTbTop := 0
  freeTbStack _ := 0
  tbPhysBlk _ := 0
  tailOwnerBkt _ := 0
  tailOwnerRing _ := 0
  topSwapAct := 0
  topSwapSrc := 0
  topSwapDst := 0
  topSwapCur := 0

/-- Number of active (`actCode b ≠ 0`) buckets in `[0, M)`. -/
@[expose] def actBucketCount (bp : BlockPoolState) : ℕ :=
  ((Finset.range bp.M).filter (fun b => bp.actCode b ≠ 0)).card

/-- Forward bijection from bucket tail ring slots `k ∈ [actCur b, r b)` to live tail slots. -/
@[expose] def TailFwdInv (bp : BlockPoolState) : Prop :=
  ∀ b < bp.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
    let rk := (bp.head b + k) % (6 * bp.K)
    let tIdx := bp.tailRing b rk
    let P := bp.tbPhysBlk (tIdx / bp.K)
    tIdx < 8 * bp.M * bp.K ∧ P ≤ bp.bFull ∧ bp.blkMeta2 P = tIdx / bp.K ∧
    ((bp.blkTag P = 0 ∧ (P < bp.bFull ∨ tIdx % bp.K < bp.rem)) ∨
      (P < bp.bFull ∧ bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ tIdx % bp.K)) ∧
    bp.tailOwnerBkt tIdx = b ∧ bp.tailOwnerRing tIdx = rk

/-- Backward bijection from live tail slots `(P, off)` to bucket tail ring slots via
`circOffset`. -/
@[expose] def TailBwdInv (bp : BlockPoolState) : Prop :=
  ∀ P ≤ bp.bFull, ∀ off < bp.K, (P < bp.bFull ∨ off < bp.rem) →
    (bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off)) →
    let tIdx := bp.blkMeta2 P * bp.K + off
    let bo := bp.tailOwnerBkt tIdx
    let rk := bp.tailOwnerRing tIdx
    let k := circOffset (6 * bp.K) (bp.head bo) rk
    bo < bp.M ∧ rk < 6 * bp.K ∧ bp.actCur bo ≤ k ∧ k < bp.r bo ∧ bp.tailRing bo rk = tIdx

/-- Combined forward and backward tail-ring bijection invariant. -/
@[expose] def TailInv (bp : BlockPoolState) : Prop :=
  bp.TailFwdInv ∧ bp.TailBwdInv

/-- Tail-block ID allocator invariant tracking live IDs in `[0, tbHighWater)` and recycled IDs on
`freeTbStack[0 .. freeTbTop)`. -/
structure TbAllocInv (bp : BlockPoolState) : Prop where
  /-- Every tail-owning block (`blkTag ∈ {0, 2}`, `P ≤ bFull`) owns a live ID `< tbHighWater`. -/
  tb_fwd : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    bp.blkMeta2 P < bp.tbHighWater ∧ bp.tbPhysBlk (bp.blkMeta2 P) = P
  /-- Every entry on `freeTbStack` is `< tbHighWater` and disjoint from all live block IDs. -/
  freeTb_valid : ∀ i < bp.freeTbTop,
    bp.freeTbStack i < bp.tbHighWater ∧
    ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P ≠ bp.freeTbStack i
  /-- `freeTbStack` entries in `[0, freeTbTop)` are pairwise distinct. -/
  freeTb_inj : ∀ i < bp.freeTbTop, ∀ j < bp.freeTbTop,
    bp.freeTbStack i = bp.freeTbStack j → i = j
  /-- Allocated IDs are accounted for by recycled IDs plus live tail-owning blocks. -/
  tbHighWater_supply : bp.tbHighWater ≤ bp.freeTbTop +
    ((Finset.range (bp.bFull + 1)).filter (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).card
  /-- Allocated tail-block IDs never exceed `8 * M`. -/
  tbHighWater_le_max : bp.tbHighWater ≤ 8 * bp.M

/-- Structural validity invariant establishing the two-sided bijection `(toPhys, ownerOf)` between
`{(b, loc) | b < M ∧ loc < bktCount b}` and `[0, nSide)`. -/
structure CoreValid (bp : BlockPoolState) : Prop where
  /-- At least one bucket exists. -/
  M_pos : 1 ≤ bp.M
  /-- Slab size is at least `64`. -/
  K_ge : 64 ≤ bp.K
  /-- Per-bucket bounds on `q`, `r`, `head`, `actCode`, and `actCur`. -/
  bkt_bounds : ∀ b < bp.M,
    bp.q b ≤ bp.maxSlabs ∧ bp.r b < 6 * bp.K ∧ bp.head b < 6 * bp.K ∧
    bp.actCode b ≤ 2 * bp.K ∧ bp.actCur b ≤ bp.r b
  /-- Every full physical block has tag in `{0, 1, 2}`. -/
  blkTag_lt : ∀ P < bp.bFull, bp.blkTag P < 3
  /-- The partial top block `bFull` has tag `0` (unreserved tail). -/
  blkTag_top : bp.blkTag bp.bFull = 0
  /-- Forward bijection from `unresStack[0 .. unresLen)` to full `blkTag = 0` blocks. -/
  unres_fwd : ∀ i < bp.unresLen,
    bp.unresStack i < bp.bFull ∧ bp.blkTag (bp.unresStack i) = 0 ∧
    bp.blkMeta1 (bp.unresStack i) = i
  /-- Backward bijection from full `blkTag = 0` blocks to `unresStack[0 .. unresLen)`. -/
  unres_bwd : ∀ P < bp.bFull, bp.blkTag P = 0 →
    bp.blkMeta1 P < bp.unresLen ∧ bp.unresStack (bp.blkMeta1 P) = P
  /-- Forward bijection from `(b, vp)` (`vp < q b`) to full `blkTag = 1` blocks. -/
  slab_fwd : ∀ b < bp.M, ∀ vp < bp.q b,
    bp.slabOf b vp < bp.bFull ∧ bp.blkTag (bp.slabOf b vp) = 1 ∧
    bp.blkMeta1 (bp.slabOf b vp) = b ∧ bp.blkMeta2 (bp.slabOf b vp) = vp
  /-- Backward bijection from full `blkTag = 1` blocks to `(b, vp)`. -/
  slab_bwd : ∀ P < bp.bFull, bp.blkTag P = 1 →
    bp.blkMeta1 P < bp.M ∧ bp.blkMeta2 P < bp.q (bp.blkMeta1 P) ∧
    bp.slabOf (bp.blkMeta1 P) (bp.blkMeta2 P) = P
  /-- Forward bijection from active buckets (`actCode b ≠ 0`) to full `blkTag = 2` blocks. -/
  act_fwd : ∀ b < bp.M, bp.actCode b ≠ 0 →
    bp.actBlk b < bp.bFull ∧ bp.blkTag (bp.actBlk b) = 2 ∧ bp.blkMeta1 (bp.actBlk b) = b
  /-- Backward bijection from full `blkTag = 2` blocks to active buckets. -/
  act_bwd : ∀ P < bp.bFull, bp.blkTag P = 2 →
    bp.blkMeta1 P < bp.M ∧ bp.actCode (bp.blkMeta1 P) ≠ 0 ∧ bp.actBlk (bp.blkMeta1 P) = P
  /-- Unified tail-block ID allocator invariant. -/
  tbAlloc : bp.TbAllocInv
  /-- `topSwapAct` is a Boolean flag in `{0, 1}`. -/
  topSwap_act_le : bp.topSwapAct ≤ 1
  /-- When `topSwapAct = 1`, `topSwapCur < K`, both blocks are `< bFull` and distinct, and
  `blkTag topSwapDst = 0`. -/
  topSwap_valid : bp.topSwapAct = 1 →
    bp.topSwapCur < bp.K ∧
    bp.topSwapSrc < bp.bFull ∧
    bp.topSwapDst < bp.bFull ∧ bp.blkTag bp.topSwapDst = 0 ∧
    bp.topSwapSrc ≠ bp.topSwapDst
  /-- Forward bijection from bucket tail ring slots `k ∈ [actCur b, r b)` to live tail slots. -/
  tail_fwd : bp.TailFwdInv
  /-- Backward bijection from live tail slots `(P, off)` to bucket tail ring slots via
  `circOffset`. -/
  tail_bwd : bp.TailBwdInv

/-- Slab size `K` is positive under `CoreValid`. -/
theorem CoreValid.K_pos {bp : BlockPoolState} (hv : bp.CoreValid) : 0 < bp.K :=
  Nat.lt_of_lt_of_le (by decide) hv.K_ge

/-- Exact Euclidean decomposition `bFull * K + rem = nSide`. -/
theorem nSide_eq (bp : BlockPoolState) : bp.bFull * bp.K + bp.rem = bp.nSide := by
  unfold bFull rem
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- `empty M K maxSlabs` satisfies `CoreValid` whenever `1 ≤ M` and `64 ≤ K`. -/
theorem empty_coreValid {M K maxSlabs : ℕ} (hM : 1 ≤ M) (hK : 64 ≤ K) :
    (empty M K maxSlabs).CoreValid where
  M_pos := hM
  K_ge := hK
  bkt_bounds _ _ := ⟨Nat.zero_le _, by dsimp [empty]; omega, by dsimp [empty]; omega,
    Nat.zero_le _, le_rfl⟩
  blkTag_lt _ hP := by simp [empty, bFull] at hP
  blkTag_top := rfl
  unres_fwd _ hi := absurd hi (Nat.not_lt_zero _)
  unres_bwd _ hP := by simp [empty, bFull] at hP
  slab_fwd _ _ _ hvp := absurd hvp (Nat.not_lt_zero _)
  slab_bwd _ hP := by simp [empty, bFull] at hP
  act_fwd _ _ hne := absurd rfl hne
  act_bwd _ hP := by simp [empty, bFull] at hP
  tbAlloc :=
    { tb_fwd P hP _ := by
        obtain rfl : P = 0 := by simp only [empty, bFull, Nat.zero_div] at hP; omega
        exact ⟨Nat.zero_lt_one, rfl⟩
      freeTb_valid _ hi := absurd hi (Nat.not_lt_zero _)
      freeTb_inj _ hi := absurd hi (Nat.not_lt_zero _)
      tbHighWater_supply := by simp [empty, bFull]
      tbHighWater_le_max := by dsimp [empty]; omega }
  topSwap_act_le := Nat.zero_le 1
  topSwap_valid h := by simp [empty] at h
  tail_fwd _ _ _ _ hk := absurd hk (Nat.not_lt_zero _)
  tail_bwd _ _ _ _ hlt _ := by simp [empty, bFull, rem] at hlt

/-- `effBlk` maps full physical blocks `< bFull` into `< bFull`. -/
theorem CoreValid.effBlk_lt_bFull {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P < bp.bFull) (off : ℕ) :
    bp.effBlk P off < bp.bFull := by
  unfold effBlk
  by_cases hc : bp.topSwapAct = 1 ∧ off < bp.topSwapCur
  · obtain ⟨_, hsrc, hdst, _, _⟩ := hv.topSwap_valid hc.1
    rw [ite_eq_left hc, Equiv.swap_apply_def]; split_ifs <;> assumption
  · rw [ite_eq_right hc]; exact hP

/-- `effBlk` fixes the partial top block `bFull`. -/
theorem CoreValid.effBlk_bFull {bp : BlockPoolState} (hv : bp.CoreValid) (off : ℕ) :
    bp.effBlk bp.bFull off = bp.bFull := by
  unfold effBlk
  by_cases hc : bp.topSwapAct = 1 ∧ off < bp.topSwapCur
  · obtain ⟨_, hsrc, hdst, _, _⟩ := hv.topSwap_valid hc.1
    rw [ite_eq_left hc, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hsrc).symm (ne_of_lt hdst).symm]
  · exact ite_eq_right hc

private theorem CoreValid.unresStack_inj {bp : BlockPoolState} (hv : bp.CoreValid)
    {i j : ℕ} (hi : i < bp.unresLen) (hj : j < bp.unresLen)
    (heq : bp.unresStack i = bp.unresStack j) : i = j := by
  have h1 := (hv.unres_fwd i hi).2.2
  rw [heq, (hv.unres_fwd j hj).2.2] at h1
  exact h1.symm

/-- Unreserved stack length cannot exceed `bFull` under `CoreValid`. -/
theorem CoreValid.unresLen_le_bFull {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.unresLen ≤ bp.bFull := by
  simpa only [card_range] using Finset.card_le_card_of_injOn bp.unresStack
    (fun i hi => mem_coe.mpr (mem_range.mpr (hv.unres_fwd i (mem_range.mp hi)).1))
    (fun _ hi _ hj => hv.unresStack_inj (mem_range.mp hi) (mem_range.mp hj))

/-- Free tail-block stack height cannot exceed `8 * bp.M` under `CoreValid`. -/
theorem CoreValid.freeTbTop_le_max {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.freeTbTop ≤ 8 * bp.M := by
  simpa only [card_range] using Finset.card_le_card_of_injOn bp.freeTbStack
    (fun i hi => mem_coe.mpr (mem_range.mpr
      ((hv.tbAlloc.freeTb_valid i (mem_range.mp hi)).1.trans_le hv.tbAlloc.tbHighWater_le_max)))
    (fun i hi j hj => hv.tbAlloc.freeTb_inj i (mem_range.mp hi) j (mem_range.mp hj))

/-- `bp.bFull < maxBlks` whenever `bp.nSide < maxBlks * bp.K`. -/
theorem CoreValid.bFull_lt_maxBlks {bp : BlockPoolState} (hv : bp.CoreValid)
    {maxBlks : ℕ} (hns : bp.nSide < maxBlks * bp.K) : bp.bFull < maxBlks :=
  (Nat.div_lt_iff_lt_mul hv.K_pos).mpr hns

/-- `toPhys b loc` lies strictly below `nSide` for every live `(b, loc)`. -/
theorem CoreValid.toPhys_lt {bp : BlockPoolState} (hv : bp.CoreValid)
    {b loc : ℕ} (hb : b < bp.M) (hloc : loc < bp.bktCount b) :
    bp.toPhys b loc < bp.nSide := by
  have hK := hv.K_pos
  have hn := bp.nSide_eq
  have hslot {Q o : ℕ} (hQ : Q < bp.bFull) (ho : o < bp.K) :
      bp.effBlk Q o * bp.K + o < bp.nSide := by stride_omega [hv.effBlk_lt_bFull hQ o]
  unfold toPhys
  dsimp only
  split_ifs with hslab hact
  · exact hslot (hv.slab_fwd b hb (loc / bp.K) ((Nat.div_lt_iff_lt_mul hK).mpr hslab)).1
      (Nat.mod_lt loc hK)
  · exact hslot (hv.act_fwd b hb (actCode_ne_zero_of_lt_actCur hact)).1
      (hact.trans_le (actCur_le_K (hv.bkt_bounds b hb).2.2.2.1))
  · obtain ⟨_, hP_le, _, hkind, _, _⟩ :=
      hv.tail_fwd b hb _ (Nat.le_of_not_lt hact) (by grind [bktCount])
    set tIdx := bp.tailRing b ((bp.head b + (loc - bp.q b * bp.K)) % (6 * bp.K))
    unfold physOfTail
    by_cases hP_lt : bp.tbPhysBlk (tIdx / bp.K) < bp.bFull
    · exact hslot hP_lt (Nat.mod_lt tIdx hK)
    · rw [show bp.tbPhysBlk (tIdx / bp.K) = bp.bFull by omega, hv.effBlk_bFull]
      rcases hkind with ⟨_, h | h⟩ | ⟨h, _, _⟩ <;> omega

private theorem ownerOf_effBlk_slot (bp : BlockPoolState) {P off : ℕ} (hoff : off < bp.K) :
    bp.ownerOf (bp.effBlk P off * bp.K + off) =
      if bp.blkTag P = 1 then
        (bp.blkMeta1 P, bp.blkMeta2 P * bp.K + off)
      else if bp.blkTag P = 2 then
        if off < bp.actCur (bp.blkMeta1 P) then
          (bp.blkMeta1 P, bp.q (bp.blkMeta1 P) * bp.K + off)
        else bp.ownerOfTail (bp.blkMeta2 P * bp.K + off)
      else bp.ownerOfTail (bp.blkMeta2 P * bp.K + off) := by
  unfold ownerOf
  dsimp only
  rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff, effBlk_involutive]

/-- Left inverse law `ownerOf (toPhys b loc) = (b, loc)` for every live `(b, loc)`. -/
theorem CoreValid.ownerOf_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    {b loc : ℕ} (hb : b < bp.M) (hloc : loc < bp.bktCount b) :
    bp.ownerOf (bp.toPhys b loc) = (b, loc) := by
  have hK := hv.K_pos
  obtain ⟨_, hr_lt, _, hc_le, _⟩ := hv.bkt_bounds b hb
  unfold toPhys
  dsimp only
  split_ifs with hslab hact
  · obtain ⟨_, htag, hm1, hm2⟩ :=
      hv.slab_fwd b hb (loc / bp.K) ((Nat.div_lt_iff_lt_mul hK).mpr hslab)
    rw [ownerOf_effBlk_slot bp (Nat.mod_lt loc hK), htag, ite_eq_left rfl, hm1, hm2]
    exact Prod.ext rfl (Nat.div_add_mod' loc bp.K)
  · obtain ⟨_, htag, hm1⟩ := hv.act_fwd b hb (actCode_ne_zero_of_lt_actCur hact)
    rw [ownerOf_effBlk_slot bp (hact.trans_le (actCur_le_K hc_le)), htag,
      ite_eq_right (by decide), ite_eq_left rfl, hm1, ite_eq_left hact,
      Nat.add_sub_of_le (Nat.le_of_not_lt hslab)]
  · have hk_lt_r : loc - bp.q b * bp.K < bp.r b := by grind [bktCount]
    obtain ⟨_, _, hm2, hkind, hob, hor⟩ := hv.tail_fwd b hb _ (Nat.le_of_not_lt hact) hk_lt_r
    set tIdx := bp.tailRing b ((bp.head b + (loc - bp.q b * bp.K)) % (6 * bp.K))
    have htail : bp.ownerOfTail (bp.blkMeta2 (bp.tbPhysBlk (tIdx / bp.K)) * bp.K + tIdx % bp.K) =
        (b, loc) := by
      rw [hm2, Nat.div_add_mod']
      unfold ownerOfTail
      dsimp only
      rw [hob, hor, circOffset_add_mod (hk_lt_r.trans hr_lt),
        Nat.add_sub_of_le (Nat.le_of_not_lt hslab)]
    unfold physOfTail
    rw [ownerOf_effBlk_slot bp (Nat.mod_lt tIdx hK)]
    rcases hkind with ⟨ht0, _⟩ | ⟨_, ht2, hge_cur⟩
    · simp only [ht0, Nat.zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat, htail]
    · simp only [ht2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, not_lt.mpr hge_cur, htail]

private theorem CoreValid.ownerOfTail_bounds_and_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    {p P : ℕ} (hP_inv : bp.effBlk P (p % bp.K) = p / bp.K)
    (hP_le : P ≤ bp.bFull) (hP_dom : P < bp.bFull ∨ p % bp.K < bp.rem)
    (hor : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ p % bp.K)) :
    let ow := bp.ownerOfTail (bp.blkMeta2 P * bp.K + p % bp.K)
    ow.1 < bp.M ∧ ow.2 < bp.bktCount ow.1 ∧ bp.toPhys ow.1 ow.2 = p := by
  have hoff : p % bp.K < bp.K := Nat.mod_lt p hv.K_pos
  obtain ⟨hb, hrk, hk_ge, hk_lt, htr⟩ := hv.tail_bwd P hP_le (p % bp.K) hoff hP_dom hor
  refine ⟨hb, ?_, ?_⟩
  · unfold bktCount ownerOfTail
    dsimp only
    omega
  · dsimp only [ownerOfTail]
    rw [bp.toPhys_tailRing hk_ge, add_circOffset_mod hrk, htr]
    unfold physOfTail
    rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      (hv.tbAlloc.tb_fwd P hP_le (hor.imp id And.left)).2, hP_inv, Nat.mul_comm, Nat.div_add_mod]

/-- Right inverse and range bounds for `ownerOf p` on `[0, nSide)`. -/
theorem CoreValid.ownerOf_bounds_and_toPhys {bp : BlockPoolState} (hv : bp.CoreValid)
    {p : ℕ} (hp : p < bp.nSide) :
    (bp.ownerOf p).1 < bp.M ∧
    (bp.ownerOf p).2 < bp.bktCount (bp.ownerOf p).1 ∧
    bp.toPhys (bp.ownerOf p).1 (bp.ownerOf p).2 = p := by
  have hK := hv.K_pos
  have hn := bp.nSide_eq
  set off := p % bp.K
  have hoff : off < bp.K := Nat.mod_lt p hK
  have hp_re : (p / bp.K) * bp.K + off = p := Nat.div_add_mod' p bp.K
  set P := bp.effBlk (p / bp.K) off
  have hP_inv : bp.effBlk P off = p / bp.K := effBlk_involutive bp (p / bp.K) off
  have hP_dom : P ≤ bp.bFull ∧ (P < bp.bFull ∨ off < bp.rem) := by
    by_cases hlt : p < bp.bFull * bp.K
    · have h1 := hv.effBlk_lt_bFull ((Nat.div_lt_iff_lt_mul hK).mpr hlt) off
      exact ⟨h1.le, Or.inl h1⟩
    · have heq : p / bp.K = bp.bFull := by
        stride_omega [show bp.rem < bp.K from Nat.mod_lt bp.nSide hK]
      have hP_eq : P = bp.bFull := by simp only [P, heq, hv.effBlk_bFull]
      exact ⟨hP_eq.le, Or.inr (by rw [heq] at hp_re; omega)⟩
  have hP_lt_of_ne0 : bp.blkTag P ≠ 0 → P < bp.bFull := fun hne =>
    lt_of_le_of_ne hP_dom.1 fun he => hne (he ▸ hv.blkTag_top)
  have hown := ownerOf_effBlk_slot bp (P := P) hoff
  rw [hP_inv, hp_re] at hown
  rw [hown]
  split_ifs with htag1 htag2 hlt_cur <;> try dsimp only
  · obtain ⟨hb, hvp, hslab⟩ := hv.slab_bwd P (hP_lt_of_ne0 (by omega)) htag1
    have hloc_s : bp.blkMeta2 P * bp.K + off < bp.q (bp.blkMeta1 P) * bp.K := by stride_omega
    refine ⟨hb, by unfold bktCount; omega, ?_⟩
    unfold toPhys
    rw [ite_eq_left hloc_s, Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      hslab, hP_inv, hp_re]
  · obtain ⟨hb, _, hact⟩ := hv.act_bwd P (hP_lt_of_ne0 (by omega)) htag2
    have hcur_r := (hv.bkt_bounds _ hb).2.2.2.2
    refine ⟨hb, by unfold bktCount; omega, ?_⟩
    unfold toPhys
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left hlt_cur, hact, hP_inv, hp_re]
  · exact hv.ownerOfTail_bounds_and_toPhys hP_inv hP_dom.1 hP_dom.2
      (Or.inr ⟨htag2, Nat.le_of_not_lt hlt_cur⟩)
  · exact hv.ownerOfTail_bounds_and_toPhys hP_inv hP_dom.1 hP_dom.2 (Or.inl (by
      by_contra hne
      have := hv.blkTag_lt P (hP_lt_of_ne0 hne)
      omega))

/-- Cross-bucket injectivity of `toPhys` on live `(b, loc)` pairs. -/
theorem CoreValid.toPhys_inj {bp : BlockPoolState} (hv : bp.CoreValid)
    {b₁ loc₁ b₂ loc₂ : ℕ} (hb₁ : b₁ < bp.M) (hl₁ : loc₁ < bp.bktCount b₁)
    (hb₂ : b₂ < bp.M) (hl₂ : loc₂ < bp.bktCount b₂)
    (heq : bp.toPhys b₁ loc₁ = bp.toPhys b₂ loc₂) :
    b₁ = b₂ ∧ loc₁ = loc₂ := by
  have h1 := hv.ownerOf_toPhys hb₁ hl₁
  rw [heq, hv.ownerOf_toPhys hb₂ hl₂] at h1
  exact Prod.mk.inj h1.symm

/-- Total live items across all `M` buckets equals `nSide`. -/
theorem CoreValid.sum_bktCount_eq_nSide {bp : BlockPoolState} (hv : bp.CoreValid) :
    ∑ b ∈ Finset.range bp.M, bp.bktCount b = bp.nSide := by
  have hcard : ((Finset.range bp.M).sigma (fun b => Finset.range (bp.bktCount b))).card =
      (Finset.range bp.nSide).card :=
    Finset.card_nbij' (fun x => bp.toPhys x.1 x.2) (fun p => ⟨(bp.ownerOf p).1, (bp.ownerOf p).2⟩)
      (fun _ hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx ⊢
        exact hv.toPhys_lt hx.1 hx.2)
      (fun p hp => by
        obtain ⟨hb, hl, _⟩ := hv.ownerOf_bounds_and_toPhys (mem_range.mp hp)
        simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨hb, hl⟩)
      (fun ⟨_, _⟩ hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx
        have h := hv.ownerOf_toPhys hx.1 hx.2
        exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => (hv.ownerOf_bounds_and_toPhys (mem_range.mp hp)).2.2)
  simpa only [card_sigma, card_range] using hcard

private theorem CoreValid.card_blkTag_zero {bp : BlockPoolState} (hv : bp.CoreValid) :
    ((Finset.range bp.bFull).filter (fun P => bp.blkTag P = 0)).card = bp.unresLen := by
  simpa only [card_range] using (Finset.card_nbij' (s := Finset.range bp.unresLen)
    (t := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 0)) bp.unresStack bp.blkMeta1
    (fun i hi => by
      obtain ⟨h1, h2, _⟩ := hv.unres_fwd i (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr h1, h2⟩)
    (fun P hP => mem_range.mpr (hv.unres_bwd P (mem_range.mp (mem_filter.mp hP).1)
      (mem_filter.mp hP).2).1)
    (fun i hi => (hv.unres_fwd i (mem_range.mp hi)).2.2)
    (fun P hP => (hv.unres_bwd P (mem_range.mp (mem_filter.mp hP).1)
      (mem_filter.mp hP).2).2)).symm

private theorem CoreValid.card_blkTag_two {bp : BlockPoolState} (hv : bp.CoreValid) :
    ((Finset.range bp.bFull).filter (fun P => bp.blkTag P = 2)).card = bp.actBucketCount :=
  (Finset.card_nbij' (s := (Finset.range bp.M).filter (fun b => bp.actCode b ≠ 0))
    (t := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 2)) bp.actBlk bp.blkMeta1
    (fun b hb => by
      obtain ⟨h1, h2, _⟩ := hv.act_fwd b (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_range.mpr h1, h2⟩)
    (fun P hP => by
      obtain ⟨hb, hne, _⟩ := hv.act_bwd P (mem_range.mp (mem_filter.mp hP).1) (mem_filter.mp hP).2
      exact mem_filter.mpr ⟨mem_range.mpr hb, hne⟩)
    (fun b hb => (hv.act_fwd b (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2).2.2)
    (fun P hP => (hv.act_bwd P (mem_range.mp (mem_filter.mp hP).1) (mem_filter.mp hP).2).2.2)).symm

private theorem CoreValid.bFull_eq_block_sum {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.bFull = bp.unresLen + (∑ b ∈ Finset.range bp.M, bp.q b) + bp.actBucketCount := by
  set S0 := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 0)
  set S1 := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 1)
  set S2 := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 2)
  have hc1 : S1.card = ∑ b ∈ Finset.range bp.M, bp.q b := by
    simpa only [card_sigma, card_range] using (Finset.card_nbij'
      (s := (Finset.range bp.M).sigma (fun b => Finset.range (bp.q b)))
      (t := S1) (fun x => bp.slabOf x.1 x.2) (fun P => ⟨bp.blkMeta1 P, bp.blkMeta2 P⟩)
      (fun x hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx
        obtain ⟨h1, h2, _, _⟩ := hv.slab_fwd x.1 hx.1 x.2 hx.2
        exact mem_filter.mpr ⟨mem_range.mpr h1, h2⟩)
      (fun P hP => by
        obtain ⟨hb, hvp, _⟩ := hv.slab_bwd P (mem_range.mp (mem_filter.mp hP).1)
          (mem_filter.mp hP).2
        simp only [mem_coe, mem_sigma, mem_range]
        exact ⟨hb, hvp⟩)
      (fun ⟨b, v⟩ hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx
        obtain ⟨_, _, hb, hv'⟩ := hv.slab_fwd b hx.1 v hx.2
        exact Sigma.ext hb (heq_of_eq hv'))
      (fun P hP => (hv.slab_bwd P (mem_range.mp (mem_filter.mp hP).1)
        (mem_filter.mp hP).2).2.2)).symm
  have hd01 : Disjoint S0 S1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd01_2 : Disjoint (S0 ∪ S1) S2 :=
    disjoint_union_left.mpr ⟨disjoint_filter.mpr fun _ _ h0 h2 => by omega,
      disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  have hunion : S0 ∪ S1 ∪ S2 = Finset.range bp.bFull := by
    ext P
    simp only [S0, S1, S2, mem_union, mem_filter, mem_range]
    exact ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h,
      fun h => by have := hv.blkTag_lt P h; omega⟩
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hd01_2, card_union_of_disjoint hd01, card_range,
    hv.card_blkTag_zero, hc1, hv.card_blkTag_two] at hcard
  exact hcard.symm

/-- Exact tail-slot conservation `∑ b ∈ range M, r b = (unresLen + actBucketCount) * K + rem`. -/
theorem CoreValid.sum_r_eq_tail_supply {bp : BlockPoolState} (hv : bp.CoreValid) :
    ∑ b ∈ Finset.range bp.M, bp.r b =
      (bp.unresLen + bp.actBucketCount) * bp.K + bp.rem := by
  have hsum := hv.sum_bktCount_eq_nSide
  unfold bktCount at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← bp.nSide_eq, hv.bFull_eq_block_sum] at hsum
  linarith

private theorem CoreValid.tail_block_card_lt {bp : BlockPoolState} (hv : bp.CoreValid) :
    ((Finset.range (bp.bFull + 1)).filter
      (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).card =
      bp.unresLen + bp.actBucketCount + 1 ∧
    bp.unresLen + bp.actBucketCount + 1 < 8 * bp.M := by
  have hK := hv.K_pos
  have hM := hv.M_pos
  have hcard_eq : ((Finset.range (bp.bFull + 1)).filter
      (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).card =
      bp.unresLen + bp.actBucketCount + 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [hv.blkTag_top, true_or, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    set S0 := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 0)
    set S2 := (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 2)
    have hsplit : (Finset.range bp.bFull).filter (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2) =
        S0 ∪ S2 := by ext P; simp [S0, S2, and_or_left]
    rw [hsplit, card_union_of_disjoint (disjoint_filter.mpr fun _ _ h0 h2 => by omega),
      hv.card_blkTag_zero, hv.card_blkTag_two]
  refine ⟨hcard_eq, ?_⟩
  have hsum_lt : ∑ b ∈ Finset.range bp.M, bp.r b < bp.M * (6 * bp.K) := by
    simpa using Finset.sum_lt_card_mul ⟨0, mem_range.mpr (by omega)⟩ fun b hb =>
      (hv.bkt_bounds b (mem_range.mp hb)).2.1
  rw [hv.sum_r_eq_tail_supply, show bp.M * (6 * bp.K) = (6 * bp.M) * bp.K by ac_rfl] at hsum_lt
  stride_omega

private theorem CoreValid.exists_unresStack_not_mem {bp : BlockPoolState} (hv : bp.CoreValid)
    {k : ℕ} {bad : Finset ℕ} (hk : k ≤ bp.unresLen) (hbad : bad.card < k) :
    ∃ i < k, bp.unresStack i ∉ bad := by
  have hinj : Set.InjOn bp.unresStack ↑(Finset.range k) := fun _ h₁ _ h₂ =>
    hv.unresStack_inj ((mem_range.mp h₁).trans_le hk) ((mem_range.mp h₂).trans_le hk)
  have hlt : bad.card < ((Finset.range k).image bp.unresStack).card := by
    rwa [card_image_of_injOn hinj, card_range]
  obtain ⟨_, hP_mem, hP_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hP_mem
  exact ⟨i, mem_range.mp hi, hP_not⟩

private def findBoundedIdx (k : ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range k).find? p).getD (k - 1)

private theorem findBoundedIdx_spec {k : ℕ} {p : ℕ → Bool} {i : ℕ} (hi : i < k)
    (hpi : p i = true) :
    let idx := findBoundedIdx k p
    idx < k ∧ p idx = true := by
  unfold findBoundedIdx
  cases h : (List.range k).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    rw [hpi] at hfalse
    exact absurd hfalse (by decide)
  | some j =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), List.find?_some h⟩

private theorem findBoundedIdx_eq_of_first {k i : ℕ} {p : ℕ → Bool}
    (hi : i < k) (hpi : p i = true) (hmin : ∀ j < i, p j = false) :
    findBoundedIdx k p = i := by
  unfold findBoundedIdx
  have hfind : (List.range k).find? p = some i := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨hpi, i, by simpa only [List.length_range] using hi,
      by simp only [List.getElem_range],
      fun j hj => by simp only [List.getElem_range, hmin j hj, Bool.not_false]⟩
  rw [hfind, Option.getD_some]

private theorem findBoundedIdx_eq_fallback {k : ℕ} {p : ℕ → Bool}
    (hnone : ∀ j < k, p j = false) :
    findBoundedIdx k p = k - 1 := by
  unfold findBoundedIdx
  rw [List.find?_eq_none.mpr fun j hj => by rw [hnone j (List.mem_range.mp hj)]; decide,
    Option.getD_none]

/-- Deterministic 5-slot pigeonhole finder for promotion choosing the least `i < 5` with
`i < unresLen` and `unresStack i + 3 ≤ bFull` that avoids live top-boundary swap endpoints
(`topSwapSrc`, `topSwapDst`) whenever `topSwapAct ≠ 0`; returns the raw fallback `4` when no
candidate `i < 5` satisfies the predicate. -/
def findPromoteIdx (bp : BlockPoolState) : ℕ :=
  findBoundedIdx 5 fun i =>
    decide (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc)))

/-- Minimum-index law for `findPromoteIdx`: if `i < 5` is the least index satisfying the promotion
candidate predicate, then `bp.findPromoteIdx = i`. -/
theorem findPromoteIdx_eq_of_first (bp : BlockPoolState) {i : ℕ} (hi : i < 5)
    (hgood : i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc)))
    (hmin : ∀ j < i, ¬(j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack j ≠ bp.topSwapDst ∧ bp.unresStack j ≠ bp.topSwapSrc)))) :
    bp.findPromoteIdx = i :=
  findBoundedIdx_eq_of_first hi (decide_eq_true hgood) fun j hj => decide_eq_false (hmin j hj)

/-- Fallback law for `findPromoteIdx`: if no `j < 5` satisfies the promotion candidate predicate,
then `bp.findPromoteIdx = 4`. -/
theorem findPromoteIdx_eq_fallback (bp : BlockPoolState)
    (hnone : ∀ j < 5, ¬(j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack j ≠ bp.topSwapDst ∧ bp.unresStack j ≠ bp.topSwapSrc)))) :
    bp.findPromoteIdx = 4 :=
  findBoundedIdx_eq_fallback fun j hj => decide_eq_false (hnone j hj)

/-- When `5 ≤ unresLen`, `findPromoteIdx` returns `idx < 5` satisfying `unresStack idx + 3 ≤ bFull`
and avoiding live top-boundary swap endpoints (`topSwapSrc`, `topSwapDst`) whenever
`topSwapAct ≠ 0`. -/
theorem CoreValid.findPromoteIdx_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    (h5 : 5 ≤ bp.unresLen) :
    let idx := bp.findPromoteIdx
    idx < 5 ∧ idx < bp.unresLen ∧
    bp.unresStack idx + 3 ≤ bp.bFull ∧
    (bp.topSwapAct = 0 ∨
      (bp.unresStack idx ≠ bp.topSwapDst ∧ bp.unresStack idx ≠ bp.topSwapSrc)) := by
  set bad : Finset ℕ := {bp.bFull - 2, bp.bFull - 1, bp.topSwapDst, bp.topSwapSrc}
  have hbad : bad.card < 5 := (card_le_four ..).trans_lt (by decide)
  obtain ⟨i, hi5, hi_not⟩ := hv.exists_unresStack_not_mem h5 hbad
  have hi_lt := (hv.unres_fwd i (by omega)).1
  simp only [bad, mem_insert, mem_singleton, not_or] at hi_not
  unfold findPromoteIdx
  simpa only [decide_eq_true_eq] using findBoundedIdx_spec
    (p := fun j => decide (j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack j ≠ bp.topSwapDst ∧ bp.unresStack j ≠ bp.topSwapSrc))))
    hi5 (decide_eq_true ⟨by omega, by omega, Or.inr ⟨hi_not.2.2.1, hi_not.2.2.2⟩⟩)

/-- Deterministic 3-slot pigeonhole finder for top-boundary swaps choosing the least `i < 3` with
`i < unresLen` and `unresStack i + 3 ≤ bFull`; returns the raw fallback `2` when no candidate
`i < 3` satisfies the predicate. -/
def findTopSwapIdx (bp : BlockPoolState) : ℕ :=
  findBoundedIdx 3 fun i => decide (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull)

/-- Minimum-index law for `findTopSwapIdx`: if `i < 3` is the least index satisfying the top-swap
candidate predicate, then `bp.findTopSwapIdx = i`. -/
theorem findTopSwapIdx_eq_of_first (bp : BlockPoolState) {i : ℕ} (hi : i < 3)
    (hgood : i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull)
    (hmin : ∀ j < i, ¬(j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull)) :
    bp.findTopSwapIdx = i :=
  findBoundedIdx_eq_of_first hi (decide_eq_true hgood) fun j hj => decide_eq_false (hmin j hj)

/-- Fallback law for `findTopSwapIdx`: if no `j < 3` satisfies the top-swap candidate predicate,
then `bp.findTopSwapIdx = 2`. -/
theorem findTopSwapIdx_eq_fallback (bp : BlockPoolState)
    (hnone : ∀ j < 3, ¬(j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull)) :
    bp.findTopSwapIdx = 2 :=
  findBoundedIdx_eq_fallback fun j hj => decide_eq_false (hnone j hj)

/-- When `3 ≤ unresLen`, `findTopSwapIdx` returns `idx < 3` with `unresStack idx + 3 ≤ bFull`. -/
theorem CoreValid.findTopSwapIdx_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    (h3 : 3 ≤ bp.unresLen) :
    let idx := bp.findTopSwapIdx
    idx < 3 ∧ idx < bp.unresLen ∧ bp.unresStack idx + 3 ≤ bp.bFull := by
  set bad : Finset ℕ := {bp.bFull - 2, bp.bFull - 1}
  have hbad : bad.card < 3 := (card_le_two ..).trans_lt (by decide)
  obtain ⟨i, hi3, hi_not⟩ := hv.exists_unresStack_not_mem h3 hbad
  have hi_lt := (hv.unres_fwd i (by omega)).1
  simp only [bad, mem_insert, mem_singleton, not_or] at hi_not
  unfold findTopSwapIdx
  simpa only [decide_eq_true_eq] using findBoundedIdx_spec
    (p := fun j => decide (j < bp.unresLen ∧ bp.unresStack j + 3 ≤ bp.bFull))
    hi3 (decide_eq_true (by omega))

/-- Predicate stating that `tIdx` is currently a live tail coordinate of `bp`. -/
@[expose] def LiveTail (bp : BlockPoolState) (tIdx : ℕ) : Prop :=
  ∃ b < bp.M, ∃ k, bp.actCur b ≤ k ∧ k < bp.r b ∧
    bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = tIdx

/-- Every live tail-block item index lies strictly below `8 * bp.M * bp.K`. -/
theorem CoreValid.liveTail_lt {bp : BlockPoolState} (hv : bp.CoreValid)
    {t : ℕ} (ht : bp.LiveTail t) : t < 8 * bp.M * bp.K := by
  obtain ⟨b, hb, k, hk_ge, hk_lt, htr⟩ := ht
  have htf := hv.tail_fwd b hb k hk_ge hk_lt
  dsimp only at htf
  rw [htr] at htf
  exact htf.1

private theorem CoreValid.physOfTail_lt_of_live {bp : BlockPoolState} (hv : bp.CoreValid)
    {tIdx : ℕ} (ht : bp.LiveTail tIdx) :
    bp.physOfTail tIdx < bp.nSide := by
  obtain ⟨b, hb, k, hk_ge, hk_lt, htr⟩ := ht
  rw [← htr, ← bp.toPhys_tailRing hk_ge]
  exact hv.toPhys_lt hb (by unfold bktCount; omega)

private theorem CoreValid.physOfTail_inj_of_live {bp : BlockPoolState} (hv : bp.CoreValid)
    {t₁ t₂ : ℕ} (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂)
    (heq : bp.physOfTail t₁ = bp.physOfTail t₂) :
    t₁ = t₂ := by
  obtain ⟨b₁, hb₁, k₁, hge₁, hlt₁, htr₁⟩ := ht₁
  obtain ⟨b₂, hb₂, k₂, hge₂, hlt₂, htr₂⟩ := ht₂
  have htp : bp.toPhys b₁ (bp.q b₁ * bp.K + k₁) = bp.toPhys b₂ (bp.q b₂ * bp.K + k₂) := by
    rw [bp.toPhys_tailRing hge₁, bp.toPhys_tailRing hge₂, htr₁, htr₂, heq]
  obtain ⟨rfl, hloc⟩ :=
    hv.toPhys_inj hb₁ (by unfold bktCount; omega) hb₂ (by unfold bktCount; omega) htp
  have hk : k₁ = k₂ := Nat.add_left_cancel hloc
  rw [← htr₁, ← htr₂, hk]

/-- Bind bucket `b`'s tail ring slot `rk` to tail coordinate `tIdx` and record its reverse owner
`(tailOwnerBkt, tailOwnerRing)`. -/
@[expose] def bindTailSlot (bp : BlockPoolState) (b rk tIdx : ℕ) : BlockPoolState :=
  { bp with
    tailRing := Function.update bp.tailRing b (Function.update (bp.tailRing b) rk tIdx)
    tailOwnerBkt := Function.update bp.tailOwnerBkt tIdx b
    tailOwnerRing := Function.update bp.tailOwnerRing tIdx rk }

/-- Swap two live tail coordinates `t₁, t₂`, swapping their physical slots (`≤ 1` swap) and their
`(tailRing, tailOwnerBkt, tailOwnerRing)` pointers without changing any `(b, loc)` index. -/
@[expose] def swapTailCoords (bp : BlockPoolState) (t₁ t₂ : ℕ) :
    BlockPoolState × Option PhysSwap :=
  if t₁ = t₂ then
    (bp, none)
  else
    let bp' := (bp.bindTailSlot (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁) t₂).bindTailSlot
      (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁
    (bp', some ⟨bp.physOfTail t₁, bp.physOfTail t₂⟩)

/-- `swapTailCoords` on equal tail coordinates is a no-op emitting no swap. -/
theorem swapTailCoords_self (bp : BlockPoolState) (t : ℕ) :
    bp.swapTailCoords t t = (bp, none) := by
  unfold swapTailCoords
  exact ite_eq_left rfl

/-- Observable swap emitted by `swapTailCoords t₁ t₂`. -/
theorem swapTailCoords_snd (bp : BlockPoolState) (t₁ t₂ : ℕ) :
    (bp.swapTailCoords t₁ t₂).2 =
      if t₁ = t₂ then none else some ⟨bp.physOfTail t₁, bp.physOfTail t₂⟩ := by
  unfold swapTailCoords
  split_ifs <;> rfl

/-- Named frame of all fields preserved verbatim from `bp` to `bp' = (bp.swapTailCoords t₁ t₂).1`.
-/
structure SwapTailCoordsFrame (bp bp' : BlockPoolState) : Prop where
  /-- Bucket count `M` is preserved. -/
  M : bp'.M = bp.M
  /-- Slab size `K` is preserved. -/
  K : bp'.K = bp.K
  /-- Per-bucket slab capacity `maxSlabs` is preserved. -/
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  /-- Live slot count `nSide` is preserved. -/
  nSide : bp'.nSide = bp.nSide
  /-- Committed slab count map `q` is preserved. -/
  q : bp'.q = bp.q
  /-- Tail length map `r` is preserved. -/
  r : bp'.r = bp.r
  /-- Tail ring head map `head` is preserved. -/
  head : bp'.head = bp.head
  /-- Active job code map `actCode` is preserved. -/
  actCode : bp'.actCode = bp.actCode
  /-- Active block map `actBlk` is preserved. -/
  actBlk : bp'.actBlk = bp.actBlk
  /-- Slab directory `slabOf` is preserved. -/
  slabOf : bp'.slabOf = bp.slabOf
  /-- Block tag table `blkTag` is preserved. -/
  blkTag : bp'.blkTag = bp.blkTag
  /-- First block metadata table `blkMeta1` is preserved. -/
  blkMeta1 : bp'.blkMeta1 = bp.blkMeta1
  /-- Second block metadata table `blkMeta2` is preserved. -/
  blkMeta2 : bp'.blkMeta2 = bp.blkMeta2
  /-- Unreserved stack length `unresLen` is preserved. -/
  unresLen : bp'.unresLen = bp.unresLen
  /-- Unreserved stack `unresStack` is preserved. -/
  unresStack : bp'.unresStack = bp.unresStack
  /-- Tail-block ID high-water mark `tbHighWater` is preserved. -/
  tbHighWater : bp'.tbHighWater = bp.tbHighWater
  /-- Free tail-block stack pointer `freeTbTop` is preserved. -/
  freeTbTop : bp'.freeTbTop = bp.freeTbTop
  /-- Free tail-block stack `freeTbStack` is preserved. -/
  freeTbStack : bp'.freeTbStack = bp.freeTbStack
  /-- Tail-block owner block map `tbPhysBlk` is preserved. -/
  tbPhysBlk : bp'.tbPhysBlk = bp.tbPhysBlk
  /-- Top-boundary swap active flag `topSwapAct` is preserved. -/
  topSwapAct : bp'.topSwapAct = bp.topSwapAct
  /-- Top-boundary swap source `topSwapSrc` is preserved. -/
  topSwapSrc : bp'.topSwapSrc = bp.topSwapSrc
  /-- Top-boundary swap destination `topSwapDst` is preserved. -/
  topSwapDst : bp'.topSwapDst = bp.topSwapDst
  /-- Top-boundary swap cursor `topSwapCur` is preserved. -/
  topSwapCur : bp'.topSwapCur = bp.topSwapCur

private theorem CoreValid.liveTail_owner {bp : BlockPoolState} (hv : bp.CoreValid)
    {t : ℕ} (ht : bp.LiveTail t) :
    let b := bp.tailOwnerBkt t
    let rk := bp.tailOwnerRing t
    let k := circOffset (6 * bp.K) (bp.head b) rk
    b < bp.M ∧ rk < 6 * bp.K ∧ bp.actCur b ≤ k ∧ k < bp.r b ∧ bp.tailRing b rk = t := by
  obtain ⟨b, hb, k, hge, hlt, htr⟩ := ht
  have htf := hv.tail_fwd b hb k hge hlt
  dsimp only at htf
  rw [htr] at htf
  have h6K : 0 < 6 * bp.K := by
    have := hv.K_pos
    omega
  dsimp only
  rw [htf.2.2.2.2.1, htf.2.2.2.2.2, circOffset_add_mod (hlt.trans (hv.bkt_bounds b hb).2.1)]
  exact ⟨hb, Nat.mod_lt _ h6K, hge, hlt, htr⟩

private theorem CoreValid.liveTail_fwd {bp : BlockPoolState} (hv : bp.CoreValid)
    {t : ℕ} (ht : bp.LiveTail t) :
    let tb := t / bp.K
    let off := t % bp.K
    let P := bp.tbPhysBlk tb
    t < 8 * bp.M * bp.K ∧ P ≤ bp.bFull ∧ bp.blkMeta2 P = tb ∧
    ((bp.blkTag P = 0 ∧ (P < bp.bFull ∨ off < bp.rem)) ∨
      (P < bp.bFull ∧ bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off)) ∧
    bp.tailRing (bp.tailOwnerBkt t) (bp.tailOwnerRing t) = t := by
  obtain ⟨b, hb, k, hge, hlt, htr⟩ := ht
  have htf := hv.tail_fwd b hb k hge hlt
  dsimp only at htf
  rw [htr] at htf
  exact ⟨htf.1, htf.2.1, htf.2.2.1, htf.2.2.2.1, by rw [htf.2.2.2.2.1, htf.2.2.2.2.2, htr]⟩

/-- Owner-to-ring round-trip identity for any live tail coordinate under `CoreValid`. -/
theorem CoreValid.liveTail_owner_ring_eq {bp : BlockPoolState} (hv : bp.CoreValid) {t : ℕ}
    (ht : bp.LiveTail t) :
    bp.tailRing (bp.tailOwnerBkt t) (bp.tailOwnerRing t) = t :=
  (hv.liveTail_fwd ht).2.2.2.2

/-- `swapTailCoords` preserves `CoreValid` and acts on live `tailRing` entries and tail owners by
`Equiv.swap t₁ t₂`. -/
theorem CoreValid.swapTailCoords_coreValid {bp : BlockPoolState} (hv : bp.CoreValid)
    {t₁ t₂ : ℕ} (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    bp'.CoreValid ∧
    (∀ b < bp.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
      bp'.tailRing b ((bp.head b + k) % (6 * bp.K)) =
        Equiv.swap t₁ t₂ (bp.tailRing b ((bp.head b + k) % (6 * bp.K)))) ∧
    (∀ t, bp'.tailOwnerBkt t = bp.tailOwnerBkt (Equiv.swap t₁ t₂ t)) ∧
    (∀ t, bp'.tailOwnerRing t = bp.tailOwnerRing (Equiv.swap t₁ t₂ t)) := by
  by_cases heq : t₁ = t₂
  · subst heq
    simp [bp.swapTailCoords_self, hv]
  · have htf₁ := hv.liveTail_fwd ht₁
    have htf₂ := hv.liveTail_fwd ht₂
    unfold swapTailCoords
    rw [ite_eq_right heq]
    set bp' := (bp.bindTailSlot (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁) t₂).bindTailSlot
      (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁
    have htr_live : ∀ b < bp.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
        bp'.tailRing b ((bp.head b + k) % (6 * bp.K)) =
          Equiv.swap t₁ t₂ (bp.tailRing b ((bp.head b + k) % (6 * bp.K))) :=
      fun b hb k hge hlt => by
      have htf := hv.tail_fwd b hb k hge hlt
      have hmatch {u} (hu : bp.tailRing (bp.tailOwnerBkt u) (bp.tailOwnerRing u) = u) :
          bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = u ↔
            b = bp.tailOwnerBkt u ∧ (bp.head b + k) % (6 * bp.K) = bp.tailOwnerRing u :=
        ⟨fun h => ⟨(h ▸ htf.2.2.2.2.1).symm, (h ▸ htf.2.2.2.2.2).symm⟩,
         fun ⟨h1, h2⟩ => by rw [h2, h1, hu]⟩
      exact (swap_apply_2d (hmatch htf₁.2.2.2.2) (hmatch htf₂.2.2.2.2)).trans
        (Equiv.swap_apply_def t₁ t₂ _).symm
    have hob' : ∀ t, bp'.tailOwnerBkt t = bp.tailOwnerBkt (Equiv.swap t₁ t₂ t) :=
      congrFun (Equiv.comp_swap_eq_update t₁ t₂ bp.tailOwnerBkt).symm
    have hor' : ∀ t, bp'.tailOwnerRing t = bp.tailOwnerRing (Equiv.swap t₁ t₂ t) :=
      congrFun (Equiv.comp_swap_eq_update t₁ t₂ bp.tailOwnerRing).symm
    refine ⟨{ hv with
      tbAlloc := { hv.tbAlloc with }
      tail_fwd := fun b hb k hk_ge hk_lt => by
        dsimp only
        rw [show bp'.head = bp.head from rfl, show bp'.K = bp.K from rfl,
          htr_live b hb k hk_ge hk_lt, hob', hor', Equiv.swap_apply_self]
        have htf := hv.tail_fwd b hb k hk_ge hk_lt
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact ⟨htf₂.1, htf₂.2.1, htf₂.2.2.1, htf₂.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
        · exact ⟨htf₁.1, htf₁.2.1, htf₁.2.2.1, htf₁.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
        · exact htf
      tail_bwd := fun P hP off hoff hlt hor => by
        set t := bp.blkMeta2 P * bp.K + off
        change _ ∧ _ ∧ _ ∧ _ ∧ bp'.tailRing _ _ = t
        rw [hob', hor']
        have hσ_live : bp.LiveTail (Equiv.swap t₁ t₂ t) := by
          rw [Equiv.swap_apply_def]
          split_ifs
          · exact ht₂
          · exact ht₁
          · obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP off hoff hlt hor
            exact ⟨_, hbo, _, hge, hlt', by rwa [add_circOffset_mod hrko]⟩
        obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.liveTail_owner hσ_live
        have hl := htr_live _ hbo _ hge hlt'
        rw [add_circOffset_mod hrko, htr, Equiv.swap_apply_self] at hl
        exact ⟨hbo, hrko, hge, hlt', hl⟩ },
      htr_live, hob', hor'⟩

/-- `swapTailCoords` leaves every field outside `(tailRing, tailOwnerBkt, tailOwnerRing)`
unchanged. -/
theorem swapTailCoords_unchanged (bp : BlockPoolState) (t₁ t₂ : ℕ) :
    SwapTailCoordsFrame bp (bp.swapTailCoords t₁ t₂).1 := by
  unfold swapTailCoords
  split_ifs <;>
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl,
        actCode := rfl, actBlk := rfl, slabOf := rfl, blkTag := rfl, blkMeta1 := rfl,
        blkMeta2 := rfl, unresLen := rfl, unresStack := rfl, tbHighWater := rfl,
        freeTbTop := rfl, freeTbStack := rfl, tbPhysBlk := rfl, topSwapAct := rfl,
        topSwapSrc := rfl, topSwapDst := rfl, topSwapCur := rfl }

/-- `swapTailCoords` preserves `CoreValid`, keeps swap indices `< nSide`, and preserves every live
`(b, loc)` item lookup across `applySwaps osw.toList`. -/
theorem CoreValid.swapTailCoords_spec {bp : BlockPoolState} (hv : bp.CoreValid)
    {t₁ t₂ : ℕ} (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) :
    let (bp', osw) := bp.swapTailCoords t₁ t₂
    bp'.CoreValid ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b loc : ℕ), b < bp.M → loc < bp.bktCount b →
      applySwaps osw.toList arr (bp'.toPhys b loc) = arr (bp.toPhys b loc)) := by
  obtain ⟨hcv', htr_live, _, _⟩ := hv.swapTailCoords_coreValid ht₁ ht₂
  unfold swapTailCoords at hcv' htr_live ⊢
  by_cases heq : t₁ = t₂
  · rw [ite_eq_left heq]
    exact ⟨hv, fun _ h => by simp at h, fun _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right heq] at hcv' htr_live ⊢
    dsimp only at hcv' htr_live ⊢
    set bp' := (bp.bindTailSlot (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁) t₂).bindTailSlot
      (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁
    refine ⟨hcv', fun sw h => by
        injection h with he
        exact he ▸ ⟨hv.physOfTail_lt_of_live ht₁, hv.physOfTail_lt_of_live ht₂⟩,
      fun arr b loc hb hloc => ?_⟩
    simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
    by_cases htail : ¬(loc < bp.q b * bp.K) ∧ ¬(loc - bp.q b * bp.K < bp.actCur b)
    · set k := loc - bp.q b * bp.K
      have hk_ge : bp.actCur b ≤ k := Nat.le_of_not_lt htail.2
      have hk_lt : k < bp.r b := by grind [bktCount]
      have hloc_eq : bp.q b * bp.K + k = loc := by omega
      set tc := bp.tailRing b ((bp.head b + k) % (6 * bp.K))
      have htp' : bp'.toPhys b loc = bp.physOfTail (Equiv.swap t₁ t₂ tc) := by
        rw [← hloc_eq, show bp.q b * bp.K + k = bp'.q b * bp'.K + k from rfl,
          bp'.toPhys_tailRing hk_ge]
        exact congrArg bp.physOfTail (htr_live b hb k hk_ge hk_lt)
      have htp : bp.toPhys b loc = bp.physOfTail tc := hloc_eq ▸ bp.toPhys_tailRing hk_ge
      rw [htp', htp, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, PhysSwap.apply_p₂]
      · rw [h2, PhysSwap.apply_p₁]
      · exact PhysSwap.apply_of_ne _ arr
          (fun hp => h1 (hv.physOfTail_inj_of_live ⟨b, hb, k, hk_ge, hk_lt, rfl⟩ ht₁ hp))
          (fun hp => h2 (hv.physOfTail_inj_of_live ⟨b, hb, k, hk_ge, hk_lt, rfl⟩ ht₂ hp))
    · have hne_live : ∀ {t}, bp.LiveTail t → bp.toPhys b loc ≠ bp.physOfTail t := by
        rintro t ⟨bi, hbi, ki, hgei, hlti, rfl⟩ hp
        obtain ⟨rfl, _⟩ := hv.toPhys_inj hb hloc hbi (by grind [bktCount])
          (hp.trans (bp.toPhys_tailRing hgei).symm)
        omega
      rw [toPhys_eq_of_bkt_eq (htail := fun h1 h2 => absurd ⟨h1, h2⟩ htail)]
      exact PhysSwap.apply_of_ne _ arr (hne_live ht₁) (hne_live ht₂)

/-- Remove entry `idx < unresLen` from `unresStack` by swapping in `unresStack (unresLen - 1)`. -/
@[expose] def unresRemoveAt (bp : BlockPoolState) (idx : ℕ) : BlockPoolState :=
  let lastIdx := bp.unresLen - 1
  let P_last := bp.unresStack lastIdx
  { bp with
    unresLen := lastIdx
    unresStack := Function.update bp.unresStack idx P_last
    blkMeta1 := if idx < lastIdx then Function.update bp.blkMeta1 P_last idx else bp.blkMeta1 }

/-- Push physical block `P` (`blkTag P := 0`) onto `unresStack` at `unresLen`. -/
@[expose] def unresPush (bp : BlockPoolState) (P : ℕ) : BlockPoolState :=
  { bp with
    blkTag := Function.update bp.blkTag P 0
    blkMeta1 := Function.update bp.blkMeta1 P bp.unresLen
    unresStack := Function.update bp.unresStack bp.unresLen P
    unresLen := bp.unresLen + 1 }

/-- Push recycled tail-block ID `tb` onto `freeTbStack`. -/
@[expose] def freeTb (bp : BlockPoolState) (tb : ℕ) : BlockPoolState :=
  { bp with
    freeTbStack := Function.update bp.freeTbStack bp.freeTbTop tb
    freeTbTop := bp.freeTbTop + 1 }

/-- Allocate a tail-block ID `< 8 * M` and bind it to block `P`'s `blkMeta2` and `tbPhysBlk`,
reusing a retired ID popped from `freeTbStack` when `0 < freeTbTop` and otherwise allocating the
fresh ID `tbHighWater` and incrementing `tbHighWater`. -/
@[expose] def allocTbFor (bp : BlockPoolState) (P : ℕ) : BlockPoolState :=
  if 0 < bp.freeTbTop then
    let top' := bp.freeTbTop - 1
    let tb := bp.freeTbStack top'
    { bp with
      freeTbTop := top'
      blkMeta2 := Function.update bp.blkMeta2 P tb
      tbPhysBlk := Function.update bp.tbPhysBlk tb P }
  else
    let tb := bp.tbHighWater
    { bp with
      tbHighWater := tb + 1
      blkMeta2 := Function.update bp.blkMeta2 P tb
      tbPhysBlk := Function.update bp.tbPhysBlk tb P }

/-- Shared `unres_fwd` and `unres_bwd` preservation across `unresRemoveAt` when `unresStack idx`
leaves `{P < bFull | blkTag P = 0}`. -/
theorem CoreValid.unresRemoveAt_unres {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {idx : ℕ} (hidx : idx < bp.unresLen)
    (hlen : bp'.unresLen = (bp.unresRemoveAt idx).unresLen)
    (hstk : bp'.unresStack = (bp.unresRemoveAt idx).unresStack)
    (hm1 : ∀ P, P < bp'.bFull → bp'.blkTag P = 0 →
      bp'.blkMeta1 P = (bp.unresRemoveAt idx).blkMeta1 P)
    (hdom : ∀ P, (P < bp'.bFull ∧ bp'.blkTag P = 0) ↔
      (P < bp.bFull ∧ bp.blkTag P = 0 ∧ P ≠ bp.unresStack idx)) :
    (∀ i < bp'.unresLen,
      bp'.unresStack i < bp'.bFull ∧ bp'.blkTag (bp'.unresStack i) = 0 ∧
      bp'.blkMeta1 (bp'.unresStack i) = i) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 0 →
      bp'.blkMeta1 P < bp'.unresLen ∧ bp'.unresStack (bp'.blkMeta1 P) = P) := by
  set lastIdx := bp.unresLen - 1
  set P_last := bp.unresStack lastIdx
  obtain ⟨hPl_lt, hPl_t0, hPl_m1⟩ := hv.unres_fwd lastIdx (by omega)
  dsimp only [unresRemoveAt] at hlen hstk
  refine ⟨fun i hi => ?_, fun P hP ht0 => ?_⟩
  · rw [hlen] at hi
    rw [hstk]
    by_cases hie : i = idx
    · subst hie
      have hne : P_last ≠ bp.unresStack i :=
        fun h => absurd (hv.unresStack_inj (by omega) hidx h) (by omega)
      have hd := (hdom P_last).mpr ⟨hPl_lt, hPl_t0, hne⟩
      rw [Function.update_self, hm1 P_last hd.1 hd.2]
      exact ⟨hd.1, hd.2, by dsimp only [unresRemoveAt]; update_simp⟩
    · have hne_idx : bp.unresStack i ≠ bp.unresStack idx :=
        fun h => hie (hv.unresStack_inj (by omega) hidx h)
      have hne_last : bp.unresStack i ≠ P_last :=
        fun h => absurd (hv.unresStack_inj (by omega) (by omega) h) (by omega)
      obtain ⟨hPi_lt, hPi_t0, hPi_m1⟩ := hv.unres_fwd i (by omega)
      have hd := (hdom (bp.unresStack i)).mpr ⟨hPi_lt, hPi_t0, hne_idx⟩
      rw [Function.update_of_ne hie, hm1 _ hd.1 hd.2]
      exact ⟨hd.1, hd.2, by dsimp only [unresRemoveAt]; update_simp using hPi_m1⟩
  · obtain ⟨hP_lt, hP_t0, hP_ne⟩ := (hdom P).mp ⟨hP, ht0⟩
    obtain ⟨hm_lt, hm_eq⟩ := hv.unres_bwd P hP_lt hP_t0
    have hm_ne_idx : bp.blkMeta1 P ≠ idx := fun h => hP_ne (h ▸ hm_eq.symm)
    rw [hm1 P hP ht0, hlen, hstk]
    dsimp only [unresRemoveAt]
    by_cases hPl : P = P_last
    · subst hPl
      have hlt_i : idx < lastIdx := by
        rw [hPl_m1] at hm_ne_idx
        omega
      update_simp [lastIdx] using ⟨hlt_i, rfl⟩
    · have hm_lt' : bp.blkMeta1 P < lastIdx := by
        have : bp.blkMeta1 P ≠ lastIdx := fun h => hPl (hm_eq.symm.trans (h ▸ rfl))
        omega
      update_simp using ⟨hm_lt', hm_eq⟩

/-- `unresRemoveAt` leaves `blkMeta1 Q` unchanged for every non-unreserved block `Q`. -/
theorem CoreValid.unresRemoveAt_blkMeta1_ne0 {bp : BlockPoolState} (hv : bp.CoreValid)
    {idx Q : ℕ} (ht : bp.blkTag Q ≠ 0) :
    (bp.unresRemoveAt idx).blkMeta1 Q = bp.blkMeta1 Q := by
  unfold unresRemoveAt; dsimp only
  split_ifs with hlt
  · have hne : Q ≠ bp.unresStack (bp.unresLen - 1) := fun h =>
      ht (h ▸ (hv.unres_fwd (bp.unresLen - 1) (by omega)).2.1)
    exact Function.update_of_ne hne ..
  · rfl

/-- Shared `unres_fwd` and `unres_bwd` preservation across `unresPush` when `P_add` enters
`{P < bFull | blkTag P = 0}`. -/
theorem CoreValid.unresPush_unres {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {P_add : ℕ} (hnot : ¬(P_add < bp.bFull ∧ bp.blkTag P_add = 0))
    (hlen : bp'.unresLen = (bp.unresPush P_add).unresLen)
    (hstk : bp'.unresStack = (bp.unresPush P_add).unresStack)
    (hm1 : ∀ P, P < bp'.bFull → bp'.blkTag P = 0 →
      bp'.blkMeta1 P = (bp.unresPush P_add).blkMeta1 P)
    (hdom : ∀ P, (P < bp'.bFull ∧ bp'.blkTag P = 0) ↔
      ((P < bp.bFull ∧ bp.blkTag P = 0) ∨ P = P_add)) :
    (∀ i < bp'.unresLen,
      bp'.unresStack i < bp'.bFull ∧ bp'.blkTag (bp'.unresStack i) = 0 ∧
      bp'.blkMeta1 (bp'.unresStack i) = i) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 0 →
      bp'.blkMeta1 P < bp'.unresLen ∧ bp'.unresStack (bp'.blkMeta1 P) = P) := by
  have hlen_eq : bp'.unresLen = bp.unresLen + 1 := hlen
  have hstk_eq : bp'.unresStack = Function.update bp.unresStack bp.unresLen P_add := hstk
  refine ⟨fun i hi => ?_, fun P hP ht0 => ?_⟩
  · rw [hlen_eq] at hi; rw [hstk_eq]
    by_cases hie : i = bp.unresLen
    · subst hie
      have hd := (hdom P_add).mpr (Or.inr rfl)
      rw [Function.update_self, hm1 P_add hd.1 hd.2]
      exact ⟨hd.1, hd.2, Function.update_self ..⟩
    · rw [Function.update_of_ne hie]
      obtain ⟨hPi_lt, hPi_t0, hPi_m1⟩ := hv.unres_fwd i (by omega)
      have hne : bp.unresStack i ≠ P_add := fun h => hnot (h ▸ ⟨hPi_lt, hPi_t0⟩)
      have hd := (hdom (bp.unresStack i)).mpr (Or.inl ⟨hPi_lt, hPi_t0⟩)
      rw [hm1 _ hd.1 hd.2]
      exact ⟨hd.1, hd.2, by dsimp [unresPush]; rw [Function.update_of_ne hne]; exact hPi_m1⟩
  · rw [hm1 P hP ht0, hlen_eq, hstk_eq]; dsimp only [unresPush]
    rcases (hdom P).mp ⟨hP, ht0⟩ with ⟨hP_lt, hP_t0⟩ | rfl
    · have hne : P ≠ P_add := fun h => hnot (h ▸ ⟨hP_lt, hP_t0⟩)
      obtain ⟨hm_lt, hm_eq⟩ := hv.unres_bwd P hP_lt hP_t0
      update_simp using ⟨by omega, hm_eq⟩
    · update_simp using ⟨by omega, rfl⟩

/-- Shared tail-block ID allocator invariant preservation across `freeTb` when `P_out` leaves
`{P ≤ bFull | blkTag P ∈ {0, 2}}`. -/
theorem CoreValid.freeTb_inv {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {P_out : ℕ} (hP_le : P_out ≤ bp.bFull)
    (hP_in : bp.blkTag P_out = 0 ∨ bp.blkTag P_out = 2)
    (hM : bp'.M = bp.M)
    (hthw : bp'.tbHighWater = bp.tbHighWater)
    (hft : bp'.freeTbTop = bp.freeTbTop + 1)
    (hfs : bp'.freeTbStack = Function.update bp.freeTbStack bp.freeTbTop (bp.blkMeta2 P_out))
    (htp : bp'.tbPhysBlk = bp.tbPhysBlk)
    (hm2 : ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      bp'.blkMeta2 P = bp.blkMeta2 P)
    (hdom : ∀ P, (P ≤ bp'.bFull ∧ (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2)) ↔
      (P ≤ bp.bFull ∧ (bp.blkTag P = 0 ∨ bp.blkTag P = 2) ∧ P ≠ P_out)) :
    bp'.TbAllocInv := by
  obtain ⟨htb_lt, htb_eq⟩ := hv.tbAlloc.tb_fwd P_out hP_le hP_in
  have hS_eq : (Finset.range (bp'.bFull + 1)).filter
        (fun P => bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) =
      ((Finset.range (bp.bFull + 1)).filter
        (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).erase P_out := by
    ext P
    simp only [mem_erase, mem_filter, mem_range, Nat.lt_succ_iff]
    grind
  have hcard := Finset.card_erase_add_one (s := (Finset.range (bp.bFull + 1)).filter
      (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2))
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hP_le), hP_in⟩)
  refine
    { tb_fwd := fun P hP ht => by
        obtain ⟨hP0, ht0, _⟩ := (hdom P).mp ⟨hP, ht⟩
        rw [hm2 P hP ht, hthw, htp]
        exact hv.tbAlloc.tb_fwd P hP0 ht0
      freeTb_valid := fun i hi => ?_
      freeTb_inj := fun i hi j hj heq => ?_
      tbHighWater_supply := by
        rw [hthw, hft, hS_eq]
        have := hv.tbAlloc.tbHighWater_supply
        omega
      tbHighWater_le_max := hthw.symm ▸ hM.symm ▸ hv.tbAlloc.tbHighWater_le_max }
  · rw [hft] at hi
    rw [hfs, hthw]
    by_cases hie : i = bp.freeTbTop
    · subst hie
      rw [Function.update_self]
      refine ⟨htb_lt, fun P hP ht heq => ?_⟩
      obtain ⟨hP0, ht0, hne⟩ := (hdom P).mp ⟨hP, ht⟩
      exact hne (((hv.tbAlloc.tb_fwd P hP0 ht0).2.symm.trans
        (by rw [← hm2 P hP ht, heq, htb_eq])))
    · rw [Function.update_of_ne hie]
      obtain ⟨hf_lt, hf_ne⟩ := hv.tbAlloc.freeTb_valid i (by omega)
      exact ⟨hf_lt, fun P hP ht => by
        obtain ⟨hP0, ht0, _⟩ := (hdom P).mp ⟨hP, ht⟩
        rw [hm2 P hP ht]
        exact hf_ne P hP0 ht0⟩
  · rw [hft] at hi hj
    rw [hfs] at heq
    by_cases hi1 : i = bp.freeTbTop <;> by_cases hj1 : j = bp.freeTbTop
    · exact hi1.trans hj1.symm
    · rw [hi1, Function.update_self, Function.update_of_ne hj1] at heq
      exact absurd heq ((hv.tbAlloc.freeTb_valid j (by omega)).2 P_out hP_le hP_in)
    · rw [hj1, Function.update_self, Function.update_of_ne hi1] at heq
      exact absurd heq.symm ((hv.tbAlloc.freeTb_valid i (by omega)).2 P_out hP_le hP_in)
    · rw [Function.update_of_ne hi1, Function.update_of_ne hj1] at heq
      exact hv.tbAlloc.freeTb_inj i (by omega) j (by omega) heq

/-- Shared tail-block ID allocator invariant preservation across `allocTbFor` (whether reusing a
retired ID from `freeTbStack` when `0 < freeTbTop` or allocating `tbHighWater`) when `P_in` enters
`{P ≤ bFull | blkTag P ∈ {0, 2}}`. -/
theorem CoreValid.allocTbFor_inv {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {P_in : ℕ} (hP_not : ¬(P_in ≤ bp.bFull ∧ (bp.blkTag P_in = 0 ∨ bp.blkTag P_in = 2)))
    (hM : bp'.M = bp.M)
    (hthw : bp'.tbHighWater = (bp.allocTbFor P_in).tbHighWater)
    (hft : bp'.freeTbTop = (bp.allocTbFor P_in).freeTbTop)
    (hfs : bp'.freeTbStack = (bp.allocTbFor P_in).freeTbStack)
    (htp : bp'.tbPhysBlk = (bp.allocTbFor P_in).tbPhysBlk)
    (hm2 : ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      bp'.blkMeta2 P = (bp.allocTbFor P_in).blkMeta2 P)
    (hdom : ∀ P, (P ≤ bp'.bFull ∧ (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2)) ↔
      ((P ≤ bp.bFull ∧ (bp.blkTag P = 0 ∨ bp.blkTag P = 2)) ∨ P = P_in)) :
    bp'.TbAllocInv := by
  have hS_eq : (Finset.range (bp'.bFull + 1)).filter
        (fun P => bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) =
      insert P_in ((Finset.range (bp.bFull + 1)).filter
        (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)) := by
    ext P
    simp only [mem_insert, mem_filter, mem_range, Nat.lt_succ_iff]
    grind
  have hcard : ((Finset.range (bp'.bFull + 1)).filter
      (fun P => bp'.blkTag P = 0 ∨ bp'.blkTag P = 2)).card =
      ((Finset.range (bp.bFull + 1)).filter
        (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2)).card + 1 := by
    rw [hS_eq, Finset.card_insert_of_notMem (by
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      exact hP_not)]
  have htb_fwd (tb : ℕ) (hthw_ge : bp.tbHighWater ≤ bp'.tbHighWater)
      (htb_lt : tb < bp'.tbHighWater)
      (htb_ne : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P ≠ tb)
      (htp_eq : bp'.tbPhysBlk = Function.update bp.tbPhysBlk tb P_in)
      (hm2_eq : ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
        bp'.blkMeta2 P = Function.update bp.blkMeta2 P_in tb P) :
      ∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
        bp'.blkMeta2 P < bp'.tbHighWater ∧ bp'.tbPhysBlk (bp'.blkMeta2 P) = P := fun P hP ht => by
    rw [hm2_eq P hP ht, htp_eq]
    rcases (hdom P).mp ⟨hP, ht⟩ with ⟨hP0, ht0⟩ | rfl
    · obtain ⟨hm_lt, hm_eq⟩ := hv.tbAlloc.tb_fwd P hP0 ht0
      update_simp [show P ≠ P_in from fun h => hP_not (h ▸ ⟨hP0, ht0⟩), htb_ne P hP0 ht0]
      exact ⟨hm_lt.trans_le hthw_ge, hm_eq⟩
    · update_simp using ⟨htb_lt, rfl⟩
  unfold allocTbFor at hthw hft hfs htp hm2
  by_cases hpos : 0 < bp.freeTbTop
  · rw [ite_eq_left hpos] at hthw hft hfs htp hm2
    dsimp only at hthw hft hfs htp hm2
    obtain ⟨htb_lt, htb_ne⟩ := hv.tbAlloc.freeTb_valid (bp.freeTbTop - 1) (by omega)
    exact
      { tb_fwd := htb_fwd _ hthw.symm.le (hthw ▸ htb_lt) htb_ne htp hm2
        freeTb_valid := fun i hi => by
          rw [hft] at hi
          obtain ⟨hf_lt, hf_ne⟩ := hv.tbAlloc.freeTb_valid i (by omega)
          refine ⟨by rw [hfs, hthw]; exact hf_lt, fun P hP ht => ?_⟩
          rw [hm2 P hP ht, hfs]
          rcases (hdom P).mp ⟨hP, ht⟩ with ⟨hP0, ht0⟩ | rfl
          · rw [Function.update_of_ne (fun (h : P = P_in) => hP_not (h ▸ ⟨hP0, ht0⟩))]
            exact hf_ne P hP0 ht0
          · rw [Function.update_self]
            exact fun h =>
              absurd (hv.tbAlloc.freeTb_inj (bp.freeTbTop - 1) (by omega) i (by omega) h) (by omega)
        freeTb_inj := fun i hi j hj heq =>
          hv.tbAlloc.freeTb_inj i (by omega) j (by omega) (hfs ▸ heq)
        tbHighWater_supply := by
          have := hv.tbAlloc.tbHighWater_supply
          omega
        tbHighWater_le_max := hthw.symm ▸ hM.symm ▸ hv.tbAlloc.tbHighWater_le_max }
  · rw [ite_eq_right hpos] at hthw hft hfs htp hm2
    dsimp only at hthw hft hfs htp hm2
    have hsup := hv.tbAlloc.tbHighWater_supply
    obtain ⟨hce, hlt8⟩ := hv.tail_block_card_lt
    exact
      { tb_fwd := htb_fwd _ (by omega) (by omega)
          (fun P hP ht => ne_of_lt (hv.tbAlloc.tb_fwd P hP ht).1) htp hm2
        freeTb_valid := fun _ hi => by omega
        freeTb_inj := fun _ hi => by omega
        tbHighWater_supply := by omega
        tbHighWater_le_max := by rw [hthw, hM]; omega }

/-- Named frame of all non-allocator fields preserved from `bp` to `bp₁ = bp.allocTbFor P_in`. -/
structure AllocTbForFrame (bp bp₁ : BlockPoolState) (P_in : ℕ) : Prop where
  /-- Bucket count `M` is preserved. -/
  M : bp₁.M = bp.M
  /-- Slab size `K` is preserved. -/
  K : bp₁.K = bp.K
  /-- Per-bucket slab capacity `maxSlabs` is preserved. -/
  maxSlabs : bp₁.maxSlabs = bp.maxSlabs
  /-- Live slot count `nSide` is preserved. -/
  nSide : bp₁.nSide = bp.nSide
  /-- Committed slab count map `q` is preserved. -/
  q : bp₁.q = bp.q
  /-- Tail length map `r` is preserved. -/
  r : bp₁.r = bp.r
  /-- Tail ring head map `head` is preserved. -/
  head : bp₁.head = bp.head
  /-- Active job code map `actCode` is preserved. -/
  actCode : bp₁.actCode = bp.actCode
  /-- Active block map `actBlk` is preserved. -/
  actBlk : bp₁.actBlk = bp.actBlk
  /-- Slab directory `slabOf` is preserved. -/
  slabOf : bp₁.slabOf = bp.slabOf
  /-- Tail ring directory `tailRing` is preserved. -/
  tailRing : bp₁.tailRing = bp.tailRing
  /-- Block tag table `blkTag` is preserved. -/
  blkTag : bp₁.blkTag = bp.blkTag
  /-- First block metadata table `blkMeta1` is preserved. -/
  blkMeta1 : bp₁.blkMeta1 = bp.blkMeta1
  /-- Unreserved stack length `unresLen` is preserved. -/
  unresLen : bp₁.unresLen = bp.unresLen
  /-- Unreserved stack `unresStack` is preserved. -/
  unresStack : bp₁.unresStack = bp.unresStack
  /-- Tail owner bucket map `tailOwnerBkt` is preserved. -/
  tailOwnerBkt : bp₁.tailOwnerBkt = bp.tailOwnerBkt
  /-- Tail owner ring slot map `tailOwnerRing` is preserved. -/
  tailOwnerRing : bp₁.tailOwnerRing = bp.tailOwnerRing
  /-- Top-boundary swap active flag `topSwapAct` is preserved. -/
  topSwapAct : bp₁.topSwapAct = bp.topSwapAct
  /-- Top-boundary swap source `topSwapSrc` is preserved. -/
  topSwapSrc : bp₁.topSwapSrc = bp.topSwapSrc
  /-- Top-boundary swap destination `topSwapDst` is preserved. -/
  topSwapDst : bp₁.topSwapDst = bp.topSwapDst
  /-- Top-boundary swap cursor `topSwapCur` is preserved. -/
  topSwapCur : bp₁.topSwapCur = bp.topSwapCur
  /-- Second block metadata `blkMeta2` is preserved off `P_in`. -/
  blkMeta2_ne : ∀ P ≠ P_in, bp₁.blkMeta2 P = bp.blkMeta2 P

/-- `allocTbFor` leaves every non-allocator field unchanged and preserves `blkMeta2` off `P_in`. -/
theorem allocTbFor_unchanged (bp : BlockPoolState) (P_in : ℕ) :
    AllocTbForFrame bp (bp.allocTbFor P_in) P_in := by
  unfold allocTbFor
  split_ifs <;>
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl,
        actCode := rfl, actBlk := rfl, slabOf := rfl, tailRing := rfl, blkTag := rfl,
        blkMeta1 := rfl, unresLen := rfl, unresStack := rfl, tailOwnerBkt := rfl,
        tailOwnerRing := rfl, topSwapAct := rfl, topSwapSrc := rfl, topSwapDst := rfl,
        topSwapCur := rfl, blkMeta2_ne := fun _ hne => Function.update_of_ne hne .. }

/-- When the free tail-block stack is empty, `tbHighWater < 8 * bp.M` under `CoreValid`. -/
theorem CoreValid.tbHighWater_lt_of_freeTbTop_zero {bp : BlockPoolState} (hv : bp.CoreValid)
    (hz : bp.freeTbTop = 0) : bp.tbHighWater < 8 * bp.M := by
  have hsup := hv.tbAlloc.tbHighWater_supply
  obtain ⟨_, hlt8⟩ := hv.tail_block_card_lt
  have hce := hv.tail_block_card_lt.1
  rw [hz, zero_add, hce] at hsup
  omega

/-- The top entry on `freeTbStack` lies strictly below `8 * bp.M` under `CoreValid`. -/
theorem CoreValid.freeTbStack_top_lt {bp : BlockPoolState} (hv : bp.CoreValid)
    (hpos : 0 < bp.freeTbTop) : bp.freeTbStack (bp.freeTbTop - 1) < 8 * bp.M :=
  (hv.tbAlloc.freeTb_valid (bp.freeTbTop - 1) (by omega)).1.trans_le
    hv.tbAlloc.tbHighWater_le_max

/-- Any newly allocated tail-block ID is distinct from `bp.blkMeta2 P` for every live
tail-owning block `P ≤ bp.bFull`. -/
theorem CoreValid.allocTbFor_tb_ne {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P ≤ bp.bFull) (ht : bp.blkTag P = 0 ∨ bp.blkTag P = 2) :
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) ≠
      bp.blkMeta2 P := by
  by_cases hp : 0 < bp.freeTbTop
  · rw [ite_eq_left hp]
    exact ((hv.tbAlloc.freeTb_valid (bp.freeTbTop - 1) (by omega)).2 P hP ht).symm
  · rw [ite_eq_right hp]
    exact (hv.tbAlloc.tb_fwd P hP ht).1.ne'

/-- `allocTbFor P_in` preserves `tbPhysBlk (bp.blkMeta2 P) = P` for every live tail-owning
block `P ≤ bp.bFull`. -/
theorem CoreValid.allocTbFor_tbPhysBlk_pres_at {bp : BlockPoolState} (hv : bp.CoreValid)
    (P_in : ℕ) {P : ℕ} (hP : P ≤ bp.bFull) (ht : bp.blkTag P = 0 ∨ bp.blkTag P = 2) :
    (bp.allocTbFor P_in).tbPhysBlk (bp.blkMeta2 P) = P := by
  have hne := hv.allocTbFor_tb_ne hP ht
  unfold allocTbFor
  split_ifs at hne ⊢ <;>
    exact (Function.update_of_ne hne.symm ..).trans (hv.tbAlloc.tb_fwd P hP ht).2

/-- `allocTbFor (bp.bFull + 1)` preserves `tbPhysBlk (bp.blkMeta2 P) = P` for every tail-owning
block `P ≤ bp.bFull`. -/
theorem CoreValid.allocTbFor_tbPhysBlk_pres {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P ≤ bp.bFull) (ht : bp.blkTag P = 0 ∨ bp.blkTag P = 2) :
    (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk (bp.blkMeta2 P) = P :=
  hv.allocTbFor_tbPhysBlk_pres_at (bp.bFull + 1) hP ht

/-- Allocated tail-block index and stack monotonicity after `bp.allocTbFor P`. -/
theorem allocTbFor_meta2_top (bp : BlockPoolState) (P : ℕ) :
    (bp.allocTbFor P).blkMeta2 P =
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) ∧
    (bp.allocTbFor P).tbPhysBlk
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) = P ∧
    (bp.allocTbFor P).freeTbTop ≤ bp.freeTbTop ∧
    (bp.allocTbFor P).freeTbStack = bp.freeTbStack := by
  unfold allocTbFor
  split_ifs <;> simp only [Function.update_self, Nat.sub_le, le_refl, and_self]

/-- Pushing a live tail-owning block onto `freeTbStack` leaves `freeTbTop < 8 * bp.M`. -/
theorem CoreValid.freeTb_push_lt {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P ≤ bp.bFull) (ht : bp.blkTag P = 0 ∨ bp.blkTag P = 2) :
    bp.freeTbTop < 8 * bp.M := by
  have htb := hv.tbAlloc.tb_fwd P hP ht
  have hinj : Set.InjOn bp.freeTbStack (Finset.range bp.freeTbTop) := fun i hi j hj heq =>
    hv.tbAlloc.freeTb_inj i (mem_range.mp hi) j (mem_range.mp hj) heq
  have hmap : Set.MapsTo bp.freeTbStack (Finset.range bp.freeTbTop)
      ((Finset.range bp.tbHighWater).erase (bp.blkMeta2 P)) := fun i hi => by
    have hfv := hv.tbAlloc.freeTb_valid i (mem_range.mp hi)
    exact mem_coe.mpr (Finset.mem_erase.mpr ⟨(hfv.2 P hP ht).symm, mem_range.mpr hfv.1⟩)
  have hcard := (Finset.card_le_card_of_injOn bp.freeTbStack hmap hinj).trans_eq
    (Finset.card_erase_of_mem (mem_range.mpr htb.1))
  rw [Finset.card_range, Finset.card_range] at hcard
  exact (hcard.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt htb.1) Nat.one_pos)).trans_le
    hv.tbAlloc.tbHighWater_le_max

/-- Shared tail-block ID allocator invariant preservation whenever the set of tail-owning blocks
`{P ≤ bFull | blkTag P ∈ {0, 2}}` and its `blkMeta2` / allocator tables are unchanged. -/
theorem CoreValid.tb_inv_of_same_tag02 {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hthw : bp'.tbHighWater = bp.tbHighWater) (hft : bp'.freeTbTop = bp.freeTbTop)
    (hfs : bp'.freeTbStack = bp.freeTbStack) (htp : bp'.tbPhysBlk = bp.tbPhysBlk)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2)
    (htag : ∀ P ≤ bp.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) ↔
      (bp.blkTag P = 0 ∨ bp.blkTag P = 2)) :
    bp'.TbAllocInv := by
  have hS : (Finset.range (bp.bFull + 1)).filter (fun P => bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) =
      (Finset.range (bp.bFull + 1)).filter (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2) := by
    ext P
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    grind
  exact
    { tb_fwd := fun P hP ht => by
        rw [hBf] at hP
        rw [hm2, hthw, htp]
        exact hv.tbAlloc.tb_fwd P hP ((htag P hP).mp ht)
      freeTb_valid := fun i hi => by
        rw [hft] at hi
        rw [hfs, hthw]
        exact ⟨(hv.tbAlloc.freeTb_valid i hi).1, fun P hP ht => by
          rw [hBf] at hP
          rw [hm2]
          exact (hv.tbAlloc.freeTb_valid i hi).2 P hP ((htag P hP).mp ht)⟩
      freeTb_inj := by rw [hft, hfs]; exact hv.tbAlloc.freeTb_inj
      tbHighWater_supply := by rw [hthw, hft, hBf, hS]; exact hv.tbAlloc.tbHighWater_supply
      tbHighWater_le_max := by rw [hthw, hM]; exact hv.tbAlloc.tbHighWater_le_max }

/-- Metadata update for a non-final promotion step on bucket `b`. -/
@[expose] def promoteMidState (bp₁ : BlockPoolState) (b : ℕ) : BlockPoolState :=
  { bp₁ with actCode := Function.update bp₁.actCode b (bp₁.actCode b + 1) }

/-- Metadata update committing a completed `K`-item promotion of `actBlk b` into a pure slab. -/
@[expose] def promoteCommitState (bp₁ : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let P_act := bp₁.actBlk b
  let vp := bp₁.q b
  let bp₂ := bp₁.freeTb (bp₁.blkMeta2 P_act)
  { bp₂ with
    q := Function.update bp₂.q b (vp + 1)
    r := Function.update bp₂.r b (bp₂.r b - bp₁.K)
    head := Function.update bp₂.head b ((bp₂.head b + bp₁.K) % (6 * bp₁.K))
    actCode := Function.update bp₂.actCode b 0
    slabOf := Function.update bp₂.slabOf b (Function.update (bp₂.slabOf b) vp P_act)
    blkTag := Function.update bp₂.blkTag P_act 1
    blkMeta2 := Function.update bp₂.blkMeta2 P_act vp }

/-- Shared tail-ring release update performed by a single demotion step on bucket `b`. -/
@[expose] def demoteStepBase (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let cur' := bp.actCode b - bp.K - 1
  bp.bindTailSlot b ((bp.head b + cur') % (6 * bp.K)) (bp.blkMeta2 (bp.actBlk b) * bp.K + cur')

/-- Advance bucket `b`'s active promotion or demotion job by one step (at most `1` physical swap).
No-op if `actCode b = 0` or if promotion has `r b ≤ actCode b - 1`. -/
@[expose] def actStepOne (bp : BlockPoolState) (b : ℕ) : BlockPoolState × Option PhysSwap :=
  if bp.actCode b = 0 then
    (bp, none)
  else if bp.actCode b ≤ bp.K then
    let cur := bp.actCode b - 1
    if bp.r b ≤ cur then
      (bp, none)
    else
      let P_act := bp.actBlk b
      let rk_cur := (bp.head b + cur) % (6 * bp.K)
      let t_cur := bp.tailRing b rk_cur
      let t_act := bp.blkMeta2 P_act * bp.K + cur
      let (bp₁, osw) := bp.swapTailCoords t_cur t_act
      if cur + 1 < bp.K then
        (promoteMidState bp₁ b, osw)
      else
        (promoteCommitState bp₁ b, osw)
  else
    let cur := bp.actCode b - bp.K
    let bp₁ := bp.demoteStepBase b
    if 1 < cur then
      ({ bp₁ with actCode := Function.update bp₁.actCode b (bp.actCode b - 1) }, none)
    else
      let bp₂ := bp₁.unresPush (bp.actBlk b)
      ({ bp₂ with actCode := Function.update bp₂.actCode b 0 }, none)

/-- Metadata update initiating a promotion job on idle bucket `b` (`0` physical swaps). -/
@[expose] def maybeStartPromoteState (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let idx := bp.findPromoteIdx
  let P_act := bp.unresStack idx
  let bp₁ := bp.unresRemoveAt idx
  { bp₁ with
    blkTag := Function.update bp₁.blkTag P_act 2
    blkMeta1 := Function.update bp₁.blkMeta1 P_act b
    actBlk := Function.update bp₁.actBlk b P_act
    actCode := Function.update bp₁.actCode b 1 }

/-- Metadata update initiating a demotion job on idle bucket `b` (`0` physical swaps). -/
@[expose] def maybeStartDemoteState (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let vp := bp.q b - 1
  let P_act := bp.slabOf b vp
  let bp₁ := bp.allocTbFor P_act
  { bp₁ with
    q := Function.update bp₁.q b vp
    r := Function.update bp₁.r b (bp.r b + bp.K)
    head := Function.update bp₁.head b ((bp.head b + 5 * bp.K) % (6 * bp.K))
    actBlk := Function.update bp₁.actBlk b P_act
    actCode := Function.update bp₁.actCode b (2 * bp.K)
    blkTag := Function.update bp₁.blkTag P_act 2
    blkMeta1 := Function.update bp₁.blkMeta1 P_act b }

/-- Start a promotion (`5 * K ≤ r b ∧ q b < maxSlabs ∧ 5 ≤ unresLen`) or demotion
(`0 < q b ∧ 2 * r b ≤ 7 * K`) job on idle bucket `b` (`0` physical swaps). -/
@[expose] def maybeStartBktJob (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  if bp.actCode b ≠ 0 then
    bp
  else if 5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen then
    maybeStartPromoteState bp b
  else if 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K then
    maybeStartDemoteState bp b
  else
    bp

/-- Start a top-boundary swap moving block `S` into unreserved destination block `D` from offset
`0`. -/
@[expose] def startTopSwap (bp : BlockPoolState) (S D : ℕ) : BlockPoolState :=
  { bp with topSwapAct := 1, topSwapSrc := S, topSwapDst := D, topSwapCur := 0 }

/-- `startTopSwap` preserves `CoreValid` and every `toPhys` coordinate when no top-boundary swap is
active and `S, D < bFull` are distinct with `blkTag D = 0`. -/
theorem CoreValid.startTopSwap_coreValid {bp : BlockPoolState} (hv : bp.CoreValid)
    {S D : ℕ} (ha0 : bp.topSwapAct ≠ 1) (hS : S < bp.bFull) (hD : D < bp.bFull)
    (hD0 : bp.blkTag D = 0) (hSD : S ≠ D) :
    (bp.startTopSwap S D).CoreValid ∧
    ∀ b' loc', (bp.startTopSwap S D).toPhys b' loc' = bp.toPhys b' loc' := by
  refine ⟨{ hv with
    tbAlloc := { hv.tbAlloc with }
    topSwap_act_le := le_rfl
    topSwap_valid := fun _ => ⟨hv.K_pos, hS, hD, hD0, hSD⟩ }, fun b' loc' => ?_⟩
  have heff : ∀ E o, (bp.startTopSwap S D).effBlk E o = bp.effBlk E o := fun E o => by
    unfold effBlk startTopSwap; simp only [Nat.not_lt_zero, and_false, ha0, false_and, ↓reduceIte]
  exact toPhys_eq_of_bkt_eq (heff := heff) (htail := fun _ _ => by
    unfold physOfTail
    rw [heff]
    rfl)

/-- Commit a completed `K`-item top-boundary swap by exchanging block metadata between `topSwapSrc`
and `topSwapDst` (`blkTag topSwapDst = 0`) and clearing `topSwapAct := 0`. -/
@[expose] def commitTopSwap (bp : BlockPoolState) : BlockPoolState :=
  let S := bp.topSwapSrc
  let D := bp.topSwapDst
  let tagS := bp.blkTag S
  let m1S := bp.blkMeta1 S
  let m2S := bp.blkMeta2 S
  let posD := bp.blkMeta1 D
  let tbD := bp.blkMeta2 D
  let bp_base : BlockPoolState :=
    { bp with
      topSwapAct := 0
      topSwapCur := 0
      blkTag := Function.update (Function.update bp.blkTag D tagS) S 0
      blkMeta1 := Function.update (Function.update bp.blkMeta1 D m1S) S posD
      blkMeta2 := Function.update (Function.update bp.blkMeta2 D m2S) S tbD }
  if tagS = 0 then
    { bp_base with
      unresStack := Function.update (Function.update bp_base.unresStack posD S) m1S D
      tbPhysBlk := Function.update (Function.update bp_base.tbPhysBlk tbD S) m2S D }
  else if tagS = 1 then
    { bp_base with
      slabOf := Function.update bp_base.slabOf m1S (Function.update (bp_base.slabOf m1S) m2S D)
      unresStack := Function.update bp_base.unresStack posD S
      tbPhysBlk := Function.update bp_base.tbPhysBlk tbD S }
  else
    { bp_base with
      actBlk := Function.update bp_base.actBlk m1S D
      unresStack := Function.update bp_base.unresStack posD S
      tbPhysBlk := Function.update (Function.update bp_base.tbPhysBlk tbD S) m2S D }

/-- Execute one swap step of an active top-boundary swap (`1` physical swap when active). -/
@[expose] def topSwapStepOne (bp : BlockPoolState) : BlockPoolState × Option PhysSwap :=
  if bp.topSwapAct = 0 then
    (bp, none)
  else
    let sw : PhysSwap :=
      ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
    if bp.topSwapCur + 1 < bp.K then
      ({ bp with topSwapCur := bp.topSwapCur + 1 }, some sw)
    else
      (bp.commitTopSwap, some sw)

/-- Execute one top-boundary cleaning step (at most `1` physical swap) toward making
`P = bFull - 2` (`2 ≤ bFull`) satisfy `blkTag P = 0` while avoiding any active top-boundary
swap. -/
@[expose] def topCleanOne (bp : BlockPoolState) : BlockPoolState × Option PhysSwap :=
  if bp.bFull < 2 then
    (bp, none)
  else
    let P := bp.bFull - 2
    if bp.topSwapAct = 1 then
      if bp.topSwapSrc = P ∨ bp.topSwapDst = P ∨ bp.blkTag P ≠ 0 then
        bp.topSwapStepOne
      else
        (bp, none)
    else if bp.blkTag P = 0 then
      (bp, none)
    else if bp.blkTag P = 2 then
      bp.actStepOne (bp.blkMeta1 P)
    else if 3 ≤ bp.unresLen then
      (bp.startTopSwap P (bp.unresStack bp.findTopSwapIdx)).topSwapStepOne
    else
      (bp, none)

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
