/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps
public import CslibFrontier.DataStructure.Memory.PackedRecord
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memory Layout, Representation, and Packed Primitives for `BlockPoolState`

Defines the six-region packed Word-RAM memory layout `BlockPoolLayout`, its 14-field validity
invariant `BlockPoolLayout.Valid`, the representation relation `BlockPoolRep`, caller-slot
preservation predicate `BktMetaOtherFrame`, `encOptSwap` encoding, and shared
`FramedTriple` / `RealizesBounded` packed array access primitives.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Six-region Word-RAM memory layout for `BlockPoolState`. -/
structure BlockPoolLayout where
  /-- Number of buckets (`≥ 1`). -/
  M : ℕ
  /-- Target full-block item capacity (`≥ 64`). -/
  K : ℕ
  /-- Maximum number of virtual slab positions per bucket. -/
  maxSlabs : ℕ
  /-- Maximum number of physical blocks (`≥ 1`). -/
  maxBlks : ℕ
  /-- Per-bucket entry stride in `bktMetaReg` (`≥ 5`, slots `5..` caller-owned). -/
  bktStride : ℕ
  /-- Bit width per packed pointer/metadata entry (`≤ w`). -/
  ptrBits : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Base word address of the 8-word header region `hdrReg`. -/
  hdrBase : ℕ
  /-- Base word address of the packed per-bucket metadata region `bktMetaReg`. -/
  bktMetaBase : ℕ
  /-- Base word address of the packed per-bucket slab directory `slabOfReg`. -/
  slabOfBase : ℕ
  /-- Base word address of the packed tail-ring and tail-block region `tailRingReg`. -/
  tailRingBase : ℕ
  /-- Base word address of the packed physical-block table region `blkReg`. -/
  blkBase : ℕ
  /-- Base word address of the packed reverse tail-owner map `tailOwnerReg`. -/
  tailOwnerBase : ℕ
  deriving DecidableEq

/-- Faithful 13-word register encoding of `BlockPoolLayout`. -/
word_enc_structure encBlockPoolLayout : BlockPoolLayout where
  M : wordWords, K : wordWords, maxSlabs : wordWords, maxBlks : wordWords,
  bktStride : wordWords, ptrBits : wordWords, w : wordWords, hdrBase : wordWords,
  bktMetaBase : wordWords, slabOfBase : wordWords, tailRingBase : wordWords,
  blkBase : wordWords, tailOwnerBase : wordWords

instance : WordEncoding BlockPoolLayout := ⟨13, encBlockPoolLayout⟩

namespace BlockPoolLayout

section Helpers

variable (L : BlockPoolLayout)

/-- Packed entry capacity of the shared tail-ring and tail-block allocator array. -/
abbrev tailRingCap : ℕ := 6 * L.M * L.K + 16 * L.M

/-- Exclusive end word address of a packed `N`-entry region at `b`. -/
abbrev endOf (b N : ℕ) : ℕ := b + packedWords N L.ptrBits L.w

/-- Word-address interval `[b, L.endOf b N)` of a packed `N`-entry region. -/
abbrev reg (b N : ℕ) : Set ℕ := Set.Ico b (L.endOf b N)

/-- Eight-word header region `[hdrBase, hdrBase + 8)`. -/
abbrev hdrReg : Set ℕ := Set.Ico L.hdrBase (L.hdrBase + 8)

/-- Packed per-bucket metadata region of stride `bktStride` across `M` buckets. -/
abbrev bktMetaReg : Set ℕ := L.reg L.bktMetaBase (L.bktStride * L.M)

/-- Packed per-bucket slab directory region of capacity `M * maxSlabs`. -/
abbrev slabOfReg : Set ℕ := L.reg L.slabOfBase (L.M * L.maxSlabs)

/-- Packed tail-ring and interleaved tail-block stack/map region. -/
abbrev tailRingReg : Set ℕ := L.reg L.tailRingBase L.tailRingCap

/-- Packed physical-block table and unreserved-block stack region. -/
abbrev blkReg : Set ℕ := L.reg L.blkBase (4 * L.maxBlks)

/-- Packed reverse tail-owner `(tailOwnerBkt, tailOwnerRing)` region. -/
abbrev tailOwnerReg : Set ℕ := L.reg L.tailOwnerBase (16 * L.M * L.K)

/-- Union of all six word regions occupied by `BlockPoolLayout`. -/
@[expose] def footprint : Set ℕ :=
  L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.tailOwnerReg

/-- Every word address in `L.footprint` lies strictly below `fr`. -/
@[expose] def inFrontier (fr : ℕ) : Prop := ∀ a ∈ L.footprint, a < fr

/-- Read entry `idx` from `bktMetaReg`. -/
@[expose] def rdBktMeta (m : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readPacked L.bktMetaBase L.ptrBits L.w m idx

/-- Read `slabOf b vp` from `slabOfReg`. -/
@[expose] def rdSlabOf (m : ℕ → ℕ) (b vp : ℕ) : ℕ :=
  readPacked L.slabOfBase L.ptrBits L.w m (b * L.maxSlabs + vp)

/-- Read `tailRing b rk` from `tailRingReg`. -/
@[expose] def rdTailRing (m : ℕ → ℕ) (b rk : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + rk)

/-- Read `freeTbStack i` from `tailRingReg`. -/
@[expose] def rdFreeTbStack (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * i)

/-- Read `tbPhysBlk tb` from `tailRingReg`. -/
@[expose] def rdTbPhysBlk (m : ℕ → ℕ) (tb : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * tb + 1)

/-- Read `blkTag P` from `blkReg`. -/
@[expose] def rdBlkTag (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P)

/-- Read `blkMeta1 P` from `blkReg`. -/
@[expose] def rdBlkMeta1 (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P + 1)

/-- Read `blkMeta2 P` from `blkReg`. -/
@[expose] def rdBlkMeta2 (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P + 2)

/-- Read `unresStack i` from `blkReg`. -/
@[expose] def rdUnresStack (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * i + 3)

/-- Read `tailOwnerBkt t` from `tailOwnerReg`. -/
@[expose] def rdTailOwnerBkt (m : ℕ → ℕ) (t : ℕ) : ℕ :=
  readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t)

/-- Read `tailOwnerRing t` from `tailOwnerReg`. -/
@[expose] def rdTailOwnerRing (m : ℕ → ℕ) (t : ℕ) : ℕ :=
  readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t + 1)

/-- Well-formedness and disjointness invariant for `BlockPoolLayout` at machine width `wM`. -/
structure Valid (wM : ℕ) : Prop where
  hwEq : wM = L.w
  hptrBits : L.ptrBits ≤ wM
  hM : 1 ≤ L.M
  hK : 64 ≤ L.K
  hmaxBlksPos : 1 ≤ L.maxBlks
  hbktStride : 5 ≤ L.bktStride
  hmaxSlabsCap : L.maxSlabs < 2 ^ L.ptrBits
  hmaxBlksCap : L.maxBlks ≤ 2 ^ L.ptrBits
  htailCap : 8 * L.M * L.K ≤ 2 ^ L.ptrBits
  hfitBktMeta : Fits wM (L.bktStride * L.M)
  hfitSlabOf : Fits wM (L.M * L.maxSlabs)
  hfitBlk : Fits wM (4 * L.maxBlks)
  hdisj : List.Pairwise Disjoint
    [L.hdrReg, L.bktMetaReg, L.slabOfReg, L.tailRingReg, L.blkReg, L.tailOwnerReg]
  hfitRegs : Fits wM (L.hdrBase + 8) ∧
    Fits wM (L.endOf L.bktMetaBase (L.bktStride * L.M)) ∧
    Fits wM (L.endOf L.slabOfBase (L.M * L.maxSlabs)) ∧
    Fits wM (L.endOf L.tailRingBase L.tailRingCap) ∧
    Fits wM (L.endOf L.blkBase (4 * L.maxBlks)) ∧
    Fits wM (L.endOf L.tailOwnerBase (16 * L.M * L.K))

/-- Frame on caller-owned slots `5 ≤ s < bktStride` of `bktMetaReg`. -/
@[expose] def BktMetaOtherFrame (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ b < L.M, ∀ s, 5 ≤ s → s < L.bktStride →
    L.rdBktMeta m₂ (L.bktStride * b + s) = L.rdBktMeta m₁ (L.bktStride * b + s)

/-- Six regions of `L : BlockPoolLayout` (`hdrReg`, `bktMetaReg`, `slabOfReg`, `tailRingReg`,
`blkReg`, `tailOwnerReg`) are pairwise disjoint whenever each region's end address precedes the
next region's base. -/
theorem hdisj_of_le
    (h01 : L.hdrBase + 8 ≤ L.bktMetaBase)
    (h12 : L.endOf L.bktMetaBase (L.bktStride * L.M) ≤ L.slabOfBase)
    (h23 : L.endOf L.slabOfBase (L.M * L.maxSlabs) ≤ L.tailRingBase)
    (h34 : L.endOf L.tailRingBase L.tailRingCap ≤ L.blkBase)
    (h45 : L.endOf L.blkBase (4 * L.maxBlks) ≤ L.tailOwnerBase) :
    List.Pairwise Disjoint
      [L.hdrReg, L.bktMetaReg, L.slabOfReg, L.tailRingReg, L.blkReg, L.tailOwnerReg] := by
  have hb1 : L.bktMetaBase ≤ L.endOf L.bktMetaBase (L.bktStride * L.M) := Nat.le_add_right _ _
  have hb2 : L.slabOfBase ≤ L.endOf L.slabOfBase (L.M * L.maxSlabs) := Nat.le_add_right _ _
  have hb3 : L.tailRingBase ≤ L.endOf L.tailRingBase L.tailRingCap := Nat.le_add_right _ _
  have hb4 : L.blkBase ≤ L.endOf L.blkBase (4 * L.maxBlks) := Nat.le_add_right _ _
  have disj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, b₁ ≤ a₂ → Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂) :=
    fun h => Set.Ico_disjoint_Ico.mpr (by omega)
  simp only [hdrReg, bktMetaReg, slabOfReg, tailRingReg, blkReg, tailOwnerReg, reg,
    List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨disj (by omega), disj (by omega), disj (by omega), disj (by omega), disj (by omega)⟩,
    ⟨disj (by omega), disj (by omega), disj (by omega), disj (by omega)⟩,
    ⟨disj (by omega), disj (by omega), disj (by omega)⟩,
    ⟨disj (by omega), disj (by omega)⟩,
    disj (by omega), fun _ h => False.elim h, List.Pairwise.nil⟩

end Helpers

end BlockPoolLayout

/-- Representation relation `BlockPoolRep L bp m` connecting concrete word memory `m` to
`bp : BlockPoolState`. -/
structure BlockPoolRep (L : BlockPoolLayout) (bp : BlockPoolState) (m : ℕ → ℕ) : Prop where
  M_eq : bp.M = L.M
  K_eq : bp.K = L.K
  maxSlabs_eq : bp.maxSlabs = L.maxSlabs
  nSide_lt : bp.nSide < L.maxBlks * L.K
  nSide_fits : Fits L.w bp.nSide
  hdr_nSide : m (L.hdrBase + 0) = bp.nSide
  hdr_unresLen : m (L.hdrBase + 1) = bp.unresLen
  hdr_tbHighWater : m (L.hdrBase + 2) = bp.tbHighWater
  hdr_freeTbTop : m (L.hdrBase + 3) = bp.freeTbTop
  hdr_topSwapAct : m (L.hdrBase + 4) = bp.topSwapAct
  hdr_topSwapSrc : m (L.hdrBase + 5) = bp.topSwapSrc
  hdr_topSwapDst : m (L.hdrBase + 6) = bp.topSwapDst
  hdr_topSwapCur : m (L.hdrBase + 7) = bp.topSwapCur
  bkt_q : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 0) = bp.q b
  bkt_r : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 1) = bp.r b
  bkt_head : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 2) = bp.head b
  bkt_actCode : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 3) = bp.actCode b
  bkt_actBlk : ∀ b < L.M, bp.actCode b ≠ 0 →
    L.rdBktMeta m (L.bktStride * b + 4) = bp.actBlk b
  bkt_slabOf : ∀ b < L.M, ∀ vp < bp.q b, L.rdSlabOf m b vp = bp.slabOf b vp
  bkt_tailRing : ∀ b < L.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
    L.rdTailRing m b ((bp.head b + k) % (6 * L.K)) = bp.tailRing b ((bp.head b + k) % (6 * L.K))
  blkTag : ∀ P ≤ bp.bFull, L.rdBlkTag m P = bp.blkTag P
  blkMeta1 : ∀ P < bp.bFull, L.rdBlkMeta1 m P = bp.blkMeta1 P
  blkMeta2 : ∀ P ≤ bp.bFull, L.rdBlkMeta2 m P = bp.blkMeta2 P
  unresStack : ∀ i < bp.unresLen, L.rdUnresStack m i = bp.unresStack i
  freeTbStack : ∀ i < bp.freeTbTop, L.rdFreeTbStack m i = bp.freeTbStack i
  tbPhysBlk : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    L.rdTbPhysBlk m (bp.blkMeta2 P) = bp.tbPhysBlk (bp.blkMeta2 P)
  tailOwnerBkt : ∀ t, bp.LiveTail t → L.rdTailOwnerBkt m t = bp.tailOwnerBkt t
  tailOwnerRing : ∀ t, bp.LiveTail t → L.rdTailOwnerRing m t = bp.tailOwnerRing t

namespace BlockPoolLayout

/-- All pairwise region disjointness facts unpacked from `L.Valid w`. -/
theorem Valid.disj_pairs {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    (Disjoint L.hdrReg L.bktMetaReg ∧ Disjoint L.hdrReg L.slabOfReg ∧
      Disjoint L.hdrReg L.tailRingReg ∧ Disjoint L.hdrReg L.blkReg ∧
      Disjoint L.hdrReg L.tailOwnerReg) ∧
    (Disjoint L.bktMetaReg L.slabOfReg ∧ Disjoint L.bktMetaReg L.tailRingReg ∧
      Disjoint L.bktMetaReg L.blkReg ∧ Disjoint L.bktMetaReg L.tailOwnerReg) ∧
    (Disjoint L.slabOfReg L.tailRingReg ∧ Disjoint L.slabOfReg L.blkReg ∧
      Disjoint L.slabOfReg L.tailOwnerReg) ∧
    (Disjoint L.tailRingReg L.blkReg ∧ Disjoint L.tailRingReg L.tailOwnerReg) ∧
    Disjoint L.blkReg L.tailOwnerReg := by
  have hp := hval.hdisj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hp
  exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2⟩,
    ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2.1, hp.2.1.2.2.2⟩,
    ⟨hp.2.2.1.1, hp.2.2.1.2.1, hp.2.2.1.2.2⟩,
    ⟨hp.2.2.2.1.1, hp.2.2.2.1.2⟩, hp.2.2.2.2.1⟩

private theorem Valid.nine_le_ptrBits {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    9 ≤ L.ptrBits :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((by decide : 2 ^ 9 = 8 * 1 * 64) ▸
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hval.hM) hval.hK).trans hval.htailCap)

/-- Under `L.Valid wM`, `16 * L.M * L.K` fits in a `wM`-bit word. -/
theorem Valid.fit_tailOwner {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM (16 * L.M * L.K) := by
  have hptr9 := hval.nine_le_ptrBits
  by_cases hbig : L.ptrBits + 2 ≤ wM
  · exact ((show 16 * L.M * L.K = 2 * (8 * L.M * L.K) by ring) ▸
      Nat.mul_le_mul_left 2 hval.htailCap).trans_lt
      (pow_succ' 2 L.ptrBits ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  · have hw_pos : 0 < wM := (by decide : 0 < 9).trans_le (hptr9.trans hval.hptrBits)
    have hsum := packedWords_sum_le_of_disj hval.disj_pairs.2.2.2.1.2 (R := {x | x < 2 ^ wM})
      (fun _ h => h.2.trans hval.hfitRegs.2.2.2.1)
      (fun _ h => h.2.trans hval.hfitRegs.2.2.2.2.2) (fun _ h => h)
    rw [← hval.hwEq] at hsum
    by_contra hnot
    have hmul := Nat.mul_le_mul_left wM (hsum.trans (not_lt.mp hnot))
    have h1 := mul_le_w_mul_packedWords L.tailRingCap L.ptrBits wM hw_pos
    have h2 := mul_le_w_mul_packedWords (16 * L.M * L.K) L.ptrBits wM hw_pos
    have hadd : 22 * L.M * L.K ≤ L.tailRingCap + 16 * L.M * L.K := by
      unfold tailRingCap
      nlinarith
    have hstrict : (16 * wM) * (L.M * L.K) < (22 * L.ptrBits) * (L.M * L.K) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hval.hM (by linarith [hval.hK]))
    nlinarith

/-- Under `L.Valid wM`, machine word width satisfies `11 ≤ wM`. -/
theorem Valid.eleven_le_w {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    11 ≤ wM :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((by decide : 2 ^ 10 = 16 * 1 * 64) ▸
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hval.hM) hval.hK).trans_lt hval.fit_tailOwner)

/-- Under `L.Valid wM`, `0 < L.K`. -/
theorem Valid.K_pos {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : 0 < L.K :=
  lt_of_lt_of_le (by decide) hval.hK

/-- Under `L.Valid wM`, `0 < L.w`. -/
theorem Valid.w_pos {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : 0 < L.w :=
  hval.hwEq ▸ lt_of_lt_of_le (by decide) hval.eleven_le_w

/-- Under `L.Valid wM`, `6 * L.K` fits in a `wM`-bit word. -/
theorem Valid.fits_6K {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM (6 * L.K) :=
  (by nlinarith [hval.hM] : 6 * L.K ≤ 16 * L.M * L.K).trans_lt hval.fit_tailOwner

/-- Under `L.Valid wM`, `L.K` fits in a `wM`-bit word. -/
theorem Valid.fits_K {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : Fits wM L.K :=
  (by omega : L.K ≤ 6 * L.K).trans_lt hval.fits_6K

/-- Under `L.Valid wM`, `L.maxBlks` fits in a `wM`-bit word. -/
theorem Valid.fits_maxBlks {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM L.maxBlks :=
  (by omega : L.maxBlks ≤ 4 * L.maxBlks).trans_lt hval.hfitBlk

/-- Under `L.Valid wM`, `L.tailRingCap` fits in a `wM`-bit word. -/
theorem Valid.fits_tailRingCap {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM L.tailRingCap :=
  (show L.tailRingCap ≤ 16 * L.M * L.K by
    dsimp only [tailRingCap]
    nlinarith [hval.hM, hval.hK]).trans_lt hval.fit_tailOwner

/-- Bundled arithmetic bounds derived from `L.Valid wM` for `omega` callsites. -/
theorem Valid.bounds_for_omega {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    L.bktStride * L.M < 2 ^ wM ∧ L.M * L.maxSlabs < 2 ^ wM ∧ 4 * L.maxBlks < 2 ^ wM ∧
    16 * L.M * L.K < 2 ^ wM ∧ L.M < 2 ^ wM ∧ L.K < 2 ^ wM ∧
    L.bktStride < 2 ^ wM ∧ L.maxSlabs < 2 ^ wM ∧ L.maxBlks < 2 ^ wM ∧
    6 * L.M < 2 ^ wM ∧ 6 * L.K < 2 ^ wM ∧ 64 ≤ L.K := by
  have hfitTO := hval.fit_tailOwner
  have hM := hval.hM
  have hK := hval.hK
  exact ⟨hval.hfitBktMeta, hval.hfitSlabOf, hval.hfitBlk, hfitTO,
    (by nlinarith : L.M ≤ 16 * L.M * L.K).trans_lt hfitTO, hval.fits_K,
    (Nat.le_mul_of_pos_right L.bktStride hM).trans_lt hval.hfitBktMeta,
    (Nat.le_mul_of_pos_left L.maxSlabs hM).trans_lt hval.hfitSlabOf,
    hval.fits_maxBlks, (by nlinarith : 6 * L.M ≤ 16 * L.M * L.K).trans_lt hfitTO,
    hval.fits_6K, hK⟩

/-- Additional word-width, `ptrBits`, and scaling bounds derived from `L.Valid wM` for realization
proofs. -/
theorem Valid.arith_bounds {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    2 ^ 11 ≤ 2 ^ wM ∧ 2 ^ L.ptrBits ≤ 2 ^ wM ∧ 2 * L.K ≤ 2 ^ L.ptrBits ∧
    8 * L.M ≤ 8 * L.M * L.K ∧ 8 * L.M * L.K ≤ 16 * L.M * L.K ∧
    16 * L.K ≤ 16 * L.M * L.K ∧ Fits wM 0 ∧ Fits wM 1 := by
  have h11 : 2 ^ 11 ≤ 2 ^ wM := Nat.pow_le_pow_right (by decide) hval.eleven_le_w
  exact ⟨h11, Nat.pow_le_pow_right (by decide : 0 < 2) hval.hptrBits,
    (Nat.mul_le_mul_right L.K ((by decide : 2 ≤ 8).trans
      (Nat.le_mul_of_pos_right 8 hval.hM))).trans hval.htailCap,
    Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos,
    Nat.mul_le_mul_right L.K (Nat.mul_le_mul_right L.M (by decide : 8 ≤ 16)),
    Nat.mul_le_mul_right L.K (Nat.le_mul_of_pos_right 16 hval.hM),
    Nat.two_pow_pos wM, (by decide : 1 < 2 ^ 11).trans_le h11⟩

/-- Any `L.ptrBits`-bit `readPacked` result fits in `w` bits under `L.Valid w`. -/
theorem Valid.fits_readPacked_ptr {w base idx : ℕ} {m : ℕ → ℕ} {L : BlockPoolLayout}
    (hval : L.Valid w) : Fits w (readPacked base L.ptrBits L.w m idx) :=
  (readPacked_lt _ _ _ _ _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hval.hwEq ▸ hval.hptrBits))

/-- Every encoded word of `BlockPoolLayout` fits in `wM` bits under `Valid wM`. -/
theorem Valid.fits_encode {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    ∀ i, Fits wM (encBlockPoolLayout L i) := by
  have hb := hval.bounds_for_omega
  have hf := hval.hfitRegs
  intro i
  fin_cases i
  all_goals first
    | exact hb.2.2.2.2.1 | exact hb.2.2.2.2.2.1 | exact hb.2.2.2.2.2.2.2.1
    | exact hb.2.2.2.2.2.2.2.2.1 | exact hb.2.2.2.2.2.2.1
    | exact hval.hptrBits.trans_lt Nat.lt_two_pow_self
    | exact hval.hwEq ▸ Nat.lt_two_pow_self
    | exact (by omega : L.hdrBase ≤ L.hdrBase + 8).trans_lt hf.1
    | exact (Nat.le_add_right _ _).trans_lt hf.2.1
    | exact (Nat.le_add_right _ _).trans_lt hf.2.2.1
    | exact (Nat.le_add_right _ _).trans_lt hf.2.2.2.1
    | exact (Nat.le_add_right _ _).trans_lt hf.2.2.2.2.1
    | exact (Nat.le_add_right _ _).trans_lt hf.2.2.2.2.2

/-- Reflexivity of `BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.refl (L : BlockPoolLayout) (m : ℕ → ℕ) :
    L.BktMetaOtherFrame m m :=
  fun _ _ _ _ _ => rfl

/-- Transitivity of `BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.trans {L : BlockPoolLayout} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁₂ : L.BktMetaOtherFrame m₁ m₂) (h₂₃ : L.BktMetaOtherFrame m₂ m₃) :
    L.BktMetaOtherFrame m₁ m₃ :=
  fun b hb s hs5 hs_lt => (h₂₃ b hb s hs5 hs_lt).trans (h₁₂ b hb s hs5 hs_lt)

/-- Subset embeddings for all six regions of `BlockPoolLayout` into `L.footprint`. -/
theorem reg_sub_fp (L : BlockPoolLayout) :
    L.hdrReg ⊆ L.footprint ∧ L.bktMetaReg ⊆ L.footprint ∧ L.slabOfReg ⊆ L.footprint ∧
    L.tailRingReg ⊆ L.footprint ∧ L.blkReg ⊆ L.footprint ∧ L.tailOwnerReg ⊆ L.footprint :=
  ⟨fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))),
   fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
   fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))),
   fun _ h => Or.inl (Or.inl (Or.inr h)),
   fun _ h => Or.inl (Or.inr h),
   fun _ h => Or.inr h⟩

/-- Any state transition whose modification frame is disjoint from `bktMetaReg` preserves
`BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.of_modifies_disj {wM : ℕ} {L : BlockPoolLayout}
    {S : Set ℕ} {s t : Memory.State} (hval : L.Valid wM) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint S L.bktMetaReg) (hm : Memory.Modifies S s t) :
    L.BktMetaOtherFrame s.mem t.mem := by
  intro b hb st _ hst_lt
  have hidx : L.bktStride * b + st < L.bktStride * L.M := by stride_omega
  refine readPacked_congr hval.w_pos (fun a ha => ?_) hidx
  exact hm.2 a (hfr a (L.reg_sub_fp.2.1 ha)) (Set.disjoint_right.mp hdisj ha)

/-- Extract frontier upper bounds for each of the six layout regions from `L.inFrontier fr`. -/
theorem inFrontier_bounds {L : BlockPoolLayout} {fr : ℕ} (hfr : L.inFrontier fr) :
    L.hdrBase + 8 ≤ fr ∧
    L.endOf L.bktMetaBase (L.bktStride * L.M) ≤ fr ∧
    L.endOf L.slabOfBase (L.M * L.maxSlabs) ≤ fr ∧
    L.endOf L.tailRingBase L.tailRingCap ≤ fr ∧
    L.endOf L.blkBase (4 * L.maxBlks) ≤ fr ∧
    L.endOf L.tailOwnerBase (16 * L.M * L.K) ≤ fr :=
  ⟨ico_add_le_of_subset (by decide) (L.reg_sub_fp.1.trans (Set.Subset.refl _)) hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.2.2 hfr⟩

/-- Index `L.bktStride * b + j` lies within `bktMetaReg` for `b < L.M` and `j < 5`. -/
theorem bktMeta_idx_lt {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b j : ℕ} (hb : b < L.M) (hj : j < 5) :
    L.bktStride * b + j < L.bktStride * L.M := by
  have := hval.hbktStride
  stride_omega

/-- Index `L.bktStride * b + j` fits in `wM` bits under `L.Valid wM`. -/
theorem bktMeta_idx_fit {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b j : ℕ} (hb : b < L.M) (hj : j < 5) :
    Fits wM (L.bktStride * b + j) :=
  (bktMeta_idx_lt hval hb hj).trans hval.hfitBktMeta

/-- Base index `L.bktStride * b` lies within `bktMetaReg` for `b < L.M`. -/
theorem bktMeta_base_lt {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b : ℕ} (hb : b < L.M) :
    L.bktStride * b < L.bktStride * L.M :=
  bktMeta_idx_lt hval hb (j := 0) (by decide)

/-- Base index `L.bktStride * b` fits in `wM` bits under `L.Valid wM`. -/
theorem bktMeta_base_fit {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b : ℕ} (hb : b < L.M) :
    Fits wM (L.bktStride * b) :=
  (bktMeta_base_lt hval hb).trans hval.hfitBktMeta

/-- Distinct `(b, j)` bucket-metadata coordinates with `j, j' < 5` map to distinct `bktMetaReg`
indices under `L.Valid w`. -/
theorem bktMeta_idx_inj {w b b' j j' : ℕ} {L : BlockPoolLayout} (hval : L.Valid w)
    (hj : j < 5) (hj' : j' < 5) (hne : b' ≠ b ∨ j' ≠ j) :
    L.bktStride * b' + j' ≠ L.bktStride * b + j := fun heq =>
  have h := Nat.mul_add_inj_right (hj'.trans_le hval.hbktStride) (hj.trans_le hval.hbktStride)
    (by simpa only [Nat.mul_comm L.bktStride] using heq)
  hne.elim (fun hb => hb h.1) (fun hjj => hjj h.2)

/-- Caller-owned slots `5 ≤ s < L.bktStride` never collide with pool-owned slots `j < 5`. -/
theorem bktMeta_slot_ne_other {L : BlockPoolLayout} {b b' j s : ℕ}
    (hj : j < 5) (hs5 : 5 ≤ s) (hslt : s < L.bktStride) :
    L.bktStride * b' + s ≠ L.bktStride * b + j := fun heq =>
  have h := Nat.mul_add_inj_right hslt ((hj.trans_le hs5).trans hslt)
    (by simpa only [Nat.mul_comm L.bktStride] using heq)
  by omega

/-- Index `b * L.maxSlabs + vp` lies within `slabOfReg`. -/
theorem slabOf_idx_lt {L : BlockPoolLayout} {b vp : ℕ}
    (hb : b < L.M) (hvp : vp < L.maxSlabs) :
    b * L.maxSlabs + vp < L.M * L.maxSlabs := by stride_omega

/-- Distinct `(b, vp)` coordinates with `vp₁, vp₂ < L.maxSlabs` map to distinct `slabOfReg`
indices. -/
theorem slabOf_idx_inj {L : BlockPoolLayout} {b₁ vp₁ b₂ vp₂ : ℕ}
    (hvp₁ : vp₁ < L.maxSlabs) (hvp₂ : vp₂ < L.maxSlabs) (hne : b₁ ≠ b₂ ∨ vp₁ ≠ vp₂) :
    b₁ * L.maxSlabs + vp₁ ≠ b₂ * L.maxSlabs + vp₂ := fun heq =>
  have h := Nat.mul_add_inj_right hvp₁ hvp₂ heq
  hne.elim (fun hb => hb h.1) (fun hv => hv h.2)

/-- Index `b * (6 * L.K) + rk` lies within `tailRingReg`. -/
theorem tailRing_idx_lt {L : BlockPoolLayout} {b rk : ℕ}
    (hb : b < L.M) (hrk : rk < 6 * L.K) :
    b * (6 * L.K) + rk < L.tailRingCap := by
  have hmul : (b + 1) * (6 * L.K) ≤ L.M * (6 * L.K) := Nat.mul_le_mul_right _ hb
  unfold tailRingCap
  nlinarith

/-- Distinct `(b, rk)` coordinates with `rk₁, rk₂ < 6 * L.K` map to distinct `tailRingReg`
slots. -/
theorem tailRing_slot_inj {L : BlockPoolLayout} {b₁ rk₁ b₂ rk₂ : ℕ}
    (hrk₁ : rk₁ < 6 * L.K) (hrk₂ : rk₂ < 6 * L.K) (hb_ne : b₁ ≠ b₂ ∨ rk₁ ≠ rk₂) :
    b₁ * (6 * L.K) + rk₁ ≠ b₂ * (6 * L.K) + rk₂ := fun heq =>
  have h := Nat.mul_add_inj_right hrk₁ hrk₂ heq
  hb_ne.elim (fun hb => hb h.1) (fun hr => hr h.2)

/-- Tail-block allocator slots `6 * L.M * L.K + i` never collide with tail-ring slots
`b * (6 * L.K) + rk` when `b < L.M` and `rk < 6 * L.K`. -/
theorem tailRing_slot_ne_tb {L : BlockPoolLayout} {b rk i : ℕ}
    (hb : b < L.M) (hrk : rk < 6 * L.K) :
    6 * L.M * L.K + i ≠ b * (6 * L.K) + rk := by
  have : (b + 1) * (6 * L.K) ≤ L.M * (6 * L.K) := Nat.mul_le_mul_right _ hb
  nlinarith

/-- Interleaved `freeTbStack` and `tbPhysBlk` slots for `tb < 8 * L.M` lie within `tailRingCap`. -/
theorem tb_idx_lt {L : BlockPoolLayout} {tb : ℕ} (htb : tb < 8 * L.M) :
    6 * L.M * L.K + 2 * tb < L.tailRingCap ∧ 6 * L.M * L.K + 2 * tb + 1 < L.tailRingCap := by
  unfold tailRingCap
  exact ⟨by omega, by omega⟩

end BlockPoolLayout

/-- Packed-capacity and word-width bounds implied by `L.Valid w`. -/
theorem ptr_bounds {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    3 ≤ 2 ^ L.ptrBits ∧ L.M ≤ 2 ^ L.ptrBits ∧ 6 * L.K ≤ 2 ^ L.ptrBits ∧
    8 * L.M ≤ 2 ^ L.ptrBits ∧ 8 * L.M * L.K ≤ 2 ^ L.ptrBits ∧ L.maxSlabs < 2 ^ L.ptrBits ∧
    L.maxBlks ≤ 2 ^ L.ptrBits ∧ L.ptrBits ≤ w ∧ L.K < 2 ^ w := by
  have h512 : 512 ≤ 2 ^ L.ptrBits :=
    (by decide : 512 = 2 ^ 9) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hval.nine_le_ptrBits
  have h8M : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right _ hval.K_pos
  have h6K : 6 * L.K ≤ 8 * L.M * L.K := by nlinarith [hval.hM, hval.hK]
  exact ⟨by omega, (by omega : L.M ≤ 8 * L.M).trans (h8M.trans hval.htailCap),
    h6K.trans hval.htailCap, h8M.trans hval.htailCap, hval.htailCap,
    hval.hmaxSlabsCap, hval.hmaxBlksCap, hval.hptrBits, hval.hwEq ▸ hval.fits_K⟩

/-- Combined word-size, pointer-capacity, and header/tail-ring bounds derived from `L.Valid w` for
realization proofs. -/
theorem BlockPoolLayout.Valid.realize_bounds {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    (L.bktStride * L.M < 2 ^ w ∧ L.M * L.maxSlabs < 2 ^ w ∧ 4 * L.maxBlks < 2 ^ w ∧
      16 * L.M * L.K < 2 ^ w ∧ L.M < 2 ^ w ∧ L.K < 2 ^ w ∧ L.bktStride < 2 ^ w ∧
      L.maxSlabs < 2 ^ w ∧ L.maxBlks < 2 ^ w ∧ 6 * L.M < 2 ^ w ∧ 6 * L.K < 2 ^ w ∧ 64 ≤ L.K) ∧
    (2 ^ 11 ≤ 2 ^ w ∧ 2 ^ L.ptrBits ≤ 2 ^ w ∧ 2 * L.K ≤ 2 ^ L.ptrBits ∧
      8 * L.M ≤ 8 * L.M * L.K ∧ 8 * L.M * L.K ≤ 16 * L.M * L.K ∧
      16 * L.K ≤ 16 * L.M * L.K ∧ Fits w 0 ∧ Fits w 1) ∧
    (3 ≤ 2 ^ L.ptrBits ∧ L.M ≤ 2 ^ L.ptrBits ∧ 6 * L.K ≤ 2 ^ L.ptrBits ∧
      8 * L.M ≤ 2 ^ L.ptrBits ∧ 8 * L.M * L.K ≤ 2 ^ L.ptrBits ∧ L.maxSlabs < 2 ^ L.ptrBits ∧
      L.maxBlks ≤ 2 ^ L.ptrBits ∧ L.ptrBits ≤ w ∧ L.K < 2 ^ w) ∧
    Fits w L.tailRingCap ∧ 11 ≤ w ∧ L.hdrBase + 8 < 2 ^ w :=
  ⟨hval.bounds_for_omega, hval.arith_bounds, ptr_bounds hval, hval.fits_tailRingCap,
    hval.eleven_le_w, hval.hwEq ▸ hval.hfitRegs.1⟩

/-- Any single bucket's count is bounded by `bp.nSide` under `CoreValid`. -/
theorem BlockPoolRep.bktCount_le_nSide {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid) (hb : b < L.M) :
    bp.bktCount b ≤ bp.nSide := by
  rw [← hcv.sum_bktCount_eq_nSide]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (hrep.M_eq ▸ hb))

/-- Bucket-`b` slab count lookup at the unshifted base index `L.bktStride * b`. -/
theorem BlockPoolRep.bkt_q₀ {L : BlockPoolLayout} {bp : BlockPoolState} {m : ℕ → ℕ}
    (hrep : BlockPoolRep L bp m) (b : ℕ) (hb : b < L.M) :
    L.rdBktMeta m (L.bktStride * b) = bp.q b :=
  hrep.bkt_q b hb

/-- Header `nSide` lookup at the unshifted base address `L.hdrBase`. -/
theorem BlockPoolRep.hdr_nSide₀ {L : BlockPoolLayout} {bp : BlockPoolState} {m : ℕ → ℕ}
    (hrep : BlockPoolRep L bp m) :
    m L.hdrBase = bp.nSide :=
  hrep.hdr_nSide

/-- Evaluates `actCur` against `K = bp.K`, unifying `BlockPoolLayout` lookups with `bp.actCur`. -/
theorem BlockPoolState.actCur_of_K {bp : BlockPoolState} {K b : ℕ} (hK : bp.K = K) :
    (if bp.actCode b = 0 then 0
      else if bp.actCode b ≤ K then bp.actCode b - 1 else bp.actCode b - K) = bp.actCur b := by
  rw [BlockPoolState.actCur, hK]

/-- Bound check for both entries (`2 * tIdx` and `2 * tIdx + 1`) of a tail-owner slot. -/
theorem BlockPoolLayout.tailOwner_idx_lt {L : BlockPoolLayout} {tIdx : ℕ}
    (ht : tIdx < 8 * L.M * L.K) :
    2 * tIdx < 16 * L.M * L.K ∧ 2 * tIdx + 1 < 16 * L.M * L.K := by
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  rw [h16]
  exact ⟨by omega, by omega⟩

/-- Encodes `Option PhysSwap` into `ℕ × (ℕ × ℕ)` (`0` for `none`, `(1, (p₁, p₂))` for `some`). -/
@[expose] def encOptSwap : Option PhysSwap → ℕ × (ℕ × ℕ)
  | none => (0, (0, 0))
  | some sw => (1, (sw.p₁, sw.p₂))

/-! ## `PackedRecord` cell-map view of `BlockPoolLayout` -/

/-- Named cells across all six disjoint regions of `BlockPoolLayout`. -/
inductive BlockPoolCell where
  | hdr (j : ℕ) | bktMeta (idx : ℕ) | slabOf (idx : ℕ)
  | tailRing (idx : ℕ) | blk (idx : ℕ) | tailOwner (idx : ℕ)
  deriving DecidableEq

namespace BlockPoolCell

/-- Conditional single-point function update: returns `Function.update f a v` when `p` holds and
`f` otherwise. -/
@[expose] def updIf {α β : Type} [DecidableEq α] (p : Prop) [Decidable p]
    (f : α → β) (a : α) (v : β) : α → β :=
  if p then Function.update f a v else f

/-- `updIf` leaves every point distinct from the target unchanged without splitting `p`. -/
@[scoped simp] theorem updIf_of_ne {α β : Type} [DecidableEq α] {p : Prop} [Decidable p]
    {f : α → β} {a b : α} {v : β} (h : b ≠ a) : updIf p f a v b = f b := by
  unfold updIf
  split_ifs
  · exact Function.update_of_ne h ..
  · rfl

/-- Project a `.hdr` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_hdr {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.hdr i) v (.hdr j) = Function.update (fun k => g (.hdr k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj) ..

/-- Project a `.bktMeta` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_bktMeta {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.bktMeta i) v (.bktMeta j) =
      Function.update (fun k => g (.bktMeta k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj) ..

/-- Project a `.slabOf` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_slabOf {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.slabOf i) v (.slabOf j) =
      Function.update (fun k => g (.slabOf k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.slabOf.inj) ..

/-- Project a `.tailRing` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_tailRing {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.tailRing i) v (.tailRing j) =
      Function.update (fun k => g (.tailRing k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj) ..

/-- Project a `.blk` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_blk {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.blk i) v (.blk j) = Function.update (fun k => g (.blk k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.blk.inj) ..

/-- Project a `.tailOwner` update on `BlockPoolCell → α` to a `ℕ → α` update. -/
@[scoped simp] theorem update_tailOwner {α : Type} (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    Function.update g (.tailOwner i) v (.tailOwner j) =
      Function.update (fun k => g (.tailOwner k)) i v j :=
  Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailOwner.inj) ..

private theorem updIf_apply_of_injective {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    {p : Prop} [Decidable p] {c : γ → α} (hc : Function.Injective c)
    (g : α → β) (i j : γ) (v : β) :
    updIf p g (c i) v (c j) = updIf p (fun k => g (c k)) i v j := by
  unfold updIf
  split_ifs
  · exact Function.update_apply_of_injective g hc i v j
  · rfl

/-- Project a conditional `.bktMeta` update to a `ℕ → α` conditional update. -/
@[scoped simp] theorem updIf_bktMeta {α : Type} {p : Prop} [Decidable p]
    (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    updIf p g (.bktMeta i) v (.bktMeta j) = updIf p (fun k => g (.bktMeta k)) i v j :=
  updIf_apply_of_injective (fun _ _ => BlockPoolCell.bktMeta.inj) ..

/-- Project a conditional `.slabOf` update to a `ℕ → α` conditional update. -/
@[scoped simp] theorem updIf_slabOf {α : Type} {p : Prop} [Decidable p]
    (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    updIf p g (.slabOf i) v (.slabOf j) = updIf p (fun k => g (.slabOf k)) i v j :=
  updIf_apply_of_injective (fun _ _ => BlockPoolCell.slabOf.inj) ..

/-- Project a conditional `.tailRing` update to a `ℕ → α` conditional update. -/
@[scoped simp] theorem updIf_tailRing {α : Type} {p : Prop} [Decidable p]
    (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    updIf p g (.tailRing i) v (.tailRing j) = updIf p (fun k => g (.tailRing k)) i v j :=
  updIf_apply_of_injective (fun _ _ => BlockPoolCell.tailRing.inj) ..

/-- Project a conditional `.blk` update to a `ℕ → α` conditional update. -/
@[scoped simp] theorem updIf_blk {α : Type} {p : Prop} [Decidable p]
    (g : BlockPoolCell → α) (i j : ℕ) (v : α) :
    updIf p g (.blk i) v (.blk j) = updIf p (fun k => g (.blk k)) i v j :=
  updIf_apply_of_injective (fun _ _ => BlockPoolCell.blk.inj) ..

end BlockPoolCell

namespace BlockPoolLayout

/-- Cell admissibility predicate for `BlockPoolLayout.packedLayout`. -/
@[expose] def cellOk (L : BlockPoolLayout) : BlockPoolCell → Prop
  | .hdr j => j < 8 | .bktMeta i => i < L.bktStride * L.M | .slabOf i => i < L.M * L.maxSlabs
  | .tailRing i => i < L.tailRingCap | .blk i => i < 4 * L.maxBlks
  | .tailOwner i => i < 16 * L.M * L.K

/-- Decidability of `L.cellOk`. -/
instance instDecidablePredCellOk (L : BlockPoolLayout) : DecidablePred L.cellOk
  | .hdr _ | .bktMeta _ | .slabOf _ | .tailRing _ | .blk _ | .tailOwner _ =>
    inferInstanceAs (Decidable (_ < _))

/-- Bit width of each cell: `L.w` for header words and `L.ptrBits` for packed array slots. -/
@[expose] def cellWidth (L : BlockPoolLayout) : BlockPoolCell → ℕ
  | .hdr _ => L.w | _ => L.ptrBits

private def cellRegIdx : BlockPoolCell → Fin 6
  | .hdr _ => 0 | .bktMeta _ => 1 | .slabOf _ => 2
  | .tailRing _ => 3 | .blk _ => 4 | .tailOwner _ => 5

private def regAt (L : BlockPoolLayout) (r : Fin 6) : Set ℕ :=
  [L.hdrReg, L.bktMetaReg, L.slabOfReg, L.tailRingReg, L.blkReg, L.tailOwnerReg][r.val]

private def cellWordAddr (L : BlockPoolLayout) : BlockPoolCell → ℕ
  | .hdr j => L.hdrBase + j
  | .bktMeta i => L.bktMetaBase + wordOffset L.ptrBits L.w i
  | .slabOf i => L.slabOfBase + wordOffset L.ptrBits L.w i
  | .tailRing i => L.tailRingBase + wordOffset L.ptrBits L.w i
  | .blk i => L.blkBase + wordOffset L.ptrBits L.w i
  | .tailOwner i => L.tailOwnerBase + wordOffset L.ptrBits L.w i

private def cellBitOff (L : BlockPoolLayout) : BlockPoolCell → ℕ
  | .hdr _ => 0
  | .bktMeta i | .slabOf i | .tailRing i | .blk i | .tailOwner i => bitOffset L.ptrBits L.w i

private theorem cellBitOff_lt {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w) (c : BlockPoolCell) :
    L.cellBitOff c < L.w := by
  cases c <;> first | exact hval.w_pos | exact bitOffset_lt hval.w_pos

private theorem cellWidth_le {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w) (c : BlockPoolCell) :
    L.cellWidth c ≤ L.w := by
  cases c <;> first | exact le_rfl | exact hval.hwEq ▸ hval.hptrBits

private theorem cellWordAddr_mem_reg {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w)
    {c : BlockPoolCell} (hc : L.cellOk c) :
    L.cellWordAddr c ∈ L.regAt (cellRegIdx c) ∧
    (L.w < L.cellBitOff c + L.cellWidth c → L.cellWordAddr c + 1 ∈ L.regAt (cellRegIdx c)) := by
  cases c with
  | hdr j =>
    dsimp only [cellOk, cellWordAddr, cellBitOff, cellWidth, cellRegIdx, regAt, hdrReg] at hc ⊢
    exact ⟨⟨Nat.le_add_right _ _, by omega⟩, fun h => by omega⟩
  | bktMeta i | slabOf i | tailRing i | blk i | tailOwner i =>
    dsimp only [cellOk, cellWordAddr, cellBitOff, cellWidth, cellRegIdx, regAt, bktMetaReg,
      slabOfReg, tailRingReg, blkReg, tailOwnerReg, reg, endOf] at hc ⊢
    have := wordOffset_add_one_lt_packedWords (k := L.ptrBits) hval.w_pos hc
    exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩

/-- `PackedRecord.Layout` packaging all six disjoint regions of `L : BlockPoolLayout`. -/
def packedLayout {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w) :
    PackedRecord.Layout L.cellOk L.cellWidth L.w where
  wordAddr := L.cellWordAddr
  bitOff := L.cellBitOff
  bitOff_lt c _ := L.cellBitOff_lt hval c
  width_le c _ := L.cellWidth_le hval c
  disjoint c₁ c₂ hc₁ hc₂ hne := by
    by_cases hr : cellRegIdx c₁ = cellRegIdx c₂
    · cases c₁ <;> cases c₂ <;> dsimp only [cellRegIdx, cellWordAddr, cellBitOff, cellWidth] at hr ⊢
      all_goals
        first
        | exact absurd hr (by decide)
        | (rename_i j₁ j₂
           have : j₁ ≠ j₂ := fun h => hne (congrArg BlockPoolCell.hdr h)
           exact PackedRecord.disjoint_bits_of_word_disjoint (R₁ := {_}) (R₂ := {_})
             (Set.disjoint_singleton.mpr (by omega)) hval.w_pos le_rfl hval.w_pos le_rfl
             rfl (by omega) rfl (by omega))
        | exact PackedRecord.disjoint_bits_of_packed_ne fun h => hne (congrArg _ h)
    · have hp := List.pairwise_iff_getElem.mp hval.hdisj
      have hdisj : Disjoint (L.regAt (cellRegIdx c₁)) (L.regAt (cellRegIdx c₂)) :=
        (lt_or_gt_of_ne (Fin.val_ne_of_ne hr)).elim
          (hp _ _ (cellRegIdx c₁).isLt (cellRegIdx c₂).isLt)
          fun h => (hp _ _ (cellRegIdx c₂).isLt (cellRegIdx c₁).isLt h).symm
      have hm₁ := L.cellWordAddr_mem_reg hval hc₁
      have hm₂ := L.cellWordAddr_mem_reg hval hc₂
      exact PackedRecord.disjoint_bits_of_word_disjoint hdisj (L.cellBitOff_lt hval c₁)
        (L.cellWidth_le hval c₁) (L.cellBitOff_lt hval c₂) (L.cellWidth_le hval c₂)
        hm₁.1 hm₁.2 hm₂.1 hm₂.2

private theorem cellWords_sub_fp {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w)
    {c : BlockPoolCell} (hc : L.cellOk c) {a : ℕ}
    (ha : a ∈ (L.packedLayout hval).cellWords c) : a ∈ L.footprint :=
  let hm := L.cellWordAddr_mem_reg hval hc
  let hs : L.regAt (cellRegIdx c) ⊆ L.footprint := match c with
    | .hdr _ => L.reg_sub_fp.1 | .bktMeta _ => L.reg_sub_fp.2.1 | .slabOf _ => L.reg_sub_fp.2.2.1
    | .tailRing _ => L.reg_sub_fp.2.2.2.1 | .blk _ => L.reg_sub_fp.2.2.2.2.1
    | .tailOwner _ => L.reg_sub_fp.2.2.2.2.2
  ha.elim (fun h => h ▸ hs hm.1) (fun h => h.2 ▸ hs (hm.2 h.1))

section AbsRead
variable {w idx : ℕ} {L : BlockPoolLayout} {m : ℕ → ℕ}

/-- Reading header word `j < 8` agrees with `packedLayout.abs`. -/
theorem abs_hdr {j : ℕ} (hval : L.Valid w) (hj : j < 8) (hm : m (L.hdrBase + j) < 2 ^ L.w) :
    (L.packedLayout hval).abs m (.hdr j) = m (L.hdrBase + j) :=
  ((L.packedLayout hval).mem_eq_abs (i := .hdr j) hj rfl rfl hm).symm

/-- Recover header word `s.mem (L.hdrBase + j)` from `packedLayout.abs s.mem (.hdr j)`. -/
theorem hdr_eq_of_abs {j v : ℕ} {s : Memory.State} (hval : L.Valid w)
    (hwf : Memory.WellFormed w s) (hj : j < 8)
    (h : (L.packedLayout hval).abs s.mem (.hdr j) = v) : s.mem (L.hdrBase + j) = v :=
  (L.abs_hdr hval hj (hval.hwEq ▸ hwf.mem_fits _)).symm.trans h

/-- Reading a `bktMetaReg` entry agrees with `packedLayout.abs`. -/
theorem abs_bktMeta (hval : L.Valid w) (hidx : idx < L.bktStride * L.M) :
    (L.packedLayout hval).abs m (.bktMeta idx) = L.rdBktMeta m idx :=
  ((L.packedLayout hval).readPacked_eq_abs (i := .bktMeta idx) hidx rfl rfl).symm

/-- Reading a `slabOfReg` entry agrees with `packedLayout.abs`. -/
theorem abs_slabOf (hval : L.Valid w) (hidx : idx < L.M * L.maxSlabs) :
    (L.packedLayout hval).abs m (.slabOf idx) = readPacked L.slabOfBase L.ptrBits L.w m idx :=
  ((L.packedLayout hval).readPacked_eq_abs (i := .slabOf idx) hidx rfl rfl).symm

/-- Reading a `tailRingReg` entry agrees with `packedLayout.abs`. -/
theorem abs_tailRing (hval : L.Valid w) (hidx : idx < L.tailRingCap) :
    (L.packedLayout hval).abs m (.tailRing idx) = readPacked L.tailRingBase L.ptrBits L.w m idx :=
  ((L.packedLayout hval).readPacked_eq_abs (i := .tailRing idx) hidx rfl rfl).symm

/-- Reading a `blkReg` entry agrees with `packedLayout.abs`. -/
theorem abs_blk (hval : L.Valid w) (hidx : idx < 4 * L.maxBlks) :
    (L.packedLayout hval).abs m (.blk idx) = readPacked L.blkBase L.ptrBits L.w m idx :=
  ((L.packedLayout hval).readPacked_eq_abs (i := .blk idx) hidx rfl rfl).symm

/-- Reading a `tailOwnerReg` entry agrees with `packedLayout.abs`. -/
theorem abs_tailOwner (hval : L.Valid w) (hidx : idx < 16 * L.M * L.K) :
    (L.packedLayout hval).abs m (.tailOwner idx) = readPacked L.tailOwnerBase L.ptrBits L.w m idx :=
  ((L.packedLayout hval).readPacked_eq_abs (i := .tailOwner idx) hidx rfl rfl).symm

end AbsRead

/-- Backing memory region for a `BlockPoolCell`. -/
@[expose] def cellReg (L : BlockPoolLayout) : BlockPoolCell → Set ℕ
  | .hdr _ => L.hdrReg | .bktMeta _ => L.bktMetaReg | .slabOf _ => L.slabOfReg
  | .tailRing _ => L.tailRingReg | .blk _ => L.blkReg | .tailOwner _ => L.tailOwnerReg

/-- Disjointness preservation for `packedLayout.abs` across `Memory.Modifies S`. -/
theorem abs_eq_of_modifies_disj {w : ℕ} {S : Set ℕ} {L : BlockPoolLayout} {s t : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s.frontier) (hm : Memory.Modifies S s t)
    {c : BlockPoolCell} (hdisj : Disjoint S (L.cellReg c)) :
    (L.packedLayout hval).abs t.mem c = (L.packedLayout hval).abs s.mem c := by
  by_cases hc : L.cellOk c
  · have hreg : L.regAt (cellRegIdx c) = L.cellReg c := by cases c <;> rfl
    exact (L.packedLayout hval).abs_apply_congr fun a ha =>
      hm.2 a (hfr a (L.cellWords_sub_fp hval hc ha)) (Set.disjoint_right.mp (hreg ▸ hdisj) (by
        have hmem := L.cellWordAddr_mem_reg hval hc
        exact ha.elim (· ▸ hmem.1) fun h => h.2 ▸ hmem.2 h.1))
  · rw [PackedRecord.Layout.abs_of_not_ok _ _ hc, PackedRecord.Layout.abs_of_not_ok _ _ hc]

/-- Derive `BktMetaOtherFrame` from agreement of `packedLayout.abs` on `5 ≤ s < bktStride`. -/
theorem BktMetaOtherFrame.of_abs {w : ℕ} {L : BlockPoolLayout} {m₁ m₂ : ℕ → ℕ} (hval : L.Valid w)
    (h : ∀ b < L.M, ∀ s, 5 ≤ s → s < L.bktStride →
      (L.packedLayout hval).abs m₂ (.bktMeta (L.bktStride * b + s)) =
        (L.packedLayout hval).abs m₁ (.bktMeta (L.bktStride * b + s))) :
    L.BktMetaOtherFrame m₁ m₂ := fun b hb s hs5 hslt => by
  have hidx : L.bktStride * b + s < L.bktStride * L.M := by stride_omega
  rw [← L.abs_bktMeta hval hidx, ← L.abs_bktMeta hval hidx]
  exact h b hb s hs5 hslt

end BlockPoolLayout

/-- Header word `j < 8` of `bp : BlockPoolState` (slots `0..7`). -/
@[expose] def BlockPoolState.hdrVal (bp : BlockPoolState) : ℕ → ℕ
  | 0 => bp.nSide
  | 1 => bp.unresLen
  | 2 => bp.tbHighWater
  | 3 => bp.freeTbTop
  | 4 => bp.topSwapAct
  | 5 => bp.topSwapSrc
  | 6 => bp.topSwapDst
  | 7 => bp.topSwapCur
  | _ => 0

/-- Per-bucket metadata slot `j < 5` of `bp : BlockPoolState` for bucket `b`. -/
@[expose] def BlockPoolState.bktMetaVal (bp : BlockPoolState) (b : ℕ) : ℕ → ℕ
  | 0 => bp.q b
  | 1 => bp.r b
  | 2 => bp.head b
  | 3 => bp.actCode b
  | 4 => bp.actBlk b
  | _ => 0

/-- Abstract cell-map representation of `bp : BlockPoolState` over `g : BlockPoolCell → ℕ`. -/
structure BlockPoolAbsRep (L : BlockPoolLayout) (bp : BlockPoolState)
    (g : BlockPoolCell → ℕ) : Prop where
  hdr : ∀ j < 8, g (.hdr j) = bp.hdrVal j
  bktMeta : ∀ b < L.M, ∀ j < 5, (j = 4 → bp.actCode b ≠ 0) →
    g (.bktMeta (L.bktStride * b + j)) = bp.bktMetaVal b j
  bkt_slabOf : ∀ b < L.M, ∀ vp < bp.q b, g (.slabOf (b * L.maxSlabs + vp)) = bp.slabOf b vp
  bkt_tailRing : ∀ b < L.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
    g (.tailRing (b * (6 * L.K) + (bp.head b + k) % (6 * L.K))) =
      bp.tailRing b ((bp.head b + k) % (6 * L.K))
  blkTag : ∀ P ≤ bp.bFull, g (.blk (4 * P)) = bp.blkTag P
  blkMeta1 : ∀ P < bp.bFull, g (.blk (4 * P + 1)) = bp.blkMeta1 P
  blkMeta2 : ∀ P ≤ bp.bFull, g (.blk (4 * P + 2)) = bp.blkMeta2 P
  unresStack : ∀ i < bp.unresLen, g (.blk (4 * i + 3)) = bp.unresStack i
  freeTbStack : ∀ i < bp.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp.freeTbStack i
  tbPhysBlk : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    g (.tailRing (6 * L.M * L.K + 2 * bp.blkMeta2 P + 1)) = bp.tbPhysBlk (bp.blkMeta2 P)
  tailOwnerBkt : ∀ u, bp.LiveTail u → g (.tailOwner (2 * u)) = bp.tailOwnerBkt u
  tailOwnerRing : ∀ u, bp.LiveTail u → g (.tailOwner (2 * u + 1)) = bp.tailOwnerRing u

/-- Transfer `BlockPoolAbsRep.bktMeta` across a transition mutating at most bucket `b`. -/
theorem BlockPoolAbsRep.bktMeta_single {w b : ℕ} {L : BlockPoolLayout} {bp bp' : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hb : b < L.M) (a₀ : BlockPoolAbsRep L bp g₀)
    (hq_ne : ∀ b' ≠ b, bp'.q b' = bp.q b') (hr_ne : ∀ b' ≠ b, bp'.r b' = bp.r b')
    (hhd_ne : ∀ b' ≠ b, bp'.head b' = bp.head b')
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hab_ne : ∀ b' ≠ b, bp'.actBlk b' = bp.actBlk b')
    (hg_ne : ∀ b' j, (∀ j₁ < 5, L.bktStride * b' + j ≠ L.bktStride * b + j₁) →
      g (.bktMeta (L.bktStride * b' + j)) = g₀ (.bktMeta (L.bktStride * b' + j)))
    (h0 : g₀ (.bktMeta (L.bktStride * b + 0)) = bp.q b →
      g (.bktMeta (L.bktStride * b + 0)) = bp'.q b)
    (h1 : g₀ (.bktMeta (L.bktStride * b + 1)) = bp.r b →
      g (.bktMeta (L.bktStride * b + 1)) = bp'.r b)
    (h2 : g₀ (.bktMeta (L.bktStride * b + 2)) = bp.head b →
      g (.bktMeta (L.bktStride * b + 2)) = bp'.head b)
    (h3 : g₀ (.bktMeta (L.bktStride * b + 3)) = bp.actCode b →
      g (.bktMeta (L.bktStride * b + 3)) = bp'.actCode b)
    (h4 : bp'.actCode b ≠ 0 →
      (bp.actCode b ≠ 0 → g₀ (.bktMeta (L.bktStride * b + 4)) = bp.actBlk b) →
      g (.bktMeta (L.bktStride * b + 4)) = bp'.actBlk b) :
    ∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j := fun b' hb' j hj hact => by
  by_cases he : b' = b
  · subst he
    match j, hj, hact with
    | 0, _, _ => exact h0 (a₀.bktMeta b' hb 0 (by decide) fun h => absurd h (by decide))
    | 1, _, _ => exact h1 (a₀.bktMeta b' hb 1 (by decide) fun h => absurd h (by decide))
    | 2, _, _ => exact h2 (a₀.bktMeta b' hb 2 (by decide) fun h => absurd h (by decide))
    | 3, _, _ => exact h3 (a₀.bktMeta b' hb 3 (by decide) fun h => absurd h (by decide))
    | 4, _, hc => exact h4 (hc rfl) fun h => a₀.bktMeta b' hb 4 (by decide) fun _ => h
  · rw [hg_ne b' j fun _ hj₁ => BlockPoolLayout.bktMeta_idx_inj hval hj₁ hj (Or.inl he),
      a₀.bktMeta b' hb' j hj (hac_ne b' he ▸ hact)]
    match j, hj with
    | 0, _ => exact (hq_ne b' he).symm | 1, _ => exact (hr_ne b' he).symm
    | 2, _ => exact (hhd_ne b' he).symm | 3, _ => exact (hac_ne b' he).symm
    | 4, _ => exact (hab_ne b' he).symm

private structure AbsBridges {w : ℕ} (L : BlockPoolLayout) (hval : L.Valid w)
    (bp : BlockPoolState) (m : ℕ → ℕ) : Prop where
  bkt : ∀ b < L.M, ∀ j < 5, (L.packedLayout hval).abs m (.bktMeta (L.bktStride * b + j)) =
    L.rdBktMeta m (L.bktStride * b + j)
  slab : ∀ b < L.M, ∀ vp < bp.q b,
    (L.packedLayout hval).abs m (.slabOf (b * L.maxSlabs + vp)) = L.rdSlabOf m b vp
  tr : ∀ b < L.M, ∀ k,
    (L.packedLayout hval).abs m (.tailRing (b * (6 * L.K) + (bp.head b + k) % (6 * L.K))) =
      L.rdTailRing m b ((bp.head b + k) % (6 * L.K))
  blk : ∀ i < 4 * L.maxBlks,
    (L.packedLayout hval).abs m (.blk i) = readPacked L.blkBase L.ptrBits L.w m i
  ftb : ∀ i < bp.freeTbTop,
    (L.packedLayout hval).abs m (.tailRing (6 * L.M * L.K + 2 * i)) = L.rdFreeTbStack m i
  tb : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    (L.packedLayout hval).abs m (.tailRing (6 * L.M * L.K + 2 * bp.blkMeta2 P + 1)) =
      L.rdTbPhysBlk m (bp.blkMeta2 P)
  own : ∀ u, bp.LiveTail u →
    (L.packedLayout hval).abs m (.tailOwner (2 * u)) = L.rdTailOwnerBkt m u ∧
    (L.packedLayout hval).abs m (.tailOwner (2 * u + 1)) = L.rdTailOwnerRing m u

private theorem absBridges_of_bounds {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w)
    (hq : ∀ b < L.M, bp.q b ≤ L.maxSlabs)
    (hft : bp.freeTbTop ≤ 8 * L.M)
    (htb : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P < 8 * L.M)
    (hlive : ∀ u, bp.LiveTail u → u < 8 * L.M * L.K) :
    AbsBridges L hval bp m :=
  { bkt := fun _ hb _ hj => L.abs_bktMeta hval (BlockPoolLayout.bktMeta_idx_lt hval hb hj)
    slab := fun b hb _ hvp => L.abs_slabOf hval (BlockPoolLayout.slabOf_idx_lt hb
      (hvp.trans_le (hq b hb)))
    tr := fun _ hb _ => L.abs_tailRing hval (BlockPoolLayout.tailRing_idx_lt hb
      (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)))
    blk := fun _ hi => L.abs_blk hval hi
    ftb := fun _ hi => L.abs_tailRing hval (BlockPoolLayout.tb_idx_lt (hi.trans_le hft)).1
    tb := fun P hP ht => L.abs_tailRing hval (BlockPoolLayout.tb_idx_lt (htb P hP ht)).2
    own := fun _ hu =>
      let hi := BlockPoolLayout.tailOwner_idx_lt (hlive _ hu)
      ⟨L.abs_tailOwner hval hi.1, L.abs_tailOwner hval hi.2⟩ }

private theorem absBridges_of_valid {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hcv : bp.CoreValid)
    (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs) :
    AbsBridges L hval bp m :=
  absBridges_of_bounds hval
    (fun b hb => hms ▸ (hcv.bkt_bounds b (hM.symm ▸ hb)).1)
    (hM ▸ hcv.freeTbTop_le_max)
    (fun P hP ht => hM ▸ (hcv.tbAlloc.tb_fwd P hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max)
    (fun _ hu => (hcv.liveTail_lt hu).trans_eq (by rw [hM, hK]))

/-- Project `BlockPoolRep L bp s.mem` into the abstract cell-map view `BlockPoolAbsRep`. -/
theorem BlockPoolRep.to_absRep {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s) (hcv : bp.CoreValid)
    (r : BlockPoolRep L bp s.mem) :
    BlockPoolAbsRep L bp ((L.packedLayout hval).abs s.mem) :=
  let hBf := hcv.bFull_lt_maxBlks (r.K_eq ▸ r.nSide_lt)
  let B := absBridges_of_valid (m := s.mem) hval hcv r.M_eq r.K_eq r.maxSlabs_eq
  { hdr := fun j hj => (L.abs_hdr hval hj (hval.hwEq ▸ hwf.mem_fits _)).trans (match j, hj with
      | 0, _ => r.hdr_nSide | 1, _ => r.hdr_unresLen | 2, _ => r.hdr_tbHighWater
      | 3, _ => r.hdr_freeTbTop | 4, _ => r.hdr_topSwapAct | 5, _ => r.hdr_topSwapSrc
      | 6, _ => r.hdr_topSwapDst | 7, _ => r.hdr_topSwapCur)
    bktMeta := fun b hb j hj h4 => (B.bkt b hb j hj).trans (match j, hj with
      | 0, _ => r.bkt_q b hb | 1, _ => r.bkt_r b hb | 2, _ => r.bkt_head b hb
      | 3, _ => r.bkt_actCode b hb | 4, _ => r.bkt_actBlk b hb (h4 rfl))
    bkt_slabOf := fun b hb vp hvp => (B.slab b hb vp hvp).trans (r.bkt_slabOf b hb vp hvp)
    bkt_tailRing := fun b hb k hk1 hk2 => (B.tr b hb k).trans (r.bkt_tailRing b hb k hk1 hk2)
    blkTag := fun P hP => (fun _ => (B.blk _ (by omega)).trans (r.blkTag P hP)) (hP.trans_lt hBf)
    blkMeta1 := fun P hP => (fun _ => (B.blk _ (by omega)).trans (r.blkMeta1 P hP)) (hP.trans hBf)
    blkMeta2 := fun P hP =>
      (fun _ => (B.blk _ (by omega)).trans (r.blkMeta2 P hP)) (hP.trans_lt hBf)
    unresStack := fun i hi => (fun _ => (B.blk _ (by omega)).trans (r.unresStack i hi))
      (hi.trans_le (hcv.unresLen_le_bFull.trans hBf.le))
    freeTbStack := fun i hi => (B.ftb i hi).trans (r.freeTbStack i hi)
    tbPhysBlk := fun P hP ht => (B.tb P hP ht).trans (r.tbPhysBlk P hP ht)
    tailOwnerBkt := fun u hu => (B.own u hu).1.trans (r.tailOwnerBkt u hu)
    tailOwnerRing := fun u hu => (B.own u hu).2.trans (r.tailOwnerRing u hu) }

/-- Reconstruct `BlockPoolRep L bp t.mem` from `BlockPoolAbsRep` using explicit layout index bounds
(usable when `bp.CoreValid` is not available at the call site). -/
theorem BlockPoolRep.of_absRep_bounds {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {t : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w t)
    (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hns_lt : bp.nSide < L.maxBlks * L.K)
    (hq : ∀ b < L.M, bp.q b ≤ L.maxSlabs)
    (hu : bp.unresLen ≤ L.maxBlks)
    (hft : bp.freeTbTop ≤ 8 * L.M)
    (htb : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P < 8 * L.M)
    (hlive : ∀ u, bp.LiveTail u → u < 8 * L.M * L.K)
    (a : BlockPoolAbsRep L bp ((L.packedLayout hval).abs t.mem)) :
    BlockPoolRep L bp t.mem :=
  let hBf : bp.bFull < L.maxBlks :=
    (Nat.div_lt_iff_lt_mul (hK.symm ▸ hval.K_pos)).mpr (hK.symm ▸ hns_lt)
  let B := absBridges_of_bounds (m := t.mem) hval hq hft htb hlive
  let hd j hj := (L.abs_hdr hval hj (hval.hwEq ▸ hwf.mem_fits _)).symm.trans (a.hdr j hj)
  let h0 : t.mem (L.hdrBase + 0) = bp.nSide := hd 0 (by decide)
  let bm b hb j hj h4 := (B.bkt b hb j hj).symm.trans (a.bktMeta b hb j hj h4)
  { M_eq := hM, K_eq := hK, maxSlabs_eq := hms, nSide_lt := hns_lt
    nSide_fits := h0 ▸ hval.hwEq ▸ hwf.mem_fits _
    hdr_nSide := h0, hdr_unresLen := hd 1 (by decide)
    hdr_tbHighWater := hd 2 (by decide), hdr_freeTbTop := hd 3 (by decide)
    hdr_topSwapAct := hd 4 (by decide), hdr_topSwapSrc := hd 5 (by decide)
    hdr_topSwapDst := hd 6 (by decide), hdr_topSwapCur := hd 7 (by decide)
    bkt_q := fun b hb => bm b hb 0 (by decide) fun h => absurd h (by decide)
    bkt_r := fun b hb => bm b hb 1 (by decide) fun h => absurd h (by decide)
    bkt_head := fun b hb => bm b hb 2 (by decide) fun h => absurd h (by decide)
    bkt_actCode := fun b hb => bm b hb 3 (by decide) fun h => absurd h (by decide)
    bkt_actBlk := fun b hb hc => bm b hb 4 (by decide) fun _ => hc
    bkt_slabOf := fun b hb vp hvp => (B.slab b hb vp hvp).symm.trans (a.bkt_slabOf b hb vp hvp)
    bkt_tailRing := fun b hb k hk1 hk2 => (B.tr b hb k).symm.trans (a.bkt_tailRing b hb k hk1 hk2)
    blkTag := fun P hP => (fun _ => (B.blk _ (by omega)).symm.trans (a.blkTag P hP))
      (hP.trans_lt hBf)
    blkMeta1 := fun P hP => (fun _ => (B.blk _ (by omega)).symm.trans (a.blkMeta1 P hP))
      (hP.trans hBf)
    blkMeta2 := fun P hP => (fun _ => (B.blk _ (by omega)).symm.trans (a.blkMeta2 P hP))
      (hP.trans_lt hBf)
    unresStack := fun i hi => (fun _ => (B.blk _ (by omega)).symm.trans (a.unresStack i hi))
      (hi.trans_le hu)
    freeTbStack := fun i hi => (B.ftb i hi).symm.trans (a.freeTbStack i hi)
    tbPhysBlk := fun P hP ht => (B.tb P hP ht).symm.trans (a.tbPhysBlk P hP ht)
    tailOwnerBkt := fun u hu => (B.own u hu).1.symm.trans (a.tailOwnerBkt u hu)
    tailOwnerRing := fun u hu => (B.own u hu).2.symm.trans (a.tailOwnerRing u hu) }

/-- Reconstruct `BlockPoolRep L bp t.mem` from `BlockPoolAbsRep` on `packedLayout.abs t.mem`. -/
theorem BlockPoolRep.of_absRep {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {t : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w t) (hcv : bp.CoreValid)
    (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hns_lt : bp.nSide < L.maxBlks * L.K)
    (a : BlockPoolAbsRep L bp ((L.packedLayout hval).abs t.mem)) :
    BlockPoolRep L bp t.mem :=
  BlockPoolRep.of_absRep_bounds hval hwf hM hK hms hns_lt
    (fun b hb => hms ▸ (hcv.bkt_bounds b (hM.symm ▸ hb)).1)
    (hcv.unresLen_le_bFull.trans (hcv.bFull_lt_maxBlks (hK ▸ hns_lt)).le)
    (hM ▸ hcv.freeTbTop_le_max)
    (fun P hP ht => hM ▸ (hcv.tbAlloc.tb_fwd P hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max)
    (fun _ hu => (hcv.liveTail_lt hu).trans_eq (by rw [hM, hK])) a

/-- Transfer `BlockPoolRep` across memory `m₁ → m₂` when all non-header `packedLayout.abs` cells
agree, updating only the four `topSwap*` header fields (pass `bp.topSwap*` when unchanged). -/
theorem BlockPoolRep.of_nonHdr_abs {w act src dst cur : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {m₁ m₂ : ℕ → ℕ} (hval : L.Valid w) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L bp m₁)
    (h03 : ∀ j < 4, m₂ (L.hdrBase + j) = m₁ (L.hdrBase + j))
    (h4 : m₂ (L.hdrBase + 4) = act) (h5 : m₂ (L.hdrBase + 5) = src)
    (h6 : m₂ (L.hdrBase + 6) = dst) (h7 : m₂ (L.hdrBase + 7) = cur)
    (hnon : ∀ c, (∀ j, c ≠ .hdr j) → L.cellOk c →
      (L.packedLayout hval).abs m₂ c = (L.packedLayout hval).abs m₁ c) :
    BlockPoolRep L
      { bp with topSwapAct := act, topSwapSrc := src, topSwapDst := dst, topSwapCur := cur } m₂ :=
  let hBf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  let B₁ := absBridges_of_valid (m := m₁) hval hcv hrep.M_eq hrep.K_eq hrep.maxSlabs_eq
  let B₂ := absBridges_of_valid (m := m₂) hval hcv hrep.M_eq hrep.K_eq hrep.maxSlabs_eq
  let hnon' : ∀ c, (∀ j, c ≠ .hdr j) →
      (L.packedLayout hval).abs m₂ c = (L.packedLayout hval).abs m₁ c := fun c hc =>
    if hok : L.cellOk c then hnon c hc hok
    else (PackedRecord.Layout.abs_of_not_ok _ _ hok).trans
      (PackedRecord.Layout.abs_of_not_ok _ _ hok).symm
  let tr {c r₁ r₂} (h : ∀ j, c ≠ .hdr j := by simp)
      (e₂ : (L.packedLayout hval).abs m₂ c = r₂) (e₁ : (L.packedLayout hval).abs m₁ c = r₁) :=
    e₂.symm.trans ((hnon' c h).trans e₁)
  let hbm {b j} (hb : b < L.M) (hj : j < 5) := tr (e₂ := B₂.bkt b hb j hj) (e₁ := B₁.bkt b hb j hj)
  let hbk {i} (hi : i < 4 * L.maxBlks) := tr (e₂ := B₂.blk i hi) (e₁ := B₁.blk i hi)
  { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
    nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
    hdr_nSide := (h03 0 (by decide)).trans hrep.hdr_nSide
    hdr_unresLen := (h03 1 (by decide)).trans hrep.hdr_unresLen
    hdr_tbHighWater := (h03 2 (by decide)).trans hrep.hdr_tbHighWater
    hdr_freeTbTop := (h03 3 (by decide)).trans hrep.hdr_freeTbTop
    hdr_topSwapAct := h4, hdr_topSwapSrc := h5, hdr_topSwapDst := h6, hdr_topSwapCur := h7
    bkt_q := fun b hb => (hbm hb (by decide)).trans (hrep.bkt_q b hb)
    bkt_r := fun b hb => (hbm hb (by decide)).trans (hrep.bkt_r b hb)
    bkt_head := fun b hb => (hbm hb (by decide)).trans (hrep.bkt_head b hb)
    bkt_actCode := fun b hb => (hbm hb (by decide)).trans (hrep.bkt_actCode b hb)
    bkt_actBlk := fun b hb hc => (hbm hb (by decide)).trans (hrep.bkt_actBlk b hb hc)
    bkt_slabOf := fun b hb vp hvp =>
      (tr (e₂ := B₂.slab b hb vp hvp) (e₁ := B₁.slab b hb vp hvp)).trans
        (hrep.bkt_slabOf b hb vp hvp)
    bkt_tailRing := fun b hb k hk1 hk2 =>
      (tr (e₂ := B₂.tr b hb k) (e₁ := B₁.tr b hb k)).trans (hrep.bkt_tailRing b hb k hk1 hk2)
    blkTag := fun P hP => (fun _ => (hbk (by omega)).trans (hrep.blkTag P hP)) (hP.trans_lt hBf)
    blkMeta1 := fun P hP => (fun _ => (hbk (by omega)).trans (hrep.blkMeta1 P hP)) (hP.trans hBf)
    blkMeta2 := fun P hP => (fun _ => (hbk (by omega)).trans (hrep.blkMeta2 P hP)) (hP.trans_lt hBf)
    unresStack := fun i hi => (fun _ => (hbk (by omega)).trans (hrep.unresStack i hi))
      (hi.trans_le (hcv.unresLen_le_bFull.trans hBf.le))
    freeTbStack := fun i hi =>
      (tr (e₂ := B₂.ftb i hi) (e₁ := B₁.ftb i hi)).trans (hrep.freeTbStack i hi)
    tbPhysBlk := fun P hP ht =>
      (tr (e₂ := B₂.tb P hP ht) (e₁ := B₁.tb P hP ht)).trans (hrep.tbPhysBlk P hP ht)
    tailOwnerBkt := fun t ht =>
      (tr (e₂ := (B₂.own t ht).1) (e₁ := (B₁.own t ht).1)).trans (hrep.tailOwnerBkt t ht)
    tailOwnerRing := fun t ht =>
      (tr (e₂ := (B₂.own t ht).2) (e₁ := (B₁.own t ht).2)).trans (hrep.tailOwnerRing t ht) }

/-- Memory congruence for `BlockPoolRep` across functions agreeing on `L.footprint`. -/
theorem BlockPoolRep.congr_mem {wM : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m₁ m₂ : ℕ → ℕ} (hval : L.Valid wM) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L bp m₁) (h : ∀ a ∈ L.footprint, m₂ a = m₁ a) :
    BlockPoolRep L bp m₂ :=
  have hh : ∀ j < 8, m₂ (L.hdrBase + j) = m₁ (L.hdrBase + j) :=
    fun j hj => h _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩)
  BlockPoolRep.of_nonHdr_abs hval hcv hrep (fun j hj => hh j (by omega))
    ((hh 4 (by decide)).trans hrep.hdr_topSwapAct) ((hh 5 (by decide)).trans hrep.hdr_topSwapSrc)
    ((hh 6 (by decide)).trans hrep.hdr_topSwapDst) ((hh 7 (by decide)).trans hrep.hdr_topSwapCur)
    fun c _ hc => (L.packedLayout hval).abs_apply_congr fun a ha =>
      h a (L.cellWords_sub_fp hval hc ha)

/-- Construct `BlockPoolRep` for `BlockPoolState.empty` from the initialized header words, bucket
metadata slots `0..3`, block-0 tag/meta2 entries, and tail-block-0 physical-block entry. -/
theorem BlockPoolRep.of_empty_fields {wM : ℕ} {L : BlockPoolLayout} {m : ℕ → ℕ}
    (hval : L.Valid wM)
    (hhdr : ∀ j < 8, m (L.hdrBase + j) = if j = 2 then 1 else 0)
    (hbkt : ∀ b < L.M, ∀ j < 4, L.rdBktMeta m (L.bktStride * b + j) = 0)
    (hblk0 : readPacked L.blkBase L.ptrBits L.w m 0 = 0)
    (hblk2 : readPacked L.blkBase L.ptrBits L.w m 2 = 0)
    (htb0 : readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 1) = 0) :
    BlockPoolRep L (BlockPoolState.empty L.M L.K L.maxSlabs) m :=
  have hP0 : ∀ {P}, P ≤ (BlockPoolState.empty L.M L.K L.maxSlabs).bFull → P = 0 := fun hP => by
    simpa [BlockPoolState.bFull, BlockPoolState.empty] using hP
  { M_eq := rfl, K_eq := rfl, maxSlabs_eq := rfl
    nSide_lt := Nat.mul_pos hval.hmaxBlksPos hval.K_pos
    nSide_fits := hval.hwEq ▸ Nat.two_pow_pos _
    hdr_nSide := hhdr 0 (by decide), hdr_unresLen := hhdr 1 (by decide)
    hdr_tbHighWater := hhdr 2 (by decide), hdr_freeTbTop := hhdr 3 (by decide)
    hdr_topSwapAct := hhdr 4 (by decide), hdr_topSwapSrc := hhdr 5 (by decide)
    hdr_topSwapDst := hhdr 6 (by decide), hdr_topSwapCur := hhdr 7 (by decide)
    bkt_q := fun b hb => hbkt b hb 0 (by decide), bkt_r := fun b hb => hbkt b hb 1 (by decide)
    bkt_head := fun b hb => hbkt b hb 2 (by decide)
    bkt_actCode := fun b hb => hbkt b hb 3 (by decide)
    bkt_actBlk := fun _ _ h => absurd rfl h
    bkt_slabOf := fun _ _ _ h => by simp [BlockPoolState.empty] at h
    bkt_tailRing := fun _ _ _ _ h => by simp [BlockPoolState.empty] at h
    blkTag := fun _ hP => hP0 hP ▸ hblk0
    blkMeta1 := fun _ hP => by simp [BlockPoolState.bFull, BlockPoolState.empty] at hP
    blkMeta2 := fun _ hP => hP0 hP ▸ hblk2
    unresStack := fun _ h => by simp [BlockPoolState.empty] at h
    freeTbStack := fun _ h => by simp [BlockPoolState.empty] at h
    tbPhysBlk := fun _ hP _ => hP0 hP ▸ by
      simpa [BlockPoolLayout.rdTbPhysBlk, BlockPoolState.empty] using htb0
    tailOwnerBkt := fun _ ⟨_, _, _, _, hlt, _⟩ => by simp [BlockPoolState.empty] at hlt
    tailOwnerRing := fun _ ⟨_, _, _, _, hlt, _⟩ => by simp [BlockPoolState.empty] at hlt }

/-- Representation of `BlockPoolState.empty` in memory zeroed across `footprint \ {hdrBase + 2}`
with `m (hdrBase + 2) = 1`. -/
theorem BlockPoolRep.of_zero {wM : ℕ} {L : BlockPoolLayout} {m : ℕ → ℕ}
    (hval : L.Valid wM)
    (hz : ∀ a ∈ L.footprint, a ≠ L.hdrBase + 2 → m a = 0)
    (h2 : m (L.hdrBase + 2) = 1) :
    BlockPoolRep L (BlockPoolState.empty L.M L.K L.maxSlabs) m :=
  have hd := hval.disj_pairs
  have hrz : ∀ {base N idx : ℕ}, L.reg base N ⊆ L.footprint →
      Disjoint L.hdrReg (L.reg base N) → idx < N → readPacked base L.ptrBits L.w m idx = 0 :=
    fun hsub hdR hidx => readPacked_eq_zero_of_zero_range hval.w_pos hidx fun _ h1 h2' =>
      hz _ (hsub ⟨h1, h2'⟩) fun h =>
        Set.disjoint_left.mp hdR
          (show L.hdrBase + 2 ∈ L.hdrReg from ⟨Nat.le_add_right _ _, by omega⟩) (h ▸ ⟨h1, h2'⟩)
  BlockPoolRep.of_empty_fields hval
    (fun j hj => by
      split_ifs with h
      · exact h ▸ h2
      · exact hz _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩) (by omega))
    (fun _ hb _ hj =>
      hrz L.reg_sub_fp.2.1 hd.1.1 (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)))
    (hrz L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by linarith [hval.hmaxBlksPos]))
    (hrz L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by linarith [hval.hmaxBlksPos]))
    (hrz L.reg_sub_fp.2.2.2.1 hd.1.2.2.1
      (BlockPoolLayout.tb_idx_lt (tb := 0) (Nat.mul_pos (by decide) hval.hM)).2)

/-- Framed triple for reading one `L.ptrBits`-bit packed word at zero offset. -/
theorem ft_rdPacked {w base N idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) :
    Memory.FramedTriple w s₀
      (readPackedGenProg (((base, 0), (L.ptrBits, L.w)), idx)) 2 ∅
      fun r t => r = readPacked base L.ptrBits L.w s₀.mem idx ∧ t = s₀ := by
  have hfr' : base + packedWords N L.ptrBits L.w ≤ s₀.frontier := hfr
  have hft := framedTriple_readPacked0 (w := w) (base := base) (N := N) (k := L.ptrBits)
    (idx := idx) (s := s₀) (hval.hwEq ▸ hval.w_pos) hidx (hval.hwEq ▸ hfr')
  simpa only [← hval.hwEq] using hft

/-- Framed triple for writing one `L.ptrBits`-bit packed word at zero offset. -/
theorem ft_wrPacked {w base N idx val : ℕ} {S : Set ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) (hsub : L.reg base N ⊆ S) :
    Memory.FramedTriple w s₀
      (writePackedGenProg ((((base, 0), (L.ptrBits, L.w)), idx), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked base L.ptrBits L.w s₀.mem idx val, s₀.frontier⟩ := by
  have hfr' : base + packedWords N L.ptrBits L.w ≤ s₀.frontier := hfr
  have hft := framedTriple_writePacked0 (w := w) (base := base) (N := N) (k := L.ptrBits)
    (idx := idx) (val := val) (S := S) (s := s₀) (hval.hwEq ▸ hval.w_pos) hval.hptrBits
    hidx hwf (hval.hwEq ▸ hfr') (hval.hwEq ▸ hsub)
  simpa only [← hval.hwEq] using hft

private theorem realizesBounded_slot_glue {α β γ : Type} [WordEncoding α] [WordEncoding β]
    [WordEncoding γ] [NeZero (WordEncoding.width α)] {p : β → Memory.Prog γ} {f : α → β}
    {P₁ : ℕ → α → Memory.State → Prop} {P₂ : ℕ → β → Memory.State → Prop}
    (g : Fin (WordEncoding.width β) → (Fin (WordEncoding.width α) → ℕ) → ℕ)
    (hg : ∀ a i, WordEncoding.encode (f a) i = g i (WordEncoding.encode a))
    (hgc : ∀ i, GlueComputable .exact (g i) (fun _ => True)
      (fun v => Finset.univ.sup' Finset.univ_nonempty v))
    (hp : RealizesBounded .exact p WordEncoding.encode WordEncoding.encode P₂ (fun _ _ => 0))
    (hpre : ∀ w a s, P₁ w a s → P₂ w (f a) s) :
    RealizesBounded .exact (fun a => p (f a)) WordEncoding.encode WordEncoding.encode
      P₁ (fun _ _ => 0) :=
  let k₁ := WordEncoding.width α
  let k₂ := WordEncoding.width β
  let hpure := RealizesBounded.pure₀_sup (B := .exact) (WordEncoding.encode (α := α))
    (WordEncoding.encode (α := β)) f g hg hgc
  let hr := hp.reindex (fun x : α × β => x.2)
    (((WordEncoding.encode (α := α)).prodMap (WordEncoding.encode (α := β))).trans
      (Fin.appendEquiv k₁ k₂).toEmbedding)
    (Fin.natAdd k₁) (fun _ i => (Fin.append_right _ _ i).symm)
  let hbind := RealizesBounded.bind₀_of_run hpure hr (fun a _ => f a) (fun _ s => s)
    (fun _ _ => rfl) (fun _ _ => rfl)
  (hbind.congr (fun _ => (pure_bind _ _).symm)).consequence
    (fun w a s _ _ h => ⟨trivial, hpre w a s h⟩) (fun _ _ => le_rfl)

private theorem realizesBounded_rdSlot (slot : Fin 13) (NFn : BlockPoolLayout → ℕ)
    (hfitReg : ∀ {w} {L : BlockPoolLayout}, L.Valid w →
      Fits w (encBlockPoolLayout L slot + packedWords (NFn L) L.ptrBits L.w)) :
    RealizesBounded .exact
      (fun (L, idx) => readPackedGenProg (((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx))
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < NFn L) (fun _ _ => 0) :=
  realizesBounded_slot_glue
    (f := fun p : BlockPoolLayout × ℕ => (((encBlockPoolLayout p.1 slot, 0), (p.1.ptrBits, p.1.w)),
      p.2))
    (fun (i : Fin 5) v => match i.val with
      | 0 => v (Fin.castAdd 1 slot) | 1 => 0 | 2 => v ⟨5, by decide⟩
      | 3 => v ⟨6, by decide⟩ | _ => v ⟨13, by decide⟩)
    (fun ⟨L, idx⟩ (i : Fin 5) => by
      fin_cases i
      · dsimp [WordEncoding.encode, WordEncoding.width, Fin.appendEquiv]
        rw [Fin.append_left]
        rfl
      all_goals rfl)
    (fun (i : Fin 5) => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
    realizesBounded_readPackedGen fun _ ⟨L, idx⟩ _ ⟨hv, hi⟩ =>
      ⟨NFn L, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits, hi,
        by simpa only [packedWords, Nat.add_zero, hv.hwEq] using hfitReg hv⟩

private theorem realizesBounded_wrSlot (slot : Fin 13) (NFn : BlockPoolLayout → ℕ)
    (hfitReg : ∀ {w} {L : BlockPoolLayout}, L.Valid w →
      Fits w (encBlockPoolLayout L slot + packedWords (NFn L) L.ptrBits L.w)) :
    RealizesBounded .exact
      (fun (L, (idx, val)) =>
        writePackedGenProg ((((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx), val))
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < NFn L ∧ Fits w val) (fun _ _ => 0) :=
  realizesBounded_slot_glue
    (f := fun p : BlockPoolLayout × (ℕ × ℕ) =>
      ((((encBlockPoolLayout p.1 slot, 0), (p.1.ptrBits, p.1.w)), p.2.1), p.2.2))
    (fun (i : Fin 6) v => match i.val with
      | 0 => v (Fin.castAdd 2 slot) | 1 => 0 | 2 => v (Fin.castAdd 2 5)
      | 3 => v (Fin.castAdd 2 6) | 4 => v ⟨13, by decide⟩ | _ => v ⟨14, by decide⟩)
    (fun ⟨L, ⟨idx, val⟩⟩ (i : Fin 6) => by
      fin_cases i
      · dsimp [WordEncoding.encode, WordEncoding.width, Fin.appendEquiv]
        rw [Fin.append_left]
        rfl
      all_goals rfl)
    (fun (i : Fin 6) => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
    realizesBounded_writePackedGen fun _ ⟨L, ⟨idx, val⟩⟩ _ ⟨hv, hi, _⟩ =>
      ⟨NFn L, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits, hi,
        by simpa only [packedWords, Nat.add_zero, hv.hwEq] using hfitReg hv⟩

/-- Read entry `idx` from `bktMetaReg`. -/
@[expose] def rdBktMetaProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.bktMetaBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `slabOfReg`. -/
@[expose] def rdSlabOfIdxProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.slabOfBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `tailRingReg`. -/
@[expose] def rdTailRingIdxProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.tailRingBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `blkReg`. -/
@[expose] def rdBlkArrProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.blkBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `tailOwnerReg`. -/
@[expose] def rdTailOwnerProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.tailOwnerBase, 0), (L.ptrBits, L.w)), idx)

/-- Write `(idx, val)` into `bktMetaReg`. -/
@[expose] def wrBktMetaProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.bktMetaBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `slabOfReg`. -/
@[expose] def wrSlabOfIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.slabOfBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `tailRingReg`. -/
@[expose] def wrTailRingIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.tailRingBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `blkReg`. -/
@[expose] def wrBlkArrProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.blkBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `tailOwnerReg`. -/
@[expose] def wrTailOwnerProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.tailOwnerBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Bounded realization for `rdBktMetaProg`. -/
theorem realizesBounded_rdBktMeta :
    RealizesBounded .exact rdBktMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.bktStride * L.M) (fun _ _ => 0) :=
  realizesBounded_rdSlot 8 (fun L => L.bktStride * L.M) (fun h => h.hfitRegs.2.1)

/-- Bounded realization for `rdSlabOfIdxProg`. -/
theorem realizesBounded_rdSlabOfIdx :
    RealizesBounded .exact rdSlabOfIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.M * L.maxSlabs) (fun _ _ => 0) :=
  realizesBounded_rdSlot 9 (fun L => L.M * L.maxSlabs) (fun h => h.hfitRegs.2.2.1)

/-- Bounded realization for `rdTailRingIdxProg`. -/
theorem realizesBounded_rdTailRingIdx :
    RealizesBounded .exact rdTailRingIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.tailRingCap) (fun _ _ => 0) :=
  realizesBounded_rdSlot 10 (fun L => L.tailRingCap) (fun h => h.hfitRegs.2.2.2.1)

/-- Bounded realization for `rdBlkArrProg`. -/
theorem realizesBounded_rdBlkArr :
    RealizesBounded .exact rdBlkArrProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < 4 * L.maxBlks) (fun _ _ => 0) :=
  realizesBounded_rdSlot 11 (fun L => 4 * L.maxBlks) (fun h => h.hfitRegs.2.2.2.2.1)

/-- Bounded realization for `rdTailOwnerProg`. -/
theorem realizesBounded_rdTailOwner :
    RealizesBounded .exact rdTailOwnerProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < 16 * L.M * L.K) (fun _ _ => 0) :=
  realizesBounded_rdSlot 12 (fun L => 16 * L.M * L.K) (fun h => h.hfitRegs.2.2.2.2.2)

/-- Bounded realization for `wrBktMetaProg`. -/
theorem realizesBounded_wrBktMeta :
    RealizesBounded .exact wrBktMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < L.bktStride * L.M ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 8 (fun L => L.bktStride * L.M) (fun h => h.hfitRegs.2.1)

/-- Bounded realization for `wrSlabOfIdxProg`. -/
theorem realizesBounded_wrSlabOfIdx :
    RealizesBounded .exact wrSlabOfIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < L.M * L.maxSlabs ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 9 (fun L => L.M * L.maxSlabs) (fun h => h.hfitRegs.2.2.1)

/-- Bounded realization for `wrTailRingIdxProg`. -/
theorem realizesBounded_wrTailRingIdx :
    RealizesBounded .exact wrTailRingIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < L.tailRingCap ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 10 (fun L => L.tailRingCap) (fun h => h.hfitRegs.2.2.2.1)

/-- Bounded realization for `wrBlkArrProg`. -/
theorem realizesBounded_wrBlkArr :
    RealizesBounded .exact wrBlkArrProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < 4 * L.maxBlks ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 11 (fun L => 4 * L.maxBlks) (fun h => h.hfitRegs.2.2.2.2.1)

/-- Bounded realization for `wrTailOwnerProg`. -/
theorem realizesBounded_wrTailOwner :
    RealizesBounded .exact wrTailOwnerProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < 16 * L.M * L.K ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 12 (fun L => 16 * L.M * L.K) (fun h => h.hfitRegs.2.2.2.2.2)

/-- Client result of `rdBktMetaProg`. -/
@[client_simps] theorem clientResult_rdBktMetaProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdBktMetaProg (L, idx)) = L.rdBktMeta s.mem idx := rfl

/-- Client state of `rdBktMetaProg`. -/
@[client_simps] theorem clientState_rdBktMetaProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (rdBktMetaProg (L, idx)) = s := rfl

/-- Client result of `rdSlabOfIdxProg`. -/
@[client_simps] theorem clientResult_rdSlabOfIdxProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdSlabOfIdxProg (L, idx)) =
      readPacked L.slabOfBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdSlabOfIdxProg`. -/
@[client_simps] theorem clientState_rdSlabOfIdxProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (rdSlabOfIdxProg (L, idx)) = s := rfl

/-- Client result of `rdTailRingIdxProg`. -/
@[client_simps] theorem clientResult_rdTailRingIdxProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdTailRingIdxProg (L, idx)) =
      readPacked L.tailRingBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdTailRingIdxProg`. -/
@[client_simps] theorem clientState_rdTailRingIdxProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (rdTailRingIdxProg (L, idx)) = s := rfl

/-- Client result of `rdBlkArrProg`. -/
@[client_simps] theorem clientResult_rdBlkArrProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdBlkArrProg (L, idx)) =
      readPacked L.blkBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdBlkArrProg`. -/
@[client_simps] theorem clientState_rdBlkArrProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (rdBlkArrProg (L, idx)) = s := rfl

/-- Client result of `rdTailOwnerProg`. -/
@[client_simps] theorem clientResult_rdTailOwnerProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdTailOwnerProg (L, idx)) =
      readPacked L.tailOwnerBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdTailOwnerProg`. -/
@[client_simps] theorem clientState_rdTailOwnerProg (L : BlockPoolLayout) (idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (rdTailOwnerProg (L, idx)) = s := rfl

/-- Memory-cost lower bound for `wrBktMetaProg` (used by loop termination). -/
theorem memoryCost_wrBktMetaProg (L : BlockPoolLayout) (idx val : ℕ) (s : Memory.State) :
    4 ≤ memoryCost (wrBktMetaProg (L, (idx, val))) s := by
  unfold wrBktMetaProg writePackedGenProg
  rw [memoryCost_writePackedProg]

/-- Framed triple for reading `bktMetaReg`. -/
theorem ft_rdBktMeta {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.bktStride * L.M) :
    Memory.FramedTriple w s₀ (rdBktMetaProg (L, idx)) 2 ∅ fun r t =>
      r = L.rdBktMeta s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.1 hidx

/-- Framed triple for reading `slabOfReg`. -/
theorem ft_rdSlabOf {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.M * L.maxSlabs) :
    Memory.FramedTriple w s₀ (rdSlabOfIdxProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.slabOfBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.1 hidx

/-- Framed triple for reading `tailRingReg`. -/
theorem ft_rdTailRing {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.tailRingCap) :
    Memory.FramedTriple w s₀ (rdTailRingIdxProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.tailRingBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1 hidx

/-- Framed triple for reading `blkReg`. -/
theorem ft_rdBlk {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀ (rdBlkArrProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.blkBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.1 hidx

/-- Framed triple for reading `tailOwnerReg`. -/
theorem ft_rdTailOwner {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < 16 * L.M * L.K) :
    Memory.FramedTriple w s₀ (rdTailOwnerProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.2 hidx

/-- Generic framed triple for writing one `L.ptrBits`-bit slot in `[base, L.endOf base N)`. -/
theorem ft_wrSlot {w base N idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (writePackedGenProg ((((base, 0), (L.ptrBits, L.w)), idx), val)) 4 (L.reg base N)
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked base L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked base L.ptrBits L.w t.mem idx' =
          readPacked base L.ptrBits L.w s₀.mem idx' := by
  refine (ft_wrPacked hval hwf hfr hidx Set.Subset.rfl).wellFormed hwf |>.mono
    le_rfl fun r t ⟨⟨hr, ht⟩, hwt⟩ => ?_
  subst ht
  exact ⟨hr, rfl, hwt, readPacked_writePacked_self _ _ _ _ _ hv,
    fun _ hne => readPacked_writePacked_of_ne hval.w_pos _ hne _⟩

/-- Framed triple for writing one entry in `bktMetaReg`. -/
theorem ft_wrBktMeta {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < L.bktStride * L.M) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBktMetaProg (L, (idx, val))) 4 L.bktMetaReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        L.rdBktMeta t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → L.rdBktMeta t.mem idx' = L.rdBktMeta s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.1 hidx hv

/-- Framed triple for writing one entry in `tailRingReg`. -/
theorem ft_wrTailRing {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < L.tailRingCap) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrTailRingIdxProg (L, (idx, val))) 4 L.tailRingReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked L.tailRingBase L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked L.tailRingBase L.ptrBits L.w t.mem idx' =
          readPacked L.tailRingBase L.ptrBits L.w s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1 hidx hv

/-- Framed triple for writing one entry in `blkReg`. -/
theorem ft_wrBlk {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < 4 * L.maxBlks) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBlkArrProg (L, (idx, val))) 4 L.blkReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked L.blkBase L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked L.blkBase L.ptrBits L.w t.mem idx' =
          readPacked L.blkBase L.ptrBits L.w s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.1 hidx hv

/-- Reading from a packed region disjoint from `S` is preserved across `Modifies S`. -/
theorem rdPacked_eq_of_modifies_disj {w base N idx : ℕ} {S : Set ℕ}
    {L : BlockPoolLayout} {s t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s.frontier)
    (hsub : L.reg base N ⊆ L.footprint) (hdisj : Disjoint S (L.reg base N))
    (hidx : idx < N) (hm : Memory.Modifies S s t) :
    readPacked base L.ptrBits L.w t.mem idx = readPacked base L.ptrBits L.w s.mem idx :=
  readPacked_congr hval.w_pos
    (fun a ha => hm.2 a (hfr a (hsub ha)) (Set.disjoint_right.mp hdisj ha)) hidx

/-- Reading from `hdrReg` is preserved across `Modifies S` when `Disjoint S L.hdrReg`. -/
theorem hdr_eq_of_modifies_disj {S : Set ℕ} {L : BlockPoolLayout} {s t : Memory.State}
    {j : ℕ} (hfr : L.inFrontier s.frontier) (hj : j < 8) (hdisj : Disjoint S L.hdrReg)
    (hm : Memory.Modifies S s t) :
    t.mem (L.hdrBase + j) = s.mem (L.hdrBase + j) :=
  hm.2 _ (hfr _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩))
    (Set.disjoint_right.mp hdisj ⟨Nat.le_add_right _ _, by omega⟩)

section WriteAbs
variable {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}

/-- Postcondition asserting `r = ()`, preserved frontier, `WellFormed w`, and exact
`packedLayout.abs` cell map `f`. -/
abbrev AbsPost (L : BlockPoolLayout) (hval : L.Valid w) (s₀ : Memory.State)
    (f : BlockPoolCell → ℕ) : Unit → Memory.State → Prop :=
  fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
    (L.packedLayout hval).abs t.mem = f

/-- Postcondition of a single-cell write updating `(L.packedLayout hval).abs` at `c` to `val`. -/
abbrev WriteAbsPost (L : BlockPoolLayout) (hval : L.Valid w) (s₀ : Memory.State)
    (c : BlockPoolCell) (val : ℕ) : Unit → Memory.State → Prop :=
  AbsPost L hval s₀ (Function.update ((L.packedLayout hval).abs s₀.mem) c val)

/-- Sequentially compose two `AbsPost` framed triples, threading frontier, `WellFormed`, and
the abstract cell map `packedLayout.abs`. -/
theorem ft_abs_seq {c₁ c₂ : ℕ} {S₁ S₂ S : Set ℕ} {p₁ p₂ : Memory.Prog Unit}
    {f₁ f₂ : BlockPoolCell → ℕ} {hval : L.Valid w}
    (h₁ : Memory.FramedTriple w s₀ p₁ c₁ S₁ (AbsPost L hval s₀ f₁))
    (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    (h₂ : ∀ s₁, s₁.frontier = s₀.frontier → Memory.WellFormed w s₁ →
      (L.packedLayout hval).abs s₁.mem = f₁ →
      Memory.FramedTriple w s₁ p₂ c₂ S₂ (AbsPost L hval s₁ f₂)) :
    Memory.FramedTriple w s₀ (do p₁; p₂) (c₁ + c₂) S (AbsPost L hval s₀ f₂) :=
  Memory.FramedTriple.bind_same ((h₁.frame_mono hS₁).mono le_rfl fun _ s₁ ⟨_, fr₁, hw₁, g₁⟩ =>
    (h₂ s₁ fr₁ hw₁ g₁).frame_mono hS₂ |>.mono le_rfl fun _ _ ⟨hr, fr₂, hw₂, g₂⟩ =>
      ⟨hr, fr₂.trans fr₁, hw₂, g₂⟩)

/-- Transport a `WriteAbsPost` triple to `AbsPost` over `f` given `abs s₀.mem = f`. -/
theorem ft_wr_on {c v : ℕ} {S : Set ℕ} {p : Memory.Prog Unit} {cell : BlockPoolCell}
    {f : BlockPoolCell → ℕ} {hval : L.Valid w}
    (h : Memory.FramedTriple w s₀ p c S (WriteAbsPost L hval s₀ cell v))
    (g : (L.packedLayout hval).abs s₀.mem = f) :
    Memory.FramedTriple w s₀ p c S (AbsPost L hval s₀ (Function.update f cell v)) :=
  h.mono le_rfl fun _ _ ⟨hr, fr, hw, ga⟩ => ⟨hr, fr, hw, by rw [ga, g]⟩

/-- Chain a single-cell `WriteAbsPost` write before a continuation `p₂` whose `AbsPost` is `f₂`. -/
theorem ft_abs_wr {c₁ c₂ v : ℕ} {S₁ S₂ S : Set ℕ} {p₁ p₂ : Memory.Prog Unit}
    {cell : BlockPoolCell} {f₁ f₂ : BlockPoolCell → ℕ} {hval : L.Valid w}
    (h₁ : Memory.FramedTriple w s₀ p₁ c₁ S₁ (WriteAbsPost L hval s₀ cell v))
    (g₀ : (L.packedLayout hval).abs s₀.mem = f₁) (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    (h₂ : ∀ s₁, s₁.frontier = s₀.frontier → Memory.WellFormed w s₁ →
      (L.packedLayout hval).abs s₁.mem = Function.update f₁ cell v →
      Memory.FramedTriple w s₁ p₂ c₂ S₂ (AbsPost L hval s₁ f₂)) :
    Memory.FramedTriple w s₀ (do p₁; p₂) (c₁ + c₂) S (AbsPost L hval s₀ f₂) :=
  ft_abs_seq (ft_wr_on h₁ g₀) hS₁ hS₂ h₂

/-- Framed triple for writing header word `j < 8`, updating `packedLayout.abs` at `.hdr j`. -/
theorem ft_wrHdr_abs {j v : ℕ} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hj : j < 8) (hv : Fits w v) :
    Memory.FramedTriple w s₀ (Memory.write (L.hdrBase + j) v) 1 L.hdrReg
      (WriteAbsPost L hval s₀ (.hdr j) v) := by
  have hlt := (BlockPoolLayout.inFrontier_bounds hfr).1
  exact (Memory.FramedTriple.write (S := L.hdrReg)
    (Q := fun r t => r = () ∧ t = ⟨Function.update s₀.mem (L.hdrBase + j) v, s₀.frontier⟩)
    (by omega) hv (Set.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩) ⟨rfl, rfl⟩).wellFormed
    hwf |>.mono le_rfl fun _ _ ⟨⟨hr, ht⟩, hwt⟩ => ht ▸ ⟨hr, rfl, ht ▸ hwt,
      (L.packedLayout hval).abs_writeWord (i := .hdr j) hj rfl rfl (hval.hwEq ▸ hv)⟩

private theorem ft_wrPacked_abs {base N : ℕ} {c : BlockPoolCell} (hval : L.Valid w)
    (hwf : Memory.WellFormed w s₀) (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N)
    (hc : L.cellOk c) (hw : L.cellWidth c = L.ptrBits)
    (haddr : base + wordOffset L.ptrBits L.w idx = (L.packedLayout hval).wordAddr c)
    (hoff : bitOffset L.ptrBits L.w idx = (L.packedLayout hval).bitOff c)
    (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (writePackedGenProg ((((base, 0), (L.ptrBits, L.w)), idx), val)) 4
      (L.reg base N) (WriteAbsPost L hval s₀ c val) :=
  (ft_wrPacked hval hwf hfr hidx Set.Subset.rfl).wellFormed hwf |>.mono le_rfl
    fun _ _ ⟨⟨hr, ht⟩, hwt⟩ => ht ▸ ⟨hr, rfl, ht ▸ hwt, by
      simpa only [hw] using (L.packedLayout hval).abs_writePacked (base := base) (idx := idx)
        (i := c) (mem := s₀.mem) (v := val) hc (hw.symm ▸ haddr) (hw.symm ▸ hoff) (hw.symm ▸ hv)⟩

/-- Framed triple for writing `bktMetaReg`, updating `packedLayout.abs` at `.bktMeta idx`. -/
theorem ft_wrBktMeta_abs (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.bktStride * L.M) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBktMetaProg (L, (idx, val))) 4 L.bktMetaReg
      (WriteAbsPost L hval s₀ (.bktMeta idx) val) :=
  ft_wrPacked_abs hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.1 hidx hidx rfl rfl rfl hv

/-- Framed triple for writing `slabOfReg`, updating `packedLayout.abs` at `.slabOf idx`. -/
theorem ft_wrSlabOf_abs (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.M * L.maxSlabs) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrSlabOfIdxProg (L, (idx, val))) 4 L.slabOfReg
      (WriteAbsPost L hval s₀ (.slabOf idx) val) :=
  ft_wrPacked_abs hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.1 hidx hidx rfl rfl rfl hv

/-- Framed triple for writing `tailRingReg`, updating `packedLayout.abs` at `.tailRing idx`. -/
theorem ft_wrTailRing_abs (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.tailRingCap) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrTailRingIdxProg (L, (idx, val))) 4 L.tailRingReg
      (WriteAbsPost L hval s₀ (.tailRing idx) val) :=
  ft_wrPacked_abs hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1 hidx hidx rfl rfl rfl hv

/-- Framed triple for writing `blkReg`, updating `packedLayout.abs` at `.blk idx`. -/
theorem ft_wrBlk_abs (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hidx : idx < 4 * L.maxBlks) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBlkArrProg (L, (idx, val))) 4 L.blkReg
      (WriteAbsPost L hval s₀ (.blk idx) val) :=
  ft_wrPacked_abs hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.1 hidx hidx rfl rfl
    rfl hv

/-- Framed triple for writing `tailOwnerReg`, updating `packedLayout.abs` at `.tailOwner idx`. -/
theorem ft_wrTailOwner_abs (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hidx : idx < 16 * L.M * L.K) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrTailOwnerProg (L, (idx, val))) 4 L.tailOwnerReg
      (WriteAbsPost L hval s₀ (.tailOwner idx) val) :=
  ft_wrPacked_abs hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.2 hidx hidx rfl rfl
    rfl hv

end WriteAbs

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
