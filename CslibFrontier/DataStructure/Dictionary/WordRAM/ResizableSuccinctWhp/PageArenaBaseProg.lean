/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.WordRAM.Resizable.PageUnperm
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.ValidProg

/-!
# Bit-Packed Page-Arena Layout, Accessors, and `O(1)` Virtual Translation (`PageArenaBaseProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].
All definitions and theorems in this module are **original** adaptations of the SOSA 2024
page-arena layout and virtual-to-physical translation to bit-packed arrays on the Resizable
Word RAM.

It defines the `word_enc_structure`-encoded `PageArenaLayout` (with parameterized 14-word
scalar header `[hdrBase, hdrBase + 14)`), pure `PageUnpermState` / `PagePairState` extraction,
factored scalar and bit-packed metadata primitives over `BitPackedArrayProg`, and `O(1)`
virtual-to-physical translation (`pageToPhysBoundedProg`, `pageReadVirtBoundedProg`,
`pageWriteVirtBoundedProg`), all certified with `RealizesBounded .exact` (`¬ReadsWidth`),
`Memory.RWConfined`, and `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaLayout`,
  `encPageArenaLayout`, `PageArenaLayout.Valid`, `PageArenaLayout.metaSet`,
  `PageArenaLayout.itemSet`, `PageArenaLayout.ownedSet`, `PageArenaLayout.inFrontier`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.extractPagePair`,
  `extractPageUnperm`, `arenaPairAt`, `decodePageJob`, `encodePageJob`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageToPhysBoundedProg`,
  `pageReadVirtBoundedProg`, `pageWriteVirtBoundedProg`, `pageSwapPhysProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.decodePageJob_eq_idle_iff`,
  `extractPageUnperm_congr`, `extractPageUnperm_of_clean`,
  `extractPageUnperm_of_dir`, `extractPageUnperm_of_tail`, `extractPageUnperm_of_job`,
  `extractPageUnperm_of_sideMeta`, `extractPagePair_writePageOf`, `extractPagePair_writeOwner`,
  `extractPagePair_writeTailRes`, `extractPagePair_writeTailOwner`, `arenaPairAt_congr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageToPhys`,
  `pageToPhysBoundedProg_framedTriple`, `realizesBounded_pageReadVirt`,
  `pageReadVirtBoundedProg_framedTriple`, `realizesBounded_pageWriteVirt`,
  `pageWriteVirtBoundedProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: `PageArenaLayout`, Regions, and Static Validity -/

/-- 12-word layout descriptor for a concurrent two-sided `PageUnpermState` arena. -/
structure PageArenaLayout where
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Quotient bit-width `qBits ≤ w` of the shared physical pair stream. -/
  qBits : ℕ
  /-- Value bit-width `vBits ≤ w` of the shared physical pair stream. -/
  vBits : ℕ
  /-- Entry bit-width `ptrB ≤ w` for packed directory and tail arrays. -/
  ptrB : ℕ
  /-- Page size `pgB` (`32 ≤ pgB`). -/
  pgB : ℕ
  /-- Directory page capacity `maxPages` (`4 ≤ maxPages`). -/
  maxPages : ℕ
  /-- Current physical pair capacity `nCap`. -/
  nCap : ℕ
  /-- Base word address used for `offDir` and `offTail` (and split cursor in `SlotIo`). -/
  metaBase : ℕ
  /-- Base word address of the 14-word scalar header `[hdrBase, hdrBase + 14)`. -/
  hdrBase : ℕ
  /-- Relative word offset from `metaBase` to the packed page directory (`4 * maxPages`). -/
  offDir : ℕ
  /-- Relative word offset from `metaBase` to the packed tail ring directory (`16 * pgB`). -/
  offTail : ℕ
  /-- Base word address of the shared physical `(qBits, vBits)` pair stream. -/
  itemBase : ℕ
  deriving DecidableEq

/-- Faithful 12-word register encoding of `PageArenaLayout`. -/
word_enc_structure encPageArenaLayout : PageArenaLayout where
  w : wordWords, qBits : wordWords, vBits : wordWords, ptrB : wordWords,
  pgB : wordWords, maxPages : wordWords, nCap : wordWords, metaBase : wordWords,
  hdrBase : wordWords, offDir : wordWords, offTail : wordWords, itemBase : wordWords

instance : WordEncoding PageArenaLayout := ⟨12, encPageArenaLayout⟩

namespace PageArenaLayout

/-- Scalar header word interval `[hdrBase, hdrBase + 14)` owned by `L`. -/
@[expose] def hdrSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico L.hdrBase (L.hdrBase + 14)

/-- Packed page-directory word interval `[metaBase + offDir, ...)` owned by `L`. -/
@[expose] def dirSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico (L.metaBase + L.offDir)
    (L.metaBase + L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w)

/-- Packed tail-ring word interval `[metaBase + offTail, ...)` owned by `L`. -/
@[expose] def tailSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico (L.metaBase + L.offTail)
    (L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w)

/-- Metadata word set (scalars, page directory, and tail ring) owned by `L`. -/
@[expose] def metaSet (L : PageArenaLayout) : Set ℕ :=
  L.hdrSet ∪ L.dirSet ∪ L.tailSet

/-- Physical pair-stream word interval `[itemBase, itemBase + packedWords ...)` owned by `L`. -/
@[expose] def itemSet (L : PageArenaLayout) : Set ℕ :=
  Set.Ico L.itemBase (L.itemBase + packedWords L.nCap (L.qBits + L.vBits) L.w)

/-- Combined metadata and pair-stream word set owned by `L`. -/
@[expose] def ownedSet (L : PageArenaLayout) : Set ℕ :=
  L.metaSet ∪ L.itemSet

/-- Frontier upper-bound predicate certifying that every address of `L` lies strictly below
`frontier`. -/
@[expose] def inFrontier (L : PageArenaLayout) (frontier : ℕ) : Prop :=
  L.hdrBase + 14 ≤ frontier ∧
  L.metaBase + L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w ≤ frontier ∧
  L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w ≤ frontier ∧
  L.itemBase + packedWords L.nCap (L.qBits + L.vBits) L.w ≤ frontier

/-- Underlying `PairStreamCfg` for `L`'s physical pair stream. -/
@[expose] def pairCfg (L : PageArenaLayout) : PairStreamCfg where
  itemBase := L.itemBase
  qBits := L.qBits
  vBits := L.vBits
  w := L.w

/-- Named static validity predicate for `PageArenaLayout` at word width `w_mach`. -/
structure Valid (L : PageArenaLayout) (w_mach : ℕ) : Prop where
  /-- Layout word width matches `w_mach`. -/
  hwEq : w_mach = L.w
  /-- Pointer bit-width fits in a machine word. -/
  hptrB : L.ptrB ≤ w_mach
  /-- Quotient bit-width fits in a machine word. -/
  hqBits : L.qBits ≤ w_mach
  /-- Value bit-width fits in a machine word. -/
  hvBits : L.vBits ≤ w_mach
  /-- Page size is at least `32`. -/
  hpgB : 32 ≤ L.pgB
  /-- Tail residue indices fit in `ptrB` bits. -/
  hpgTail : 16 * L.pgB < 2 ^ L.ptrB
  /-- Directory holds at least `4` pages. -/
  hmaxPages : 4 ≤ L.maxPages
  /-- Page directory entry indices fit in `ptrB` bits. -/
  hmaxPagesCap : 4 * L.maxPages < 2 ^ L.ptrB
  /-- Physical pair capacity fits within `(maxPages - 2) * pgB`. -/
  hnCapPages : L.nCap ≤ (L.maxPages - 2) * L.pgB
  /-- Pair capacity fits in a machine word. -/
  hnCapFit : L.nCap < 2 ^ w_mach
  /-- Scalar header is disjoint from the packed page directory. -/
  hdisjHdrDir : Disjoint L.hdrSet L.dirSet
  /-- Scalar header is disjoint from the packed tail ring. -/
  hdisjHdrTail : Disjoint L.hdrSet L.tailSet
  /-- Scalar header is disjoint from the physical pair stream. -/
  hdisjHdrItem : Disjoint L.hdrSet L.itemSet
  /-- Packed page directory lies strictly before the packed tail ring. -/
  hdirTail : L.offDir + packedWords (4 * L.maxPages) L.ptrB L.w ≤ L.offTail
  /-- Packed tail ring lies strictly before the physical pair stream. -/
  htailItem : L.metaBase + L.offTail + packedWords (16 * L.pgB) L.ptrB L.w ≤ L.itemBase

theorem Valid.hw_pos {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) : 0 < w := by
  have hlt : 1 < 2 ^ w := by
    have := hv.hpgB
    have := hv.hpgTail
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.hptrB
    omega
  exact Nat.pos_of_ne_zero fun hw0 => by simp [hw0] at hlt

theorem Valid.pow_ptrB_le {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    2 ^ L.ptrB ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by decide) hv.hptrB

/-- Under `L.Valid w`, `L.pgB` is positive (`32 ≤ L.pgB`). -/
theorem Valid.pgB_pos {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) : 0 < L.pgB :=
  Nat.lt_of_lt_of_le (by decide) hv.hpgB

/-- Directory word-width, bit-width, and page-count bounds implied by `L.Valid w`. -/
theorem Valid.dirBounds {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    0 < w ∧ 4 * L.maxPages < 2 ^ w ∧ L.ptrB ≤ w ∧ 4 ≤ L.maxPages :=
  ⟨hv.hw_pos, lt_of_lt_of_le hv.hmaxPagesCap hv.pow_ptrB_le, hv.hptrB, hv.hmaxPages⟩

/-- Tail-table word-width, bit-width, and page-size bounds implied by `L.Valid w`. -/
theorem Valid.tailBounds {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    0 < w ∧ 16 * L.pgB < 2 ^ w ∧ L.ptrB ≤ w ∧ 32 ≤ L.pgB :=
  ⟨hv.hw_pos, lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le, hv.hptrB, hv.hpgB⟩

private theorem Valid.mem_item_not_meta {L : PageArenaLayout} {w a : ℕ} (hv : L.Valid w)
    (ha : a ∈ L.itemSet) : a ∉ L.metaSet := by
  rintro ((hh | h) | h)
  · exact Set.disjoint_right.mp hv.hdisjHdrItem ha hh
  all_goals
    simp only [itemSet, dirSet, tailSet, Set.mem_Ico] at ha h
    have := hv.hdirTail
    have := hv.htailItem
    omega

theorem Valid.disjoint_item_meta {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) :
    Disjoint L.itemSet L.metaSet :=
  Set.disjoint_left.mpr fun _ ha => hv.mem_item_not_meta ha

theorem inFrontier.mono {L : PageArenaLayout} {fr₁ fr₂ : ℕ}
    (hf : L.inFrontier fr₁) (hle : fr₁ ≤ fr₂) : L.inFrontier fr₂ := by
  unfold inFrontier at hf ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem inFrontier.mem_owned_lt {L : PageArenaLayout} {fr a : ℕ}
    (hf : L.inFrontier fr) (ha : a ∈ L.ownedSet) : a < fr := by
  unfold inFrontier at hf
  rcases ha with ((h | h) | h) | h
  all_goals
    simp only [hdrSet, dirSet, tailSet, itemSet, Set.mem_Ico] at h
    omega

end PageArenaLayout

/-! ## Section 2: `PageJob` Encoding, `extractPageUnperm`, and Congruence -/

/-- Decode `(jobKind, jobSide, jobCur)` scalar words into `PageJob`. -/
@[expose] def decodePageJob (kind sideNat cur : ℕ) : PageJob :=
  let s := decide (sideNat ≠ 0)
  if kind = 1 then .promote s cur
  else if kind = 2 then .demoteSwap s cur
  else if kind = 3 then .demoteBuild s cur
  else .idle

/-- Encode the tag word of `PageJob` (`0 = idle`, `1 = promote`, `2 = demoteSwap`,
`3 = demoteBuild`). -/
@[expose] def encodePageJobKind : PageJob → ℕ
  | .idle => 0
  | .promote _ _ => 1
  | .demoteSwap _ _ => 2
  | .demoteBuild _ _ => 3

/-- Encode the side bit of `PageJob`. -/
@[expose] def encodePageJobSide : PageJob → ℕ
  | .idle => 0
  | .promote s _ | .demoteSwap s _ | .demoteBuild s _ => if s then 1 else 0

/-- Encode the intra-page progress cursor of `PageJob`. -/
@[expose] def encodePageJobCur : PageJob → ℕ
  | .idle => 0
  | .promote _ cur | .demoteSwap _ cur | .demoteBuild _ cur => cur

/-- Encode `PageJob` into canonical `(jobKind, jobSide, jobCur)` words. -/
@[expose] def encodePageJob (j : PageJob) : ℕ × (ℕ × ℕ) :=
  (encodePageJobKind j, (encodePageJobSide j, encodePageJobCur j))

@[simp] theorem decodePageJob_encodePageJob (j : PageJob) :
    decodePageJob (encodePageJobKind j) (encodePageJobSide j) (encodePageJobCur j) = j := by
  cases j with
  | idle => rfl
  | promote s _ | demoteSwap s _ | demoteBuild s _ => cases s <;> rfl

/-- Characterization of when `decodePageJob` decodes to `PageJob.idle`. -/
theorem decodePageJob_eq_idle_iff (kind sideNat cur : ℕ) :
    decodePageJob kind sideNat cur = .idle ↔ kind = 0 ∨ 4 ≤ kind := by
  unfold decodePageJob
  split_ifs <;> simp_all
  omega

/-- Extract `PagePairState` from memory words according to `L`. -/
@[expose] def extractPagePair (L : PageArenaLayout) (mem : ℕ → ℕ) : PagePairState where
  pageSize := mem (L.hdrBase + 2)
  fullPages := fun side => if side then mem (L.hdrBase + 4) else mem (L.hdrBase + 3)
  tailCount := fun side => if side then mem (L.hdrBase + 6) else mem (L.hdrBase + 5)
  tailHead := fun side => if side then mem (L.hdrBase + 8) else mem (L.hdrBase + 7)
  pageOf := fun side vp =>
    if vp < L.maxPages then
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * vp + Bool.rec 0 1 side)
    else 0
  ownerSide := fun P =>
    if P < L.maxPages then
      decide (readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) ≠ 0)
    else false
  ownerVp := fun P =>
    if P < L.maxPages then
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 3)
    else 0
  tailRes := fun side k =>
    if k < 4 * L.pgB then
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (4 * L.pgB * Bool.rec 0 1 side + k)
    else 0
  tailOwnerSide := fun res =>
    if res < 8 * L.pgB then
      decide (readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) % 2 = 1)
    else false
  tailOwnerRing := fun res =>
    if res < 8 * L.pgB then
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) / 2
    else 0
  job := decodePageJob (mem (L.hdrBase + 9)) (mem (L.hdrBase + 10)) (mem (L.hdrBase + 11))

/-- Extract `PageUnpermState` from memory words according to `L`. -/
@[expose] def extractPageUnperm (L : PageArenaLayout) (mem : ℕ → ℕ) : PageUnpermState where
  st := extractPagePair L mem
  cleanPhase := mem (L.hdrBase + 0)
  cleanVp := mem (L.hdrBase + 1)
  cleanOff := mem (L.hdrBase + 12)

/-- Read physical pair `(q, v)` at physical slot `p` in `L`'s shared item stream. -/
@[expose] def arenaPairAt (L : PageArenaLayout) (mem : ℕ → ℕ) (p : ℕ) : ℕ × ℕ :=
  (pairQuotAt L.itemBase L.qBits L.vBits L.w mem p,
   pairValAt L.itemBase L.qBits L.vBits L.w mem p)

private theorem readPacked_writePacked_ite {base k w : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) {idx val : ℕ} (hval : val < 2 ^ k) (j : ℕ) :
    readPacked base k w (writePacked base k w mem idx val) j =
      if j = idx then val else readPacked base k w mem j := by
  by_cases h : j = idx
  · subst h
    rw [ite_eq_left rfl, readPacked_writePacked_self base k w mem j hval]
  · rw [ite_eq_right h, readPacked_writePacked_of_ne hw mem h val]

private theorem extractPagePair_pageOf_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hd : ∀ d < 4 * L.maxPages, d % 4 < 2 →
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d) :
    (extractPagePair L m₁).pageOf = (extractPagePair L m₂).pageOf := by
  ext side vp
  dsimp only [extractPagePair]
  split_ifs with hvp
  · exact hd _ (by cases side <;> dsimp only <;> omega) (by cases side <;> dsimp only <;> omega)
  · rfl

private theorem extractPagePair_owner_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hd : ∀ d < 4 * L.maxPages, 2 ≤ d % 4 →
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d) :
    (extractPagePair L m₁).ownerSide = (extractPagePair L m₂).ownerSide ∧
    (extractPagePair L m₁).ownerVp = (extractPagePair L m₂).ownerVp := by
  refine ⟨funext fun P => ?_, funext fun P => ?_⟩
  all_goals
    dsimp only [extractPagePair]
    split_ifs with hP
    · rw [hd _ (by omega) (by omega)]
    · rfl

private theorem extractPagePair_dir_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hd : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d) :
    (extractPagePair L m₁).pageOf = (extractPagePair L m₂).pageOf ∧
    (extractPagePair L m₁).ownerSide = (extractPagePair L m₂).ownerSide ∧
    (extractPagePair L m₁).ownerVp = (extractPagePair L m₂).ownerVp :=
  ⟨extractPagePair_pageOf_eq_of fun d h _ => hd d h,
   extractPagePair_owner_eq_of fun d h _ => hd d h⟩

private theorem extractPagePair_tailRes_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (ht : ∀ t < 8 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    (extractPagePair L m₁).tailRes = (extractPagePair L m₂).tailRes := by
  ext side k
  dsimp only [extractPagePair]
  split_ifs with hk
  · exact ht _ (by cases side <;> dsimp only <;> omega)
  · rfl

private theorem extractPagePair_tailOwner_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (ht : ∀ t, 8 * L.pgB ≤ t → t < 16 * L.pgB →
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    (extractPagePair L m₁).tailOwnerSide = (extractPagePair L m₂).tailOwnerSide ∧
    (extractPagePair L m₁).tailOwnerRing = (extractPagePair L m₂).tailOwnerRing := by
  refine ⟨funext fun res => ?_, funext fun res => ?_⟩
  all_goals
    dsimp only [extractPagePair]
    split_ifs with hr
    · rw [ht _ (by omega) (by omega)]
    · rfl

private theorem extractPagePair_tail_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (ht : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    (extractPagePair L m₁).tailRes = (extractPagePair L m₂).tailRes ∧
    (extractPagePair L m₁).tailOwnerSide = (extractPagePair L m₂).tailOwnerSide ∧
    (extractPagePair L m₁).tailOwnerRing = (extractPagePair L m₂).tailOwnerRing :=
  ⟨extractPagePair_tailRes_eq_of fun t h => ht t (by omega),
   extractPagePair_tailOwner_eq_of fun t _ h => ht t h⟩

/-- Update the directory components of `extractPagePair` after writing one `pageOf` slot. -/
theorem extractPagePair_writePageOf {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + Bool.rec 0 1 side) val
    (extractPagePair L m').pageOf = (fun s' vp' =>
      if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp') ∧
    (extractPagePair L m').ownerSide = (extractPagePair L mem).ownerSide ∧
    (extractPagePair L m').ownerVp = (extractPagePair L mem).ownerVp := by
  refine ⟨funext₂ fun s' vp' => ?_, extractPagePair_owner_eq_of fun d _ hmod =>
    readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega) val⟩
  dsimp only [extractPagePair]
  by_cases hlt : vp' < L.maxPages
  · rw [ite_eq_left hlt, ite_eq_left hlt, readPacked_writePacked_ite hw mem hval]
    exact if_congr (by cases s' <;> cases side <;> simp <;> omega) rfl rfl
  · rw [ite_eq_right hlt, ite_eq_right (by rintro ⟨_, rfl⟩; exact hlt hvp), ite_eq_right hlt]

/-- Update the directory components of `extractPagePair` after writing an owner pair. -/
theorem extractPagePair_writeOwner {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) vp
    (extractPagePair L m₂).pageOf = (extractPagePair L mem).pageOf ∧
    (extractPagePair L m₂).ownerSide =
      Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0)) ∧
    (extractPagePair L m₂).ownerVp =
      Function.update (extractPagePair L mem).ownerVp P vp := by
  refine ⟨extractPagePair_pageOf_eq_of fun d _ hmod =>
      (readPacked_writePacked_of_ne hw _ (by omega) vp).trans
        (readPacked_writePacked_of_ne hw mem (by omega) sb),
    funext fun P' => ?_, funext fun P' => ?_⟩
  all_goals
    dsimp only [extractPagePair]
    rw [Function.update_apply]
    by_cases hlt : P' < L.maxPages
    swap
    · rw [ite_eq_right hlt, ite_eq_right (by rintro rfl; exact hlt hP), ite_eq_right hlt]
    rw [ite_eq_left hlt, ite_eq_left hlt]
  · rw [readPacked_writePacked_of_ne hw _ (by omega) vp, readPacked_writePacked_ite hw mem hsb]
    by_cases hEq : P' = P
    · rw [ite_eq_left (by omega), ite_eq_left hEq]
    · rw [ite_eq_right (by omega), ite_eq_right hEq]
  · rw [readPacked_writePacked_ite hw _ hvp]
    by_cases hEq : P' = P
    · rw [ite_eq_left (by omega), ite_eq_left hEq]
    · rw [ite_eq_right (by omega), ite_eq_right hEq,
        readPacked_writePacked_of_ne hw mem (by omega) sb]

/-- Update the tail components of `extractPagePair` after writing one `tailRes` slot. -/
theorem extractPagePair_writeTailRes {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    (extractPagePair L m').tailRes = (fun s' k' =>
      if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k') ∧
    (extractPagePair L m').tailOwnerSide = (extractPagePair L mem).tailOwnerSide ∧
    (extractPagePair L m').tailOwnerRing = (extractPagePair L mem).tailOwnerRing := by
  refine ⟨funext₂ fun s' k' => ?_, extractPagePair_tailOwner_eq_of fun t hlo _ =>
    readPacked_writePacked_of_ne hw mem (by cases side <;> dsimp only <;> omega) val⟩
  dsimp only [extractPagePair]
  by_cases hlt : k' < 4 * L.pgB
  · rw [ite_eq_left hlt, ite_eq_left hlt, readPacked_writePacked_ite hw mem hval]
    exact if_congr (by cases s' <;> cases side <;> simp <;> omega) rfl rfl
  · rw [ite_eq_right hlt, ite_eq_right (by rintro ⟨_, rfl⟩; exact hlt hk), ite_eq_right hlt]

/-- Update the tail components of `extractPagePair` after writing one `tailOwner` slot. -/
theorem extractPagePair_writeTailOwner {L : PageArenaLayout} (hw : 0 < L.w)
    (mem : ℕ → ℕ) (side : Bool) {res k : ℕ} (hres : res < 8 * L.pgB)
    (henc : 2 * k + Bool.rec 0 1 side < 2 ^ L.ptrB) :
    let enc := 2 * k + Bool.rec 0 1 side
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) enc
    (extractPagePair L m').tailRes = (extractPagePair L mem).tailRes ∧
    (extractPagePair L m').tailOwnerSide =
      Function.update (extractPagePair L mem).tailOwnerSide res side ∧
    (extractPagePair L m').tailOwnerRing =
      Function.update (extractPagePair L mem).tailOwnerRing res k := by
  have hmod : decide ((2 * k + Bool.rec 0 1 side) % 2 = 1) = side := by
    cases side <;> simp
  have hdiv : (2 * k + Bool.rec 0 1 side) / 2 = k := by
    cases side <;> dsimp only <;> omega
  refine ⟨extractPagePair_tailRes_eq_of fun t ht =>
      readPacked_writePacked_of_ne hw mem (by omega) _,
    funext fun r' => ?_, funext fun r' => ?_⟩
  all_goals
    dsimp only [extractPagePair]
    rw [Function.update_apply]
    by_cases hlt : r' < 8 * L.pgB
    · rw [ite_eq_left hlt, ite_eq_left hlt, readPacked_writePacked_ite hw mem henc]
      by_cases hEq : r' = res
      · rw [ite_eq_left (by omega), ite_eq_left hEq]
        first | exact hmod | exact hdiv
      · rw [ite_eq_right (by omega), ite_eq_right hEq]
    · rw [ite_eq_right hlt, ite_eq_right (by rintro rfl; exact hlt hres), ite_eq_right hlt]

private theorem extractPagePair_of_parts {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (h2 : m₁ (L.hdrBase + 2) = m₂ (L.hdrBase + 2))
    {fp tc th : Bool → ℕ}
    (hhdr : (extractPagePair L m₁).fullPages = fp ∧
      (extractPagePair L m₁).tailCount = tc ∧ (extractPagePair L m₁).tailHead = th)
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ} {jb : PageJob}
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : (extractPagePair L m₁).tailRes = tr ∧
      (extractPagePair L m₁).tailOwnerSide = tos ∧
      (extractPagePair L m₁).tailOwnerRing = tor)
    (hjb : (extractPagePair L m₁).job = jb) :
    extractPagePair L m₁ =
      { extractPagePair L m₂ with
        fullPages := fp, tailCount := tc, tailHead := th
        pageOf := po, ownerSide := os, ownerVp := ov
        tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor, job := jb } := by
  unfold extractPagePair at hhdr hdir htail hjb ⊢
  dsimp only at hhdr hdir htail hjb ⊢
  rw [PagePairState.mk.injEq]
  exact ⟨h2, hhdr.1, hhdr.2.1, hhdr.2.2, hdir.1, hdir.2.1, hdir.2.2,
    htail.1, htail.2.1, htail.2.2, hjb⟩

private theorem extractPagePair_hdr_fields_eq {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k, 3 ≤ k → k ≤ 8 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k)) :
    (extractPagePair L m₁).fullPages = (extractPagePair L m₂).fullPages ∧
    (extractPagePair L m₁).tailCount = (extractPagePair L m₂).tailCount ∧
    (extractPagePair L m₁).tailHead = (extractPagePair L m₂).tailHead := by
  refine ⟨funext fun side => ?_, funext fun side => ?_, funext fun side => ?_⟩
  all_goals
    cases side <;> exact hh _ (by decide) (by decide)

private theorem extractPagePair_job_eq_of {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k, 9 ≤ k → k ≤ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k)) :
    (extractPagePair L m₁).job = (extractPagePair L m₂).job := by
  unfold extractPagePair
  rw [hh 9 (by decide) (by decide), hh 10 (by decide) (by decide), hh 11 (by decide) (by decide)]

/-- Update the directory components of `extractPageUnperm` when headers and tail reads agree. -/
theorem extractPageUnperm_of_dir {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    {po : Bool → ℕ → ℕ} {os : ℕ → Bool} {ov : ℕ → ℕ}
    (hdir : (extractPagePair L m₁).pageOf = po ∧
      (extractPagePair L m₁).ownerSide = os ∧ (extractPagePair L m₁).ownerVp = ov)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          pageOf := po, ownerSide := os, ownerVp := ov } } := by
  unfold extractPageUnperm
  rw [extractPagePair_of_parts (hh 2 (by decide))
      (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega))
      hdir (extractPagePair_tail_eq_of htail)
      (extractPagePair_job_eq_of fun k _ _ => hh k (by omega)),
    hh 0 (by decide), hh 1 (by decide), hh 12 (by decide)]

/-- Update the tail components of `extractPageUnperm` when headers and directory reads agree. -/
theorem extractPageUnperm_of_tail {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    {tr : Bool → ℕ → ℕ} {tos : ℕ → Bool} {tor : ℕ → ℕ}
    (htail : (extractPagePair L m₁).tailRes = tr ∧
      (extractPagePair L m₁).tailOwnerSide = tos ∧
      (extractPagePair L m₁).tailOwnerRing = tor) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          tailRes := tr, tailOwnerSide := tos, tailOwnerRing := tor } } := by
  unfold extractPageUnperm
  rw [extractPagePair_of_parts (hh 2 (by decide))
      (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega))
      (extractPagePair_dir_eq_of hdir) htail
      (extractPagePair_job_eq_of fun k _ _ => hh k (by omega)),
    hh 0 (by decide), hh 1 (by decide), hh 12 (by decide)]

/-- Update the active `job` of `extractPageUnperm` when non-job headers, directory, and tail
reads agree. -/
theorem extractPageUnperm_of_job {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, k ≠ 9 → k ≠ 10 → k ≠ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {jb : PageJob} (hjb : (extractPagePair L m₁).job = jb) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with job := jb } } := by
  unfold extractPageUnperm
  rw [extractPagePair_of_parts (hh 2 (by decide) (by decide) (by decide) (by decide))
      (extractPagePair_hdr_fields_eq fun k _ _ =>
        hh k (by omega) (by omega) (by omega) (by omega))
      (extractPagePair_dir_eq_of hdir) (extractPagePair_tail_eq_of htail) hjb,
    hh 0 (by decide) (by decide) (by decide) (by decide),
    hh 1 (by decide) (by decide) (by decide) (by decide),
    hh 12 (by decide) (by decide) (by decide) (by decide)]

/-- Update the per-side scalar metadata (`fullPages`, `tailCount`, `tailHead`) of
`extractPageUnperm` when non-side headers, directory, and tail reads agree. -/
theorem extractPageUnperm_of_sideMeta {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ}
    (hh : ∀ k < 13, k < 3 ∨ 8 < k → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ d < 4 * L.maxPages,
      readPacked (L.metaBase + L.offDir) L.ptrB L.w m₁ d =
        readPacked (L.metaBase + L.offDir) L.ptrB L.w m₂ d)
    (htail : ∀ t < 16 * L.pgB,
      readPacked (L.metaBase + L.offTail) L.ptrB L.w m₁ t =
        readPacked (L.metaBase + L.offTail) L.ptrB L.w m₂ t)
    {fp tc th : Bool → ℕ}
    (hfp : (extractPagePair L m₁).fullPages = fp)
    (htc : (extractPagePair L m₁).tailCount = tc)
    (hth : (extractPagePair L m₁).tailHead = th) :
    extractPageUnperm L m₁ =
      { cleanPhase := m₂ (L.hdrBase + 0)
        cleanVp := m₂ (L.hdrBase + 1)
        cleanOff := m₂ (L.hdrBase + 12)
        st := { extractPagePair L m₂ with
          fullPages := fp, tailCount := tc, tailHead := th } } := by
  unfold extractPageUnperm
  rw [extractPagePair_of_parts (hh 2 (by decide) (by decide)) ⟨hfp, htc, hth⟩
      (extractPagePair_dir_eq_of hdir) (extractPagePair_tail_eq_of htail)
      (extractPagePair_job_eq_of fun k _ _ => hh k (by omega) (by omega)),
    hh 0 (by decide) (by decide), hh 1 (by decide) (by decide), hh 12 (by decide) (by decide)]

/-- Update `extractPageUnperm` when only the clean headers (`0, 1, 12`) may differ while headers
`2..11`, `L.dirSet`, and `L.tailSet` agree. -/
theorem extractPageUnperm_of_clean {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (hh : ∀ k, 2 ≤ k → k ≤ 11 → m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k))
    (hdir : ∀ a ∈ L.dirSet, m₁ a = m₂ a) (htail : ∀ a ∈ L.tailSet, m₁ a = m₂ a) :
    extractPageUnperm L m₁ =
      ⟨extractPagePair L m₂, m₁ (L.hdrBase + 0), m₁ (L.hdrBase + 1), m₁ (L.hdrBase + 12)⟩ := by
  dsimp only [extractPageUnperm]
  rw [extractPagePair_of_parts (hh 2 (by decide) (by decide))
    (extractPagePair_hdr_fields_eq fun k _ _ => hh k (by omega) (by omega))
    (extractPagePair_dir_eq_of (L := L) fun _ hlt => readPacked_congr hw hdir hlt)
    (extractPagePair_tail_eq_of (L := L) fun _ hlt => readPacked_congr hw htail hlt)
    (extractPagePair_job_eq_of fun k _ _ => hh k (by omega) (by omega))]

/-- Congruence: `extractPageUnperm L` depends only on memory inside `L.metaSet`. -/
theorem extractPageUnperm_congr {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (heq : ∀ a ∈ L.metaSet, m₁ a = m₂ a) :
    extractPageUnperm L m₁ = extractPageUnperm L m₂ := by
  have hs : ∀ k < 14, m₁ (L.hdrBase + k) = m₂ (L.hdrBase + k) := fun k hk =>
    heq _ (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
  rw [extractPageUnperm_of_clean hw (fun k hk1 hk2 => hs k (by omega))
    (fun a ha => heq a (Or.inl (Or.inr ha))) (fun a ha => heq a (Or.inr ha)),
    hs 0 (by decide), hs 1 (by decide), hs 12 (by decide)]
  rfl

/-- Congruence: `arenaPairAt L · p` (`p < L.nCap`) depends only on `L.itemSet`. -/
theorem arenaPairAt_congr {L : PageArenaLayout} {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.w)
    (heq : ∀ a ∈ L.itemSet, m₁ a = m₂ a) {p : ℕ} (hp : p < L.nCap) :
    arenaPairAt L m₁ p = arenaPairAt L m₂ p := by
  have hQ := wOffQ_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have hV := wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have hm (wOff : ℕ) (hwOff : wOff + 1 < packedWords L.nCap (L.qBits + L.vBits) L.w) (bOff k : ℕ) :
      readBitSlice L.itemBase wOff bOff k L.w m₁ = readBitSlice L.itemBase wOff bOff k L.w m₂ :=
    readBitSlice_congr (heq _ ⟨Nat.le_add_right _ _, by omega⟩) (heq _ ⟨by omega, by omega⟩)
  exact Prod.ext (hm _ hQ _ _) (hm _ hV _ _)

theorem extractPageUnperm_of_modifies_disjoint {L : PageArenaLayout} {W : Set ℕ}
    {s t : Memory.State} (hw : 0 < L.w) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint W L.metaSet) (hmod : Memory.Modifies W s t) :
    extractPageUnperm L t.mem = extractPageUnperm L s.mem :=
  extractPageUnperm_congr hw fun _ ha =>
    hmod.mem_eq_of_disjoint hdisj (hfr.mem_owned_lt (Or.inl ha)) ha

theorem arenaPairAt_of_modifies_disjoint {L : PageArenaLayout} {W : Set ℕ}
    {s t : Memory.State} (hw : 0 < L.w) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint W L.itemSet) (hmod : Memory.Modifies W s t) {p : ℕ} (hp : p < L.nCap) :
    arenaPairAt L t.mem p = arenaPairAt L s.mem p :=
  arenaPairAt_congr hw
    (fun _ ha => hmod.mem_eq_of_disjoint hdisj (hfr.mem_owned_lt (Or.inr ha)) ha) hp

/-! ## Section 3: Factored Scalar & Packed Metadata Accessors (`¬ReadsWidth`) -/

/-- Generic 2-word scalar reader (`Memory.read a₁`, `Memory.read a₂`). -/
@[expose] def pageReadScalarPairProg : ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (a₁, a₂) => do
    let x ← Memory.read a₁
    let y ← Memory.read a₂
    pure (x, y)

@[simp] theorem clientResult_pageReadScalarPairProg (a₁ a₂ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadScalarPairProg (a₁, a₂)) = (s.mem a₁, s.mem a₂) :=
  rfl

theorem clientState_pageReadScalarPairProg (x : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadScalarPairProg x) = s := by
  rcases x with ⟨_, _⟩
  rfl

@[simp] theorem memoryCost_pageReadScalarPairProg (x : ℕ × ℕ) (s : Memory.State) :
    memoryCost (pageReadScalarPairProg x) s = 2 := by
  rcases x with ⟨a₁, a₂⟩
  prog_cost [pageReadScalarPairProg]

private theorem clientResult_bind_pageReadScalarPairProg {α : Type} (a₁ a₂ : ℕ) (s : Memory.State)
    (k : ℕ × ℕ → Memory.Prog α) :
    (Memory.spec 0).clientResult s (pageReadScalarPairProg (a₁, a₂) >>= k) =
      (Memory.spec 0).clientResult s (k (s.mem a₁, s.mem a₂)) := by
  rw [StateTransitionSpec.clientResult_bind, clientResult_pageReadScalarPairProg,
    clientState_pageReadScalarPairProg]

theorem rwConfined_pageReadScalarPairProg (a₁ a₂ : ℕ) {R : Set ℕ} {s : Memory.State}
    (h₁ : a₁ ∈ R) (h₂ : a₂ ∈ R) :
    Memory.RWConfined R ∅ s (pageReadScalarPairProg (a₁, a₂)) := by
  unfold pageReadScalarPairProg
  exact Memory.RWConfined.read_bind h₁ (Memory.RWConfined.read_bind h₂ (Memory.RWConfined.pure _))

theorem realizesBounded_pageReadScalarPair :
    RealizesBounded .exact pageReadScalarPairProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun _ (a₁, a₂) s => a₁ < s.frontier ∧ a₂ < s.frontier) (fun _ _ => 0) := by
  realize

theorem pageReadScalarPairProg_framedTriple {w a₁ a₂ : ℕ} {s : Memory.State}
    (h₁ : a₁ < s.frontier) (h₂ : a₂ < s.frontier) :
    Memory.FramedTriple w s (pageReadScalarPairProg (a₁, a₂)) 2 ∅
      fun r t => r = (s.mem a₁, s.mem a₂) ∧ t = s := by
  unfold pageReadScalarPairProg
  framed_triple

/-- Generic 3-word scalar writer (`Memory.write a₁ v₁`, `write a₂ v₂`, `write a₃ v₃`). -/
@[expose] def pageWriteScalarTripleProg : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | ((a₁, (a₂, a₃)), (v₁, (v₂, v₃))) => do
    Memory.write a₁ v₁
    Memory.write a₂ v₂
    Memory.write a₃ v₃

@[simp] theorem memoryCost_pageWriteScalarTripleProg
    (x : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (pageWriteScalarTripleProg x) s = 3 := by
  rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  prog_cost [pageWriteScalarTripleProg]

theorem rwConfined_pageWriteScalarTripleProg {a₁ a₂ a₃ v₁ v₂ v₃ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (h₁ : a₁ ∈ W) (h₂ : a₂ ∈ W) (h₃ : a₃ ∈ W) :
    Memory.RWConfined R W s (pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (v₁, (v₂, v₃)))) := by
  unfold pageWriteScalarTripleProg
  exact Memory.RWConfined.write_bind h₁
    (Memory.RWConfined.write_bind h₂ (Memory.RWConfined.write h₃))

theorem realizesBounded_pageWriteScalarTriple :
    RealizesBounded .exact pageWriteScalarTripleProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun _ ((a₁, (a₂, a₃)), _) s => a₁ < s.frontier ∧ a₂ < s.frontier ∧ a₃ < s.frontier)
      (fun _ _ => 0) := by
  realize

theorem pageWriteScalarTripleProg_framedTriple {w a₁ a₂ a₃ v₁ v₂ v₃ : ℕ} {S : Set ℕ}
    {s : Memory.State} (h₁ : a₁ < s.frontier) (h₂ : a₂ < s.frontier) (h₃ : a₃ < s.frontier)
    (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S) :
    Memory.FramedTriple w s (pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (v₁, (v₂, v₃)))) 3 S
      fun r t => r = () ∧
        t = ⟨Function.update (Function.update (Function.update s.mem a₁ v₁) a₂ v₂) a₃ v₃,
          s.frontier⟩ := by
  unfold pageWriteScalarTripleProg
  framed_triple

private theorem dirPackedPre_of_valid {L : PageArenaLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s)
    (hidx : idx < 4 * L.maxPages) :
    ∃ N, w = L.w ∧ 0 < w ∧ L.ptrB ≤ w ∧ idx < N ∧
      Fits w (L.metaBase + L.offDir + packedWords N L.ptrB w) :=
  ⟨4 * L.maxPages, hv.hwEq, hv.hw_pos, hv.hptrB, hidx,
    (hv.hwEq ▸ hfr.2.1).trans_lt hmem.frontier_fits⟩

private theorem tailPackedPre_of_valid {L : PageArenaLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s)
    (hidx : idx < 16 * L.pgB) :
    ∃ N, w = L.w ∧ 0 < w ∧ L.ptrB ≤ w ∧ idx < N ∧
      Fits w (L.metaBase + L.offTail + packedWords N L.ptrB w) :=
  ⟨16 * L.pgB, hv.hwEq, hv.hw_pos, hv.hptrB, hidx,
    (hv.hwEq ▸ hfr.2.2.1).trans_lt hmem.frontier_fits⟩

private theorem framedTriple_of_rwConfined_meta {α : Type} {L : PageArenaLayout}
    {s : Memory.State} {p : Memory.Prog α} {cost : ℕ} {v : α}
    (hfr : L.inFrontier s.frontier) (hrw : Memory.RWConfined L.metaSet ∅ s p)
    (hres : (Memory.spec 0).clientResult s p = v) (hcost : memoryCost p s ≤ cost) :
    Memory.FramedTriple L.w s p cost ∅ fun r t => r = v ∧ t = s := by
  have hvh := rwConfined_readOnly_validHistory (w := L.w) hrw
    fun a ha => hfr.mem_owned_lt (Or.inl ha)
  exact Memory.FramedTriple.of_readOnly hvh hrw.clientState_eq_of_empty hres hcost

/-- Read `pageOf side vp` from the packed `offDir` page directory. -/
@[expose] def pageReadPageOfProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, vp)) =>
    if vp < L.maxPages then
      readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)),
        4 * vp + if sb = 0 then 0 else 1)
    else
      pure 0

theorem clientState_pageReadPageOfProg (x : PageArenaLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadPageOfProg x) = s := by
  rcases x with ⟨L, sb, vp⟩
  unfold pageReadPageOfProg readPackedGenProg
  dsimp only
  by_cases h : vp < L.maxPages <;> simp only [h, ↓reduceIte] <;> rfl

@[simp] theorem clientResult_pageReadPageOfProg {L : PageArenaLayout} (side : Bool) {vp : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadPageOfProg (L, (if side then 1 else 0, vp))) =
      (extractPagePair L s.mem).pageOf side vp := by
  unfold pageReadPageOfProg readPackedGenProg extractPagePair
  dsimp only
  by_cases hvp : vp < L.maxPages <;> cases side <;>
    simp [hvp, StateTransitionSpec.clientResult_pure]

private theorem clientResult_bind_pageReadPageOfProg {α : Type} {L : PageArenaLayout} (side : Bool)
    {vp : ℕ} (s : Memory.State) (k : ℕ → Memory.Prog α) :
    (Memory.spec 0).clientResult s
        (pageReadPageOfProg (L, (if side then 1 else 0, vp)) >>= k) =
      (Memory.spec 0).clientResult s (k ((extractPagePair L s.mem).pageOf side vp)) := by
  rw [StateTransitionSpec.clientResult_bind, clientResult_pageReadPageOfProg,
    clientState_pageReadPageOfProg]

theorem rwConfined_pageReadPageOfProg {L : PageArenaLayout} {sb vp : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadPageOfProg (L, (sb, vp))) := by
  unfold pageReadPageOfProg
  refine Memory.RWConfined.ite (fun hvp => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_readPackedGen hw (by split_ifs <;> omega) hR

theorem realizesBounded_pageReadPageOf :
    RealizesBounded .exact pageReadPageOfProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨L, sb, vp⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact dirPackedPre_of_valid hv hfr hmem (by split_ifs <;> omega)
      | (obtain ⟨_, hmp_w, _, _⟩ := hv.dirBounds
         dsimp only [Fits] at *
         omega)

/-- `pageReadPageOfProg` issues at most `2` memory operations. -/
theorem memoryCost_pageReadPageOfProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageReadPageOfProg x) s ≤ 2 := by
  rcases x with ⟨L, sb, vp⟩
  unfold pageReadPageOfProg readPackedGenProg
  exact memoryCost_ite_le (by simp) (by simp)

theorem pageReadPageOfProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool) {vp : ℕ} :
    Memory.FramedTriple L.w s (pageReadPageOfProg (L, (if side then 1 else 0, vp))) 2 ∅
      fun r t => r = (extractPagePair L s.mem).pageOf side vp ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadPageOfProg (hvL.hwEq ▸ hvL.hw_pos) fun _ ha => Or.inl (Or.inr ha))
    (clientResult_pageReadPageOfProg side s)
    (memoryCost_pageReadPageOfProg_le _ s)

/-- Write `pageOf side vp := val` into the packed `offDir` page directory. -/
@[expose] def pageWritePageOfProg : (PageArenaLayout × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((L, (sb, vp)), val) =>
    if vp < L.maxPages then
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)),
        4 * vp + if sb = 0 then 0 else 1), val)
    else
      pure ()

@[simp] theorem memoryCost_pageWritePageOfProg {L : PageArenaLayout} {sb vp val : ℕ}
    {s : Memory.State} (hvp : vp < L.maxPages) :
    memoryCost (pageWritePageOfProg ((L, (sb, vp)), val)) s = 4 := by
  unfold pageWritePageOfProg writePackedGenProg
  dsimp only
  rw [ite_eq_left hvp, memoryCost_writePackedProg]

theorem rwConfined_pageWritePageOfProg {L : PageArenaLayout} {sb vp val : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageWritePageOfProg ((L, (sb, vp)), val)) := by
  unfold pageWritePageOfProg
  refine Memory.RWConfined.ite (fun hvp => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_writePackedGen hw (by split_ifs <;> omega) hR hW

theorem realizesBounded_pageWritePageOf :
    RealizesBounded .exact pageWritePageOfProg
      (WordEncoding.encode (α := (PageArenaLayout × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨L, sb, vp⟩, val⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact dirPackedPre_of_valid hv hfr hmem (by split_ifs <;> omega)
      | (obtain ⟨_, hmp_w, _, _⟩ := hv.dirBounds
         dsimp only [Fits] at *
         omega)

theorem pageWritePageOfProg_framedTriple {L : PageArenaLayout} {sb vp val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hvp : vp < L.maxPages)
    (hsub : L.dirSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWritePageOfProg ((L, (sb, vp)), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem
        (4 * vp + if sb = 0 then 0 else 1) val, s.frontier⟩ := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  unfold pageWritePageOfProg
  dsimp only
  rw [ite_eq_left hvp]
  refine (framedTriple_writePackedGen hw (hvL.hwEq ▸ hvL.hptrB) (by split_ifs <;> omega)
    hwf hfr.2.1 hsub).mono le_rfl fun _ _ h => h

/-- Read `(ownerSide P, ownerVp P)` of physical page `P` from `offDir`. -/
@[expose] def pageReadOwnerProg : PageArenaLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, P) =>
    if P < L.maxPages then do
      let sRaw ← readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 2)
      let vRaw ← readPackedGenProg (((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 3)
      pure (if sRaw = 0 then 0 else 1, vRaw)
    else
      pure (0, 0)

theorem clientState_pageReadOwnerProg (x : PageArenaLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadOwnerProg x) = s := by
  rcases x with ⟨L, P⟩
  unfold pageReadOwnerProg readPackedGenProg
  dsimp only
  split_ifs <;> rfl

theorem rwConfined_pageReadOwnerProg {L : PageArenaLayout} {P : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadOwnerProg (L, P)) := by
  unfold pageReadOwnerProg
  refine Memory.RWConfined.ite (fun hP => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same (rwConfined_readPackedGen hw (by omega) hR) ?_
  rw [show (Memory.spec 0).clientState s (readPackedGenProg _) = s from rfl]
  exact Memory.RWConfined.bind_same (rwConfined_readPackedGen hw (by omega) hR)
    (Memory.RWConfined.pure _)

theorem realizesBounded_pageReadOwner :
    RealizesBounded .exact pageReadOwnerProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨L, P⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact dirPackedPre_of_valid hv hfr hmem (by omega)
      | (obtain ⟨_, hmp_w, _, _⟩ := hv.dirBounds
         dsimp only [Fits] at *
         omega)

theorem pageReadOwnerProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) {P : ℕ} :
    Memory.FramedTriple L.w s (pageReadOwnerProg (L, P)) 4 ∅
      fun r t => r = (if (extractPagePair L s.mem).ownerSide P then 1 else 0,
        (extractPagePair L s.mem).ownerVp P) ∧ t = s := by
  unfold pageReadOwnerProg
  dsimp only
  by_cases hP : P < L.maxPages
  · have hw := hvL.hwEq ▸ hvL.hw_pos
    have hr1 := framedTriple_readPackedGen (N := 4 * L.maxPages) (idx := 4 * P + 2)
      hw (by omega) hfr.2.1
    have hr2 := framedTriple_readPackedGen (N := 4 * L.maxPages) (idx := 4 * P + 3)
      hw (by omega) hfr.2.1
    rw [ite_eq_left hP]
    framed_triple
    dsimp only [extractPagePair]
    simp only [hP, ↓reduceIte]
    refine ⟨Prod.ext ?_ rfl, trivial⟩
    by_cases hs : readPacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * P + 2) = 0 <;>
      simp [hs]
  · rw [ite_eq_right hP]
    exact Memory.FramedTriple.pure
      ⟨by dsimp only [extractPagePair]; simp only [hP, ↓reduceIte, Bool.false_eq_true], rfl⟩

/-- Write `(ownerSide P, ownerVp P)` of physical page `P` into `offDir`. -/
@[expose] def pageWriteOwnerProg : (PageArenaLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((L, P), (sb, vp)) =>
    if P < L.maxPages then do
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 2), sb)
      writePackedGenProg ((((L.metaBase, L.offDir), (L.ptrB, L.w)), 4 * P + 3), vp)
    else
      pure ()

theorem rwConfined_pageWriteOwnerProg {L : PageArenaLayout} {P sb vp : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteOwnerProg ((L, P), (sb, vp))) := by
  unfold pageWriteOwnerProg
  refine Memory.RWConfined.ite (fun hP => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_writePackedGen hw (by omega) hR hW)
    (rwConfined_writePackedGen hw (by omega) hR hW)

theorem realizesBounded_pageWriteOwner :
    RealizesBounded .exact pageWriteOwnerProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨L, P⟩, ⟨sb, vp⟩⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact dirPackedPre_of_valid hv hfr hmem (by omega)
      | (obtain ⟨_, hmp_w, _, _⟩ := hv.dirBounds
         dsimp only [Fits] at *
         omega)

theorem pageWriteOwnerProg_framedTriple {L : PageArenaLayout} {P sb vp : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hP : P < L.maxPages) (hsub : L.dirSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteOwnerProg ((L, P), (sb, vp))) 8 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w
        (writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * P + 2) sb)
        (4 * P + 3) vp, s.frontier⟩ := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hptr := hvL.hwEq ▸ hvL.hptrB
  have hw1 := framedTriple_writePackedGen (N := 4 * L.maxPages) (idx := 4 * P + 2) (val := sb)
    hw hptr (by omega) hwf hfr.2.1 hsub
  have hwf1 : Memory.WellFormed L.w
      ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * P + 2) sb, s.frontier⟩ :=
    wellFormed_writePacked hptr hwf
  have hw2 := framedTriple_writePackedGen (N := 4 * L.maxPages) (idx := 4 * P + 3) (val := vp)
    hw hptr (by omega) hwf1 hfr.2.1 hsub
  unfold pageWriteOwnerProg
  dsimp only
  rw [ite_eq_left hP]
  exact hw1.call_eq (k := fun _ => _) Set.Subset.rfl hw2

/-- Read `tailRes side k` from the packed `offTail` tail ring table. -/
@[expose] def pageReadTailResProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, k)) =>
    if k < 4 * L.pgB then
      readPackedGenProg (((L.metaBase, L.offTail), (L.ptrB, L.w)),
        4 * L.pgB * (if sb = 0 then 0 else 1) + k)
    else
      pure 0

theorem clientState_pageReadTailResProg (x : PageArenaLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadTailResProg x) = s := by
  rcases x with ⟨L, sb, k⟩
  unfold pageReadTailResProg readPackedGenProg
  dsimp only
  by_cases h : k < 4 * L.pgB <;> simp only [h, ↓reduceIte] <;> rfl

private theorem clientResult_pageReadTailResProg {L : PageArenaLayout} (side : Bool) {k : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadTailResProg (L, (if side then 1 else 0, k))) =
      (extractPagePair L s.mem).tailRes side k := by
  unfold pageReadTailResProg readPackedGenProg extractPagePair
  dsimp only
  by_cases hk : k < 4 * L.pgB <;> cases side <;>
    simp [hk, StateTransitionSpec.clientResult_pure]

theorem rwConfined_pageReadTailResProg {L : PageArenaLayout} {sb k : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadTailResProg (L, (sb, k))) := by
  unfold pageReadTailResProg
  refine Memory.RWConfined.ite (fun hk => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_readPackedGen hw (by split_ifs <;> omega) hR

theorem realizesBounded_pageReadTailRes :
    RealizesBounded .exact pageReadTailResProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨L, sb, k⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact tailPackedPre_of_valid hv hfr hmem (by split_ifs <;> omega)
      | (obtain ⟨_, hpg_w, _, _⟩ := hv.tailBounds
         dsimp only [Fits] at *
         omega)

private theorem memoryCost_pageReadTailResProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageReadTailResProg x) s ≤ 2 := by
  rcases x with ⟨L, sb, k⟩
  unfold pageReadTailResProg readPackedGenProg
  exact memoryCost_ite_le (by simp) (by simp)

theorem pageReadTailResProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool) {k : ℕ} :
    Memory.FramedTriple L.w s (pageReadTailResProg (L, (if side then 1 else 0, k))) 2 ∅
      fun r t => r = (extractPagePair L s.mem).tailRes side k ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadTailResProg (hvL.hwEq ▸ hvL.hw_pos) fun _ ha => Or.inr ha)
    (clientResult_pageReadTailResProg side s)
    (memoryCost_pageReadTailResProg_le _ s)

/-- Write `tailRes side k := val` into the packed `offTail` tail ring table. -/
@[expose] def pageWriteTailResProg : (PageArenaLayout × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((L, (sb, k)), val) =>
    if k < 4 * L.pgB then
      writePackedGenProg ((((L.metaBase, L.offTail), (L.ptrB, L.w)),
        4 * L.pgB * (if sb = 0 then 0 else 1) + k), val)
    else
      pure ()

@[simp] theorem memoryCost_pageWriteTailResProg {L : PageArenaLayout} {sb k val : ℕ}
    {s : Memory.State} (hk : k < 4 * L.pgB) :
    memoryCost (pageWriteTailResProg ((L, (sb, k)), val)) s = 4 := by
  unfold pageWriteTailResProg writePackedGenProg
  dsimp only
  rw [ite_eq_left hk, memoryCost_writePackedProg]

theorem rwConfined_pageWriteTailResProg {L : PageArenaLayout} {sb k val : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteTailResProg ((L, (sb, k)), val)) := by
  unfold pageWriteTailResProg
  refine Memory.RWConfined.ite (fun hk => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_writePackedGen hw (by split_ifs <;> omega) hR hW

theorem realizesBounded_pageWriteTailRes :
    RealizesBounded .exact pageWriteTailResProg
      (WordEncoding.encode (α := (PageArenaLayout × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨L, sb, k⟩, val⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact tailPackedPre_of_valid hv hfr hmem (by split_ifs <;> omega)
      | (obtain ⟨_, hpg_w, _, _⟩ := hv.tailBounds
         dsimp only [Fits] at *
         omega)

theorem pageWriteTailResProg_framedTriple {L : PageArenaLayout} {sb k val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hk : k < 4 * L.pgB) (hsub : L.tailSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteTailResProg ((L, (sb, k)), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
        (4 * L.pgB * (if sb = 0 then 0 else 1) + k) val, s.frontier⟩ := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  unfold pageWriteTailResProg
  dsimp only
  rw [ite_eq_left hk]
  exact (framedTriple_writePackedGen hw (hvL.hwEq ▸ hvL.hptrB) (by split_ifs <;> omega)
    hwf hfr.2.2.1 hsub).mono le_rfl fun _ _ h => h

/-- Read `(tailOwnerSide res, tailOwnerRing res)` of tail residue `res` from `offTail`. -/
@[expose] def pageReadTailOwnerProg : PageArenaLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, res) =>
    if res < 8 * L.pgB then do
      let v ← readPackedGenProg (((L.metaBase, L.offTail), (L.ptrB, L.w)), 8 * L.pgB + res)
      pure (v % 2, v / 2)
    else
      pure (0, 0)

theorem clientState_pageReadTailOwnerProg (x : PageArenaLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageReadTailOwnerProg x) = s := by
  rcases x with ⟨L, res⟩
  unfold pageReadTailOwnerProg readPackedGenProg
  dsimp only
  split_ifs <;> rfl

theorem rwConfined_pageReadTailOwnerProg {L : PageArenaLayout} {res : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadTailOwnerProg (L, res)) := by
  unfold pageReadTailOwnerProg
  refine Memory.RWConfined.ite (fun hr => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_readPackedGen hw (by omega) hR)
    (Memory.RWConfined.pure _)

theorem realizesBounded_pageReadTailOwner :
    RealizesBounded .exact pageReadTailOwnerProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨L, res⟩
    obtain ⟨hv, hfr⟩ := h
    first
      | exact tailPackedPre_of_valid hv hfr hmem (by omega)
      | (obtain ⟨_, hpg_w, _, _⟩ := hv.tailBounds
         dsimp only [Fits] at *
         omega)

theorem clientResult_pageReadTailOwnerProg {L : PageArenaLayout} {res : ℕ}
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (pageReadTailOwnerProg (L, res)) =
      (if (extractPagePair L s.mem).tailOwnerSide res then 1 else 0,
        (extractPagePair L s.mem).tailOwnerRing res) := by
  unfold pageReadTailOwnerProg readPackedGenProg
  dsimp only [extractPagePair]
  by_cases hres : res < 8 * L.pgB
  · simp only [hres, ↓reduceIte, StateTransitionSpec.clientResult_bind,
      clientResult_readPackedProg, StateTransitionSpec.clientResult_pure]
    exact Prod.ext (by
      rcases Nat.mod_two_eq_zero_or_one
        (readPacked (L.metaBase + L.offTail) L.ptrB L.w s.mem (8 * L.pgB + res)) with h | h <;>
        simp [h]) rfl
  · simp only [hres, ↓reduceIte, Bool.false_eq_true, StateTransitionSpec.clientResult_pure]

theorem pageReadTailOwnerProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) {res : ℕ} :
    Memory.FramedTriple L.w s (pageReadTailOwnerProg (L, res)) 2 ∅
      fun r t => r = (if (extractPagePair L s.mem).tailOwnerSide res then 1 else 0,
        (extractPagePair L s.mem).tailOwnerRing res) ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageReadTailOwnerProg (hvL.hwEq ▸ hvL.hw_pos) fun _ ha => Or.inr ha)
    (clientResult_pageReadTailOwnerProg s)
    (by
      unfold pageReadTailOwnerProg readPackedGenProg
      exact memoryCost_ite_le
        (memoryCost_bind_le (k₁ := 2) (k₂ := 0) (by simp) fun _ _ => by simp) (by simp))

/-- Write `(tailOwnerSide res, tailOwnerRing res)` of tail residue `res` into `offTail`. -/
@[expose] def pageWriteTailOwnerProg : (PageArenaLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((L, res), (sb, k)) =>
    if res < 8 * L.pgB then
      writePackedGenProg ((((L.metaBase, L.offTail), (L.ptrB, L.w)), 8 * L.pgB + res),
        2 * k + if sb = 0 then 0 else 1)
    else
      pure ()

@[simp] theorem memoryCost_pageWriteTailOwnerProg {L : PageArenaLayout} {res sb k : ℕ}
    {s : Memory.State} (hres : res < 8 * L.pgB) :
    memoryCost (pageWriteTailOwnerProg ((L, res), (sb, k))) s = 4 := by
  unfold pageWriteTailOwnerProg writePackedGenProg
  dsimp only
  rw [ite_eq_left hres, memoryCost_writePackedProg]

theorem rwConfined_pageWriteTailOwnerProg {L : PageArenaLayout} {res sb k : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteTailOwnerProg ((L, res), (sb, k))) := by
  unfold pageWriteTailOwnerProg
  refine Memory.RWConfined.ite (fun hr => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_writePackedGen hw (by omega) hR hW

theorem realizesBounded_pageWriteTailOwner :
    RealizesBounded .exact pageWriteTailOwnerProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), (_, k)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ 2 * k + 1 < 2 ^ w)
      (fun _ _ => 0) := by
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨L, res⟩, ⟨sb, k⟩⟩
    obtain ⟨hv, hfr, hk⟩ := h
    first
      | exact tailPackedPre_of_valid hv hfr hmem (by omega)
      | (obtain ⟨_, hpg_w, _, _⟩ := hv.tailBounds
         dsimp only [Fits] at *
         omega)

theorem pageWriteTailOwnerProg_framedTriple {L : PageArenaLayout} {res sb k : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hres : res < 8 * L.pgB) (hsub : L.tailSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteTailOwnerProg ((L, res), (sb, k))) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
        (8 * L.pgB + res) (2 * k + if sb = 0 then 0 else 1), s.frontier⟩ := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  unfold pageWriteTailOwnerProg
  dsimp only
  rw [ite_eq_left hres]
  exact (framedTriple_writePackedGen hw (hvL.hwEq ▸ hvL.hptrB) (by omega)
    hwf hfr.2.2.1 hsub).mono le_rfl fun _ _ h => h

private theorem item_wOffV_add_one_lt {L : PageArenaLayout} {fr p : ℕ} (hw : 0 < L.w)
    (hfr : L.inFrontier fr) (hp : p < L.nCap) :
    L.pairCfg.itemBase + wOffV L.pairCfg.qBits L.pairCfg.vBits L.pairCfg.w p + 1 < fr := by
  have hlt := wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
    (v_bits := L.vBits) hw hp
  have := hfr.2.2.2
  dsimp only [PageArenaLayout.pairCfg]
  omega

/-- Swap physical pair slots `p₁` and `p₂` in `L`'s shared `itemBase` pair stream via
`PairStreamProg.swapPairGenProg`. -/
@[expose] def pageSwapPhysProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ < L.nCap ∧ p₂ < L.nCap then swapPairGenProg (L.pairCfg, (p₁, p₂)) else pure ()

theorem rwConfined_pageSwapPhysProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.itemSet ⊆ R) (hW : L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapPhysProg (L, (p₁, p₂))) := by
  unfold pageSwapPhysProg
  refine Memory.RWConfined.ite (fun ⟨h₁, h₂⟩ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact rwConfined_swapPairGen hw h₁ h₂ hR hW

theorem realizesBounded_pageSwapPhys :
    RealizesBounded .exact pageSwapPhysProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsp := realizesBounded_swapPairGen
  realize
  rcases d with ⟨L, p₁, p₂⟩
  obtain ⟨hv, hfr⟩ := h
  have hw := hv.hwEq ▸ hv.hw_pos
  exact ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits,
    hv.hwEq ▸ item_wOffV_add_one_lt hw hfr ‹p₁ < L.nCap›,
    hv.hwEq ▸ item_wOffV_add_one_lt hw hfr ‹p₂ < L.nCap›⟩

theorem pageSwapPhysProg_framedTriple {L : PageArenaLayout} {p₁ p₂ : ℕ} {S : Set ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hsub : L.itemSet ⊆ S) :
    Memory.FramedTriple L.w s (pageSwapPhysProg (L, (p₁, p₂))) 24 S
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧
        t = (Memory.spec 0).clientState s (pageSwapPhysProg (L, (p₁, p₂))) := by
  unfold pageSwapPhysProg
  dsimp only
  by_cases hlt : p₁ < L.nCap ∧ p₂ < L.nCap
  · have hw := hvL.hwEq ▸ hvL.hw_pos
    rw [ite_eq_left hlt]
    exact (swapPairGenProg_framedTriple (cfg := L.pairCfg) hwf hvL.hqBits hvL.hvBits hlt.1 hlt.2
      (item_wOffV_add_one_lt hw hfr hlt.1) (item_wOffV_add_one_lt hw hfr hlt.2)).frame_mono hsub
  · rw [ite_eq_right hlt]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl⟩

theorem arenaPairAt_pageSwapPhysProg {L : PageArenaLayout} (hw : 0 < L.w) (s : Memory.State)
    {p₁ p₂ d : ℕ} (hp₁ : p₁ < L.nCap) (hp₂ : p₂ < L.nCap) :
    arenaPairAt L ((Memory.spec 0).clientState s (pageSwapPhysProg (L, (p₁, p₂)))).mem d =
      ({ p₁ := p₁, p₂ := p₂ } : PhysSwap).apply (arenaPairAt L s.mem) d := by
  unfold pageSwapPhysProg
  dsimp only
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  have h := swapPairGenProg_pair_eq (cfg := L.pairCfg) hw s p₁ p₂ d
  unfold PhysSwap.apply arenaPairAt
  dsimp only [PageArenaLayout.pairCfg] at h ⊢
  rw [h]
  split_ifs <;> simp_all [Function.update]

/-! ## Section 4: `O(1)` Virtual-to-Physical Translation and Virtual Read/Write -/

/-- Translate tail offset `(sb, t)` to `st.tailPhys side t` (`¬ReadsWidth`). -/
@[expose] def pageTailPhysBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, t)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let tc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← Memory.read (L.hdrBase + if sb = 0 then 7 else 8)
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        let base := (fp.1 + fp.2) * L.pgB
        if tc.1 ≤ L.nCap - base ∧ tc.2 ≤ L.nCap - base - tc.1 ∧ th < 4 * L.pgB ∧ t < 4 * L.pgB
        then do
          let res ← pageReadTailResProg (L, (sb, (th + t) % (4 * L.pgB)))
          if res < 8 * L.pgB then
            let off := (res + 8 * L.pgB - base % (8 * L.pgB)) % (8 * L.pgB)
            if off < tc.1 + tc.2 then pure (base + off) else pure 0
          else pure 0
        else pure 0
      else pure 0
    else pure 0

/-- Any header slot `L.hdrBase + k` (`k < 14`) belongs to any set containing `L.metaSet`. -/
theorem hdr_mem_of_meta_sub {L : PageArenaLayout} {R : Set ℕ} (hR : L.metaSet ⊆ R)
    {k : ℕ} (hk : k < 14) : L.hdrBase + k ∈ R :=
  hR (Or.inl (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))

theorem rwConfined_pageTailPhysBoundedProg {L : PageArenaLayout} {sb t : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageTailPhysBoundedProg (L, (sb, t))) := by
  have hh := fun k hk => hdr_mem_of_meta_sub hR (k := k) hk
  unfold pageTailPhysBoundedProg
  refine Memory.RWConfined.bind_same (rwConfined_pageReadScalarPairProg _ _ (hh 3 (by decide))
    (hh 4 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same (rwConfined_pageReadScalarPairProg _ _ (hh 5 (by decide))
    (hh 6 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.read_bind
    (by split_ifs <;> [exact hh 7 (by decide); exact hh 8 (by decide)]) ?_
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same (rwConfined_pageReadTailResProg hw
    (fun a ha => hR (Or.inr ha))) ?_
  rw [clientState_pageReadTailResProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
    (fun _ => Memory.RWConfined.pure _) (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)

private theorem hdr_fullPages0_mul_le {L : PageArenaLayout} {w : ℕ} (s : Memory.State)
    (hv : L.Valid w) (h1 : s.mem (L.hdrBase + 3) ≤ L.nCap / L.pgB) :
    s.mem (L.hdrBase + 3) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) ≤ s.mem (L.hdrBase + 3) * L.pgB :=
  ⟨(Nat.mul_le_mul_right L.pgB h1).trans (Nat.div_mul_le_self L.nCap L.pgB),
   Nat.le_mul_of_pos_right _ hv.pgB_pos⟩

private theorem hdr_fullPages_mul_le {L : PageArenaLayout} {w : ℕ} (s : Memory.State)
    (hv : L.Valid w) (h1 : s.mem (L.hdrBase + 3) ≤ L.nCap / L.pgB)
    (h2 : s.mem (L.hdrBase + 4) ≤ (L.nCap - s.mem (L.hdrBase + 3) * L.pgB) / L.pgB) :
    (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) * L.pgB + s.mem (L.hdrBase + 4) * L.pgB ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap ∧
      s.mem (L.hdrBase + 3) ≤ s.mem (L.hdrBase + 3) * L.pgB ∧
      s.mem (L.hdrBase + 4) ≤ s.mem (L.hdrBase + 4) * L.pgB := by
  have hpg := hv.pgB_pos
  obtain ⟨ha, ha_le⟩ := hdr_fullPages0_mul_le s hv h1
  have hb := (Nat.mul_le_mul_right L.pgB h2).trans (Nat.div_mul_le_self _ L.pgB)
  have hsum : s.mem (L.hdrBase + 3) * L.pgB + s.mem (L.hdrBase + 4) * L.pgB ≤ L.nCap :=
    (Nat.add_comm ..) ▸ Nat.add_le_of_le_sub ha hb
  have hab : (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap :=
    (Nat.add_mul ..).symm ▸ hsum
  exact ⟨hab, hsum, (Nat.le_mul_of_pos_right _ hpg).trans hab,
    ha_le, Nat.le_mul_of_pos_right _ hpg⟩

theorem realizesBounded_pageTailPhys :
    RealizesBounded .exact pageTailPhysBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hrtr := realizesBounded_pageReadTailRes
  realize
  all_goals
    rcases d with ⟨L, sb, t⟩
    obtain ⟨hv, hfr⟩ := h
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try exact hv
    try exact hfr
  all_goals
    proj_nf at *
    try simp only [clientResult_pageReadScalarPairProg] at *
    have ⟨_, hpg_w, _, _⟩ := hv.tailBounds
    have hpg_pos := hv.pgB_pos
    have := hv.hnCapFit
    have := hfr.1
    have hfr_w := hmem.frontier_fits
    dsimp only [Fits] at *
    try omega
  all_goals
    obtain ⟨hm1, hm2⟩ := hdr_fullPages0_mul_le s hv (by omega)
    try omega
  all_goals
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hdr_fullPages_mul_le s hv (by omega) (by omega)
    have hmod_base := Nat.mod_lt ((s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB)
      (by omega : 0 < 8 * L.pgB)
    omega

/-- Resolve the effective physical page during an active `.demoteSwap` job (`¬ReadsWidth`). -/
@[expose] def pageEffPageDemoteProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (pRaw, uOff)) => do
    let jk ← Memory.read (L.hdrBase + 9)
    let ja ← pageReadScalarPairProg (L.hdrBase + 10, L.hdrBase + 11)
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let qj := if ja.1 = 0 then fp.1 else fp.2
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        if jk = 2 ∧ uOff < ja.2 ∧ 0 < qj then do
          let pDem ← pageReadPageOfProg (L, (if ja.1 = 0 then 0 else 1, qj - 1))
          let pLast := fp.1 + fp.2 - 1
          pure (if pRaw = pDem then pLast else if pRaw = pLast then pDem else pRaw)
        else pure pRaw
      else pure pRaw
    else pure pRaw

private theorem rwConfined_pageEffPageDemoteProg {L : PageArenaLayout} {pRaw uOff : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageEffPageDemoteProg (L, (pRaw, uOff))) := by
  have hh := fun k hk => hdr_mem_of_meta_sub hR (k := k) hk
  have hd : L.dirSet ⊆ R := fun a ha => hR (Or.inl (Or.inr ha))
  unfold pageEffPageDemoteProg
  refine Memory.RWConfined.read_bind (hh 9 (by decide)) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_pageReadScalarPairProg _ _ (hh 10 (by decide)) (hh 11 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.bind_same
    (rwConfined_pageReadScalarPairProg _ _ (hh 3 (by decide)) (hh 4 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same
      (rwConfined_pageReadPageOfProg hw hd) (Memory.RWConfined.pure _))
      (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageEffPageDemote :
    RealizesBounded .exact pageEffPageDemoteProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hrpo := realizesBounded_pageReadPageOf
  realize
  all_goals
    rcases d with ⟨L, pRaw, uOff⟩
    obtain ⟨hv, hfr⟩ := h
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try exact hv
    try exact hfr
  all_goals
    proj_nf at *
    try simp only [clientResult_pageReadScalarPairProg] at *
    have hpg_pos := hv.pgB_pos
    have := hv.hw_pos
    have := hv.hnCapFit
    have := hfr.1
    have hfr_w := hmem.frontier_fits
    have hpR : pRaw < 2 ^ w := hwords 12
    have := hmem.mem_fits (L.hdrBase + 3)
    have := hmem.mem_fits (L.hdrBase + 4)
    have := hmem.mem_fits (L.hdrBase + 10)
    dsimp only [Fits] at *
    try omega
  all_goals
    obtain ⟨hm1, hm2⟩ := hdr_fullPages0_mul_le s hv (by omega)
    try omega
  all_goals
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hdr_fullPages_mul_le s hv (by omega) (by omega)
    by_cases h10 : s.mem (L.hdrBase + 10) = 0 <;>
      simp only [h10, ↓reduceIte, not_true_eq_false] at * <;>
      omega

/-- Resolve the effective physical page under active unpermutation clean phase 2 or
`.demoteSwap` (`¬ReadsWidth`). -/
@[expose] def pageEffPageProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (pRaw, uOff)) => do
    let ph ← Memory.read (L.hdrBase + 0)
    let co ← pageReadScalarPairProg (L.hdrBase + 1, L.hdrBase + 12)
    if ph = 2 ∧ 0 < co.2 then
      if uOff < co.2 then do
        let pCur ← pageReadPageOfProg (L, (1, co.1))
        pure (if pRaw = pCur then co.1 else if pRaw = co.1 then pCur else pRaw)
      else pure pRaw
    else pageEffPageDemoteProg (L, (pRaw, uOff))

private theorem rwConfined_pageEffPageProg {L : PageArenaLayout} {pRaw uOff : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageEffPageProg (L, (pRaw, uOff))) := by
  have hh := fun k hk => hdr_mem_of_meta_sub hR (k := k) hk
  have hd : L.dirSet ⊆ R := fun a ha => hR (Or.inl (Or.inr ha))
  unfold pageEffPageProg
  refine Memory.RWConfined.read_bind (hh 0 (by decide)) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_pageReadScalarPairProg _ _ (hh 1 (by decide)) (hh 12 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageReadPageOfProg hw hd)
      (Memory.RWConfined.pure _))
    (fun _ => Memory.RWConfined.pure _)) fun _ => rwConfined_pageEffPageDemoteProg hw hR

private theorem clientState_pageEffPageProg {L : PageArenaLayout} (hw : 0 < L.w)
    (pRaw uOff : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageEffPageProg (L, (pRaw, uOff))) = s :=
  (rwConfined_pageEffPageProg (L := L) (pRaw := pRaw) (uOff := uOff) hw
    Set.Subset.rfl).clientState_eq_of_empty

private theorem realizesBounded_pageEffPage :
    RealizesBounded .exact pageEffPageProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hrpo := realizesBounded_pageReadPageOf
  have hdem := realizesBounded_pageEffPageDemote
  realize
  all_goals (
    rcases d with ⟨L, pRaw, uOff⟩
    obtain ⟨hv, hfr⟩ := h
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try exact hv
    try exact hfr)
  all_goals (
    simp only [clientResult_pageReadScalarPairProg] at *
    have := hv.hw_pos
    have hhdr := hfr.1
    have hfr_w := hmem.frontier_fits
    have hpR : pRaw < 2 ^ w := hwords 12
    have := hmem.mem_fits (L.hdrBase + 1)
    dsimp only [Fits] at *
    omega)

/-- Translate virtual coordinate `(sb, idx)` to `(extractPageUnperm L s.mem).toPhys side idx`
in `O(1)` (`RealizesBounded .exact`, `¬ReadsWidth`). -/
@[expose] def pageToPhysBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (sb, idx)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    if fp.1 ≤ L.nCap / L.pgB then
      if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
        let qs := if sb = 0 then fp.1 else fp.2
        if idx < qs * L.pgB then do
          let pRaw ← pageReadPageOfProg (L, (sb, idx / L.pgB))
          let effP ← pageEffPageProg (L, (pRaw, idx % L.pgB))
          if effP < fp.1 + fp.2 then pure (effP * L.pgB + idx % L.pgB) else pure 0
        else
          pageTailPhysBoundedProg (L, (sb, idx - qs * L.pgB))
      else pure 0
    else pure 0

theorem rwConfined_pageToPhysBoundedProg {L : PageArenaLayout} {sb idx : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.metaSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageToPhysBoundedProg (L, (sb, idx))) := by
  have hh := fun k hk => hdr_mem_of_meta_sub hR (k := k) hk
  unfold pageToPhysBoundedProg
  refine Memory.RWConfined.bind_same (rwConfined_pageReadScalarPairProg _ _ (hh 3 (by decide))
    (hh 4 (by decide))) ?_
  rw [clientState_pageReadScalarPairProg]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.ite (fun _ => ?_) (fun _ => rwConfined_pageTailPhysBoundedProg hw hR))
    (fun _ => Memory.RWConfined.pure _)) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same (rwConfined_pageReadPageOfProg hw
    (fun a ha => hR (Or.inl (Or.inr ha)))) ?_
  rw [clientState_pageReadPageOfProg]
  refine Memory.RWConfined.bind_same (rwConfined_pageEffPageProg hw hR) ?_
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

theorem realizesBounded_pageToPhys :
    RealizesBounded .exact pageToPhysBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_pageReadScalarPair
  have hrpo := realizesBounded_pageReadPageOf
  have heff := realizesBounded_pageEffPage
  have htp := realizesBounded_pageTailPhys
  realize
  all_goals
    rcases d with ⟨L, sb, idx⟩
    obtain ⟨hv, hfr⟩ := h
    try repeat rw [clientState_pageReadScalarPairProg] at *
    try repeat rw [clientState_pageReadPageOfProg] at *
    try exact hv
    try exact hfr
  all_goals
    simp only [clientResult_pageReadScalarPairProg] at *
    have hpg_pos := hv.pgB_pos
    have := hv.hw_pos
    have hmod_pg := Nat.mod_lt idx hpg_pos
    have hdiv_le := Nat.div_le_self idx L.pgB
    have := hv.hnCapFit
    have := hfr.1
    have hfr_w := hmem.frontier_fits
    have hidx_w : Fits w idx := hwords 13
    have := hmem.mem_fits (L.hdrBase + 3)
    have := hmem.mem_fits (L.hdrBase + 4)
    dsimp only [Fits] at *
    try omega
  all_goals
    obtain ⟨hm1, hm2⟩ := hdr_fullPages0_mul_le s hv (by omega)
    try omega
  all_goals
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hdr_fullPages_mul_le s hv (by omega) (by omega)
    have := Nat.sub_le idx
      ((if sb = 0 then s.mem (L.hdrBase + 3) else s.mem (L.hdrBase + 4)) * L.pgB)
    try omega
  all_goals try (split_ifs at * <;> omega)
  · have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := L.pgB)
      (by assumption : (Memory.spec 0).clientResult s (pageEffPageProg _) <
        s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4))
    omega

private theorem totalPages_mul_pgB_le {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    ((extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true) * L.pgB ≤
      L.nCap := by
  have htp : (extractPagePair L mem).totalPages * L.pgB ≤
      (extractPagePair L mem).totalItems := by
    unfold PagePairState.totalItems PagePairState.virtLen
    rw [hps]
    have : (extractPagePair L mem).totalPages =
        (extractPagePair L mem).fullPages false + (extractPagePair L mem).fullPages true := rfl
    rw [this, Nat.add_mul]
    omega
  exact htp.trans hti

theorem totalPages_add_two_le {L : PageArenaLayout} {mem : ℕ → ℕ} (hvL : L.Valid L.w)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (extractPagePair L mem).totalPages + 2 ≤ L.maxPages := by
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hle := (totalPages_mul_pgB_le hps hti).trans hvL.hnCapPages
  have hdiv : (extractPagePair L mem).totalPages ≤ L.maxPages - 2 :=
    Nat.le_of_mul_le_mul_right hle hpg_pos
  have := hvL.hmaxPages
  omega

private theorem fullPages_div_bounds {L : PageArenaLayout} {mem : ℕ → ℕ} (hvL : L.Valid L.w)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    let st := extractPagePair L mem
    st.fullPages false ≤ L.nCap / L.pgB ∧
    st.fullPages true ≤ (L.nCap - st.fullPages false * L.pgB) / L.pgB := by
  have hpg_pos : 0 < L.pgB := by have := hvL.hpgB; omega
  have hsum := totalPages_mul_pgB_le hps hti
  rw [Nat.add_mul] at hsum
  exact ⟨(Nat.le_div_iff_mul_le hpg_pos).mpr (by omega),
    (Nat.le_div_iff_mul_le hpg_pos).mpr (by omega)⟩

private theorem pageTailPhysBoundedProg_arith {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hv : (extractPagePair L s.mem).Valid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {t : ℕ} (ht : t < (extractPagePair L s.mem).tailCount side) :
    let st := extractPagePair L s.mem
    st.tailCount false ≤ L.nCap - st.totalPages * L.pgB ∧
    st.tailCount true ≤ L.nCap - st.totalPages * L.pgB - st.tailCount false ∧
    st.tailHead side < 4 * L.pgB ∧ t < 4 * L.pgB ∧
    st.tailRes side (st.ringSlot side t) < 8 * L.pgB ∧
    circOffset (8 * L.pgB) (st.totalPages * L.pgB)
      (st.tailRes side (st.ringSlot side t)) < st.tailCount false + st.tailCount true := by
  set st := extractPagePair L s.mem
  have hpg_pos : 0 < L.pgB := by
    have := hvL.hpgB
    omega
  have htc_le : st.tailCount false + st.tailCount true ≤ L.nCap - st.totalPages * L.pgB := by
    unfold PagePairState.totalItems PagePairState.virtLen at hti
    rw [hps] at hti
    have : st.totalPages = st.fullPages false + st.fullPages true := rfl
    rw [this, Nat.add_mul]
    omega
  have hcirc : circOffset (8 * L.pgB) (st.totalPages * L.pgB)
      (st.tailRes side (st.ringSlot side t)) < st.tailCount false + st.tailCount true := by
    have hlt := hv.tail_lt side t ht
    have hti_eq := st.totalItems_eq
    unfold PagePairState.tailPhys denseOfCirc at hlt
    rw [hps, ite_eq_right (by omega : 8 * L.pgB ≠ 0)] at hlt
    rw [hps] at hti_eq
    unfold circOffset
    rw [ite_eq_right (by omega : 8 * L.pgB ≠ 0)]
    omega
  exact ⟨by omega, by omega, hps ▸ hv.tailHead_lt side, ht.trans (hps ▸ hv.tailCount_lt side),
    hps ▸ hv.tailRes_lt side t ht, hcirc⟩

/-- Exact specification of `pageTailPhysBoundedProg` against
`(extractPagePair L s.mem).tailPhys`. -/
theorem pageTailPhysBoundedProg_eq {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hv : (extractPagePair L s.mem).Valid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {t : ℕ} (ht : t < (extractPagePair L s.mem).tailCount side) :
    (Memory.spec 0).clientResult s (pageTailPhysBoundedProg (L, (if side then 1 else 0, t))) =
      (extractPagePair L s.mem).tailPhys side t := by
  set st := extractPagePair L s.mem
  have hpg_pos := hvL.pgB_pos
  obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
  obtain ⟨htc0, htc1, hth, ht4, hres, hcirc_lt⟩ :=
    pageTailPhysBoundedProg_arith hvL hv hps hti side ht
  have hring : (st.tailHead side + t) % (4 * L.pgB) = st.ringSlot side t := by
    unfold PagePairState.ringSlot
    rw [hps]
  have hth_eq : s.mem (L.hdrBase + if (if side then 1 else 0) = 0 then 7 else 8) =
      st.tailHead side := by
    cases side <;> rfl
  have htp_eq : st.tailPhys side t = st.totalPages * L.pgB +
      circOffset (8 * L.pgB) (st.totalPages * L.pgB)
        (st.tailRes side (st.ringSlot side t)) := by
    unfold PagePairState.tailPhys denseOfCirc circOffset
    rw [hps, ite_eq_right (by omega : 8 * L.pgB ≠ 0), ite_eq_right (by omega : 8 * L.pgB ≠ 0)]
  have hco_eq : (st.tailRes side (st.ringSlot side t) + 8 * L.pgB -
      (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB % (8 * L.pgB)) % (8 * L.pgB) =
      circOffset (8 * L.pgB) (st.totalPages * L.pgB) (st.tailRes side (st.ringSlot side t)) := by
    unfold circOffset
    rw [ite_eq_right (by omega : 8 * L.pgB ≠ 0)]
    rfl
  unfold pageTailPhysBoundedProg
  dsimp only
  rw [clientResult_bind_pageReadScalarPairProg, clientResult_bind_pageReadScalarPairProg,
    clientResult_bind_read]
  dsimp only
  simp only [PagePairState.totalPages, extractPagePair,
    Bool.false_eq_true, ↓reduceIte] at hq0 hq1 htc0 htc1
  change circOffset (8 * L.pgB) (st.totalPages * L.pgB)
      (st.tailRes side (st.ringSlot side t)) < s.mem (L.hdrBase + 5) + s.mem (L.hdrBase + 6)
    at hcirc_lt
  rw [hth_eq, ite_eq_left hq0, ite_eq_left hq1, ite_eq_left ⟨htc0, htc1, hth, ht4⟩,
    StateTransitionSpec.clientResult_bind, clientState_pageReadTailResProg,
    clientResult_pageReadTailResProg, hring, ite_eq_left hres, hco_eq, ite_eq_left hcirc_lt,
    StateTransitionSpec.clientResult_pure, htp_eq]
  rfl

/-- `pageTailPhysBoundedProg` issues at most `7` memory operations. -/
theorem memoryCost_pageTailPhysBoundedProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageTailPhysBoundedProg x) s ≤ 7 := by
  rcases x with ⟨L, sb, t⟩
  unfold pageTailPhysBoundedProg
  dsimp only
  refine (memoryCost_bind_le (k₁ := 2) (k₂ := 5) (by simp) fun _ _ => ?_).trans (by decide)
  refine (memoryCost_bind_le (k₁ := 2) (k₂ := 3) (by simp) fun _ _ => ?_).trans (by decide)
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le ?_ (by simp)) (by simp)) (by simp)
  exact (memoryCost_bind_le (k₁ := 2) (k₂ := 0) (memoryCost_pageReadTailResProg_le _ _)
    fun _ _ => memoryCost_ite_le (memoryCost_ite_le (by simp) (by simp)) (by simp)).trans
    (by decide)

theorem pageTailPhysBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (hv : (extractPagePair L s.mem).Valid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {t : ℕ} (ht : t < (extractPagePair L s.mem).tailCount side) :
    Memory.FramedTriple L.w s (pageTailPhysBoundedProg (L, (if side then 1 else 0, t))) 7 ∅
      fun r tr => r = (extractPagePair L s.mem).tailPhys side t ∧ tr = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageTailPhysBoundedProg (hvL.hwEq ▸ hvL.hw_pos) Set.Subset.rfl)
    (pageTailPhysBoundedProg_eq hvL hv hps hti side ht)
    (memoryCost_pageTailPhysBoundedProg_le _ s)

private theorem decodePageJob_eq_demoteSwap_iff (kind sideNat cur : ℕ) (js : Bool) (jcur : ℕ) :
    decodePageJob kind sideNat cur = .demoteSwap js jcur ↔
      kind = 2 ∧ decide (sideNat ≠ 0) = js ∧ cur = jcur := by
  unfold decodePageJob
  split_ifs <;> simp_all

private theorem demoteSwap_prefix_eq {L : PageArenaLayout} {s : Memory.State}
    (hq0 : (extractPagePair L s.mem).fullPages false ≤ L.nCap / L.pgB)
    (hq1 : (extractPagePair L s.mem).fullPages true ≤
      (L.nCap - (extractPagePair L s.mem).fullPages false * L.pgB) / L.pgB)
    (pRaw : ℕ) (k₁ : ℕ → ℕ × ℕ → ℕ × ℕ → Memory.Prog ℕ) :
    (Memory.spec 0).clientResult s (do
      let jk ← Memory.read (L.hdrBase + 9)
      let ja ← pageReadScalarPairProg (L.hdrBase + 10, L.hdrBase + 11)
      let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
      if fp.1 ≤ L.nCap / L.pgB then
        if fp.2 ≤ (L.nCap - fp.1 * L.pgB) / L.pgB then
          k₁ jk ja fp
        else pure pRaw
      else pure pRaw) =
    (Memory.spec 0).clientResult s (k₁ (s.mem (L.hdrBase + 9))
      (s.mem (L.hdrBase + 10), s.mem (L.hdrBase + 11))
      (s.mem (L.hdrBase + 3), s.mem (L.hdrBase + 4))) := by
  simp only [extractPagePair, Bool.false_eq_true, ↓reduceIte] at hq0 hq1
  rw [clientResult_bind_read, clientResult_bind_pageReadScalarPairProg,
    clientResult_bind_pageReadScalarPairProg]
  dsimp only
  rw [ite_eq_left hq0, ite_eq_left hq1]

private theorem pageEffPageProg_demote_eq {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hc : ¬((extractPageUnperm L s.mem).cleanPhase = 2 ∧
      0 < (extractPageUnperm L s.mem).cleanOff))
    {pRaw uOff : ℕ} (hpRaw : pRaw < (extractPagePair L s.mem).totalPages) :
    (Memory.spec 0).clientResult s (pageEffPageProg (L, (pRaw, uOff))) =
      (extractPageUnperm L s.mem).effCleanPage pRaw uOff ∧
    (extractPageUnperm L s.mem).effCleanPage pRaw uOff < (extractPagePair L s.mem).totalPages := by
  set st := extractPagePair L s.mem
  obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
  have heff : st.effPage pRaw uOff = (extractPageUnperm L s.mem).effCleanPage pRaw uOff := by
    unfold PageUnpermState.effCleanPage
    rw [ite_eq_right hc]
    rfl
  dsimp only [extractPageUnperm] at hc
  unfold pageEffPageProg pageEffPageDemoteProg
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_pageReadScalarPairProg]
  dsimp only
  rw [ite_eq_right hc, ← heff, demoteSwap_prefix_eq hq0 hq1 pRaw]
  dsimp only
  cases hj : st.job with
  | demoteSwap js jcur =>
    obtain ⟨h2, hjs, hcur⟩ := (decodePageJob_eq_demoteSwap_iff ..).mp hj
    have hsb : (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = if js then 1 else 0 := by
      by_cases hz : s.mem (L.hdrBase + 10) = 0 <;> simp [← hjs, hz]
    have hqj : (if s.mem (L.hdrBase + 10) = 0 then s.mem (L.hdrBase + 3)
        else s.mem (L.hdrBase + 4)) = st.fullPages js := by
      dsimp only [st, extractPagePair]
      by_cases hz : s.mem (L.hdrBase + 10) = 0 <;> simp [← hjs, hz]
    rw [h2, hcur, hqj, hsb]
    unfold PagePairState.effPage
    rw [hj]
    dsimp only
    by_cases hjc : uOff < jcur ∧ 0 < st.fullPages js
    · rw [ite_eq_left ⟨rfl, hjc⟩, ite_eq_left hjc,
        clientResult_bind_pageReadPageOfProg (side := js), StateTransitionSpec.clientResult_pure]
      refine ⟨rfl, ?_⟩
      have hQ_pos : 0 < st.totalPages := by
        unfold PagePairState.totalPages
        have := hjc.2
        cases js <;> omega
      split_ifs
      · exact Nat.sub_lt hQ_pos Nat.one_pos
      · exact hi.valid.page_lt js (st.fullPages js - 1) (Nat.sub_lt hjc.2 Nat.one_pos)
      · exact hpRaw
    · rw [ite_eq_right fun h => hjc h.2, ite_eq_right hjc, StateTransitionSpec.clientResult_pure]
      exact ⟨rfl, hpRaw⟩
  | _ =>
    have hne2 : s.mem (L.hdrBase + 9) ≠ 2 := by
      intro h2
      have hj_eq : decodePageJob (s.mem (L.hdrBase + 9)) (s.mem (L.hdrBase + 10))
          (s.mem (L.hdrBase + 11)) = _ := hj
      unfold decodePageJob at hj_eq
      simp [h2] at hj_eq
    rw [ite_eq_right fun h => hne2 h.1, StateTransitionSpec.clientResult_pure]
    unfold PagePairState.effPage
    rw [hj]
    exact ⟨rfl, hpRaw⟩

private theorem pageEffPageProg_eq {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {pRaw uOff : ℕ} (hpRaw : pRaw < (extractPagePair L s.mem).totalPages) :
    (Memory.spec 0).clientResult s (pageEffPageProg (L, (pRaw, uOff))) =
      (extractPageUnperm L s.mem).effCleanPage pRaw uOff ∧
    (extractPageUnperm L s.mem).effCleanPage pRaw uOff < (extractPagePair L s.mem).totalPages := by
  by_cases hc : (extractPageUnperm L s.mem).cleanPhase = 2 ∧
      0 < (extractPageUnperm L s.mem).cleanOff
  · set u := extractPageUnperm L s.mem
    unfold pageEffPageProg
    dsimp only
    rw [clientResult_bind_read, clientResult_bind_pageReadScalarPairProg]
    dsimp only
    have hp2 := hi.phase2_pos hc.1 hc.2
    unfold PageUnpermState.effCleanPage
    simp only [hc, and_self, ↓reduceIte]
    dsimp only [u, extractPageUnperm] at hc
    rw [ite_eq_left hc]
    by_cases ho : uOff < u.cleanOff
    · have h1 : (1 : ℕ) = if true then 1 else 0 := rfl
      rw [ite_eq_left ho]
      dsimp only [u, extractPageUnperm] at ho
      rw [ite_eq_left ho, h1, clientResult_bind_pageReadPageOfProg (side := true),
        StateTransitionSpec.clientResult_pure]
      refine ⟨rfl, ?_⟩
      split_ifs
      · exact hp2.1.trans_le (Nat.le_add_left _ _)
      · exact hi.valid.page_lt true u.cleanVp hp2.1
      · exact hpRaw
    · rw [ite_eq_right ho]
      dsimp only [u, extractPageUnperm] at ho
      rw [ite_eq_right ho, StateTransitionSpec.clientResult_pure]
      exact ⟨rfl, hpRaw⟩
  · exact pageEffPageProg_demote_eq hvL hi hps hti hc hpRaw

/-- Exact specification of `pageToPhysBoundedProg` against `(extractPageUnperm L s.mem).toPhys`.
-/
theorem pageToPhysBoundedProg_eq {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    (Memory.spec 0).clientResult s (pageToPhysBoundedProg (L, (if side then 1 else 0, idx))) =
      (extractPageUnperm L s.mem).toPhys side idx := by
  set st := extractPagePair L s.mem
  have hpg_pos := hvL.pgB_pos
  obtain ⟨hq0, hq1⟩ := fullPages_div_bounds hvL hps hti
  have hqs : (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 3)
      else s.mem (L.hdrBase + 4)) = st.fullPages side := by
    cases side <;> rfl
  unfold pageToPhysBoundedProg PageUnpermState.toPhys PagePairState.toPhysWith
  dsimp only
  rw [clientResult_bind_pageReadScalarPairProg]
  dsimp only
  simp only [extractPagePair, Bool.false_eq_true, ↓reduceIte] at hq0 hq1
  rw [ite_eq_left hq0, ite_eq_left hq1, hqs]
  change (Memory.spec 0).clientResult s _ =
    if idx < st.fullPages side * st.pageSize then
      (extractPageUnperm L s.mem).effCleanPage (st.pageOf side (idx / st.pageSize))
          (idx % st.pageSize) * st.pageSize + idx % st.pageSize
    else st.tailPhys side (idx - st.fullPages side * st.pageSize)
  rw [hps]
  by_cases hlt : idx < st.fullPages side * L.pgB
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hpRaw : st.pageOf side (idx / L.pgB) < st.totalPages :=
      hi.valid.page_lt side (idx / L.pgB) ((Nat.div_lt_iff_lt_mul hpg_pos).mpr hlt)
    obtain ⟨heff_eq, heff_lt⟩ := pageEffPageProg_eq (uOff := idx % L.pgB) hvL hi hps hti hpRaw
    simp only [PagePairState.totalPages, extractPagePair, Bool.false_eq_true, ↓reduceIte] at heff_lt
    rw [clientResult_bind_pageReadPageOfProg (side := side),
      StateTransitionSpec.clientResult_bind,
      clientState_pageEffPageProg (hvL.hwEq ▸ hvL.hw_pos), heff_eq,
      ite_eq_left heff_lt, StateTransitionSpec.clientResult_pure]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have ht_lt : idx - st.fullPages side * L.pgB < st.tailCount side := by
      unfold PagePairState.virtLen at hidx
      rw [hps] at hidx
      omega
    exact pageTailPhysBoundedProg_eq hvL hi.valid hps hti side ht_lt

private theorem memoryCost_pageEffPageProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageEffPageProg x) s ≤ 10 := by
  rcases x with ⟨L, pRaw, uOff⟩
  unfold pageEffPageProg
  dsimp only
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine (memoryCost_bind_le (k₁ := 2) (k₂ := 7) (by simp) fun _ _ => ?_).trans (by decide)
  refine memoryCost_ite_le ?_ ?_
  · refine memoryCost_ite_le ?_ (by simp)
    exact (memoryCost_bind_le (k₁ := 2) (k₂ := 0) (memoryCost_pageReadPageOfProg_le _ _)
      fun _ _ => by simp).trans (by decide)
  · unfold pageEffPageDemoteProg
    refine memoryCost_read_bind_le fun _ _ => ?_
    refine (memoryCost_bind_le (k₁ := 2) (k₂ := 4) (by simp) fun _ _ => ?_).trans (by decide)
    refine (memoryCost_bind_le (k₁ := 2) (k₂ := 2) (by simp) fun _ _ => ?_).trans (by decide)
    refine memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le ?_ (by simp)) (by simp))
      (by simp)
    exact memoryCost_bind_le (k₁ := 2) (k₂ := 0) (memoryCost_pageReadPageOfProg_le _ _)
      fun _ _ => by simp

/-- `pageToPhysBoundedProg` issues at most `14` memory operations. -/
theorem memoryCost_pageToPhysBoundedProg_le (x : PageArenaLayout × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (pageToPhysBoundedProg x) s ≤ 14 := by
  rcases x with ⟨L, sb, idx⟩
  unfold pageToPhysBoundedProg
  dsimp only
  refine (memoryCost_bind_le (k₁ := 2) (k₂ := 12) (by simp) fun fp t₁ => ?_).trans (by decide)
  refine memoryCost_ite_le (memoryCost_ite_le (memoryCost_ite_le ?_ ?_) (by simp)) (by simp)
  · refine (memoryCost_bind_le (k₁ := 2) (k₂ := 10) (memoryCost_pageReadPageOfProg_le _ _)
      fun _ _ => ?_).trans (by decide)
    exact (memoryCost_bind_le (k₁ := 10) (k₂ := 0) (memoryCost_pageEffPageProg_le _ _)
      fun _ _ => memoryCost_ite_le (by simp) (by simp)).trans (by decide)
  · exact (memoryCost_pageTailPhysBoundedProg_le _ _).trans (by decide)

/-- `Memory.FramedTriple` specification for `pageToPhysBoundedProg` (cost `≤ 14`, read-only
`S = ∅`). -/
theorem pageToPhysBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    Memory.FramedTriple L.w s (pageToPhysBoundedProg (L, (if side then 1 else 0, idx))) 14 ∅
      fun r t => r = (extractPageUnperm L s.mem).toPhys side idx ∧ t = s :=
  framedTriple_of_rwConfined_meta hfr
    (rwConfined_pageToPhysBoundedProg (hvL.hwEq ▸ hvL.hw_pos) Set.Subset.rfl)
    (pageToPhysBoundedProg_eq hvL hi hps hti side hidx)
    (memoryCost_pageToPhysBoundedProg_le _ s)

/-- Read `(q, v)` at virtual coordinate `(sb, idx)` in `O(1)` (`RealizesBounded .exact`,
`¬ReadsWidth`). -/
@[expose] def pageReadVirtBoundedProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (L, (sb, idx)) => do
    let p ← pageToPhysBoundedProg (L, (sb, idx))
    if p < L.nCap then readPairGenProg (L.pairCfg, p) else pure (0, 0)

theorem rwConfined_pageReadVirtBoundedProg {L : PageArenaLayout} {sb idx : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageReadVirtBoundedProg (L, (sb, idx))) := by
  unfold pageReadVirtBoundedProg
  refine Memory.RWConfined.bind_same
    (rwConfined_pageToPhysBoundedProg hw (fun a ha => hR (Or.inl ha))) ?_
  rw [(rwConfined_pageToPhysBoundedProg (L := L) (sb := sb) (idx := idx) hw
    Set.Subset.rfl).clientState_eq_of_empty]
  exact Memory.RWConfined.ite (fun hp =>
    rwConfined_readPairGen hw hp (fun a ha => hR (Or.inr ha)))
    (fun _ => Memory.RWConfined.pure _)

private theorem readPairPre_of_valid {L : PageArenaLayout} {w p : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hp : p < L.nCap) :
    ReadPairPre w (L.pairCfg, p) s :=
  ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits,
    hv.hwEq ▸ item_wOffV_add_one_lt (hv.hwEq ▸ hv.hw_pos) hfr hp⟩

theorem realizesBounded_pageReadVirt :
    RealizesBounded .exact pageReadVirtBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have htp := realizesBounded_pageToPhys
  have hrp := realizesBounded_readPairGen
  realize
  all_goals
    rcases d with ⟨L, sb, idx⟩
    obtain ⟨hv, hfr⟩ := h
    dsimp only [Fits] at *
    try exact hv
    try exact hfr
  have hst_eq : (Memory.spec 0).clientState s (pageToPhysBoundedProg (L, (sb, idx))) = s :=
    (rwConfined_pageToPhysBoundedProg (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl).clientState_eq_of_empty
  rw [hst_eq]
  exact readPairPre_of_valid hv hfr ‹_›

/-- `Memory.FramedTriple` specification for `pageReadVirtBoundedProg` (cost `≤ 18`, `S = ∅`). -/
theorem pageReadVirtBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side) :
    Memory.FramedTriple L.w s (pageReadVirtBoundedProg (L, (if side then 1 else 0, idx))) 18 ∅
      fun r t => r = (extractPageUnperm L s.mem).virtAt (arenaPairAt L s.mem) side idx ∧
        t = s := by
  have htp := pageToPhysBoundedProg_framedTriple hvL hfr hi hps hti side hidx
  have hp_lt : (extractPageUnperm L s.mem).toPhys side idx < L.nCap :=
    (hi.toPhys_lt hidx).trans_le hti
  have hrp := readPairGenProg_framedTriple (cfg := L.pairCfg)
    (d := (extractPageUnperm L s.mem).toPhys side idx) (s := s)
    (item_wOffV_add_one_lt (hvL.hwEq ▸ hvL.hw_pos) hfr hp_lt)
  unfold pageReadVirtBoundedProg
  dsimp only
  refine (htp.call_eq (Set.empty_subset _) (c₂ := 4) ?_).mono (by decide) fun _ _ h => h
  rw [ite_eq_left hp_lt]
  exact hrp.mono le_rfl fun _ _ ⟨hr, ht'⟩ =>
    ⟨by simpa only [PageUnpermState.virtAt, arenaPairAt, PageArenaLayout.pairCfg] using hr, ht'⟩

/-- Write `(q, v)` at virtual coordinate `(sb, idx)` in `O(1)` (`RealizesBounded .exact`,
`¬ReadsWidth`). -/
@[expose] def pageWriteVirtBoundedProg : PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, ((sb, idx), qv)) => do
    let p ← pageToPhysBoundedProg (L, (sb, idx))
    if p < L.nCap then writePairGenProg ((L.pairCfg, p), qv) else pure ()

theorem rwConfined_pageWriteVirtBoundedProg {L : PageArenaLayout} {sb idx q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteVirtBoundedProg (L, ((sb, idx), (q, v)))) := by
  unfold pageWriteVirtBoundedProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_pageToPhysBoundedProg hw (fun a ha => hR (Or.inl ha))).mono
      Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [(rwConfined_pageToPhysBoundedProg (L := L) (sb := sb) (idx := idx) hw
    Set.Subset.rfl).clientState_eq_of_empty]
  exact Memory.RWConfined.ite (fun hp =>
    rwConfined_writePairGen hw hp (fun a ha => hR (Or.inr ha)) hW)
    (fun _ => Memory.RWConfined.pure _)

theorem realizesBounded_pageWriteVirt :
    RealizesBounded .exact pageWriteVirtBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have htp := realizesBounded_pageToPhys
  have hwp := realizesBounded_writePairGen
  realize
  all_goals
    rcases d with ⟨L, ⟨sb, idx⟩, ⟨q, v⟩⟩
    obtain ⟨hv, hfr⟩ := h
    dsimp only [Fits] at *
    try exact hv
    try exact hfr
  have hst_eq : (Memory.spec 0).clientState s (pageToPhysBoundedProg (L, (sb, idx))) = s :=
    (rwConfined_pageToPhysBoundedProg (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl).clientState_eq_of_empty
  rw [hst_eq]
  exact readPairPre_of_valid hv hfr ‹_›

/-- `Memory.FramedTriple` specification for `pageWriteVirtBoundedProg` (cost `≤ 22`, modifies
at most `L.itemSet`, preserves `extractPageUnperm` and `Memory.WellFormed`). -/
theorem pageWriteVirtBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) {idx q v : ℕ} (hidx : idx < (extractPagePair L s.mem).virtLen side)
    (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    Memory.FramedTriple L.w s
      (pageWriteVirtBoundedProg (L, ((if side then 1 else 0, idx), (q, v)))) 22 L.itemSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = extractPageUnperm L s.mem ∧
        ∀ (s₂ : Bool) (idx₂ : ℕ), idx₂ < (extractPagePair L s.mem).virtLen s₂ →
          (extractPageUnperm L t.mem).virtAt (arenaPairAt L t.mem) s₂ idx₂ =
            if s₂ = side ∧ idx₂ = idx then (q, v)
            else (extractPageUnperm L s.mem).virtAt (arenaPairAt L s.mem) s₂ idx₂ := by
  have hw : 0 < L.w := hvL.hwEq ▸ hvL.hw_pos
  have htp := pageToPhysBoundedProg_framedTriple hvL hfr hi hps hti side hidx
  have hp_lt : (extractPageUnperm L s.mem).toPhys side idx < L.nCap :=
    (hi.toPhys_lt hidx).trans_le hti
  have hwp := writePairGenProg_framedTriple (cfg := L.pairCfg) (n := L.nCap)
    (d := (extractPageUnperm L s.mem).toPhys side idx) (q := q) (v := v)
    hwf hvL.hqBits hvL.hvBits hp_lt (item_wOffV_add_one_lt hw hfr hp_lt)
  unfold pageWriteVirtBoundedProg
  dsimp only
  refine (htp.call_eq (Set.empty_subset _) (c₂ := 8) ?_).mono (by decide) fun _ _ h => h
  rw [ite_eq_left hp_lt]
  refine hwp.mono le_rfl fun _ t ⟨hr, ht'⟩ => ?_
  have hu : extractPageUnperm L t.mem = extractPageUnperm L s.mem :=
    extractPageUnperm_congr hw fun a ha => by
      rw [ht']
      exact writePair_outside hw hp_lt s.mem fun hm => hvL.mem_item_not_meta hm ha
  refine ⟨hr, ht' ▸ wellFormed_writePair (cfg := L.pairCfg) hwf hvL.hqBits hvL.hvBits,
    by rw [ht'], hu, fun s₂ idx₂ hidx₂ => ?_⟩
  rw [hu, ht']
  by_cases heq : s₂ = side ∧ idx₂ = idx
  · obtain ⟨rfl, rfl⟩ := heq
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact Prod.ext (pairQuotAt_writePair_self hw s.mem hq) (pairValAt_writePair_self s.mem hv_lt)
  · rw [ite_eq_right heq]
    have hp_ne : (extractPageUnperm L s.mem).toPhys s₂ idx₂ ≠
        (extractPageUnperm L s.mem).toPhys side idx := fun hp => heq (hi.toPhys_inj hidx₂ hidx hp)
    exact Prod.ext (pairQuotAt_writePair_of_ne hw s.mem hp_ne)
      (pairValAt_writePair_of_ne hw s.mem hp_ne)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
