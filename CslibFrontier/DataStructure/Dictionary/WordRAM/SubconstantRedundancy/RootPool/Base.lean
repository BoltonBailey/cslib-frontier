/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Opposite-Ends Slab/Tail Root Value Pool: Layout and Point Operations

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, corresponding up to a `V`-independent constant factor in directory
overhead — reverse owner pointers, per-root slab counts, and `< 2 * K` tail capacity absorbed into
`O(R)` downstream — to `BitBudget.lean`'s `allRootTablesBits` and `rootPoolDirBits` accounting).
Compiles the layout descriptor (`RootPoolEnv`), representation
invariant (`RootPoolRep`), directory and slot accessors (`readDirFieldGenProg`,
`writeDirFieldGenProg`, `readPoolSlotGenProg`, `writePoolSlotGenProg`), and `O(1)` worst-case point
read/write operations (`poolReadValGenProg`, `poolWriteValGenProg`) of the shared opposite-ends
slab/tail root value pool into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified
with `Memory.FramedTriple` (`cost ≤ 8`) and `Realizes .exact`.

Full-slab promotion, tail append/remove, and amortized pop-back with slab demotion are deferred to
subsequent `RootPool` layers.

## Main definitions

* `RootPoolEnv`, `encRootPoolEnv`, `maxRootSlabs`, `maxPoolSlabs`, `tailDirCap`,
  `dirSUsedIdx`, `dirTUsedIdx`, `dirSlabCntOff`, `dirRootSlabOff`, `dirSlabOwnerRootOff`,
  `dirSlabOwnerOrdOff`, `dirRootTailPosOff`, `dirTailOwnerRootOff`, `dirTailOwnerOrdOff`,
  `poolDirFields`, `poolDirBits`, `poolValBits`, `dirSlabCntIdx`, `dirRootSlabIdx`,
  `dirSlabOwnerRootIdx`, `dirSlabOwnerOrdIdx`, `dirRootTailPosIdx`, `dirTailOwnerRootIdx`,
  `dirTailOwnerOrdIdx`, `readDirField`, `readPoolSlot`: `10`-word environment, directory/slot
  layout offsets, and pure bitstream readers.
* `RootPoolEnvValid`, `RootPoolRep`: static validity invariant and opposite-ends slab/tail
  bijection invariant.
* `readDirFieldGenProg`, `ReadDirFieldPre`, `writeDirFieldGenProg`, `WriteDirFieldPre`,
  `readPoolSlotGenProg`, `ReadPoolSlotPre`, `writePoolSlotGenProg`, `WritePoolSlotPre`:
  parameter-free directory and physical-slot Word-RAM primitives.
* `poolSlotOf`, `poolReadValGenProg`, `PoolPointPre`, `poolWriteValGenProg`, `PoolWriteValPre`:
  logical `(u₁, idx)` physical-slot resolver and `O(1)` worst-case value read/update programs.

## Main results

* `RootPoolRep.congr`, `poolSlotOf_spec`: bitstream-slice congruence and slot-resolution injectivity
  for `RootPoolRep`.
* `RootPoolRep.slabCnt_lt_maxRootSlabs`, `RootPoolRep.sUsed_lt_maxPoolSlabs`: derived per-root and
  global active slab-count bounds under `RootPoolRep`.
* `rootPool_coord_fit`, `dirRootTailPosIdx_inj`, `rootPool_dirFields_lt_pow`, `rootPool_two_lt_pow`,
  `slab_caps_eq`, `dir_slabCnt_lt_rtOff`, `dir_slabCnt_lt_poolDirFields`,
  `dirRootSlabIdx_lt_slabOwnerRootOff`, `dirRootSlabIdx_lt_poolDirFields`,
  `dirRootTailPosIdx_lt_tailOwnerRootOff`, `dirRootTailPosIdx_lt_poolDirFields`,
  `poolLocate_aux_bounds`: word-encoding, tail-directory injectivity, slab-capacity unfolding, and
  directory-field bounds for `RootPoolEnv` / `RootPoolEnvValid`.
* `readDirField_framedTriple`, `realizes_readDirFieldGen`, `writeDirField_framedTriple`,
  `realizes_writeDirFieldGen`, `readPoolSlot_framedTriple`, `realizes_readPoolSlotGen`,
  `clientState_readPoolSlotGenProg`, `clientResult_readPoolSlotGenProg`,
  `writePoolSlot_framedTriple`, `realizes_writePoolSlotGen`: `Memory.FramedTriple`,
  `Realizes .exact`, and pure-run certificates for directory and physical-slot primitives.
* `poolReadVal_framedTriple`, `realizes_poolReadValGen`, `poolWriteVal_framedTriple`,
  `realizes_poolWriteValGen`: `Memory.FramedTriple` and `Realizes .exact` certificates for `O(1)`
  worst-case pool point lookups and in-place updates.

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

/-! ## Section 1: `RootPoolEnv`, Layout Offsets, and `RootPoolRep` -/

/-- Runtime environment for the shared opposite-ends slab/tail root value pool (`poolCap` slots of
width `valBits = ⌈log₂ V⌉`, with `0` extra `valBits` slots). -/
structure RootPoolEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the `V`-independent uniform `ptrBits`-field directory. -/
  dirBitOff : ℕ
  /-- Starting bit offset of the `poolCap * valBits`-bit shared value array. -/
  valPoolBitOff : ℕ
  /-- Number of level-1 roots `N_1`. -/
  numRoots : ℕ
  /-- Per-root capacity upper bound `m_1 = P.tableCap 1`. -/
  tableCap1 : ℕ
  /-- Shared value-pool capacity `C_pool = P.rootValPoolCap`. -/
  poolCap : ℕ
  /-- Slab size `K ≥ 1`. -/
  slabSize : ℕ
  /-- Bit width `ptrBits` of every directory entry. -/
  ptrBits : ℕ
  /-- Bit width `valBits` of every physical value slot (`V ≤ 2 ^ valBits`). -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `RootPoolEnv`. -/
word_enc_structure encRootPoolEnv : RootPoolEnv where
  w : wordWords, streamBase : wordWords, dirBitOff : wordWords, valPoolBitOff : wordWords,
  numRoots : wordWords, tableCap1 : wordWords, poolCap : wordWords, slabSize : wordWords,
  ptrBits : wordWords, valBits : wordWords

instance : WordEncoding RootPoolEnv := ⟨10, encRootPoolEnv⟩

/-- Maximum slabs owned by a single root (`⌊tableCap1 / max slabSize 1⌋ + 1`). -/
@[expose] def maxRootSlabs (e : RootPoolEnv) : ℕ :=
  e.tableCap1 / max e.slabSize 1 + 1

/-- Maximum slabs across the shared pool (`⌊poolCap / max slabSize 1⌋ + 1`). -/
@[expose] def maxPoolSlabs (e : RootPoolEnv) : ℕ :=
  e.poolCap / max e.slabSize 1 + 1

/-- Maximum global tail entries (`2 * numRoots * slabSize + 2`), covering `< 2 * K` tail
entries per root plus transient push headroom. -/
@[expose] def tailDirCap (e : RootPoolEnv) : ℕ :=
  2 * e.numRoots * e.slabSize + 2

/-- Directory field index storing the active full-slab count `sUsed`. -/
@[expose] def dirSUsedIdx : ℕ := 0

/-- Directory field index storing the active tail-slot count `tUsed`. -/
@[expose] def dirTUsedIdx : ℕ := 1

/-- Base directory field index of per-root slab counts `q_b`. -/
@[expose] def dirSlabCntOff : ℕ := 2

/-- Base directory field index of per-root slab pointers `rootSlab b j`. -/
@[expose] def dirRootSlabOff (e : RootPoolEnv) : ℕ := 2 + e.numRoots

/-- Base directory field index of slab-to-root owner pointers `slabOwnerRoot s`. -/
@[expose] def dirSlabOwnerRootOff (e : RootPoolEnv) : ℕ :=
  dirRootSlabOff e + e.numRoots * maxRootSlabs e

/-- Base directory field index of slab-to-ordinal owner pointers `slabOwnerOrd s`. -/
@[expose] def dirSlabOwnerOrdOff (e : RootPoolEnv) : ℕ :=
  dirSlabOwnerRootOff e + maxPoolSlabs e

/-- Base directory field index of per-root tail position pointers `rootTailPos b ord`. -/
@[expose] def dirRootTailPosOff (e : RootPoolEnv) : ℕ :=
  dirSlabOwnerOrdOff e + maxPoolSlabs e

/-- Base directory field index of tail-to-root owner pointers `tailOwnerRoot t`. -/
@[expose] def dirTailOwnerRootOff (e : RootPoolEnv) : ℕ :=
  dirRootTailPosOff e + e.numRoots * (2 * e.slabSize)

/-- Base directory field index of tail-to-ordinal owner pointers `tailOwnerOrd t`. -/
@[expose] def dirTailOwnerOrdOff (e : RootPoolEnv) : ℕ :=
  dirTailOwnerRootOff e + tailDirCap e

/-- Total number of `ptrBits`-wide fields in the shared root-pool directory. -/
@[expose] def poolDirFields (e : RootPoolEnv) : ℕ :=
  dirTailOwnerOrdOff e + tailDirCap e

/-- Total bit width of the shared root-pool directory. -/
@[expose] def poolDirBits (e : RootPoolEnv) : ℕ :=
  poolDirFields e * e.ptrBits

/-- Total bit width of the shared root value array. -/
@[expose] def poolValBits (e : RootPoolEnv) : ℕ :=
  e.poolCap * e.valBits

/-- Directory field index of `q_b` (number of full slabs owned by root `u₁`). -/
@[expose] def dirSlabCntIdx (u₁ : ℕ) : ℕ :=
  dirSlabCntOff + u₁

/-- Directory field index of `rootSlab u₁ j`. -/
@[expose] def dirRootSlabIdx (e : RootPoolEnv) (u₁ j : ℕ) : ℕ :=
  dirRootSlabOff e + u₁ * maxRootSlabs e + j

/-- Directory field index of `slabOwnerRoot s`. -/
@[expose] def dirSlabOwnerRootIdx (e : RootPoolEnv) (s : ℕ) : ℕ :=
  dirSlabOwnerRootOff e + s

/-- Directory field index of `slabOwnerOrd s`. -/
@[expose] def dirSlabOwnerOrdIdx (e : RootPoolEnv) (s : ℕ) : ℕ :=
  dirSlabOwnerOrdOff e + s

/-- Directory field index of `rootTailPos u₁ ord`. -/
@[expose] def dirRootTailPosIdx (e : RootPoolEnv) (u₁ ord : ℕ) : ℕ :=
  dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord

/-- Directory field index of `tailOwnerRoot t`. -/
@[expose] def dirTailOwnerRootIdx (e : RootPoolEnv) (t : ℕ) : ℕ :=
  dirTailOwnerRootOff e + t

/-- Directory field index of `tailOwnerOrd t`. -/
@[expose] def dirTailOwnerOrdIdx (e : RootPoolEnv) (t : ℕ) : ℕ :=
  dirTailOwnerOrdOff e + t

attribute [wram_arith] tailDirCap poolDirFields poolDirBits poolValBits dirTailOwnerOrdOff
  dirTailOwnerRootOff dirRootTailPosOff dirSlabOwnerOrdOff dirSlabOwnerRootOff dirRootSlabOff
  dirSUsedIdx dirTUsedIdx dirSlabCntIdx dirSlabCntOff dirRootSlabIdx dirRootTailPosIdx
  dirSlabOwnerRootIdx dirSlabOwnerOrdIdx dirTailOwnerRootIdx dirTailOwnerOrdIdx

/-- Pure read of directory field `idx` (`ptrBits` bits). -/
@[expose] def readDirField (e : RootPoolEnv) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.dirBitOff + idx * e.ptrBits) e.ptrBits e.w mem

/-- Pure read of physical value slot `p` (`valBits` bits). -/
@[expose] def readPoolSlot (e : RootPoolEnv) (mem : ℕ → ℕ) (p : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.valPoolBitOff + p * e.valBits) e.valBits e.w mem

/-- Static layout, bit-width, and bitstream-placement validity for `RootPoolEnv` inside a
`totalBits`-bit bitstream with `totalBits ≤ 2 ^ w`. -/
structure RootPoolEnvValid (w totalBits V : ℕ) (e : RootPoolEnv) : Prop where
  /-- Machine word width matches `w`. -/
  hw : e.w = w
  /-- Slab capacity is positive. -/
  hslab : 1 ≤ e.slabSize
  /-- Directory entry width is positive. -/
  hptr_pos : 1 ≤ e.ptrBits
  /-- Directory entries fit within a machine word. -/
  hptr_w : e.ptrBits ≤ w
  /-- Value universe `V` fits inside `e.valBits`-bit slots. -/
  hV_vb : V ≤ 2 ^ e.valBits
  /-- Value slots fit within a machine word. -/
  hval_w : e.valBits ≤ w
  /-- Directory precedes the value array without overlap. -/
  hdir_val : e.dirBitOff + poolDirBits e ≤ e.valPoolBitOff
  /-- Starting offset of `valPoolBitOff` lies inside `totalBits` (even when `valBits = 0`). -/
  hval_pos : e.valPoolBitOff < totalBits
  /-- Value array fits inside `[0, totalBits]`. -/
  hval_tot : e.valPoolBitOff + poolValBits e ≤ totalBits
  /-- All bit offsets inside `totalBits` fit in `w`-bit registers. -/
  htotal_pow : totalBits ≤ 2 ^ w

/-- Total directory fields fit strictly in a machine word (`poolDirFields e < 2 ^ w`). -/
theorem rootPool_dirFields_lt_pow {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : poolDirFields e < 2 ^ w :=
  (Nat.le_mul_of_pos_right _ hv.hptr_pos).trans_lt <|
    ((Nat.le_add_left _ _).trans hv.hdir_val).trans_lt (hv.hval_pos.trans_le hv.htotal_pow)

/-- Extracting coordinate `k : Fin 10` from a word-encoded `(e, rest)` pair yields a word
fitting in `w` bits. -/
theorem rootPool_coord_fit {w : ℕ} {β : Type} [WordEncoding β] {e : RootPoolEnv}
    {rest : β} (hwords : ∀ i, Fits w (WordEncoding.encode (e, rest) i)) (k : Fin 10) :
    encRootPoolEnv e k < 2 ^ w :=
  appendWords_castAdd encRootPoolEnv (WordEncoding.encode (α := β)) (e, rest) k ▸
    hwords (Fin.castAdd (WordEncoding.width β) k)

/-- Extracting coordinate `k : Fin 10` from a left-nested word-encoded `((e, r1), r2)` pair
yields a word fitting in `w` bits. -/
theorem rootPool_coord_fit_left {w : ℕ} {β γ : Type} [WordEncoding β] [WordEncoding γ]
    {e : RootPoolEnv} {r1 : β} {r2 : γ}
    (hwords : ∀ i, Fits w (WordEncoding.encode ((e, r1), r2) i)) (k : Fin 10) :
    encRootPoolEnv e k < 2 ^ w :=
  rootPool_coord_fit (fun i =>
    appendWords_castAdd (WordEncoding.encode (α := RootPoolEnv × β))
      (WordEncoding.encode (α := γ)) ((e, r1), r2) i ▸
      hwords (Fin.castAdd (WordEncoding.width γ) i)) k

/-- Injectivity of `dirRootTailPosIdx e u ord` in `(u, ord)` when `ord < 2 * e.slabSize`. -/
theorem dirRootTailPosIdx_inj {e : RootPoolEnv} {u₁ o₁ u₂ o₂ : ℕ}
    (ho₁ : o₁ < 2 * e.slabSize) (ho₂ : o₂ < 2 * e.slabSize)
    (heq : dirRootTailPosIdx e u₁ o₁ = dirRootTailPosIdx e u₂ o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
  have : u₁ * (2 * e.slabSize) + o₁ = u₂ * (2 * e.slabSize) + o₂ := by wram_omega
  rcases Cslib.Tactic.StrideOmega.mul_trichotomy u₁ u₂ (2 * e.slabSize) with
    ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> omega

/-- Every valid `RootPoolEnv` has `poolDirFields e ≥ 8` (`2 + 2 * 1 + 2 * 2`), so `2 < 2 ^ w`. -/
theorem rootPool_two_lt_pow {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : 2 < 2 ^ w := by
  wram_omega [rootPool_dirFields_lt_pow hv]

/-- For `u < e.numRoots`, `dirSlabCntIdx u` is distinct from `dirTUsedIdx` and lies below
`dirRootTailPosOff e`. -/
theorem dir_slabCnt_lt_rtOff {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSlabCntIdx u ≠ dirTUsedIdx ∧ dirSlabCntIdx u < dirRootTailPosOff e := by
  wram_omega

/-- For `u < e.numRoots`, `dirSlabCntIdx u < poolDirFields e`. -/
theorem dir_slabCnt_lt_poolDirFields {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSlabCntIdx u < poolDirFields e := by
  wram_omega

/-- For `u < e.numRoots` and `j < maxRootSlabs e`, `dirRootSlabIdx e u j` lies strictly below the
slab-owner region `dirSlabOwnerRootOff e`. -/
theorem dirRootSlabIdx_lt_slabOwnerRootOff {e : RootPoolEnv} {u j : ℕ} (hu : u < e.numRoots)
    (hj : j < maxRootSlabs e) : dirRootSlabIdx e u j < dirSlabOwnerRootOff e := by
  wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := maxRootSlabs e) hu]

/-- For `u < e.numRoots` and `j < maxRootSlabs e`, `dirRootSlabIdx e u j < poolDirFields e`. -/
theorem dirRootSlabIdx_lt_poolDirFields {e : RootPoolEnv} {u j : ℕ} (hu : u < e.numRoots)
    (hj : j < maxRootSlabs e) : dirRootSlabIdx e u j < poolDirFields e := by
  wram_omega [dirRootSlabIdx_lt_slabOwnerRootOff hu hj]

/-- For `u < e.numRoots` and `ord < 2 * e.slabSize`, `dirRootTailPosIdx e u ord` lies strictly
below the tail-owner region `dirTailOwnerRootOff e`. -/
theorem dirRootTailPosIdx_lt_tailOwnerRootOff {e : RootPoolEnv} {u ord : ℕ} (hu : u < e.numRoots)
    (hord : ord < 2 * e.slabSize) : dirRootTailPosIdx e u ord < dirTailOwnerRootOff e := by
  wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 * e.slabSize) hu]

/-- For `u < e.numRoots` and `ord < 2 * e.slabSize`,
`dirRootTailPosIdx e u ord < poolDirFields e`. -/
theorem dirRootTailPosIdx_lt_poolDirFields {e : RootPoolEnv} {u ord : ℕ} (hu : u < e.numRoots)
    (hord : ord < 2 * e.slabSize) : dirRootTailPosIdx e u ord < poolDirFields e := by
  wram_omega [dirRootTailPosIdx_lt_tailOwnerRootOff hu hord]

private theorem rootPool_w_pos {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : 0 < w :=
  lt_of_lt_of_le hv.hptr_pos hv.hptr_w

private theorem rootPool_dir_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) {idx : ℕ} (hidx : idx < poolDirFields e) :
    e.dirBitOff + idx * e.ptrBits < totalBits ∧
    e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.dirBitOff + poolDirBits e ∧
    e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.valPoolBitOff :=
  have hdir : e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.dirBitOff + poolDirBits e :=
    Nat.add_assoc e.dirBitOff _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hidx) e.dirBitOff
  have hend := hdir.trans hv.hdir_val
  ⟨((Nat.lt_add_of_pos_right hv.hptr_pos).trans_le hend).trans hv.hval_pos, hdir, hend⟩

private theorem rootPool_slot_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) {p : ℕ} (hp : p < e.poolCap) :
    e.valPoolBitOff + p * e.valBits < totalBits ∧
    e.valPoolBitOff + p * e.valBits + e.valBits ≤ e.valPoolBitOff + poolValBits e :=
  have hend : e.valPoolBitOff + p * e.valBits + e.valBits ≤ e.valPoolBitOff + poolValBits e :=
    Nat.add_assoc e.valPoolBitOff _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hp) e.valPoolBitOff
  ⟨(Nat.eq_zero_or_pos e.valBits).elim
      (fun hv0 => by simpa only [hv0, Nat.mul_zero, Nat.add_zero] using hv.hval_pos)
      (fun hvpos => (Nat.lt_add_of_pos_right hvpos).trans_le (hend.trans hv.hval_tot)),
    hend⟩

/-- Representation invariant of the opposite-ends slab/tail shared root value pool for per-root
active item counts `counts : ℕ → ℕ` and logical value arrays `vals : ℕ → ℕ → ℕ`. -/
structure RootPoolRep (V : ℕ) (e : RootPoolEnv) (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Total live slots across all roots fits in `e.poolCap`. -/
  sum_le : (∑ u₁ ∈ range e.numRoots, counts u₁) ≤ e.poolCap
  /-- Total allocated slab slots plus tail slots equals the sum of active counts. -/
  st_eq : readDirField e mem dirSUsedIdx * e.slabSize + readDirField e mem dirTUsedIdx =
    ∑ u₁ ∈ range e.numRoots, counts u₁
  /-- Per-root capacity, slab lower bound, tail `< 2 * K` bound, and value universe bound. -/
  root_bounds : ∀ u₁ < e.numRoots,
    counts u₁ ≤ e.tableCap1 ∧
    readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ≤ counts u₁ ∧
    counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize ∧
    (∀ idx < counts u₁, vals u₁ idx < V)
  /-- Forward bijection on allocated slabs `[0, sUsed)`: root slabs map to distinct physical
  slabs matching `vals`. -/
  slab_fwd : ∀ u₁ < e.numRoots, ∀ j < readDirField e mem (dirSlabCntIdx u₁),
    let s := readDirField e mem (dirRootSlabIdx e u₁ j)
    s < readDirField e mem dirSUsedIdx ∧
    readDirField e mem (dirSlabOwnerRootIdx e s) = u₁ ∧
    readDirField e mem (dirSlabOwnerOrdIdx e s) = j ∧
    ∀ off < e.slabSize,
      readPoolSlot e mem (s * e.slabSize + off) = vals u₁ (j * e.slabSize + off)
  /-- Backward bijection from physical slabs `[0, sUsed)` to owning `(u₁, j)`. -/
  slab_bwd : ∀ s < readDirField e mem dirSUsedIdx,
    let u₁ := readDirField e mem (dirSlabOwnerRootIdx e s)
    let j := readDirField e mem (dirSlabOwnerOrdIdx e s)
    u₁ < e.numRoots ∧ j < readDirField e mem (dirSlabCntIdx u₁) ∧
    readDirField e mem (dirRootSlabIdx e u₁ j) = s
  /-- Forward bijection on allocated tail slots `[0, tUsed)` stored downward from `poolCap - 1`. -/
  tail_fwd : ∀ u₁ < e.numRoots,
    ∀ ord < counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize,
    let t := readDirField e mem (dirRootTailPosIdx e u₁ ord)
    t < readDirField e mem dirTUsedIdx ∧
    readDirField e mem (dirTailOwnerRootIdx e t) = u₁ ∧
    readDirField e mem (dirTailOwnerOrdIdx e t) = ord ∧
    readPoolSlot e mem (e.poolCap - 1 - t) =
      vals u₁ (readDirField e mem (dirSlabCntIdx u₁) * e.slabSize + ord)
  /-- Backward bijection from tail slots `[0, tUsed)` to owning `(u₁, ord)`. -/
  tail_bwd : ∀ t < readDirField e mem dirTUsedIdx,
    let u₁ := readDirField e mem (dirTailOwnerRootIdx e t)
    let ord := readDirField e mem (dirTailOwnerOrdIdx e t)
    u₁ < e.numRoots ∧
    ord < counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ∧
    readDirField e mem (dirRootTailPosIdx e u₁ ord) = t

private theorem rootPool_tUsed_le {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem) :
    readDirField e mem dirTUsedIdx ≤ 2 * e.numRoots * e.slabSize := by
  have hcard := Fintype.card_le_of_injective
    (fun t : Fin (readDirField e mem dirTUsedIdx) =>
      let h := hrep.tail_bwd t.val t.isLt
      ((⟨_, h.1⟩, ⟨_, h.2.1.trans (hrep.root_bounds _ h.1).2.2.1⟩) :
        Fin e.numRoots × Fin (2 * e.slabSize)))
    fun t₁ t₂ heq => Fin.ext <| by
      dsimp only at heq
      obtain ⟨hr, ho⟩ := Prod.mk.inj heq
      rw [← (hrep.tail_bwd t₁.val t₁.isLt).2.2, ← (hrep.tail_bwd t₂.val t₂.isLt).2.2,
        Fin.mk.inj hr, Fin.mk.inj ho]
  simpa only [Fintype.card_fin, Fintype.card_prod, ← Nat.mul_assoc,
    Nat.mul_comm e.numRoots 2] using hcard

/-- Bound `x < B / max K 1 + 1` from `x ≤ q`, `1 ≤ K`, and `q * K ≤ B`. -/
theorem lt_div_max_succ {x q K B : ℕ} (hx : x ≤ q) (hK : 1 ≤ K) (hB : q * K ≤ B) :
    x < B / max K 1 + 1 :=
  (max_eq_left hK).symm ▸ Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hK).mpr ((Nat.mul_le_mul_right K hx).trans hB))

/-- Expanded arithmetic forms of `maxRootSlabs e` and `maxPoolSlabs e` when `1 ≤ e.slabSize`. -/
theorem slab_caps_eq {e : RootPoolEnv} (hK : 1 ≤ e.slabSize) :
    e.tableCap1 / e.slabSize + 1 = maxRootSlabs e ∧
    e.poolCap / e.slabSize + 1 = maxPoolSlabs e :=
  ⟨congrArg (fun k => e.tableCap1 / k + 1) (max_eq_left hK).symm,
    congrArg (fun k => e.poolCap / k + 1) (max_eq_left hK).symm⟩

/-- Under `RootPoolRep`, each valid root's slab count lies strictly below `maxRootSlabs e`. -/
theorem RootPoolRep.slabCnt_lt_maxRootSlabs {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    {u₁ : ℕ} (hu : u₁ < e.numRoots) :
    readDirField e mem (dirSlabCntIdx u₁) < maxRootSlabs e :=
  have ⟨hc, hqK, h2K, _⟩ := hrep.root_bounds u₁ hu
  lt_div_max_succ le_rfl (by omega) (hqK.trans hc)

/-- Under `RootPoolRep`, the active physical slab count `sUsed` lies strictly below
`maxPoolSlabs e`. -/
theorem RootPoolRep.sUsed_lt_maxPoolSlabs {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem) :
    readDirField e mem dirSUsedIdx < maxPoolSlabs e :=
  (Nat.eq_zero_or_pos (readDirField e mem dirSUsedIdx)).elim
    (fun h0 => h0.symm ▸ Nat.succ_pos _) fun hpos =>
    have ⟨_, _, h2K, _⟩ := hrep.root_bounds _ (hrep.slab_bwd 0 hpos).1
    lt_div_max_succ le_rfl (by omega)
      ((Nat.le_add_right _ _).trans (hrep.st_eq.trans_le hrep.sum_le))

private theorem rootPoolRep_of_dir_congr {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals vals' : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    (hdir : ∀ idx < poolDirFields e, readDirField e mem' idx = readDirField e mem idx)
    (hV : ∀ u₁ < e.numRoots, ∀ idx < counts u₁, vals' u₁ idx < V)
    (hslab : ∀ u₁ < e.numRoots, ∀ j < readDirField e mem (dirSlabCntIdx u₁), ∀ off < e.slabSize,
      readPoolSlot e mem' (readDirField e mem (dirRootSlabIdx e u₁ j) * e.slabSize + off) =
        vals' u₁ (j * e.slabSize + off))
    (htail : ∀ u₁ < e.numRoots,
      ∀ ord < counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize,
      readPoolSlot e mem' (e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u₁ ord)) =
        vals' u₁ (readDirField e mem (dirSlabCntIdx u₁) * e.slabSize + ord)) :
    RootPoolRep V e counts vals' mem' := by
  have htu := rootPool_tUsed_le hrep
  have hd0 := hdir dirSUsedIdx (by wram_omega)
  have hd1 := hdir dirTUsedIdx (by wram_omega)
  have hq {u₁} (hu : u₁ < e.numRoots) := hdir _ (dir_slabCnt_lt_poolDirFields hu)
  have hrslab {u₁ j} (hu : u₁ < e.numRoots) (hj : j < readDirField e mem (dirSlabCntIdx u₁)) :=
    hdir _ (dirRootSlabIdx_lt_poolDirFields hu (hj.trans (hrep.slabCnt_lt_maxRootSlabs hu)))
  have hsor {s} (hs : s < readDirField e mem dirSUsedIdx) :=
    hdir (dirSlabOwnerRootIdx e s) (by wram_omega [hrep.sUsed_lt_maxPoolSlabs])
  have hsoo {s} (hs : s < readDirField e mem dirSUsedIdx) :=
    hdir (dirSlabOwnerOrdIdx e s) (by wram_omega [hrep.sUsed_lt_maxPoolSlabs])
  have hrtail {u₁ ord} (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize) :=
    hdir _ (dirRootTailPosIdx_lt_poolDirFields hu hord)
  have htor {t} (ht : t < readDirField e mem dirTUsedIdx) :=
    hdir (dirTailOwnerRootIdx e t) (by wram_omega [htu])
  have htoo {t} (ht : t < readDirField e mem dirTUsedIdx) :=
    hdir (dirTailOwnerOrdIdx e t) (by wram_omega [htu])
  refine ⟨hrep.sum_le, hd0.symm ▸ hd1.symm ▸ hrep.st_eq, fun u₁ hu => ?_, fun u₁ hu j hj => ?_,
    fun s hs => ?_, fun u₁ hu ord hord => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, _⟩ := hrep.root_bounds u₁ hu
    exact (hq hu).symm ▸ ⟨h1, h2, h3, hV u₁ hu⟩
  · rw [hq hu] at hj
    obtain ⟨hs, hsr, hso, _⟩ := hrep.slab_fwd u₁ hu j hj
    simpa only [hrslab hu hj, hd0, hsor hs, hsoo hs] using ⟨hs, hsr, hso, hslab u₁ hu j hj⟩
  · rw [hd0] at hs
    obtain ⟨hu, hj, heq⟩ := hrep.slab_bwd s hs
    simpa only [hsor hs, hsoo hs, hq hu, hrslab hu hj] using ⟨hu, hj, heq⟩
  · rw [hq hu] at hord ⊢
    obtain ⟨ht, htr, hto, _⟩ := hrep.tail_fwd u₁ hu ord hord
    simpa only [hrtail hu (hord.trans (hrep.root_bounds u₁ hu).2.2.1), hd1, htor ht, htoo ht]
      using ⟨ht, htr, hto, htail u₁ hu ord hord⟩
  · rw [hd1] at ht
    obtain ⟨hu, hord, heq⟩ := hrep.tail_bwd t ht
    simpa only [htor ht, htoo ht, hq hu, hrtail hu (hord.trans (hrep.root_bounds _ hu).2.2.1)]
      using ⟨hu, hord, heq⟩

/-- Bitstream-slice congruence for `RootPoolRep`. -/
theorem RootPoolRep.congr {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    (hdir : ∀ idx < poolDirFields e, readDirField e mem' idx = readDirField e mem idx)
    (hval : ∀ p < e.poolCap, readPoolSlot e mem' p = readPoolSlot e mem p) :
    RootPoolRep V e counts vals mem' :=
  have hst := hrep.st_eq.trans_le hrep.sum_le
  rootPoolRep_of_dir_congr hrep hdir (fun u₁ hu => (hrep.root_bounds u₁ hu).2.2.2)
    (fun u₁ hu j hj off hoff =>
      have ⟨hs, _, _, hv⟩ := hrep.slab_fwd u₁ hu j hj
      (hval _ ((Nat.add_lt_add_left hoff _).trans_le
        ((Cslib.Tactic.StrideOmega.mul_add_le_of_lt hs).trans
          ((Nat.le_add_right _ _).trans hst)))).trans (hv off hoff))
    (fun u₁ hu ord hord =>
      have ⟨ht, _, _, hv⟩ := hrep.tail_fwd u₁ hu ord hord
      (hval _ (by omega)).trans hv)

/-! ## Section 2: Directory and Physical-Slot Primitives -/

/-- Parameter-free `Memory.Prog` reading directory field `idx` (`ptrBits` bits). -/
def readDirFieldGenProg : RootPoolEnv × ℕ → Memory.Prog ℕ
  | (e, idx) => do
    let bitPos ← pure (e.dirBitOff + idx * e.ptrBits)
    readBitsAtGenProg ⟨e.streamBase, bitPos, e.ptrBits, e.w⟩

/-- Admissibility domain for `readDirFieldGenProg`. -/
@[expose] def ReadDirFieldPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ idx < poolDirFields e

/-- `Memory.FramedTriple` specification for `readDirFieldGenProg`. -/
theorem readDirField_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {idx : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hidx : idx < poolDirFields e) :
    Memory.FramedTriple w s (readDirFieldGenProg (e, idx)) 2 ∅ fun r t =>
      r = readDirField e s.mem idx ∧ t = s := by
  dsimp only [readDirFieldGenProg, readDirField]
  rw [hv.hw, pure_bind]
  exact readBitsAtGenProg_framedTriple rfl (rootPool_w_pos hv)
    (rootPool_dir_bounds hv hidx).1 hfr

/-- Uniform parameter-free `Realizes .exact` certificate for `readDirFieldGenProg`. -/
theorem realizes_readDirFieldGen :
    Realizes .exact readDirFieldGenProg WordEncoding.encode WordEncoding.encode
      ReadDirFieldPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, idx⟩
    obtain ⟨totalBits, _, hv, hfr, hidx⟩ := h
    have hlt := (rootPool_dir_bounds hv hidx).1
    first
    | exact hlt.trans_le hv.htotal_pow
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hptr_w, hlt, hfr⟩

/-- `readDirFieldGenProg` leaves the memory state unchanged. -/
theorem clientState_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readDirFieldGenProg (e, idx)) = s := by
  rw [readDirFieldGenProg, pure_bind, clientState_readBitsAtGenProg]

/-- `readDirFieldGenProg` returns `readDirField e s.mem idx`. -/
theorem clientResult_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readDirFieldGenProg (e, idx)) = readDirField e s.mem idx := by
  rw [readDirFieldGenProg, readDirField, pure_bind, clientResult_readBitsAtGenProg]

/-- `readDirFieldGenProg` has constant memory charge `2`. -/
@[simp] theorem memoryCost_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    memoryCost (readDirFieldGenProg (e, idx)) s = 2 := by
  rw [readDirFieldGenProg, pure_bind, memoryCost_readBitsAtGenProg]

/-- Parameter-free `Memory.Prog` writing `val < 2 ^ ptrBits` to directory field `idx`. -/
def writeDirFieldGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (idx, val)) => do
    let bitPos ← pure (e.dirBitOff + idx * e.ptrBits)
    writeBitsAtGenProg (⟨e.streamBase, bitPos, e.ptrBits, e.w⟩, val)

/-- Admissibility domain for `writeDirFieldGenProg`. -/
@[expose] def WriteDirFieldPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (idx, val)), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      idx < poolDirFields e ∧ val < 2 ^ e.ptrBits

private theorem writeDirOrPool_framedTriple {w totalBits : ℕ}
    {base bitPos width val : ℕ} {s : Memory.State} (hw_pos : 0 < w)
    (hkw : width ≤ w) (hpos : bitPos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) (hval : val < 2 ^ width) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨base, bitPos, width, w⟩, val)) 4
      (Set.Ico base (base + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt base bitPos width w t.mem = val ∧
      ∀ off' width', (bitPos + width ≤ off' ∨ off' + width' ≤ bitPos) →
        readBitsAt base off' width' w t.mem = readBitsAt base off' width' w s.mem :=
  (writeBitsAtGenProg_framedTriple_unit (w := w) (endBit := totalBits)
    (bitPos := bitPos) (width := width) (val := val) hkw hpos hwf hfr).mono le_rfl
    fun _ _ ⟨_, ht⟩ => ht ▸ ⟨rfl, readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
      fun _ _ hdisj => readBitsAt_writeBitsAt_of_disjoint hw_pos hdisj _ _⟩

/-- `Memory.FramedTriple` specification for `writeDirFieldGenProg`. -/
theorem writeDirField_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {idx val : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hidx : idx < poolDirFields e) (hval : val < 2 ^ e.ptrBits) :
    Memory.FramedTriple w s (writeDirFieldGenProg (e, (idx, val))) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readDirField e t.mem idx = val ∧
      (∀ idx', idx' ≠ idx → readDirField e t.mem idx' = readDirField e s.mem idx') ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have ⟨hbit_lt, hdir_end, hend_le⟩ := rootPool_dir_bounds hv hidx
  cases hv.hw
  rw [writeDirFieldGenProg, pure_bind]
  exact (writeDirOrPool_framedTriple (rootPool_w_pos hv) hv.hptr_w hbit_lt hwf
    hfr hval).mono le_rfl fun _ _ ⟨hfr_t, hrd_self, hdisj⟩ =>
    ⟨hfr_t, hrd_self,
      fun _ hne => hdisj _ _ ((Nat.lt_or_gt_of_ne hne).symm.imp
        (fun h => Nat.add_assoc e.dirBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.dirBitOff)
        (fun h => Nat.add_assoc e.dirBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.dirBitOff)),
      fun _ _ => hdisj _ _ (Or.inl (hend_le.trans (Nat.le_add_right _ _))),
      fun _ _ hdis => hdisj _ _ (hdis.symm.imp (hdir_end.trans ·)
        (·.trans (Nat.le_add_right _ _)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `writeDirFieldGenProg`. -/
theorem realizes_writeDirFieldGen :
    Realizes .exact writeDirFieldGenProg WordEncoding.encode WordEncoding.encode
      WriteDirFieldPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, ⟨idx, val⟩⟩
    obtain ⟨totalBits, _, hv, hfr, hidx, _⟩ := h
    have hlt := (rootPool_dir_bounds hv hidx).1
    first
    | exact hlt.trans_le hv.htotal_pow
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hptr_w, hlt, hfr⟩

/-- `writeDirFieldGenProg` has constant memory charge `4`. -/
@[simp] theorem memoryCost_writeDirFieldGenProg (e : RootPoolEnv) (idx val : ℕ)
    (s : Memory.State) :
    memoryCost (writeDirFieldGenProg (e, (idx, val))) s = 4 := by
  rw [writeDirFieldGenProg, pure_bind, memoryCost_writeBitsAtGenProg]

/-- Parameter-free `Memory.Prog` reading physical value slot `p` (`valBits` bits). -/
def readPoolSlotGenProg : RootPoolEnv × ℕ → Memory.Prog ℕ
  | (e, p) => do
    let bitPos ← pure (e.valPoolBitOff + p * e.valBits)
    readBitsAtGenProg ⟨e.streamBase, bitPos, e.valBits, e.w⟩

/-- Admissibility domain for `readPoolSlotGenProg`. -/
@[expose] def ReadPoolSlotPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, p), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ p < e.poolCap

/-- `Memory.FramedTriple` specification for `readPoolSlotGenProg`. -/
theorem readPoolSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {p : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    Memory.FramedTriple w s (readPoolSlotGenProg (e, p)) 2 ∅ fun r t =>
      r = readPoolSlot e s.mem p ∧ t = s := by
  dsimp only [readPoolSlotGenProg, readPoolSlot]
  rw [hv.hw, pure_bind]
  exact readBitsAtGenProg_framedTriple rfl (rootPool_w_pos hv)
    (rootPool_slot_bounds hv hp).1 hfr

/-- Uniform parameter-free `Realizes .exact` certificate for `readPoolSlotGenProg`. -/
theorem realizes_readPoolSlotGen :
    Realizes .exact readPoolSlotGenProg WordEncoding.encode WordEncoding.encode
      ReadPoolSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, p⟩
    obtain ⟨totalBits, _, hv, hfr, hp⟩ := h
    have hlt := (rootPool_slot_bounds hv hp).1
    first
    | exact hlt.trans_le hv.htotal_pow
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hval_w, hlt, hfr⟩

/-- `readPoolSlotGenProg` leaves the memory state unchanged. -/
theorem clientState_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPoolSlotGenProg (e, p)) = s := by
  rw [readPoolSlotGenProg, pure_bind, clientState_readBitsAtGenProg]

/-- `readPoolSlotGenProg` returns `readPoolSlot e s.mem p`. -/
theorem clientResult_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPoolSlotGenProg (e, p)) = readPoolSlot e s.mem p := by
  rw [readPoolSlotGenProg, readPoolSlot, pure_bind, clientResult_readBitsAtGenProg]

/-- `readPoolSlotGenProg` has constant memory charge `2`. -/
@[simp] theorem memoryCost_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State) :
    memoryCost (readPoolSlotGenProg (e, p)) s = 2 := by
  rw [readPoolSlotGenProg, pure_bind, memoryCost_readBitsAtGenProg]

/-- Parameter-free `Memory.Prog` writing `val < V` into physical value slot `p`. -/
def writePoolSlotGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (p, val)) => do
    let bitPos ← pure (e.valPoolBitOff + p * e.valBits)
    writeBitsAtGenProg (⟨e.streamBase, bitPos, e.valBits, e.w⟩, val)

/-- Admissibility domain for `writePoolSlotGenProg`. -/
@[expose] def WritePoolSlotPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (p, val)), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ p < e.poolCap ∧ val < V

/-- `Memory.FramedTriple` specification for `writePoolSlotGenProg`. -/
theorem writePoolSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {p val : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hp : p < e.poolCap) (hval : val < V) :
    Memory.FramedTriple w s (writePoolSlotGenProg (e, (p, val))) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readPoolSlot e t.mem p = val ∧
      (∀ p', p' ≠ p → readPoolSlot e t.mem p' = readPoolSlot e s.mem p') ∧
      (∀ idx < poolDirFields e, readDirField e t.mem idx = readDirField e s.mem idx) ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have ⟨hbit_lt, hend_le⟩ := rootPool_slot_bounds hv hp
  cases hv.hw
  rw [writePoolSlotGenProg, pure_bind]
  exact (writeDirOrPool_framedTriple (rootPool_w_pos hv) hv.hval_w hbit_lt hwf
    hfr (hval.trans_le hv.hV_vb)).mono le_rfl fun _ _ ⟨hfr_t, hrd_self, hdisj⟩ =>
    ⟨hfr_t, hrd_self,
      fun _ hne => hdisj _ _ ((Nat.lt_or_gt_of_ne hne).symm.imp
        (fun h => Nat.add_assoc e.valPoolBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.valPoolBitOff)
        (fun h => Nat.add_assoc e.valPoolBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.valPoolBitOff)),
      fun _ hidx => hdisj _ _
        (Or.inr ((rootPool_dir_bounds hv hidx).2.2.trans (Nat.le_add_right _ _))),
      fun _ _ hdis => hdisj _ _ (hdis.symm.imp (hend_le.trans ·)
        (·.trans (Nat.le_add_right _ _)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `writePoolSlotGenProg`. -/
theorem realizes_writePoolSlotGen :
    Realizes .exact writePoolSlotGenProg WordEncoding.encode WordEncoding.encode
      WritePoolSlotPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, ⟨p, val⟩⟩
    obtain ⟨totalBits, _, hv, hfr, hp, _⟩ := h
    have hlt := (rootPool_slot_bounds hv hp).1
    first
    | exact hlt.trans_le hv.htotal_pow
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hval_w, hlt, hfr⟩

/-- `writePoolSlotGenProg` has constant memory charge `4`. -/
@[simp] theorem memoryCost_writePoolSlotGenProg (e : RootPoolEnv) (p val : ℕ) (s : Memory.State) :
    memoryCost (writePoolSlotGenProg (e, (p, val))) s = 4 := by
  rw [writePoolSlotGenProg, pure_bind, memoryCost_writeBitsAtGenProg]

/-! ## Section 3: `poolSlotOf` and `O(1)` Point Operations -/

/-- Pure resolution from logical `(u₁, idx)` to physical slot index `< e.poolCap`. -/
@[expose] def poolSlotOf (e : RootPoolEnv) (mem : ℕ → ℕ) (u₁ idx : ℕ) : ℕ :=
  let q_b := readDirField e mem (dirSlabCntIdx u₁)
  if idx < q_b * e.slabSize then
    readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize)) * e.slabSize + idx % e.slabSize
  else
    e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u₁ (idx - q_b * e.slabSize))

private theorem poolSlotOf_slab_lt_slabUsed {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hK : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem) {u₁ idx : ℕ} (hu : u₁ < e.numRoots)
    (hlt : idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) :
    let s := readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize))
    s * e.slabSize + idx % e.slabSize < readDirField e mem dirSUsedIdx * e.slabSize :=
  have hs := (hrep.slab_fwd u₁ hu (idx / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt)).1
  (Nat.add_lt_add_left (Nat.mod_lt idx hK) _).trans_le
    (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hs)

private theorem poolSlotOf_inj {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (hK : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem)
    {u₁ idx₁ u₂ idx₂ : ℕ} (hu₁ : u₁ < e.numRoots) (hidx₁ : idx₁ < counts u₁)
    (hu₂ : u₂ < e.numRoots) (hidx₂ : idx₂ < counts u₂)
    (heq : poolSlotOf e mem u₁ idx₁ = poolSlotOf e mem u₂ idx₂) : u₁ = u₂ ∧ idx₁ = idx₂ := by
  have hst_le := hrep.st_eq.trans_le hrep.sum_le
  have htail {u idx} (hu : u < e.numRoots) (hi : idx < counts u)
      (hn : ¬ idx < readDirField e mem (dirSlabCntIdx u) * e.slabSize) :=
    hrep.tail_fwd u hu (idx - readDirField e mem (dirSlabCntIdx u) * e.slabSize) (by omega)
  dsimp only [poolSlotOf] at heq
  split_ifs at heq with hlt1 hlt2 hlt2
  · obtain ⟨_, hso₁_r, hso₁_o, _⟩ :=
      hrep.slab_fwd u₁ hu₁ (idx₁ / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt1)
    obtain ⟨_, hso₂_r, hso₂_o, _⟩ :=
      hrep.slab_fwd u₂ hu₂ (idx₂ / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt2)
    obtain ⟨hs_eq, hoff_eq⟩ : readDirField e mem (dirRootSlabIdx e u₁ (idx₁ / e.slabSize)) =
        readDirField e mem (dirRootSlabIdx e u₂ (idx₂ / e.slabSize)) ∧
        idx₁ % e.slabSize = idx₂ % e.slabSize := by
      have hm₁ := Nat.mod_lt idx₁ hK
      have hm₂ := Nat.mod_lt idx₂ hK
      rcases Cslib.Tactic.StrideOmega.mul_trichotomy
          (readDirField e mem (dirRootSlabIdx e u₁ (idx₁ / e.slabSize)))
          (readDirField e mem (dirRootSlabIdx e u₂ (idx₂ / e.slabSize))) e.slabSize with
        ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> omega
    refine ⟨hso₁_r.symm.trans (hs_eq ▸ hso₂_r), ?_⟩
    rw [← Nat.div_add_mod idx₁ e.slabSize, ← Nat.div_add_mod idx₂ e.slabSize,
      ← hso₁_o, hs_eq, hso₂_o, hoff_eq]
  · have := (htail hu₂ hidx₂ hlt2).1
    have := poolSlotOf_slab_lt_slabUsed hK hrep hu₁ hlt1
    omega
  · have := (htail hu₁ hidx₁ hlt1).1
    have := poolSlotOf_slab_lt_slabUsed hK hrep hu₂ hlt2
    omega
  · obtain ⟨ht₁, hto₁_r, hto₁_o, _⟩ := htail hu₁ hidx₁ hlt1
    obtain ⟨ht₂, hto₂_r, hto₂_o, _⟩ := htail hu₂ hidx₂ hlt2
    have ht_eq := (show ∀ {a b}, a < e.poolCap → b < e.poolCap →
      e.poolCap - 1 - a = e.poolCap - 1 - b → a = b from fun _ _ _ => by omega)
      (by omega) (by omega) heq
    obtain rfl : u₁ = u₂ := hto₁_r.symm.trans (ht_eq ▸ hto₂_r)
    have := hto₁_o.symm.trans (ht_eq ▸ hto₂_o)
    exact ⟨rfl, by omega⟩

/-- Physical slot bounds, readback equality, and global injectivity for `poolSlotOf`. -/
theorem poolSlotOf_spec {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    {u₁ idx : ℕ} (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    poolSlotOf e mem u₁ idx < e.poolCap ∧
    readPoolSlot e mem (poolSlotOf e mem u₁ idx) = vals u₁ idx ∧
    (∀ u₂ idx₂, u₂ < e.numRoots → idx₂ < counts u₂ →
      poolSlotOf e mem u₁ idx = poolSlotOf e mem u₂ idx₂ → u₁ = u₂ ∧ idx = idx₂) := by
  have hK : 1 ≤ e.slabSize := by
    have := (hrep.root_bounds u₁ hu).2.2.1
    omega
  have hst_le := hrep.st_eq.trans_le hrep.sum_le
  have hboth : poolSlotOf e mem u₁ idx < e.poolCap ∧
      readPoolSlot e mem (poolSlotOf e mem u₁ idx) = vals u₁ idx := by
    dsimp only [poolSlotOf]
    split_ifs with hlt
    · obtain ⟨_, _, _, hv₁⟩ :=
        hrep.slab_fwd u₁ hu (idx / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt)
      refine ⟨(poolSlotOf_slab_lt_slabUsed hK hrep hu hlt).trans_le (by omega), ?_⟩
      rw [hv₁ _ (Nat.mod_lt _ hK), Nat.mul_comm (idx / e.slabSize), Nat.div_add_mod]
    · obtain ⟨ht₁, _, _, hv₁⟩ := hrep.tail_fwd u₁ hu
        (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) (by omega)
      exact ⟨by omega, hv₁.trans (congrArg (vals u₁) (Nat.add_sub_cancel' (by omega)))⟩
  exact ⟨hboth.1, hboth.2, fun _ _ hu₂ hidx₂ => poolSlotOf_inj hK hrep hu hidx hu₂ hidx₂⟩

private def poolLocateSlotGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, idx)) => do
    let q_b ← readDirFieldGenProg (e, 2 + u₁)
    let slabLim ← pure (q_b * e.slabSize)
    if idx < slabLim then
      let j ← pure (idx / e.slabSize)
      let off ← pure (idx % e.slabSize)
      let mrs ← pure (e.tableCap1 / e.slabSize + 1)
      let s ← readDirFieldGenProg (e, 2 + e.numRoots + u₁ * mrs + j)
      pure (s * e.slabSize + off)
    else
      let ord ← pure (idx - slabLim)
      let mrs ← pure (e.tableCap1 / e.slabSize + 1)
      let mps ← pure (e.poolCap / e.slabSize + 1)
      let offTail ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
      let t ← readDirFieldGenProg (e, offTail + u₁ * (2 * e.slabSize) + ord)
      pure (e.poolCap - 1 - t)

/-- Admissibility domain for `poolLocateSlotGenProg` and `poolReadValGenProg`. -/
@[expose] def PoolPointPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, idx)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧ idx < counts u₁

private theorem dirRootSlabIdx_eq {e : RootPoolEnv} (hK : 1 ≤ e.slabSize) (u₁ j : ℕ) :
    2 + e.numRoots + u₁ * (e.tableCap1 / e.slabSize + 1) + j = dirRootSlabIdx e u₁ j := by
  simp only [dirRootSlabIdx, dirRootSlabOff, maxRootSlabs, max_eq_left hK]

private theorem dirRootTailPosIdx_eq {e : RootPoolEnv} (hK : 1 ≤ e.slabSize) (u₁ ord : ℕ) :
    2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
      2 * (e.poolCap / e.slabSize + 1) + u₁ * (2 * e.slabSize) + ord =
      dirRootTailPosIdx e u₁ ord := by
  simp only [dirRootTailPosIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
    dirRootSlabOff, maxRootSlabs, maxPoolSlabs, max_eq_left hK]
  omega

private theorem poolLocateSlot_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} {u₁ idx : ℕ}
    (hv : RootPoolEnvValid w totalBits V e) (hrep : RootPoolRep V e counts vals mem)
    (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    (idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
      dirRootSlabIdx e u₁ (idx / e.slabSize) < poolDirFields e) ∧
    (idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
      readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize)) * e.slabSize +
        idx % e.slabSize < e.poolCap) ∧
    (¬ idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
      dirRootTailPosIdx e u₁ (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) <
        poolDirFields e) ∧
    (¬ idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
      readDirField e mem
        (dirRootTailPosIdx e u₁ (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)) <
        e.poolCap) := by
  have hst := hrep.st_eq.trans_le hrep.sum_le
  refine ⟨fun hlt => dirRootSlabIdx_lt_poolDirFields hu
      (((Nat.div_lt_iff_lt_mul hv.hslab).mpr hlt).trans (hrep.slabCnt_lt_maxRootSlabs hu)),
    fun hlt => (poolSlotOf_slab_lt_slabUsed hv.hslab hrep hu hlt).trans_le (by omega),
    fun hnlt => by
      have h2K := (hrep.root_bounds u₁ hu).2.2.1
      exact dirRootTailPosIdx_lt_poolDirFields hu (by omega),
    fun hnlt => by
      have ht := (hrep.tail_fwd u₁ hu
        (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) (by omega)).1
      omega⟩

private theorem poolLocateSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {u₁ idx : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    Memory.FramedTriple w s (poolLocateSlotGenProg (e, (u₁, idx))) 4 ∅ fun r t =>
      r = poolSlotOf e s.mem u₁ idx ∧ t = s := by
  have ⟨hslab_idx, _, htail_idx, _⟩ := poolLocateSlot_bounds hv hrep hu hidx
  dsimp only [poolLocateSlotGenProg, poolSlotOf]
  refine ((readDirField_framedTriple hv hfr (dir_slabCnt_lt_poolDirFields hu)).mono le_rfl
    fun q_b t₁ ⟨hq, ht₁⟩ => ?_).bind_same (c₁ := 2) (c₂ := 2)
  rw [ht₁, hq, pure_bind]
  refine Memory.FramedTriple.ite (fun hlt => ?_) (fun hlt => ?_)
  · simp only [pure_bind, dirRootSlabIdx_eq hv.hslab u₁]
    refine ((readDirField_framedTriple hv hfr (hslab_idx hlt)).mono le_rfl
      fun p t₂ ⟨hp, ht₂⟩ => ?_).bind_same (c₂ := 0)
    exact FramedTriple.pure ⟨by rw [hp, ite_eq_left hlt], ht₂⟩
  · simp only [pure_bind, dirRootTailPosIdx_eq hv.hslab u₁]
    refine ((readDirField_framedTriple hv hfr (htail_idx hlt)).mono le_rfl
      fun t t₂ ⟨htp, ht₂⟩ => ?_).bind_same (c₂ := 0)
    exact FramedTriple.pure ⟨by rw [htp, ite_eq_right hlt], ht₂⟩

/-- Auxiliary directory-offset bounds (`tableCap1 / slabSize + 1`, `poolCap / slabSize + 1`,
expanded `dirRootTailPosOff`, and `2 * slabSize`) strictly below `poolDirFields e` when
`0 < e.numRoots` and `1 ≤ e.slabSize`. -/
theorem poolLocate_aux_bounds {e : RootPoolEnv} (hu_pos : 0 < e.numRoots)
    (hK : 1 ≤ e.slabSize) :
    e.tableCap1 / e.slabSize + 1 < poolDirFields e ∧
    e.poolCap / e.slabSize + 1 < poolDirFields e ∧
    2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
      2 * (e.poolCap / e.slabSize + 1) < poolDirFields e ∧
    2 * e.slabSize < poolDirFields e := by
  rw [(slab_caps_eq hK).1, (slab_caps_eq hK).2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    wram_omega [Nat.le_mul_of_pos_left (maxRootSlabs e) hu_pos,
      Nat.le_mul_of_pos_left (2 * e.slabSize) hu_pos]

private theorem realizes_poolLocateSlotGen :
    Realizes .exact poolLocateSlotGenProg WordEncoding.encode WordEncoding.encode
      PoolPointPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, idx⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩ := h
    have hd_lt {i} (hi : i < poolDirFields e) := hi.trans (rootPool_dirFields_lt_pow hv)
    first
    | exact Nat.ne_of_gt hv.hslab
    | exact hd_lt (dir_slabCnt_lt_poolDirFields hu)
    | exact ⟨totalBits, V, hv, hfr, dir_slabCnt_lt_poolDirFields hu⟩
    | have ⟨hmrs_lt, hmps_lt, hoffTail_lt, htw_lt⟩ :=
        poolLocate_aux_bounds (Nat.zero_lt_of_lt hu) hv.hslab
      first
      | exact hd_lt hmrs_lt | exact hd_lt hmps_lt | exact hd_lt hoffTail_lt | exact hd_lt htw_lt
      | try rw [clientState_readDirFieldGenProg] at *
        rw [clientResult_readDirFieldGenProg] at *
        try rw [clientResult_readDirFieldGenProg] at *
        try rw [dirRootTailPosIdx_eq hv.hslab u₁]
        try rw [dirRootSlabIdx_eq hv.hslab u₁]
        have ⟨hslab_idx, hslab_slot, htail_idx, htail_slot⟩ := poolLocateSlot_bounds hv hrep hu hidx
        have hpc_w : e.poolCap < 2 ^ w :=
          (encRootPoolEnv_coord_6 e ▸ rootPool_coord_fit hwords 6 : wordWords e.poolCap 0 < 2 ^ w)
        have htc_w : e.tableCap1 < 2 ^ w :=
          (encRootPoolEnv_coord_5 e ▸ rootPool_coord_fit hwords 5 : wordWords e.tableCap1 0 < 2 ^ w)
        have ⟨hc_le, hqK, _, _⟩ := hrep.root_bounds u₁ hu
        first
        | exact hd_lt (hslab_idx (by assumption)) | exact hd_lt (htail_idx (by assumption))
        | exact (hslab_slot (by assumption)).trans hpc_w
        | exact Nat.le_sub_one_of_lt (htail_slot (by assumption))
        | exact Nat.zero_lt_of_lt (htail_slot (by assumption))
        | exact (hqK.trans hc_le).trans_lt htc_w
        | exact Nat.le_of_not_lt (by assumption)
        | omega
        | exact ⟨totalBits, V, hv, hfr, hslab_idx (by assumption)⟩
        | exact ⟨totalBits, V, hv, hfr, htail_idx (by assumption)⟩

private theorem clientState_poolLocateSlotGenProg (e : RootPoolEnv) (u₁ idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (poolLocateSlotGenProg (e, (u₁, idx))) = s := by
  dsimp only [poolLocateSlotGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readDirFieldGenProg, pure_bind]
  split_ifs <;>
    simp only [pure_bind, StateTransitionSpec.clientState_bind,
      clientState_readDirFieldGenProg, StateTransitionSpec.clientState_pure]

private theorem clientResult_poolLocateSlotGenProg {e : RootPoolEnv} (hK : 1 ≤ e.slabSize)
    (u₁ idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (poolLocateSlotGenProg (e, (u₁, idx))) =
      poolSlotOf e s.mem u₁ idx := by
  dsimp only [poolLocateSlotGenProg, poolSlotOf, dirSlabCntIdx, dirSlabCntOff]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readDirFieldGenProg,
    clientState_readDirFieldGenProg, pure_bind]
  split_ifs with hlt
  · simp only [hlt, ite_true, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readDirFieldGenProg, clientState_readDirFieldGenProg,
      StateTransitionSpec.clientResult_pure, dirRootSlabIdx_eq hK]
  · simp only [hlt, ite_false, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readDirFieldGenProg, clientState_readDirFieldGenProg,
      StateTransitionSpec.clientResult_pure, dirRootTailPosIdx_eq hK]

/-- Parameter-free `O(1)` worst-case read of `vals u₁ idx` from the shared root value pool. -/
def poolReadValGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, idx)) => do
    let p ← poolLocateSlotGenProg (e, (u₁, idx))
    readPoolSlotGenProg (e, p)

/-- `Memory.FramedTriple` specification for `poolReadValGenProg`. -/
theorem poolReadVal_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    Memory.FramedTriple w s (poolReadValGenProg (e, (u₁, idx))) 6 ∅ fun r t =>
      r = vals u₁ idx ∧ t = s := by
  obtain ⟨hps_lt, hps_rd, _⟩ := poolSlotOf_spec hrep hu hidx
  refine ((poolLocateSlot_framedTriple hv hfr hrep hu hidx).mono le_rfl
    fun _ _ ⟨hp, ht₁⟩ => ?_).bind_same (c₁ := 4) (c₂ := 2)
  rw [ht₁, hp]
  exact (readPoolSlot_framedTriple hv hfr hps_lt).mono le_rfl
    fun _ _ ⟨hr, ht₂⟩ => ⟨hr.trans hps_rd, ht₂⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolReadValGenProg`. -/
theorem realizes_poolReadValGen :
    Realizes .exact poolReadValGenProg WordEncoding.encode WordEncoding.encode
      PoolPointPre (fun _ _ => 0) := by
  realize [realizes_poolLocateSlotGen, realizes_readPoolSlotGen]
  · exact h
  · rcases d with ⟨e, ⟨u₁, idx⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩ := h
    rw [clientState_poolLocateSlotGenProg, clientResult_poolLocateSlotGenProg hv.hslab]
    exact ⟨totalBits, V, hv, hfr, (poolSlotOf_spec hrep hu hidx).1⟩

/-- Parameter-free `O(1)` worst-case in-place update `vals u₁ idx := newVal`. -/
def poolWriteValGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (idx, newVal))) => do
    let p ← poolLocateSlotGenProg (e, (u₁, idx))
    writePoolSlotGenProg (e, (p, newVal))

/-- Admissibility domain for `poolWriteValGenProg`. -/
@[expose] def PoolWriteValPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (idx, newVal))), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧ idx < counts u₁ ∧ newVal < V

private theorem rootPoolRep_update_poolSlot {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx newVal : ℕ} {mem mem' : ℕ → ℕ}
    (hK : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem)
    (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) (hval : newVal < V)
    (hdir : ∀ i < poolDirFields e, readDirField e mem' i = readDirField e mem i)
    (hself : readPoolSlot e mem' (poolSlotOf e mem u₁ idx) = newVal)
    (hother : ∀ p', p' ≠ poolSlotOf e mem u₁ idx →
      readPoolSlot e mem' p' = readPoolSlot e mem p') :
    RootPoolRep V e counts
      (Function.update vals u₁ (Function.update (vals u₁) idx newVal)) mem' := by
  have hslot_eq : ∀ u₂ < e.numRoots, ∀ idx₂ < counts u₂,
      readPoolSlot e mem' (poolSlotOf e mem u₂ idx₂) =
        Function.update vals u₁ (Function.update (vals u₁) idx newVal) u₂ idx₂ := by
    intro u₂ hu₂ idx₂ hidx₂
    rcases eq_or_ne u₂ u₁ with rfl | hu_ne
    · rcases eq_or_ne idx₂ idx with rfl | hi_ne
      · rw [hself, Function.update_self, Function.update_self]
      · rw [hother _ fun h => hi_ne (poolSlotOf_inj hK hrep hu₂ hidx₂ hu hidx h).2,
          (poolSlotOf_spec hrep hu₂ hidx₂).2.1, Function.update_self, Function.update_of_ne hi_ne]
    · rw [hother _ fun h => hu_ne (poolSlotOf_inj hK hrep hu₂ hidx₂ hu hidx h).1,
        (poolSlotOf_spec hrep hu₂ hidx₂).2.1, Function.update_of_ne hu_ne]
  refine rootPoolRep_of_dir_congr hrep hdir (fun u₂ hu₂ i hi => ?_)
    (fun u₂ hu₂ j hj off hoff => ?_) (fun u₂ hu₂ ord hord => ?_)
  · rcases eq_or_ne u₂ u₁ with rfl | hu_ne
    · rw [Function.update_self, Function.update_apply]
      split_ifs <;> first | exact hval | exact (hrep.root_bounds u₂ hu₂).2.2.2 i hi
    · simpa only [Function.update_of_ne hu_ne] using (hrep.root_bounds u₂ hu₂).2.2.2 i hi
  · have hqK := (hrep.root_bounds u₂ hu₂).2.1
    have hmul := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.slabSize) hj
    have hs' := hslot_eq u₂ hu₂ (j * e.slabSize + off) (by omega)
    dsimp only [poolSlotOf] at hs'
    rwa [ite_eq_left (by omega), Nat.mul_comm j e.slabSize, Nat.mul_add_div hK, Nat.mul_add_mod,
      Nat.div_eq_of_lt hoff, Nat.add_zero, Nat.mod_eq_of_lt hoff, Nat.mul_comm e.slabSize j] at hs'
  · have hqK := (hrep.root_bounds u₂ hu₂).2.1
    simpa only [poolSlotOf, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
      using hslot_eq u₂ hu₂ (readDirField e mem (dirSlabCntIdx u₂) * e.slabSize + ord) (by omega)

/-- `Memory.FramedTriple` specification for `poolWriteValGenProg`. -/
theorem poolWriteVal_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx newVal : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hidx : idx < counts u₁) (hval : newVal < V) :
    Memory.FramedTriple w s (poolWriteValGenProg (e, (u₁, (idx, newVal)))) 8
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      RootPoolRep V e counts
        (Function.update vals u₁ (Function.update (vals u₁) idx newVal)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  refine (((poolLocateSlot_framedTriple hv hfr hrep hu hidx).mono le_rfl
    fun _ _ ⟨hp, ht₁⟩ => ?_).bind (c₁ := 4) (c₂ := 4)).frame_mono (Set.empty_union _).subset
  rw [ht₁, hp]
  exact (writePoolSlot_framedTriple hv hwf hfr (poolSlotOf_spec hrep hu hidx).1 hval).mono le_rfl
    fun _ _ ⟨hfr2, hself, hother, hdir, hdis⟩ =>
      ⟨hfr2, rootPoolRep_update_poolSlot hv.hslab hrep hu hidx hval hdir hself hother, hdis⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolWriteValGenProg`. -/
theorem realizes_poolWriteValGen :
    Realizes .exact poolWriteValGenProg WordEncoding.encode WordEncoding.encode
      PoolWriteValPre (fun _ _ => 0) := by
  realize [realizes_poolLocateSlotGen, realizes_writePoolSlotGen]
  · rcases d with ⟨e, ⟨u₁, ⟨idx, _⟩⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx, _⟩ := h
    exact ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩
  · rcases d with ⟨e, ⟨u₁, ⟨idx, newVal⟩⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx, hval⟩ := h
    rw [clientState_poolLocateSlotGenProg, clientResult_poolLocateSlotGenProg hv.hslab]
    exact ⟨totalBits, V, hv, hfr, (poolSlotOf_spec hrep hu hidx).1, hval⟩

/-! ## Section 4: Non-vacuity witness -/

private def samplePoolEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 88, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 1, ptrBits := 4, valBits := 4 }

private def sampleMem0 (a : ℕ) : ℕ :=
  if a = 0 then 16 else if a = 1 then 5 <<< 28 else if a = 4 then 77 else 0

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolWriteValPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem 4 = 77 ∧
        (Memory.spec 64).clientResult
          ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9)))))
          (poolReadValGenProg (e, (0, 0))) = 9 := by
  let s0 : Memory.State := { mem := sampleMem0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun a => by
    dsimp only [s0, sampleMem0]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 96 16 samplePoolEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hd0 : readDirField samplePoolEnv sampleMem0 dirSUsedIdx = 0 := by decide
  have hd1 : readDirField samplePoolEnv sampleMem0 dirTUsedIdx = 1 := by decide
  have hd2 : readDirField samplePoolEnv sampleMem0 (dirSlabCntIdx 0) = 0 := by decide
  have hdt0 : readDirField samplePoolEnv sampleMem0 (dirRootTailPosIdx samplePoolEnv 0 0) = 0 :=
    by decide
  have htor0 : readDirField samplePoolEnv sampleMem0 (dirTailOwnerRootIdx samplePoolEnv 0) = 0 :=
    by decide
  have htoo0 : readDirField samplePoolEnv sampleMem0 (dirTailOwnerOrdIdx samplePoolEnv 0) = 0 :=
    by decide
  have hvp1 : readPoolSlot samplePoolEnv sampleMem0 1 = 5 := by decide
  have hrep0 : RootPoolRep 16 samplePoolEnv (fun _ => 1) (fun _ _ => 5) sampleMem0 :=
    { sum_le := Nat.le_succ 1
      st_eq := hd0.symm ▸ hd1.symm ▸ rfl
      root_bounds := fun _ hu => Nat.lt_one_iff.mp hu ▸ hd2.symm ▸
        ⟨Nat.le_succ 1, Nat.zero_le 1, Nat.lt_succ_self 1, fun _ _ => by decide⟩
      slab_fwd := fun _ hu _ hj => (Nat.not_lt_zero _ (hd2 ▸ Nat.lt_one_iff.mp hu ▸ hj)).elim
      slab_bwd := fun _ hs => (Nat.not_lt_zero _ (hd0 ▸ hs)).elim
      tail_fwd := fun _ hu _ hord => by
        obtain rfl := Nat.lt_one_iff.mp hu
        obtain rfl := Nat.lt_one_iff.mp (hd2 ▸ hord)
        exact ⟨hdt0.symm ▸ hd1.symm ▸ Nat.zero_lt_one, hdt0.symm ▸ htor0, hdt0.symm ▸ htoo0,
          hdt0.symm ▸ hvp1⟩
      tail_bwd := fun _ ht => by
        obtain rfl := Nat.lt_one_iff.mp (hd1 ▸ ht)
        exact ⟨htor0.symm ▸ Nat.zero_lt_one, htor0.symm ▸ htoo0.symm ▸ hd2.symm ▸ Nat.zero_lt_one,
          htor0.symm ▸ htoo0.symm ▸ hdt0⟩ }
  have hfr0 : samplePoolEnv.streamBase + packedWords 96 1 64 ≤ s0.frontier := by decide
  have hft := poolWriteVal_framedTriple hv0 hwf0 hfr0 hrep0 (u₁ := 0) (idx := 0) (newVal := 9)
    Nat.zero_lt_one Nat.zero_lt_one (by decide)
  obtain ⟨hfr1, hrep1, _⟩ := hft.post
  have hrd := poolReadVal_framedTriple hv0 (hfr1 ▸ hfr0) hrep1 Nat.zero_lt_one Nat.zero_lt_one
  have h9 := hrd.post.1.trans (by rw [Function.update_self, Function.update_self])
  refine ⟨samplePoolEnv, s0, ⟨96, 16, fun _ => 1, fun _ _ => 5, hv0, hfr0, hrep0,
    Nat.zero_lt_one, Nat.zero_lt_one, by decide⟩, hwf0, fun hm => ?_,
    (Memory.FramedTriple.mem_eq_of_frontier_eq hft hfr1 4 (by decide)).trans rfl, h9⟩
  have hr0 := poolReadVal_framedTriple hv0 hfr0 hrep0 (u₁ := 0) (idx := 0)
    Nat.zero_lt_one Nat.zero_lt_one
  rw [Memory.State.ext hm hfr1] at h9
  exact absurd (h9.symm.trans hr0.post.1) (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
