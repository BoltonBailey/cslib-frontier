/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctParamSimps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlotInv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValidProg
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Pure-`GlobalMeta` Operations (`GmParams`, `GmSliceFrame`, and Unified Resolvers)

This module factors the layout-independent `GlobalMeta` interface shared by the fixed-capacity
succinct dictionary (`Succinct`) and the compacted resizable dictionary (`ResizableSuccinct`).
Every program operates directly on the 16-word parameter structure `GmParams` (encoded via
`word_enc_structure encGmParams`), carries a single frontier-bounded `RealizesBounded .exact`
certificate (erasable to `Realizes .exact` via `RealizesBounded.toRealizes`), and proves
`ValidProg` at the exact slice frontier `gmFrontier base off N w`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.GmParams`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.encGmParams`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.mkGmParams`:
  16-word runtime register block of `GlobalMeta` layout parameters and its faithful word encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmSliceAt`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmFrontier`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.GmEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.GmSliceFrame`:
  pure `GlobalMeta` slice extraction, slice frontier, entry envelope, and modification frame.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readGmSliceProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeGmSliceProg`:
  packed read and write primitives on a `GlobalMeta` slice.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmReadBucketCountProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmLastSlotOfProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmResolveOvfStepProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmInitOvfSearchProg`:
  unified read-only `GlobalMeta` resolvers for bucket counts, last physical slots, and Phase-2
  overflow search.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_readGmSlice`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_writeGmSlice`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_readGmSlice`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_writeGmSlice`:
  `RealizesBounded .exact` and `ValidProg` certificates for slice reads and writes.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmReadBucketCount`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmLastSlotOf`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmResolveOvfStep`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmInitOvfSearch`:
  unified `RealizesBounded .exact` certificates (with matching `ValidProg`, `clientResult`,
  and cross-width agreement theorems) for all four pure-`GlobalMeta` resolvers.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: `GmParams`, slice extraction, envelope, and frame -/

/-- Sixteen-word runtime register block holding all `GlobalMeta` layout parameters shared by
fixed-capacity (`Succinct`) and compacted (`ResizableSuccinct`) dictionary operations. -/
structure GmParams where
  /-- Word width `w`. -/
  w : ℕ
  /-- Dictionary capacity `N`. -/
  nMax : ℕ
  /-- Precomputed `N - 1`. -/
  nMaxSubOne : ℕ
  /-- Word offset of `GlobalMeta` relative to `base`. -/
  offGM : ℕ
  /-- Global pointer bit width `globalPtrBits N`. -/
  gmBits : ℕ
  /-- Bucket index bit width `bucketBits N`. -/
  bucketBits : ℕ
  /-- Full-slab size `slabSize N`. -/
  slabSize : ℕ
  /-- Precomputed `slabSize N - 1`. -/
  slabSizeSubOne : ℕ
  /-- Direct slab directory entries per bucket `dirSlabsPerBucket N`. -/
  dirSlabs : ℕ
  /-- Precomputed `dirSlabsPerBucket N - 1`. -/
  dirSlabsSubOne : ℕ
  /-- Tail pointer capacity per bucket `tailCapPerBucket N`. -/
  tailCap : ℕ
  /-- Base index of slab directories `gmSlabDirBase N`. -/
  gmSlabDirBase : ℕ
  /-- Base index of tail pointers `gmTailPtrBase N`. -/
  gmTailPtrBase : ℕ
  /-- Base index of tail back-pointers `gmTailOwnerBase N`. -/
  gmTailOwnerBase : ℕ
  /-- Base index of slab metadata `gmSlabMetaBase N`. -/
  gmSlabMetaBase : ℕ
  /-- Effective per-bucket slot cap `min N (effBucketCap N)`. -/
  minCap : ℕ

/-- Faithful 16-word register encoding of `GmParams` in field declaration order. -/
word_enc_structure encGmParams : GmParams where
  w : wordWords, nMax : wordWords, nMaxSubOne : wordWords, offGM : wordWords,
  gmBits : wordWords, bucketBits : wordWords, slabSize : wordWords,
  slabSizeSubOne : wordWords, dirSlabs : wordWords, dirSlabsSubOne : wordWords,
  tailCap : wordWords, gmSlabDirBase : wordWords, gmTailPtrBase : wordWords,
  gmTailOwnerBase : wordWords, gmSlabMetaBase : wordWords, minCap : wordWords

instance : WordEncoding GmParams := ⟨16, encGmParams⟩

/-- Populate the 16-word `GmParams` record for word width `w`, capacity `nMax`, and
`GlobalMeta` word offset `offGM`. -/
@[expose] def mkGmParams (w nMax offGM : ℕ) : GmParams where
  w := w
  nMax := nMax
  nMaxSubOne := nMax - 1
  offGM := offGM
  gmBits := globalPtrBits nMax
  bucketBits := bucketBits nMax
  slabSize := slabSize nMax
  slabSizeSubOne := slabSize nMax - 1
  dirSlabs := dirSlabsPerBucket nMax
  dirSlabsSubOne := dirSlabsPerBucket nMax - 1
  tailCap := tailCapPerBucket nMax
  gmSlabDirBase := gmSlabDirBase nMax
  gmTailPtrBase := gmTailPtrBase nMax
  gmTailOwnerBase := gmTailOwnerBase nMax
  gmSlabMetaBase := gmSlabMetaBase nMax
  minCap := min nMax (effBucketCap nMax)

@[simp, succinct_param_simps] theorem mkGmParams_w (w N off : ℕ) :
    (mkGmParams w N off).w = w := rfl
@[simp, succinct_param_simps] theorem mkGmParams_nMax (w N off : ℕ) :
    (mkGmParams w N off).nMax = N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_nMaxSubOne (w N off : ℕ) :
    (mkGmParams w N off).nMaxSubOne = N - 1 := rfl
@[simp, succinct_param_simps] theorem mkGmParams_offGM (w N off : ℕ) :
    (mkGmParams w N off).offGM = off := rfl
@[simp, succinct_param_simps] theorem mkGmParams_gmBits (w N off : ℕ) :
    (mkGmParams w N off).gmBits = globalPtrBits N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_bucketBits (w N off : ℕ) :
    (mkGmParams w N off).bucketBits = bucketBits N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_slabSize (w N off : ℕ) :
    (mkGmParams w N off).slabSize = slabSize N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_slabSizeSubOne (w N off : ℕ) :
    (mkGmParams w N off).slabSizeSubOne = slabSize N - 1 := rfl
@[simp, succinct_param_simps] theorem mkGmParams_dirSlabs (w N off : ℕ) :
    (mkGmParams w N off).dirSlabs = dirSlabsPerBucket N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_dirSlabsSubOne (w N off : ℕ) :
    (mkGmParams w N off).dirSlabsSubOne = dirSlabsPerBucket N - 1 := rfl
@[simp, succinct_param_simps] theorem mkGmParams_tailCap (w N off : ℕ) :
    (mkGmParams w N off).tailCap = tailCapPerBucket N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_gmSlabDirBase (w N off : ℕ) :
    (mkGmParams w N off).gmSlabDirBase = gmSlabDirBase N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_gmTailPtrBase (w N off : ℕ) :
    (mkGmParams w N off).gmTailPtrBase = gmTailPtrBase N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_gmTailOwnerBase (w N off : ℕ) :
    (mkGmParams w N off).gmTailOwnerBase = gmTailOwnerBase N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_gmSlabMetaBase (w N off : ℕ) :
    (mkGmParams w N off).gmSlabMetaBase = gmSlabMetaBase N := rfl
@[simp, succinct_param_simps] theorem mkGmParams_minCap (w N off : ℕ) :
    (mkGmParams w N off).minCap = min N (effBucketCap N) := rfl

/-- Pure extraction of `GlobalMeta[idx]` from a `globalPtrBits N`-packed slice at `gmBase`.
Definitionally equal (`rfl`) to both `gmAt base U V w N h_space` (at `gmBase = base + offGM ...`)
and `compGmAt metaBase U w N` (at `gmBase = metaBase + offCompGM ...`). -/
@[expose] def gmSliceAt (gmBase N w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  if idx < globalMetaLen N then readPacked gmBase (globalPtrBits N) w mem idx else 0

/-- Every entry extracted via `gmSliceAt` fits in `globalPtrBits N` bits. -/
theorem gmSliceAt_lt (gmBase N w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    gmSliceAt gmBase N w mem idx < 2 ^ globalPtrBits N := by
  unfold gmSliceAt
  split_ifs <;> first | exact readPacked_lt .. | positivity

/-- Exact frontier covering the `GlobalMeta` slice at `base + off`. -/
@[expose, wram_arith] def gmFrontier (base off N w : ℕ) : ℕ :=
  base + off + packedWords (globalMetaLen N) (globalPtrBits N) w

/-- Entry envelope for pure-`GlobalMeta` `RealizesBounded .exact` certificates (independent of
`U`, `V`, `h_space`, and `s.frontier`). -/
@[expose] def GmEnv (w : ℕ) (gp : GmParams) (base : ℕ) : Prop :=
  ∃ N off, 0 < w ∧ N < 2 ^ w ∧ gp = mkGmParams w N off ∧
    Fits w (gmFrontier base off N w)

/-- Frame of a run modifying only the `GlobalMeta` slice
`[gmBase, gmBase + packedWords (globalMetaLen N) (globalPtrBits N) w)`. -/
structure GmSliceFrame (gmBase N w : ℕ) (s s' : Memory.State) : Prop where
  /-- The frontier is unchanged. -/
  frontier : s'.frontier = s.frontier
  /-- Every word outside the `GlobalMeta` slice is unchanged. -/
  outside : ∀ a, ¬(gmBase ≤ a ∧ a < gmBase + packedWords (globalMetaLen N) (globalPtrBits N) w) →
    s'.mem a = s.mem a

namespace GmSliceFrame

/-- Reflexivity of `GmSliceFrame`. -/
theorem refl {gmBase N w : ℕ} (s : Memory.State) : GmSliceFrame gmBase N w s s :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Transitivity of `GmSliceFrame`. -/
theorem trans {gmBase N w : ℕ} {s s₁ s₂ : Memory.State}
    (h₁ : GmSliceFrame gmBase N w s s₁) (h₂ : GmSliceFrame gmBase N w s₁ s₂) :
    GmSliceFrame gmBase N w s s₂ :=
  ⟨h₂.frontier.trans h₁.frontier, fun a ha => (h₂.outside a ha).trans (h₁.outside a ha)⟩

end GmSliceFrame

/-! ## Section 2: Shared `GlobalMeta` arithmetic, word-fit, and `SlotStoreInv` helpers -/

/-- `GlobalMeta` always has at least one entry (`0 < globalMetaLen N`). -/
theorem zero_lt_globalMetaLen (N : ℕ) : 0 < globalMetaLen N := by
  simp only [globalMetaLen]; omega

/-- Word fit for `x ≤ max N 1` under `0 < w` and `N < 2 ^ w`. -/
theorem fits_of_le_max_n_one_gm {w N x : ℕ} (hw : 0 < w) (hN : N < 2 ^ w) (hx : x ≤ max N 1) :
    Fits w x :=
  (max_n_one_lt_two_pow_w hw le_rfl hN).of_le hx

/-- Word fit for `x ≤ globalMetaLen N` in the multi-bucket regime (`0 < bucketBits N`). -/
theorem fits_of_le_globalMetaLen_gm {w N x : ℕ} (hb_pos : 0 < bucketBits N) (hN : N < 2 ^ w)
    (hx : x ≤ globalMetaLen N) : Fits w x :=
  lt_of_le_of_lt (hx.trans (globalMetaLen_le_of_bucketBits_pos hb_pos)) hN

/-- Word fit for any small constant `c ≤ 8` in the multi-bucket regime (`0 < bucketBits N`). -/
theorem fits_const_of_bucketBits_pos {w N c : ℕ} (hb_pos : 0 < bucketBits N) (hN : N < 2 ^ w)
    (hc : c ≤ 8) : Fits w c :=
  lt_of_le_of_lt (hc.trans ((Nat.pow_le_pow_left (two_le_slabScale N) 3).trans
    ((Nat.le_mul_of_pos_left _ (numBuckets_pos N)).trans
      (numBuckets_mul_slabScale_cubed_le hb_pos)))) hN

theorem effBucketCap_eq_dirSlabs_mul_slabSize {n_max : ℕ} (hb : 0 < bucketBits n_max) :
    effBucketCap n_max = dirSlabsPerBucket n_max * slabSize n_max := by
  rw [effBucketCap_eq_four_mul_slabScale_cubed_of_pos hb, (slabSize_eq_sq_of_pos hb).1,
    dirSlabsPerBucket, ite_eq_right hb.ne']
  ring

private theorem dirSlabsPerBucket_pos_of_pos {n_max : ℕ} (hb : 0 < bucketBits n_max) :
    0 < dirSlabsPerBucket n_max := by
  have := two_le_slabScale n_max
  simp only [dirSlabsPerBucket, ite_eq_right hb.ne']; omega

/-- A non-empty bucket in the multi-bucket regime always has at least one tail item
(`1 ≤ gm (gmRIdx b)`). -/
theorem pos_gmRIdx_of_pos_bCount {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb_pos : 0 < bucketBits n_max) (hinv : SlotStoreInv n_max gm)
    (hb : b < numBuckets n_max) (hbc : 1 ≤ bCount n_max gm b) :
    1 ≤ gm (gmRIdx b) := by
  have := (hinv.multi_r_bounds hb_pos b hb).2
  simp only [bCount, hb_pos.ne', ↓reduceIte, hb] at hbc
  grind

/-- Multi-bucket `GlobalMeta` index and capacity bounds for bucket `b` under `SlotStoreInv`. -/
private theorem multi_bCount_bounds {N b : ℕ} {gm : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N) (hinv : SlotStoreInv N gm) :
    4 + 3 * b < globalMetaLen N ∧ 4 + 3 * b + 1 < globalMetaLen N ∧
      gm (4 + 3 * b) * slabSize N + gm (4 + 3 * b + 1) = bCount N gm b ∧
      gm (4 + 3 * b) * slabSize N + gm (4 + 3 * b + 1) ≤ N ∧
      gm (4 + 3 * b) * slabSize N ≤ N := by
  have hbc : gm (4 + 3 * b) * slabSize N + gm (4 + 3 * b + 1) = bCount N gm b := by
    simp only [bCount, hb_pos.ne', ↓reduceIte, hb, gmQIdx, gmRIdx]
  have hle := bCount_le_n_max hinv b
  exact ⟨gmQIdx_lt hb_pos hb, gmRIdx_lt hb_pos hb, hbc, by omega, by omega⟩

/-- In the multi-bucket regime, every active tail pointer is at most `N - 1`. -/
private theorem SlotStoreInv.tailPtr_le_sub_one {N b r : ℕ} {gm : ℕ → ℕ}
    (hinv : SlotStoreInv N gm) (hb_pos : 0 < bucketBits N)
    (hb : b < numBuckets N) (hr : r < gm (gmRIdx b)) :
    gm (gmTailPtrIdx N b r) ≤ N - 1 := by
  have ht_lt := (hinv.multi_tail hb_pos).ptr_lt b hb r hr
  rw [← (hinv.multi_tail hb_pos).ntails_eq] at ht_lt
  have := hinv.multi_total_le hb_pos
  have := one_le_n_max_of_bucketBits_pos hb_pos
  wram_omega [ht_lt]

/-- In a bucket whose full slabs hold at least `effBucketCap` items, the last directory slot is
in range of `GlobalMeta`, stores the bucket's last directory slab, and that slab is below the
slab-pool capacity. -/
private theorem SlotStoreInv.lastDirSlab_ptr {n_max : ℕ} {gm : ℕ → ℕ} (hinv : SlotStoreInv n_max gm)
    (hb_pos : 0 < bucketBits n_max) {b : ℕ} (hb : b < numBuckets n_max)
    (hcap : effBucketCap n_max ≤ gm (gmQIdx b) * slabSize n_max) :
    gmSlabDirBase n_max + b * dirSlabsPerBucket n_max + (dirSlabsPerBucket n_max - 1) <
        globalMetaLen n_max ∧
      gm (gmSlabDirBase n_max + b * dirSlabsPerBucket n_max + (dirSlabsPerBucket n_max - 1)) =
        slabPtrOf n_max gm b (dirSlabsPerBucket n_max - 1) ∧
      gmSlabMetaBase n_max + 4 * slabPtrOf n_max gm b (dirSlabsPerBucket n_max - 1) + 3 <
        globalMetaLen n_max := by
  have hdir_pos := dirSlabsPerBucket_pos_of_pos hb_pos
  have hdir_le := Nat.le_of_mul_le_mul_right
    (effBucketCap_eq_dirSlabs_mul_slabSize hb_pos ▸ hcap) (slabSize_pos n_max)
  exact ⟨gmSlabDirIdx_lt hb_pos hb (by omega),
    (hinv.multi_slab hb_pos).dir_eq b hb _ (by omega) (by omega),
    gmSlabAboveIdx_lt hb_pos ((hinv.multi_slab hb_pos).ptr_lt_maxFullSlabs hb (by omega))⟩

/-! ## Section 3: Packed `GlobalMeta` slice primitives (`readGmSliceProg`, `writeGmSliceProg`) -/

/-- Read `GlobalMeta[idx]` from the `globalPtrBits`-packed slice described by `(gp, base)`. -/
@[expose] def readGmSliceProg : (GmParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((gp, base), idx) =>
    readPackedGenProg (((base, gp.offGM), (gp.gmBits, gp.w)), idx)

/-- Write `val` to `GlobalMeta[idx]` in the `globalPtrBits`-packed slice described by
`(gp, base)`. -/
@[expose] def writeGmSliceProg : ((GmParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((gp, base), idx), val) =>
    writePackedGenProg ((((base, gp.offGM), (gp.gmBits, gp.w)), idx), val)

theorem clientState_readGmSliceProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readGmSliceProg d) = s := by
  rcases d with ⟨⟨gp, base⟩, idx⟩
  rfl

theorem clientResult_readGmSliceProg {w N off base idx : ℕ} (s : Memory.State)
    (hidx : idx < globalMetaLen N) :
    (Memory.spec 0).clientResult s (readGmSliceProg ((mkGmParams w N off, base), idx)) =
      gmSliceAt (base + off) N w s.mem idx := by
  simp [readGmSliceProg, readPackedGenProg, gmSliceAt, hidx]

@[simp]
theorem memoryCost_readGmSliceProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readGmSliceProg d) s = 2 := by
  rcases d with ⟨⟨gp, base⟩, idx⟩
  rfl

@[simp]
theorem memoryCost_writeGmSliceProg (d : ((GmParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeGmSliceProg d) s = 4 := by
  rcases d with ⟨⟨⟨gp, base⟩, idx⟩, val⟩
  rfl

theorem gmSliceFrame_writeGmSliceProg {w N off base idx val : ℕ}
    (hw : 0 < w) (hidx : idx < globalMetaLen N) (s : Memory.State) :
    GmSliceFrame (base + off) N w s
      ((Memory.spec 0).clientState s
        (writeGmSliceProg (((mkGmParams w N off, base), idx), val))) :=
  ⟨rfl, fun _ ha => writePacked_outside hw s.mem hidx _ ha⟩

theorem gmSliceAt_writeGmSliceProg {w N off base idx val : ℕ}
    (hw : 0 < w) (hidx : idx < globalMetaLen N) (hval : val < 2 ^ globalPtrBits N)
    (s : Memory.State) :
    gmSliceAt (base + off) N w
        ((Memory.spec 0).clientState s
          (writeGmSliceProg (((mkGmParams w N off, base), idx), val))).mem =
      Function.update (gmSliceAt (base + off) N w s.mem) idx val :=
  readPacked_writePacked_bounded hw hidx hval s.mem

theorem gmSliceFrame_writeGmSliceProg_ite {w N off base idx val : ℕ}
    (P : Prop) [Decidable P] (hw : 0 < w) (hidx : P → idx < globalMetaLen N)
    (s : Memory.State) :
    GmSliceFrame (base + off) N w s ((Memory.spec 0).clientState s
      (if P then writeGmSliceProg (((mkGmParams w N off, base), idx), val)
        else pure () : Memory.Prog Unit)) := by
  split_ifs with hP
  exacts [gmSliceFrame_writeGmSliceProg hw (hidx hP) s, GmSliceFrame.refl s]

theorem gmSliceAt_writeGmSliceProg_ite {w N off base idx val : ℕ}
    (P : Prop) [Decidable P] (hw : 0 < w)
    (hidx : P → idx < globalMetaLen N) (hval : P → val < 2 ^ globalPtrBits N)
    (s : Memory.State) :
    gmSliceAt (base + off) N w ((Memory.spec 0).clientState s
        (if P then writeGmSliceProg (((mkGmParams w N off, base), idx), val)
          else pure () : Memory.Prog Unit)).mem =
      if P then Function.update (gmSliceAt (base + off) N w s.mem) idx val
      else gmSliceAt (base + off) N w s.mem := by
  split_ifs with hP
  exacts [gmSliceAt_writeGmSliceProg hw (hidx hP) (hval hP) s, rfl]

theorem realizesBounded_readGmSlice :
    RealizesBounded .exact readGmSliceProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((gp, base), idx) _ => GmEnv w gp base ∧ idx < globalMetaLen gp.nMax)
      (fun _ _ => 0) := by
  unfold readGmSliceProg
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨⟨gp, base⟩, idx⟩
  obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hidx⟩ := h
  exact ⟨globalMetaLen N, rfl, hw, globalPtrBits_le_of_lt_pow le_rfl hN, hidx, hfit⟩

theorem realizesBounded_writeGmSlice :
    RealizesBounded .exact writeGmSliceProg
      (WordEncoding.encode (α := ((GmParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (((gp, base), idx), _val) _ => GmEnv w gp base ∧ idx < globalMetaLen gp.nMax)
      (fun _ _ => 0) := by
  unfold writeGmSliceProg
  realize [realizesBounded_writePackedGen]
  rcases d with ⟨⟨⟨gp, base⟩, idx⟩, val⟩
  obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hidx⟩ := h
  exact ⟨globalMetaLen N, rfl, hw, globalPtrBits_le_of_lt_pow le_rfl hN, hidx, hfit⟩

theorem validProg_readGmSlice {w N off base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < globalMetaLen N) :
    ValidProg w (gmFrontier base off N w) s
      (readGmSliceProg ((mkGmParams w N off, base), idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx hf

theorem validProg_writeGmSlice {w N off base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hN : N < 2 ^ w) (hidx : idx < globalMetaLen N) :
    ValidProg w (gmFrontier base off N w) s
      (writeGmSliceProg (((mkGmParams w N off, base), idx), val)) :=
  fun ⟨hwf, hf⟩ =>
    validHistory_writePackedProg hw (globalPtrBits_le_of_lt_pow le_rfl hN) hidx hwf hf

attribute [local irreducible] ValidProg
attribute [local valid_prog]
  validProg_pure validProg_bind validProg_ite validProg_readGmSlice validProg_writeGmSlice

/-- Closes routine side goals left by `realize` over pure `GlobalMeta` programs: `GmEnv`
envelopes, `GlobalMeta` index bounds, small constants (`0`, `1` under `0 < w`; `2`, `3`, `4` under
`0 < bucketBits N`), and `Fits` bounds for indices `≤ globalMetaLen N` or values `≤ N`. Pass
proofs of `0 < w` and `N < 2 ^ w`, respectively. -/
scoped macro "gmSide " hw:term:max hN:term:max : tactic =>
  `(tactic| first
    | with_reducible assumption
    | with_reducible exact fits_zero _
    | with_reducible exact fits_one ($hw).ne'
    | with_reducible exact fits_const_of_bucketBits_pos (c := 2) ‹_› $hN (by decide)
    | with_reducible exact fits_const_of_bucketBits_pos (c := 3) ‹_› $hN (by decide)
    | with_reducible exact fits_const_of_bucketBits_pos (c := 4) ‹_› $hN (by decide)
    | with_reducible exact fits_of_le_globalMetaLen_gm ‹_› $hN (Nat.le_of_lt ‹_›)
    | with_reducible exact fits_of_le_max_n_one_gm $hw $hN (le_trans ‹_› (Nat.le_max_left _ 1))
    | (apply_assumption -symm -exfalso (transparency := .reducible) <;> with_reducible assumption)
    | (refine fits_of_le_globalMetaLen_gm ‹_› $hN (Nat.le_of_lt ?_)
       apply_assumption -symm -exfalso (transparency := .reducible) <;> with_reducible assumption))

/-! ## Section 4: `gmReadBucketCountProg` -/

/-- Read `bCount N gm b` from the `GlobalMeta` slice described by `(gp, base)`. -/
@[expose] def gmReadBucketCountProg : (GmParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((gp, base), b) =>
    if gp.bucketBits = 0 then
      readGmSliceProg ((gp, base), 0)
    else do
      let q_b ← readGmSliceProg ((gp, base), 4 + 3 * b)
      let r_b ← readGmSliceProg ((gp, base), 4 + 3 * b + 1)
      pure (q_b * gp.slabSize + r_b)

theorem clientState_gmReadBucketCountProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (gmReadBucketCountProg d) = s := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  dsimp only [gmReadBucketCountProg]
  split_ifs <;> rfl

theorem memoryCost_gmReadBucketCountProg_le (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmReadBucketCountProg d) s ≤ 4 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  prog_cost [gmReadBucketCountProg, memoryCost_readGmSliceProg]

theorem clientResult_gmReadBucketCountProg {w N off base b : ℕ} (s : Memory.State)
    (hb : b < numBuckets N) :
    (Memory.spec 0).clientResult s (gmReadBucketCountProg ((mkGmParams w N off, base), b)) =
      bCount N (gmSliceAt (base + off) N w s.mem) b := by
  dsimp +instances only [gmReadBucketCountProg, succinct_param_simps, bCount]
  by_cases hb0 : bucketBits N = 0
  · simpa only [hb0, ↓reduceIte, show b = 0 by simpa [numBuckets, hb0] using hb] using
      clientResult_readGmSliceProg (w := w) (off := off) (base := base) s (zero_lt_globalMetaLen N)
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hq : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
    have hr : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
    simp only [hb0, ↓reduceIte, hb, StateTransitionSpec.clientResult_bind,
      clientState_readGmSliceProg, clientResult_readGmSliceProg s hq,
      clientResult_readGmSliceProg s hr, StateTransitionSpec.clientResult_pure, gmQIdx, gmRIdx]

theorem realizesBounded_gmReadBucketCount :
    RealizesBounded .exact gmReadBucketCountProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((gp, base), b) s =>
        GmEnv w gp base ∧
        SlotStoreInv gp.nMax (gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem) ∧
        b < numBuckets gp.nMax)
      (fun _ _ => 0) := by
  unfold gmReadBucketCountProg
  realize [realizesBounded_readGmSlice]
  all_goals
    rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hwidth, hbound, rfl, hfit⟩, hinv, hb⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hwidth, hbound, rfl, hfit⟩
    have h0 := zero_lt_globalMetaLen N
    simp only [succinct_param_simps] at *
    try
      have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hc
      obtain ⟨hq, hr, -, hbc_le, -⟩ := multi_bCount_bounds hb_pos hb hinv
      try rw [clientState_readGmSliceProg] at *
      try rw [clientResult_readGmSliceProg s hq] at *
      try rw [clientResult_readGmSliceProg s hr] at *
    gmSide hwidth hbound

theorem validProg_gmReadBucketCount {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w) (hb : b < numBuckets N) :
    ValidProg w (gmFrontier base off N w) s
      (gmReadBucketCountProg ((mkGmParams w N off, base), b)) := by
  dsimp +instances only [gmReadBucketCountProg, succinct_param_simps]
  split_ifs with hb0
  · exact validProg_readGmSlice hw (zero_lt_globalMetaLen N)
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hq_lt : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
    have hr_lt : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
    valid_prog

/-! ## Section 5: `gmLastSlotOfProg` -/

/-- Resolve physical slot `slotOf N gm b (bCount N gm b - 1)` of the last item in a non-empty
bucket `b` (`1 ≤ bCount N gm b`) from the `GlobalMeta` slice `(gp, base)`. -/
@[expose] def gmLastSlotOfProg : (GmParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((gp, base), b) =>
    if gp.bucketBits = 0 then do
      let c ← readGmSliceProg ((gp, base), 0)
      pure (c - 1)
    else do
      let r_b ← readGmSliceProg ((gp, base), 4 + 3 * b + 1)
      let t_last ← readGmSliceProg ((gp, base), gp.gmTailPtrBase + (b * gp.tailCap + (r_b - 1)))
      pure (gp.nMaxSubOne - t_last)

theorem clientState_gmLastSlotOfProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (gmLastSlotOfProg d) = s := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  dsimp only [gmLastSlotOfProg]
  split_ifs <;> rfl

theorem memoryCost_gmLastSlotOfProg_le (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmLastSlotOfProg d) s ≤ 4 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  prog_cost [gmLastSlotOfProg, memoryCost_readGmSliceProg]

private theorem lastTailPtrIdx_lt_gm {N b : ℕ} {gm : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hinv : SlotStoreInv N gm) (hb : b < numBuckets N) :
    gmTailPtrBase N + (b * tailCapPerBucket N + (gm (4 + 3 * b + 1) - 1)) < globalMetaLen N :=
  gmTailPtrIdx_lt hb_pos hb (Nat.sub_lt_of_lt (hinv.multi_r_bounds hb_pos b hb).1)

theorem clientResult_gmLastSlotOfProg {w N off base b : ℕ} (s : Memory.State)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hb : b < numBuckets N)
    (hbc : 1 ≤ bCount N (gmSliceAt (base + off) N w s.mem) b) :
    (Memory.spec 0).clientResult s (gmLastSlotOfProg ((mkGmParams w N off, base), b)) =
      slotOf N (gmSliceAt (base + off) N w s.mem) b
        (bCount N (gmSliceAt (base + off) N w s.mem) b - 1) := by
  dsimp +instances only [gmLastSlotOfProg, succinct_param_simps, slotOf, bCount]
  by_cases hb0 : bucketBits N = 0
  · have hb_eq : b = 0 := by simpa [numBuckets, hb0] using hb
    simp only [hb0, ↓reduceIte, hb_eq, StateTransitionSpec.clientResult_bind,
      clientResult_readGmSliceProg s (zero_lt_globalMetaLen N),
      StateTransitionSpec.clientResult_pure]
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_pos := pos_gmRIdx_of_pos_bCount hb_pos hinv hb hbc
    have hr : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
    simp only [hb0, ↓reduceIte, hb, StateTransitionSpec.clientResult_bind,
      clientState_readGmSliceProg, clientResult_readGmSliceProg s hr,
      clientResult_readGmSliceProg s (lastTailPtrIdx_lt_gm hb_pos hinv hb),
      StateTransitionSpec.clientResult_pure, gmQIdx, gmRIdx, gmTailPtrIdx, gmTailPtrFlatIdx]
    rw [ite_eq_right (by wram_omega), Nat.add_sub_assoc (by wram_omega), Nat.add_sub_cancel_left]

theorem realizesBounded_gmLastSlotOf :
    RealizesBounded .exact gmLastSlotOfProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((gp, base), b) s =>
        GmEnv w gp base ∧
        SlotStoreInv gp.nMax (gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem) ∧
        b < numBuckets gp.nMax ∧
        1 ≤ bCount gp.nMax (gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem) b)
      (fun _ _ => 0) := by
  unfold gmLastSlotOfProg
  realize [realizesBounded_readGmSlice]
  all_goals
    rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hinv, hb, hbc⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    have h0 := zero_lt_globalMetaLen N
    simp only [succinct_param_simps] at *
    try
      have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hc
      have hr : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
      have hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (4 + 3 * b + 1) :=
        pos_gmRIdx_of_pos_bCount hb_pos hinv hb hbc
      have hptr := lastTailPtrIdx_lt_gm hb_pos hinv hb
      try simp only [clientState_readGmSliceProg] at *
      try rw [clientResult_readGmSliceProg s hr] at *
      try rw [clientResult_readGmSliceProg s hptr] at *
  all_goals try gmSide hw hN
  · simpa only [clientResult_readGmSliceProg s h0, bCount, hc, ↓reduceIte,
      show b = 0 by simpa [numBuckets, hc] using hb] using hbc
  · exact hinv.tailPtr_le_sub_one hb_pos hb (by wram_omega)

theorem validProg_gmLastSlotOf {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hb : b < numBuckets N) :
    ValidProg w (gmFrontier base off N w) s (gmLastSlotOfProg ((mkGmParams w N off, base), b)) := by
  dsimp +instances only [gmLastSlotOfProg, succinct_param_simps]
  split_ifs with hb0
  · exact validProg_bind (validProg_readGmSlice hw (zero_lt_globalMetaLen N)) (validProg_pure _)
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_lt : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
    valid_prog with [clientState_readGmSliceProg, clientResult_readGmSliceProg]
    exact lastTailPtrIdx_lt_gm hb_pos hinv hb

/-! ## Section 6: `gmResolveOvfStepProg` -/

/-- Single-step Phase-2 overflow slot resolver on the `GlobalMeta` slice `(gp, base)`, returning
`(slotOf N gm b j, p_next)` where `p_next` advances along `slabAbove` at full-slab boundaries
(`off = 0` and `j + 1 < q_b * slabSize N`). -/
@[expose] def gmResolveOvfStepProg : ((GmParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((gp, base), b), (j, p_cur)) => do
    let q_idx ← pure (4 + 3 * b)
    let q_b ← readGmSliceProg ((gp, base), q_idx)
    let qK ← pure (q_b * gp.slabSize)
    if j < qK then do
      let off ← pure (gp.slabSizeSubOne - j % gp.slabSize)
      let phys ← pure (p_cur * gp.slabSize + off)
      let z0 ← pure 0
      if off = z0 then do
        let j1 ← pure (j + 1)
        if j1 < qK then do
          let abv_idx ← pure (gp.gmSlabMetaBase + 4 * p_cur + 3)
          let p_next ← readGmSliceProg ((gp, base), abv_idx)
          pure (phys, p_next)
        else
          pure (phys, p_cur)
      else
        pure (phys, p_cur)
    else do
      let r ← pure (j - qK)
      let t_idx ← pure (gp.gmTailPtrBase + (b * gp.tailCap + r))
      let t ← readGmSliceProg ((gp, base), t_idx)
      let phys ← pure (gp.nMaxSubOne - t)
      pure (phys, p_cur)

theorem clientState_gmResolveOvfStepProg
    (d : ((GmParams × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (gmResolveOvfStepProg d) = s := by
  rcases d with ⟨⟨⟨gp, base⟩, b⟩, ⟨j, p_cur⟩⟩
  simp only [gmResolveOvfStepProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readGmSliceProg]
  split_ifs <;> simp only [StateTransitionSpec.clientState_bind, clientState_readGmSliceProg,
    StateTransitionSpec.clientState_pure]

theorem memoryCost_gmResolveOvfStepProg_pos
    (d : ((GmParams × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (gmResolveOvfStepProg d) s := by
  rcases d with ⟨⟨⟨gp, base⟩, b⟩, ⟨j, p_cur⟩⟩
  prog_cost [gmResolveOvfStepProg, memoryCost_readGmSliceProg]

theorem memoryCost_gmResolveOvfStepProg_le
    (d : ((GmParams × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (gmResolveOvfStepProg d) s ≤ 4 := by
  rcases d with ⟨⟨⟨gp, base⟩, b⟩, ⟨j, p_cur⟩⟩
  prog_cost [gmResolveOvfStepProg, clientState_readGmSliceProg, memoryCost_readGmSliceProg]

/-- Precondition for `gmResolveOvfStepProg`. -/
@[expose] def GmResolveOvfStepPre (w : ℕ) :
    ((GmParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((gp, base), b), (j, p_cur)), s =>
    let gm := gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem
    GmEnv w gp base ∧
    0 < bucketBits gp.nMax ∧
    b < numBuckets gp.nMax ∧
    j < bCount gp.nMax gm b ∧
    SlotStoreInv gp.nMax gm ∧
    (j < gm (gmQIdx b) * slabSize gp.nMax →
      p_cur = slabPtrOf gp.nMax gm b (j / slabSize gp.nMax))

private theorem gmResolveOvfStep_aboveIdx_lt {N : ℕ} {gm : ℕ → ℕ} {b j p_cur : ℕ}
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N) (hinv : SlotStoreInv N gm)
    (hp : j < gm (gmQIdx b) * slabSize N → p_cur = slabPtrOf N gm b (j / slabSize N))
    (hj1 : j + 1 < gm (gmQIdx b) * slabSize N) :
    gmSlabMetaBase N + 4 * p_cur + 3 < globalMetaLen N :=
  gmSlabAboveIdx_lt hb_pos (hp (Nat.lt_of_succ_lt hj1) ▸
    (hinv.multi_slab hb_pos).ptr_lt_maxFullSlabs hb
      ((Nat.div_lt_iff_lt_mul (slabSize_pos N)).2 (Nat.lt_of_succ_lt hj1)))

/-- Deterministic formula for `clientResult` of `gmResolveOvfStepProg`, depending on memory only
through `gm = gmSliceAt (base + off) N w s.mem`. -/
private theorem clientResult_gmResolveOvfStepProg_exact {w N off base b j p_cur : ℕ}
    (s : Memory.State) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hj_bc : j < bCount N (gmSliceAt (base + off) N w s.mem) b)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hp : j < gmSliceAt (base + off) N w s.mem (gmQIdx b) * slabSize N →
      p_cur = slabPtrOf N (gmSliceAt (base + off) N w s.mem) b (j / slabSize N)) :
    let gm := gmSliceAt (base + off) N w s.mem
    (Memory.spec 0).clientResult s
        (gmResolveOvfStepProg (((mkGmParams w N off, base), b), (j, p_cur))) =
      (slotOf N gm b j,
        if j < gm (gmQIdx b) * slabSize N ∧ slabSize N - 1 - j % slabSize N = 0 ∧
            j + 1 < gm (gmQIdx b) * slabSize N then
          gm (gmSlabAboveIdx N p_cur)
        else p_cur) := by
  have hq_lt : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
  simp only [gmResolveOvfStepProg, succinct_param_simps, pure_bind,
    StateTransitionSpec.clientResult_bind, clientState_readGmSliceProg,
    clientResult_readGmSliceProg s hq_lt, slotOf, hb_pos.ne', ↓reduceIte, gmQIdx]
  by_cases hj : j < gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N
  · simp only [hj, true_and, ↓reduceIte]
    by_cases h : slabSize N - 1 - j % slabSize N = 0 ∧
        j + 1 < gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N
    · have habv_lt := gmResolveOvfStep_aboveIdx_lt hb_pos hb hinv hp h.2
      simp only [h.1, h.2, and_self, ↓reduceIte, StateTransitionSpec.clientResult_bind,
        clientState_readGmSliceProg, clientResult_readGmSliceProg s habv_lt,
        StateTransitionSpec.clientResult_pure, gmSlabAboveIdx, ← hp hj]
    · simp only [h, ↓reduceIte]
      split_ifs <;> first
        | exact absurd ⟨‹_›, ‹_›⟩ h
        | simp only [StateTransitionSpec.clientResult_pure, hp hj]
  · have hptr_lt : gmTailPtrBase N + (b * tailCapPerBucket N +
        (j - gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N)) < globalMetaLen N :=
      gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc hj).2
    simp only [hj, false_and, ↓reduceIte, StateTransitionSpec.clientResult_bind,
      clientState_readGmSliceProg, clientResult_readGmSliceProg s hptr_lt,
      StateTransitionSpec.clientResult_pure, gmTailPtrIdx, gmTailPtrFlatIdx]

theorem clientResult_gmResolveOvfStepProg {w N off base b j p_cur : ℕ} (s : Memory.State)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hj_bc : j < bCount N (gmSliceAt (base + off) N w s.mem) b)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hp : j < gmSliceAt (base + off) N w s.mem (gmQIdx b) * slabSize N →
      p_cur = slabPtrOf N (gmSliceAt (base + off) N w s.mem) b (j / slabSize N)) :
    let gm := gmSliceAt (base + off) N w s.mem
    let res := (Memory.spec 0).clientResult s
      (gmResolveOvfStepProg (((mkGmParams w N off, base), b), (j, p_cur)))
    res.1 = slotOf N gm b j ∧
    (j + 1 < gm (gmQIdx b) * slabSize N →
      res.2 = slabPtrOf N gm b ((j + 1) / slabSize N)) := by
  intro gm res
  rw [show res = _ from clientResult_gmResolveOvfStepProg_exact s hb_pos hb hj_bc hinv hp]
  refine ⟨rfl, fun hj1 => ?_⟩
  have hK := slabSize_pos N
  have hj : j < gm (gmQIdx b) * slabSize N := by omega
  dsimp only [gm]
  split_ifs with h
  · rcases h with ⟨-, hoff, -⟩
    have hmul : (j / slabSize N + 1) * slabSize N = j + 1 := by
      rw [Nat.mul_comm]
      stride_omega
    rw [hp hj, (hinv.multi_slab hb_pos).above_eq b hb _
      ((Nat.div_lt_iff_lt_mul hK).2 hj) ((Nat.mul_lt_mul_right hK).mp (hmul ▸ hj1)),
      ← hmul, Nat.mul_div_cancel _ hK]
  · have hoff : slabSize N - 1 - j % slabSize N ≠ 0 := fun h0 => h ⟨hj, h0, hj1⟩
    rw [hp hj, show j + 1 = (j % slabSize N + 1) + slabSize N * (j / slabSize N) by stride_omega,
      Nat.add_mul_div_left _ _ hK,
      Nat.div_eq_of_lt (by omega : j % slabSize N + 1 < slabSize N), Nat.zero_add]

/-- Cross-width agreement for `gmResolveOvfStepProg`: two slices with equal `gmSliceAt` produce
the exact same `(phys, p_next)` pair regardless of word width or base offset. -/
theorem clientResult_gmResolveOvfStepProg_congr
    {w₁ w₂ N off₁ off₂ base₁ base₂ b j p_cur : ℕ} {s₁ s₂ : Memory.State}
    (hgm : gmSliceAt (base₁ + off₁) N w₁ s₁.mem = gmSliceAt (base₂ + off₂) N w₂ s₂.mem)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hj_bc : j < bCount N (gmSliceAt (base₁ + off₁) N w₁ s₁.mem) b)
    (hinv : SlotStoreInv N (gmSliceAt (base₁ + off₁) N w₁ s₁.mem))
    (hp : j < gmSliceAt (base₁ + off₁) N w₁ s₁.mem (gmQIdx b) * slabSize N →
      p_cur = slabPtrOf N (gmSliceAt (base₁ + off₁) N w₁ s₁.mem) b (j / slabSize N)) :
    (Memory.spec 0).clientResult s₁
        (gmResolveOvfStepProg (((mkGmParams w₁ N off₁, base₁), b), (j, p_cur))) =
      (Memory.spec 0).clientResult s₂
        (gmResolveOvfStepProg (((mkGmParams w₂ N off₂, base₂), b), (j, p_cur))) := by
  rw [clientResult_gmResolveOvfStepProg_exact s₁ hb_pos hb hj_bc hinv hp,
    clientResult_gmResolveOvfStepProg_exact s₂ hb_pos hb (hgm ▸ hj_bc) (hgm ▸ hinv) (hgm ▸ hp),
    hgm]

theorem realizesBounded_gmResolveOvfStep :
    RealizesBounded .exact gmResolveOvfStepProg
      (WordEncoding.encode (α := ((GmParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      GmResolveOvfStepPre
      (fun _ _ => 0) := by
  unfold gmResolveOvfStepProg
  realize [realizesBounded_readGmSlice]
  all_goals
    rcases d with ⟨⟨⟨gp, base⟩, b⟩, ⟨j, p_cur⟩⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hb_pos, hb, hj_bc, hinv, hp⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    have hK := slabSize_pos N
    simp only [succinct_param_simps] at *
    obtain ⟨hq_lt, -, -, -, hqK_le⟩ := multi_bCount_bounds hb_pos hb hinv
    try simp only [clientState_readGmSliceProg] at *
    try rw [clientResult_readGmSliceProg s hq_lt] at *
    try have := gmResolveOvfStep_aboveIdx_lt hb_pos hb hinv hp ‹_›
    try have hptr_lt : gmTailPtrBase N + (b * tailCapPerBucket N +
        (j - gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N)) < globalMetaLen N :=
      gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc ‹_›).2
  all_goals try gmSide hw hN
  · exact hK.ne'
  · exact Nat.le_sub_one_of_lt (Nat.mod_lt j hK)
  · have hp_lt := (hinv.multi_slab hb_pos).ptr_lt b hb _ ((Nat.div_lt_iff_lt_mul hK).2 hc)
    rw [← hp hc, ← (hinv.multi_slab hb_pos).nslabs_eq] at hp_lt
    exact fits_of_le_max_n_one_gm hw hN (by stride_omega [hinv.multi_total_le hb_pos])
  · exact fits_of_le_max_n_one_gm hw hN (by wram_omega [bCount_le_n_max hinv b])
  · omega
  · rw [clientResult_readGmSliceProg s hptr_lt]
    exact hinv.tailPtr_le_sub_one hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc hc).1

theorem validProg_gmResolveOvfStep {w N off base b j p_cur : ℕ} {s : Memory.State}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hj_bc : j < bCount N (gmSliceAt (base + off) N w s.mem) b)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hp : j < gmSliceAt (base + off) N w s.mem (gmQIdx b) * slabSize N →
      p_cur = slabPtrOf N (gmSliceAt (base + off) N w s.mem) b (j / slabSize N)) :
    ValidProg w (gmFrontier base off N w) s
      (gmResolveOvfStepProg (((mkGmParams w N off, base), b), (j, p_cur))) := by
  have hq_lt : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
  simp only [gmResolveOvfStepProg, succinct_param_simps, pure_bind]
  valid_prog with [clientState_readGmSliceProg, clientResult_readGmSliceProg]
  · exact gmResolveOvfStep_aboveIdx_lt hb_pos hb hinv hp ‹_›
  · exact gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc ‹_›).2

/-! ## Section 7: `gmInitOvfSearchProg` -/

/-- Initialize `(p_init, fuel)` for Phase-2 overflow search of bucket `b` on the `GlobalMeta`
slice `(gp, base)`. -/
@[expose] def gmInitOvfSearchProg : (GmParams × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((gp, base), b) => do
    let q_idx ← pure (4 + 3 * b)
    let q_b ← readGmSliceProg ((gp, base), q_idx)
    let r_idx ← pure (q_idx + 1)
    let r_b ← readGmSliceProg ((gp, base), r_idx)
    let qK ← pure (q_b * gp.slabSize)
    let c ← pure (qK + r_b)
    let cap ← pure gp.minCap
    let z0 ← pure 0
    if cap < c then do
      let fuel ← pure (c - cap)
      if cap < qK then do
        let dir_idx ← pure (gp.gmSlabDirBase + b * gp.dirSlabs + gp.dirSlabsSubOne)
        let p_prev ← readGmSliceProg ((gp, base), dir_idx)
        let abv_idx ← pure (gp.gmSlabMetaBase + 4 * p_prev + 3)
        let p_init ← readGmSliceProg ((gp, base), abv_idx)
        pure (p_init, fuel)
      else
        pure (z0, fuel)
    else
      pure (z0, z0)

theorem clientState_gmInitOvfSearchProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (gmInitOvfSearchProg d) = s := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  simp only [gmInitOvfSearchProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_readGmSliceProg]
  split_ifs <;> simp only [StateTransitionSpec.clientState_bind, clientState_readGmSliceProg,
    StateTransitionSpec.clientState_pure]

theorem memoryCost_gmInitOvfSearchProg_le (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmInitOvfSearchProg d) s ≤ 8 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  prog_cost [gmInitOvfSearchProg, clientState_readGmSliceProg, memoryCost_readGmSliceProg]

/-- Deterministic formula for `clientResult` of `gmInitOvfSearchProg`, depending on memory only
through `gm = gmSliceAt (base + off) N w s.mem`. -/
private theorem clientResult_gmInitOvfSearchProg_exact {w N off base b : ℕ} (s : Memory.State)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem)) :
    let gm := gmSliceAt (base + off) N w s.mem
    (Memory.spec 0).clientResult s (gmInitOvfSearchProg ((mkGmParams w N off, base), b)) =
      (if effBucketCap N < bCount N gm b ∧ effBucketCap N < gm (gmQIdx b) * slabSize N then
          slabPtrOf N gm b (effBucketCap N / slabSize N)
        else 0,
        bCount N gm b - effBucketCap N) := by
  obtain ⟨hq_lt, hr_lt, hbc_eq, hbc_le, -⟩ := multi_bCount_bounds hb_pos hb hinv
  dsimp +instances only [gmInitOvfSearchProg, succinct_param_simps]
  simp only [pure_bind, StateTransitionSpec.clientResult_bind, clientState_readGmSliceProg,
    clientResult_readGmSliceProg s hq_lt, clientResult_readGmSliceProg s hr_lt, hbc_eq]
  by_cases hcap_c : min N (effBucketCap N) < bCount N (gmSliceAt (base + off) N w s.mem) b
  · rw [ite_eq_left hcap_c, min_eq_right (by omega)]
    have hcap_c' : effBucketCap N < bCount N (gmSliceAt (base + off) N w s.mem) b := by omega
    by_cases hcap_q : effBucketCap N < gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N
    · have hcap_dir := effBucketCap_eq_dirSlabs_mul_slabSize hb_pos
      obtain ⟨hdir_lt, hp_eq, habv_lt⟩ := hinv.lastDirSlab_ptr hb_pos hb hcap_q.le
      simp only [hcap_c', hcap_q, and_self, ↓reduceIte, StateTransitionSpec.clientResult_bind,
        clientState_readGmSliceProg, clientResult_readGmSliceProg s hdir_lt, hp_eq,
        clientResult_readGmSliceProg s habv_lt, StateTransitionSpec.clientResult_pure, gmQIdx]
      congr 1
      have hdir_lt_q := (Nat.mul_lt_mul_right (slabSize_pos N)).mp (hcap_dir ▸ hcap_q)
      rw [show gmSlabMetaBase N + 4 * _ + 3 = gmSlabAboveIdx N _ from rfl,
        (hinv.multi_slab hb_pos).above_eq b hb _
          (by wram_omega [dirSlabsPerBucket_pos_of_pos hb_pos])
          (by wram_omega [dirSlabsPerBucket_pos_of_pos hb_pos]),
        Nat.sub_add_cancel (dirSlabsPerBucket_pos_of_pos hb_pos),
        hcap_dir, Nat.mul_div_cancel _ (slabSize_pos N)]
    · simp only [hcap_q, and_false, ↓reduceIte, StateTransitionSpec.clientResult_pure, gmQIdx]
  · simp only [hcap_c, ↓reduceIte, StateTransitionSpec.clientResult_pure]
    exact Prod.ext (by rw [ite_eq_right (by omega)]) (by omega)

theorem clientResult_gmInitOvfSearchProg {w N off base b : ℕ} (s : Memory.State)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem)) :
    let gm := gmSliceAt (base + off) N w s.mem
    let res := (Memory.spec 0).clientResult s (gmInitOvfSearchProg ((mkGmParams w N off, base), b))
    res.2 = bCount N gm b - effBucketCap N ∧
    (effBucketCap N < bCount N gm b →
      effBucketCap N < gm (gmQIdx b) * slabSize N →
      res.1 = slabPtrOf N gm b (effBucketCap N / slabSize N)) := by
  rw [clientResult_gmInitOvfSearchProg_exact s hb_pos hb hinv]
  exact ⟨rfl, fun hc hq => by simp only [hc, hq, and_self, ↓reduceIte]⟩

/-- Cross-width agreement for `gmInitOvfSearchProg`: two slices with equal `gmSliceAt` produce the
exact same `(p_init, fuel)` pair regardless of word width or base offset. -/
theorem clientResult_gmInitOvfSearchProg_congr
    {w₁ w₂ N off₁ off₂ base₁ base₂ b : ℕ} {s₁ s₂ : Memory.State}
    (hgm : gmSliceAt (base₁ + off₁) N w₁ s₁.mem = gmSliceAt (base₂ + off₂) N w₂ s₂.mem)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hinv : SlotStoreInv N (gmSliceAt (base₁ + off₁) N w₁ s₁.mem)) :
    (Memory.spec 0).clientResult s₁ (gmInitOvfSearchProg ((mkGmParams w₁ N off₁, base₁), b)) =
      (Memory.spec 0).clientResult s₂ (gmInitOvfSearchProg ((mkGmParams w₂ N off₂, base₂), b)) := by
  rw [clientResult_gmInitOvfSearchProg_exact s₁ hb_pos hb hinv,
    clientResult_gmInitOvfSearchProg_exact s₂ hb_pos hb (hgm ▸ hinv), hgm]

private theorem gmInitOvfSearch_aboveIdx_lt {w N off base b : ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem))
    (hc : min N (effBucketCap N) <
      gmSliceAt (base + off) N w s.mem (4 + 3 * b) * slabSize N) :
    gmSlabMetaBase N + 4 * (Memory.spec 0).clientResult s
        (readGmSliceProg ((mkGmParams w N off, base),
          gmSlabDirBase N + b * dirSlabsPerBucket N + (dirSlabsPerBucket N - 1))) + 3 <
      globalMetaLen N := by
  have hqK_le := (multi_bCount_bounds hb_pos hb hinv).2.2.2.2
  obtain ⟨hdir_lt, hp_eq, habv_lt⟩ := hinv.lastDirSlab_ptr hb_pos hb (by wram_omega)
  simpa only [clientResult_readGmSliceProg s hdir_lt, hp_eq] using habv_lt

theorem realizesBounded_gmInitOvfSearch :
    RealizesBounded .exact gmInitOvfSearchProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((gp, base), b) s =>
        GmEnv w gp base ∧
        0 < bucketBits gp.nMax ∧
        b < numBuckets gp.nMax ∧
        SlotStoreInv gp.nMax (gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem))
      (fun _ _ => 0) := by
  unfold gmInitOvfSearchProg
  realize [realizesBounded_readGmSlice]
  all_goals
    rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hb_pos, hb, hinv⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    simp only [succinct_param_simps] at *
    obtain ⟨hq_lt, hr_lt, -, hbc_le, hqK_le⟩ := multi_bCount_bounds hb_pos hb hinv
    have hdir_lt : gmSlabDirBase N + b * dirSlabsPerBucket N + (dirSlabsPerBucket N - 1) <
        globalMetaLen N :=
      gmSlabDirIdx_lt hb_pos hb (Nat.sub_lt (dirSlabsPerBucket_pos_of_pos hb_pos) Nat.zero_lt_one)
    try simp only [clientState_readGmSliceProg] at *
    try rw [clientResult_readGmSliceProg s hq_lt] at *
    try rw [clientResult_readGmSliceProg s hr_lt] at *
    try have := gmInitOvfSearch_aboveIdx_lt hb_pos hb hinv ‹_›
  all_goals try gmSide hw hN
  exact le_of_lt hc

theorem validProg_gmInitOvfSearch {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hinv : SlotStoreInv N (gmSliceAt (base + off) N w s.mem)) :
    ValidProg w (gmFrontier base off N w) s
      (gmInitOvfSearchProg ((mkGmParams w N off, base), b)) := by
  obtain ⟨hq_lt, hr_lt, hbc_eq, hbc_le, -⟩ := multi_bCount_bounds hb_pos hb hinv
  simp only [gmInitOvfSearchProg, succinct_param_simps, pure_bind]
  valid_prog with [clientState_readGmSliceProg, clientResult_readGmSliceProg, hbc_eq]
  · exact (hinv.lastDirSlab_ptr hb_pos hb (by wram_omega)).1
  · exact gmInitOvfSearch_aboveIdx_lt hb_pos hb hinv ‹_›

end Cslib.DataStructure.Dictionary.WordRAM.Succinct

end
