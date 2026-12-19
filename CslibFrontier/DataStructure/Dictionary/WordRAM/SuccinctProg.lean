/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctGmOps
import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# `Memory.Prog` Dictionary Array Accessors and Slot Resolution via `realize`

This module builds on the shared `Memory.Prog` bit-packed array primitives (`readPackedProg`,
`writePackedProg`, `realizes_readPackedGen`, `realizes_writePackedGen` in
`CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg`) to wrap the four dictionary
arrays (`Quotients`, `Values`, `LocalMeta`, `GlobalMeta`) as `Memory.Prog` operations with uniform
`Realizes .exact` certificates, provides the zero-overhead `dpToGmParams` projection into the
shared pure-`GlobalMeta` operations in `SuccinctGmOps`, and realizes `resolveIndexedSlotProg` via
the `realize` tactic.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DictParams`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.mkDictParams`: 36-word runtime register block
  holding precomputed layout parameters for parameter-free `Realizes` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.dpToGmParams`: reducible 16-word projection
  from `DictParams` to `GmParams` for calling shared pure-`GlobalMeta` operations in
  `SuccinctGmOps`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DictEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DictEnvGen`: common entry envelopes for
  dictionary `Memory.Prog` subroutines.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readQuotProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeQuotProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readValProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeValProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readLMProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readGMProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeGMProg`: typed `Memory.Prog` read/write
  accessors for the four packed dictionary arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.resolveIndexedSlotProg`: `Memory.Prog`
  operation translating a bucket-local index `j` into physical slot `slotOf n_max gm b j`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_resolveIndexedSlotGen`: uniform
  `Realizes` certificate for `resolveIndexedSlotGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeQuotProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeValProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeGMProg_effect`: pure logical array update
  lemmas for the four packed dictionary arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.GmFrame`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmFrame_writeGMProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmAt_writeGMProg`: the frame of a run that
  writes only `GlobalMeta` (chained with `GmFrame.trans`, turned into the six-part `_effect` form
  by `GmFrame.effect`) and the frame and `gmAt` update of one `writeGMProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.memoryCost_bind_of_clientState_eq`: memory
  charges of `p >>= k` after a state-preserving prefix `p`, in `do`-block form.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Memory charges of `p >>= k` when `p` leaves the state unchanged (for example, a run of reads):
the continuation is charged from the same state. Unlike `memoryCost_bind`, this is stated for
`>>=`, the form `do` blocks elaborate to, so it rewrites them directly. -/
theorem memoryCost_bind_of_clientState_eq {α β : Type} {p : Memory.Prog α} {s : Memory.State}
    (hp : (Memory.spec 0).clientState s p = s) (k : α → Memory.Prog β) :
    memoryCost (p >>= k) s =
      memoryCost p s + memoryCost (k ((Memory.spec 0).clientResult s p)) s :=
  (memoryCost_bind p k s).trans (by rw [hp])

/-! ## Section 1: Dictionary array `Memory.Prog` primitives (`Quot`, `Val`, `LM`, `GM`) -/

/-- Runtime register block of 36 precomputed dictionary layout parameters. -/
@[expose] def DictParams : Type := Fin 36 → ℕ

instance : WordEncoding DictParams := ⟨36, Function.Embedding.refl (Fin 36 → ℕ)⟩

/-- Construct the 36-word parameter vector for `(U, V, w, n_max, h_space)`. -/
@[expose] def mkDictParams (U V w n_max h_space : ℕ) : DictParams := fun i =>
  match i.val with
  | 0 => w
  | 1 => n_max
  | 2 => n_max - 1
  | 3 => offQuot h_space
  | 4 => quotientBits U n_max
  | 5 => offVal U w n_max h_space
  | 6 => valBits V
  | 7 => offLMSub U V w n_max h_space 0
  | 8 => offLMSub U V w n_max h_space 1
  | 9 => offLMSub U V w n_max h_space 2
  | 10 => offLMSub U V w n_max h_space 3
  | 11 => offLMSub U V w n_max h_space 4
  | 12 => offLMSub U V w n_max h_space 5
  | 13 => offLMSub U V w n_max h_space 6
  | 14 => offLMSub U V w n_max h_space 7
  | 15 => offLMSub U V w n_max h_space 8
  | 16 => effBucketPosBits n_max
  | 17 => offGM U V w n_max h_space
  | 18 => globalPtrBits n_max
  | 19 => bucketBits n_max
  | 20 => 2 ^ bucketBits n_max - 1
  | 21 => slabSize n_max
  | 22 => slabSize n_max - 1
  | 23 => 2 * slabSize n_max
  | 24 => dirSlabsPerBucket n_max
  | 25 => dirSlabsPerBucket n_max - 1
  | 26 => tailCapPerBucket n_max
  | 27 => gmSlabDirBase n_max
  | 28 => gmTailPtrBase n_max
  | 29 => gmTailOwnerBase n_max
  | 30 => gmSlabMetaBase n_max
  | 31 => numMicroPerBucket n_max
  | 32 => min n_max (effBucketCap n_max)
  | 33 => U
  | 34 => V
  | 35 => h_space
  | _ => 0

/-- Word width `w` in `DictParams`. -/
@[expose] def dpW (dp : DictParams) : ℕ := dp ⟨0, by decide⟩
/-- Maximum capacity `n_max` in `DictParams`. -/
@[expose] def dpNMax (dp : DictParams) : ℕ := dp ⟨1, by decide⟩
/-- Precomputed `n_max - 1` in `DictParams`. -/
@[expose] def dpNMaxSubOne (dp : DictParams) : ℕ := dp ⟨2, by decide⟩
/-- Quotient array word offset `offQuot h_space` in `DictParams`. -/
@[expose] def dpOffQuot (dp : DictParams) : ℕ := dp ⟨3, by decide⟩
/-- Quotient bit width `quotientBits U n_max` in `DictParams`. -/
@[expose] def dpQuotBits (dp : DictParams) : ℕ := dp ⟨4, by decide⟩
/-- Value array word offset `offVal U w n_max h_space` in `DictParams`. -/
@[expose] def dpOffVal (dp : DictParams) : ℕ := dp ⟨5, by decide⟩
/-- Value bit width `valBits V` in `DictParams`. -/
@[expose] def dpValBits (dp : DictParams) : ℕ := dp ⟨6, by decide⟩
/-- Sub-array word offset `offLMSub U V w n_max h_space c` in `DictParams`. -/
@[expose] def dpOffLMSub (c : Fin 9) (dp : DictParams) : ℕ :=
  match c.val with
  | 0 => dp ⟨7, by decide⟩
  | 1 => dp ⟨8, by decide⟩
  | 2 => dp ⟨9, by decide⟩
  | 3 => dp ⟨10, by decide⟩
  | 4 => dp ⟨11, by decide⟩
  | 5 => dp ⟨12, by decide⟩
  | 6 => dp ⟨13, by decide⟩
  | 7 => dp ⟨14, by decide⟩
  | _ => dp ⟨15, by decide⟩
/-- Local metadata bit width `effBucketPosBits n_max` in `DictParams`. -/
@[expose] def dpLmBits (dp : DictParams) : ℕ := dp ⟨16, by decide⟩
/-- Global metadata word offset `offGM U V w n_max h_space` in `DictParams`. -/
@[expose] def dpOffGM (dp : DictParams) : ℕ := dp ⟨17, by decide⟩
/-- Global metadata pointer bit width `globalPtrBits n_max` in `DictParams`. -/
@[expose] def dpGmBits (dp : DictParams) : ℕ := dp ⟨18, by decide⟩
/-- Bucket index bit width `bucketBits n_max` in `DictParams`. -/
@[expose] def dpBucketBits (dp : DictParams) : ℕ := dp ⟨19, by decide⟩
/-- Bucket bitmask `2 ^ bucketBits n_max - 1` in `DictParams`. -/
@[expose] def dpBucketMask (dp : DictParams) : ℕ := dp ⟨20, by decide⟩
/-- Full-slab size `slabSize n_max` in `DictParams`. -/
@[expose] def dpSlabSize (dp : DictParams) : ℕ := dp ⟨21, by decide⟩
/-- Precomputed `slabSize n_max - 1` in `DictParams`. -/
@[expose] def dpSlabSizeSubOne (dp : DictParams) : ℕ := dp ⟨22, by decide⟩
/-- Precomputed `2 * slabSize n_max` in `DictParams`. -/
@[expose] def dpTwoSlabSize (dp : DictParams) : ℕ := dp ⟨23, by decide⟩
/-- Per-bucket slab directory size `dirSlabsPerBucket n_max` in `DictParams`. -/
@[expose] def dpDirSlabs (dp : DictParams) : ℕ := dp ⟨24, by decide⟩
/-- Precomputed `dirSlabsPerBucket n_max - 1` in `DictParams`. -/
@[expose] def dpDirSlabsSubOne (dp : DictParams) : ℕ := dp ⟨25, by decide⟩
/-- Per-bucket tail capacity `tailCapPerBucket n_max` in `DictParams`. -/
@[expose] def dpTailCap (dp : DictParams) : ℕ := dp ⟨26, by decide⟩
/-- Slab directory base index `gmSlabDirBase n_max` in `DictParams`. -/
@[expose] def dpGmSlabDirBase (dp : DictParams) : ℕ := dp ⟨27, by decide⟩
/-- Tail pointer base index `gmTailPtrBase n_max` in `DictParams`. -/
@[expose] def dpGmTailPtrBase (dp : DictParams) : ℕ := dp ⟨28, by decide⟩
/-- Tail owner base index `gmTailOwnerBase n_max` in `DictParams`. -/
@[expose] def dpGmTailOwnerBase (dp : DictParams) : ℕ := dp ⟨29, by decide⟩
/-- Slab metadata base index `gmSlabMetaBase n_max` in `DictParams`. -/
@[expose] def dpGmSlabMetaBase (dp : DictParams) : ℕ := dp ⟨30, by decide⟩
/-- Micro-buckets per bucket `numMicroPerBucket n_max` in `DictParams`. -/
@[expose] def dpNumMicro (dp : DictParams) : ℕ := dp ⟨31, by decide⟩
/-- Effective per-bucket slot cap `min n_max (effBucketCap n_max)` in `DictParams`. -/
@[expose] def dpMinCap (dp : DictParams) : ℕ := dp ⟨32, by decide⟩
/-- Key universe size `U` in `DictParams`. -/
@[expose] def dpU (dp : DictParams) : ℕ := dp ⟨33, by decide⟩
/-- Value universe size `V` in `DictParams`. -/
@[expose] def dpV (dp : DictParams) : ℕ := dp ⟨34, by decide⟩
/-- Hash block word count `h_space` in `DictParams`. -/
@[expose] def dpHSpace (dp : DictParams) : ℕ := dp ⟨35, by decide⟩

@[simp] theorem p_w_mk (U V w n_max h_space : ℕ) :
    dpW (mkDictParams U V w n_max h_space) = w := rfl
@[simp] theorem p_nMax_mk (U V w n_max h_space : ℕ) :
    dpNMax (mkDictParams U V w n_max h_space) = n_max := rfl
@[simp] theorem p_nMaxSubOne_mk (U V w n_max h_space : ℕ) :
    dpNMaxSubOne (mkDictParams U V w n_max h_space) = n_max - 1 := rfl
@[simp] theorem p_offQuot_mk (U V w n_max h_space : ℕ) :
    dpOffQuot (mkDictParams U V w n_max h_space) = offQuot h_space := rfl
@[simp] theorem p_quotBits_mk (U V w n_max h_space : ℕ) :
    dpQuotBits (mkDictParams U V w n_max h_space) = quotientBits U n_max := rfl
@[simp] theorem p_offVal_mk (U V w n_max h_space : ℕ) :
    dpOffVal (mkDictParams U V w n_max h_space) = offVal U w n_max h_space := rfl
@[simp] theorem p_valBits_mk (U V w n_max h_space : ℕ) :
    dpValBits (mkDictParams U V w n_max h_space) = valBits V := rfl
@[simp] theorem p_lmBits_mk (U V w n_max h_space : ℕ) :
    dpLmBits (mkDictParams U V w n_max h_space) = effBucketPosBits n_max := rfl
@[simp] theorem p_offGM_mk (U V w n_max h_space : ℕ) :
    dpOffGM (mkDictParams U V w n_max h_space) = offGM U V w n_max h_space := rfl
@[simp] theorem p_gmBits_mk (U V w n_max h_space : ℕ) :
    dpGmBits (mkDictParams U V w n_max h_space) = globalPtrBits n_max := rfl
@[simp] theorem p_bucketBits_mk (U V w n_max h_space : ℕ) :
    dpBucketBits (mkDictParams U V w n_max h_space) = bucketBits n_max := rfl
@[simp] theorem p_bucketMask_mk (U V w n_max h_space : ℕ) :
    dpBucketMask (mkDictParams U V w n_max h_space) = 2 ^ bucketBits n_max - 1 := rfl
@[simp] theorem p_slabSize_mk (U V w n_max h_space : ℕ) :
    dpSlabSize (mkDictParams U V w n_max h_space) = slabSize n_max := rfl
@[simp] theorem p_slabSizeSubOne_mk (U V w n_max h_space : ℕ) :
    dpSlabSizeSubOne (mkDictParams U V w n_max h_space) = slabSize n_max - 1 := rfl
@[simp] theorem p_twoSlabSize_mk (U V w n_max h_space : ℕ) :
    dpTwoSlabSize (mkDictParams U V w n_max h_space) = 2 * slabSize n_max := rfl
@[simp] theorem p_dirSlabs_mk (U V w n_max h_space : ℕ) :
    dpDirSlabs (mkDictParams U V w n_max h_space) = dirSlabsPerBucket n_max := rfl
@[simp] theorem p_dirSlabsSubOne_mk (U V w n_max h_space : ℕ) :
    dpDirSlabsSubOne (mkDictParams U V w n_max h_space) = dirSlabsPerBucket n_max - 1 := rfl
@[simp] theorem p_tailCap_mk (U V w n_max h_space : ℕ) :
    dpTailCap (mkDictParams U V w n_max h_space) = tailCapPerBucket n_max := rfl
@[simp] theorem p_gmSlabDirBase_mk (U V w n_max h_space : ℕ) :
    dpGmSlabDirBase (mkDictParams U V w n_max h_space) = gmSlabDirBase n_max := rfl
@[simp] theorem p_gmTailPtrBase_mk (U V w n_max h_space : ℕ) :
    dpGmTailPtrBase (mkDictParams U V w n_max h_space) = gmTailPtrBase n_max := rfl
@[simp] theorem p_gmTailOwnerBase_mk (U V w n_max h_space : ℕ) :
    dpGmTailOwnerBase (mkDictParams U V w n_max h_space) = gmTailOwnerBase n_max := rfl
@[simp] theorem p_gmSlabMetaBase_mk (U V w n_max h_space : ℕ) :
    dpGmSlabMetaBase (mkDictParams U V w n_max h_space) = gmSlabMetaBase n_max := rfl
@[simp] theorem p_numMicro_mk (U V w n_max h_space : ℕ) :
    dpNumMicro (mkDictParams U V w n_max h_space) = numMicroPerBucket n_max := rfl
@[simp] theorem p_minCap_mk (U V w n_max h_space : ℕ) :
    dpMinCap (mkDictParams U V w n_max h_space) = min n_max (effBucketCap n_max) := rfl
@[simp] theorem p_U_mk (U V w n_max h_space : ℕ) :
    dpU (mkDictParams U V w n_max h_space) = U := rfl
@[simp] theorem p_V_mk (U V w n_max h_space : ℕ) :
    dpV (mkDictParams U V w n_max h_space) = V := rfl
@[simp] theorem p_hSpace_mk (U V w n_max h_space : ℕ) :
    dpHSpace (mkDictParams U V w n_max h_space) = h_space := rfl
@[simp] theorem p_offLMSub_mk (U V w n_max h_space : ℕ) (c : Fin 9) :
    dpOffLMSub c (mkDictParams U V w n_max h_space) = offLMSub U V w n_max h_space c.val := by
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | c, hc⟩ <;> try rfl
  omega

attribute [succinct_param_simps]
  p_w_mk p_nMax_mk p_nMaxSubOne_mk p_offQuot_mk p_quotBits_mk p_offVal_mk p_valBits_mk p_lmBits_mk
  p_offGM_mk p_gmBits_mk p_bucketBits_mk p_bucketMask_mk p_slabSize_mk p_slabSizeSubOne_mk
  p_twoSlabSize_mk p_dirSlabs_mk p_dirSlabsSubOne_mk p_tailCap_mk p_gmSlabDirBase_mk
  p_gmTailPtrBase_mk p_gmTailOwnerBase_mk p_gmSlabMetaBase_mk p_numMicro_mk p_minCap_mk p_U_mk
  p_V_mk p_hSpace_mk p_offLMSub_mk

/-- Common entry envelope for dictionary `Memory.Prog` operations at `base`. -/
@[expose] def DictEnv (U V w n_max h_space : ℕ) (w' base : ℕ) : Prop :=
  w' = w ∧ Fits w (base + totalSpace U V w n_max h_space)

/-- Combined runtime parameter and memory envelope for parameter-free `Realizes` certificates. -/
structure DictEnvGen (w : ℕ) (dp : DictParams) (base : ℕ) : Prop where
  params : ∃ U V w₀ n_max h_space,
    0 < w₀ ∧ n_max ≤ U ∧ U < 2 ^ w₀ ∧ V ≤ 2 ^ w₀ ∧
    dp = mkDictParams U V w₀ n_max h_space
  env : DictEnv (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base

/-- The parameter bounds recorded by `DictEnvGen` for concrete parameters `mkDictParams`. -/
theorem dictEnvGen_mk_bounds {w' U V w n_max h_space base : ℕ}
    (h : DictEnvGen w' (mkDictParams U V w n_max h_space) base) :
    0 < w ∧ n_max ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w := by
  obtain ⟨U', V', w₀, n', _, hw, hnU, hU, hV, heq⟩ := h.params
  have hU' : U = U' := congrArg dpU heq
  have hV' : V = V' := congrArg dpV heq
  have hw' : w = w₀ := congrArg dpW heq
  have hn' : n_max = n' := congrArg dpNMax heq
  subst hU' hV' hw' hn'
  exact ⟨hw, hnU, hU, hV⟩

/-- Reducible 16-word projection from `DictParams` to `GmParams`. Indexing `dp` directly lets
`by realize` emit a zero-instruction register reindexing closed by `rfl`. -/
abbrev dpToGmParams (dp : DictParams) : GmParams where
  w := dp ⟨0, by decide⟩
  nMax := dp ⟨1, by decide⟩
  nMaxSubOne := dp ⟨2, by decide⟩
  offGM := dp ⟨17, by decide⟩
  gmBits := dp ⟨18, by decide⟩
  bucketBits := dp ⟨19, by decide⟩
  slabSize := dp ⟨21, by decide⟩
  slabSizeSubOne := dp ⟨22, by decide⟩
  dirSlabs := dp ⟨24, by decide⟩
  dirSlabsSubOne := dp ⟨25, by decide⟩
  tailCap := dp ⟨26, by decide⟩
  gmSlabDirBase := dp ⟨27, by decide⟩
  gmTailPtrBase := dp ⟨28, by decide⟩
  gmTailOwnerBase := dp ⟨29, by decide⟩
  gmSlabMetaBase := dp ⟨30, by decide⟩
  minCap := dp ⟨32, by decide⟩

@[simp, succinct_param_simps]
theorem dpToGmParams_mk (U V w n_max h_space : ℕ) :
    dpToGmParams (mkDictParams U V w n_max h_space) =
      mkGmParams w n_max (offGM U V w n_max h_space) := rfl

/-- `gmSliceAt` at `base + offGM U V w n_max h_space` is definitionally `gmAt`. -/
theorem gmSliceAt_dict_eq (base U V w n_max h_space : ℕ) (mem : ℕ → ℕ) :
    gmSliceAt (base + offGM U V w n_max h_space) n_max w mem =
      gmAt base U V w n_max h_space mem := rfl

theorem gmFrontier_dict_eq (U V w n_max h_space base : ℕ) :
    gmFrontier base (offGM U V w n_max h_space) n_max w =
      base + totalSpace U V w n_max h_space := by
  unfold gmFrontier; wram_omega

/-- Project a fixed-dictionary `DictEnvGen` into the slice-level `GmEnv` over `dpToGmParams dp`. -/
theorem DictEnvGen.toGmEnv {w : ℕ} {dp : DictParams} {base : ℕ} (h : DictEnvGen w dp base) :
    GmEnv w (dpToGmParams dp) base := by
  obtain ⟨⟨U, V, w₀, n_max, h_space, hw, hnU, hU, _, rfl⟩, rfl, hsp⟩ := h
  exact ⟨n_max, offGM U V w n_max h_space, hw, hnU.trans_lt hU, rfl,
    gmFrontier_dict_eq U V w n_max h_space base ▸ hsp⟩

/-- Base address `d.2.1` in a parameter-free dictionary read/bucket input `(dp, (base, idx))`. -/
@[succinct_param_simps]
abbrev dictReadBase (d : DictParams × (ℕ × ℕ)) : ℕ := d.2.1

/-- Slot, entry, or bucket index `d.2.2` in a parameter-free dictionary read/bucket input
`(dp, (base, idx))`. -/
@[succinct_param_simps]
abbrev dictReadIdx (d : DictParams × (ℕ × ℕ)) : ℕ := d.2.2

/-- Base address `d.2.1.1` in a parameter-free dictionary write/slot input
`(dp, ((base, idx), val))`. -/
@[succinct_param_simps]
abbrev dictWriteBase (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.1

/-- Primary slot or bucket index `d.2.1.2` in a parameter-free dictionary write/slot input
`(dp, ((base, idx), val))`. -/
@[succinct_param_simps]
abbrev dictWriteIdx (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.2

/-- Trailing value or local slot index `d.2.2` in a parameter-free dictionary write/slot input
`(dp, ((base, idx), val))`. -/
@[succinct_param_simps]
abbrev dictWriteVal (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.2

/-- Base address `d.1.1` of a left-nested dictionary input `((base, idx), extra)`. -/
@[succinct_param_simps]
abbrev dictArgBase {α β : Type} (d : (ℕ × α) × β) : ℕ := d.1.1

/-- Primary index `d.1.2` (bucket or slab index) of a left-nested dictionary input
`((base, idx), extra)`. -/
@[succinct_param_simps]
abbrev dictArgIdx {β : Type} (d : (ℕ × ℕ) × β) : ℕ := d.1.2

/-- Parameter-free `Memory.Prog` operation reading `Quotients[dictReadIdx d]` at
`base = dictReadBase d`. -/
@[expose] def readQuotGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog ℕ :=
  readPackedGenProg
    (((dictReadBase d, dpOffQuot d.1), (dpQuotBits d.1, dpW d.1)), dictReadIdx d)

/-- Read `Quotients[d.2]` at `base = d.1` in `Memory.Prog`. -/
@[expose] def readQuotProg (U w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  readPackedProg d.1 (offQuot h_space) (quotientBits U n_max) w d.2

@[simp] theorem readQuotGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    readQuotGenProg (mkDictParams U V w n_max h_space, d) =
      readQuotProg U w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation writing `dictWriteVal d` to
`Quotients[dictWriteIdx d]` at `base = dictWriteBase d`. -/
@[expose] def writeQuotGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  writePackedGenProg
    ((((dictWriteBase d, dpOffQuot d.1), (dpQuotBits d.1, dpW d.1)), dictWriteIdx d),
      dictWriteVal d)

/-- Write `val = d.2` to `Quotients[dictArgIdx d]` at `base = dictArgBase d` in `Memory.Prog`. -/
@[expose] def writeQuotProg (U w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedProg (dictArgBase d) (offQuot h_space) (quotientBits U n_max) w (dictArgIdx d) d.2

@[simp] theorem writeQuotGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    writeQuotGenProg (mkDictParams U V w n_max h_space, d) =
      writeQuotProg U w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation reading `Values[dictReadIdx d]` at
`base = dictReadBase d`. -/
@[expose] def readValGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog ℕ :=
  readPackedGenProg
    (((dictReadBase d, dpOffVal d.1), (dpValBits d.1, dpW d.1)), dictReadIdx d)

/-- Read `Values[d.2]` at `base = d.1` in `Memory.Prog`. -/
@[expose] def readValProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  readPackedProg d.1 (offVal U w n_max h_space) (valBits V) w d.2

@[simp] theorem readValGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    readValGenProg (mkDictParams U V w n_max h_space, d) =
      readValProg U V w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation writing `dictWriteVal d` to
`Values[dictWriteIdx d]` at `base = dictWriteBase d`. -/
@[expose] def writeValGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  writePackedGenProg
    ((((dictWriteBase d, dpOffVal d.1), (dpValBits d.1, dpW d.1)), dictWriteIdx d),
      dictWriteVal d)

/-- Write `val = d.2` to `Values[dictArgIdx d]` at `base = dictArgBase d` in `Memory.Prog`. -/
@[expose] def writeValProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedProg (dictArgBase d) (offVal U w n_max h_space) (valBits V) w (dictArgIdx d) d.2

@[simp] theorem writeValGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    writeValGenProg (mkDictParams U V w n_max h_space, d) =
      writeValProg U V w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation reading `LocalMeta[c, dictReadIdx d]` at
`base = dictReadBase d`. -/
@[expose] def readLMGenProg (c : Fin 9) (d : DictParams × (ℕ × ℕ)) : Memory.Prog ℕ :=
  readPackedGenProg
    (((dictReadBase d, dpOffLMSub c d.1), (dpLmBits d.1, dpW d.1)), dictReadIdx d)

/-- Read `LocalMeta[c, d.2]` at `base = d.1` in `Memory.Prog`. -/
@[expose] def readLMProg (U V w n_max h_space c : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  readPackedProg d.1 (offLMSub U V w n_max h_space c) (effBucketPosBits n_max) w d.2

@[simp] theorem readLMGenProg_mk (U V w n_max h_space : ℕ) (c : Fin 9) (d : ℕ × ℕ) :
    readLMGenProg c (mkDictParams U V w n_max h_space, d) =
      readLMProg U V w n_max h_space c.val d := by
  simp [readLMGenProg, readLMProg, readPackedGenProg]

/-- Parameter-free `Memory.Prog` operation writing `dictWriteVal d` to
`LocalMeta[c, dictWriteIdx d]` at `base = dictWriteBase d`. -/
@[expose] def writeLMGenProg (c : Fin 9) (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  writePackedGenProg
    ((((dictWriteBase d, dpOffLMSub c d.1), (dpLmBits d.1, dpW d.1)), dictWriteIdx d),
      dictWriteVal d)

/-- Write `val = d.2` to `LocalMeta[c, dictArgIdx d]` at `base = dictArgBase d` in
`Memory.Prog`. -/
@[expose] def writeLMProg (U V w n_max h_space c : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedProg (dictArgBase d) (offLMSub U V w n_max h_space c) (effBucketPosBits n_max) w
    (dictArgIdx d) d.2

@[simp] theorem writeLMGenProg_mk (U V w n_max h_space : ℕ) (c : Fin 9) (d : (ℕ × ℕ) × ℕ) :
    writeLMGenProg c (mkDictParams U V w n_max h_space, d) =
      writeLMProg U V w n_max h_space c.val d := by
  simp [writeLMGenProg, writeLMProg, writePackedGenProg]

/-- Parameter-free `Memory.Prog` operation reading `GlobalMeta[dictReadIdx d]` at
`base = dictReadBase d`. -/
@[expose] def readGMGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog ℕ :=
  readPackedGenProg
    (((dictReadBase d, dpOffGM d.1), (dpGmBits d.1, dpW d.1)), dictReadIdx d)

/-- Read `GlobalMeta[d.2]` at `base = d.1` in `Memory.Prog`. -/
@[expose] def readGMProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  readPackedProg d.1 (offGM U V w n_max h_space) (globalPtrBits n_max) w d.2

@[simp] theorem readGMGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    readGMGenProg (mkDictParams U V w n_max h_space, d) =
      readGMProg U V w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation writing `dictWriteVal d` to
`GlobalMeta[dictWriteIdx d]` at `base = dictWriteBase d`. -/
@[expose] def writeGMGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  writePackedGenProg
    ((((dictWriteBase d, dpOffGM d.1), (dpGmBits d.1, dpW d.1)), dictWriteIdx d),
      dictWriteVal d)

/-- Write `val = d.2` to `GlobalMeta[dictArgIdx d]` at `base = dictArgBase d` in `Memory.Prog`. -/
@[expose] def writeGMProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedProg (dictArgBase d) (offGM U V w n_max h_space) (globalPtrBits n_max) w
    (dictArgIdx d) d.2

@[simp] theorem writeGMGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    writeGMGenProg (mkDictParams U V w n_max h_space, d) =
      writeGMProg U V w n_max h_space d := rfl

/-- Parameter-free `Memory.Prog` operation resolving indexed local slot `j = dictWriteVal d` of
bucket `b = dictWriteIdx d` at `base = dictWriteBase d`. -/
@[expose] def resolveIndexedSlotGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  let base := dictWriteBase d
  let b := dictWriteIdx d
  let j := dictWriteVal d
  if dpBucketBits d.1 = 0 then
    pure j
  else do
    let q_b ← readGMGenProg (d.1, (base, 4 + 3 * b))
    if j < q_b * dpSlabSize d.1 then do
      let p ← readGMGenProg (d.1,
        (base, dpGmSlabDirBase d.1 + b * dpDirSlabs d.1 + j / dpSlabSize d.1))
      pure (p * dpSlabSize d.1 + (dpSlabSizeSubOne d.1 - j % dpSlabSize d.1))
    else do
      let t ← readGMGenProg (d.1,
        (base, dpGmTailPtrBase d.1 + (b * dpTailCap d.1 +
          (j - q_b * dpSlabSize d.1))))
      pure (dpNMaxSubOne d.1 - t)

/-- `Memory.Prog` operation resolving indexed local slot `j = d.2 < effBucketCap n_max` of bucket
`b = dictArgIdx d` at `base = dictArgBase d` to physical slot `slotOf n_max gm b j < n_max`. -/
@[expose] def resolveIndexedSlotProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  resolveIndexedSlotGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem resolveIndexedSlotGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    resolveIndexedSlotGenProg (mkDictParams U V w n_max h_space, d) =
      resolveIndexedSlotProg U V w n_max h_space d := rfl

/-- Helper tactic that simplifies all `DictParams` field accessors and primitive `Memory.Prog`
projections after `dp = mkDictParams U V w₀ n_max h_space` has been substituted. -/
scoped macro "simpDictParamsWith" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    try simp only [
      $extra,*,
      succinct_param_simps,
      readQuotGenProg_mk, writeQuotGenProg_mk, readValGenProg_mk, writeValGenProg_mk,
      readLMGenProg_mk, writeLMGenProg_mk, readGMGenProg_mk, writeGMGenProg_mk,
      resolveIndexedSlotGenProg_mk] at *)

/-- Run `realize` and simplify the dictionary parameters in every goal with the given extra
lemmas. The optional `using [certificates]` forwards method certificates to `realize`.
By default, split `d` as `⟨dp, d⟩` and unpack the `DictEnvGen` proof `h.1`. For other input
layouts, `cases pat from env` gives the pattern for `d` and the envelope proof after the split.
Both forms expose `U`, `V`, `w₀`, `n_max`, `h_space`, `hw`, `hnU`, `hU`, `hV` and `henv`. -/
scoped syntax "realizeDictWith" "[" Lean.Parser.Tactic.simpLemma,* "]"
    (" using " "[" term,* "]")? (" cases " Lean.Parser.Tactic.rcasesPatMed " from " term)? : tactic

macro_rules
  | `(tactic| realizeDictWith [$extra,*] $[using [$certificates,*]]? $[cases $pat from $env]?) => do
    let certificates := certificates.map (·.getElems) |>.getD #[]
    -- `realize` supplies the entry names `d` and `h` in each subgoal.
    let d := Lean.mkIdent `d
    let destruct ← match pat with
      | some pat => `(tactic| rcases $d:ident with $pat:rcasesPatMed)
      | none => `(tactic| rcases $d:ident with ⟨dp, $d:ident⟩)
    let env ← match env with
      | some env => pure env
      | none => `(term| ($(Lean.mkIdent `h):ident).1)
    -- Export just the envelope binders used by subsequent tactics.
    let U := Lean.mkIdent `U
    let V := Lean.mkIdent `V
    let w₀ := Lean.mkIdent `w₀
    let n_max := Lean.mkIdent `n_max
    let h_space := Lean.mkIdent `h_space
    let hw := Lean.mkIdent `hw
    let hnU := Lean.mkIdent `hnU
    let hU := Lean.mkIdent `hU
    let hV := Lean.mkIdent `hV
    let henv := Lean.mkIdent `henv
    `(tactic| (
      realize [$certificates,*]
      all_goals (
        $destruct:tactic
        obtain ⟨⟨$U:ident, $V:ident, $w₀:ident, $n_max:ident, $h_space:ident,
          $hw:ident, $hnU:ident, $hU:ident, $hV:ident, hparams⟩, $henv:ident⟩ := $env
        subst hparams
        simpDictParamsWith [$extra,*]
      )))

/-- Helper tactic for parameter-free `Realizes` proofs over `DictParams × D`:
runs `realize` and unpacks `d = (dp, d)` and `DictEnvGen` (`h.1`) in every resulting goal.
Optional `using [certificates]` supplies local method certificates. -/
scoped syntax "realizeDict" (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| realizeDict $[using [$certificates,*]]?) => do
    let certificates := certificates.map (·.getElems) |>.getD #[]
    `(tactic| realizeDictWith [p_w_mk] using [$certificates,*])

/-- Shared `Realizes` side-goal helper reducing a `DictEnvGen` envelope and array index bound to
the `readPackedGenProg` / `writePackedGenProg` precondition. -/
private theorem packedPre_of_dictEnv {w' base idx : ℕ} {dp : DictParams}
    {off bits len : DictParams → ℕ}
    (h : DictEnvGen w' dp base) (hidx : idx < len dp)
    (hbits : ∀ U V w₀ n_max h_space, 0 < w₀ → n_max ≤ U → U < 2 ^ w₀ → V ≤ 2 ^ w₀ →
      let dp' := mkDictParams U V w₀ n_max h_space
      bits dp' ≤ w₀ ∧
        base + off dp' + packedWords (len dp') (bits dp') w₀ ≤
          base + totalSpace U V w₀ n_max h_space) :
    ∃ N, w' = dpW dp ∧ 0 < w' ∧ bits dp ≤ w' ∧ idx < N ∧
      Fits w' (base + off dp + packedWords N (bits dp) w') := by
  obtain ⟨⟨U, V, w₀, n_max, h_space, hw, hnU, hU, hV, rfl⟩, hweq, hspace⟩ := h
  dsimp only [p_w_mk] at hweq
  subst hweq
  obtain ⟨hb, hsp⟩ := hbits U V w' n_max h_space hw hnU hU hV
  exact ⟨len _, rfl, hw, hb, hidx, hspace.of_le hsp⟩

theorem realizes_readQuotGen :
    Realizes .exact readQuotGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w' (dp, (base, idx)) _ => DictEnvGen w' dp base ∧ idx < dpNMax dp)
      (fun _ _ => 0) := by
  unfold readQuotGenProg; realize [realizes_readPackedGen]
  exact packedPre_of_dictEnv (off := dpOffQuot) (bits := dpQuotBits) (len := dpNMax) h.1 h.2
    fun _ _ _ _ _ _ _ hU _ =>
      ⟨quotientBits_le_of_le_pow hU.le, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_writeQuotGen :
    Realizes .exact writeQuotGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w' (dp, ((base, idx), _val)) _ => DictEnvGen w' dp base ∧ idx < dpNMax dp)
      (fun _ _ => 0) := by
  unfold writeQuotGenProg; realize [realizes_writePackedGen]
  exact packedPre_of_dictEnv (off := dpOffQuot) (bits := dpQuotBits) (len := dpNMax) h.1 h.2
    fun _ _ _ _ _ _ _ hU _ =>
      ⟨quotientBits_le_of_le_pow hU.le, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_readValGen :
    Realizes .exact readValGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w' (dp, (base, idx)) _ => DictEnvGen w' dp base ∧ idx < dpNMax dp)
      (fun _ _ => 0) := by
  unfold readValGenProg; realize [realizes_readPackedGen]
  exact packedPre_of_dictEnv (off := dpOffVal) (bits := dpValBits) (len := dpNMax) h.1 h.2
    fun _ _ _ _ _ _ _ _ hV =>
      ⟨Nat.clog_le_of_le_pow hV, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_writeValGen :
    Realizes .exact writeValGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w' (dp, ((base, idx), _val)) _ => DictEnvGen w' dp base ∧ idx < dpNMax dp)
      (fun _ _ => 0) := by
  unfold writeValGenProg; realize [realizes_writePackedGen]
  exact packedPre_of_dictEnv (off := dpOffVal) (bits := dpValBits) (len := dpNMax) h.1 h.2
    fun _ _ _ _ _ _ _ _ hV =>
      ⟨Nat.clog_le_of_le_pow hV, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_readLMGen (c : Fin 9) :
    Realizes .exact (readLMGenProg c)
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w' (dp, (base, idx)) _ =>
        DictEnvGen w' dp base ∧ idx < totalMicroBuckets (dpNMax dp))
      (fun _ _ => 0) := by
  have hrp := realizes_readPackedGen
  unfold readLMGenProg
  fin_cases c <;>
  · realize
    exact packedPre_of_dictEnv (off := dpOffLMSub _) (bits := dpLmBits)
      (len := fun dp => totalMicroBuckets (dpNMax dp)) h.1 h.2
      fun _ _ _ _ _ _ hnU hU _ =>
        ⟨effBucketPosBits_le_of_lt_pow hnU hU, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_writeLMGen (c : Fin 9) :
    Realizes .exact (writeLMGenProg c)
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w' (dp, ((base, idx), _val)) _ =>
        DictEnvGen w' dp base ∧ idx < totalMicroBuckets (dpNMax dp))
      (fun _ _ => 0) := by
  have hwp := realizes_writePackedGen
  unfold writeLMGenProg
  fin_cases c <;>
  · realize
    exact packedPre_of_dictEnv (off := dpOffLMSub _) (bits := dpLmBits)
      (len := fun dp => totalMicroBuckets (dpNMax dp)) h.1 h.2
      fun _ _ _ _ _ _ hnU hU _ =>
        ⟨effBucketPosBits_le_of_lt_pow hnU hU, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_readGMGen :
    Realizes .exact readGMGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w' (dp, (base, idx)) _ =>
        DictEnvGen w' dp base ∧ idx < globalMetaLen (dpNMax dp))
      (fun _ _ => 0) := by
  unfold readGMGenProg; realize [realizes_readPackedGen]
  exact packedPre_of_dictEnv (off := dpOffGM) (bits := dpGmBits)
    (len := fun dp => globalMetaLen (dpNMax dp)) h.1 h.2
    fun _ _ _ _ _ _ hnU hU _ =>
      ⟨globalPtrBits_le_of_lt_pow hnU hU, by simp only [succinct_param_simps]; wram_omega⟩

theorem realizes_writeGMGen :
    Realizes .exact writeGMGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w' (dp, ((base, idx), _val)) _ =>
        DictEnvGen w' dp base ∧ idx < globalMetaLen (dpNMax dp))
      (fun _ _ => 0) := by
  unfold writeGMGenProg; realize [realizes_writePackedGen]
  exact packedPre_of_dictEnv (off := dpOffGM) (bits := dpGmBits)
    (len := fun dp => globalMetaLen (dpNMax dp)) h.1 h.2
    fun _ _ _ _ _ _ hnU hU _ =>
      ⟨globalPtrBits_le_of_lt_pow hnU hU, by simp only [succinct_param_simps]; wram_omega⟩

theorem clientState_readGMProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readGMProg U V w n_max h_space d) = s :=
  rfl

theorem clientResult_readGMProg {U V w n_max h_space base idx : ℕ} (s : Memory.State)
    (hidx : idx < globalMetaLen n_max) :
    (Memory.spec 0).clientResult s (readGMProg U V w n_max h_space (base, idx)) =
      gmAt base U V w n_max h_space s.mem idx := by
  simp [readGMProg, gmAt, hidx]

theorem fits_const_of_dictEnv {U V w₀ n_max h_space w base c : ℕ}
    (h : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base) (hc : c ≤ 24) :
    Fits w c := by
  rcases h.env with ⟨rfl, hspace⟩
  dsimp only [succinct_param_simps] at hspace
  have hl : 2 ≤ lmSubWords n_max w := Nat.le_add_left 2 _
  have hg : 2 ≤ packedWords (globalMetaLen n_max) (globalPtrBits n_max) w := Nat.le_add_left 2 _
  have hv : 2 ≤ packedWords n_max (valBits V) w := Nat.le_add_left 2 _
  have hq : 2 ≤ packedWords n_max (quotientBits U n_max) w := Nat.le_add_left 2 _
  exact hspace.of_le (by wram_omega)

theorem fits_of_le_globalMetaLen {U V w₀ n_max h_space w base x : ℕ}
    (h : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base) (hb_pos : 0 < bucketBits n_max)
    (hx : x ≤ globalMetaLen n_max) : Fits w x := by
  obtain ⟨hw, hnU, hU, -⟩ := dictEnvGen_mk_bounds h
  rcases h.env with ⟨rfl, _⟩
  exact (max_n_one_lt_two_pow_w hw hnU hU).of_le
    ((hx.trans (globalMetaLen_le_of_bucketBits_pos hb_pos)).trans (le_max_left _ _))

theorem fits_of_le_max_n_one {U V w₀ n_max h_space w base x : ℕ}
    (h : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hx : x ≤ max n_max 1) : Fits w x := by
  obtain ⟨hw, hnU, hU, -⟩ := dictEnvGen_mk_bounds h
  rcases h.env with ⟨rfl, _⟩
  exact (max_n_one_lt_two_pow_w hw hnU hU).of_le hx

/-- Closes a routine side goal left by `realizeDict`/`realizeDictWith` over `GlobalMeta`: the entry
envelope or an index bound from the context (possibly under the branch condition), or a `Fits`
goal for a small constant, a `GlobalMeta` index or a value at most `n_max`. It matches hypotheses
only up to reducible unfolding, so that it never evaluates the programs inside `clientResult`. -/
scoped macro "dictSide" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | with_reducible exact fits_const_of_dictEnv (c := 0) ‹_› (Nat.zero_le 24)
    | with_reducible exact fits_const_of_dictEnv (c := 1) ‹_› (by decide)
    | with_reducible exact fits_const_of_dictEnv (c := 2) ‹_› (by decide)
    | with_reducible exact fits_const_of_dictEnv (c := 3) ‹_› (by decide)
    | with_reducible exact fits_const_of_dictEnv (c := 4) ‹_› (by decide)
    | with_reducible exact fits_of_le_globalMetaLen ‹_› ‹_› (Nat.le_of_lt ‹_›)
    | with_reducible exact fits_of_le_max_n_one ‹_› (le_trans ‹_› (Nat.le_max_left _ 1))
    | (apply_assumption -symm -exfalso (transparency := .reducible) <;> with_reducible assumption)
    | (refine fits_of_le_globalMetaLen ‹_› ‹_› (Nat.le_of_lt ?_)
       apply_assumption -symm -exfalso (transparency := .reducible) <;> with_reducible assumption)
    | exact fits_const_of_dictEnv ‹_› (by omega))

theorem slabSize_le_max_n_one (n_max : ℕ) : slabSize n_max ≤ max n_max 1 := by
  rcases Nat.eq_zero_or_pos (bucketBits n_max) with hb0 | hb_pos
  · simp [slabSize, slabBits, hb0]
  · rw [(slabSize_eq_sq_of_pos hb_pos).1]
    exact ((Nat.pow_le_pow_right (two_pos.trans_le (two_le_slabScale n_max)) (by decide)).trans
      (Nat.le_mul_of_pos_left _ (numBuckets_pos n_max))).trans
      ((numBuckets_mul_slabScale_cubed_le hb_pos).trans (le_max_left _ _))

theorem dirSlabsPerBucket_le_globalMetaLen {n_max : ℕ} (hb : 0 < bucketBits n_max) :
    dirSlabsPerBucket n_max ≤ globalMetaLen n_max := by
  rw [← gmSlabMetaBase_add_eq_globalMetaLen hb, gmSlabMetaBase, gmTailOwnerBase, gmTailPtrBase]
  have := Nat.le_mul_of_pos_left (dirSlabsPerBucket n_max) (numBuckets_pos n_max)
  omega

theorem tailCapPerBucket_le_globalMetaLen {n_max : ℕ} (hb : 0 < bucketBits n_max) :
    tailCapPerBucket n_max ≤ globalMetaLen n_max := by
  rw [← gmSlabMetaBase_add_eq_globalMetaLen hb, gmSlabMetaBase, gmTailOwnerBase, maxTailItems]
  have := Nat.le_mul_of_pos_left (tailCapPerBucket n_max) (numBuckets_pos n_max)
  omega

/-! ## Section 3: `resolveIndexedSlotProg` via `realize` -/

theorem clientState_resolveIndexedSlotProg {U V w n_max h_space : ℕ}
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (resolveIndexedSlotProg U V w n_max h_space d) = s := by
  dsimp +instances only [resolveIndexedSlotProg, resolveIndexedSlotGenProg, succinct_param_simps,
    readGMGenProg_mk]
  split_ifs with hb0
  · rfl
  · rw [StateTransitionSpec.clientState_bind, clientState_readGMProg]
    split_ifs <;> rfl

theorem memoryCost_resolveIndexedSlotProg_le {U V w n_max h_space : ℕ}
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (resolveIndexedSlotProg U V w n_max h_space d) s ≤ 4 := by
  dsimp +instances only [resolveIndexedSlotProg, resolveIndexedSlotGenProg, succinct_param_simps,
    readGMGenProg_mk, readGMProg]
  prog_cost [memoryCost_readPackedProg]

private theorem div_slabSize_lt_dirSlabs {n_max j : ℕ} (hb_pos : 0 < bucketBits n_max)
    (hj_cap : j < effBucketCap n_max) : j / slabSize n_max < dirSlabsPerBucket n_max :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← effBucketCap_eq_dirSlabs_mul_slabSize hb_pos])

private theorem resolveIndexedSlot_dir_lt {n_max b j : ℕ}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max) (hj_cap : j < effBucketCap n_max) :
    gmSlabDirBase n_max + b * dirSlabsPerBucket n_max + j / slabSize n_max <
      globalMetaLen n_max :=
  gmSlabDirIdx_lt hb_pos hb (div_slabSize_lt_dirSlabs hb_pos hj_cap)

theorem clientResult_resolveIndexedSlotProg {U V w n_max h_space : ℕ}
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (hinv : SlotStoreInv n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem))
    (hb : dictArgIdx d < numBuckets n_max)
    (hj_bc : d.2 < bCount n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d))
    (hj_cap : d.2 < effBucketCap n_max) :
    (Memory.spec 0).clientResult s (resolveIndexedSlotProg U V w n_max h_space d) =
      slotOf n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d) d.2 := by
  dsimp +instances only [resolveIndexedSlotProg, resolveIndexedSlotGenProg, succinct_param_simps,
    readGMGenProg_mk, slotOf]
  by_cases hb0 : bucketBits n_max = 0
  · simp only [hb0, ↓reduceIte]; rfl
  · have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero hb0
    simp only [hb0, ↓reduceIte]
    rw [StateTransitionSpec.clientResult_bind, clientState_readGMProg,
      clientResult_readGMProg (idx := 4 + 3 * d.1.2) s (gmQIdx_lt hb_pos hb),
      show 4 + 3 * d.1.2 = gmQIdx d.1.2 from rfl]
    split_ifs with hj_slab
    · have hs_dir := div_slabSize_lt_dirSlabs hb_pos hj_cap
      have hs_q : d.2 / slabSize n_max < gmAt d.1.1 U V w n_max h_space s.mem (gmQIdx d.1.2) :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [StateTransitionSpec.clientResult_bind, clientState_readGMProg,
        clientResult_readGMProg s (resolveIndexedSlot_dir_lt hb_pos hb hj_cap)]
      have hdir_eq := (hinv.multi_slab hb_pos).dir_eq d.1.2 hb (d.2 / slabSize n_max) hs_q hs_dir
      unfold gmSlabDirIdx at hdir_eq
      rw [hdir_eq]; rfl
    · rw [StateTransitionSpec.clientResult_bind, clientState_readGMProg,
        clientResult_readGMProg (idx := gmTailPtrBase n_max + _) s
          (gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc hj_slab).2)]
      rfl

private theorem resolveIndexedSlot_slab_fit {U V w₀ n_max h_space w : ℕ}
    (hb_pos : 0 < bucketBits n_max) (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) d.1.1)
    (hinv : SlotStoreInv n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem))
    (hb : d.1.2 < numBuckets n_max) (hj_cap : d.2 < effBucketCap n_max)
    (hc : d.2 < (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)) * slabSize n_max) :
    Fits w ((Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)))
      (readGMProg U V w₀ n_max h_space
        (d.1.1, gmSlabDirBase n_max + d.1.2 * dirSlabsPerBucket n_max + d.2 / slabSize n_max)) *
      slabSize n_max + (slabSize n_max - 1 - d.2 % slabSize n_max)) := by
  rw [clientResult_readGMProg (idx := 4 + 3 * d.1.2) _ (gmQIdx_lt hb_pos hb)] at hc
  have hs_dir := div_slabSize_lt_dirSlabs hb_pos hj_cap
  have hs_q : d.2 / slabSize n_max < gmAt d.1.1 U V w₀ n_max h_space s.mem (gmQIdx d.1.2) :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hc)
  rw [clientState_readGMProg,
    clientResult_readGMProg _ (resolveIndexedSlot_dir_lt hb_pos hb hj_cap)]
  have hslab := hinv.multi_slab hb_pos
  have hdir_eq := hslab.dir_eq d.1.2 hb (d.2 / slabSize n_max) hs_q hs_dir
  unfold gmSlabDirIdx at hdir_eq
  rw [hdir_eq]
  have hp_lt : slabPtrOf n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem)
      d.1.2 (d.2 / slabSize n_max) < gmAt d.1.1 U V w₀ n_max h_space s.mem 0 :=
    hslab.nslabs_eq ▸ hslab.ptr_lt d.1.2 hb _ hs_q
  have htot := hinv.multi_total_le hb_pos
  exact fits_of_le_max_n_one henv (by stride_omega [slabSize_pos n_max])

private theorem resolveIndexedSlot_tailIdx_lt {U V w₀ n_max h_space : ℕ}
    (hb_pos : 0 < bucketBits n_max)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (hinv : SlotStoreInv n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem))
    (hb : d.1.2 < numBuckets n_max)
    (hj_bc : d.2 < bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2)
    (hc : ¬d.2 < (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)) * slabSize n_max) :
    gmTailPtrBase n_max + (d.1.2 * tailCapPerBucket n_max +
      (d.2 - (Memory.spec 0).clientResult s
        (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)) *
        slabSize n_max)) < globalMetaLen n_max := by
  rw [clientResult_readGMProg (idx := 4 + 3 * d.1.2) _ (gmQIdx_lt hb_pos hb)] at hc ⊢
  exact gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc hc).2

private theorem resolveIndexedSlot_tail_le {U V w₀ n_max h_space : ℕ}
    (hb_pos : 0 < bucketBits n_max)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State)
    (hinv : SlotStoreInv n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem))
    (hb : d.1.2 < numBuckets n_max)
    (hj_bc : d.2 < bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2)
    (hc : ¬d.2 < (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)) * slabSize n_max) :
    (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)))
      (readGMProg U V w₀ n_max h_space
        (d.1.1, gmTailPtrBase n_max + (d.1.2 * tailCapPerBucket n_max +
          (d.2 - (Memory.spec 0).clientResult s
            (readGMProg U V w₀ n_max h_space (d.1.1, 4 + 3 * d.1.2)) *
            slabSize n_max)))) ≤ n_max - 1 := by
  rw [clientState_readGMProg,
    clientResult_readGMProg _ (resolveIndexedSlot_tailIdx_lt hb_pos d s hinv hb hj_bc hc)]
  rw [clientResult_readGMProg (idx := 4 + 3 * d.1.2) _ (gmQIdx_lt hb_pos hb)] at hc ⊢
  have htail := hinv.multi_tail hb_pos
  have ht_lt : gmAt d.1.1 U V w₀ n_max h_space s.mem
      (gmTailPtrIdx n_max d.1.2
        (d.2 - gmAt d.1.1 U V w₀ n_max h_space s.mem (4 + 3 * d.1.2) * slabSize n_max)) <
      gmAt d.1.1 U V w₀ n_max h_space s.mem 1 :=
    htail.ntails_eq ▸ htail.ptr_lt d.1.2 hb _ (hinv.tailOffset_lt hb_pos hb hj_bc hc).1
  have htot := hinv.multi_total_le hb_pos
  wram_omega [ht_lt]

theorem realizes_resolveIndexedSlotGen :
    Realizes .exact resolveIndexedSlotGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (dp, ((base, b), j)) s =>
        let gm := gmAt base (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) s.mem
        DictEnvGen w dp base ∧
        SlotStoreInv (dpNMax dp) gm ∧
        b < numBuckets (dpNMax dp) ∧
        j < bCount (dpNMax dp) gm b ∧
        j < effBucketCap (dpNMax dp))
      (fun _ _ => 0) := by
  realizeDictWith [p_w_mk] using [realizes_readGMGen] cases ⟨dp, ⟨base, b⟩, j⟩ from h.1
  all_goals
    obtain ⟨hdict, hinv, hb, hj_bc, hj_cap⟩ := h
    have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero ‹¬bucketBits n_max = 0›
    have hq : 4 + 3 * b < globalMetaLen n_max := gmQIdx_lt hb_pos hb
    have hdir := resolveIndexedSlot_dir_lt hb_pos hb hj_cap
    try with_reducible have htail :=
      resolveIndexedSlot_tailIdx_lt hb_pos ((base, b), j) s hinv hb hj_bc hc
  all_goals try dictSide
  · rw [clientResult_readGMProg _ hq]
    have hbc := bCount_le_n_max hinv b
    simp only [bCount, ‹¬bucketBits n_max = 0›, ↓reduceIte, hb, gmQIdx] at hbc
    exact fits_of_le_max_n_one hdict (by omega)
  · exact Nat.ne_of_gt (slabSize_pos n_max)
  · exact Nat.le_sub_one_of_lt (Nat.mod_lt j (slabSize_pos n_max))
  · exact resolveIndexedSlot_slab_fit hb_pos ((base, b), j) s hdict hinv hb hj_cap hc
  · omega
  · exact resolveIndexedSlot_tail_le hb_pos ((base, b), j) s hinv hb hj_bc hc

/-! ## Section 4: Pure state effects and costs of `read*Prog` and `write*Prog` -/

theorem clientState_readQuotProg (U w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readQuotProg U w n_max h_space d) = s := rfl

theorem clientState_readValProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readValProg U V w n_max h_space d) = s := rfl

theorem clientState_readLMProg (U V w n_max h_space c : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLMProg U V w n_max h_space c d) = s := rfl

theorem clientResult_readQuotProg {U w n_max h_space base idx : ℕ} (s : Memory.State)
    (hidx : idx < n_max) :
    (Memory.spec 0).clientResult s (readQuotProg U w n_max h_space (base, idx)) =
      quotAt base U w n_max h_space s.mem idx := by
  simp [readQuotProg, quotAt, hidx]

theorem clientResult_readValProg {U V w n_max h_space base idx : ℕ} (s : Memory.State)
    (hidx : idx < n_max) :
    (Memory.spec 0).clientResult s (readValProg U V w n_max h_space (base, idx)) =
      valAt base U V w n_max h_space s.mem idx := by
  simp [readValProg, valAt, hidx]

theorem clientResult_readLMProg {U V w n_max h_space c base idx : ℕ} (s : Memory.State)
    (hc : c < 9) (hidx : idx < totalMicroBuckets n_max) :
    (Memory.spec 0).clientResult s (readLMProg U V w n_max h_space c (base, idx)) =
      lmAt base U V w n_max h_space s.mem (c, idx) := by
  simp [readLMProg, lmAt, hc, hidx]

@[simp]
theorem memoryCost_readQuotProg (U w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (readQuotProg U w n_max h_space d) s = 2 := rfl

@[simp]
theorem memoryCost_readValProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (readValProg U V w n_max h_space d) s = 2 := rfl

@[simp]
theorem memoryCost_readLMProg (U V w n_max h_space c : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (readLMProg U V w n_max h_space c d) s = 2 := rfl

@[simp]
theorem memoryCost_readGMProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (readGMProg U V w n_max h_space d) s = 2 := rfl

@[simp]
theorem memoryCost_writeQuotProg (U w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeQuotProg U w n_max h_space d) s = 4 := rfl

@[simp]
theorem memoryCost_writeValProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeValProg U V w n_max h_space d) s = 4 := rfl

@[simp]
theorem memoryCost_writeLMProg (U V w n_max h_space c : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeLMProg U V w n_max h_space c d) s = 4 := rfl

@[simp]
theorem memoryCost_writeGMProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeGMProg U V w n_max h_space d) s = 4 := rfl

private theorem quotAt_congr {base U w n_max h_space : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base + offQuot h_space ≤ addr ∧ addr < base + offVal U w n_max h_space →
      mem₁ addr = mem₂ addr) :
    quotAt base U w n_max h_space mem₁ = quotAt base U w n_max h_space mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

private theorem valAt_congr {base U V w n_max h_space : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base + offVal U w n_max h_space ≤ addr ∧
      addr < base + offLM U V w n_max h_space → mem₁ addr = mem₂ addr) :
    valAt base U V w n_max h_space mem₁ = valAt base U V w n_max h_space mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

private theorem lmAt_congr {base U V w n_max h_space : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base + offLM U V w n_max h_space ≤ addr ∧
      addr < base + offGM U V w n_max h_space → mem₁ addr = mem₂ addr) :
    lmAt base U V w n_max h_space mem₁ = lmAt base U V w n_max h_space mem₂ := by
  funext ⟨c, j⟩; unfold lmAt
  split_ifs with hp
  · exact readPacked_congr hw (fun addr haddr => h addr (by stride_omega)) hp.2
  · rfl

private theorem gmAt_congr {base U V w n_max h_space : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base + offGM U V w n_max h_space ≤ addr ∧
      addr < base + totalSpace U V w n_max h_space → mem₁ addr = mem₂ addr) :
    gmAt base U V w n_max h_space mem₁ = gmAt base U V w n_max h_space mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

/-- Pure state effect of `writeQuotProg`. -/
theorem writeQuotProg_effect {U V w n_max h_space base idx val : ℕ}
    (hw : 0 < w) (hidx_lt : idx < n_max) (hval_lt : val < 2 ^ quotientBits U n_max)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (writeQuotProg U w n_max h_space ((base, idx), val))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧ a < base + offVal U w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem =
      Function.update (quotAt base U w n_max h_space s.mem) idx val ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem := by
  have hw_out := writePacked_writeOutside (base := base + offQuot h_space)
    (k := quotientBits U n_max) (val := val) hw hidx_lt (lo := base + offQuot h_space)
    (hi := base + offVal U w n_max h_space) le_rfl (by wram_omega) s.mem
  exact ⟨rfl, hw_out.eq_outside, readPacked_writePacked_bounded hw hidx_lt hval_lt s.mem,
    valAt_congr hw (hw_out.eq_on_disjoint (Or.inl le_rfl)),
    lmAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by wram_omega))),
    gmAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by wram_omega)))⟩

/-- Pure state effect of `writeValProg`. -/
theorem writeValProg_effect {U V w n_max h_space base idx val : ℕ}
    (hw : 0 < w) (hidx_lt : idx < n_max) (hval_lt : val < 2 ^ valBits V)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (writeValProg U V w n_max h_space ((base, idx), val))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offVal U w n_max h_space ≤ a ∧ a < base + offLM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem =
      Function.update (valAt base U V w n_max h_space s.mem) idx val ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem := by
  have hw_out := writePacked_writeOutside (base := base + offVal U w n_max h_space)
    (k := valBits V) (val := val) hw hidx_lt (lo := base + offVal U w n_max h_space)
    (hi := base + offLM U V w n_max h_space) le_rfl (by wram_omega) s.mem
  exact ⟨rfl, hw_out.eq_outside,
    quotAt_congr hw (hw_out.eq_on_disjoint (Or.inr le_rfl)),
    readPacked_writePacked_bounded hw hidx_lt hval_lt s.mem,
    lmAt_congr hw (hw_out.eq_on_disjoint (Or.inl le_rfl)),
    gmAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by wram_omega)))⟩

/-- Pure state effect of `writeLMProg`. -/
theorem writeLMProg_effect {U V w n_max h_space c base idx val : ℕ}
    (hw : 0 < w) (hc : c < 9) (hidx_lt : idx < totalMicroBuckets n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (writeLMProg U V w n_max h_space c ((base, idx), val))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem =
      Function.update (lmAt base U V w n_max h_space s.mem) (c, idx) val ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem := by
  intro s'
  have hw_out := writePacked_writeOutside (base := base + offLMSub U V w n_max h_space c)
    (k := effBucketPosBits n_max) (val := val) hw hidx_lt (lo := base + offLM U V w n_max h_space)
    (hi := base + offGM U V w n_max h_space) (by wram_omega) (by stride_omega) s.mem
  have hlm : lmAt base U V w n_max h_space s'.mem =
      Function.update (lmAt base U V w n_max h_space s.mem) (c, idx) val := by
    funext ⟨c', j⟩
    change lmAt base U V w n_max h_space (writePacked (base + offLMSub U V w n_max h_space c)
      (effBucketPosBits n_max) w s.mem idx val) (c', j) = _
    rcases eq_or_ne (c', j) (c, idx) with hp_eq | hp_eq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
      simp [lmAt, hc, hidx_lt, readPacked_writePacked_self _ _ _ _ _ hval_lt]
    · rw [Function.update_of_ne hp_eq, lmAt, lmAt]
      split_ifs with hp_lt
      · rcases eq_or_ne c' c with rfl | hc_eq
        · exact readPacked_writePacked_of_ne hw s.mem (fun h => hp_eq (congrArg _ h)) _
        · have hdisj : DisjointIntervals (base + offLMSub U V w n_max h_space c')
              (base + offLMSub U V w n_max h_space c' +
                packedWords (totalMicroBuckets n_max) (effBucketPosBits n_max) w)
              (base + offLMSub U V w n_max h_space c)
              (base + offLMSub U V w n_max h_space c +
                packedWords (totalMicroBuckets n_max) (effBucketPosBits n_max) w) := by
            rcases lt_or_gt_of_ne hc_eq with _ | _ <;> [left; right] <;> stride_omega
          simpa [hp_lt.2] using
            congrFun (packedView_writePacked_disjoint hw hidx_lt hdisj s.mem (val := val)) j
      · rfl
  exact ⟨rfl, hw_out.eq_outside,
    quotAt_congr hw (hw_out.eq_on_disjoint (Or.inr (by wram_omega))),
    valAt_congr hw (hw_out.eq_on_disjoint (Or.inr le_rfl)),
    hlm, gmAt_congr hw (hw_out.eq_on_disjoint (Or.inl le_rfl))⟩

/-! ## Section 5: `GlobalMeta`-only frames -/

/-- Frame of a run that writes only the `GlobalMeta` region of the dictionary at `base`: the
frontier and all memory outside `[base + offGM U V w n_max h_space, base + totalSpace U V w n_max
h_space)` are unchanged. `GmFrame.trans` chains the frames of consecutive writes, and
`GmFrame.effect` turns a frame and the resulting `gmAt` into the six-part form of the
`GlobalMeta` operations' `_effect` theorems. -/
structure GmFrame (U V w n_max h_space base : ℕ) (s s' : Memory.State) : Prop where
  /-- The frontier is unchanged. -/
  frontier : s'.frontier = s.frontier
  /-- Memory outside the `GlobalMeta` region is unchanged. -/
  outside : ∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
    a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a

namespace GmFrame

variable {U V w n_max h_space base : ℕ} {s s₁ s₂ : Memory.State}

theorem refl (s : Memory.State) : GmFrame U V w n_max h_space base s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem trans (h₁ : GmFrame U V w n_max h_space base s s₁)
    (h₂ : GmFrame U V w n_max h_space base s₁ s₂) : GmFrame U V w n_max h_space base s s₂ :=
  ⟨h₂.frontier.trans h₁.frontier, fun a ha => (h₂.outside a ha).trans (h₁.outside a ha)⟩

theorem quotAt_eq (hw : 0 < w) (h : GmFrame U V w n_max h_space base s s₁) :
    quotAt base U w n_max h_space s₁.mem = quotAt base U w n_max h_space s.mem :=
  quotAt_congr hw fun a ha => h.outside a (by wram_omega [ha])

theorem valAt_eq (hw : 0 < w) (h : GmFrame U V w n_max h_space base s s₁) :
    valAt base U V w n_max h_space s₁.mem = valAt base U V w n_max h_space s.mem :=
  valAt_congr hw fun a ha => h.outside a (by wram_omega [ha])

theorem lmAt_eq (hw : 0 < w) (h : GmFrame U V w n_max h_space base s s₁) :
    lmAt base U V w n_max h_space s₁.mem = lmAt base U V w n_max h_space s.mem :=
  lmAt_congr hw fun a ha => h.outside a (by wram_omega [ha])

/-- The six-part effect of a `GlobalMeta`-only run with resulting `GlobalMeta` contents `g`. -/
theorem effect (hw : 0 < w) (h : GmFrame U V w n_max h_space base s s₁) {g : ℕ → ℕ}
    (hg : gmAt base U V w n_max h_space s₁.mem = g) :
    s₁.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s₁.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s₁.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s₁.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s₁.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s₁.mem = g :=
  ⟨h.frontier, h.outside, h.quotAt_eq hw, h.valAt_eq hw, h.lmAt_eq hw, hg⟩

end GmFrame

/-- Lift a slice-level `GmSliceFrame` at `base + offGM` to the fixed-dictionary `GmFrame`. -/
theorem GmSliceFrame.toGmFrame {U V w n_max h_space base : ℕ} {s s' : Memory.State}
    (h : GmSliceFrame (base + offGM U V w n_max h_space) n_max w s s') :
    GmFrame U V w n_max h_space base s s' :=
  ⟨h.frontier, fun a ha => h.outside a (by wram_omega [ha])⟩

theorem gmFrame_writeGMProg {U V w n_max h_space base idx val : ℕ}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max) (s : Memory.State) :
    GmFrame U V w n_max h_space base s
      ((Memory.spec 0).clientState s (writeGMProg U V w n_max h_space ((base, idx), val))) :=
  ⟨rfl, fun a ha => show writePacked (base + offGM U V w n_max h_space) _ w s.mem idx val a = _ from
    writePacked_outside hw s.mem hidx _ (by wram_omega [ha])⟩

theorem gmAt_writeGMProg {U V w n_max h_space base idx val : ℕ}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max) (hval : val < 2 ^ globalPtrBits n_max)
    (s : Memory.State) :
    gmAt base U V w n_max h_space
        ((Memory.spec 0).clientState s (writeGMProg U V w n_max h_space ((base, idx), val))).mem =
      Function.update (gmAt base U V w n_max h_space s.mem) idx val :=
  readPacked_writePacked_bounded hw hidx hval s.mem

/-- Pure state effect of `writeGMProg`. -/
theorem writeGMProg_effect {U V w n_max h_space base idx val : ℕ}
    (hw : 0 < w) (hidx_lt : idx < globalMetaLen n_max)
    (hval_lt : val < 2 ^ globalPtrBits n_max)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (writeGMProg U V w n_max h_space ((base, idx), val))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      Function.update (gmAt base U V w n_max h_space s.mem) idx val :=
  (gmFrame_writeGMProg hw hidx_lt s).effect hw (gmAt_writeGMProg hw hidx_lt hval_lt s)

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
